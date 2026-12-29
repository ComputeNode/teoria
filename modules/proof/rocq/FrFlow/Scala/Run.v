(** Running a program: the machine's operations, executed.

    The machine (`FrFlow.Jvm.Machine`) says what a step may do; here each operation is given one thing it does
    (`oprun`), so that a program can be run: a new object takes the next free number, a call that waits is not
    taken until it can return, a class does the first of the things its protocol lets it do. What it does is
    something the machine allows (`oprun_sound`). What runs code with it, thread after thread, is
    `FrFlow.Bridge.Runner`. Here also: how a run ends, and how a program is started. *)

From Stdlib Require Import String List ZArith NArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** The machine's state, over Scala's closures and data. *)
Definition state : Type := Machine.state code obj.
(** Operation: the machine's operations, over Scala's closures and data. *)
Definition op : Type -> Type := Machine.op code obj.
(** A thread running or ended, over Scala's closures and data. *)
Definition running : Type := Machine.running code obj.

(** What a call does in this run: it returns, or it waits, or it has no meaning to run. *)
Inductive answer (X : Type) : Type :=
  | Did (x : X) (σ : state)
  | Waits
  | Cannot (why : string).
Arguments Did {X} x σ.
Arguments Waits {X}.
Arguments Cannot {X} why.

(** A call that an interrupt ends: the interrupt if the caller is interrupted, else it waits. *)
Definition waiting {X : Type} (t : tid) (σ : state) : answer (exn + X) :=
  if interrupted σ t then Did (inl InterruptedException) (clear_intr σ t) else Waits.

(** `next` is a number no thread and no object has. *)
Definition oprun (t : tid) (next : nat) (X : Type) (o : op X) : state -> answer X :=
  match o in Machine.op _ _ X return state -> answer X with
  | CurrentThread => fun σ => Did (inr t) σ
  | NewThread c => fun σ =>
      match s_th σ next with
      | None => Did (inr next) (set_th σ next (Thread c TNew false))
      | Some _ => Cannot "the next free number is a thread's"
      end
  | ThreadStart u => fun σ =>
      match s_th σ u with
      | Some (Thread c TNew i) => Did (inr tt) (set_th σ u (Thread c TStarted i))
      | _ => Did (inl IllegalThreadStateException) σ
      end
  | ThreadBody => fun σ =>
      match s_th σ t with
      | Some th => Did (t_code th) σ
      | None => Cannot "no such thread"
      end
  | ThreadExit => fun σ => Did tt (terminate σ t)
  | ThreadInterrupt u => fun σ =>
      match s_th σ u with
      | Some (Thread c s i) => Did (inr tt) (set_th σ u (Thread c s true))
      | None => Did (inr tt) σ
      end
  | ThreadJoin u => fun σ =>
      if interrupted σ t then Did (inl InterruptedException) (clear_intr σ t) else
      match s_th σ u with
      | Some (Thread _ TStarted _) => Waits
      | _ => Did (inr tt) σ
      end
  | ThreadSleep => fun σ =>
      if interrupted σ t then Did (inl InterruptedException) (clear_intr σ t) else Did (inr tt) σ
  | ThreadInterrupted => fun σ => Did (inr (interrupted σ t)) (clear_intr σ t)
  | ThreadYield => fun σ => Did (inr tt) σ
  | Park => fun σ => Did (inr tt) σ
  | NanoTime => fun σ => Did (inr (Z.of_nat next)) σ
  | ObjNew cls fields => fun σ =>
      match s_obj σ next with
      | None => Did (inr next) (set_obj σ next (cls, fields))
      | Some _ => Cannot "the next free number is an object's"
      end
  | ObjGet r name => fun σ =>
      match s_obj σ r with
      | Some (cls, fields) =>
          match writer fields name, field fields name with
          | None, Some v => Did (inr v) σ
          | Some _, _ => Cannot (cat "a data race: a field read while it is written: " name)
          | None, None => Cannot (cat "a field the object has not: " name)
          end
      | None => Cannot "no such object"
      end
  | ObjMark r name => fun σ =>
      match s_obj σ r with
      | Some (cls, fields) =>
          match writer fields name with
          | None => Did (inr tt) (set_obj σ r (cls, with_field fields (writing name) (VTid t)))
          | Some _ => Cannot (cat "a data race: a field written twice at once: " name)
          end
      | None => Cannot "no such object"
      end
  | ObjSet r name v => fun σ =>
      match s_obj σ r with
      | Some (cls, fields) =>
          match writer fields name with
          | Some u => if Nat.eqb u t then Did (inr tt) (set_obj σ r (cls, written fields name v))
                      else Cannot (cat "a data race: a field written while another thread writes it: " name)
          | None => Did (inr tt) (set_obj σ r (cls, written fields name v))
          end
      | None => Cannot "no such object"
      end
  | ObjClass r => fun σ =>
      match s_obj σ r with Some (cls, _) => Did (inr cls) σ | None => Cannot "no such object" end
  | Enter r name what => fun σ =>
      match s_obj σ r with
      | Some (cls, fields) =>
          match field fields name, holder fields name with
          | Some v, _ => Did (inr (Some v)) σ
          | None, None => Did (inr None) (set_obj σ r (cls, with_field fields (entered name) (VTid t)))
          | None, Some u =>
              match what with
              | OfMember => waiting t σ
              | OfMethod => if Nat.eqb u t then Did (inr None) σ else Waits
              | OfClass => if Nat.eqb u t then Did (inr (Some VUnit)) σ else Waits
              end
          end
      | None => Cannot "no such object"
      end
  | ExtNew p args => fun σ =>
      match p_new p args, s_ext σ next with
      | Some s, None =>
          match next with
          | 0 => Cannot "the place 0 is no object's"
          | _ => Did (inr next) (set_ext σ next (Held p s))
          end
      | Some _, Some _ => Cannot "the next free number is an object's"
      | None, _ => Cannot (cat "an object made as its class is not known to be: " (p_class p))
      end
  | ExtCall r method args => fun σ =>
      match r, s_ext σ r with
      | 0, _ => Cannot "a call of a definition from outside that the library has no program for"
      | _, Some h =>
          match p_call (h_protocol h) method t (interrupted σ t) (h_state h) args 0 with
          | Gives y s' => Did y (set_ext σ r (Held (h_protocol h) s'))
          | Machine.Waits => waiting t σ
          | Interrupted => Did (inl InterruptedException) (clear_intr σ t)
          | Unknown => Cannot (cat "a method its class is not known to have so: "
                                 (cat (p_class (h_protocol h)) (cat "." method)))
          end
      | _, None => Cannot "no such object of a class from outside"
      end
  | CallEnded _ _ => fun σ => Did tt σ
  | Chaos _ why => fun σ => Cannot why
  end.

Arguments oprun t next {X} o.

(** What this run does is something the machine allows. *)
Lemma oprun_sound t next X (o : op X) σ x σ' : oprun t next o σ = Did x σ' -> opstep t o σ x σ'.
Proof.
  destruct o; cbn; intro H.
  - injection H as <- <-. auto.
  - destruct (s_th σ next) eqn:E; [discriminate |]. injection H as <- <-. eauto.
  - destruct (s_th σ u) as [[c [] i] |]; injection H as <- <-; auto.
  - destruct (s_th σ t); [injection H as <- <-; auto | discriminate].
  - injection H as _ <-. reflexivity.
  - destruct (s_th σ u) as [[c [] i] |]; injection H as <- <-; auto.
  - destruct (interrupted σ t) eqn:I; [injection H as <- <-; auto |].
    left. destruct (s_th σ u) as [[c [] i] |]; try discriminate; injection H as <- <-; auto.
  - destruct (interrupted σ t) eqn:I; injection H as <- <-; auto.
  - injection H as <- <-. auto.
  - injection H as <- <-. auto.
  - injection H as <- <-. auto.
  - injection H as <- <-. eauto.
  - destruct (s_obj σ next) eqn:E; [discriminate |]. injection H as <- <-. eauto.
  - destruct (s_obj σ r) as [[cls fields] |]; [| discriminate].
    destruct (writer fields name); [discriminate |].
    destruct (field fields name); [| discriminate]. injection H as <- <-. auto.
  - destruct (s_obj σ r) as [[cls fields] |]; [| discriminate].
    destruct (writer fields name); [discriminate |]. injection H as <- <-. auto.
  - destruct (s_obj σ r) as [[cls fields] |]; [| discriminate].
    destruct (writer fields name) as [u |]; [| injection H as <- <-; auto].
    destruct (Nat.eqb u t); [injection H as <- <-; auto | discriminate].
  - destruct (s_obj σ r) as [[cls fields] |]; [| discriminate]. injection H as <- <-. auto.
  - destruct (s_obj σ r) as [[cls fields] |]; [| discriminate].
    destruct (field fields name); [injection H as <- <-; auto |].
    destruct (holder fields name) as [u |]; [| injection H as <- <-; auto].
    destruct what.
    + unfold waiting in H. destruct (interrupted σ t) eqn:I; [| discriminate]. injection H as <- <-. auto.
    + destruct (Nat.eqb u t) eqn:E; [| discriminate]. apply Nat.eqb_eq in E. injection H as <- <-. auto.
    + destruct (Nat.eqb u t) eqn:E; [| discriminate]. apply Nat.eqb_eq in E. injection H as <- <-. auto.
  - destruct (p_new p args); [| discriminate]. destruct (s_ext σ next) eqn:E; [discriminate |].
    destruct next as [| n]; [discriminate |]. injection H as <- <-. exists (S n). auto.
  - destruct r as [| r]; [discriminate |]. split; [discriminate |].
    destruct (s_ext σ (S r)) as [[p s] |]; [| discriminate]. cbn in H. exists 0.
    destruct (p_call p method t (interrupted σ t) s args 0).
    + injection H as <- <-. auto.
    + unfold waiting in H. destruct (interrupted σ t) eqn:I; [| discriminate]. injection H as <- <-. auto.
    + injection H as <- <-. auto.
    + discriminate.
  - injection H as _ <-. reflexivity.
  - discriminate.
Qed.

(** ** How a run ends *)

(** How a run ends: every thread has ended (with what each gave); or those left all wait; or a step has no
    meaning to run; or the run was cut short. *)
Inductive verdict :=
  | Finished (ended : list (tid * res)) (steps : nat)
  | Deadlock (waiting : list tid) (ended : list (tid * res)) (steps : nat)
  | Stopped (why : string) (thread : tid) (steps : nat)
  | Unfinished (ended : list (tid * res)).

(** ** A program, started

    An object with state is at a fixed place (`Table.module_at`), there from the start with each field as the
    JVM leaves one not yet assigned; it is initialised when it is first named (`Meaning.module_obj`). The first
    thread calls `main` on its object. *)

(** The number of the first thread. *)
Definition first : tid := 0.

Section Start.

  Variable T : table.
  Variable outside : string -> string -> string -> option primitive.
  Variable supers : string -> list string.
  Variable named : string -> list val -> option (program res).

  (** The state a program starts in: the first thread, started, to run `c`; each object with state at its place,
      its fields unset; no object from outside; nothing gone wrong. *)
  Definition state0 (c : code) : state :=
    State (fun u => if Nat.eqb u first then Some (Thread c TStarted false) else None)
          (fun r => match r with
             | 0 => None
             | S i => match nth_error (stateful_modules T) i with
                 | Some cls => Some (cls, fields_of T cls)
                 | None => None
                 end
             end)
          (fun _ => None) None.

  (** What the first thread runs. *)
  Definition first_thread (main : sym) : program res :=
    let owner := match main with Member o _ _ => o | _ => "" end in
    leave "" (on <~ module_obj T owner ;; invoke (Method main) (VList [on])).

  (** What the first thread gave, where every thread ended. *)
  Definition result (v : verdict) : option res :=
    match v with
    | Finished ended _ => match find (fun entry => Nat.eqb (fst entry) first) ended with
        | Some entry => Some (snd entry)
        | None => None
        end
    | _ => None
    end.

End Start.

(** An order of turns that follows no pattern of the program's: a sequence fixed by `seed`. Every thread that
    can step gets a turn again and again, so a loop that waits for another thread is not run for ever. *)
Definition shuffled (seed : nat) (turn : nat) : nat :=
  let x := (N.of_nat turn * 2654435761 + N.of_nat seed * 40503 + 12345)%N in
  N.to_nat (N.modulo (N.div x 65536) 1021).
