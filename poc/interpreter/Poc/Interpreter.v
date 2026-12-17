(** Interpreters: what an operation does and what a call runs.

    A program (`Program.prog`) leaves two things unsaid: what each operation does, and what each call runs. An
    `interpreter` says both, over a state of its own choosing.

    - `plain C` is the simplest: its state is the cells and the count of threads, and a call runs the body
      the code `C` has for the function.
    - `tracing I` is an interpreter made from any interpreter `I`. Its state is `I`'s state with a history.
      It does what `I` does, and adds to the history each operation done, each call begun and each call
      ended. It is a function from interpreters to interpreters.

    One machine runs every interpreter (`step`, `moves`, `reaches`): a thread takes one step at a time, and
    any thread that can step may. *)

From Stdlib Require Import String List ZArith.
Require Import Poc.Program Poc.Anf.
Import ListNotations.

(** ** The cells *)

(** The cells, each at its place in the list, and how many threads there have been. *)
Record heap := { cells : list val; threads : nat }.

(** The cells, with the one at `r` holding `v`. *)
Fixpoint update (l : list val) (r : nat) (v : val) : list val :=
  match l, r with
  | [], _ => []
  | _ :: rest, O => v :: rest
  | x :: rest, S r' => x :: update rest r' v
  end.

(** The heap after a write of `v` to the cell at `r`. *)
Definition wrote (h : heap) (r : nat) (v : val) : heap :=
  {| cells := update (cells h) r v; threads := threads h |}.

(** What an operation gives and the heap it leaves; none where it has no step. The mark of a call's end
    changes nothing. *)
Definition do_op {X : Type} (o : op X) (h : heap) : option (X * heap) :=
  match o in op X return option (X * heap) with
  | NewCell v => Some (List.length (cells h), {| cells := cells h ++ [v]; threads := threads h |})
  | ReadCell r => match nth_error (cells h) r with Some v => Some (v, h) | None => None end
  | WriteCell r v => match nth_error (cells h) r with Some _ => Some (tt, wrote h r v) | None => None end
  | Spawn _ _ => Some (threads h, {| cells := cells h; threads := S (threads h) |})
  | CallEnded _ _ => Some (tt, h)
  | Wrong _ _ => None
  end.

(** ** An interpreter *)

(** An interpreter: its state; what an operation of a thread gives, with the state it leaves; and what a
    call by a thread runs, with the state once the call has begun. *)
Record interpreter := {
  state : Type;
  perform : forall X : Type, tid -> op X -> state -> option (X * state);
  call : tid -> string -> list val -> state -> prog val * state }.

Arguments perform _ {X} _ _ _.

(** The plain interpreter of the code `C`: an operation does what it does to the heap, and a call runs the
    body of the function called. *)
Definition plain (C : code) : interpreter := {|
  state := heap;
  perform := fun X _ o h => do_op o h;
  call := fun _ f args h => (body_of C f args, h) |}.

(** ** The tracing interpreter *)

(** One thing a thread did. *)
Inductive event :=
  | Made (r : nat) (v : val)                         (* a cell made at `r`, holding `v` *)
  | WasRead (r : nat) (v : val)                      (* the cell at `r` read, holding `v` *)
  | Written (r : nat) (v : val)                      (* `v` written to the cell at `r` *)
  | Spawned (f : string) (args : list val) (u : tid) (* the thread `u` started, to call `f` *)
  | Began (f : string) (args : list val)             (* a call of `f` begun *)
  | Ended (f : string) (v : val).                    (* a call of `f` ended, giving `v` *)

(** What was done, in order, each with the thread that did it. *)
Definition history := list (tid * event).

(** The event an operation is, with what it gave. *)
Definition event_of {X : Type} (o : op X) : X -> option event :=
  match o in op X return X -> option event with
  | NewCell v => fun r => Some (Made r v)
  | ReadCell r => fun v => Some (WasRead r v)
  | WriteCell r v => fun _ => Some (Written r v)
  | Spawn f args => fun u => Some (Spawned f args u)
  | CallEnded f v => fun _ => Some (Ended f v)
  | Wrong _ _ => fun _ => None
  end.

(** What an operation of the thread `t` adds to the history. *)
Definition seen {X : Type} (t : tid) (o : op X) (x : X) : history :=
  match event_of o x with Some e => [(t, e)] | None => [] end.

(** The mark of the end of a call of `f` that gave `v`, then `v`. *)
Definition ended (f : string) (v : val) : prog val := Perform (CallEnded f v) (fun _ => Done v).

(** The tracing interpreter over `I`: `I`'s state with a history. An operation does what `I` says, and is
    added to the history in the same step. A call runs what `I` says and then the mark of its end, and its
    beginning is added to the history. *)
Definition tracing (I : interpreter) : interpreter := {|
  state := (state I * history)%type;
  perform := fun X t o s =>
    match perform I t o (fst s) with
    | Some (x, σ) => Some (x, (σ, snd s ++ seen t o x))
    | None => None
    end;
  call := fun t f args s =>
    let (p, σ) := call I t f args (fst s) in
    (and_then p (ended f), (σ, snd s ++ [(t, Began f args)])) |}.

(** ** The machine *)

(** A thread: running what is left of its program, or finished with what it gave. *)
Inductive thread :=
  | Running (t : tid) (p : prog val)
  | Finished (t : tid) (v : val).

(** The thread an operation starts: one that calls the function it was started for. *)
Definition started {X : Type} (o : op X) : X -> list thread :=
  match o in op X return X -> list thread with
  | Spawn f args => fun u => [Running u (Call f args Done)]
  | _ => fun _ => []
  end.

(** One step of one thread under the interpreter `I`: the thread and the state after it, and the threads it
    started. A finished thread has none, and neither has an operation the interpreter gives none. *)
Definition step (I : interpreter) (e : thread) (σ : state I) : option (thread * state I * list thread) :=
  match e with
  | Finished _ _ => None
  | Running t p =>
      match p with
      | Done v => Some (Finished t v, σ, [])
      | Perform o k =>
          match perform I t o σ with
          | Some (x, σ') => Some (Running t (k x), σ', started o x)
          | None => None
          end
      | Loop body s k => Some (Running t (unfold_loop body s k), σ, [])
      | Call f args k => let (p', σ') := call I t f args σ in Some (Running t (and_then p' k), σ', [])
      end
  end.

(** The threads there are, and the state. *)
Definition config (I : interpreter) : Type := (list thread * state I)%type.

(** One step of the machine: one of the threads steps, and the threads it starts come after the others. *)
Inductive moves (I : interpreter) : config I -> config I -> Prop :=
  | move before e after σ e' σ' new :
      step I e σ = Some (e', σ', new) ->
      moves I (before ++ e :: after, σ) (before ++ e' :: after ++ new, σ').

(** What the machine comes to, in any number of steps of any of its threads. *)
Inductive reaches (I : interpreter) : config I -> config I -> Prop :=
  | reaches_refl c : reaches I c c
  | reaches_step c c' c'' : reaches I c c' -> moves I c' c'' -> reaches I c c''.

(** A move, then a run from where it leads, is a run. *)
Lemma reaches_first (I : interpreter) (c c' c'' : config I) :
  moves I c c' -> reaches I c' c'' -> reaches I c c''.
Proof.
  intros M R. induction R.
  - eapply reaches_step; [apply reaches_refl | exact M].
  - eapply reaches_step; [apply IHR; exact M | eassumption].
Qed.

(** A run, then a run from where it leads, is a run. *)
Lemma reaches_then (I : interpreter) (a b c : config I) : reaches I a b -> reaches I b c -> reaches I a c.
Proof.
  intros Hab Hbc. induction Hbc; [exact Hab |]. eapply reaches_step; [apply IHHbc; exact Hab | eassumption].
Qed.

(** A run stays where it is, or is a first move and a run from where it leads. *)
Lemma reaches_from (I : interpreter) (c c'' : config I) :
  reaches I c c'' -> c = c'' \/ exists c', moves I c c' /\ reaches I c' c''.
Proof.
  intros R. induction R as [c | c c1 c2 R IH M].
  - left. reflexivity.
  - right. destruct IH as [-> | (c0 & M0 & R0)].
    + exists c2. split; [exact M | apply reaches_refl].
    + exists c0. split; [exact M0 |]. eapply reaches_step; eassumption.
Qed.

(** A move of the one thread there is, is its step. *)
Lemma moves_alone (I : interpreter) (e : thread) (σ : state I) (c' : config I) :
  moves I ([e], σ) c' -> exists e' σ' new, step I e σ = Some (e', σ', new) /\ c' = (e' :: new, σ').
Proof.
  intros M. inversion M as [before e0 after σ0 e' σ' new Hstep Hc Hc']. subst.
  destruct before as [| b before]; cbn in *.
  - injection Hc as -> ->. exists e', σ', new. auto.
  - injection Hc as _ Hc. destruct before; discriminate.
Qed.
