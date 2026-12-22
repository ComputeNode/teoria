(** Interpreters: what an operation does and what a call runs.

    A program (`Program.prog`) leaves two things unsaid: what each operation does, and what each call runs. An
    `interpreter` says both, over a state of its own choosing. What an operation does is a relation: an
    operation may have several outcomes, or none.

    - `plain C` is the simplest: its state is the cells and the count of threads, and a call runs the body
      the code `C` has for the function.
    - `tracing I` is an interpreter made from any interpreter `I`. Its state is `I`'s state with a history.
      It does what `I` does, and adds to the history each operation done, each call begun and each call
      ended. Each call has a number: how many calls were begun before it. It is a function from
      interpreters to interpreters.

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

(** `does o h x h'`: the operation `o`, in the heap `h`, may give `x` and leave the heap `h'`. The time is
    any whole number. Every other operation has one outcome, or none where it has no step. The mark of a
    call's end changes nothing. *)
Definition does {X : Type} (o : op X) (h : heap) : X -> heap -> Prop :=
  match o in op X return X -> heap -> Prop with
  | NewCell v => fun r h' => r = List.length (cells h) /\ h' = {| cells := cells h ++ [v]; threads := threads h |}
  | ReadCell r => fun v h' => nth_error (cells h) r = Some v /\ h' = h
  | WriteCell r v => fun _ h' => nth_error (cells h) r <> None /\ h' = wrote h r v
  | Spawn _ _ => fun u h' => u = threads h /\ h' = {| cells := cells h; threads := S (threads h) |}
  | Clock => fun _ h' => h' = h
  | CallEnded _ _ _ => fun _ h' => h' = h
  | Wrong _ _ => fun _ _ => False
  end.

(** ** An interpreter *)

(** An interpreter: its state; what an operation of a thread may give, with the state it leaves; and what a
    call by a thread runs, with the state once the call has begun. *)
Record interpreter := {
  state : Type;
  perform : forall X : Type, tid -> op X -> state -> X -> state -> Prop;
  call : tid -> string -> list val -> state -> prog val * state }.

Arguments perform _ {X} _ _ _ _ _.

(** The plain interpreter of the code `C`: an operation does what it does to the heap, and a call runs the
    body of the function called. *)
Definition plain (C : code) : interpreter := {|
  state := heap;
  perform := fun X _ o h x h' => does o h x h';
  call := fun _ f args h => (body_of C f args, h) |}.

(** ** The tracing interpreter *)

(** One thing a thread did. *)
Inductive event :=
  | Made (r : nat) (v : val)                         (* a cell made at `r`, holding `v` *)
  | WasRead (r : nat) (v : val)                      (* the cell at `r` read, holding `v` *)
  | Written (r : nat) (v : val)                      (* `v` written to the cell at `r` *)
  | Spawned (f : string) (args : list val) (u : tid) (* the thread `u` started, to call `f` *)
  | Timed (n : Z)                                    (* the time asked, which was `n` *)
  | Began (c : nat) (f : string) (args : list val)   (* the call numbered `c`, of `f`, begun *)
  | Ended (c : nat) (f : string) (v : val).          (* the call numbered `c`, of `f`, ended, giving `v` *)

(** What was done, in order, each with the thread that did it. *)
Definition history := list (tid * event).

(** The numbers of the calls a history has the beginning of, in order. *)
Definition begun (past : history) : list nat :=
  flat_map (fun te => match snd te with Began c _ _ => [c] | _ => [] end) past.

(** The numbers of the calls a history has the end of, in order. *)
Definition answered (past : history) : list nat :=
  flat_map (fun te => match snd te with Ended c _ _ => [c] | _ => [] end) past.

(** The event an operation is, with what it gave. *)
Definition event_of {X : Type} (o : op X) : X -> option event :=
  match o in op X return X -> option event with
  | NewCell v => fun r => Some (Made r v)
  | ReadCell r => fun v => Some (WasRead r v)
  | WriteCell r v => fun _ => Some (Written r v)
  | Spawn f args => fun u => Some (Spawned f args u)
  | Clock => fun n => Some (Timed n)
  | CallEnded c f v => fun _ => Some (Ended c f v)
  | Wrong _ _ => fun _ => None
  end.

(** What an operation of the thread `t` adds to the history. *)
Definition seen {X : Type} (t : tid) (o : op X) (x : X) : history :=
  match event_of o x with Some e => [(t, e)] | None => [] end.

(** The mark of the end of the call numbered `c`, of `f`, that gave `v`, then `v`. *)
Definition ended (c : nat) (f : string) (v : val) : prog val := Perform (CallEnded c f v) (fun _ => Done v).

(** The tracing interpreter over `I`: `I`'s state with a history. An operation may do what `I` says, and is
    added to the history in the same step. A call runs what `I` says and then the mark of its end. Its number
    is how many calls the history has the beginning of, and its beginning is added to the history. *)
Definition tracing (I : interpreter) : interpreter := {|
  state := (state I * history)%type;
  perform := fun X t o s x s' => perform I t o (fst s) x (fst s') /\ snd s' = snd s ++ seen t o x;
  call := fun t f args s =>
    let (p, σ) := call I t f args (fst s) in
    let c := List.length (begun (snd s)) in
    (and_then p (ended c f), (σ, snd s ++ [(t, Began c f args)])) |}.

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

(** `step I e σ e' σ' new`: the thread `e`, in the state `σ` under the interpreter `I`, may take one step to
    `e'`, leaving the state `σ'` and starting the threads `new`. A finished thread has no step, and neither
    has an operation the interpreter gives none. *)
Definition step (I : interpreter) (e : thread) (σ : state I) (e' : thread) (σ' : state I)
    (new : list thread) : Prop :=
  match e with
  | Finished _ _ => False
  | Running t p =>
      match p with
      | Done v => e' = Finished t v /\ σ' = σ /\ new = []
      | Perform o k => exists x, perform I t o σ x σ' /\ e' = Running t (k x) /\ new = started o x
      | Loop body s k => e' = Running t (unfold_loop body s k) /\ σ' = σ /\ new = []
      | Call f args k =>
          let (p', σ1) := call I t f args σ in e' = Running t (and_then p' k) /\ σ' = σ1 /\ new = []
      end
  end.

(** The threads there are, and the state. *)
Definition config (I : interpreter) : Type := (list thread * state I)%type.

(** One step of the machine: one of the threads steps, and the threads it starts come after the others. *)
Inductive moves (I : interpreter) : config I -> config I -> Prop :=
  | move before e after σ e' σ' new :
      step I e σ e' σ' new ->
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
  moves I ([e], σ) c' -> exists e' σ' new, step I e σ e' σ' new /\ c' = (e' :: new, σ').
Proof.
  intros M. inversion M as [before e0 after σ0 e' σ' new Hstep Hc Hc']. subst.
  destruct before as [| b before]; cbn in *.
  - injection Hc as -> ->. exists e', σ', new. auto.
  - injection Hc as _ Hc. destruct before; discriminate.
Qed.
