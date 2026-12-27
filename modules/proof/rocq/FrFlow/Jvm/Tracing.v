(** The tracing interpreter: any interpreter, with a history of what the threads did.

    `tracing I` is made of an interpreter `I` (`FrFlow.Jvm.Machine`). It keeps `I`'s state and a history: each
    operation a thread performed with what it gave, and the beginning and the end of each call, of a closure
    or of a definition from outside named by its label. It asks `I` what an operation may do and what a call
    runs, so it knows nothing of threads, of objects or of the code.

    - **An operation and its event are one step.** `perform` relates the new state of `I` and the longer
      history together, so the order of the history is the order in which the operations happened.
    - **The end of a call needs a mark.** The machine runs a call as what the call runs followed by the rest of
      the caller, joined by `and_then`, and `and_then (Done r) k` is `k r`: no step lies between the last step
      of what was called and the caller's next one. So `tracing I` runs, in place of the program `p` a call
      runs, `p` and then the operation `CallEnded c r`. Performing it is a step, recorded as the call's end.
    - **A call's number is in its mark.** The number of a call is how many calls the history has the beginning
      of. The mark carries it, so the end of the call is recorded with it, and no stack of calls is kept: the
      marks left in a thread's program are the calls the thread is in.
    - **Which calls are recorded is a parameter** (`recording traced I`). A call that is not recorded is run as
      part of the call that makes it: an execution of Scala code has no event for a class's initialiser run
      where an object is made, nor for an argument evaluated where it stands. `tracing I` records every call.

    That the machine with `tracing I` has the runs of the machine with `I` is `FrFlow.Jvm.Same`. *)

From Stdlib Require Import List String.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Import ListNotations.

Set Implicit Arguments.

Section Tracing.

  (** What is the program's: the closures it makes, and its data. *)
  Variables code obj : Type.

  (** One thing a thread did: an operation with what it gave; a call of the closure `f` with `arg` begun, as
      the call numbered `c`; a call of the definition from outside labelled `label` with `args` begun, as the
      call numbered `c`; the call numbered `c` ended with `r`. *)
  Inductive event :=
    | Performed (X : Type) (o : op code obj X) (x : X)
    | Began (c : nat) (f : code) (arg : val code obj)
    | BeganLabelled (c : nat) (label : string) (args : list (val code obj))
    | Returned (c : nat) (r : res code obj).

  (** The events in the order they happened, each with the thread that did it. *)
  Definition history : Type := list (tid * event).

  (** The numbers of the calls a history has the beginning of. *)
  Definition begun (past : history) : list nat :=
    flat_map (fun e => match snd e with Began c _ _ | BeganLabelled c _ _ => [c] | _ => [] end) past.

  (** The numbers of the calls a history has the end of. *)
  Definition answered (past : history) : list nat :=
    flat_map (fun e => match snd e with Returned c _ => [c] | _ => [] end) past.

  (** What an operation performed by the thread `t`, which gave `x`, adds to a history: the end of a call for
      its mark, and the operation with what it gave for any other. *)
  Definition seen {X : Type} (t : tid) (o : op code obj X) : X -> history :=
    match o in op _ _ X return X -> history with
    | CallEnded c r => fun _ => [(t, Returned c r)]
    | o' => fun x => [(t, Performed o' x)]
    end.

  (** The mark of the end of the call numbered `c`, that gave `r`, as a program: it performs the mark and ends
      with `r`. *)
  Definition ended (c : nat) (r : res code obj) : program code obj (res code obj) :=
    Perform (CallEnded c r) (fun _ => Done r).

  (** The interpreter `I`, with a history: an operation does what it does under `I` and is recorded; a call
      that is recorded (`traced f arg`) runs what it runs under `I` and then its mark, and its beginning is
      recorded with its number; a call that is not runs what it runs under `I`, with no mark and no event, as
      part of the call it is made in. A call of a definition from outside is recorded. *)
  Definition recording (traced : code -> val code obj -> bool) (I : interpreter code obj)
      : interpreter code obj := {|
    states := (states I * history)%type;
    perform := fun X t o s x s' => perform I t o (fst s) x (fst s') /\ snd s' = snd s ++ seen t o x;
    call := fun t f arg s =>
      if traced f arg then
        let c := List.length (begun (snd s)) in
        (and_then (fst (call I t f arg (fst s))) (ended c),
         (snd (call I t f arg (fst s)), snd s ++ [(t, Began c f arg)]))
      else (fst (call I t f arg (fst s)), (snd (call I t f arg (fst s)), snd s));
    labelled := fun t label args s =>
      let c := List.length (begun (snd s)) in
      match labelled I t label args (fst s) with
      | Some (p, σ) => Some (and_then p (ended c), (σ, snd s ++ [(t, BeganLabelled c label args)]))
      | None => None
      end |}.

  (** The tracing interpreter: every call is recorded. *)
  Definition tracing (I : interpreter code obj) : interpreter code obj := recording (fun _ _ => true) I.

  (** Under `I` the mark of a call's end has one outcome, which changes nothing. *)
  Definition skips_marks (I : interpreter code obj) : Prop :=
    forall t c r (σ : states I) x σ', perform I t (CallEnded c r) σ x σ' <-> σ' = σ.

  (** The plain interpreter skips marks. *)
  Lemma plain_skips_marks (program_of : code -> val code obj -> program code obj (res code obj))
      (library : string -> list (val code obj) -> option (program code obj (res code obj))) :
    skips_marks (plain program_of library).
  Proof. intros t c r σ x σ'. cbn. tauto. Qed.

End Tracing.

Arguments Began {code obj} c f arg.
Arguments BeganLabelled {code obj} c label args.
Arguments Returned {code obj} c r.
