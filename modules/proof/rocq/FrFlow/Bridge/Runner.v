(** A program run: steps of the machine, taken one after another.

    The machine (`Sound.machine`) says which steps a thread may take. Here one of them is chosen each time
    (`step_of`, with `Run.oprun` for an operation), and the threads take turns in a given order (`run_for`), so
    that a program can be run and what it gives be computed. Each step taken is a step of the machine
    (`step_of_steps`), so what a run comes to is what the machine reaches from where the run began
    (`run_for_reaches`, `execute_reaches`).

    This is used to run programs, in tests. No theorem about the code rests on it: `Conformance` is about
    every run of the machine. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms.
Require Import FrFlow.Bridge.Events FrFlow.Bridge.Sound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

#[local] Arguments ended {code obj} c r.
#[local] Arguments begun {code obj} past.

(** What a started thread does once what it was made to run has given `r`: it is not alive, and has given `r`. *)
Definition leaves (r : res) : program res := Perform ThreadExit (fun _ => Done r).

Section Runner.

  Variable known : classes.
  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).

  (** The machine. *)
  Local Abbreviation M := (machine known named).

  (** ** One step *)

  (** What a step of a thread comes to: the thread after it, the state and the history, and the threads it
      started; or the thread waits; or there is no step to take. *)
  Inductive taken :=
    | Took (e : running) (s : state * mhistory) (new : list running)
    | Waited
    | Refused (why : string).

  (** A call of a definition from outside that the library has a program for, begun: the thread goes on with
      that program, the mark of the call's end, and what follows the call. *)
  Definition named_step {X : Type} (t : tid) (o : op X) : (X -> program res) -> state * mhistory -> option taken :=
    match o in Machine.op _ _ X return (X -> program res) -> state * mhistory -> option taken with
    | ExtCall 0 label args => fun k s =>
        match named label args with
        | Some q =>
            let c := List.length (begun (snd s)) in
            Some (Took (Machine.Running t (and_then (and_then q (ended c)) k))
                       (fst s, snd s ++ [(t, BeganLabelled c label args)]) [])
        | None => None
        end
    | _ => fun _ _ => None
    end.

  (** One step of a thread. `next` is a number no thread and no object has. *)
  Definition step_of (next : nat) (e : running) (s : state * mhistory) : taken :=
    match e with
    | Machine.Ended _ _ => Refused "the thread has ended"
    | Machine.Running t p =>
        match p with
        | Done r => Took (Machine.Ended t r) s []
        | Loop body s0 k => Took (Machine.Running t (unfold_loop body s0 k)) s []
        | Call f arg k =>
            if traced f arg then
              let c := List.length (begun (snd s)) in
              Took (Machine.Running t (and_then (and_then (Conforms.run known f arg) (ended c)) k))
                   (fst s, snd s ++ [(t, Began c f arg)]) []
            else Took (Machine.Running t (and_then (Conforms.run known f arg) k)) s []
        | Perform o k =>
            match named_step t o k s with
            | Some tk => tk
            | None =>
                match oprun t next o (fst s) with
                | Did x σ' => Took (Machine.Running t (k x)) (σ', snd s ++ seen t o x) (started o x)
                | Waits => Waited
                | Cannot why => Refused why
                end
            end
        end
    end.

  (** A step taken is a step of the machine. *)
  Lemma step_of_steps (next : nat) (e : running) (s : state * mhistory) e' s' new :
    step_of next e s = Took e' s' new -> Machine.step M e s e' s' new.
  Proof.
    destruct s as [σ h]. destruct e as [t p | t r]; [| discriminate].
    destruct p as [r | X o k | S B body s0 k | f arg k]; cbn [step_of Machine.step].
    - intros [= <- <- <-]. auto.
    - destruct (named_step t o k (σ, h)) as [tk |] eqn:Nm.
      + intros ->. right. destruct o; try discriminate Nm. destruct r as [| r]; [| discriminate Nm].
        cbn in Nm |- *. destruct (named method args) as [q |]; [| discriminate Nm].
        injection Nm as <- <- <-. eexists. split; [reflexivity | split; reflexivity].
      + cbn [fst snd]. destruct (oprun t next o σ) as [x σ' | | why] eqn:Op; try discriminate.
        intros [= <- <- <-]. left. exists x. cbn. split; [| split; reflexivity].
        split; [exact (oprun_sound t next X o σ x σ' Op) | reflexivity].
    - intros [= <- <- <-]. auto.
    - cbn. destruct (traced f arg); intros [= <- <- <-]; auto.
  Qed.

  (** ** The threads *)

  (** The step of the thread at the place `i`: the threads and the state after it, and the next free number;
      or the thread waits; or there is no step. *)
  Inductive went :=
    | Went (c : Machine.config M) (next : nat)
    | Idle
    | Stuck (why : string).

  Definition move_at (next i : nat) (c : Machine.config M) : went :=
    match nth_error (fst c) i with
    | Some e =>
        match step_of next e (snd c) with
        | Took e' s' new => Went (firstn i (fst c) ++ e' :: skipn (S i) (fst c) ++ new, s') (S next)
        | Waited => Idle
        | Refused why => Stuck why
        end
    | None => Stuck "no such thread"
    end.

  (** A list is what is before a place, what is at it, and what is after. *)
  Lemma split_at {A : Type} (xs : list A) (n : nat) (x : A) :
    nth_error xs n = Some x -> xs = firstn n xs ++ x :: skipn (S n) xs.
  Proof.
    revert n. induction xs as [| y ys IH]; intros [| n] Hn; cbn in *; try discriminate.
    - injection Hn as <-. reflexivity.
    - f_equal. apply IH. exact Hn.
  Qed.

  (** It is a move of the machine. *)
  Lemma move_at_moves (next i : nat) (c c' : Machine.config M) (next' : nat) :
    move_at next i c = Went c' next' -> Machine.moves M c c'.
  Proof.
    unfold move_at. destruct c as [l s]. cbn [fst snd]. destruct (nth_error l i) as [e |] eqn:E; [| discriminate].
    destruct (step_of next e s) as [e' s' new | | why] eqn:St; try discriminate. intros [= <- _].
    rewrite (split_at l i e E) at 1. apply move. exact (step_of_steps next e s e' s' new St).
  Qed.

  (** Whether the thread at a place has ended. *)
  Definition ended_at (i : nat) (c : Machine.config M) : bool :=
    match nth_error (fst c) i with Some (Machine.Ended _ _) => true | _ => false end.

  (** A turn of the thread at the place `i`: its steps until the history is longer, the thread ends or it
      waits, and at most `patience` of them. `moved` says a step was taken. *)
  Fixpoint turn_at (patience : nat) (moved : bool) (next i : nat) (c : Machine.config M) : went :=
    match patience with
    | O => if moved then Went c next else Idle
    | S more =>
        match move_at next i c with
        | Went c' next' =>
            if Nat.ltb (List.length (snd (snd c))) (List.length (snd (snd c'))) || ended_at i c'
            then Went c' next' else turn_at more true next' i c'
        | Idle => if moved then Went c next else Idle
        | Stuck why => Stuck why
        end
    end.

  (** A run, then a run from where it leads, is a run. *)
  Lemma reaches_then (c c' c'' : Machine.config M) :
    Machine.reaches M c c' -> Machine.reaches M c' c'' -> Machine.reaches M c c''.
  Proof.
    intros R1 R2. induction R2 as [| c1 c2 c3 R2 IH Mo]; [exact R1 |].
    eapply reaches_step; [exact (IH R1) | exact Mo].
  Qed.

  (** A turn is steps of the machine. *)
  Lemma turn_at_reaches (patience : nat) (moved : bool) (next i : nat) (c c' : Machine.config M) (next' : nat) :
    turn_at patience moved next i c = Went c' next' -> Machine.reaches M c c'.
  Proof.
    revert moved next c. induction patience as [| more IH]; intros moved next c; cbn [turn_at].
    - destruct moved; [intros [= <- _]; apply reaches_refl | discriminate].
    - destruct (move_at next i c) as [c1 next1 | | why] eqn:Mv; try discriminate.
      + pose proof (move_at_moves next i c c1 next1 Mv) as Mo.
        destruct (Nat.ltb (List.length (snd (snd c))) (List.length (snd (snd c1))) || ended_at i c1).
        * intros [= <- _]. eapply reaches_step; [apply reaches_refl | exact Mo].
        * intros Ht. eapply reaches_first; [exact Mo | exact (IH _ _ _ Ht)].
      + destruct moved; [intros [= <- _]; apply reaches_refl | discriminate].
  Qed.

  (** How many steps with no event a turn takes at most. *)
  Definition patience : nat := 1000.

  (** The threads that have not ended, each with its place. *)
  Fixpoint alive (l : list running) (i : nat) : list (nat * tid) :=
    match l with
    | [] => []
    | Machine.Running t _ :: rest => (i, t) :: alive rest (S i)
    | Machine.Ended _ _ :: rest => alive rest (S i)
    end.

  (** What each thread that has ended gave. *)
  Fixpoint gave (l : list running) : list (tid * res) :=
    match l with
    | [] => []
    | Machine.Ended t r :: rest => (t, r) :: gave rest
    | _ :: rest => gave rest
    end.

  (** Which thread a turn tries first. *)
  Variable order : nat -> nat.

  (** Turns one after another, at most `fuel` of them: how the run ended, and what it came to. `idle` counts
      the threads tried since the last turn taken. *)
  Fixpoint run_for (fuel : nat) (c : Machine.config M) (next turn_ idle : nat) : verdict * Machine.config M :=
    let events := List.length (snd (snd c)) in
    match fuel with
    | O => (Unfinished (gave (fst c)), c)
    | S fuel' =>
        match alive (fst c) 0 with
        | [] => (Finished (gave (fst c)) events, c)
        | live =>
            let n := List.length live in
            if Nat.leb n idle then (Deadlock (map snd live) (gave (fst c)) events, c) else
            match nth_error live (Nat.modulo (order turn_ + idle) n) with
            | Some (i, t) =>
                match turn_at patience false next i c with
                | Went c' next' => run_for fuel' c' next' (S turn_) 0
                | Idle => run_for fuel' c next turn_ (S idle)
                | Stuck why => (Stopped why t events, c)
                end
            | None => (Unfinished (gave (fst c)), c)
            end
        end
    end.

  (** What a run comes to, the machine reaches. *)
  Theorem run_for_reaches (fuel : nat) (c : Machine.config M) (next turn_ idle : nat) :
    Machine.reaches M c (snd (run_for fuel c next turn_ idle)).
  Proof.
    revert c next turn_ idle. induction fuel as [| fuel IH]; intros c next turn_ idle; cbn [run_for].
    - apply reaches_refl.
    - destruct (alive (fst c) 0) as [| a live]; [apply reaches_refl |].
      destruct (Nat.leb (List.length (a :: live)) idle); [apply reaches_refl |].
      destruct (nth_error (a :: live) (Nat.modulo (order turn_ + idle) (List.length (a :: live)))) as [[i t] |];
        [| apply reaches_refl].
      destruct (turn_at patience false next i c) as [c' next' | | why] eqn:Tn; [| apply IH | apply reaches_refl].
      apply (reaches_then c c'); [exact (turn_at_reaches _ _ _ _ _ _ _ Tn) | apply IH].
  Qed.

End Runner.

(** ** A program, started *)

Section Start.

  Variable T : table.
  Variable known : classes.
  Variable named : string -> list val -> option (program res).

  (** Where a program starts: its first thread, to do what `Run.first_thread` does and then end, in the state
      a program starts in, with no history. *)
  Definition start (main : sym) : Machine.config (machine known named) :=
    ([Machine.Running first (and_then (Run.first_thread T main) leaves)], (state0 T (Method main), [])).

  (** The program run from `main`, for at most `fuel` turns, the threads taking turns as `order` says. *)
  Definition execute (order : nat -> nat) (fuel : nat) (main : sym) : verdict * Machine.config (machine known named) :=
    run_for known named order fuel (start main) (S (List.length (stateful_modules T))) 0 0.

  (** What it comes to, the machine reaches from where the program starts. *)
  Theorem execute_reaches (order : nat -> nat) (fuel : nat) (main : sym) :
    Machine.reaches (machine known named) (start main) (snd (execute order fuel main)).
  Proof. apply run_for_reaches. Qed.

End Start.
