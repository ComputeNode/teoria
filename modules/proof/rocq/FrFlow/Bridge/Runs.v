(** What runs the code takes only steps of the machine.

    `Observed.run_observed` runs the threads in turn and gives the events of the run. Here it is proven that
    every turn it takes is steps of the machine (`Machine.step`) run with the tracing interpreter
    (`Tracing.tracing`) of the plain one, taken among the other threads (`turn_runs`, `first_turn_runs`,
    `turn_of_runs`). So the threads and the state a run comes to are ones the machine reaches from those it
    began with (`observed_runs`), and a program started by `Observed.execute` is a run of the machine from its
    first thread in the state a program starts in (`execute_runs`). What the verdict tells that the ended
    threads gave is what the threads reached gave (`told`).

    The number of calls begun that `run_observed` keeps is the number of calls the machine's history has the
    beginning of.

    It does not say that the events given are an execution of the code: that is `Executed`. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames FrFlow.Bridge.Observed.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** What the verdict of a run tells of the threads `seats`: what it says the ended threads gave is what those
    of `seats` that ended gave. A run that was stopped tells nothing of them. *)
Definition told (v : verdict) (seats : list seat) : Prop :=
  match v with
  | Finished gave _ | Deadlock _ gave _ | Unfinished gave => gave = gave_seats seats
  | Stopped _ _ _ => True
  end.

(** A list is what is before a place, what is at it, and what is after. *)
Lemma split_at {A : Type} (xs : list A) (n : nat) {x : A} :
  nth_error xs n = Some x -> xs = firstn n xs ++ x :: skipn (S n) xs.
Proof.
  revert n. induction xs as [| y ys IH]; intros [| n] H; cbn in *; try discriminate.
  - injection H as <-. reflexivity.
  - f_equal. apply IH, H.
Qed.

Section Runs.

  Variable T : table.
  Variable known : classes.

  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).

  (** What a call runs: the program the code has for it (`Conforms.run`). *)
  Local Abbreviation run := (Conforms.run known).

  (** The plain interpreter of the code with the library. The machine is run with the tracing one made of it. *)
  Local Abbreviation I := (Machine.plain run named).

  (** ** Steps of one thread among the others *)

  (** `goes e s e' s' new`: among any other threads, the machine comes from the thread `e` in the state `s` to
      the thread `e'` in the state `s'`, with the threads `new` started after the others. *)
  Definition goes (e : running) (s : states (tracing I)) (e' : running) (s' : states (tracing I))
      (new : list running) : Prop :=
    forall before after : list running,
      Machine.reaches (tracing I) (before ++ e :: after, s) (before ++ e' :: after ++ new, s').

  (** A thread that takes no step is where it was, and no thread is started. *)
  Lemma goes_refl (e : running) (s : states (tracing I)) : goes e s e s [].
  Proof. intros before after. rewrite app_nil_r. apply Machine.reaches_refl. Qed.

  (** One step of a thread is a move of the machine among the other threads. *)
  Lemma goes_step (e : running) (s : states (tracing I)) (e' : running) (s' : states (tracing I))
      (new : list running) :
    Machine.step (tracing I) e s e' s' new -> goes e s e' s' new.
  Proof.
    intros S before after. eapply Machine.reaches_step; [apply Machine.reaches_refl |].
    exact (Machine.move (tracing I) before e after s e' s' new S).
  Qed.

  (** Steps that start no thread, and then more steps of the thread, are steps of the thread. *)
  Lemma goes_then (e : running) (s : states (tracing I)) (e1 : running) (s1 : states (tracing I))
      (e' : running) (s' : states (tracing I)) (new : list running) :
    goes e s e1 s1 [] -> goes e1 s1 e' s' new -> goes e s e' s' new.
  Proof.
    intros A B before after. eapply Machine.reaches_then; [| apply B].
    specialize (A before after). rewrite app_nil_r in A. exact A.
  Qed.

  (** ** The machine's steps, one for each case of a turn *)

  (** A history with the event of an operation after it has the beginnings of the same calls. *)
  Lemma begun_seen {X : Type} (t : tid) (o : op X) (x : X) (past : history code obj) :
    begun (past ++ seen t o x) = begun past.
  Proof. rewrite (begun_app code obj). destruct o; cbn; apply app_nil_r. Qed.

  (** A turn of a loop is a step: the loop unfolded once, the state and the history as they were. *)
  Lemma loop_step {S B : Type} (body : S -> program (S + B)) (s0 : S) (k : B -> program res) (t : tid)
      (σ : state) (past : history code obj) :
    Machine.step (tracing I) (Machine.Running t (Loop body s0 k)) (σ, past)
      (Machine.Running t (unfold_loop body s0 k)) (σ, past) [].
  Proof. repeat split. Qed.

  (** A program that is done is a step: the thread has ended with what the program gave. *)
  Lemma done_step (r : res) (t : tid) (σ : state) (past : history code obj) :
    Machine.step (tracing I) (Machine.Running t (Done r)) (σ, past) (Machine.Ended t r) (σ, past) [].
  Proof. repeat split. Qed.

  (** A call of a closure is a step: the thread goes on with the call begun, numbered by how many calls the
      history has the beginning of, and the history has the beginning of this one more. *)
  Lemma call_step (c : code) (arg : val) (k : res -> program res) (t : tid) (σ : state)
      (past : history code obj) :
    Machine.step (tracing I) (Machine.Running t (Call c arg k)) (σ, past)
      (Machine.Running t (begun_call known (List.length (begun past)) c arg k))
      (σ, past ++ [(t, Began (List.length (begun past)) c arg)]) [].
  Proof. repeat split. Qed.

  (** The history after a call began has the beginning of one more call. *)
  Lemma begun_called {count : nat} (t : tid) (c : code) (arg : val) (past : history code obj) :
    count = List.length (begun past) ->
    S count = List.length (begun (past ++ [(t, Began (List.length (begun past)) c arg)])).
  Proof. intros ->. rewrite (begun_app code obj), length_app. cbn. lia. Qed.

  (** The mark of a call's end is a step: the state is as it was, and the history has the end of the call. *)
  Lemma mark_step {X : Type} (o : op X) (k : X -> program res) {c : nat} {x : res} {rest : program res}
      (t : tid) (σ : state) (past : history code obj) :
    mark_of o k = Some (c, x, rest) ->
    Machine.step (tracing I) (Machine.Running t (Perform o k)) (σ, past) (Machine.Running t rest)
      (σ, past ++ [(t, Tracing.Returned c x)]) [].
  Proof.
    destruct o; try discriminate. cbn [mark_of]. intros E. injection E as <- <- <-.
    left. exists tt. repeat split.
  Qed.

  (** A call named by its label, for which the library has a program, is a step: the thread goes on with that
      program, the call's mark and what follows; the history has the beginning of the call. *)
  Lemma labelled_step {X : Type} (o : op X) (k : X -> program res) {label : string} {args : list val}
      {k' : res -> program res} {lp : program res} (t : tid) (σ : state) (past : history code obj) :
    labelled_call o k = Some (label, args, k') -> named label args = Some lp ->
    Machine.step (tracing I) (Machine.Running t (Perform o k)) (σ, past)
      (Machine.Running t (and_then (and_then lp (ended (List.length (begun past)))) k'))
      (σ, past ++ [(t, BeganLabelled (List.length (begun past)) label args)]) [].
  Proof.
    destruct o; try discriminate. destruct r; [| discriminate]. cbn [labelled_call]. intros E Hn.
    injection E as <- <- <-. right. cbn. rewrite Hn. cbn. eexists. repeat split.
  Qed.

  (** An operation the run does is a step: what `oprun` does is something the machine allows, and the history
      has the operation with what it gave. *)
  Lemma op_step {X : Type} (o : op X) (k : X -> program res) (t : tid) (next : nat) (σ : state) {σ' : state} {x : X}
      (past : history code obj) :
    oprun t next o σ = Did x σ' ->
    Machine.step (tracing I) (Machine.Running t (Perform o k)) (σ, past) (Machine.Running t (k x))
      (σ', past ++ seen t o x) (Machine.started o x).
  Proof.
    intros H. left. exists x. split; [| split; reflexivity].
    split; [exact (oprun_sound t next X o σ x σ' H) | reflexivity].
  Qed.

  (** The threads the machine starts at an operation are those of the seats the run starts at it. *)
  Lemma started_same {X : Type} (o : op X) (t : tid) (next : nat) (σ : state) {σ' : state} {x : X} :
    oprun t next o σ = Did x σ' -> Machine.started o x = map thread_of (started_seats σ o).
  Proof.
    intros H. destruct o; try reflexivity. cbn in H |- *.
    destruct (s_th σ u) as [[c [] i] |]; injection H as <- <-; reflexivity.
  Qed.

  (** Where a thread has just ended, its operation started no thread, and nothing is left of its program. *)
  Lemma gave_at_exit_ended {X : Type} (calls : list (nat * call)) (o : op X) (x : X) (rest : program res)
      (r : res) :
    gave_at_exit calls o rest = Some r -> Machine.started o x = [] /\ rest = Done r.
  Proof.
    unfold gave_at_exit. destruct calls; [| discriminate]. destruct o; try discriminate. cbn [is_exit].
    destruct rest; try discriminate. intros E. injection E as <-. split; reflexivity.
  Qed.

  (** The operation a thread begins by is a step: it gives what the thread was made to run; the state is as it
      was, and the history has the beginnings of the same calls. *)
  Lemma body_step {X : Type} (o : op X) (k : X -> program res) {k' : code -> program res} (t : tid)
      (σ : state) {th : Machine.thread code} (past : history code obj) :
    body_then o k = Some k' -> s_th σ t = Some th ->
    exists past',
      Machine.step (tracing I) (Machine.Running t (Perform o k)) (σ, past) (Machine.Running t (k' (t_code th)))
        (σ, past') [] /\
      begun past' = begun past.
  Proof.
    destruct o; try discriminate. cbn [body_then]. intros E Hth. injection E as <-.
    exists (past ++ seen t ThreadBody (t_code th)). split; [| apply begun_seen].
    apply (op_step ThreadBody k t 0 σ past). cbn. rewrite Hth. reflexivity.
  Qed.

  (** ** A turn that was taken *)

  (** A checked turn that was taken is the turn checked. *)
  Lemma checked_taken (ok : bool) (why : string) (s : turned) s' σ count refs new e :
    checked ok why s = Turned s' σ count refs new e -> s = Turned s' σ count refs new e.
  Proof. destruct ok; cbn; [auto | discriminate]. Qed.

  (** A call made that was a turn: the thread goes on with the program given, in the state as it was, with the
      count given, and no thread is started. *)
  Lemma pushed_taken w σ refs t a calls number count kd p m shown s' σ' count' refs' new e :
    pushed w σ refs t a calls number count kd p m shown = Turned s' σ' count' refs' new e ->
    s' = Going t p ((number, CallOf w kd) :: calls) /\ σ' = σ /\ count' = count /\ new = [].
  Proof.
    unfold pushed. intros H. apply checked_taken in H. injection H as <- <- <- _ <- _. repeat split.
  Qed.

  (** A call of a method that was a turn, where the thread has begun the call: the thread is where it is, or
      has taken the one step that begins the call of the function the method is taken as. *)
  Lemma method_called_goes w σ refs t a calls count p s on args s' σ' count' refs' new e
      (past : history code obj) :
    S count = List.length (begun past) ->
    method_called T known w σ refs t a calls count p s on args = Turned s' σ' count' refs' new e ->
    exists past',
      goes (Machine.Running t p) (σ, past) (thread_of s') (σ', past') (map thread_of new) /\
      count' = List.length (begun past').
  Proof.
    unfold method_called. intros Hc H. apply checked_taken in H.
    destruct (method_act known s on args).
    - apply pushed_taken in H as (-> & -> & -> & ->). exists past. split; [apply goes_refl | exact Hc].
    - destruct p as [r | X o k | S0 B body s0 k | c0 arg k]; try discriminate H. cbn [call_begun] in H.
      apply pushed_taken in H as (-> & -> & -> & ->). rewrite Hc.
      eexists. split; [apply goes_step; apply call_step |]. apply begun_called. reflexivity.
  Qed.

  (** ** A turn *)

  (** A turn of a thread is steps of that thread, and the count it gives is the number of calls the history
      then has the beginning of. *)
  Lemma turn_goes (fuel : nat) :
    forall w next σ count refs0 t p calls s' σ' count' refs' new e (past : history code obj),
      count = List.length (begun past) ->
      turn T known named fuel w next σ count refs0 t p calls = Turned s' σ' count' refs' new e ->
      exists past',
        goes (Machine.Running t p) (σ, past) (thread_of s') (σ', past') (map thread_of new) /\
        count' = List.length (begun past').
  Proof.
    induction fuel as [| fuel IH];
      intros w next σ count refs0 t p calls s' σ' count' refs' new e past Hc H; [discriminate H |].
    cbn [turn] in H.
    destruct p as [r | X o k | S0 B body s0 k | c arg k].
    - discriminate H.
    - (* an operation *)
      destruct (mark_of o k) as [[[c x] rest] |] eqn:Hmark.
      + (* the mark of a call's end *)
        pose proof (mark_step o k t σ past Hmark) as Hstep.
        assert (count = List.length (begun (past ++ [(t, Tracing.Returned c x)]))) as Hb.
        { rewrite (begun_app code obj). cbn. rewrite app_nil_r. exact Hc. }
        assert (turn T known named fuel w next σ count refs0 t rest calls = Turned s' σ' count' refs' new e ->
                exists past',
                  goes (Machine.Running t (Perform o k)) (σ, past) (thread_of s') (σ', past')
                    (map thread_of new) /\
                  count' = List.length (begun past')) as Quiet.
        { intros H'. destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb H') as (past' & G & E).
          exists past'. split; [| exact E]. eapply goes_then; [apply goes_step; exact Hstep | exact G]. }
        destruct calls as [| [n answered] under]; [exact (Quiet H) |].
        destruct (Nat.eqb c n); [| exact (Quiet H)].
        apply checked_taken in H. apply checked_taken in H. injection H as <- <- <- _ <- _.
        eexists. split; [apply goes_step; exact Hstep | exact Hb].
      + destruct (labelled_call o k) as [[[label args] k'] |] eqn:L.
        * (* a call named by its label *)
          destruct (named label args) as [lp |] eqn:Hn; [| discriminate H].
          apply checked_taken in H. apply pushed_taken in H as (-> & -> & -> & ->). subst count.
          eexists. split; [apply goes_step; exact (labelled_step o k t σ past L Hn) |].
          rewrite (begun_app code obj), length_app. cbn. lia.
        * (* an operation of the machine *)
          destruct (orb _ _); [| discriminate H].
          destruct (oprun t next o σ) as [x σ1 | |] eqn:Hop; try discriminate H.
          pose proof (op_step o k t next σ past Hop) as Hstep.
          assert (count = List.length (begun (past ++ seen t o x))) as Hb by (rewrite begun_seen; exact Hc).
          destruct (gave_at_exit calls o (k x)) as [r |] eqn:G.
          -- apply checked_taken in H. injection H as <- <- <- _ <- _.
             apply (gave_at_exit_ended calls o x) in G as (Hnew & Hk). rewrite Hnew, Hk in Hstep.
             eexists. split; [| exact Hb].
             eapply goes_then; [apply goes_step; exact Hstep | apply goes_step; apply done_step].
          -- do 3 apply checked_taken in H. injection H as <- <- <- _ <- _.
             rewrite (started_same o t next σ Hop) in Hstep.
             eexists. split; [apply goes_step; exact Hstep | exact Hb].
    - (* a turn of a loop *)
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc H) as (past' & G & E).
      exists past'. split; [| exact E]. eapply goes_then; [apply goes_step; apply loop_step | exact G].
    - (* a call of a closure *)
      pose proof (begun_called t c arg past Hc) as Hb.
      set (past1 := past ++ [(t, Began (List.length (begun past)) c arg)]) in *.
      set (p' := begun_call known count c arg k) in *.
      assert (Machine.step (tracing I) (Machine.Running t (Call c arg k)) (σ, past) (Machine.Running t p')
                (σ, past1) []) as Hstep by (subst p' count; apply call_step).
      assert (forall G : turned, G = Turned s' σ' count' refs' new e ->
                (exists past',
                   goes (Machine.Running t p') (σ, past1) (thread_of s') (σ', past') (map thread_of new) /\
                   count' = List.length (begun past')) ->
                exists past',
                  goes (Machine.Running t (Call c arg k)) (σ, past) (thread_of s') (σ', past')
                    (map thread_of new) /\
                  count' = List.length (begun past')) as After.
      { intros _ _ (past' & G & E). exists past'. split; [| exact E].
        eapply goes_then; [apply goes_step; exact Hstep | exact G]. }
      apply (After _ H). clear After.
      assert (turn T known named fuel w next σ (S count) refs0 t p' calls = Turned s' σ' count' refs' new e ->
              exists past',
                goes (Machine.Running t p') (σ, past1) (thread_of s') (σ', past') (map thread_of new) /\
                count' = List.length (begun past')) as Quiet.
      { intros H'. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb H'). }
      assert (forall ok why kd m shown,
                checked ok why
                  (pushed w σ (extend refs0 [VTid t]) t (name_of (extend refs0 [VTid t]) (VTid t)) calls count
                     (S count) kd p' m shown) = Turned s' σ' count' refs' new e ->
                exists past',
                  goes (Machine.Running t p') (σ, past1) (thread_of s') (σ', past') (map thread_of new) /\
                  count' = List.length (begun past')) as Made.
      { intros ok why kd m shown H'. apply checked_taken in H'.
        apply pushed_taken in H' as (-> & -> & -> & ->). exists past1. split; [apply goes_refl | exact Hb]. }
      destruct c as [d sc group | b sc | s | s on | cls].
      + exact (Made _ _ _ _ _ H).
      + destruct arg as [| | | | | | vs]; try exact (Made _ _ _ _ _ H).
        destruct vs as [| v vs]; [exact (Quiet H) | exact (Made _ _ _ _ _ H)].
      + destruct arg as [| | | | | | vs]; try discriminate H. destruct vs as [| on args]; [discriminate H |].
        exact (method_called_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ past1 Hb H).
      + destruct arg as [| | | | | | vs]; discriminate H.
      + apply Quiet. destruct arg as [| | | | | | vs]; exact H.
  Qed.

  (** A turn of a thread is steps of the machine with the tracing interpreter, among the other threads. *)
  Lemma turn_runs (fuel : nat) :
    forall w next σ count refs0 t p calls s' σ' count' refs' new e (past : history code obj) before after,
      count = List.length (begun past) ->
      turn T known named fuel w next σ count refs0 t p calls = Turned s' σ' count' refs' new e ->
      exists past',
        Machine.reaches (tracing I) (before ++ Machine.Running t p :: after, (σ, past))
          (before ++ thread_of s' :: after ++ map thread_of new, (σ', past')) /\
        count' = List.length (begun past').
  Proof.
    intros w next σ count refs0 t p calls s' σ' count' refs' new e past before after Hc H.
    destruct (turn_goes fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ past Hc H) as (past' & G & E).
    exists past'. split; [exact (G before after) | exact E].
  Qed.

  #[local] Opaque patience.

  (** The first turn of a started thread is steps of that thread: it reads what it was made to run, and then
      as any turn. *)
  Lemma first_turn_goes :
    forall w next σ count refs0 t p s' σ' count' refs' new e (past : history code obj),
      count = List.length (begun past) ->
      first_turn T known named w next σ count refs0 t p = Turned s' σ' count' refs' new e ->
      exists past',
        goes (Machine.Running t p) (σ, past) (thread_of s') (σ', past') (map thread_of new) /\
        count' = List.length (begun past').
  Proof.
    intros w next σ count refs0 t p s' σ' count' refs' new e past Hc H. unfold first_turn in H.
    destruct p as [r | X o k | S0 B body s0 k | c arg k]; try discriminate H.
    destruct (body_then o k) as [k' |] eqn:Hbody; [| discriminate H].
    destruct (s_th σ t) as [th |] eqn:Hth; [| discriminate H].
    destruct (body_step o k t σ past Hbody Hth) as (past0 & Hstep & Hsame).
    assert (count = List.length (begun past0)) as Hc0 by (rewrite Hsame; exact Hc).
    remember (k' (t_code th)) as p1 eqn:E1.
    assert (turn T known named patience w next σ count refs0 t p1 [] = Turned s' σ' count' refs' new e ->
            exists past',
              goes (Machine.Running t (Perform o k)) (σ, past) (thread_of s') (σ', past') (map thread_of new) /\
              count' = List.length (begun past')) as Turn.
    { intros H'. destruct (turn_goes patience _ _ _ _ _ _ _ _ _ _ _ _ _ _ past0 Hc0 H') as (past' & G & E).
      exists past'. split; [| exact E]. eapply goes_then; [apply goes_step; exact Hstep | exact G]. }
    destruct p1 as [r | X1 o1 k1 | S0 B body s0 k1 | c arg k1]; [exact (Turn H) .. |].
    destruct c as [d sc group | b sc | s | s on | cls];
      [exact (Turn H) | exact (Turn H) | exact (Turn H) | | exact (Turn H)].
    assert (Machine.step (tracing I) (Machine.Running t (Call (Bound s on) arg k1)) (σ, past0)
              (Machine.Running t (begun_call known count (Bound s on) arg k1))
              (σ, past0 ++ [(t, Began (List.length (begun past0)) (Bound s on) arg)]) []) as Hcall
      by (rewrite Hc0; apply call_step).
    destruct (method_called_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (begun_called t (Bound s on) arg past0 Hc0) H) as (past' & G & E).
    exists past'. split; [| exact E].
    eapply goes_then; [apply goes_step; exact Hstep |].
    eapply goes_then; [apply goes_step; exact Hcall | exact G].
  Qed.

  (** The first turn of a started thread is steps of the machine with the tracing interpreter, among the other
      threads. *)
  Lemma first_turn_runs :
    forall w next σ count refs0 t p s' σ' count' refs' new e (past : history code obj) before after,
      count = List.length (begun past) ->
      first_turn T known named w next σ count refs0 t p = Turned s' σ' count' refs' new e ->
      exists past',
        Machine.reaches (tracing I) (before ++ Machine.Running t p :: after, (σ, past))
          (before ++ thread_of s' :: after ++ map thread_of new, (σ', past')) /\
        count' = List.length (begun past').
  Proof.
    intros w next σ count refs0 t p s' σ' count' refs' new e past before after Hc H.
    destruct (first_turn_goes _ _ _ _ _ _ _ _ _ _ _ _ _ past Hc H) as (past' & G & E).
    exists past'. split; [exact (G before after) | exact E].
  Qed.

  (** A turn of a seat is steps of the machine with the tracing interpreter, among the other threads. *)
  Lemma turn_of_runs :
    forall w next σ count refs s s' σ' count' refs' new e (past : history code obj) before after,
      count = List.length (begun past) ->
      turn_of T known named w next σ count refs s = Turned s' σ' count' refs' new e ->
      exists past',
        Machine.reaches (tracing I) (before ++ thread_of s :: after, (σ, past))
          (before ++ thread_of s' :: after ++ map thread_of new, (σ', past')) /\
        count' = List.length (begun past').
  Proof.
    intros w next σ count refs s s' σ' count' refs' new e past before after Hc H. unfold turn_of in H.
    destruct s as [t p | t p calls | t r].
    - exact (first_turn_runs _ _ _ _ _ _ _ _ _ _ _ _ _ past before after Hc H).
    - exact (turn_runs patience _ _ _ _ _ _ _ _ _ _ _ _ _ _ past before after Hc H).
    - discriminate H.
  Qed.

  (** ** A run *)

  (** A run by `run_observed` is a run of the machine with the tracing interpreter: the threads and the state
      it comes to are reached from those it began with, and its verdict tells what those threads gave. *)
  Theorem observed_runs (order : nat -> nat) (fuel : nat) :
    forall seats σ count refs next turn_ idle events (past : history code obj) v es R',
      count = List.length (begun past) ->
      run_observed T known named order fuel seats σ count refs next turn_ idle events = (v, es, R') ->
      exists seats' (σ' : state) past',
        Machine.reaches (tracing I) (map thread_of seats, (σ, past)) (map thread_of seats', (σ', past')) /\
        told v seats'.
  Proof.
    induction fuel as [| fuel IH]; intros seats σ count refs next turn_ idle events past v es R' Hc H.
    - cbn [run_observed] in H. injection H as <- _ _.
      exists seats, σ, past. split; [apply Machine.reaches_refl | reflexivity].
    - assert (forall v0 (es0 : list Event) (R0 : list (Z * val)),
                (v0, es0, R0) = (v, es, R') -> told v0 seats ->
                exists seats' (σ' : state) past',
                  Machine.reaches (tracing I) (map thread_of seats, (σ, past)) (map thread_of seats', (σ', past')) /\
                  told v seats') as Over.
      { intros v0 es0 R0 E Ht. injection E as <- _ _.
        exists seats, σ, past. split; [apply Machine.reaches_refl | exact Ht]. }
      cbn [run_observed] in H.
      destruct (alive_seats seats 0) as [| a alive] eqn:A; [exact (Over _ _ _ H eq_refl) |].
      destruct (Nat.leb _ idle); [exact (Over _ _ _ H eq_refl) |].
      destruct (nth_error (a :: alive) _) as [[i t] |]; [| exact (Over _ _ _ H eq_refl)].
      destruct (nth_error seats i) as [s |] eqn:Hs; [| exact (Over _ _ _ H eq_refl)].
      destruct (turn_of T known named _ next σ count refs s) as [s1 σ1 count1 refs1 new e | | why] eqn:Ht.
      + destruct (turn_of_runs _ _ _ _ _ _ _ _ _ _ _ _ past (map thread_of (firstn i seats))
                    (map thread_of (skipn (S i) seats)) Hc Ht) as (past1 & R1 & Hc1).
        destruct (IH _ _ _ _ _ _ _ _ past1 _ _ _ Hc1 H) as (seats' & σ' & past' & R2 & Htold).
        exists seats', σ', past'. split; [| exact Htold].
        rewrite map_app in R2. cbn [map] in R2. rewrite map_app in R2.
        eapply Machine.reaches_then; [| exact R2].
        rewrite (split_at seats i Hs) at 1. rewrite map_app. exact R1.
      + exact (IH _ _ _ _ _ _ _ _ past _ _ _ Hc H).
      + exact (Over _ _ _ H Logic.I).
  Qed.

End Runs.

(** A program run by `execute` is a run of the machine with the tracing interpreter, from the first thread in
    the state a program starts in, with no history; and its verdict tells what the threads it comes to gave. *)
Theorem execute_runs (T : table) (known : classes) (named : string -> list val -> option (program res))
    (order : nat -> nat) (fuel : nat) (main : sym) v es R' :
  execute T known named order fuel main = (v, es, R') ->
  exists seats' (σ' : state) past',
    Machine.reaches (tracing (Machine.plain (Conforms.run known) named))
      ([Machine.Running first (and_then (Run.first_thread T main) leaves)], (state0 T (Method main), []))
      (map thread_of seats', (σ', past')) /\
    told v seats'.
Proof.
  unfold execute. intros H.
  exact (observed_runs T known named order fuel _ _ _ _ _ _ _ _ (@nil (tid * event code obj)) _ _ _ eq_refl H).
Qed.
