(** A traced run is a plain run with a history.

    For an interpreter `I` under which the mark of a call's end does nothing (`skips_marks I`), the machine
    with `tracing I` and the machine with `I` do the same, for any number of threads in any order:

    - `traced_run_is_run`: every run with `tracing I` is a run with `I`, once the history and the marks are
      left out.
    - `run_has_trace`: every run with `I` is a run with `tracing I`, which keeps a history of it.

    So what is proven of the machine with `I` holds of the one with `tracing I`, and a history the machine
    with `tracing I` can show is the history of a run with `I`. *)

From Stdlib Require Import List String.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing.
Import ListNotations.

Set Implicit Arguments.

Section Same.

  (** What is the program's: the closures it makes, and its data. *)
  Variables code obj : Type.

  (** What each call named by its label alone runs. *)
  Variable named : string -> list (val code obj) -> option (program code obj (res code obj)).

  (** The machine's programs, results, threads and interpreters, over this code and data. *)
  Let program := program code obj.
  Let res := res code obj.
  Let running := running code obj.
  Let interpreter := interpreter code obj.

  (** ** A program with marks put in *)

  (** `marked pT p`: the program `pT` is the program `p` with marks of calls' ends put in, anywhere outside
      the bodies of its loops. *)
  Inductive marked {A : Type} : program A -> program A -> Prop :=
    | marked_done a : marked (Done a) (Done a)
    | marked_perform X (o : op code obj X) kT k :
        (forall x, marked (kT x) (k x)) -> marked (Perform o kT) (Perform o k)
    | marked_loop S B (body : S -> program (S + B)) s kT k :
        (forall b, marked (kT b) (k b)) -> marked (Loop body s kT) (Loop body s k)
    | marked_call f arg kT k :
        (forall r, marked (kT r) (k r)) -> marked (Call f arg kT) (Call f arg k)
    | marked_mark c f r kT p :
        marked (kT tt) p -> marked (Perform (CallEnded c f r) kT) p.

  (** A program is itself with no mark put in. *)
  Lemma marked_refl {A : Type} (p : program A) : marked p p.
  Proof. induction p; constructor; auto. Qed.

  (** One marked program and then another, is the two plain ones with marks put in. *)
  Lemma marked_and_then {A B : Type} (pT p : program A) (fT f : A -> program B) :
    marked pT p -> (forall a, marked (fT a) (f a)) -> marked (and_then pT fT) (and_then p f).
  Proof. intros M Hf. induction M; cbn; try (constructor; auto). apply Hf. Qed.

  (** A turn of a loop that marked code follows, is the turn of the plain loop with marks put in. *)
  Lemma marked_turn {A S B : Type} (body : S -> program (S + B)) (s : S) (kT k : B -> program A) :
    (forall b, marked (kT b) (k b)) -> marked (unfold_loop body s kT) (unfold_loop body s k).
  Proof.
    intros Hk. apply marked_and_then; [apply marked_refl |].
    intros [s' | b]; cbn; [apply marked_loop |]; auto.
  Qed.

  (** What a traced call runs, and then marked code, is what the plain call runs and then the plain code,
      with marks put in. *)
  Lemma marked_called {A : Type} (c : nat) (f : code) (p : program res) (kT k : res -> program A) :
    (forall r, marked (kT r) (k r)) -> marked (and_then (and_then p (ended c f)) kT) (and_then p k).
  Proof.
    intros Hk. rewrite and_then_assoc. apply marked_and_then; [apply marked_refl |].
    intros r. cbn. apply marked_mark. apply Hk.
  Qed.

  (** ** Threads and machines that match *)

  (** A traced thread matches a plain one: the same thread, running the plain one's program with marks put
      in, or ended with the same result. *)
  Inductive related_thread : running -> running -> Prop :=
    | related_running t pT p : marked pT p -> related_thread (Running t pT) (Running t p)
    | related_ended t r : related_thread (Ended t r) (Ended t r).

  (** A thread matches itself. *)
  Lemma related_refl (e : running) : related_thread e e.
  Proof. destruct e; constructor. apply marked_refl. Qed.

  (** Threads match themselves. *)
  Lemma related_all (l : list running) : Forall2 related_thread l l.
  Proof. induction l; constructor; auto using related_refl. Qed.

  (** A traced machine matches a plain one: their threads match one by one, and the traced one's state is the
      plain one's with a history. *)
  Definition related (I : interpreter) (cT : config (tracing I)) (c : config I) : Prop :=
    Forall2 related_thread (fst cT) (fst c) /\ fst (snd cT) = snd c.

  (** A call named by its label alone that begins with a history begins without one, and adds nothing to the
      history. *)
  Lemma named_traced (I : interpreter) (t : tid) (X : Type) (o : op code obj X) (kT k : X -> program res)
      (eT : running) (s s' : states (tracing I)) (new : list running) :
    (forall x, marked (kT x) (k x)) -> runs_named (tracing I) named t o kT eT s s' new ->
    exists e, runs_named I named t o k e (fst s) (fst s') new /\ related_thread eT e.
  Proof.
    intros Hk. destruct o; cbn; try tauto. destruct r as [| r]; [| tauto].
    intros (p & Hp & -> & -> & ->). eexists. split; [eauto |].
    constructor. apply marked_and_then; [apply marked_refl | assumption].
  Qed.

  (** A call named by its label alone that begins without a history begins with one, and adds nothing to it. *)
  Lemma named_plain (I : interpreter) (t : tid) (X : Type) (o : op code obj X) (kT k : X -> program res)
      (e : running) (σ σ' : states I) (new : list running) (past : history code obj) :
    (forall x, marked (kT x) (k x)) -> runs_named I named t o k e σ σ' new ->
    exists eT, runs_named (tracing I) named t o kT eT (σ, past) (σ', past) new /\ related_thread eT e.
  Proof.
    intros Hk. destruct o; cbn; try tauto. destruct r as [| r]; [| tauto].
    intros (p & Hp & -> & -> & ->). eexists. split; [eauto |].
    constructor. apply marked_and_then; [apply marked_refl | assumption].
  Qed.

  (** ** Every traced run is a plain run *)

  (** A step of a traced thread is the mark of a call's end, which changes only the history, or it is a step
      of the plain thread it matches. *)
  Lemma traced_step (I : interpreter) (Skips : skips_marks I) (eT e eT' : running) (s s' : states (tracing I))
      (new : list running) :
    related_thread eT e ->
    step (tracing I) named eT s eT' s' new ->
    (related_thread eT' e /\ fst s' = fst s /\ new = []) \/
    (exists e', step I named e (fst s) e' (fst s') new /\ related_thread eT' e').
  Proof.
    intros Rel. destruct Rel as [t pT p M | t r]; [| intros []].
    destruct M as [a | X o kT k Hk | S B body b kT k Hk | f arg kT k Hk | c f r kT p M]; cbn.
    - intros (-> & -> & ->). right. eexists. split; [cbn; auto | constructor].
    - intros [(x & [Does _] & -> & ->) | Named].
      + right. exists (Running t (k x)). split; [cbn; eauto | constructor; auto].
      + destruct (@named_traced I t X o kT k eT' s s' new Hk Named) as (e' & Named' & Rel).
        right. exists e'. split; [cbn; auto | assumption].
    - intros (-> & -> & ->). right. eexists. split; [cbn; auto |].
      constructor. apply marked_turn. assumption.
    - intros (-> & -> & ->). right. eexists. split; [cbn; auto |].
      constructor. apply marked_called. assumption.
    - intros [([] & [Does _] & -> & ->) | []]. apply Skips in Does. left.
      repeat split; [constructor; assumption | assumption].
  Qed.

  (** A move of the traced machine is no move or one move of the plain machine it matches. *)
  Lemma traced_move (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I)) (c : config I) :
    related cT c -> moves (tracing I) named cT cT' ->
    exists c', (c' = c \/ moves I named c c') /\ related cT' c'.
  Proof.
    intros [Threads State] M. destruct M as [beforeT eT afterT s eT' s' new Hstep].
    destruct c as [l σ0]. cbn in Threads, State. subst σ0.
    apply Forall2_app_inv_l in Threads. destruct Threads as (before & rest & Hbefore & Hrest & ->).
    inversion Hrest as [| ? e ? after He Hafter]; subst.
    destruct (@traced_step I Skips _ _ _ _ _ _ He Hstep) as [(Rel & Same & ->) | (e' & Hplain & Rel)].
    - exists (before ++ e :: after, fst s). split; [left; reflexivity |]. split; [| exact Same]. cbn.
      rewrite app_nil_r. apply Forall2_app; [assumption |]. constructor; assumption.
    - exists (before ++ e' :: after ++ new, fst s'). split; [right; constructor; assumption |].
      split; [| reflexivity]. cbn. apply Forall2_app; [assumption |]. constructor; [assumption |].
      apply Forall2_app; [assumption | apply related_all].
  Qed.

  (** Every run of the traced machine is a run of the plain machine it matches. *)
  Theorem traced_run_is_run (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I))
      (c : config I) :
    related cT c -> reaches (tracing I) named cT cT' -> exists c', reaches I named c c' /\ related cT' c'.
  Proof.
    intros Rel R. induction R as [cT | cT cT1 cT2 R IH M].
    - exists c. split; [apply reaches_refl | assumption].
    - destruct (IH Rel) as (c1 & R1 & Rel1).
      destruct (@traced_move I Skips _ _ _ Rel1 M) as (c2 & [-> | M2] & Rel2).
      + exists c1. split; assumption.
      + exists c2. split; [eapply reaches_step; eassumption | assumption].
  Qed.

  (** ** Every plain run has a trace *)

  (** A traced thread that matches a plain one comes, by the marks it has first, to where its next step is
      the plain one's next step. *)
  Lemma past_marks (I : interpreter) (Skips : skips_marks I) (t : tid) (pT p : program res) :
    marked pT p ->
    forall (before after : list running) (σ : states I) (past : history code obj),
    exists pT' past',
      reaches (tracing I) named (before ++ Running t pT :: after, (σ, past))
                                (before ++ Running t pT' :: after, (σ, past')) /\
      forall e' σ' new, step I named (Running t p) σ e' σ' new ->
        exists eT' past'', step (tracing I) named (Running t pT') (σ, past') eT' (σ', past'') new /\
                           related_thread eT' e'.
  Proof.
    intros M. induction M as [a | X o kT k Hk _ | S B body b kT k Hk _ | f arg kT k Hk _ | c f r kT p M IH];
      intros before after σ past.
    - exists (Done a), past. split; [apply reaches_refl |]. cbn.
      intros e' σ' new (-> & -> & ->). do 2 eexists. split; [auto | constructor].
    - exists (Perform o kT), past. split; [apply reaches_refl |]. cbn.
      intros e' σ' new [(x & Does & -> & ->) | Named].
      + exists (Running t (kT x)), (past ++ seen t o x). split; [left; exists x; auto | constructor; auto].
      + destruct (@named_plain I t X o kT k e' σ σ' new past Hk Named) as (eT & NamedT & Rel).
        exists eT, past. split; [right; exact NamedT | exact Rel].
    - exists (Loop body b kT), past. split; [apply reaches_refl |]. cbn.
      intros e' σ' new (-> & -> & ->). do 2 eexists. split; [auto |].
      constructor. apply marked_turn. assumption.
    - exists (Call f arg kT), past. split; [apply reaches_refl |]. cbn.
      intros e' σ' new (-> & -> & ->). do 2 eexists. split; [auto |].
      constructor. apply marked_called. assumption.
    - destruct (IH before after σ (past ++ [(t, Returned c f r)])) as (pT' & past' & R & Next).
      exists pT', past'. split; [| exact Next]. eapply reaches_first; [| exact R].
      replace (before ++ Running t (kT tt) :: after)
        with (before ++ Running t (kT tt) :: after ++ []) by (rewrite app_nil_r; reflexivity).
      constructor. cbn. left. exists tt. split; [| auto]. split; [apply Skips; reflexivity | reflexivity].
  Qed.

  (** A move of the plain machine is a run of the traced machine that matches it. *)
  Lemma move_traced (I : interpreter) (Skips : skips_marks I) (c c' : config I) (cT : config (tracing I)) :
    related cT c -> moves I named c c' -> exists cT', reaches (tracing I) named cT cT' /\ related cT' c'.
  Proof.
    intros [Threads State] M. destruct M as [before e after σ e' σ' new Hstep].
    destruct cT as [lT [σ0 past]]. cbn in Threads, State. subst σ0.
    apply Forall2_app_inv_r in Threads. destruct Threads as (beforeT & restT & Hbefore & Hrest & ->).
    inversion Hrest as [| eT ? afterT ? He Hafter]; subst.
    destruct He as [t pT p Hmarked | t r]; [| destruct Hstep].
    destruct (@past_marks I Skips t pT p Hmarked beforeT afterT σ past) as (pT' & past' & R & Next).
    destruct (Next _ _ _ Hstep) as (eT' & past'' & HstepT & Rel).
    exists (beforeT ++ eT' :: afterT ++ new, (σ', past'')). split.
    - eapply reaches_step; [exact R |]. constructor. exact HstepT.
    - split; [| reflexivity]. cbn. apply Forall2_app; [assumption |]. constructor; [assumption |].
      apply Forall2_app; [assumption | apply related_all].
  Qed.

  (** Every run of the plain machine is a run of the traced machine that matches it. *)
  Theorem run_has_trace (I : interpreter) (Skips : skips_marks I) (c c' : config I) (cT : config (tracing I)) :
    related cT c -> reaches I named c c' -> exists cT', reaches (tracing I) named cT cT' /\ related cT' c'.
  Proof.
    intros Rel R. induction R as [c | c c1 c2 R IH M].
    - exists cT. split; [apply reaches_refl | assumption].
    - destruct (IH Rel) as (cT1 & RT1 & Rel1).
      destruct (@move_traced I Skips _ _ _ Rel1 M) as (cT2 & RT2 & Rel2).
      exists cT2. split; [eapply reaches_then; eassumption | assumption].
  Qed.

  (** ** From an empty history *)

  (** Threads that start with their plain programs and an empty history match the plain threads. *)
  Lemma related_start (I : interpreter) (l : list running) (σ : states I) :
    @related I (l, (σ, [])) (l, σ).
  Proof. split; [apply related_all | reflexivity]. Qed.

  (** A machine that matches one ended thread is that ended thread. *)
  Lemma related_end (I : interpreter) (t : tid) (r : res) (s : states (tracing I)) (c : config I) :
    @related I ([Ended t r], s) c -> c = ([Ended t r], fst s).
  Proof.
    destruct c as [l σ]. intros [Threads State]. cbn in Threads, State. subst σ.
    inversion Threads as [| ? e ? rest He Hrest]; subst. inversion Hrest; subst. inversion He; subst.
    reflexivity.
  Qed.

  (** A traced machine that matches one ended thread is that ended thread, with some history. *)
  Lemma related_ended_by (I : interpreter) (t : tid) (r : res) (σ : states I) (cT : config (tracing I)) :
    @related I cT ([Ended t r], σ) -> exists past, cT = ([Ended t r], (σ, past)).
  Proof.
    destruct cT as [lT [σ0 past]]. intros [Threads State]. cbn in Threads, State. subst σ0.
    inversion Threads as [| eT ? restT ? He Hrest]; subst. inversion Hrest; subst. inversion He; subst.
    exists past. reflexivity.
  Qed.

  (** What a thread gives when traced, it gives when not, from the same state to the same state. *)
  Corollary traced_result_is_plain_result (I : interpreter) (Skips : skips_marks I) (t : tid)
      (p : program res) (σ : states I) (r : res) (s : states (tracing I)) :
    reaches (tracing I) named ([Running t p], (σ, [])) ([Ended t r], s) ->
    reaches I named ([Running t p], σ) ([Ended t r], fst s).
  Proof.
    intros R. destruct (@traced_run_is_run I Skips _ _ _ (@related_start I [Running t p] σ) R) as (c' & R' & Rel).
    apply related_end in Rel. subst c'. exact R'.
  Qed.

  (** What a thread gives, it gives when traced, from the same state to the same state, with some history. *)
  Corollary plain_result_has_trace (I : interpreter) (Skips : skips_marks I) (t : tid)
      (p : program res) (σ σ' : states I) (r : res) :
    reaches I named ([Running t p], σ) ([Ended t r], σ') ->
    exists past, reaches (tracing I) named ([Running t p], (σ, [])) ([Ended t r], (σ', past)).
  Proof.
    intros R. destruct (@run_has_trace I Skips _ _ _ (@related_start I [Running t p] σ) R) as (cT' & RT & Rel).
    apply related_ended_by in Rel. destruct Rel as (past & ->). exists past. exact RT.
  Qed.

End Same.
