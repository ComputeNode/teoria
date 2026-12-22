(** A traced run is a plain run with a history.

    For an interpreter `I` under which the mark of a call's end does nothing (`skips_marks I`), the machine
    under `tracing I` and the machine under `I` do the same, for any number of threads:

    - `traced_run_is_run`: every run under `tracing I` is a run under `I`, once the history and the marks
      are left out.
    - `run_has_trace`: every run under `I` is a run under `tracing I`, which keeps a history of it.

    So what is proven of the plain machine holds of the traced one, and a history the traced machine can
    show is the history of a plain run. *)

From Stdlib Require Import String List ZArith.
Require Import Poc.Program Poc.Anf Poc.Interpreter Poc.Ends.
Import ListNotations.

(** ** A program with marks put in *)

(** `marked pT p`: the program `pT` is the program `p` with marks of calls' ends put in, anywhere outside the
    bodies of its loops. *)
Inductive marked {A : Type} : prog A -> prog A -> Prop :=
  | marked_done a : marked (Done a) (Done a)
  | marked_perform X (o : op X) kT k :
      (forall x, marked (kT x) (k x)) -> marked (Perform o kT) (Perform o k)
  | marked_loop S B (body : S -> prog (S + B)) s kT k :
      (forall b, marked (kT b) (k b)) -> marked (Loop body s kT) (Loop body s k)
  | marked_call f args kT k :
      (forall v, marked (kT v) (k v)) -> marked (Call f args kT) (Call f args k)
  | marked_mark c f v kT p :
      marked (kT tt) p -> marked (Perform (CallEnded c f v) kT) p.

(** A program is itself with no mark put in. *)
Lemma marked_refl {A : Type} (p : prog A) : marked p p.
Proof. induction p; constructor; auto. Qed.

(** One marked program and then another, is the two plain ones with marks put in. *)
Lemma marked_and_then {A B : Type} (pT p : prog A) (fT f : A -> prog B) :
  marked pT p -> (forall a, marked (fT a) (f a)) -> marked (and_then pT fT) (and_then p f).
Proof.
  intros M Hf. induction M; cbn; try (constructor; auto). apply Hf.
Qed.

(** A turn of a loop that marked code follows, is the turn of the plain loop with marks put in. *)
Lemma marked_turn {A S B : Type} (body : S -> prog (S + B)) (s : S) (kT k : B -> prog A) :
  (forall b, marked (kT b) (k b)) -> marked (unfold_loop body s kT) (unfold_loop body s k).
Proof.
  intros Hk. apply marked_and_then; [apply marked_refl |].
  intros [s' | b]; cbn; [apply marked_loop |]; auto.
Qed.

(** What a traced call runs, and then marked code, is what the plain call runs and then the plain code,
    with marks put in. *)
Lemma marked_called {A : Type} (c : nat) (f : string) (p : prog val) (kT k : val -> prog A) :
  (forall v, marked (kT v) (k v)) -> marked (and_then (and_then p (ended c f)) kT) (and_then p k).
Proof.
  intros Hk. rewrite and_then_assoc. apply marked_and_then; [apply marked_refl |].
  intros v. cbn. apply marked_mark. apply Hk.
Qed.

(** ** Threads and machines that match *)

(** A traced thread matches a plain one: the same thread, running the plain one's program with marks put
    in, or finished with the same result. *)
Inductive related_thread : thread -> thread -> Prop :=
  | related_running t pT p : marked pT p -> related_thread (Running t pT) (Running t p)
  | related_finished t v : related_thread (Finished t v) (Finished t v).

(** A thread matches itself. *)
Lemma related_refl (e : thread) : related_thread e e.
Proof. destruct e; constructor. apply marked_refl. Qed.

(** Threads match themselves. *)
Lemma related_all (l : list thread) : Forall2 related_thread l l.
Proof. induction l; constructor; auto using related_refl. Qed.

(** A traced machine matches a plain one: their threads match one by one, and the traced one's state is
    the plain one's with a history. *)
Definition related {I : interpreter} (cT : config (tracing I)) (c : config I) : Prop :=
  Forall2 related_thread (fst cT) (fst c) /\ fst (snd cT) = snd c.

(** ** Every traced run is a plain run *)

(** A step of a traced thread is the mark of a call's end, which changes only the history, or it is a step
    of the plain thread it matches. *)
Lemma traced_step (I : interpreter) (Skips : skips_marks I) (eT e eT' : thread) (σ σ' : state I)
    (past past' : history) (new : list thread) :
  related_thread eT e ->
  step (tracing I) eT (σ, past) eT' (σ', past') new ->
  (related_thread eT' e /\ σ' = σ /\ new = []) \/
  (exists e', step I e σ e' σ' new /\ related_thread eT' e').
Proof.
  intros Rel. destruct Rel as [t pT p M | t v]; [| intros []].
  destruct M as [a | X o kT k Hk | S B body s kT k Hk | f args kT k Hk | c f v kT p M]; cbn.
  - intros (-> & E & ->). injection E as -> ->. right. eexists. split; [cbn; auto | constructor].
  - intros (x & [Does _] & -> & ->). cbn in Does. right. exists (Running t (k x)).
    split; [cbn; eauto | constructor; auto].
  - intros (-> & E & ->). injection E as -> ->. right. eexists. split; [cbn; auto |].
    constructor. apply marked_turn. assumption.
  - destruct (call I t f args σ) as [q σ1]. cbn.
    intros (-> & E & ->). injection E as -> ->. right. eexists. split; [cbn; auto |].
    constructor. apply marked_called. assumption.
  - intros ([] & [Does _] & -> & ->). cbn in Does. apply Skips in Does. left.
    repeat split; [constructor; assumption | assumption].
Qed.

(** A move of the traced machine is no move or one move of the plain machine it matches. *)
Lemma traced_move (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I)) (c : config I) :
  related cT c -> moves (tracing I) cT cT' ->
  exists c', (c' = c \/ moves I c c') /\ related cT' c'.
Proof.
  intros [Threads State] M. destruct M as [beforeT eT afterT [σ past] eT' [σ' past'] new Hstep].
  destruct c as [l σ0]. cbn in Threads, State. subst σ0.
  apply Forall2_app_inv_l in Threads. destruct Threads as (before & rest & Hbefore & Hrest & ->).
  inversion Hrest as [| ? e ? after He Hafter]; subst.
  destruct (traced_step I Skips _ _ _ _ _ _ _ _ He Hstep) as [(Rel & -> & ->) | (e' & Hplain & Rel)].
  - exists (before ++ e :: after, σ). split; [left; reflexivity |]. split; [| reflexivity]. cbn.
    rewrite app_nil_r. apply Forall2_app; [assumption |]. constructor; assumption.
  - exists (before ++ e' :: after ++ new, σ'). split; [right; constructor; assumption |].
    split; [| reflexivity]. cbn. apply Forall2_app; [assumption |]. constructor; [assumption |].
    apply Forall2_app; [assumption | apply related_all].
Qed.

(** Every run of the traced machine is a run of the plain machine it matches. *)
Theorem traced_run_is_run (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I))
    (c : config I) :
  related cT c -> reaches (tracing I) cT cT' -> exists c', reaches I c c' /\ related cT' c'.
Proof.
  intros Rel R. induction R as [cT | cT cT1 cT2 R IH M].
  - exists c. split; [apply reaches_refl | assumption].
  - destruct (IH Rel) as (c1 & R1 & Rel1).
    destruct (traced_move I Skips _ _ _ Rel1 M) as (c2 & [-> | M2] & Rel2).
    + exists c1. split; assumption.
    + exists c2. split; [eapply reaches_step; eassumption | assumption].
Qed.

(** ** Every plain run has a trace *)

(** A traced thread that matches a plain one comes, by the marks it has first, to where its next step is
    the plain one's next step. *)
Lemma past_marks (I : interpreter) (Skips : skips_marks I) (t : tid) (pT p : prog val) :
  marked pT p ->
  forall (before after : list thread) (σ : state I) (past : history),
  exists pT' past',
    reaches (tracing I) (before ++ Running t pT :: after, (σ, past))
                        (before ++ Running t pT' :: after, (σ, past')) /\
    forall e' σ' new, step I (Running t p) σ e' σ' new ->
      exists eT' past'', step (tracing I) (Running t pT') (σ, past') eT' (σ', past'') new /\
                         related_thread eT' e'.
Proof.
  intros M. induction M as [a | X o kT k Hk _ | S B body s kT k Hk _ | f args kT k Hk _ | c f v kT p M IH];
    intros before after σ past.
  - exists (Done a), past. split; [apply reaches_refl |]. cbn.
    intros e' σ' new (-> & -> & ->). do 2 eexists. split; [auto | constructor].
  - exists (Perform o kT), past. split; [apply reaches_refl |]. cbn.
    intros e' σ' new (x & Does & -> & ->). exists (Running t (kT x)), (past ++ seen t o x).
    split; [exists x; auto | constructor; auto].
  - exists (Loop body s kT), past. split; [apply reaches_refl |]. cbn.
    intros e' σ' new (-> & -> & ->). do 2 eexists. split; [auto |].
    constructor. apply marked_turn. assumption.
  - exists (Call f args kT), past. split; [apply reaches_refl |]. cbn.
    intros e' σ' new. destruct (call I t f args σ) as [q σ1]. cbn.
    intros (-> & -> & ->). do 2 eexists. split; [auto |].
    constructor. apply marked_called. assumption.
  - destruct (IH before after σ (past ++ [(t, Ended c f v)])) as (pT' & past' & R & Next).
    exists pT', past'. split; [| exact Next]. eapply reaches_first; [| exact R].
    replace (before ++ Running t (kT tt) :: after)
      with (before ++ Running t (kT tt) :: after ++ []) by (rewrite app_nil_r; reflexivity).
    constructor. cbn. exists tt. split; [| auto]. split; [apply Skips; reflexivity | reflexivity].
Qed.

(** A move of the plain machine is a run of the traced machine that matches it. *)
Lemma move_traced (I : interpreter) (Skips : skips_marks I) (c c' : config I) (cT : config (tracing I)) :
  related cT c -> moves I c c' -> exists cT', reaches (tracing I) cT cT' /\ related cT' c'.
Proof.
  intros [Threads State] M. destruct M as [before e after σ e' σ' new Hstep].
  destruct cT as [lT [σ0 past]]. cbn in Threads, State. subst σ0.
  apply Forall2_app_inv_r in Threads. destruct Threads as (beforeT & restT & Hbefore & Hrest & ->).
  inversion Hrest as [| eT ? afterT ? He Hafter]; subst.
  destruct He as [t pT p Hmarked | t v]; [| destruct Hstep].
  destruct (past_marks I Skips t pT p Hmarked beforeT afterT σ past) as (pT' & past' & R & Next).
  destruct (Next _ _ _ Hstep) as (eT' & past'' & HstepT & Rel).
  exists (beforeT ++ eT' :: afterT ++ new, (σ', past'')). split.
  - eapply reaches_step; [exact R |]. constructor. exact HstepT.
  - split; [| reflexivity]. cbn. apply Forall2_app; [assumption |]. constructor; [assumption |].
    apply Forall2_app; [assumption | apply related_all].
Qed.

(** Every run of the plain machine is a run of the traced machine that matches it. *)
Theorem run_has_trace (I : interpreter) (Skips : skips_marks I) (c c' : config I)
    (cT : config (tracing I)) :
  related cT c -> reaches I c c' -> exists cT', reaches (tracing I) cT cT' /\ related cT' c'.
Proof.
  intros Rel R. induction R as [c | c c1 c2 R IH M].
  - exists cT. split; [apply reaches_refl | assumption].
  - destruct (IH Rel) as (cT1 & RT1 & Rel1).
    destruct (move_traced I Skips _ _ _ Rel1 M) as (cT2 & RT2 & Rel2).
    exists cT2. split; [eapply reaches_then; eassumption | assumption].
Qed.

(** ** One thread, from an empty history *)

(** A thread that starts with the plain program and an empty history matches the plain thread. *)
Lemma related_start (I : interpreter) (t : tid) (p : prog val) (σ : state I) :
  @related I ([Running t p], (σ, [])) ([Running t p], σ).
Proof. split; [| reflexivity]. constructor; [apply related_refl | constructor]. Qed.

(** A machine that matches one finished thread is that finished thread. *)
Lemma related_finish (I : interpreter) (t : tid) (v : val) (s : state (tracing I)) (c : config I) :
  related ([Finished t v], s) c -> c = ([Finished t v], fst s).
Proof.
  destruct c as [l σ]. intros [Threads State]. cbn in Threads, State. subst σ.
  inversion Threads as [| ? e ? rest He Hrest]; subst. inversion Hrest; subst. inversion He; subst.
  reflexivity.
Qed.

(** A traced machine that matches one finished thread is that finished thread, with some history. *)
Lemma related_finished_by (I : interpreter) (t : tid) (v : val) (σ : state I) (cT : config (tracing I)) :
  related cT ([Finished t v], σ) -> exists past, cT = ([Finished t v], (σ, past)).
Proof.
  destruct cT as [lT [σ0 past]]. intros [Threads State]. cbn in Threads, State. subst σ0.
  inversion Threads as [| eT ? restT ? He Hrest]; subst. inversion Hrest; subst. inversion He; subst.
  exists past. reflexivity.
Qed.

(** What a thread gives when traced, it gives when not, with the same cells. *)
Corollary traced_result_is_plain_result (I : interpreter) (Skips : skips_marks I) (t : tid)
    (p : prog val) (σ : state I) (v : val) (s : state (tracing I)) :
  reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], s) ->
  reaches I ([Running t p], σ) ([Finished t v], fst s).
Proof.
  intros R. destruct (traced_run_is_run I Skips _ _ _ (related_start I t p σ) R) as (c' & R' & Rel).
  apply related_finish in Rel. subst c'. exact R'.
Qed.

(** What a thread gives, it gives when traced, with the same cells and some history. *)
Corollary plain_result_has_trace (I : interpreter) (Skips : skips_marks I) (t : tid)
    (p : prog val) (σ σ' : state I) (v : val) :
  reaches I ([Running t p], σ) ([Finished t v], σ') ->
  exists past, reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], (σ', past)).
Proof.
  intros R. destruct (run_has_trace I Skips _ _ _ (related_start I t p σ) R) as (cT' & RT & Rel).
  apply related_finished_by in Rel. destruct Rel as (past & ->). exists past. exact RT.
Qed.
