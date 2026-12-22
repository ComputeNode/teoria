(** What a program ends with, under any interpreter.

    `ends I t p σ Q` says: the program `p`, run by the thread `t` alone from the state `σ` under the
    interpreter `I`, ends, with a result and a state that meet `Q`, whatever its operations give. It has one
    rule for each form of program, so a proof follows the code. `ends_only` and `ends_reaches` say what it
    means on the machine.

    The rules are the same for every interpreter. Two more are proven for a tracing interpreter
    (`ends_perform_traced`, `ends_call_traced`): they say what each step adds to the history. *)

From Stdlib Require Import String List ZArith FunctionalExtensionality.
Require Import Poc.Program Poc.Anf Poc.Interpreter.
Import ListNotations.

(** The program `p` of the thread `t`, from the state `σ`, ends with a result and a state that meet `Q`. An
    operation has some outcome, starts no thread, and the program ends as said after every outcome it has. *)
Inductive ends (I : interpreter) (t : tid) {A : Type} : prog A -> state I -> (A -> state I -> Prop) -> Prop :=
  | ends_done a σ Q :
      Q a σ -> ends I t (Done a) σ Q
  | ends_perform X (o : op X) k σ Q :
      (exists x σ', perform I t o σ x σ') ->
      (forall x σ', perform I t o σ x σ' -> started o x = []) ->
      (forall x σ', perform I t o σ x σ' -> ends I t (k x) σ' Q) ->
      ends I t (Perform o k) σ Q
  | ends_loop S B (body : S -> prog (S + B)) s k σ Q :
      ends I t (unfold_loop body s k) σ Q -> ends I t (Loop body s k) σ Q
  | ends_call f args k σ p σ' Q :
      call I t f args σ = (p, σ') -> ends I t (and_then p k) σ' Q ->
      ends I t (Call f args k) σ Q.

(** An operation with one outcome: the program ends as said after that outcome. *)
Lemma ends_perform_one (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ x σ'
    (Q : A -> state I -> Prop) :
  perform I t o σ x σ' -> (forall y σ'', perform I t o σ y σ'' -> y = x /\ σ'' = σ') ->
  started o x = [] -> ends I t (k x) σ' Q ->
  ends I t (Perform o k) σ Q.
Proof.
  intros Does Only None Hk. apply ends_perform.
  - exists x, σ'. exact Does.
  - intros y σ'' Hy. destruct (Only y σ'' Hy) as [-> ->]. exact None.
  - intros y σ'' Hy. destruct (Only y σ'' Hy) as [-> ->]. exact Hk.
Qed.

(** What a program ends with meets all that follows from what was proven of it. *)
Lemma ends_wand (I : interpreter) (t : tid) {A : Type} (p : prog A) σ (Q Q' : A -> state I -> Prop) :
  ends I t p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> ends I t p σ Q'.
Proof.
  intros H W. induction H.
  - apply ends_done. auto.
  - apply ends_perform; auto.
  - apply ends_loop. auto.
  - eapply ends_call; eauto.
Qed.

(** A turn of a loop and then a program, is a turn of the loop that is followed by the program. *)
Lemma unfold_loop_then {A B S R : Type} (body : S -> prog (S + R)) (s : S) (k : R -> prog A)
    (f : A -> prog B) :
  and_then (unfold_loop body s k) f = unfold_loop body s (fun b => and_then (k b) f).
Proof.
  unfold unfold_loop. rewrite and_then_assoc. f_equal.
  apply functional_extensionality. intros [s' | b]; reflexivity.
Qed.

(** One program and then another: the first ends, and from where it ends the second does. *)
Lemma ends_then (I : interpreter) (t : tid) {A B : Type} (p : prog A) σ (R : A -> state I -> Prop) :
  ends I t p σ R ->
  forall (f : A -> prog B) (Q : B -> state I -> Prop),
    (forall a σ', R a σ' -> ends I t (f a) σ' Q) -> ends I t (and_then p f) σ Q.
Proof.
  intros H. induction H; intros g Q' Hg; cbn.
  - auto.
  - apply ends_perform; auto.
  - apply ends_loop. rewrite <- unfold_loop_then. auto.
  - eapply ends_call; [eassumption |]. rewrite <- and_then_assoc. auto.
Qed.

(** A call and what follows it: the call ends, and from where it ends what follows does. *)
Lemma ends_call_then (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ
    (R : val -> state I -> Prop) (Q : A -> state I -> Prop) :
  ends I t (Call f args Done) σ R -> (forall v σ', R v σ' -> ends I t (k v) σ' Q) ->
  ends I t (Call f args k) σ Q.
Proof.
  intros H Hk. change (ends I t (and_then (Call f args Done) k) σ Q). eapply ends_then; eassumption.
Qed.

(** ** What it means on the machine *)

(** A step of the one thread there is, that starts none, is a move of the machine. *)
Lemma moves_one (I : interpreter) (e e' : thread) (σ σ' : state I) :
  step I e σ e' σ' [] -> moves I ([e], σ) ([e'], σ').
Proof. intros H. exact (move I [] e [] σ e' σ' [] H). Qed.

(** A thread that has finished, alone, stays as it is. *)
Lemma finished_stays (I : interpreter) (t : tid) (v : val) (σ : state I) (c : config I) :
  reaches I ([Finished t v], σ) c -> c = ([Finished t v], σ).
Proof.
  intros R. apply reaches_from in R. destruct R as [<- | (c' & M & _)]; [reflexivity |].
  apply moves_alone in M. destruct M as (e' & σ' & new & [] & _).
Qed.

(** A run of a thread alone that has not finished yet has a first step. *)
Lemma running_first (I : interpreter) (t u : tid) (p : prog val) (v : val) (σ σ' : state I) :
  reaches I ([Running t p], σ) ([Finished u v], σ') ->
  exists e1 σ1 new, step I (Running t p) σ e1 σ1 new /\ reaches I (e1 :: new, σ1) ([Finished u v], σ').
Proof.
  intros R. apply reaches_from in R. destruct R as [E | (c' & M & R)]; [discriminate |].
  apply moves_alone in M. destruct M as (e1 & σ1 & new & Hstep & ->). eauto.
Qed.

(** Every run of the thread alone that finishes, finishes as was proven. *)
Theorem ends_only (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q ->
  forall u v σ', reaches I ([Running t p], σ) ([Finished u v], σ') -> Q v σ'.
Proof.
  intros H. induction H as [a σ Q HQ | X o k σ Q Some None Next IH | S B body s k σ Q Next IH
                           | f args k σ p σ1 Q Called Next IH];
    intros u v0 σ0 R; apply running_first in R; destruct R as (e1 & σ2 & new & Hstep & R); cbn in Hstep.
  - destruct Hstep as (-> & -> & ->). apply finished_stays in R. injection R as _ <- <-. assumption.
  - destruct Hstep as (x & Does & -> & ->). rewrite (None x σ2 Does) in R. eauto.
  - destruct Hstep as (-> & -> & ->). eauto.
  - rewrite Called in Hstep. destruct Hstep as (-> & -> & ->). eauto.
Qed.

(** The thread alone has a run that finishes as was proven. *)
Theorem ends_reaches (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q -> exists v σ', reaches I ([Running t p], σ) ([Finished t v], σ') /\ Q v σ'.
Proof.
  intros H. induction H as [a σ Q HQ | X o k σ Q Some None Next IH | S B body s k σ Q Next IH
                           | f args k σ p σ1 Q Called Next IH].
  - exists a, σ. split; [| assumption].
    eapply reaches_first; [apply moves_one; cbn; auto | apply reaches_refl].
  - destruct Some as (x & σ1 & Does). destruct (IH x σ1 Does) as (v & σ2 & R & HQ).
    exists v, σ2. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. cbn. exists x. rewrite (None x σ1 Does). auto.
  - destruct IH as (v & σ1 & R & HQ). exists v, σ1. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. cbn. auto.
  - destruct IH as (v & σ2 & R & HQ). exists v, σ2. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. cbn. rewrite Called. auto.
Qed.

(** ** The rules of a tracing interpreter *)

(** An interpreter under which the mark of a call's end does nothing: it has one outcome, the same state. *)
Definition skips_marks (I : interpreter) : Prop :=
  forall t c f v σ x σ', perform I t (CallEnded c f v) σ x σ' <-> σ' = σ.

(** Under the plain interpreter the mark of a call's end does nothing. *)
Lemma plain_skips_marks (C : code) : skips_marks (plain C).
Proof. intros t c f v σ x σ'. reflexivity. Qed.

(** An operation under a tracing interpreter: what the interpreter below may do, and the history with the
    operation added. *)
Lemma ends_perform_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past
    (Q : A -> state (tracing I) -> Prop) :
  (exists x σ', perform I t o σ x σ') ->
  (forall x σ', perform I t o σ x σ' -> started o x = []) ->
  (forall x σ', perform I t o σ x σ' -> ends (tracing I) t (k x) (σ', past ++ seen t o x) Q) ->
  ends (tracing I) t (Perform o k) (σ, past) Q.
Proof.
  intros (x & σ' & Does) None Next. apply ends_perform.
  - exists x, (σ', past ++ seen t o x). split; [exact Does | reflexivity].
  - intros y [σ1 past1] [Hy _]. exact (None y σ1 Hy).
  - intros y [σ1 past1] [Hy E]. cbn in Hy, E. subst past1. exact (Next y σ1 Hy).
Qed.

(** The same for an operation with one outcome. *)
Lemma ends_perform_one_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past
    x σ' (Q : A -> state (tracing I) -> Prop) :
  perform I t o σ x σ' -> (forall y σ'', perform I t o σ y σ'' -> y = x /\ σ'' = σ') ->
  started o x = [] -> ends (tracing I) t (k x) (σ', past ++ seen t o x) Q ->
  ends (tracing I) t (Perform o k) (σ, past) Q.
Proof.
  intros Does Only None Hk. apply ends_perform_traced.
  - exists x, σ'. exact Does.
  - intros y σ'' Hy. destruct (Only y σ'' Hy) as [-> ->]. exact None.
  - intros y σ'' Hy. destruct (Only y σ'' Hy) as [-> ->]. exact Hk.
Qed.

(** A call under a tracing interpreter: its beginning is added to the history with its number, the function
    called runs, the end of the call is added with what it gave, and then what follows the call runs. *)
Lemma ends_call_traced (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ past p σ'
    (Q : A -> state (tracing I) -> Prop) :
  skips_marks I ->
  call I t f args σ = (p, σ') ->
  ends (tracing I) t p (σ', past ++ [(t, Began (length (begun past)) f args)])
    (fun v s => ends (tracing I) t (k v) (fst s, snd s ++ [(t, Ended (length (begun past)) f v)]) Q) ->
  ends (tracing I) t (Call f args k) (σ, past) Q.
Proof.
  intros Skips H Hp. eapply ends_call.
  - cbn. rewrite H. reflexivity.
  - rewrite and_then_assoc. eapply ends_then; [exact Hp |]. intros v s Hk. cbn.
    apply ends_perform.
    + exists tt, (fst s, snd s ++ [(t, Ended (length (begun past)) f v)]).
      split; [apply Skips; reflexivity | reflexivity].
    + reflexivity.
    + intros [] [σ1 past1] [Hy E]. cbn in Hy, E. apply Skips in Hy. subst. exact Hk.
Qed.

(** ** The operations of the plain interpreter *)

(** A read of a cell gives what the cell holds. *)
Lemma ends_read (C : code) (t : tid) {A : Type} (r : nat) (k : val -> prog A) (h : heap) (v : val)
    (Q : A -> heap -> Prop) :
  nth_error (cells h) r = Some v -> ends (plain C) t (k v) h Q ->
  ends (plain C) t (Perform (ReadCell r) k) h Q.
Proof.
  intros H Hk. eapply ends_perform_one; [cbn; split; [exact H | reflexivity] | | reflexivity | exact Hk].
  intros y h' [Hy ->]. rewrite H in Hy. injection Hy as <-. split; reflexivity.
Qed.

(** A write to a cell there is leaves the cell holding what was written. *)
Lemma ends_write (C : code) (t : tid) {A : Type} (r : nat) (v old : val) (k : unit -> prog A) (h : heap)
    (Q : A -> heap -> Prop) :
  nth_error (cells h) r = Some old -> ends (plain C) t (k tt) (wrote h r v) Q ->
  ends (plain C) t (Perform (WriteCell r v) k) h Q.
Proof.
  intros H Hk. eapply ends_perform_one; [| | reflexivity | exact Hk].
  - cbn. split; [rewrite H; discriminate | reflexivity].
  - intros [] h' [_ ->]. split; reflexivity.
Qed.

(** The time is any whole number: the program ends as said whichever it is. *)
Lemma ends_clock (C : code) (t : tid) {A : Type} (k : Z -> prog A) (h : heap) (Q : A -> heap -> Prop) :
  (forall n, ends (plain C) t (k n) h Q) -> ends (plain C) t (Perform Clock k) h Q.
Proof.
  intros Hk. apply ends_perform.
  - exists 0%Z, h. reflexivity.
  - reflexivity.
  - intros n h' E. cbn in E. subst h'. apply Hk.
Qed.

(** The same three, under the tracing interpreter over the plain one: each adds its event to the history. *)
Lemma ends_read_traced (C : code) (t : tid) {A : Type} (r : nat) (k : val -> prog A) (h : heap)
    (past : history) (v : val) (Q : A -> heap * history -> Prop) :
  nth_error (cells h) r = Some v -> ends (tracing (plain C)) t (k v) (h, past ++ [(t, WasRead r v)]) Q ->
  ends (tracing (plain C)) t (Perform (ReadCell r) k) (h, past) Q.
Proof.
  intros H Hk.
  eapply (ends_perform_one_traced (plain C)); [cbn; split; [exact H | reflexivity] | | reflexivity | exact Hk].
  intros y h' [Hy ->]. rewrite H in Hy. injection Hy as <-. split; reflexivity.
Qed.

Lemma ends_write_traced (C : code) (t : tid) {A : Type} (r : nat) (v old : val) (k : unit -> prog A)
    (h : heap) (past : history) (Q : A -> heap * history -> Prop) :
  nth_error (cells h) r = Some old ->
  ends (tracing (plain C)) t (k tt) (wrote h r v, past ++ [(t, Written r v)]) Q ->
  ends (tracing (plain C)) t (Perform (WriteCell r v) k) (h, past) Q.
Proof.
  intros H Hk. eapply (ends_perform_one_traced (plain C)); [| | reflexivity | exact Hk].
  - cbn. split; [rewrite H; discriminate | reflexivity].
  - intros [] h' [_ ->]. split; reflexivity.
Qed.

Lemma ends_clock_traced (C : code) (t : tid) {A : Type} (k : Z -> prog A) (h : heap) (past : history)
    (Q : A -> heap * history -> Prop) :
  (forall n, ends (tracing (plain C)) t (k n) (h, past ++ [(t, Timed n)]) Q) ->
  ends (tracing (plain C)) t (Perform Clock k) (h, past) Q.
Proof.
  intros Hk. apply (ends_perform_traced (plain C)).
  - exists 0%Z, h. reflexivity.
  - reflexivity.
  - intros n h' E. cbn in E. subst h'. apply Hk.
Qed.
