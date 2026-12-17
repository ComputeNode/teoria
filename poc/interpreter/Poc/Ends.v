(** What a program ends with, under any interpreter.

    `ends I t p σ Q` says: the program `p`, run by the thread `t` alone from the state `σ` under the
    interpreter `I`, ends, with a result and a state that meet `Q`. It has one rule for each form of program,
    so a proof follows the code. `ends_only` and `ends_reaches` say what it means on the machine.

    The rules are the same for every interpreter. Two more are proven for a tracing interpreter
    (`ends_perform_traced`, `ends_call_traced`): they say what each step adds to the history. *)

From Stdlib Require Import String List ZArith FunctionalExtensionality.
Require Import Poc.Program Poc.Anf Poc.Interpreter.
Import ListNotations.

(** The program `p` of the thread `t`, from the state `σ`, ends with a result and a state that meet `Q`. *)
Inductive ends (I : interpreter) (t : tid) {A : Type} : prog A -> state I -> (A -> state I -> Prop) -> Prop :=
  | ends_done a σ Q :
      Q a σ -> ends I t (Done a) σ Q
  | ends_perform X (o : op X) k σ x σ' Q :
      perform I t o σ = Some (x, σ') -> started o x = [] -> ends I t (k x) σ' Q ->
      ends I t (Perform o k) σ Q
  | ends_loop S B (body : S -> prog (S + B)) s k σ Q :
      ends I t (unfold_loop body s k) σ Q -> ends I t (Loop body s k) σ Q
  | ends_call f args k σ p σ' Q :
      call I t f args σ = (p, σ') -> ends I t (and_then p k) σ' Q ->
      ends I t (Call f args k) σ Q.

(** What a program ends with meets all that follows from what was proven of it. *)
Lemma ends_wand (I : interpreter) (t : tid) {A : Type} (p : prog A) σ (Q Q' : A -> state I -> Prop) :
  ends I t p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> ends I t p σ Q'.
Proof.
  intros H W. induction H.
  - apply ends_done. auto.
  - eapply ends_perform; eauto.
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
  - eapply ends_perform; eauto.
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
  step I e σ = Some (e', σ', []) -> moves I ([e], σ) ([e'], σ').
Proof. intros H. exact (move I [] e [] σ e' σ' [] H). Qed.

(** A thread that has finished, alone, stays as it is. *)
Lemma finished_stays (I : interpreter) (t : tid) (v : val) (σ : state I) (c : config I) :
  reaches I ([Finished t v], σ) c -> c = ([Finished t v], σ).
Proof.
  intros R. apply reaches_from in R. destruct R as [<- | (c' & M & _)]; [reflexivity |].
  apply moves_alone in M. destruct M as (e' & σ' & new & Hstep & _). discriminate.
Qed.

(** A run of a thread alone that has not finished yet has a first step. *)
Lemma running_first (I : interpreter) (t u : tid) (p : prog val) (v : val) (σ σ' : state I) :
  reaches I ([Running t p], σ) ([Finished u v], σ') ->
  exists e1 σ1 new, step I (Running t p) σ = Some (e1, σ1, new) /\
                    reaches I (e1 :: new, σ1) ([Finished u v], σ').
Proof.
  intros R. apply reaches_from in R. destruct R as [E | (c' & M & R)]; [discriminate |].
  apply moves_alone in M. destruct M as (e1 & σ1 & new & Hstep & ->). eauto.
Qed.

(** Every run of the thread alone that finishes, finishes as was proven. *)
Theorem ends_only (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q ->
  forall u v σ', reaches I ([Running t p], σ) ([Finished u v], σ') -> Q v σ'.
Proof.
  intros H. induction H; intros u v0 σ0 R; apply running_first in R;
    destruct R as (e1 & σ1 & new & Hstep & R); cbn in Hstep.
  - injection Hstep as <- <- <-. apply finished_stays in R. injection R as _ <- <-. assumption.
  - rewrite H in Hstep. injection Hstep as <- <- <-. rewrite H0 in R. eauto.
  - injection Hstep as <- <- <-. eauto.
  - rewrite H in Hstep. injection Hstep as <- <- <-. eauto.
Qed.

(** The thread alone has a run that finishes as was proven. *)
Theorem ends_reaches (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q -> exists v σ', reaches I ([Running t p], σ) ([Finished t v], σ') /\ Q v σ'.
Proof.
  intros H. induction H.
  - exists a, σ. split; [| assumption].
    eapply reaches_first; [apply moves_one; reflexivity | apply reaches_refl].
  - destruct IHends as (v & σ1 & R & HQ). exists v, σ1. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. cbn. rewrite H, H0. reflexivity.
  - destruct IHends as (v & σ1 & R & HQ). exists v, σ1. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. reflexivity.
  - destruct IHends as (v & σ1 & R & HQ). exists v, σ1. split; [| assumption].
    eapply reaches_first; [| exact R]. apply moves_one. cbn. rewrite H. reflexivity.
Qed.

(** ** The rules of a tracing interpreter *)

(** An interpreter under which the mark of a call's end does nothing. *)
Definition skips_marks (I : interpreter) : Prop :=
  forall t f v σ, perform I t (CallEnded f v) σ = Some (tt, σ).

(** Under the plain interpreter the mark of a call's end does nothing. *)
Lemma plain_skips_marks (C : code) : skips_marks (plain C).
Proof. intros t f v σ. reflexivity. Qed.

(** An operation under a tracing interpreter: what the interpreter below does, and the history with the
    operation added. *)
Lemma ends_perform_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past x σ'
    (Q : A -> state (tracing I) -> Prop) :
  perform I t o σ = Some (x, σ') -> started o x = [] ->
  ends (tracing I) t (k x) (σ', past ++ seen t o x) Q ->
  ends (tracing I) t (Perform o k) (σ, past) Q.
Proof.
  intros H N Hk. eapply ends_perform; [| exact N | exact Hk]. cbn. rewrite H. reflexivity.
Qed.

(** A call under a tracing interpreter: its beginning is added to the history, the function called runs, the
    end of the call is added with what it gave, and then what follows the call runs. *)
Lemma ends_call_traced (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ past p σ'
    (Q : A -> state (tracing I) -> Prop) :
  skips_marks I ->
  call I t f args σ = (p, σ') ->
  ends (tracing I) t p (σ', past ++ [(t, Began f args)])
    (fun v s => ends (tracing I) t (k v) (fst s, snd s ++ [(t, Ended f v)]) Q) ->
  ends (tracing I) t (Call f args k) (σ, past) Q.
Proof.
  intros Skips H Hp. eapply ends_call.
  - cbn. rewrite H. reflexivity.
  - rewrite and_then_assoc. eapply ends_then; [exact Hp |]. intros v s Hk. cbn.
    eapply ends_perform; [| reflexivity | exact Hk]. cbn. rewrite Skips. reflexivity.
Qed.
