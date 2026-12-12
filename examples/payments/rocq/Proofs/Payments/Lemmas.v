Require Export FrFlowGen.Payments.Readings.
Require Export FrFlowGen.Payments.Code.
Require Import FrFlowGen.Payments.Code.Functions.
Require Import FrFlow.Rules.Sequential FrFlow.Rules.Among.

(** What the proofs of the payment stream share: what the code of the consumer's offsets and of the card limits
    computes. Each function of the code is gone through as it runs, alone, from a state in which its arguments
    are read as typed values; of each member this says which function it computes (`Lemmas_<member>_is`). *)

(** ** The consumer's offsets *)

(** `committed` is what the object holds as it. *)
Lemma Lemmas_committed_runs :
  Computes.models Code_offsets_committed (fun state arguments => (ConsumerOffsets_committed state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `commit` moves the committed offset one past the offset given, where it is at it. Every object of another
    class is as it was. *)
Lemma Lemmas_commit thread (before : state) receiver st off :
  read r_ConsumerOffsets (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method CommittedOffset.commit)
       (VList [receiver; vbig off])) before
    (fun outcome after => outcome = inr VUnit /\
       read r_ConsumerOffsets (s_obj after) receiver =
         Some (ite (ConsumerOffsets_committed st = off) (ConsumerOffsets_mk (off + 1)) st) /\
       forall cs, existsb (String.eqb CommittedOffset.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros Hs. pose proof Hs as Hst. read_open Hs. read_plain.
  alone_enter.
  alone_run. alone_branch; alone_run.
  - alone_assign. alone_run. alone_end.
    apply Z.eqb_eq in E. subst z. split; [reflexivity |]. cbn [ConsumerOffsets_committed].
    rewrite ite_true by reflexivity. split; [read_close |].
    intros cs Hcs. exact (put_agree cs _ _ _ _ _ _ Hr Hcs Hput).
  - alone_end. apply Z.eqb_neq in E. split; [reflexivity |]. cbn [ConsumerOffsets_committed].
    rewrite ite_false by exact E. split; [exact Hst |]. intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

Lemma Lemmas_commit_runs :
  Computes.models Code_offsets_commit
    (fun state arguments => (tt, ite (ConsumerOffsets_committed state = fst arguments) (ConsumerOffsets_mk (fst arguments + 1)) state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_commit; exact Hs |]. intros outcome after (-> & Hst & _).
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_offsets_committed (committed : ConsumerOffsets -> Z) :
  Computes.computed Code_offsets_committed (fun state arguments => (committed state, state)) ->
  forall s, committed s = ConsumerOffsets_committed s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_committed_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_offsets_commit (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall s off, commit s off = (tt, ite (ConsumerOffsets_committed s = off) (ConsumerOffsets_mk (off + 1)) s).
Proof. intros H s off. exact (computed_model _ _ _ Lemmas_commit_runs H eq_refl s (off, tt)). Qed.

(** ** The card limits: the code, run *)

(** `d => d.id == id`, in `decided`. *)
Lemma Lemmas_has_id thread (before : state) g vd d id vt :
  read r_Decision (s_obj before) vd = Some d ->
  total Code_run thread
    (Code_run
       (Fn stub_4 [("id#5", vstr id); ("this:java.lang.Object", vt); ("this:payments.CardLimits", vt);
                   ("this:payments.RecordedLimits", vt)] g) (VList [vd])) before
    (fun r after => exists b, r = inr (VBool b) /\ (b = true <-> Decision_id_ d = id) /\ after = before).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end.
  exists (String.eqb s id). split; [reflexivity |]. split; [| reflexivity]. apply String.eqb_eq.
Qed.

(** `d => d.id == id && d.approved`, in `approved`. *)
Lemma Lemmas_approves thread (before : state) g vd d id vt :
  read r_Decision (s_obj before) vd = Some d ->
  total Code_run thread
    (Code_run
       (Fn stub_5 [("id#8", vstr id); ("this:java.lang.Object", vt); ("this:payments.CardLimits", vt);
                   ("this:payments.RecordedLimits", vt)] g) (VList [vd])) before
    (fun r after => exists b, r = inr (VBool b) /\ (b = true <-> Decision_id_ d = id /\ Decision_approved d) /\ after = before).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_branch; alone_run; alone_end.
  - apply String.eqb_eq in E. eexists. split; [reflexivity |]. split; [| reflexivity]. cbn. intuition congruence.
  - apply String.eqb_neq in E. eexists. split; [reflexivity |]. split; [| reflexivity]. cbn. intuition congruence.
Qed.

(** `d => d.approved && d.card == card && d.day == day`, in `spent`. *)
Lemma Lemmas_counted thread (before : state) g vd d card day vt :
  read r_Decision (s_obj before) vd = Some d ->
  total Code_run thread
    (Code_run
       (Fn stub_6 [("card#11", vstr card); ("day#12", vbig day); ("this:java.lang.Object", vt);
                   ("this:payments.CardLimits", vt); ("this:payments.RecordedLimits", vt)] g) (VList [vd])) before
    (fun r after => exists b, r = inr (VBool b) /\
       (b = true <-> Decision_approved d /\ Decision_card d = card /\ Decision_day d = day) /\ after = before).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_branch; alone_run; [alone_branch; alone_run |]; alone_end.
  all: eexists; split; [reflexivity |]; split; [| reflexivity]; cbn.
  - apply String.eqb_eq in E0. rewrite Z.eqb_eq. intuition congruence.
  - apply String.eqb_neq in E0. intuition congruence.
  - intuition congruence.
Qed.

(** `(sum, d) => sum + d.amount`, in `spent`. *)
Lemma Lemmas_added thread (before : state) g sc vd d sum :
  read r_Decision (s_obj before) vd = Some d ->
  total Code_run thread (Code_run (Fn stub_7 sc g) (VList [vbig sum; vd])) before
    (fun r after => r = inr (vbig (sum + Decision_amount d)) /\ after = before).
Proof.
  intros Hd. read_open Hd. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end. auto.
Qed.

(** `decided`: whether a decision is of the id, and nothing changes. *)
Lemma Lemmas_decided thread (before : state) receiver st id :
  read r_CardLimits (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method RecordedLimits.decided)
       (VList [receiver; vstr id])) before
    (fun r after => after = before /\ exists b, r = inr (VBool b) /\
       (b = true <-> exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = id)).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter.
  alone_run.
  eapply (alone_exists Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Decision (s_obj before)
                 (fun d => if excluded_middle_informative (Decision_id_ d = id) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_has_id; exact Hd |]. intros outcome after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros after ->. alone_run. alone_end. subst. split; [reflexivity |]. eexists. split; [reflexivity |].
    rewrite (read_all_existsb _ _ _ _ _ _ Hws (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [CardLimits_decisions]. split; intros (d & Hin & Hd); exists d; (split; [exact Hin |]).
    + apply (proj1 (test_true _)). exact Hd.
    + apply (proj2 (test_true _)). exact Hd.
Qed.

(** `approved`: whether a decision of the id approves, and nothing changes. *)
Lemma Lemmas_approved thread (before : state) receiver st id :
  read r_CardLimits (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method RecordedLimits.approved)
       (VList [receiver; vstr id])) before
    (fun r after => after = before /\ exists b, r = inr (VBool b) /\
       (b = true <-> exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = id /\ Decision_approved d)).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter.
  alone_run.
  eapply (alone_exists Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Decision (s_obj before) (fun d =>
                 if excluded_middle_informative (Decision_id_ d = id /\ Decision_approved d) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_approves; exact Hd |]. intros outcome after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros after ->. alone_run. alone_end. subst. split; [reflexivity |]. eexists. split; [reflexivity |].
    rewrite (read_all_existsb _ _ _ _ _ _ Hws (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [CardLimits_decisions]. split; intros (d & Hin & Hd); exists d; (split; [exact Hin |]).
    + apply (proj1 (test_true _)). exact Hd.
    + apply (proj2 (test_true _)). exact Hd.
Qed.

(** `spent`: the sum of the approved decisions of the card and the day, and nothing changes. *)
Lemma Lemmas_spent thread (before : state) receiver st card day :
  read r_CardLimits (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run
       (Method RecordedLimits.spent)
       (VList [receiver; vstr card; vbig day])) before
    (fun r after => after = before /\ r = inr (vbig (List_foldl (fun sum d => sum + Decision_amount d) 0
       (List_filter (fun d => Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
          (CardLimits_decisions st))))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  unfold List_foldl, List_filter. cbn [CardLimits_decisions].
  alone_enter.
  alone_run.
  eapply (alone_filter Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Decision (s_obj before) (fun d => if excluded_middle_informative
                 (Decision_approved d /\ Decision_card d = card /\ Decision_day d = day) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (d & Hd & _).
    eapply total_wand; [eapply Lemmas_counted; exact Hd |]. intros outcome after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hd. symmetry.
    apply test_of. exact Hb.
  - intros state1 ->. alone_run.
    pose proof (read_all_filter _ _ _ _ _ _ Hws (tested_as_tests r_Decision (s_obj before) ws (fun d =>
      if excluded_middle_informative (Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
      then true else false))) as Hall.
    eapply (alone_fold Code_table Code_classes thread (fun after => after = before))
      with (g := fun acc x => match read r_Z (s_obj before) acc, read r_Decision (s_obj before) x with
                              | Some sum, Some d => vbig (sum + Decision_amount d)
                              | _, _ => acc
                              end)
           (J := fun acc => exists sum, acc = vbig sum);
      [reflexivity | reflexivity | exists 0; reflexivity | |].
    + intros acc x state1 Hin [sum ->] ->. subst. destruct (read_all_in _ _ _ _ _ Hall Hin) as (d & Hd & _).
      eapply total_wand; [eapply Lemmas_added; exact Hd |]. intros r0 after [-> ->]. rewrite Hd. cbn. eauto.
    + intros state1 -> _. alone_run. alone_end. split; [reflexivity |]. f_equal. subst.
      eapply (read_Z_inv (s_obj before)), (read_all_fold r_Decision r_Z); [exact Hall | | reflexivity].
      intros acc b v x Hacc _ Hx. rewrite Hacc, Hx. reflexivity.
Qed.

(** `dailyLimit` is what the object holds as it. *)
Lemma Lemmas_dailyLimit_runs :
  Computes.models Code_limits_dailyLimit (fun state arguments => (CardLimits_dailyLimit state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

(** `Decision(...)`: a new object, read as that decision; every object there was is as it was. *)
Lemma Lemmas_new_Decision thread (before : state) id card day amount b (P : Prop) :
  (b = true <-> P) ->
  total Code_run thread
    (Code_run
       (Method Decision_.apply)
       (VList [VObj (Ref Decision_.class 2); vstr id; vstr card; vbig day; vbig amount; VBool b])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Decision (s_obj after) v = Some (Decision_mk id card day amount P)).
Proof.
  intros HP.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  alone_assign. alone_run.
  alone_assign. alone_run.
  alone_assign. alone_run.
  alone_assign. alone_run.
  alone_made. alone_run. alone_end.
  pose proof (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _
    (put_again _ _ _ _ _ _ Hput Hput0) Hput1) Hput2) Hput3) Hput4) as Hall.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone Hall) |]. read_close.
  apply read_prop_of. exact HP.
Qed.

(** ** The card limits: what each member computes *)

Lemma Lemmas_decided_runs :
  Computes.models Code_limits_decided
    (fun state arguments => ((exists d, In d (CardLimits_decisions state) /\ Decision_id_ d = fst arguments), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_decided; exact Hs |]. intros outcome after (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_approved_runs :
  Computes.models Code_limits_approved
    (fun state arguments => ((exists d, In d (CardLimits_decisions state) /\ Decision_id_ d = fst arguments /\ Decision_approved d), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_approved; exact Hs |]. intros outcome after (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_spent_runs :
  Computes.models Code_limits_spent
    (fun state arguments => (List_foldl (fun sum d => sum + Decision_amount d) 0
      (List_filter (fun d => Decision_approved d /\ Decision_card d = fst arguments /\ Decision_day d = fst (snd arguments))
         (CardLimits_decisions state)), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_spent; exact Hs |]. intros outcome after [-> ->].
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

(** `authorise`: a payment not yet decided is decided, approved exactly when it fits what its card may still
    spend that day, the decision put last; then what is decided of the payment is answered. Every object there
    was of a class other than the limits' is as it was. *)
Lemma Lemmas_authorise thread (before : state) receiver vp st p :
  read r_CardLimits (s_obj before) receiver = Some st -> read r_Payment (s_obj before) vp = Some p ->
  total Code_run thread
    (Code_run (Method RecordedLimits.authorise)
       (VList [receiver; vp])) before
    (fun outcome after =>
       let limits_after := ite (exists d, In d (CardLimits_decisions st) /\ Decision_id_ d = Payment_id_ p) st
         (CardLimits_mk (CardLimits_dailyLimit st) (CardLimits_decisions st ++
            [Decision_mk (Payment_id_ p) (Payment_card p) (Payment_day p) (Payment_amount p)
               (List_foldl (fun sum d => sum + Decision_amount d) 0
                  (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
                     Decision_day d = Payment_day p) (CardLimits_decisions st)) + Payment_amount p <=
                CardLimits_dailyLimit st)])%list) in
       exists b, outcome = inr (VBool b) /\
         (b = true <->
            exists d, In d (CardLimits_decisions limits_after) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d) /\
         read r_CardLimits (s_obj after) receiver = Some limits_after /\
         forall cs, existsb (String.eqb RecordedLimits.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros Hs Hv. rename vp into vp0. pose proof Hs as Hst.
  read_open Hv. read_plain. read_open Hs. read_plain. apply read_list_inv in Hv0 as (ws & -> & Hws).
  alone_enter.
  alone_run.
  alone_called Lemmas_spent; [exact Hst |]. intros outcome state1 [-> Hres].
  match type of Hres with _ = inr (vbig ?n) => remember n as spent eqn:Espent end. subst outcome.
  alone_run.
  alone_called Lemmas_decided; [exact Hst |]. intros outcome state1 (-> & b & -> & Hb).
  alone_run. alone_branch.
  - assert (b = false) as -> by (destruct b; [discriminate | reflexivity]).
    alone_run.
    alone_called Lemmas_new_Decision; [apply Z.leb_le |]. intros outcome state1 (vd & -> & Hext & Hvd).
    alone_run.
    pose proof (Hext _ _ Hr0) as Hlimits. pose proof (Hext _ _ Hr) as Hpayment.
    alone_assign. match goal with |- total _ _ _ ?now _ => rename now into assigned end.
    assert (s_obj assigned r = Some (Payment.class, vs)) as Hpayment0.
    { rewrite (proj2 Hput r); [exact Hpayment |]. intros ->. rewrite Hr in Hr0. discriminate. }
    alone_run.
    assert (read r_CardLimits (s_obj assigned) (VObj (Ref RecordedLimits.class r0)) =
      Some (CardLimits_mk z2 (l ++ [Decision_mk s s0 z1 z0 (spent + z0 <= z2)])%list)) as Hst0.
    { read_close. subst vs1. eapply (read_put _ _ _ _ _ _ _ _ _ Hlimits Hput); [reflexivity |].
      apply read_list_of, read_all_app; [exact (kept_extends (r_list r_Decision) _ _ (VList ws) _ Hws Hext) |].
      apply read_all_cons; [exact Hvd | reflexivity]. }
    alone_called Lemmas_approved; [exact Hst0 |]. intros outcome state3 (-> & b2 & -> & Hb2).
    alone_run. alone_end. subst spent. cbv zeta.
    cbn [CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    exists b2. split; [reflexivity |]. split; [exact Hb2 |]. split; [exact Hst0 |].
    intros cs Hcs r' c fs' Hr' Hin.
    apply (put_agree cs _ _ _ _ _ _ Hlimits Hcs Hput r' c fs'); [apply Hext; exact Hr' | exact Hin].
  - assert (b = true) as -> by (destruct b; [reflexivity | discriminate]).
    alone_run.
    alone_called Lemmas_approved; [exact Hst |]. intros outcome state3 (-> & b2 & -> & Hb2).
    alone_run. alone_end. cbv zeta.
    cbn [CardLimits_decisions CardLimits_dailyLimit Payment_id_ Payment_card Payment_day Payment_amount].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    exists b2. split; [reflexivity |]. split; [exact Hb2 |]. split; [exact Hst |].
    intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

Lemma Lemmas_authorise_runs :
  Computes.models Code_limits_authorise
    (fun state arguments =>
       let limits_after := ite (exists d, In d (CardLimits_decisions state) /\ Decision_id_ d = Payment_id_ (fst arguments)) state
         (CardLimits_mk (CardLimits_dailyLimit state) (CardLimits_decisions state ++
            [Decision_mk (Payment_id_ (fst arguments)) (Payment_card (fst arguments)) (Payment_day (fst arguments)) (Payment_amount (fst arguments))
               (List_foldl (fun sum d => sum + Decision_amount d) 0
                  (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card (fst arguments) /\
                     Decision_day d = Payment_day (fst arguments)) (CardLimits_decisions state)) + Payment_amount (fst arguments) <=
                CardLimits_dailyLimit state)])%list) in
       ((exists d, In d (CardLimits_decisions limits_after) /\ Decision_id_ d = Payment_id_ (fst arguments) /\ Decision_approved d),
        limits_after)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_authorise; [exact Hs | exact Hv] |]. intros outcome after (b & -> & Hb & Hst & _).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hst].
Qed.

Lemma Lemmas_Model_limits_decided (decided : CardLimits -> string -> Prop) :
  Computes.computed Code_limits_decided
    (fun state arguments => (decided state (fst arguments), state)) ->
  forall s id, decided s id = exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ Lemmas_decided_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_limits_approved (approved : CardLimits -> string -> Prop) :
  Computes.computed Code_limits_approved
    (fun state arguments => (approved state (fst arguments), state)) ->
  forall s id, approved s id =
    exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = id /\ Decision_approved d.
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ Lemmas_approved_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_limits_spent (spent : CardLimits -> string -> Z -> Z) :
  Computes.computed Code_limits_spent
    (fun state arguments => (spent state (fst arguments) (fst (snd arguments)), state)) ->
  forall s card day, spent s card day =
    List_foldl (fun sum d => sum + Decision_amount d) 0
      (List_filter (fun d => Decision_approved d /\ Decision_card d = card /\ Decision_day d = day)
         (CardLimits_decisions s)).
Proof.
  intros H s card day. exact (f_equal fst (computed_model _ _ _ Lemmas_spent_runs H eq_refl s (card, (day, tt)))).
Qed.

Lemma Lemmas_Model_limits_dailyLimit (dailyLimit : CardLimits -> Z) :
  Computes.computed Code_limits_dailyLimit (fun state arguments => (dailyLimit state, state)) ->
  forall s, dailyLimit s = CardLimits_dailyLimit s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_dailyLimit_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_limits_authorise (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  forall s p, authorise s p =
    let limits_after := ite (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) s
      (CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++
         [Decision_mk (Payment_id_ p) (Payment_card p) (Payment_day p) (Payment_amount p)
            (List_foldl (fun sum d => sum + Decision_amount d) 0
               (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
                  Decision_day d = Payment_day p) (CardLimits_decisions s)) + Payment_amount p <=
             CardLimits_dailyLimit s)])%list) in
    ((exists d, In d (CardLimits_decisions limits_after) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d), limits_after).
Proof. intros H s p. exact (computed_model _ _ _ Lemmas_authorise_runs H eq_refl s (p, tt)). Qed.

(** Authorising a payment, in its two cases: it was decided, and the answer is what was decided of it and nothing
    changes; or it was not, and a decision of it is put last, approved exactly when the payment fits what its
    card may still spend that day. *)
Lemma Lemmas_authorise_cases (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  forall s p,
  ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) /\
     authorise s p =
       ((exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p /\ Decision_approved d), s)) \/
  (~ (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p) /\
     exists dec, Decision_id_ dec = Payment_id_ p /\ Decision_card dec = Payment_card p /\
       Decision_day dec = Payment_day p /\ Decision_amount dec = Payment_amount p /\
       (Decision_approved dec <->
          List_foldl (fun sum d => sum + Decision_amount d) 0
            (List_filter (fun d => Decision_approved d /\ Decision_card d = Payment_card p /\
               Decision_day d = Payment_day p)
               (CardLimits_decisions s)) + Payment_amount p <=
          CardLimits_dailyLimit s) /\
       authorise s p =
         ((exists d, In d (CardLimits_decisions s ++ [dec])%list /\ Decision_id_ d = Payment_id_ p /\
             Decision_approved d),
          CardLimits_mk (CardLimits_dailyLimit s) (CardLimits_decisions s ++ [dec])%list)).
Proof.
  intros H s p. rewrite (Lemmas_Model_limits_authorise _ H). cbv zeta.
  destruct (classic (exists d, In d (CardLimits_decisions s) /\ Decision_id_ d = Payment_id_ p))
    as [was | wasnt].
  - left. split; [exact was |]. rewrite (ite_true _ _ _ was). reflexivity.
  - right. split; [exact wasnt |]. rewrite (ite_false _ _ _ wasnt).
    refine (ex_intro _ (Decision_mk _ _ _ _ _) _). cbn [Decision_id_ Decision_card Decision_day Decision_amount
      Decision_approved CardLimits_decisions CardLimits_dailyLimit].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [apply iff_refl | reflexivity].
Qed.

(** ** The ledger: the code, run *)

(** `posted`: whether the id is among those marked, and nothing changes. *)
Lemma Lemmas_posted thread (before : state) receiver st id :
  read r_Ledger (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method PostingLedger.posted)
       (VList [receiver; vstr id])) before
    (fun r after => after = before /\ exists b, r = inr (VBool b) /\ (b = true <-> In id (Ledger_marked st))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  apply read_list_inv in Hv0 as (ms & -> & Hms).
  alone_enter.
  alone_run.
  remember (tested_as r_string (s_obj before) (fun m => String.eqb m id)) as same eqn:Esame.
  eapply (alone_contains Code_table Code_classes thread (fun after => after = before)) with (f := same);
    [reflexivity | reflexivity | |].
  - intros y state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hms Hin) as (m & Hm & _). pose proof Hm as Hy.
    apply read_string_inv in Hy. subst y same. apply yields_done. unfold tested_as. rewrite Hm. split; reflexivity.
  - intros after ->. alone_run. alone_end. split; [reflexivity |]. eexists. split; [reflexivity |].
    subst. rewrite (read_all_existsb _ _ _ _ _ _ Hms (tested_as_tests _ _ _ _)). rewrite existsb_exists.
    cbn [Ledger_marked]. split.
    + intros (m & Hin & E). apply String.eqb_eq in E. subst m. exact Hin.
    + intros Hin. exists id. split; [exact Hin | apply String.eqb_refl].
Qed.

(** `x => x.payment == id`, in `postingsOf`. *)
Lemma Lemmas_of_payment thread (before : state) g vx x id vt :
  read r_Posting (s_obj before) vx = Some x ->
  total Code_run thread
    (Code_run
       (Fn stub_2 [("id#6", vstr id); ("this:java.lang.Object", vt); ("this:payments.Ledger", vt);
                   ("this:payments.PostingLedger", vt)] g) (VList [vx])) before
    (fun r after => exists b, r = inr (VBool b) /\ (b = true <-> Posting_payment x = id) /\ after = before).
Proof.
  intros Hx. read_open Hx. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end.
  exists (String.eqb s id). split; [reflexivity |]. split; [| reflexivity]. apply String.eqb_eq.
Qed.

(** `(sum, x) => sum + x.amount`, in `total`. *)
Lemma Lemmas_summed thread (before : state) g sc vx x sum :
  read r_Posting (s_obj before) vx = Some x ->
  total Code_run thread (Code_run (Fn stub_3 sc g) (VList [vbig sum; vx])) before
    (fun r after => r = inr (vbig (sum + Posting_amount x)) /\ after = before).
Proof.
  intros Hx. read_open Hx. read_plain.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end. auto.
Qed.

(** `postingsOf`: the postings of the payment, in their order, and nothing changes. *)
Lemma Lemmas_postingsOf thread (before : state) receiver st id :
  read r_Ledger (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run
       (Method PostingLedger.postingsOf)
       (VList [receiver; vstr id])) before
    (fun r after => after = before /\ exists v, r = inr v /\ read (r_list r_Posting) (s_obj before) v =
       Some (List_filter (fun x => Posting_payment x = id) (Ledger_postings st))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  unfold List_filter. cbn [Ledger_postings].
  alone_enter.
  alone_run.
  eapply (alone_filter Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Posting (s_obj before) (fun x =>
                 if excluded_middle_informative (Posting_payment x = id) then true else false));
    [reflexivity | reflexivity | |].
  - intros y state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hps Hin) as (x & Hx & _).
    eapply total_wand; [eapply Lemmas_of_payment; exact Hx |]. intros outcome after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity]. unfold tested_as. rewrite Hx. symmetry.
    apply test_of. exact Hb.
  - intros state1 ->. alone_run. alone_end. split; [reflexivity |]. eexists. split; [reflexivity |].
    subst. apply read_list_of. exact (read_all_filter _ _ _ _ _ _ Hps (tested_as_tests _ _ _ _)).
Qed.

(** `total`: the sum of every posting, and nothing changes. *)
Lemma Lemmas_total thread (before : state) receiver st :
  read r_Ledger (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method PostingLedger.total)
       (VList [receiver])) before
    (fun r after => after = before /\
       r = inr (vbig (List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings st)))).
Proof.
  intros Hs. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  unfold List_foldl. cbn [Ledger_postings].
  alone_enter.
  alone_run.
  eapply (alone_fold Code_table Code_classes thread (fun after => after = before))
    with (g := fun acc x => match read r_Z (s_obj before) acc, read r_Posting (s_obj before) x with
                            | Some sum, Some p => vbig (sum + Posting_amount p)
                            | _, _ => acc
                            end)
         (J := fun acc => exists sum, acc = vbig sum);
    [reflexivity | reflexivity | exists 0; reflexivity | |].
  - intros acc y state1 Hin [sum ->] ->. destruct (read_all_in _ _ _ _ _ Hps Hin) as (x & Hx & _).
    eapply total_wand; [eapply Lemmas_summed; exact Hx |]. intros r0 after [-> ->]. rewrite Hx. cbn. eauto.
  - intros state1 -> _. alone_run. alone_end. split; [reflexivity |]. f_equal. subst.
    eapply (read_Z_inv (s_obj before)), (read_all_fold r_Posting r_Z); [exact Hps | | reflexivity].
    intros acc b v x Hacc _ Hx. rewrite Hacc, Hx. reflexivity.
Qed.

(** `Account.OfCard(card)`: a new object, read as that account; every object there was is as it was. *)
Lemma Lemmas_new_OfCard thread (before : state) card :
  total Code_run thread
    (Code_run
       (Method OfCard_.apply)
       (VList [VObj (Module OfCard_.class); vstr card])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Account (s_obj after) v = Some (Account_OfCard card)).
Proof.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  apply alone_call, total_then; eapply (alone_init Code_table Code_classes thread Code_functions eq_refl);
    [reflexivity | reflexivity |].
  alone_run. alone_made. alone_run. alone_made. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone (put_again _ _ _ _ _ _ Hput Hput0)) |].
  unfold r_Account. apply read_iso_from. lazy beta iota. apply read_inl.
  eapply read_object_of; [eassumption |]. repeat (eapply read_field_of; [eassumption | |]); reflexivity.
Qed.

(** `Account.OfMerchant(merchant)`: a new object, read as that account; every object there was is as it was. *)
Lemma Lemmas_new_OfMerchant thread (before : state) merchant :
  total Code_run thread
    (Code_run
       (Method OfMerchant_.apply)
       (VList [VObj (Module OfMerchant_.class); vstr merchant])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Account (s_obj after) v = Some (Account_OfMerchant merchant)).
Proof.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  apply alone_call, total_then; eapply (alone_init Code_table Code_classes thread Code_functions eq_refl);
    [reflexivity | reflexivity |].
  alone_run. alone_made. alone_run. alone_made. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone (put_again _ _ _ _ _ _ Hput Hput0)) |].
  unfold r_Account. apply read_iso_from. lazy beta iota. apply read_inr.
  eapply read_object_of; [eassumption |]. repeat (eapply read_field_of; [eassumption | |]); reflexivity.
Qed.

(** `Posting(payment, account, amount)`: a new object, read as that posting; every object there was is as it
    was. *)
Lemma Lemmas_new_Posting thread (before : state) n payment va account amount :
  read r_Account (s_obj before) va = Some account ->
  total Code_run thread
    (Code_run
       (Method Posting_.apply)
       (VList [VObj (Ref Posting_.class n); vstr payment; va; vbig amount])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Posting (s_obj after) v = Some (Posting_mk payment account amount)).
Proof.
  intros Ha.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  alone_assign. alone_run.
  alone_assign. alone_run.
  alone_made. alone_run. alone_end.
  pose proof (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ Hput Hput0) Hput1) Hput2) as Hall.
  pose proof (put_extends _ _ _ _ Hnone Hall) as Hext.
  eexists. split; [reflexivity |]. split; [exact Hext |]. read_close.
  exact (kept_extends r_Account _ _ _ _ Ha Hext).
Qed.

(** `post`: a payment not marked gets its two sides, put last, and its mark, put first; one marked changes
    nothing. Every object there was of a class other than the ledger's is as it was. *)
Lemma Lemmas_post thread (before : state) receiver vp st p :
  read r_Ledger (s_obj before) receiver = Some st -> read r_Payment (s_obj before) vp = Some p ->
  total Code_run thread
    (Code_run (Method PostingLedger.post)
       (VList [receiver; vp])) before
    (fun outcome after => outcome = inr VUnit /\
       read r_Ledger (s_obj after) receiver = Some (ite (In (Payment_id_ p) (Ledger_marked st)) st
         (Ledger_mk (Ledger_postings st ++
            [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
             Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
            (Payment_id_ p :: Ledger_marked st))) /\
       forall cs, existsb (String.eqb PostingLedger.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros Hs Hv. pose proof Hs as Hst.
  read_open Hv. read_plain. read_open Hs. read_plain. apply read_list_inv in Hv as (ps & -> & Hps).
  apply read_list_inv in Hv0 as (ms & -> & Hms).
  alone_enter.
  alone_run.
  alone_called Lemmas_posted; [exact Hst |]. intros outcome state1 (-> & b & -> & Hb).
  alone_run. alone_branch.
  - assert (b = false) as -> by (destruct b; [discriminate | reflexivity]).
    alone_run.
    alone_called Lemmas_new_OfCard. intros outcome state1 (va & -> & Hext1 & Hva).
    pose proof (Hext1 _ _ Hr) as Hpay1. alone_run.
    alone_called Lemmas_new_Posting; [exact Hva |]. intros outcome state2 (vp1 & -> & Hext2 & Hside1).
    pose proof (Hext2 _ _ Hpay1) as Hpay2. alone_run.
    alone_called Lemmas_new_OfMerchant. intros outcome state3 (vb & -> & Hext3 & Hvb).
    pose proof (Hext3 _ _ Hpay2) as Hpay3. alone_run.
    alone_called Lemmas_new_Posting; [exact Hvb |]. intros outcome state4 (vp2 & -> & Hext4 & Hside2).
    pose proof (Hext4 _ _ Hpay3) as Hpay4.
    pose proof (extends_trans _ _ _ (extends_trans _ _ _ (extends_trans _ _ _ Hext1 Hext2) Hext3) Hext4) as Hext.
    pose proof (Hext _ _ Hr0) as Hledger. alone_run.
    alone_assign. match goal with |- total _ _ _ ?now _ => rename now into assigned end.
    assert (s_obj assigned r = Some (Payment.class, vs)) as Hpay5.
    { rewrite (proj2 Hput r); [exact Hpay4 |]. intros ->. rewrite Hr in Hr0. discriminate. }
    alone_run. alone_assign. alone_run. alone_end.
    split; [reflexivity |].
    cbn [Ledger_postings Ledger_marked Payment_id_ Payment_card Payment_merchant Payment_amount].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    pose proof (put_again _ _ _ _ _ _ Hput Hput0) as Hall. subst vs1. split.
    + read_close.
      * eapply (read_put (r_list r_Posting) _ _ _ _ _ _ _ _ Hledger Hall); [reflexivity |].
        apply read_list_of, read_all_app; [exact (kept_extends (r_list r_Posting) _ _ (VList ps) _ Hps Hext) |].
        apply read_all_cons; [| apply read_all_cons; [exact Hside2 | reflexivity]].
        exact (kept_extends r_Posting _ _ _ _ Hside1 (extends_trans _ _ _ Hext3 Hext4)).
      * eapply (read_put (r_list r_string) _ _ _ _ _ _ _ _ Hledger Hall); [reflexivity |].
        apply read_list_of, read_all_cons; [reflexivity |].
        exact (kept_extends (r_list r_string) _ _ (VList ms) _ Hms Hext).
    + intros cs Hcs r' c fs' Hr' Hin.
      apply (put_agree cs _ _ _ _ _ _ Hledger Hcs Hall r' c fs'); [apply Hext; exact Hr' | exact Hin].
  - assert (b = true) as -> by (destruct b; [reflexivity | discriminate]).
    alone_run. alone_end. split; [reflexivity |]. cbn [Ledger_postings Ledger_marked Payment_id_].
    rewrite ite_true by (apply (proj1 Hb); reflexivity). split; [exact Hst |]. intros cs _ r' c fs' Hr' _. exact Hr'.
Qed.

(** ** The ledger: what each member computes *)

Lemma Lemmas_posted_runs :
  Computes.models Code_ledger_posted
    (fun state arguments => (In (fst arguments) (Ledger_marked state), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_posted; exact Hs |]. intros outcome after (-> & b & -> & Hb).
  eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hs].
Qed.

Lemma Lemmas_postingsOf_runs :
  Computes.models Code_ledger_postingsOf
    (fun state arguments => (List_filter (fun x => Posting_payment x = fst arguments) (Ledger_postings state), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_plain.
  eapply total_wand; [eapply Lemmas_postingsOf; exact Hs |]. intros outcome after (-> & v & -> & Hv).
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hs].
Qed.

Lemma Lemmas_total_runs :
  Computes.models Code_ledger_total
    (fun state arguments => (List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings state), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_total; exact Hs |]. intros outcome after [-> ->].
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

Lemma Lemmas_post_runs :
  Computes.models Code_ledger_post
    (fun state arguments => (tt, ite (In (Payment_id_ (fst arguments)) (Ledger_marked state)) state
       (Ledger_mk (Ledger_postings state ++
          [Posting_mk (Payment_id_ (fst arguments)) (Account_OfCard (Payment_card (fst arguments))) (- Payment_amount (fst arguments));
           Posting_mk (Payment_id_ (fst arguments)) (Account_OfMerchant (Payment_merchant (fst arguments)))
             (Payment_amount (fst arguments))])%list
          (Payment_id_ (fst arguments) :: Ledger_marked state)))).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_post; [exact Hs | exact Hv] |]. intros outcome after (-> & Hst & _).
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_ledger_posted (posted : Ledger -> string -> Prop) :
  Computes.computed Code_ledger_posted
    (fun state arguments => (posted state (fst arguments), state)) ->
  forall s id, posted s id = In id (Ledger_marked s).
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ Lemmas_posted_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_ledger_postingsOf (postingsOf : Ledger -> string -> list Posting) :
  Computes.computed Code_ledger_postingsOf
    (fun state arguments => (postingsOf state (fst arguments), state)) ->
  forall s id, postingsOf s id = List_filter (fun x => Posting_payment x = id) (Ledger_postings s).
Proof. intros H s id. exact (f_equal fst (computed_model _ _ _ Lemmas_postingsOf_runs H eq_refl s (id, tt))). Qed.

Lemma Lemmas_Model_ledger_total (total : Ledger -> Z) :
  Computes.computed Code_ledger_total (fun state arguments => (total state, state)) ->
  forall s, total s = List_foldl (fun sum x => sum + Posting_amount x) 0 (Ledger_postings s).
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_total_runs H eq_refl s tt)). Qed.

Lemma Lemmas_Model_ledger_post (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  forall s p, post s p = (tt, ite (In (Payment_id_ p) (Ledger_marked s)) s
    (Ledger_mk (Ledger_postings s ++
       [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
        Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
       (Payment_id_ p :: Ledger_marked s))).
Proof. intros H s p. exact (computed_model _ _ _ Lemmas_post_runs H eq_refl s (p, tt)). Qed.

(** What `post` leaves, by whether the payment was posted already: the ledger as it was, or the ledger with the
    payment's two postings last and the payment marked. *)
Lemma Lemmas_post_cases (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  forall s p,
    (In (Payment_id_ p) (Ledger_marked s) /\ snd (post s p) = s) \/
    (~ In (Payment_id_ p) (Ledger_marked s) /\
     snd (post s p) = Ledger_mk (Ledger_postings s ++
       [Posting_mk (Payment_id_ p) (Account_OfCard (Payment_card p)) (- Payment_amount p);
        Posting_mk (Payment_id_ p) (Account_OfMerchant (Payment_merchant p)) (Payment_amount p)])%list
       (Payment_id_ p :: Ledger_marked s)).
Proof.
  intros H s p. rewrite (Lemmas_Model_ledger_post _ H). cbn [snd].
  destruct (classic (In (Payment_id_ p) (Ledger_marked s))) as [was | wasnt].
  - left. split; [exact was | apply ite_true; exact was].
  - right. split; [exact wasnt | apply ite_false; exact wasnt].
Qed.

(** ** The parts a handler holds, called: by any function the code computes *)

Lemma Lemmas_authorise_called (authorise : CardLimits -> Payment -> Prop * CardLimits) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  forall thread (before : state) receiver vp st p,
  read r_CardLimits (s_obj before) receiver = Some st -> read r_Payment (s_obj before) vp = Some p ->
  total Code_run thread
    (Code_run (Method RecordedLimits.authorise)
       (VList [receiver; vp])) before
    (fun outcome after => exists b, outcome = inr (VBool b) /\ (b = true <-> fst (authorise st p)) /\
       read r_CardLimits (s_obj after) receiver = Some (snd (authorise st p)) /\
       forall cs, existsb (String.eqb RecordedLimits.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros C thread before receiver vp st p Hs Hv. rewrite (Lemmas_Model_limits_authorise _ C).
  eapply total_wand; [eapply Lemmas_authorise; [exact Hs | exact Hv] |]. intros outcome after H. exact H.
Qed.

Lemma Lemmas_post_called (post : Ledger -> Payment -> unit * Ledger) :
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  forall thread (before : state) receiver vp st p,
  read r_Ledger (s_obj before) receiver = Some st -> read r_Payment (s_obj before) vp = Some p ->
  total Code_run thread
    (Code_run (Method PostingLedger.post)
       (VList [receiver; vp])) before
    (fun outcome after => outcome = inr VUnit /\ read r_Ledger (s_obj after) receiver = Some (snd (post st p)) /\
       forall cs, existsb (String.eqb PostingLedger.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros C thread before receiver vp st p Hs Hv. rewrite (Lemmas_Model_ledger_post _ C).
  eapply total_wand; [eapply Lemmas_post; [exact Hs | exact Hv] |]. intros outcome after H. exact H.
Qed.

Lemma Lemmas_commit_called (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall thread (before : state) receiver st off,
  read r_ConsumerOffsets (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run (Method CommittedOffset.commit)
       (VList [receiver; vbig off])) before
    (fun outcome after => outcome = inr VUnit /\ read r_ConsumerOffsets (s_obj after) receiver = Some (snd (commit st off)) /\
       forall cs, existsb (String.eqb CommittedOffset.class) cs = false -> agree cs (s_obj before) (s_obj after)).
Proof.
  intros C thread before receiver st off Hs. rewrite (Lemmas_Model_offsets_commit _ C).
  eapply total_wand; [eapply Lemmas_commit; exact Hs |]. intros outcome after H. exact H.
Qed.

Lemma Lemmas_spent_called (spent : CardLimits -> string -> Z -> Z) :
  Computes.computed Code_limits_spent
    (fun state arguments => (spent state (fst arguments) (fst (snd arguments)), state)) ->
  forall thread (before : state) receiver st card day,
  read r_CardLimits (s_obj before) receiver = Some st ->
  total Code_run thread
    (Code_run
       (Method RecordedLimits.spent)
       (VList [receiver; vstr card; vbig day])) before
    (fun outcome after => after = before /\ outcome = inr (vbig (spent st card day))).
Proof.
  intros C thread before receiver st card day Hs. rewrite (Lemmas_Model_limits_spent _ C).
  eapply total_wand; [eapply Lemmas_spent; exact Hs |]. intros outcome after H. exact H.
Qed.

(** Each of those members is computed by some function: what a holder's proof takes where its claim does not
    mention the member. *)
Lemma Lemmas_authorise_computed :
  exists authorise : CardLimits -> Payment -> Prop * CardLimits,
    Computes.computed Code_limits_authorise
      (fun state arguments => authorise state (fst arguments)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ Lemmas_authorise_runs)].
  intros st [p []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_post_computed :
  exists post : Ledger -> Payment -> unit * Ledger,
    Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ Lemmas_post_runs)].
  intros st [p []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_commit_computed :
  exists commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets,
    Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ Lemmas_commit_runs)].
  intros st [off []]. cbn [fst]. reflexivity.
Qed.

Lemma Lemmas_spent_computed :
  exists spent : CardLimits -> string -> Z -> Z,
    Computes.computed Code_limits_spent
      (fun state arguments => (spent state (fst arguments) (fst (snd arguments)), state)).
Proof.
  eexists. eapply computed_ext; [| exact (models_computed _ _ Lemmas_spent_runs)].
  intros st [card [day []]]. cbn [fst snd]. reflexivity.
Qed.

Lemma Lemmas_dailyLimit_computed :
  exists dailyLimit : CardLimits -> Z,
    Computes.computed Code_limits_dailyLimit (fun state arguments => (dailyLimit state, state)).
Proof. eexists. exact (models_computed _ _ Lemmas_dailyLimit_runs). Qed.

(** ** The payment handler: the code, run *)

(** `handle`, by the functions the code of the limits, the ledger and the offsets computes: the payment is
    authorised, posted if it is approved, and its offset committed; whether it is approved is answered. *)
Lemma Lemmas_handle_runs (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  Computes.models Code_handler_handle
    (fun state arguments =>
       (fst (authorise (PaymentHandler_limits state) (fst arguments)),
        PaymentHandler_mk (snd (authorise (PaymentHandler_limits state) (fst arguments)))
          (ite (fst (authorise (PaymentHandler_limits state) (fst arguments)))
             (snd (post (PaymentHandler_ledger state) (fst arguments))) (PaymentHandler_ledger state))
          (snd (commit (PaymentHandler_offsets state) (Payment_offset (fst arguments)))))).
Proof.
  intros Cauth Cpost Ccommit thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  cbn [fst snd PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets].
  alone_enter.
  alone_run.
  alone_called_as (Lemmas_authorise_called _ Cauth); [exact Hlim | exact Hpay |].
  intros outcome state1 (b & -> & Hb & Hlim1 & Hframe1).
  pose proof (Hframe1 [StreamPaymentHandler.class; Payment.class] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hr (or_introl eq_refl)) as Hr1.
  pose proof (Hsame1 _ _ _ Hr0 (or_intror (or_introl eq_refl))) as Hr01.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_ConsumerOffsets Hoff (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run. alone_branch.
  - alone_run.
    alone_called_as (Lemmas_post_called _ Cpost); [exact Hled1 | exact Hpay1 |].
    intros outcome state2 (-> & Hled2 & Hframe2).
    pose proof (Hframe2 [StreamPaymentHandler.class; Payment.class] eq_refl) as Hsame2.
    pose proof (Hsame2 _ _ _ Hr1 (or_introl eq_refl)) as Hr2.
    pose proof (Hsame2 _ _ _ Hr01 (or_intror (or_introl eq_refl))) as Hr02.
    pose proof (kept r_CardLimits Hlim1 (Hframe2 (touches r_CardLimits) eq_refl)) as Hlim2.
    pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
    alone_run.
    alone_called_as (Lemmas_commit_called _ Ccommit); [exact Hoff2 |].
    intros outcome state3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 [StreamPaymentHandler.class] eq_refl _ _ _ Hr2 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled2 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    read_close; assumption.
  - alone_run.
    alone_called_as (Lemmas_commit_called _ Ccommit); [exact Hoff1 |].
    intros outcome state3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 [StreamPaymentHandler.class] eq_refl _ _ _ Hr1 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim1 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled1 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_handler_handle (handle : PaymentHandler -> Payment -> Prop * PaymentHandler)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_handler_handle
    (fun state arguments => handle state (fst arguments)) ->
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall s p, handle s p =
    (fst (authorise (PaymentHandler_limits s) p),
     PaymentHandler_mk (snd (authorise (PaymentHandler_limits s) p))
       (ite (fst (authorise (PaymentHandler_limits s) p)) (snd (post (PaymentHandler_ledger s) p))
          (PaymentHandler_ledger s))
       (snd (commit (PaymentHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Ca Cp Cc s p. exact (computed_model _ _ _ (Lemmas_handle_runs _ _ _ Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The eager handler: the code, run *)

(** `handle` of the eager handler: the payment's offset is committed, then the payment is authorised, and posted
    if it is approved; whether it is approved is answered. *)
Lemma Lemmas_eager_runs (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  Computes.models Code_eager_handle
    (fun state arguments =>
       (fst (authorise (EagerHandler_limits state) (fst arguments)),
        EagerHandler_mk (snd (authorise (EagerHandler_limits state) (fst arguments)))
          (ite (fst (authorise (EagerHandler_limits state) (fst arguments)))
             (snd (post (EagerHandler_ledger state) (fst arguments))) (EagerHandler_ledger state))
          (snd (commit (EagerHandler_offsets state) (Payment_offset (fst arguments)))))).
Proof.
  intros Cauth Cpost Ccommit thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  cbn [fst snd EagerHandler_limits EagerHandler_ledger EagerHandler_offsets].
  alone_enter.
  alone_run.
  alone_called_as (Lemmas_commit_called _ Ccommit); [exact Hoff |].
  intros outcome state1 (-> & Hoff1 & Hframe1).
  pose proof (Hframe1 [CommitFirstHandler.class; Payment.class] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hr (or_introl eq_refl)) as Hr1.
  pose proof (Hsame1 _ _ _ Hr0 (or_intror (or_introl eq_refl))) as Hr01.
  pose proof (kept r_CardLimits Hlim (Hframe1 (touches r_CardLimits) eq_refl)) as Hlim1.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run.
  alone_called_as (Lemmas_authorise_called _ Cauth); [exact Hlim1 | exact Hpay1 |].
  intros outcome state2 (b & -> & Hb & Hlim2 & Hframe2).
  pose proof (Hframe2 [CommitFirstHandler.class] eq_refl _ _ _ Hr1 (or_introl eq_refl)) as Hr2.
  pose proof (kept r_Ledger Hled1 (Hframe2 (touches r_Ledger) eq_refl)) as Hled2.
  pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
  pose proof (kept r_Payment Hpay1 (Hframe2 (touches r_Payment) eq_refl)) as Hpay2.
  alone_run. alone_branch.
  - alone_run.
    alone_called_as (Lemmas_post_called _ Cpost); [exact Hled2 | exact Hpay2 |].
    intros outcome state3 (-> & Hled3 & Hframe3).
    pose proof (Hframe3 [CommitFirstHandler.class] eq_refl _ _ _ Hr2 (or_introl eq_refl)) as Hr3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_ConsumerOffsets Hoff2 (Hframe3 (touches r_ConsumerOffsets) eq_refl)) as Hoff3.
    alone_run. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_true by (apply (proj1 Hb); reflexivity).
    read_close; assumption.
  - alone_run. alone_end.
    eexists. split; [reflexivity |]. split; [apply read_prop_of; exact Hb |].
    rewrite ite_false by (intros D; apply (proj2 Hb) in D; discriminate).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_eager_handle (handle : EagerHandler -> Payment -> Prop * EagerHandler)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_eager_handle
    (fun state arguments => handle state (fst arguments)) ->
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall s p, handle s p =
    (fst (authorise (EagerHandler_limits s) p),
     EagerHandler_mk (snd (authorise (EagerHandler_limits s) p))
       (ite (fst (authorise (EagerHandler_limits s) p)) (snd (post (EagerHandler_ledger s) p))
          (EagerHandler_ledger s))
       (snd (commit (EagerHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Ca Cp Cc s p. exact (computed_model _ _ _ (Lemmas_eager_runs _ _ _ Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The hasty handler: the code, run *)

Lemma Lemmas_hasty_runs (spent : CardLimits -> string -> Z -> Z) (dailyLimit : CardLimits -> Z)
    (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_limits_spent
    (fun state arguments => (spent state (fst arguments) (fst (snd arguments)), state)) ->
  Computes.computed Code_limits_dailyLimit (fun state arguments => (dailyLimit state, state)) ->
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  Computes.models Code_hasty_handle
    (fun state arguments =>
       let fits := spent (HastyHandler_limits state) (Payment_card (fst arguments)) (Payment_day (fst arguments)) +
         Payment_amount (fst arguments) <= dailyLimit (HastyHandler_limits state) in
       (fits,
        HastyHandler_mk (snd (authorise (HastyHandler_limits state) (fst arguments)))
          (ite fits (snd (post (HastyHandler_ledger state) (fst arguments))) (HastyHandler_ledger state))
          (snd (commit (HastyHandler_offsets state) (Payment_offset (fst arguments)))))).
Proof.
  intros Cspent Climit Cauth Cpost Ccommit thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. rename v into vp.
  cbv zeta. rewrite (Lemmas_Model_limits_dailyLimit _ Climit).
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  pose proof Hlim as Hlimits. read_open Hlimits. read_plain.
  match type of Hlim with _ = Some ?x => set (lim := x) in * end.
  cbn [fst snd HastyHandler_limits HastyHandler_ledger HastyHandler_offsets].
  alone_enter.
  alone_run.
  alone_called_as (Lemmas_spent_called _ Cspent); [exact Hlim |].
  intros outcome state1 [-> ->].
  match goal with H : s_obj _ _ = Some ("payments.CheckThenActHandler", _) |- _ => rename H into Hthis end.
  match goal with H : s_obj _ _ = Some ("payments.Payment", _) |- _ => rename H into Hpaid end.
  alone_run.
  alone_called_as (Lemmas_authorise_called _ Cauth); [exact Hlim | exact Hpay |].
  intros outcome state1 (b & -> & Hb & Hlim1 & Hframe1).
  pose proof (Hframe1 [CheckThenActHandler.class; Payment.class] eq_refl) as Hsame1.
  pose proof (Hsame1 _ _ _ Hthis (or_introl eq_refl)) as Hthis1.
  pose proof (Hsame1 _ _ _ Hpaid (or_intror (or_introl eq_refl))) as Hpaid1.
  pose proof (kept r_Ledger Hled (Hframe1 (touches r_Ledger) eq_refl)) as Hled1.
  pose proof (kept r_ConsumerOffsets Hoff (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1.
  pose proof (kept r_Payment Hpay (Hframe1 (touches r_Payment) eq_refl)) as Hpay1.
  alone_run. alone_branch.
  - alone_run.
    alone_called_as (Lemmas_post_called _ Cpost); [exact Hled1 | exact Hpay1 |].
    intros outcome state2 (-> & Hled2 & Hframe2).
    pose proof (Hframe2 [CheckThenActHandler.class; Payment.class] eq_refl) as Hsame2.
    pose proof (Hsame2 _ _ _ Hthis1 (or_introl eq_refl)) as Hthis2.
    pose proof (Hsame2 _ _ _ Hpaid1 (or_intror (or_introl eq_refl))) as Hpaid2.
    pose proof (kept r_CardLimits Hlim1 (Hframe2 (touches r_CardLimits) eq_refl)) as Hlim2.
    pose proof (kept r_ConsumerOffsets Hoff1 (Hframe2 (touches r_ConsumerOffsets) eq_refl)) as Hoff2.
    alone_run.
    alone_called_as (Lemmas_commit_called _ Ccommit); [exact Hoff2 |].
    intros outcome state3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 [CheckThenActHandler.class] eq_refl _ _ _ Hthis2 (or_introl eq_refl)) as Hthis3.
    pose proof (kept r_CardLimits Hlim2 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled2 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run. alone_end.
    eexists. split; [reflexivity |].
    split; [apply read_prop_of; split; [intros _; apply Z.leb_le; exact E | reflexivity] |].
    rewrite ite_true by (apply Z.leb_le; exact E).
    read_close; assumption.
  - alone_run.
    alone_called_as (Lemmas_commit_called _ Ccommit); [exact Hoff1 |].
    intros outcome state3 (-> & Hoff3 & Hframe3).
    pose proof (Hframe3 [CheckThenActHandler.class] eq_refl _ _ _ Hthis1 (or_introl eq_refl)) as Hthis3.
    pose proof (kept r_CardLimits Hlim1 (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3.
    pose proof (kept r_Ledger Hled1 (Hframe3 (touches r_Ledger) eq_refl)) as Hled3.
    alone_run. alone_end.
    eexists. split; [reflexivity |].
    split; [apply read_prop_of; split; [discriminate | intros H; exfalso; revert H; apply Z.lt_nge, Z.leb_gt; exact E] |].
    rewrite ite_false by (apply Z.lt_nge, Z.leb_gt; exact E).
    read_close; assumption.
Qed.

Lemma Lemmas_Model_hasty_handle (handle : HastyHandler -> Payment -> Prop * HastyHandler)
    (spent : CardLimits -> string -> Z -> Z) (dailyLimit : CardLimits -> Z)
    (authorise : CardLimits -> Payment -> Prop * CardLimits) (post : Ledger -> Payment -> unit * Ledger)
    (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets) :
  Computes.computed Code_hasty_handle
    (fun state arguments => handle state (fst arguments)) ->
  Computes.computed Code_limits_spent
    (fun state arguments => (spent state (fst arguments) (fst (snd arguments)), state)) ->
  Computes.computed Code_limits_dailyLimit (fun state arguments => (dailyLimit state, state)) ->
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall s p, handle s p =
    (spent (HastyHandler_limits s) (Payment_card p) (Payment_day p) + Payment_amount p <=
       dailyLimit (HastyHandler_limits s),
     HastyHandler_mk (snd (authorise (HastyHandler_limits s) p))
       (ite (spent (HastyHandler_limits s) (Payment_card p) (Payment_day p) + Payment_amount p <=
               dailyLimit (HastyHandler_limits s))
          (snd (post (HastyHandler_ledger s) p)) (HastyHandler_ledger s))
       (snd (commit (HastyHandler_offsets s) (Payment_offset p)))).
Proof.
  intros H Cs Cd Ca Cp Cc s p.
  exact (computed_model _ _ _ (Lemmas_hasty_runs _ _ _ _ _ Cs Cd Ca Cp Cc) H eq_refl s (p, tt)).
Qed.

(** ** The payment handler among other callers

    `handle` calls `authorise`, `post` and `commit` of what it holds: each such call is a step, and other
    callers may have changed the handler's parts before it. What is relied on of their moves (`Rt`) and
    guaranteed of each step (`Gt`) is said over the handler read as typed values. *)

(** `handle` gone through among others: where each step is guaranteed from what the others' moves before it
    are relied on to be, the method runs to its end, each step guaranteed. The premise follows the code: the
    payment is authorised; if approved it is posted; its offset is committed. *)
Lemma Lemmas_handle_goes (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets)
    (Rt Gt : PaymentHandler -> PaymentHandler -> Prop) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall (s0 : PaymentHandler) (p : Payment),
  (forall s1, Rt s0 s1 ->
     let a1 := PaymentHandler_mk (snd (authorise (PaymentHandler_limits s1) p)) (PaymentHandler_ledger s1)
                 (PaymentHandler_offsets s1) in
     Gt s1 a1 /\
     (fst (authorise (PaymentHandler_limits s1) p) -> forall s2, Rt a1 s2 ->
        let a2 := PaymentHandler_mk (PaymentHandler_limits s2) (snd (post (PaymentHandler_ledger s2) p))
                    (PaymentHandler_offsets s2) in
        Gt s2 a2 /\
        forall s3, Rt a2 s3 ->
          Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                   (snd (commit (PaymentHandler_offsets s3) (Payment_offset p))))) /\
     (~ fst (authorise (PaymentHandler_limits s1) p) -> forall s3, Rt a1 s3 ->
        Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                 (snd (commit (PaymentHandler_offsets s3) (Payment_offset p)))))) ->
  forall thread (before : state) receiver arguments,
  Computes.called Code_handler_handle thread before receiver arguments s0 (p, tt) ->
  total Code_run thread
    (others := stepping
       (calls_of Code_table
       [RecordedLimits.authorise;
        PostingLedger.post;
        CommittedOffset.commit])
       (relies Code_handler_handle (vals Code_table) thread receiver arguments (p, tt) Rt)
       (guarantees Code_handler_handle receiver Gt))
    (Code_run
       (Method StreamPaymentHandler.handle)
       (VList (receiver :: arguments))) before
    (fun r after => exists v outcome st', r = inr v /\ gave Code_handler_handle after receiver v outcome st').
Proof.
  intros Cauth Cpost Ccommit s0 p VC thread before receiver arguments (_ & Hs & Hargs). pose proof Hs as Hs0.
  pose proof Hargs as Hargs0. read_args Hargs. rename v into vp.
  read_open Hs. rename Hv0 into Hlim, Hv1 into Hled, Hv2 into Hoff, Hv into Hpay.
  read_ref Hlim. read_ref Hled. read_ref Hoff. pose proof Hpay as Hpayment. read_open Hpayment. read_plain.
  alone_enter.
  alone_run.
  match type of Hpay with _ = Some ?x => set (p := x) in * end.
  among_moved Hs0.
  match type of Hleft with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim1, b into led1, c into off1 end.
  destruct (VC _ Hrelied) as (HG1 & VCyes & VCno). clear VC.
  cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
  among_called_as (Lemmas_authorise_called _ Cauth);
    [eassumption | eassumption |].
  intros outcome state1 (b & -> & Hb & Hlim1 & Hframe1).
  match goal with H : read r_Ledger (s_obj _) _ = _ |- _ =>
    pose proof (kept r_Ledger H (Hframe1 (touches r_Ledger) eq_refl)) as Hled1 end.
  match goal with H : read r_ConsumerOffsets (s_obj _) _ = _ |- _ =>
    pose proof (kept r_ConsumerOffsets H (Hframe1 (touches r_ConsumerOffsets) eq_refl)) as Hoff1 end.
  match goal with H : read r_Payment (s_obj _) _ = _ |- _ =>
    pose proof (kept r_Payment H (Hframe1 (touches r_Payment) eq_refl)) as Hpay1 end.
  alone_untouched Hframe1.
  match type of Hs0 with read _ _ ?this = _ =>
    assert (read r_PaymentHandler (s_obj state1) this = Some (PaymentHandler_mk (snd (authorise lim1 p)) led1 off1))
      as Hafter1 by (read_close; eassumption) end.
  split; [among_guarantee; eauto 8 |].
  alone_run. alone_branch.
  - alone_run.
    among_moved Hafter1.
    match type of Hleft0 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim2, b into led2, c into off2 end.
    destruct (VCyes (proj1 Hb eq_refl) _ Hrelied0) as (HG2 & VC3). clear VCyes VCno.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as (Lemmas_post_called _ Cpost);
      [eassumption | eassumption |].
    intros outcome state3 (-> & Hled3 & Hframe3).
    match goal with H : read r_CardLimits (s_obj _) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe3 (touches r_CardLimits) eq_refl)) as Hlim3 end.
    match goal with H : read r_ConsumerOffsets (s_obj _) _ = _ |- _ =>
      pose proof (kept r_ConsumerOffsets H (Hframe3 (touches r_ConsumerOffsets) eq_refl)) as Hoff3 end.
    alone_untouched Hframe3.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj state3) this = Some (PaymentHandler_mk lim2 (snd (post led2 p)) off2))
        as Hafter2 by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run.
    among_moved Hafter2.
    match type of Hleft1 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim3, b into led3, c into off3 end.
    pose proof (VC3 _ Hrelied1) as HG3. clear VC3.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as (Lemmas_commit_called _ Ccommit); [eassumption |].
    intros outcome state5 (-> & Hoff5 & Hframe5).
    match goal with H : read r_CardLimits (s_obj _) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe5 (touches r_CardLimits) eq_refl)) as Hlim5 end.
    match goal with H : read r_Ledger (s_obj _) _ = _ |- _ =>
      pose proof (kept r_Ledger H (Hframe5 (touches r_Ledger) eq_refl)) as Hled5 end.
    alone_untouched Hframe5.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj state5) this =
        Some (PaymentHandler_mk lim3 led3 (snd (commit off3 (Payment_offset p))))) as Hafter3
        by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run. alone_end.
    eexists _, _, _. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hafter3].
  - alone_run.
    assert (~ fst (authorise lim1 p)) as Hno by (intros D; apply (proj2 Hb) in D; discriminate).
    pose proof (VCno Hno) as VC3. clear VCyes VCno.
    among_moved Hafter1.
    match type of Hleft0 with _ = Some (PaymentHandler_mk ?a ?b ?c) => rename a into lim3, b into led3, c into off3 end.
    pose proof (VC3 _ Hrelied0) as HG3. clear VC3.
    cbn [PaymentHandler_limits PaymentHandler_ledger PaymentHandler_offsets] in *.
    among_called_as (Lemmas_commit_called _ Ccommit); [eassumption |].
    intros outcome state3 (-> & Hoff5 & Hframe5).
    match goal with H : read r_CardLimits (s_obj _) _ = _ |- _ =>
      pose proof (kept r_CardLimits H (Hframe5 (touches r_CardLimits) eq_refl)) as Hlim5 end.
    match goal with H : read r_Ledger (s_obj _) _ = _ |- _ =>
      pose proof (kept r_Ledger H (Hframe5 (touches r_Ledger) eq_refl)) as Hled5 end.
    alone_untouched Hframe5.
    match type of Hs0 with read _ _ ?this = _ =>
      assert (read r_PaymentHandler (s_obj state3) this =
        Some (PaymentHandler_mk lim3 led3 (snd (commit off3 (Payment_offset p))))) as Hafter3
        by (read_close; eassumption) end.
    split; [among_guarantee; eauto 8 |].
    alone_run. alone_end.
    eexists _, _, _. split; [reflexivity |]. split; [apply read_prop_of; exact Hb | exact Hafter3].
Qed.

(** In every run of `handle` among others in which each of the others' moves is one relied on, each step is one
    guaranteed. *)
Lemma Lemmas_handle_among (authorise : CardLimits -> Payment -> Prop * CardLimits)
    (post : Ledger -> Payment -> unit * Ledger) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets)
    (Rt Gt : PaymentHandler -> PaymentHandler -> Prop) :
  Computes.computed Code_limits_authorise
    (fun state arguments => authorise state (fst arguments)) ->
  Computes.computed Code_ledger_post (fun state arguments => post state (fst arguments)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  forall (s0 : PaymentHandler) (p : Payment),
  (forall s1, Rt s0 s1 ->
     let a1 := PaymentHandler_mk (snd (authorise (PaymentHandler_limits s1) p)) (PaymentHandler_ledger s1)
                 (PaymentHandler_offsets s1) in
     Gt s1 a1 /\
     (fst (authorise (PaymentHandler_limits s1) p) -> forall s2, Rt a1 s2 ->
        let a2 := PaymentHandler_mk (PaymentHandler_limits s2) (snd (post (PaymentHandler_ledger s2) p))
                    (PaymentHandler_offsets s2) in
        Gt s2 a2 /\
        forall s3, Rt a2 s3 ->
          Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                   (snd (commit (PaymentHandler_offsets s3) (Payment_offset p))))) /\
     (~ fst (authorise (PaymentHandler_limits s1) p) -> forall s3, Rt a1 s3 ->
        Gt s3 (PaymentHandler_mk (PaymentHandler_limits s3) (PaymentHandler_ledger s3)
                 (snd (commit (PaymentHandler_offsets s3) (Payment_offset p)))))) ->
  Computes.among_all Code_handler_handle
    (calls_of Code_table
    [RecordedLimits.authorise;
     PostingLedger.post;
     CommittedOffset.commit])
    (vals Code_table) s0 (p, tt)
    (fun x => (forall m, In m (snd (snd x)) -> Rt (fst m) (snd m)) ->
          forall m, In m (fst (snd x)) -> Gt (fst m) (snd m)).
Proof.
  intros Cauth Cpost Ccommit s0 p VC. apply among_rg; [reflexivity | |].
  - intros thread before receiver arguments Hc.
    apply (Lemmas_handle_goes authorise post commit (fun _ _ => True) (fun _ _ => True) Cauth Cpost Ccommit s0 p);
      [| exact Hc]. cbv zeta. tauto.
  - intros thread before receiver arguments Hc. eapply total_wand;
      [exact (Lemmas_handle_goes authorise post commit Rt Gt Cauth Cpost Ccommit s0 p VC thread before receiver arguments Hc) |].
    auto.
Qed.
