Require Export FrFlowGen.Rates.Readings.
Require Export FrFlowGen.Rates.Code.
Require Import FrFlowGen.Rates.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `least` is what the object holds as it. *)
Lemma Lemmas_least_runs :
  Computes.models Code_rates_least (fun state arguments => (Rating_least state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [exact Hv | exact Hst].
Qed.

Lemma Lemmas_Model_rates_least (least : Rating -> Z) :
  Computes.computed Code_rates_least (fun state arguments => (least state, state)) ->
  forall s, least s = Rating_least s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_least_runs H eq_refl s tt)). Qed.

(** `fee`, of a parcel: nothing if it is collected, the fee if it is posted, the fee and the surcharge if a
    courier brings it. The match compares the parcel's delivery with the object the enum's module holds for
    `Collected`, by the `equals` of the delivery's class, then tests its class. Nothing is changed. *)
Lemma Lemmas_fee thread (before : state) receiver vp st p :
  cases_made e_Delivery (s_obj before) ->
  read r_Rating (s_obj before) receiver = Some st -> read r_Parcel (s_obj before) vp = Some p ->
  total Code_run thread
    (Code_run
       (Method ListedRates.fee) (VList [receiver; vp])) before
    (fun r after =>
       r = inr (vbig (match Parcel_delivery p with
                      | Delivery_Collected => 0
                      | Delivery_Posted fee => fee
                      | Delivery_Courier fee surcharge => fee + surcharge
                      end)) /\ after = before).
Proof.
  intros Hcased Hs Hp. read_ref Hs. read_open Hp. cased_open Hcased e_Delivery. read_enum Hv; read_plain;
    alone_enter; alone_run.
  - alone_end. split; reflexivity.
  - alone_compare. alone_run. alone_compared.
    alone_run. alone_into. alone_run. alone_end.
    alone_run. alone_into. alone_run. alone_end.
    alone_run. alone_end. split; reflexivity.
  - alone_compare. alone_run. alone_compared.
    alone_run. alone_end. split; reflexivity.
Qed.

Lemma Lemmas_fee_runs :
  Computes.models Code_rates_fee
    (fun state arguments =>
       (match Parcel_delivery (fst arguments) with
        | Delivery_Collected => 0
        | Delivery_Posted fee => fee
        | Delivery_Courier fee surcharge => fee + surcharge
        end, state)).
Proof.
  intros thread before receiver arguments st a ((_ & Hcased) & Hs & Hargs). read_args Hargs.
  eapply total_wand; [eapply Lemmas_fee; [exact (Hcased e_Delivery ltac:(lazy; tauto)) | exact Hs | exact Hv] |].
  intros r after [-> ->]. eexists. split; [reflexivity |]. split; [reflexivity | exact Hs].
Qed.

Lemma Lemmas_Model_rates_fee (fee : Rating -> Parcel -> Z) :
  Computes.computed Code_rates_fee
    (fun state arguments => (fee state (fst arguments), state)) ->
  forall s p, fee s p = match Parcel_delivery p with
                        | Delivery_Collected => 0
                        | Delivery_Posted fee => fee
                        | Delivery_Courier fee surcharge => fee + surcharge
                        end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ Lemmas_fee_runs H eq_refl s (p, tt))). Qed.

Lemma Lemmas_charge_runs :
  Computes.models Code_rates_charge
    (fun state arguments =>
       let fee := match Parcel_delivery (fst arguments) with
                  | Delivery_Collected => 0
                  | Delivery_Posted fee => fee
                  | Delivery_Courier fee surcharge => fee + surcharge
                  end in
       (match Parcel_voucher (fst arguments) with
        | Some worth => if Z.ltb (fee - worth) (Rating_least state) then Rating_least state else fee - worth
        | None => fee
        end, state)).
Proof.
  intros thread before receiver arguments st a ((_ & Hcased) & Hs & Hargs). read_args Hargs. rename v into vp.
  pose proof (Hcased e_Delivery ltac:(lazy; tauto)) as Hd. pose proof Hs as Hst. pose proof Hv as Hpar.
  read_open Hs. read_open Hv. apply read_option_inv in Hv2. destruct o as [worth |].
  - destruct Hv2 as (x & -> & Hx). read_plain.
    alone_enter. alone_run.
    alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros outcome state1 [-> ->]. alone_run.
    alone_branch; alone_run.
    + alone_end. eexists. split; [reflexivity |]. split; [| exact Hst]. cbn. rewrite E. reflexivity.
    + alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros outcome state1 [-> ->]. alone_run.
      alone_end. eexists. split; [reflexivity |]. split; [| exact Hst]. cbn. rewrite E. reflexivity.
  - subst v1. alone_enter. alone_run.
    alone_called Lemmas_fee; [exact Hd | exact Hst | exact Hpar |]. intros outcome state1 [-> ->]. alone_run.
    alone_end. eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_rates_charge (charge : Rating -> Parcel -> Z) :
  Computes.computed Code_rates_charge
    (fun state arguments => (charge state (fst arguments), state)) ->
  forall s p,
    charge s p =
    match Parcel_voucher p with
    | Some worth =>
        if Z.ltb (match Parcel_delivery p with
                  | Delivery_Collected => 0
                  | Delivery_Posted fee => fee
                  | Delivery_Courier fee surcharge => fee + surcharge
                  end - worth) (Rating_least s)
        then Rating_least s
        else match Parcel_delivery p with
             | Delivery_Collected => 0
             | Delivery_Posted fee => fee
             | Delivery_Courier fee surcharge => fee + surcharge
             end - worth
    | None => match Parcel_delivery p with
              | Delivery_Collected => 0
              | Delivery_Posted fee => fee
              | Delivery_Courier fee surcharge => fee + surcharge
              end
    end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ Lemmas_charge_runs H eq_refl s (p, tt))). Qed.

(** `brought`, of a parcel: whether it is anything but collected. The match compares the parcel's delivery
    with the object the enum's module holds for `Collected`. Nothing is changed. *)
Lemma Lemmas_brought_runs :
  Computes.models Code_rates_brought
    (fun state arguments => (match Parcel_delivery (fst arguments) with Delivery_Collected => False | _ => True end, state)).
Proof.
  intros thread before receiver arguments st a ((_ & Hcased) & Hs & Hargs). read_args Hargs. rename Hv into Hp.
  pose proof (Hcased e_Delivery ltac:(lazy; tauto)) as Hd. pose proof Hs as Hst.
  read_ref Hs. read_open Hp. cased_open Hd e_Delivery. read_enum Hv; read_plain;
    alone_enter; alone_run.
  - alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. split; [discriminate | intros []].
  - alone_compare. alone_run. alone_compared.
    alone_run. alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. tauto.
  - alone_compare. alone_run. alone_compared.
    alone_run. alone_end. eexists. split; [reflexivity |]. split; [| exact Hst].
    apply read_prop_of. cbn. tauto.
Qed.

Lemma Lemmas_Model_rates_brought (brought : Rating -> Parcel -> Prop) :
  Computes.computed Code_rates_brought
    (fun state arguments => (brought state (fst arguments), state)) ->
  forall s p, brought s p = match Parcel_delivery p with Delivery_Collected => False | _ => True end.
Proof. intros H s p. exact (f_equal fst (computed_model _ _ _ Lemmas_brought_runs H eq_refl s (p, tt))). Qed.

(** `Delivery`'s module, named for the first time by a thread alone, from the state a run starts in (its
    object with the fields its class gives it, `Run.state0`): its initialiser makes the case `Collected` and
    the module holds it, as `e_Delivery` says. *)
Lemma Lemmas_Delivery_made thread (before : state) :
  s_obj before 1 = Some (Delivery_.class,
                    Meaning.fields_of Code_table Delivery_.class) ->
  total Code_run thread (Meaning.module_obj Code_table Delivery_.class) before
    (fun r after => r = Ok (vref Delivery_.class 1) /\ cases_made e_Delivery (s_obj after)).
Proof.
  intros Hm. unfold Delivery_.class in *. unfold Meaning.module_obj.
  replace (Meaning.fields_of Code_table "frflow.eval.prices.Rates$.Delivery$")
    with [("Collected", VObj Null : val)] in Hm by (vm_compute; reflexivity).
  replace (module_at Code_table "frflow.eval.prices.Rates$.Delivery$") with (Some 1%nat)
    by (vm_compute; reflexivity).
  replace (needs_init Code_table "frflow.eval.prices.Rates$.Delivery$") with true by (vm_compute; reflexivity).
  unfold Meaning.module_init, and_then_value, perform. cbn [and_then].
  (* The thread holds the initialisation, and runs the initialiser. *)
  eapply alone_entering; [exact Hm | reflexivity | reflexivity |]. cbn [and_then].
  pose proof (set_obj_same before 1 ("frflow.eval.prices.Rates$.Delivery$",
    with_field [("Collected", VObj Null)] (entered init_field) (VTid thread))) as Hm1.
  apply alone_call, total_then.
  eapply (alone_init Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run.
  (* The initialiser names the module it initialises: to the thread it is as good as initialised. *)
  eapply alone_reentered; [exact Hm1 | reflexivity | reflexivity |]. cbn [and_then]. alone_run.
  (* `$new` makes the case's object, of a class written in it; its initialisers run. *)
  alone_into. alone_run.
  alone_op. apply alone_fresh. intros r state2 Hnone Hput. pose proof (proj1 Hput) as Hr. cbn [and_then].
  assert (r <> 1%nat) as Hne by (intros ->; rewrite set_obj_same in Hnone; discriminate Hnone).
  pose proof (eq_trans (proj2 Hput 1%nat ltac:(congruence)) Hm1) as Hm2.
  apply alone_call, total_then.
  eapply (alone_init_among Code_table Code_classes thread Code_functions eq_refl);
    [reflexivity | reflexivity | exact Hr | reflexivity |].
  alone_run. apply alone_call, total_then.
  eapply (alone_init_among Code_table Code_classes thread Code_functions eq_refl);
    [reflexivity | reflexivity | exact Hr | reflexivity |].
  alone_run. alone_made. alone_run. alone_made. alone_run.
  apply total_done. cbn [and_then]. alone_run.
  (* The module's field is assigned the object, and the module is initialised. *)
  unfold Prims.set_field, Meaning.set_field.
  replace (Meaning.volatile Code_table "frflow.eval.prices.Rates$.Delivery$" "Collected") with false
    by (vm_compute; reflexivity).
  unfold and_then_value, perform. cbn [and_then].
  eapply alone_mark; [exact Hm2 | reflexivity |]. cbn [and_then].
  eapply alone_set; [apply set_obj_same | left; reflexivity |]. cbn [and_then].
  alone_run. apply total_done. cbn [and_then].
  eapply alone_set; [apply set_obj_same | right; reflexivity |]. cbn [and_then].
  apply total_done. split; [reflexivity |].
  eexists. split; [apply set_obj_same |]. split; [reflexivity |]. split.
  - intros n [<- | []]. exists r. eexists. split; [reflexivity |].
    rewrite !set_obj_other by exact Hne. exact Hr.
  - intros n n' v [<- | []] [<- | []] _ _. reflexivity.
Qed.
