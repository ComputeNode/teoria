Require Import FrFlowGen.Loads.aLoadIsTwiceTheCountAndTheTare.Spec.
Require Import Proofs.Loads.Lemmas.

Lemma aLoadIsTwiceTheCountAndTheTare_Proofs_impl : aLoadIsTwiceTheCountAndTheTare_Obl_impl.
Proof.
  unfold aLoadIsTwiceTheCountAndTheTare_Obl_impl, aLoadIsTwiceTheCountAndTheTare_claim.
  intros of_ tare computed_of computed_tare s count.
  rewrite (Lemmas_Model_load_of of_ computed_of), (Lemmas_Model_load_tare tare computed_tare). reflexivity.
Qed.
