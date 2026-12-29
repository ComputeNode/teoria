Require Import FrFlowGen.Labels.aNameIsShownInCapitals.Spec.
Require Import Proofs.Labels.Lemmas.

Lemma aNameIsShownInCapitals_Proofs_impl : aNameIsShownInCapitals_Obl_impl.
Proof.
  unfold aNameIsShownInCapitals_Obl_impl, aNameIsShownInCapitals_claim.
  intros lib shown capitals computed stated s name.
  exact (Lemmas_Model_labels_shown lib capitals shown stated computed s name).
Qed.
