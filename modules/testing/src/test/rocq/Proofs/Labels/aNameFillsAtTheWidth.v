Require Import FrFlowGen.Labels.aNameFillsAtTheWidth.Spec.
Require Import Proofs.Labels.Lemmas.

Lemma aNameFillsAtTheWidth_Proofs_impl : aNameFillsAtTheWidth_Obl_impl.
Proof.
  unfold aNameFillsAtTheWidth_Obl_impl, aNameFillsAtTheWidth_claim.
  intros fills width computed_fills computed_width s length.
  rewrite (Lemmas_Model_labels_fills fills computed_fills), (Lemmas_Model_labels_width width computed_width).
  reflexivity.
Qed.
