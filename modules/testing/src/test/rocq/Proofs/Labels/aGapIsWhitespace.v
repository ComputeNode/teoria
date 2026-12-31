Require Import FrFlowGen.Labels.aGapIsWhitespace.Spec.
Require Import Proofs.Labels.Lemmas.

Lemma aGapIsWhitespace_Proofs_impl : aGapIsWhitespace_Obl_impl.
Proof.
  unfold aGapIsWhitespace_Obl_impl, aGapIsWhitespace_claim.
  intros lib gap whitespace computed stated s character.
  exact (Lemmas_Model_labels_gap lib whitespace gap stated computed s character).
Qed.
