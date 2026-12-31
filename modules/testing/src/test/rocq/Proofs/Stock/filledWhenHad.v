Require Import FrFlowGen.Stock.filledWhenHad.Spec.
Require Import Proofs.Stock.Lemmas.

Lemma filledWhenHad_Proofs_impl : filledWhenHad_Obl_impl.
Proof.
  unfold filledWhenHad_Obl_impl, filledWhenHad_claim, takenWhenHad_claim.
  intros lib held fill units take computed_held computed_fill _ stated_take taken s count.
  rewrite (Lemmas_Model_shelf_fill lib take fill stated_take computed_fill).
  rewrite !(Lemmas_Model_shelf_held held computed_held).
  cbn [snd Shelf_filled]. rewrite taken. reflexivity.
Qed.
