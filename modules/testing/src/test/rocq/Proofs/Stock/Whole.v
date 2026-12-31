Require Export FrFlowGen.Stock.Whole.Spec.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Scala.Value.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.Computes FrFlow.Code.Assumed.
From Stdlib Require Import String List ZArith.

(** What is assumed of the warehouse can hold: of a library that answers `units` with nothing and `take` with
    whether nothing is asked for, the warehouse has no units, and takes out units exactly when none are asked. *)
Lemma Whole_Proofs_consistent_0 : Whole_Obl_consistent_0.
Proof.
  exists (fun label args =>
    match args with
    | _ :: VObj (Big count) :: nil =>
        if String.eqb label "frflow.eval.stock.Stock$.Warehouse take scala.math.BigInt:scala.Boolean"
        then Some (Done (inr (VBool (count <=? 0)%Z))) else None
    | _ :: nil =>
        if String.eqb label "frflow.eval.stock.Stock$.Warehouse units :scala.math.BigInt"
        then Some (Done (inr (vbig 0))) else None
    | _ => None
    end).
  exists (fun warehouse count => ((count <= 0)%Z, warehouse)), (fun _ => 0%Z).
  split; [| split].
  - apply (member_answers _ _ _ _ _ (fun given => (fst given <= 0)%Z)).
    intros r h args [count []] Hargs. read_args Hargs. apply read_Z_inv in Hv as ->.
    eexists. split; [reflexivity |]. intros h'. apply read_prop_of. apply Z.leb_le.
  - apply (member_answers _ _ _ _ _ (fun _ => 0%Z)).
    intros r h args [] Hargs. read_args Hargs.
    eexists. split; [reflexivity |]. intros h'. reflexivity.
  - intros warehouse count. reflexivity.
Qed.
