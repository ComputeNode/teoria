(** What a proof of what a method computes uses, in one import: the machine and the meaning of the code's
    operations, the readings of typed values (`Reading`), what a method computes (`Computes`), the rules of
    code run by one thread (`Total`, `Alone`, `Functions`, `Collections`), and the notations of lists and
    texts. *)

From Stdlib Require Export String List ZArith Lia ClassicalDescription.
Require Export FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Export FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Export FrFlow.Scala.Library.
Require Export FrFlow.Code.Conforms FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.ReadingEnums.
Require Export FrFlow.Code.ReadingTactics FrFlow.Code.Computes.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Require Export FrFlow.Rules.Walk FrFlow.Rules.Total FrFlow.Rules.Alone FrFlow.Rules.Functions.
Require Export FrFlow.Rules.Collections.
Export ListNotations.
#[global] Open Scope string_scope.
