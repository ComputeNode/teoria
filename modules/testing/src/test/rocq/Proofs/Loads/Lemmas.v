Require Export FrFlowGen.Loads.Readings.
Require Export FrFlowGen.Loads.Code.
Require Import FrFlowGen.Loads.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** `tare` is what the object holds as it. *)
Lemma Lemmas_tare_runs :
  Computes.models Code_load_tare (fun state arguments => (Load_tare state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [eassumption | exact Hst].
Qed.

Lemma Lemmas_Model_load_tare (tare : Load -> Z) :
  Computes.computed Code_load_tare (fun state arguments => (tare state, state)) ->
  forall s, tare s = Load_tare s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_tare_runs H eq_refl s tt)). Qed.

(** `of`, of a count: twice the count, by `doubled`, which the class inherits from a class compiled into another
    place and read with it, and the tare. The call of `doubled` is entered as a call of the code. *)
Lemma Lemmas_of_runs :
  Computes.models Code_load_of
    (fun state arguments => (fst arguments + fst arguments + Load_tare state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  alone_enter. alone_run. alone_into. alone_run. alone_end. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

Lemma Lemmas_Model_load_of (of_ : Load -> Z -> Z) :
  Computes.computed Code_load_of (fun state arguments => (of_ state (fst arguments), state)) ->
  forall s count, of_ s count = count + count + Load_tare s.
Proof. intros H s count. exact (f_equal fst (computed_model _ _ _ Lemmas_of_runs H eq_refl s (count, tt))). Qed.
