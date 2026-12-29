Require Export FrFlowGen.Labels.Readings.
Require Export FrFlowGen.Labels.Code.
Require Import FrFlowGen.Labels.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import FrFlow.Code.Assumed.

(** `shown` is the function `capitals` of the name, where `String.toUpperCase` is that function. The call of the
    library is passed by what is taken of it (`alone_stated`). *)
Lemma Lemmas_shown_runs (lib : Total.library) (capitals : string -> string) :
  Assumed.function_of Code_run lib "java.lang.String toUpperCase :java.lang.String"%string
    (Computes.p_cons Reading.r_string Computes.p_nil) Reading.r_string (fun given => capitals (fst given)) ->
  Computes.models Code_labels_shown (fun state arguments => (capitals (fst arguments), state)).
Proof.
  intros Hcapitals thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  alone_enter. alone_run. alone_stated Hcapitals. intros v Hread. alone_end.
  eexists. split; [reflexivity |]. split; [exact Hread | exact Hst].
Qed.

(** What the code computes for `shown` is `capitals` of the name. *)
Lemma Lemmas_Model_labels_shown (lib : Total.library) (capitals : string -> string)
    (shown : Labelling -> string -> string) :
  Assumed.function_of Code_run lib "java.lang.String toUpperCase :java.lang.String"%string
    (Computes.p_cons Reading.r_string Computes.p_nil) Reading.r_string (fun given => capitals (fst given)) ->
  Computes.computed Code_labels_shown (fun state arguments => (shown state (fst arguments), state)) ->
  forall s name, shown s name = capitals name.
Proof.
  intros Hcapitals H s name.
  exact (f_equal fst (computed_model _ _ _ (Lemmas_shown_runs lib capitals Hcapitals) H eq_refl s (name, tt))).
Qed.
