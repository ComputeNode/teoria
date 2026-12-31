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

(** `width` is what the object holds as it: an `Int`, read as the number it is. *)
Lemma Lemmas_width_runs :
  Computes.models Code_labels_width (fun state arguments => (Labelling_width state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_field.
  eexists. split; [reflexivity |]. split; [eassumption | exact Hst].
Qed.

Lemma Lemmas_Model_labels_width (width : Labelling -> Z) :
  Computes.computed Code_labels_width (fun state arguments => (width state, state)) ->
  forall s, width s = Labelling_width s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_width_runs H eq_refl s tt)). Qed.

(** `fills`, of a length: whether it is the width. The two are `Int`s, compared as the JVM compares them. *)
Lemma Lemmas_fills_runs :
  Computes.models Code_labels_fills (fun state arguments => (fst arguments = Labelling_width state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  alone_enter. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [| exact Hst].
  apply read_prop_of. cbn. apply Z.eqb_eq.
Qed.

Lemma Lemmas_Model_labels_fills (fills : Labelling -> Z -> Prop) :
  Computes.computed Code_labels_fills (fun state arguments => (fills state (fst arguments), state)) ->
  forall s length, fills s length = (length = Labelling_width s).
Proof.
  intros H s length. exact (f_equal fst (computed_model _ _ _ Lemmas_fills_runs H eq_refl s (length, tt))).
Qed.

(** `gap`, of a character: what `Character.isWhitespace` gives of it, where that is the function `whitespace`.
    The character is a `Char`, read as the number it is. *)
Lemma Lemmas_gap_runs (lib : Total.library) (whitespace : Z -> Prop) :
  Assumed.function_of Code_run lib "java.lang.Character$ isWhitespace scala.Char:scala.Boolean"%string
    (Computes.p_cons Reading.r_int Computes.p_nil) Reading.r_prop (fun given => whitespace (fst given)) ->
  Computes.models Code_labels_gap (fun state arguments => (whitespace (fst arguments), state)).
Proof.
  intros Hwhitespace thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  alone_enter. alone_run. alone_stated Hwhitespace. intros v Hread. alone_end.
  eexists. split; [reflexivity |]. split; [exact Hread | exact Hst].
Qed.

Lemma Lemmas_Model_labels_gap (lib : Total.library) (whitespace : Z -> Prop) (gap : Labelling -> Z -> Prop) :
  Assumed.function_of Code_run lib "java.lang.Character$ isWhitespace scala.Char:scala.Boolean"%string
    (Computes.p_cons Reading.r_int Computes.p_nil) Reading.r_prop (fun given => whitespace (fst given)) ->
  Computes.computed Code_labels_gap (fun state arguments => (gap state (fst arguments), state)) ->
  forall s character, gap s character = whitespace character.
Proof.
  intros Hwhitespace H s character.
  exact (f_equal fst (computed_model _ _ _ (Lemmas_gap_runs lib whitespace Hwhitespace) H eq_refl s (character, tt))).
Qed.
