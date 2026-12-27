(** What code calls that is outside it, in an execution (`Conforms.v`).

    What is computed stays computed: numbers, texts, data and collections that do not change mean what
    `Library.pure` says. A call of anything else (a method of the JDK, of a class the code was not read with) is
    one operation, named by the definition called: nothing is said here of what it gives. What it gives is what
    a model assumes of it, in the model's own words. *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning FrFlow.Scala.Library.
Import ListNotations.
Open Scope string_scope.

(** A definition as an execution names it: its owner, its name and its signature. *)
Definition label (owner name signature : string) : string := owner ++ " " ++ name ++ " " ++ signature.

(** The label of a definition that is a member of a class or an object; of any other, the empty text. *)
Definition label_of (s : sym) : string :=
  match s with Member owner name signature => label owner name signature | _ => "" end.

(** What a call is made on, where it is made on something: an object named alone (a package, an object with no
    state) is nothing a call is made on. *)
Definition receiver (v : val) : list val :=
  match v with VUnit | VObj (Module _) => [] | _ => [v] end.

(** A call of a definition from outside: one operation, of its label, on its receiver and its arguments. *)
Definition called (owner name signature : string) : primitive :=
  Prim [] (fun _ v _ args => perform (ExtCall 0 (label owner name signature) (receiver v ++ args))).

(** What is only named and never called: an object, a package, a `val` of an object (`value`). Each is one
    value for the whole run. The code read says which a name is, in the place of a signature. A `var`, and a
    `val` of a class, say nothing there: each is read by a call. *)
Definition named_only (signature : string) : bool :=
  String.eqb signature "object" || String.eqb signature "package" || String.eqb signature "value".

(** What a definition from outside does: what the library computes for it (`Library.pure`), or else a call,
    one operation; nothing, where it is only named. *)
Definition outside (owner name signature : string) : option primitive :=
  match pure owner name with
  | Some p => Some p
  | None => if named_only signature then None else Some (called owner name signature)
  end.

(** ** A label read back *)

(** Each way to cut a text at one of its spaces. *)
Fixpoint splits (s : string) : list (string * string) :=
  match s with
  | EmptyString => []
  | String c rest =>
      ((if Ascii.eqb c " "%char then [(EmptyString, rest)] else []) ++
       map (fun ab => (String c (fst ab), snd ab)) (splits rest))%list
  end.

(** `a`, a space and `b`, cut at that space, is one way to cut the text. *)
Lemma splits_in (a b : string) : In (a, b) (splits (a ++ " " ++ b)).
Proof.
  induction a as [| c a IH]; cbn.
  - left. reflexivity.
  - apply in_or_app. right. apply in_map_iff. exists (a, b). split; [reflexivity | exact IH].
Qed.

(** The two parts of a cut, with a space between them, are the text cut. *)
Lemma splits_back (s a b : string) : In (a, b) (splits s) -> s = a ++ " " ++ b.
Proof.
  revert a b. induction s as [| c s IH]; intros a b H; [destruct H |].
  cbn in H. apply in_app_or in H as [H | H].
  - destruct (Ascii.eqb c " "%char) eqn:E; [| destruct H]. apply Ascii.eqb_eq in E. subst c.
    destruct H as [H | []]. injection H as <- <-. reflexivity.
  - apply in_map_iff in H as ([a' b'] & E & H). injection E as <- <-. cbn. f_equal. exact (IH _ _ H).
Qed.

(** Each definition a label can be of: an owner, a name and a signature. *)
Definition parses (m : string) : list (string * string * string) :=
  flat_map (fun ab => map (fun ng => (fst ab, fst ng, snd ng)) (splits (snd ab))) (splits m).

(** A definition is one of those its label can be of. *)
Lemma parses_in (o n g : string) : In (o, n, g) (parses (label o n g)).
Proof.
  unfold parses, label. apply in_flat_map. exists (o, n ++ " " ++ g). split; [apply splits_in |].
  cbn [fst snd]. apply in_map_iff. exists (n, g). split; [reflexivity | apply splits_in].
Qed.

(** A text is the label of each definition it can be of. *)
Lemma parses_back (m o n g : string) : In (o, n, g) (parses m) -> m = label o n g.
Proof.
  unfold parses, label. intros H. apply in_flat_map in H as ([a b] & Hab & H). cbn [fst snd] in H.
  apply in_map_iff in H as ([n' g'] & E & Hng). injection E as <- <- <-. cbn [fst snd].
  rewrite (splits_back _ _ _ Hab), (splits_back _ _ _ Hng). reflexivity.
Qed.

(** A definition whose label is a text that is not empty is a member, one of those the text can be of. *)
Lemma label_parses (s : sym) (m : string) :
  label_of s = m -> m <> "" -> exists o n g, s = Member o n g /\ In (o, n, g) (parses m).
Proof.
  destruct s as [| o n g |]; cbn; intros <- H; try (destruct H; reflexivity).
  exists o, n, g. split; [reflexivity | apply parses_in].
Qed.
