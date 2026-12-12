(** Facts the rules of executions start from: the execution in which nothing happens, two references compared,
    and whether the code has a statement for a function.

    - `nothing_runs`: the execution with no event is one of any code, under a naming that names no reference
      (`plain_naming`);
    - `equal_identity`, `equal_to_identity`, `equal_null`: a reference known by its identity, or `null`,
      compared with a value is that value or is not;
    - `some_of`, `any_decided`: whether one of some values meets a test that is decided;
    - `among`, `written_function`: decided by computing, whether the code wrote a function;
    - `outside_call`: a call of what is outside the code. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii Lia Classical_Prop ProofIrrelevanceFacts.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Equal FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside FrFlow.Code.Conforms.
Require Export FrFlow.Code.Classes.
Require FrFlow.Scala.Jdk FrFlow.Code.Anf.
Import ListNotations.
Open Scope string_scope.

(** Two operations of one type that are the same are the same: from classical logic alone. *)
Module Irrelevance. Definition proof_irrelevance := Classical_Prop.proof_irrelevance. End Irrelevance.
Module Dependent := ProofIrrelevanceTheory Irrelevance.

(** ** The execution in which nothing happens is one of any code *)

(** The value of the code that a value of an execution is by itself; a reference is none. *)
Definition plain_val (x : Value) : option val :=
  match x with
  | Value_Unit_ => Some VUnit
  | Value_Bool_ P =>
      if excluded_middle_informative (P = (true = true)) then Some (VBool true)
      else if excluded_middle_informative (P = (false = true)) then Some (VBool false)
      else None
  | Value_Int_ z => Some (vint z)
  | Value_Str s => Some (vstr s)
  | Value_Reference _ => None
  | Value_Thrown cls => Some (VExn (made_exn cls))
  | Value_Null => Some vnull
  end.

(** The propositions `false = true` and `true = true` are not the same. *)
Lemma truths_differ : (false = true) <> (true = true).
Proof. intros H. assert (false = true) as F by (rewrite H; reflexivity). discriminate F. Qed.

(** Two classes of what the JDK throws give two exceptions. *)
Lemma made_exn_one (a b : string) : made_exn a = made_exn b -> a = b.
Proof.
  unfold made_exn.
  repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) end;
    intros H; subst; try discriminate H; try reflexivity; injection H; auto.
Qed.

(** Two values of an execution that are the same value of the code by `plain_val` are one value. *)
Lemma plain_one (x y : Value) (v : val) : plain_val x = Some v -> plain_val y = Some v -> x = y.
Proof.
  destruct x as [| P | z | s | r | c |], y as [| Q | z' | s' | r' | c' |]; cbn; try congruence;
    repeat match goal with |- context [excluded_middle_informative ?A] => destruct (excluded_middle_informative A) end;
    try congruence; intros H1 H2; rewrite <- H2 in H1; try discriminate H1; injection H1; intros;
    first [congruence | f_equal; apply made_exn_one; congruence].
Qed.

(** The naming by `plain_val`: it names no reference, and gives every place the empty class. *)
Definition plain_naming : naming.
Proof.
  refine (Naming plain_val (fun _ => "") eq_refl _ (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
    eq_refl plain_one _).
  - intros [|]; cbn.
    + destruct (excluded_middle_informative _) as [_ | n]; [reflexivity | exfalso; apply n; reflexivity].
    + destruct (excluded_middle_informative _) as [e | _]; [exfalso; exact (truths_differ e) |].
      destruct (excluded_middle_informative _) as [_ | n]; [reflexivity | exfalso; apply n; reflexivity].
  - intros [| P | z | s | r | cls |] c r'; cbn; try discriminate;
      repeat destruct (excluded_middle_informative _); discriminate.
Defined.

(** The execution with no event, a stutter at every moment, is one of any code. *)
Lemma nothing_runs (T : table) (known : classes) : runs T known (fun _ => Event_Stutter).
Proof.
  exists plain_naming. repeat split; intros; cbn in *; discriminate.
Qed.

Set Implicit Arguments.

(** ** Two references compared

    Whether two references are the same is decided where the first is no object of the code, whose class could
    say what `equals` is: they are the same value or they are not. *)
Lemma equal_identity (T : table) (a b : val) :
  identity a -> identity b -> (forall c r, a = vref c r -> False) -> equal T a b = ok (val_eqb a b).
Proof.
  intros Ha Hb Hplain.
  assert (forall x y : val, x <> y -> val_eqb x y = false) as Hne.
  { intros x y H. unfold val_eqb. destruct (val_eq_dec x y); [contradiction | reflexivity]. }
  destruct a as [| | ta | | oa | |]; try contradiction; destruct b as [| | tb | | ob | |]; try contradiction;
    try (destruct oa; try contradiction); try (destruct ob; try contradiction);
    try (exfalso; exact (Hplain _ _ eq_refl)); unfold equal; cbn;
    try (rewrite Hne by discriminate; reflexivity).
  all: unfold same_place;
    repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) as [-> | ?]; cbn end;
    repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; cbn end;
    first [reflexivity | rewrite val_eqb_refl; reflexivity | rewrite Hne by congruence; reflexivity].
Qed.

(** Any value compared with a reference known by its identity that is no object of the code: it is that
    reference or it is not. *)
Lemma equal_to_identity (T : table) (a b : val) :
  identity b -> (forall c r, b = vref c r -> False) -> equal T a b = ok (val_eqb a b).
Proof.
  intros Hb Hplain.
  assert (forall x y : val, x <> y -> val_eqb x y = false) as Hne.
  { intros x y H. unfold val_eqb. destruct (val_eq_dec x y); [contradiction | reflexivity]. }
  destruct b as [| | tb | | ob | |]; try contradiction; try (destruct ob; try contradiction);
    try (exfalso; exact (Hplain _ _ eq_refl));
    destruct a as [| | ta | | oa | |]; try destruct oa; unfold equal; cbn;
    try (rewrite Hne by discriminate; reflexivity).
  all: unfold same_place;
    repeat match goal with |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) as [-> | ?]; cbn end;
    repeat match goal with |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; cbn end;
    first [reflexivity | rewrite val_eqb_refl; reflexivity | rewrite Hne by congruence; reflexivity].
Qed.

Arguments equal_identity : clear implicits.
Arguments equal_to_identity : clear implicits.

(** Whether one of some values meets a test that is decided: decided (`some_of`, kept as it is where a program
    is computed). So is a value among those of a set that does not change, where the value is a reference known
    by its identity. *)
Definition some_of (f : val -> bool) (xs : list val) : bool := existsb f xs.

(** `any` of a test that gives, of each value, what `f` decides gives `some_of f` of the values. *)
Lemma any_decided (p : val -> program (outcome bool)) (f : val -> bool) (xs : list val) :
  (forall y, p y = ok (f y)) -> any p xs = ok (some_of f xs).
Proof.
  intros H. unfold some_of. induction xs as [| x rest IH]; [reflexivity |]. cbn. rewrite H. cbn.
  destruct (f x); [reflexivity | exact IH].
Qed.

(** A value compared with `null`: it is `null` or it is not, whatever it is. *)
Lemma equal_null (T : table) (v : val) : equal T v vnull = ok (val_eqb v vnull).
Proof.
  assert (forall w, w <> vnull -> val_eqb w vnull = false) as Hne.
  { intros w Hw. unfold val_eqb. destruct (val_eq_dec w vnull) as [E | _]; [destruct (Hw E) | reflexivity]. }
  destruct v as [| | | | o | |]; try (rewrite Hne by discriminate; reflexivity).
  destruct o; try (rewrite Hne by discriminate; reflexivity). rewrite val_eqb_refl. reflexivity.
Qed.

(** ** A function the code wrote, decided: the code has a statement for it *)
Definition among (known : classes) (c : code) : bool :=
  match c with
  | Fn _ _ _ | Thunk _ _ => match bodies known c with Some _ => true | None => false end
  | _ => false
  end.

(** A closure that `among` computes to be the code's is one the code wrote. *)
Lemma written_function (known : classes) (c : code) : among known c = true -> written known c.
Proof.
  unfold among, written. destruct c as [d sc g | d sc | | |]; try discriminate.
  all: destruct (bodies known _); [intros _; discriminate | discriminate].
Qed.

(** A call of what is outside the code. *)
Definition outside_call {X : Type} (o : Machine.op code obj X) : Prop :=
  match o with ExtCall 0 _ _ => True | _ => False end.
