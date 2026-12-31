(** What is stated of a definition from outside the code.

    A call of a definition from outside that the meaning computes nothing for is one operation, named by the
    definition's label and given values (`Outside.called`). The library (`Total.library`) has a program for
    it, or none; with none, the call takes no step, and nothing is proven of code that reaches it. A statement
    about the definition is a statement about the library's program for its label.

    Here is one such statement, and the rule a proof passes a call by. `is_function label given gives f`: the
    definition is a function of the values it is given. Called on values read as `a`, by any thread, from any
    state, the library's program ends, gives a value read as `f a`, and leaves the state as it was. With it a
    call of the definition is passed as a computation of `f` (`total_function`).

    A second statement is of a member of a structure given no class. An object of such a structure is read as
    what it holds (`Reading.unread`). `is_member label cls given gives m`: called on an object of the class
    `cls` that holds `fs`, with values read as `a`, the library's program ends, gives a value read as
    `fst (m fs a)`, and leaves the object holding `snd (m fs a)` and every other object as it was
    (`total_member`).

    Nothing here says that a definition of the JDK or of Scala's library is such a function or such a member:
    a statement of either form is assumed where it is used. *)

From Stdlib Require Import String List.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Value.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.Computes.
Require Import FrFlow.Rules.Total.
Import ListNotations.

Section Assumed.

  (** What each call of the code runs. *)
  Variable program_of : code -> val -> program res.
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  Context {A R : Type}.
  (** The definition's label; the readings of the values it is given, in order; the reading of what it gives. *)
  Variable label : string.
  Variable given : params A.
  Variable gives : reading R.

  (** The enums whose cases the values given and the value the definition gives are read of. *)
  Definition stated_enums : list enum := param_enums given ++ enums gives.

  (** The definition is the function `f` of the values it is given: called on values read as `a`, from a state
      in which the cases of those enums are made, the library's program for it ends, gives a value read as
      `f a`, and leaves the state. *)
  Definition is_function (f : A -> R) : Prop :=
    forall t σ args a,
      cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
      exists p, library_runs label args = Some p /\
        total program_of t (others := no_others) p σ
          (fun r σ' => σ' = σ /\ exists v, r = inr v /\ read gives (s_obj σ) v = Some (f a)).

  (** A call of a definition that is the function `f`: the code goes on with a value read as `f` of what the
      values given are read as, in the same state. *)
  Lemma total_function {B} (f : A -> R) t σ args a (k : res -> program B) (Q : B -> Machine.state code obj -> Prop) :
    is_function f -> cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
    (forall v, read gives (s_obj σ) v = Some (f a) -> total program_of t (others := no_others) (k (inr v)) σ Q) ->
    total program_of t (others := no_others) (Perform (ExtCall 0 label args) k) σ Q.
  Proof.
    intros Hf Hc Ha Hk. destruct (Hf t σ args a Hc Ha) as (p & Hp & Hends).
    eapply total_named; [exact Hp |]. apply total_then. eapply total_wand; [exact Hends |].
    intros r σ' (-> & v & -> & Hv). exact (Hk v Hv).
  Qed.

  (** The definition is the member `m` of the objects of the class `cls`: called on such an object that holds
      `fs`, with values read as `a`, the library's program for it ends, gives a value read as `fst (m fs a)`,
      and leaves the state with that object holding `snd (m fs a)`. *)
  Definition is_member (cls : string) (m : unread -> A -> R * unread) : Prop :=
    forall t σ r fs args a,
      s_obj σ r = Some (cls, fs) ->
      cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
      exists p, library_runs label (VObj (Ref cls r) :: args) = Some p /\
        total program_of t (others := no_others) p σ
          (fun res σ' => σ' = set_obj σ r (cls, snd (m fs a)) /\
             exists v, res = inr v /\ read gives (s_obj σ') v = Some (fst (m fs a))).

  (** A call of a definition that is the member `m`, on an object that holds `fs`: the code goes on with a value
      read as what `m` gives, in a state whose heap is as it was but at the object, which holds what `m`
      leaves (`ReadingFacts.put`). *)
  Lemma total_member {B} cls (m : unread -> A -> R * unread) t σ r fs args a (k : res -> program B)
      (Q : B -> Machine.state code obj -> Prop) :
    is_member cls m -> s_obj σ r = Some (cls, fs) ->
    cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
    (forall σ' v, put (s_obj σ) r (cls, snd (m fs a)) (s_obj σ') -> read gives (s_obj σ') v = Some (fst (m fs a)) ->
       total program_of t (others := no_others) (k (inr v)) σ' Q) ->
    total program_of t (others := no_others) (Perform (ExtCall 0 label (VObj (Ref cls r) :: args)) k) σ Q.
  Proof.
    intros Hm Hr Hc Ha Hk. destruct (Hm t σ r fs args a Hr Hc Ha) as (p & Hp & Hends).
    eapply total_named; [exact Hp |]. apply total_then. eapply total_wand; [exact Hends |].
    intros res σ' (-> & v & -> & Hv). apply (Hk _ v); [| exact Hv].
    split; cbn; unfold upd.
    - destruct (PeanoNat.Nat.eq_dec r r); [reflexivity | contradiction].
    - intros r' Hne. destruct (PeanoNat.Nat.eq_dec r' r); [contradiction | reflexivity].
  Qed.

  (** A state with an object put where it already is, is the state. *)
  Lemma set_obj_same (σ : Machine.state code obj) r o : s_obj σ r = Some o -> set_obj σ r o = σ.
  Proof.
    intros H. destruct σ as [th objs ext wrong]. cbn in *. unfold set_obj. cbn. f_equal.
    apply FunctionalExtensionality.functional_extensionality. intros x. unfold upd.
    destruct (PeanoNat.Nat.eq_dec x r) as [-> |]; [symmetry; exact H | reflexivity].
  Qed.

  (** Such a statement of a member can hold: where the library answers a call of the label at once, with a
      value that is read as `f` of what the values given are read as, in every heap, the definition is the
      member that gives `f` of the values given and leaves the object as it was. *)
  Lemma member_answers (cls : string) (f : A -> R) :
    (forall r h args a, read_params given h args = Some a ->
       exists v, library_runs label (VObj (Ref cls r) :: args) = Some (Done (inr v)) /\
         forall h', read gives h' v = Some (f a)) ->
    is_member cls (fun fs a => (f a, fs)).
  Proof.
    intros Hanswers t σ r fs args a Hr _ Ha. destruct (Hanswers r _ args a Ha) as (v & Hruns & Hv).
    exists (Done (inr v)). split; [exact Hruns |]. apply total_done. cbn [fst snd].
    split; [symmetry; apply set_obj_same; exact Hr |]. exists v. split; [reflexivity | apply Hv].
  Qed.

End Assumed.

(** Such a statement can hold. Where the values given are read the same in every heap, and each typed result is
    read of some value in every heap (as numbers, texts and truth values are), some library makes the definition
    the function `f`: the one whose program for the label gives that value at once. *)
Lemma function_possible {A R : Type} (program_of : code -> val -> program res) (label : string) (given : params A)
    (gives : reading R) (f : A -> R) (to : R -> val) :
  (forall h h' args, read_params given h args = read_params given h' args) ->
  (forall h x, read gives h (to x) = Some x) ->
  exists lib : library, is_function program_of (lib := lib) label given gives f.
Proof.
  intros Hsame Hto.
  exists (fun l args =>
    if String.eqb l label then
      match read_params given (fun _ => None) args with
      | Some a => Some (Done (inr (to (f a))))
      | None => None
      end
    else None).
  intros t σ args a _ Ha. exists (Done (inr (to (f a)))). split.
  - unfold library_runs. rewrite String.eqb_refl, (Hsame _ (s_obj σ)), Ha. reflexivity.
  - apply total_done. split; [reflexivity |]. exists (to (f a)). split; [reflexivity | apply Hto].
Qed.

(** The same statement, of the library named: what a generated statement, which binds its library, writes. *)
Definition function_of (program_of : code -> val -> program res) (lib : library) {A R : Type} (label : string)
    (given : params A) (gives : reading R) (f : A -> R) : Prop :=
  is_function program_of (lib := lib) label given gives f.

(** The statement of a member, of the library named. *)
Definition member_of (program_of : code -> val -> program res) (lib : library) {A R : Type} (label cls : string)
    (given : params A) (gives : reading R) (m : unread -> A -> R * unread) : Prop :=
  is_member program_of (lib := lib) label given gives cls m.

(** A call of a definition from outside, passed by what is stated of it (`fact`, an `is_function`): the goal
    is left at what follows the call, with a value read as the function's. *)
Ltac alone_stated fact :=
  eapply total_function; [exact fact | first [solve [cbn; intros ? []] | idtac] | reflexivity |].

(** A call of a member of a structure given no class, passed by what is stated of it (`fact`, an `is_member`):
    the goal is left at what follows the call, with a value read as what the member gives, in the state with
    the object holding what the member leaves. What the object holds is taken from what is known. *)
Ltac alone_member fact :=
  eapply total_member;
    [exact fact | eassumption | first [solve [cbn; intros ? []] | idtac] | reflexivity |].
