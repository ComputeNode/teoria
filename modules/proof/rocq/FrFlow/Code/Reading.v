(** A value of the machine read as a typed value: what a reading is, and the readings of the types a model's
    values have.

    A claim about a class is stated over typed values: a number, a text, a truth value, a list, a record. What
    the code runs on is the machine's: values, and a heap of objects. A reading (`reading X`) says which typed
    value a value of the machine is, in a heap, where it is one: a case class's object is read as the record of
    its fields, each read in turn.

    Of every reading two things hold. A value read in a heap is read the same in any heap that has the objects
    of the classes the reading looks at (`touches`) as they were (`kept`): so what is read stays as objects are
    made, and as objects of other classes change. Every typed value is read from some value, in some heap that
    has what a given heap with room has (`made`), where the cases of the enums the reading reads (`enums`) are
    made in the given heap.

    Here are the heap a reading reads in and how one heap has what another has (`agree`, `extends`), an enum
    and its cases made (`enum`, `cased`), and the readings: of a truth value, a number, a text and the unit
    value; of a type through another (`r_iso`), of an option, a pair and a list; of an object by its fields
    (`r_object`); and of a value of one of two kinds (`r_either`). The reading of an enum's cases that hold
    nothing is in `ReadingEnums.v`, what a reading says of the value it read in `ReadingFacts.v`, and the
    tactics that take a reading apart in `ReadingTactics.v`. The reading of each type of a model is generated
    from the readings here, where the model is. *)

From Stdlib Require Import String List ZArith Lia Bool Classical ClassicalDescription PropExtensionality.
Require Import FrFlow.Jvm.Machine FrFlow.Scala.Value FrFlow.Scala.Library.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.

(** The objects a reading reads: at each place, the class and the fields of the object there, or nothing. *)
Definition heap : Type := nat -> option (string * list (string * val)).

(** A field as it is while no thread writes it. *)
Definition plain (fs : list (string * val)) (name : string) : option val :=
  match writer fs name with None => field fs name | Some _ => None end.

(** `h'` has the objects of the classes `cs` that `h` has, as they are in `h`. *)
Definition agree (cs : list string) (h h' : heap) : Prop :=
  forall r c fs, h r = Some (c, fs) -> In c cs -> h' r = Some (c, fs).

(** `h'` has every object of `h`, as it is in `h`. *)
Definition extends (h h' : heap) : Prop := forall r o, h r = Some o -> h' r = Some o.

(** A heap of finitely many objects. *)
Definition room (h : heap) : Prop := exists n, forall r, n <= r -> h r = None.

(** A heap has every object of itself. *)
Lemma extends_refl h : extends h h.
Proof. intros r o H. exact H. Qed.

(** A heap that has every object of a second, which has every object of a first, has every object of the first. *)
Lemma extends_trans h1 h2 h3 : extends h1 h2 -> extends h2 h3 -> extends h1 h3.
Proof. intros H1 H2 r o H. auto. Qed.

(** A heap that has every object of another has its objects of any classes. *)
Lemma extends_agree cs h h' : extends h h' -> agree cs h h'.
Proof. intros H r c fs Hr _. auto. Qed.

(** A heap that has another's objects of the classes of two lists has those of each list. *)
Lemma agree_more cs cs' h h' : agree (cs ++ cs') h h' -> agree cs h h' /\ agree cs' h h'.
Proof. intros H. split; intros r c fs Hr Hin; apply (H r c fs Hr); apply in_or_app; auto. Qed.

(** ** An enum's cases that hold nothing

    A case of an enum that has no field (`Zone.Local`) is one object. It is made when the enum's module is
    initialised and held in the module's field of the case's name, and a `match` on it compares objects (the
    Scala 3 Reference, "Enumerations": the translation of a case with no parameter). An enum is told here by
    where its module's object is, the module's class, the class of the cases' objects and the cases' names. *)
Record enum := Enum {
  e_place : nat;
  e_module : string;
  e_class : string;
  e_names : list string }.

(** A class's object that has been initialised (`Meaning.module_init`). *)
Definition initialised (fs : list (string * val)) : Prop := field fs "<init>" = Some VUnit.

(** The enum's cases are made: its module is initialised, and holds for each case an object of the cases'
    class, a different one for each. *)
Definition cases_made (e : enum) (h : heap) : Prop :=
  exists ms, h (e_place e) = Some (e_module e, ms) /\ initialised ms /\
    (forall n, In n (e_names e) ->
       exists r fs, plain ms n = Some (VObj (Ref (e_class e) r)) /\ h r = Some (e_class e, fs)) /\
    (forall n n' v, In n (e_names e) -> In n' (e_names e) -> plain ms n = Some v -> plain ms n' = Some v -> n = n').

(** The cases of each of the enums are made. *)
Definition cased (es : list enum) (h : heap) : Prop := forall e, In e es -> cases_made e h.

(** An enum's cases, made in a heap, are made in a heap that has every object of it. *)
Lemma cases_extends e h h' : cases_made e h -> extends h h' -> cases_made e h'.
Proof.
  intros (ms & Hm & Hi & Hn & Hd) He. exists ms. repeat split; auto.
  intros n Hin. destruct (Hn n Hin) as (r & fs & Hp & Hr). eauto.
Qed.

(** The cases of several enums, made in a heap, are made in a heap that has every object of it. *)
Lemma cased_extends es h h' : cased es h -> extends h h' -> cased es h'.
Proof. intros H He e Hin. exact (cases_extends e h h' (H e Hin) He). Qed.

(** Where the cases of the enums of two lists are made, those of the first list are. *)
Lemma cased_left es es' h : cased (es ++ es') h -> cased es h.
Proof. intros H e Hin. apply H. apply in_or_app. auto. Qed.

(** Where the cases of the enums of two lists are made, those of the second list are. *)
Lemma cased_right es es' h : cased (es ++ es') h -> cased es' h.
Proof. intros H e Hin. apply H. apply in_or_app. auto. Qed.

(** Where the cases of the enums of each of two lists are made, those of both lists are. *)
Lemma cased_app es es' h : cased es h -> cased es' h -> cased (es ++ es') h.
Proof. intros H H' e Hin. apply in_app_or in Hin as [Hin | Hin]; auto. Qed.

(** The cases of no enums are made in every heap. *)
Lemma cased_nil h : cased [] h.
Proof. intros e []. Qed.

(** The classes of the enums' modules and of their cases' objects. *)
Definition enum_classes (es : list enum) : list string := flat_map (fun e => [e_module e; e_class e]) es.

(** The cases stay made while the objects of those classes are as they were. *)
Lemma cased_agree es h h' : cased es h -> agree (enum_classes es) h h' -> cased es h'.
Proof.
  intros H Ha e Hin. destruct (H e Hin) as (ms & Hm & Hi & Hn & Hd).
  assert (forall c, c = e_module e \/ c = e_class e -> In c (enum_classes es)) as Hc.
  { intros c Hor. apply in_flat_map. exists e. split; [exact Hin |]. cbn. destruct Hor; auto. }
  exists ms. split; [apply (Ha _ _ _ Hm); auto |]. repeat split; auto.
  intros n Hn'. destruct (Hn n Hn') as (r & fs & Hp & Hr). exists r, fs. split; [exact Hp |].
  apply (Ha _ _ _ Hr). auto.
Qed.

(** A reading of the type `X`: what a value is read as in a heap (`read`), the classes whose objects it looks at
    (`touches`), the enums whose cases it reads (`enums`), and the two things that hold of it (`kept`, `made`). *)
Record reading (X : Type) := Reading {
  read : heap -> val -> option X;
  touches : list string;
  enums : list enum;
  kept : forall h h' v x, read h v = Some x -> agree touches h h' -> read h' v = Some x;
  made : forall h x, room h -> cased enums h -> exists h' v, extends h h' /\ room h' /\ read h' v = Some x }.
Arguments read {X} _ _ _.
Arguments touches {X} _.
Arguments enums {X} _.
Arguments kept {X} _ {h h' v x} _ _.
Arguments made {X} _ _ _ _ _.

(** A value read in a heap is read the same in a heap that has every object of it. *)
Lemma kept_extends {X} (r : reading X) h h' v x : read r h v = Some x -> extends h h' -> read r h' v = Some x.
Proof. intros H E. exact (kept r H (extends_agree _ _ _ E)). Qed.

(** The cases of a reading that gave a value, each taken apart. *)
Ltac read_cases H :=
  unfold option_map in H;
  repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate H
    end.

(** ** What is no object *)

(** A reading of values that are read with no heap: `of` reads a value, `to` gives the value of each. *)
Definition r_value {X : Type} (get : val -> option X) (to : X -> val) (back : forall x, get (to x) = Some x)
    : reading X :=
  Reading X (fun _ v => get v) [] [] (fun _ _ _ _ H _ => H)
    (fun h x Hr _ => ex_intro _ h (ex_intro _ (to x) (conj (extends_refl h) (conj Hr (back x))))).

(** A truth value: a model's is a proposition. *)
Definition read_prop (h : heap) (v : val) : option Prop :=
  match v with VBool b => Some (b = true) | _ => None end.

(** Every proposition is read of a truth value, in any heap with room. *)
Lemma prop_made h (P : Prop) : room h -> exists h' v, extends h h' /\ room h' /\ read_prop h' v = Some P.
Proof.
  intros Hr. destruct (classic P) as [HP | HP].
  - exists h, (VBool true). repeat split; auto using extends_refl. cbn. f_equal.
    apply propositional_extensionality. tauto.
  - exists h, (VBool false). repeat split; auto using extends_refl. cbn. f_equal.
    apply propositional_extensionality. split; [discriminate | tauto].
Qed.

(** Reading of a proposition: a truth value, read as that it is true. *)
Definition r_prop : reading Prop :=
  Reading Prop read_prop [] [] (fun _ _ _ _ H _ => H) (fun h P Hr _ => prop_made h P Hr).

(** A number of any size (`BigInt`). *)
Definition r_Z : reading Z :=
  r_value (fun v => match v with VObj (Big z) => Some z | _ => None end) vbig (fun _ => eq_refl).

(** A number of 32 bits or fewer (`Int`, `Short`, `Byte`, `Char`), as the number it is. *)
Definition r_int : reading Z :=
  r_value (fun v => match v with VObj (Int z) => Some z | _ => None end) vint (fun _ => eq_refl).

(** A number of 64 bits (`Long`), as the number it is. *)
Definition r_long : reading Z :=
  r_value (fun v => match v with VObj (Long z) => Some z | _ => None end) vlong (fun _ => eq_refl).

(** Reading of a text. *)
Definition r_string : reading string :=
  r_value (fun v => match v with VObj (Str s) => Some s | _ => None end) vstr (fun _ => eq_refl).

(** Reading of the unit value. *)
Definition r_unit : reading unit :=
  r_value (fun v => match v with VUnit => Some tt | _ => None end) (fun _ => VUnit)
    (fun x => match x with tt => eq_refl end).

(** ** Data *)

(** A typed value read as another type's: a record as the tuple of its fields. *)
Section Iso.
  Context {A B : Type} (r : reading A) (to : A -> B) (from : B -> A) (back : forall b, to (from b) = b).

  (** A value read as a `B`: `to` of what `r` reads it as. *)
  Definition read_iso (h : heap) (v : val) : option B := option_map to (read r h v).

  (** A value is read the same as a `B` while the objects `r` looks at are as they were. *)
  Lemma iso_kept h h' v x : read_iso h v = Some x -> agree (touches r) h h' -> read_iso h' v = Some x.
  Proof.
    unfold read_iso. intros H Ha. destruct (read r h v) as [a |] eqn:E; [| discriminate].
    rewrite (kept r E Ha). exact H.
  Qed.

  (** Every `B` is read of some value, in a heap that has what a given heap with room has. *)
  Lemma iso_made h x :
    room h -> cased (enums r) h -> exists h' v, extends h h' /\ room h' /\ read_iso h' v = Some x.
  Proof.
    intros Hr Hc. destruct (made r h (from x) Hr Hc) as (h' & v & He & Hr' & Hv).
    exists h', v. repeat split; auto. unfold read_iso. rewrite Hv. cbn. f_equal. apply back.
  Qed.

  (** Reading through an isomorphism: a `B` read of the value `r` reads its `A` of. *)
  Definition r_iso : reading B := Reading B read_iso (touches r) (enums r) iso_kept iso_made.
End Iso.

Section Option.
  Context {A : Type} (r : reading A).

  (** An option read: `Some` of a value `r` reads, or `None`. *)
  Definition read_option (h : heap) (v : val) : option (option A) :=
    match v with
    | VObj (Data c [x]) => if String.eqb c c_some then option_map Some (read r h x) else None
    | VObj (Data c []) => if String.eqb c c_none then Some None else None
    | _ => None
    end.

  (** An option is read the same while the objects `r` looks at are as they were. *)
  Lemma option_kept h h' v x : read_option h v = Some x -> agree (touches r) h h' -> read_option h' v = Some x.
  Proof.
    unfold read_option. intros H Ha. read_cases H; cbn;
      repeat match goal with E : read r h ?y = Some _ |- _ => rewrite (kept r E Ha); clear E end;
      repeat match goal with E : _ = true |- _ => rewrite E; clear E end; exact H.
  Qed.
  (** Every option is read of some value, in a heap that has what a given heap with room has. *)
  Lemma option_made h x :
    room h -> cased (enums r) h -> exists h' v, extends h h' /\ room h' /\ read_option h' v = Some x.
  Proof.
    destruct x as [a |]; intros Hr Hc.
    - destruct (made r h a Hr Hc) as (h' & v & He & Hr' & Hv). exists h', (some v). repeat split; auto.
      cbn. rewrite Hv. reflexivity.
    - exists h, none. repeat split; auto using extends_refl.
  Qed.

  (** Reading of an option: of what `r` reads, or of nothing. *)
  Definition r_option : reading (option A) :=
    Reading _ read_option (touches r) (enums r) option_kept option_made.
End Option.

Section Pair.
  Context {A B : Type} (ra : reading A) (rb : reading B).

  (** A pair read: a tuple of two values, the first read by `ra` and the second by `rb`. *)
  Definition read_pair (h : heap) (v : val) : option (A * B) :=
    match v with
    | VObj (Data c [x; y]) =>
        if String.eqb c (tuple 2) then
          match read ra h x, read rb h y with Some a, Some b => Some (a, b) | _, _ => None end
        else None
    | _ => None
    end.

  (** A pair is read the same while the objects `ra` and `rb` look at are as they were. *)
  Lemma pair_kept h h' v x :
    read_pair h v = Some x -> agree (touches ra ++ touches rb) h h' -> read_pair h' v = Some x.
  Proof.
    unfold read_pair. intros H Ha. apply agree_more in Ha as [Ha Hb]. read_cases H.
    repeat match goal with E : String.eqb _ _ = true |- _ => rewrite E; clear E end.
    repeat match goal with
      | E : read ra h ?y = Some _ |- _ => rewrite (kept ra E Ha); clear E
      | E : read rb h ?y = Some _ |- _ => rewrite (kept rb E Hb); clear E
      end.
    exact H.
  Qed.
  (** Every pair is read of some value, in a heap that has what a given heap with room has. *)
  Lemma pair_made h x :
    room h -> cased (enums ra ++ enums rb) h -> exists h' v, extends h h' /\ room h' /\ read_pair h' v = Some x.
  Proof.
    destruct x as [a b]. intros Hr Hc.
    destruct (made ra h a Hr (cased_left _ _ _ Hc)) as (h1 & v & He & Hr1 & Hv).
    destruct (made rb h1 b Hr1 (cased_extends _ _ _ (cased_right _ _ _ Hc) He)) as (h2 & w & He2 & Hr2 & Hw).
    exists h2, (pair v w).
    repeat split; eauto using extends_trans. cbn. rewrite (kept_extends ra _ _ _ _ Hv He2), Hw. reflexivity.
  Qed.

  (** Reading of a pair: of what `ra` reads and what `rb` reads. *)
  Definition r_pair : reading (A * B) :=
    Reading _ read_pair (touches ra ++ touches rb) (enums ra ++ enums rb) pair_kept pair_made.
End Pair.

(** A list: each of its values read. *)
Fixpoint read_all {A : Type} (r : reading A) (h : heap) (vs : list val) : option (list A) :=
  match vs with
  | [] => Some []
  | v :: rest => match read r h v, read_all r h rest with Some a, Some xs => Some (a :: xs) | _, _ => None end
  end.

(** Values are read the same, each, while the objects the reading looks at are as they were. *)
Lemma read_all_kept {A} (r : reading A) h h' vs xs :
  read_all r h vs = Some xs -> agree (touches r) h h' -> read_all r h' vs = Some xs.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Ha; [exact H |]. cbn in *.
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [ys |]; [| discriminate].
  rewrite (kept r E Ha), (IH ys eq_refl Ha). exact H.
Qed.

(** Typed values are read, each, of some values, in a heap that has what a given heap with room has. *)
Lemma read_all_made {A} (r : reading A) h xs :
  room h -> cased (enums r) h -> exists h' vs, extends h h' /\ room h' /\ read_all r h' vs = Some xs.
Proof.
  revert h. induction xs as [| x xs IH]; intros h Hr Hc.
  - exists h, []. auto using extends_refl.
  - destruct (IH h Hr Hc) as (h1 & vs & He & Hr1 & Hvs).
    destruct (made r h1 x Hr1 (cased_extends _ _ _ Hc He)) as (h2 & v & He2 & Hr2 & Hv). exists h2, (v :: vs).
    repeat split; eauto using extends_trans. cbn.
    rewrite Hv, (read_all_kept r _ _ _ _ Hvs (extends_agree _ _ _ He2)). reflexivity.
Qed.

Section List.
  Context {A : Type} (r : reading A).

  (** A list read: a list of values, each read by `r`. *)
  Definition read_list (h : heap) (v : val) : option (list A) :=
    match v with VList vs => read_all r h vs | _ => None end.

  (** A list is read the same while the objects `r` looks at are as they were. *)
  Lemma list_kept h h' v x : read_list h v = Some x -> agree (touches r) h h' -> read_list h' v = Some x.
  Proof. intros H Ha. destruct v; try discriminate. exact (read_all_kept r _ _ _ _ H Ha). Qed.

  (** Every list is read of some value, in a heap that has what a given heap with room has. *)
  Lemma list_made h xs :
    room h -> cased (enums r) h -> exists h' v, extends h h' /\ room h' /\ read_list h' v = Some xs.
  Proof.
    intros Hr Hc. destruct (read_all_made r h xs Hr Hc) as (h' & vs & He & Hr' & Hvs). exists h', (VList vs). auto.
  Qed.

  (** Reading of a list: of what `r` reads, item by item. *)
  Definition r_list : reading (list A) := Reading _ read_list (touches r) (enums r) list_kept list_made.
End List.

(** ** Objects *)

(** The fields of an object that are read, each with the reading of what it holds: together they are read as
    the tuple of what each is read as. *)
Inductive fields : Type -> Type :=
  | f_nil : fields unit
  | f_cons {A B : Type} (name : string) (r : reading A) (rest : fields B) : fields (A * B).

(** What an object's fields are read as: of each field read, what it holds while no thread writes it, as its
    reading reads it. *)
Fixpoint read_fields {X : Type} (fs : fields X) (h : heap) (vs : list (string * val)) : option X :=
  match fs in fields X return option X with
  | f_nil => Some tt
  | f_cons name r rest =>
      match plain vs name with
      | Some v => match read r h v, read_fields rest h vs with Some a, Some b => Some (a, b) | _, _ => None end
      | None => None
      end
  end.

(** The classes the readings of the fields look at. *)
Fixpoint field_touches {X : Type} (fs : fields X) : list string :=
  match fs with f_nil => [] | f_cons _ r rest => touches r ++ field_touches rest end.

(** The enums whose cases the readings of the fields read. *)
Fixpoint field_enums {X : Type} (fs : fields X) : list enum :=
  match fs with f_nil => [] | f_cons _ r rest => enums r ++ field_enums rest end.

(** The names of the fields read, in order. *)
Fixpoint field_names {X : Type} (fs : fields X) : list string :=
  match fs with f_nil => [] | f_cons name _ rest => name :: field_names rest end.

(** Fields are read the same while the objects their readings look at are as they were. *)
Lemma fields_kept {X} (fs : fields X) h h' vs x :
  read_fields fs h vs = Some x -> agree (field_touches fs) h h' -> read_fields fs h' vs = Some x.
Proof.
  induction fs as [| A B name r rest IH]; intros H Ha; [exact H |]. cbn in *.
  apply agree_more in Ha as [Ha Hb]. destruct (plain vs name) as [v |]; [| discriminate].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_fields rest h vs) as [b |] eqn:Er; [| discriminate].
  rewrite (kept r E Ha), (IH b eq_refl Hb). exact H.
Qed.

(** Every tuple is read of some values of the fields read, in a heap that has what a given heap with room has:
    of any fields that hold those values, with no thread writing them. *)
Lemma fields_made {X} (fs : fields X) x h :
  room h -> cased (field_enums fs) h -> exists h' vs, extends h h' /\ room h' /\ map fst vs = field_names fs /\
    forall all, (forall n v, In (n, v) vs -> plain all n = Some v) -> read_fields fs h' all = Some x.
Proof.
  revert h. induction fs as [| A B name r rest IH]; intros h Hr Hc.
  - destruct x. exists h, []. repeat split; auto using extends_refl.
  - destruct x as [a b]. cbn in Hc. destruct (IH b h Hr (cased_right _ _ _ Hc)) as (h1 & vs & He & Hr1 & Hn & Hvs).
    destruct (made r h1 a Hr1 (cased_extends _ _ _ (cased_left _ _ _ Hc) He)) as (h2 & v & He2 & Hr2 & Hv).
    exists h2, ((name, v) :: vs).
    repeat split; eauto using extends_trans; [cbn; f_equal; exact Hn |].
    intros all Hall. cbn. rewrite (Hall name v (or_introl eq_refl)), Hv.
    rewrite (fields_kept rest _ _ _ _ (Hvs all (fun n w Hin => Hall n w (or_intror Hin)))
      (extends_agree _ _ _ He2)). reflexivity.
Qed.

(** Names that are those of fields: no two the same, and none the mark of another being written. *)
Fixpoint distinct (names : list string) : bool :=
  match names with [] => true | n :: rest => negb (existsb (String.eqb n) rest) && distinct rest end.
(** No two of the names are the same (`distinct`), and none is the mark of another being written. *)
Definition clean (names : list string) : bool :=
  distinct names && forallb (fun n => negb (existsb (String.eqb (writing n)) names)) names.

(** A name that is not among the fields' names is no field. *)
Lemma field_absent (vs : list (string * val)) n : existsb (String.eqb n) (map fst vs) = false -> field vs n = None.
Proof.
  induction vs as [| [m v] vs IH]; [reflexivity |]. cbn. rewrite String.eqb_sym.
  destruct (String.eqb m n); [discriminate | exact IH].
Qed.

(** Where no two fields have the same name, a field listed with a value holds that value. *)
Lemma field_present (vs : list (string * val)) n v :
  distinct (map fst vs) = true -> In (n, v) vs -> field vs n = Some v.
Proof.
  induction vs as [| [m w] vs IH]; [intros _ [] |]. cbn. intros Hd [E | Hin].
  - injection E as -> ->. rewrite String.eqb_refl. reflexivity.
  - apply andb_prop in Hd as [Hm Hd]. destruct (String.eqb m n) eqn:E; [| exact (IH Hd Hin)].
    apply String.eqb_eq in E. subst m. apply Bool.negb_true_iff in Hm.
    assert (existsb (String.eqb n) (map fst vs) = true) as Hc; [| congruence].
    apply existsb_exists. exists n. split; [apply in_map_iff; exists (n, v); auto | apply String.eqb_refl].
Qed.

(** Where the fields' names are clean, a field listed with a value holds that value, and no thread writes it. *)
Lemma clean_plain (vs : list (string * val)) n v : clean (map fst vs) = true -> In (n, v) vs -> plain vs n = Some v.
Proof.
  intros Hc Hin. apply andb_prop in Hc as [Hd Hw]. unfold plain, writer.
  rewrite field_absent; [exact (field_present vs n v Hd Hin) |].
  rewrite forallb_forall in Hw. apply Bool.negb_true_iff, Hw, in_map_iff. exists (n, v). auto.
Qed.

Section Object.
  Context {X : Type} (cls : string) (fs : fields X) (ok : clean (field_names fs) = true).

  (** An object read: an object of the class `cls` that the heap has, its fields read by `fs`. *)
  Definition read_object (h : heap) (v : val) : option X :=
    match v with
    | VObj (Ref c r) =>
        match h r with
        | Some (c', vs) => if String.eqb c cls && String.eqb c' cls then read_fields fs h vs else None
        | None => None
        end
    | _ => None
    end.

  (** An object is read the same while the objects of its class, and those its fields' readings look at, are as
      they were. *)
  Lemma object_kept h h' v x :
    read_object h v = Some x -> agree (cls :: field_touches fs) h h' -> read_object h' v = Some x.
  Proof.
    unfold read_object. intros H Ha. read_cases H.
    match goal with Ec : (_ && _) = true |- _ =>
      destruct (andb_prop _ _ Ec) as [_ Ecls]; apply String.eqb_eq in Ecls;
      match goal with Eh : h _ = Some _ |- _ => rewrite Ecls in Eh; rewrite (Ha _ _ _ Eh (or_introl eq_refl)) end;
      rewrite <- Ecls at 2; rewrite Ec
    end.
    apply (fields_kept fs _ _ _ _ H). intros r' c' vs' Hr Hin. apply (Ha r' c' vs' Hr). right. exact Hin.
  Qed.

  (** Every tuple is read of some object of the class, in a heap that has what a given heap with room has. *)
  Lemma object_made h x :
    room h -> cased (field_enums fs) h -> exists h' v, extends h h' /\ room h' /\ read_object h' v = Some x.
  Proof.
    intros Hr Hc. destruct (fields_made fs x h Hr Hc) as (h1 & vs & He & [n Hn] & Hnames & Hvs).
    pose (h2 := fun r => if Nat.eq_dec r n then Some (cls, vs) else h1 r).
    assert (extends h1 h2) as He2.
    { intros r o Ho. unfold h2. destruct (Nat.eq_dec r n) as [-> |]; [| exact Ho].
      rewrite (Hn n (le_n n)) in Ho. discriminate. }
    exists h2, (VObj (Ref cls n)). repeat split; eauto using extends_trans.
    - exists (S n). intros r Hle. unfold h2. destruct (Nat.eq_dec r n); [lia | apply Hn; lia].
    - unfold read_object, h2 at 1. destruct (Nat.eq_dec n n); [| contradiction]. rewrite String.eqb_refl. cbn.
      apply (fields_kept fs h1); [| exact (extends_agree _ _ _ He2)]. apply Hvs. intros m v.
      apply clean_plain. rewrite Hnames. exact ok.
  Qed.

  (** Reading of an object of the class `cls`: the tuple of what its fields `fs` are read as. *)
  Definition r_object : reading X :=
    Reading X read_object (cls :: field_touches fs) (field_enums fs) object_kept object_made.
End Object.

(** ** An object that is not read

    An object of a structure given no class (one from a library, or behind a remote call) has no fields the
    code names. It is read as what it holds: its fields, each a name and a value, as they are. *)

(** What an object holds, unread. *)
Definition unread : Type := list (string * val).

Section Unread.
  (** The class the objects are taken to be of. *)
  Context (cls : string).

  (** An object of the class `cls` that the heap has, read as what it holds. *)
  Definition read_unread (h : heap) (v : val) : option unread :=
    match v with
    | VObj (Ref c r) =>
        match h r with
        | Some (c', vs) => if String.eqb c cls && String.eqb c' cls then Some vs else None
        | None => None
        end
    | _ => None
    end.

  (** An unread object is read the same while the objects of its class are as they were. *)
  Lemma unread_kept h h' v x : read_unread h v = Some x -> agree [cls] h h' -> read_unread h' v = Some x.
  Proof.
    unfold read_unread. intros H Ha. read_cases H.
    match goal with Ec : (_ && _) = true |- _ =>
      destruct (andb_prop _ _ Ec) as [_ Ecls]; apply String.eqb_eq in Ecls;
      match goal with Eh : h _ = Some _ |- _ => rewrite Ecls in Eh; rewrite (Ha _ _ _ Eh (or_introl eq_refl)) end;
      rewrite <- Ecls at 2; rewrite Ec
    end.
    exact H.
  Qed.

  (** Whatever an object may hold is read of some object of the class, in a heap that has what a given heap with
      room has. *)
  Lemma unread_made h x : room h -> cased [] h -> exists h' v, extends h h' /\ room h' /\ read_unread h' v = Some x.
  Proof.
    intros [n Hn] _. pose (h2 := fun r => if Nat.eq_dec r n then Some (cls, x) else h r).
    exists h2, (VObj (Ref cls n)). repeat split.
    - intros r o Ho. unfold h2. destruct (Nat.eq_dec r n) as [-> |]; [| exact Ho].
      rewrite (Hn n (le_n n)) in Ho. discriminate.
    - exists (S n). intros r Hle. unfold h2. destruct (Nat.eq_dec r n); [lia | apply Hn; lia].
    - unfold read_unread, h2. destruct (Nat.eq_dec n n); [| contradiction]. rewrite String.eqb_refl. reflexivity.
  Qed.

  (** Reading of an object of the class `cls` as what it holds. *)
  Definition r_unread : reading unread := Reading unread read_unread [cls] [] unread_kept unread_made.
End Unread.

(** ** A value of one of two kinds: an enum's value, an object of one of its cases' classes *)

(** No value is read both ways. *)
Definition disjoint {A B : Type} (ra : reading A) (rb : reading B) : Prop :=
  forall h v a b, read ra h v = Some a -> read rb h v = Some b -> False.

Section Either.
  Context {A B : Type} (ra : reading A) (rb : reading B) (apart : disjoint ra rb).

  (** A value read one way or the other: as `ra` reads it, or else as `rb` reads it. *)
  Definition read_either (h : heap) (v : val) : option (A + B) :=
    match read ra h v with Some a => Some (inl a) | None => option_map inr (read rb h v) end.

  (** A value is read the same, one way or the other, while the objects `ra` and `rb` look at are as they were. *)
  Lemma either_kept h h' v x :
    read_either h v = Some x -> agree (touches ra ++ touches rb) h h' -> read_either h' v = Some x.
  Proof.
    unfold read_either. intros H Ha. apply agree_more in Ha as [Ha Hb].
    destruct (read ra h v) as [a |] eqn:Ea; [rewrite (kept ra Ea Ha); exact H |].
    destruct (read rb h v) as [b |] eqn:Eb; [| discriminate]. pose proof (kept rb Eb Hb) as Eb'.
    destruct (read ra h' v) as [a' |] eqn:Ea'; [destruct (apart _ _ _ _ Ea' Eb') |]. rewrite Eb'. exact H.
  Qed.

  (** Every typed value of either kind is read of some value, in a heap that has what a given heap with room has. *)
  Lemma either_made h x :
    room h -> cased (enums ra ++ enums rb) h -> exists h' v, extends h h' /\ room h' /\ read_either h' v = Some x.
  Proof.
    intros Hr Hc. unfold read_either. destruct x as [a | b].
    - destruct (made ra h a Hr (cased_left _ _ _ Hc)) as (h' & v & He & Hr' & Hv). exists h', v. rewrite Hv. auto.
    - destruct (made rb h b Hr (cased_right _ _ _ Hc)) as (h' & v & He & Hr' & Hv). exists h', v. repeat split; auto.
      destruct (read ra h' v) as [a |] eqn:Ea; [destruct (apart _ _ _ _ Ea Hv) |]. rewrite Hv. reflexivity.
  Qed.

  (** Reading of a value of one of two kinds: `inl` of what `ra` reads, `inr` of what `rb` reads. *)
  Definition r_either : reading (A + B) :=
    Reading _ read_either (touches ra ++ touches rb) (enums ra ++ enums rb) either_kept either_made.

  (** Read either, inverted: a value read as `inl a` is read as `a` by `ra`; one read as `inr b`, as `b` by `rb`. *)
  Lemma read_either_inv h v x :
    read r_either h v = Some x ->
    match x with inl a => read ra h v = Some a | inr b => read rb h v = Some b end.
  Proof.
    cbn. unfold read_either. destruct (read ra h v) as [a |]; [intros [= <-]; reflexivity |].
    destruct (read rb h v) as [b |]; [intros [= <-]; reflexivity | discriminate].
  Qed.

  (** A value `ra` reads is read, of the two kinds, as `inl` of that. *)
  Lemma read_inl h v a : read ra h v = Some a -> read r_either h v = Some (inl a).
  Proof. intros H. cbn. unfold read_either. rewrite H. reflexivity. Qed.

  (** A value `rb` reads is read, of the two kinds, as `inr` of that. *)
  Lemma read_inr h v b : read rb h v = Some b -> read r_either h v = Some (inr b).
  Proof.
    intros H. cbn. unfold read_either. destruct (read ra h v) as [a |] eqn:Ea; [destruct (apart _ _ _ _ Ea H) |].
    rewrite H. reflexivity.
  Qed.
End Either.

(** Objects of two classes are read apart. *)
Lemma objects_disjoint {X Y} c (fs : fields X) ok c' (fs' : fields Y) ok' :
  String.eqb c c' = false -> disjoint (r_object c fs ok) (r_object c' fs' ok').
Proof.
  intros Hne h v a b Ha Hb. cbn in Ha, Hb. unfold read_object in Ha, Hb.
  destruct v as [| | | | o | |]; try discriminate. destruct o; try discriminate.
  destruct (h _) as [[k vs] |]; [| discriminate].
  destruct (String.eqb _ c && String.eqb k c) eqn:E; [| discriminate].
  destruct (String.eqb _ c' && String.eqb k c') eqn:E'; [| discriminate].
  apply andb_prop in E as [_ E]. apply andb_prop in E' as [_ E']. apply String.eqb_eq in E, E'. subst.
  rewrite String.eqb_refl in Hne. discriminate.
Qed.

(** What is read apart from each of two readings is read apart from either. *)
Lemma either_disjoint {A B C} (ra : reading A) (rb : reading B) (rc : reading C) apart :
  disjoint ra rb -> disjoint ra rc -> disjoint ra (r_either rb rc apart).
Proof.
  intros Hb Hc h v a x Ha Hx. apply read_either_inv in Hx. destruct x; [exact (Hb _ _ _ _ Ha Hx) |].
  exact (Hc _ _ _ _ Ha Hx).
Qed.
