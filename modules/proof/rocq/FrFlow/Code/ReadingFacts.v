(** What a reading says: of the value it read, of a list read item by item, and of a heap changed at one object.

    A proof about code goes from typed values to the machine's values and back. The lemmas here are the steps:
    a reading that gave a typed value says what the machine's value is (`read_Z_inv`, `read_object_inv`, …);
    a machine's value of the right shape is read (`read_prop_of`, `read_object_of`, …); a list is read item by
    item (`read_all_map`, `read_all_filter`, …); and what is read stays when another object is written
    (`read_put`), or a field that is not read (`plain_written_other`). *)

From Stdlib Require Import String List ZArith Lia Bool Classical ClassicalDescription PropExtensionality.
Require Import FrFlow.Jvm.Machine FrFlow.Scala.Value FrFlow.Scala.Library.
Require Import FrFlow.Code.Reading.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.

(** ** What a reading that gave a value says of the value read *)

(** A field that is plain with a value: no thread writes it, and it holds the value. *)
Lemma plain_field (fs : list (string * val)) name v :
  plain fs name = Some v -> writer fs name = None /\ field fs name = Some v.
Proof. unfold plain. destruct (writer fs name); [discriminate | auto]. Qed.

(** Read integer, inverted: a value read as a number is that number, of any size. *)
Lemma read_Z_inv h v z : read r_Z h v = Some z -> v = vbig z.
Proof. cbn. intros H. read_cases H. injection H as <-. reflexivity. Qed.

(** Read string, inverted: a value read as a text is that text. *)
Lemma read_string_inv h v s : read r_string h v = Some s -> v = vstr s.
Proof. cbn. intros H. read_cases H. injection H as <-. reflexivity. Qed.

(** Read unit, inverted: a value read as the unit value is the unit value. *)
Lemma read_unit_inv h v x : read r_unit h v = Some x -> v = VUnit.
Proof. cbn. intros H. read_cases H. reflexivity. Qed.

(** A value read as a number of 32 bits or fewer is that number. *)
Lemma read_int_inv h v z : read r_int h v = Some z -> v = vint z.
Proof.
  destruct v as [| | | | o | |]; try discriminate. destruct o; try discriminate. cbn. intros [= ->]. reflexivity.
Qed.

(** A value read as a number of 64 bits is that number. *)
Lemma read_long_inv h v z : read r_long h v = Some z -> v = vlong z.
Proof.
  destruct v as [| | | | o | |]; try discriminate. destruct o; try discriminate. cbn. intros [= ->]. reflexivity.
Qed.

(** Read proposition, inverted: a value read as a proposition is a truth value, and the proposition is that it
    is true. *)
Lemma read_prop_inv h v (P : Prop) : read r_prop h v = Some P -> exists b, v = VBool b /\ P = (b = true).
Proof. cbn. unfold read_prop. intros H. read_cases H. injection H as <-. eauto. Qed.

(** A truth value read as a proposition it is true exactly when. *)
Lemma read_prop_of h b (P : Prop) : (b = true <-> P) -> read r_prop h (VBool b) = Some P.
Proof. intros H. cbn. f_equal. apply propositional_extensionality. exact H. Qed.

(** An object read as what it holds is an object of the class, and the heap has it holding that. *)
Lemma read_unread_inv cls h v x :
  read (r_unread cls) h v = Some x -> exists r, v = VObj (Ref cls r) /\ h r = Some (cls, x).
Proof.
  cbn. unfold read_unread. intros H. read_cases H.
  match goal with Ec : (_ && _) = true |- _ => destruct (andb_prop _ _ Ec) as [Ec1 Ec2] end.
  apply String.eqb_eq in Ec1, Ec2. subst. injection H as <-. eexists. split; [reflexivity | eassumption].
Qed.

(** An object of the class that the heap has is read as what it holds. *)
Lemma read_unread_of cls (h : heap) r x :
  h r = Some (cls, x) -> read (r_unread cls) h (VObj (Ref cls r)) = Some x.
Proof. cbn. unfold read_unread. intros ->. rewrite String.eqb_refl. reflexivity. Qed.

(** What the tactics below do first: a reading named through the description of a method (`Computes.method`) is
    written as the reading itself. `Computes` says how; here it is nothing. *)
Ltac read_described := idtac.

(** The values read as numbers, texts and truth values, each named as the value it is. *)
Ltac read_plain :=
  read_described;
  repeat match goal with
    | H : read r_string _ ?v = Some _ |- _ => is_var v; apply read_string_inv in H; subst v
    | H : read r_Z _ ?v = Some _ |- _ => is_var v; apply read_Z_inv in H; subst v
    | H : read r_int _ ?v = Some _ |- _ => is_var v; apply read_int_inv in H; subst v
    | H : read r_long _ ?v = Some _ |- _ => is_var v; apply read_long_inv in H; subst v
    | H : read r_unit _ ?v = Some _ |- _ => is_var v; apply read_unit_inv in H; subst v
    | H : read r_prop _ ?v = Some ?P |- _ => is_var v; is_var P; apply read_prop_inv in H as (? & -> & ->)
    end.

(** A proposition tested, as a truth value: true exactly when it holds. *)
Lemma test_true (P : Prop) : (if excluded_middle_informative P then true else false) = true <-> P.
Proof. destruct (excluded_middle_informative P); split; auto; discriminate. Qed.

(** A proposition tested is false exactly when it does not hold. *)
Lemma test_false (P : Prop) : (if excluded_middle_informative P then true else false) = false <-> ~ P.
Proof. destruct (excluded_middle_informative P); split; auto; try discriminate. intros H. contradiction. Qed.

(** A truth value that is true exactly when a proposition holds is the proposition tested. *)
Lemma test_of (b : bool) (P : Prop) : (b = true <-> P) -> (if excluded_middle_informative P then true else false) = b.
Proof.
  intros H. destruct (excluded_middle_informative P) as [p | n].
  - symmetry. apply H. exact p.
  - destruct b; [destruct n; apply H; reflexivity | reflexivity].
Qed.

(** Read through an isomorphism, inverted: what a value is read as is `to` of what `r` reads it as. *)
Lemma read_iso_inv {A B} (r : reading A) (to : A -> B) from back h v y :
  read (r_iso r to from back) h v = Some y -> exists x, read r h v = Some x /\ y = to x.
Proof. cbn. unfold read_iso. destruct (read r h v) as [x |]; [| discriminate]. intros H. injection H as <-. eauto. Qed.

(** A value `r` reads is read, through an isomorphism, as `to` of what `r` reads it as. *)
Lemma read_iso_of {A B} (r : reading A) (to : A -> B) from back h v x :
  read r h v = Some x -> read (r_iso r to from back) h v = Some (to x).
Proof. cbn. unfold read_iso. intros ->. reflexivity. Qed.

(** Read list, inverted: a value read as a list is a list of values, each read by `r`. *)
Lemma read_list_inv {A} (r : reading A) h v xs :
  read (r_list r) h v = Some xs -> exists vs, v = VList vs /\ read_all r h vs = Some xs.
Proof. cbn. unfold read_list. destruct v; try discriminate. eauto. Qed.

(** Read option, inverted: a value read as `Some a` is `some` of a value read as `a`; one read as `None` is
    `none`. *)
Lemma read_option_inv {A} (r : reading A) h v o :
  read (r_option r) h v = Some o ->
  match o with
  | Some a => exists x, v = some x /\ read r h x = Some a
  | None => v = none
  end.
Proof.
  cbn. unfold read_option. intros H. read_cases H;
    repeat match goal with E : String.eqb _ _ = true |- _ => apply String.eqb_eq in E; subst end;
    injection H as <-; first [reflexivity | eexists; split; [reflexivity | eassumption]].
Qed.

(** `some` of a value `r` reads is read as `Some` of what `r` reads it as. *)
Lemma read_some {A} (r : reading A) h x a : read r h x = Some a -> read (r_option r) h (some x) = Some (Some a).
Proof. cbn. intros ->. reflexivity. Qed.

(** `none` is read as `None`. *)
Lemma read_none {A} (r : reading A) h : read (r_option r) h none = Some None.
Proof. reflexivity. Qed.

(** Read object, inverted: a value read as an object is an object of the class that the heap has, and its
    fields are read as that. *)
Lemma read_object_inv {X} cls (fs : fields X) ok h v x :
  read (r_object cls fs ok) h v = Some x ->
  exists r vs, v = VObj (Ref cls r) /\ h r = Some (cls, vs) /\ read_fields fs h vs = Some x.
Proof.
  cbn. unfold read_object. intros H. read_cases H.
  match goal with Ec : (_ && _) = true |- _ =>
    apply andb_prop in Ec as [E1 E2]; apply String.eqb_eq in E1, E2; subst end.
  eauto.
Qed.

(** An object of the class that the heap has is read as what its fields are read as. *)
Lemma read_object_of {X} cls (fs : fields X) ok h r vs x :
  h r = Some (cls, vs) -> read_fields fs h vs = Some x -> read (r_object cls fs ok) h (VObj (Ref cls r)) = Some x.
Proof. cbn. intros -> H. rewrite String.eqb_refl. exact H. Qed.

(** Read field, inverted: where fields are read as `(a, b)`, the first holds a value read as `a`, with no thread
    writing it, and the rest are read as `b`. *)
Lemma read_field_inv {A B} name (r : reading A) (rest : fields B) h vs a b :
  read_fields (f_cons name r rest) h vs = Some (a, b) ->
  exists v, plain vs name = Some v /\ read r h v = Some a /\ read_fields rest h vs = Some b.
Proof.
  cbn. destruct (plain vs name) as [v |]; [| discriminate].
  destruct (read r h v) as [a' |] eqn:Ea; [| discriminate].
  destruct (read_fields rest h vs) as [b' |]; [| discriminate].
  intros H. injection H as <- <-. exists v. repeat split. exact Ea.
Qed.

(** A field that holds a value read as `a`, with no thread writing it, and the rest read as `b`, are read as
    `(a, b)`. *)
Lemma read_field_of {A B} name (r : reading A) (rest : fields B) h vs v a b :
  plain vs name = Some v -> read r h v = Some a -> read_fields rest h vs = Some b ->
  read_fields (f_cons name r rest) h vs = Some (a, b).
Proof. cbn. intros -> -> ->. reflexivity. Qed.

(** ** Lists read *)

(** A list of values, each read by `r`, is read as the list of what they are read as. *)
Lemma read_list_of {A} (r : reading A) h vs xs : read_all r h vs = Some xs -> read (r_list r) h (VList vs) = Some xs.
Proof. intros H. exact H. Qed.

(** Each of the values read is read as one of the typed values. *)
Lemma read_all_in {A} (r : reading A) h vs xs v :
  read_all r h vs = Some xs -> In v vs -> exists x, read r h v = Some x /\ In x xs.
Proof.
  revert xs. induction vs as [| w vs IH]; intros xs H Hin; [destruct Hin |]. cbn in H.
  destruct (read r h w) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [ys |] eqn:Er; [| discriminate]. injection H as <-.
  destruct Hin as [<- | Hin]; [exists a; cbn; auto |]. destruct (IH ys eq_refl Hin) as (x & Hx & Hi).
  exists x. cbn. auto.
Qed.

(** Values read, followed by more values read, are read as the typed values of the first followed by those of
    the second. *)
Lemma read_all_app {A} (r : reading A) h vs ws xs ys :
  read_all r h vs = Some xs -> read_all r h ws = Some ys -> read_all r h (vs ++ ws)%list = Some (xs ++ ys)%list.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hw; cbn in *; [injection H as <-; exact Hw |].
  destruct (read r h v) as [a |]; [| discriminate]. destruct (read_all r h vs) as [zs |]; [| discriminate].
  injection H as <-. rewrite (IH zs eq_refl Hw). reflexivity.
Qed.

(** A value read, before values read, is read with them as its typed value before theirs. *)
Lemma read_all_cons {A} (r : reading A) h v vs x xs :
  read r h v = Some x -> read_all r h vs = Some xs -> read_all r h (v :: vs) = Some (x :: xs).
Proof. cbn. intros -> ->. reflexivity. Qed.

(** What a function on values gives of each value is read as what a function on typed values gives of it. *)
Lemma read_all_map {A B} (r : reading A) (r' : reading B) h vs xs (g : val -> val) (k : A -> B) :
  read_all r h vs = Some xs -> (forall v x, In v vs -> read r h v = Some x -> read r' h (g v) = Some (k x)) ->
  read_all r' h (map g vs) = Some (map k xs).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hg; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |]; [| discriminate]. injection H as <-.
  rewrite (Hg v a (or_introl eq_refl) E), (IH zs eq_refl (fun w x Hin => Hg w x (or_intror Hin))). reflexivity.
Qed.

(** A test on values that agrees with a test on what they are read as. *)
Definition tests {A} (r : reading A) h (vs : list val) (f : val -> bool) (p : A -> bool) : Prop :=
  forall v x, In v vs -> read r h v = Some x -> f v = p x.

(** Tests that agree on a list's values agree on those after the first. *)
Lemma tests_tail {A} (r : reading A) h v vs f p : tests r h (v :: vs) f p -> tests r h vs f p.
Proof. intros H w x Hin. apply H. right. exact Hin. Qed.

(** The values a test keeps are read as the typed values that the test it agrees with keeps. *)
Lemma read_all_filter {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p -> read_all r h (filter f vs) = Some (filter p xs).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E). specialize (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)).
  destruct (p a); [cbn; rewrite E, IH; reflexivity | exact IH].
Qed.

(** The first value a test finds is read as the first typed value that the test it agrees with finds; where the
    one finds none, the other finds none. *)
Lemma read_all_find {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p ->
  match find f vs with
  | Some v => exists x, read r h v = Some x /\ find p xs = Some x
  | None => find p xs = None
  end.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E). destruct (p a); [eauto |].
  exact (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)).
Qed.

(** A test holds of some of the values exactly when the test it agrees with holds of some of the typed values. *)
Lemma read_all_existsb {A} (r : reading A) h vs xs f p :
  read_all r h vs = Some xs -> tests r h vs f p -> existsb f vs = existsb p xs.
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf; cbn in *; [injection H as <-; reflexivity |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-.
  cbn. rewrite (Hf v a (or_introl eq_refl) E), (IH zs eq_refl (tests_tail _ _ _ _ _ _ Hf)). reflexivity.
Qed.

(** Values folded from the left by a function on values are read as the typed values folded by a function on
    typed values, where what the one gives at each step is read as what the other gives. *)
Lemma read_all_fold {A B} (r : reading A) (rb : reading B) h vs xs (f : val -> val -> val) (k : B -> A -> B) :
  read_all r h vs = Some xs ->
  (forall acc b v x, read rb h acc = Some b -> In v vs -> read r h v = Some x -> read rb h (f acc v) = Some (k b x)) ->
  forall z b, read rb h z = Some b -> read rb h (fold_left f vs z) = Some (fold_left k xs b).
Proof.
  revert xs. induction vs as [| v vs IH]; intros xs H Hf z b Hz; cbn in *; [injection H as <-; exact Hz |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_all r h vs) as [zs |] eqn:Ez; [| discriminate]. injection H as <-. cbn.
  apply (IH zs eq_refl); [intros acc b' w x Hacc Hin; apply Hf; auto |].
  apply Hf; auto.
Qed.

(** ** Functions on values, from functions on what they are read as *)

(** The test on values that a test on what they are read as is. *)
Definition tested_as {A} (r : reading A) (h : heap) (p : A -> bool) (v : val) : bool :=
  match read r h v with Some x => p x | None => false end.

(** The test on values that a test on typed values is agrees with it, on any values. *)
Lemma tested_as_tests {A} (r : reading A) h vs p : tests r h vs (tested_as r h p) p.
Proof. intros v x _ Hv. unfold tested_as. rewrite Hv. reflexivity. Qed.

(** What a field of an object holds. *)
Definition held_in (h : heap) (name : string) (v : val) : val :=
  match v with
  | VObj (Ref _ r) =>
      match h r with
      | Some (_, fs) => match plain fs name with Some w => w | None => VUnit end
      | None => VUnit
      end
  | _ => VUnit
  end.

(** A field of an object the heap has holds what it is plain with. *)
Lemma held_in_plain h name c r fs w :
  h r = Some (c, fs) -> plain fs name = Some w -> held_in h name (VObj (Ref c r)) = w.
Proof. intros Hr Hp. cbn. rewrite Hr, Hp. reflexivity. Qed.

(** ** A heap changed at one object *)

(** `h'` is `h` but at `r`, where it has `o`. *)
Definition put (h : heap) (r : nat) (o : string * list (string * val)) (h' : heap) : Prop :=
  h' r = Some o /\ forall r', r' <> r -> h' r' = h r'.

(** A heap changed at one object, and changed there again, is the first heap changed there the second way. *)
Lemma put_again h r o1 o2 h1 h2 : put h r o1 h1 -> put h1 r o2 h2 -> put h r o2 h2.
Proof. intros [_ H1] [E H2]. split; [exact E |]. intros r' Hne. rewrite (H2 r' Hne). auto. Qed.

(** A reading that does not look at the changed object's class reads the same after. *)
Lemma put_agree cs h h' r c fs o :
  h r = Some (c, fs) -> existsb (String.eqb c) cs = false -> put h r o h' -> agree cs h h'.
Proof.
  intros Hr Hc [_ H] r' c' fs' Hr' Hin. destruct (Nat.eq_dec r' r) as [-> | Hne]; [| rewrite (H r' Hne); exact Hr'].
  rewrite Hr in Hr'. injection Hr' as <- <-. apply not_true_iff_false in Hc. destruct Hc.
  apply existsb_exists. exists c. split; [exact Hin | apply String.eqb_refl].
Qed.

(** An object made: every object there was is as it was. *)
Lemma put_extends h h' r o : h r = None -> put h r o h' -> extends h h'.
Proof.
  intros Hr [_ H] r' o' Hr'. destruct (Nat.eq_dec r' r) as [-> | Hne]; [congruence | rewrite (H r' Hne); exact Hr'].
Qed.

(** What is read is read the same once an object of a class the reading does not look at is changed. *)
Lemma read_put {X} (rd : reading X) h h' r c fs o v x :
  h r = Some (c, fs) -> put h r o h' -> existsb (String.eqb c) (touches rd) = false ->
  read rd h v = Some x -> read rd h' v = Some x.
Proof. intros Hr Hp Hc H. exact (kept rd H (put_agree _ _ _ _ _ _ _ Hr Hc Hp)). Qed.

(** What is read is read the same once an object is made. *)
Lemma read_made {X} (rd : reading X) h h' r o v x :
  h r = None -> put h r o h' -> read rd h v = Some x -> read rd h' v = Some x.
Proof. intros Hr Hp H. exact (kept_extends rd _ _ _ _ H (put_extends _ _ _ _ Hr Hp)). Qed.

(** ** A field written *)

(** Two field names that have nothing to do with each other: neither is the other, nor the other's mark. *)
Definition apart (m n : string) : bool :=
  negb (String.eqb m n) && negb (String.eqb m (writing n)) && negb (String.eqb n (writing m)).

(** The length of two texts, one after the other, is the sum of their lengths. *)
Lemma length_append (a b : string) : String.length (a ++ b) = String.length a + String.length b.
Proof. induction a as [| c a IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** The mark of a field being written is not the field's name. *)
Lemma writing_ne (n : string) : writing n <> n.
Proof.
  intros H. apply (f_equal String.length) in H. unfold writing in H. rewrite length_append in H. cbn in H. lia.
Qed.

(** Two fields with the same mark are the same field. *)
Lemma writing_inj (m n : string) : writing m = writing n -> m = n.
Proof.
  unfold writing. revert n. induction m as [| c m IH]; intros [| d n] H; cbn in H; [reflexivity | | |].
  - apply (f_equal String.length) in H. cbn in H. rewrite length_append in H. cbn in H. lia.
  - apply (f_equal String.length) in H. cbn in H. rewrite length_append in H. cbn in H. lia.
  - injection H as -> H. f_equal. exact (IH n H).
Qed.

(** A field taken away is no field of what is left. *)
Lemma field_without_same (fs : list (string * val)) (n : string) : field (without_field fs n) n = None.
Proof.
  induction fs as [| [k v] rest IH]; cbn; [reflexivity |].
  destruct (String.eqb k n) eqn:E; [exact IH | cbn; rewrite E; exact IH].
Qed.

(** A field once a thread has marked it and stored a value in it (`Meaning.set_field`): it holds the value, no
    thread writes it, and the fields apart from it are as they were. *)
Lemma plain_written_same (fs : list (string * val)) name (w x : val) :
  plain (written (with_field fs (writing name) w) name x) name = Some x.
Proof.
  unfold plain, writer, written. rewrite field_without_same.
  rewrite field_without_other by apply writing_ne. apply field_with_same.
Qed.

(** A field apart from the one written is as it was. *)
Lemma plain_written_other (fs : list (string * val)) name (w x : val) m :
  apart m name = true -> plain (written (with_field fs (writing name) w) name x) m = plain fs m.
Proof.
  unfold apart. intros H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply negb_true_iff, String.eqb_neq in H1, H2, H3.
  assert (writing name <> writing m) as Hw by (intros E; apply writing_inj in E; congruence).
  unfold plain, writer, written.
  rewrite !field_without_other by congruence. rewrite !field_with_other by congruence. reflexivity.
Qed.
