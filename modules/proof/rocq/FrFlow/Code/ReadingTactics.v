(** Tactics that take a reading apart in a proof.

    A hypothesis `read r h v = Some x` of a record, an enum or a list says what the machine's value `v` is.
    `read_open` names the object and its fields, `read_alt` goes by the case of an enum's value, `read_enum`
    by the case that holds nothing, and `read_close` proves that a machine's value is read as a typed value. *)

From Stdlib Require Import String List ZArith Lia Bool Classical ClassicalDescription PropExtensionality.
Require Import FrFlow.Jvm.Machine FrFlow.Scala.Value FrFlow.Scala.Library.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.ReadingEnums.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.

(** ** A record's reading taken apart *)

(** A value `r` reads as `from y` is read, through the isomorphism, as `y`. *)
Lemma read_iso_from {A B} (r : reading A) (to : A -> B) from back h v y :
  read r h v = Some (from y) -> read (r_iso r to from back) h v = Some y.
Proof. intros H. rewrite (read_iso_of r to from back h v _ H). f_equal. apply back. Qed.

(** A value read as a record is an object of the record's class. *)
Lemma read_record_ref {X Y} cls (fs : fields X) ok (to : X -> Y) from back h v y :
  read (r_iso (r_object cls fs ok) to from back) h v = Some y -> exists r, v = VObj (Ref cls r).
Proof.
  intros H. apply read_iso_inv in H as (x & H & _). apply read_object_inv in H as (r & vs & -> & _). eauto.
Qed.

(** A value read as a record is an object of the record's class: the value is named as that object. What is
    known of it stays. *)
Ltac read_ref H :=
  read_described;
  lazymatch type of H with
  | read ?r _ _ = Some _ =>
      let H' := fresh in let p := fresh "r" in
      pose proof H as H'; unfold r in H'; apply read_record_ref in H' as [p ->]
  end.

(** Fields read, taken apart: of each field in turn, the value it holds and what that value is read as. *)
Ltac read_fields_open H :=
  lazymatch type of H with
  | read_fields (f_cons _ _ _) _ _ = Some ?x =>
      tryif is_var x then destruct x as [? ?] else idtac;
      let v := fresh "v" in let Hp := fresh "Hp" in let Hv := fresh "Hv" in
      apply read_field_inv in H as (v & Hp & Hv & H); read_fields_open H
  | read_fields f_nil _ _ = Some ?x => tryif is_var x then destruct x else idtac; clear H
  | _ => clear H
  end.

(** A value read as a record (`r_iso` of `r_object`, as a model's readings are): the object it is, in the heap,
    and each of its fields with what it is read as. The record is the one made of those. The value may be
    named as an object already (`read_ref`). *)
Ltac read_open H :=
  read_described;
  lazymatch type of H with
  | read ?r _ _ = Some ?y =>
      unfold r in H;
      let x := fresh "x" in let E := fresh "E" in
      apply read_iso_inv in H as (x & H & E);
      let p := fresh "r" in let vs := fresh "vs" in let Hr := fresh "Hr" in let Ev := fresh "E" in
      apply read_object_inv in H as (p & vs & Ev & Hr & H);
      lazymatch type of Ev with ?v = _ => tryif is_var v then subst v else (injection Ev as ->) end;
      read_fields_open H; cbn beta iota in E; try subst y
  end.

(** One of an enum's cases that hold nothing: a goal for each. *)
Ltac read_one x :=
  let T := type of x in let T' := eval hnf in T in
  lazymatch T' with
  | Empty_set => destruct x
  | _ => let y := fresh "x" in destruct x as [[] | y]; [| read_one y]
  end.

(** Read alternative: a value read as one of an enum's cases, a goal for each. Of a case that holds nothing, the
    object the module holds in its field; of one that holds something, its object and what its fields are read as. *)
Ltac read_alt H :=
  lazymatch type of H with
  | read (r_either _ _ _) _ _ = Some ?x => apply read_either_inv in H; destruct x as [? | ?]; read_alt H
  | read (r_cases ?e _) _ _ = Some ?x =>
      let r := fresh "r" in let ms := fresh "ms" in let E := fresh "E" in let Hm := fresh "Hm" in
      apply read_cases_inv in H as (r & ms & E & Hm & H);
      cbv [e_place e_module e_class e] in E, Hm;
      lazymatch type of E with ?v = _ => tryif is_var v then subst v else (injection E as ->) end;
      try match goal with
        | Hm' : ?h ?p = Some (?m, ?ms') |- _ =>
            lazymatch type of Hm with h p = Some (m, ms) =>
              tryif constr_eq ms ms' then fail else (rewrite Hm' in Hm; injection Hm as <-) end
        end;
      read_one x; cbv [case_name e_names e] in H;
      try match goal with
        | Hq : plain ?f ?n = Some _ |- _ =>
            lazymatch type of H with plain f n = Some _ =>
              tryif constr_eq H Hq then fail else (rewrite Hq in H; injection H as <-) end
        end
  | read (r_object _ _ _) _ _ = Some _ =>
      let p := fresh "r" in let vs := fresh "vs" in let Hr := fresh "Hr" in let Ev := fresh "E" in
      apply read_object_inv in H as (p & vs & Ev & Hr & H);
      lazymatch type of Ev with ?v = _ => tryif is_var v then subst v else (injection Ev as ->) end;
      read_fields_open H
  end.

(** A value read as an enum (a model's reading of one): a goal for each case. Of a case that holds something,
    the object the value is, of the case's class, and each of its fields with what it is read as. Of a case
    that holds nothing, the value is the object the enum's module holds in the field of the case's name; where
    the module and what it holds there are known already (`cased_open`), the value is named as that object. *)
Ltac read_enum H :=
  read_described;
  lazymatch type of H with
  | read ?r _ _ = Some ?y =>
      unfold r in H; let x := fresh "x" in let E := fresh "E" in
      apply read_iso_inv in H as (x & H & E); read_alt H; cbn beta iota in E; try subst y
  end.

(** What a call takes of an enum's cases that hold nothing (`cased`, or `cases_made` of the enum `e`): the
    enum's module, that it is initialised, and for each such case the object the module holds for it. Two of
    them are at different places. *)
Ltac cased_open H e :=
  let ms := fresh "ms" in let Hm := fresh "Hm" in let Hi := fresh "Hinit" in let Hn := fresh "Hn" in
  let Ha := fresh "Ha" in
  lazymatch type of H with
  | cases_made _ _ => destruct H as (ms & Hm & Hi & Hn & Ha)
  | _ => destruct (H e ltac:(lazy; tauto)) as (ms & Hm & Hi & Hn & Ha)
  end;
  unfold initialised in Hi; cbv [e_place e_module e] in Hm;
  let names := eval cbv [e_names e] in (e_names e) in
  let rec apart n r Hp before :=
    lazymatch before with
    | (?n', ?r', ?Hp', ?rest) =>
        let E := fresh "E" in let E' := fresh "E" in
        assert (Nat.eqb r r' = false) as E
          by (apply Nat.eqb_neq; intros Er; rewrite Er in Hp;
              discriminate (Ha n n' _ ltac:(cbv [e_names e In]; tauto) ltac:(cbv [e_names e In]; tauto) Hp Hp'));
        assert (Nat.eqb r' r = false) as E' by (rewrite Nat.eqb_sym; exact E);
        apart n r Hp rest
    | _ => idtac
    end in
  let rec go l before :=
    lazymatch l with
    | ?n :: ?rest =>
        let r := fresh "r" in let fs := fresh "fs" in let Hp := fresh "Hp" in let Hr := fresh "Hr" in
        destruct (Hn n ltac:(cbv [e_names e In]; tauto)) as (r & fs & Hp & Hr);
        cbv [e_class e] in Hp, Hr; apart n r Hp before; go rest (n, r, Hp, before)
    | _ => idtac
    end in
  go names tt; clear Hn Ha.

(** A record read of an object, or a case of an enum read of an object of the case's class: of each field, in
    order, what its value is read as. The object and its fields as they are (`plain`) are taken from what is
    known. *)
Ltac read_close :=
  read_described;
  lazymatch goal with
  | |- read ?r _ _ = Some _ =>
      unfold r; apply read_iso_from; lazy beta;
      try (lazy beta iota; progress repeat first [apply read_inl | apply read_inr]);
      eapply read_object_of; [eassumption |];
      repeat (eapply read_field_of; [eassumption | |]); try reflexivity
  end.
