(** What an operation leaves of the objects of the code.

    The heap of the machine changes only where an object is made (`Made`), a field is written (`Wrote`), or a
    mark is put on an object that is no value of a field (`Touched`). This is said here of each operation as
    the machine performs it (`Machine.opstep`), where the state it leaves has not gone wrong. The laws of an
    execution about objects are proven from it. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** A variable's field is no mark *)

Lemma append_length (a b : string) : String.length (a ++ b) = (String.length a + String.length b)%nat.
Proof. induction a as [| c a IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** The mark that a field is being written is not the field of a variable. *)
Lemma writing_other (name : string) : writing name <> var_field.
Proof.
  intros E. apply (f_equal String.length) in E. unfold writing in E. rewrite append_length in E. cbn in E. lia.
Qed.

(** Where an object keeps which thread has entered a name is not the field of a variable. *)
Lemma entered_other (name : string) : entered name <> var_field.
Proof.
  intros E. apply (f_equal String.length) in E. unfold entered in E. rewrite append_length in E. cbn in E. lia.
Qed.

(** The mark that a field is being written is not the field itself. *)
Lemma writing_itself (name : string) : writing name <> name.
Proof.
  intros E. apply (f_equal String.length) in E. unfold writing in E. rewrite append_length in E. cbn in E. lia.
Qed.

(** A field written holds what was written. *)
Lemma field_written (fields : list (string * val)) (name : string) (v : val) :
  field (Machine.written fields name v) name = Some v.
Proof.
  unfold Machine.written. rewrite field_without_other by apply writing_itself. apply field_with_same.
Qed.

(** ** What an operation does to the objects *)

Inductive effect :=
  | Nothing
  | Made (cls : string) (fields : list (string * val)) (r : nat)
  | Wrote (r : nat) (f : string) (v : val)
  | Touched (r : nat).

(** What an operation that gave `x` did to the objects. *)
Definition op_effect {X : Type} (o : op X) : X -> effect :=
  match o in Machine.op _ _ X return X -> effect with
  | ObjNew cls fields => fun x => match x with inr r => Made cls fields r | inl _ => Nothing end
  | ObjSet r f v => fun _ => Wrote r f v
  | ObjMark r _ => fun _ => Touched r
  | Enter r _ _ => fun _ => Touched r
  | _ => fun _ => Nothing
  end.

(** The objects are as they were, but for the one at `r`. *)
Definition changed (σ σ' : state) (r : nat) (o : Machine.object code obj) : Prop :=
  forall r', s_obj σ' r' = if Nat.eq_dec r' r then Some o else s_obj σ r'.

Lemma changed_set (σ : state) (r : nat) (o : Machine.object code obj) : changed σ (set_obj σ r o) r o.
Proof. intros r'. reflexivity. Qed.

Lemma changed_same (σ σ' : state) (r : nat) (o : Machine.object code obj) :
  s_obj σ r = Some o -> (forall r', s_obj σ' r' = s_obj σ r') -> changed σ σ' r o.
Proof. intros H Hs r'. rewrite Hs. destruct (Nat.eq_dec r' r) as [-> |]; [exact H | reflexivity]. Qed.

(** A thread's interrupt status cleared, or a thread ended, leaves the objects. *)
Lemma objects_clear (σ : state) (t : tid) : s_obj (clear_intr σ t) = s_obj σ.
Proof. unfold clear_intr. destruct (s_th σ t); reflexivity. Qed.

Lemma objects_terminate (σ : state) (t : tid) : s_obj (terminate σ t) = s_obj σ.
Proof. unfold terminate. destruct (s_th σ t); reflexivity. Qed.

(** An operation the machine performed, which left a state that has not gone wrong, left the objects as its
    effect says: as they were; one made at a free place; one field written; or one object's marks changed, the
    field of a variable kept. *)
Lemma opstep_effect (t : tid) (X : Type) (o : op X) (σ : state) (x : X) (σ' : state) :
  opstep t o σ x σ' -> s_wrong σ' = None ->
  match op_effect o x with
  | Nothing => forall r, s_obj σ' r = s_obj σ r
  | Made cls fields r => s_obj σ r = None /\ changed σ σ' r (cls, fields)
  | Wrote r f v => exists cls fs, s_obj σ r = Some (cls, fs) /\ changed σ σ' r (cls, Machine.written fs f v)
  | Touched r => exists cls fs fs',
      s_obj σ r = Some (cls, fs) /\ field fs' var_field = field fs var_field /\ changed σ σ' r (cls, fs')
  end.
Proof.
  destruct o; cbn [op_effect]; cbn; intros H W.
  all: repeat match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : exists _, _ |- _ => destruct H
       | H : _ \/ _ |- _ => destruct H
       | H : went_wrong _ |- _ => contradiction
       | H : match ?e with _ => _ end |- _ => destruct e eqn:?
       end; subst.
  all: try (intros r0; rewrite ?objects_clear, ?objects_terminate; reflexivity).
  all: try (split; [assumption | apply changed_set]).
  all: try (eexists _, _; split; [reflexivity | apply changed_set]).
  all: try (eexists _, _, _; (split; [reflexivity | split; [| apply changed_set]]);
            apply field_with_other; (apply writing_other || apply entered_other)).
  all: eexists _, _, _; split; [reflexivity | split; [reflexivity |]];
    (apply changed_same; [eassumption | intros r0; rewrite ?objects_clear; reflexivity]).
Qed.
