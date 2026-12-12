(** An execution written out as a list of events, and which value of the code each of its references is.

    - `history_of`: the execution whose events are those of a list, in order, from the moment 0; `among` says
      where an event of it is, one case for each event of the list;
    - `naming_of`: which value of the code each reference of the execution is, from a table of them. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia Classical PropExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk.
Require FrFlow.Code.Anf.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.


(** ** An execution written out *)

(** The events of the list, one at each moment from 0; nothing happens before, nor after. *)
Definition history_of (events : list Event) (w : Z) : Event :=
  if w <? 0 then Event_Stutter else nth (Z.to_nat w) events Event_Stutter.

(** The event `e` is the one of the list at the moment `w`, the list beginning at the moment `k`. *)
Fixpoint among (k : Z) (events : list Event) (w : Z) (e : Event) : Prop :=
  match events with
  | [] => False
  | x :: rest => (w = k /\ e = x) \/ among (k + 1) rest w e
  end.

(** The item at `n` of the list is nothing happening, or the event of the list at the moment `k + n`, the list
    beginning at the moment `k`. *)
Lemma nth_among (events : list Event) (k : Z) (n : nat) :
  nth n events Event_Stutter = Event_Stutter \/ among k events (k + Z.of_nat n) (nth n events Event_Stutter).
Proof.
  revert k n. induction events as [| x rest IH]; intros k n.
  - left. destruct n; reflexivity.
  - destruct n as [| n].
    + right. left. split; [cbn; lia | reflexivity].
    + destruct (IH (k + 1) n) as [E | E]; [left; exact E | right; right].
      replace (k + Z.of_nat (S n)) with (k + 1 + Z.of_nat n) by lia. exact E.
Qed.

(** What happens at a moment is nothing, or one of the events written, at its moment. *)
Lemma history_among (events : list Event) (w : Z) :
  history_of events w = Event_Stutter \/ among 0 events w (history_of events w).
Proof.
  unfold history_of. destruct (w <? 0) eqn:E; [left; reflexivity |]. apply Z.ltb_ge in E.
  destruct (nth_among events 0 (Z.to_nat w)) as [H | H]; [left; exact H | right].
  replace (0 + Z.of_nat (Z.to_nat w)) with w in H by lia. exact H.
Qed.

(** ** Which value of the code each reference is *)

(** The value the table gives the reference `n`: that of its first entry for `n`. *)
Fixpoint ref_at (refs : list (Z * val)) (n : Z) : option val :=
  match refs with
  | [] => None
  | (m, v) :: rest => if Z.eqb m n then Some v else ref_at rest n
  end.

(** A reference is the value the table gives it; any other value is what it is in every execution. *)
Definition named_by (refs : list (Z * val)) (x : Value) : option val :=
  match x with
  | Value_Reference n => ref_at refs n
  | other => plain_val other
  end.

(** The class of an exception of the JDK that is known by its class alone. *)
Definition exn_class (e : exn) : option string :=
  match e with
  | InterruptedException => Some "java.lang.InterruptedException"
  | IllegalStateException => Some "java.lang.IllegalStateException"
  | IllegalThreadStateException => Some "java.lang.IllegalThreadStateException"
  | NullPointerException => Some "java.lang.NullPointerException"
  | NoSuchElementException => Some "java.util.NoSuchElementException"
  | Machine.Other cls => match made_exn cls with Machine.Other _ => Some cls | _ => None end
  | _ => None
  end.

(** An exception known by its class is the one made of that class. *)
Lemma exn_class_made (e : exn) (cls : string) : exn_class e = Some cls -> made_exn cls = e.
Proof.
  destruct e; cbn; try discriminate; try (intros H; injection H as <-; reflexivity).
  destruct (made_exn class) eqn:E; try discriminate. intros H. injection H as <-.
  unfold made_exn in *.
  repeat match type of E with context [String.eqb ?x ?y] => destruct (String.eqb x y); try discriminate E end.
  reflexivity.
Qed.

(** The exception made of a class is known by that class. *)
Lemma made_exn_class (cls : string) : exn_class (made_exn cls) = Some cls.
Proof.
  unfold made_exn.
  repeat match goal with
    |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; [reflexivity |] end.
  cbn. unfold made_exn.
  repeat match goal with
    |- context [String.eqb ?x ?y] => destruct (String.eqb_spec x y) as [-> | ?]; [contradiction |] end.
  reflexivity.
Qed.

(** The value of an execution that a value of the code is in every execution: unit, a truth value, a number, a
    text, no object, an exception of the JDK by its class. None for any other value: a reference names it. *)
Definition plain_of (v : val) : option Value :=
  match v with
  | VUnit => Some Value_Unit_
  | VBool b => Some (Value_Bool_ (b = true))
  | VObj (Int z) => Some (Value_Int_ z)
  | VObj (Str s) => Some (Value_Str s)
  | VObj Null => Some Value_Null
  | VExn e => option_map Value_Thrown (exn_class e)
  | _ => None
  end.

(** The value of an execution that a value of the code is in every execution is, by itself, that value of the
    code. *)
Lemma plain_of_val (v : val) (x : Value) : plain_of v = Some x -> plain_val x = Some v.
Proof.
  destruct v as [| b | | e | o | |]; cbn; try discriminate.
  - intros H. injection H as <-. reflexivity.
  - intros H. injection H as <-. exact (of_bool plain_naming b).
  - destruct (exn_class e) as [cls |] eqn:E; cbn; [| discriminate]. intros H. injection H as <-. cbn.
    rewrite (exn_class_made e cls E). reflexivity.
  - destruct o; try discriminate; intros H; injection H as <-; reflexivity.
Qed.

(** A value of the code that a value of an execution is by itself is a value of the execution in every
    execution. *)
Lemma plain_val_of (x : Value) (v : val) : plain_val x = Some v -> plain_of v <> None.
Proof.
  destruct x as [| P | z | s | r | cls |]; cbn; try discriminate; try (intros H; injection H as <-; discriminate).
  - repeat destruct (excluded_middle_informative _); try discriminate; intros H; injection H as <-; discriminate.
  - intros H. injection H as <-. cbn. rewrite made_exn_class. discriminate.
Qed.

(** A value a reference can be: one that is no value of every execution. *)
Definition referred (v : val) : bool := match plain_of v with None => true | Some _ => false end.

(** The table names each value once, by one reference, and only values a reference can be. *)
Fixpoint well_named (refs : list (Z * val)) : bool :=
  match refs with
  | [] => true
  | (n, v) :: rest =>
      referred v && forallb (fun p => negb (Z.eqb (fst p) n) && negb (val_eqb (snd p) v)) rest &&
      well_named rest
  end.

(** Each object of the code the table names is of the class its place has. *)
Definition placed (places : nat -> string) (refs : list (Z * val)) : bool :=
  forallb (fun p => match snd p with VObj (Ref c r) => String.eqb (places r) c | _ => true end) refs.

(** A reference and the value the table gives it are an entry of the table. *)
Lemma ref_at_in refs n v : ref_at refs n = Some v -> In (n, v) refs.
Proof.
  induction refs as [| [m u] rest IH]; cbn; [discriminate |].
  destruct (Z.eqb_spec m n) as [-> | _]; [intros E; injection E as ->; left; reflexivity | right; auto].
Qed.

(** In a table that is well named, two references given the same value are one reference. *)
Lemma ref_at_one refs n m v : well_named refs = true -> ref_at refs n = Some v -> ref_at refs m = Some v -> n = m.
Proof.
  induction refs as [| [k u] rest IH]; cbn; [discriminate |]. intros Hw Hn Hm.
  apply andb_true_iff in Hw as [Hw Hrest]. apply andb_true_iff in Hw as [_ Hfresh].
  assert (forall j, ref_at rest j = Some u -> False) as Hnot.
  { intros j Hj. apply ref_at_in in Hj. pose proof (proj1 (forallb_forall _ _) Hfresh _ Hj) as Hp. cbn in Hp.
    apply andb_true_iff in Hp as [_ Hp]. apply negb_true_iff in Hp. rewrite (proj2 (val_eqb_eq u u) eq_refl) in Hp.
    discriminate Hp. }
  destruct (Z.eqb_spec k n) as [Ekn | Hkn], (Z.eqb_spec k m) as [Ekm | Hkm].
  - congruence.
  - injection Hn as ->. destruct (Hnot m Hm).
  - injection Hm as ->. destruct (Hnot n Hn).
  - exact (IH Hrest Hn Hm).
Qed.

(** In a table that is well named, the value given a reference is one a reference can be. *)
Lemma ref_at_referred refs n v : well_named refs = true -> ref_at refs n = Some v -> referred v = true.
Proof.
  induction refs as [| [k u] rest IH]; cbn; [discriminate |]. intros Hw Hn.
  apply andb_true_iff in Hw as [Hw Hrest]. apply andb_true_iff in Hw as [Hu _].
  destruct (Z.eqb_spec k n) as [_ | _]; [injection Hn as <-; exact Hu | exact (IH Hrest Hn)].
Qed.

(** A value of the code that a value of an execution is by itself is not one a reference can be. *)
Lemma plain_not_referred x v : plain_val x = Some v -> referred v = false.
Proof. intros H. unfold referred. destruct (plain_of v) eqn:E; [reflexivity | destruct (plain_val_of x v H E)]. Qed.

(** The naming a table of references gives: a reference is the value the table gives it, any other value what
    it is by itself, and the object at each place is of the class `places` says. *)
Definition naming_of (refs : list (Z * val)) (places : nat -> string) :
  well_named refs = true -> placed places refs = true -> naming.
Proof.
  intros Hw Hp.
  refine (Naming (named_by refs) places (of_unit plain_naming) (of_bool plain_naming) (of_int plain_naming)
    (of_str plain_naming) (of_thrown plain_naming) (of_null plain_naming) _ _).
  - intros x y v Hx Hy.
    destruct x as [| P | z | s | n | cls |], y as [| Q | z' | s' | m | cls' |];
      try exact (one_name plain_naming _ _ _ Hx Hy);
      try (cbn [named_by] in Hx, Hy;
        first [ rewrite (ref_at_one refs n m v Hw Hx Hy); reflexivity
              | pose proof (ref_at_referred refs _ v Hw Hx) as R;
                rewrite (plain_not_referred _ v Hy) in R; discriminate R
              | pose proof (ref_at_referred refs _ v Hw Hy) as R;
                rewrite (plain_not_referred _ v Hx) in R; discriminate R ]).
  - intros x c r Hx. destruct x as [| P | z | s | n | cls |];
      try (pose proof (plain_not_referred _ _ Hx) as R; discriminate R).
    cbn [named_by] in Hx. apply ref_at_in in Hx.
    pose proof (proj1 (forallb_forall _ _) Hp _ Hx) as Hc. cbn in Hc. apply String.eqb_eq in Hc. exact Hc.
Defined.
