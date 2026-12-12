(** Tactics that go through a program, applying the rules of `Meets.v` to what the program does next.

    `step` applies the rule of the next operation and leaves the claim to prove at its event. `pass` does the
    same where the claim says nothing of that event (`miss`). `pass_to m` passes every event up to the call
    of `m`. `typed` takes from a response what is known of its value by its class. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia Classical.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk.
Require FrFlow.Scala.Jdk FrFlow.Code.Anf.
Require Export FrFlow.Rules.Meets.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.

(** ** The values an event names, one by one *)

(** No value of the execution: the values of the code it names are none. *)
Lemma vals_none (R : Value -> val -> Prop) vs : Forall2 R [] vs -> vs = [].
Proof. intros H. inversion H. reflexivity. Qed.

(** One value of the execution: the values of the code it names are one, which it names. *)
Lemma vals_one (R : Value -> val -> Prop) y vs : Forall2 R [y] vs -> exists v, vs = [v] /\ R y v.
Proof. intros H. inversion H as [| ? v ? vs' Hy Hr]; subst. inversion Hr; subst. eauto. Qed.

(** No argument of the code: the values of the execution that name the arguments are none. *)
Lemma args_none (R : Value -> val -> Prop) ys : Forall2 R ys [] -> ys = [].
Proof. intros H. inversion H. reflexivity. Qed.

(** One argument of the code: one value of the execution names it. *)
Lemma args_one (R : Value -> val -> Prop) ys v : Forall2 R ys [v] -> exists y, ys = [y] /\ R y v.
Proof. intros H. inversion H as [| y ? ys' ? Hy Hr]; subst. inversion Hr; subst. eauto. Qed.

(** Two arguments of the code: two values of the execution name them, each its own. *)
Lemma args_two (R : Value -> val -> Prop) ys v1 v2 :
  Forall2 R ys [v1; v2] -> exists y1 y2, ys = [y1; y2] /\ R y1 v1 /\ R y2 v2.
Proof.
  intros H. inversion H as [| y ? ys' ? Hy Hr]; subst. apply args_one in Hr as (y2 & -> & Hy2). eauto.
Qed.

(** ** Going through a program *)

(** A hypothesis taken apart: its definitions unfolded, each of its cases, each thing it says. *)
Ltac miss_open H :=
  try (progress autounfold with frflow_defs in H);
  lazymatch type of H with
  | _ /\ _ => let A := fresh in let B := fresh in destruct H as [A B]; miss_open A; miss_open B
  | _ \/ _ => destruct H as [H | H]; miss_open H
  | exists _, _ => let x := fresh in destruct H as [x H]; miss_open H
  | _ => idtac
  end.

(** What a type says of a value, in the hypothesis `H` that says the value is of it: nothing kept where it
    says nothing; that a call can be made on it, of a reference; the value itself, of a truth value or unit;
    each of none and an exception, of what is thrown; each of none, some value and no object, of an option. *)
Ltac typed H :=
  lazy beta iota zeta delta -[identity receiver held names Jdk.as_exn] in H;
  lazymatch type of H with
  | True => clear H
  | identity ?v /\ _ => let P := fresh "Hplain" in destruct H as [H P]; pose proof (identity_receiver v H)
  | held ?v = _ /\ receiver ?v = _ => let R := fresh "Hcalled_on" in destruct H as [H R]
  | held ?v = _ /\ (receiver ?v = _ \/ _) =>
      (* a value of a class: one a call is made on, or an object named alone *)
      let R := fresh "Hcalled_on" in let alone := fresh "alone" in
      destruct H as [H [R | [alone R]]]; [| first [subst v | idtac]]
  | ?v = _ \/ (exists _, Jdk.as_exn ?v = _) => destruct H as [H | [? H]]; [first [subst v | idtac] |]
  | (exists _ _ _, ?v = VCode _ /\ _) \/ (exists _ _, ?v = _ /\ _) =>
      (* a function: an object of the code that is one is taken apart only where the code has no such class *)
      let Hh := fresh "Hheld" in
      first [destruct H as [(? & ? & ? & H & Hh) | (? & ? & _ & [])]; first [subst v | idtac] | idtac]
  | ?v = _ \/ (exists _, ?v = _ /\ _) \/ ?v = _ =>
      let Hx := fresh "Hheld" in destruct H as [H | [[? [H Hx]] | H]]; first [subst v | idtac]
  | exists _, ?v = _ => let b := fresh "b" in destruct H as [b H]; first [subst v | idtac]
  | ?v = VUnit => first [subst v | idtac]
  | _ => idtac
  end.

(** `typed` of every hypothesis that says a value read or returned is of a type; the method a function is
    called by is computed, and what an operation's event says is taken apart. *)
Ltac typed_all :=
  repeat match goal with
  | H : field_typed _ _ _ _ _ |- _ => typed H
  | H : returns _ _ (inr _) |- _ => typed H
  | H : returns _ _ (inl (Thrown _ _)) |- _ => cbv beta iota delta [returns] in H
  | H : returns _ _ (inl _) |- _ => clear H
  | H : called_as _ _ ?m |- _ => cbv beta iota delta [called_as] in H; subst m
  | H : op_event _ _ _ _ _ _ _ _ |- _ =>
      cbn [op_event] in H; miss_open H; repeat match goal with E : ?x = inr _ |- _ => is_var x; subst x end
  end.

(** What follows a step, set aside under a name: dropped once nothing speaks of it. *)
Ltac aside_clear := repeat match goal with K := _ |- _ => clear K end.

(** What the program asks first that the walk can settle itself (as `walk_answer`), in the goal. *)
Ltac meets_answer :=
  match goal with
  | |- context [implemented ?T' ?v ?s] =>
      let d := eval lazy in (implemented T' v s) in
      lazymatch d with
      | Some _ => change (implemented T' v s) with d
      | None => change (implemented T' v s) with d
      | _ =>
          let E := fresh in
          assert (E : unimplemented T' s = true) by (vm_compute; reflexivity);
          rewrite (implemented_none T' s v E); clear E
      end
  | |- context [held ?v] =>
      first
        [ rewrite (held_identity v ltac:(assumption))
        | match goal with E : held v = _ |- _ => rewrite E end
        | let d := eval lazy in (held v) in
          lazymatch d with
          | Done _ => change (held v) with d
          | Perform _ _ => change (held v) with d
          | Call _ _ _ => change (held v) with d
          end ]
  | |- context [Jdk.as_exn ?v] =>
      first
        [ match goal with E : Jdk.as_exn v = _ |- _ => rewrite E end
        | let d := eval lazy in (Jdk.as_exn v) in
          lazymatch d with
          | Some _ => change (Jdk.as_exn v) with d
          | None => change (Jdk.as_exn v) with d
          end ]
  | |- context [equal ?T' ?a ?b] =>
      unify b vnull; change (equal T' a b) with (equal T' a vnull);
      rewrite (@equal_null T' a)
  | |- context [equal ?T' ?a ?b] =>
      rewrite (equal_identity T' a b ltac:(assumption) ltac:(assumption) ltac:(assumption))
  | |- context [equal ?T' ?a ?b] =>
      (* two values whose comparison is decided by what is known of them: data of two classes, none and data.
         Only the head is computed: of two values not known, nothing is unfolded *)
      let d := eval hnf in (equal T' a b) in
      lazymatch d with Done _ => change (equal T' a b) with d end
  | |- context [any ?p ?xs] =>
      erewrite (any_decided p _ xs)
        by (intro; cbn [c_eq]; apply equal_to_identity; assumption)
  | |- context [val_eqb ?a ?b] =>
      first
        [ unify a b; change (val_eqb a b) with (val_eqb a a); rewrite (val_eqb_refl a)
        | let d := eval lazy in (val_eqb a b) in
          lazymatch d with
          | true => change (val_eqb a b) with true
          | false => change (val_eqb a b) with false
          end ]
  end.

(** A result or a truth value the program `p` goes by, not known: each way it can be. *)
Ltac meets_each p :=
  match p with
  | context [match ?x with _ => _ end] =>
      is_var x;
      let t := type of x in
      lazymatch t with
      | bool => idtac
      | res => idtac
      | Machine.res _ _ => idtac
      | sum _ _ => idtac
      end;
      destruct x
  | context [val_eqb ?a ?b] => let E := fresh "E" in destruct (val_eqb a b) eqn:E
  | context [some_of ?f ?xs] => let E := fresh "E" in destruct (some_of f xs) eqn:E
  end.

(** The program `p` of the goal as far as what it does first (`Walk.anf_step_by`): what an operation or the
    library is made of is unfolded, but what a walk is asked about (`meets_answer`); the code is computed a
    statement at a time. *)
Ltac meets_whole p :=
  try anf_step_by ltac:(fun q =>
    eval lazy head beta iota zeta delta -[implemented held equal val_eqb Jdk.as_exn any some_of
      and_then and_then_value unfold_loop Anf.catching Anf.finally Anf.turn Anf.run Anf.enter] in q) p.

(** The program of the goal with its next step computed: its first operation, call or result, what follows
    it set aside under a name. A result or a truth value not known is taken each way it can be. *)
Ltac meets_head :=
  typed_all;
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running ?p) _ => meets_whole p
  end;
  lazymatch goal with
  | |- meets ?T ?C ?N ?h ?a ?i ?G ?tr ?w0 (Running ?p') ?w =>
      lazymatch p' with
      | Perform ?o ?k =>
          let o' := eval lazy beta iota zeta delta -[receiver val_eqb some_of] in o in
          let K := fresh "K" in
          pose (K := k); change (meets T C N h a i G tr w0 (Running (Perform o' K)) w); aside_clear;
          repeat match goal with E : receiver ?v = _ |- _ => rewrite E end; cbn [app]
      | Call (Init ?cls) ?arg ?k => apply meets_made; meets_head
      | Call (Thunk ?b ?sc) (VList []) ?k => apply meets_stood; meets_head
      | Call ?c ?arg ?k =>
          let c' := eval lazy beta iota zeta delta -[val_eqb some_of] in c in
          let arg' := eval lazy beta iota zeta delta -[val_eqb some_of] in arg in
          let K := fresh "K" in
          pose (K := k); change (meets T C N h a i G tr w0 (Running (Call c' arg' K)) w); aside_clear
      | Done ?x =>
          let x' := eval lazy beta iota zeta delta -[val_eqb some_of] in x in
          change (meets T C N h a i G tr w0 (Running (Done x')) w); aside_clear
      | Loop ?body ?s ?rest =>
          (* a loop of the code is left for what holds at each turn to be said (`meets_while`) *)
          first
            [ is_var rest; first [is_var body | lazymatch body with Anf.turn _ _ => idtac end];
              change (meets T C N h a i G tr w0 (Running (Loop body s rest)) w)
            | lazymatch body with
              | Anf.turn _ _ =>
                  let K := fresh "K" in
                  pose (K := rest); change (meets T C N h a i G tr w0 (Running (Loop body s K)) w)
              end
            | let B := fresh "B" in
              let K := fresh "K" in
              pose (B := body); pose (K := rest); change (meets T C N h a i G tr w0 (Running (Loop B s K)) w) ];
          aside_clear
      | _ =>
          change (meets T C N h a i G tr w0 (Running p') w); aside_clear;
          first [meets_answer; meets_head | meets_each p'; meets_head | idtac]
      end
  end.

(** The rule of what the program does next. *)
Ltac step_rule :=
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Perform (ObjGet _ _) _)) _ => eapply meets_read; [eassumption |]
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Perform (ExtCall 0 _ _) _)) _ => apply meets_called
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Perform _ _)) _ =>
      apply meets_op; [intros [] | intros [] |]
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Call (Method ?s) _ _)) _ =>
      (* the label is computed alone: nothing of the goal, where the rest of the program is, is reduced *)
      let said := eval lazy in (label_of s) in eapply meets_method with (m := said); [reflexivity |]
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Call _ _ _)) _ => apply meets_function; [exact I |]
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Done _)) _ => apply meets_done
  end.

(** The program's next step computed, and its rule applied: the claim is left to prove at the step's event. *)
Ltac step := meets_head; step_rule.

(** The rule of a call of a method of the code, with what the call gives of the class its signature names. *)
Ltac step_typed :=
  meets_head;
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Call (Method ?s) _ _)) _ =>
      let said := eval lazy in (label_of s) in eapply meets_method_typed with (m := said); [reflexivity |]
  end.

(** ** An event the claim says nothing of *)

(** A response that is not the result. *)
Ltac miss_given :=
  match goal with
  | G : gives _ (Response_Returned _) (inl _) |- _ => destruct G
  | G : gives _ (Response_Threw _) (inr _) |- _ => destruct G
  end.

(** Two things said of the event of one moment that cannot both be. *)
Ltac miss_now :=
  first
    [ congruence
    | match goal with
      | M : ?h ?w = _, E : ?h ?w = _ |- _ =>
          rewrite E in M; first [discriminate M | injection M; intros; subst; miss_given]
      | M : ?h ?w = _, E : makes _ _ (?h ?w) _ |- _ =>
          destruct E as [E | (? & ? & E)]; rewrite E in M;
          first [discriminate M | injection M; intros; subst; first [congruence | miss_given]]
      | M : ?h ?w = _, E : op_event _ _ _ _ _ _ _ (?h ?w) |- _ =>
          cbn [op_event] in E; miss_open E; congruence
      end ].

(** What the claim takes is of an event of the call's own before the moment the walk is at: that event is one of
    those gone through, and is none of them. *)
Ltac miss_past :=
  match goal with
  | P : past _ _ _ ?k ?tr, M : ?h ?m = _ |- _ =>
      let Hin := fresh "Hin" in
      assert (Hin : In m tr) by (apply P; [lia | rewrite M; cbn; auto]);
      cbn [In] in Hin; repeat (destruct Hin as [<- | Hin]); [.. | destruct Hin]; miss_now
  end.

(** What is supposed cannot be: by the event of the moment (`miss_now`), or by the events gone through
    (`miss_past`). *)
Ltac miss_end := first [miss_now | miss_past].

(** The claim holds at an event because what it is of is another event: what the claim takes of the event is
    taken apart, and cannot be with what the rule says the event is. *)
Ltac miss_goal :=
  lazymatch goal with
  | |- _ /\ _ => split; miss_goal
  | |- ~ _ => let M := fresh "M" in intro M; miss_open M; miss_goal
  | |- forall _, _ => let M := fresh "M" in intro M; miss_open M; miss_goal
  | |- _ => solve [miss_end]
  end.

(** The claim holds at an event it says nothing of (`miss_goal`), what is set aside dropped first. *)
Ltac miss := aside_clear; cbv beta; miss_goal.

(** The rule of what the program does next, at an event the claim says nothing of; then on. A loop is left
    as it is, for `meets_loop`. *)
Ltac pass_here :=
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Done _)) _ => apply meets_done; intros ? ? ? ? ?; miss
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Loop _ _ _)) _ => idtac
  | |- _ => step_rule; intros; typed_all; (split; [miss | intros; typed_all])
  end.

(** The program's next step computed, and its rule applied at an event the claim says nothing of. *)
Ltac pass := meets_head; pass_here.

(** ** Events the claim says nothing of, up to one named *)

(** What the program does next is a call of the label named: of a method of the code, or of what is outside it. *)
Ltac next_calls m :=
  let named := eval lazy in m in
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Call (Method ?s) _ _)) _ =>
      let said := eval lazy in (label_of s) in constr_eq said named
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Perform (ExtCall _ ?l _) _)) _ =>
      let said := eval lazy in l in constr_eq said named
  end.

(** `pass` at each event before the next call of the label named. A proof says which call it goes to and counts no
    step, so a change to what the method does before that call leaves the proof as it is. Where the program
    branches before it, each branch goes to its own call of the label, or returns at an event the claim says
    nothing of. *)
Ltac pass_to_call m :=
  meets_head;
  tryif next_calls m then idtac
  else lazymatch goal with
       | |- meets _ _ _ _ _ _ _ _ _ (Running (Loop _ _ _)) _ => fail "a loop comes before a call of" m
       | |- _ => pass_here; pass_to_call m
       end.

(** `pass_to m`: `pass` at each event before the next call of the label `m` (`pass_to_call`). *)
Tactic Notation "pass_to" constr(m) := pass_to_call m.

(** `pass` at each event before the program's next loop. *)
Ltac pass_to_loop :=
  meets_head;
  lazymatch goal with
  | |- meets _ _ _ _ _ _ _ _ _ (Running (Loop _ _ _)) _ => idtac
  | |- _ => pass_here; pass_to_loop
  end.
