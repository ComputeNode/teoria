(** A call entered: the program a call of the code is, as an equation between programs.

    A call runs the statement the code has for it (`Conforms.run known`). Where the code's functions are `u`
    (`coded`), the program of a call of a method, of a function value, of an initialiser or of an argument
    passed by name is the function it names, from its first step (`Anf.enter`), followed by how a call ends
    (`left`). The equations are of programs alone, so every logic enters a call by them: the rules of a thread
    alone (`Rules/AloneRules.v`), and those of the separation logics (`Sep/Calls.v`, `Sep/TotalStatements.v`). *)

From Stdlib Require Import String.
From Stdlib Require Import List.
Require Import FrFlow.Jvm.Prog.
Require Import FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree.
Require Import FrFlow.Scala.Program.
Require Import FrFlow.Scala.Table.
Require Import FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning.
Require Import FrFlow.Code.Conforms.
Require FrFlow.Code.Anf.
Require FrFlow.Code.Prims.
Import ListNotations.

(** How a function's steps end: with what the call gives (`Meaning.leave`). *)
Definition left (k : string) (o : outcome val) : Machine.program code obj res := leave k (Done o).

Section Entry.

  Variable T : table.
  Variable known : classes.

  (** The code's functions: what each call runs. *)
  Variable u : Anf.functions.
  Hypothesis coded : bodies known = Anf.bodies T u.

  (** A call of a method is the member of the object it is called on. *)
  Lemma enter_member (s : sym) (on : val) (args : list val) :
    Conforms.run known (Method s) (VList (on :: args)) = Anf.member T u s on args.
  Proof. unfold Conforms.run. rewrite coded. reflexivity. Qed.

  (** A method called on an object or on a module: its function, from its first step. *)
  Lemma enter_method (s : sym) (on : val) (args : list val) cls d b :
    class_of_object on = Some cls -> Meaning.captured on = ok [] ->
    match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    Conforms.run known (Method s) (VList (on :: args))
    = and_then (Anf.enter T (Some on) [] args b) (left (key (def_sym d))).
  Proof.
    intros Hcls Hcap Hon Himpl Hfn. rewrite enter_member.
    unfold Anf.member. destruct on; try contradiction; rewrite Hcls, Himpl, Hfn; unfold Anf.on_object, Prims.captured;
      rewrite Hcap; reflexivity.
  Qed.

  (** A method called by the name of one it overrides (a trait's member, called on an object of a class that
      has it): the call is the one by its own name. *)
  Lemma enter_overridden (s s' : sym) (on : val) (args : list val) cls d b :
    class_of_object on = Some cls -> match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> impl T cls s' = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    Conforms.run known (Method s) (VList (on :: args)) = Conforms.run known (Method s') (VList (on :: args)).
  Proof.
    intros Hcls Hon Hs Hs' Hfn. rewrite !enter_member. unfold Anf.member.
    destruct on; try contradiction; rewrite Hcls, Hs, Hs', Hfn; reflexivity.
  Qed.

  (** A value of an object's class called as a member: the read of the field. *)
  Lemma enter_value (s : sym) cls r name :
    Anf.member T u s (VObj (Ref cls r)) [] = leave "" (Meaning.get_field (VObj (Ref cls r)) name) ->
    Conforms.run known (Method s) (VList [VObj (Ref cls r)])
    = leave "" (Meaning.get_field (VObj (Ref cls r)) name).
  Proof. intros Hm. rewrite enter_member. exact Hm. Qed.

  (** A function value called: its function, from its first step. *)
  Lemma enter_function (d : tree) (sc : scope) g (args : list val) s b :
    body_of d = Some (Ident s) -> Anf.fn_lambda u s = Some b ->
    Conforms.run known (Fn d sc g) (VList args) = and_then (Anf.enter T None sc args b) (left (key (def_sym d))).
  Proof.
    intros Hbody Hfn. unfold Conforms.run. rewrite coded. cbn [Anf.bodies Anf.closure]. rewrite Hbody, Hfn.
    reflexivity.
  Qed.

  (** A class's initialiser called on an object: its function on the object (`Anf.on_object`). *)
  Lemma enter_init_on (cls : string) (this : val) (args : list val) b :
    Anf.fn_init u cls = Some b ->
    Conforms.run known (Init cls) (VList (this :: args)) = leave "" (Anf.on_object T this args b).
  Proof. intros Hfn. unfold Conforms.run. rewrite coded. cbn [Anf.bodies]. rewrite Hfn. reflexivity. Qed.

  (** A class's initialiser, run on an object just made: its function, from its first step. *)
  Lemma enter_init (cls : string) (this : val) (args : list val) b :
    Anf.fn_init u cls = Some b -> Meaning.captured this = ok [] ->
    Conforms.run known (Init cls) (VList (this :: args)) = and_then (Anf.enter T (Some this) [] args b) (left "").
  Proof.
    intros Hfn Hcap. rewrite (enter_init_on _ _ _ _ Hfn). unfold Anf.on_object, Prims.captured. rewrite Hcap.
    reflexivity.
  Qed.

  (** An argument passed by name, run: its function, from its first step. *)
  Lemma enter_thunk (s : sym) (sc : scope) (arg : val) b :
    Anf.fn_thunk u s = Some b ->
    Conforms.run known (Thunk (Ident s) sc) arg = and_then (Anf.enter T None sc [] b) (left "").
  Proof.
    intros Hfn. unfold Conforms.run. rewrite coded. cbn [Anf.bodies Anf.closure]. rewrite Hfn. reflexivity.
  Qed.

End Entry.
