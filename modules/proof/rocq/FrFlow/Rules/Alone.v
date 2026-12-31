(** Tactics that go through a function run by one thread, applying the rules of `AloneRules.v`.

    A proof goes through a function as it runs: `alone_steps` to the operation it runs next, `alone_op` to what
    that operation is for the machine, then the rule of each operation of the machine in it (`alone_field`,
    `alone_assign`, `alone_make`, `alone_into`, …), and again. `alone_end` closes a function that has its result.
    `evaluates` says of a call that it only computes. *)

From Stdlib Require Import String List ZArith Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Code.Conforms FrFlow.Code.Outside.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.ReadingEnums FrFlow.Code.ReadingTactics.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Require Import FrFlow.Code.Computes.
Require Import FrFlow.Rules.Walk FrFlow.Rules.Total FrFlow.Rules.Among FrFlow.Rules.Functions.
Require Export FrFlow.Rules.AloneRules.
Import ListNotations.

(** ** Going through a function

    A proof goes through a function as it runs: `alone_steps` to the operation it runs next, `alone_op` to what
    that operation is for the machine, the rule of each operation of the machine in it, and again. *)

(** A method called: its function, from its first step. The method the object's class has for the call and
    its function are computed. *)
Ltac alone_enter_of T known t u :=
  eapply (alone_method T known t u eq_refl);
    [reflexivity | reflexivity | exact I | vm_compute; reflexivity | reflexivity |].

(** A member that is a value of the object's class: what the object holds as it. *)
Ltac alone_field_of T known t u :=
  lazymatch goal with
  | |- total _ _ (Conforms.run _ (Method (Member _ ?n _)) _) _ _ =>
      eapply (alone_value T known t u eq_refl) with (name := n);
        [vm_compute; reflexivity | eassumption | eassumption |]
  end.

(** The program of the code computed as far as the operation it runs first (`Walk.anf_step`): the goal is left
    at that operation with what follows it, at a turn of a loop, or at what the function gives. *)
Ltac alone_steps :=
  lazymatch goal with
  | |- total _ _ (Loop (Anf.turn _ _) _ _) _ _ => apply total_loop
  | |- total _ _ ?p _ _ =>
      anf_step p;
      repeat lazymatch goal with |- total _ _ (and_then (and_then _ _) _) _ _ => apply alone_assoc end
  end.

(** The program an operation of a function is, computed to what it does first. Arithmetic, and what a proof
    is asked of a value, stay as they are. A program that still names code (a branch not taken yet) is no
    operation. *)
Ltac alone_op :=
  lazymatch goal with
  | |- @total ?i ?t ?l ?o ?A (and_then ?p ?f) ?σ ?Q =>
      lazymatch p with context [Anf.run] => fail | _ => idtac end;
      let p' := eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
        Z.modulo Z.pow wrap Meaning.implemented Meaning.held val_eqb Meaning.volatile Nat.eqb
        List.app List.rev] in p in
      change (@total i t l o A (and_then p' f) σ Q); cbn [and_then List.app List.rev]
  end.

(** The program of a function's last operation, which nothing follows, computed as `alone_op` computes. *)
Ltac alone_last :=
  lazymatch goal with
  | |- @total ?i ?t ?l ?o ?A ?p ?σ ?Q =>
      lazymatch p with context [Anf.run] => fail | _ => idtac end;
      let p' := eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
        Z.modulo Z.pow wrap Meaning.implemented Meaning.held val_eqb Meaning.volatile Nat.eqb
        List.app List.rev and_then] in p in
      change (@total i t l o A p' σ Q); cbn [and_then List.app List.rev]
  end.

(** A `var` read (`Meaning.held` of the object that holds it): the read of its one field. *)
Ltac alone_var :=
  lazymatch goal with
  | |- context [Meaning.held (VObj (Ref ?c ?r))] =>
      change (Meaning.held (VObj (Ref c r))) with (perform (ObjGet r var_field)); cbn [perform and_then]
  end.

(** A call of the library on a value that is not known (a list a statement speaks of), given what it computes:
    the first goal is that the library's function gives `v` (by computing it, or by a fact about lists). *)
Ltac alone_library v := eapply alone_computes with (value := v).

(** A call, by what is proven of what it runs: the goal is left at what follows it. *)
Ltac alone_called lemma := apply alone_call, total_then; eapply total_wand; [eapply lemma |].

(** A call by the name of a method the object's class overrides, by what is proven of the class's own method. *)
Ltac alone_called_as_of T known t u lemma :=
  apply alone_call, total_then; eapply total_wand;
    [eapply (alone_overridden T known t u eq_refl);
       [eapply lemma | reflexivity | exact I | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity] |].

(** A step among others (`Total.interference`). The others move first: the state they leave, with what is
    relied on of them (`Computes.relies`): the thread can go on from it, every object persists, the arguments
    are read as they were, the object is read, and what it is read as is as relied on. The goal is left at
    the call, with no others, from that state. *)
Ltac among_step :=
  lazymatch goal with
  | |- @total ?i ?t ?l ?o ?A (Call ?c ?arg ?k) ?σ ?Q =>
      eapply alone_apart; [reflexivity |];
      let σ1 := fresh "σ" in let F := fresh "F" in let H := fresh "Hrely" in
      intros σ1 F H; lazy beta iota delta [rely Among.stepping relies] in H;
      let Hc := fresh "Hcallable" in let Hk := fresh "Hkept" in let Ha := fresh "Hargs" in
      let s1 := fresh "st" in let Hs := fresh "Hs" in let Hm := fresh "Hmoved" in
      destruct H as (Hc & Hk & Ha & s1 & Hs & Hm); split; [exact (proj1 (proj1 Hc)) |]
  end.

(** After the others moved: a field assigned once holds what it held (`Computes.persists`), so what an
    object's field is known to hold in the state they left is what it held. *)
Ltac among_kept Hkept :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs), Hr1 : s_obj ?σ1 ?r = Some (_, ?fs1),
      Hp : plain ?fs ?n = Some ?v, Hp1 : plain ?fs1 ?n = Some ?v1 |- _ =>
        lazymatch type of Hkept with persists _ (s_obj σ) (s_obj σ1) => idtac end;
        is_var v1;
        let E := fresh "E" in
        assert (v1 = v) as E
          by (eapply persists_plain; [exact Hkept | exact Hr | exact Hr1 | | exact Hp | exact Hp1];
              vm_compute; reflexivity);
        subst v1
    end.

(** An object whose reading is known, in the state the others left: its place there, and what each of its
    fields assigned once holds, which is what it held. *)
Ltac among_carried Hkept :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs) |- _ =>
        lazymatch type of Hkept with
        | persists _ (s_obj σ) (s_obj ?σ1) =>
            lazymatch goal with
            | _ : s_obj σ1 r = Some _ |- _ => fail
            | _ => idtac
            end;
            let fs1 := fresh "fs" in let Hr1 := fresh "Hr" in let Hsame := fresh "Hsame" in
            destruct (Hkept r cls fs Hr) as (fs1 & Hr1 & Hsame);
            repeat match goal with
              | Hp : plain fs ?n = Some ?v |- _ =>
                  lazymatch goal with _ : plain fs1 n = Some _ |- _ => fail | _ => idtac end;
                  let Hp1 := fresh "Hp" in
                  assert (plain fs1 n = Some v) as Hp1 by (apply Hsame; [vm_compute; reflexivity | exact Hp])
              end;
            clear Hsame
        end
    end.

(** A step among others, from a state in which the object is read (`Hbefore`): the others have moved
    (`among_step`); what the object is read as is as relied on (`Hrelied`); it is read in the state they left
    (`Hleft`), and its reading there is taken apart; each field assigned once holds what it held, in it and in
    every object whose place is known. *)
Ltac among_moved Hbefore :=
  among_step;
  match goal with
  | Hm : forall st0, read _ (s_obj ?σ) _ = Some st0 -> _, Hk : persists _ (s_obj ?σ) (s_obj ?σ1),
    Hs : read _ (s_obj ?σ1) _ = Some _, Ha : read_params _ (s_obj ?σ1) _ = Some _ |- _ =>
      let HR := fresh "Hrelied" in let Hafter := fresh "Hleft" in
      pose proof (Hm _ Hbefore) as HR; clear Hm; pose proof Hs as Hafter;
      read_open Hs; among_kept Hk; among_carried Hk; read_args Ha; clear Hk
  end.

(** After a call that leaves the objects of every class but its own as they were (`Hframe`): each object whose
    place is known is there as it was. *)
Ltac alone_untouched Hframe :=
  repeat match goal with
    | Hr : s_obj ?σ ?r = Some (?cls, ?fs) |- _ =>
        lazymatch type of Hframe with
        | forall cs, _ -> agree cs (s_obj σ) (s_obj ?σ1) =>
            lazymatch goal with _ : s_obj σ1 r = Some _ |- _ => fail | _ => idtac end;
            let H := fresh "Hr" in
            assert (s_obj σ1 r = Some (cls, fs)) as H by (apply (Hframe [cls] eq_refl _ _ _ Hr); left; reflexivity)
        end
    end.

(** The call of a step, by the name of a method the object's class overrides, by what is proven of the class's
    own method: the goal is left at what is guaranteed of the step, and what follows it. *)
Ltac among_called_as_of T known t u lemma :=
  eapply total_wand;
    [eapply (alone_overridden T known t u eq_refl);
       [eapply lemma | reflexivity | exact I | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity] |].

(** What is guaranteed of a step (`Computes.guarantees`): the object read before the others moved, as they
    left it and as the step leaves it. *)
Ltac among_guarantee := lazy beta iota delta [guarantee Among.stepping guarantees].

(** An object of a class of the code compared with one of another class, where the first's class has its own
    `equals`: that method, from its first step. Its end gives the truth value the comparison is. *)
Ltac alone_compare_of T known t u :=
  apply alone_eq; eapply (alone_equals_other T known t); [reflexivity | vm_compute; reflexivity |];
  alone_enter_of T known t u.

(** A call of a method of the code, run in place: from its first step. Its end is taken as `alone_end`. *)
Ltac alone_into_of T known t u := apply alone_call, total_then; alone_enter_of T known t u.

(** A member called on an object from outside the code: the goal is left at the call of the definition from
    outside, which a statement about that definition passes (`Assumed.alone_member`). *)
Ltac alone_outside_of T known t u :=
  eapply (alone_outside_member T known t u eq_refl); [vm_compute; reflexivity | vm_compute; exact I |].

(** A branch on a truth value that is not known: both ways. *)
Ltac alone_branch :=
  lazymatch goal with
  | |- total _ _ ?p _ _ =>
      lazymatch p with and_then (if ?b then _ else _) _ => let E := fresh "E" in destruct b eqn:E end
  end.

(** A function's end: what its last step gives is what the call gives. *)
Ltac alone_end := unfold left, leave; cbn [and_then]; apply total_done.

(** The end of the `equals` a comparison ran (`alone_compare`): the code goes on with the truth value it gave. *)
Ltac alone_compared := alone_end; eexists; split; [reflexivity |].

(** A value that is compared as data alone: it is known, and no object of the code. *)
Ltac alone_data v :=
  tryif is_var v then fail else
  lazymatch v with
  | VObj (Ref _ _) => fail
  | _ => idtac
  end.

(** What a list's function gives of a list that is not known is named, so that computing a step does not
    unfold it. *)
Ltac alone_name tm :=
  let z := fresh "vs" in remember tm as z; lazymatch goal with |- context [z] => idtac end.

(** Each function of a list on a list that is not known, named (`alone_name`). *)
Ltac alone_hide :=
  repeat lazymatch goal with
    | |- total _ _ ?p _ _ =>
        match p with
        | context [@List.app ?X ?a ?b] => first [is_var a | is_var b]; alone_name (@List.app X a b)
        | context [@List.map ?X ?Y ?g ?a] => is_var a; alone_name (@List.map X Y g a)
        | context [@List.filter ?X ?f ?a] => is_var a; alone_name (@List.filter X f a)
        | context [@List.find ?X ?f ?a] => is_var a; alone_name (@List.find X f a)
        | context [@List.existsb ?X ?f ?a] => is_var a; alone_name (@List.existsb X f a)
        | context [@List.fold_left ?X ?Y ?f ?a ?z] => is_var a; alone_name (@List.fold_left X Y f a z)
        end
    end.

(** What is known of an object's fields, after one of them is written: the fields apart from it. *)
Ltac alone_carried Ho :=
  repeat match goal with
    | Hp : plain ?fs ?m = Some ?v |- _ =>
        lazymatch type of Ho with
        | forall m', apart m' _ = true -> plain ?fs' m' = plain fs m' =>
            lazymatch goal with
            | _ : plain fs' m = Some _ |- _ => fail
            | _ => let Hn := fresh "Hp" in assert (plain fs' m = Some v) as Hn by (rewrite (Ho m eq_refl); exact Hp)
            end
        end
    end.

(** A field assigned, of an object that is known: the state after, the object in it, and its fields. *)
Ltac alone_assign_of T known t :=
  eapply (alone_write T known t); [vm_compute; reflexivity | eassumption | first [eassumption | reflexivity] |];
  let σ' := fresh "σ" in let fs := fresh "fs" in let Hput := fresh "Hput" in let Hp := fresh "Hp" in
  let Ho := fresh "Ho" in let Hr := fresh "Hr" in
  intros σ' fs Hput Hp Ho; pose proof (proj1 Hput) as Hr; alone_carried Ho; clear Ho.

(** What each field of an object just made holds. *)
Ltac alone_fields Hr :=
  lazymatch type of Hr with
  | _ = Some (_, ?fields) =>
      let rec go l :=
        lazymatch l with
        | (?n, ?v) :: ?rest =>
            let H := fresh "Hp" in try (assert (plain fields n = Some v) as H by reflexivity); go rest
        | _ => idtac
        end in
      go fields
  end.

(** An object of a class of the code made (`new`): the place it is at, the state once it is there, and its
    initialiser from its first step. *)
Ltac alone_make_of T known t u :=
  alone_op; apply alone_fresh;
  let r := fresh "r" in let σ' := fresh "σ" in let Hnone := fresh "Hnone" in let Hput := fresh "Hput" in
  let Hr := fresh "Hr" in
  intros r σ' Hnone Hput; pose proof (proj1 Hput) as Hr; alone_fields Hr; cbn [and_then];
  apply alone_call, total_then; eapply (alone_init T known t u eq_refl); [reflexivity | reflexivity |].

(** The initialiser's end (`alone_make`): the code that made the object goes on, with the object. *)
Ltac alone_made := alone_end; lazy beta iota fix; cbn [and_then].

(** The initialiser of the class above, called from an initialiser: from its first step. Its end is taken as
    `alone_made`. *)
Ltac alone_parent_of T known t u :=
  apply alone_call, total_then; eapply (alone_init T known t u eq_refl); [reflexivity | reflexivity |].

(** A method called on an object of a known class by a name the code read does not settle (a trait's member):
    the call is of the method the object's class has for it, reads the value the class holds under the name, or
    is of the library's where the class has neither. *)
Ltac alone_resolve :=
  lazymatch goal with
  | |- total _ _ (and_then (Prims.call_override ?T' ?s (VObj (Ref ?c ?r)) ?targs ?args) _) _ _ =>
      let d := eval vm_compute in (Meaning.implemented T' (VObj (Ref c r)) s) in
      lazymatch d with
      | Some _ =>
          change (Prims.call_override T' s (VObj (Ref c r)) targs args)
            with (Prims.call_method T' s (VObj (Ref c r)) args)
      | None =>
          let h := eval vm_compute in (Prims.val_member T' (VObj (Ref c r)) s args) in
          lazymatch h with
          | true =>
              eapply alone_val;
                [reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | reflexivity | reflexivity
                | eassumption | eassumption |]
          | false =>
              change (Prims.call_override T' s (VObj (Ref c r)) targs args)
                with (Prims.call_extern T' s (VObj (Ref c r)) targs args)
          end
      end
  end.

(** As far as the code goes by its own steps, by reads of fields that are known, by naming a module known to be
    initialised, by comparing an object with itself or two places that hold objects of different classes, and by
    finding what an object's class has for a method called by the name of one it overrides: the goal is left
    where a proof has something to say (a value to take apart, a call, a write, a list not known searched for a
    value). *)
Ltac alone_run :=
  repeat first
    [ match goal with E : Nat.eqb ?a ?b = _ |- context [Nat.eqb ?a ?b] => rewrite E end
    | progress alone_hide
    | alone_steps
    | lazymatch goal with
      | |- total _ _ (and_then (Prims.eq_ _ ?a ?b) _) _ _ => alone_data a; alone_data b; progress alone_op
      | |- total _ _ (and_then (Prims.ne_ _ ?a ?b) _) _ _ => alone_data a; alone_data b; progress alone_op
      | |- total _ _ (and_then (Prims.call_extern _ (Member _ "contains" _) (VList ?l) _ _) _) _ _ =>
          tryif is_var l then fail else (progress alone_op)
      | |- total _ _ (and_then (Prims.call_extern _ _ ?on _ ?args) _) _ _ =>
          tryif is_var on then fail
          else lazymatch args with context [VCode _] => fail | _ => progress alone_op end
      | |- total _ _ (and_then (Prims.call_override _ _ (VObj (Ref _ _)) _ _) _) _ _ => alone_resolve
      | |- total _ _ (and_then (Prims.set_field _ _ _ _) _) _ _ => fail
      | |- total _ _ (and_then (Prims.new_ _ _ _ _) _) _ _ => fail
      | _ => progress alone_op
      end
    | lazymatch goal with
      | |- total _ _ (Perform (ObjGet _ _) _) _ _ => eapply alone_read; [eassumption | eassumption |]; cbn [and_then]
      | |- total _ _ (Perform (Enter _ _ _) _) _ _ =>
          eapply alone_entered; [eassumption | eassumption |]; cbn [and_then]
      | |- total _ _ (and_then (Prims.eq_ _ (VObj (Ref ?c ?r)) (VObj (Ref ?c ?r))) _) _ _ =>
          apply alone_eq, yields_equal_same
      | |- total _ _ (and_then (if Nat.eqb ?a ?b then ?x else ?y) _) _ _ =>
          let v := eval vm_compute in (Nat.eqb a b) in
          lazymatch v with
          | true => change (if Nat.eqb a b then x else y) with x
          | false => change (if Nat.eqb a b then x else y) with y
          end; cbn [and_then]
      end
    | match goal with
      | Ha : ?h ?a = Some (?c, _), Hb : ?h ?b = Some (?c', _) |- context [Nat.eqb ?a ?b] =>
          let E := fresh "E" in
          assert (Nat.eqb a b = false) as E
            by (apply Nat.eqb_neq; intros Eab; rewrite Eab in Ha; rewrite Ha in Hb; discriminate Hb);
          rewrite E
      end ].

(** ** The code, read from the goal

    The tactics above that end in `_of` are given the code: its table, what is known of its classes, the thread
    and its functions. A goal about generated code names all four: what runs each call is `Conforms.run known`,
    and `known` gives its bodies as `Anf.bodies T u`. The tactics below read them there, so a proof names none. *)

(** The code a goal names, read from what runs its calls: `k` is given the table, what is known of the classes
    and the functions. *)
Ltac alone_code run k :=
  lazymatch run with
  | Conforms.run ?known =>
      let b := eval cbv beta iota delta [known bodies] in (bodies known) in
      lazymatch b with Anf.bodies ?T ?u => k T known u end
  | _ => let run' := eval red in run in alone_code run' k
  end.

(** A tactic that is given the code, given the code of the goal. *)
Ltac alone_here k :=
  autounfold with frflow_code;
  lazymatch goal with
  | |- total ?run ?t _ _ _ => alone_code run ltac:(fun T known u => k T known t u)
  end.

(** A method entered: the goal is at its body. *)
Ltac alone_enter := alone_here ltac:(fun T known t u => alone_enter_of T known t u).
(** A call that reads a value of a class: the read of the field. *)
Ltac alone_field := alone_here ltac:(fun T known t u => alone_field_of T known t u).
(** A call of a method of the code, entered in place. *)
Ltac alone_into := alone_here ltac:(fun T known t u => alone_into_of T known t u).
(** A comparison of two objects of the code: the `equals` their class has. *)
Ltac alone_compare := alone_here ltac:(fun T known t u => alone_compare_of T known t u).
(** An object made: its initialiser entered. *)
Ltac alone_make := alone_here ltac:(fun T known t u => alone_make_of T known t u).
(** The initialiser of a parent class, entered. *)
Ltac alone_parent := alone_here ltac:(fun T known t u => alone_parent_of T known t u).
(** A member called on an object from outside the code. *)
Ltac alone_outside := alone_here ltac:(fun T known t u => alone_outside_of T known t u).
(** A field assigned. *)
Ltac alone_assign := alone_here ltac:(fun T known t u => alone_assign_of T known t).
(** A call of a method, by a lemma proven of it for a thread with no others. *)
Ltac alone_called_as lemma := alone_here ltac:(fun T known t u => alone_called_as_of T known t u lemma).
(** A call of a method, by a lemma proven of it for a thread among others. *)
Ltac among_called_as lemma := alone_here ltac:(fun T known t u => among_called_as_of T known t u lemma).

(** An object of a class, whichever one it is. A statement about every object of a class takes one of these;
    where a value is expected it stands for the reference to it. *)
Record object (class : string) := Object { object_identity : nat }.
Arguments object_identity {class} _.
(** The value an object of a class is: the reference to it. *)
Definition object_value {class : string} (this : object class) : val := vref class (object_identity this).
Coercion object_value : object >-> val.
#[global] Hint Unfold object_value : frflow_code.

(** ** A call that only computes

    Most methods a proof goes through start no thread and wait for none, and many change nothing. Of such a call
    the thread that makes it and the state it is made from need not be named: whichever they are, the call ends,
    it has returned a value, and the state is as it was. `evaluates` says what holds of the value, `evaluates_to`
    which value it is. A call that changes the state, or that other threads act around, is stated with `total`,
    which names both. *)

Definition evaluates (run : code -> val -> program res) (method : sym) (receiver : val)
    (arguments : list val) (holds : val -> Prop) : Prop :=
  forall (thread : tid) (before : Machine.state code obj),
    total run thread (run (Method method) (VList (receiver :: arguments))) before
      (fun outcome after => exists value, outcome = inr value /\ holds value /\ after = before).

(** A call that only computes gives this value, and leaves the state as it was. *)
Definition evaluates_to (run : code -> val -> program res) (method : sym) (receiver : val)
    (arguments : list val) (result : val) : Prop :=
  forall (thread : tid) (before : Machine.state code obj),
    total run thread (run (Method method) (VList (receiver :: arguments))) before
      (fun outcome after => outcome = inr result /\ after = before).
