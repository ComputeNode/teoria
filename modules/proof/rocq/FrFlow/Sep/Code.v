(** The logic's rules for code as statements (`FrFlow/Code/Anf.v`).

    A function of the code is the program of its body (`Anf.run`). An operation of it is that operation's
    program, by the rule of each of the machine's operations (`Rules.v`), and then what follows. A call runs the
    statement the code has for it (`Conforms.run`). *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import ZArith.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Rules.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms Outside.
From FrFlow.Code Require Anf Prims.
From FrFlow.Rules Require Import Walk.

Section code.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list val → option (Machine.program code obj (Machine.res code obj))).

  (** A program of the machine, over the code's closures and data. *)
  Abbreviation program := (Machine.program code obj).
  (** Weakest precondition of code: `wpP` where a call runs the statement the code has for it (`Conforms.run`). *)
  Abbreviation wpc := (wpP (Conforms.run known) named).

  (** Two programs one after the other, then a third: the first, then the two others one after the other. *)
  Lemma wpc_assoc {A B C} t (p : program A) (f : A → program B) (g : B → program C) E Φ :
    wpc t (and_then p (λ a, and_then (f a) g)) E Φ ⊢ wpc t (and_then (and_then p f) g) E Φ.
  Proof. by rewrite and_then_assoc. Qed.

  (** A turn of a loop of the code: a step of the machine that touches no state. *)
  Lemma wpc_turn {A} t (condition body : program (outcome val)) (k : outcome val → program A) E Φ :
    ▷ wpc t (unfold_loop (Anf.turn condition body) tt k) E Φ ⊢ wpc t (Loop (Anf.turn condition body) tt k) E Φ.
  Proof. apply wpP_loop_then. Qed.

  (** A variable of a method read: the read of the object that holds it. *)
  Lemma held_var (c : string) (r : nat) :
    is_var c = true → Meaning.held (VObj (Ref c r)) = perform (ObjGet r var_field).
  Proof. intros Hvar. unfold Meaning.held. by rewrite Hvar. Qed.

  (** A call: the statement the code has for it. *)
  Lemma wpc_call {A} t (c : code) arg (k : Machine.res code obj → program A) E Φ :
    ▷ wpc t (and_then (Conforms.run known c arg) k) E Φ ⊢ wpc t (Call c arg k) E Φ.
  Proof. apply wpP_call_then. Qed.

End code.

(** ** Going through a statement

    A proof goes through a function as it runs: `wpc_steps` to the operation it runs next, `wpc_op` to what that
    operation is for the machine, `wpc_perform` and the operation's rule (`Rules.v`) for each operation of the
    machine in it, and again. *)

(** The program of the code computed as far as the operation it runs first (`Walk.anf_step`): the goal is left
    at that operation with what follows it, at a loop (`wpc_turn`), at a branch on a value that is not known,
    or at the function's result. *)
Ltac wpc_steps :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ ?p _ _) =>
      anf_step p;
      repeat lazymatch goal with
        | |- environments.envs_entails _ (wpP _ _ _ (and_then (and_then _ _) _) _ _) => iApply wpc_assoc
        end
  end.

(** The program an operation of a statement is, computed to what it does first. Arithmetic, and what a proof
    is asked of a value, stay as they are. A program that still names code (a branch not taken yet) is no
    operation. *)
Ltac wpc_whole p :=
  eval lazy beta iota zeta delta -[Z.gtb Z.ltb Z.leb Z.geb Z.eqb Z.add Z.sub Z.mul Z.opp Z.div
    Z.modulo Z.pow wrap Meaning.implemented Meaning.held Meaning.equal val_eqb Meaning.volatile] in p.

(** Weakest precondition of code, no code: fails where the program `p` still names code (`Anf.run`). *)
Ltac wpc_no_code p :=
  lazymatch p with context [Anf.run] => fail "no operation: the program names code" | _ => idtac end.

(** Weakest precondition of code, operation: the operation the goal stands at, alone or with what follows it,
    computed to what it is for the machine (`wpc_whole`). *)
Ltac wpc_op :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (and_then ?p ?f) _ _) =>
      wpc_no_code p; let p' := wpc_whole p in change (and_then p f) with (and_then p' f); cbn [and_then]
  | |- environments.envs_entails ?Δ (wpP ?run ?named ?t ?p ?E ?Φ) =>
      wpc_no_code p; let p' := wpc_whole p in change (environments.envs_entails Δ (wpP run named t p' E Φ))
  end.

(** A read of a variable of a method (`PGetVar`), as the read of the field of the object that holds it. *)
Ltac wpc_var := rewrite held_var; [| reflexivity]; cbn [perform and_then].

(** An operation of the machine with what follows it: the operation alone, for its rule, then the rest. An
    operation that ends the code (`perform`) is followed by its answer as the result. *)
Ltac wpc_perform :=
  lazymatch goal with
  | |- environments.envs_entails _ (wpP _ _ _ (Perform ?o ?K) _ _) =>
      change (Perform o K) with (and_then (Perform o Done) K); iApply wpP_then
  | |- environments.envs_entails ?Δ (wpP ?run ?named ?t ?p ?E ?Φ) =>
      lazymatch p with perform _ => idtac end;
      let p' := eval cbv beta delta [perform] in p in
      change (environments.envs_entails Δ (wpP run named t p' E Φ)); wpc_perform
  end.
