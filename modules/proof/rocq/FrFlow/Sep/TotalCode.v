(** The total logic's rules for code as statements (`FrFlow/Code/Anf.v`): what `Sep/Code.v` is for the logic of
    partial correctness.

    `twpc t p Φ` is `twpP` (`Sep/Total.v`) where a call runs the statement the code has for it
    (`Conforms.run`). The tactics have the names of those of `Sep/Code.v` after `t`: `twpc_steps` to the
    operation the code runs next, `twpc_op` to what that operation is for the machine, `twpc_perform` and the
    operation's rule (`twp_…`, `Sep/Total.v`) for each operation of the machine in it. *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import ZArith.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Total.
From FrFlow.Sep Require Export Code.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms Outside.
From FrFlow.Code Require Anf Prims.
From FrFlow.Rules Require Import Walk.

Section code.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : Rules.Total.library}.

  (** A program of the machine, over the code's closures and data. *)
  Abbreviation program := (Machine.program code obj).
  (** Total weakest precondition of code: `twpP` where a call runs the statement the code has for it. *)
  Abbreviation twpc := (twpP (Conforms.run known)).

  (** Two programs one after the other, then a third: the first, then the two others one after the other. *)
  Lemma twpc_assoc {A B C} t (p : program A) (f : A → program B) (g : B → program C) Φ :
    twpc t (and_then p (λ a, and_then (f a) g)) Φ ⊢ twpc t (and_then (and_then p f) g) Φ.
  Proof. by rewrite and_then_assoc. Qed.

  (** A turn of a loop of the code. *)
  Lemma twpc_turn {A} t (condition body : program (outcome val)) (k : outcome val → program A) Φ :
    twpc t (unfold_loop (Anf.turn condition body) tt k) Φ ⊢ twpc t (Loop (Anf.turn condition body) tt k) Φ.
  Proof. apply twpP_loop. Qed.

  (** A call: the statement the code has for it, then what follows. *)
  Lemma twpc_call {A} t (c : code) arg (k : Machine.res code obj → program A) Φ :
    twpc t (and_then (Conforms.run known c arg) k) Φ ⊢ twpc t (Call c arg k) Φ.
  Proof. apply twpP_call. Qed.

  (** A call, by what is proven of the program it runs: what follows it has what that program leaves, and
      whatever the proof of the call was not given (the frame). *)
  Lemma twpc_called {A} t (c : code) arg (k : Machine.res code obj → program A) Ψ Φ :
    twpc t (Conforms.run known c arg) Ψ -∗ (∀ r, Ψ r -∗ twpc t (k r) Φ) -∗ twpc t (Call c arg k) Φ.
  Proof. iIntros "H K". iApply twpc_call. iApply twpP_then. iApply (twpP_wand with "H K"). Qed.

  (** A call, by the triple of the function it runs: the triple is stated once, of the call, and used at each
      place the function is called. *)
  Lemma twpc_called_by {A} t (c : code) arg (k : Machine.res code obj → program A) (P : iProp Σ) Ψ Φ :
    (P ⊢ twpc t (Conforms.run known c arg) Ψ) →
    P -∗ (∀ r, Ψ r -∗ twpc t (k r) Φ) -∗ twpc t (Call c arg k) Φ.
  Proof. iIntros (Htriple) "HP K". iApply (twpc_called with "[HP] K"). by iApply Htriple. Qed.

End code.

(** ** Going through a statement *)

(** The program of the code computed as far as the operation it runs first (`Walk.anf_step`): the goal is left
    at that operation with what follows it, at a loop (`twpc_turn`), at a branch on a value that is not known,
    or at the function's result. *)
Ltac twpc_steps :=
  lazymatch goal with
  | |- environments.envs_entails _ (twpP _ _ ?p _) =>
      anf_step p;
      repeat lazymatch goal with
        | |- environments.envs_entails _ (twpP _ _ (and_then (and_then _ _) _) _) => iApply twpc_assoc
        end
  end.

(** The operation the goal stands at, alone or with what follows it, computed to what it is for the machine
    (`wpc_whole`). *)
Ltac twpc_op :=
  lazymatch goal with
  | |- environments.envs_entails _ (twpP _ _ (and_then ?p ?f) _) =>
      wpc_no_code p; let p' := wpc_whole p in change (and_then p f) with (and_then p' f); cbn [and_then]
  | |- environments.envs_entails ?Δ (twpP ?run ?t ?p ?Φ) =>
      wpc_no_code p; let p' := wpc_whole p in change (environments.envs_entails Δ (twpP run t p' Φ))
  end.

(** A read of a variable of a method (`PGetVar`), as the read of the field of the object that holds it. *)
Ltac twpc_var := rewrite held_var; [| reflexivity]; cbn [perform and_then].

(** An operation of the machine with what follows it: the operation alone, for its rule, then the rest. An
    operation that ends the code (`perform`) is followed by its answer as the result. *)
Ltac twpc_perform :=
  lazymatch goal with
  | |- environments.envs_entails _ (twpP _ _ (Perform ?o ?K) _) =>
      change (Perform o K) with (and_then (Perform o Done) K); iApply twpP_then
  | |- environments.envs_entails ?Δ (twpP ?run ?t ?p ?Φ) =>
      lazymatch p with perform _ => idtac end;
      let p' := eval cbv beta delta [perform] in p in
      change (environments.envs_entails Δ (twpP run t p' Φ)); twpc_perform
  end.
