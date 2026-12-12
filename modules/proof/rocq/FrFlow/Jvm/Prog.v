(** Programs over a library's operations: what code that calls a library is read as.

    A program is a tree: it returns, or it calls one operation of the library and goes on with what the
    operation gave, or it loops, or it calls a closure. An operation is one step, taken among the steps of other
    threads. The library's operations (`Op`) and the closures (`code`) are parameters: a program says nothing of
    what they do, only that it calls them.

    Failure is a value: a program that may throw gives an exception or a result (`res` in `Machine.v`), as FrFlow reads
    a failing call as an `Either`. `try`, `catch` and `finally` are then ordinary functions on programs. *)

From Stdlib Require Import FunctionalExtensionality.

Set Implicit Arguments.

Section Prog.

  Variable Op : Type -> Type.     (* the library's operations, each typed by what it gives *)
  Variable code : Type.           (* closures: values that can be called *)
  Variable V : Type.              (* what a closure is called with *)
  Variable R : Type.              (* what a call of a closure gives *)

  (** A program that ends with an `A`: it is done (`Done`), or calls an operation and goes on (`Perform`), or
      runs a body from a state until the body gives a result and goes on (`Loop`), or calls a closure (`Call`). *)
  Inductive prog (A : Type) : Type :=
    | Done (a : A)
    | Perform (X : Type) (o : Op X) (k : X -> prog A)
    | Loop (S B : Type) (body : S -> prog (S + B)) (s : S) (k : B -> prog A)
    | Call (c : code) (arg : V) (k : R -> prog A).

  Arguments Done {A} a.
  Arguments Perform {A X} o k.
  Arguments Loop {A S B} body s k.
  Arguments Call {A} c arg k.

  (** One program and then another: `p`, then the program `f` gives of what `p` ended with. *)
  Fixpoint and_then {A B : Type} (p : prog A) (f : A -> prog B) : prog B :=
    match p with
    | Done a => f a
    | Perform o k => Perform o (fun x => and_then (k x) f)
    | Loop body s k => Loop body s (fun b => and_then (k b) f)
    | Call c arg k => Call c arg (fun r => and_then (k r) f)
    end.

  (** Two programs one after the other, then a third: the first, then the two others one after the other. *)
  Lemma and_then_assoc {A B C : Type} (p : prog A) (f : A -> prog B) (g : B -> prog C) :
    and_then (and_then p f) g = and_then p (fun a => and_then (f a) g).
  Proof.
    induction p; cbn; try reflexivity; f_equal; apply functional_extensionality; intro; auto.
  Qed.

  (** One turn of a loop: its body, then the loop again or what follows it. *)
  Definition unfold_loop {A S B : Type} (body : S -> prog (S + B)) (s : S) (k : B -> prog A) : prog A :=
    and_then (body s) (fun r => match r with inl s' => Loop body s' k | inr b => k b end).

End Prog.

Arguments Done {Op code V R A} a.
Arguments Perform {Op code V R A X} o k.
Arguments Loop {Op code V R A S B} body s k.
Arguments Call {Op code V R A} c arg k.
