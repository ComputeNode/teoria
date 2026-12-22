(** Programs: what code is read as.

    A program is a tree. It is done with a result (`Done`), or performs one operation and goes on with what
    the operation gave (`Perform`), or runs a body again and again until the body gives a result (`Loop`), or
    calls a function by its name and goes on with what the call gave (`Call`).

    A program says nothing of what an operation does or of what a call runs. An interpreter says both
    (`Interpreter.v`). *)

From Stdlib Require Import String List ZArith FunctionalExtensionality.
Import ListNotations.

(** The number a thread is known by. *)
Definition tid := nat.

(** A value: nothing, a whole number, a truth value, the place of a cell, or a thread. *)
Inductive val :=
  | VUnit
  | VInt (n : Z)
  | VBool (b : bool)
  | VRef (r : nat)
  | VThread (t : tid).

(** An operation, typed by what it gives. *)
Inductive op : Type -> Type :=
  (* a cell made, holding `v`: gives its place *)
  | NewCell (v : val) : op nat
  (* what the cell at `r` holds *)
  | ReadCell (r : nat) : op val
  (* the cell at `r` made to hold `v` *)
  | WriteCell (r : nat) (v : val) : op unit
  (* a thread started, to call `f` with `args`: gives the thread *)
  | Spawn (f : string) (args : list val) : op tid
  (* the time: any whole number *)
  | Clock : op Z
  (* the end of the call numbered `c`, of `f`, which gave `v`: a mark an interpreter may put in, with no effect *)
  | CallEnded (c : nat) (f : string) (v : val) : op unit
  (* code with no meaning: no interpreter gives it a step *)
  | Wrong (X : Type) (why : string) : op X.

(** A program that ends with an `A`. *)
Inductive prog (A : Type) : Type :=
  | Done (a : A)
  | Perform (X : Type) (o : op X) (k : X -> prog A)
  | Loop (S B : Type) (body : S -> prog (S + B)) (s : S) (k : B -> prog A)
  | Call (f : string) (args : list val) (k : val -> prog A).

Arguments Done {A} a.
Arguments Perform {A X} o k.
Arguments Loop {A S B} body s k.
Arguments Call {A} f args k.

(** One program and then another: `p`, then the program `f` gives of what `p` ended with. *)
Fixpoint and_then {A B : Type} (p : prog A) (f : A -> prog B) : prog B :=
  match p with
  | Done a => f a
  | Perform o k => Perform o (fun x => and_then (k x) f)
  | Loop body s k => Loop body s (fun b => and_then (k b) f)
  | Call g args k => Call g args (fun v => and_then (k v) f)
  end.

(** Two programs one after the other, then a third: the first, then the two others one after the other. *)
Lemma and_then_assoc {A B C : Type} (p : prog A) (f : A -> prog B) (g : B -> prog C) :
  and_then (and_then p f) g = and_then p (fun a => and_then (f a) g).
Proof.
  induction p; cbn; try reflexivity; f_equal; apply functional_extensionality; intro; auto.
Qed.

(** What a loop does after one turn of its body: the loop again, or what follows it. *)
Definition after_turn {A S B : Type} (body : S -> prog (S + B)) (k : B -> prog A) (r : S + B) : prog A :=
  match r with inl s' => Loop body s' k | inr b => k b end.

(** One turn of a loop: its body, then the loop again or what follows it. *)
Definition unfold_loop {A S B : Type} (body : S -> prog (S + B)) (s : S) (k : B -> prog A) : prog A :=
  and_then (body s) (after_turn body k).

(** Code with no meaning, as a program: it has no step. *)
Definition wrong {A : Type} (why : string) : prog A := Perform (Wrong A why) Done.
