(** What generated code runs is an execution of the code.

    `Executed.machine_conforms` asks five things of the code's functions and of the library. Here they are shown
    of code whose functions are those FrFlow generates (`Anf.bodies`), with the library of `Scala/Library.v`:
    no function and no definition of the library performs the mark of a call's end (`Code/Unmarked.v`), and
    the three equations about what a call runs hold by how `Anf.bodies` is defined. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Witness.
Require FrFlow.Jvm.Laws FrFlow.Code.Anf.
Require Import FrFlow.Code.Unmarked.
Require Import FrFlow.Bridge.Observed FrFlow.Bridge.Executed.
Import ListNotations.
Local Open Scope string_scope.

#[local] Arguments Laws.pending {code obj A} p cs.

(** What the first thread runs has no mark. *)
Lemma first_thread_unmarked (T : table) (main : sym) : Laws.pending (Run.first_thread T main) [].
Proof. unfold Run.first_thread; unmarked. Qed.

Section Generated.

  Variable T : table.
  Variable u : Anf.functions.
  Variable known : classes.

  (** The functions known of the code are those generated for it. *)
  Hypothesis generated : Naming.bodies known = Anf.bodies T u.

  (** A method called on a function taken as an object calls the function. *)
  Lemma function_object (s : sym) (f : code) (args : list val) :
    Conforms.run known (Method s) (VList (VCode f :: args)) = Call f (VList args) (fun r => Done r).
  Proof. unfold Conforms.run. rewrite generated. reflexivity. Qed.

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Lemma bound_method (s : sym) (on : val) (arg : val) :
    Conforms.run known (Bound s on) arg = Conforms.run known (Method s) (VList [on]).
  Proof. unfold Conforms.run. rewrite generated. reflexivity. Qed.

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Lemma arguments_only (c : code) (arg : val) :
    applied c arg -> Conforms.run known c arg = Conforms.run known c (VList (arguments arg)).
  Proof.
    intros Happlied. unfold Conforms.run. rewrite generated.
    destruct c as [d sc group | b sc | s | s on | cls]; cbn [Anf.bodies].
    - destruct (body_of d) as [[] |]; try reflexivity. unfold option_map.
      destruct (Anf.fn_lambda u _); [| reflexivity]. destruct arg; reflexivity.
    - destruct b; try reflexivity. unfold option_map. destruct (Anf.fn_thunk u _); reflexivity.
    - destruct arg; destruct Happlied.
    - destruct arg; destruct Happlied.
    - destruct arg; destruct Happlied.
  Qed.

  (** The events of generated code run on the machine with the tracing interpreter, however long and in
      whatever order of turns, are an execution of the code, where no object of the code with state is of a
      class named as a variable's is. *)
  Theorem generated_conforms (order : nat -> nat) (fuel : nat) (main : sym) v es R' :
    no_variable_modules T = true ->
    execute T known of_label order fuel main = (v, es, R') -> runs T known (WitnessWritten.history_of es).
  Proof.
    intros Hmods. apply (machine_conforms T known of_label); try assumption.
    - intros c arg. exact (run_known_unmarked T u known c arg generated).
    - exact library_unmarked.
    - exact function_object.
    - exact bound_method.
    - exact arguments_only.
    - apply first_thread_unmarked.
  Qed.

End Generated.
