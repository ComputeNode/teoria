(** What generated code runs is an execution of the code.

    `Conformance.machine_conforms` takes some things of the code's functions and of the library. Here they are
    shown of code whose functions are those FrFlow generates (`Anf.bodies`), with the library of
    `Scala/Library.v`: no function and no definition of the library performs the mark of a call's end
    (`Code/Unmarked.v`), and the three equations about what a call runs hold by how `Anf.bodies` is defined.
    So every run of the machine from where a program starts (`Runner.start`) that has not gone wrong, whose
    history passes what is asked of it, is an execution of the code (`generated_conforms`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Witness.
Require FrFlow.Jvm.Laws FrFlow.Code.Anf.
Require Import FrFlow.Code.Unmarked.
Require Import FrFlow.Bridge.Events FrFlow.Bridge.Asked FrFlow.Bridge.Sound FrFlow.Bridge.Follow.
Require Import FrFlow.Bridge.Conformance FrFlow.Bridge.Runner.
Import ListNotations.
Local Open Scope string_scope.

#[local] Arguments Laws.pending {code obj A} p cs.

(** What the first thread runs has no mark. *)
Lemma first_thread_unmarked (T : table) (main : sym) : Laws.pending (Run.first_thread T main) [].
Proof. unfold Run.first_thread; unmarked. Qed.

(** No object of the code with state is of a class named as a variable's is. *)
Definition no_variable_modules (T : table) : bool := forallb (fun c => negb (is_var c)) (stateful_modules T).

Section Generated.

  Variable T : table.
  Variable u : Anf.functions.
  Variable known : classes.

  (** The functions known of the code are those generated for it. *)
  Hypothesis generated : Naming.bodies known = Anf.bodies T u.

  (** A method called on a function the code wrote, taken as an object, runs the function. *)
  Lemma function_object (s : sym) (f : code) (args : list val) :
    written known f ->
    Conforms.run known (Method s) (VList (VCode f :: args)) = Conforms.run known f (VList args).
  Proof. intros W. unfold Conforms.run. rewrite generated. destruct f; try contradiction; reflexivity. Qed.

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Lemma bound_method (s : sym) (on : val) (arg : val) :
    Conforms.run known (Bound s on) arg = Conforms.run known (Method s) (VList [on]).
  Proof. unfold Conforms.run. rewrite generated. reflexivity. Qed.

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Lemma arguments_only (c : code) (arg : val) :
    applied c arg -> Conforms.run known c arg = Conforms.run known c (VList (arguments arg)).
  Proof.
    intros Happlied. unfold Conforms.run. rewrite generated.
    destruct c as [d sc group | b sc | s | s on | cls]; cbn [Anf.bodies Anf.closure].
    - destruct (body_of d) as [[] |]; try reflexivity. unfold option_map.
      destruct (Anf.fn_lambda u _); [| reflexivity]. destruct arg; reflexivity.
    - destruct b; try reflexivity. unfold option_map. destruct (Anf.fn_thunk u _); reflexivity.
    - destruct arg; destruct Happlied.
    - destruct arg; destruct Happlied.
    - destruct arg; destruct Happlied.
  Qed.

  (** The state a program starts in has no variable, where no object of the code with state is of a class
      named as a variable's is. *)
  Lemma start_no_variables (main : sym) :
    no_variable_modules T = true ->
    forall r cls fs, s_obj (state0 T (Method main)) r = Some (cls, fs) -> is_var cls = false.
  Proof.
    intros Hmods r cls fs Hr. cbn in Hr. destruct r as [| r]; [discriminate Hr |].
    destruct (nth_error (stateful_modules T) r) as [c |] eqn:E; [| discriminate Hr]. injection Hr as <- _.
    unfold no_variable_modules in Hmods. rewrite forallb_forall in Hmods.
    apply negb_true_iff. apply Hmods. eapply nth_error_In. exact E.
  Qed.

  (** The history of every run of generated code on the machine, from where a program starts, that has not
      gone wrong and passes what is asked of it, is an execution of the code, where no object of the code with
      state is of a class named as a variable's is. *)
  Theorem generated_conforms (main : sym) (c' : Machine.config (machine known of_label)) :
    no_variable_modules T = true ->
    Machine.reaches (machine known of_label) (start T known of_label main) c' ->
    s_wrong (fst (snd c')) = None ->
    asked T known (state0 T (Method main)) (snd (snd c')) = true ->
    runs T known (H T known (state0 T (Method main)) (snd (snd c'))).
  Proof.
    intros Hmods R W A.
    apply (machine_conforms T known of_label (state0 T (Method main))
             (fun c arg => run_known_unmarked T u known c arg generated) library_unmarked
             function_object bound_method arguments_only (start_no_variables main Hmods)
             [Machine.Running first (Prog.and_then (Run.first_thread T main) leaves)] c'); try assumption.
    - intros t p [[= <- <-] | []].
      apply (Laws.pending_and_then code obj _ [] (first_thread_unmarked T main) _ leaves []).
      intros r. unfold leaves. unmarked.
    - repeat constructor. intros [].
    - intros th [<- | []]. exists (Method main), TStarted, false. split; [reflexivity | discriminate].
  Qed.

End Generated.
