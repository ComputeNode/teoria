(** The machine's threads as a language of Iris (https://iris-project.org): what its program logic, its
    invariants and its adequacy theorem are about.

    An expression is a thread, running or ended; a thread that has ended is a value. One step is `Machine.step`,
    with what a call runs (`program_of`) and what a definition from outside named by its label runs (`named`).
    Nothing is observed.

    This directory needs Iris (`bin/setup-iris.sh`). No other file of the library imports it. *)

From iris.program_logic Require Export language.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Jvm Require Export Machine.

Section lang.
  Context {code obj : Type}
    (program_of : code → Machine.val code obj → Machine.program code obj (Machine.res code obj)).
  (** What a definition from outside does, where the machine is told (`Machine.runs_named`). *)
  Context (named : String.string → list (Machine.val code obj) →
    option (Machine.program code obj (Machine.res code obj))).

  (** What a thread that has ended is: which thread, and what it gave. *)
  Definition final : Type := tid * Machine.res code obj.

  (** The thread that has ended so. *)
  Definition of_final (v : final) : running code obj := Ended v.1 v.2.

  (** Which thread and what it gave, of a thread that has ended; none of one that runs. *)
  Definition to_final (e : running code obj) : option final :=
    match e with
    | Ended t r => Some (t, r)
    | Running _ _ => None
    end.

  (** One step of a thread, as the language has it: the machine's step, with nothing observed. *)
  Definition thread_step (e : running code obj) (σ : Machine.state code obj) (κ : list Empty_set)
      (e' : running code obj) (σ' : Machine.state code obj) (started : list (running code obj)) : Prop :=
    κ = [] ∧ Machine.step (Machine.plain program_of named) e σ e' σ' started.

  (** JVM mixin: the threads, with those ended as values and this step, are a language of Iris. *)
  Lemma jvm_mixin : LanguageMixin of_final to_final thread_step.
  Proof.
    split.
    - by intros [t r].
    - intros [t p | t r] [t' r']; simpl; [done |]. by intros [= <- <-].
    - intros [t p | t r] σ κ e' σ' started [_ H]; [done | destruct H].
  Qed.

  Canonical Structure jvm : language := Language jvm_mixin.

End lang.
