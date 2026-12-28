(** Every run of the machine is an execution of the code.

    The machine is the one machine of `Jvm/`, with the plain interpreter of the code and the library, recording
    the calls an execution has (`Sound.machine`). Its history, written as the events of an execution
    (`Follow.H`), has each law of `Conforms.conforms`, under the naming its references give
    (`machine_conforms`). It holds of every run from threads that have no mark of a call's end to perform, each
    started and no two the same, that has not gone wrong and whose history passes what is asked of it
    (`Asked.asked`), whatever the order of the threads' steps.

    What is taken of the code and of the library: no function and no definition performs the mark of a call's
    end; a method called on a function the code wrote runs the function; a method taken as what a thread runs
    runs the method; and a function runs the same on what it is called with as on the list of its arguments.
    `Generated` shows them of the code FrFlow generates.

    It does not say the machine is the JVM. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows FrFlow.Jvm.Threads.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events FrFlow.Bridge.Asked.
Require Import FrFlow.Bridge.Objects FrFlow.Bridge.Sound FrFlow.Bridge.Held FrFlow.Bridge.Follow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

#[local] Arguments pending {code obj A} p cs.

(** ** The naming a history's references give *)

(** The class of the object at a place: that of the first reference to it. *)
Definition place (R : list (Z * val)) (r : nat) : string :=
  match find (fun kv => match snd kv with VObj (Ref _ r') => Nat.eqb r' r | _ => false end) R with
  | Some (_, VObj (Ref c _)) => c
  | _ => ""
  end.

(** References whose objects each have one class, the one it is named with, name each object with the class
    its place has. *)
Lemma placed_by (R : list (Z * val)) (class_of : nat -> option string) :
  (forall k cls r, In (k, vref cls r) R -> class_of r = Some cls) -> WitnessWritten.placed (place R) R = true.
Proof.
  intros Hc. unfold WitnessWritten.placed. apply forallb_forall. intros [k v] Hin. cbn [snd].
  destruct v as [| | | | o | |]; try reflexivity. destruct o as [c r | | | | | | | | | |]; try reflexivity.
  unfold place.
  destruct (find (fun kv => match snd kv with VObj (Ref _ r') => Nat.eqb r' r | _ => false end) R)
    as [[k' v'] |] eqn:F.
  - apply find_some in F as [Hin' E]. cbn [snd] in E.
    destruct v' as [| | | | o' | |]; try discriminate E. destruct o' as [c' r' | | | | | | | | | |]; try discriminate E.
    apply Nat.eqb_eq in E. subst r'. pose proof (Hc _ _ _ Hin) as A. pose proof (Hc _ _ _ Hin') as B.
    rewrite A in B. injection B as ->. apply String.eqb_refl.
  - pose proof (find_none _ _ F _ Hin) as X. cbn [snd] in X. rewrite Nat.eqb_refl in X. discriminate X.
Qed.

(** A reference of a table extended was in the table, or is of one of the values it was extended with. *)
Lemma in_extended (rs : list (Z * val)) (vs : list val) (k : Z) (v : val) :
  In (k, v) (extend rs vs) -> In (k, v) rs \/ In v vs.
Proof.
  revert rs. induction vs as [| u rest IH]; intros rs Hin; [left; exact Hin |]. cbn in Hin.
  destruct (IH _ Hin) as [Hr | Hr]; [| right; right; exact Hr].
  destruct (referred u && negb (existsb (fun kv => val_eqb (snd kv) u) rs))%bool; [| left; exact Hr].
  apply in_app_or in Hr as [Hr | [E | []]]; [left; exact Hr | right; left; congruence].
Qed.

Section Conformance.

  Variable T : table.
  Variable known : classes.
  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).
  (** The state the run begins in. *)
  Variable σ0 : state.

  (** The references a history gives are a table of names. *)
  Lemma refs_good (h : mhistory) : good (refs known σ0 h).
  Proof.
    induction h as [| [t e] h IH] using rev_ind; [exact good_nil |]. rewrite refs_more. apply good_extend, IH.
  Qed.

  (** Each object the references of a history name has, in the history, the class it is named with. *)
  Lemma refs_placed (h : mhistory) :
    asked T known σ0 h = true ->
    forall k cls r, In (k, vref cls r) (refs known σ0 h) -> class_of_place σ0 h r = Some cls.
  Proof.
    induction h as [| [t e] h IH] using rev_ind; [intros _ k cls r [] |].
    rewrite asked_more, refs_more. intros A k cls r Hin. apply andb_true_iff in A as [A Ae].
    apply in_extended in Hin as [Hin | Hin]; [apply class_of_place_more; exact (IH A k cls r Hin) |].
    destruct Hin as [Ht | Hin]; [discriminate Ht |].
    destruct e as [X o x | c f arg | c label args | c r0]; cbn [mentions asked_at] in Hin, Ae.
    - apply andb_true_iff in Ae as [_ Pl]. exact (placed_some _ _ _ _ _ Pl Hin).
    - destruct (shown known f arg) as [[[m vs] act] |]; [| destruct Hin].
      apply andb_true_iff in Ae as [Ae _]. apply andb_true_iff in Ae as [_ Pl].
      apply class_of_place_more. exact (placed_some _ _ _ _ _ Pl Hin).
    - apply andb_true_iff in Ae as [_ Pl]. apply class_of_place_more. exact (placed_some _ _ _ _ _ Pl Hin).
    - apply andb_true_iff in Ae as [_ Pl]. apply class_of_place_more. exact (placed_some _ _ _ _ _ Pl Hin).
  Qed.

  (** ** What is taken of the code and of the library *)

  (** No function of the code and no definition of the library performs the mark of a call's end. *)
  Hypothesis code_unmarked : forall c arg, pending (Conforms.run known c arg) [].
  Hypothesis library_unmarked : forall label args p, named label args = Some p -> pending p [].

  (** A method called on a function the code wrote, taken as an object, runs the function. *)
  Hypothesis function_object : forall s f args, written known f ->
    Conforms.run known (Method s) (VList (VCode f :: args)) = Conforms.run known f (VList args).

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Hypothesis bound_method :
    forall s on arg, Conforms.run known (Bound s on) arg = Conforms.run known (Method s) (VList [on]).

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Hypothesis arguments_only :
    forall c arg, applied c arg -> Conforms.run known c arg = Conforms.run known c (VList (arguments arg)).

  (** The state the run begins in has no variable. *)
  Hypothesis no_variables : forall r cls fs, s_obj σ0 r = Some (cls, fs) -> is_var cls = false.

  (** ** Every run *)

  (** The history of every run of the machine that has not gone wrong and passes what is asked of it, written
      as the events of an execution, is an execution of the code. *)
  Theorem machine_conforms (l : list (Machine.running code obj)) (c' : Machine.config (machine known named)) :
    (forall t p, In (Machine.Running t p) l -> pending p []) ->
    NoDup (map (Follows.thread_id code obj) l) ->
    (forall th, In th l -> Threads.was_started code obj σ0 (Follows.thread_id code obj th)) ->
    Machine.reaches (machine known named) (l, (σ0, [])) c' -> s_wrong (fst (snd c')) = None ->
    asked T known σ0 (snd (snd c')) = true ->
    runs T known (H T known σ0 (snd (snd c'))).
  Proof.
    intros Start Nd St R W A.
    destruct (Threads.plain_calls_follow_at code obj (Conforms.run known) named traced l σ0 c'
                code_unmarked library_unmarked Start Nd St R W) as [Stk Fol].
    assert (Forall (fun e => owes code obj e []) l) as Owes.
    { apply Forall_forall. intros [t p | t r] Hin; [| apply owes_ended].
      apply (owes_running code obj t p []). exact (Start t p Hin). }
    destruct (traced_calls_answered_once code obj _
                (plain_clean_calls code obj (Conforms.run known) named code_unmarked library_unmarked)
                traced l σ0 c' Owes R) as (B1 & E1 & _).
    pose proof (run_sound known named σ0 l c' R W) as Snd.
    destruct (run_held T known named σ0 no_variables l c' R W) as [_ Hd]. destruct (Hd A) as [_ Rd].
    set (h := snd (snd c')) in *. set (Rf := refs known σ0 h).
    pose (N := naming_of Rf (place Rf) (good_named _ (refs_good h))
                 (placed_by Rf (class_of_place σ0 h) (refs_placed h A))).
    assert (forall v, has_name Rf v -> names N (name_of Rf v) v) as Hall by (intros v; apply name_of_names).
    exists N. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - eapply run_method_calls; eassumption.
    - eapply run_module_calls; eassumption.
    - eapply run_function_calls; eassumption.
    - apply run_never_atomic.
    - eapply run_made_once; eassumption.
    - eapply run_answered_once; eassumption.
    - eapply run_constructor_calls; eassumption.
    - eapply run_variables_hold; eassumption.
    - eapply run_value_calls; eassumption.
    - eapply run_fields_private; eassumption.
  Qed.

End Conformance.
