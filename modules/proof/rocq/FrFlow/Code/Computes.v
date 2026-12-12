(** A method of the code computes a function.

    A claim about a class is stated over functions on typed values: what a member gives, and what the object is
    after it, from what the object is and what the member is given. What ties such a function to the code is
    said here, over the machine's runs alone. A call (`calls`): a thread calls the method, alone, from a state
    it can call from (`callable`) in which the object and the arguments are read as typed values
    (`Reading.reading`), and the call returns a result and leaves the object read as typed values. A function
    is computed by the method (`computed`) when, of every object and arguments some call is of, what the
    function gives is what one of those calls gave and left.

    Nothing here says how a claim is proven. A proof may step through the code where it needs a value. It may
    also name a function, prove that every call of the method from a readable state ends with what that
    function gives (`Total.total`), and reason about that function: any function the method computes is then
    that one (`computed_model`). *)

From Stdlib Require Import String List Lia FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Value.
Require Import FrFlow.Scala.Table.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts FrFlow.Code.ReadingEnums FrFlow.Code.ReadingTactics.
Require Import FrFlow.Rules.Total FrFlow.Rules.Among.
Import ListNotations.

(** A state of the machine that runs the code. *)
Definition state : Type := Machine.state code obj.

(** ** The arguments of a call, read *)

(** The readings of a method's parameters, in order: the arguments are read as the tuple of what each is. *)
Inductive params : Type -> Type :=
  | p_nil : params unit
  | p_cons {A B : Type} (r : reading A) (rest : params B) : params (A * B).

(** What the arguments are read as: as many values as there are parameters, each read by its parameter's
    reading. *)
Fixpoint read_params {X : Type} (ps : params X) (h : heap) (vs : list val) : option X :=
  match ps in params X return option X with
  | p_nil => match vs with [] => Some tt | _ => None end
  | p_cons r rest =>
      match vs with
      | v :: more =>
          match read r h v, read_params rest h more with Some a, Some b => Some (a, b) | _, _ => None end
      | [] => None
      end
  end.

(** The classes the readings of the parameters look at. *)
Fixpoint param_touches {X : Type} (ps : params X) : list string :=
  match ps with p_nil => [] | p_cons r rest => touches r ++ param_touches rest end.

(** The enums whose cases the readings of the parameters read. *)
Fixpoint param_enums {X : Type} (ps : params X) : list enum :=
  match ps with p_nil => [] | p_cons r rest => enums r ++ param_enums rest end.

(** Arguments are read the same while the objects their readings look at are as they were. *)
Lemma params_kept {X} (ps : params X) h h' vs x :
  read_params ps h vs = Some x -> agree (param_touches ps) h h' -> read_params ps h' vs = Some x.
Proof.
  revert vs. induction ps as [| A B r rest IH]; intros vs H Ha; [exact H |]. cbn in *.
  apply agree_more in Ha as [Ha Hb]. destruct vs as [| v more]; [discriminate |].
  destruct (read r h v) as [a |] eqn:E; [| discriminate].
  destruct (read_params rest h more) as [b |] eqn:Er; [| discriminate].
  rewrite (kept r E Ha), (IH b more Er Hb). exact H.
Qed.

(** Every tuple is read of some arguments, in a heap that has what a given heap with room has. *)
Lemma params_made {X} (ps : params X) x h :
  room h -> cased (param_enums ps) h -> exists h' vs, extends h h' /\ room h' /\ read_params ps h' vs = Some x.
Proof.
  revert h. induction ps as [| A B r rest IH]; intros h Hr Hc.
  - destruct x. exists h, []. auto using extends_refl.
  - destruct x as [a b]. cbn in Hc. destruct (IH b h Hr (cased_right _ _ _ Hc)) as (h1 & vs & He & Hr1 & Hvs).
    destruct (made r h1 a Hr1 (cased_extends _ _ _ (cased_left _ _ _ Hc) He)) as (h2 & v & He2 & Hr2 & Hv).
    exists h2, (v :: vs).
    repeat split; eauto using extends_trans. cbn.
    rewrite Hv, (params_kept rest _ _ _ _ Hvs (extends_agree _ _ _ He2)). reflexivity.
Qed.

(** Read parameter, inverted: where arguments are read as `(a, b)`, the first is a value read as `a`, and the
    rest are read as `b`. *)
Lemma read_param_inv {A B} (r : reading A) (rest : params B) h vs a b :
  read_params (p_cons r rest) h vs = Some (a, b) ->
  exists v more, vs = v :: more /\ read r h v = Some a /\ read_params rest h more = Some b.
Proof.
  intros H. cbn in H. destruct vs as [| v more]; [discriminate |].
  destruct (read r h v) as [a' |] eqn:Ea; [| discriminate].
  destruct (read_params rest h more) as [b' |] eqn:Eb; [| discriminate].
  injection H as -> ->. exists v, more. auto.
Qed.

(** Arguments read where there is no parameter are no arguments. *)
Lemma read_params_nil h vs x : read_params p_nil h vs = Some x -> vs = [].
Proof. cbn. destruct vs; [reflexivity | discriminate]. Qed.

(** ** A method of the code, with how it is read

    What a statement about a method names: what runs each call of the code, the method, and how the object it
    is called on, its arguments and its result are read as typed values. A model's generated files define one
    for each member of a structure that a method of the code computes. *)
Record method (S A R : Type) := Method_of {
  method_runs : code -> val -> program res;
  method_object : reading S;
  method_arguments : params A;
  method_result : reading R;
  method_symbol : sym }.
Arguments Method_of {S A R}.
Arguments method_runs {S A R}.
Arguments method_object {S A R}.
Arguments method_arguments {S A R}.
Arguments method_result {S A R}.
Arguments method_symbol {S A R}.

(** The descriptions the generated files define, each unfolded by `method_unfold`. *)
Create HintDb frflow_methods.

(** A method named by a generated file, as what the file defines it to be, in the goal and in what is known:
    each part of it is written as the reading, the code or the method it is. Nothing else is rewritten. *)
Ltac method_part part given :=
  repeat match goal with
  | |- context [part ?S ?A ?R (@Method_of ?S ?A ?R ?i ?h ?g ?r ?s)] =>
      let whole := constr:(part S A R (@Method_of S A R i h g r s)) in
      let it := given i h g r s in change whole with it
  | H : context [part ?S ?A ?R (@Method_of ?S ?A ?R ?i ?h ?g ?r ?s)] |- _ =>
      let whole := constr:(part S A R (@Method_of S A R i h g r s)) in
      let it := given i h g r s in change whole with it in H
  end.
(** Every method a generated file describes, unfolded, and each of its parts written as what it is. *)
Ltac method_unfold :=
  autounfold with frflow_methods in *;
  method_part (@method_runs) ltac:(fun i h g r s => i);
  method_part (@method_object) ltac:(fun i h g r s => h);
  method_part (@method_arguments) ltac:(fun i h g r s => g);
  method_part (@method_result) ltac:(fun i h g r s => r);
  method_part (@method_symbol) ltac:(fun i h g r s => s).
(** What the tactics on readings do first (`ReadingFacts.read_described`): `method_unfold`. *)
Ltac read_described ::= method_unfold.

(** The arguments read, taken apart: each with what it is read as. The method is first read as what its
    generated file defines it to be. *)
Ltac read_args H :=
  method_unfold;
  repeat lazymatch type of H with
    | read_params (p_cons _ _) _ ?vs = Some ?a =>
        (tryif is_var a then destruct a as [? a] else idtac);
        let v := fresh "v" in let Hv := fresh "Hv" in let E := fresh "E" in
        apply read_param_inv in H as (v & ? & E & Hv & H);
        (tryif is_var vs then subst vs else (injection E as <- <-))
    end;
  apply read_params_nil in H; subst.

Section Runs.

  (** What each call runs: the machine's. *)
  Variable program_of : code -> val -> program res.

  (** A method called on an object. *)
  Definition call (s : sym) (on : val) (args : list val) : program res :=
    Call (Method s) (VList (on :: args)) (fun r => Done r).

  (** A call by one thread, alone, that returned: from a state, what it gave and the state it left. *)
  Definition returned (t : tid) (s : sym) (on : val) (args : list val) (σ : state) (v : val) (σ' : state) : Prop :=
    Machine.reaches program_of unnamed ([Running t (call s on args)], σ) ([Ended t (inr v)], σ').

  (** A state a thread can call from: it holds finitely many threads and objects, nothing has gone wrong in it,
      and the caller is a thread that has been started. *)
  Definition callable (t : tid) (σ : state) : Prop :=
    finite σ /\ s_wrong σ = None /\ exists c i, s_th σ t = Some (Thread c TStarted i).

End Runs.

Section Computes.

  Context {S A R : Type}.
  Variable this_method : method S A R.

  (** What runs each call of the code. *)
  Local Abbreviation program_of := (method_runs this_method).
  (** The reading of the object the method is called on. *)
  Local Abbreviation holds := (method_object this_method).     (* the object, read *)
  (** The readings of the method's parameters. *)
  Local Abbreviation given := (method_arguments this_method).  (* the arguments, read *)
  (** The reading of the method's result. *)
  Local Abbreviation gives := (method_result this_method).     (* the result, read *)
  (** The method's symbol: the definition a call of it names. *)
  Local Abbreviation s := (method_symbol this_method).

  (** The enums whose cases the object, the arguments and the result are read of. *)
  Definition read_enums : list enum := enums holds ++ param_enums given ++ enums gives.

  (** A state a thread can call the method from: one it can call from, in which the cases of those enums are
      made (`Reading.cases_made`): their modules have been initialised. *)
  Definition ready (t : tid) (σ : state) : Prop := callable t σ /\ cased read_enums (s_obj σ).

  (** A state a thread calls the method from, on an object and arguments read as `st` and `a`. *)
  Definition called (t : tid) (σ : state) (on : val) (args : list val) (st : S) (a : A) : Prop :=
    ready t σ /\ read holds (s_obj σ) on = Some st /\ read_params given (s_obj σ) args = Some a.

  (** What a call gave and left, read as `r` and `st'`. *)
  Definition gave (σ' : state) (on v : val) (r : R) (st' : S) : Prop :=
    read gives (s_obj σ') v = Some r /\ read holds (s_obj σ') on = Some st'.

  (** Some call of the method, by a thread alone, on an object and arguments read as `st` and `a`, returned a
      result read as `r` and left the object read as `st'`. *)
  Definition calls (st : S) (a : A) (r : R) (st' : S) : Prop :=
    exists t σ on args v σ',
      called t σ on args st a /\ returned program_of t s on args σ v σ' /\ gave σ' on v r st'.

  (** The method computes `m`: of every object and arguments some call is of, what `m` gives is what one of
      those calls gave and left. *)
  Definition computed (m : S -> A -> R * S) : Prop :=
    forall st a r st', calls st a r st' -> calls st a (fst (m st a)) (snd (m st a)).

  (** A function that gives what one the method computes gives is computed by it. *)
  Lemma computed_ext (m m' : S -> A -> R * S) : (forall st a, m st a = m' st a) -> computed m -> computed m'.
  Proof. intros E H st a r st' Hc. rewrite <- E. exact (H st a r st' Hc). Qed.

  (** ** A function named, and proven to be what the method computes *)

  (** Every call of the method from a readable state ends, with what `model` gives. *)
  Definition models (model : S -> A -> R * S) : Prop :=
    forall t σ on args st a, called t σ on args st a ->
      total program_of t (program_of (Method s) (VList (on :: args))) σ
        (fun r σ' => exists v, r = inr v /\ gave σ' on v (fst (model st a)) (snd (model st a))).

  (** A thread ended leaves the objects as they are. *)
  Lemma terminate_objects (σ : state) t : s_obj (terminate σ t) = s_obj σ.
  Proof. unfold terminate. destruct (s_th σ t); reflexivity. Qed.

  (** Where `models model` holds, a call of the method from a readable state ends (`Total.ends`), with what
      `model` gives. *)
  Lemma models_ends model t σ on args st a :
    models model -> called t σ on args st a ->
    ends program_of t (call s on args) σ
      (fun r σ' => exists v, r = inr v /\ gave σ' on v (fst (model st a)) (snd (model st a))).
  Proof.
    intros Hm Hc. apply ends_call; [reflexivity |]. apply ends_then.
    eapply ends_wand; [exact (Hm _ _ _ _ _ _ Hc (proj1 (proj1 (proj1 Hc)))) |].
    intros r σ' [_ H]. apply ends_done. exact H.
  Qed.

  (** Every typed object and arguments are those of some state a thread can call from, where the enums read
      are well formed (`Reading.enums_ok`). *)
  Lemma some_called (st : S) (a : A) :
    enums_ok read_enums = true -> exists t σ on args, called t σ on args st a.
  Proof.
    intros Hok. destruct (cased_start _ Hok) as (h0 & Hr & Hc).
    destruct (made holds _ st Hr (cased_left _ _ _ Hc)) as (h1 & on & He1 & Hr1 & Hon).
    destruct (params_made given a h1 Hr1
      (cased_extends _ _ _ (cased_left _ _ _ (cased_right _ _ _ Hc)) He1)) as (h2 & args & He & [n Hn] & Hargs).
    exists 0, (State (fun u => if Nat.eqb u 0 then Some (Thread (Method s) TStarted false) else None) h2
      (fun _ => None) None), on, args.
    split; [split |]; [| exact (cased_extends _ _ _ Hc (extends_trans _ _ _ He1 He)) |
      split; cbn; eauto using kept_extends].
    repeat split; cbn; eauto.
    exists (Datatypes.S n). intros r Hle. cbn. destruct r; [lia |]. repeat split. apply Hn. lia.
  Qed.

  (** The function named is one the method computes. *)
  Lemma models_computed (model : S -> A -> R * S) : models model -> computed model.
  Proof.
    intros Hm st a r st' (t & σ & on & args & v & σ' & Hcalled & Hrun & _).
    destruct (ends_all _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled) _ _ Hrun) as (σq & (v' & Ev & Hr & Hs) & ->).
    injection Ev as <-. exists t, σ, on, args, v, (terminate σq t). split; [exact Hcalled |]. split; [exact Hrun |].
    unfold gave. rewrite terminate_objects. split; assumption.
  Qed.

  (** A function the method computes is the one named. *)
  Theorem computed_model (model m : S -> A -> R * S) :
    models model -> computed m -> enums_ok read_enums = true -> forall st a, m st a = model st a.
  Proof.
    intros Hm Hc Hok st a. destruct (some_called st a Hok) as (t & σ & on & args & Hcalled).
    destruct (ends_some _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled)) as (r & σq & (v & -> & Hr & Hs) & Hrun).
    assert (calls st a (fst (model st a)) (snd (model st a))) as Hone.
    { exists t, σ, on, args, v, (terminate σq t). unfold gave. rewrite terminate_objects. auto. }
    destruct (Hc _ _ _ _ Hone) as (t' & σ1 & on1 & args1 & v1 & σ1' & Hcalled1 & Hrun1 & Hr1 & Hs1).
    destruct (ends_all _ _ _ _ _ (models_ends _ _ _ _ _ _ _ Hm Hcalled1) _ _ Hrun1)
      as (σq1 & (v' & Ev & Hr' & Hs') & ->).
    injection Ev as <-. rewrite terminate_objects in Hr1, Hs1.
    rewrite Hr1 in Hr'. rewrite Hs1 in Hs'. injection Hr' as Er. injection Hs' as Es.
    destruct (m st a), (model st a). cbn in Er, Es. congruence.
  Qed.

  (** ** A contract, proven of every call

      The other way to a claim: no function is named. What is asked of the method is said of its calls, a
      precondition on the object and the arguments as read and a postcondition on the result and the object
      after, and proven of the code as it runs. *)

  (** Every call of the method from a readable state that meets `requires` ends, with a result and an object
      after it that meet `ensures`. *)
  Definition meets (requires : S -> A -> Prop) (ensures : S -> A -> R -> S -> Prop) : Prop :=
    forall t σ on args st a, called t σ on args st a -> requires st a ->
      total program_of t (program_of (Method s) (VList (on :: args))) σ
        (fun r σ' => exists v x st', r = inr v /\ gave σ' on v x st' /\ ensures st a x st').

  (** What a function the method computes gives meets the contract the method's calls meet. *)
  Theorem computed_meets (requires : S -> A -> Prop) (ensures : S -> A -> R -> S -> Prop) (m : S -> A -> R * S) :
    meets requires ensures -> computed m -> enums_ok read_enums = true ->
    forall st a, requires st a -> ensures st a (fst (m st a)) (snd (m st a)).
  Proof.
    intros Hm Hc Hok st a Hpre. destruct (some_called st a Hok) as (t & σ & on & args & Hcalled).
    assert (forall t σ on args, called t σ on args st a -> ends program_of t (call s on args) σ
      (fun r σ' => exists v x st', r = inr v /\ gave σ' on v x st' /\ ensures st a x st')) as Hends.
    { intros t1 σ1 on1 args1 Hc1. apply ends_call; [reflexivity |]. apply ends_then.
      eapply ends_wand; [exact (Hm _ _ _ _ _ _ Hc1 Hpre (proj1 (proj1 (proj1 Hc1)))) |].
      intros r σ' [_ H]. apply ends_done. exact H. }
    destruct (ends_some _ _ _ _ _ (Hends _ _ _ _ Hcalled)) as (r & σq & (v & x & st' & -> & [Hr Hs] & _) & Hrun).
    assert (calls st a x st') as Hone.
    { exists t, σ, on, args, v, (terminate σq t). unfold gave. rewrite terminate_objects. auto. }
    destruct (Hc _ _ _ _ Hone) as (t' & σ1 & on1 & args1 & v1 & σ1' & Hcalled1 & Hrun1 & Hr1 & Hs1).
    destruct (ends_all _ _ _ _ _ (Hends _ _ _ _ Hcalled1) _ _ Hrun1)
      as (σq1 & (v' & x' & st'' & Ev & [Hr' Hs'] & Hpost) & ->).
    injection Ev as <-. rewrite terminate_objects in Hr1, Hs1.
    rewrite Hr1 in Hr'. rewrite Hs1 in Hs'. injection Hr' as <-. injection Hs' as <-. exact Hpost.
  Qed.

  (** ** A call among others

      Other callers act between the steps of a call: the calls named steps (`is_step`) that it makes, or that
      it is. Its runs are those of `Among.among`. What a run tells is read as typed values: the result, the
      object after, and for each step the object as the call had it, as the others left it and as the step
      left it. *)

  Variable is_step : code -> bool.

  (** The fields assigned once, by their object's initialiser (a `val`): by class and name. *)
  Variable fixed : string -> string -> bool.

  (** Every object is still there, of its class, and holds in each such field what it held. *)
  Definition persists (h h1 : heap) : Prop :=
    forall r cls fields, h r = Some (cls, fields) ->
      exists fields1, h1 r = Some (cls, fields1) /\
        forall name v, fixed cls name = true -> plain fields name = Some v -> plain fields1 name = Some v.

  (** A field assigned once, of an object that persists, holds what it held. *)
  Lemma persists_plain (h h1 : heap) r cls cls1 fields fields1 name v v1 :
    persists h h1 -> h r = Some (cls, fields) -> h1 r = Some (cls1, fields1) -> fixed cls name = true ->
    plain fields name = Some v -> plain fields1 name = Some v1 -> v1 = v.
  Proof.
    intros Hk Hr Hr1 Hf Hp Hp1. destruct (Hk r cls fields Hr) as (fs & E & Hsame). rewrite E in Hr1.
    injection Hr1 as _ <-. rewrite (Hsame name v Hf Hp) in Hp1. injection Hp1 as <-. reflexivity.
  Qed.

  (** What a run among others is read as: the result and the object after; its steps, each from the object
      it was taken on to the object it left; the others' moves, each from the object the call had come to. *)
  Definition among_run : Type := ((R * S) * (list (S * S) * list (S * S)))%type.

  (** The steps of a run, read on the object: `ss` has each step, from the object as the others left it to the
      object as the step left it; `os` has each of the others' moves, from the object as the call had it. *)
  Inductive seen (on : val) : list event -> list (S * S) -> list (S * S) -> Prop :=
    | seen_none : seen on [] [] []
    | seen_step σ σ1 σ2 st st1 st2 es ss os :
        read holds (s_obj σ) on = Some st -> read holds (s_obj σ1) on = Some st1 ->
        read holds (s_obj σ2) on = Some st2 -> seen on es ss os ->
        seen on (Step σ σ1 σ2 :: es) ((st1, st2) :: ss) ((st, st1) :: os).

  (** What the others leave: a state the thread can go on from, in which every object persists, the arguments
      are read as they were and the object is read. *)
  Definition left_by (t : tid) (on : val) (args : list val) (a : A) (e : event) : Prop :=
    match e with
    | Step σ σ1 _ =>
        ready t σ1 /\ persists (s_obj σ) (s_obj σ1) /\ read_params given (s_obj σ1) args = Some a /\
        exists st1, read holds (s_obj σ1) on = Some st1
    end.

  (** Every run of the method among others, on an object and arguments read as `st` and `a`, returns a result,
      is read, and what it is read as meets `B`. *)
  Definition among_all (st : S) (a : A) (B : among_run -> Prop) : Prop :=
    forall t σ on args r σ' es, called t σ on args st a ->
      among program_of t is_step (call s on args) σ r σ' es ->
      Forall (left_by t on args a) es ->
      exists v res st' ss os, r = inr v /\ gave σ' on v res st' /\ seen on es ss os /\ B ((res, st'), (ss, os)).

  (** Where every run among others meets `B`, and what meets `B` meets `B'`, every run meets `B'`. *)
  Lemma among_all_wand (st : S) (a : A) (B B' : among_run -> Prop) :
    among_all st a B -> (forall x, B x -> B' x) -> among_all st a B'.
  Proof.
    intros H HB t σ on args r σ' es Hc Hrun Hleft.
    destruct (H t σ on args r σ' es Hc Hrun Hleft) as (v & res & st' & ss & os & Hr & Hg & Hs & Hb).
    exists v, res, st', ss, os. auto.
  Qed.

  (** Of a method that is itself the step. The others move once, before it, and it runs whole: where a function
      is proven to be what the method computes (`models`), the run is what that function gives of the object
      as the others left it. *)
  Theorem among_one (model : S -> A -> R * S) (st : S) (a : A) (B : among_run -> Prop) :
    is_step (Method s) = true -> models model ->
    (forall st1, B (model st1 a, ([(st1, snd (model st1 a))], [(st, st1)]))) -> among_all st a B.
  Proof.
    intros Hs Hm HB t σ on args r σ' es Hc Hrun Hleft.
    apply among_inv in Hrun. cbn in Hrun. rewrite Hs in Hrun.
    destruct Hrun as (σ1 & v & σ2 & es' & Hret & Hrest & ->).
    apply among_inv in Hrest. destruct Hrest as (-> & -> & ->).
    inversion Hleft as [| e l Hh _]; subst. destruct Hh as (Hcall & _ & Hp & st1 & Hst1).
    assert (called t σ1 on args st1 a) as Hc1 by (repeat split; assumption || apply Hcall).
    destruct (ends_returns _ _ _ _ _ (Hm _ _ _ _ _ _ Hc1 (proj1 (proj1 Hcall))) _ _ Hret)
      as (_ & w & -> & Hres & Hafter).
    specialize (HB st1). destruct (model st1 a) as [res st2]. cbn [fst snd] in *.
    exists w, res, st2, [(st1, st2)], [(st, st1)]. split; [reflexivity |]. split; [split; assumption |].
    split; [| exact HB]. constructor; [apply Hc | exact Hst1 | exact Hafter | constructor].
  Qed.

  (** *** By rely and guarantee

      What is relied on of the others and guaranteed of each step, over typed values. *)

  (** What is relied on of a move of the others, from `σ` to `σ1`: what the others leave (`left_by`), and the
      object, read, goes as `Rt` says. *)
  Definition relies (t : tid) (on : val) (args : list val) (a : A) (Rt : S -> S -> Prop) : state -> state -> Prop :=
    fun σ σ1 =>
      ready t σ1 /\ persists (s_obj σ) (s_obj σ1) /\ read_params given (s_obj σ1) args = Some a /\
      exists st1, read holds (s_obj σ1) on = Some st1 /\
        forall st, read holds (s_obj σ) on = Some st -> Rt st st1.

  (** What is guaranteed of a step: the object is read as the call had it, as the others left it and as the step
      left it, and the step takes it as `Gt` says. *)
  Definition guarantees (on : val) (Gt : S -> S -> Prop) : state -> state -> state -> Prop :=
    fun σ σ1 σ2 =>
      exists st st1 st2, read holds (s_obj σ) on = Some st /\ read holds (s_obj σ1) on = Some st1 /\
        read holds (s_obj σ2) on = Some st2 /\ Gt st1 st2.

  (** What the others leave at each step is what is relied on of them, where nothing is asked of how the object
      goes. *)
  Lemma left_relied t on args a es :
    Forall (left_by t on args a) es -> Forall (relied (relies t on args a (fun _ _ => True))) es.
  Proof.
    apply Forall_impl. intros [σ σ1 σ2] (Hc & Hk & Hp & st1 & Hst1). cbn. unfold relies. eauto 8.
  Qed.

  (** Steps each guaranteed, where nothing is asked of how the object goes, are read on the object. *)
  Lemma seen_some on es :
    Forall (guaranteed (guarantees on (fun _ _ => True))) es -> exists ss os, seen on es ss os.
  Proof.
    induction 1 as [| [σ σ1 σ2] es (st & st1 & st2 & H0 & H1 & H2 & _) _ (ss & os & IH)].
    - exists [], []. constructor.
    - exists ((st1, st2) :: ss), ((st, st1) :: os). constructor; assumption.
  Qed.

  (** Where each of the others' moves, as read, goes as `Rt` says, each is one relied on with `Rt`. *)
  Lemma seen_relied t on args a (Rt : S -> S -> Prop) es ss os :
    seen on es ss os -> Forall (left_by t on args a) es -> (forall m, In m os -> Rt (fst m) (snd m)) ->
    Forall (relied (relies t on args a Rt)) es.
  Proof.
    induction 1 as [| σ σ1 σ2 st st1 st2 es ss os H0 H1 H2 Hs IH]; intros Hl HR; [constructor |].
    inversion Hl as [| e l Hh Hl']; subst. destruct Hh as (Hc & Hk & Hp & _). constructor.
    - cbn. split; [exact Hc |]. split; [exact Hk |]. split; [exact Hp |]. exists st1. split; [exact H1 |].
      intros st' E. rewrite H0 in E. injection E as <-. exact (HR (st, st1) (or_introl eq_refl)).
    - apply IH; [exact Hl' |]. intros m Hm. apply HR. right. exact Hm.
  Qed.

  (** Where each step is one guaranteed with `Gt`, each step, as read, goes as `Gt` says. *)
  Lemma seen_guaranteed on (Gt : S -> S -> Prop) es ss os :
    seen on es ss os -> Forall (guaranteed (guarantees on Gt)) es -> forall m, In m ss -> Gt (fst m) (snd m).
  Proof.
    induction 1 as [| σ σ1 σ2 st st1 st2 es ss os H0 H1 H2 Hs IH]; intros Hg m Hm; [destruct Hm |].
    inversion Hg as [| e l Hh Hg']; subst. destruct Hh as (st' & st1' & st2' & _ & E1 & E2 & HG).
    destruct Hm as [<- | Hm]; [| exact (IH Hg' m Hm)].
    rewrite H1 in E1. rewrite H2 in E2. injection E1 as <-. injection E2 as <-. exact HG.
  Qed.

  (** Of a method that is not itself a step, among others that move as relied on: where what the method runs
      ends from a state with room, with what meets `Q`, a call of it ends so, in a state with room. *)
  Lemma among_ends RR G t σ on args (Q : Machine.res code obj -> state -> Prop) :
    is_step (Method s) = false ->
    total program_of t (others := stepping is_step RR G) (program_of (Method s) (VList (on :: args))) σ Q ->
    finite σ ->
    ends program_of t (others := stepping is_step RR G) (call s on args) σ (fun r σ' => finite σ' /\ Q r σ').
  Proof.
    intros Hn H F. apply ends_call; [exact Hn |]. apply ends_then. eapply ends_wand; [exact (H F) |].
    intros r σ' HQ. apply ends_done. exact HQ.
  Qed.

  (** Of a method that is not itself a step. Where each step is guaranteed whenever the others' moves are
      relied on, in every run in which each of the others' moves is one relied on, each step is one
      guaranteed. The method is gone through twice: once relying on nothing, for the run to be read; once
      relying on `Rt`, for the steps. *)
  Theorem among_rg (st : S) (a : A) (Rt Gt : S -> S -> Prop) :
    is_step (Method s) = false ->
    (forall t σ on args, called t σ on args st a ->
       total program_of t
         (others := stepping is_step (relies t on args a (fun _ _ => True)) (guarantees on (fun _ _ => True)))
         (program_of (Method s) (VList (on :: args))) σ
         (fun r σ' => exists v res st', r = inr v /\ gave σ' on v res st')) ->
    (forall t σ on args, called t σ on args st a ->
       total program_of t (others := stepping is_step (relies t on args a Rt) (guarantees on Gt))
         (program_of (Method s) (VList (on :: args))) σ (fun _ _ => True)) ->
    among_all st a (fun x =>
      (forall m, In m (snd (snd x)) -> Rt (fst m) (snd m)) -> forall m, In m (fst (snd x)) -> Gt (fst m) (snd m)).
  Proof.
    intros Hn H1 H2 t σ on args r σ' es Hc Hrun Hleft. pose proof (proj1 (proj1 (proj1 Hc))) as F.
    destruct (ends_among _ _ _ _ _ _ _ _ (among_ends _ _ _ _ _ _ _ Hn (H1 t σ on args Hc) F) _ _ _ Hrun
      (left_relied _ _ _ _ _ Hleft))
      as [Hg (_ & v & res & st' & -> & Hgave)].
    destruct (seen_some _ _ Hg) as (ss & os & Hseen).
    exists v, res, st', ss, os. split; [reflexivity |]. split; [exact Hgave |]. split; [exact Hseen |].
    cbn [fst snd]. intros HR.
    destruct (ends_among _ _ _ _ _ _ _ _ (among_ends _ _ _ _ _ _ _ Hn (H2 t σ on args Hc) F) _ _ _ Hrun
      (seen_relied _ _ _ _ _ _ _ _ Hseen Hleft HR)) as [Hg2 _].
    exact (seen_guaranteed _ _ _ _ _ Hseen Hg2).
  Qed.

End Computes.

(** The fields of the classes read that are assigned once, by their object's initialiser: each `val` (the
    Scala Language Specification, 4.1). *)
Definition vals (T : table) (cls name : string) : bool :=
  match named T cls name with Some (ValDef _ flags _ _) => negb (flagged "Mutable" flags) | _ => false end.

(** The calls that run one of the methods named, each a method of a class read: a call by the method's name, or
    by the name of one it overrides. *)
Definition calls_of (T : table) (ms : list sym) (c : code) : bool :=
  match c with
  | Method s =>
      existsb (fun m => match m with
        | Member cls _ _ => match impl T cls s with Some d => sym_eqb (def_sym d) m | None => false end
        | _ => false
        end) ms
  | _ => false
  end.

(** ** A member replaced by the function a lemma says the code computes

    A statement of the theory as a whole (an example, a condition shown possible) binds each member a method
    computes as a function, with what computes it. A model lemma says which function that is: for the member
    and for each member its method calls, each taken to be computed by its method, what the member gives of
    every object and arguments. *)

Require FrFlow.Base.

(** The member a model lemma is of, bound in the goal with what computes it, replaced by the function the lemma
    gives. The lemma's functions are found among what the goal binds; where the lemma is given the functions of
    the members its method calls, it is used before theirs. *)
Ltac modelled_by lemma :=
  let E := fresh "E" in
  pose proof lemma as E;
  repeat lazymatch type of E with
    | computed _ _ -> _ => fail
    | forall x : ?A, _ => let e := open_constr:(_ : A) in specialize (E e)
    end;
  repeat lazymatch type of E with
    | computed _ _ -> _ => specialize (E ltac:(eassumption))
    end;
  let Ef := fresh "E" in
  lazymatch type of E with
  | forall s a b c d, ?f s a b c d = _ =>
      assert (Ef := functional_extensionality _ _ (fun s => functional_extensionality _ _ (fun a =>
        functional_extensionality _ _ (fun b => functional_extensionality _ _ (fun c =>
        functional_extensionality _ _ (E s a b c))))))
  | forall s a b c, ?f s a b c = _ =>
      assert (Ef := functional_extensionality _ _ (fun s => functional_extensionality _ _ (fun a =>
        functional_extensionality _ _ (fun b => functional_extensionality _ _ (E s a b)))))
  | forall s a b, ?f s a b = _ =>
      assert (Ef := functional_extensionality _ _ (fun s => functional_extensionality _ _ (fun a =>
        functional_extensionality _ _ (E s a))))
  | forall s a, ?f s a = _ =>
      assert (Ef := functional_extensionality _ _ (fun s => functional_extensionality _ _ (E s)))
  | forall s, ?f s = _ => assert (Ef := functional_extensionality _ _ E)
  | _ => fail "the lemma does not say, of a member the statement binds, what it gives of every object and arguments"
  end;
  clear E; lazymatch type of Ef with ?f = _ => subst f end.

(** A statement of members the code computes: what it binds taken, each member replaced as `models` says (one
    `modelled_by` after another), and what computes each taken no further. A tactic with a name, not a notation:
    a generated file loads this library and does not import it. *)
Ltac frflow_modelled models :=
  lazymatch goal with
  | |- ?g => let f := Base.frflow_head g in tryif Base.frflow_is_def f then cbv beta delta [f] else idtac
  end;
  intros; models; repeat match goal with H : computed _ _ |- _ => clear H end; cbv beta.
