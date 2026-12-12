(** A call of the code from one moment to a later one.

    `conforms` gives, for a call of the code, the stage it is at before each moment (`follows`). Here that is
    said as a relation between moments (`steps`): the call goes from a stage to a later one by its own events,
    each the event of what its program does next (`takes_read`, `takes_outside`, `takes_method_call`, …), other
    events leaving it where it is. `method_steps` and `function_steps` say it of a call in an execution of the
    code. The rules a proof of a claim uses are built on these (`FrFlow.Rules.Meets`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii Lia Classical_Prop ProofIrrelevanceFacts.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Equal FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside FrFlow.Code.Conforms.
Require Export FrFlow.Code.Classes.
Require FrFlow.Scala.Jdk FrFlow.Code.Anf.
Require Export FrFlow.Rules.WalkBasics.
Import ListNotations.
Open Scope string_scope.
Set Implicit Arguments.

Section Walk.

  Variable T : table.
  Variable known : classes.
  Variable N : naming.
  Variable history : Z -> Event.

  (** `Conforms.takes` of this code: one event of a call takes it from a stage to the next. *)
  Abbreviation takes := (takes T known N).
  (** `Conforms.settles` of this code: what a program does next, past what makes no event. *)
  Abbreviation settles := (settles known).
  (** `Conforms.follows` of this code in this execution: the call made at a moment runs a program. *)
  Abbreviation follows := (follows T known N history).

  (** ** What a program does next *)

  (** A program that is at an operation does that operation next. *)
  Lemma settles_perform X (o : Machine.op code obj X) k q : settles (Perform o k) q -> q = Perform o k.
  Proof. intros H. inversion H. reflexivity. Qed.

  (** A program that has its result does nothing next but give it. *)
  Lemma settles_done (x : res) q : settles (Done x) q -> q = Done x.
  Proof. intros H. inversion H. reflexivity. Qed.

  (** A call that no step with no event runs: neither an initialiser, nor an argument evaluated where it
      stands. *)
  Definition waits_to_be_called (c : code) (arg : val) : Prop :=
    match c, arg with Init _, _ => False | Thunk _ _, VList [] => False | _, _ => True end.

  (** A program that is at a call that waits to be called makes that call next. *)
  Lemma settles_call c arg (k : res -> program res) q :
    waits_to_be_called c arg -> settles (Call c arg k) q -> q = Call c arg k.
  Proof. intros Hc H. inversion H; subst; [reflexivity | contradiction | contradiction]. Qed.

  (** A function applied as a call is one. *)
  Lemma applied_call c arg : applied c arg -> waits_to_be_called c arg.
  Proof.
    unfold waits_to_be_called. destruct c; try exact (fun _ => I); try (intros []); intros Hc.
    destruct arg as [| | | | | | vs]; try exact I. destruct vs; [exact Hc | exact I].
  Qed.

  (** Two programs at an operation that are the same program: the same operation, and the same rest. *)
  Lemma perform_same X (o o' : Machine.op code obj X) (k k' : X -> program res) :
    Perform o k = Perform o' k' -> o = o' /\ k = k'.
  Proof.
    intros H. injection H. intros Hk Ho.
    apply Dependent.EqdepTheory.inj_pair2 in Ho. apply Dependent.EqdepTheory.inj_pair2 in Hk. auto.
  Qed.

  (** ** The event of each operation *)

  (** A call that has ended takes no event. *)
  Lemma takes_ended a i w e st : takes a i w e Ended st -> False.
  Proof. intros H. inversion H. Qed.

  (** A call that waits takes the response of the call it waits for: what it gives is of the type expected,
      and the call runs on with it. *)
  Lemma takes_waiting a i w e called typed k st :
    takes a i w e (Waiting called typed k) st ->
    exists r spawns x, e = Event_Respond a called r spawns /\ gives N r x /\ typed x /\ st = Running (k x).
  Proof. intros H. inversion H; subst. eauto 8. Qed.

  (** Each way a running call takes an event. *)
  Lemma takes_running a i w e p st :
    takes a i w e (Running p) st ->
    (exists X (o : Machine.op code obj X) k x,
       settles p (Perform o k) /\ op_event T known N a i o x e /\ st = Running (k x)) \/
    (exists m args k ys, settles p (Perform (ExtCall 0 m args) k) /\ Forall2 (names N) ys args /\
       e = Event_Invoke a (Some i) (Invocation_mk m ys) /\ st = Waiting w (returns known m) k) \/
    (exists m args k ys r spawns x, settles p (Perform (ExtCall 0 m args) k) /\ Forall2 (names N) ys args /\
       e = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ gives N r x /\ returns known m x /\
       st = Running (k x)) \/
    (exists s on args k ys, settles p (Call (Method s) (VList (on :: args)) k) /\
       Forall2 (names N) ys (receiver on ++ args) /\
       e = Event_Invoke a (Some i) (Invocation_mk (label_of s) ys) /\
       st = Waiting w (returns known (label_of s)) k) \/
    (exists c arg k m y ys, settles p (Call c arg k) /\ applied c arg /\ called_as c arg m /\
       names N y (VCode c) /\ Forall2 (names N) ys (arguments arg) /\
       e = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) /\ st = Waiting w (fun _ => True) k) \/
    (exists x r, settles p (Done x) /\ e = Event_Respond a i r [] /\ gives N r x /\ st = Ended) \/
    (exists X (o : Machine.op code obj X) k, settles p (Perform o k) /\ unsaid o /\ st = Lost).
  Proof.
    intros H. inversion H; subst.
    - left. eauto 10.
    - right; left. eauto 10.
    - right; right; left. eauto 15.
    - right; right; right; left. eauto 10.
    - right; right; right; right; left. eauto 15.
    - right; right; right; right; right; left. eauto 10.
    - right; right; right; right; right; right. eauto 10.
  Qed.

  (** A call whose program has its result takes its own response, which is that result, and has ended. *)
  Lemma takes_done a i w e (x : res) st :
    takes a i w e (Running (Done x)) st -> exists r, e = Event_Respond a i r [] /\ gives N r x /\ st = Ended.
  Proof.
    intros H. apply takes_running in H as
      [(X & o & k & x0 & Hs & _) | [(m & args & k & ys & Hs & _) | [(m & args & k & ys & r & sp & x0 & Hs & _) |
      [(s & on & args & k & ys & Hs & _) | [(c & arg & k & m & y & ys & Hs & _) | [(x0 & r & Hs & He & Hg & ->) |
      (X & o & k & Hs & _)]]]]]]; apply settles_done in Hs; try discriminate Hs.
    injection Hs. intros ->. eauto.
  Qed.

  (** A call at a call of what is outside the code takes that call's event: the call made, and it waits for
      the response; or the call made and responded to at once, and it runs on with what the response gives. *)
  Lemma takes_outside a i w e m args (k : res -> program res) st :
    takes a i w e (Running (Perform (ExtCall 0 m args) k)) st ->
    exists ys, Forall2 (names N) ys args /\
      ((e = Event_Invoke a (Some i) (Invocation_mk m ys) /\ st = Waiting w (returns known m) k) \/
       (exists r spawns x, e = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ gives N r x /\
          returns known m x /\ st = Running (k x))).
  Proof.
    intros H. apply takes_running in H as
      [(X & o & k0 & x0 & Hs & Hop & _) | [(m0 & args0 & k0 & ys & Hs & Hn & -> & ->) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & Hn & -> & Hg & Hr & ->) |
      [(s & on & args0 & k0 & ys & Hs & _) | [(c & arg & k0 & m0 & y & ys & Hs & _) | [(x0 & r & Hs & _) |
      (X & o & k0 & Hs & Hu & _)]]]]]]; apply settles_perform in Hs; try discriminate Hs.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply perform_same in Hs as [Ho _]. subst o. exact Hop.
    - apply perform_same in Hs as [Ho ->]. injection Ho. intros -> ->. eauto 8.
    - apply perform_same in Hs as [Ho ->]. injection Ho. intros -> ->. eauto 12.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply perform_same in Hs as [Ho _]. subst o. exact Hu.
  Qed.

  (** An operation on an object of the code: the event it is. *)
  Lemma takes_op_of a i w e X (o : Machine.op code obj X) (k : X -> program res) st :
    ~ outside_call o -> ~ unsaid o ->
    takes a i w e (Running (Perform o k)) st -> exists x, op_event T known N a i o x e /\ st = Running (k x).
  Proof.
    intros Hext Hsaid H. apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & Hop & ->) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s & on & args0 & k0 & ys & Hs & _) | [(c & arg & k0 & m0 & y & ys & Hs & _) | [(x0 & r & Hs & _) |
      (X0 & o0 & k0 & Hs & Hu & _)]]]]]]; apply settles_perform in Hs; try discriminate Hs.
    - injection Hs. intros _ _ HX. subst X0. apply perform_same in Hs as [Ho Hk]. subst o0 k0. eauto.
    - exfalso. injection Hs. intros _ _ HX. subst X. apply perform_same in Hs as [Ho _]. subst o. exact (Hext I).
    - exfalso. injection Hs. intros _ _ HX. subst X. apply perform_same in Hs as [Ho _]. subst o. exact (Hext I).
    - exfalso. injection Hs. intros _ _ HX. subst X0. apply perform_same in Hs as [Ho _]. subst o0. exact (Hsaid Hu).
  Qed.

  (** A call at a field read takes the event of the read: of the object at the place, of the field, a value of
      the field's type; the call runs on with the value. *)
  Lemma takes_read a i w e r f (k : exn + val -> program res) st :
    takes a i w e (Running (Perform (ObjGet r f) k)) st ->
    exists v y yo, at_place N yo r /\ names N y v /\ field_typed T known (class_at N r) f v /\
      e = Event_Read a (Some i) yo (field_label T (class_at N r) f) y /\ st = Running (k (inr v)).
  Proof.
    intros H. apply takes_op_of in H as (x & (v & y & yo & -> & H) & ->);
      [| intros [] | intros []].
    destruct H as (? & ? & ? & ?). eauto 10.
  Qed.

  (** A call at a call of a method takes the event of that call made, on what it is called on and its
      arguments, and waits for its response. *)
  Lemma takes_method_call a i w e s on args (k : res -> program res) st :
    takes a i w e (Running (Call (Method s) (VList (on :: args)) k)) st ->
    exists ys, Forall2 (names N) ys (receiver on ++ args) /\
      e = Event_Invoke a (Some i) (Invocation_mk (label_of s) ys) /\
       st = Waiting w (returns known (label_of s)) k.
  Proof.
    intros H. apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & _) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s0 & on0 & args0 & k0 & ys & Hs & Hn & -> & ->) | [(c & arg & k0 & m0 & y & ys & Hs & Hc & _) |
      [(x0 & r & Hs & _) | (X0 & o0 & k0 & Hs & _)]]]]]]; (apply settles_call in Hs; [| exact I]); try discriminate Hs.
    - injection Hs. intros. subst. eauto.
    - exfalso. injection Hs. intros. subst. exact Hc.
  Qed.

  (** A call at a function applied takes the event of the function's call made, by the method it is called by,
      and waits for its response. *)
  Lemma takes_function_call a i w e c arg (k : res -> program res) st :
    applied c arg ->
    takes a i w e (Running (Call c arg k)) st ->
    exists m y ys, called_as c arg m /\ names N y (VCode c) /\ Forall2 (names N) ys (arguments arg) /\
      e = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) /\ st = Waiting w (fun _ => True) k.
  Proof using T N.
    intros Hc H. pose proof (applied_call c arg Hc) as Hi.
    apply takes_running in H as
      [(X0 & o0 & k0 & x0 & Hs & _) | [(m0 & args0 & k0 & ys & Hs & _) |
      [(m0 & args0 & k0 & ys & r & sp & x0 & Hs & _) |
      [(s0 & on0 & args0 & k0 & ys & Hs & _) | [(c0 & arg0 & k0 & m0 & y & ys & Hs & _ & Ha & Hy & Hys & -> & ->) |
      [(x0 & r & Hs & _) | (X0 & o0 & k0 & Hs & _)]]]]]]; (apply settles_call in Hs; [| exact Hi]); try discriminate Hs.
    - exfalso. injection Hs. intros. subst. exact Hc.
    - injection Hs. intros. subst. eauto 10.
  Qed.

  (** ** A call from one moment to a later one *)

  (** The call made at `i` by `a`, at the stage `st0` before the moment `w0`, is at `st` before `w`. *)
  Inductive steps (a : Value) (i : Z) : Z -> stage -> Z -> stage -> Prop :=
    | steps_here w st : steps a i w st w st
    | steps_other w0 st0 w st :
        ~ its st0 a i (history w0) -> steps a i (w0 + 1) st0 w st -> steps a i w0 st0 w st
    | steps_own w0 st0 st1 w st :
        its st0 a i (history w0) -> takes a i w0 (history w0) st0 st1 -> steps a i (w0 + 1) st1 w st ->
        steps a i w0 st0 w st.

  (** A call goes from a moment to that moment or a later one. *)
  Lemma steps_later a i w0 st0 w st : steps a i w0 st0 w st -> w0 <= w.
  Proof. induction 1; lia. Qed.

  (** One moment more: an event at `w` that is not the call's leaves it at its stage before `w + 1`; one that
      is the call's takes it to the next stage. *)
  Lemma steps_more a i w0 st0 w st :
    steps a i w0 st0 w st ->
    (~ its st a i (history w) -> steps a i w0 st0 (w + 1) st) /\
    (forall st', its st a i (history w) -> takes a i w (history w) st st' -> steps a i w0 st0 (w + 1) st').
  Proof.
    induction 1 as [w st | w0 st0 w st Hn _ [IH1 IH2] | w0 st0 st1 w st Hi Ht _ [IH1 IH2]].
    - split; [intros Hn | intros st' Hi Ht].
      + apply steps_other; [exact Hn | apply steps_here].
      + eapply steps_own; [exact Hi | exact Ht | apply steps_here].
    - split; [intros Hn' | intros st' Hi Ht]; apply steps_other; auto.
    - split; [intros Hn' | intros st' Hi' Ht']; eapply steps_own; eauto.
  Qed.

  (** What `follows` gives: the call's stages, each reached from its start, and the step of each event of its
      own. *)
  Lemma follows_steps a i p :
    follows a i p -> exists at_ : Z -> stage,
      (forall w, direct a i (history w) -> i < w) /\
      (forall w, i < w -> steps a i (i + 1) (Running p) w (at_ w)) /\
      (forall w, i < w -> its (at_ w) a i (history w) -> takes a i w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros (Hbefore & _ & at_ & H0 & H). exists at_. split; [| split; [| intros w Hw; apply (H w Hw)]].
    { intros w Hd. destruct (Z_lt_le_dec i w) as [Hlt | Hle]; [exact Hlt | destruct (Hbefore w Hle Hd)]. }
    assert (forall n : nat, steps a i (i + 1) (Running p) (i + 1 + Z.of_nat n) (at_ (i + 1 + Z.of_nat n))) as Hn.
    { induction n as [| n IH].
      - replace (i + 1 + Z.of_nat 0) with (i + 1) by lia. rewrite H0. apply steps_here.
      - replace (i + 1 + Z.of_nat (S n)) with (i + 1 + Z.of_nat n + 1) by lia.
        destruct (H (i + 1 + Z.of_nat n) ltac:(lia)) as [Hown Hother].
        destruct (classic (its (at_ (i + 1 + Z.of_nat n)) a i (history (i + 1 + Z.of_nat n)))) as [Hi | Hi].
        + apply (proj2 (steps_more IH) _ Hi (Hown Hi)).
        + rewrite (Hother Hi). apply (proj1 (steps_more IH) Hi). }
    intros w Hw. specialize (Hn (Z.to_nat (w - (i + 1)))).
    replace (i + 1 + Z.of_nat (Z.to_nat (w - (i + 1)))) with w in Hn by lia. exact Hn.
  Qed.

  (** The call's next event of its own, if it has one before `w`. *)
  Lemma steps_next a i w0 st0 w st :
    steps a i w0 st0 w st ->
    (st = st0 /\ forall v, w0 <= v < w -> ~ its st0 a i (history v)) \/
    exists w1 st1, w0 <= w1 < w /\ (forall v, w0 <= v < w1 -> ~ its st0 a i (history v)) /\
      its st0 a i (history w1) /\ takes a i w1 (history w1) st0 st1 /\ steps a i (w1 + 1) st1 w st.
  Proof.
    induction 1 as [w st | w0 st0 w st Hn Hs IH | w0 st0 st1 w st Hi Ht Hs _].
    - left. split; [reflexivity | intros v Hv; lia].
    - destruct IH as [[-> Hq] | (w1 & st1 & Hw & Hq & Hi & Ht & Hrest)].
      + left. split; [reflexivity |]. intros v Hv. destruct (Z.eq_dec v w0) as [-> | Hne]; [exact Hn | apply Hq; lia].
      + right. exists w1, st1. repeat split; try lia; auto.
        intros v Hv. destruct (Z.eq_dec v w0) as [-> | Hne]; [exact Hn | apply Hq; lia].
    - right. exists w0, st1. pose proof (steps_later Hs). repeat split; try lia; auto.
  Qed.

  (** No event of the call's own from `w0` to `w`. *)
  Definition quiet (a : Value) (i w0 w : Z) : Prop := forall v, w0 <= v < w -> ~ direct a i (history v).

  (** No response to the call made at `called` from `w0` to `w`. *)
  Definition unanswered (a : Value) (called w0 w : Z) : Prop :=
    forall v r spawns, w0 <= v < w -> history v <> Event_Respond a called r spawns.

  (** A running call from `w0` to `w`: it makes no event and runs the same program, or it makes a first event,
      which takes it to a stage it goes on from. *)
  Lemma steps_running a i w0 p w st :
    steps a i w0 (Running p) w st ->
    (st = Running p /\ quiet a i w0 w) \/
    exists w1 st1, w0 <= w1 < w /\ quiet a i w0 w1 /\ direct a i (history w1) /\
      takes a i w1 (history w1) (Running p) st1 /\ steps a i (w1 + 1) st1 w st.
  Proof.
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & Hw & Hq & [Hi | []] & Ht & H)].
    - left. split; [reflexivity |]. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
    - right. exists w1, st1. repeat split; try lia; auto. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
  Qed.

  (** A waiting call from `w0` to `w`: it makes no event, has no response and still waits; or the response
      comes, of the type expected, and the call runs on with what it gives. *)
  Lemma steps_waiting a i w0 called typed k w st :
    steps a i w0 (Waiting called typed k) w st ->
    (st = Waiting called typed k /\ quiet a i w0 w /\ unanswered a called w0 w) \/
    exists w1 r spawns x, w0 <= w1 < w /\ quiet a i w0 w1 /\ unanswered a called w0 w1 /\
      history w1 = Event_Respond a called r spawns /\ gives N r x /\ typed x /\
      steps a i (w1 + 1) (Running (k x)) w st.
  Proof.
    assert (forall w', (forall v, w0 <= v < w' -> ~ its (Waiting called typed k) a i (history v)) ->
      quiet a i w0 w' /\ unanswered a called w0 w') as Hquiet.
    { intros w' Hq. split.
      - intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
      - intros v r sp Hv He. apply (Hq v Hv). right. rewrite He. cbn. auto. }
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & Hw & Hq & _ & Ht & H)].
    - left. destruct (Hquiet w Hq). auto.
    - right. apply takes_waiting in Ht as (r & sp & x & He & Hg & Hty & ->). destruct (Hquiet w1 Hq).
      exists w1, r, sp, x. repeat split; try lia; auto.
  Qed.

  (** A call that has ended makes no event of its own. *)
  Lemma steps_ended a i w0 w st : steps a i w0 Ended w st -> st = Ended /\ quiet a i w0 w.
  Proof.
    intros H. apply steps_next in H as [[-> Hq] | (w1 & st1 & _ & _ & _ & Ht & _)].
    - split; [reflexivity |]. intros v Hv Hd. apply (Hq v Hv). left. exact Hd.
    - exfalso. exact (takes_ended Ht).
  Qed.

  (** ** A call made inside the call, and the call's end *)

  (** A call inside the call made at `i`, made at `w1` and responded to with `r` before `w2`: by an event made
      and responded to at once, or by a response to it. *)
  Definition done_inside (a : Value) (i : Z) (m : string) (ys : list Value) (w1 : Z) (r : Response) (w2 : Z) : Prop :=
    (exists spawns, history w1 = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns /\ w2 = w1 + 1) \/
    (history w1 = Event_Invoke a (Some i) (Invocation_mk m ys) /\ w1 < w2 - 1 /\
       exists spawns, history (w2 - 1) = Event_Respond a w1 r spawns).

  (** The call's end: its response is what its program gave, and it makes no event after. *)
  Lemma step_done a i w0 (x : res) w st :
    steps a i w0 (Running (Done x)) w st ->
    (st = Running (Done x) /\ quiet a i w0 w) \/
    exists w1 r, w0 <= w1 < w /\ quiet a i w0 w1 /\ history w1 = Event_Respond a i r [] /\ gives N r x /\
      st = Ended /\ quiet a i (w1 + 1) w.
  Proof.
    intros H. apply steps_running in H as [H | (w1 & st1 & Hw & Hq & _ & Ht & H)]; [left; exact H | right].
    apply takes_done in Ht as (r & He & Hg & ->). apply steps_ended in H as [-> Hq2]. exists w1, r. auto 10.
  Qed.

  (** ** Values of the execution that are data *)

  (** A truth value of the execution is the code's: true where it holds. *)
  Lemma bool_named (P : Prop) (b : bool) : names N (Value_Bool_ P) (VBool b) -> (P <-> b = true).
  Proof. intros H. pose proof (one_name N _ _ _ H (of_bool N b)) as E. injection E as ->. tauto. Qed.

  (** A value of the execution that names a truth value of the code is the proposition `True` or `False`. *)
  Lemma named_bool y (b : bool) : names N y (VBool b) -> y = Value_Bool_ (if b then True else False).
  Proof.
    intros H. rewrite (one_name N y _ _ H (of_bool N b)). f_equal. apply propositional_extensionality.
    destruct b; split; intros; [exact I | reflexivity | discriminate | contradiction].
  Qed.

  (** A value that names an object of the code: the object's place has its class, and the value is the object
      at that place. *)
  Lemma at_place_of y c r : names N y (vref c r) -> class_at N r = c /\ at_place N y r.
  Proof. intros H. pose proof (ref_class N _ _ _ H) as E. split; [exact E |]. unfold at_place. rewrite E. exact H. Qed.

  (** ** The calls of the code in an execution of it *)

  Hypothesis conformed : conforms T known N history.

  (** A call of a method on an object of the code: its arguments; that its own events come after it; its
      stages, each reached from its start; and the step of each event of its own. *)
  Lemma method_steps a inside s cls r d y ys from :
    history from = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
    names N y (vref cls r) -> impl T cls s = Some d ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ passed known d args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w ->
        steps a from (from + 1) (Running (run known (Method s) (VList (vref cls r :: args)))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hy Hd. destruct (proj1 conformed _ _ _ _ _ _ _ _ _ He Hy Hd) as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of a method of an object of the code that is alone of its class: a package's, a companion's. *)
  Lemma module_steps a inside owner name signature c d ys from :
    history from = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
    class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
    impl T owner (Member owner name signature) = Some d ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ passed known d args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1)
        (Running (run known (Method (Member owner name signature)) (VList (module_val T owner :: args)))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hc Hm Ha Hd.
    destruct (proj1 (proj2 conformed) _ _ _ _ _ _ _ _ _ He Hc Hm Ha Hd) as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of such a method makes no event of its own once it has responded. *)
  Lemma module_over a inside owner name signature c d ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
    class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
    impl T owner (Member owner name signature) = Some d ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hc Hm Ha Hd Hk Hlt.
    destruct (proj1 (proj2 conformed) _ _ _ _ _ _ _ _ _ He Hc Hm Ha Hd) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of such a method is no event made and responded to at once. *)
  Lemma module_not_atomic w a inside owner name signature c d ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label owner name signature) ys) resp spawns ->
    class_of T owner = Some c -> is_module c = true -> impl T owner (Member owner name signature) = Some d ->
    False.
  Proof.
    intros He Hc Hm Hd.
    exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He)) owner name signature c d
      eq_refl Hc Hm Hd).
  Qed.

  (** A call of a method of the code makes no event of its own once it has responded. *)
  Lemma method_over a inside s cls r d y ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
    names N y (vref cls r) -> impl T cls s = Some d ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hy Hd Hk Hlt. destruct (proj1 conformed _ _ _ _ _ _ _ _ _ He Hy Hd) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of a function the code wrote. *)
  Lemma function_steps a inside m c y ys from :
    history from = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
    applies known m = true -> names N y (VCode c) -> written known c ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\ given known c args /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1) (Running (run known c (VList args))) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hm Hy Hw.
    destruct (proj1 (proj2 (proj2 conformed)) _ _ _ _ _ _ _ He Hm Hy Hw) as (args & Hys & Hg & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of a function the code wrote makes no event of its own once it has responded. *)
  Lemma function_over a inside m c y ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
    applies known m = true -> names N y (VCode c) -> written known c ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hm Hy Hw Hk Hlt.
    destruct (proj1 (proj2 (proj2 conformed)) _ _ _ _ _ _ _ He Hm Hy Hw) as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of the constructor of a class of the code, from outside it. *)
  Lemma constructor_steps a inside cls c signature ys from :
    history from = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
    class_of T cls = Some c -> is_module c = false ->
    exists args (at_ : Z -> stage), Forall2 (names N) ys args /\
      match class_ctor c with Some ctor => passed known ctor args | None => True end /\
      (forall w, direct a from (history w) -> from < w) /\
      (forall w, from < w -> steps a from (from + 1) (Running (constructs T cls args)) w (at_ w)) /\
      (forall w, from < w -> its (at_ w) a from (history w) -> takes a from w (history w) (at_ w) (at_ (w + 1))).
  Proof.
    intros He Hc Hm.
    destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) _ _ _ _ _ _ _ He Hc Hm)
      as (args & Hys & Hp & Hf).
    apply follows_steps in Hf as (at_ & H0 & H1 & H2). exists args, at_. auto.
  Qed.

  (** A call of such a constructor makes no event of its own once it has responded. *)
  Lemma constructor_over a inside cls c signature ys from k w resp spawns :
    history from = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
    class_of T cls = Some c -> is_module c = false ->
    history k = Event_Respond a from resp spawns -> k < w -> ~ direct a from (history w).
  Proof.
    intros He Hc Hm Hk Hlt.
    destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) _ _ _ _ _ _ _ He Hc Hm)
      as (args & _ & _ & Hf).
    exact (proj1 (proj2 Hf) _ _ _ _ Hk Hlt).
  Qed.

  (** A call of such a constructor is no event made and responded to at once. *)
  Lemma constructor_not_atomic w a inside cls c signature ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label cls "<init>" signature) ys) resp spawns ->
    class_of T cls = Some c -> is_module c = false -> False.
  Proof.
    exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed))))))) w a inside cls c signature ys _ _).
  Qed.

  (** A call of a method of the code is no event made and responded to at once. *)
  Lemma method_not_atomic w a inside s cls r d y ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk (label_of s) (y :: ys)) resp spawns ->
    names N y (vref cls r) -> impl T cls s = Some d -> False.
  Proof.
    intros He Hy Hd.
    exact (proj1 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He) s cls r d y ys eq_refl eq_refl Hy Hd).
  Qed.

  (** A call of a function the code wrote is no event made and responded to at once. *)
  Lemma function_not_atomic w a inside m c y ys resp spawns :
    history w = Event_Atomic a inside (Invocation_mk m (y :: ys)) resp spawns ->
    applies known m = true -> names N y (VCode c) -> written known c -> False.
  Proof.
    intros He Hm Hy Hw.
    exact (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 conformed))) _ _ _ _ _ _ _ He)) c y ys Hm eq_refl Hy Hw).
  Qed.

  (** A field read of the object a value names is a read of that value's object, of its class. *)
  Lemma read_place y c r yo : names N y (vref c r) -> at_place N yo r -> yo = y /\ class_at N r = c.
  Proof.
    intros Hy Hyo. destruct (at_place_of Hy) as [Hc Hp]. split; [| exact Hc]. exact (one_name N _ _ _ Hyo Hp).
  Qed.

  (** An object the execution says is made is an object of the code, of its class. *)
  Lemma made_named w b inside y cls hs :
    history w = Event_Make b inside y cls hs -> exists r, names N y (vref cls r).
  Proof. intros H. exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 conformed))))) _ _ _ _ _ _ H). Qed.

  (** A call is responded to at one moment. *)
  Lemma responded_once k k' a called r r' spawns spawns' :
    history k = Event_Respond a called r spawns -> history k' = Event_Respond a called r' spawns' -> k = k'.
  Proof.
    exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 conformed)))))) k k' a called r r' spawns spawns').
  Qed.

  (** A call is responded to after it is made. *)
  Lemma responded_after k a called r spawns : history k = Event_Respond a called r spawns -> called < k.
  Proof. exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 conformed)))))) k a called r spawns). Qed.

  (** An object is made at one moment. *)
  Lemma made_at_one w w' b inside y cls hs b' inside' cls' hs' :
    history w = Event_Make b inside y cls hs -> history w' = Event_Make b' inside' y cls' hs' -> w = w'.
  Proof.
    exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 conformed))))) w w' b inside y cls hs b' inside' cls' hs').
  Qed.

  (** Two reads a thread makes of a variable that it alone made and writes, with no write of it between them,
      find the same. *)
  Lemma reads_agree a yo cls r f w1 w2 ins1 ins2 y1 y2 :
    history w1 = Event_Read a ins1 yo f y1 -> history w2 = Event_Read a ins2 yo f y2 -> w1 <= w2 ->
    names N yo (vref cls r) -> is_var cls = true ->
    (forall k b ins cls' hs, history k = Event_Make b ins yo cls' hs -> b = a) ->
    (forall k b ins f' y', history k = Event_Write b ins yo f' y' -> b = a) ->
    (forall k ins y', w1 < k -> k < w2 -> history k <> Event_Write a ins yo f y') ->
    y1 = y2.
  Proof.
    intros H1 H2 Hle Hyo Hvar Hmakes Hwrites Hnone.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 conformed)))))))) as Hold.
    destruct (Hold _ _ _ _ _ _ _ _ H1 Hyo Hvar Hmakes Hwrites)
      as [(k1 & i1 & Hk1 & Hw1 & Hlast1) | [Hno1 (k1 & b1 & i1 & c1 & Hm1)]];
      destruct (Hold _ _ _ _ _ _ _ _ H2 Hyo Hvar Hmakes Hwrites)
        as [(k2 & i2 & Hk2 & Hw2 & Hlast2) | [Hno2 (k2 & b2 & i2 & c2 & Hm2)]].
    - assert (k1 = k2) as ->.
      { destruct (Z.lt_trichotomy k1 k2) as [Hlt | [E | Hgt]]; [exfalso | exact E | exfalso].
        - destruct (Z.lt_trichotomy k2 w1) as [Hb | [E | Ha]].
          + exact (Hlast1 k2 a i2 y2 Hlt Hb Hw2).
          + subst k2. rewrite H1 in Hw2. discriminate Hw2.
          + exact (Hnone k2 i2 y2 Ha Hk2 Hw2).
        - exact (Hlast2 k1 a i1 y1 Hgt ltac:(lia) Hw1). }
      rewrite Hw1 in Hw2. injection Hw2. auto.
    - exfalso. exact (Hno2 k1 a i1 y1 ltac:(lia) Hw1).
    - exfalso. destruct (Z.lt_trichotomy k2 w1) as [Hb | [E | Ha]].
      + exact (Hno1 k2 a i2 y2 Hb Hw2).
      + subst k2. rewrite H1 in Hw2. discriminate Hw2.
      + exact (Hnone k2 i2 y2 Ha Hk2 Hw2).
    - pose proof (made_at_one Hm1 Hm2) as E. subst k2. rewrite Hm1 in Hm2. injection Hm2. auto.
  Qed.

End Walk.

Arguments method_steps {T known N history} conformed {a inside} s {cls r d y ys from} _ _ _.
Arguments module_steps {T known N history} conformed {a inside} owner name signature {c d ys from}
  _ _ _ _ _.
Arguments module_over {T known N history} conformed {a inside} owner name signature
  {c d ys from k w resp spawns} _ _ _ _ _ _ _.
Arguments module_not_atomic {T known N history} conformed {w a inside} owner name signature
  {c d ys resp spawns} _ _ _ _.
Arguments method_not_atomic {T known N history} conformed {w a inside} s {cls r d y ys resp spawns} _ _ _.
Arguments function_steps {T known N history} conformed {a inside m c y ys from} _ _ _ _.
Arguments constructor_steps {T known N history} conformed {a inside} cls {c} signature {ys from} _ _ _.
Arguments constructor_not_atomic {T known N history} conformed {w a inside} cls {c} signature
  {ys resp spawns} _ _ _.
Arguments made_at_one {T known N history} conformed {w w' b inside y cls hs b' inside' cls' hs'} _ _.
Arguments reads_agree {T known N history} conformed {a yo cls r f w1 w2 ins1 ins2 y1 y2} _ _ _ _ _ _ _ _.
Arguments made_named {T known N history} conformed {w b inside y cls hs} _.
Arguments responded_once {T known N history} conformed {k k' a called r r' spawns spawns'} _ _.
Arguments responded_after {T known N history} conformed {k a called r spawns} _.
Arguments method_over {T known N history} conformed {a inside} s {cls r d y ys from k w resp spawns} _ _ _ _ _.
Arguments function_over {T known N history} conformed {a inside m c y ys from k w resp spawns} _ _ _ _ _ _.
Arguments function_not_atomic {T known N history} conformed {w a inside m c y ys resp spawns} _ _ _ _.
