(** What the machine runs is an execution of the code.

    `machine_conforms`: the events `Observed.execute` gives for a run of the machine with the tracing
    interpreter, read as the event at each moment from the first, are an execution of the code in the sense of
    `Conforms.runs`: the statement every claim of a model about the code is proven from. It holds of every
    table of code, every library of what is outside it, every order of the threads' turns and every length of
    run, and of a run that stops as of one that ends: what was run up to there is an execution.

    What it rests on:

    - a turn is taken only where an execution has a step (`Checks`, `Observed`): a run that would take another
      stops there, saying why. That the runs of real programs do not stop so is seen where they are run
      (`OxRunSuite`: the programs give what they give on the JVM);
    - no class of an object of the code with state is named as a variable's is (`no_variable_modules`): decided
      by computing over the table;
    - five facts about the functions of the code and the library, stated as hypotheses here and proven of
      generated code in `Generated`.

    How it is proven: each thread of the machine is a thread of calls (`Woven.sees`), each turn is one step of
    that thread with the same event (`Turns.turn_shape`), so the events are those of a sequence of such steps
    (`observed_trace`), of which `Bridge` proves the laws of an execution.

    It does not say the machine is the JVM. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames FrFlow.Bridge.Steps FrFlow.Bridge.Kept.
Require Import FrFlow.Bridge.Stages FrFlow.Bridge.Bridge.
Require FrFlow.Jvm.Laws.
Require Import FrFlow.Bridge.Observed FrFlow.Bridge.Woven FrFlow.Bridge.Turns.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

#[local] Arguments Laws.pending {code obj A} p cs.

(** ** The naming a run's references give *)

(** The class of the object at a place: that of the first reference to it. *)
Definition place (R : list (Z * val)) (r : nat) : string :=
  match find (fun kv => match snd kv with VObj (Ref _ r') => Nat.eqb r' r | _ => false end) R with
  | Some (_, VObj (Ref c _)) => c
  | _ => ""
  end.

(** References whose objects are all in one heap, each of the class it is named with, name each object with
    the class its place has. *)
Lemma placed_by (R : list (Z * val)) (σ : state) :
  (forall k cls r, In (k, vref cls r) R -> exists fs, s_obj σ r = Some (cls, fs)) -> placed (place R) R = true.
Proof.
  intros H. unfold placed. apply forallb_forall. intros [k v] Hin. cbn [snd].
  destruct v as [| | | | o | |]; try reflexivity. destruct o as [c r | | | | | | | | | |]; try reflexivity.
  unfold place.
  destruct (find (fun kv => match snd kv with VObj (Ref _ r') => Nat.eqb r' r | _ => false end) R)
    as [[k' v'] |] eqn:F.
  - apply find_some in F as [Hin' E]. cbn [snd] in E.
    destruct v' as [| | | | o' | |]; try discriminate E. destruct o' as [c' r' | | | | | | | | | |]; try discriminate E.
    apply Nat.eqb_eq in E. subst r'. destruct (H _ _ _ Hin) as [fs Hfs]. destruct (H _ _ _ Hin') as [fs' Hfs'].
    rewrite Hfs in Hfs'. injection Hfs' as -> _. apply String.eqb_refl.
  - pose proof (find_none _ _ F _ Hin) as X. cbn [snd] in X. rewrite Nat.eqb_refl in X. discriminate X.
Qed.

Section Executed.

  Variable T : table.
  Variable known : classes.
  Variable named : string -> list val -> option (program res).

  (** ** Steps one after another are an execution *)

  Theorem trace_conforms (c0 : cfg) (log : list (nat * action)) (cs : list cfg) :
    trace T known named 0 c0 log cs -> inv 0 c0 ->
    (forall r cls fs, s_obj (heap c0) r = Some (cls, fs) -> is_var cls = false) ->
    (forall th, In th (ths c0) -> forall c, In c (frames th) -> outside_ c = true) ->
    runs T known (history T c0 log cs).
  Proof.
    intros Hrun Hinv Hvars Hroots.
    pose proof (conf_inv T known named c0 log cs Hrun Hinv (List.length log) (le_n _)) as Hlast.
    pose (N := naming_of (R c0 log cs) (place (R c0 log cs)) (good_named _ (inv_good _ _ Hlast))
      (placed_by _ _ (inv_placed _ _ Hlast))).
    assert (forall v, has_name (R c0 log cs) v -> names N (name_of (R c0 log cs) v) v) as Hall.
    { intros v. apply name_of_names. }
    exists N. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - exact (run_method_calls T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_module_calls T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_function_calls T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_never_atomic T known c0 log cs N).
    - exact (run_made_once T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_answered_once T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_constructor_calls T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_variables_hold T known named c0 log cs Hrun Hinv N Hall Hvars).
    - exact (run_value_calls T known named c0 log cs Hrun Hinv N Hall).
    - exact (run_fields_private T known named c0 log cs Hrun N Hall Hroots).
  Qed.

  (** ** What a run of the machine gives is such steps *)

  Lemma trace_length w c log cs : trace T known named w c log cs -> List.length cs = S (List.length log).
  Proof. induction 1; cbn; [reflexivity | congruence]. Qed.

  (** The references after the last step are those before the first, and more. *)
  Lemma trace_grows w c log cs :
    trace T known named w c log cs -> exists more, refs (nth (List.length log) cs c) = refs c ++ more.
  Proof.
    induction 1 as [w c | w c n act c1 log cs Hm Htr IH].
    - exists []. cbn. rewrite app_nil_r. reflexivity.
    - destruct IH as [more E]. destruct Hm as [t top p under th' new _ _ Hrefs _ _ _].
      destruct (extend_more (refs c) (mentions act)) as [more' E']. rewrite Hrefs, E' in E.
      exists (more' ++ more). cbn [List.length nth]. rewrite app_assoc, <- E. f_equal. apply nth_indep.
      rewrite (trace_length _ _ _ _ Htr). lia.
  Qed.

  (** ** What is asked of the code and of the library *)

  (** No function of the code and no definition of the library performs the mark of a call's end. *)
  Hypothesis code_unmarked : forall c arg, Laws.pending (Conforms.run known c arg) [].
  Hypothesis library_unmarked : forall label args p, named label args = Some p -> Laws.pending p [].

  (** A method called on a function taken as an object calls the function. *)
  Hypothesis function_object :
    forall s f args,
      Conforms.run known (Method s) (VList (VCode f :: args)) = Call f (VList args) (fun r => Done r).

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Hypothesis bound_method :
    forall s on arg, Conforms.run known (Bound s on) arg = Conforms.run known (Method s) (VList [on]).

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Hypothesis arguments_only :
    forall c arg, applied c arg -> Conforms.run known c arg = Conforms.run known c (VList (arguments arg)).

  (** ** The threads of the machine stay the threads of calls *)

  (** A step of a thread of calls leaves every thread made to run what it was. *)
  Lemma shape_made_for w nxt σ t top p under act th' σ' new u c :
    shape T known named w nxt σ t top p under act th' σ' new -> made_for σ u c -> made_for σ' u c.
  Proof.
    intros H Hu. destruct H as [x Hs Hans | kd m shown act' lp k Hc Hag | X o k x σ1 Hs Hsaid Hop Hok Hinside].
    - destruct under; [apply made_for_terminate |]; exact Hu.
    - exact Hu.
    - exact (oprun_made_for _ _ _ _ _ _ _ u c Hop Hu).
  Qed.

  (** A thread of the machine that is a thread of calls is so still in a later state, with more calls begun. *)
  Lemma sees_later σ σ' count count' s th :
    sees known σ count s th -> (count <= count')%nat ->
    (forall u c, made_for σ u c -> made_for σ' u c) -> sees known σ' count' s th.
  Proof.
    intros [t thr Hthr | t pT calls p q under K cs all Hrests Hsettles Hwoven Hdup Hbound | t r] Hle Hmade.
    - destruct (Hmade t (t_code thr) (ex_intro _ thr (conj Hthr eq_refl))) as (thr' & Hthr' & <-).
      apply sees_fresh. exact Hthr'.
    - apply (sees_going known σ' count' t pT calls p q under K cs all); try assumption.
      intros n Hn. apply Hbound in Hn. lia.
    - apply sees_left.
  Qed.

  (** Lists related place by place have related entries at each place. *)
  Lemma related_at {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (i : nat) (x : A) :
    Forall2 R xs ys -> nth_error xs i = Some x -> exists y, nth_error ys i = Some y /\ R x y.
  Proof.
    intros H. revert i. induction H as [| x0 y0 xs ys Hxy H IH]; intros [| i] E; try discriminate E.
    - injection E as <-. exists y0. auto.
    - apply IH. exact E.
  Qed.

  (** Lists related place by place stay so with one place replaced by related entries, and related entries
      added. *)
  Lemma related_replaced {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (i : nat) (x : A) (y : B)
      (more : list A) (more' : list B) :
    Forall2 R xs ys -> R x y -> Forall2 R more more' ->
    Forall2 R (firstn i xs ++ x :: skipn (S i) xs ++ more) (firstn i ys ++ y :: skipn (S i) ys ++ more').
  Proof.
    intros H Hxy Hmore. revert i. induction H as [| x0 y0 xs ys H0 H IH]; intros i.
    - rewrite !firstn_nil, !skipn_nil. constructor; assumption.
    - destruct i as [| i]; cbn [firstn skipn app].
      + constructor; [exact Hxy |]. apply Forall2_app; assumption.
      + constructor; [exact H0 | apply IH].
  Qed.

  (** ** What `run_observed` gives is such steps *)

  (** How many steps a turn may take is not looked into: the lemmas hold of any number. *)
  #[local] Opaque patience.

  (** What `run_observed` gives is steps one after another of the threads of calls its threads are: its
      references are those after the last step, and its events are those so far, then each step written with
      those references. *)
  Lemma observed_trace (order : nat -> nat) (fuel : nat) :
    forall seats ths σ count rs nxt turn idle past v es R',
      Forall2 (sees known σ count) seats ths ->
      run_observed T known named order fuel seats σ count rs nxt turn idle past = (v, es, R') ->
      exists log cs,
        trace T known named (Z.of_nat (List.length past)) (Cfg ths σ rs nxt) log cs /\
        refs (nth (List.length log) cs (Cfg ths σ rs nxt)) = R' /\
        es = rev past ++ map (fun na => render T R' (snd na)) log.
  Proof.
    assert (forall ths σ rs nxt past (v v' : verdict) es R',
      (v', rev past, rs) = (v, es, R') ->
      exists log cs,
        trace T known named (Z.of_nat (List.length past)) (Cfg ths σ rs nxt) log cs /\
        refs (nth (List.length log) cs (Cfg ths σ rs nxt)) = R' /\
        es = rev past ++ map (fun na => render T R' (snd na)) log) as Hover.
    { intros ths σ rs nxt past v v' es R' E. injection E as _ <- <-. exists [], [Cfg ths σ rs nxt].
      split; [constructor | split; [reflexivity | cbn; rewrite app_nil_r; reflexivity]]. }
    induction fuel as [| fuel IH]; intros seats ths σ count rs nxt turn idle past v es R' Hsees H;
      cbn [run_observed] in H.
    { exact (Hover _ _ _ _ _ _ _ _ _ H). }
    destruct (alive_seats seats 0) as [| a alive] eqn:Ealive; [exact (Hover _ _ _ _ _ _ _ _ _ H) |].
    destruct (Nat.leb (List.length (a :: alive)) idle); [exact (Hover _ _ _ _ _ _ _ _ _ H) |].
    destruct (nth_error (a :: alive) (Nat.modulo (order turn + idle) (List.length (a :: alive)))) as [[i t] |];
      [| exact (Hover _ _ _ _ _ _ _ _ _ H)].
    destruct (nth_error seats i) as [s |] eqn:Ei; [| exact (Hover _ _ _ _ _ _ _ _ _ H)].
    destruct (turn_of T known named (Z.of_nat (List.length past)) nxt σ count rs s) as [s' σ' count' rs' new e | |]
      eqn:St; [| exact (IH _ _ _ _ _ _ _ _ _ _ _ _ Hsees H) | exact (Hover _ _ _ _ _ _ _ _ _ H)].
    destruct (related_at _ _ _ _ _ Hsees Ei) as (th & Eth & Hs).
    assert (exists t0 top p under, th = Active t0 top p under /\
              stepped_as T known named (Z.of_nat (List.length past)) nxt σ count rs t0 top p under
                s' σ' count' rs' new e) as (t0 & top & p & under & -> & Hstep).
    { destruct Hs as [t0 thr Hthr | t0 pT calls p q under K cs all Hrests Hsettles Hwoven Hdup Hbound | t0 r];
        unfold turn_of in St; [| | discriminate St].
      - destruct (first_turn_shape T known named code_unmarked library_unmarked function_object bound_method
                    arguments_only
                    _ _ _ _ _ _ _ _ _ _ _ _ _ Hthr St) as (p & E & Hstep).
        exists t0, (CallOf (-1) Root), p, []. auto.
      - exists t0, (top_of calls), p, under. split; [reflexivity |].
        exact (turn_shape T known named code_unmarked library_unmarked function_object arguments_only
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrests Hsettles Hwoven Hdup Hbound St). }
    destruct Hstep as (act & th' & new' & Hshape & Hrs & Hplaced & He & Hs' & Hnew & Hcount).
    assert (Forall2 (sees known σ' count') (firstn i seats ++ s' :: skipn (S i) seats ++ new)
              (firstn i ths ++ th' :: skipn (S i) ths ++ new')) as Hsees'.
    { apply related_replaced; [| exact Hs' | exact Hnew].
      eapply Forall2_impl; [| exact Hsees]. intros s0 th0 H0.
      apply (sees_later σ σ' count count' _ _ H0 Hcount). intros u c.
      exact (shape_made_for _ _ _ _ _ _ _ _ _ _ _ u c Hshape). }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Hsees' H) as (log & cs & Htr & Hlast & Hes).
    set (c := Cfg ths σ rs nxt). set (c1 := Cfg (firstn i ths ++ th' :: skipn (S i) ths ++ new') σ' rs' (S nxt)) in *.
    exists ((i, act) :: log), (c :: cs). split; [| split].
    - apply (trace_step T known named _ c i act c1);
        [exact (moved T known named _ i c act c1 _ _ _ _ _ _ Eth Hshape Hrs Hplaced eq_refl eq_refl) |].
      replace (Z.of_nat (List.length past) + 1) with (Z.of_nat (List.length (e :: past))) by (cbn [List.length]; lia).
      exact Htr.
    - cbn [List.length nth]. rewrite <- Hlast. f_equal. apply nth_indep. rewrite (trace_length _ _ _ _ Htr). lia.
    - rewrite Hes. cbn [rev map snd]. rewrite <- app_assoc. cbn [app]. do 2 f_equal.
      destruct (trace_grows _ _ _ _ Htr) as [more Hmore]. rewrite Hlast in Hmore. cbn [refs c1] in Hmore.
      rewrite He, Hmore.
      symmetry. apply render_more.
      intros u Hu. rewrite Hrs.
      apply extend_names. exact Hu.
  Qed.

  (** ** A program run *)

  (** No object of the code with state is of a class named as a variable's is. *)
  Definition no_variable_modules : bool := forallb (fun c => negb (is_var c)) (stateful_modules T).

  (** The events of a program run on the machine with the tracing interpreter (`Observed.execute`), however long
      and in whatever order of turns, are an execution of the code, where no object of the code with state is
      of a class named as a variable's is. *)
  Theorem machine_conforms (order : nat -> nat) (fuel : nat) (main : sym) v es R' :
    no_variable_modules = true -> Laws.pending (Run.first_thread T main) [] ->
    execute T known named order fuel main = (v, es, R') -> runs T known (history_of es).
  Proof.
    intros Hmods Hmain H. unfold execute in H.
    assert (Forall2 (sees known (state0 T (Method main)) 0) [first_seat T main] [first_thread T main]) as Hsees.
    { constructor; [| constructor].
      apply (sees_going known _ 0 first _ [] (Run.first_thread T main) (Run.first_thread T main) [] leaves [] []
               rests_root (settled _ _)); [| constructor | intros n []].
      apply woven_then; [exact Hmain |]. intros r. apply woven_done. }
    destruct (observed_trace order fuel _ _ _ _ _ _ _ _ _ _ _ _ Hsees H) as (log & cs & Htr & Hlast & Hes).
    set (c0 := Cfg [first_thread T main] (state0 T (Method main)) [] (S (List.length (stateful_modules T)))) in *.
    cbn [List.length rev app] in Htr, Hes.
    assert (R c0 log cs = R') as ER.
    { unfold R, conf. rewrite Nat.min_id. exact Hlast. }
    replace (history_of es) with (history T c0 log cs) by (unfold history; rewrite ER, Hes; reflexivity).
    apply (trace_conforms c0 log cs Htr).
    - split.
      + lia.
      + intros th [<- | []]. cbn. split; [lia | exact I].
      + cbn. repeat constructor. intros [].
      + intros th [<- | []]. eexists. split; [reflexivity | discriminate].
      + apply good_nil.
      + intros k cls r [].
    - intros r cls fs Hr. cbn in Hr. destruct r as [| r]; [discriminate Hr |].
      destruct (nth_error (stateful_modules T) r) as [c |] eqn:E; [| discriminate Hr]. injection Hr as <- _.
      unfold no_variable_modules in Hmods. rewrite forallb_forall in Hmods.
      apply negb_true_iff. apply Hmods. eapply nth_error_In. exact E.
    - intros th [<- | []] c [<- | []]. reflexivity.
  Qed.

End Executed.
