(** A turn of the machine's thread is a step of the thread of calls.

    `Observed.turn` takes the machine's steps up to the first that is an event. Where the machine's thread is
    the thread of calls (`Woven.sees`), that turn is one step of the thread of calls as the laws of an execution
    are proven of it (`Steps.shape`), with the same event, and the two threads are so related after it. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames FrFlow.Bridge.Steps.
Require Import FrFlow.Bridge.Kept FrFlow.Bridge.Observed FrFlow.Bridge.Woven.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

#[local] Arguments pending {code obj A} p cs.

Section Turns.

  Variable T : table.
  Variable known : classes.
  Variable named : string -> list val -> option (program res).

  Local Abbreviation run := (Conforms.run known).

  (** ** What is asked of the code and of the library *)

  (** No function of the code and no definition of the library performs the mark of a call's end. *)
  Hypothesis code_unmarked : forall c arg, pending (run c arg) [].
  Hypothesis library_unmarked : forall label args p, named label args = Some p -> pending p [].

  (** A method called on a function taken as an object calls the function. *)
  Hypothesis function_object :
    forall s f args, run (Method s) (VList (VCode f :: args)) = Call f (VList args) (fun r => Done r).

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Hypothesis bound_method : forall s on arg, run (Bound s on) arg = run (Method s) (VList [on]).

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Hypothesis arguments_only : forall c arg, applied c arg -> run c arg = run c (VList (arguments arg)).

  (** ** Steps that are no event *)

  (** What makes no event, and then again: what makes no event. *)
  Lemma settles_then (p q q' : program res) : settles known p q -> settles known q q' -> settles known p q'.
  Proof.
    induction 1; intros H'; [exact H' | apply settles_loop | apply settles_init | apply settles_forced]; auto.
  Qed.

  (** ** A turn that was taken *)

  (** A checked turn that was taken passed its check, and is the turn checked. *)
  Lemma checked_turned (ok : bool) (why : string) (s : turned) s' σ count refs new e :
    checked ok why s = Turned s' σ count refs new e -> ok = true /\ s = Turned s' σ count refs new e.
  Proof. destruct ok; cbn; [auto | discriminate]. Qed.

  (** The references after a step, the objects named, and the event, as `turn` builds them. *)
  Ltac built Hp :=
    split; [reflexivity | split; [exact Hp | cbn [render mentions]; rewrite own_named; reflexivity]].

  (** A call made that was a turn: the thread has it on top, the state is as it was, no thread is started, the
      references grow by the values the event names, each an object of the heap, and the event is the call
      written. *)
  Lemma pushed_turned w σ refs0 t calls number count kd p m shown s' σ' count' refs' new e :
    pushed w σ (extend refs0 [VTid t]) t (name_of (extend refs0 [VTid t]) (VTid t)) calls number count kd p m shown
      = Turned s' σ' count' refs' new e ->
    s' = Going t p ((number, CallOf w kd) :: calls) /\ σ' = σ /\ count' = count /\ new = [] /\
    refs' = extend refs0 (mentions (Calls t (made (top_of calls)) m shown)) /\
    placed_in σ' (mentions (Calls t (made (top_of calls)) m shown)) = true /\
    e = render T refs' (Calls t (made (top_of calls)) m shown).
  Proof.
    unfold pushed. set (refs := extend refs0 [VTid t]). intros H. apply checked_turned in H as [Hp H].
    injection H as <- <- <- <- <- <-. subst refs. do 4 (split; [reflexivity |]). built Hp.
  Qed.

  (** The thread after a call that is an event was made: it is in that call, numbered `n`, with the program
      `lp` the call runs, and the calls it was in wait under it. *)
  Lemma sees_pushed σ count' t pT lp calls under K cs all n kT k w kd fresh :
    rests calls under K all -> (forall r, woven K (kT r) (k r) cs) -> NoDup (cs ++ all) ->
    (forall m, In m (cs ++ all) -> (m < n)%nat) ->
    woven (answers n kT) pT lp fresh -> NoDup fresh -> (forall m, In m fresh -> (n < m < count')%nat) ->
    (n < count')%nat ->
    sees known σ count' (Going t pT ((n, CallOf w kd) :: calls))
      (Active t (CallOf w kd) lp ((top_of calls, k) :: under)).
  Proof.
    intros Hrests Hk Hdup Hbound Hw Hfresh Hnew Hn.
    apply (sees_going known σ count' t pT ((n, CallOf w kd) :: calls) lp lp _ (answers n kT) fresh
             (n :: cs ++ all));
      [exact (rests_call n _ calls k under kT K cs all Hrests Hk) | apply settled | exact Hw | |].
    - apply NoDup_app; [exact Hfresh | constructor; [intros Hin; apply Hbound in Hin; lia | exact Hdup] |].
      intros m Hm [<- | Hin]; [apply Hnew in Hm; lia | apply Hbound in Hin; apply Hnew in Hm; lia].
    - intros m Hm. apply in_app_or in Hm as [Hm | [<- | Hm]]; [apply Hnew in Hm; lia | lia |].
      apply Hbound in Hm. lia.
  Qed.

  (** ** What a turn gives *)

  (** What a turn of a thread gave is a step of the thread of calls `Active t top p under` at the moment `w`:
      the step (`shape`), the references and the event as the step's action has them, the threads after it
      related as before it, and no fewer calls begun. *)
  Definition stepped_as (w : Z) (nxt : nat) (σ : state) (count : nat) (refs0 : list (Z * val)) (t : tid)
      (top : call) (p : program res) (under : list (call * (res -> program res)))
      (s' : seat) (σ' : state) (count' : nat) (refs' : list (Z * val)) (new : list seat) (e : Event) : Prop :=
    exists act th' new',
      shape T known named w nxt σ t top p under act th' σ' new' /\
      refs' = extend refs0 (mentions act) /\ placed_in σ' (mentions act) = true /\ e = render T refs' act /\
      sees known σ' count' s' th' /\ Forall2 (sees known σ' count') new new' /\ (count <= count')%nat.

  (** A step counted from more calls begun is one counted from fewer. *)
  Lemma stepped_as_fewer w nxt σ count count0 refs0 t top p under s' σ' count' refs' new e :
    (count0 <= count)%nat -> stepped_as w nxt σ count refs0 t top p under s' σ' count' refs' new e ->
    stepped_as w nxt σ count0 refs0 t top p under s' σ' count' refs' new e.
  Proof.
    intros Hle (act & th' & new' & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    exists act, th', new'. repeat (split; [assumption |]). lia.
  Qed.

  (** What a call of a method runs, by what the laws are asked of it. *)
  Lemma method_act_cases (s : sym) (on : val) (args : list val) :
    method_act known s on args = AsMethod s on args \/
    exists f, on = VCode f /\ method_act known s on args = AsFunction f args.
  Proof.
    unfold method_act. destruct on as [| | | | | f |]; try (left; reflexivity).
    destruct (applies known (label_of s)); [right; eauto | left; reflexivity].
  Qed.

  (** A call of a method that was a turn is a step of the thread of calls: the call made. The machine's call
      is of `c0` with `arg0`, which runs what the method runs on `on` with `args`. *)
  Lemma method_called_shape w nxt σ refs0 t calls count c0 arg0 kT s on args p k under K cs all
      s' σ' count' refs' new e :
    rests calls under K all -> NoDup (cs ++ all) -> (forall m, In m (cs ++ all) -> (m < count)%nat) ->
    (forall r, woven K (kT r) (k r) cs) ->
    settles known p (Call (Method s) (VList (on :: args)) k) ->
    run c0 arg0 = run (Method s) (VList (on :: args)) ->
    method_called T known w σ (extend refs0 [VTid t]) t (name_of (extend refs0 [VTid t]) (VTid t)) calls count
      (begun_call known count c0 arg0 kT) s on args = Turned s' σ' count' refs' new e ->
    stepped_as w nxt σ count refs0 t (top_of calls) p under s' σ' count' refs' new e.
  Proof.
    intros Hrests Hdup Hbound Hk Hsettles Hrun H. unfold method_called in H.
    apply checked_turned in H as [Hag H].
    pose proof (shape_call T known named w nxt σ t (top_of calls) p under _ _ _ _ _ _
                  (calls_method known named p s on args k Hsettles) Hag) as Hshape.
    unfold begun_call in H. rewrite Hrun in H.
    destruct (method_act_cases s on args) as [E | (f & -> & E)]; rewrite E in H, Hshape.
    - apply pushed_turned in H as (-> & -> & -> & -> & H).
      eexists _, _, []. split; [exact Hshape |]. destruct H as (H1 & H2 & H3). do 3 (split; [assumption |]).
      split; [| split; [constructor | lia]].
      apply (sees_pushed σ (S count) t _ _ calls under K cs all count kT k w (Meth s) []);
        try assumption; [| constructor | intros m [] | lia].
      apply woven_begun. apply code_unmarked.
    - rewrite function_object in H. cbn [and_then call_begun] in H.
      apply pushed_turned in H as (-> & -> & -> & -> & H).
      eexists _, _, []. split; [exact Hshape |]. destruct H as (H1 & H2 & H3). do 3 (split; [assumption |]).
      split; [| split; [constructor | lia]].
      apply (sees_pushed σ (S (S count)) t _ _ calls under K cs all count kT k w (Meth s) [S count]);
        try assumption; [| repeat constructor; intros [] | intros m [<- | []]; lia | lia].
      exact (woven_marked (answers count kT) (S count) (run f (VList args)) (code_unmarked f (VList args))).
  Qed.

  (** A call of a function that was a turn is a step of the thread of calls: the call made. *)
  Lemma function_called_shape w nxt σ refs0 t calls count c arg kT m p k under K cs all
      s' σ' count' refs' new e :
    rests calls under K all -> NoDup (cs ++ all) -> (forall m, In m (cs ++ all) -> (m < count)%nat) ->
    (forall r, woven K (kT r) (k r) cs) ->
    settles known p (Call c arg k) -> applied c arg -> called_as c arg m ->
    checked (agreed T known m (VCode c :: arguments arg) (Some (AsFunction c (arguments arg))))
      (disagreement T known m (VCode c :: arguments arg) (Some (AsFunction c (arguments arg))))
      (pushed w σ (extend refs0 [VTid t]) t (name_of (extend refs0 [VTid t]) (VTid t)) calls count (S count) Func
         (begun_call known count c arg kT) m (VCode c :: arguments arg)) = Turned s' σ' count' refs' new e ->
    stepped_as w nxt σ count refs0 t (top_of calls) p under s' σ' count' refs' new e.
  Proof.
    intros Hrests Hdup Hbound Hk Hsettles Happlied Hcalled H. apply checked_turned in H as [Hag H].
    pose proof (shape_call T known named w nxt σ t (top_of calls) p under _ _ _ _ _ _
                  (calls_function known named p c arg k m Hsettles Happlied Hcalled) Hag) as Hshape.
    apply pushed_turned in H as (-> & -> & -> & -> & H).
    eexists _, _, []. split; [exact Hshape |]. destruct H as (H1 & H2 & H3). do 3 (split; [assumption |]).
    split; [| split; [constructor | lia]].
    apply (sees_pushed σ (S count) t _ _ calls under K cs all count kT k w Func []);
      try assumption; [| constructor | intros m' [] | lia].
    unfold begun_call, does. rewrite (arguments_only c arg Happlied). apply woven_begun. apply code_unmarked.
  Qed.

  (** A thread that has just ended has nothing left of its program. *)
  Lemma gave_at_exit_done {X : Type} (calls : list (nat * call)) (o : op X) (rest : program res) (r : res) :
    gave_at_exit calls o rest = Some r -> rest = Done r.
  Proof.
    unfold gave_at_exit. destruct calls; [| discriminate]. destruct (is_exit o); [| discriminate].
    destruct rest; try discriminate. intros E. injection E as <-. reflexivity.
  Qed.

  (** The thread an operation starts is the thread of calls it starts. *)
  Lemma started_sees (t : tid) (nxt : nat) (X : Type) (o : op X) (σ σ' : state) (x : X) (count : nat) :
    oprun t nxt o σ = Did x σ' -> Forall2 (sees known σ' count) (started_seats σ o) (started σ o).
  Proof.
    intros H. destruct o; try constructor. cbn in H |- *.
    destruct (s_th σ u) as [[c [] i] |] eqn:E; try constructor; [| constructor].
    injection H as <- <-.
    apply (sees_fresh known _ count u (Thread c TStarted i)).
    unfold set_th, upd. cbn. destruct (Nat.eq_dec u u); [reflexivity | congruence].
  Qed.

  (** A turn of a thread that is in its calls is a step of the thread of calls. *)
  Lemma turn_shape (fuel : nat) :
    forall w nxt σ count refs0 t pT calls p q under K cs all s' σ' count' refs' new e,
      rests calls under K all -> settles known p q -> woven K pT q cs -> NoDup (cs ++ all) ->
      (forall n, In n (cs ++ all) -> (n < count)%nat) ->
      turn T known named fuel w nxt σ count refs0 t pT calls = Turned s' σ' count' refs' new e ->
      stepped_as w nxt σ count refs0 t (top_of calls) p under s' σ' count' refs' new e.
  Proof.
    induction fuel as [| fuel IH];
      intros w nxt σ count refs0 t pT calls p q under K cs all s' σ' count' refs' new e
        Hrests Hsettles Hwoven Hdup Hbound H; [discriminate H |].
    cbn [turn] in H.
    destruct (woven_inv K pT q cs Hwoven) as [(r & -> & -> & ->) | Hat].
    - (* the top call's program has ended *)
      destruct Hrests as [| n top calls k under kT K cs all Hrests Hk].
      + unfold leaves in H. set (refs := extend refs0 [VTid t]) in H.
        cbn [mark_of labelled_call top_of outside_ kind_ orb oprun gave_at_exit is_exit] in H.
        apply checked_turned in H as [Hp H]. injection H as <- <- <- <- <- <-. subst refs.
        exists (Responds t (-1) r), (Frames.Returned t r), [].
        split; [exact (shape_respond T known named w nxt σ t _ p [] r Hsettles eq_refl) |].
        split; [reflexivity | split; [exact Hp | split]].
        * unfold render. rewrite own_named. reflexivity.
        * split; [constructor | split; [constructor | lia]].
      + unfold answers in H. set (refs := extend refs0 [VTid t]) in H. cbn [mark_of] in H.
        rewrite Nat.eqb_refl in H.
        apply checked_turned in H as [Hans H]. apply checked_turned in H as [Hp H].
        injection H as <- <- <- <- <- <-. subst refs.
        exists (Responds t (made top) r), (Active t (top_of calls) (k r) under), [].
        split; [exact (shape_respond T known named w nxt σ t top p ((top_of calls, k) :: under) r Hsettles Hans) |].
        split; [reflexivity | split; [exact Hp | split]].
        * unfold render. rewrite own_named. reflexivity.
        * split; [| split; [constructor | lia]].
          apply (sees_going known σ count t (kT r) calls (k r) (k r) under K cs all Hrests (settled _ _) (Hk r)).
          -- cbn in Hdup. apply NoDup_cons_iff in Hdup. apply Hdup.
          -- intros m Hm. apply Hbound. right. exact Hm.
    - destruct pT as [x | X o kT | S B body s0 kT | c arg kT]; [destruct Hat | | |].
      + (* an operation *)
        destruct (mark_of o kT) as [[[c x] rest] |] eqn:Hmark.
        * (* the mark of a call that is no event *)
          destruct Hat as (cs' & -> & Hrest).
          assert (stepped_as w nxt σ count refs0 t (top_of calls) p under s' σ' count' refs' new e
                  \/ exists n top calls', calls = (n, top) :: calls' /\ c = n) as [Done | (n & top & calls' & -> & ->)].
          { destruct calls as [| [n top] calls'].
            - left. refine (IH _ _ _ _ _ _ _ _ p q under K cs' all _ _ _ _ _ _ Hrests Hsettles Hrest _ _ H).
              + cbn in Hdup. apply NoDup_cons_iff in Hdup. apply Hdup.
              + intros m Hm. apply Hbound. right. exact Hm.
            - destruct (Nat.eqb c n) eqn:E; [right; apply Nat.eqb_eq in E; eauto |].
              left. refine (IH _ _ _ _ _ _ _ _ p q under K cs' all _ _ _ _ _ _ Hrests Hsettles Hrest _ _ H).
              + cbn in Hdup. apply NoDup_cons_iff in Hdup. apply Hdup.
              + intros m Hm. apply Hbound. right. exact Hm. }
          { exact Done. }
          exfalso. inversion Hrests; subst. cbn in Hdup. apply NoDup_cons_iff in Hdup as [Hnot _].
          apply Hnot. apply in_or_app. right. left. reflexivity.
        * destruct Hat as (k & -> & Hk).
          destruct (labelled_call o kT) as [[[lbl shown] k1] |] eqn:L.
          -- (* a call named by its label *)
             destruct o; try discriminate L. destruct r; [| discriminate L]. cbn in L. injection L as <- <- <-.
             destruct (named method args) as [lp |] eqn:Hn; [| discriminate H].
             apply checked_turned in H as [Hag H].
             pose proof (shape_call T known named w nxt σ t (top_of calls) p under _ _ _ _ _ _
                           (calls_outside known named p _ _ _ _ Hsettles Hn) Hag) as Hshape.
             apply pushed_turned in H as (-> & -> & -> & -> & H).
             eexists _, _, []. split; [exact Hshape |]. destruct H as (H1 & H2 & H3).
             do 3 (split; [assumption |]). split; [| split; [constructor | lia]].
             apply (sees_pushed σ (S count) t _ _ calls under K cs all count kT k w (Outer method) []);
               try assumption; [| constructor | intros m' [] | lia].
             apply woven_begun. exact (library_unmarked _ _ _ Hn).
          -- (* an operation of the machine *)
             destruct (outside_ (top_of calls) || is_said o) eqn:Hsaid; [| discriminate H].
             destruct (oprun t nxt o σ) as [x σ1 | |] eqn:Hop; try discriminate H.
             destruct (gave_at_exit calls o (kT x)) as [r |] eqn:G.
             { apply gave_at_exit_done in G. exfalso. exact (woven_going _ _ _ _ _ _ _ r Hrests (Hk x) G). }
             set (refs := extend refs0 [VTid t]) in H.
             apply checked_turned in H as [Hok H]. apply checked_turned in H as [Hin H].
             apply checked_turned in H as [Hp H]. injection H as <- <- <- <- <- <-. subst refs.
             exists (Does t (made (top_of calls)) o x σ1), (Active t (top_of calls) (k x) under), (started σ o).
             split; [exact (shape_op T known named w nxt σ t _ p under X o k x σ1 Hsettles Hsaid Hop Hok Hin) |].
             split; [reflexivity | split; [exact Hp | split]].
             ++ unfold render. rewrite own_named. reflexivity.
             ++ split; [| split; [exact (started_sees t nxt X o σ σ1 x count Hop) | lia]].
                exact (sees_going known σ1 count t (kT x) calls (k x) (k x) under K cs all Hrests
                         (settled _ _) (Hk x) Hdup Hbound).
      + (* a turn of a loop *)
        destruct Hat as (k & -> & Hbody & Hk).
        refine (IH _ _ _ _ _ _ _ _ p (unfold_loop body s0 k) under K cs all _ _ _ _ _ _ Hrests _ _ Hdup Hbound H).
        * exact (settles_then _ _ _ Hsettles (settles_loop known _ _ body s0 k _ (settled _ _))).
        * apply woven_turn; assumption.
      + (* a call of a closure *)
        destruct Hat as (k & -> & Hk).
        assert (forall fuel',
                  turn T known named fuel' w nxt σ (S count) refs0 t (begun_call known count c arg kT) calls
                  = Turned s' σ' count' refs' new e -> fuel' = fuel ->
                  settles known (Call c arg k) (and_then (run c arg) k) ->
                  stepped_as w nxt σ count refs0 t (top_of calls) p under s' σ' count' refs' new e) as Quiet.
        { intros fuel' H' -> Hq. apply (stepped_as_fewer w nxt σ (S count)); [lia |].
          refine (IH _ _ _ _ _ _ _ _ p (and_then (run c arg) k) under K (count :: cs) all _ _ _ _ _ _
                    Hrests (settles_then _ _ _ Hsettles Hq) _ _ _ H').
          - exact (woven_quiet K count (run c arg) kT k cs (code_unmarked c arg) Hk).
          - cbn. constructor; [intros Hin; apply Hbound in Hin; lia | exact Hdup].
          - intros m [<- | Hm]; [lia | apply Hbound in Hm; lia]. }
        destruct c as [d sc group | b sc | s | s on | cls].
        * refine (function_called_shape w nxt σ refs0 t calls count _ arg kT _ p k under K cs all _ _ _ _ _ _
                    Hrests Hdup Hbound Hk Hsettles I _ H). destruct arg; reflexivity.
        * destruct arg as [| | | | | | vs].
          1-6: refine (function_called_shape w nxt σ refs0 t calls count _ _ kT _ p k under K cs all _ _ _ _ _ _
                         Hrests Hdup Hbound Hk Hsettles I _ H); reflexivity.
          destruct vs as [| v vs].
          -- exact (Quiet fuel H eq_refl (settles_forced known _ _ _ _ (settled _ _))).
          -- refine (function_called_shape w nxt σ refs0 t calls count _ _ kT _ p k under K cs all _ _ _ _ _ _
                       Hrests Hdup Hbound Hk Hsettles I _ H). reflexivity.
        * destruct arg as [| | | | | | vs]; try discriminate H. destruct vs as [| on args]; [discriminate H |].
          exact (method_called_shape w nxt σ refs0 t calls count _ _ kT s on args p k under K cs all _ _ _ _ _ _
                   Hrests Hdup Hbound Hk Hsettles eq_refl H).
        * destruct arg as [| | | | | | vs]; discriminate H.
        * apply (Quiet fuel); [| reflexivity | exact (settles_init known _ _ _ _ (settled _ _))].
          destruct arg as [| | | | | | vs]; exact H.
  Qed.

  (** The first turn of a started thread is a step of the thread of calls it is: the call of what it was
      made to run. *)
  Lemma first_turn_shape w nxt σ count refs0 t th s' σ' count' refs' new e :
    s_th σ t = Some th ->
    first_turn T known named w nxt σ count refs0 t thread_main = Turned s' σ' count' refs' new e ->
    exists p, root t (t_code th) = Active t (CallOf (-1) Root) p [] /\
      stepped_as w nxt σ count refs0 t (CallOf (-1) Root) p [] s' σ' count' refs' new e.
  Proof.
    intros Hth H. unfold first_turn, thread_main in H. cbn [body_then] in H. rewrite Hth in H.
    assert (forall r, woven leaves (leaves r) (Done r) []) as Hk by (intros r; apply woven_done).
    unfold root. eexists. split; [reflexivity |].
    destruct (t_code th) as [d sc group | b sc | s | s on | cls].
    4: exact (method_called_shape w nxt σ refs0 t [] count _ _ leaves s on [] _ (fun r => Done r) [] leaves [] []
                _ _ _ _ _ _ rests_root (NoDup_nil _) (fun m (F : In m []) => False_ind _ F) Hk (settled _ _)
                (bound_method s on (VList [])) H).
    all: refine (turn_shape patience w nxt σ count refs0 t _ [] _ _ [] leaves [] [] _ _ _ _ _ _
                   rests_root (settled _ _) _ (NoDup_nil _) (fun m (F : In m []) => False_ind _ F) H);
      apply woven_call; exact Hk.
  Qed.

End Turns.

(** ** A thread's code *)

(** The state has the thread `u`, made to run `c`. *)
Definition made_for (σ : state) (u : tid) (c : code) : Prop :=
  exists thr, s_th σ u = Some thr /\ t_code thr = c.

(** A thread is made to run the same once a thread ends. *)
Lemma made_for_terminate (σ : state) (t u : tid) (c : code) : made_for σ u c -> made_for (terminate σ t) u c.
Proof.
  intros (thr & H & Hc). unfold terminate. destruct (s_th σ t) as [th |] eqn:E; [| exists thr; auto].
  unfold made_for, set_th. cbn [s_th]. unfold upd. destruct (Nat.eq_dec u t) as [-> |]; [| exists thr; auto].
  rewrite E in H. injection H as <-. eexists. split; [reflexivity | exact Hc].
Qed.

(** A thread is made to run the same once a thread's interrupt status is cleared. *)
Lemma made_for_clear (σ : state) (t u : tid) (c : code) : made_for σ u c -> made_for (clear_intr σ t) u c.
Proof.
  intros (thr & H & Hc). unfold clear_intr. destruct (s_th σ t) as [th |] eqn:E; [| exists thr; auto].
  unfold made_for, set_th. cbn [s_th]. unfold upd. destruct (Nat.eq_dec u t) as [-> |]; [| exists thr; auto].
  rewrite E in H. injection H as <-. eexists. split; [reflexivity | exact Hc].
Qed.

(** What a thread was made to run stays so under every operation. *)
Lemma oprun_made_for (t : tid) (nxt : nat) (X : Type) (o : op X) (σ σ' : state) (x : X) (u : tid) (c : code) :
  oprun t nxt o σ = Did x σ' -> made_for σ u c -> made_for σ' u c.
Proof.
  intros H Hu. destruct o; cbn in H; unfold waiting in H; crack H;
    try exact Hu; try (apply made_for_clear; exact Hu); try (apply made_for_terminate; exact Hu);
    try (destruct Hu as (thr & Hthr & Hc); unfold made_for, set_th, set_obj, set_ext; cbn [s_th]; unfold upd;
         match goal with |- context [Nat.eq_dec u ?k] => destruct (Nat.eq_dec u k) as [-> |] end;
         [| exists thr; auto]).
  all: try congruence.
  all: try (rewrite Heqo in Hthr; injection Hthr as <-; eexists; split; [reflexivity | exact Hc]).
Qed.
