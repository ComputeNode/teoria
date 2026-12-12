(** What holds at every event of a call's own (`meets`), one rule for each thing its program does next.

    A claim of code is of the events a call makes itself: "the call that adds a thread has asked the factory
    for it". It is proven of the method's program by going through the program once: at each operation, the
    rule of that operation asks that the claim hold at the operation's event, and gives what the execution
    says of that event to the rest of the program.

    `meets claim tr w0 st w`: the call, at the stage `st` before the moment `w0`, having made events of its own
    at the moments `tr` and no others, meets the claim at `w` if `w` is an event of its own. Rules:

    - `meets_from`: the claim holds at every moment from here on, whatever the program does;
    - `meets_done`: the program has its result, and its event is the call's response;
    - `meets_read`, `meets_op`: a field read, an object made, a field written;
    - `meets_called`: a call of what is outside the code, and its response;
    - `meets_method`, `meets_function`: a call of a method of the code, of a function, and its response;
    - `meets_loop`, `meets_while`: a loop, by what holds at each turn.

    `method_meets` and `function_meets` say it of a call in an execution of the code: the claim holds at every
    event the call makes itself. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia Classical.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk.
Require FrFlow.Scala.Jdk FrFlow.Code.Anf.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.

Section Logic.

  Variable T : table.
  Variable known : classes.
  Variable N : naming.
  Variable history : Z -> Event.

  (** The call: made at `i` by `a`. And what is claimed of each moment at which it makes an event itself. *)
  Variable a : Value.
  Variable i : Z.
  Variable claim : Z -> Prop.

  (** `WalkCalls.steps` of the call: from a stage before one moment to its stage before a later one. *)
  Abbreviation steps := (steps T known N history a i).
  (** `Conforms.takes` of the call: one event takes it from a stage to the next. *)
  Abbreviation takes := (takes T known N a i).
  (** `WalkCalls.quiet` of the call: no event of its own from one moment to a later one. *)
  Abbreviation quiet := (quiet history a i).

  (** The event makes the call `inv` inside the call: made, or made and responded to at once. *)
  Definition makes (e : Event) (inv : Invocation) : Prop :=
    e = Event_Invoke a (Some i) inv \/ exists r spawns, e = Event_Atomic a (Some i) inv r spawns.

  (** An event that makes a call inside the call is one of the call's own. *)
  Lemma makes_direct e inv : makes e inv -> direct a i e.
  Proof. intros [-> | (r & sp & ->)]; cbn; auto. Qed.

  (** An event makes one call. *)
  Lemma makes_one e inv inv' : makes e inv -> makes e inv' -> inv = inv'.
  Proof. intros [-> | (r & sp & ->)] [E | (r' & sp' & E)]; congruence. Qed.

  (** The call's own events before `w0` are at the moments `tr`. *)
  Definition past (w0 : Z) (tr : list Z) : Prop := forall m, m < w0 -> direct a i (history m) -> In m tr.

  (** With no event of the call's own from `w0` to `w1`, its events before `w1` are those before `w0`. *)
  Lemma past_quiet w0 w1 tr : past w0 tr -> quiet w0 w1 -> past w1 tr.
  Proof.
    intros Hp Hq m Hm Hd. destruct (Z_lt_le_dec m w0) as [Hlt | Hle]; [exact (Hp m Hlt Hd) |].
    destruct (Hq m ltac:(lia) Hd).
  Qed.

  (** One moment more: the call's own events before `w1 + 1` are at `w1` or at the moments before it. *)
  Lemma past_step w1 tr : past w1 tr -> past (w1 + 1) (w1 :: tr).
  Proof.
    intros Hp m Hm Hd. destruct (Z.eq_dec m w1) as [-> | Hne]; [left; reflexivity | right].
    apply Hp; [lia | exact Hd].
  Qed.

  (** The call, at the stage `st` before `w0` with its own events before `w0` at the moments `tr`, meets the
      claim at `w` if the event at `w` is its own. *)
  Definition meets (tr : list Z) (w0 : Z) (st : stage) (w : Z) : Prop :=
    i < w0 -> past w0 tr -> forall stw st',
      steps w0 st w stw -> direct a i (history w) -> takes w (history w) stw st' -> claim w.

  (** ** The next event of a running call, whatever it is *)

  Lemma meets_running tr w0 p w :
    (forall w1 st1, i < w1 -> w0 <= w1 -> past w1 tr -> direct a i (history w1) ->
       takes w1 (history w1) (Running p) st1 -> claim w1 /\ meets (w1 :: tr) (w1 + 1) st1 w) ->
    meets tr w0 (Running p) w.
  Proof.
    intros H Hi Hp stw st' Hs Hd Ht. pose proof (steps_later Hs) as Hle.
    apply steps_running in Hs as [[-> Hq] | (w1 & st1 & Hw & Hq & Hd1 & Ht1 & Hs)].
    - exact (proj1 (H w st' ltac:(lia) Hle (past_quiet Hp Hq) Hd Ht)).
    - exact (proj2 (H w1 st1 ltac:(lia) ltac:(lia) (past_quiet Hp Hq) Hd1 Ht1) ltac:(lia)
        (past_step (past_quiet Hp Hq)) stw st' Hs Hd Ht).
  Qed.

  (** A call that waits makes no event of its own until the response it waits for. *)
  Lemma meets_waiting tr w0 called typed k w :
    called <> i ->
    (forall w2 r spawns x, w0 <= w2 -> history w2 = Event_Respond a called r spawns -> gives N r x -> typed x ->
       meets tr (w2 + 1) (Running (k x)) w) ->
    meets tr w0 (Waiting called typed k) w.
  Proof.
    intros Hne H Hi Hp stw st' Hs Hd Ht.
    apply steps_waiting in Hs as [(-> & Hq & Hu) | (w2 & r & sp & x & Hw2 & Hq & Hu & He & Hg & Hty & Hs)].
    - exfalso. apply takes_waiting in Ht as (r & sp & x & He & _). rewrite He in Hd. destruct Hd as [_ Hd].
      exact (Hne Hd).
    - refine (H w2 r sp x ltac:(lia) He Hg Hty ltac:(lia) _ stw st' Hs Hd Ht).
      intros m Hm Hdm. destruct (Z.eq_dec m w2) as [-> | Hn].
      + exfalso. rewrite He in Hdm. destruct Hdm as [_ Hdm]. exact (Hne Hdm).
      + apply (past_quiet Hp Hq); [lia | exact Hdm].
  Qed.

  (** ** The rules *)

  (** What is claimed holds at every moment from `w0` on: nothing is left to go through. *)
  Lemma meets_from tr w0 st w : (forall k, w0 <= k -> claim k) -> meets tr w0 st w.
  Proof. intros H _ _ stw st' Hs _ _. apply H. exact (steps_later Hs). Qed.

  (** The program has its result: its event is the call's response, with that result. *)
  Lemma meets_done tr w0 (x : res) w :
    (forall r, w0 <= w -> past w tr -> history w = Event_Respond a i r [] -> gives N r x -> claim w) ->
    meets tr w0 (Running (Done x)) w.
  Proof.
    intros H Hi Hp stw st' Hs Hd Ht. pose proof (steps_later Hs) as Hle.
    apply step_done in Hs as [[-> Hq] | (w1 & r & _ & _ & _ & _ & -> & _)].
    - apply takes_done in Ht as (r & He & Hg & _). exact (H r Hle (past_quiet Hp Hq) He Hg).
    - destruct (takes_ended Ht).
  Qed.

  (** An operation on an object of the code. *)
  Lemma meets_op tr w0 X (o : Machine.op code obj X) (k : X -> program res) w :
    ~ outside_call o -> ~ unsaid o ->
    (forall w1 x, w0 <= w1 -> past w1 tr -> op_event T known N a i o x (history w1) ->
       claim w1 /\ meets (w1 :: tr) (w1 + 1) (Running (k x)) w) ->
    meets tr w0 (Running (Perform o k)) w.
  Proof.
    intros Hext Hsaid H. apply meets_running. intros w1 st1 _ Hw1 Hp _ Ht.
    apply (takes_op_of Hext Hsaid) in Ht as (x & Hop & ->). exact (H w1 x Hw1 Hp Hop).
  Qed.

  (** A field of an object is read: the value read is of the field's type. *)
  Lemma meets_read tr w0 yh cls r f (k : exn + val -> program res) w :
    names N yh (vref cls r) ->
    (forall w1 v y, w0 <= w1 -> past w1 tr -> names N y v -> field_typed T known cls f v ->
       history w1 = Event_Read a (Some i) yh (field_label T cls f) y ->
       claim w1 /\ meets (w1 :: tr) (w1 + 1) (Running (k (inr v))) w) ->
    meets tr w0 (Running (Perform (ObjGet r f) k)) w.
  Proof.
    intros Hyh H. apply meets_running. intros w1 st1 _ Hw1 Hp _ Ht.
    apply takes_read in Ht as (v & y & yo & Hyo & Hy & Hty & He & ->).
    destruct (read_place Hyh Hyo) as [-> Hcls]. rewrite Hcls in Hty, He. exact (H w1 v y Hw1 Hp Hy Hty He).
  Qed.

  (** A call of what is outside the code: made at `w1`, and responded to before `w2` with a result of the
      type its signature says. *)
  Lemma meets_called tr w0 m args (k : res -> program res) w :
    (forall w1 ys, w0 <= w1 -> past w1 tr -> Forall2 (names N) ys args ->
       makes (history w1) (Invocation_mk m ys) ->
       claim w1 /\
       forall w2 r x, w1 < w2 -> done_inside history a i m ys w1 r w2 -> gives N r x -> returns known m x ->
         meets (w1 :: tr) w2 (Running (k x)) w) ->
    meets tr w0 (Running (Perform (ExtCall 0 m args) k)) w.
  Proof.
    intros H. apply meets_running. intros w1 st1 Hi Hw1 Hp _ Ht.
    apply takes_outside in Ht as (ys & Hys & [[He ->] | (r & sp & x & He & Hg & Hr & ->)]).
    - destruct (H w1 ys Hw1 Hp Hys (or_introl He)) as [Hc Hk]. split; [exact Hc |].
      apply meets_waiting; [lia |]. intros w2 r sp x Hw2 He2 Hg Hty.
      apply (Hk (w2 + 1) r x); [lia | | exact Hg | exact Hty].
      right. replace (w2 + 1 - 1) with w2 by lia. split; [exact He | split; [lia | exists sp; exact He2]].
    - destruct (H w1 ys Hw1 Hp Hys (or_intror (ex_intro _ r (ex_intro _ sp He)))) as [Hc Hk].
      split; [exact Hc |]. apply (Hk (w1 + 1) r x); [lia | | exact Hg | exact Hr].
      left. exists sp. split; [exact He | reflexivity].
  Qed.

  (** A call of a method of the code: made at `w1`, responded to at `w2`. *)
  Lemma meets_method_typed tr w0 s on args (k : res -> program res) m w :
    label_of s = m ->
    (forall w1 ys, w0 <= w1 -> past w1 tr -> Forall2 (names N) ys (receiver on ++ args) ->
       history w1 = Event_Invoke a (Some i) (Invocation_mk m ys) ->
       claim w1 /\
       forall w2 r spawns x, w1 < w2 -> history w2 = Event_Respond a w1 r spawns -> gives N r x ->
         returns known m x -> meets (w1 :: tr) (w2 + 1) (Running (k x)) w) ->
    meets tr w0 (Running (Call (Method s) (VList (on :: args)) k)) w.
  Proof.
    intros <- H. apply meets_running. intros w1 st1 Hi Hw1 Hp _ Ht.
    apply takes_method_call in Ht as (ys & Hys & He & ->). destruct (H w1 ys Hw1 Hp Hys He) as [Hc Hk].
    split; [exact Hc |]. apply meets_waiting; [lia |]. intros w2 r sp x Hw2 He2 Hg Hty.
    exact (Hk w2 r sp x ltac:(lia) He2 Hg Hty).
  Qed.

  (** The same, with nothing said of what the call gives. *)
  Lemma meets_method tr w0 s on args (k : res -> program res) m w :
    label_of s = m ->
    (forall w1 ys, w0 <= w1 -> past w1 tr -> Forall2 (names N) ys (receiver on ++ args) ->
       history w1 = Event_Invoke a (Some i) (Invocation_mk m ys) ->
       claim w1 /\
       forall w2 r spawns x, w1 < w2 -> history w2 = Event_Respond a w1 r spawns -> gives N r x ->
         meets (w1 :: tr) (w2 + 1) (Running (k x)) w) ->
    meets tr w0 (Running (Call (Method s) (VList (on :: args)) k)) w.
  Proof.
    intros E H. apply (meets_method_typed E). intros w1 ys Hw1 Hp Hys He.
    destruct (H w1 ys Hw1 Hp Hys He) as [Hc Hk]. split; [exact Hc |].
    intros w2 r sp x Hw2 He2 Hg _. exact (Hk w2 r sp x Hw2 He2 Hg).
  Qed.

  (** A call of a function. *)
  Lemma meets_function tr w0 c arg (k : res -> program res) w :
    applied c arg ->
    (forall w1 m y ys, w0 <= w1 -> past w1 tr -> called_as c arg m -> names N y (VCode c) ->
       Forall2 (names N) ys (arguments arg) ->
       history w1 = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) ->
       claim w1 /\
       forall w2 r spawns x, w1 < w2 -> history w2 = Event_Respond a w1 r spawns -> gives N r x ->
         meets (w1 :: tr) (w2 + 1) (Running (k x)) w) ->
    meets tr w0 (Running (Call c arg k)) w.
  Proof.
    intros Hc H. apply meets_running. intros w1 st1 Hi Hw1 Hp _ Ht.
    apply (takes_function_call Hc) in Ht as (m & y & ys & Hm & Hy & Hys & He & ->).
    destruct (H w1 m y ys Hw1 Hp Hm Hy Hys He) as [Hcl Hk]. split; [exact Hcl |].
    apply meets_waiting; [lia |]. intros w2 r sp x Hw2 He2 Hg _. exact (Hk w2 r sp x ltac:(lia) He2 Hg).
  Qed.

  (** ** A loop

      A turn of a loop is its body, and then the loop again or what follows it. What holds of the loop from
      each turn on (`J`) is shown of one turn, taking it of every later one. A turn makes an event. *)

  (** A running call that makes no event of its own from `w0` to `w` runs the same program before `w`. *)
  Lemma steps_quiet p w0 w : w0 <= w -> quiet w0 w -> steps w0 (Running p) w (Running p).
  Proof.
    intros Hle Hq. remember (Z.to_nat (w - w0)) as n eqn:En. revert w0 Hle Hq En.
    induction n as [| n IH]; intros w0 Hle Hq En.
    - replace w0 with w by lia. apply steps_here.
    - apply steps_other; [intros [Hd | []]; exact (Hq w0 ltac:(lia) Hd) |].
      apply IH; [lia | intros v Hv; apply Hq; lia | lia].
  Qed.

  (** A call that goes from one moment to a second, and from the second to a third, goes from the first to the
      third. *)
  Lemma steps_then w0 st0 w1 st1 w st : steps w0 st0 w1 st1 -> steps w1 st1 w st -> steps w0 st0 w st.
  Proof.
    induction 1 as [w' st' | w0 st0 w' st' Hn _ IH | w0 st0 st1' w' st' Hi Ht _ IH]; intros Hs.
    - exact Hs.
    - apply steps_other; [exact Hn | exact (IH Hs)].
    - eapply steps_own; [exact Hi | exact Ht | exact (IH Hs)].
  Qed.

  (** A program that takes each event another takes meets what the other meets. *)
  Lemma meets_alike tr w0 p q w :
    (forall v e st, takes v e (Running p) st -> takes v e (Running q) st) ->
    meets tr w0 (Running q) w -> meets tr w0 (Running p) w.
  Proof.
    intros Hpq H Hi Hp stw st' Hs Hd Ht. pose proof (steps_later Hs) as Hle.
    apply steps_running in Hs as [[-> Hq] | (w1 & st1 & Hw & Hq & Hd1 & Ht1 & Hs)].
    - exact (H Hi Hp (Running q) st' (steps_quiet q Hle Hq) Hd (Hpq _ _ _ Ht)).
    - refine (H Hi Hp stw st' (steps_then (@steps_quiet q w0 w1 ltac:(lia) Hq) _) Hd Ht).
      eapply steps_own; [left; exact Hd1 | exact (Hpq _ _ _ Ht1) | exact Hs].
  Qed.

  (** What a loop does next, where that is no loop, is what its turn unfolded does next. *)
  Lemma settles_turn S B (body : S -> Machine.program code obj (S + B)) s (k : B -> program res) q :
    settles known (Loop body s k) q -> (match q with Loop _ _ _ => False | _ => True end) ->
    settles known (unfold_loop body s k) q.
  Proof.
    intros H Hn. remember (Loop body s k) as p eqn:E.
    destruct H as [p | S' B' body' s' k' p H | cls arg k' p H | b sc k' p H];
      [subst p; destruct Hn | | discriminate E | discriminate E].
    injection E. intros Hk Hs Hb HB HS. subst S' B'.
    repeat match goal with E : existT _ _ _ = existT _ _ _ |- _ =>
      apply Dependent.EqdepTheory.inj_pair2 in E end.
    subst. exact H.
  Qed.

  (** An event that a loop takes, its turn unfolded takes, to the same stage. *)
  Lemma takes_loop S B (body : S -> Machine.program code obj (S + B)) s (k : B -> program res) w e st :
    takes w e (Running (Loop body s k)) st -> takes w e (Running (unfold_loop body s k)) st.
  Proof.
    intros H. inversion H; subst.
    - eapply takes_op; [apply settles_turn; [eassumption | exact I] | eassumption].
    - eapply takes_invoke; [apply settles_turn; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_atomic; [apply settles_turn; [eassumption | exact I] | eassumption | reflexivity |
        eassumption | eassumption].
    - eapply takes_method; [apply settles_turn; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_function; [apply settles_turn; [eassumption | exact I] | eassumption | eassumption |
        eassumption | eassumption | reflexivity].
    - eapply takes_end; [apply settles_turn; [eassumption | exact I] | reflexivity | eassumption].
    - eapply takes_unsaid; [apply settles_turn; [eassumption | exact I] | eassumption].
  Qed.

  (** A loop meets the claim from where `J` holds, if a turn unfolded where `J` holds meets it, given that
      the loop meets it wherever `J` holds later. *)
  Lemma meets_loop S B (body : S -> Machine.program code obj (S + B)) (k : B -> program res)
      (J : list Z -> Z -> S -> Prop) w :
    (forall tr1 w1 s1, J tr1 w1 s1 ->
       (forall tr2 w2 s2, w1 < w2 -> J tr2 w2 s2 -> meets tr2 w2 (Running (Loop body s2 k)) w) ->
       meets tr1 w1 (Running (unfold_loop body s1 k)) w) ->
    forall tr0 w0 s0, J tr0 w0 s0 -> meets tr0 w0 (Running (Loop body s0 k)) w.
  Proof.
    intros H.
    assert (forall (n : nat) tr0 w0 s0, w - w0 < Z.of_nat n -> J tr0 w0 s0 ->
      meets tr0 w0 (Running (Loop body s0 k)) w) as Hn.
    { induction n as [| n IH]; intros tr0 w0 s0 Hlt HJ.
      - intros _ _ stw st' Hs. pose proof (steps_later Hs). lia.
      - apply meets_alike with (q := unfold_loop body s0 k); [intros v e st; apply takes_loop |].
        apply (H tr0 w0 s0 HJ). intros tr2 w2 s2 Hw2 HJ2. apply IH; [lia | exact HJ2]. }
    intros tr0 w0 s0. apply (Hn (Z.to_nat (w - w0 + 1))). lia.
  Qed.

  (** A loop of the code (`Anf.While`): what holds where each turn begins (`J`) is met by every turn, taken
      from the head until the walk is back at it. The locals are at each turn what they were at the first:
      what a turn binds is in scope in that turn only. *)
  Lemma meets_while (J : list Z -> Z -> Prop) (condition body : program (outcome val))
      (k : outcome val -> program res) w :
    (forall tr1 w1, J tr1 w1 ->
       (forall tr2 w2, w1 < w2 -> J tr2 w2 ->
          meets tr2 w2 (Running (Loop (Anf.turn condition body) tt k)) w) ->
       meets tr1 w1 (Running (unfold_loop (Anf.turn condition body) tt k)) w) ->
    forall tr0 w0, J tr0 w0 -> meets tr0 w0 (Running (Loop (Anf.turn condition body) tt k)) w.
  Proof.
    intros H tr0 w0 HJ.
    apply (@meets_loop _ _ (Anf.turn condition body) k (fun tr w' _ => J tr w') w); [| exact HJ].
    intros tr1 w1 [] HJ1 IH. apply (H tr1 w1 HJ1). intros tr2 w2 Hw2 HJ2. apply (IH tr2 w2 tt Hw2 HJ2).
  Qed.

  (** An initialiser run where an object is made makes no event of its own: what it runs is what comes next. *)
  Lemma settles_made cls arg (k : res -> program res) q :
    settles known (Call (Init cls) arg k) q -> (match q with Call (Init _) _ _ => False | _ => True end) ->
    settles known (and_then (run known (Init cls) arg) k) q.
  Proof.
    intros H Hn. remember (Call (Init cls) arg k) as p eqn:E.
    destruct H as [p | S' B' body' s' k' p H | cls' arg' k' p H | b sc k' p H];
      [subst p; destruct Hn | discriminate E | | discriminate E].
    injection E as -> -> ->. exact H.
  Qed.

  (** An argument that a primitive takes by name is evaluated where it stands: no event of its own either. *)
  Lemma settles_stood b sc (k : res -> program res) q :
    settles known (Call (Thunk b sc) (VList []) k) q ->
    (match q with Call (Thunk _ _) (VList []) _ => False | _ => True end) ->
    settles known (and_then (run known (Thunk b sc) (VList [])) k) q.
  Proof.
    intros H Hn. remember (Call (Thunk b sc) (VList []) k) as p eqn:E.
    destruct H as [p | S' B' body' s' k' p H | cls' arg' k' p H | b' sc' k' p H];
      [subst p; destruct Hn | discriminate E | discriminate E |].
    injection E as -> -> ->. exact H.
  Qed.

  (** An event that a call of an initialiser takes, the initialiser's program followed by the rest takes. *)
  Lemma takes_made cls arg (k : res -> program res) w e st :
    takes w e (Running (Call (Init cls) arg k)) st -> takes w e (Running (and_then (run known (Init cls) arg) k)) st.
  Proof.
    intros H. inversion H; subst.
    - eapply takes_op; [apply settles_made; [eassumption | exact I] | eassumption].
    - eapply takes_invoke; [apply settles_made; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_atomic; [apply settles_made; [eassumption | exact I] | eassumption | reflexivity |
        eassumption | eassumption].
    - eapply takes_method; [apply settles_made; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_function; [apply settles_made; [eassumption |] | eassumption | eassumption |
        eassumption | eassumption | reflexivity].
      match goal with Hc : applied ?c _ |- _ => destruct c; try destruct Hc; exact I end.
    - eapply takes_end; [apply settles_made; [eassumption | exact I] | reflexivity | eassumption].
    - eapply takes_unsaid; [apply settles_made; [eassumption | exact I] | eassumption].
  Qed.

  (** An initialiser run where an object is made: the call meets what the initialiser's program, followed by
      the rest, meets. *)
  Lemma meets_made tr w0 cls arg (k : res -> program res) w :
    meets tr w0 (Running (and_then (run known (Init cls) arg) k)) w -> meets tr w0 (Running (Call (Init cls) arg k)) w.
  Proof. apply meets_alike. intros v e st. apply takes_made. Qed.

  (** An event that an argument evaluated where it stands takes, its program followed by the rest takes. *)
  Lemma takes_stood b sc (k : res -> program res) w e st :
    takes w e (Running (Call (Thunk b sc) (VList []) k)) st ->
    takes w e (Running (and_then (run known (Thunk b sc) (VList [])) k)) st.
  Proof.
    intros H. inversion H; subst.
    - eapply takes_op; [apply settles_stood; [eassumption | exact I] | eassumption].
    - eapply takes_invoke; [apply settles_stood; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_atomic; [apply settles_stood; [eassumption | exact I] | eassumption | reflexivity |
        eassumption | eassumption].
    - eapply takes_method; [apply settles_stood; [eassumption | exact I] | eassumption | reflexivity].
    - eapply takes_function; [apply settles_stood; [eassumption |] | eassumption | eassumption |
        eassumption | eassumption | reflexivity].
      match goal with Hc : applied ?c ?arg |- _ =>
        destruct c; try destruct Hc; try exact I; destruct arg as [| | | | | | vs]; try exact I;
        destruct vs; [destruct Hc | exact I] end.
    - eapply takes_end; [apply settles_stood; [eassumption | exact I] | reflexivity | eassumption].
    - eapply takes_unsaid; [apply settles_stood; [eassumption | exact I] | eassumption].
  Qed.

  (** An argument evaluated where it stands: the call meets what the argument's program, followed by the rest,
      meets. *)
  Lemma meets_stood tr w0 b sc (k : res -> program res) w :
    meets tr w0 (Running (and_then (run known (Thunk b sc) (VList [])) k)) w ->
    meets tr w0 (Running (Call (Thunk b sc) (VList []) k)) w.
  Proof. apply meets_alike. intros v e st. apply takes_stood. Qed.

  (** ** A call in an execution of the code *)

  Hypothesis conformed : conforms T known N history.

  (** A call of the constructor of a class of the code meets a claim at every event of its own, if what making
      an object of the class runs does. *)
  Lemma constructor_meets inside cls c signature ys :
    history i = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
    class_of T cls = Some c -> is_module c = false ->
    (forall args w, Forall2 (names N) ys args ->
       match class_ctor c with Some ctor => passed known ctor args | None => True end ->
       meets [] (i + 1) (Running (constructs T cls args)) w) ->
    forall w, direct a i (history w) -> claim w.
  Proof.
    intros He Hc Hm H w Hdir.
    destruct (constructor_steps conformed cls signature He Hc Hm)
      as (args & at_ & Hargs & Hp & Hlater & Hsteps & Htakes).
    pose proof (Hlater w Hdir) as Hw.
    refine (H args w Hargs Hp ltac:(lia) _ (at_ w) (at_ (w + 1)) (Hsteps w Hw) Hdir
      (Htakes w Hw (or_introl Hdir))).
    intros m Hm' Hdm. pose proof (Hlater m Hdm). lia.
  Qed.

  (** A call of a method of the code meets a claim at every event of its own, if its program does. *)
  Lemma method_meets inside s cls r d y ys :
    history i = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
    names N y (vref cls r) -> impl T cls s = Some d ->
    (forall args w, Forall2 (names N) ys args -> passed known d args ->
       meets [] (i + 1) (Running (run known (Method s) (VList (vref cls r :: args)))) w) ->
    forall w, direct a i (history w) -> claim w.
  Proof.
    intros He Hy Hd H w Hdir.
    destruct (method_steps conformed s He Hy Hd) as (args & at_ & Hargs & Hp & Hlater & Hsteps & Htakes).
    pose proof (Hlater w Hdir) as Hw.
    refine (H args w Hargs Hp ltac:(lia) _ (at_ w) (at_ (w + 1)) (Hsteps w Hw) Hdir
      (Htakes w Hw (or_introl Hdir))).
    intros m Hm Hdm. pose proof (Hlater m Hdm). lia.
  Qed.

  (** A call of a method of an object of the code that is alone of its class. *)
  Lemma module_meets inside owner name signature c d ys :
    history i = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
    class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
    impl T owner (Member owner name signature) = Some d ->
    (forall args w, Forall2 (names N) ys args -> passed known d args ->
       meets [] (i + 1)
         (Running (run known (Method (Member owner name signature)) (VList (module_val T owner :: args)))) w) ->
    forall w, direct a i (history w) -> claim w.
  Proof.
    intros He Hc Hm Ha Hd H w Hdir.
    destruct (module_steps conformed owner name signature He Hc Hm Ha Hd)
      as (args & at_ & Hargs & Hp & Hlater & Hsteps & Htakes).
    pose proof (Hlater w Hdir) as Hw.
    refine (H args w Hargs Hp ltac:(lia) _ (at_ w) (at_ (w + 1)) (Hsteps w Hw) Hdir
      (Htakes w Hw (or_introl Hdir))).
    intros m Hm' Hdm. pose proof (Hlater m Hdm). lia.
  Qed.

  (** A call of a function the code wrote. *)
  Lemma function_meets inside m c y ys :
    history i = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
    applies known m = true -> names N y (VCode c) -> written known c ->
    (forall args w, Forall2 (names N) ys args -> given known c args ->
       meets [] (i + 1) (Running (run known c (VList args))) w) ->
    forall w, direct a i (history w) -> claim w.
  Proof.
    intros He Hm Hy Hc H w Hdir.
    destruct (function_steps conformed He Hm Hy Hc) as (args & at_ & Hargs & Hgiven & Hlater & Hsteps & Htakes).
    pose proof (Hlater w Hdir) as Hw.
    refine (H args w Hargs Hgiven ltac:(lia) _ (at_ w) (at_ (w + 1)) (Hsteps w Hw) Hdir
      (Htakes w Hw (or_introl Hdir))).
    intros k Hk Hdk. pose proof (Hlater k Hdk). lia.
  Qed.

End Logic.

Arguments method_meets {T known N history a i} claim conformed {inside} s {cls r d y ys} _ _ _ _ w _.
Arguments module_meets {T known N history a i} claim conformed {inside} owner name signature {c d ys}
  _ _ _ _ _ _ w _.
Arguments function_meets {T known N history a i} claim conformed {inside m c y ys} _ _ _ _ _ w _.
Arguments constructor_meets {T known N history a i} claim conformed {inside} cls {c} signature {ys}
  _ _ _ _ w _.
