(** Each call of the code does what `Conforms` says: its events are the steps of its program.

    `Follows.calls_follow_at` says it of the machine's history: each call recorded has a stage before each
    thing the history has, and what that thing is to the call takes it to its next stage. `Events.events`
    writes the history as the events of an execution, one at each place. Here the two are put together: the
    call made at the moment `i` by the thread named `a` follows its program in the sense of `Conforms.follows`
    (`call_follows`).

    What is used of the run is what the theorems of `Jvm/` and `Sound.run_sound` give of its history, and that
    the history passes what is asked of it (`Asked.asked`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events FrFlow.Bridge.Asked.
Require Import FrFlow.Bridge.Objects FrFlow.Bridge.Sound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

#[local] Arguments Follows.inside {code obj} t past.
#[local] Arguments Follows.stacks {code obj} past.
#[local] Arguments Follows.part_at {code obj} c past j.
#[local] Arguments Follows.part {code obj} c calls e.
#[local] Arguments Follows.enters {code obj} t calls e.
#[local] Arguments begins {code obj} e.
#[local] Arguments Follows.settles {code obj} I traced _ _.
#[local] Arguments Follows.steps {code obj} I traced _ _ _.
#[local] Arguments Follows.takes {code obj} I traced _ _ _.
#[local] Arguments Follows.Runs {code obj} p.
#[local] Arguments Follows.Waits {code obj} c k.
#[local] Arguments Follows.Over {code obj}.
#[local] Arguments Follows.part_elsewhere {code obj} c calls e _ _.
#[local] Arguments Follows.inside_more {code obj} t past x.
#[local] Arguments began_by {code obj} t c past.
#[local] Arguments begun_app {code obj} l l'.
#[local] Arguments answered_app {code obj} l l'.
#[local] Arguments in_begun {code obj} past t c _.

(** ** Histories *)

(** A history is what it has before a place, the thing at the place, and what it has after. *)
Lemma split_at {A : Type} (l : list A) (j : nat) (x : A) :
  nth_error l j = Some x -> l = firstn j l ++ x :: skipn (S j) l.
Proof.
  revert j. induction l as [| a l IH]; intros [| j] H; try discriminate H; cbn in *.
  - injection H as <-. reflexivity.
  - f_equal. apply IH. exact H.
Qed.

(** A call a thread is in was begun. *)
Lemma inside_begun (t : tid) (p : mhistory) (c : nat) : In c (Follows.inside t p) -> In c (begun p).
Proof.
  induction p as [| [t' e] p IH] using rev_ind; [intros [] |].
  rewrite Follows.inside_more, begun_app. unfold Follows.enters. cbn [fst snd].
  intros H. apply in_or_app. destruct (Nat.eqb t' t); [| left; exact (IH H)].
  destruct e as [X o x | c' f arg | c' label args | c' r]; cbn in *.
  - left. exact (IH H).
  - destruct H as [<- | H]; [right; left; reflexivity | left; exact (IH H)].
  - destruct H as [<- | H]; [right; left; reflexivity | left; exact (IH H)].
  - left. apply IH. destruct (Follows.inside t p); [destruct H | right; exact H].
Qed.

(** The place of a call's beginning, counted from `k`, is a place of the history where an event begins it. *)
Lemma place_of_found (p : mhistory) (c k j : nat) :
  place_of p c k = Some j ->
  (k <= j)%nat /\ exists t e, nth_error p (j - k) = Some (t, e) /\ begins e = Some c.
Proof.
  revert k. induction p as [| [t e] p IH]; intros k; cbn; [discriminate |].
  destruct (begins e) as [c' |] eqn:B.
  - destruct (Nat.eqb c' c) eqn:E.
    + intros [= <-]. apply Nat.eqb_eq in E. subst c'. split; [lia |]. rewrite Nat.sub_diag.
      exists t, e. split; [reflexivity | exact B].
    + intros H. destruct (IH (S k) H) as (L & t' & e' & Hn & Hb). split; [lia |].
      exists t', e'. replace (j - k)%nat with (S (j - S k)) by lia. auto.
  - intros H. destruct (IH (S k) H) as (L & t' & e' & Hn & Hb). split; [lia |].
    exists t', e'. replace (j - k)%nat with (S (j - S k)) by lia. auto.
Qed.

(** Where no two calls of a history have the same number, the place of a call's beginning is the place of
    the event that begins it. *)
Lemma place_of_begins (p : mhistory) (c j : nat) (t : tid) (e : mevent) (k : nat) :
  NoDup (begun p) -> nth_error p j = Some (t, e) -> begins e = Some c -> place_of p c k = Some (k + j)%nat.
Proof.
  revert j k. induction p as [| [t' e'] p IH]; intros j k N Hn Hb; [destruct j; discriminate Hn |].
  change ((t', e') :: p) with ([(t', e')] ++ p) in N. rewrite (begun_app [(t', e')] p) in N.
  destruct j as [| j]; cbn [nth_error place_of] in *.
  - injection Hn as -> ->. rewrite Hb, Nat.eqb_refl. f_equal. lia.
  - assert (In c (begun p)) as Hin.
    { apply nth_error_In in Hn. apply (in_begun p t c). exists e. auto. }
    destruct (begins e') as [c' |] eqn:B.
    + assert (c' <> c) as Ne.
      { intros ->. assert (begun [(t', e')] = [c]) as Eb
          by (destruct e'; cbn in B; try discriminate; injection B as <-; reflexivity).
        rewrite Eb in N. cbn in N. inversion N. contradiction. }
      replace (Nat.eqb c' c) with false by (symmetry; apply Nat.eqb_neq; exact Ne).
      rewrite (IH j (S k)); [f_equal; lia | | exact Hn | exact Hb]. eapply NoDup_app_remove_l. exact N.
    + rewrite (IH j (S k)); [f_equal; lia | | exact Hn | exact Hb]. eapply NoDup_app_remove_l. exact N.
Qed.

(** A call begun in a history has a place there. *)
Lemma place_of_some (p : mhistory) (c k : nat) : In c (begun p) -> exists j, place_of p c k = Some j.
Proof.
  revert k. induction p as [| [t e] p IH]; intros k; [intros [] |].
  change ((t, e) :: p) with ([(t, e)] ++ p). rewrite begun_app. cbn [place_of app]. intros H.
  destruct (begins e) as [c' |] eqn:B.
  - destruct (Nat.eqb c' c) eqn:E; [eauto |]. apply in_app_or in H. destruct H as [H | H]; [| exact (IH (S k) H)].
    destruct e; cbn in B, H; try discriminate; injection B as <-; destruct H as [-> | []];
      rewrite Nat.eqb_refl in E; discriminate E.
  - apply in_app_or in H. destruct H as [H | H]; [| exact (IH (S k) H)].
    destruct e; cbn in B, H; try discriminate; destruct H.
Qed.

(** The moment of a call is a place where an event begins it, or -1. *)
Lemma moment_place (p : mhistory) (c : nat) (k : nat) :
  moment p c = Z.of_nat k -> exists t e, nth_error p k = Some (t, e) /\ begins e = Some c.
Proof.
  unfold moment. destruct (place_of p c 0) as [j |] eqn:E; [| lia]. intros H.
  assert (j = k) as -> by lia. destruct (place_of_found p c 0 k E) as (_ & t & e & Hn & Hb).
  rewrite Nat.sub_0_r in Hn. eauto.
Qed.

(** Two calls made at the same moment are the same call. *)
Lemma moment_one (p : mhistory) (c c' : nat) : In c (begun p) -> moment p c = moment p c' -> c = c'.
Proof.
  intros Hin E. destruct (place_of_some p c 0 Hin) as [j Ej].
  assert (moment p c = Z.of_nat j) as Mc by (unfold moment; rewrite Ej; reflexivity).
  destruct (moment_place p c j Mc) as (t & e & Hn & Hb).
  rewrite Mc in E. symmetry in E. destruct (moment_place p c' j E) as (t' & e' & Hn' & Hb').
  rewrite Hn in Hn'. injection Hn' as _ <-. rewrite Hb in Hb'. injection Hb' as ->. reflexivity.
Qed.

(** The moment of a call begun in a history is its moment in a longer one. *)
Lemma moment_more (p more : mhistory) (c : nat) : In c (begun p) -> moment (p ++ more) c = moment p c.
Proof.
  intros Hin. destruct (place_of_some p c 0 Hin) as [j Ej]. unfold moment.
  rewrite (place_of_more p more c 0 j Ej), Ej. reflexivity.
Qed.

Section Follow.

  Variable T : table.
  Variable known : classes.
  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).
  (** The state the run began in. *)
  Variable σ0 : state.

  (** The history of the run, and what the run gives of it. *)
  Variable h : mhistory.
  Hypothesis stacked : forall p more, h = p ++ more -> Follows.stacks p.
  Hypothesis begun_once : NoDup (begun h).
  Hypothesis ended_once : NoDup (Tracing.answered h).
  Hypothesis asked_all : asked T known σ0 h = true.
  Hypothesis sound_all : sound σ0 h.

  (** The references the history gives, and a naming of them. *)
  Local Abbreviation R := (refs known σ0 h).
  Variable N : naming.
  Hypothesis named_all : forall v, has_name R v -> names N (name_of R v) v.

  (** The execution: the event at each moment. *)
  Definition H : Z -> Event := history_of (events_with T known σ0 R h).

  (** The event at a place of the history. *)
  Lemma H_at (j : nat) (t : tid) (e : mevent) :
    nth_error h j = Some (t, e) -> H (Z.of_nat j) = event_at T known σ0 R (firstn j h) t e.
  Proof.
    intros E. unfold H, history_of. destruct (Z.of_nat j <? 0) eqn:L; [apply Z.ltb_lt in L; lia |].
    rewrite Nat2Z.id. apply event_nth. exact E.
  Qed.

  (** Nothing happens before the history, nor after. *)
  Lemma H_none (w : Z) : w < 0 \/ Z.of_nat (List.length h) <= w -> H w = Event_Stutter.
  Proof.
    intros [L | L]; unfold H, history_of.
    - apply Z.ltb_lt in L. rewrite L. reflexivity.
    - destruct (w <? 0); [reflexivity |]. apply nth_overflow. rewrite events_length. lia.
  Qed.

  (** Where something happens, the history has something. *)
  Lemma happened (w : Z) :
    H w <> Event_Stutter -> exists j t e, w = Z.of_nat j /\ nth_error h j = Some (t, e).
  Proof.
    intros Hne. destruct (Z_lt_ge_dec w 0) as [L | L]; [rewrite H_none in Hne by lia; contradiction |].
    destruct (Z_lt_ge_dec w (Z.of_nat (List.length h))) as [L' | L'];
      [| rewrite H_none in Hne by lia; contradiction].
    exists (Z.to_nat w). destruct (nth_error h (Z.to_nat w)) as [[t e] |] eqn:E.
    - exists t, e. split; [lia | reflexivity].
    - apply nth_error_None in E. lia.
  Qed.

  (** What holds of the calls the threads are in, after each part of the history. *)
  Lemma stacks_before (j : nat) : Follows.stacks (firstn j h).
  Proof. apply (stacked (firstn j h) (skipn j h)). symmetry. apply firstn_skipn. Qed.

  (** The calls begun in a part of the history are begun once. *)
  Lemma begun_before (j : nat) : NoDup (begun (firstn j h)).
  Proof.
    pose proof begun_once as N0. rewrite <- (firstn_skipn j h), begun_app in N0.
    eapply NoDup_app_remove_r. exact N0.
  Qed.

  (** ** Names *)

  (** The references of a longer history are those of the history, and more. *)
  Lemma refs_grow (p more : mhistory) : exists extra, refs known σ0 (p ++ more) = refs known σ0 p ++ extra.
  Proof.
    induction more as [| [t e] more IH] using rev_ind.
    - exists []. rewrite !app_nil_r. reflexivity.
    - destruct IH as [extra E]. rewrite app_assoc, refs_more, E.
      destruct (extend_more (refs known σ0 p ++ extra) (mentions known σ0 (p ++ more) t e)) as [more' ->].
      exists (extra ++ more'). rewrite app_assoc. reflexivity.
  Qed.

  (** Each value the event at a place names has a name. *)
  Lemma named_at (j : nat) (t : tid) (e : mevent) (v : val) :
    nth_error h j = Some (t, e) -> In v (mentions known σ0 (firstn j h) t e) -> has_name R v.
  Proof.
    intros E Hin. pose proof (split_at h j (t, e) E) as Sp.
    change ((t, e) :: skipn (S j) h) with ([(t, e)] ++ skipn (S j) h) in Sp. rewrite app_assoc in Sp.
    destruct (refs_grow (firstn j h ++ [(t, e)]) (skipn (S j) h)) as [extra Ex]. rewrite <- Sp in Ex.
    rewrite Ex, refs_more. apply has_name_more. apply extend_names. exact Hin.
  Qed.

  (** A thread, as the events write it. *)
  Definition who (t : tid) : Value := name_of R (VTid t).

  (** The thread of the event at a place is named. *)
  Lemma who_named (j : nat) (t : tid) (e : mevent) : nth_error h j = Some (t, e) -> names N (who t) (VTid t).
  Proof. intros E. apply named_all. apply (named_at j t e); [exact E | left; reflexivity]. Qed.

  (** Two threads of the history written the same are the same thread. *)
  Lemma one_thread (j j' : nat) (t t' : tid) (e e' : mevent) :
    nth_error h j = Some (t, e) -> nth_error h j' = Some (t', e') -> who t = who t' -> t = t'.
  Proof.
    intros E E' W. pose proof (who_named j t e E) as Nt. pose proof (who_named j' t' e' E') as Nt'.
    rewrite W in Nt. pose proof (names_one N _ _ _ Nt Nt') as Eq. injection Eq as ->. reflexivity.
  Qed.

  (** ** Moments *)

  (** The moment of the call an event begins is the event's place. *)
  Lemma moment_begins (j : nat) (t : tid) (e : mevent) (c : nat) :
    nth_error h j = Some (t, e) -> begins e = Some c -> moment h c = Z.of_nat j.
  Proof.
    intros E B. unfold moment. rewrite (place_of_begins h c j t e 0 begun_once E B). reflexivity.
  Qed.

  (** The moment of a call begun before a place is its moment in the part of the history before the place. *)
  Lemma moment_before (j : nat) (c : nat) : In c (begun (firstn j h)) -> moment (firstn j h) c = moment h c.
  Proof.
    intros Hin. rewrite <- (firstn_skipn j h) at 2. symmetry. apply moment_more. exact Hin.
  Qed.

  (** ** A call of the code *)

  (** The interpreter the machine runs with. *)
  Local Abbreviation I := (plain (Conforms.run known) named).

  (** A program settled past its loops and the calls not recorded, as the machine has it, is settled as an
      execution has it: the calls not recorded are a class's initialiser and an argument evaluated where it
      stands. *)
  Lemma settles_conv (p p' : program res) : Follows.settles I traced p p' -> settles known p p'.
  Proof.
    intros S. induction S as [p | S0 B body s0 k p S IH | f0 arg0 k q p [Tr (t0 & σ & ->)] S IH].
    - apply settled.
    - apply settles_loop. exact IH.
    - cbn in IH. destruct f0; try discriminate Tr; try (apply settles_init; exact IH).
      destruct arg0 as [| | | | | | [| v vs]]; try discriminate Tr. apply settles_forced. exact IH.
  Qed.

  (** The thread that begins a call the thread `t'` is in is `t'`. *)
  Lemma inside_began_by (t' : tid) (p : mhistory) (c : nat) : In c (Follows.inside t' p) -> began_by t' c p.
  Proof.
    induction p as [| [u e] p IH] using rev_ind; [intros [] |].
    rewrite Follows.inside_more. unfold Follows.enters. cbn [fst snd]. intros Hin.
    destruct (Nat.eqb u t') eqn:Eu; [apply Nat.eqb_eq in Eu; subst u | apply began_longer; exact (IH Hin)].
    destruct e as [X o x | c' f0 arg0 | c' label args | c' r]; cbn in Hin.
    - apply began_longer. exact (IH Hin).
    - destruct Hin as [<- | Hin]; [| apply began_longer; exact (IH Hin)].
      exists (Began c' f0 arg0). split; [apply in_or_app; right; left; reflexivity | reflexivity].
    - destruct Hin as [<- | Hin]; [| apply began_longer; exact (IH Hin)].
      exists (BeganLabelled c' label args). split; [apply in_or_app; right; left; reflexivity | reflexivity].
    - apply began_longer. apply IH. destruct (Follows.inside t' p); [destruct Hin | right; exact Hin].
  Qed.

  Section Call.

    (** The call: numbered `c`, begun at the place `jc` by the thread `t`, of the closure `f` with `arg`; and
        its stage before each thing the history has (`Follows.calls_follow_at`). *)
    Variables (c jc : nat) (t : tid) (f : code) (arg : val).
    Hypothesis began : nth_error h jc = Some (t, Began c f arg).
    Variable at_ : nat -> Follows.stage code obj.
    Hypothesis at_first : at_ 0%nat = Follows.Runs (Conforms.run known f arg).
    Hypothesis at_steps : forall j, (j < List.length h)%nat ->
      Follows.steps I traced (at_ j) (Follows.part_at c h j) (at_ (S j)).

    (** What the thing at a place is to the call. *)
    Lemma part_here (j : nat) (t' : tid) (e : mevent) :
      nth_error h j = Some (t', e) ->
      Follows.part_at c h j = Follows.part c (Follows.inside t' (firstn j h)) e.
    Proof. intros E. unfold Follows.part_at. rewrite E. reflexivity. Qed.

    (** The call is begun in no part of the history up to its beginning. *)
    Lemma not_begun (j : nat) : (j <= jc)%nat -> ~ In c (begun (firstn j h)).
    Proof.
      intros L Hin. pose proof begun_once as N0. rewrite (split_at h jc _ began) in N0.
      rewrite begun_app in N0. change ((t, Began c f arg) :: skipn (S jc) h)
        with ([(t, Began c f arg)] ++ skipn (S jc) h) in N0. rewrite begun_app in N0. cbn in N0.
      apply NoDup_remove_2 in N0. apply N0. apply in_or_app. left.
      replace (firstn j h) with (firstn j (firstn jc h)) in Hin by (rewrite firstn_firstn; f_equal; lia).
      rewrite <- (firstn_skipn j (firstn jc h)), begun_app. apply in_or_app. left. exact Hin.
    Qed.

    (** A thread that is in the call is the thread that began it. *)
    Lemma in_call (j : nat) (t' : tid) : In c (Follows.inside t' (firstn j h)) -> t' = t /\ (jc < j)%nat.
    Proof.
      intros Hin. assert (jc < j)%nat as L.
      { destruct (Nat.lt_ge_cases jc j) as [L | L]; [exact L |].
        destruct (not_begun j L). exact (inside_begun t' _ c Hin). }
      split; [| exact L]. destruct (inside_began_by t' _ c Hin) as (e & Hin' & B).
      apply In_nth_error in Hin'. destruct Hin' as [k Ek].
      assert (nth_error h k = Some (t', e)) as Ek'.
      { rewrite <- (firstn_skipn j h). rewrite nth_error_app1; [exact Ek |].
        apply nth_error_Some. rewrite Ek. discriminate. }
      pose proof (moment_begins k t' e c Ek' B) as M1. pose proof (moment_begins jc t _ c began eq_refl) as M2.
      assert (k = jc) as -> by lia. rewrite began in Ek'. injection Ek' as -> _. reflexivity.
    Qed.

    (** An end of a call is of a call its thread is in. *)
    Lemma returned_inside (j : nat) (t' : tid) (c' : nat) (r : res) :
      nth_error h j = Some (t', Tracing.Returned c' r) ->
      exists rest, Follows.inside t' (firstn j h) = c' :: rest.
    Proof.
      intros E. apply (Follows.returned_top _ _ _ (stacked h [] (eq_sym (app_nil_r h))) _ _ _ _ _ (split_at h j _ E)).
    Qed.

    (** Up to its beginning, nothing the history has is anything to the call. *)
    Lemma nothing_before (j : nat) : (j <= jc)%nat -> Follows.part_at c h j = [].
    Proof.
      intros L. unfold Follows.part_at. destruct (nth_error h j) as [[t' e] |] eqn:E; [| reflexivity].
      apply Follows.part_elsewhere.
      - intros Hin. destruct (in_call j t' Hin) as [_ L']. lia.
      - intros c' r ->. destruct (returned_inside j t' c' r E) as [rest ->]. left. reflexivity.
    Qed.

    (** Steps over nothing leave the stage. *)
    Lemma steps_nothing (st st' : Follows.stage code obj) : Follows.steps I traced st [] st' -> st' = st.
    Proof. intros S. inversion S. reflexivity. Qed.

    (** Just after its beginning, the call runs its program. *)
    Lemma at_begun (j : nat) : (j <= S jc)%nat -> at_ j = Follows.Runs (Conforms.run known f arg).
    Proof.
      induction j as [| j IH]; intros L; [exact at_first |].
      assert (j < List.length h)%nat as Lh.
      { assert (jc < List.length h)%nat by (apply nth_error_Some; rewrite began; discriminate). lia. }
      pose proof (at_steps j Lh) as S. rewrite (nothing_before j) in S by lia.
      rewrite (steps_nothing _ _ S). apply IH. lia.
    Qed.

  End Call.

End Follow.
