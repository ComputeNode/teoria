(** The history of a run, as an execution: each call follows its program, and the ten laws hold.

    `Follows.calls_follow_at` says of the machine's history: each call recorded has a stage before each thing
    the history has, and what that thing is to the call takes it to its next stage. `Events.events` writes the
    history as the events of an execution, one at each place (`H`). Here the two are put together: the call
    made at the moment `i` by the thread named `a` follows its program in the sense of `Conforms.follows`
    (`call_follows`, `began_follows`). From it, and from what is asked of the history, each law of
    `Conforms.conforms` is proven of `H`: the laws of calls (`run_method_calls`, `run_module_calls`,
    `run_function_calls`, `run_value_calls`, `run_constructor_calls`, `run_never_atomic`), of responses
    (`run_answered_once`), of objects made (`run_made_once`), of what only the code touches
    (`run_fields_private`) and of what a variable holds (`run_variables_hold`).

    What is used of the run is what the theorems of `Jvm/`, `Sound.run_sound` and `Held.run_held` give of its
    history, and that the history passes what is asked of it (`Asked.asked`). `Conformance` gives them of every
    run of the machine. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events FrFlow.Bridge.Asked.
Require Import FrFlow.Bridge.Objects FrFlow.Bridge.Sound FrFlow.Bridge.Held.
Require Import FrFlow.Rules.WalkBasics.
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
#[local] Arguments Follows.begun_as {code obj} I past c q.
#[local] Arguments Follows.steps {code obj} I traced _ _ _.
#[local] Arguments Follows.takes {code obj} I traced _ _ _.
#[local] Arguments Follows.Did {code obj X} o x.
#[local] Arguments Follows.Called {code obj} c f arg.
#[local] Arguments Follows.CalledLabelled {code obj} c label args.
#[local] Arguments Follows.Got {code obj} c r.
#[local] Arguments Follows.Gave {code obj} r.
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

(** The part of a list up to a place and the thing at it. *)
Lemma firstn_next {A : Type} (l : list A) (j : nat) (x : A) :
  nth_error l j = Some x -> firstn (S j) l = firstn j l ++ [x].
Proof.
  revert j. induction l as [| a l IH]; intros [| j] H; try discriminate H; cbn in *.
  - injection H as <-. reflexivity.
  - f_equal. apply IH. exact H.
Qed.

(** What an event is to a call, where it is a call the call made: the event begins that call, while the call
    is the innermost. *)
Lemma part_called (c : nat) (calls : list nat) (e : mevent) (c' : nat) (f : code) (arg : val) :
  In (Follows.Called c' f arg) (Follows.part c calls e) ->
  e = Began c' f arg /\ Follows.innermost c calls = true.
Proof.
  destruct e as [X o x | c0 f0 arg0 | c0 label args | c0 r]; cbn.
  - destruct (Follows.innermost c calls); [intros [H | []]; discriminate H | intros []].
  - destruct (Follows.innermost c calls); [intros [[= -> -> ->] | []]; auto | intros []].
  - destruct (Follows.innermost c calls); [intros [H | []]; discriminate H | intros []].
  - intros H. apply in_app_or in H. destruct H as [H | H].
    + destruct (Nat.eqb c0 c); [destruct H as [H | []]; discriminate H | destruct H].
    + destruct (Follows.caller c calls); [destruct H as [H | []]; discriminate H | destruct H].
Qed.

Lemma part_called_labelled (c : nat) (calls : list nat) (e : mevent) (c' : nat) (label : string)
    (args : list val) :
  In (Follows.CalledLabelled c' label args) (Follows.part c calls e) ->
  e = BeganLabelled c' label args /\ Follows.innermost c calls = true.
Proof.
  destruct e as [X o x | c0 f0 arg0 | c0 label0 args0 | c0 r]; cbn.
  - destruct (Follows.innermost c calls); [intros [H | []]; discriminate H | intros []].
  - destruct (Follows.innermost c calls); [intros [H | []]; discriminate H | intros []].
  - destruct (Follows.innermost c calls); [intros [[= -> -> ->] | []]; auto | intros []].
  - intros H. apply in_app_or in H. destruct H as [H | H].
    + destruct (Nat.eqb c0 c); [destruct H as [H | []]; discriminate H | destruct H].
    + destruct (Follows.caller c calls); [destruct H as [H | []]; discriminate H | destruct H].
Qed.

(** A place before the end of a part of a list holds what the list holds there. *)
Lemma nth_firstn {A : Type} (l : list A) (j k : nat) : (k < j)%nat -> nth_error (firstn j l) k = nth_error l k.
Proof.
  revert j k. induction l as [| x l IH]; intros [| j] [| k] L; cbn; try lia; try reflexivity. apply IH. lia.
Qed.

(** A call whose end a history has is answered in it. *)
Lemma in_answered (p : mhistory) (t : tid) (c : nat) (r : res) :
  In (t, Tracing.Returned c r) p -> In c (Tracing.answered p).
Proof.
  intros Hin. unfold Tracing.answered. apply in_flat_map. exists (t, Tracing.Returned c r).
  split; [exact Hin | left; reflexivity].
Qed.

(** Where no two calls of a history have the same number, the event that begins a call is the one at the
    place of its beginning. *)
Lemma beginning_at (p : mhistory) (c j : nat) (t : tid) (e : mevent) :
  NoDup (begun p) -> nth_error p j = Some (t, e) -> begins e = Some c -> beginning p c = Some e.
Proof.
  revert j. induction p as [| [t' e'] p IH]; intros j N Hn Hb; [destruct j; discriminate Hn |].
  change ((t', e') :: p) with ([(t', e')] ++ p) in N. rewrite (begun_app [(t', e')] p) in N.
  destruct j as [| j]; cbn [nth_error beginning] in *.
  - injection Hn as -> ->. rewrite Hb, Nat.eqb_refl. reflexivity.
  - assert (In c (begun p)) as Hin.
    { apply nth_error_In in Hn. apply (in_begun p t c). exists e. auto. }
    destruct (begins e') as [c' |] eqn:B.
    + assert (c' <> c) as Ne.
      { intros ->. assert (begun [(t', e')] = [c]) as Eb
          by (destruct e'; cbn in B; try discriminate; injection B as <-; reflexivity).
        rewrite Eb in N. cbn in N. inversion N. contradiction. }
      replace (Nat.eqb c' c) with false by (symmetry; apply Nat.eqb_neq; exact Ne).
      apply (IH j); [eapply NoDup_app_remove_l; exact N | exact Hn | exact Hb].
    + apply (IH j); [eapply NoDup_app_remove_l; exact N | exact Hn | exact Hb].
Qed.

(** The event that begins a call in a history begins it in a longer one. *)
Lemma beginning_more (p more : mhistory) (c : nat) (e : mevent) :
  beginning p c = Some e -> beginning (p ++ more) c = Some e.
Proof.
  induction p as [| [t' e'] p IH]; cbn; [discriminate |].
  destruct (begins e') as [c' |]; [destruct (Nat.eqb c' c); [auto |] |]; exact IH.
Qed.

(** A function applied is called by the method the events write for it. *)
Lemma called_as_applied (f : code) (arg : val) : called_as f arg (applied_by f arg).
Proof. destruct f, arg; reflexivity. Qed.

(** An object an event of a history makes has a class in the history. *)
Lemma class_made_in (p : mhistory) (t : tid) (e : mevent) (r : nat) (cls : string) :
  In (t, e) p -> makes e = Some (r, cls) -> class_made p r <> None.
Proof.
  induction p as [| [t' e'] p IH]; [intros [] |]. intros [[= -> ->] | Hin] Hm; cbn.
  - rewrite Hm, Nat.eqb_refl. discriminate.
  - destruct (makes e') as [[r' c'] |]; [destruct (Nat.eqb r' r); [discriminate |] |]; exact (IH Hin Hm).
Qed.

(** What a part of a list holds at a place, the list holds there. *)
Lemma nth_firstn_some {A : Type} (l : list A) (j k : nat) (x : A) :
  nth_error (firstn j l) k = Some x -> nth_error l k = Some x.
Proof.
  intros E. rewrite <- (firstn_skipn j l). rewrite nth_error_app1; [exact E |].
  apply nth_error_Some. rewrite E. discriminate.
Qed.

(** The event that begins a call in a history is at a place of it. *)
Lemma beginning_found (p : mhistory) (c : nat) (e : mevent) :
  beginning p c = Some e -> exists k t, nth_error p k = Some (t, e) /\ begins e = Some c.
Proof.
  induction p as [| [t' e'] p IH]; cbn; [discriminate |].
  destruct (begins e') as [c' |] eqn:B.
  - destruct (Nat.eqb c' c) eqn:Ec.
    + intros [= <-]. apply Nat.eqb_eq in Ec. subst c'. exists 0%nat, t'. auto.
    + intros Hb. destruct (IH Hb) as (k & t & Hn & Hb'). exists (S k), t. auto.
  - intros Hb. destruct (IH Hb) as (k & t & Hn & Hb'). exists (S k), t. auto.
Qed.

(** A call shown to run a method is shown by the method's label. *)
Lemma shown_method (known : classes) (f : code) (arg : val) (m : string) (vs : list val) (s : sym) (on : val)
    (args : list val) :
  shown known f arg = Some (m, vs, AsMethod s on args) -> m = label_of s.
Proof.
  assert (forall s' on' args', meant known s' on' args' = AsMethod s on args -> s' = s) as Hm.
  { intros s' on' args'. unfold meant. destruct on'; try (intros [= -> _ _]; reflexivity).
    destruct (applies known (label_of s')); [discriminate | intros [= -> _ _]; reflexivity]. }
  destruct f as [def scope group | body scope | s' | s' on' | cls]; cbn; try discriminate.
  - destruct arg as [| | | | | | [| on' args']]; try discriminate. intros [= <- _ Hx]. rewrite (Hm _ _ _ Hx).
    reflexivity.
  - intros [= <- _ Hx]. rewrite (Hm _ _ _ Hx). reflexivity.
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

  (** ** Events and names *)

  (** Values that have names are named by how the events write them. *)
  Lemma names_map (vs : list val) :
    (forall v, In v vs -> has_name R v) -> Forall2 (names N) (map (name_of R) vs) vs.
  Proof.
    induction vs as [| v rest IH]; intros Hn; cbn; constructor.
    - apply named_all, Hn. left. reflexivity.
    - apply IH. intros u Hu. apply Hn. right. exact Hu.
  Qed.

  (** The response written for a result is the result, under the naming, where the value it names has a name. *)
  Lemma gives_response (x : res) : (forall v, In v (mentioned x) -> has_name R v) -> gives N (response R x) x.
  Proof. intros Hn. destruct x as [e | v]; cbn; apply named_all, Hn; left; reflexivity. Qed.

  (** What the event of an object made says each field holds is what the fields hold, under the naming. *)
  Lemma held_all (cls : string) (fields : list (string * val)) :
    (forall fv, In fv fields -> has_name R (snd fv)) ->
    holding T N cls fields
      (map (fun fv => Held_mk (field_label T cls (fst fv)) (name_of R (snd fv))) fields).
  Proof.
    unfold holding. induction fields as [| fv rest IH]; intros Hn; cbn; constructor.
    - split; [reflexivity | apply named_all, Hn; left; reflexivity].
    - apply IH. intros u Hu. apply Hn. right. exact Hu.
  Qed.

  (** The object at a place, as its event names it, is of the class the naming gives the place. *)
  Lemma placed_named (cls : string) (r : nat) :
    has_name R (vref cls r) -> class_at N r = cls /\ at_place N (name_of R (vref cls r)) r.
  Proof.
    intros Hn. pose proof (named_all _ Hn) as Hv. pose proof (ref_class N _ _ _ Hv) as Hc.
    split; [exact Hc |]. unfold at_place. rewrite Hc. exact Hv.
  Qed.

  (** What is asked of the history is asked of the thing at each place. *)
  Lemma asked_here (j : nat) (t : tid) (e : mevent) :
    nth_error h j = Some (t, e) -> asked_at T known σ0 (firstn j h) t e = true.
  Proof. intros E. exact (proj2 (asked_each T known σ0 h _ _ t e asked_all (split_at h j _ E))). Qed.

  (** An operation on an object, performed by a thread in a call of the code: its event is the event `Conforms`
      gives the operation, and one the call makes itself. *)
  Lemma said_event (j : nat) (t : tid) (X : Type) (o : op X) (x : X) (i : Z) :
    nth_error h j = Some (t, Performed o x) -> is_said o = true -> outside (firstn j h) t = false ->
    let e := op_said T (who t) i (class_in σ0 (firstn j h ++ [(t, Performed o x)])) R o x in
    op_event T known N (who t) i o x e /\ direct (who t) i e.
  Proof.
    intros E Hsaid Hout. pose proof (asked_here j t _ E) as A. cbn [asked_at] in A. rewrite Hout in A.
    apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [_ Hok].
    pose proof (results σ0 h sound_all _ _ _ _ (split_at h j _ E)) as Res.
    assert (forall v, In v (op_vals (class_in σ0 (firstn j h ++ [(t, Performed o x)])) o x) -> has_name R v) as Hn.
    { intros v Hv. apply (named_at j t _ v E). right. exact Hv. }
    assert (forall r, class_in σ0 (firstn j h ++ [(t, Performed o x)]) r = class_in σ0 (firstn j h) r \/
                      exists c, makes (@Performed code obj X o x) = Some (r, c)) as Same.
    { intros r. destruct (makes (@Performed code obj X o x)) as [[r' c] |] eqn:Em.
      - destruct (Nat.eq_dec r' r) as [-> | Ne]; [right; eauto |]. left. unfold class_in, class_of_place.
        rewrite class_made_last, Em. replace (Nat.eqb r' r) with false by (symmetry; apply Nat.eqb_neq; exact Ne).
        destruct (s_obj σ0 r) as [[c0 fs0] |]; [reflexivity |]. destruct (class_made (firstn j h) r); reflexivity.
      - left. unfold class_in. rewrite class_of_place_same by exact Em. reflexivity. }
    set (cls := class_in σ0 (firstn j h ++ [(t, Performed o x)])) in *.
    destruct o; try discriminate Hsaid; cbn [op_said op_vals op_event gave_result] in *.
    - destruct x as [e0 | r]; [discriminate Res |]. split; [| split; reflexivity].
      destruct (placed_named cls0 r (Hn _ (or_introl eq_refl))) as [Hc _].
      exists r, (name_of R (vref cls0 r)),
        (map (fun fv => Held_mk (field_label T cls0 (fst fv)) (name_of R (snd fv))) fields).
      repeat split; try reflexivity; try exact Hc.
      + apply named_all, Hn. left. reflexivity.
      + apply held_all. intros fv Hfv. apply Hn. right. apply in_map. exact Hfv.
    - destruct x as [e0 | v]; [discriminate Res |]. split; [| split; reflexivity].
      destruct (placed_named _ r (Hn _ (or_introl eq_refl))) as [Hc Hat].
      exists v, (name_of R v), (name_of R (vref (cls r) r)). rewrite Hc.
      repeat split; try reflexivity; try exact Hat.
      + apply named_all, Hn. right. left. reflexivity.
      + apply field_typed_b_sound. cbn in Hok. apply andb_true_iff in Hok as [_ Hok].
        destruct (Same r) as [-> | (c0 & Em)]; [exact Hok | discriminate Em].
    - destruct x as [e0 | []]; [discriminate Res |]. split; [| split; reflexivity].
      destruct (placed_named _ r (Hn _ (or_introl eq_refl))) as [Hc Hat].
      exists (name_of R (vref (cls r) r)). rewrite Hc. auto.
    - destruct x as [e0 | []]; [discriminate Res |]. split; [| split; reflexivity].
      destruct (placed_named _ r (Hn _ (or_introl eq_refl))) as [Hc Hat].
      exists (name_of R (vref (cls r) r)), (name_of R v). rewrite Hc.
      repeat split; try reflexivity; try exact Hat. apply named_all, Hn. right. left. reflexivity.
    - split; [| split; reflexivity].
      destruct (placed_named _ r (Hn _ (or_introl eq_refl))) as [Hc Hat].
      exists (name_of R (vref (cls r) r)), (match x with inr (Some v) => Some (name_of R v) | _ => None end).
      rewrite Hc. repeat split; try reflexivity; try exact Hat.
      destruct x as [e0 | [v |]]; try exact Logic.I. apply named_all, Hn. right. left. reflexivity.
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

  (** Steps that end waiting for a call began waiting for it, or made it on the way. *)
  Lemma steps_to_waits (ds : list (Follows.did code obj)) (st : Follows.stage code obj) (c' : nat)
      (k : res -> program res) :
    Follows.steps I traced st ds (Follows.Waits c' k) ->
    st = Follows.Waits c' k \/
    (exists f0 arg0, In (Follows.Called c' f0 arg0) ds) \/
    (exists label args, In (Follows.CalledLabelled c' label args) ds).
  Proof.
    intros S0. remember (Follows.Waits c' k) as target eqn:Et.
    induction S0 as [st | st d st1 ds st2 T0 S0 IHs]; [left; reflexivity |].
    destruct (IHs Et) as [-> | [(f0 & arg0 & Hin) | (label & args & Hin)]].
    - subst. inversion T0; subst.
      + right. left. eexists _, _. left. reflexivity.
      + right. right. eexists _, _. left. reflexivity.
    - right. left. exists f0, arg0. right. exact Hin.
    - right. right. exists label, args. right. exact Hin.
  Qed.

  (** Steps over one thing done are that one step. *)
  Lemma steps_one (st st' : Follows.stage code obj) (d : Follows.did code obj) :
    Follows.steps I traced st [d] st' -> Follows.takes I traced st d st'.
  Proof.
    intros S. inversion S as [| st0 d0 st1 ds st2 T0 S0]; subst. inversion S0; subst. exact T0.
  Qed.

  (** What each thing done says of the stage before and the stage after. *)
  Lemma takes_did (st st' : Follows.stage code obj) (X : Type) (o : op X) (x : X) :
    Follows.takes I traced st (Follows.Did o x) st' ->
    exists p k, st = Follows.Runs p /\ Follows.settles I traced p (Perform o k) /\ st' = Follows.Runs (k x).
  Proof.
    intros T0. inversion T0; subst.
    repeat match goal with
           | E : existT _ _ _ = existT _ _ _ |- _ => apply Dependent.EqdepTheory.inj_pair2 in E
           end; subst. eauto.
  Qed.

  Lemma takes_called (st st' : Follows.stage code obj) (c' : nat) (f' : code) (arg' : val) :
    Follows.takes I traced st (Follows.Called c' f' arg') st' ->
    exists p k, st = Follows.Runs p /\ Follows.settles I traced p (Call f' arg' k) /\ st' = Follows.Waits c' k.
  Proof. intros T0. inversion T0; subst. eauto. Qed.

  Lemma takes_labelled (st st' : Follows.stage code obj) (c' : nat) (label : string) (args : list val) :
    Follows.takes I traced st (Follows.CalledLabelled c' label args) st' ->
    exists p k, st = Follows.Runs p /\ Follows.settles I traced p (Perform (ExtCall 0 label args) k) /\
      st' = Follows.Waits c' k.
  Proof. intros T0. inversion T0; subst. eauto. Qed.

  Lemma takes_got (st st' : Follows.stage code obj) (c' : nat) (r : res) :
    Follows.takes I traced st (Follows.Got c' r) st' ->
    exists k, st = Follows.Waits c' k /\ st' = Follows.Runs (k r).
  Proof. intros T0. inversion T0; subst. eauto. Qed.

  Lemma takes_gave (st st' : Follows.stage code obj) (r : res) :
    Follows.takes I traced st (Follows.Gave r) st' ->
    exists p, st = Follows.Runs p /\ Follows.settles I traced p (Done r) /\ st' = Follows.Over.
  Proof. intros T0. inversion T0; subst. eauto. Qed.

  (** ** The calls of the history *)

  (** A call begun in a part of the history is begun in the history. *)
  Lemma begun_whole (j c' : nat) : In c' (begun (firstn j h)) -> In c' (begun h).
  Proof. intros Hin. rewrite <- (firstn_skipn j h), begun_app. apply in_or_app. left. exact Hin. Qed.

  (** The event that begins a call is the one at the place of its beginning. *)
  Lemma beginning_here (j : nat) (t : tid) (e : mevent) (c : nat) :
    nth_error h j = Some (t, e) -> begins e = Some c -> beginning h c = Some e.
  Proof. exact (beginning_at h c j t e begun_once). Qed.

  (** The event that begins a call begun before a place is the same in the part of the history before the
      place. *)
  Lemma beginning_known (j c' : nat) : In c' (begun (firstn j h)) -> beginning (firstn j h) c' = beginning h c'.
  Proof.
    intros Hin. destruct (place_of_some (firstn j h) c' 0 Hin) as [k Ek].
    destruct (place_of_found _ _ 0%nat k Ek) as (_ & t0 & e0 & Hn & Hb). rewrite Nat.sub_0_r in Hn.
    pose proof (beginning_at (firstn j h) c' k t0 e0 (begun_before j) Hn Hb) as B. rewrite B. symmetry.
    rewrite <- (firstn_skipn j h). apply beginning_more. exact B.
  Qed.

  (** A call that ended before a place does not end at the place. *)
  Lemma ended_twice (j : nat) (t : tid) (c' : nat) (r : res) :
    In c' (Tracing.answered (firstn j h)) -> nth_error h j = Some (t, Tracing.Returned c' r) -> False.
  Proof.
    intros Hin E. pose proof ended_once as N0. rewrite (split_at h j _ E), answered_app in N0.
    change ((t, Tracing.Returned c' r) :: skipn (S j) h) with ([(t, Tracing.Returned c' r)] ++ skipn (S j) h) in N0.
    rewrite answered_app in N0. cbn in N0. apply NoDup_remove_2 in N0. apply N0. apply in_or_app. left. exact Hin.
  Qed.

  (** A call whose end is before a place is answered in the part of the history before the place. *)
  Lemma ended_before (j k : nat) (t : tid) (c' : nat) (r : res) :
    nth_error h k = Some (t, Tracing.Returned c' r) -> (k < j)%nat -> In c' (Tracing.answered (firstn j h)).
  Proof.
    intros E L. apply (in_answered _ t c' r). apply (nth_error_In _ k). rewrite nth_firstn by exact L. exact E.
  Qed.

  (** ** Stages *)

  (** What a call's result is held to, by how the call was begun: a call of a method, or of a definition from
      outside, gives a result of the type its label says. *)
  Definition typed_of (c' : nat) : res -> Prop :=
    match beginning h c' with
    | Some (BeganLabelled _ m _) => returns known m
    | Some (Began _ (Method s) _) => returns known (label_of s)
    | _ => fun _ => True
    end.

  (** A stage of the machine's, as a stage of `Conforms`: a call waited for is named by its moment. *)
  Definition stage_of (st : Follows.stage code obj) : stage :=
    match st with
    | Follows.Runs p => Running p
    | Follows.Waits c' k => Waiting (moment h c') (typed_of c') k
    | Follows.Over => Ended
    end.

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

    (** ** Which events are the call's own *)

    (** The call's thread, as the events write it, and the moment the call was made at. *)
    Local Abbreviation a := (who t).
    Local Abbreviation i := (Z.of_nat jc).

    (** A call begun before a place, made at the moment the call was made at, is the call. *)
    Lemma moment_is (j c' : nat) : In c' (begun (firstn j h)) -> moment (firstn j h) c' = i -> c' = c.
    Proof.
      intros Hin M. rewrite (moment_before j c' Hin) in M. symmetry.
      apply (moment_one h c c').
      - apply (in_begun h t c). exists (Began c f arg). split; [eapply nth_error_In; exact began | reflexivity].
      - rewrite M. apply (moment_begins jc t _ c began eq_refl).
    Qed.

    (** A thread whose innermost call was made at the moment the call was made at is in the call. *)
    Lemma around_is (j : nat) (t' : tid) :
      around (firstn j h) t' = i -> Follows.innermost c (Follows.inside t' (firstn j h)) = true.
    Proof.
      unfold around. destruct (Follows.inside t' (firstn j h)) as [| c' rest] eqn:E; [lia |]. intros M.
      assert (c' = c) as ->.
      { apply (moment_is j); [| exact M]. apply (inside_begun t'). rewrite E. left. reflexivity. }
      cbn. apply Nat.eqb_refl.
    Qed.

    (** The thread whose innermost call is the call is the call's thread. *)
    Lemma innermost_thread (j : nat) (t' : tid) :
      Follows.innermost c (Follows.inside t' (firstn j h)) = true -> t' = t /\ (jc < j)%nat.
    Proof.
      intros H0. apply in_call. destruct (Follows.inside t' (firstn j h)) as [| c' rest]; [discriminate H0 |].
      cbn in H0. apply Nat.eqb_eq in H0. subst c'. left. reflexivity.
    Qed.

    (** An event the call makes itself is by its thread: it is the call's end, or made while the call is the
        innermost its thread is in. *)
    Lemma direct_own (j : nat) (t' : tid) (e : mevent) :
      nth_error h j = Some (t', e) -> direct a i (H (Z.of_nat j)) ->
      t' = t /\ (jc < j)%nat /\
      ((exists r, e = Tracing.Returned c r) \/
       (Follows.innermost c (Follows.inside t (firstn j h)) = true /\ forall c' r, e <> Tracing.Returned c' r)).
    Proof.
      intros E D. rewrite (H_at j t' e E) in D. unfold event_at in D.
      assert (who t' = a -> t' = t) as Same by (intros W; exact (one_thread j jc t' t _ _ E began W)).
      assert (who t' = a -> around (firstn j h) t' = i ->
              t' = t /\ (jc < j)%nat /\
              Follows.innermost c (Follows.inside t (firstn j h)) = true) as Inner.
      { intros W M. pose proof (Same W) as ->. pose proof (around_is j t M) as In0.
        destruct (innermost_thread j t In0) as [_ L]. auto. }
      destruct e as [X o x | c0 f0 arg0 | c0 label args | c0 r].
      - assert (forall c' r, @Performed code obj X o x <> Tracing.Returned c' r) as NR by (intros; discriminate).
        destruct o; cbn in D; try contradiction.
        all: try (destruct x as [e0 | y]; cbn in D; try contradiction).
        all: destruct D as [W [= M]]; destruct (Inner W M) as (-> & L & In0); auto.
      - destruct (shown known f0 arg0) as [[[m vs] act] |]; cbn in D; [| contradiction].
        destruct D as [W [= M]]. destruct (Inner W M) as (-> & L & In0).
        split; [reflexivity | split; [exact L | right; split; [exact In0 | intros; discriminate]]].
      - cbn in D. destruct D as [W [= M]]. destruct (Inner W M) as (-> & L & In0).
        split; [reflexivity | split; [exact L | right; split; [exact In0 | intros; discriminate]]].
      - cbn in D. destruct D as [W M]. pose proof (Same W) as ->.
        destruct (returned_inside j t c0 r E) as [rest Er].
        assert (c0 = c) as ->.
        { apply (moment_is j); [| exact M]. apply (inside_begun t). rewrite Er. left. reflexivity. }
        assert (jc < j)%nat as L by (apply (in_call j t); rewrite Er; left; reflexivity).
        split; [reflexivity | split; [exact L | left; eauto]].
    Qed.

    (** ** The call that waits *)

    (** A call a thread begins stays over what the thread was in before, until it ends: after its beginning the
        call has ended, or the thread is in it, in some calls it made since, and in what it was in before. *)
    Lemma below_kept (t' : tid) (c' jb : nat) (e : mevent) :
      nth_error h jb = Some (t', e) -> begins e = Some c' ->
      forall j, (jb < j <= List.length h)%nat ->
        In c' (Tracing.answered (firstn j h)) \/
        exists over, Follows.inside t' (firstn j h) = over ++ c' :: Follows.inside t' (firstn jb h).
    Proof.
      intros E B j. induction j as [| j IH]; intros [L1 L2]; [lia |].
      destruct (Nat.eq_dec j jb) as [-> | Ne].
      - right. exists []. rewrite (firstn_next h jb _ E). apply (Follows.inside_began code obj). exact B.
      - assert (j < List.length h)%nat as Lj by lia.
        destruct (nth_error h j) as [[u e'] |] eqn:Ej; [| apply nth_error_None in Ej; lia].
        rewrite (firstn_next h j _ Ej). destruct (IH ltac:(lia)) as [Ans | [over Eo]].
        + left. rewrite answered_app. apply in_or_app. left. exact Ans.
        + rewrite Follows.inside_more. unfold Follows.enters. cbn [fst snd].
          destruct (Nat.eqb u t') eqn:Eu; [apply Nat.eqb_eq in Eu; subst u | right; exists over; exact Eo].
          destruct e' as [X o x | c0 f0 arg0 | c0 label args | c0 r].
          * right. exists over. exact Eo.
          * right. exists (c0 :: over). rewrite Eo. reflexivity.
          * right. exists (c0 :: over). rewrite Eo. reflexivity.
          * destruct (returned_inside j t' c0 r Ej) as [rest Er]. rewrite Er in Eo.
            destruct over as [| o1 over]; cbn in Eo; injection Eo as -> ->.
            -- left. rewrite answered_app. apply in_or_app. right. left. reflexivity.
            -- right. exists over. rewrite Er. reflexivity.
    Qed.

    (** Where the call waits for a call, it made that call itself, after it began: an event of its thread began
        that call, while the call was the innermost its thread was in. *)
    Lemma waits_made (j c' : nat) (k : res -> program res) :
      (j <= List.length h)%nat -> at_ j = Follows.Waits c' k ->
      exists jb e, (jc < jb < j)%nat /\ nth_error h jb = Some (t, e) /\ begins e = Some c' /\
        Follows.innermost c (Follows.inside t (firstn jb h)) = true.
    Proof.
      induction j as [| j IH]; intros L W; [rewrite at_first in W; discriminate W |].
      assert (j < List.length h)%nat as Lj by lia. pose proof (at_steps j Lj) as S. rewrite W in S.
      destruct (nth_error h j) as [[t' e] |] eqn:Ej; [| apply nth_error_None in Ej; lia].
      rewrite (part_here j t' e Ej) in S.
      destruct (steps_to_waits _ _ _ _ S) as [Same | [(f0 & arg0 & Hin) | (label & args & Hin)]].
      - destruct (IH ltac:(lia) Same) as (jb & e0 & Lb & Eb & Bb & In0).
        exists jb, e0. split; [lia | auto].
      - destruct (part_called _ _ _ _ _ _ Hin) as [-> In0]. destruct (innermost_thread j t' In0) as [-> Lc].
        exists j, (Began c' f0 arg0). split; [lia | auto].
      - destruct (part_called_labelled _ _ _ _ _ _ Hin) as [-> In0].
        destruct (innermost_thread j t' In0) as [-> Lc].
        exists j, (BeganLabelled c' label args). split; [lia | auto].
    Qed.

    (** ** The call's events *)

    (** After its beginning the call is begun, at its moment, and it is a call of the code. *)
    Lemma begun_after (j : nat) : (jc < j)%nat -> In c (begun (firstn j h)).
    Proof.
      intros L. apply (in_begun (firstn j h) t c). exists (Began c f arg). split; [| reflexivity].
      apply (nth_error_In _ jc). rewrite nth_firstn by exact L. exact began.
    Qed.

    Lemma moment_after (j : nat) : (jc < j)%nat -> moment (firstn j h) c = i.
    Proof.
      intros L. rewrite (moment_before j c (begun_after j L)). exact (moment_begins jc t _ c began eq_refl).
    Qed.

    Lemma code_after (j : nat) : (jc < j)%nat -> of_the_code (firstn j h) c = true.
    Proof.
      intros L. unfold of_the_code.
      rewrite (beginning_at (firstn j h) c jc t (Began c f arg) (begun_before j)); [reflexivity | | reflexivity].
      rewrite nth_firstn by exact L. exact began.
    Qed.

    (** While the call is the innermost a thread is in, the thread is the call's, in a call of the code made at
        the call's moment. *)
    Lemma innermost_facts (j : nat) (t' : tid) :
      Follows.innermost c (Follows.inside t' (firstn j h)) = true ->
      t' = t /\ (jc < j)%nat /\ outside (firstn j h) t = false /\ around (firstn j h) t = i.
    Proof.
      intros In0. destruct (innermost_thread j t' In0) as [-> L].
      split; [reflexivity |]. split; [exact L |]. unfold outside, around.
      destruct (Follows.inside t (firstn j h)) as [| c0 rest]; [discriminate In0 |].
      cbn in In0. apply Nat.eqb_eq in In0. subst c0. rewrite (code_after j L). split; [reflexivity |].
      exact (moment_after j L).
    Qed.

    (** An operation the call performs: its event is the one `Conforms` gives the operation, made by the call
        itself. *)
    Lemma own_performed (j : nat) (t' : tid) (X : Type) (o : op X) (x : X) :
      nth_error h j = Some (t', Performed o x) ->
      Follows.innermost c (Follows.inside t' (firstn j h)) = true ->
      op_event T known N a i o x (H (Z.of_nat j)) /\ direct a i (H (Z.of_nat j)).
    Proof.
      intros E In0. destruct (innermost_facts j t' In0) as (-> & L & Out & Ar).
      pose proof (asked_here j t _ E) as A. cbn [asked_at] in A. rewrite Out in A.
      apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [Said _].
      cbn in Said. rewrite (H_at j t _ E). unfold event_at. rewrite Ar.
      exact (said_event j t X o x i E Said Out).
    Qed.

    (** A call of a closure the call makes: its event is the call's own, and takes the call from running a
        program that calls the closure to waiting for it. *)
    Lemma own_began (j : nat) (t' : tid) (c' : nat) (f' : code) (arg' : val) :
      nth_error h j = Some (t', Began c' f' arg') ->
      Follows.innermost c (Follows.inside t' (firstn j h)) = true ->
      direct a i (H (Z.of_nat j)) /\
      forall p k, settles known p (Call f' arg' k) ->
        takes T known N a i (Z.of_nat j) (H (Z.of_nat j)) (Running p) (Waiting (Z.of_nat j) (typed_of c') k).
    Proof.
      intros E In0. destruct (innermost_facts j t' In0) as (-> & L & Out & Ar).
      pose proof (asked_here j t _ E) as A. cbn [asked_at] in A.
      pose proof (recorded σ0 h sound_all _ _ _ _ _ _ (split_at h j _ E)) as Tr.
      assert (forall v, In v (match shown known f' arg' with Some (_, vs, _) => vs | None => [] end) ->
                has_name R v) as Hn.
      { intros v Hv. apply (named_at j t _ v E). right. exact Hv. }
      assert (typed_of c' = match f' with Method s => returns known (label_of s) | _ => fun _ => True end) as Ty.
      { unfold typed_of. rewrite (beginning_here j t _ c' E eq_refl). reflexivity. }
      rewrite (H_at j t _ E). unfold event_at. rewrite Ar.
      destruct (shown known f' arg') as [[[m vs] act] |] eqn:Sh; [| discriminate A].
      split; [split; reflexivity |]. intros p k St. rewrite Ty.
      destruct f' as [def scope group | body scope | s | s on | cls].
      - cbn in Sh. injection Sh as <- <- <-.
        apply (takes_function T known N a i _ _ p (Fn def scope group) arg' k
                 (applied_by (Fn def scope group) arg') (name_of R (VCode (Fn def scope group)))
                 (map (name_of R) (arguments arg')) St).
        + destruct arg'; exact Logic.I.
        + apply called_as_applied.
        + apply named_all, Hn. left. reflexivity.
        + apply names_map. intros v Hv. apply Hn. right. exact Hv.
        + reflexivity.
      - cbn in Sh. injection Sh as <- <- <-.
        apply (takes_function T known N a i _ _ p (Thunk body scope) arg' k
                 (applied_by (Thunk body scope) arg') (name_of R (VCode (Thunk body scope)))
                 (map (name_of R) (arguments arg')) St).
        + destruct arg' as [| | | | | | [| v vs]]; try exact Logic.I. discriminate Tr.
        + apply called_as_applied.
        + apply named_all, Hn. left. reflexivity.
        + apply names_map. intros v Hv. apply Hn. right. exact Hv.
        + reflexivity.
      - destruct arg' as [| | | | | | [| on args]]; try discriminate Sh. cbn in Sh. injection Sh as <- <- <-.
        apply (takes_method T known N a i _ _ p s on args k (map (name_of R) (receiver on ++ args)) St).
        + apply names_map. exact Hn.
        + reflexivity.
      - rewrite Out in A. rewrite andb_false_r in A. discriminate A.
      - discriminate Sh.
    Qed.

    (** A call of a definition from outside the call makes: the same. *)
    Lemma own_labelled (j : nat) (t' : tid) (c' : nat) (label : string) (args : list val) :
      nth_error h j = Some (t', BeganLabelled c' label args) ->
      Follows.innermost c (Follows.inside t' (firstn j h)) = true ->
      direct a i (H (Z.of_nat j)) /\
      forall p k, settles known p (Perform (ExtCall 0 label args) k) ->
        takes T known N a i (Z.of_nat j) (H (Z.of_nat j)) (Running p) (Waiting (Z.of_nat j) (typed_of c') k).
    Proof.
      intros E In0. destruct (innermost_facts j t' In0) as (-> & L & Out & Ar).
      assert (typed_of c' = returns known label) as Ty.
      { unfold typed_of. rewrite (beginning_here j t _ c' E eq_refl). reflexivity. }
      rewrite (H_at j t _ E). unfold event_at. rewrite Ar. split; [split; reflexivity |].
      intros p k St. rewrite Ty.
      apply (takes_invoke T known N a i _ _ p label args k (map (name_of R) args) St); [| reflexivity].
      apply names_map. intros v Hv. apply (named_at j t _ v E). right. exact Hv.
    Qed.

    (** The response of a call the call made: the response of that call, of the type its label says. *)
    Lemma got (j : nat) (c' : nat) (r : res) (rest : list nat) :
      nth_error h j = Some (t, Tracing.Returned c' r) -> Follows.inside t (firstn j h) = c' :: c :: rest ->
      H (Z.of_nat j) = Event_Respond a (moment h c') (response R r) [] /\
      gives N (response R r) r /\ typed_of c' r.
    Proof.
      intros E Er.
      assert (jc < j)%nat as L by (apply (in_call j t); rewrite Er; right; left; reflexivity).
      assert (In c' (begun (firstn j h))) as B0 by (apply (inside_begun t); rewrite Er; left; reflexivity).
      rewrite (H_at j t _ E). unfold event_at. rewrite (moment_before j c' B0). split; [reflexivity |]. split.
      - apply gives_response. intros v Hv. apply (named_at j t _ v E). right. exact Hv.
      - pose proof (asked_here j t _ E) as A. cbn [asked_at] in A. apply andb_true_iff in A as [A _].
        unfold caller_outside in A. rewrite Er, (code_after j L) in A. cbn in A.
        revert A. unfold typed_end, typed_of. rewrite (beginning_known j c' B0).
        destruct (beginning h c') as [[X o x | c0 f0 arg0 | c0 m args | c0 r0] |]; try (intros _; exact Logic.I).
        + destruct f0; try (intros _; exact Logic.I). apply returns_b_sound.
        + apply returns_b_sound.
    Qed.

    (** The response the call waits for is the end of the call it waits for, by the call's thread. *)
    Lemma answers_own (j : nat) (t' : tid) (e : mevent) (st : Follows.stage code obj) :
      nth_error h j = Some (t', e) -> answers (stage_of st) a (H (Z.of_nat j)) ->
      exists c' k r, st = Follows.Waits c' k /\ e = Tracing.Returned c' r /\ t' = t.
    Proof.
      intros E An. destruct st as [p | c' k |]; try contradiction. cbn in An.
      rewrite (H_at j t' e E) in An. unfold event_at in An.
      destruct e as [X o x | c0 f0 arg0 | c0 label args | c0 r].
      - destruct o; cbn in An; try contradiction; destruct x; cbn in An; contradiction.
      - destruct (shown known f0 arg0) as [[[m vs] act] |]; contradiction.
      - contradiction.
      - destruct An as [W M]. assert (t' = t) as -> by exact (one_thread j jc t' t _ _ E began W).
        destruct (returned_inside j t c0 r E) as [rest Er].
        assert (In c0 (begun (firstn j h))) as B0 by (apply (inside_begun t); rewrite Er; left; reflexivity).
        rewrite (moment_before j c0 B0) in M.
        assert (c0 = c') as -> by (apply (moment_one h c0 c'); [exact (begun_whole j c0 B0) | exact M]).
        exists c', k, r. auto.
    Qed.

    (** Where the call waits for a call that ends, its thread is in that call, made by the call. *)
    Lemma answered_above (j : nat) (c' : nat) (k : res -> program res) (r : res) :
      nth_error h j = Some (t, Tracing.Returned c' r) -> at_ j = Follows.Waits c' k ->
      exists rest, Follows.inside t (firstn j h) = c' :: c :: rest.
    Proof.
      intros E W. assert (j < List.length h)%nat as Lh by (apply nth_error_Some; rewrite E; discriminate).
      destruct (waits_made j c' k ltac:(lia) W) as (jb & e0 & Lb & Eb & Bb & In0).
      destruct (below_kept t c' jb e0 Eb Bb j ltac:(lia)) as [Ans | [over Eo]];
        [destruct (ended_twice j t c' r Ans E) |].
      destruct (returned_inside j t c' r E) as [rest Er]. rewrite Er in Eo.
      destruct over as [| o1 over]; cbn in Eo.
      - injection Eo as ->. destruct (Follows.inside t (firstn jb h)) as [| c0 rest0]; [discriminate In0 |].
        cbn in In0. apply Nat.eqb_eq in In0. subst c0. rewrite Er. eauto.
      - injection Eo as <- Erest. pose proof (Follows.once _ _ _ (stacks_before j) t) as Nd. rewrite Er in Nd.
        apply NoDup_cons_iff in Nd as [Nin _]. destruct Nin. rewrite Erest. apply in_or_app. right. left.
        reflexivity.
    Qed.

    (** ** Each thing the history has, to the call *)

    (** After the call's beginning, a thing the history has that is an event of the call's own takes the call
        to its next stage as `Conforms.takes` says, and any other leaves its stage. *)
    Lemma at_step (j : nat) (t' : tid) (e : mevent) :
      nth_error h j = Some (t', e) -> (jc < j)%nat ->
      (its (stage_of (at_ j)) a i (H (Z.of_nat j)) ->
         takes T known N a i (Z.of_nat j) (H (Z.of_nat j)) (stage_of (at_ j)) (stage_of (at_ (S j)))) /\
      (~ its (stage_of (at_ j)) a i (H (Z.of_nat j)) -> at_ (S j) = at_ j).
    Proof.
      intros E L. assert (j < List.length h)%nat as Lh by (apply nth_error_Some; rewrite E; discriminate).
      pose proof (at_steps j Lh) as Sj. rewrite (part_here j t' e E) in Sj.
      assert ((forall c0 r, e <> Tracing.Returned c0 r) ->
              Follows.innermost c (Follows.inside t' (firstn j h)) = false ->
              Follows.steps I traced (at_ j) [] (at_ (S j)) ->
              (its (stage_of (at_ j)) a i (H (Z.of_nat j)) ->
                 takes T known N a i (Z.of_nat j) (H (Z.of_nat j)) (stage_of (at_ j)) (stage_of (at_ (S j)))) /\
              (~ its (stage_of (at_ j)) a i (H (Z.of_nat j)) -> at_ (S j) = at_ j)) as Other.
      { intros NR In0 S0. split; [| intros _; exact (steps_nothing _ _ S0)].
        intros [D | An].
        - destruct (direct_own j t' _ E D) as (-> & _ & [[r Er] | [In1 _]]); [| congruence].
          destruct (NR _ _ Er).
        - destruct (answers_own j t' _ _ E An) as (c1 & k & r1 & _ & Er & _). destruct (NR _ _ Er). }
      destruct e as [X o x | c' f' arg' | c' label args | c' r]; cbn [Follows.part] in Sj.
      - destruct (Follows.innermost c (Follows.inside t' (firstn j h))) eqn:In0;
          [| exact (Other ltac:(intros; discriminate) eq_refl Sj)].
        destruct (own_performed j t' X o x E In0) as [Ev D].
        apply steps_one, takes_did in Sj. destruct Sj as (p & k & Ep & St & En). rewrite Ep, En.
        split; [intros _ | intros No; destruct No; left; exact D].
        exact (takes_op T known N a i _ _ p X o k x (settles_conv _ _ St) Ev).
      - destruct (Follows.innermost c (Follows.inside t' (firstn j h))) eqn:In0;
          [| exact (Other ltac:(intros; discriminate) eq_refl Sj)].
        destruct (own_began j t' c' f' arg' E In0) as [D Tk].
        apply steps_one, takes_called in Sj. destruct Sj as (p & k & Ep & St & En). rewrite Ep, En.
        split; [intros _ | intros No; destruct No; left; exact D]. cbn [stage_of].
        rewrite (moment_begins j t' _ c' E eq_refl). exact (Tk p k (settles_conv _ _ St)).
      - destruct (Follows.innermost c (Follows.inside t' (firstn j h))) eqn:In0;
          [| exact (Other ltac:(intros; discriminate) eq_refl Sj)].
        destruct (own_labelled j t' c' label args E In0) as [D Tk].
        apply steps_one, takes_labelled in Sj. destruct Sj as (p & k & Ep & St & En). rewrite Ep, En.
        split; [intros _ | intros No; destruct No; left; exact D]. cbn [stage_of].
        rewrite (moment_begins j t' _ c' E eq_refl). exact (Tk p k (settles_conv _ _ St)).
      - destruct (returned_inside j t' c' r E) as [rest Er]. rewrite Er in Sj.
        destruct (Nat.eqb c' c) eqn:Ec.
        + apply Nat.eqb_eq in Ec. subst c'.
          destruct (in_call j t') as [-> _]; [rewrite Er; left; reflexivity |].
          assert (Follows.caller c (c :: rest) = false) as Cf.
          { destruct rest as [| c0 rest0]; [reflexivity |]. cbn. apply Nat.eqb_neq. intros ->.
            pose proof (Follows.once _ _ _ (stacks_before j) t) as Nd. rewrite Er in Nd.
            apply NoDup_cons_iff in Nd as [Nin _]. apply Nin. left. reflexivity. }
          rewrite Cf in Sj. cbn in Sj. apply steps_one, takes_gave in Sj. destruct Sj as (p & Ep & St & En).
          rewrite Ep, En. rewrite (H_at j t _ E). unfold event_at. rewrite (moment_after j L).
          split; [intros _ | intros No; destruct No; left; split; reflexivity].
          apply (takes_end T known N a i _ _ p r (response R r) (settles_conv _ _ St) eq_refl).
          apply gives_response. intros v Hv. apply (named_at j t _ v E). right. exact Hv.
        + cbn [app] in Sj. destruct (Follows.caller c (c' :: rest)) eqn:Ca.
          * destruct rest as [| c0 rest0]; [discriminate Ca |]. cbn in Ca. apply Nat.eqb_eq in Ca. subst c0.
            destruct (in_call j t') as [-> _]; [rewrite Er; right; left; reflexivity |].
            destruct (got j c' r rest0 E Er) as (Ev & Gv & Ty).
            apply steps_one, takes_got in Sj. destruct Sj as (k & Ep & En). rewrite Ep, En. cbn [stage_of].
            rewrite Ev. split; [intros _ | intros No; destruct No; right; split; reflexivity].
            exact (takes_response T known N a i _ _ (moment h c') (typed_of c') k (response R r) [] r
                     eq_refl Gv Ty).
          * split; [| intros _; exact (steps_nothing _ _ Sj)].
            intros [D | An].
            -- destruct (direct_own j t' _ E D) as (-> & _ & [[r0 Er0] | [In1 NR]]).
               ++ injection Er0 as -> _. rewrite Nat.eqb_refl in Ec. discriminate Ec.
               ++ destruct (NR c' r eq_refl).
            -- destruct (answers_own j t' _ _ E An) as (c1 & k & r1 & W & Eq & ->).
               injection Eq as <- <-.
               destruct (answered_above j c' k r E W) as [rest1 Er1]. rewrite Er in Er1. injection Er1 as ->.
               cbn in Ca. rewrite Nat.eqb_refl in Ca. discriminate Ca.
    Qed.

    (** The call's stage at each moment. *)
    Definition stage_at (w : Z) : stage := stage_of (at_ (Nat.min (Z.to_nat w) (List.length h))).

    (** An end of the call, as the execution has it, is the end of the call in the history. *)
    Lemma responded (k : Z) (r : Response) (spawns : list Spawn) :
      H k = Event_Respond a i r spawns ->
      exists jk r0, k = Z.of_nat jk /\ nth_error h jk = Some (t, Tracing.Returned c r0).
    Proof.
      intros Ek. destruct (happened k) as (jk & tk & ek & -> & Ek'); [rewrite Ek; discriminate |].
      exists jk. rewrite (H_at jk tk ek Ek') in Ek. unfold event_at in Ek.
      destruct ek as [X o x | c0 f0 arg0 | c0 label args | c0 r0].
      - destruct o; cbn in Ek; try discriminate Ek; destruct x; discriminate Ek.
      - destruct (shown known f0 arg0) as [[[m vs] act] |]; discriminate Ek.
      - discriminate Ek.
      - injection Ek as W M _. assert (tk = t) as -> by exact (one_thread jk jc tk t _ _ Ek' began W).
        destruct (returned_inside jk t c0 r0 Ek') as [rest Er].
        assert (c0 = c) as ->.
        { apply (moment_is jk); [| exact M]. apply (inside_begun t). rewrite Er. left. reflexivity. }
        exists r0. auto.
    Qed.

    (** The call made at the moment `i` by the thread named `a` follows the program of its closure. *)
    Theorem call_follows : follows T known N H a i (Conforms.run known f arg).
    Proof.
      assert (jc < List.length h)%nat as Lc by (apply nth_error_Some; rewrite began; discriminate).
      split; [| split].
      - intros w Lw D. destruct (happened w) as (j & t' & e & -> & E); [intros Es; rewrite Es in D; exact D |].
        destruct (direct_own j t' e E D) as (_ & L & _). lia.
      - intros k w r spawns Ek Lkw D. destruct (responded k r spawns Ek) as (jk & r0 & -> & Ek').
        destruct (happened w) as (j & t' & e & -> & E); [intros Es; rewrite Es in D; exact D |].
        assert (In c (Tracing.answered (firstn j h))) as Ans by (apply (ended_before j jk t c r0 Ek'); lia).
        destruct (direct_own j t' e E D) as (-> & L & [[r1 ->] | [In1 _]]).
        + exact (ended_twice j t c r1 Ans E).
        + apply (Follows.open _ _ _ (stacks_before j) t c); [| exact Ans].
          destruct (Follows.inside t (firstn j h)) as [| c0 rest]; [discriminate In1 |].
          cbn in In1. apply Nat.eqb_eq in In1. subst c0. left. reflexivity.
      - exists stage_at. split.
        + unfold stage_at. replace (Nat.min (Z.to_nat (i + 1)) (List.length h)) with (S jc) by lia.
          rewrite (at_begun (S jc)) by lia. reflexivity.
        + intros w Lw. unfold stage_at. destruct (Z_lt_ge_dec w (Z.of_nat (List.length h))) as [Lh | Lh].
          * assert (exists j, w = Z.of_nat j /\ (jc < j < List.length h)%nat) as (j & -> & Lj & Ljh)
              by (exists (Z.to_nat w); lia).
            rewrite Nat2Z.id. replace (Z.to_nat (Z.of_nat j + 1)) with (S j) by lia.
            rewrite !Nat.min_l by lia.
            destruct (nth_error h j) as [[t' e] |] eqn:E; [| apply nth_error_None in E; lia].
            destruct (at_step j t' e E Lj) as [Own Other]. split; [exact Own |].
            intros No. f_equal. exact (Other No).
          * rewrite H_none by lia. rewrite !Nat.min_r by lia. split; [| reflexivity].
            intros [[] | An]. destruct (stage_of (at_ (List.length h))); destruct An.
    Qed.

  End Call.

  (** ** Every call of the code *)

  (** Each call the history begins has a stage before each thing the history has, and what that thing is to the
      call takes it to its next stage (`Follows.calls_follow_at`). *)
  Hypothesis followed : forall c, (c < List.length (begun h))%nat ->
    exists q (at_ : nat -> Follows.stage code obj), Follows.begun_as I h c q /\ at_ 0%nat = Follows.Runs q /\
      forall j, (j < List.length h)%nat -> Follows.steps I traced (at_ j) (Follows.part_at c h j) (at_ (S j)).

  (** The number of a call begun is below the count of the calls begun. *)
  Lemma call_number (j : nat) (t : tid) (e : mevent) (c : nat) :
    nth_error h j = Some (t, e) -> begins e = Some c -> (c < List.length (begun h))%nat.
  Proof.
    intros E B. pose proof (Follows.bounded _ _ _ (stacks_before (S j)) t c) as Bd.
    rewrite (firstn_next h j _ E), (Follows.inside_began code obj _ _ _ _ B) in Bd.
    specialize (Bd (or_introl eq_refl)). rewrite <- (firstn_next h j _ E) in Bd.
    rewrite <- (firstn_skipn (S j) h), begun_app, length_app. lia.
  Qed.

  (** The call of a closure begun at a place follows the closure's program. *)
  Theorem began_follows (j : nat) (t : tid) (c : nat) (f : code) (arg : val) :
    nth_error h j = Some (t, Began c f arg) -> follows T known N H (who t) (Z.of_nat j) (Conforms.run known f arg).
  Proof.
    intros E. destruct (followed c (call_number j t _ c E eq_refl)) as (q & at_ & B & A0 & St).
    apply (call_follows c j t f arg E at_); [| exact St]. rewrite A0. f_equal.
    destruct B as (t0 & before & after & [(f0 & arg0 & σ & Eh & ->) | (label & args & σ & σ' & Eh & _)]).
    - assert (nth_error h (List.length before) = Some (t0, Began c f0 arg0)) as E0
        by (rewrite Eh, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      pose proof (moment_begins _ _ _ c E0 eq_refl) as M0. rewrite (moment_begins j t _ c E eq_refl) in M0.
      assert (List.length before = j) as El by lia. rewrite El, E in E0. injection E0 as _ <- <-. reflexivity.
    - assert (nth_error h (List.length before) = Some (t0, BeganLabelled c label args)) as E0
        by (rewrite Eh, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      pose proof (moment_begins _ _ _ c E0 eq_refl) as M0. rewrite (moment_begins j t _ c E eq_refl) in M0.
      assert (List.length before = j) as El by lia. rewrite El, E in E0. discriminate E0.
  Qed.

  (** ** What a call shown runs *)

  (** A method called on a function the code wrote, taken as an object, runs the function. *)
  Hypothesis function_object : forall s f args, written known f ->
    Conforms.run known (Method s) (VList (VCode f :: args)) = Conforms.run known f (VList args).

  (** A method of an object, taken as what a thread runs, runs the method on the object. *)
  Hypothesis bound_method :
    forall s on arg, Conforms.run known (Bound s on) arg = Conforms.run known (Method s) (VList [on]).

  (** A function runs the same on what it is called with as on the list of its arguments. *)
  Hypothesis arguments_only :
    forall c arg, applied c arg -> Conforms.run known c arg = Conforms.run known c (VList (arguments arg)).

  (** A function a call is shown to run is one the code wrote. *)
  Definition written_in (x : intent) : Prop :=
    match x with AsFunction c _ => written known c | AsMethod _ _ _ => True end.

  (** What a method on an object with arguments is meant to run is what the method runs. *)
  Lemma meant_does (s : sym) (on : val) (args : list val) :
    written_in (meant known s on args) ->
    Conforms.run known (Method s) (VList (on :: args)) = does known (meant known s on args).
  Proof.
    unfold meant. destruct on; try reflexivity. destruct (applies known (label_of s)); [| reflexivity].
    intros W. exact (function_object s _ args W).
  Qed.

  (** A call recorded runs what it is shown to run. *)
  Lemma shown_does (f : code) (arg : val) (m : string) (vs : list val) (act : intent) :
    shown known f arg = Some (m, vs, act) -> traced f arg = true -> written_in act ->
    Conforms.run known f arg = does known act.
  Proof.
    intros Sh Tr W. destruct f as [def scope group | body scope | s | s on | cls].
    - cbn in Sh. injection Sh as _ _ <-. apply arguments_only. destruct arg; exact Logic.I.
    - cbn in Sh. injection Sh as _ _ <-. apply arguments_only.
      destruct arg as [| | | | | | [| v vs0]]; try exact Logic.I. discriminate Tr.
    - destruct arg as [| | | | | | [| on args]]; try discriminate Sh. cbn in Sh. injection Sh as _ _ <-.
      exact (meant_does s on args W).
    - cbn in Sh. injection Sh as _ _ <-. rewrite bound_method. exact (meant_does s on [] W).
    - discriminate Sh.
  Qed.

  (** A call the execution has: the values it shows are named, it is agreed, and where it is shown to run
      something, it follows that. *)
  Lemma invoked (w : Z) (a : Value) (inside : option Z) (m : string) (ys : list Value) :
    H w = Event_Invoke a inside (Invocation_mk m ys) ->
    exists vs act, Forall2 (names N) ys vs /\ agreed T known m vs act = true /\
      forall x, act = Some x -> written_in x -> follows T known N H a w (does known x).
  Proof.
    intros He. destruct (happened w) as (j & t & e & -> & E); [rewrite He; discriminate |].
    rewrite (H_at j t e E) in He. unfold event_at in He. pose proof (asked_here j t e E) as A.
    destruct e as [X o x | c f arg | c label args | c r].
    - destruct o; cbn in He; try discriminate He; destruct x; discriminate He.
    - assert (forall v, In v (match shown known f arg with Some (_, vs, _) => vs | None => [] end) ->
                has_name R v) as Hn.
      { intros v Hv. apply (named_at j t _ v E). right. exact Hv. }
      cbn [asked_at] in A. destruct (shown known f arg) as [[[m0 vs] act] |] eqn:Sh; [| discriminate He].
      injection He as <- <- <- <-. apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [Ag _].
      exists vs, (Some act). split; [exact (names_map vs Hn) | split; [exact Ag |]].
      intros x Ex W. injection Ex as <-.
      rewrite <- (shown_does f arg m0 vs act Sh (recorded σ0 h sound_all _ _ _ _ _ _ (split_at h j _ E)) W).
      exact (began_follows j t c f arg E).
    - injection He as <- <- <- <-. cbn [asked_at] in A. apply andb_true_iff in A as [Ag _].
      exists args, None. split; [| split; [exact Ag | intros x Hx; discriminate Hx]].
      apply names_map. intros v Hv. apply (named_at j t _ v E). right. exact Hv.
    - discriminate He.
  Qed.

  (** ** The laws of calls *)

  (** Each call of a method of the code runs the method. *)
  Theorem run_method_calls : method_calls T known N H.
  Proof.
    intros w a inside s cls r d y ys He Hy Hd. destruct (invoked _ _ _ _ _ He) as (vs & act & Hys & Ag & Fo).
    inversion Hys as [| y0 v0 ys0 rest Hy0 Hrest]; subst. pose proof (names_one N _ _ _ Hy0 Hy) as ->.
    destruct (agreed_method T known _ _ _ s cls r d rest Ag eq_refl eq_refl Hd) as [-> Hpassed].
    exists rest. split; [exact Hrest | split; [exact Hpassed | exact (Fo _ eq_refl Logic.I)]].
  Qed.

  (** Each call of a method of an object alone of its class, with no state, runs the method on the object. *)
  Theorem run_module_calls : module_calls T known N H.
  Proof.
    intros w a inside owner name signature c d ys He Hc Hmod Hat Hd.
    destruct (invoked _ _ _ _ _ He) as (vs & act & Hys & Ag & Fo).
    destruct (agreed_module T known _ _ _ owner name signature c d Ag eq_refl Hc Hmod Hat Hd) as [-> Hpassed].
    exists vs. split; [exact Hys | split; [exact Hpassed | exact (Fo _ eq_refl Logic.I)]].
  Qed.

  (** Each call that applies a function the code wrote runs it. *)
  Theorem run_function_calls : function_calls T known N H.
  Proof.
    intros w a inside m c y ys He Happ Hy W. destruct (invoked _ _ _ _ _ He) as (vs & act & Hys & Ag & Fo).
    inversion Hys as [| y0 v0 ys0 rest Hy0 Hrest]; subst. pose proof (names_one N _ _ _ Hy0 Hy) as ->.
    destruct (agreed_function T known _ _ _ c rest Ag Happ eq_refl) as [-> Hgiven].
    exists rest. split; [exact Hrest | split; [exact Hgiven | exact (Fo _ eq_refl W)]].
  Qed.

  (** Each call of a member that is a value of the class runs what reads the value. *)
  Theorem run_value_calls : value_calls T known N H.
  Proof.
    intros w a inside s cls r y He Hy Hv. destruct (invoked _ _ _ _ _ He) as (vs & act & Hys & Ag & Fo).
    inversion Hys as [| y0 v0 ys0 rest Hy0 Hrest]; subst. inversion Hrest; subst.
    pose proof (names_one N _ _ _ Hy0 Hy) as ->.
    pose proof (agreed_value T known _ _ _ s cls r Ag eq_refl eq_refl Hv) as ->. exact (Fo _ eq_refl Logic.I).
  Qed.

  (** No event of the history is a call made and responded to at once. *)
  Lemma no_atomic (w : Z) a inside inv resp spawns : H w <> Event_Atomic a inside inv resp spawns.
  Proof.
    intros He. destruct (happened w) as (j & t & e & -> & E); [rewrite He; discriminate |].
    rewrite (H_at j t e E) in He. unfold event_at in He. destruct e as [X o x | c f arg | c label args | c r].
    - destruct o; cbn in He; try discriminate He; destruct x; discriminate He.
    - destruct (shown known f arg) as [[[m0 vs] act] |]; discriminate He.
    - discriminate He.
    - discriminate He.
  Qed.

  Theorem run_never_atomic : never_atomic T known N H.
  Proof. intros w a inside m ys resp spawns He. destruct (no_atomic _ _ _ _ _ _ He). Qed.

  (** The machine calls no constructor of a class of the code by its label: the object is made where it is
      made. *)
  Theorem run_constructor_calls : constructor_calls T known N H.
  Proof.
    split.
    - intros w a inside cls c signature ys He Hc Hmod. destruct (invoked _ _ _ _ _ He) as (vs & act & _ & Ag & _).
      destruct (agreed_made T known _ _ _ cls signature c Ag eq_refl Hc Hmod).
    - intros w a inside cls c signature ys resp spawns He. destruct (no_atomic _ _ _ _ _ _ He).
  Qed.

  (** ** Responses *)

  (** A response the execution has is the end of a call in the history, begun before it. *)
  Lemma responded_at (k : Z) (a : Value) (called : Z) (r : Response) (spawns : list Spawn) :
    H k = Event_Respond a called r spawns ->
    exists j t c r0, k = Z.of_nat j /\ nth_error h j = Some (t, Tracing.Returned c r0) /\ a = who t /\
      called = moment h c /\ In c (begun (firstn j h)).
  Proof.
    intros He. destruct (happened k) as (j & t & e & -> & E); [rewrite He; discriminate |].
    rewrite (H_at j t e E) in He. unfold event_at in He. destruct e as [X o x | c f arg | c label args | c r0].
    - destruct o; cbn in He; try discriminate He; destruct x; discriminate He.
    - destruct (shown known f arg) as [[[m0 vs] act] |]; discriminate He.
    - discriminate He.
    - injection He as <- <- _ _. destruct (returned_inside j t c r0 E) as [rest Er].
      assert (In c (begun (firstn j h))) as B0 by (apply (inside_begun t); rewrite Er; left; reflexivity).
      exists j, t, c, r0. rewrite (moment_before j c B0). auto.
  Qed.

  (** Each call is responded to at most once, after it is made. *)
  Theorem run_answered_once : answered_once H.
  Proof.
    split.
    - intros k k' a called r r' spawns spawns' Hk Hk'.
      destruct (responded_at _ _ _ _ _ Hk) as (j & t & c & r0 & -> & E & -> & -> & B0).
      destruct (responded_at _ _ _ _ _ Hk') as (j' & t' & c' & r1 & -> & E' & W & M & B1).
      pose proof (one_thread j j' t t' _ _ E E' W) as <-.
      pose proof (moment_one h c c' (begun_whole j c B0) M) as <-.
      destruct (Nat.lt_total j j') as [L | [-> | L]]; [| reflexivity |].
      + destruct (ended_twice j' t c r1 (ended_before j' j t c r0 E L) E').
      + destruct (ended_twice j t c r0 (ended_before j j' t c r1 E' L) E).
    - intros k a called r spawns Hk.
      destruct (responded_at _ _ _ _ _ Hk) as (j & t & c & r0 & -> & E & _ & -> & B0).
      rewrite <- (moment_before j c B0). unfold moment.
      destruct (place_of_some (firstn j h) c 0 B0) as [j0 E0]. rewrite E0.
      destruct (place_of_found _ _ 0%nat j0 E0) as (_ & t0 & e0 & Hn & _).
      assert (j0 - 0 < List.length (firstn j h))%nat as Lt by (apply nth_error_Some; rewrite Hn; discriminate).
      pose proof (firstn_le_length j h) as Le. lia.
  Qed.

  (** ** Objects made *)

  (** The class the history has for an object at a part of it, it has for the object at each longer part. *)
  Lemma class_later (j j' : nat) (r : nat) (cls : string) :
    (j <= j')%nat -> class_of_place σ0 (firstn j h) r = Some cls -> class_of_place σ0 (firstn j' h) r = Some cls.
  Proof.
    intros L Hc. replace (firstn j h) with (firstn j (firstn j' h)) in Hc by (rewrite firstn_firstn; f_equal; lia).
    rewrite <- (firstn_skipn j (firstn j' h)). apply class_of_place_more. exact Hc.
  Qed.

  (** An object the execution says is made: the operation that made it, at a place of the history. *)
  Lemma made_at (w : Z) b inside y cls hs :
    H w = Event_Make b inside y cls hs ->
    exists j t fields r, w = Z.of_nat j /\ nth_error h j = Some (t, Performed (ObjNew cls fields) (inr r)) /\
      y = name_of R (vref cls r) /\ has_name R (vref cls r) /\
      hs = map (fun fv => Held_mk (field_label T cls (fst fv)) (name_of R (snd fv))) fields.
  Proof.
    intros He. destruct (happened w) as (j & t & e & -> & E); [rewrite He; discriminate |].
    pose proof (named_at j t e) as Hn. rewrite (H_at j t e E) in He. unfold event_at in He.
    destruct e as [X o x | c f arg | c label args | c r0].
    - destruct o; cbn in He; try discriminate He; destruct x as [e0 | r1]; try discriminate He.
      injection He as _ _ <- <- <-. exists j, t, fields, r1. repeat split; try reflexivity; [exact E |].
      apply (Hn _ E). right. left. reflexivity.
    - destruct (shown known f arg) as [[[m0 vs] act] |]; discriminate He.
    - discriminate He.
    - discriminate He.
  Qed.

  (** Each object the execution says is made is an object of the code, made once. *)
  Theorem run_made_once : made_once N H.
  Proof.
    split.
    - intros w b inside y cls hs He. destruct (made_at _ _ _ _ _ _ He) as (j & t & fields & r & _ & _ & -> & Hn & _).
      exists r. exact (named_all _ Hn).
    - assert (forall j j' t t' cls cls' fields fields' r,
                (j < j')%nat -> nth_error h j = Some (t, Performed (ObjNew cls fields) (inr r)) ->
                nth_error h j' = Some (t', Performed (ObjNew cls' fields') (inr r)) -> False) as Twice.
      { intros j j' t t' cls cls' fields fields' r L E E'.
        pose proof (fresh σ0 h sound_all _ _ _ _ r cls' (split_at h j' _ E') eq_refl) as Fr.
        unfold class_of_place in Fr. destruct (s_obj σ0 r) as [[c0 fs0] |]; [discriminate Fr |].
        apply (class_made_in (firstn j' h) t (Performed (ObjNew cls fields) (inr r)) r cls);
          [| reflexivity | exact Fr].
        apply (nth_error_In _ j). rewrite nth_firstn by exact L. exact E. }
      intros w w' b inside y cls hs b' inside' cls' hs' He He'.
      destruct (made_at _ _ _ _ _ _ He) as (j & t & fields & r & -> & E & -> & Hn & _).
      destruct (made_at _ _ _ _ _ _ He') as (j' & t' & fields' & r' & -> & E' & Ey & Hn' & _).
      pose proof (named_all _ Hn) as A. pose proof (named_all _ Hn') as B. rewrite <- Ey in B.
      pose proof (names_one N _ _ _ A B) as Eq. injection Eq as _ <-.
      destruct (Nat.lt_total j j') as [L | [-> | L]]; [| reflexivity |].
      + destruct (Twice _ _ _ _ _ _ _ _ _ L E E').
      + destruct (Twice _ _ _ _ _ _ _ _ _ L E' E).
  Qed.

  (** ** What only the code touches *)

  (** The object an operation's event is of; where only the code touches the object, what is asked of the
      operation says it is in a call of the code. *)
  Lemma touched_said (a : Value) (i : Z) (out : bool) (clsf : nat -> string) (X : Type) (o : op X) (x : X)
      inside yo :
    touched (op_said T a i clsf R o x) = Some (inside, yo) ->
    inside = Some i /\ exists cls r, yo = name_of R (vref cls r) /\ In (vref cls r) (op_vals clsf o x) /\
      (op_inside T out clsf o = true -> private_b T cls = true -> out = false).
  Proof.
    assert (forall cls, negb out || negb (private_b T cls) = true -> private_b T cls = true -> out = false) as Hin.
    { intros cls Hx Hp. rewrite Hp in Hx. destruct out; [discriminate Hx | reflexivity]. }
    destruct o; cbn [op_said touched op_vals op_inside]; try discriminate.
    - destruct x as [e | r0]; [discriminate |]. intros E. injection E as <- <-. split; [reflexivity |].
      exists cls, r0. split; [reflexivity | split; [left; reflexivity | apply Hin]].
    - destruct x as [e | v]; [discriminate |]. intros E. injection E as <- <-. split; [reflexivity |].
      exists (clsf r), r. split; [reflexivity | split; [left; reflexivity | apply Hin]].
    - intros E. injection E as <- <-. split; [reflexivity |].
      exists (clsf r), r. split; [reflexivity | split; [left; reflexivity | apply Hin]].
    - intros E. injection E as <- <-. split; [reflexivity |].
      exists (clsf r), r. split; [reflexivity | split; [left; reflexivity | apply Hin]].
    - intros E. injection E as <- <-. split; [reflexivity |].
      exists (clsf r), r. split; [reflexivity | split; [left; reflexivity | apply Hin]].
  Qed.

  (** A thread in a call of the code is in a call of a closure, begun at a place of the history: the moment
      of the innermost call the thread is in. *)
  Lemma inside_code (j : nat) (t : tid) :
    outside (firstn j h) t = false ->
    exists jc tc c f arg, nth_error h jc = Some (tc, Began c f arg) /\ around (firstn j h) t = Z.of_nat jc.
  Proof.
    unfold outside, around. destruct (Follows.inside t (firstn j h)) as [| c rest] eqn:Ei; [discriminate |].
    intros Hc. apply negb_false_iff in Hc. unfold of_the_code in Hc.
    destruct (beginning (firstn j h) c) as [e |] eqn:B; [| discriminate Hc].
    destruct e as [X o x | c0 f arg | c0 label args | c0 r]; try discriminate Hc.
    destruct (beginning_found _ _ _ B) as (k & tc & Hn & Hb). cbn in Hb. injection Hb as ->.
    apply nth_firstn_some in Hn. exists k, tc, c, f, arg. split; [exact Hn |].
    assert (In c (begun (firstn j h))) as B0 by (apply (inside_begun t); rewrite Ei; left; reflexivity).
    rewrite (moment_before j c B0). exact (moment_begins k tc _ c Hn eq_refl).
  Qed.

  (** A call of a closure begun in the history is a call of the code, as `Conforms.of_code` says. *)
  Lemma began_of_code (jc : nat) (tc : tid) (c : nat) (f : code) (arg : val) :
    nth_error h jc = Some (tc, Began c f arg) -> of_code T known N H (Z.of_nat jc).
  Proof.
    intros E. pose proof (asked_here jc tc _ E) as A. cbn [asked_at] in A.
    assert (forall v, In v (match shown known f arg with Some (_, vs, _) => vs | None => [] end) ->
              names N (name_of R v) v) as Hnamed.
    { intros v Hv. apply named_all. apply (named_at jc tc _ v E). right. exact Hv. }
    pose proof (H_at jc tc _ E) as He. unfold event_at in He.
    destruct (shown known f arg) as [[[m vs] y] |] eqn:Sh; [| discriminate A].
    apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [Ag _].
    exists (who tc), (Some (around (firstn jc h) tc)), m, (map (name_of R) vs). split; [exact He |].
    destruct (agreed_coded T known m vs y Ag) as
      [(o1 & n1 & g1 & cls2 & r2 & rest & d & -> & -> & Himpl) |
       [(o1 & n1 & g1 & c1 & d & -> & Hc & Hmod & Hat & Himpl) |
        [(o1 & n1 & g1 & cls2 & r2 & -> & -> & Hval) |
         [(c1 & rest & Happ & -> & Hw) | (s & owner & args & c1 & d & -> & Hc & Hmod & Hat & Himpl)]]]].
    - left. exists (Member o1 n1 g1), cls2, r2, d, (name_of R (vref cls2 r2)), (map (name_of R) rest).
      repeat split; try reflexivity; [apply Hnamed; left; reflexivity | exact Himpl].
    - right. left. exists o1, n1, g1, o1, c1, d. auto.
    - right. right. right. right. exists (Member o1 n1 g1), cls2, r2, (name_of R (vref cls2 r2)).
      repeat split; try reflexivity; [apply Hnamed; left; reflexivity | exact Hval].
    - right. right. left. exists c1, (name_of R (VCode c1)), (map (name_of R) rest).
      repeat split; try reflexivity; [exact Happ | apply Hnamed; left; reflexivity | exact Hw].
    - right. left. destruct (agreed_parts T known _ _ _ Ag) as (Hm & _).
      pose proof (shown_method known f arg m vs s _ args Sh) as Em.
      destruct (label_parses s m (eq_sym Em) Hm) as (o1 & n1 & g1 & -> & _).
      exists o1, n1, g1, owner, c1, d. repeat split; assumption.
  Qed.

  (** An object that only the code touches is made, read, marked, written and entered in a call of the code. *)
  Theorem run_fields_private : fields_private T known N H.
  Proof.
    intros w inside yo cls r Htouch Hyo Hpriv.
    destruct (happened w) as (j & t & e & -> & E). { intros Es. rewrite Es in Htouch. discriminate Htouch. }
    pose proof (asked_here j t e E) as A. pose proof (named_at j t e) as Hn.
    rewrite (H_at j t e E) in Htouch. unfold event_at in Htouch.
    destruct e as [X o x | c f arg | c label args | c r0].
    2: destruct (shown known f arg) as [[[m0 vs] act] |]; discriminate Htouch.
    2, 3: discriminate Htouch.
    destruct (touched_said _ _ (outside (firstn j h) t) _ _ _ _ _ _ Htouch) as (-> & cls1 & r1 & -> & Hin & Hcoded).
    pose proof (names_one N _ _ _ (named_all _ (Hn _ E (or_intror Hin))) Hyo) as Eq. injection Eq as -> ->.
    cbn [asked_at] in A. apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [_ Ins].
    destruct (inside_code j t (Hcoded Ins Hpriv)) as (jc & tc & c & f & arg & Ec & ->).
    exists (Z.of_nat jc). split; [reflexivity | exact (began_of_code jc tc c f arg Ec)].
  Qed.

  (** ** What a variable holds *)

  (** Each read of a variable gave what the history before it says the variable holds (`Held.run_held`). *)
  Hypothesis reads_all : reads_hold σ0 h.

  (** An object an operation's event names, where the operation makes none: its class is the one the history
      had for it before the operation, and it is named. *)
  Lemma object_named (j : nat) (t : tid) (X : Type) (o : op X) (x : X) (r : nat) :
    nth_error h j = Some (t, Performed o x) -> makes (@Performed code obj X o x) = None ->
    In (vref (class_in σ0 (firstn j h ++ [(t, Performed o x)]) r) r)
       (op_vals (class_in σ0 (firstn j h ++ [(t, Performed o x)])) o x) ->
    class_in σ0 (firstn j h ++ [(t, Performed o x)]) r = class_in σ0 (firstn j h) r /\
    class_of_place σ0 (firstn j h) r = Some (class_in σ0 (firstn j h) r) /\
    names N (name_of R (vref (class_in σ0 (firstn j h) r) r)) (vref (class_in σ0 (firstn j h) r) r).
  Proof.
    intros E Hm Hin.
    assert (class_in σ0 (firstn j h ++ [(t, Performed o x)]) r = class_in σ0 (firstn j h) r) as Ec
      by (unfold class_in; rewrite class_of_place_same by exact Hm; reflexivity).
    pose proof (asked_here j t _ E) as A. cbn [asked_at] in A. apply andb_true_iff in A as [_ Pl].
    pose proof (placed_some _ _ _ _ _ Pl Hin) as Hc. rewrite class_of_place_same in Hc by exact Hm.
    rewrite Ec in Hc. split; [exact Ec | split; [exact Hc |]]. rewrite <- Ec.
    apply named_all. apply (named_at j t _ _ E). right. exact Hin.
  Qed.

  (** The operation behind a read the execution has. *)
  Lemma read_at (w : Z) a ins yo f y :
    H w = Event_Read a ins yo f y ->
    exists j t r f0 v, w = Z.of_nat j /\ nth_error h j = Some (t, Performed (ObjGet r f0) (inr v)) /\
      a = who t /\ yo = name_of R (vref (class_in σ0 (firstn j h) r) r) /\
      f = field_label T (class_in σ0 (firstn j h) r) f0 /\ y = name_of R v.
  Proof.
    intros He. destruct (happened w) as (j & t & e & -> & E); [rewrite He; discriminate |].
    pose proof (object_named j t) as On. rewrite (H_at j t e E) in He. unfold event_at in He.
    destruct e as [X o x | c f1 arg | c label args | c r0].
    - destruct o; cbn in He; try discriminate He; destruct x as [e0 | v]; try discriminate He.
      destruct (On _ _ _ r E eq_refl (or_introl eq_refl)) as (Ec & _). rewrite Ec in He.
      injection He as <- _ <- <- <-. exists j, t, r, name, v. repeat split; auto.
    - destruct (shown known f1 arg) as [[[m0 vs] act] |]; discriminate He.
    - discriminate He.
    - discriminate He.
  Qed.

  (** The operation behind a write the execution has. *)
  Lemma write_at (w : Z) b ins yo f y :
    H w = Event_Write b ins yo f y ->
    exists j t r f0 v x, w = Z.of_nat j /\ nth_error h j = Some (t, Performed (ObjSet r f0 v) x) /\
      yo = name_of R (vref (class_in σ0 (firstn j h) r) r).
  Proof.
    intros He. destruct (happened w) as (j & t & e & -> & E); [rewrite He; discriminate |].
    pose proof (object_named j t) as On. rewrite (H_at j t e E) in He. unfold event_at in He.
    destruct e as [X o x | c f1 arg | c label args | c r0].
    - destruct o; cbn in He; try discriminate He; try (destruct x; discriminate He).
      destruct (On _ _ _ r E eq_refl (or_introl eq_refl)) as (Ec & _). rewrite Ec in He.
      injection He as _ _ <- _ _. exists j, t, r, name, v, x. repeat split; auto.
    - destruct (shown known f1 arg) as [[[m0 vs] act] |]; discriminate He.
    - discriminate He.
    - discriminate He.
  Qed.

  (** Two objects named the same, each named, are one object of one class. *)
  Lemma one_object (cls cls' : string) (r r' : nat) :
    names N (name_of R (vref cls r)) (vref cls r) -> names N (name_of R (vref cls' r')) (vref cls' r') ->
    name_of R (vref cls r) = name_of R (vref cls' r') -> cls = cls' /\ r = r'.
  Proof. intros A B Eq. rewrite Eq in A. pose proof (names_one N _ _ _ A B) as X. injection X as -> ->. auto. Qed.

  (** What a thread reads of a variable is what was last written there, or else what the variable was made
      holding. *)
  Theorem run_variables_hold : variables_hold N H.
  Proof.
    intros w a inside yo f y cls r He Hyo Hvar _ Hwrites.
    destruct (read_at _ _ _ _ _ _ He) as (j & t & r0 & f0 & v & -> & E & -> & -> & -> & ->).
    destruct (object_named j t _ _ _ r0 E eq_refl (or_introl eq_refl)) as (_ & Hc & Hn).
    pose proof (names_one N _ _ _ Hn Hyo) as Eq. injection Eq as Ecls ->. rewrite Ecls in *.
    pose proof (asked_here j t _ E) as A. cbn [asked_at] in A. apply andb_true_iff in A as [A _].
    apply andb_true_iff in A as [A _]. apply andb_true_iff in A as [_ Ok]. cbn in Ok. rewrite Ecls, Hvar in Ok.
    cbn in Ok. apply andb_true_iff in Ok as [Ok _]. apply String.eqb_eq in Ok. subst f0.
    pose proof (reads_all _ _ _ _ r var_field v cls (split_at h j _ E) eq_refl Hc Hvar) as Hh.
    destruct (holds_last _ _ _ Hh) as (k & t2 & e2 & Hk & Hp & Later).
    assert (k < j)%nat as Lk.
    { assert (k < List.length (firstn j h))%nat as Lt by (apply nth_error_Some; rewrite Hk; discriminate).
      pose proof (firstn_le_length j h). lia. }
    apply nth_firstn_some in Hk.
    assert (forall j' b ins' f' y', (k < j' < j)%nat ->
              H (Z.of_nat j') <> Event_Write b ins' (name_of R (vref cls r)) f' y') as Quiet.
    { intros j' b ins' f' y' [L1 L2] Hw.
      destruct (write_at _ _ _ _ _ _ Hw) as (j0 & t' & r' & f1 & v' & x' & Ej & E' & Ey).
      apply Nat2Z.inj in Ej. subst j0.
      destruct (object_named j' t' _ _ _ r' E' eq_refl (or_introl eq_refl)) as (_ & _ & Hn').
      destruct (one_object _ _ _ _ Hn Hn' Ey) as [_ <-].
      assert (puts (Performed (ObjSet r f1 v') x') r = None) as Pn
        by (apply (Later j' t'); [exact L1 | rewrite nth_firstn by exact L2; exact E']).
      cbn in Pn. rewrite Nat.eqb_refl in Pn. discriminate Pn. }
    destruct (puts_cases _ _ _ Hp) as [(c & fields & -> & Hf) | (f2 & x2 & ->)].
    - right. pose proof (asked_here k t2 _ Hk) as Ak. cbn [asked_at] in Ak. apply andb_true_iff in Ak as [Ak _].
      apply andb_true_iff in Ak as [Ak _]. apply andb_true_iff in Ak as [_ Okk].
      pose proof (H_at k t2 _ Hk) as Hev. unfold event_at in Hev.
      pose proof (fresh σ0 h sound_all _ _ _ _ r c (split_at h k _ Hk) eq_refl) as Fr.
      assert (class_of_place σ0 (firstn (S k) h) r = Some c) as Hck.
      { rewrite (firstn_next h k _ Hk). unfold class_of_place in *.
        destruct (s_obj σ0 r) as [[c0 fs0] |]; [discriminate Fr |].
        rewrite class_made_last, Fr. cbn. rewrite Nat.eqb_refl. reflexivity. }
      pose proof (class_later (S k) j r c ltac:(lia) Hck) as Hcj. rewrite Hc in Hcj. injection Hcj as <-.
      cbn in Okk. rewrite Hvar in Okk. cbn in Okk.
      destruct fields as [| [f1 v1] [|]]; try discriminate Okk. apply String.eqb_eq in Okk. subst f1.
      cbn in Hf. injection Hf as ->. cbn in Hev. split.
      + intros k0 b ins y' Lk0 Hw.
        destruct (write_at _ _ _ _ _ _ Hw) as (j0 & t0 & r' & f1 & v' & x' & -> & E0 & Ey).
        destruct (object_named j0 t0 _ _ _ r' E0 eq_refl (or_introl eq_refl)) as (_ & Hc0 & Hn0).
        destruct (one_object _ _ _ _ Hn Hn0 Ey) as [_ <-].
        destruct (Nat.lt_total j0 k) as [L | [-> | L]].
        * rewrite (class_later j0 k r _ ltac:(lia) Hc0) in Fr. discriminate Fr.
        * rewrite Hev in Hw. discriminate Hw.
        * exact (Quiet j0 b ins _ y' ltac:(lia) Hw).
      + exists (Z.of_nat k), (who t2), (Some (around (firstn k h) t2)), cls. exact Hev.
    - left. pose proof (asked_here k t2 _ Hk) as Ak. cbn [asked_at] in Ak. apply andb_true_iff in Ak as [Ak _].
      apply andb_true_iff in Ak as [Ak _]. apply andb_true_iff in Ak as [_ Okk].
      pose proof (H_at k t2 _ Hk) as Hev. unfold event_at in Hev.
      destruct (object_named k t2 _ _ _ r Hk eq_refl (or_introl eq_refl)) as (Ec & Hck & _).
      pose proof (class_later k j r _ ltac:(lia) Hck) as Hcj. rewrite Hc in Hcj. injection Hcj as Ek.
      cbn in Hev. rewrite Ec, <- Ek in Hev. cbn in Okk. rewrite <- Ek, Hvar in Okk. cbn in Okk.
      apply String.eqb_eq in Okk. subst f2. pose proof (Hwrites _ _ _ _ _ Hev) as Ea. rewrite Ea in Hev.
      exists (Z.of_nat k), (Some (around (firstn k h) t2)). split; [lia | split; [exact Hev |]].
      intros k' b ins' y' L1 L2 Hw.
      destruct (write_at _ _ _ _ _ _ Hw) as (j' & _ & _ & _ & _ & _ & Ej & _). subst k'.
      exact (Quiet j' b ins' _ y' ltac:(lia) Hw).
  Qed.

End Follow.
