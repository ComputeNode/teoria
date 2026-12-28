(** No two threads of the machine are the same thread.

    Under the plain interpreter a thread is started once: `ThreadStart` starts a thread that was made and not
    started, and leaves it started. So in a run that has not gone wrong, from one thread that was started, no
    two of the machine's threads are the same thread (`plain_apart`), whichever calls are recorded. This is
    the premise of `Follows.calls_follow`; `plain_calls_follow` is that law of the plain interpreter.

    A state that has gone wrong may be any state, so nothing is said of a run after it has. *)

From Stdlib Require Import String List Lia PeanoNat.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws FrFlow.Jvm.Follows.
Import ListNotations.

#[local] Arguments thread_id {code obj} e.
#[local] Arguments pending {code obj A} p cs.
#[local] Arguments begun_as {code obj} I past c q.
#[local] Arguments steps {code obj} I traced _ _ _.
#[local] Arguments Runs {code obj} p.
#[local] Arguments own {code obj} c past.
#[local] Arguments part_at {code obj} c past j.
#[local] Arguments stacks {code obj} past.

Section Threads.

(** What is the program's: the closures it makes, and its data. *)
Variables code obj : Type.

(** The machine's states, programs, results and threads, over this code and data. *)
Let state := state code obj.
Let program := program code obj.
Let res := res code obj.
Let running := running code obj.

(** ** Threads that were started *)

(** The thread `u` was started: it runs, or it has ended. *)
Definition was_started (σ : state) (u : tid) : Prop :=
  exists c st i, s_th σ u = Some (Thread c st i) /\ st <> TNew.

(** `σ'` comes after `σ`: if `σ'` has not gone wrong, `σ` had not, and every thread started in `σ` is started
    in `σ'`. *)
Definition after (σ σ' : state) : Prop :=
  s_wrong σ' = None -> s_wrong σ = None /\ forall u, was_started σ u -> was_started σ' u.

Lemma after_same (σ : state) : after σ σ.
Proof. intros W. auto. Qed.

Lemma after_wrong (σ σ' : state) : went_wrong σ' -> after σ σ'.
Proof. intros H W. contradiction. Qed.

Lemma after_obj (σ : state) r o : after σ (set_obj σ r o).
Proof. intros W. auto. Qed.

Lemma after_ext (σ : state) r h : after σ (set_ext σ r h).
Proof. intros W. auto. Qed.

(** A thread set to one that is started, or set where no started thread was. *)
Lemma after_th (σ : state) (v : tid) (th : thread code) :
  (was_started σ v -> t_status th <> TNew) -> after σ (set_th σ v th).
Proof.
  intros H W. split; [exact W |]. intros u (c & st & i & E & N). unfold was_started. cbn. unfold upd.
  destruct (Nat.eq_dec u v) as [-> | Ne]; [| eauto 6].
  destruct th as [c' st' i']. exists c', st', i'. split; [reflexivity |]. apply H. exists c, st, i. auto.
Qed.

Lemma after_clear (σ : state) (t : tid) : after σ (clear_intr σ t).
Proof.
  unfold clear_intr. destruct (s_th σ t) as [[c st i] |] eqn:E; [| apply after_same].
  apply after_th. cbn. intros (c' & st' & i' & E' & N). congruence.
Qed.

Lemma after_terminate (σ : state) (t : tid) : after σ (terminate σ t).
Proof.
  unfold terminate. destruct (s_th σ t) as [[c st i] |] eqn:E; [| apply after_same].
  apply after_th. cbn. discriminate.
Qed.

(** Each operation leaves a state that comes after. *)
Lemma opstep_after (t : tid) (X : Type) (o : op code obj X) (σ : state) (x : X) (σ' : state) :
  opstep t o σ x σ' -> after σ σ'.
Proof.
  destruct o; cbn; intros H.
  all: repeat match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : exists _, _ |- _ => destruct H
       | H : _ \/ _ |- _ => destruct H
       | H : match ?e with _ => _ end |- _ => destruct e eqn:?
       end; subst.
  all: try (apply after_same || apply after_obj || apply after_ext || apply after_clear ||
            apply after_terminate || (apply after_wrong; assumption)).
  all: try (apply after_th; cbn; intros (? & ? & ? & ? & ?); congruence).
Qed.

(** A thread an operation starts was not started before it, and is after it. *)
Lemma opstep_starts (t : tid) (X : Type) (o : op code obj X) (σ : state) (x : X) (σ' : state) (th : running) :
  opstep t o σ x σ' -> In th (started o x) ->
  ~ was_started σ (thread_id th) /\ was_started σ' (thread_id th).
Proof.
  destruct o; cbn; try (intros _ []).
  intros H Hin. destruct (s_th σ u) as [[c st i] |] eqn:E; [destruct st |]; destruct H as [-> ->];
    cbn in Hin; try contradiction.
  destruct Hin as [<- | []]. cbn. split.
  - intros (c' & st' & i' & E' & N). rewrite E in E'. injection E' as _ <- _. apply N. reflexivity.
  - exists c, TStarted, i. cbn. unfold upd.
    destruct (Nat.eq_dec u u); [split; [reflexivity | discriminate] | contradiction].
Qed.

(** An operation starts one thread at most. *)
Lemma starts_one (X : Type) (o : op code obj X) (x : X) : length (started o x) <= 1.
Proof. destruct o; cbn; try lia. destruct x; cbn; lia. Qed.

(** ** Runs under the plain interpreter, traced *)

(** The program of each closure, and of each definition from outside that has one. *)
Variable program_of : code -> val code obj -> program res.
Variable library : string -> list (val code obj) -> option (program res).

(** The plain interpreter of them, and which calls are recorded. *)
Let I := plain program_of library.
Variable traced : code -> val code obj -> bool.

(** A step of a thread: the thread is the same thread, the state comes after, at most one thread is started,
    and a thread started was not started before and is after. *)
Lemma step_after (t : tid) (p : program res) (s s' : states (recording traced I)) (e' : running)
    (new : list running) :
  step (recording traced I) (Running t p) s e' s' new ->
  thread_id e' = t /\ after (fst s) (fst s') /\ length new <= 1 /\
  forall th, In th new -> ~ was_started (fst s) (thread_id th) /\ was_started (fst s') (thread_id th).
Proof.
  assert (forall σ : state, after σ σ /\ @length running [] <= 1 /\
            forall th : running, In th [] ->
              ~ was_started σ (thread_id th) /\ was_started σ (thread_id th)) as Quiet.
  { intros σ. split; [apply after_same | split; [cbn; lia | intros th []]]. }
  destruct p as [r | X o k | S B body s0 k | c arg k]; cbn.
  - intros (-> & -> & ->). split; [reflexivity | apply Quiet].
  - intros [(x & [Hop _] & -> & ->) | Hnamed].
    + split; [reflexivity |]. split; [exact (opstep_after t X o _ x _ Hop) |]. split; [apply starts_one |].
      intros th H. exact (opstep_starts t X o _ x _ th Hop H).
    + destruct o; cbn in Hnamed; try contradiction. destruct r as [| r]; [| contradiction].
      destruct Hnamed as (pT & Hp & -> & ->). cbn in Hp.
      destruct (library method args) as [q |]; [| discriminate]. injection Hp as _ <-.
      split; [reflexivity | apply Quiet].
  - intros (-> & -> & ->). split; [reflexivity | apply Quiet].
  - destruct (traced c arg); intros (-> & -> & ->); (split; [reflexivity | apply Quiet]).
Qed.

(** No two threads are the same thread, and each was started. *)
Definition distinct (c : config (recording traced I)) : Prop :=
  NoDup (map thread_id (fst c)) /\ forall th, In th (fst c) -> was_started (fst (snd c)) (thread_id th).

(** A list with no element two times, and one more that is not in it. *)
Lemma nodup_more (l new : list tid) :
  NoDup l -> length new <= 1 -> (forall u, In u new -> ~ In u l) -> NoDup (l ++ new).
Proof.
  intros N L H. destruct new as [| u [| v new]]; cbn in L; [rewrite app_nil_r; exact N | | lia].
  induction l as [| a l IH]; cbn; [constructor; [intros [] | constructor] |].
  inversion N as [| ? ? Na N']; subst. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin | [<- | []]]; [exact (Na Hin) |].
    apply (H u); left; reflexivity.
  - apply IH; [exact N' |]. intros w Hw Hin. apply (H w Hw). right. exact Hin.
Qed.

(** A move to a state that has not gone wrong: the state before had not, and the threads stay distinct. *)
Lemma move_distinct (c c' : config (recording traced I)) :
  moves (recording traced I) c c' -> s_wrong (fst (snd c')) = None ->
  s_wrong (fst (snd c)) = None /\ (distinct c -> distinct c').
Proof.
  intros M. destruct M as [before e rest s e' s' new Hstep]. cbn. intros W.
  destruct e as [t p | t r]; [| destruct Hstep].
  destruct (step_after t p s s' e' new Hstep) as (Id & Af & L & New).
  destruct (Af W) as [W0 Keeps]. split; [exact W0 |]. intros [N St]. cbn in N, St. split; cbn.
  - assert (map thread_id (before ++ e' :: rest ++ new)
            = map thread_id (before ++ Running t p :: rest) ++ map thread_id new) as ->.
    { rewrite !map_app. cbn. rewrite Id, map_app, <- app_assoc. reflexivity. }
    apply nodup_more; [exact N | rewrite length_map; exact L |].
    intros u Hu Hin. apply in_map_iff in Hu. destruct Hu as (th & <- & Hth).
    apply in_map_iff in Hin. destruct Hin as (old & Eo & Hold).
    destruct (New th Hth) as [Not _]. apply Not. rewrite <- Eo. apply St. exact Hold.
  - intros th Hin. apply in_app_or in Hin. destruct Hin as [Hin | [<- | Hin]].
    + apply Keeps. apply St. apply in_or_app. left. exact Hin.
    + rewrite Id. apply Keeps. apply (St (Running t p)). apply in_or_app. right. left. reflexivity.
    + apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [| exact (proj2 (New th Hin))].
      apply Keeps. apply St. apply in_or_app. right. right. exact Hin.
Qed.

(** A run to a state that has not gone wrong: no state it passed had, and the threads stay distinct. *)
Lemma run_distinct (c c' : config (recording traced I)) :
  reaches (recording traced I) c c' -> s_wrong (fst (snd c')) = None ->
  s_wrong (fst (snd c)) = None /\ (distinct c -> distinct c').
Proof.
  intros R. induction R as [c | c c1 c2 R IH M]; intros W; [auto |].
  destruct (move_distinct c1 c2 M W) as [W1 D]. destruct (IH W1) as [W0 D0]. auto.
Qed.

(** In a run that has not gone wrong, from threads no two of which are the same thread and each of which was
    started, no two threads are the same thread in any configuration the run passes. *)
Theorem plain_apart (l : list running) (σ : state) (c' : config (recording traced I)) :
  NoDup (map thread_id l) -> (forall th, In th l -> was_started σ (thread_id th)) ->
  s_wrong (fst (snd c')) = None ->
  forall c, reaches (recording traced I) (l, (σ, [])) c -> reaches (recording traced I) c c' ->
    NoDup (map thread_id (fst c)).
Proof.
  intros N St W c R R'. destruct (run_distinct c c' R' W) as [Wc _].
  destruct (run_distinct _ c R Wc) as [_ D]. apply D. split; assumption.
Qed.

(** ** What holds of every state and history *)

(** To show something of every state and history a run comes to without going wrong, it is enough to show it of
    the start, and to show each step keeps it: an operation performed, which leaves a state that has not gone
    wrong and adds what it is seen as; a call of a closure begun, one that is recorded, or of a definition from
    outside, which adds its beginning and leaves the state; any other step leaves both. *)
Lemma plain_run_ind (P : state -> history code obj -> Prop) (l : list running) (σ0 : state) :
  P σ0 [] ->
  (forall σ h t X (o : op code obj X) x σ',
     P σ h -> opstep t o σ x σ' -> s_wrong σ' = None -> P σ' (h ++ seen t o x)) ->
  (forall σ h t c f arg, traced f arg = true -> P σ h -> P σ (h ++ [(t, Began c f arg)])) ->
  (forall σ h t c label args, P σ h -> P σ (h ++ [(t, BeganLabelled c label args)])) ->
  forall c', reaches (recording traced I) (l, (σ0, [])) c' -> s_wrong (fst (snd c')) = None ->
    P (fst (snd c')) (snd (snd c')).
Proof.
  intros P0 Pop Pcall Plab c' R. remember (l, (σ0, [])) as start eqn:Es.
  induction R as [c | c c1 c2 R IH M]; intros W; [subst c; exact P0 |].
  destruct (move_distinct c1 c2 M W) as [W1 _]. specialize (IH Es W1).
  destruct M as [before e rest s e' s' new Hstep]. cbn in *.
  destruct e as [t p | t r]; [| destruct Hstep].
  destruct p as [r | X o k | S B body s0 k | f arg k]; cbn in Hstep.
  - destruct Hstep as (_ & -> & _). exact IH.
  - destruct Hstep as [(x & [Hop E] & _ & _) | Hnamed].
    + destruct s' as [σ' h']. cbn in *. subst h'. exact (Pop _ _ t X o x σ' IH Hop W).
    + destruct o; cbn in Hnamed; try contradiction. destruct r as [| r]; [| contradiction].
      destruct Hnamed as (pT & Hp & _ & _). cbn in Hp.
      destruct (library method args) as [q |]; [| discriminate]. injection Hp as _ <-. cbn. apply Plab. exact IH.
  - destruct Hstep as (_ & -> & _). exact IH.
  - destruct (traced f arg) eqn:Tr; destruct Hstep as (_ & -> & _); cbn; [apply Pcall; [exact Tr |] |]; exact IH.
Qed.

(** ** The law of every call, of the plain interpreter *)

(** In every run of the machine with the plain interpreter, traced, that has not gone wrong: from threads no
    two of which are the same thread, each started, whose programs have no mark, and an empty history, each
    call begun runs the program of the closure called or of the label, and what the call does itself, as the
    history has it, is that program's steps, one after another. The programs of the closures and of the labels
    have no mark. *)
Theorem plain_calls_follow (l : list running) (σ : state) (c' : config (recording traced I)) :
  (forall f arg, pending (program_of f arg) []) ->
  (forall label args p, library label args = Some p -> pending p []) ->
  (forall t p, In (Running t p) l -> pending p []) ->
  NoDup (map thread_id l) -> (forall th, In th l -> was_started σ (thread_id th)) ->
  reaches (recording traced I) (l, (σ, [])) c' -> s_wrong (fst (snd c')) = None ->
  forall c, c < length (begun (snd (snd c'))) ->
    exists q st, begun_as I (snd (snd c')) c q /\ steps I traced (Runs q) (own c (snd (snd c'))) st.
Proof.
  intros Pf Pl Start N St R W.
  apply (calls_follow code obj I (plain_clean_calls code obj program_of library Pf Pl) traced l σ c' Start R).
  exact (plain_apart l σ c' N St W).
Qed.

(** The same law, event by event (`Follows.calls_follow_at`), and what holds of the calls the threads are in
    (`Follows.stacks`). *)
Theorem plain_calls_follow_at (l : list running) (σ : state) (c' : config (recording traced I)) :
  (forall f arg, pending (program_of f arg) []) ->
  (forall label args p, library label args = Some p -> pending p []) ->
  (forall t p, In (Running t p) l -> pending p []) ->
  NoDup (map thread_id l) -> (forall th, In th l -> was_started σ (thread_id th)) ->
  reaches (recording traced I) (l, (σ, [])) c' -> s_wrong (fst (snd c')) = None ->
  (forall p more, snd (snd c') = p ++ more -> stacks p) /\
  forall c, c < length (begun (snd (snd c'))) ->
    exists q (at_ : nat -> stage code obj), begun_as I (snd (snd c')) c q /\ at_ 0 = Runs q /\
      forall j, j < length (snd (snd c')) ->
        steps I traced (at_ j) (part_at c (snd (snd c')) j) (at_ (S j)).
Proof.
  intros Pf Pl Start N St R W.
  pose proof (plain_clean_calls code obj program_of library Pf Pl) as Clean.
  pose proof (plain_apart l σ c' N St W) as Apart. split.
  - exact (calls_stacked code obj I Clean traced l σ c' Start R Apart).
  - exact (calls_follow_at code obj I Clean traced l σ c' Start R Apart).
Qed.

End Threads.
