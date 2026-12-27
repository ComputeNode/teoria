(** A law of every history: each call is begun once, and ends at most once, after it began.

    `calls_answered_once past` says of a history: no number is given to two calls, no call ends two times, and
    a call that ends was begun earlier, by the same thread. It holds of the history of every run of the
    machine with `recording traced I`, whichever calls are recorded, for any number of threads in any order,
    where what a call runs under `I` has no mark of its own (`clean_calls`, `traced_calls_answered_once`). When
    every thread has ended, every call begun has ended (`ended_calls_answered`).

    The proof keeps, for every thread, the marks its program still has to perform (`pending`). These are the
    calls the thread is in: no stack of calls is kept beside the program. *)

From Stdlib Require Import String List Lia Permutation PeanoNat.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing.
Import ListNotations.

Section Laws.

(** What is the program's: the closures it makes, and its data. *)
Variables code obj : Type.

(** The machine's programs, results, threads, interpreters, events and histories, over this code and data. *)
Let program := program code obj.
Let res := res code obj.
Let running := running code obj.
Let interpreter := interpreter code obj.
Let event := event code obj.
Let history := history code obj.

(** ** The law *)

(** The number of the call an event is the beginning of. *)
Definition begins (e : event) : option nat :=
  match e with Began c _ _ | BeganLabelled c _ _ => Some c | _ => None end.

(** The thread `t` began the call numbered `c` in the history. *)
Definition began_by (t : tid) (c : nat) (past : history) : Prop :=
  exists e, In (t, e) past /\ begins e = Some c.

(** No number is given to two calls; no call ends two times; a call that ends was begun earlier, by the same
    thread. *)
Definition calls_answered_once (past : history) : Prop :=
  NoDup (begun past) /\
  NoDup (answered past) /\
  forall before t c v after, past = before ++ (t, Returned c v) :: after -> began_by t c before.

(** ** The marks a program still has to perform *)

(** Whether an operation is the mark of a call's end. *)
Definition is_mark {X : Type} (o : op code obj X) : bool :=
  match o with CallEnded _ _ => true | _ => false end.

(** `pending p cs`: the marks the program `p` performs before it ends are those of the calls numbered `cs`,
    in that order, whatever its operations give. The bodies of its loops have none. *)
Inductive pending (A : Type) : program A -> list nat -> Prop :=
  | pending_done a : pending A (Done a) []
  | pending_perform X (o : op code obj X) k cs :
      is_mark o = false -> (forall x, pending A (k x) cs) -> pending A (Perform o k) cs
  | pending_mark c v k cs :
      pending A (k tt) cs -> pending A (Perform (CallEnded c v) k) (c :: cs)
  | pending_loop S B (body : S -> program (S + B)) s k cs :
      (forall s', pending (S + B) (body s') []) -> (forall b, pending A (k b) cs) ->
      pending A (Loop body s k) cs
  | pending_call f arg k cs :
      (forall v, pending A (k v) cs) -> pending A (Call f arg k) cs.

Arguments pending {A} p cs.
Arguments pending_done {A} a.
Arguments pending_perform {A X} o k cs.
Arguments pending_mark {A} c v k cs.
Arguments pending_loop {A S B} body s k cs.
Arguments pending_call {A} f arg k cs.

(** One program and then another has the marks of the first, then those of the second. *)
Lemma pending_and_then {A : Type} (p : program A) (cs : list nat) :
  pending p cs ->
  forall (B : Type) (f : A -> program B) (cs' : list nat),
    (forall a, pending (f a) cs') -> pending (and_then p f) (cs ++ cs').
Proof.
  intros P. induction P; intros C g cs' Hg; cbn.
  - apply Hg.
  - apply pending_perform; auto.
  - apply pending_mark. auto.
  - apply pending_loop; auto.
  - apply pending_call. auto.
Qed.

(** A program with no mark, and then another, has the marks of the other. *)
Lemma pending_after_clean {A B : Type} (p : program A) (f : A -> program B) (cs : list nat) :
  pending p [] -> (forall a, pending (f a) cs) -> pending (and_then p f) cs.
Proof. intros P Hf. exact (pending_and_then p [] P B f cs Hf). Qed.

(** A turn of a loop has the marks of what follows the loop. *)
Lemma pending_turn {A S B : Type} (body : S -> program (S + B)) (s : S) (k : B -> program A) (cs : list nat) :
  (forall s', pending (body s') []) -> (forall b, pending (k b) cs) -> pending (unfold_loop body s k) cs.
Proof.
  intros Hbody Hk. apply pending_after_clean; [apply Hbody |].
  intros [s' | b]; cbn; [apply pending_loop; assumption | apply Hk].
Qed.

(** What a call runs, and then its mark and what follows it, has the call's mark, then those of what
    follows. *)
Lemma pending_called (c : nat) (p : program res) (k : res -> program res) (cs : list nat) :
  pending p [] -> (forall r, pending (k r) cs) -> pending (and_then (and_then p (ended c)) k) (c :: cs).
Proof.
  intros Hp Hk. change (c :: cs) with (([] ++ [c]) ++ cs).
  apply pending_and_then; [| exact Hk]. apply pending_and_then; [exact Hp |].
  intros v. apply pending_mark. apply pending_done.
Qed.

(** An interpreter under which what a call runs has no mark: of a closure, and of a definition from outside
    named by its label. *)
Definition clean_calls (I : interpreter) : Prop :=
  (forall t f arg σ, pending (fst (call I t f arg σ)) []) /\
  (forall t label args σ p σ', labelled I t label args σ = Some (p, σ') -> pending p []).

(** What a call runs under the plain interpreter has no mark, where the program of no closure and of no
    definition from outside has one. *)
Lemma plain_clean_calls (program_of : code -> val code obj -> program res)
    (library : string -> list (val code obj) -> option (program res)) :
  (forall c arg, pending (program_of c arg) []) ->
  (forall label args p, library label args = Some p -> pending p []) ->
  clean_calls (plain program_of library).
Proof.
  intros H L. split; [intros t f arg σ; apply H |].
  intros t label args σ p σ'. cbn. destruct (library label args) as [q |] eqn:E; [| discriminate].
  intros Hq. injection Hq as <- _. exact (L _ _ _ E).
Qed.

(** ** Histories *)

Lemma begun_app (l l' : history) : begun (l ++ l') = begun l ++ begun l'.
Proof. apply flat_map_app. Qed.

Lemma answered_app (l l' : history) : answered (l ++ l') = answered l ++ answered l'.
Proof. apply flat_map_app. Qed.

(** The beginning of a call is the one call begun, and no call ended. *)
Lemma begins_one (t : tid) (e : event) (c : nat) :
  begins e = Some c -> begun [(t, e)] = [c] /\ answered [(t, e)] = [].
Proof. destruct e; cbn; intros H; try discriminate; injection H as <-; auto. Qed.

(** A call a thread began is among the calls the history has begun. *)
Lemma in_begun (past : history) t c : began_by t c past -> In c (begun past).
Proof.
  intros (e & H & B). apply in_flat_map. exists (t, e). split; [exact H |].
  destruct e; cbn in *; try discriminate; injection B as <-; left; reflexivity.
Qed.

(** A call begun in a history is begun in a longer one. *)
Lemma began_longer (past more : history) t c : began_by t c past -> began_by t c (past ++ more).
Proof. intros (e & H & B). exists e. split; [apply in_or_app; auto | exact B]. Qed.

(** A call a history has the end of, has its end somewhere in it. *)
Lemma answered_at (past : history) (c : nat) :
  In c (answered past) -> exists t v before after, past = before ++ (t, Returned c v) :: after.
Proof.
  intros H. apply in_flat_map in H. destruct H as ([t e] & Hin & Hc).
  destruct e; cbn in Hc; try contradiction. destruct Hc as [<- | []].
  apply in_split in Hin. destruct Hin as (before & after & ->). eauto 6.
Qed.

(** Where an event lies in a history with one more event: it is the last, or it lies in the history. *)
Lemma last_or_before {A : Type} (past before after : list A) (x y : A) :
  past ++ [y] = before ++ x :: after ->
  (before = past /\ x = y /\ after = []) \/ exists after', after = after' ++ [y] /\ past = before ++ x :: after'.
Proof.
  intros H. induction after as [| a after _] using rev_ind.
  - apply app_inj_tail in H. destruct H as [-> ->]. left. auto.
  - rewrite app_comm_cons, app_assoc in H. apply app_inj_tail in H. destruct H as [-> ->].
    right. exists after. auto.
Qed.

(** An event that is neither the beginning nor the end of a call. *)
Definition quiet (e : event) : Prop := match e with Performed _ _ => True | _ => False end.

(** What an operation that is no mark adds to a history: one quiet event. *)
Lemma seen_quiet (t : tid) {X : Type} (o : op code obj X) (x : X) :
  is_mark o = false -> exists e, seen t o x = [(t, e)] /\ quiet e.
Proof. destruct o; cbn; intros H; try discriminate; (eexists; split; [reflexivity | exact I]). Qed.

(** ** What holds of a history and the marks still to perform *)

(** A mark still to perform: the thread, and the call's number. *)
Definition debt : Type := (tid * nat)%type.

(** The marks the thread `t` still has to perform, for the calls `cs`. *)
Definition owed (t : tid) (cs : list nat) : list debt := map (pair t) cs.

(** `good past D`: what holds of a history `past` and the marks `D` its threads still have to perform.
    The calls begun are numbered 0, 1, 2, and on. The calls ended and the calls of the marks are all different.
    A mark is of a call its thread began. A call that ended was begun earlier. A call begun has ended, or its
    thread has its mark still to perform. *)
Record good (past : history) (D : list debt) : Prop := {
  numbered : begun past = seq 0 (length (begun past));
  distinct : NoDup (answered past ++ map snd D);
  owed_begun : forall t c, In (t, c) D -> began_by t c past;
  ended_begun : forall before t c v after, past = before ++ (t, Returned c v) :: after -> began_by t c before;
  begun_covered : forall t c, began_by t c past -> In c (answered past) \/ In (t, c) D }.

(** It holds of the empty history, with no mark to perform. *)
Lemma good_start : good [] [].
Proof.
  split; cbn; try (intros; contradiction); [reflexivity | constructor | |].
  - intros before t c v after H. destruct before; discriminate.
  - intros t c (e & [] & _).
Qed.

(** It does not depend on the order the marks are listed in. *)
Lemma good_perm (past : history) (D D' : list debt) : Permutation D D' -> good past D -> good past D'.
Proof.
  intros P [N Dis Owed Earlier Covered]. split; try assumption.
  - eapply Permutation_NoDup; [| exact Dis]. apply Permutation_app_head, Permutation_map, P.
  - intros t c H. apply Owed. eapply Permutation_in; [symmetry; exact P | exact H].
  - intros t c H. destruct (Covered t c H) as [? | H']; [left; assumption | right].
    eapply Permutation_in; eassumption.
Qed.

(** It is kept by a quiet event. *)
Lemma good_other (past : history) (D : list debt) (t : tid) (e : event) :
  quiet e -> good past D -> good (past ++ [(t, e)]) D.
Proof.
  intros Q [N Dis Owed Earlier Covered].
  assert (Hb : begun [(t, e)] = []) by (destruct e; cbn in *; try contradiction; reflexivity).
  assert (Ha : answered [(t, e)] = []) by (destruct e; cbn in *; try contradiction; reflexivity).
  split.
  - rewrite begun_app, Hb, app_nil_r. exact N.
  - rewrite answered_app, Ha, app_nil_r. exact Dis.
  - intros t' c H. apply began_longer. apply Owed. exact H.
  - intros before t' c v after H. apply last_or_before in H.
    destruct H as [(_ & E & _) | (after' & _ & ->)]; [| eapply Earlier; reflexivity].
    injection E as _ E. subst e. destruct Q.
  - intros t' c (e0 & H & B). rewrite answered_app, Ha, app_nil_r. apply in_app_or in H.
    destruct H as [H | [E | []]]; [apply Covered; exists e0; auto |].
    injection E as _ E. subst e0. destruct e; cbn in *; try contradiction; discriminate.
Qed.

(** It is kept by the beginning of a call, whose number is how many calls were begun, with one more mark. *)
Lemma good_began (past : history) (D : list debt) (t : tid) (e : event) :
  begins e = Some (length (begun past)) -> good past D ->
  good (past ++ [(t, e)]) ((t, length (begun past)) :: D).
Proof.
  intros B [N Dis Owed Earlier Covered]. set (n := length (begun past)) in *.
  destruct (begins_one t e n B) as [Hb Ha].
  assert (Below : forall c, In c (answered past ++ map snd D) -> c < n).
  { intros c H. assert (In c (begun past)) as Hin; [| rewrite N in Hin; apply in_seq in Hin; lia].
    apply in_app_or in H. destruct H as [H | H].
    - apply answered_at in H. destruct H as (t' & v & before & after & E).
      pose proof (Earlier _ _ _ _ _ E) as Hin. rewrite E. rewrite begun_app.
      apply in_or_app. left. eapply in_begun. exact Hin.
    - apply in_map_iff in H. destruct H as ([t' c'] & <- & H). cbn.
      eapply in_begun. apply Owed. exact H. }
  split.
  - rewrite begun_app, Hb. rewrite length_app. cbn. fold n. rewrite Nat.add_1_r, seq_S, <- N. reflexivity.
  - rewrite answered_app, Ha, app_nil_r.
    eapply Permutation_NoDup; [apply Permutation_middle |]. constructor; [| exact Dis].
    intros H. apply Below in H. cbn in H. lia.
  - intros t' c [E | H].
    + injection E as <- <-. exists e. split; [apply in_or_app; right; left; reflexivity | exact B].
    + apply began_longer. apply Owed. exact H.
  - intros before t' c v after H. apply last_or_before in H.
    destruct H as [(_ & E & _) | (after' & _ & ->)]; [| eapply Earlier; reflexivity].
    injection E as _ E. subst e. discriminate B.
  - intros t' c (e0 & H & B0). rewrite answered_app, Ha, app_nil_r. apply in_app_or in H.
    destruct H as [H | [E | []]].
    + destruct (Covered t' c) as [? | ?]; [exists e0; auto | left | right; right]; assumption.
    + injection E as <- <-. rewrite B in B0. injection B0 as <-. right. left. reflexivity.
Qed.

(** It is kept by the end of a call whose mark was to perform: the mark is performed. *)
Lemma good_ended (past : history) (D : list debt) (t : tid) (c : nat) (v : res) :
  good past ((t, c) :: D) -> good (past ++ [(t, Returned c v)]) D.
Proof.
  intros [N Dis Owed Earlier Covered]. split.
  - rewrite begun_app. cbn. rewrite app_nil_r. exact N.
  - rewrite answered_app. cbn. rewrite <- app_assoc. exact Dis.
  - intros t' c' H. apply began_longer. apply Owed. right. exact H.
  - intros before t' c' v' after H. apply last_or_before in H.
    destruct H as [(-> & E & _) | (after' & _ & ->)]; [| eapply Earlier; reflexivity].
    injection E as -> -> ->. apply Owed. left. reflexivity.
  - intros t' c' (e0 & H & B0). rewrite answered_app. cbn. apply in_app_or in H.
    destruct H as [H | [E | []]]; [| injection E as _ E; subst e0; discriminate B0].
    destruct (Covered t' c') as [Hin | [E | Hin]]; [exists e0; auto | | |].
    + left. apply in_or_app. auto.
    + injection E as <- <-. left. apply in_or_app. right. left. reflexivity.
    + right. exact Hin.
Qed.

(** ** A step keeps it *)

(** The marks a thread still has to perform: those of its program; none when it has ended. *)
Inductive owes : running -> list debt -> Prop :=
  | owes_running t p cs : pending p cs -> owes (Running t p) (owed t cs)
  | owes_ended t v : owes (Ended t v) [].

(** A thread that is to call a closure has no mark to perform. *)
Lemma call_owes_nothing (t : tid) (f : code) (arg : val code obj) : owes (Running t (Call f arg Done)) [].
Proof. apply (owes_running t _ []). apply pending_call. intros v. apply pending_done. Qed.

(** What a started thread runs has no mark. *)
Lemma main_clean : pending (@thread_main code obj) [].
Proof.
  apply pending_perform; [reflexivity |]. intros c. apply pending_call. intros r.
  apply pending_perform; [reflexivity |]. intros _. apply pending_done.
Qed.

(** The threads an operation starts have no mark to perform. *)
Lemma started_owe_nothing {X : Type} (o : op code obj X) (x : X) : Forall (fun e => owes e []) (started o x).
Proof.
  destruct o; cbn; try constructor. destruct x; constructor; [| constructor].
  apply (owes_running u _ []). apply main_clean.
Qed.

(** A call named by its label alone, begun with a history: the thread goes on with what the call runs, its
    mark and then what followed, and the history has the call's beginning more. No thread is started. *)
Lemma named_keeps (I : interpreter) (Clean : clean_calls I) (traced : code -> val code obj -> bool) (t : tid)
    (X : Type) (o : op code obj X) (k : X -> program res) (cs : list nat) (e' : running)
    (s s' : states (recording traced I)) (new : list running) :
  (forall x, pending (k x) cs) -> runs_named (recording traced I) t o k e' s s' new ->
  exists e, begins e = Some (length (begun (snd s))) /\ snd s' = snd s ++ [(t, e)] /\
    owes e' (owed t (length (begun (snd s)) :: cs)) /\ new = [].
Proof.
  intros Hk. destruct o; cbn; try contradiction. destruct r as [| r]; [| contradiction].
  intros (pT & Hp & -> & ->). destruct (labelled I t method args (fst s)) as [[p σ] |] eqn:E; [| discriminate].
  injection Hp as <- <-. eexists. split; [| split; [reflexivity | split; [| reflexivity]]]; [reflexivity |].
  apply (owes_running t _ (length (begun (snd s)) :: cs)).
  apply pending_called; [exact (proj2 Clean _ _ _ _ _ _ E) | exact Hk].
Qed.

(** A step of a traced thread keeps what holds of the history and the marks, with the marks the thread has
    after the step. The threads it starts have none. *)
Lemma step_keeps (I : interpreter) (Clean : clean_calls I) (traced : code -> val code obj -> bool) (t : tid)
    (p : program res)
    (cs : list nat) (s s' : states (recording traced I)) (e' : running) (new : list running) (D : list debt) :
  pending p cs -> step (recording traced I) (Running t p) s e' s' new -> good (snd s) (owed t cs ++ D) ->
  exists ds', owes e' ds' /\ good (snd s') (ds' ++ D) /\ Forall (fun e => owes e []) new.
Proof.
  intros P. destruct P as [a | X o k cs Hm Hk | c v k cs Hk | S B body s0 k cs Hbody Hk | f arg k cs Hk];
    intros Hstep G; cbn in Hstep.
  - destruct Hstep as (-> & -> & ->). exists []. split; [constructor | split; [exact G | constructor]].
  - destruct Hstep as [(x & [_ E] & -> & ->) | Hnamed].
    + exists (owed t cs). split; [constructor; apply Hk |]. split; [| apply started_owe_nothing].
      rewrite E. destruct (seen_quiet t o x Hm) as (e & -> & Q). apply good_other; assumption.
    + destruct (named_keeps I Clean traced t X o k cs e' s s' new Hk Hnamed) as (e & B & E & O & ->).
      eexists. split; [exact O | split; [| constructor]]. rewrite E. cbn. apply good_began; assumption.
  - destruct Hstep as [([] & [_ E] & -> & ->) | []]. exists (owed t cs).
    split; [constructor; exact Hk |]. split; [| constructor].
    rewrite E. cbn. apply good_ended. exact G.
  - destruct Hstep as (-> & -> & ->). exists (owed t cs).
    split; [constructor; apply pending_turn; assumption |]. split; [exact G | constructor].
  - pose proof (proj1 Clean t f arg (fst s)) as Hq. destruct (traced f arg).
    + destruct Hstep as (-> & -> & ->).
      exists (owed t (length (begun (snd s)) :: cs)). split; [| split; [| constructor]].
      * constructor. apply pending_called; assumption.
      * cbn. apply good_began; [reflexivity | exact G].
    + destruct Hstep as (-> & -> & ->). exists (owed t cs). split; [| split; [exact G | constructor]].
      constructor. apply pending_after_clean; assumption.
Qed.

(** ** Every run keeps it *)

(** Threads with no mark to perform, have none, each. *)
Lemma nothing_owed (l : list running) :
  Forall (fun e => owes e []) l -> Forall2 owes l (map (fun _ => []) l).
Proof. induction 1; cbn; constructor; assumption. Qed.

Lemma concat_nothing (l : list running) : concat (map (fun _ => @nil debt) l) = [].
Proof. induction l; cbn; assumption || reflexivity. Qed.

(** What holds of a traced machine: of its history, and the marks its threads still have to perform. *)
Definition kept {I : interpreter} {traced : code -> val code obj -> bool} (c : config (recording traced I))
    : Prop :=
  exists dss, Forall2 owes (fst c) dss /\ good (snd (snd c)) (concat dss).

(** A move of the traced machine keeps it. *)
Lemma move_keeps (I : interpreter) (Clean : clean_calls I) (traced : code -> val code obj -> bool)
    (c c' : config (recording traced I)) :
  moves (recording traced I) c c' -> kept c -> kept c'.
Proof.
  intros M. destruct M as [before e after s e' s' new Hstep]. intros (dss & F & G). cbn in F, G.
  apply Forall2_app_inv_l in F. destruct F as (dsb & rest & Fb & Fr & ->).
  inversion Fr as [| ? ds ? dsa He Fa]; subst.
  destruct He as [t p cs P | t v]; [| destruct Hstep].
  rewrite concat_app in G. cbn in G.
  apply (good_perm _ _ (owed t cs ++ concat dsb ++ concat dsa)) in G; [| apply Permutation_app_swap_app].
  destruct (step_keeps I Clean traced t p cs s s' e' new _ P Hstep G) as (ds' & O' & G' & N).
  exists (dsb ++ ds' :: dsa ++ map (fun _ => []) new). split; cbn.
  - apply Forall2_app; [assumption |]. constructor; [assumption |].
    apply Forall2_app; [assumption | apply nothing_owed; assumption].
  - rewrite concat_app. cbn. rewrite concat_app, concat_nothing, app_nil_r.
    eapply good_perm; [| exact G']. apply Permutation_app_swap_app.
Qed.

(** Every run of the traced machine keeps it. *)
Lemma run_keeps (I : interpreter) (Clean : clean_calls I) (traced : code -> val code obj -> bool)
    (c c' : config (recording traced I)) :
  reaches (recording traced I) c c' -> kept c -> kept c'.
Proof. intros R K. induction R; [assumption |]. eapply move_keeps; eauto. Qed.

(** It holds where the machine starts: threads with no mark to perform, and an empty history. *)
Lemma kept_start (I : interpreter) (traced : code -> val code obj -> bool) (l : list running) (σ : states I) :
  Forall (fun e => owes e []) l -> @kept I traced (l, (σ, [])).
Proof.
  intros H. exists (map (fun _ => []) l). split; [apply nothing_owed; assumption |].
  cbn. rewrite concat_nothing. apply good_start.
Qed.

(** ** The law, of every run *)

(** In every run under a tracing interpreter, from threads with no mark to perform and an empty history,
    whatever the threads and the order of their steps: no number is given to two calls, no call ends two
    times, and a call that ends was begun earlier, by the same thread. *)
Theorem traced_calls_answered_once (I : interpreter) (Clean : clean_calls I)
    (traced : code -> val code obj -> bool) (l : list running) (σ : states I)
    (c' : config (recording traced I)) :
  Forall (fun e => owes e []) l ->
  reaches (recording traced I) (l, (σ, [])) c' -> calls_answered_once (snd (snd c')).
Proof.
  intros Start R. destruct (run_keeps I Clean traced _ _ R (kept_start I traced l σ Start)) as (dss & _ & G).
  destruct G as [N Dis _ Earlier _]. split; [| split].
  - rewrite N. apply seq_NoDup.
  - eapply NoDup_app_remove_r. exact Dis.
  - exact Earlier.
Qed.

(** Ended threads have no mark to perform. *)
Lemma ended_owe_nothing (l : list running) (dss : list (list debt)) :
  Forall2 owes l dss -> (forall e, In e l -> exists t r, e = Ended t r) -> concat dss = [].
Proof.
  induction 1 as [| e ds l dss He _ IH]; intros Fin; [reflexivity |]. cbn.
  rewrite IH by (intros e0 H0; apply Fin; right; exact H0).
  destruct He as [t p cs _ | t v]; [| reflexivity].
  destruct (Fin (Running t p) (or_introl eq_refl)) as (t' & v & E). discriminate.
Qed.

(** When every thread has ended, every call begun has ended. *)
Theorem ended_calls_answered (I : interpreter) (Clean : clean_calls I)
    (traced : code -> val code obj -> bool) (l : list running) (σ : states I)
    (c' : config (recording traced I)) :
  Forall (fun e => owes e []) l ->
  reaches (recording traced I) (l, (σ, [])) c' ->
  (forall e, In e (fst c') -> exists t r, e = Ended t r) ->
  forall t c, began_by t c (snd (snd c')) -> In c (answered (snd (snd c'))).
Proof.
  intros Start R Fin t c H.
  destruct (run_keeps I Clean traced _ _ R (kept_start I traced l σ Start)) as (dss & F & G).
  rewrite (ended_owe_nothing _ _ F Fin) in G.
  destruct (begun_covered _ _ G t c H) as [Hin | []]. exact Hin.
Qed.

End Laws.
