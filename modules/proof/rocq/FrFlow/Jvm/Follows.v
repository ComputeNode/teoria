(** A law of every history: each call does what its program says.

    A call recorded in a run of the machine with `recording traced I` runs a program: the one `I` has for the
    closure called, or for the definition from outside named by its label. A call that is not recorded is part
    of the call that makes it (`settles`). `calls_follow` says that what the call does
    itself, as the history has it, is that program's steps, in order: each operation the call performs, each
    call it makes and the answer it gets, and its own end (`did`, `own`, `takes`, `steps`). What is done inside
    a call it makes is not its own.

    It holds of every run, for any interpreter under which what a call runs has no mark of its own
    (`Laws.clean_calls`) and whichever calls are recorded (`Tracing.recording`), for any number of threads in
    any order, where no two threads are the same thread in
    any configuration the run passes (`Jvm/Threads.v` proves this of the plain interpreter, of a run that has
    not gone wrong). Nothing here knows Scala.

    The proof keeps, for every thread, its program as the calls it is in (`nest`): what is left of the innermost
    call's program, then that call's mark and what its caller does next, and so on outwards. No stack of calls
    is kept beside the program: the calls a thread is in are read off the history (`inside`). *)

From Stdlib Require Import String List Lia PeanoNat FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Import ListNotations.

#[local] Arguments begins {code obj} e.
#[local] Arguments begins_one {code obj} t e c _.
#[local] Arguments begun_app {code obj} l l'.
#[local] Arguments pending {code obj A} p cs.
#[local] Arguments is_mark {code obj X} o.
#[local] Arguments clean_calls {code obj} I.

Section Follows.

(** What is the program's: the closures it makes, and its data. *)
Variables code obj : Type.

(** The machine's programs, results, threads, interpreters, events and histories, over this code and data. *)
Let program := program code obj.
Let res := res code obj.
Let running := running code obj.
Let interpreter := interpreter code obj.
Let event := event code obj.
Let history := history code obj.

(** ** What a call does itself *)

(** One thing a call does itself: an operation, with what it gave; a call it makes, of a closure or of a
    definition from outside, with the number the call is given; the answer of a call it made; its own end. *)
Inductive did :=
  | Did (X : Type) (o : op code obj X) (x : X)
  | Called (c : nat) (f : code) (arg : val code obj)
  | CalledLabelled (c : nat) (label : string) (args : list (val code obj))
  | Got (c : nat) (r : res)
  | Gave (r : res).
Arguments Did {X} o x.

(** The calls a thread is in, innermost first, after one more event: a call it begins is the innermost; a call
    of its own that ends is left. An event of another thread changes nothing. *)
Definition enters (t : tid) (calls : list nat) (e : tid * event) : list nat :=
  if Nat.eqb (fst e) t then
    match snd e with
    | Began c _ _ | BeganLabelled c _ _ => c :: calls
    | Returned _ _ => tl calls
    | Performed _ _ => calls
    end
  else calls.

(** The calls the thread `t` is in after a history, innermost first. *)
Definition inside (t : tid) (past : history) : list nat := fold_left (enters t) past [].

(** Whether `c` is the innermost of the calls, and whether it is the one that made the innermost. *)
Definition innermost (c : nat) (calls : list nat) : bool :=
  match calls with c' :: _ => Nat.eqb c' c | [] => false end.
Definition caller (c : nat) (calls : list nat) : bool :=
  match calls with _ :: c' :: _ => Nat.eqb c' c | _ => false end.

(** What an event of a thread that is in `calls` is to the call numbered `c`: an operation, or a call made, is
    the innermost call's own; the end of a call is that call's own end, and the answer its caller gets. *)
Definition part (c : nat) (calls : list nat) (e : event) : list did :=
  match e with
  | Performed o x => if innermost c calls then [Did o x] else []
  | Began c' f arg => if innermost c calls then [Called c' f arg] else []
  | BeganLabelled c' label args => if innermost c calls then [CalledLabelled c' label args] else []
  | Returned c' r =>
      (if Nat.eqb c' c then [Gave r] else []) ++ (if caller c calls then [Got c' r] else [])
  end.

(** What the call numbered `c` does itself in a history given latest event first. *)
Fixpoint own_back (c : nat) (latest_first : history) : list did :=
  match latest_first with
  | [] => []
  | (t, e) :: older => own_back c older ++ part c (inside t (rev older)) e
  end.

(** What the call numbered `c` does itself in a history, in order. *)
Definition own (c : nat) (past : history) : list did := own_back c (rev past).

(** With one more event: what the call did, then what the event is to it. *)
Lemma own_more (c : nat) (past : history) (t : tid) (e : event) :
  own c (past ++ [(t, e)]) = own c past ++ part c (inside t past) e.
Proof. unfold own. rewrite rev_unit. cbn. rewrite rev_involutive. reflexivity. Qed.

(** With one more event: the calls the thread was in, and the event. *)
Lemma inside_more (t : tid) (past : history) (x : tid * event) :
  inside t (past ++ [x]) = enters t (inside t past) x.
Proof. unfold inside. rewrite fold_left_app. reflexivity. Qed.

(** ** Where a call is *)

(** The interpreter the machine runs with, under which what a call runs has no mark; and which calls of
    closures are recorded (`Tracing.recording`). *)
Variable I : interpreter.
Hypothesis Clean : clean_calls I.
Variable traced : code -> val code obj -> bool.

(** A call that is not recorded runs `q`: what `I` has for the closure called, in some state. *)
Definition inlined (f : code) (arg : val code obj) (q : program res) : Prop :=
  traced f arg = false /\ exists t σ, q = fst (call I t f arg σ).

(** Where a call is: running what is left of its program; waiting for the answer of the call numbered `c`,
    with what it does once answered; or over. *)
Inductive stage :=
  | Runs (p : program res)
  | Waits (c : nat) (k : res -> program res)
  | Over.

(** A program past the turns of its loops and the calls it makes that are not recorded: these are steps with
    no event, and what such a call runs is part of the program. *)
Inductive settles : program res -> program res -> Prop :=
  | settled p : settles p p
  | settles_turn (S B : Type) (body : S -> program (S + B)) s k p :
      settles (unfold_loop body s k) p -> settles (Loop body s k) p
  | settles_inline f arg k q p :
      inlined f arg q -> settles (and_then q k) p -> settles (Call f arg k) p.

(** A program settled at a loop is settled at the loop's next turn. *)
Lemma settles_next (p : program res) (S B : Type) (body : S -> program (S + B)) s k :
  settles p (Loop body s k) -> settles p (unfold_loop body s k).
Proof.
  intros H. remember (Loop body s k) as q eqn:E.
  induction H as [p | S' B' body' s' k' p H IH | f arg k0 q0 p Hq H IH].
  - subst p. apply settles_turn. apply settled.
  - apply settles_turn. apply IH. exact E.
  - eapply settles_inline; [exact Hq | apply IH; exact E].
Qed.

(** A program settled at a call that is not recorded is settled at what the call runs, then what follows. *)
Lemma settles_inlined (p : program res) f arg k q :
  settles p (Call f arg k) -> inlined f arg q -> settles p (and_then q k).
Proof.
  intros H In. remember (Call f arg k) as c eqn:E.
  induction H as [p | S' B' body' s' k' p H IH | f0 arg0 k0 q0 p Hq H IH].
  - subst p. eapply settles_inline; [exact In | apply settled].
  - apply settles_turn. apply IH. exact E.
  - eapply settles_inline; [exact Hq | apply IH; exact E].
Qed.

(** One thing the call does takes it from a stage to the next: an operation is the one its program performs
    next; a call made is the one its program makes next, and the call waits; the answer is that of the call it
    waits for, and it goes on with what it does once answered; its end is its program's result. *)
Inductive takes : stage -> did -> stage -> Prop :=
  | takes_did p X (o : op code obj X) k x : settles p (Perform o k) -> takes (Runs p) (Did o x) (Runs (k x))
  | takes_called p f arg k c : settles p (Call f arg k) -> takes (Runs p) (Called c f arg) (Waits c k)
  | takes_called_labelled p label args k c :
      settles p (Perform (ExtCall 0 label args) k) -> takes (Runs p) (CalledLabelled c label args) (Waits c k)
  | takes_got c k r : takes (Waits c k) (Got c r) (Runs (k r))
  | takes_gave p r : settles p (Done r) -> takes (Runs p) (Gave r) Over.

(** What the call does, one thing after another, takes it from a stage to a later one. *)
Inductive steps : stage -> list did -> stage -> Prop :=
  | steps_none st : steps st [] st
  | steps_first st d st' ds st'' : takes st d st' -> steps st' ds st'' -> steps st (d :: ds) st''.

(** One more thing done, after the others. *)
Lemma steps_more (st : stage) (ds : list did) (st' : stage) (d : did) (st'' : stage) :
  steps st ds st' -> takes st' d st'' -> steps st (ds ++ [d]) st''.
Proof.
  intros H T. induction H as [st | st d0 st1 ds st2 T0 H IH]; cbn.
  - eapply steps_first; [exact T | apply steps_none].
  - eapply steps_first; [exact T0 | apply IH; exact T].
Qed.

(** ** A thread's program, as the calls it is in *)

(** A call a thread is in: its number, and what its caller does once it is answered. *)
Definition frame : Type := (nat * (res -> program res))%type.

(** The program of a thread that is in the calls `under`, innermost first, where `top` is what is left of the
    innermost call's program: `top`, then that call's mark and what its caller does next, and so on outwards.
    This is the program the tracing interpreter leaves (`Tracing.tracing`). *)
Fixpoint nest (top : program res) (under : list frame) : program res :=
  match under with
  | [] => top
  | (c, k) :: under' => nest (and_then (and_then top (ended c)) k) under'
  end.

(** One program and then another, in the calls: the first, then the other in the calls. *)
Lemma nest_then (A : Type) (p : program A) (f : A -> program res) (under : list frame) :
  nest (and_then p f) under = and_then p (fun a => nest (f a) under).
Proof.
  revert f. induction under as [| [c k] under IH]; intros f; cbn; [reflexivity |].
  rewrite (and_then_assoc p f (ended c)), (and_then_assoc p (fun a => and_then (f a) (ended c)) k).
  exact (IH (fun a => and_then (and_then (f a) (ended c)) k)).
Qed.

(** An operation in the calls is performed first. *)
Lemma nest_perform (X : Type) (o : op code obj X) (k : X -> program res) (under : list frame) :
  nest (Perform o k) under = Perform o (fun x => nest (k x) under).
Proof. exact (nest_then _ (Perform o Done) k under). Qed.

(** A loop in the calls is the loop, with what follows it in the calls. *)
Lemma nest_loop (S B : Type) (body : S -> program (S + B)) (s : S) (k : B -> program res) (under : list frame) :
  nest (Loop body s k) under = Loop body s (fun b => nest (k b) under).
Proof. exact (nest_then _ (Loop body s Done) k under). Qed.

(** A call in the calls is made first. *)
Lemma nest_call (f : code) (arg : val code obj) (k : res -> program res) (under : list frame) :
  nest (Call f arg k) under = Call f arg (fun r => nest (k r) under).
Proof. exact (nest_then _ (Call f arg Done) k under). Qed.

(** A result in a call is followed by the call's mark, then by what the caller does next, in the other calls. *)
Lemma nest_done (r : res) (c : nat) (k : res -> program res) (under : list frame) :
  nest (Done r) ((c, k) :: under) = Perform (CallEnded c r) (fun _ => nest (k r) under).
Proof. cbn. exact (nest_perform _ (CallEnded c r) (fun _ => k r) under). Qed.

(** A turn of a loop in the calls is the turn of the loop there. *)
Lemma nest_turn (S B : Type) (body : S -> program (S + B)) (s : S) (k : B -> program res) (under : list frame) :
  nest (unfold_loop body s k) under = unfold_loop body s (fun b => nest (k b) under).
Proof.
  unfold unfold_loop. rewrite nest_then. f_equal. apply functional_extensionality.
  intros [s' | b]; [apply nest_loop | reflexivity].
Qed.

(** What a call runs, with its mark, and then what follows: the call is the innermost, over the others. *)
Lemma nest_called (q : program res) (c : nat) (k : res -> program res) (under : list frame) :
  and_then (and_then q (ended c)) (fun r => nest (k r) under) = nest q ((c, k) :: under).
Proof. cbn. symmetry. apply nest_then. Qed.

(** ** The calls of the threads, in a history *)

(** An event of another thread leaves the calls a thread is in. *)
Lemma inside_other (t u : tid) (past : history) (e : event) :
  t <> u -> inside u (past ++ [(t, e)]) = inside u past.
Proof.
  intros H. rewrite inside_more. unfold enters. cbn.
  destruct (Nat.eqb t u) eqn:E; [apply Nat.eqb_eq in E; contradiction | reflexivity].
Qed.

(** An operation leaves the calls its thread is in. *)
Lemma inside_performed (t : tid) (past : history) (X : Type) (o : op code obj X) (x : X) :
  inside t (past ++ [(t, Performed o x)]) = inside t past.
Proof. rewrite inside_more. unfold enters. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

(** A call begun is the innermost its thread is in. *)
Lemma inside_began (t : tid) (past : history) (e : event) (c : nat) :
  begins e = Some c -> inside t (past ++ [(t, e)]) = c :: inside t past.
Proof.
  intros H. rewrite inside_more. unfold enters. cbn. rewrite Nat.eqb_refl.
  destruct e; cbn in H; try discriminate; injection H as <-; reflexivity.
Qed.

(** A call ended is left by its thread. *)
Lemma inside_returned (t : tid) (past : history) (c : nat) (r : res) :
  inside t (past ++ [(t, Returned c r)]) = tl (inside t past).
Proof. rewrite inside_more. unfold enters. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

(** A thread with no event in a history is in no call. *)
Lemma inside_absent (u : tid) (past : history) : (forall e, ~ In (u, e) past) -> inside u past = [].
Proof.
  induction past as [| [t e] past IH] using rev_ind; intros H; [reflexivity |].
  rewrite inside_other.
  - apply IH. intros e' Hin. apply (H e'). apply in_or_app. left. exact Hin.
  - intros ->. apply (H e). apply in_or_app. right. left. reflexivity.
Qed.

(** What holds of the calls the threads are in: each was begun; a thread is in no call two times; no two
    threads are in the same call; a call that ended was begun; a thread is in no call that ended; and a call
    ended while it was the innermost its thread was in. *)
Record stacks (past : history) : Prop := {
  bounded : forall t c, In c (inside t past) -> c < length (begun past);
  once : forall t, NoDup (inside t past);
  apart : forall t u c, In c (inside t past) -> In c (inside u past) -> t = u;
  closed : forall c, In c (answered past) -> c < length (begun past);
  open : forall t c, In c (inside t past) -> ~ In c (answered past);
  returned_top : forall before t c r after,
    past = before ++ (t, Returned c r) :: after -> exists rest, inside t before = c :: rest }.

Lemma stacks_start : stacks [].
Proof.
  split; cbn.
  - intros t c [].
  - intros t. constructor.
  - intros t u c [].
  - intros c [].
  - intros t c [].
  - intros before t c r after H. destruct before; discriminate H.
Qed.

(** An operation keeps it. *)
Lemma stacks_performed (past : history) (t : tid) (X : Type) (o : op code obj X) (x : X) :
  stacks past -> stacks (past ++ [(t, Performed o x)]).
Proof.
  intros [Hb Ho Ha Hc Hop Hr].
  assert (forall u, inside u (past ++ [(t, Performed o x)]) = inside u past) as E.
  { intros u. destruct (Nat.eq_dec t u) as [<- | N]; [apply inside_performed | apply inside_other; exact N]. }
  assert (begun (past ++ [(t, Performed o x)]) = begun past) as Eb.
  { rewrite begun_app. cbn. apply app_nil_r. }
  assert (answered (past ++ [(t, Performed o x)]) = answered past) as Ea.
  { rewrite answered_app. cbn. apply app_nil_r. }
  split.
  - intros u c. rewrite E, Eb. apply Hb.
  - intros u. rewrite E. apply Ho.
  - intros u v c. rewrite !E. apply Ha.
  - intros c. rewrite Ea, Eb. apply Hc.
  - intros u c. rewrite E, Ea. apply Hop.
  - intros before u c r after H. apply last_or_before in H.
    destruct H as [(_ & H & _) | (after' & _ & H)]; [discriminate H | exact (Hr _ _ _ _ _ H)].
Qed.

(** A call begun, given the next number, keeps it. *)
Lemma stacks_began (past : history) (t : tid) (e : event) :
  begins e = Some (length (begun past)) -> stacks past -> stacks (past ++ [(t, e)]).
Proof.
  intros B [Hb Ho Ha Hc Hop Hr]. set (n := length (begun past)) in *.
  assert (inside t (past ++ [(t, e)]) = n :: inside t past) as Et by (apply inside_began; exact B).
  assert (forall u, t <> u -> inside u (past ++ [(t, e)]) = inside u past) as Eu by (intros; apply inside_other; auto).
  assert (length (begun (past ++ [(t, e)])) = S n) as L.
  { rewrite begun_app, length_app. replace (length (begun [(t, e)])) with 1; [unfold n; lia |].
    destruct e; cbn in B; try discriminate; reflexivity. }
  assert (answered (past ++ [(t, e)]) = answered past) as Ea.
  { rewrite answered_app. destruct e; cbn in B; try discriminate; cbn; apply app_nil_r. }
  assert (forall u c, In c (inside u past) -> c <> n) as Fresh by (intros u c H; specialize (Hb u c H); lia).
  split.
  - intros u c. rewrite L. destruct (Nat.eq_dec t u) as [<- | N].
    + rewrite Et. intros [<- | H]; [lia | specialize (Hb t c H); lia].
    + rewrite (Eu u N). intros H. specialize (Hb u c H). lia.
  - intros u. destruct (Nat.eq_dec t u) as [<- | N]; [| rewrite (Eu u N); apply Ho].
    rewrite Et. constructor; [| apply Ho]. intros H. exact (Fresh t n H eq_refl).
  - intros u v c. destruct (Nat.eq_dec t u) as [<- | Nu], (Nat.eq_dec t v) as [<- | Nv]; [reflexivity | | |].
    + rewrite Et, (Eu v Nv). intros [<- | H] H'; [destruct (Fresh v _ H' eq_refl) | exact (Ha t v c H H')].
    + rewrite (Eu u Nu), Et. intros H [<- | H']; [destruct (Fresh u _ H eq_refl) | exact (Ha u t c H H')].
    + rewrite (Eu u Nu), (Eu v Nv). apply Ha.
  - intros c. rewrite Ea, L. intros H. specialize (Hc c H). fold n in Hc. lia.
  - intros u c. rewrite Ea. destruct (Nat.eq_dec t u) as [<- | N]; [| rewrite (Eu u N); apply Hop].
    rewrite Et. intros [<- | H]; [| exact (Hop t c H)]. intros H. specialize (Hc n H). fold n in Hc. lia.
  - intros before u c r after H. apply last_or_before in H.
    destruct H as [(_ & [= _ H] & _) | (after' & _ & H)]; [| exact (Hr _ _ _ _ _ H)].
    subst e. discriminate B.
Qed.

(** A call ended, which was the innermost its thread was in, keeps it. *)
Lemma stacks_returned (past : history) (t : tid) (c : nat) (r : res) (rest : list nat) :
  inside t past = c :: rest -> stacks past -> stacks (past ++ [(t, Returned c r)]).
Proof.
  intros E [Hb Ho Ha Hc Hop Hr].
  assert (inside t (past ++ [(t, Returned c r)]) = rest) as Et by (rewrite inside_returned, E; reflexivity).
  assert (forall u, t <> u -> inside u (past ++ [(t, Returned c r)]) = inside u past) as Eu
    by (intros; apply inside_other; auto).
  assert (begun (past ++ [(t, Returned c r)]) = begun past) as Eb.
  { rewrite begun_app. cbn. apply app_nil_r. }
  assert (answered (past ++ [(t, Returned c r)]) = answered past ++ [c]) as Ea by (rewrite answered_app; reflexivity).
  pose proof (Ho t) as Nd. rewrite E in Nd. apply NoDup_cons_iff in Nd as [Nin Nd'].
  assert (forall u c', In c' (inside u (past ++ [(t, Returned c r)])) -> In c' (inside u past)) as Sub.
  { intros u c'. destruct (Nat.eq_dec t u) as [<- | N]; [| rewrite (Eu u N); auto].
    rewrite Et, E. intros H. right. exact H. }
  split.
  - intros u c' H. rewrite Eb. apply (Hb u). apply Sub. exact H.
  - intros u. destruct (Nat.eq_dec t u) as [<- | N]; [rewrite Et; exact Nd' | rewrite (Eu u N); apply Ho].
  - intros u v c' H H'. exact (Ha u v c' (Sub u c' H) (Sub v c' H')).
  - intros c'. rewrite Ea, Eb. intros H. apply in_app_or in H. destruct H as [H | [<- | []]]; [exact (Hc c' H) |].
    apply (Hb t). rewrite E. left. reflexivity.
  - intros u c' H. rewrite Ea. intros Hin. apply in_app_or in Hin. destruct Hin as [Hin | [<- | []]].
    + exact (Hop u c' (Sub u c' H) Hin).
    + destruct (Nat.eq_dec t u) as [<- | N].
      * rewrite Et in H. exact (Nin H).
      * rewrite (Eu u N) in H. apply N. apply (Ha t u c); [rewrite E; left; reflexivity | exact H].
  - intros before u c' r' after H. apply last_or_before in H.
    destruct H as [(-> & [= <- <- _] & _) | (after' & _ & H)]; [exists rest; exact E | exact (Hr _ _ _ _ _ H)].
Qed.

(** ** What an event is to a call *)

(** A call that is not among the calls is neither the innermost nor its caller. *)
Lemma not_innermost (c : nat) (calls : list nat) : ~ In c calls -> innermost c calls = false.
Proof.
  destruct calls as [| c' calls]; cbn; [reflexivity |]. intros H.
  destruct (Nat.eqb c' c) eqn:E; [apply Nat.eqb_eq in E; destruct H; auto | reflexivity].
Qed.

Lemma not_caller (c : nat) (calls : list nat) : ~ In c calls -> caller c calls = false.
Proof.
  destruct calls as [| c1 [| c2 calls]]; cbn; try reflexivity. intros H.
  destruct (Nat.eqb c2 c) eqn:E; [apply Nat.eqb_eq in E; destruct H; auto | reflexivity].
Qed.

(** An event is nothing to a call that is neither the innermost nor its caller, and that the event is not the
    end of. *)
Lemma part_none (c : nat) (calls : list nat) (e : event) :
  innermost c calls = false -> caller c calls = false -> (forall c' r, e = Returned c' r -> c' <> c) ->
  part c calls e = [].
Proof.
  intros Hi Hc He. destruct e as [X o x | c' f arg | c' label args | c' r]; cbn; rewrite ?Hi, ?Hc; try reflexivity.
  destruct (Nat.eqb c' c) eqn:E; [apply Nat.eqb_eq in E; destruct (He c' r eq_refl E) | reflexivity].
Qed.

(** What the call did is the same where the event is nothing to it. *)
Lemma own_same (c : nat) (past : history) (t : tid) (e : event) :
  part c (inside t past) e = [] -> own c (past ++ [(t, e)]) = own c past.
Proof. intros H. rewrite own_more, H. apply app_nil_r. Qed.

(** An event is nothing to a call that its thread is not in, where an end is of a call the thread is in. *)
Lemma part_elsewhere (c : nat) (calls : list nat) (e : event) :
  ~ In c calls -> (forall c' r, e = Returned c' r -> In c' calls) -> part c calls e = [].
Proof.
  intros H He. apply part_none; [apply not_innermost; exact H | apply not_caller; exact H |].
  intros c' r E <-. exact (H (He c' r E)).
Qed.

(** ** What every step keeps *)

(** The call numbered `c` was begun in the history, and `q` is what it runs under `I`: the program `I` has, in
    some state, for the closure called, or for the definition from outside named by its label. *)
Definition begun_as (past : history) (c : nat) (q : program res) : Prop :=
  exists t before after,
    (exists f arg σ, past = before ++ (t, Began c f arg) :: after /\ q = fst (call I t f arg σ)) \/
    (exists label args σ σ', past = before ++ (t, BeganLabelled c label args) :: after /\
       labelled I t label args σ = Some (q, σ')).

(** A call begun in a history is begun so in a longer one. *)
Lemma begun_as_longer (past more : history) (c : nat) (q : program res) :
  begun_as past c q -> begun_as (past ++ more) c q.
Proof.
  intros (t & before & after & [(f & arg & σ & -> & E) | (label & args & σ & σ' & -> & E)]);
    exists t, before, (after ++ more); [left; exists f, arg, σ | right; exists label, args, σ, σ'];
    (split; [rewrite <- app_assoc; reflexivity | exact E]).
Qed.

(** The calls under the innermost wait: the call that made the one numbered `c` waits for it, with `k` to do
    once answered, and so on outwards. The outermost was made by no call of the history. *)
Fixpoint waits (past : history) (c : nat) (k : res -> program res) (under : list frame) : Prop :=
  match under with
  | [] => True
  | (c', k') :: under' =>
      (exists q, begun_as past c' q /\ steps (Runs q) (own c' past) (Waits c k)) /\ waits past c' k' under'
  end.

(** The calls a thread is in are where the history says: the innermost has come, by what it did, to running
    `top`, past some turns of loops; the others wait. *)
Definition placed (past : history) (top : program res) (under : list frame) : Prop :=
  match under with
  | [] => True
  | (c, k) :: under' =>
      (exists q top', begun_as past c q /\ steps (Runs q) (own c past) (Runs top') /\ settles top' top) /\
      waits past c k under'
  end.

(** They wait as before in a history in which they did nothing more. *)
Lemma waits_same (past past' : history) (c : nat) (k : res -> program res) (under : list frame) :
  (forall c' q, begun_as past c' q -> begun_as past' c' q) ->
  (forall c', In c' (map fst under) -> own c' past' = own c' past) ->
  waits past c k under -> waits past' c k under.
Proof.
  revert c k. induction under as [| [c' k'] under IH]; intros c k B O; cbn; [auto |].
  intros [(q & Hq & Hs) W]. split.
  - exists q. split; [apply B; exact Hq |]. rewrite O; [exact Hs | left; reflexivity].
  - apply IH; [exact B | intros c'' H; apply O; right; exact H | exact W].
Qed.

Lemma placed_same (past past' : history) (top : program res) (under : list frame) :
  (forall c q, begun_as past c q -> begun_as past' c q) ->
  (forall c, In c (map fst under) -> own c past' = own c past) ->
  placed past top under -> placed past' top under.
Proof.
  destruct under as [| [c k] under]; intros B O; cbn; [auto |].
  intros [(q & top' & Hq & Hs & Ht) W]. split.
  - exists q, top'. split; [apply B; exact Hq |]. rewrite O; [auto | left; reflexivity].
  - apply (waits_same past); [exact B | intros c' H; apply O; right; exact H | exact W].
Qed.

(** The thread a running or ended thread is. *)
Definition thread_id (e : running) : tid := match e with Running t _ | Ended t _ => t end.

(** A thread is as the history says: its program is that of the calls it is in, which are those the history
    has it in, each where the history says. A thread that has ended is in no call. *)
Definition thread_ok (past : history) (e : running) : Prop :=
  match e with
  | Running t p => exists top under,
      p = nest top under /\ pending top [] /\ (forall c k, In (c, k) under -> forall r, pending (k r) []) /\
      inside t past = map fst under /\ placed past top under
  | Ended t _ => inside t past = []
  end.

(** What holds of the threads and the history of every configuration a run reaches. *)
Record kept (threads : list running) (past : history) : Prop := {
  stacked_all : forall p more, past = p ++ more -> stacks p;
  known : forall t e, In (t, e) past -> In t (map thread_id threads);
  unbegun : forall c, length (begun past) <= c -> own c past = [];
  threads_ok : Forall (thread_ok past) threads;
  all_follow : forall c, c < length (begun past) ->
    exists q st, begun_as past c q /\ steps (Runs q) (own c past) st }.

(** The calls the threads are in are as `stacks` says, after the whole history. *)
Lemma stacked (threads : list running) (past : history) : kept threads past -> stacks past.
Proof. intros K. apply (stacked_all _ _ K past []). symmetry. apply app_nil_r. Qed.

(** An event of another thread, which is nothing to the calls a thread is in, leaves the thread as the history
    says. *)
Lemma other_thread_ok (past : history) (t : tid) (e : event) (other : running) :
  thread_id other <> t ->
  (forall c, In c (inside (thread_id other) past) -> part c (inside t past) e = []) ->
  thread_ok past other -> thread_ok (past ++ [(t, e)]) other.
Proof.
  intros N Part. destruct other as [u p | u r]; cbn in *.
  - intros (top & under & -> & P & K & E & Pl). exists top, under.
    rewrite inside_other; [| auto]. repeat split; try assumption.
    apply (placed_same past); [intros c q; apply begun_as_longer | | exact Pl].
    intros c H. apply own_same. apply Part. rewrite E. exact H.
  - intros E. rewrite inside_other; auto.
Qed.

(** An event of a thread leaves the other threads as the history says. *)
Lemma others_ok (past : history) (t : tid) (e : event) (others : list running) :
  stacks past -> (forall c' r, e = Returned c' r -> In c' (inside t past)) ->
  ~ In t (map thread_id others) -> Forall (thread_ok past) others ->
  Forall (thread_ok (past ++ [(t, e)])) others.
Proof.
  intros St He N F. rewrite Forall_forall in *. intros other Hin.
  assert (thread_id other <> t) as Ne by (intros <-; apply N; apply in_map; exact Hin).
  apply other_thread_ok; [exact Ne | | apply F; exact Hin].
  intros c Hc. apply part_elsewhere; [| exact He].
  intros Ht. exact (Ne (apart past St _ _ c Hc Ht)).
Qed.

(** A call the event is nothing to has done what it had, in the longer history. *)
Lemma follow_same (past : history) (t : tid) (e : event) (c : nat) :
  part c (inside t past) e = [] ->
  (exists q st, begun_as past c q /\ steps (Runs q) (own c past) st) ->
  exists q st, begun_as (past ++ [(t, e)]) c q /\ steps (Runs q) (own c (past ++ [(t, e)])) st.
Proof.
  intros P (q & st & B & S). exists q, st. split; [apply begun_as_longer; exact B |].
  rewrite own_same; assumption.
Qed.

(** A step with no event: the thread that took it is as the history says, and all is kept. *)
Lemma quiet_keeps (before after : list running) (t : tid) (p : program res) (e' : running) (past : history) :
  kept (before ++ Running t p :: after) past -> thread_id e' = t -> thread_ok past e' ->
  kept (before ++ e' :: after) past.
Proof.
  intros [Sa Kn Un Th Fo] Id Ok. split; try assumption.
  - intros u e H. specialize (Kn u e H). rewrite map_app in *. cbn in *. rewrite Id. exact Kn.
  - apply Forall_app in Th. destruct Th as [Tb Ta]. inversion Ta; subst.
    apply Forall_app. split; [assumption | constructor; assumption].
Qed.

(** A step with one event of the thread `t`: where the thread after the step and the threads started are as
    the longer history says, and each call the event is something to, or that it begins, has done what its
    program says, all is kept. *)
Lemma event_keeps (before after : list running) (t : tid) (p : program res) (e' : running)
    (new : list running) (past : history) (e : event) :
  kept (before ++ Running t p :: after) past ->
  ~ In t (map thread_id (before ++ after)) ->
  thread_id e' = t ->
  (forall c' r, e = Returned c' r -> In c' (inside t past)) ->
  stacks (past ++ [(t, e)]) ->
  thread_ok (past ++ [(t, e)]) e' ->
  Forall (thread_ok (past ++ [(t, e)])) new ->
  (forall c, c < length (begun (past ++ [(t, e)])) ->
     part c (inside t past) e <> [] \/ length (begun past) <= c ->
     exists q st, begun_as (past ++ [(t, e)]) c q /\ steps (Runs q) (own c (past ++ [(t, e)])) st) ->
  kept (before ++ e' :: after ++ new) (past ++ [(t, e)]).
Proof.
  intros K N Id He St' Ok New Aff. pose proof (stacked _ _ K) as St. destruct K as [Sa Kn Un Th Fo].
  assert (length (begun past) <= length (begun (past ++ [(t, e)]))) as Grows.
  { rewrite begun_app, length_app. lia. }
  split.
  - intros pre more H. destruct more as [| x more] using rev_ind.
    + rewrite app_nil_r in H. subst pre. exact St'.
    + rewrite app_assoc in H. apply app_inj_tail in H. destruct H as [H _]. exact (Sa pre more H).
  - intros u e0 H. rewrite !map_app. cbn. rewrite Id, map_app. apply in_app_or in H.
    destruct H as [H | [H | []]].
    + specialize (Kn u e0 H). rewrite map_app in Kn. cbn in Kn.
      apply in_app_or in Kn. destruct Kn as [Kn | [Kn | Kn]];
        [apply in_or_app; left; exact Kn | apply in_or_app; right; left; exact Kn |].
      apply in_or_app. right. right. apply in_or_app. left. exact Kn.
    + injection H as <- _. apply in_or_app. right. left. reflexivity.
  - intros c Hc. rewrite own_same; [apply Un; lia |].
    apply part_elsewhere; [| exact He]. intros Hin. pose proof (bounded past St t c Hin). lia.
  - apply Forall_app in Th. destruct Th as [Tb Ta]. inversion Ta as [| ? ? _ Ta']; subst.
    rewrite map_app in N.
    apply Forall_app. split.
    + apply others_ok; try assumption. intros H. apply N. apply in_or_app. left. exact H.
    + constructor; [exact Ok |]. apply Forall_app. split; [| exact New].
      apply others_ok; try assumption. intros H. apply N. apply in_or_app. right. exact H.
  - intros c Hc. destruct (part c (inside t past) e) as [| d ds] eqn:P.
    + destruct (Nat.lt_ge_cases c (length (begun past))) as [Old | Fresh].
      * apply follow_same; [exact P | apply Fo; exact Old].
      * apply Aff; [exact Hc | right; exact Fresh].
    + apply Aff; [exact Hc | left; rewrite P; discriminate].
Qed.

(** ** One step of a thread *)

(** A call takes one more step, by what the event is to it. *)
Lemma call_takes (past : history) (t : tid) (e : event) (c : nat) (d : did) (st st' : stage)
    (q : program res) :
  part c (inside t past) e = [d] -> begun_as past c q -> steps (Runs q) (own c past) st -> takes st d st' ->
  begun_as (past ++ [(t, e)]) c q /\ steps (Runs q) (own c (past ++ [(t, e)])) st'.
Proof.
  intros P B S T. split; [apply begun_as_longer; exact B |].
  rewrite own_more, P. eapply steps_more; eassumption.
Qed.

(** The calls that wait, wait as before where the event is nothing to them. *)
Lemma waits_more (past : history) (t : tid) (e : event) (c : nat) (k : res -> program res)
    (under : list frame) :
  (forall c', In c' (map fst under) -> part c' (inside t past) e = []) ->
  waits past c k under -> waits (past ++ [(t, e)]) c k under.
Proof.
  intros P. apply waits_same; [intros c' q; apply begun_as_longer |].
  intros c' H. apply own_same. apply P. exact H.
Qed.

(** An event that is no end of a call is something to the innermost call only. *)
Lemma part_inner (c : nat) (calls : list nat) (e : event) :
  (forall c' r, e <> Returned c' r) -> part c calls e <> [] -> innermost c calls = true.
Proof.
  intros N. destruct e as [X o x | c' f arg | c' label args | c' r]; cbn;
    try (destruct (innermost c calls); [reflexivity | intros H; destruct H; reflexivity]).
  destruct (N c' r eq_refl).
Qed.

(** The innermost call is the first of the calls. *)
Lemma innermost_first (c c1 : nat) (calls : list nat) : innermost c (c1 :: calls) = true -> c = c1.
Proof. cbn. intros H. apply Nat.eqb_eq in H. symmetry. exact H. Qed.

(** An event of the innermost call that is no end of a call, to a call under it: nothing. *)
Lemma part_under (c c1 : nat) (calls : list nat) (e : event) :
  (forall c' r, e <> Returned c' r) -> c <> c1 -> part c (c1 :: calls) e = [].
Proof.
  intros N Ne. destruct (part c (c1 :: calls) e) as [| d ds] eqn:P; [reflexivity |].
  destruct Ne. apply (innermost_first c c1 calls). apply (part_inner c _ e N). rewrite P. discriminate.
Qed.

(** The end of the innermost call is that call's own end. *)
Lemma part_gave (c1 : nat) (calls : list nat) (r : res) :
  ~ In c1 calls -> part c1 (c1 :: calls) (Returned c1 r) = [Gave r].
Proof.
  intros H. cbn. rewrite Nat.eqb_refl. destruct calls as [| c2 calls]; [reflexivity |].
  destruct (Nat.eqb c2 c1) eqn:E; [apply Nat.eqb_eq in E; destruct H; left; exact E | reflexivity].
Qed.

(** The end of the innermost call is the answer its caller gets. *)
Lemma part_got (c1 c2 : nat) (calls : list nat) (r : res) :
  c1 <> c2 -> part c2 (c1 :: c2 :: calls) (Returned c1 r) = [Got c1 r].
Proof.
  intros H. cbn. rewrite Nat.eqb_refl.
  destruct (Nat.eqb c1 c2) eqn:E; [apply Nat.eqb_eq in E; contradiction | reflexivity].
Qed.

(** The end of the innermost call is nothing to a call that is neither it nor its caller. *)
Lemma part_ended_other (c c1 : nat) (calls : list nat) (r : res) :
  c <> c1 -> caller c (c1 :: calls) = false -> part c (c1 :: calls) (Returned c1 r) = [].
Proof.
  intros Ne Hc. apply part_none; [| exact Hc | intros c' r' [= <- _] E; exact (Ne (eq_sym E))].
  cbn. destruct (Nat.eqb c1 c) eqn:E; [apply Nat.eqb_eq in E; destruct Ne; auto | reflexivity].
Qed.

(** An operation performed: the innermost call has performed it, and goes on with what follows. *)
Lemma performed_keeps (before after : list running) (t : tid) (under : list frame) (past : history)
    (X : Type) (o : op code obj X) (k : X -> program res) (x : X) (new : list running) :
  kept (before ++ Running t (nest (Perform o k) under) :: after) past ->
  ~ In t (map thread_id (before ++ after)) ->
  (forall c k', In (c, k') under -> forall r, pending (k' r) []) ->
  inside t past = map fst under -> placed past (Perform o k) under ->
  (forall x, pending (k x) []) ->
  Forall (thread_ok (past ++ [(t, Performed o x)])) new ->
  kept (before ++ Running t (nest (k x) under) :: after ++ new) (past ++ [(t, Performed o x)]).
Proof.
  intros K Nt Kf E Pl Hk New. pose proof (stacked _ _ K) as St.
  assert (forall c' r, Performed o x <> Returned c' r) as NR by (intros; discriminate).
  assert (forall c1 k1 rest, under = (c1, k1) :: rest ->
            (exists q, begun_as (past ++ [(t, Performed o x)]) c1 q /\
               steps (Runs q) (own c1 (past ++ [(t, Performed o x)])) (Runs (k x))) /\
            waits (past ++ [(t, Performed o x)]) c1 k1 rest) as Inner.
  { intros c1 k1 rest ->. cbn in Pl, E. destruct Pl as [(q & top' & Hq & Hs & Ht) W].
    pose proof (once past St t) as Nd. rewrite E in Nd. split.
    - exists q. apply (call_takes past t _ c1 (Did o x) (Runs top')); try assumption.
      + rewrite E. cbn. rewrite Nat.eqb_refl. reflexivity.
      + apply takes_did. exact Ht.
    - apply waits_more; [| exact W]. intros c' H. rewrite E. apply part_under; [exact NR |].
      intros ->. inversion Nd. contradiction. }
  apply (event_keeps before after t (nest (Perform o k) under)); try assumption.
  - reflexivity.
  - intros c' r H. discriminate.
  - apply stacks_performed. exact St.
  - exists (k x), under. rewrite inside_performed. repeat split; try assumption; [apply Hk |].
    destruct under as [| [c1 k1] rest]; cbn; [exact Logic.I |].
    destruct (Inner c1 k1 rest eq_refl) as [(q & B & S) W]. split; [| exact W].
    exists q, (k x). repeat split; [exact B | exact S | apply settled].
  - intros c Hc [P | Fresh].
    + apply part_inner in P; [| exact NR]. rewrite E in P.
      destruct under as [| [c1 k1] rest]; [discriminate P |]. apply innermost_first in P. subst c.
      destruct (Inner c1 k1 rest eq_refl) as [(q & B & S) _]. exists q, (Runs (k x)). auto.
    + rewrite begun_app in Hc. cbn in Hc. rewrite app_nil_r in Hc. lia.
Qed.

(** A call begun, of a closure or of a definition from outside: the innermost call has made it and waits; the
    call begun is the innermost, and has done nothing yet. *)
Lemma began_keeps (before after : list running) (t : tid) (top : program res) (under : list frame)
    (past : history) (e : event) (d : did) (q : program res) (k : res -> program res) :
  let n := length (begun past) in
  kept (before ++ Running t (nest top under) :: after) past ->
  ~ In t (map thread_id (before ++ after)) ->
  (forall c k', In (c, k') under -> forall r, pending (k' r) []) ->
  inside t past = map fst under -> placed past top under ->
  begins e = Some n -> (forall c' r, e <> Returned c' r) ->
  (forall c calls, part c (c :: calls) e = [d]) ->
  (forall top', settles top' top -> takes (Runs top') d (Waits n k)) ->
  begun_as (past ++ [(t, e)]) n q -> pending q [] -> (forall r, pending (k r) []) ->
  kept (before ++ Running t (nest q ((n, k) :: under)) :: after ++ []) (past ++ [(t, e)]).
Proof.
  intros n K Nt Kf E Pl B NR Pd Tk Bq Pq Hk. pose proof (stacked _ _ K) as St.
  assert (length (begun (past ++ [(t, e)])) = S n) as L.
  { rewrite begun_app, length_app. replace (length (begun [(t, e)])) with 1; [unfold n; lia |].
    destruct e; cbn in B; try discriminate; reflexivity. }
  assert (own n (past ++ [(t, e)]) = []) as Fresh.
  { rewrite own_same; [apply (unbegun _ _ K); unfold n; lia |].
    apply part_elsewhere; [| intros c' r H; destruct (NR c' r H)].
    intros H. pose proof (bounded past St t n H). unfold n in *. lia. }
  assert (forall c1 k1 rest, under = (c1, k1) :: rest ->
            (exists q1, begun_as (past ++ [(t, e)]) c1 q1 /\
               steps (Runs q1) (own c1 (past ++ [(t, e)])) (Waits n k)) /\
            waits (past ++ [(t, e)]) c1 k1 rest) as Inner.
  { intros c1 k1 rest ->. cbn in Pl, E. destruct Pl as [(q1 & top' & Hq & Hs & Ht) W].
    pose proof (once past St t) as Nd. rewrite E in Nd. split.
    - exists q1. apply (call_takes past t e c1 d (Runs top')); try assumption.
      + rewrite E. apply Pd.
      + apply Tk. exact Ht.
    - apply waits_more; [| exact W]. intros c' H. rewrite E. apply part_under; [exact NR |].
      intros ->. inversion Nd. contradiction. }
  apply (event_keeps before after t (nest top under)); try assumption.
  - reflexivity.
  - intros c' r H. destruct (NR c' r H).
  - apply stacks_began; assumption.
  - exists q, ((n, k) :: under). rewrite (inside_began t past e n B), E. repeat split; try assumption.
    + intros c k' [[= <- <-] | H]; [exact Hk | exact (Kf c k' H)].
    + exists q, q. rewrite Fresh. repeat split; [exact Bq | apply steps_none | apply settled].
    + destruct under as [| [c1 k1] rest]; cbn; [exact Logic.I |]. exact (Inner c1 k1 rest eq_refl).
  - constructor.
  - intros c Hc [P | New].
    + apply part_inner in P; [| exact NR]. rewrite E in P.
      destruct under as [| [c1 k1] rest]; [discriminate P |]. apply innermost_first in P. subst c.
      destruct (Inner c1 k1 rest eq_refl) as [(q1 & B1 & S1) _]. exists q1, (Waits n k). auto.
    + assert (c = n) as -> by (unfold n in *; lia). exists q, (Runs q). rewrite Fresh.
      split; [exact Bq | apply steps_none].
Qed.

(** A call ended: it has given its result, and its caller has the answer and goes on. *)
Lemma returned_keeps (before after : list running) (t : tid) (under : list frame) (past : history)
    (c1 : nat) (k1 : res -> program res) (r : res) :
  kept (before ++ Running t (nest (Done r) ((c1, k1) :: under)) :: after) past ->
  ~ In t (map thread_id (before ++ after)) ->
  (forall c k', In (c, k') ((c1, k1) :: under) -> forall r, pending (k' r) []) ->
  inside t past = c1 :: map fst under -> placed past (Done r) ((c1, k1) :: under) ->
  kept (before ++ Running t (nest (k1 r) under) :: after ++ []) (past ++ [(t, Returned c1 r)]).
Proof.
  intros K Nt Kf E Pl. pose proof (stacked _ _ K) as St.
  cbn in Pl. destruct Pl as [(q & top' & Hq & Hs & Ht) W].
  pose proof (once past St t) as Nd. rewrite E in Nd. inversion Nd as [| ? ? Nin Nd']; subst.
  assert (begun_as (past ++ [(t, Returned c1 r)]) c1 q /\
          steps (Runs q) (own c1 (past ++ [(t, Returned c1 r)])) Over) as Ended.
  { apply (call_takes past t _ c1 (Gave r) (Runs top')); try assumption.
    - rewrite E. apply part_gave. exact Nin.
    - apply takes_gave. exact Ht. }
  assert (forall c2 k2 rest, under = (c2, k2) :: rest ->
            (exists q2, begun_as (past ++ [(t, Returned c1 r)]) c2 q2 /\
               steps (Runs q2) (own c2 (past ++ [(t, Returned c1 r)])) (Runs (k1 r))) /\
            waits (past ++ [(t, Returned c1 r)]) c2 k2 rest) as Caller.
  { intros c2 k2 rest ->. cbn in W, E, Nin, Nd'. destruct W as [(q2 & Hq2 & Hs2) W'].
    assert (c1 <> c2) as Ne by (intros ->; apply Nin; left; reflexivity).
    split.
    - exists q2. apply (call_takes past t _ c2 (Got c1 r) (Waits c1 k1)); try assumption.
      + rewrite E. apply part_got. exact Ne.
      + apply takes_got.
    - apply waits_more; [| exact W']. intros c' H'. rewrite E. apply part_ended_other.
      + intros ->. apply Nin. right. exact H'.
      + cbn. destruct (Nat.eqb c2 c') eqn:Eq; [| reflexivity].
        apply Nat.eqb_eq in Eq. subst. inversion Nd'. contradiction. }
  apply (event_keeps before after t (nest (Done r) ((c1, k1) :: under))); try assumption.
  - reflexivity.
  - intros c' r' [= <- _]. rewrite E. left. reflexivity.
  - apply (stacks_returned past t c1 r (map fst under)); assumption.
  - exists (k1 r), under. rewrite inside_returned, E. cbn. repeat split.
    + apply (Kf c1 k1). left. reflexivity.
    + intros c k' H. apply (Kf c k'). right. exact H.
    + destruct under as [| [c2 k2] rest]; cbn; [exact Logic.I |].
      destruct (Caller c2 k2 rest eq_refl) as [(q2 & B2 & S2) W2]. split; [| exact W2].
      exists q2, (k1 r). repeat split; [exact B2 | exact S2 | apply settled].
  - constructor.
  - intros c Hc [P | New].
    + rewrite E in P. destruct (Nat.eq_dec c c1) as [-> | Ne]; [exists q, Over; exact Ended |].
      destruct (caller c (c1 :: map fst under)) eqn:Ec.
      * destruct under as [| [c2 k2] rest]; [discriminate Ec |]. cbn in Ec. apply Nat.eqb_eq in Ec. subst c.
        destruct (Caller c2 k2 rest eq_refl) as [(q2 & B2 & S2) _]. exists q2, (Runs (k1 r)). auto.
      * destruct P. apply part_ended_other; assumption.
    + rewrite begun_app in Hc. cbn in Hc. rewrite app_nil_r in Hc. lia.
Qed.

(** What an operation that is no mark adds to a history: the operation, with what it gave. *)
Lemma seen_performed (t : tid) (X : Type) (o : op code obj X) (x : X) :
  is_mark o = false -> seen t o x = [(t, Performed o x)].
Proof. destruct o; cbn; intros H; try discriminate; reflexivity. Qed.

(** What is in the second of two lists with no element two times is not in the first. *)
Lemma nodup_apart (A : Type) (l l' : list A) (x : A) : NoDup (l ++ l') -> In x l' -> ~ In x l.
Proof.
  induction l as [| a l IH]; cbn; intros N H; [auto |]. inversion N as [| ? ? Na N']; subst.
  intros [<- | Hin]; [apply Na; apply in_or_app; right; exact H | exact (IH N' H Hin)].
Qed.

(** The threads an operation starts are as the history says: each is a thread no event is of, in no call. *)
Lemma started_ok (past : history) (X : Type) (o : op code obj X) (x : X) :
  (forall th e, In th (started o x) -> ~ In (thread_id th, e) past) ->
  Forall (thread_ok past) (started o x).
Proof.
  intros H. destruct o; cbn in *; try constructor. destruct x; constructor; [| constructor].
  exists (@thread_main code obj), []. repeat split.
  - apply main_clean.
  - intros c k [].
  - apply inside_absent. intros e. apply (H (Running u thread_main)). left. reflexivity.
Qed.

(** A step of a thread keeps what is kept, where no two threads are the same thread before it and after it. *)
Lemma step_keeps (before after : list running) (t : tid) (p : program res) (s s' : states (recording traced I))
    (e' : running) (new : list running) :
  NoDup (map thread_id (before ++ Running t p :: after)) ->
  NoDup (map thread_id (before ++ e' :: after ++ new)) ->
  step (recording traced I) (Running t p) s e' s' new ->
  kept (before ++ Running t p :: after) (snd s) -> kept (before ++ e' :: after ++ new) (snd s').
Proof.
  intros Nd Nd' Hstep K.
  assert (~ In t (map thread_id (before ++ after))) as Nt.
  { rewrite map_app in Nd. cbn in Nd. apply NoDup_remove_2 in Nd. rewrite map_app. exact Nd. }
  pose proof (threads_ok _ _ K) as Th. apply Forall_app in Th. destruct Th as [_ Th].
  inversion Th as [| ? ? Ok _]; subst. clear Th.
  destruct Ok as (top & under & Ep & P & Kf & E & Pl). subst p.
  remember (@nil nat) as none eqn:En.
  destruct P as [a | X o k cs Hm Hk | c v k cs Hk | S B body s0 k cs Hbody Hk | f arg k cs Hk].
  - destruct under as [| [c1 k1] rest].
    + cbn in Hstep. destruct Hstep as (-> & -> & ->). rewrite app_nil_r.
      apply (quiet_keeps before after t (Done a)); [exact K | reflexivity | exact E].
    + rewrite nest_done in Hstep. cbn in Hstep. destruct Hstep as [(x & [_ Eh] & -> & ->) | []].
      rewrite Eh. cbn. apply returned_keeps; assumption.
  - subst cs. rewrite nest_perform in Hstep. cbn in Hstep.
    destruct Hstep as [(x & [_ Eh] & -> & ->) | Hnamed].
    + rewrite Eh, (seen_performed t X o x Hm). apply performed_keeps; try assumption.
      apply started_ok. intros th e Hth Hin.
      assert (In (thread_id th) (map thread_id (before ++ Running t (nest (k x) under) :: after))) as Old.
      { apply in_app_or in Hin. destruct Hin as [Hin | [[= <- _] | []]].
        - pose proof (known _ _ K _ _ Hin) as Kn. rewrite map_app in *. exact Kn.
        - rewrite map_app. apply in_or_app. right. left. reflexivity. }
      revert Old. apply (nodup_apart _ _ (map thread_id (started o x))).
      * rewrite <- map_app, <- app_assoc. exact Nd'.
      * apply in_map. exact Hth.
    + destruct o; cbn in Hnamed; try contradiction. destruct r as [| r]; [| contradiction].
      destruct Hnamed as (pT & Hp & -> & ->). cbn in Hp.
      destruct (labelled I t method args (fst s)) as [[q σ] |] eqn:El; [| discriminate].
      injection Hp as <- <-. cbn. rewrite nest_called.
      apply (began_keeps before after t (Perform (ExtCall 0 method args) k) under (snd s)
               (BeganLabelled (length (begun (snd s))) method args)
               (CalledLabelled (length (begun (snd s))) method args)); try assumption.
      * reflexivity.
      * intros c' r H. discriminate.
      * intros c calls. cbn. rewrite Nat.eqb_refl. reflexivity.
      * intros top' Ht. apply takes_called_labelled. exact Ht.
      * exists t, (snd s), []. right. exists method, args, (fst s), σ. split; [reflexivity | exact El].
      * exact (proj2 Clean _ _ _ _ _ _ El).
  - discriminate En.
  - subst cs. rewrite nest_loop in Hstep. cbn in Hstep. destruct Hstep as (-> & -> & ->).
    rewrite app_nil_r, <- nest_turn.
    apply (quiet_keeps before after t (nest (Loop body s0 k) under)); [exact K | reflexivity |].
    exists (unfold_loop body s0 k), under. repeat split; try assumption; [apply pending_turn; assumption |].
    destruct under as [| [c1 k1] rest]; cbn in *; [exact Logic.I |].
    destruct Pl as [(q & top' & Hq & Hs & Ht) W]. split; [| exact W].
    exists q, top'. repeat split; [exact Hq | exact Hs | apply settles_next; exact Ht].
  - subst cs. rewrite nest_call in Hstep. cbn in Hstep. destruct (traced f arg) eqn:Tr.
    2: { destruct Hstep as (-> & -> & ->). cbn. rewrite app_nil_r, <- nest_then.
      pose proof (proj1 Clean t f arg (fst s)) as Pq.
      apply (quiet_keeps before after t (nest (Call f arg k) under)); [exact K | reflexivity |].
      exists (and_then (fst (call I t f arg (fst s))) k), under. repeat split; try assumption.
      - apply pending_after_clean; assumption.
      - destruct under as [| [c1 k1] rest]; cbn in *; [exact Logic.I |].
        destruct Pl as [(q & top' & Hq & Hs & Ht) W]. split; [| exact W].
        exists q, top'. repeat split; [exact Hq | exact Hs |].
        apply (settles_inlined top' f arg k); [exact Ht |]. split; [exact Tr | eauto]. }
    destruct Hstep as (-> & -> & ->). cbn. rewrite nest_called.
    apply (began_keeps before after t (Call f arg k) under (snd s)
             (Began (length (begun (snd s))) f arg) (Called (length (begun (snd s))) f arg)); try assumption.
    + reflexivity.
    + intros c' r H. discriminate.
    + intros c calls. cbn. rewrite Nat.eqb_refl. reflexivity.
    + intros top' Ht. apply takes_called. exact Ht.
    + exists t, (snd s), []. left. exists f, arg, (fst s). split; reflexivity.
    + exact (proj1 Clean t f arg (fst s)).
Qed.

(** ** Every run keeps it *)

(** A move of the machine keeps it. *)
Lemma move_keeps (c c' : config (recording traced I)) :
  NoDup (map thread_id (fst c)) -> NoDup (map thread_id (fst c')) ->
  moves (recording traced I) c c' -> kept (fst c) (snd (snd c)) -> kept (fst c') (snd (snd c')).
Proof.
  intros Nd Nd' M. destruct M as [before e after s e' s' new Hstep]. cbn in *.
  destruct e as [t p | t r]; [| destruct Hstep].
  apply step_keeps; assumption.
Qed.

(** Every run of the machine keeps it, where no two threads are the same thread in any configuration the
    run passes. *)
Lemma run_keeps (c c' : config (recording traced I)) :
  reaches (recording traced I) c c' ->
  (forall c'', reaches (recording traced I) c c'' -> reaches (recording traced I) c'' c' ->
     NoDup (map thread_id (fst c''))) ->
  kept (fst c) (snd (snd c)) -> kept (fst c') (snd (snd c')).
Proof.
  intros R. induction R as [c | c c1 c2 R IH M]; intros Apart K; [exact K |].
  assert (reaches (recording traced I) c1 c2) as Last by (eapply reaches_step; [apply reaches_refl | exact M]).
  apply (move_keeps c1 c2); [exact (Apart c1 R Last) | | exact M |].
  - apply Apart; [eapply reaches_step; eassumption | apply reaches_refl].
  - apply IH; [| exact K]. intros c'' R1 R2. apply Apart; [exact R1 |]. eapply reaches_then; eassumption.
Qed.

(** It holds where the machine starts: threads whose programs have no mark, and an empty history. *)
Lemma kept_start (l : list running) : (forall t p, In (Running t p) l -> pending p []) -> kept l [].
Proof.
  intros H. split.
  - intros p more E. symmetry in E. apply app_eq_nil in E. destruct E as [-> _]. apply stacks_start.
  - intros t e [].
  - intros c _. reflexivity.
  - apply Forall_forall. intros [t p | t r] Hin; cbn; [| reflexivity].
    exists p, []. repeat split; [apply (H t); exact Hin | intros c k []].
  - intros c Hc. cbn in Hc. lia.
Qed.

(** ** The law, of every run *)

(** In every run under a tracing interpreter, from threads whose programs have no mark and an empty history,
    whatever the threads and the order of their steps, where no two threads are the same thread in any
    configuration the run passes: each call begun runs a program the interpreter has for it, and what the call
    does itself, as the history has it, is that program's steps, one after another. *)
Theorem calls_follow (l : list running) (σ : states I) (c' : config (recording traced I)) :
  (forall t p, In (Running t p) l -> pending p []) ->
  reaches (recording traced I) (l, (σ, [])) c' ->
  (forall c, reaches (recording traced I) (l, (σ, [])) c -> reaches (recording traced I) c c' ->
     NoDup (map thread_id (fst c))) ->
  forall c, c < length (begun (snd (snd c'))) ->
    exists q st, begun_as (snd (snd c')) c q /\ steps (Runs q) (own c (snd (snd c'))) st.
Proof.
  intros Start R Apart. apply (all_follow (fst c')).
  apply (run_keeps (l, (σ, [])) c' R Apart). cbn. apply kept_start. exact Start.
Qed.

(** In every such run the calls the threads are in are as `stacks` says, after each part of the history from
    its start. *)
Theorem calls_stacked (l : list running) (σ : states I) (c' : config (recording traced I)) :
  (forall t p, In (Running t p) l -> pending p []) ->
  reaches (recording traced I) (l, (σ, [])) c' ->
  (forall c, reaches (recording traced I) (l, (σ, [])) c -> reaches (recording traced I) c c' ->
     NoDup (map thread_id (fst c))) ->
  forall p more, snd (snd c') = p ++ more -> stacks p.
Proof.
  intros Start R Apart. apply (stacked_all (fst c')).
  apply (run_keeps (l, (σ, [])) c' R Apart). cbn. apply kept_start. exact Start.
Qed.

(** ** The law, event by event *)

(** What the event at the place `j` of a history is to the call numbered `c`. *)
Definition part_at (c : nat) (past : history) (j : nat) : list did :=
  match nth_error past j with
  | Some (t, e) => part c (inside t (firstn j past)) e
  | None => []
  end.

(** In a longer history the event at a place of the history is to the call what it was. *)
Lemma part_at_more (c : nat) (past more : history) (j : nat) :
  j < length past -> part_at c (past ++ more) j = part_at c past j.
Proof.
  intros H. unfold part_at. rewrite nth_error_app1 by exact H.
  rewrite firstn_app. replace (j - length past) with 0 by lia. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** What the last event of a history is to the call. *)
Lemma part_at_last (c : nat) (past : history) (t : tid) (e : event) :
  part_at c (past ++ [(t, e)]) (length past) = part c (inside t past) e.
Proof.
  unfold part_at. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. cbn.
  rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** What a call does itself is what each event of the history is to it, in order. *)
Lemma own_parts (c : nat) (past : history) :
  own c past = concat (map (part_at c past) (seq 0 (length past))).
Proof.
  induction past as [| [t e] past IH] using rev_ind; [reflexivity |].
  rewrite own_more, IH, length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app, concat_app. cbn.
  rewrite app_nil_r, part_at_last. f_equal. f_equal. apply map_ext_in.
  intros j Hj. apply in_seq in Hj. symmetry. apply part_at_more. lia.
Qed.

(** Steps over two lists of things done, one after the other, pass a stage between them. *)
Lemma steps_split (st : stage) (ds ds' : list did) (st'' : stage) :
  steps st (ds ++ ds') st'' -> exists st', steps st ds st' /\ steps st' ds' st''.
Proof.
  revert st. induction ds as [| d ds IH]; intros st H; cbn in H.
  - exists st. split; [apply steps_none | exact H].
  - inversion H as [| ? ? st1 ? ? T S]; subst. destruct (IH st1 S) as (st' & S1 & S2).
    exists st'. split; [eapply steps_first; eassumption | exact S2].
Qed.

(** Steps over lists of things done, one list after another, pass a stage after each list. *)
Lemma steps_staged (pieces : list (list did)) (st st' : stage) :
  steps st (concat pieces) st' ->
  exists at_ : nat -> stage, at_ 0 = st /\ forall j, j < length pieces -> steps (at_ j) (nth j pieces []) (at_ (S j)).
Proof.
  revert st. induction pieces as [| p pieces IH]; intros st H; cbn in H.
  - exists (fun _ => st). split; [reflexivity |]. intros j Hj. cbn in Hj. lia.
  - destruct (steps_split st p (concat pieces) st' H) as (st1 & S1 & S2).
    destruct (IH st1 S2) as (at_ & A0 & A).
    exists (fun j => match j with 0 => st | S j' => at_ j' end). split; [reflexivity |].
    intros [| j] Hj; cbn in *; [rewrite A0; exact S1 | apply A; lia].
Qed.

(** The law of every call, event by event: each call begun runs a program the interpreter has for it, and has
    a stage before each event of the history, the first being that it runs the program; what an event is to
    the call takes it from its stage before the event to its stage after. An event that is nothing to the call
    leaves it where it is (`steps` over nothing). *)
Theorem calls_follow_at (l : list running) (σ : states I) (c' : config (recording traced I)) :
  (forall t p, In (Running t p) l -> pending p []) ->
  reaches (recording traced I) (l, (σ, [])) c' ->
  (forall c, reaches (recording traced I) (l, (σ, [])) c -> reaches (recording traced I) c c' ->
     NoDup (map thread_id (fst c))) ->
  forall c, c < length (begun (snd (snd c'))) ->
    exists q (at_ : nat -> stage), begun_as (snd (snd c')) c q /\ at_ 0 = Runs q /\
      forall j, j < length (snd (snd c')) ->
        steps (at_ j) (part_at c (snd (snd c')) j) (at_ (S j)).
Proof.
  intros Start R Apart c Hc. destruct (calls_follow l σ c' Start R Apart c Hc) as (q & st & B & S).
  rewrite own_parts in S. destruct (steps_staged _ _ _ S) as (at_ & A0 & A).
  exists q, at_. split; [exact B | split; [exact A0 |]]. intros j Hj.
  specialize (A j). rewrite length_map, length_seq in A. specialize (A Hj).
  rewrite (nth_indep _ [] (part_at c (snd (snd c')) 0)) in A by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth in A by exact Hj. exact A.
Qed.

End Follows.
