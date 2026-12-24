(** A thread of the machine, seen as the calls it is in.

    A thread of the machine run with the tracing interpreter has one program, in which each call is followed
    by its mark and by what the caller does next (`Jvm/Tracing.v`). The laws of an execution are proven of a
    thread kept as the calls it is in (`Frames.thread`): the call on top with what is left of its program, and
    the calls that wait under it, each with what it does once answered. Here the two are related (`sees`): the
    machine's program is the top call's program, with the marks of the calls that are no event put in
    (`woven`), then the top call's mark, then the same of each call under it (`rests`). *)

From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames FrFlow.Bridge.Observed.
Import ListNotations.
Local Open Scope list_scope.

#[local] Arguments pending {code obj A} p cs.
#[local] Arguments is_mark {code obj X} o.

(** The mark at the head of a program, if it begins by one. *)
Definition head_mark (p : program res) : option (nat * res * program res) :=
  match p with Perform o k => mark_of o k | _ => None end.

(** An operation that is no mark has no mark to read. *)
Lemma no_mark_of {X : Type} (o : op X) (k : X -> program res) : is_mark o = false -> mark_of o k = None.
Proof. destruct o; cbn; intros E; try reflexivity. discriminate E. Qed.

(** What a program with no mark is, by how it begins: it begins by no mark, and what follows has none. *)
Lemma unmarked_inv {A : Type} (p : program A) :
  pending p [] ->
  match p with
  | Done _ => True
  | Perform o k => is_mark o = false /\ forall x, pending (k x) []
  | Loop body s k => (forall s', pending (body s') []) /\ forall b, pending (k b) []
  | Call _ _ k => forall r, pending (k r) []
  end.
Proof. intros P. remember (@nil nat) as none eqn:E. destruct P; subst; try discriminate E; auto. Qed.

(** The four ways a program with no mark begins, taken apart in a proof by recursion on the program. *)
Ltac unmarked_cases IH b P :=
  revert b; fix IH 1; intros b P; apply unmarked_inv in P;
  destruct b as [a | X o next | S B body s next | c arg next]; cbn in P |- *.

Section Woven.

  (** What the thread does once the call's program has given its result. *)
  Variable K : res -> program res.

  (** `woven pT q cs`: the machine's program `pT` is the call's program `q` with the marks of the calls numbered
      `cs` put in, in that order, and where `q` ends with `r` it goes on with `K r`. *)
  Inductive woven : program res -> program res -> list nat -> Prop :=
    | woven_done r : woven (K r) (Done r) []
    | woven_mark c r kT q cs : woven (kT tt) q cs -> woven (Perform (CallEnded c r) kT) q (c :: cs)
    | woven_perform X (o : op X) kT k cs :
        is_mark o = false -> (forall x, woven (kT x) (k x) cs) -> woven (Perform o kT) (Perform o k) cs
    | woven_loop S B (body : S -> program (S + B)) s kT k cs :
        (forall s', pending (body s') []) -> (forall b, woven (kT b) (k b) cs) ->
        woven (Loop body s kT) (Loop body s k) cs
    | woven_call c arg kT k cs : (forall r, woven (kT r) (k r) cs) -> woven (Call c arg kT) (Call c arg k) cs.

  (** What a woven program is, by how it begins: the call's program has ended; or it begins by a mark put in;
      or it begins as the call's program does. *)
  Lemma woven_inv (pT q : program res) (cs : list nat) :
    woven pT q cs ->
    (exists r, q = Done r /\ pT = K r /\ cs = []) \/
    match pT with
    | Done _ => False
    | Perform o kT =>
        match mark_of o kT with
        | Some (c, _, rest) => exists cs', cs = c :: cs' /\ woven rest q cs'
        | None => exists k, q = Perform o k /\ forall x, woven (kT x) (k x) cs
        end
    | Loop body s kT =>
        exists k, q = Loop body s k /\ (forall s', pending (body s') []) /\ forall b, woven (kT b) (k b) cs
    | Call c arg kT => exists k, q = Call c arg k /\ forall r, woven (kT r) (k r) cs
    end.
  Proof.
    intros [r | c r kT q' cs' H | X o kT k cs' Hm H | S B body s kT k cs' Hb H | c arg kT k cs' H].
    - left. eauto.
    - right. cbn. eauto.
    - right. rewrite (no_mark_of o kT Hm). eauto.
    - right. eauto.
    - right. eauto.
  Qed.

  (** A program with no mark, then woven programs: woven. *)
  Lemma woven_through {A : Type} (b : program A) :
    pending b [] ->
    forall (fT g : A -> program res) (cs : list nat),
      (forall x, woven (fT x) (g x) cs) -> woven (and_then b fT) (and_then b g) cs.
  Proof.
    intros P fT g cs Hf. revert fT g cs Hf. revert A b P. fix IH 2. intros A b P fT g cs Hf.
    apply unmarked_inv in P. destruct b as [a | X o k | S B body s k | c arg k]; cbn in P |- *.
    - apply Hf.
    - destruct P as [Hm P]. apply woven_perform; [exact Hm |]. intros x. apply IH; [apply P | exact Hf].
    - destruct P as [Hb P]. apply woven_loop; [exact Hb |]. intros x. apply IH; [apply P | exact Hf].
    - apply woven_call. intros r. apply IH; [apply P | exact Hf].
  Qed.

  (** A turn of a loop, woven as what follows the loop is. *)
  Lemma woven_turn {S B : Type} (body : S -> program (S + B)) (s : S) (kT k : B -> program res) (cs : list nat) :
    (forall s', pending (body s') []) -> (forall b, woven (kT b) (k b) cs) ->
    woven (unfold_loop body s kT) (unfold_loop body s k) cs.
  Proof.
    intros Hb Hk. apply woven_through; [apply Hb |]. intros [s' | b]; [apply woven_loop; assumption | apply Hk].
  Qed.

  (** A program with no mark, then what is woven to nothing more: woven to the program. *)
  Lemma woven_then (b : program res) :
    pending b [] ->
    forall (fT : res -> program res) (cs : list nat),
      (forall r, woven (fT r) (Done r) cs) -> woven (and_then b fT) b cs.
  Proof.
    unmarked_cases IH b P; intros fT cs Hf.
    - apply Hf.
    - destruct P as [Hm P]. apply woven_perform; [exact Hm |]. intros x. apply IH; [apply P | exact Hf].
    - destruct P as [Hb P]. apply woven_loop; [exact Hb |]. intros x. apply IH; [apply P | exact Hf].
    - apply woven_call. intros r. apply IH; [apply P | exact Hf].
  Qed.

  (** A call that is no event, begun: its program, its mark, and what follows, woven to its program and what
      follows, with its mark put in. *)
  Lemma woven_quiet (n : nat) (b : program res) (kT k : res -> program res) (cs : list nat) :
    pending b [] -> (forall r, woven (kT r) (k r) cs) ->
    woven (and_then (and_then b (ended n)) kT) (and_then b k) (n :: cs).
  Proof.
    intros P Hk. revert P. unmarked_cases IH b P.
    - apply woven_mark. apply Hk.
    - destruct P as [Hm P]. apply woven_perform; [exact Hm |]. intros x. apply IH. apply P.
    - destruct P as [Hb P]. apply woven_loop; [exact Hb |]. intros x. apply IH. apply P.
    - apply woven_call. intros r. apply IH. apply P.
  Qed.

  (** A program with no mark, its mark, and then what the thread does once the call has ended: woven to the
      program, with the mark put in. *)
  Lemma woven_marked (n : nat) (b : program res) :
    pending b [] -> woven (and_then (and_then b (ended n)) K) b [n].
  Proof.
    unmarked_cases IH b P.
    - apply woven_mark. apply woven_done.
    - destruct P as [Hm P]. apply woven_perform; [exact Hm |]. intros x. apply IH. apply P.
    - destruct P as [Hb P]. apply woven_loop; [exact Hb |]. intros x. apply IH. apply P.
    - apply woven_call. intros r. apply IH. apply P.
  Qed.

End Woven.

(** What the thread does once a call numbered `n` has given its result: the call's mark, then what the caller
    does next. *)
Definition answers (n : nat) (kT : res -> program res) (r : res) : program res :=
  Perform (CallEnded n r) (fun _ => kT r).

(** A call that is an event, begun: its program with no mark, its mark, and what follows. *)
Lemma woven_begun (n : nat) (b : program res) (kT : res -> program res) :
  pending b [] -> woven (answers n kT) (and_then (and_then b (ended n)) kT) b [].
Proof.
  unmarked_cases IH b P.
  - apply (woven_done (answers n kT)).
  - destruct P as [Hm P]. apply woven_perform; [exact Hm |]. intros x. apply IH. apply P.
  - destruct P as [Hb P]. apply woven_loop; [exact Hb |]. intros x. apply IH. apply P.
  - apply woven_call. intros r. apply IH. apply P.
Qed.

Section Sees.

  Variable known : classes.

  (** `rests calls under K all`: the thread is in the calls `calls` that are events, kept as `under` has them;
      once the call on top has given `r` the thread goes on with `K r`; and `all` are the numbers of the marks
      it performs from then on. *)
  Inductive rests : list (nat * call) -> list (call * (res -> program res)) -> (res -> program res) -> list nat
      -> Prop :=
    | rests_root : rests [] [] leaves []
    | rests_call n top calls k under kT K cs all :
        rests calls under K all -> (forall r, woven K (kT r) (k r) cs) ->
        rests ((n, top) :: calls) ((top_of calls, k) :: under) (answers n kT) (n :: cs ++ all).

  (** The machine's thread, with what is kept beside it, is the thread of calls. `count` is more than the
      number of any call the thread is in. *)
  Inductive sees (σ : state) (count : nat) : seat -> thread -> Prop :=
    | sees_fresh t th : s_th σ t = Some th -> sees σ count (Fresh t thread_main) (root t (t_code th))
    | sees_going t pT calls p q under K cs all :
        rests calls under K all -> settles known p q -> woven K pT q cs -> NoDup (cs ++ all) ->
        (forall n, In n (cs ++ all) -> (n < count)%nat) ->
        sees σ count (Going t pT calls) (Active t (top_of calls) p under)
    | sees_left t r : sees σ count (Left t r) (Frames.Returned t r).

  (** What a thread does once its top call has ended is never nothing: a mark, or the thread's end. *)
  Lemma rests_head calls under K all r :
    rests calls under K all -> exists X (o : op X) k, K r = Perform o k.
  Proof. intros [| n top calls' k under' kT K' cs all' _ _]; unfold leaves, answers; eauto. Qed.

  (** A woven program has not ended. *)
  Lemma woven_going calls under K all pT q cs r : rests calls under K all -> woven K pT q cs -> pT <> Done r.
  Proof.
    intros Hr Hw E. subst pT. destruct (woven_inv K _ _ _ Hw) as [(r' & _ & E & _) | []].
    destruct (rests_head _ _ _ _ r' Hr) as (X & o & k & E'). rewrite E' in E. discriminate E.
  Qed.

End Sees.
