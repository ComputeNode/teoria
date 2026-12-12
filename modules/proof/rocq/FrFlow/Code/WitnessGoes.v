(** A call of an execution written out follows its program, shown one event of its own after another.

    - `goes`: the call follows its program from a stage on, shown event by event (`goes_step`), up to its
      response or to where it waits for good (`goes_idle`); `follows_of` makes of it what `Conforms` asks;
    - one step is found by computing the stage the program is at;
    - which class and which method a call is of is found from its label, by looking through the code. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia Classical PropExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk.
Require FrFlow.Code.Anf.
Require Import FrFlow.Code.WitnessWritten.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.


(** ** A call that follows its program, one event of its own after another *)

Section Goes.

  Variable T : table.
  Variable known : classes.
  Variable N : naming.
  Variable history : Z -> Event.
  Variable a : Value.
  Variable i : Z.

  (** From `w0` the call is at the stage `st`: it stays there for good, making no event of its own; or its
      next event, at `w1`, takes it to a stage it goes on from. *)
  Inductive goes : Z -> stage -> Prop :=
    | goes_idle w0 st : (forall w, w0 <= w -> ~ its st a i (history w)) -> goes w0 st
    | goes_step w0 st w1 st1 :
        w0 <= w1 -> (forall w, w0 <= w < w1 -> ~ its st a i (history w)) ->
        its st a i (history w1) -> takes T known N a i w1 (history w1) st st1 ->
        goes (w1 + 1) st1 -> goes w0 st.

  (** A call that goes on from a stage is at a stage at each moment from then: an event of its own takes it to
      the next, and any other event leaves it where it is. *)
  Lemma goes_staged w0 st :
    goes w0 st -> exists at_ : Z -> stage, at_ w0 = st /\
      forall w, w0 <= w ->
        (its (at_ w) a i (history w) -> takes T known N a i w (history w) (at_ w) (at_ (w + 1))) /\
        (~ its (at_ w) a i (history w) -> at_ (w + 1) = at_ w).
  Proof.
    induction 1 as [w0 st Hnone | w0 st w1 st1 Hle Hquiet Hits Htakes _ (at1 & H1 & Hrest)].
    - exists (fun _ => st). split; [reflexivity |]. intros w Hw.
      split; [intros H; destruct (Hnone w Hw H) | reflexivity].
    - exists (fun w => if Z.leb w w1 then st else at1 w). split.
      { rewrite (proj2 (Z.leb_le w0 w1) Hle). reflexivity. }
      intros w Hw. destruct (Z_lt_le_dec w w1) as [Hlt | Hge].
      + rewrite (proj2 (Z.leb_le w w1) ltac:(lia)), (proj2 (Z.leb_le (w + 1) w1) ltac:(lia)).
        split; [intros H; destruct (Hquiet w ltac:(lia) H) | reflexivity].
      + destruct (Z.eq_dec w w1) as [-> | Hne].
        * rewrite (proj2 (Z.leb_le w1 w1) ltac:(lia)), (proj2 (Z.leb_gt (w1 + 1) w1) ltac:(lia)), H1.
          split; [intros _; exact Htakes | intros Hn; destruct (Hn Hits)].
        * rewrite (proj2 (Z.leb_gt w w1) ltac:(lia)), (proj2 (Z.leb_gt (w + 1) w1) ltac:(lia)).
          exact (Hrest w ltac:(lia)).
  Qed.

  (** A call that makes no event of its own before it is made nor after it is responded to, and goes on from
      its program, follows it. *)
  Lemma follows_of (p : program res) :
    (forall w, w <= i -> ~ direct a i (history w)) ->
    (forall k w r spawns, history k = Event_Respond a i r spawns -> k < w -> ~ direct a i (history w)) ->
    goes (i + 1) (Running p) -> follows T known N history a i p.
  Proof.
    intros Hbefore Hafter Hgoes. destruct (goes_staged (i + 1) (Running p) Hgoes) as (at_ & H0 & Hall).
    split; [exact Hbefore | split; [exact Hafter |]]. exists at_. split; [exact H0 |].
    intros w Hw. apply Hall. lia.
  Qed.

End Goes.

(** ** One step, by computing

    The stage a call is at holds its whole program; an event of its own is told from the stage's kind alone. *)

(** The response a call waits for. *)
Definition answered (a : Value) (called : Z) (e : Event) : Prop :=
  match e with Event_Respond b invoked _ _ => b = a /\ invoked = called | _ => False end.

(** An event of a running call's own is one the call makes itself. *)
Lemma its_running (p : program res) a i e : its (Running p) a i e -> direct a i e.
Proof. intros [H | H]; [exact H | destruct H]. Qed.

(** An event of an ended call's own is one the call makes itself. *)
Lemma its_ended a i e : its Ended a i e -> direct a i e.
Proof. intros [H | H]; [exact H | destruct H]. Qed.

(** An event of a waiting call's own is one the call makes itself, or the response it waits for. *)
Lemma its_waiting called (typed : res -> Prop) (k : res -> program res) a i e :
  its (Waiting called typed k) a i e -> direct a i e \/ answered a called e.
Proof. intros [H | H]; [left; exact H | right; destruct e; exact H]. Qed.

(** A call of what is outside the code, made and responded to at once with a value returned, of the class its
    method gives: the running call goes on with that value. *)
Lemma takes_returned T known N a i w e p m args (k : res -> program res) ys y v spawns :
  settles known p (Perform (ExtCall 0 m args) k) ->
  e = Event_Atomic a (Some i) (Invocation_mk m ys) (Response_Returned y) spawns ->
  Forall2 (names N) ys args -> names N y v -> returns known m (inr v) ->
  takes T known N a i w e (Running p) (Running (k (inr v))).
Proof. intros Hs He Hys Hy Hr. eapply takes_atomic; [exact Hs | exact Hys | exact He | exact Hy | exact Hr]. Qed.

(** The response a call waits for, with a value returned that is as the call asks of it: the call goes on with
    that value. *)
Lemma takes_gave T known N a i w e called (typed : res -> Prop) (k : res -> program res) y v spawns :
  e = Event_Respond a called (Response_Returned y) spawns -> names N y v -> typed (inr v) ->
  takes T known N a i w e (Waiting called typed k) (Running (k (inr v))).
Proof. intros He Hy Ht. eapply takes_response; [exact He | exact Hy | exact Ht]. Qed.

(** What a program does next, past what makes no event: its head is computed (`Walk.anf_whole_step`), a loop is
    taken turn by turn, and an initialiser or an argument passed by name is run in place. *)
Ltac settle :=
  lazymatch goal with |- settles _ ?p _ => try anf_whole_step p end;
  lazymatch goal with
  | |- settles _ (Loop _ _ _) _ => apply settles_loop; settle
  | |- settles _ (Call (Init _) _ _) _ => apply settles_init; settle
  | |- settles _ (Call (Thunk _ _) (VList []) _) _ => apply settles_forced; settle
  | |- settles _ _ _ => apply settled
  end.

(** A fact about values written out: by computing. *)
Ltac fact :=
  first
    [ reflexivity
    | exact I
    | exact (of_bool _ _)
    | (unfold names; reflexivity)
    | (apply Forall2_nil)
    | (apply Forall2_cons; [fact | fact])
    | (split; [fact | fact])
    | (eexists; fact)
    | (left; fact)
    | (right; fact)
    | (intros ? ? E; discriminate E)
    | (progress lazy; fact) ].

(** The event at a moment written out is the one the program's next step makes. *)
Ltac take :=
  lazymatch goal with
  | |- takes _ _ _ _ _ _ (history_of ?evs ?n) _ _ =>
      let e := eval lazy in (history_of evs n) in change (history_of evs n) with e
  end;
  first
    [ solve [eapply takes_gave; [reflexivity | fact | fact]]
    | solve [eapply takes_returned; [settle | reflexivity | fact | fact | fact]]
    | solve [eapply takes_op; [settle | cbn [op_event]; repeat eexists; repeat split; revgoals;
        try solve [reflexivity | unfold names; reflexivity | unfold at_place, names; reflexivity
                  | exact (of_bool _ _)];
        fact]]
    | solve [eapply takes_end; [settle | reflexivity | fact]]
    | solve [eapply takes_method; [settle | ..]; revgoals; [reflexivity | fact]]
    | solve [eapply takes_invoke; [settle | ..]; revgoals; [reflexivity | fact]]
    | solve [eapply takes_function; [settle | ..]; revgoals; [reflexivity | fact | fact | fact | fact]] ].

(** Two moments written out are not in the order said. *)
Ltac out_of_order :=
  match goal with
  | H : _ /\ _ |- _ => destruct H; out_of_order
  | H : (_ <= _)%Z |- _ => exact (False_ind _ (H eq_refl))
  | H : (_ < _)%Z |- _ => (vm_compute in H; discriminate H)
  end.

(** No event written out, at the moments asked of, is the call's own. *)
Ltac quiet :=
  let w := fresh "w" in let Hw := fresh "Hw" in let Hits := fresh "Hits" in
  let E := fresh "E" in let e := fresh "e" in
  intros w Hw Hits;
  lazymatch type of Hits with
  | its (Running _) _ _ _ => apply its_running in Hits
  | its Ended _ _ _ => apply its_ended in Hits
  | its (Waiting _ _ _) _ _ _ => apply its_waiting in Hits
  end;
  lazymatch type of Hits with
  | context [history_of ?evs w] =>
      destruct (history_among evs w) as [E | E]; revert Hits E; generalize (history_of evs w); intros e Hits E;
      [ rewrite E in Hits; cbn in Hits; tauto
      | lazy in E;
        repeat (destruct E as [[-> ->] | E];
          [first [out_of_order | cbn in Hits; solve [intuition (first [congruence | lia])]] |]);
        exact (False_ind _ E) ]
  end.

(** The call's next event is the one at the moment `n`; `answer_at` where it is the response of the call it
    waits for. Whether the event is the call's is looked at first: it is what fails where it is not. *)
Ltac own_at n :=
  eapply goes_step with (w1 := n); only 3: (left; hnf; split; reflexivity); [lia | quiet | take |].
(** The call's next event is the response of the call it waits for, at the moment `n`. *)
Ltac answer_at n :=
  eapply goes_step with (w1 := n); only 3: (right; hnf; split; reflexivity); [lia | quiet | take |].
(** The call rests: it makes no event of its own from the moment it has come to. *)
Ltac rests := solve [apply goes_idle; quiet].

(** A call goes on from its program to where it rests: each next event of its own is found, from the moment it
    has come to, and taken. *)
Ltac step_from n fuel :=
  lazymatch fuel with
  | O => fail "no next event of the call"
  | S ?f => first [own_at n | answer_at n | let n' := eval lazy in (n + 1) in step_from n' f]
  end.
(** The call goes on, one event of its own after another, until it rests. *)
Ltac go :=
  repeat (lazymatch goal with
    | |- goes _ _ _ _ _ _ ?w0 _ => first [rests | let w := eval lazy in w0 in step_from w 400%nat]
    end).

(** ** Which class, and which method, a call is of *)

(** Symbol equality: two definitions `sym_eqb` says are the same are the same. *)
Lemma sym_eqb_eq (a b : sym) : sym_eqb a b = true -> a = b.
Proof.
  destruct a as [| o n g | n k], b as [| o' n' g' | n' k']; cbn; try discriminate; try reflexivity.
  - intros H. apply andb_true_iff in H as [H Ho]. apply andb_true_iff in H as [Hn Hg].
    apply String.eqb_eq in Ho, Hn, Hg. subst. reflexivity.
  - intros H. apply andb_true_iff in H as [Hn Hk]. apply String.eqb_eq in Hn. apply Nat.eqb_eq in Hk.
    subst. reflexivity.
Qed.

(** A key a list has a value under is in the list with that value. *)
Lemma assoc_in {A : Type} (xs : list (string * A)) (k : string) (x : A) : assoc xs k = Some x -> In (k, x) xs.
Proof.
  induction xs as [| [k' y] rest IH]; cbn; [discriminate |].
  destruct (String.eqb_spec k' k) as [-> | _]; [intros E; injection E as ->; left; reflexivity | right; auto].
Qed.

(** A class of the code is one of those its files define. *)
Lemma class_in_among (T : table) (name : string) (c : tree) :
  class_in T name = Some c -> In (name, c) (classes_of T).
Proof.
  induction T as [classes members lines modules | T1 IH1 T2 IH2]; cbn.
  - apply assoc_in.
  - destruct (class_in T1 name) as [c1 |] eqn:E.
    + intros H. injection H as <-. apply in_or_app. left. exact (IH1 eq_refl).
    + intros H. apply in_or_app. right. exact (IH2 H).
Qed.

(** A class the code has under a name that is not one from outside (`class_of`) is one of those its files define. *)
Lemma class_of_among (T : table) (name : string) (c : tree) :
  class_of T name = Some c -> In (name, c) (classes_of T).
Proof. unfold class_of. destruct (foreign name); [discriminate | apply class_in_among]. Qed.

(** What `first_some` gives is what `f` gives of some member of the list. *)
Lemma first_some_found {A B : Type} (f : A -> option B) (xs : list A) (b : B) :
  first_some f xs = Some b -> exists x, In x xs /\ f x = Some b.
Proof.
  induction xs as [| x rest IH]; cbn; [discriminate |].
  destruct (f x) as [y |] eqn:E.
  - intros H. injection H as ->. exists x. split; [left; reflexivity | exact E].
  - intros H. destruct (IH H) as (x' & Hin & Hx). exists x'. split; [right; exact Hin | exact Hx].
Qed.

(** The body a call runs is a method, with a body, of a class the object's class inherits from: the method
    called, or one that overrides it. *)
Lemma impl_found (T : table) (cls : string) (s : sym) (d : tree) :
  impl T cls s = Some d ->
  exists name c, In name (own T cls) /\ class_of T name = Some c /\ In d (class_body c) /\
    match d with
    | DefDef s' _ _ _ (Some _) overridden => s' = s \/ In s overridden
    | _ => False
    end.
Proof.
  unfold impl. intros H. apply first_some_found in H as (name & Hname & H).
  destruct (class_of T name) as [c |] eqn:Ec; [| discriminate H].
  exists name, c. split; [exact Hname | split; [exact Ec |]].
  unfold own_impl in H. apply find_some in H as [Hin Hd]. split; [exact Hin |].
  destruct d; try discriminate Hd.
  match type of Hd with match ?b with _ => _ end = true => destruct b; [| discriminate Hd] end.
  apply orb_true_iff in Hd as [Hd | Hd]; [left; exact (sym_eqb_eq _ _ Hd) | right].
  unfold known in Hd. apply existsb_exists in Hd as (x & Hx & Ex). apply sym_eqb_eq in Ex. subst x. exact Hx.
Qed.

(** ** Which methods a label can be of

    A call of the execution is known by its label. Which methods of the code that can be is found by looking
    through the code: the methods with a body that an object of the class has, or that override one, and are
    labelled so. *)

(** What the classes an object of class `cls` is of declare. *)
Definition bodies (T : table) (cls : string) : list tree :=
  flat_map (fun name => match class_of T name with Some c => class_body c | None => [] end) (own T cls).

(** The methods a definition gives a body to, labelled `m`. *)
Definition labelled (m : string) (d : tree) : list sym :=
  match d with
  | DefDef s _ _ _ (Some _) overridden => filter (fun s' => String.eqb (label_of s') m) (s :: overridden)
  | _ => []
  end.

(** A method that a call on an object of the class runs a body for is one of those, labelled as it, that the
    classes the object is of give a body to. *)
Lemma impl_labelled (T : table) (cls : string) (s : sym) (d : tree) :
  impl T cls s = Some d -> In s (flat_map (labelled (label_of s)) (bodies T cls)).
Proof.
  intros H. destruct (impl_found T cls s d H) as (name & c & Hname & Hc & Hd & Hs).
  apply in_flat_map. exists d. split.
  - unfold bodies. apply in_flat_map. exists name. split; [exact Hname | rewrite Hc; exact Hd].
  - destruct d; try destruct Hs.
    match goal with |- In _ (labelled _ (DefDef _ _ _ _ ?b _)) => destruct b end; [| destruct Hs].
    cbn [labelled]. apply filter_In. split; [| apply String.eqb_refl].
    destruct Hs as [-> | Hs]; [left; reflexivity | right; exact Hs].
Qed.

(** The classes of the code that are an object alone of its class. *)
Definition modules_of (T : table) : list string :=
  map fst (filter (fun nc => is_module (snd nc)) (classes_of T)).

(** A method of an object alone of its class, with a body, is one of those, labelled as it, that the objects
    alone of their class give a body to. *)
Lemma module_labelled (T : table) (owner name signature : string) (c d : tree) :
  class_of T owner = Some c -> is_module c = true -> impl T owner (Member owner name signature) = Some d ->
  In (Member owner name signature)
    (flat_map (fun o => flat_map (labelled (label owner name signature)) (bodies T o)) (modules_of T)).
Proof.
  intros Hc Hm Hd. apply in_flat_map. exists owner. split.
  - unfold modules_of. apply in_map_iff. exists (owner, c). split; [reflexivity |].
    apply filter_In. split; [exact (class_of_among T owner c Hc) | exact Hm].
  - exact (impl_labelled T owner (Member owner name signature) d Hd).
Qed.

(** A text that begins another begins it still where the same text is put before both. *)
Lemma prefix_app (a b c : string) : String.prefix b c = true -> String.prefix (a ++ b) (a ++ c) = true.
Proof.
  intros H. induction a as [| x a IH]; [exact H |]. cbn. destruct (Ascii.ascii_dec x x) as [_ | N]; [exact IH |].
  destruct (N eq_refl).
Qed.

(** The classes of the code whose constructor a label can be of. *)
Lemma constructor_labelled (T : table) (cls signature : string) (c : tree) :
  class_of T cls = Some c ->
  In cls (filter (fun o => String.prefix (o ++ " <init> ") (label cls "<init>" signature)) (map fst (classes_of T))).
Proof.
  intros Hc. apply filter_In. split.
  - apply in_map_iff. exists (cls, c). split; [reflexivity | exact (class_of_among T cls c Hc)].
  - unfold label. apply prefix_app. cbn. apply String.prefix_correct. destruct signature; reflexivity.
Qed.

(** A member that is a value of a class is called by a label that reads as it. *)
Lemma value_labelled (T : table) (cls : string) (s : sym) (m : string) :
  value_of T cls s = true -> label_of s = m -> m <> "" ->
  existsb (fun ong => value_of T cls (Member (fst (fst ong)) (snd (fst ong)) (snd ong))) (parses m) = true.
Proof.
  intros Hv Hs Hm. destruct (label_parses s m Hs Hm) as (o & n & g & -> & Hin).
  apply existsb_exists. exists (o, n, g). split; [exact Hin | exact Hv].
Qed.

(** ** A call of the code, by its label *)

Section OfCode.

  Variable T : table.
  Variable known : classes.
  Variable N : naming.
  Variable history : Z -> Event.

  (** A call by a label of a method the class of the object shown first has. *)
  Lemma of_code_method i a inside m y ys cls r :
    history i = Event_Invoke a inside (Invocation_mk m (y :: ys)) -> names N y (vref cls r) ->
    existsb (fun ong => match impl T cls (Member (fst (fst ong)) (snd (fst ong)) (snd ong)) with
                        | Some _ => true | None => false end) (parses m) = true ->
    of_code T known N history i.
  Proof.
    intros He Hy H. apply existsb_exists in H as ([[o n] g] & Hin & H). cbn [fst snd] in H.
    destruct (impl T cls (Member o n g)) as [d |] eqn:E; [| discriminate H].
    exists a, inside, m, (y :: ys). split; [exact He |]. left.
    exists (Member o n g), cls, r, d, y, ys. repeat split; try assumption. exact (parses_back _ _ _ _ Hin).
  Qed.

  (** A call by the label of the constructor of a class of the code. *)
  Lemma of_code_made i a inside m ys :
    history i = Event_Invoke a inside (Invocation_mk m ys) ->
    existsb (fun ong => String.eqb (snd (fst ong)) "<init>" &&
      match class_of T (fst (fst ong)) with Some c => negb (is_module c) | None => false end) (parses m) = true ->
    of_code T known N history i.
  Proof.
    intros He H. apply existsb_exists in H as ([[o n] g] & Hin & H). cbn [fst snd] in H.
    apply andb_true_iff in H as [Hn H]. apply String.eqb_eq in Hn. subst n.
    destruct (class_of T o) as [c |] eqn:E; [| discriminate H]. apply negb_true_iff in H.
    exists a, inside, m, ys. split; [exact He |]. right. right. right. left.
    exists o, c, g. repeat split; try assumption. exact (parses_back _ _ _ _ Hin).
  Qed.

  (** A call that applies a function the code wrote. *)
  Lemma of_code_function i a inside m y ys c :
    history i = Event_Invoke a inside (Invocation_mk m (y :: ys)) -> applies known m = true ->
    names N y (VCode c) -> written known c -> of_code T known N history i.
  Proof.
    intros He Happ Hy Hw. exists a, inside, m, (y :: ys). split; [exact He |]. right. right. left.
    exists c, y, ys. auto.
  Qed.

End OfCode.
