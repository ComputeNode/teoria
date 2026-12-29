(** A program run by one thread: it ends, and what it ends with.

    `ends p σ Q`: the program `p`, run from the state `σ` by a thread with no other thread taking a step, ends
    whatever its operations give, and what it gives with the state it leaves meets `Q`. It is total
    correctness: every operation the program reaches can take a step, and every step it can take leads to an
    end that meets `Q`. An operation with no meaning in the state it is reached in may give anything, so a
    program that reaches one does not end in this sense.

    From it, of a thread's whole program: every run of the machine to the thread's end meets `Q` (`ends_all`),
    and there is such a run (`ends_some`).

    The rules are those of a monad's programs: a result (`ends_done`), an operation of the machine
    (`ends_perform`), a turn of a loop (`ends_loop`), a call (`ends_call`), and one program after another
    (`ends_then`).

    A thread among others (`interference`). The same rules say what a program does when other threads take
    steps between some of its calls, in the way of rely and guarantee (Jones, 1983). Some of the calls the
    program makes are its steps (`steps`). A step is run apart, to its end, after the others have moved the
    state in a way the proof relies on (`rely`); what it does, from the state the program had come to, through
    the state the others left, to the one it leaves, is what the proof guarantees (`guarantee`). Every other
    call is run in place. With no others (`no_others`, the setting of every statement that names none) no
    call is a step, and the rules are those above. Of a step the rules ask nothing but of the runs it has:
    among others `ends` says what every run that ends leaves, and no longer that there is one. *)

From Stdlib Require Import String List FunctionalExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Value.
Import ListNotations.

(** The library: what runs for a call of a definition from outside the code, which is named by its label
    alone and given values. It is a program, or nothing where the library has none for the label. *)
Class library : Type :=
  library_runs : string -> list val -> option (Machine.program code obj (Machine.res code obj)).

(** No call is named by its label alone: the code is run whole. *)
Definition unnamed : string -> list val -> option (Machine.program code obj (Machine.res code obj)) := fun _ _ => None.

(** No library: no definition from outside has a program, and a call of one takes no step. It is the setting
    of every statement that names no library. *)
#[global] Instance no_library : library | 100 := unnamed.

(** What the others do: the calls before which they move, the program's steps; how they may move the state;
    and what each step must do, from the state the program had come to, through the state the others left, to
    the state it leaves. *)
Class interference : Type := Interference {
  steps : code -> bool;
  rely : Machine.state code obj -> Machine.state code obj -> Prop;
  guarantee : Machine.state code obj -> Machine.state code obj -> Machine.state code obj -> Prop }.

(** No others: no call is a step. *)
#[global] Instance no_others : interference | 100 :=
  {| steps := fun _ => false; rely := fun σ σ' => σ' = σ; guarantee := fun _ _ _ => True |}.

Section Total.

  Variable program_of : code -> val -> Machine.program code obj (Machine.res code obj).
  Variable t : tid.
  Context {lib : library}.

  (** The machine's states, with Scala's code and values. *)
  Abbreviation state := (Machine.state code obj).
  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** Results: what a call or a thread gives, an exception or a value. *)
  Abbreviation res := (Machine.res code obj).

  (** The machine runs with the plain interpreter of the code and the library. *)
  Let I := Machine.plain program_of library_runs.

  (** A call run to its end by this thread alone: from a state, what it gave and the state it left. *)
  Definition returns (c : code) (arg : val) (σ : state) (r : res) (σ' : state) : Prop :=
    reaches I ([Running t (program_of c arg)], σ) ([Running t (Done r)], σ').

  Context {others : interference}.

  (** The program, run from a state by this thread, ends whatever its operations give, and what it gives with
      the state it leaves meets `Q`. *)
  Inductive ends {A : Type} : program A -> state -> (A -> state -> Prop) -> Prop :=
    | ends_done a σ (Q : A -> state -> Prop) : Q a σ -> ends (Done a) σ Q
    | ends_perform X (o : Machine.op code obj X) (k : X -> program A) σ (Q : A -> state -> Prop) :
        (exists x σ', opstep t o σ x σ') ->
        (forall x, Machine.started o x = []) ->
        (forall x σ', opstep t o σ x σ' -> ends (k x) σ' Q) ->
        ends (Perform o k) σ Q
    | ends_loop S B (body : S -> program (S + B)) s (k : B -> program A) σ (Q : A -> state -> Prop) :
        ends (unfold_loop body s k) σ Q -> ends (Loop body s k) σ Q
    | ends_call c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
        steps c = false -> ends (and_then (program_of c arg) k) σ Q -> ends (Call c arg k) σ Q
    | ends_apart c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
        steps c = true ->
        (forall σ1 r σ2, rely σ σ1 -> returns c arg σ1 r σ2 -> guarantee σ σ1 σ2) ->
        (forall σ1 r σ2, rely σ σ1 -> returns c arg σ1 r σ2 -> ends (k r) σ2 Q) ->
        ends (Call c arg k) σ Q
    | ends_named label args (k : res -> program A) p σ (Q : A -> state -> Prop) :
        library_runs label args = Some p -> ends (and_then p k) σ Q -> ends (Perform (ExtCall 0 label args) k) σ Q.

  (** A program that ends meeting `Q` ends meeting whatever follows from `Q`. *)
  Lemma ends_wand {A} (p : program A) σ (Q Q' : A -> state -> Prop) :
    ends p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> ends p σ Q'.
  Proof.
    intros H HQ. induction H.
    - apply ends_done. auto.
    - apply ends_perform; auto.
    - apply ends_loop. auto.
    - apply ends_call; auto.
    - eapply ends_apart; eauto.
    - eapply ends_named; eauto.
  Qed.

  (** One program after another: the first ends where the second ends meeting `Q`. *)
  Lemma ends_then {A B} (p : program A) (f : A -> program B) σ (Q : B -> state -> Prop) :
    ends p σ (fun a σ' => ends (f a) σ' Q) -> ends (and_then p f) σ Q.
  Proof.
    intros H. remember (fun a σ' => ends (f a) σ' Q) as R eqn:ER. induction H; subst; cbn.
    - assumption.
    - apply ends_perform; auto.
    - apply ends_loop. unfold unfold_loop in *. rewrite and_then_assoc in IHends.
      specialize (IHends eq_refl). erewrite (f_equal (and_then (body s))); [exact IHends |].
      extensionality r. destruct r; reflexivity.
    - apply ends_call; [assumption |]. rewrite and_then_assoc in IHends. auto.
    - eapply ends_apart; eauto.
    - eapply ends_named; [eassumption |]. rewrite and_then_assoc in IHends. auto.
  Qed.

  (** ** Of a thread's whole program *)

  (** The one thread's step. *)
  Lemma moves_alone (e : running code obj) σ (c' : Machine.config I) :
    moves I ([e], σ) c' ->
    exists e' σ' started, step I e σ e' σ' started /\ c' = (e' :: started, σ').
  Proof.
    intros M. inversion M as [before e0 after σ0 e' σ' started Hstep Hc Hc']. subst.
    destruct before as [| b before]; cbn in *.
    - injection Hc as -> ->. exists e', σ', started. auto.
    - injection Hc as _ Hc. destruct before; discriminate.
  Qed.

  (** An operation that can take a step begins no call named by its label alone: such a call is of the place
      0, where no operation takes a step. *)
  Lemma not_named X (o : Machine.op code obj X) (k : X -> program res) e' σ σ' started x σ1 :
    opstep t o σ x σ1 -> runs_named I t o k e' σ σ' started -> False.
  Proof.
    destruct o; cbn; try contradiction. destruct r; [| contradiction]. intros [H0 _]. destruct (H0 eq_refl).
  Qed.

  (** A call named by its label alone has one step: the thread goes on with the library's program for it. *)
  Lemma named_step label args (k : res -> program res) e' σ σ' started :
    step I (Running t (Perform (ExtCall 0 label args) k)) σ e' σ' started ->
    exists p, library_runs label args = Some p /\ e' = Running t (and_then p k) /\ σ' = σ /\ started = [].
  Proof.
    cbn. intros [(x & [H0 _] & _) | (p & Hp & -> & ->)]; [destruct (H0 eq_refl) |].
    destruct (library_runs label args) as [q |] eqn:E; [| discriminate Hp]. injection Hp as <- <-. eauto.
  Qed.

  (** A thread that has ended, alone, stays: a run from it to an ended thread keeps what it gave and the state. *)
  Lemma ended_stays r σ r' σ' :
    reaches I ([Ended t r], σ) ([Ended t r'], σ') -> r' = r /\ σ' = σ.
  Proof.
    intros R. apply reaches_from in R as [E | (c & M & _)].
    - injection E as -> ->. auto.
    - apply moves_alone in M as (e' & σ1 & started & Hstep & _). contradiction.
  Qed.

  (** ** States with room

      A state holds finitely many threads and objects, so there is room in it for a new one. The rules below
      are of programs run from such a state: `total p σ Q` is `ends` from a state with room, to one with
      room. *)

  (** A state with room: from some number on it has no thread, no object and no object from outside. *)
  Definition finite (σ : state) : Prop :=
    exists n, forall r, n <= r -> s_th σ r = None /\ s_obj σ r = None /\ s_ext σ r = None.

  (** From a state with room, the program ends in a state with room, and what it gives with that state meets
      `Q`. *)
  Definition total {A : Type} (p : program A) (σ : state) (Q : A -> state -> Prop) : Prop :=
    finite σ -> ends p σ (fun a σ' => finite σ' /\ Q a σ').

  (** A result: a program that is done meets `Q` when its result and the state do. *)
  Lemma total_done {A} (a : A) σ (Q : A -> state -> Prop) : Q a σ -> total (Done a) σ Q.
  Proof. intros H F. apply ends_done. auto. Qed.

  (** A program that ends meeting `Q` ends meeting whatever follows from `Q`. *)
  Lemma total_wand {A} (p : program A) σ (Q Q' : A -> state -> Prop) :
    total p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> total p σ Q'.
  Proof. intros H HQ F. eapply ends_wand; [exact (H F) |]. intros a σ' [F' Ha]. auto. Qed.

  (** One program after another: the first ends where the second ends meeting `Q`. *)
  Lemma total_then {A B} (p : program A) (f : A -> program B) σ (Q : B -> state -> Prop) :
    total p σ (fun a σ' => total (f a) σ' Q) -> total (and_then p f) σ Q.
  Proof.
    intros H F. apply ends_then. eapply ends_wand; [exact (H F) |]. intros a σ' [F' Ha]. exact (Ha F').
  Qed.

  (** A turn of a loop: the loop ends as its first turn, followed by the rest, does. *)
  Lemma total_loop {A S B} (body : S -> program (S + B)) s (k : B -> program A) σ (Q : A -> state -> Prop) :
    total (unfold_loop body s k) σ Q -> total (Loop body s k) σ Q.
  Proof. intros H F. apply ends_loop. exact (H F). Qed.

  (** An operation that starts no thread: it can take a step, and each step it can take keeps the room and
      leads to the end. *)
  Lemma total_perform {A X} (o : Machine.op code obj X) (k : X -> program A) σ (Q : A -> state -> Prop) :
    (forall x, Machine.started o x = []) ->
    (finite σ -> exists x σ', opstep t o σ x σ') ->
    (forall x σ', finite σ -> opstep t o σ x σ' -> finite σ' /\ total (k x) σ' Q) ->
    total (Perform o k) σ Q.
  Proof.
    intros Hf Hsome Hall F. apply ends_perform; [exact (Hsome F) | exact Hf |].
    intros x σ' Hop. destruct (Hall x σ' F Hop) as [F' H]. exact (H F').
  Qed.

End Total.

(** ** With no others *)

Section NoOthers.

  Variable program_of : code -> val -> Machine.program code obj (Machine.res code obj).
  Variable t : tid.
  Context {lib : library}.

  (** The machine's states, with Scala's code and values. *)
  Abbreviation state := (Machine.state code obj).
  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** Results: what a call or a thread gives, an exception or a value. *)
  Abbreviation res := (Machine.res code obj).
  (** `ends` of this thread with no others. *)
  Abbreviation ends := (ends program_of t (others := no_others)).
  (** `total` of this thread with no others. *)
  Abbreviation total := (total program_of t (others := no_others)).

  (** The machine runs with the plain interpreter of the code and the library. *)
  Let I := Machine.plain program_of library_runs.

  (** A thread that has ended, alone: the machine reaches nothing but where it is. *)
  Lemma ended_only r σ (c : Machine.config I) :
    reaches I ([Ended t r], σ) c -> c = ([Ended t r], σ).
  Proof.
    intros R. apply reaches_from in R as [E | (c1 & M & _)]; [auto |].
    apply moves_alone in M as (e' & σ1 & started & Hstep & _). contradiction.
  Qed.

  (** Every run of the machine to the thread's end meets `Q`: what the thread gave, with the state it left. *)
  Lemma ends_all (p : program res) σ (Q : res -> state -> Prop) :
    ends p σ Q -> forall r σ', reaches I ([Running t p], σ) ([Ended t r], σ') -> Q r σ'.
  Proof.
    intros H. induction H as [| | | | c arg k σ Q Hs |]; [| | | | discriminate Hs |];
      intros r σ1 R; apply reaches_from in R as [E | (cfg & M & R)]; try discriminate;
      apply moves_alone in M as (e' & σ2 & started & Hstep & ->).
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). apply ended_stays in R as [-> ->]. assumption.
    - cbn in Hstep. destruct Hstep as [(x & Hop & -> & ->) | Hn].
      + rewrite (H0 x) in R. eauto.
      + destruct H as (x & σ' & Hop). exfalso. eapply not_named; [exact Hop | exact Hn].
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). eauto.
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). eauto.
    - apply named_step in Hstep as (p' & Hp & -> & -> & ->). rewrite H in Hp. injection Hp as <-. eauto.
  Qed.

  (** There is a run of the machine to the thread's end that meets `Q`. *)
  Lemma ends_some (p : program res) σ (Q : res -> state -> Prop) :
    ends p σ Q -> exists r σq, Q r σq /\ reaches I ([Running t p], σ) ([Ended t r], σq).
  Proof.
    intros H. induction H as [| | | | c arg k σ Q Hs |]; [| | | | discriminate Hs |].
    - exists a, σ. split; [assumption |]. eapply reaches_first; [| apply reaches_refl].
      apply (move I [] (Running t (Done a)) [] σ (Ended t a) σ []). cbn. auto.
    - destruct H as (x & σ' & Hop). destruct (H2 x σ' Hop) as (r & σq & HQ & R).
      exists r, σq. split; [assumption |]. eapply reaches_first; [| exact R].
      apply (move I [] (Running t (Perform o k)) [] σ (Running t (k x)) σ' []). cbn.
      left. exists x. rewrite (H0 x). auto.
    - destruct IHends as (r & σq & HQ & R). exists r, σq. split; [assumption |].
      eapply reaches_first; [| exact R].
      apply (move I [] (Running t (Loop body s k)) [] σ (Running t (unfold_loop body s k)) σ []).
      cbn. auto.
    - destruct IHends as (r & σq & HQ & R). exists r, σq. split; [assumption |].
      eapply reaches_first; [| exact R].
      apply (move I [] (Running t (Call c arg k)) [] σ
               (Running t (and_then (program_of c arg) k)) σ []).
      cbn. auto.
    - destruct IHends as (r & σq & HQ & R). exists r, σq. split; [assumption |].
      eapply reaches_first; [| exact R].
      apply (move I [] (Running t (Perform (ExtCall 0 label args) k)) [] σ (Running t (and_then p k)) σ []).
      cbn. right. exists p. rewrite H. auto.
  Qed.

  (** What the program is left to give, with the state: every run to there meets `Q`. *)
  Lemma ends_returns (p : program res) σ (Q : res -> state -> Prop) :
    ends p σ Q -> forall r σ',
    reaches I ([Running t p], σ) ([Running t (Done r)], σ') -> Q r σ'.
  Proof.
    intros H. induction H as [| | | | c arg k σ Q Hs |]; [| | | | discriminate Hs |];
      intros r σ1 R; apply reaches_from in R as [E | (cfg & M & R)]; try discriminate;
      try (apply moves_alone in M as (e' & σ2 & started & Hstep & ->)).
    - injection E as <- <-. assumption.
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). apply ended_only in R. discriminate.
    - cbn in Hstep. destruct Hstep as [(x & Hop & -> & ->) | Hn].
      + rewrite (H0 x) in R. eauto.
      + destruct H as (x & σ' & Hop). exfalso. eapply not_named; [exact Hop | exact Hn].
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). eauto.
    - cbn in Hstep. destruct Hstep as (-> & -> & ->). eauto.
    - apply named_step in Hstep as (p' & Hp & -> & -> & ->). rewrite H in Hp. injection Hp as <-. eauto.
  Qed.

  (** A call with no others: it ends as the code called, followed by the rest, does. *)
  Lemma total_call {A} c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
    total (and_then (program_of c arg) k) σ Q -> total (Call c arg k) σ Q.
  Proof. intros H F. apply ends_call; [reflexivity | exact (H F)]. Qed.

  (** A call of a definition from outside, named by its label: it ends as the library's program for it,
      followed by the rest, does. *)
  Lemma total_named {A} label args (k : res -> program A) p σ (Q : A -> state -> Prop) :
    library_runs label args = Some p -> total (and_then p k) σ Q -> total (Perform (ExtCall 0 label args) k) σ Q.
  Proof. intros Hp H F. eapply ends_named; [exact Hp | exact (H F)]. Qed.

End NoOthers.

(** ** A call among others *)

Section Apart.

  Variable program_of : code -> val -> Machine.program code obj (Machine.res code obj).
  Variable t : tid.
  Context {lib : library}.
  Context {others : interference}.

  (** The machine's states, with Scala's code and values. *)
  Abbreviation state := (Machine.state code obj).
  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** Results: what a call or a thread gives, an exception or a value. *)
  Abbreviation res := (Machine.res code obj).

  (** A call that is no step: run in place. *)
  Lemma total_inplace {A} c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
    steps c = false -> total program_of t (and_then (program_of c arg) k) σ Q ->
    total program_of t (Call c arg k) σ Q.
  Proof. intros Hs H F. apply ends_call; [exact Hs | exact (H F)]. Qed.

  (** A step, by what is proven of the call with no others: from the state the others leave, which has room,
      the call ends, what it does is what is guaranteed, and the program goes on from there. *)
  Lemma total_apart {A} c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
    steps c = true ->
    (forall σ1, finite σ -> rely σ σ1 ->
       finite σ1 /\
       total program_of t (others := no_others) (program_of c arg) σ1
         (fun r σ2 => guarantee σ σ1 σ2 /\ total program_of t (k r) σ2 Q)) ->
    total program_of t (Call c arg k) σ Q.
  Proof.
    intros Hs H F. eapply ends_apart; [exact Hs | |]; intros σ1 r σ2 Hb Hr;
      destruct (H σ1 F Hb) as [F1 Hc]; destruct (ends_returns _ _ _ _ _ (Hc F1) _ _ Hr) as [F2 [Hg Hk]].
    - exact Hg.
    - exact (Hk F2).
  Qed.

End Apart.
