(** A logic for programs of the machine, in Iris.

    What the logic knows of the machine's state (`jvm_interp`): each object of the program and each object of a
    class from outside is owned (`r ↦obj o`, `r ↦ext h`), by a thread or by an invariant several share; a thread
    made and not started is owned by whoever may start it, a running thread owns itself; that a thread was
    started, and that it has ended, are facts that stay (`started u`, `ended u`); and the state has not gone
    wrong.

    `wpP t p E Φ`: thread `t` running the program `p` keeps every invariant, does not go wrong, and if `p` ends
    with `a` then `Φ a` holds. It says nothing of whether `p` ends. It is Iris's weakest precondition of the
    thread, said of a part of its program by what the rest may assume. *)

From Stdlib Require Import FunctionalExtensionality.
From iris.algebra Require Import gmap.
From iris.bi.lib Require Import fractional.
From iris.base_logic.lib Require Export ghost_map invariants.
From iris.program_logic Require Export weakestpre.
From iris.program_logic Require Import lifting.
From iris.proofmode Require Import proofmode.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Lang.

(** ** Programs *)

Section program.
  Context {Op : Type → Type} {code V R : Type}.

  (** A program, and then only its result given, is the program. *)
  Lemma and_then_done {A} (p : prog Op code V R A) : and_then p Done = p.
  Proof.
    induction p as [a | X o k IH | S B body IHb s k IH | c arg k IH]; simpl; [done | | |];
      f_equal; apply functional_extensionality; done.
  Qed.

  (** One turn of a loop that nothing follows, and then `k`, is one turn of the loop that `k` follows. *)
  Lemma unfold_loop_then {S B C} (body : S → prog Op code V R (S + B)) s (k : B → prog Op code V R C) :
    and_then (unfold_loop body s Done) k = unfold_loop body s k.
  Proof.
    unfold unfold_loop. rewrite and_then_assoc. f_equal. apply functional_extensionality. by intros [s' | b].
  Qed.
End program.

(** ** What the logic owns *)

Class jvmGpreS (code obj : Type) (Σ : gFunctors) := JvmGpreS {
  #[global] jvm_pre_inv :: invGpreS Σ;
  #[global] jvm_pre_obj :: ghost_mapG Σ nat (Machine.object code obj);
  #[global] jvm_pre_ext :: ghost_mapG Σ nat (Machine.held code obj);
  #[global] jvm_pre_th :: ghost_mapG Σ tid (code * tstatus);
  #[global] jvm_pre_set :: ghost_mapG Σ tid unit }.

(** JVM ghost state: what the logic has during a run: invariants, the maps, and the name of each map: the
    program's objects, the objects from outside, the threads' lives, and the threads started, ended and made. *)
Class jvmGS (code obj : Type) (Σ : gFunctors) := JvmGS {
  #[global] jvm_inv :: invGS Σ;
  #[global] jvm_objG :: ghost_mapG Σ nat (Machine.object code obj);
  #[global] jvm_extG :: ghost_mapG Σ nat (Machine.held code obj);
  #[global] jvm_thG :: ghost_mapG Σ tid (code * tstatus);
  #[global] jvm_setG :: ghost_mapG Σ tid unit;
  jvm_obj : gname;
  jvm_ext : gname;
  jvm_th : gname;
  jvm_started : gname;
  jvm_ended : gname;
  jvm_new : gname }.

(** An object of the program at `r`, and one of a class from outside: who owns it may change it; a part of it
    (`{dq}`) lets it be read; `□` is a part that is everyone's for good, of an object that no longer changes. *)
Definition obj_at `{!jvmGS code obj Σ} (r : nat) (dq : dfrac) (o : Machine.object code obj) : iProp Σ :=
  ghost_map_elem jvm_obj r dq o.
(** External at: the part `dq` of the object of a class from outside at `r`, with its protocol and its state. *)
Definition ext_at `{!jvmGS code obj Σ} (r : nat) (dq : dfrac) (h : Machine.held code obj) : iProp Σ :=
  ghost_map_elem jvm_ext r dq h.

(** `r ↦obj{dq} o`: the part `dq` of the object `o` of the program at `r`; the whole of it, where no part is said. *)
Notation "r ↦obj dq o" := (obj_at r dq o)
  (at level 20, dq custom dfrac at level 1, format "r  ↦obj dq  o") : bi_scope.
(** `r ↦ext{dq} h`: the same, of the object `h` of a class from outside at `r`. *)
Notation "r ↦ext dq h" := (ext_at r dq h)
  (at level 20, dq custom dfrac at level 1, format "r  ↦ext dq  h") : bi_scope.

Section owned.
  Context `{!jvmGS code obj Σ}.
  (** Object at, timeless: a part of an object held after a step is held now. *)
  Global Instance obj_at_timeless r dq o : Timeless (r ↦obj{dq} o).
  Proof. apply _. Qed.
  (** Object at, persistent: the part of an object that is everyone's is kept by who uses it. *)
  Global Instance obj_at_persistent r o : Persistent (r ↦obj□ o).
  Proof. apply _. Qed.
  (** External at, timeless: a part of an object from outside held after a step is held now. *)
  Global Instance ext_at_timeless r dq h : Timeless (r ↦ext{dq} h).
  Proof. apply _. Qed.
  (** External at, persistent: the part of an object from outside that is everyone's is kept by who uses it. *)
  Global Instance ext_at_persistent r h : Persistent (r ↦ext□ h).
  Proof. apply _. Qed.

  (** Object at, persist: who holds a part of an object may make it everyone's for good. *)
  Lemma obj_at_persist r dq o : r ↦obj{dq} o ==∗ r ↦obj□ o.
  Proof. apply ghost_map_elem_persist. Qed.
  (** Object at, agree: two parts held of one place are of the same object. *)
  Lemma obj_at_agree r dq1 dq2 o1 o2 : r ↦obj{dq1} o1 -∗ r ↦obj{dq2} o2 -∗ ⌜o1 = o2⌝.
  Proof. apply ghost_map_elem_agree. Qed.
  (** External at, agree: two parts held of one place are of the same object from outside. *)
  Lemma ext_at_agree r dq1 dq2 h1 h2 : r ↦ext{dq1} h1 -∗ r ↦ext{dq2} h2 -∗ ⌜h1 = h2⌝.
  Proof. apply ghost_map_elem_agree. Qed.
  (** An object held in two halves: each lets it be read, the two together written. *)
  Lemma obj_at_halve r o : r ↦obj o ⊣⊢ r ↦obj{#1/2} o ∗ r ↦obj{#1/2} o.
  Proof. rewrite /obj_at. apply: fractional_half. Qed.
  (** What two hold of one object is no more than the whole of it. *)
  Lemma obj_at_valid r dq1 dq2 o1 o2 : r ↦obj{dq1} o1 -∗ r ↦obj{dq2} o2 -∗ ⌜✓ (dq1 ⋅ dq2) ∧ o1 = o2⌝.
  Proof. apply ghost_map_elem_valid_2. Qed.

  (** Who owns an object from outside whole is alone in it. *)
  Lemma ext_at_once r h1 h2 : r ↦ext h1 -∗ r ↦ext h2 -∗ False.
  Proof. iIntros "H1 H2". iDestruct (ghost_map_elem_valid_2 with "H1 H2") as %[Hv _]. done. Qed.
End owned.

Section logic.
  Context {code obj : Type} `{!jvmGS code obj Σ}.
  Context (program_of : code → Machine.val code obj → Machine.program code obj (Machine.res code obj)).
  Context (named : String.string → list (Machine.val code obj) →
    option (Machine.program code obj (Machine.res code obj))).

  (** Machine value: a value of the machine. *)
  Abbreviation mval := (Machine.val code obj).
  (** Machine state: the state of the machine. *)
  Abbreviation mstate := (Machine.state code obj).
  (** A program of the machine. *)
  Abbreviation program := (Machine.program code obj).
  (** Machine result: what a call gives, an exception thrown or a value. *)
  Abbreviation mres := (Machine.res code obj).
  (** A thread of the machine, running or ended. *)
  Abbreviation thread := (running code obj).

  (** A thread, with what it runs and where it is in its life: who holds it may move it on. *)
  Definition thread_is (u : tid) (c : code) (s : tstatus) : iProp Σ :=
    ghost_map_elem jvm_th u (DfracOwn 1) (c, s).
  (** The thread was made: there is one of this for each thread, given to who made it. *)
  Definition made (u : tid) : iProp Σ := ghost_map_elem jvm_new u (DfracOwn 1) ().
  (** The thread was started. *)
  Definition started (u : tid) : iProp Σ := ghost_map_elem jvm_started u DfracDiscarded ().
  (** The thread has ended. *)
  Definition ended (u : tid) : iProp Σ := ghost_map_elem jvm_ended u DfracDiscarded ().

  (** That a thread was started is a fact that stays. *)
  Global Instance started_persistent u : Persistent (started u).
  Proof. apply _. Qed.
  (** That a thread has ended is a fact that stays. *)
  Global Instance ended_persistent u : Persistent (ended u).
  Proof. apply _. Qed.
  (** That a thread was started, known after a step, is known now. *)
  Global Instance started_timeless u : Timeless (started u).
  Proof. apply _. Qed.
  (** That a thread has ended, known after a step, is known now. *)
  Global Instance ended_timeless u : Timeless (ended u).
  Proof. apply _. Qed.

  (** That a thread was made, held after a step, is held now. *)
  Global Instance made_timeless u : Timeless (made u).
  Proof. apply _. Qed.

  (** A thread is made once. *)
  Lemma made_once u : made u -∗ made u -∗ False.
  Proof. iIntros "H1 H2". iDestruct (ghost_map_elem_valid_2 with "H1 H2") as %[Hv _]. done. Qed.

  (** What the logic keeps of a thread of the state: what it runs and where it is in its life. *)
  Definition status_of (th : option (Machine.thread code)) : option (code * tstatus) :=
    match th with Some th => Some (t_code th, t_status th) | None => None end.

  (** The state has the thread as started or ended. *)
  Definition begun (σ : mstate) (u : tid) : Prop :=
    match s_th σ u with Some (Thread _ TNew _) | None => False | _ => True end.
  (** The state has the thread as ended. *)
  Definition over (σ : mstate) (u : tid) : Prop :=
    match s_th σ u with Some (Thread _ TTerminated _) => True | _ => False end.

  (** JVM interpretation: the logic's account of a state. Its maps are the state's objects, objects from outside
      and threads; a thread it has as started, ended or made is so in the state; the state has not gone wrong. *)
  Definition jvm_interp (σ : mstate) : iProp Σ :=
    ∃ (mo : gmap nat (Machine.object code obj)) (me : gmap nat (Machine.held code obj))
      (mt : gmap tid (code * tstatus)) (ms mz mn : gmap tid unit),
      ghost_map_auth jvm_obj (DfracOwn 1) mo ∗ ghost_map_auth jvm_ext (DfracOwn 1) me ∗
      ghost_map_auth jvm_th (DfracOwn 1) mt ∗
      ghost_map_auth jvm_started (DfracOwn 1) ms ∗ ghost_map_auth jvm_ended (DfracOwn 1) mz ∗
      ghost_map_auth jvm_new (DfracOwn 1) mn ∗
      ([∗ map] u ↦ _ ∈ mz, ended u) ∗
      ⌜(∀ r, mo !! r = s_obj σ r) ∧ (∀ r, me !! r = s_ext σ r) ∧
       (∀ u, mt !! u = status_of (s_th σ u)) ∧
       (∀ u, is_Some (ms !! u) → begun σ u) ∧ (∀ u, is_Some (mz !! u) ↔ over σ u) ∧ s_wrong σ = None ∧
       (∀ u, is_Some (mn !! u) → s_th σ u ≠ None) ∧ s_ext σ 0 = None⌝.

  (** Iris's weakest precondition, of this machine with this account of its state. It is no instance outside
      a section that fixes `program_of`: there it is declared for that `program_of`. *)
  Local Instance jvm_irisGS : irisGS (jvm program_of named) Σ := {
    iris_invGS := jvm_inv;
    state_interp σ _ _ _ := jvm_interp σ;
    fork_post _ := True%I;
    num_laters_per_step _ := 0;
    state_interp_mono _ _ _ _ := fupd_intro _ _ }.

  (** ** A program of a thread *)

  Definition wpP {A : Type} (t : tid) (p : program A) (E : coPset) (Φ : A → iProp Σ) : iProp Σ :=
    ∀ (k : A → program mres) (Ψ : final → iProp Σ),
      (∀ a, Φ a -∗ WP (Running t (k a) : thread) @ MaybeStuck; E {{ Ψ }}) -∗
      WP (Running t (and_then p k) : thread) @ MaybeStuck; E {{ Ψ }}.

  (** Weakest precondition of a program, done: a program that only gives `a` needs what must hold of `a`. *)
  Lemma wpP_done {A} t (a : A) E Φ : Φ a ⊢ wpP t (Done a) E Φ.
  Proof. iIntros "H" (k Ψ) "K". by iApply "K". Qed.

  (** Weakest precondition of a program, then: one program and then another need the first, with what the second
      needs holding of what the first gives. *)
  Lemma wpP_then {A B} t (p : program A) (f : A → program B) E Φ :
    wpP t p E (λ a, wpP t (f a) E Φ) ⊢ wpP t (and_then p f) E Φ.
  Proof.
    iIntros "H" (k Ψ) "K". rewrite and_then_assoc. iApply "H". iIntros (a) "Hf". by iApply "Hf".
  Qed.

  (** Weakest precondition of a program, wand: what holds of the result may be replaced by what follows from it. *)
  Lemma wpP_wand {A} t (p : program A) E Φ Φ' :
    wpP t p E Φ -∗ (∀ a, Φ a -∗ Φ' a) -∗ wpP t p E Φ'.
  Proof. iIntros "H W" (k Ψ) "K". iApply "H". iIntros (a) "Ha". iApply "K". by iApply "W". Qed.

  (** Weakest precondition of a program, update: before the program, what the logic owns may be updated, with
      invariants opened and closed again. *)
  Lemma wpP_fupd {A} t (p : program A) E Φ : (|={E}=> wpP t p E Φ) ⊢ wpP t p E Φ.
  Proof. iIntros "H" (k Ψ) "K". iMod "H". by iApply "H". Qed.

  (** Weakest precondition of a program, update after: the same after the program, to have what holds of its
      result. *)
  Lemma wpP_post_fupd {A} t (p : program A) E Φ : wpP t p E (λ a, |={E}=> Φ a) ⊢ wpP t p E Φ.
  Proof. iIntros "H" (k Ψ) "K". iApply "H". iIntros (a) ">Ha". by iApply "K". Qed.

  (** Weakest precondition of a program, frame: what the program is not given is still held after it. *)
  Lemma wpP_frame {A} t (p : program A) E Φ R : R -∗ wpP t p E Φ -∗ wpP t p E (λ a, R ∗ Φ a).
  Proof. iIntros "R H". iApply (wpP_wand with "H"). iIntros (a) "$". done. Qed.

  (** A step that touches no state: one turn of a loop, a call of a closure. Each gives a later. *)
  Lemma wp_pure_step t (p p' : program mres) E Ψ :
    (∀ σ e' σ' started, Machine.step (Machine.plain program_of named) (Running t p) σ e' σ' started →
       e' = Running t p' ∧ σ' = σ ∧ started = []) →
    ▷ WP (Running t p' : thread) @ MaybeStuck; E {{ Ψ }} ⊢ WP (Running t p : thread) @ MaybeStuck; E {{ Ψ }}.
  Proof.
    iIntros (Hstep) "H". iApply wp_lift_step; [done |].
    iIntros (σ ns κs nt) "Hσ". iApply fupd_mask_intro; [set_solver |]. iIntros "Hclose".
    iSplit; [done |]. iIntros "!>" (e2 σ2 efs κ κs' -> [_ Hs]) "_".
    destruct (Hstep _ _ _ _ Hs) as (-> & -> & ->). iMod "Hclose" as "_". iModIntro. simpl. iFrame.
  Qed.

  (** Weakest precondition of a program, call: a call of a closure is one step, then the program of the closure. *)
  Lemma wpP_call t c arg E Φ : ▷ wpP t (program_of c arg) E Φ ⊢ wpP t (Call c arg Done) E Φ.
  Proof.
    iIntros "H" (k Ψ) "K". simpl. iApply wp_pure_step; [intros ???? Hs; cbn in Hs; by destruct Hs as (-> & -> & ->) |].
    iNext. iApply "H". done.
  Qed.

  (** Weakest precondition of a program, loop: a loop is one step, then one turn of it. *)
  Lemma wpP_loop {S B} t (body : S → program (S + B)) s E Φ :
    ▷ wpP t (unfold_loop body s Done) E Φ ⊢ wpP t (Loop body s Done) E Φ.
  Proof.
    iIntros "H" (k Ψ) "K".
    iApply (wp_pure_step t _ (unfold_loop body s k)); [by intros ???? (-> & -> & ->) |].
    iNext. rewrite -(unfold_loop_then body s k). by iApply "H".
  Qed.

  (** The same, of a call and of a loop with what follows them. *)
  Lemma wpP_call_then {A} t c arg (k : mres → program A) E Φ :
    ▷ wpP t (and_then (program_of c arg) k) E Φ ⊢ wpP t (Call c arg k) E Φ.
  Proof.
    iIntros "H" (k' Ψ) "K". simpl.
    iApply wp_pure_step; [intros ???? Hs; cbn in Hs; by destruct Hs as (-> & -> & ->) |].
    iNext. rewrite -and_then_assoc. by iApply "H".
  Qed.

  (** Weakest precondition of a program, loop then: a loop with what follows it is one step, then one turn of it
      with what follows it. *)
  Lemma wpP_loop_then {S B A} t (body : S → program (S + B)) s (k : B → program A) E Φ :
    ▷ wpP t (unfold_loop body s k) E Φ ⊢ wpP t (Loop body s k) E Φ.
  Proof.
    iIntros "H" (k' Ψ) "K". simpl.
    iApply (wp_pure_step t _ (unfold_loop body s (λ b, and_then (k b) k'))); [by intros ???? (-> & -> & ->) |].
    iNext. iSpecialize ("H" $! k' Ψ with "K").
    replace (unfold_loop body s (λ b, and_then (k b) k')) with (and_then (unfold_loop body s k) k'); [done |].
    unfold unfold_loop. rewrite and_then_assoc. f_equal. apply functional_extensionality. by intros [s' | b].
  Qed.

  (** An operation that is no call named by its label alone. *)
  Definition unnamed {X} (o : Machine.op code obj X) : Prop :=
    match o with ExtCall 0 _ _ => False | _ => True end.

  (** Such an operation runs no program the interpreter has for a label. *)
  Lemma unnamed_runs {X} t (o : Machine.op code obj X) (k : X → program mres) e' σ σ' started :
    unnamed o → ¬ runs_named (Machine.plain program_of named) t o k e' σ σ' started.
  Proof. destruct o; simpl; try tauto. destruct r; simpl; tauto. Qed.

  (** An operation: whatever the machine lets it do, the logic's account of the state is made good again, each
      thread it started is given what it needs, and what follows has what it needs. That the operation is no
      call named by its label alone may be shown from the state. *)
  Lemma wpP_op_in {X} t (o : Machine.op code obj X) E Φ :
    (∀ σ, jvm_interp σ ={E,∅}=∗ ⌜unnamed o⌝ ∗ ▷ ∀ x σ', ⌜opstep t o σ x σ'⌝ ={∅,E}=∗
       jvm_interp σ' ∗ ([∗ list] e ∈ Machine.started o x, WP (e : thread) @ MaybeStuck; ⊤ {{ _, True }}) ∗
       Φ x)
    ⊢ wpP t (Perform o Done) E Φ.
  Proof.
    iIntros "H". iIntros (k Ψ) "K". simpl. iApply wp_lift_step; [done |].
    iIntros (σ ns κs nt) "Hσ". iMod ("H" with "Hσ") as "[%Hun H]". iModIntro.
    iSplit; [done |]. iIntros "!>" (e2 σ2 efs κ κs' -> [_ Hstep]) "_".
    destruct Hstep as [(x & Hop & -> & ->) | Hnamed]; [| by destruct (unnamed_runs _ _ _ _ _ _ _ Hun Hnamed)].
    iMod ("H" $! x σ2 with "[//]") as "($ & $ & HΦ)". iModIntro. by iApply "K".
  Qed.

  (** Weakest precondition of a program, operation: the same, of an operation that is seen, with no state, to be
      no call named by its label alone. *)
  Lemma wpP_op {X} t (o : Machine.op code obj X) E Φ :
    unnamed o →
    (∀ σ, jvm_interp σ ={E,∅}=∗ ▷ ∀ x σ', ⌜opstep t o σ x σ'⌝ ={∅,E}=∗
       jvm_interp σ' ∗ ([∗ list] e ∈ Machine.started o x, WP (e : thread) @ MaybeStuck; ⊤ {{ _, True }}) ∗
       Φ x)
    ⊢ wpP t (Perform o Done) E Φ.
  Proof.
    iIntros (Hun) "H". iApply wpP_op_in. iIntros (σ) "Hσ". iMod ("H" with "Hσ") as "H". iModIntro.
    iSplit; [done |]. done.
  Qed.

  (** A call named by its label alone: the program the interpreter has for the label. *)
  Lemma wpP_named t label args (p : program mres) E Φ :
    named label args = Some p → ▷ wpP t p E Φ ⊢ wpP t (Perform (ExtCall 0 label args) Done) E Φ.
  Proof.
    iIntros (Hp) "H". iIntros (k Ψ) "K". simpl. iApply wp_lift_step; [done |].
    iIntros (σ ns κs nt) "Hσ". iAssert ⌜s_ext σ 0 = None⌝%I as %Hfree.
    { iDestruct "Hσ" as (mo me mt ms mz mn) "(_ & _ & _ & _ & _ & _ & _ & %H)". iPureIntro. tauto. }
    iApply fupd_mask_intro; [set_solver |]. iIntros "Hclose".
    iSplit; [done |]. iIntros "!>" (e2 σ2 efs κ κs' -> [_ Hstep]) "_".
    destruct Hstep as [(x & Hop & -> & ->) | (p' & Hp' & -> & ->)].
    - simpl in Hop. rewrite Hfree in Hop. by destruct Hop as [[] _].
    - simpl in Hp'. rewrite Hp in Hp'. injection Hp' as <- <-. iMod "Hclose" as "_". iModIntro. simpl. iFrame.
      iSplitL; [iApply ("H" with "K") | done].
  Qed.

End logic.
