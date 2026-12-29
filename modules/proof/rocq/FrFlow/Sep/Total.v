(** The logic of total correctness: a program run by one thread ends, and what it gives meets the postcondition.

    `twpP program_of t p Φ` (total weakest precondition of a program): from every state the logic has an
    account of (`jvm_interp`, `Sep/Wp.v`), the program `p` run by the thread `t` ends (`Total.ends`,
    `Rules/Total.v`, with no others), and what it gives meets `Φ`. A triple with the precondition `P` is the
    entailment `P ⊢ twpP program_of t p Φ`. What is owned is what `Sep/Wp.v` says is owned (`r ↦obj o`,
    `r ↦ext h`), so a function's triple names what the function touches, and what it does not touch is kept
    beside it (`twpP_frame`).

    - of any program: `twpP_done`, `twpP_then`, `twpP_wand`, `twpP_bupd`, `twpP_frame`, `twpP_call`,
      `twpP_loop`, `twpP_op`;
    - of each operation one thread alone uses, with the name of its rule in `Sep/Rules.v` after `twp_`. A rule
      here also shows that the operation takes a step, so there is none for an operation that may wait;
    - `twp_total`: a proof in the logic gives `Total.total` of the program from a state.

    The judgment is of a thread alone: it has no invariants, and a proof of it is not used in a proof about
    several threads (`wpP`). *)

From iris.algebra Require Import gmap.
From iris.proofmode Require Import proofmode.
From Stdlib Require Import Lia.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Rules.
From FrFlow.Scala Require Import Value.
From FrFlow.Rules Require Import Total.

(** ** The total judgment *)

Section total.
  Context `{!jvmGS code obj Σ}.
  Context (program_of : code → val → Machine.program code obj (Machine.res code obj)).
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  (** A state of the machine. *)
  Abbreviation state := (Machine.state code obj).
  (** A program of the machine. *)
  Abbreviation program := (Machine.program code obj).
  (** `Total.ends` of a thread with no others. *)
  Abbreviation ends t := (Rules.Total.ends program_of t (others := no_others)).

  (** What a program at a call of a definition from outside, which ends, was shown to do first: the library's
      program for the call, and then what follows it. Of any other operation it says nothing. *)
  Definition named_back {A X} t (o : Machine.op code obj X) σ (Q : A → state → Prop)
      : (X → program A) → Prop :=
    match o in Machine.op _ _ X return (X → program A) → Prop with
    | ExtCall 0 label args => λ k, ∀ p, library_runs label args = Some p → ends t (and_then p k) σ Q
    | _ => λ _, True
    end.

  (** `ends`, read backwards: what a program that ends was shown to do first. *)
  Lemma ends_back {A} t (p : program A) σ (Q : A → state → Prop) :
    ends t p σ Q →
    match p with
    | Done a => Q a σ
    | Perform o k => (∀ x σ', opstep t o σ x σ' → ends t (k x) σ' Q) ∧ named_back t o σ Q k
    | Loop body s k => ends t (unfold_loop body s k) σ Q
    | Call c arg k => ends t (and_then (program_of c arg) k) σ Q
    end.
  Proof.
    intros H. destruct H as [| X o k σ Q Hs Hf Hk | | | | label args k p σ Q Hp H]; try assumption.
    - split; [exact Hk |]. destruct o; try exact I. destruct r; [| exact I]. cbn.
      destruct Hs as (x & σ' & [H0 _]). destruct (H0 eq_refl).
    - discriminate.
    - split; [intros x σ' [H0 _]; destruct (H0 eq_refl) |]. cbn. intros p' Hp'. rewrite Hp in Hp'.
      injection Hp' as <-. exact H.
  Qed.

  (** What every postcondition the program ends meeting holds of: the results and states it can end with. *)
  Definition ends_with {A} t (p : program A) (σ : state) (a : A) (σ' : state) : Prop :=
    ∀ Q : A → state → Prop, ends t p σ Q → Q a σ'.

  (** A program that ends, ends with what it can end with. *)
  Lemma ends_exactly {A} t (p : program A) σ (Q : A → state → Prop) :
    ends t p σ Q → ends t p σ (ends_with t p σ).
  Proof.
    intros H. induction H as [| X o k σ Q Hs Hf Hk IH | | | c arg k σ Q Hs | label args k p σ Q Hp H IH];
      [| | | | discriminate Hs |].
    - apply ends_done. intros Q' H'. exact (ends_back _ _ _ _ H').
    - apply ends_perform; [assumption | assumption |]. intros x σ' Hop.
      eapply ends_wand; [exact (IH x σ' Hop) |]. intros a σ'' G Q' H'.
      apply G. exact (proj1 (ends_back _ _ _ _ H') x σ' Hop).
    - apply ends_loop. eapply ends_wand; [eassumption |]. intros a σ' G Q' H'.
      apply G. exact (ends_back _ _ _ _ H').
    - apply ends_call; [assumption |]. eapply ends_wand; [eassumption |]. intros a σ' G Q' H'.
      apply G. exact (ends_back _ _ _ _ H').
    - eapply ends_named; [exact Hp |]. eapply ends_wand; [exact IH |]. intros a σ' G Q' H'.
      apply G. exact (proj2 (ends_back _ _ _ _ H') p Hp).
  Qed.

  (** Total weakest precondition of a program: from any state the logic has an account of, the program ends,
      and the account is made good for each state it can end in, with `Φ` of what it gave. *)
  Definition twpP {A : Type} (t : tid) (p : program A) (Φ : A → iProp Σ) : iProp Σ :=
    ∀ σ, jvm_interp σ ==∗
      ∃ Q : A → state → Prop, ⌜ends t p σ Q⌝ ∗ ∀ a σ', ⌜Q a σ'⌝ ==∗ jvm_interp σ' ∗ Φ a.

  (** A program that is done gives its value. *)
  Lemma twpP_done {A} t (a : A) Φ : Φ a ⊢ twpP t (Done a) Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iModIntro. iExists (λ a' σ', a' = a ∧ σ' = σ).
    iSplit; [iPureIntro; apply ends_done; auto |]. iIntros (a' σ' [-> ->]). by iFrame.
  Qed.

  (** Consequence: a weaker postcondition. *)
  Lemma twpP_wand {A} t (p : program A) Φ Φ' : twpP t p Φ -∗ (∀ a, Φ a -∗ Φ' a) -∗ twpP t p Φ'.
  Proof.
    iIntros "H W" (σ) "Hσ". iMod ("H" with "Hσ") as (Q) "[%E H]". iModIntro. iExists Q. iSplit; [done |].
    iIntros (a σ' Ha). iMod ("H" $! a σ' with "[//]") as "[$ H]". iModIntro. by iApply "W".
  Qed.

  (** What is owned may be changed before the program. *)
  Lemma twpP_bupd {A} t (p : program A) Φ : (|==> twpP t p Φ) ⊢ twpP t p Φ.
  Proof. iIntros "H" (σ) "Hσ". iMod "H". by iApply "H". Qed.

  (** What is owned may be changed after the program. *)
  Lemma twpP_post_bupd {A} t (p : program A) Φ : twpP t p (λ a, |==> Φ a) ⊢ twpP t p Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iMod ("H" with "Hσ") as (Q) "[%E H]". iModIntro. iExists Q. iSplit; [done |].
    iIntros (a σ' Ha). iMod ("H" $! a σ' with "[//]") as "[$ H]". done.
  Qed.

  (** Frame: what the program is not given is still held after it. *)
  Lemma twpP_frame {A} t (p : program A) Φ R : R -∗ twpP t p Φ -∗ twpP t p (λ a, R ∗ Φ a).
  Proof. iIntros "R H". iApply (twpP_wand with "H"). iIntros (a) "$". done. Qed.

  (** One program after another. *)
  Lemma twpP_then {A B} t (p : program A) (f : A → program B) Φ :
    twpP t p (λ a, twpP t (f a) Φ) ⊢ twpP t (and_then p f) Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iMod ("H" with "Hσ") as (Q1) "[%E1 H]".
    iAssert (⌜∀ a σ1, Q1 a σ1 → ∃ Q2 : B → state → Prop, ends t (f a) σ1 Q2⌝)%I as %E2.
    { iIntros (a σ1 Ha). iMod ("H" $! a σ1 with "[//]") as "[Hσ1 Hf]".
      iMod ("Hf" with "Hσ1") as (Q2) "[%E _]". iPureIntro. eauto. }
    iModIntro. iExists (λ b σ2, ∃ a σ1, Q1 a σ1 ∧ ends_with t (f a) σ1 b σ2). iSplit.
    - iPureIntro. apply ends_then. eapply ends_wand; [exact E1 |]. intros a σ1 Ha.
      destruct (E2 a σ1 Ha) as [Q2 E]. eapply ends_wand; [exact (ends_exactly _ _ _ _ E) |]. eauto.
    - iIntros (b σ2 (a & σ1 & Ha & G)). iMod ("H" $! a σ1 with "[//]") as "[Hσ1 Hf]".
      iMod ("Hf" with "Hσ1") as (Q2) "[%E K]". iApply "K". iPureIntro. exact (G _ E).
  Qed.

  (** An operation that starts no thread: it takes a step, and the account is made good after each step it
      may take. *)
  Lemma twpP_op {X} t (o : Machine.op code obj X) Φ :
    (∀ σ, jvm_interp σ ==∗ ⌜(∃ x σ', opstep t o σ x σ') ∧ ∀ x, Machine.started o x = []⌝ ∗
       ∀ x σ', ⌜opstep t o σ x σ'⌝ ==∗ jvm_interp σ' ∗ Φ x)
    ⊢ twpP t (Perform o Done) Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iMod ("H" with "Hσ") as "[[%Hs %Hf] H]". iModIntro.
    iExists (λ x σ', opstep t o σ x σ'). iSplit; [| done].
    iPureIntro. apply ends_perform; [assumption | assumption |]. intros x σ' Hop. apply ends_done. assumption.
  Qed.

  (** A call with what follows it: the program of the closure, then the rest. *)
  Lemma twpP_call {A} t c arg (k : Machine.res code obj → program A) Φ :
    twpP t (and_then (program_of c arg) k) Φ ⊢ twpP t (Call c arg k) Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iMod ("H" with "Hσ") as (Q) "[%E H]". iModIntro. iExists Q. iSplit; [| done].
    iPureIntro. apply ends_call; [reflexivity | assumption].
  Qed.

  (** A loop with what follows it: one turn of it. *)
  Lemma twpP_loop {A S B} t (body : S → program (S + B)) s (k : B → program A) Φ :
    twpP t (unfold_loop body s k) Φ ⊢ twpP t (Loop body s k) Φ.
  Proof.
    iIntros "H" (σ) "Hσ". iMod ("H" with "Hσ") as (Q) "[%E H]". iModIntro. iExists Q. iSplit; [| done].
    iPureIntro. apply ends_loop. assumption.
  Qed.

  (** ** The state the logic has an account of has room *)

  (** A map of the logic has no place from some place on. *)
  Lemma map_bounded {B} (m : gmap nat B) : ∃ n : nat, ∀ r : nat, (n <= r)%nat → m !! r = None.
  Proof.
    induction m as [| i x m _ [n IH]] using map_ind; [by exists 0 |].
    exists (max n (S i)). intros r Hr. rewrite lookup_insert_ne; [apply IH | ]; lia.
  Qed.

  (** Interpretation, finite: a state the logic has an account of has finitely many threads and objects. *)
  Lemma interp_finite σ : jvm_interp σ -∗ ⌜finite σ⌝.
  Proof.
    iDestruct 1 as (mo me mt ms mz mn) "(_ & _ & _ & _ & _ & _ & _ & %H)". iPureIntro.
    destruct H as (Hmo & Hme & Hmt & _).
    destruct (map_bounded mo) as [no Ho], (map_bounded me) as [ne He], (map_bounded mt) as [nt Ht].
    exists (max no (max ne nt)). intros r Hr. split; [| split].
    - specialize (Ht r ltac:(lia)). rewrite Hmt in Ht. by destruct (s_th σ r).
    - rewrite -Hmo. apply Ho. lia.
    - rewrite -Hme. apply He. lia.
  Qed.

  (** ** The program's objects *)

  (** Total weakest precondition of a program: `twpP` with this `program_of`. *)
  Abbreviation twpp := twpP.

  (** A new object: at some place that held none, owned whole. *)
  Lemma twp_obj_new t cls fields Φ :
    (∀ r, r ↦obj (cls, fields) -∗ Φ (inr r)) ⊢ twpp t (Perform (ObjNew cls fields) Done) Φ.
  Proof.
    iIntros "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iDestruct (interp_finite with "Hσ") as %[n Hn].
    iModIntro. iSplit.
    { iPureIntro. split; [| done]. exists (inr n), (set_obj σ n (cls, fields)), n.
      split; [apply (Hn n); lia | done]. }
    iIntros (x σ' (r & Hr & -> & ->)).
    iMod (interp_obj_new _ r (cls, fields) with "Hσ") as "[$ Hr]"; [done |]. by iApply "HΦ".
  Qed.

  (** A field is read where no thread is writing it, with any part of the object. *)
  Lemma twp_obj_get t r name dq cls fields v Φ :
    field fields name = Some v → writer fields name = None →
    r ↦obj{dq} (cls, fields) -∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr v)) -∗
    twpp t (Perform (ObjGet r name) Done) Φ.
  Proof.
    iIntros (Hf Hw) "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_obj with "Hσ Hr") as %Ho. iModIntro. iSplit.
    { iPureIntro. split; [| done]. exists (inr v), σ. simpl. by rewrite Ho Hw Hf. }
    iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hw Hf in Hop. destruct Hop as [-> ->].
    iModIntro. iFrame "Hσ". by iApply "HΦ".
  Qed.

  (** The first step of a write of a field that is not volatile: the field is marked, by who holds the object
      whole. *)
  Lemma twp_obj_mark t r name cls fields Φ :
    writer fields name = None →
    r ↦obj (cls, fields) -∗ (r ↦obj (cls, with_field fields (writing name) (VTid t)) -∗ Φ (inr tt)) -∗
    twpp t (Perform (ObjMark r name) Done) Φ.
  Proof.
    iIntros (Hw) "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_obj with "Hσ Hr") as %Ho. iModIntro. iSplit.
    { iPureIntro. split; [| done]. eexists _, _. simpl. rewrite Ho Hw. done. }
    iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hw in Hop. destruct Hop as [-> ->].
    iMod (interp_obj_set _ _ _ (cls, with_field fields (writing name) (VTid t)) with "Hσ Hr") as "[$ Hr]".
    by iApply "HΦ".
  Qed.

  (** The value stored: the second step of a write, by the thread that marked the field; or the one step of a
      write of a field no thread has marked. *)
  Lemma twp_obj_set t r name v cls fields Φ :
    match writer fields name with Some u => u = t | None => True end →
    r ↦obj (cls, fields) -∗ (r ↦obj (cls, written fields name v) -∗ Φ (inr tt)) -∗
    twpp t (Perform (ObjSet r name v) Done) Φ.
  Proof.
    iIntros (Hw) "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_obj with "Hσ Hr") as %Ho.
    assert (∀ x σ', opstep t (ObjSet r name v) σ x σ' ↔
              x = inr tt ∧ σ' = set_obj σ r (cls, written fields name v)) as Hstep.
    { intros x σ'. simpl. rewrite Ho. destruct (writer fields name) as [u |]; [| done].
      subst u. by rewrite Nat.eqb_refl. }
    iModIntro. iSplit.
    { iPureIntro. split; [| done]. eexists _, _. by apply Hstep. }
    iIntros (x σ' [-> ->]%Hstep).
    iMod (interp_obj_set _ _ _ (cls, written fields name v) with "Hσ Hr") as "[$ Hr]". by iApply "HΦ".
  Qed.

  (** The class of an object is read with any part of it. *)
  Lemma twp_obj_class t r dq cls fields Φ :
    r ↦obj{dq} (cls, fields) -∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr cls)) -∗
    twpp t (Perform (ObjClass r) Done) Φ.
  Proof.
    iIntros "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_obj with "Hσ Hr") as %Ho. iModIntro. iSplit.
    { iPureIntro. split; [| done]. exists (inr cls), σ. simpl. by rewrite Ho. }
    iIntros (x σ' Hop). simpl in Hop. rewrite Ho in Hop. destruct Hop as [-> ->].
    iModIntro. iFrame "Hσ". by iApply "HΦ".
  Qed.

  (** What one thread at a time does: the value, where the object has it; the thread enters, holding the
      object whole, where no thread has; the thread that has entered a method's or a class's enters again.
      Where another thread has entered, the thread waits: there is no rule. *)
  Lemma twp_enter t r name what dq cls fields Φ :
    r ↦obj{dq} (cls, fields) -∗
    match field fields name, holder fields name with
    | Some v, _ => r ↦obj{dq} (cls, fields) -∗ Φ (inr (Some v))
    | None, None =>
        ⌜dq = DfracOwn 1⌝ ∗ (r ↦obj (cls, with_field fields (entered name) (VTid t)) -∗ Φ (inr None))
    | None, Some u =>
        match what with
        | OfMember => False
        | OfMethod => ⌜u = t⌝ ∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr None))
        | OfClass => ⌜u = t⌝ ∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr (Some VUnit)))
        end
    end -∗
    twpp t (Perform (Enter r name what) Done) Φ.
  Proof.
    iIntros "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_obj with "Hσ Hr") as %Ho.
    destruct (field fields name) as [v |] eqn:Hf; [| destruct (holder fields name) as [u |] eqn:Hh].
    - iModIntro. iSplit.
      { iPureIntro. split; [| done]. exists (inr (Some v)), σ. simpl. by rewrite Ho Hf. }
      iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hf in Hop. destruct Hop as [-> ->].
      iModIntro. iFrame "Hσ". by iApply "HΦ".
    - destruct what; [done | |]; iDestruct "HΦ" as "[-> HΦ]"; iModIntro; iSplit.
      + iPureIntro. split; [| done]. exists (inr None), σ. simpl. by rewrite Ho Hf Hh.
      + iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hf Hh in Hop. destruct Hop as (_ & -> & ->).
        iModIntro. iFrame "Hσ". by iApply "HΦ".
      + iPureIntro. split; [| done]. exists (inr (Some VUnit)), σ. simpl. by rewrite Ho Hf Hh.
      + iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hf Hh in Hop. destruct Hop as (_ & -> & ->).
        iModIntro. iFrame "Hσ". by iApply "HΦ".
    - iDestruct "HΦ" as "[-> HΦ]". iModIntro. iSplit.
      { iPureIntro. split; [| done]. eexists _, _. simpl. rewrite Ho Hf Hh. done. }
      iIntros (x σ' Hop). simpl in Hop. rewrite Ho Hf Hh in Hop. destruct Hop as [-> ->].
      iMod (interp_obj_set _ _ _ (cls, with_field fields (entered name) (VTid t)) with "Hσ Hr") as "[$ Hr]".
      by iApply "HΦ".
  Qed.

  (** ** An object of a class from outside: by its protocol *)

  (** A new object from outside: at some place that held none, owned whole. *)
  Lemma twp_ext_new t (p : Machine.protocol code obj) args s Φ :
    p_new p args = Some s →
    (∀ r, r ↦ext (Held p s) -∗ Φ (inr r)) ⊢ twpp t (Perform (ExtNew p args) Done) Φ.
  Proof.
    iIntros (Hnew) "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iDestruct (interp_finite with "Hσ") as %[n Hn].
    iModIntro. iSplit.
    { iPureIntro. split; [| done]. exists (inr (S n)), (set_ext σ (S n) (Held p s)). simpl. rewrite Hnew.
      exists (S n). split; [done |]. split; [apply (Hn (S n)); lia | done]. }
    iIntros (x σ' Hop). simpl in Hop. rewrite Hnew in Hop. destruct Hop as (r & Hne & Hr & -> & ->).
    iMod (interp_ext_new _ r (Held p s) with "Hσ") as "[$ Hr]"; [done | done |]. by iApply "HΦ".
  Qed.

  (** What a call of a method from outside gives without waiting: an answer, or the interrupt of a caller that
      was interrupted. *)
  Definition without_waiting {S : Type} (a : Machine.reply code obj S) : Prop :=
    match a with Gives _ _ | Interrupted => True | Waits | Unknown => False end.

  (** A method of an object from outside: for some choice of the class the call does not wait
      (`without_waiting`), and whatever the protocol says the call gives, for any choice, what follows has what
      it needs. *)
  Lemma twp_ext_call t r method args (p : Machine.protocol code obj) (s : p_state p) Φ :
    (∀ intr, ∃ choice, without_waiting (p_call p method t intr s args choice)) →
    r ↦ext (Held p s) -∗
    (∀ intr choice,
       match p_call p method t intr s args choice with
       | Gives y s' => r ↦ext (Held p s') -∗ Φ y
       | Waits | Interrupted => r ↦ext (Held p s) -∗ Φ (inl InterruptedException)
       | Unknown => False
       end) -∗
    twpp t (Perform (ExtCall r method args) Done) Φ.
  Proof.
    iIntros (Hanswers) "Hr HΦ". iApply twpP_op. iIntros (σ) "Hσ".
    iDestruct (interp_ext with "Hσ Hr") as %He. iDestruct (interp_no_zero with "Hσ") as %H0.
    assert (r ≠ 0) as Hr0 by (intros ->; by rewrite H0 in He).
    iModIntro. iSplit.
    { iPureIntro. split; [| done]. destruct (Hanswers (interrupted σ t)) as [choice Hc].
      simpl. rewrite He. destruct (p_call p method t (interrupted σ t) s args choice) as [y s' | | |] eqn:Hcall;
        try done; eexists _, _; (split; [exact Hr0 |]); exists choice; rewrite Hcall; done. }
    iIntros (x σ' Hop). simpl in Hop. destruct Hop as [_ Hop]. rewrite He in Hop. destruct Hop as (choice & Hop).
    iSpecialize ("HΦ" $! (interrupted σ t) choice).
    destruct (p_call p method t (interrupted σ t) s args choice) as [y s' | | |].
    - destruct Hop as [-> ->]. iMod (interp_ext_set _ _ _ (Held p s') with "Hσ Hr") as "[$ Hr]".
      by iApply "HΦ".
    - destruct Hop as (-> & _ & ->). iModIntro. iSplitL "Hσ"; [by iApply interp_clear |]. by iApply "HΦ".
    - destruct Hop as (-> & ->). iModIntro. iSplitL "Hσ"; [by iApply interp_clear |]. by iApply "HΦ".
    - done.
  Qed.

  (** ** Threads: the operations that always take a step *)

  (** The current thread: the thread that asks. *)
  Lemma twp_current_thread t Φ : Φ (inr t) ⊢ twpp t (Perform CurrentThread Done) Φ.
  Proof.
    iIntros "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iModIntro. iSplit.
    { iPureIntro. split; [| done]. by exists (inr t), σ. }
    iIntros (x σ' [-> ->]). iModIntro. iFrame.
  Qed.

  (** The caller's interrupt status, which the logic does not know: it is given and cleared. *)
  Lemma twp_thread_interrupted t Φ : (∀ b, Φ (inr b)) ⊢ twpp t (Perform ThreadInterrupted Done) Φ.
  Proof.
    iIntros "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iModIntro. iSplit.
    { iPureIntro. split; [| done]. by eexists _, _. }
    iIntros (x σ' [-> ->]). iModIntro. iSplitL "Hσ"; [by iApply interp_clear |]. iApply "HΦ".
  Qed.

  (** A hint to the scheduler: it returns, and leaves the state. *)
  Lemma twp_thread_yield t Φ : Φ (inr tt) ⊢ twpp t (Perform ThreadYield Done) Φ.
  Proof.
    iIntros "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iModIntro. iSplit.
    { iPureIntro. split; [| done]. by exists (inr tt), σ. }
    iIntros (x σ' [-> ->]). iModIntro. iFrame.
  Qed.

  (** The time: some number. *)
  Lemma twp_nano_time t Φ : (∀ z, Φ (inr z)) ⊢ twpp t (Perform NanoTime Done) Φ.
  Proof.
    iIntros "HΦ". iApply twpP_op. iIntros (σ) "Hσ". iModIntro. iSplit.
    { iPureIntro. split; [| done]. exists (inr 0%Z), σ, 0%Z. done. }
    iIntros (x σ' (z & -> & ->)). iModIntro. iFrame "Hσ". iApply "HΦ".
  Qed.

  (** A call of a definition from outside, named by its label: the library's program for it, and then what
      follows the call. *)
  Lemma twpP_named {A} t label args (k : Machine.res code obj → program A) p Φ :
    library_runs label args = Some p →
    twpP t (and_then p k) Φ ⊢ twpP t (Perform (ExtCall 0 label args) k) Φ.
  Proof.
    iIntros (Hp) "H". iIntros (σ) "Hσ". iMod ("H" with "Hσ") as (Q) "[%E H]". iModIntro. iExists Q.
    iSplit; [iPureIntro; eapply ends_named; [exact Hp | exact E] | done].
  Qed.

End total.

(** ** From a proof in the logic to the machine *)

(** The entries of a state's map below a place, as a map of the logic. *)
Fixpoint gathered {B : Type} (f : nat → option B) (n : nat) : gmap nat B :=
  match n with
  | 0 => ∅
  | S n => match f n with Some b => <[n := b]> (gathered f n) | None => gathered f n end
  end.

(** What is gathered below a place the map has nothing from is the map. *)
Lemma gathered_lookup {B} (f : nat → option B) (n r : nat) :
  (∀ r : nat, (n <= r)%nat → f r = None) → gathered f n !! r = f r.
Proof.
  intros Hn. assert (∀ m : nat, gathered f m !! r = if decide (r < m) then f r else None) as H.
  { induction m as [| m IH]; simpl; [done |]. destruct (f m) as [b |] eqn:Hm.
    - destruct (decide (r = m)) as [-> | Hne].
      + rewrite lookup_insert_eq. destruct (decide (m < S m)); [done | lia].
      + rewrite lookup_insert_ne; [| done]. rewrite IH. repeat destruct (decide _); try done; lia.
    - rewrite IH. repeat destruct (decide _); try done; try lia. assert (r = m) as -> by lia. done. }
  rewrite H. destruct (decide (r < n)); [done |]. symmetry. apply Hn. lia.
Qed.

Section soundness.
  Context (program_of : code → val → Machine.program code obj (Machine.res code obj)).
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  (** The mark the logic keeps of a thread that has ended. *)
  Definition ended_of (th : option (Machine.thread code)) : option unit :=
    match th with Some (Thread _ TTerminated _) => Some tt | _ => None end.

  (** Total weakest precondition, total: a proof in the logic of a program, from ownership of every object,
      object from outside and thread of a state, gives that the program ends from that state (`Total.total`),
      meeting any `Q` that the logic's account of the state it ends in gives. The state has not gone wrong and
      has no object from outside at the place 0, as every state the logic has an account of. *)
  Theorem twp_total Σ `{!jvmGpreS code obj Σ} {A} (t : tid) (p : Machine.program code obj A)
      (σ : Machine.state code obj) (Q : A → Machine.state code obj → Prop) :
    s_wrong σ = None → s_ext σ 0 = None →
    (∀ `{!jvmGS code obj Σ} (objects : gmap nat (Machine.object code obj))
        (outside : gmap nat (Machine.held code obj)) (threads : gmap tid (code * tstatus)),
       (∀ r, objects !! r = s_obj σ r) → (∀ r, outside !! r = s_ext σ r) →
       (∀ u, threads !! u = status_of (s_th σ u)) →
       ⊢ ([∗ map] r ↦ o ∈ objects, r ↦obj o) -∗ ([∗ map] r ↦ h ∈ outside, r ↦ext h) -∗
         ([∗ map] u ↦ cs ∈ threads, thread_is u cs.1 cs.2) -∗
         twpP program_of t p (λ a, ∀ σ', jvm_interp σ' -∗ ⌜Q a σ'⌝)) →
    total program_of t p σ Q.
  Proof.
    intros Hwrong Hzero Hwp [n Hn].
    apply (pure_soundness (PROP := iProp Σ)). apply (fupd_soundness HasLc 0 ⊤ ⊤ _). iIntros (Hinv) "_".
    set (mo := gathered (s_obj σ) n). set (me := gathered (s_ext σ) n).
    set (mt := gathered (λ u, status_of (s_th σ u)) n). set (mz := gathered (λ u, ended_of (s_th σ u)) n).
    assert (∀ r, mo !! r = s_obj σ r) as Hmo by (intros r; apply gathered_lookup; intros; by apply Hn).
    assert (∀ r, me !! r = s_ext σ r) as Hme by (intros r; apply gathered_lookup; intros; by apply Hn).
    assert (∀ u, mt !! u = status_of (s_th σ u)) as Hmt.
    { intros u. apply (gathered_lookup (λ u, status_of (s_th σ u))). intros r Hr. by rewrite (proj1 (Hn r Hr)). }
    assert (∀ u, mz !! u = ended_of (s_th σ u)) as Hmz.
    { intros u. apply (gathered_lookup (λ u, ended_of (s_th σ u))). intros r Hr. by rewrite (proj1 (Hn r Hr)). }
    iMod (ghost_map_alloc mo) as (γo) "[Ho Hobjs]".
    iMod (ghost_map_alloc me) as (γe) "[He Hexts]".
    iMod (ghost_map_alloc mt) as (γt) "[Ht Hths]".
    iMod (ghost_map_alloc_empty (K:=tid) (V:=unit)) as (γs) "Hs".
    iMod (ghost_map_alloc mz) as (γz) "[Hz Hzs]".
    iAssert (|==> [∗ map] u ↦ _ ∈ mz, ghost_map_elem γz u DfracDiscarded ())%I with "[Hzs]" as ">#Hended".
    { iApply big_sepM_bupd. iApply (big_sepM_impl with "Hzs").
      iIntros "!>" (u [] _) "H". by iApply ghost_map_elem_persist. }
    iMod (ghost_map_alloc_empty (K:=tid) (V:=unit)) as (γn) "Hnew".
    set (G := JvmGS code obj Σ Hinv _ _ _ _ γo γe γt γs γz γn).
    iDestruct (Hwp G mo me mt Hmo Hme Hmt with "[Hobjs] [Hexts] [Hths]") as "H".
    { iApply (big_sepM_impl with "Hobjs"). by iIntros "!>" (r o _) "H". }
    { iApply (big_sepM_impl with "Hexts"). by iIntros "!>" (r h _) "H". }
    { iApply (big_sepM_impl with "Hths"). by iIntros "!>" (u [c s] _) "H". }
    iMod ("H" $! σ with "[Ho He Ht Hs Hz Hnew]") as (Q0) "[%E H]".
    { iExists mo, me, mt, ∅, mz, ∅. iFrame. iSplit; [done |]. iPureIntro.
      split; [exact Hmo |]. split; [exact Hme |]. split; [exact Hmt |].
      split; [by intros u [? ?] |]. split; [| split; [exact Hwrong |]; split; [by intros u [? ?] | exact Hzero]].
      intros u. rewrite Hmz. unfold over, ended_of. destruct (s_th σ u) as [[c [] i] |]; split; try done;
        try (by intros [? ?]); by eexists. }
    iAssert (⌜∀ a σ', Q0 a σ' → finite σ' ∧ Q a σ'⌝)%I as %HQ.
    { iIntros (a σ' Ha). iMod ("H" $! a σ' with "[//]") as "[Hσ' HΦ]".
      iDestruct (interp_finite with "Hσ'") as %F. iDestruct ("HΦ" with "Hσ'") as %HQa. done. }
    iModIntro. iPureIntro. eapply ends_wand; [exact E | exact HQ].
  Qed.

End soundness.
