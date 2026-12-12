(** The proofs of `docs/SEP-TUTORIAL.md`, in the logic of `FrFlow/Sep`, of statements read from the sample
    classes (`Samples.v`, the statements `AnfSuite` keeps). *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import String List ZArith Lia.
From FrFlow.Jvm Require Import Prog Machine.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf.
From FrFlow.Sep Require Import Code.
Require Import Samples.Functions.
Import ListNotations.
Open Scope string_scope.

Section tutorial.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list Value.val → option (Machine.program code obj (Machine.res code obj))).
  Notation wpc := (wpP (Conforms.run known) named).

  (** ** 1. Code that only computes

      ```scala
      def larger(a: Int, b: Int): Int = if a > b then a else b
      ``` *)
  Lemma larger_is_max t (a b : Z) :
    ⊢ wpc t (Anf.enter T None [] [vint a; vint b] m_Numbers_larger_34) ⊤
        (λ o, ⌜o = Ok (vint (Z.max a b))⌝).
  Proof.
    iStartProof.
    wpc_steps. wpc_op.
    destruct (a >? b)%Z eqn:Hgt.
    - wpc_steps. iApply wpP_done. iPureIntro.
      apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
    - wpc_steps. iApply wpP_done. iPureIntro.
      rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
  Qed.

  (** ** 2. A field read

      ```scala
      def total: Int = balance
      ```

      A read needs a share of the object, of any size, and gives it back. *)
  Lemma total_reads t r cls fields dq (n : Z) :
    field fields "balance" = Some (vint n) → writer fields "balance" = None →
    r ↦obj{dq} (cls, fields) -∗
    wpc t (Anf.enter T (Some (vref cls r)) [] [] m_Account_total_4) ⊤
      (λ o, ⌜o = Ok (vint n)⌝ ∗ r ↦obj{dq} (cls, fields)).
  Proof.
    iIntros (Hf Hw) "Hr".
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists dq, cls, fields, (vint n). iFrame "Hr".
    iSplit; [done |]. iIntros "!> Hr !>". cbn [and_then].
    iApply wpP_done. by iFrame "Hr".
  Qed.

  (** ** 3. A loop

      ```scala
      def countUp(n: Int): Int =
        var i = 0
        while i < n do i = i + 1
        i
      ```

      An `Int` that stays in range is the number it is (`Value.wrap_small`). What holds at the head of the
      loop, at every turn: the variable holds some `i` from 0 to `n`. *)
  Lemma countUp_counts t (n : Z) :
    (0 <= n < 2147483648)%Z →
    ⊢ wpc t (Anf.enter T None [] [vint n] m_Numbers_countUp_35) ⊤
        (λ o, ⌜o = Ok (vint n)⌝).
  Proof.
    intros Hn. iStartProof.
    (* var i = 0: an object with one field, owned *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_new. iIntros "!>" (ri) "Hi". cbn [and_then].
    (* to the head of the loop, and what holds there *)
    wpc_steps.
    iAssert (∃ i : Z, ⌜(0 <= i <= n)%Z⌝ ∗ ri ↦obj ("<var>:scala.Int", [("value", vint i)]))%I
      with "[Hi]" as (i) "[%Hi Hi]".
    { iExists 0%Z. iFrame "Hi". iPureIntro. lia. }
    iLöb as "IH" forall (i Hi).
    (* a turn of the loop; the test: i < n *)
    iApply wpc_turn. iNext.
    wpc_steps. wpc_op. wpc_var.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint i). iFrame "Hi".
    iSplit; [done |]. iIntros "!> Hi !>". cbn [and_then].
    wpc_steps. wpc_op.
    destruct (i <? n)%Z eqn:Hlt.
    - (* the body: i = i + 1, then the head again *)
      wpc_steps. wpc_op. wpc_var.
      wpc_perform. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint i). iFrame "Hi".
      iSplit; [done |]. iIntros "!> Hi !>". cbn [and_then].
      wpc_steps. wpc_op.
      apply Z.ltb_lt in Hlt. rewrite (wrap_small (i + 1)); [| lia].
      wpc_steps. wpc_op.
      wpc_perform. iApply wp_obj_mark. iModIntro. iExists _, _. iFrame "Hi". iSplit; [done |].
      iIntros "!> Hi !>". cbn [and_then].
      wpc_perform. iApply wp_obj_set. iModIntro. iExists _, _. iFrame "Hi". iSplit; [done |].
      iIntros "!> Hi !>". cbn [and_then].
      iApply ("IH" $! (i + 1)%Z with "[%] Hi"). lia.
    - (* the loop is left: i is read and returned *)
      apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia.
      wpc_steps. wpc_op. wpc_var.
      wpc_perform. iApply wp_obj_get. iModIntro. iExists _, _, _, (vint n). iFrame "Hi".
      iSplit; [done |]. iIntros "!> Hi !>". cbn [and_then].
      iApply wpP_done. done.
  Qed.
End tutorial.
