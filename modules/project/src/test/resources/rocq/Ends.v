(** Two proofs in the total judgment of `FrFlow/Sep/Total.v`, of statements read from code: `Numbers.larger` and
    `Numbers.countUp` of the sample classes (`Samples.v`). They are the proofs of `docs/SEMANTICS.md`, section 9.

    `Tutorial.v` proves of each what it gives if it ends. These proofs say that it ends, too. *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import String List ZArith Lia Wf_nat.
From FrFlow.Jvm Require Import Prog Machine.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf.
From FrFlow.Sep Require Import Code Total TotalCode.
Require Import Samples.Functions.
Import ListNotations.
Open Scope string_scope.

Section ends.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Notation twpc := (twpP (Conforms.run known)).

  (** ** 1. Code that only computes

      ```scala
      def larger(a: Int, b: Int): Int = if a > b then a else b
      ``` *)
  Lemma larger_is_max t (a b : Z) :
    ⊢ twpc t (Anf.enter T None [] [vint a; vint b] m_Numbers_larger_34) (λ o, ⌜o = Ok (vint (Z.max a b))⌝).
  Proof.
    iStartProof.
    twpc_steps. twpc_op.
    destruct (a >? b)%Z eqn:Hgt.
    - twpc_steps. iApply twpP_done. iPureIntro.
      apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
    - twpc_steps. iApply twpP_done. iPureIntro.
      rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
  Qed.

  (** ** 2. A loop

      ```scala
      def countUp(n: Int): Int =
        var i = 0
        while i < n do i = i + 1
        i
      ```

      At the head of the loop the variable holds some `i` from 0 to `n`, and `n - i` turns are left, one fewer
      after each turn. *)
  Lemma countUp_ends t (n : Z) :
    (0 <= n < 2147483648)%Z →
    ⊢ twpc t (Anf.enter T None [] [vint n] m_Numbers_countUp_35) (λ o, ⌜o = Ok (vint n)⌝).
  Proof.
    intros Hn. iStartProof.
    (* var i = 0: an object with one field, owned *)
    twpc_steps. twpc_op.
    twpc_perform. iApply twp_obj_new. iIntros (ri) "Hi". cbn [and_then].
    (* to the head of the loop, and what holds there: the turns left are `n - i` *)
    twpc_steps.
    iAssert (∃ i : Z, ⌜(0 <= i <= n)%Z⌝ ∗ ri ↦obj ("<var>:scala.Int", [("value", vint i)]))%I
      with "[Hi]" as (i) "[%Hi Hi]".
    { iExists 0%Z. iFrame "Hi". iPureIntro. lia. }
    remember (Z.to_nat (n - i)) as left eqn:Hleft.
    iInduction left as [left] "IH" using lt_wf_ind forall (i Hi Hleft).
    (* a turn of the loop; the test: i < n *)
    iApply twpc_turn.
    twpc_steps. twpc_op. twpc_var.
    twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
    twpc_steps. twpc_op.
    destruct (i <? n)%Z eqn:Hlt.
    - (* the body: i = i + 1, then the head again, with one turn fewer left *)
      twpc_steps. twpc_op. twpc_var.
      twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
      twpc_steps. twpc_op.
      apply Z.ltb_lt in Hlt. rewrite (wrap_small (i + 1)); [| lia].
      twpc_steps. twpc_op.
      twpc_perform. iApply (twp_obj_mark with "Hi"); [done |]. iIntros "Hi". cbn [and_then].
      twpc_perform. iApply (twp_obj_set with "Hi"); [done |]. iIntros "Hi". cbn [and_then].
      iApply ("IH" $! (Z.to_nat (n - (i + 1))) with "[%] [%] [%] Hi"); [lia | lia | done].
    - (* the loop is left: i is read and returned *)
      apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia.
      twpc_steps. twpc_op. twpc_var.
      twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
      iApply twpP_done. done.
  Qed.
End ends.
