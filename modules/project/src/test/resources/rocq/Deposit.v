(** A proof in the logic of `FrFlow/Sep`, of a statement read from code: `Account.deposit` of the sample classes
    (`Samples.v`, the statements `AnfSuite` keeps).

    ```scala
    def deposit(n: Int): Unit = if n > 0 then balance = balance + n
    ```

    Given the account whole, a deposit of a positive amount returns and leaves the balance the sum, as an `Int`
    has it (it wraps). The write is the two steps a field that is not volatile is written in: the account is
    marked by the thread, then holds the value. *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import String List ZArith.
From FrFlow.Jvm Require Import Prog Machine.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf.
From FrFlow.Sep Require Import Code.
Require Import Samples.Functions.
Import ListNotations.
Open Scope string_scope.

Section deposit.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list Value.val → option (Machine.program code obj (Machine.res code obj))).
  Notation wpc := (wpP (Conforms.run known) named).

  Lemma deposit_adds t r cls fields (n k : Z) :
    (0 < k)%Z → field fields "balance" = Some (vint n) → writer fields "balance" = None →
    volatile T cls "balance" = false →
    r ↦obj (cls, fields) -∗
    wpc t (Anf.enter T (Some (vref cls r)) [] [vint k] m_Account_deposit_3) ⊤
      (λ o, ⌜o = Ok VUnit⌝ ∗
         r ↦obj (cls, written (with_field fields (writing "balance") (VTid t)) "balance" (vint (wrap 32 (n + k))))).
  Proof.
    iIntros (Hk Hf Hw Hvol) "Hr".
    (* the amount is compared with 0 *)
    wpc_steps. wpc_op.
    replace (k >? 0)%Z with true by (symmetry; apply Z.gtb_lt; exact Hk).
    (* the balance is read *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, cls, fields, (vint n). iFrame "Hr".
    iSplit; [done |]. iIntros "!> Hr !>". cbn [and_then].
    (* the sum *)
    wpc_steps. wpc_op.
    (* the balance is written: marked, then stored *)
    wpc_steps. wpc_op.
    replace (volatile T cls "balance") with false by (symmetry; exact Hvol). cbn [and_then].
    wpc_perform. iApply wp_obj_mark. iModIntro. iExists cls, fields. iFrame "Hr". iSplit; [done |].
    iIntros "!> Hr !>". cbn [and_then].
    wpc_perform. iApply wp_obj_set. iModIntro. iExists cls, _. iFrame "Hr".
    iSplit; [iPureIntro; by rewrite /writer field_with_same |].
    iIntros "!> Hr !>". cbn [and_then].
    (* the unit ends *)
    iApply wpP_done. by iFrame "Hr".
  Qed.
End deposit.
