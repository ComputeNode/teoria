(** A proof that uses a function's triple where the function is called (`FrFlow/Sep/Calls.v`): `Bank.transfer`
    of the sample classes (`Samples.v`), from the triples of `Account.withdraw` and `Account.deposit`.

    ```scala
    def transfer(n: Int): Boolean =
      val ok = from.withdraw(n)
      if ok then to.deposit(n)
      ok
    ```

    The triple of a method is stated once, of its call (`withdraw_call`, `deposit_call`). The proof of `transfer`
    does not go through the statements of `withdraw` or of `deposit`: at each call it gives the account the callee
    asks for, keeps the rest, and has what the callee's triple leaves (`wpc_called_by`). *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import String List ZArith Lia.
From FrFlow.Jvm Require Import Prog Machine.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf.
From FrFlow.Sep Require Import Code Calls.
Require Import Samples.Functions Samples.Deposit.
Import ListNotations.
Open Scope string_scope.

Section transfer.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list Value.val → option (Machine.program code obj (Machine.res code obj))).
  Notation wpc := (wpP (Conforms.run known) named).

  (** The code's functions are those of `Samples.v`. *)
  Context (coded : bodies known = Anf.bodies T Code_functions).

  (** What the table says of the class `Account`: its two methods, and that `balance` is not volatile. *)
  Context (withdraw deposit : tree).
  Context (has_withdraw : Table.impl T Account.class Account.withdraw = Some withdraw).
  Context (withdraw_named : def_sym withdraw = Account.withdraw).
  Context (has_deposit : Table.impl T Account.class Account.deposit = Some deposit).
  Context (deposit_named : def_sym deposit = Account.deposit).
  Context (plain : volatile T Account.class "balance" = false).

  (** The fields of an account after the thread `t` stored `v` as its balance. *)
  Definition stored (t : tid) (fields : list (string * Value.val)) (v : Z) : list (string * Value.val) :=
    written (with_field fields (writing "balance") (VTid t)) "balance" (vint (wrap 32 v)).

  (** The triple of a call of `deposit`: given the account whole, a deposit of a positive amount returns and
      leaves the balance the sum. *)
  Lemma deposit_call t r fields (n k : Z) :
    (0 < k)%Z → field fields "balance" = Some (vint n) → writer fields "balance" = None →
    r ↦obj (Account.class, fields) ⊢
    wpc t (Conforms.run known (Method Account.deposit) (VList [vref Account.class r; vint k])) ⊤
      (λ res, ⌜res = inr VUnit⌝ ∗ r ↦obj (Account.class, stored t fields (n + k))).
  Proof.
    iIntros (Hk Hf Hw) "Hr".
    iApply (wpc_method T known named Code_functions coded t Account.deposit _ _ Account.class deposit
      m_Account_deposit_3); [reflexivity | reflexivity | exact I | exact has_deposit
      | rewrite deposit_named; reflexivity |].
    iApply (wpP_wand with "[Hr]"); [iApply (deposit_adds with "Hr"); eauto |].
    iIntros (o) "[-> Hr]". by iFrame.
  Qed.

  (** The triple of a call of `withdraw`: given the account whole, with a balance of at least the positive
      amount, the call returns `true` and leaves the balance the difference. *)
  Lemma withdraw_call t r fields (n k : Z) :
    (0 < k <= n)%Z → field fields "balance" = Some (vint n) → writer fields "balance" = None →
    r ↦obj (Account.class, fields) ⊢
    wpc t (Conforms.run known (Method Account.withdraw) (VList [vref Account.class r; vint k])) ⊤
      (λ res, ⌜res = inr (VBool true)⌝ ∗ r ↦obj (Account.class, stored t fields (n - k))).
  Proof.
    iIntros ([Hk Hn] Hf Hw) "Hr".
    iApply (wpc_method T known named Code_functions coded t Account.withdraw _ _ Account.class withdraw
      m_Account_withdraw_2); [reflexivity | reflexivity | exact I | exact has_withdraw
      | rewrite withdraw_named; reflexivity |].
    (* the balance is read, and compared with the amount *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, Account.class, fields, (vint n). iFrame "Hr".
    iSplit; [done |]. iIntros "!> Hr !>". cbn [and_then].
    wpc_steps. wpc_op.
    replace (n >=? k)%Z with true by (symmetry; apply Z.geb_le; exact Hn).
    (* the amount is compared with 0 *)
    wpc_steps. wpc_op.
    replace (k >? 0)%Z with true by (symmetry; apply Z.gtb_lt; exact Hk).
    (* the balance is read again, and the difference written: marked, then stored *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, Account.class, fields, (vint n). iFrame "Hr".
    iSplit; [done |]. iIntros "!> Hr !>". cbn [and_then].
    wpc_steps. wpc_op.
    wpc_steps. wpc_op.
    rewrite plain. cbn [and_then].
    wpc_perform. iApply wp_obj_mark. iModIntro. iExists Account.class, fields. iFrame "Hr". iSplit; [done |].
    iIntros "!> Hr !>". cbn [and_then].
    wpc_perform. iApply wp_obj_set. iModIntro. iExists Account.class, _. iFrame "Hr".
    iSplit; [iPureIntro; by rewrite /writer field_with_same |].
    iIntros "!> Hr !>". cbn [and_then].
    (* `true` is returned *)
    wpc_steps. iApply wpP_done. by iFrame "Hr".
  Qed.

  (** `transfer` of a positive amount the first account has: it returns `true`, the first account has the
      amount less and the second the amount more. Given: the bank and its two accounts, whole. The two calls
      are passed by the callees' triples; the bank and the other account are kept across each. *)
  Lemma transfer_moves t b bank from to source target (n m k : Z) :
    field bank "from" = Some (vref Account.class from) → writer bank "from" = None →
    field bank "to" = Some (vref Account.class to) → writer bank "to" = None →
    (0 < k <= n)%Z →
    field source "balance" = Some (vint n) → writer source "balance" = None →
    field target "balance" = Some (vint m) → writer target "balance" = None →
    b ↦obj (Bank.class, bank) -∗ from ↦obj (Account.class, source) -∗ to ↦obj (Account.class, target) -∗
    wpc t (Anf.enter T (Some (vref Bank.class b)) [] [vint k] m_Bank_transfer_7) ⊤
      (λ o, ⌜o = Ok (VBool true)⌝ ∗ b ↦obj (Bank.class, bank) ∗
         from ↦obj (Account.class, stored t source (n - k)) ∗ to ↦obj (Account.class, stored t target (m + k))).
  Proof.
    iIntros (Hfrom Hfromw Hto Htow Hk Hs Hsw Ht Htw) "Hb Hfrom Hto".
    (* the bank's first account is read *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, Bank.class, bank, _. iFrame "Hb".
    iSplit; [done |]. iIntros "!> Hb !>". cbn [and_then].
    (* `withdraw` is called: by its triple *)
    wpc_steps. wpc_op.
    iApply (wpc_called_by known named with "Hfrom [Hb Hto]"); [by apply withdraw_call |].
    iIntros "!>" (res) "[-> Hfrom]". cbn [and_then].
    (* the bank's second account is read *)
    wpc_steps. wpc_op.
    wpc_perform. iApply wp_obj_get. iModIntro. iExists _, Bank.class, bank, _. iFrame "Hb".
    iSplit; [done |]. iIntros "!> Hb !>". cbn [and_then].
    (* `deposit` is called: by its triple *)
    wpc_steps. wpc_op.
    iApply (wpc_called_by known named with "Hto [Hb Hfrom]"); [apply deposit_call; [lia | done | done] |].
    iIntros "!>" (res) "[-> Hto]". cbn [and_then].
    (* what `withdraw` returned is returned *)
    wpc_steps. iApply wpP_done. by iFrame.
  Qed.
End transfer.
