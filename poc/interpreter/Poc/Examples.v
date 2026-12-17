(** Three functions, and what is proven of them under each interpreter.

    - `deposit` adds an amount to an account, a cell that holds a whole number, and gives the new balance.
    - `twice` calls `deposit` two times.
    - `count` calls `deposit` with 1 until the account holds a limit.

    Under the plain interpreter the claims are of results and cells (`deposit_adds`, `twice_adds`,
    `count_fills`). Under the tracing interpreter they are of the history as well (`deposit_trace`,
    `twice_trace`). The last three statements are of runs of the machine. *)

From Stdlib Require Import String List ZArith Lia.
Require Import Poc.Program Poc.Anf Poc.Interpreter Poc.Ends Poc.Same.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The code *)

Definition deposit : function := {|
  params := ["account"; "amount"];
  body :=
    Let "old" (Read (Var "account"))
   (Let "new" (Prim Add (Var "old") (Var "amount"))
   (Let "written" (Write (Var "account") (Var "new"))
   (Ret (Var "new")))) |}.

Definition twice : function := {|
  params := ["account"; "amount"];
  body :=
    Let "first" (CallOf "deposit" [Var "account"; Var "amount"])
   (Let "second" (CallOf "deposit" [Var "account"; Var "amount"])
   (Ret (Var "second"))) |}.

Definition count_body : term :=
  While (Let "now" (Read (Var "account"))
        (Let "below" (Prim Less (Var "now") (Var "limit"))
        (Ret (Var "below"))))
        (Let "paid" (CallOf "deposit" [Var "account"; Lit (VInt 1)])
        (Ret (Lit VUnit)))
        (Let "last" (Read (Var "account"))
        (Ret (Var "last"))).

Definition count : function := {| params := ["account"; "limit"]; body := count_body |}.

(** The functions there are. *)
Definition bank : code := fun f =>
  if String.eqb f "deposit" then Some deposit
  else if String.eqb f "twice" then Some twice
  else if String.eqb f "count" then Some count
  else None.

(** ** The cells *)

(** The cell at `r` holds `v`. *)
Definition holds (h : heap) (r : nat) (v : val) : Prop := nth_error (cells h) r = Some v.

(** A cell that is written holds what was written. *)
Lemma holds_wrote (h : heap) (r : nat) (old v : val) : holds h r old -> holds (wrote h r v) r v.
Proof.
  unfold holds, wrote. cbn. generalize (cells h). intros l. revert r.
  induction l as [| x l IH]; intros [| r] H; cbn in *; try discriminate; auto.
Qed.

(** ** Under the plain interpreter *)

(** A deposit gives the old balance and the amount, and leaves the account holding it. *)
Lemma deposit_adds (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  ends (plain bank) t (Call "deposit" [VRef r; VInt a] Done) h
    (fun v h' => v = VInt (n + a) /\ h' = wrote h r (VInt (n + a))).
Proof.
  intros H. unfold holds in H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_perform; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  eapply ends_perform; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  apply ends_done. split; reflexivity.
Qed.

(** Two deposits give the old balance and the amount two times. *)
Lemma twice_adds (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  ends (plain bank) t (Call "twice" [VRef r; VInt a] Done) h
    (fun v h' => v = VInt (n + a + a) /\ holds h' r (VInt (n + a + a))).
Proof.
  intros H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_adds; exact H |]. intros v h1 [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_adds; eapply holds_wrote; exact H |]. intros v h2 [-> ->]. cbn.
  apply ends_done. split; [reflexivity |]. eapply holds_wrote. eapply holds_wrote. exact H.
Qed.

(** The loop of `count`, from an account that is `m` below the limit, ends with the account at the limit. *)
Lemma count_turns (t : tid) (r : nat) (limit : Z) (m : nat) :
  forall (n : Z) (h : heap), holds h r (VInt n) -> (limit - n = Z.of_nat m)%Z ->
  ends (plain bank) t (denote [("account", VRef r); ("limit", VInt limit)] count_body) h
    (fun v h' => v = VInt limit /\ holds h' r (VInt limit)).
Proof.
  induction m as [| m IH]; intros n h H D; pose proof H as H'; unfold holds in H';
    cbn; apply ends_loop; unfold unfold_loop; cbn;
    (eapply ends_perform; [cbn; rewrite H'; reflexivity | reflexivity |]); cbn.
  - replace (n <? limit)%Z with false by (symmetry; apply Z.ltb_ge; lia). cbn.
    eapply ends_perform; [cbn; rewrite H'; reflexivity | reflexivity |]. cbn.
    apply ends_done. assert (n = limit) by lia. subst. split; [reflexivity | exact H].
  - replace (n <? limit)%Z with true by (symmetry; apply Z.ltb_lt; lia). cbn.
    eapply ends_call_then; [apply deposit_adds; exact H |]. intros v h1 [-> ->]. cbn.
    apply (IH (n + 1)%Z); [eapply holds_wrote; exact H | lia].
Qed.

(** Counting up to a limit the account is not above, gives the limit and leaves the account holding it. *)
Lemma count_fills (t : tid) (r : nat) (n limit : Z) (h : heap) :
  holds h r (VInt n) -> (n <= limit)%Z ->
  ends (plain bank) t (Call "count" [VRef r; VInt limit] Done) h
    (fun v h' => v = VInt limit /\ holds h' r (VInt limit)).
Proof.
  intros H L. eapply ends_call; [reflexivity |].
  eapply ends_then; [| intros v h' HQ; apply ends_done; exact HQ].
  apply (count_turns t r limit (Z.to_nat (limit - n)) n h H). lia.
Qed.

(** ** Under the tracing interpreter *)

(** What a deposit of `a` to the account at `r`, which held `n`, adds to the history. *)
Definition deposit_events (t : tid) (r : nat) (n a : Z) : history :=
  [ (t, Began "deposit" [VRef r; VInt a]);
    (t, WasRead r (VInt n));
    (t, Written r (VInt (n + a)));
    (t, Ended "deposit" (VInt (n + a))) ].

(** A deposit gives the old balance and the amount, leaves the account holding it, and adds its four
    events to the history. *)
Lemma deposit_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "deposit" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a) /\ s = (wrote h r (VInt (n + a)), past ++ deposit_events t r n a)).
Proof.
  intros H. unfold holds in H.
  eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_perform_traced; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  eapply ends_perform_traced; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |].
  unfold deposit_events. rewrite <- !app_assoc. reflexivity.
Qed.

(** Two deposits add to the history the beginning of `twice`, the events of each deposit in turn, and the
    end of `twice`. *)
Lemma twice_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "twice" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a + a) /\
                snd s = past ++ [(t, Began "twice" [VRef r; VInt a])]
                             ++ deposit_events t r n a
                             ++ deposit_events t r (n + a) a
                             ++ [(t, Ended "twice" (VInt (n + a + a)))]).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_trace; exact H |]. intros v s [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_trace; eapply holds_wrote; exact H |]. intros v s [-> ->]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |]. cbn.
  rewrite <- !app_assoc. reflexivity.
Qed.

(** ** Of runs of the machine *)

(** The history of every traced run of `twice` that finishes, from an empty history. *)
Theorem twice_history (t u : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished u v], s) ->
  snd s = [(t, Began "twice" [VRef r; VInt a])]
            ++ deposit_events t r n a ++ deposit_events t r (n + a) a
            ++ [(t, Ended "twice" (VInt (n + a + a)))].
Proof.
  intros H R. exact (proj2 (ends_only _ _ _ _ _ (twice_trace t r n a h [] H) _ _ _ R)).
Qed.

(** There is a traced run of `twice` that finishes. *)
Theorem twice_runs_traced (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  exists s, reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, []))
                    ([Finished t (VInt (n + a + a))], s).
Proof.
  intros H. destruct (ends_reaches _ _ _ _ _ (twice_trace t r n a h [] H)) as (v & s & R & -> & _).
  exists s. exact R.
Qed.

(** What was proven of `twice` under the plain interpreter holds of every traced run: no proof under the
    tracing interpreter is used. *)
Theorem twice_adds_when_traced (t : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished t v], s) ->
  v = VInt (n + a + a) /\ holds (fst s) r (VInt (n + a + a)).
Proof.
  intros H R. apply traced_result_is_plain_result in R; [| apply plain_skips_marks].
  exact (ends_only _ _ _ _ _ (twice_adds t r n a h H) _ _ _ R).
Qed.
