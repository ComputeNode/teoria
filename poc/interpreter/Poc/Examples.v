(** Four functions, and what is proven of them under each interpreter.

    - `deposit` adds an amount to an account, a cell that holds a whole number, and gives the new balance.
    - `twice` calls `deposit` two times.
    - `count` calls `deposit` with 1 until the account holds a limit.
    - `stamp` writes the time to an account. The time is any whole number, so its result is not one value.

    Under the plain interpreter the claims are of results and cells (`deposit_adds`, `twice_adds`,
    `count_fills`, `stamp_writes`). Under the tracing interpreter they are of the history as well
    (`deposit_trace`, `twice_trace`, `stamp_trace`). The last statements are of runs of the machine; one is of
    two threads. *)

From Stdlib Require Import String List ZArith Lia.
Require Import Poc.Program Poc.Anf Poc.Interpreter Poc.Ends Poc.Same Poc.Laws.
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

Definition stamp : function := {|
  params := ["account"];
  body :=
    Let "now" Now
   (Let "written" (Write (Var "account") (Var "now"))
   (Ret (Var "now"))) |}.

(** The functions there are. *)
Definition bank : code := fun f =>
  if String.eqb f "deposit" then Some deposit
  else if String.eqb f "twice" then Some twice
  else if String.eqb f "count" then Some count
  else if String.eqb f "stamp" then Some stamp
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
  intros H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_read; [exact H |]. cbn.
  eapply ends_write; [exact H |]. cbn.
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
  induction m as [| m IH]; intros n h H D; cbn; apply ends_loop; unfold unfold_loop; cbn;
    (eapply ends_read; [exact H |]); cbn.
  - replace (n <? limit)%Z with false by (symmetry; apply Z.ltb_ge; lia). cbn.
    eapply ends_read; [exact H |]. cbn.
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

(** A stamp gives some whole number, the time, and leaves the account holding it. *)
Lemma stamp_writes (t : tid) (r : nat) (old : val) (h : heap) :
  holds h r old ->
  ends (plain bank) t (Call "stamp" [VRef r] Done) h
    (fun v h' => exists n, v = VInt n /\ h' = wrote h r (VInt n)).
Proof.
  intros H. eapply ends_call; [reflexivity |]. cbn.
  apply ends_clock. intros n. cbn.
  eapply ends_write; [exact H |]. cbn.
  apply ends_done. exists n. split; reflexivity.
Qed.

(** ** Under the tracing interpreter *)

(** What a deposit of `a` to the account at `r`, which held `n`, adds to the history, as the call
    numbered `c`. *)
Definition deposit_events (t : tid) (c r : nat) (n a : Z) : history :=
  [ (t, Began c "deposit" [VRef r; VInt a]);
    (t, WasRead r (VInt n));
    (t, Written r (VInt (n + a)));
    (t, Ended c "deposit" (VInt (n + a))) ].

(** A history with one more call begun has one more call. *)
Lemma begun_one_more (past : history) (t : tid) (c : nat) (f : string) (args : list val) :
  length (begun (past ++ [(t, Began c f args)])) = S (length (begun past)).
Proof. rewrite begun_app, length_app. cbn. lia. Qed.

(** A history with a deposit more has one more call. *)
Lemma begun_deposit (past : history) (t : tid) (c r : nat) (n a : Z) :
  length (begun (past ++ deposit_events t c r n a)) = S (length (begun past)).
Proof. rewrite begun_app, length_app. cbn. lia. Qed.

#[local] Arguments begun : simpl never.

(** A deposit gives the old balance and the amount, leaves the account holding it, and adds its four
    events to the history. Its number is how many calls were begun before it. *)
Lemma deposit_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "deposit" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a) /\
                s = (wrote h r (VInt (n + a)), past ++ deposit_events t (length (begun past)) r n a)).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_read_traced; [exact H |]. cbn.
  eapply ends_write_traced; [exact H |]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |].
  unfold deposit_events. rewrite <- !app_assoc. reflexivity.
Qed.

(** Two deposits add to the history the beginning of `twice`, the events of each deposit in turn, and the
    end of `twice`. The calls are numbered in the order they began. *)
Lemma twice_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "twice" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a + a) /\
                snd s = past ++ [(t, Began (length (begun past)) "twice" [VRef r; VInt a])]
                             ++ deposit_events t (S (length (begun past))) r n a
                             ++ deposit_events t (S (S (length (begun past)))) r (n + a) a
                             ++ [(t, Ended (length (begun past)) "twice" (VInt (n + a + a)))]).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_trace; exact H |]. intros v s [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_trace; eapply holds_wrote; exact H |]. intros v s [-> ->]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |]. cbn.
  rewrite begun_deposit, begun_one_more, <- !app_assoc. reflexivity.
Qed.

(** A stamp adds its four events to the history, with the time it was given, whichever that was. *)
Lemma stamp_trace (t : tid) (r : nat) (old : val) (h : heap) (past : history) :
  holds h r old ->
  ends (tracing (plain bank)) t (Call "stamp" [VRef r] Done) (h, past)
    (fun v s => exists n, v = VInt n /\
                snd s = past ++ [ (t, Began (length (begun past)) "stamp" [VRef r]);
                                  (t, Timed n);
                                  (t, Written r (VInt n));
                                  (t, Ended (length (begun past)) "stamp" (VInt n)) ]).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  apply ends_clock_traced. intros n. cbn.
  eapply ends_write_traced; [exact H |]. cbn.
  apply ends_done. cbn. apply ends_done. exists n. split; [reflexivity |]. cbn.
  rewrite <- !app_assoc. reflexivity.
Qed.

(** ** Of runs of the machine *)

(** The history of every traced run of `twice` that finishes, from an empty history. *)
Theorem twice_history (t u : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished u v], s) ->
  snd s = [(t, Began 0 "twice" [VRef r; VInt a])]
            ++ deposit_events t 1 r n a ++ deposit_events t 2 r (n + a) a
            ++ [(t, Ended 0 "twice" (VInt (n + a + a)))].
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

(** Two threads on one account, one calling `twice` and one `stamp`, with their steps in any order. What
    they come to depends on the order and on the time. Whatever the run, in its history each call is begun
    once and ends at most once, after it began. *)
Theorem two_threads_answered_once (r : nat) (a : Z) (h : heap) (c' : config (tracing (plain bank))) :
  reaches (tracing (plain bank))
    ([Running 0 (Call "twice" [VRef r; VInt a] Done); Running 1 (Call "stamp" [VRef r] Done)], (h, [])) c' ->
  calls_answered_once (snd (snd c')).
Proof.
  apply code_calls_answered_once. repeat constructor; apply call_owes_nothing.
Qed.

(** And when both have finished, every call begun in the run has ended. *)
Theorem two_threads_all_answered (r : nat) (a : Z) (h : heap) (c' : config (tracing (plain bank))) :
  reaches (tracing (plain bank))
    ([Running 0 (Call "twice" [VRef r; VInt a] Done); Running 1 (Call "stamp" [VRef r] Done)], (h, [])) c' ->
  (forall e, In e (fst c') -> exists t v, e = Finished t v) ->
  forall t c f args, In (t, Began c f args) (snd (snd c')) -> In c (answered (snd (snd c'))).
Proof.
  apply finished_calls_answered; [apply plain_clean_calls |].
  repeat constructor; apply call_owes_nothing.
Qed.
