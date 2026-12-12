(** The logic's rules for statements: one for each form of statement (`Anf.stmt`).

    `wpc t p E Φ` (`Wp.wpP`): the thread `t` may run the program `p`, and what `p` gives meets the
    postcondition `Φ`. A triple with the precondition `P` is the entailment `P ⊢ wpc t p E Φ`.

    Each rule is of the program a statement is (`Anf.run`), and has the name and the premises of the rule of
    the same statement in `Rules/Triple.v`: `wpc_enter`, `wpc_return`, `wpc_bind`, `wpc_operation`, `wpc_if`,
    `wpc_unapply`, `wpc_join`, `wpc_jump`, `wpc_try_catch`, `wpc_try_finally`, `wpc_try_catch_finally`,
    `wpc_while`. The logic is of partial correctness: `wpc_while` asks for an invariant and no bound. *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import List.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Code.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf Prims.

Section statements.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list val → option (Machine.program code obj (Machine.res code obj))).

  (** Weakest precondition of code: of a program, with the code's calls run by `Conforms.run known`. *)
  Abbreviation wpc := (wpP (Conforms.run known) named).
  (** The program of a statement of the code. *)
  Notation run := (Anf.run T).

  (** A postcondition of a program that is waited on for a value: `Φv` where it gave one; an exception
      thrown or a `return` on its way out is the result, and meets `Φ`. *)
  Definition on_value {A B} (Φv : A → iProp Σ) (Φ : outcome B → iProp Σ) (o : outcome A) : iProp Σ :=
    match o with
    | Ok a => Φv a
    | Threw e => Φ (Threw e)
    | Returning v from => Φ (Returning v from)
    end.

  (** Sequence on a value (`x <~ m ;; f x`): `f` runs where `m` gave a value. *)
  Lemma wpc_then_value {A B} t (m : program (outcome A)) (f : A → program (outcome B)) E Φ :
    wpc t m E (on_value (λ a, wpc t (f a) E Φ) Φ) ⊢ wpc t (and_then_value m f) E Φ.
  Proof.
    iIntros "H". unfold and_then_value. iApply wpP_then. iApply (wpP_wand with "H").
    iIntros ([a | e | v from]) "H"; [done | by iApply wpP_done | by iApply wpP_done].
  Qed.

  (** A function begun (`Anf.enter`): its body, in the environment it begins in (`Anf.entry`). *)
  Lemma wpc_enter t this sc args f E Φ :
    length args = length (Anf.f_params f) →
    wpc t (run (Anf.entry this sc (Anf.f_params f) args) (Anf.f_body f)) E Φ
    ⊢ wpc t (Anf.enter T this sc args f) E Φ.
  Proof.
    intros Hsize. rewrite Anf.enter_entering /Anf.entering. by rewrite (proj2 (Nat.eqb_eq _ _) Hsize).
  Qed.

  (** `Return a`: the value the atom names meets the postcondition. *)
  Lemma wpc_return t env a E Φ :
    Anf.bound env a = true → Φ (Ok (Anf.eval_atom env a)) ⊢ wpc t (run env (Anf.Return a)) E Φ.
  Proof. intros Hb. rewrite Anf.run_statement /= Hb. apply wpP_done. Qed.

  (** `Bind x p next` (`val x = p ; next`): `next` runs with `x` bound to the value `p` gave. *)
  Lemma wpc_bind t env x p next E Φ :
    wpc t (run env p) E (on_value (λ v, wpc t (run (Anf.with_val env x v) next) E Φ) Φ)
    ⊢ wpc t (run env (Anf.Bind x p next)) E Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.Bind x p next)) /=. apply wpc_then_value. Qed.

  (** `Op p`: the program of the operation (`Anf.exec_prim`), which the rules of the operations are of. *)
  Lemma wpc_operation t env p E Φ :
    forallb (Anf.bound env) (Anf.prim_atoms p) = true →
    wpc t (Anf.exec_prim T env p) E Φ ⊢ wpc t (run env (Anf.Op p)) E Φ.
  Proof. intros Hb. by rewrite Anf.run_statement /= Hb. Qed.

  (** `If a yes no`: the branch the truth value of `a` chooses. *)
  Lemma wpc_if t env a (b : bool) yes no E Φ :
    Anf.bound env a = true → Anf.eval_atom env a = VBool b →
    wpc t (run env (if b then yes else no)) E Φ ⊢ wpc t (run env (Anf.If a yes no)) E Φ.
  Proof. intros Hb Ha. rewrite (Anf.run_statement T env (Anf.If a yes no)) /= Hb Ha /=. by destruct b. Qed.

  (** `Unapply n a names found missed` (a pattern with an extractor): `found` with the parts bound where the
      extractor took the value, `missed` where it did not. *)
  Lemma wpc_unapply t env n a names found missed E Φ :
    Anf.bound env a = true →
    wpc t (Prims.unapplied T n (Anf.eval_atom env a)) E (on_value (λ taken,
      match taken with
      | Some parts => ⌜length parts = length names⌝ ∗ wpc t (run (Anf.with_vals env names parts) found) E Φ
      | None => wpc t (run env missed) E Φ
      end) Φ)
    ⊢ wpc t (run env (Anf.Unapply n a names found missed)) E Φ.
  Proof.
    intros Hb. rewrite (Anf.run_statement T env (Anf.Unapply n a names found missed)) /= Hb /=.
    iIntros "H". iApply wpc_then_value. iApply (wpP_wand with "H").
    iIntros ([[parts |] | e | v from]) "H"; simpl; [| done ..].
    iDestruct "H" as "[%Hsize H]". by rewrite (proj2 (Nat.eqb_eq _ _) Hsize).
  Qed.

  (** `Join x shared next` (a join point): `next`, with `x` naming the program of `shared`. *)
  Lemma wpc_join t env x shared next E Φ :
    wpc t (run (Anf.with_join env x (run env shared)) next) E Φ ⊢ wpc t (run env (Anf.Join x shared next)) E Φ.
  Proof. by rewrite (Anf.run_statement T env (Anf.Join x shared next)). Qed.

  (** `Jump x`: the program the join point `x` names. *)
  Lemma wpc_jump t env x shared E Φ :
    Anf.assoc (Anf.e_joins env) x = Some shared → wpc t shared E Φ ⊢ wpc t (run env (Anf.Jump x)) E Φ.
  Proof. intros Hx. by rewrite Anf.run_statement /= Hx. Qed.

  (** A body with a handler (`Anf.catching`): the handler runs where the body threw; another outcome of the
      body is the result. *)
  Lemma wpc_catching t body handler E Φ :
    wpc t body E (λ o, match o with Threw x => wpc t (handler x (exception_value x)) E Φ | _ => Φ o end)
    ⊢ wpc t (Anf.catching body handler) E Φ.
  Proof.
    iIntros "H". unfold Anf.catching. iApply wpP_then. iApply (wpP_wand with "H").
    iIntros ([v | x | v from]) "H"; [by iApply wpP_done | | by iApply wpP_done].
    by rewrite exn_val_gives.
  Qed.

  (** A body with a finaliser (`Anf.finally`): the finaliser runs however the body ended. The result is the
      body's where the finaliser gave a value, and the finaliser's where it threw or returned. *)
  Lemma wpc_finally t body last E Φ :
    wpc t body E (λ o, wpc t last E (λ o', match o' with Ok _ => Φ o | _ => Φ o' end))
    ⊢ wpc t (Anf.finally body last) E Φ.
  Proof.
    iIntros "H". unfold Anf.finally. iApply wpP_then. iApply (wpP_wand with "H").
    iIntros (o) "H". iApply wpP_then. iApply (wpP_wand with "H").
    iIntros ([v | e | v from]) "H"; by iApply wpP_done.
  Qed.

  (** `Try body (Some (thrown, caught, handler)) None` (`try body catch handler`). *)
  Lemma wpc_try_catch t env body thrown caught handler E Φ :
    wpc t (run env body) E (λ o,
      match o with
      | Threw x => wpc t (run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler) E Φ
      | _ => Φ o
      end)
    ⊢ wpc t (run env (Anf.Try body (Some (thrown, caught, handler)) None)) E Φ.
  Proof.
    rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement].
    apply (wpc_catching t (run env body) (λ x v, run (Anf.with_val (Anf.with_exn env thrown x) caught v) handler)).
  Qed.

  (** `Try body None (Some last)` (`try body finally last`). *)
  Lemma wpc_try_finally t env body last E Φ :
    wpc t (run env body) E (λ o, wpc t (run env last) E (λ o', match o' with Ok _ => Φ o | _ => Φ o' end))
    ⊢ wpc t (run env (Anf.Try body None (Some last))) E Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement]. apply wpc_finally. Qed.

  (** `Try body (Some (thrown, caught, handler)) (Some last)` (`try body catch handler finally last`): `M` is
      what holds after the body and its handler, before the finaliser. *)
  Lemma wpc_try_catch_finally t env body thrown caught handler last E (M : outcome val → iProp Σ) Φ :
    wpc t (run env body) E (λ o,
      match o with
      | Threw x => wpc t (run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler) E M
      | _ => M o
      end) -∗
    (∀ o, M o -∗ wpc t (run env last) E (λ o', match o' with Ok _ => Φ o | _ => Φ o' end)) -∗
    wpc t (run env (Anf.Try body (Some (thrown, caught, handler)) (Some last))) E Φ.
  Proof.
    iIntros "Hbody Hlast". rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement].
    iApply wpc_finally. iApply (wpP_wand with "[Hbody]").
    { by iApply (wpc_catching t (run env body)
        (λ x v, run (Anf.with_val (Anf.with_exn env thrown x) caught v) handler)). }
    iIntros (o) "HM". by iApply "Hlast".
  Qed.

  (** What a loop's condition must leave: `Continue` where it gave `true`, the loop's result (the unit value)
      where it gave `false`, and its own outcome where it threw or returned. A condition gives no other value. *)
  Definition after_condition (Continue : iProp Σ) (Φ : outcome val → iProp Σ) (o : outcome val) : iProp Σ :=
    match o with
    | Ok (VBool true) => Continue
    | Ok (VBool false) => Φ (Ok VUnit)
    | Ok _ => False
    | _ => Φ o
    end.

  (** What a loop's body must leave: `Again` where it gave a value, and its own outcome where it threw or
      returned. *)
  Definition after_body (Again : iProp Σ) (Φ : outcome val → iProp Σ) (o : outcome val) : iProp Σ :=
    match o with Ok _ => Again | _ => Φ o end.

  (** The loop of a `While`, as the machine runs it: turn after turn (`Anf.turn`). *)
  Lemma wpc_turns t (condition body : program (outcome val)) E (Invariant Continue : iProp Σ) Φ :
    □ (Invariant -∗ wpc t condition E (after_condition Continue Φ)) -∗
    □ (Continue -∗ wpc t body E (after_body Invariant Φ)) -∗
    Invariant -∗ wpc t (Loop (Anf.turn condition body) tt (λ o, Done o)) E Φ.
  Proof.
    iIntros "#Hcondition #Hbody HI". iLöb as "IH".
    iApply wpc_turn. iNext. unfold unfold_loop, Anf.turn.
    iApply wpP_then. iApply wpP_then. iApply (wpP_wand with "[HI]"); [by iApply "Hcondition" |].
    iIntros ([v | e | v from]) "H"; simpl; [| by do 2 iApply wpP_done ..].
    destruct v; try done. destruct b; simpl; [| by do 2 iApply wpP_done].
    iApply wpP_then. iApply (wpP_wand with "[H]"); [by iApply "Hbody" |].
    iIntros ([v | e | v from]) "H"; simpl; [| by do 2 iApply wpP_done ..].
    iApply wpP_done. by iApply "IH".
  Qed.

  (** `While condition body`: `Invariant` holds at the head of the loop; `Continue` holds where the
      condition gave `true`; a turn of the body leaves the invariant. *)
  Lemma wpc_while t env condition body E (Invariant Continue : iProp Σ) Φ :
    □ (Invariant -∗ wpc t (run env condition) E (after_condition Continue Φ)) -∗
    □ (Continue -∗ wpc t (run env body) E (after_body Invariant Φ)) -∗
    Invariant -∗ wpc t (run env (Anf.While condition body)) E Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.While condition body)) /=. apply wpc_turns. Qed.

End statements.
