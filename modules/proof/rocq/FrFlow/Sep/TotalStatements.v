(** The total logic's rules for statements: one for each form of statement (`Anf.stmt`), and for a call
    entered.

    `twpc t p Φ` (`Total.twpP`): the program `p` run by the thread `t` ends, and what it gives meets `Φ`. A
    triple with the precondition `P` is the entailment `P ⊢ twpc t p Φ`.

    Each rule is of the program a statement is (`Anf.run`), with the name of its rule in `Sep/Statements.v`
    after `t`: `twpc_enter`, `twpc_return`, `twpc_bind`, `twpc_operation`, `twpc_if`, `twpc_unapply`,
    `twpc_join`, `twpc_jump`, `twpc_try_catch`, `twpc_try_finally`, `twpc_try_catch_finally`, `twpc_while`.
    `twpc_while` asks for an invariant and a bound on the turns that are left.

    A function has one statement, of its call: `P ⊢ twpc t (Conforms.run known c arg) Ψ`. It is proven by
    entering the function (`twpc_method`, `twpc_function`, `twpc_init`, `twpc_thunk`, `twpc_value`, by the
    equations of `Code/Entry.v`), and used at a call by `twpc_called` (`Sep/TotalCode.v`). *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import List.
From Stdlib Require Import Arith.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export TotalCode.
From FrFlow.Sep Require Export Calls.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf Prims.

Section statements.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : Rules.Total.library}.

  (** Total weakest precondition of code: of a program, with the code's calls run by `Conforms.run known`. *)
  Abbreviation twpc := (twpP (Conforms.run known)).
  (** The program of a statement of the code. *)
  Notation run := (Anf.run T).

  (** Sequence on a value (`x <~ m ;; f x`): `f` runs where `m` gave a value. *)
  Lemma twpc_then_value {A B} t (m : program (outcome A)) (f : A → program (outcome B)) Φ :
    twpc t m (on_value (λ a, twpc t (f a) Φ) Φ) ⊢ twpc t (and_then_value m f) Φ.
  Proof.
    iIntros "H". unfold and_then_value. iApply twpP_then. iApply (twpP_wand with "H").
    iIntros ([a | e | v from]) "H"; [done | by iApply twpP_done | by iApply twpP_done].
  Qed.

  (** A function begun (`Anf.enter`): its body, in the environment it begins in (`Anf.entry`). *)
  Lemma twpc_enter t this sc args f Φ :
    length args = length (Anf.f_params f) →
    twpc t (run (Anf.entry this sc (Anf.f_params f) args) (Anf.f_body f)) Φ
    ⊢ twpc t (Anf.enter T this sc args f) Φ.
  Proof.
    intros Hsize. rewrite Anf.enter_entering /Anf.entering. by rewrite (proj2 (Nat.eqb_eq _ _) Hsize).
  Qed.

  (** `Return a`: the value the atom names meets the postcondition. *)
  Lemma twpc_return t env a Φ :
    Anf.bound env a = true → Φ (Ok (Anf.eval_atom env a)) ⊢ twpc t (run env (Anf.Return a)) Φ.
  Proof. intros Hb. rewrite Anf.run_statement /= Hb. apply twpP_done. Qed.

  (** `Bind x p next` (`val x = p ; next`): `next` runs with `x` bound to the value `p` gave. *)
  Lemma twpc_bind t env x p next Φ :
    twpc t (run env p) (on_value (λ v, twpc t (run (Anf.with_val env x v) next) Φ) Φ)
    ⊢ twpc t (run env (Anf.Bind x p next)) Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.Bind x p next)) /=. apply twpc_then_value. Qed.

  (** `Op p`: the program of the operation (`Anf.exec_prim`), which the rules of the operations are of. *)
  Lemma twpc_operation t env p Φ :
    forallb (Anf.bound env) (Anf.prim_atoms p) = true →
    twpc t (Anf.exec_prim T env p) Φ ⊢ twpc t (run env (Anf.Op p)) Φ.
  Proof. intros Hb. by rewrite Anf.run_statement /= Hb. Qed.

  (** `If a yes no`: the branch the truth value of `a` chooses. *)
  Lemma twpc_if t env a (b : bool) yes no Φ :
    Anf.bound env a = true → Anf.eval_atom env a = VBool b →
    twpc t (run env (if b then yes else no)) Φ ⊢ twpc t (run env (Anf.If a yes no)) Φ.
  Proof. intros Hb Ha. rewrite (Anf.run_statement T env (Anf.If a yes no)) /= Hb Ha /=. by destruct b. Qed.

  (** `Unapply n a names found missed` (a pattern with an extractor): `found` with the parts bound where the
      extractor took the value, `missed` where it did not. *)
  Lemma twpc_unapply t env n a names found missed Φ :
    Anf.bound env a = true →
    twpc t (Prims.unapplied T n (Anf.eval_atom env a)) (on_value (λ taken,
      match taken with
      | Some parts => ⌜length parts = length names⌝ ∗ twpc t (run (Anf.with_vals env names parts) found) Φ
      | None => twpc t (run env missed) Φ
      end) Φ)
    ⊢ twpc t (run env (Anf.Unapply n a names found missed)) Φ.
  Proof.
    intros Hb. rewrite (Anf.run_statement T env (Anf.Unapply n a names found missed)) /= Hb /=.
    iIntros "H". iApply twpc_then_value. iApply (twpP_wand with "H").
    iIntros ([[parts |] | e | v from]) "H"; simpl; [| done ..].
    iDestruct "H" as "[%Hsize H]". by rewrite (proj2 (Nat.eqb_eq _ _) Hsize).
  Qed.

  (** `Join x shared next` (a join point): `next`, with `x` naming the program of `shared`. *)
  Lemma twpc_join t env x shared next Φ :
    twpc t (run (Anf.with_join env x (run env shared)) next) Φ ⊢ twpc t (run env (Anf.Join x shared next)) Φ.
  Proof. by rewrite (Anf.run_statement T env (Anf.Join x shared next)). Qed.

  (** `Jump x`: the program the join point `x` names. *)
  Lemma twpc_jump t env x shared Φ :
    Anf.assoc (Anf.e_joins env) x = Some shared → twpc t shared Φ ⊢ twpc t (run env (Anf.Jump x)) Φ.
  Proof. intros Hx. by rewrite Anf.run_statement /= Hx. Qed.

  (** A body with a handler (`Anf.catching`): the handler runs where the body threw; another outcome of the
      body is the result. *)
  Lemma twpc_catching t body handler Φ :
    twpc t body (λ o, match o with Threw x => twpc t (handler x (exception_value x)) Φ | _ => Φ o end)
    ⊢ twpc t (Anf.catching body handler) Φ.
  Proof.
    iIntros "H". unfold Anf.catching. iApply twpP_then. iApply (twpP_wand with "H").
    iIntros ([v | x | v from]) "H"; [by iApply twpP_done | | by iApply twpP_done].
    by rewrite exn_val_gives.
  Qed.

  (** A body with a finaliser (`Anf.finally`): the finaliser runs however the body ended. The result is the
      body's where the finaliser gave a value, and the finaliser's where it threw or returned. *)
  Lemma twpc_finally t body last Φ :
    twpc t body (λ o, twpc t last (λ o', match o' with Ok _ => Φ o | _ => Φ o' end))
    ⊢ twpc t (Anf.finally body last) Φ.
  Proof.
    iIntros "H". unfold Anf.finally. iApply twpP_then. iApply (twpP_wand with "H").
    iIntros (o) "H". iApply twpP_then. iApply (twpP_wand with "H").
    iIntros ([v | e | v from]) "H"; by iApply twpP_done.
  Qed.

  (** `Try body (Some (thrown, caught, handler)) None` (`try body catch handler`). *)
  Lemma twpc_try_catch t env body thrown caught handler Φ :
    twpc t (run env body) (λ o,
      match o with
      | Threw x => twpc t (run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler) Φ
      | _ => Φ o
      end)
    ⊢ twpc t (run env (Anf.Try body (Some (thrown, caught, handler)) None)) Φ.
  Proof.
    rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement].
    apply (twpc_catching t (run env body) (λ x v, run (Anf.with_val (Anf.with_exn env thrown x) caught v) handler)).
  Qed.

  (** `Try body None (Some last)` (`try body finally last`). *)
  Lemma twpc_try_finally t env body last Φ :
    twpc t (run env body) (λ o, twpc t (run env last) (λ o', match o' with Ok _ => Φ o | _ => Φ o' end))
    ⊢ twpc t (run env (Anf.Try body None (Some last))) Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement]. apply twpc_finally. Qed.

  (** `Try body (Some (thrown, caught, handler)) (Some last)` (`try body catch handler finally last`): `M` is
      what holds after the body and its handler, before the finaliser. *)
  Lemma twpc_try_catch_finally t env body thrown caught handler last (M : outcome val → iProp Σ) Φ :
    twpc t (run env body) (λ o,
      match o with
      | Threw x => twpc t (run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler) M
      | _ => M o
      end) -∗
    (∀ o, M o -∗ twpc t (run env last) (λ o', match o' with Ok _ => Φ o | _ => Φ o' end)) -∗
    twpc t (run env (Anf.Try body (Some (thrown, caught, handler)) (Some last))) Φ.
  Proof.
    iIntros "Hbody Hlast". rewrite (Anf.run_statement T env (Anf.Try _ _ _)). cbn [Anf.statement].
    iApply twpc_finally. iApply (twpP_wand with "[Hbody]").
    { by iApply (twpc_catching t (run env body)
        (λ x v, run (Anf.with_val (Anf.with_exn env thrown x) caught v) handler)). }
    iIntros (o) "HM". by iApply "Hlast".
  Qed.

  (** The loop of a `While`, as the machine runs it, turn after turn (`Anf.turn`), from the invariant at the
      bound `n`. *)
  Lemma twpc_turns t (condition body : program (outcome val)) (Invariant Continue : nat → iProp Σ) Φ (n : nat) :
    □ (∀ n, Invariant n -∗ twpc t condition (after_condition (Continue n) Φ)) -∗
    □ (∀ n, Continue n -∗ twpc t body (after_body (∃ m : nat, ⌜(m < n)%nat⌝ ∗ Invariant m) Φ)) -∗
    Invariant n -∗ twpc t (Loop (Anf.turn condition body) tt (λ o, Done o)) Φ.
  Proof.
    induction n as [n IH] using lt_wf_ind. iIntros "#Hcondition #Hbody HI".
    iApply twpc_turn. unfold unfold_loop, Anf.turn.
    iApply twpP_then. iApply twpP_then. iApply (twpP_wand with "[HI]"); [by iApply "Hcondition" |].
    iIntros ([v | e | v from]) "H"; simpl; [| by do 2 iApply twpP_done ..].
    destruct v; try done. destruct b; simpl; [| by do 2 iApply twpP_done].
    iApply twpP_then. iApply (twpP_wand with "[H]"); [by iApply "Hbody" |].
    iIntros ([v | e | v from]) "H"; simpl; [| by do 2 iApply twpP_done ..].
    iApply twpP_done. iDestruct "H" as (m Hm) "HI". by iApply (IH m Hm with "Hcondition Hbody HI").
  Qed.

  (** `While condition body`: `Invariant n` holds at the head of the loop, where `n` bounds the turns that
      are left; `Continue n` holds where the condition gave `true`; a turn of the body leaves the invariant
      at a smaller bound. So the loop ends. *)
  Lemma twpc_while t env condition body (Invariant Continue : nat → iProp Σ) Φ (n : nat) :
    □ (∀ n, Invariant n -∗ twpc t (run env condition) (after_condition (Continue n) Φ)) -∗
    □ (∀ n, Continue n -∗
         twpc t (run env body) (after_body (∃ m : nat, ⌜(m < n)%nat⌝ ∗ Invariant m) Φ)) -∗
    Invariant n -∗ twpc t (run env (Anf.While condition body)) Φ.
  Proof. rewrite (Anf.run_statement T env (Anf.While condition body)) /=. apply twpc_turns. Qed.

  (** ** A call entered *)

  (** The code's functions: what each call runs. *)
  Context (u : Anf.functions) (coded : bodies known = Anf.bodies T u).

  (** A function's steps, then how the call ends (`Entry.left`). *)
  Lemma twpc_left t (body : program (outcome val)) k Φ :
    twpc t body (leaving k Φ) ⊢ twpc t (and_then body (left k)) Φ.
  Proof.
    iIntros "H". iApply twpP_then. iApply (twpP_wand with "H").
    iIntros ([v | x | v from]) "H"; unfold left, leave; simpl; [by iApply twpP_done ..|].
    iDestruct "H" as "[-> H]". rewrite String.eqb_refl. by iApply twpP_done.
  Qed.

  (** A method called on an object or on a module: its function, from its first step. *)
  Lemma twpc_method t (s : sym) (on : val) (args : list val) cls d b Φ :
    class_of_object on = Some cls → Meaning.captured on = ok [] →
    match on with VCode _ => False | _ => True end →
    impl T cls s = Some d → Anf.fn_method u (def_sym d) = Some b →
    twpc t (Anf.enter T (Some on) [] args b) (leaving (key (def_sym d)) Φ)
    ⊢ twpc t (Conforms.run known (Method s) (VList (on :: args))) Φ.
  Proof.
    intros Hcls Hcap Hon Himpl Hfn.
    rewrite (enter_method T known u coded s on args cls d b Hcls Hcap Hon Himpl Hfn). apply twpc_left.
  Qed.

  (** A method called by the name of one it overrides: the call by its own name. *)
  Lemma twpc_overridden t (s s' : sym) (on : val) (args : list val) cls d b Φ :
    class_of_object on = Some cls → match on with VCode _ => False | _ => True end →
    impl T cls s = Some d → impl T cls s' = Some d → Anf.fn_method u (def_sym d) = Some b →
    twpc t (Conforms.run known (Method s') (VList (on :: args))) Φ
    ⊢ twpc t (Conforms.run known (Method s) (VList (on :: args))) Φ.
  Proof.
    intros Hcls Hon Hs Hs' Hfn.
    by rewrite (enter_overridden T known u coded s s' on args cls d b Hcls Hon Hs Hs' Hfn).
  Qed.

  (** A value of an object's class called as a member: the field read, with any part of the object. *)
  Lemma twpc_value t (s : sym) cls r name dq fields v Φ :
    Anf.member T u s (VObj (Ref cls r)) [] = leave "" (Meaning.get_field (VObj (Ref cls r)) name) →
    field fields name = Some v → writer fields name = None →
    r ↦obj{dq} (cls, fields) -∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr v)) -∗
    twpc t (Conforms.run known (Method s) (VList [VObj (Ref cls r)])) Φ.
  Proof.
    iIntros (Hm Hf Hw) "Hr HΦ". rewrite (enter_value T known u coded s cls r name Hm).
    unfold leave, Meaning.get_field, perform. cbn [and_then].
    twpc_perform. iApply (twp_obj_get with "Hr"); [done | done |]. iIntros "Hr".
    simpl. iApply twpP_done. by iApply "HΦ".
  Qed.

  (** A function value called: its function, from its first step. *)
  Lemma twpc_function t (d : tree) (sc : scope) g (args : list val) s b Φ :
    body_of d = Some (Ident s) → Anf.fn_lambda u s = Some b →
    twpc t (Anf.enter T None sc args b) (leaving (key (def_sym d)) Φ)
    ⊢ twpc t (Conforms.run known (Fn d sc g) (VList args)) Φ.
  Proof. intros Hbody Hfn. rewrite (enter_function T known u coded d sc g args s b Hbody Hfn). apply twpc_left. Qed.

  (** A class's initialiser, run on an object just made: its function, from its first step. *)
  Lemma twpc_init t (cls : string) (this : val) (args : list val) b Φ :
    Anf.fn_init u cls = Some b → Meaning.captured this = ok [] →
    twpc t (Anf.enter T (Some this) [] args b) (leaving "" Φ)
    ⊢ twpc t (Conforms.run known (Init cls) (VList (this :: args))) Φ.
  Proof. intros Hfn Hcap. rewrite (enter_init T known u coded cls this args b Hfn Hcap). apply twpc_left. Qed.

  (** An argument passed by name, run: its function, from its first step. *)
  Lemma twpc_thunk t (s : sym) (sc : scope) (arg : val) b Φ :
    Anf.fn_thunk u s = Some b →
    twpc t (Anf.enter T None sc [] b) (leaving "" Φ) ⊢ twpc t (Conforms.run known (Thunk (Ident s) sc) arg) Φ.
  Proof. intros Hfn. rewrite (enter_thunk T known u coded s sc arg b Hfn). apply twpc_left. Qed.

End statements.
