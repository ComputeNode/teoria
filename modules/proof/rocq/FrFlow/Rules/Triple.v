(** Triples: what a program needs of the state it starts in, and what it leaves (Hoare, 1969).

    `{{ P }} p {{ Q }}` (`triple P p Q`): from every state that meets the precondition `P`, the program `p`, run
    by one thread, ends (`Total.total`), and what it gives with the state it leaves meets the postcondition `Q`.
    A triple is total correctness. The thread may be alone or among others (`Total.interference`): the rules
    here hold in both settings.

    The rules:

    - of any program: `triple_consequence`, `triple_given`, `triple_fact`, `triple_exists`, `triple_done`,
      `triple_then`, `triple_then_value`;
    - `triple_enter`, of a function begun, and one for each form of statement (`Anf.stmt`), of the program the
      statement is (`Anf.run`): `triple_return`, `triple_bind`, `triple_operation`, `triple_if`,
      `triple_unapply`, `triple_join`, `triple_jump`, `triple_try_catch`, `triple_try_finally`,
      `triple_try_catch_finally`, `triple_while`. `Abort` has no rule: it is code with no meaning, and nothing
      is proven of a program that reaches it.

    A triple is opened by naming a state that meets its precondition (`intros σ H`): what is left is
    `Total.total` of the program from that state, which the rules of the machine's operations
    (`Rules/AloneRules.v`) and the tactics that compute the code's own steps (`Rules/Alone.v`) are of.

    The rules of the separation logic (`Sep/Statements.v`) have the same names after `wpc_`, and the same
    premises. *)

From Stdlib Require Import String List Arith Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Rules.Total.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Import ListNotations.

(** What is asked of a state: a precondition. *)
Definition assertion : Type := Machine.state code obj -> Prop.

Section Triple.

  (** The program of each call (`Conforms.run known`), and the thread that runs the program. *)
  Variable program_of : code -> val -> program res.
  Variable t : tid.
  Context {others : interference}.

  (** The triple: from every state that meets `P`, `p` ends with a result and a state that meet `Q`. *)
  Definition triple {A : Type} (P : assertion) (p : program A) (Q : A -> assertion) : Prop :=
    forall σ, P σ -> total program_of t p σ Q.

  (** The triple, as it is written. *)
  Local Notation "{{ P }} p {{ Q }}" := (triple P p Q) (at level 20, P at level 200, p at level 200, Q at level 200).

  (** ** The rules of any program *)

  (** Consequence: a stronger precondition and a weaker postcondition. *)
  Lemma triple_consequence {A} (P P' : assertion) (p : program A) (Q Q' : A -> assertion) :
    (forall σ, P' σ -> P σ) -> {{ P }} p {{ Q }} -> (forall a σ, Q a σ -> Q' a σ) -> {{ P' }} p {{ Q' }}.
  Proof. intros HP H HQ σ Hσ. eapply total_wand; [exact (H σ (HP σ Hσ)) | exact HQ]. Qed.

  (** A fact in the precondition that does not depend on the state is given to the proof. *)
  Lemma triple_given {A} (fact : Prop) (P : assertion) (p : program A) (Q : A -> assertion) :
    (fact -> {{ P }} p {{ Q }}) -> {{ fun σ => fact /\ P σ }} p {{ Q }}.
  Proof. intros H σ [Hfact Hσ]. exact (H Hfact σ Hσ). Qed.

  (** A precondition that is a fact alone, with nothing asked of the state. *)
  Lemma triple_fact {A} (fact : Prop) (p : program A) (Q : A -> assertion) :
    (fact -> {{ fun _ => True }} p {{ Q }}) -> {{ fun _ => fact }} p {{ Q }}.
  Proof. intros H σ Hσ. exact (H Hσ σ I). Qed.

  (** A precondition that holds for some `x`: the triple is proven for every `x`. *)
  Lemma triple_exists {A X} (P : X -> assertion) (p : program A) (Q : A -> assertion) :
    (forall x, {{ P x }} p {{ Q }}) -> {{ fun σ => exists x, P x σ }} p {{ Q }}.
  Proof. intros H σ [x Hσ]. exact (H x σ Hσ). Qed.

  (** A program that is done: its result meets the postcondition in the state it is in. *)
  Lemma triple_done {A} (a : A) (P : assertion) (Q : A -> assertion) :
    (forall σ, P σ -> Q a σ) -> {{ P }} Done a {{ Q }}.
  Proof. intros H σ Hσ. apply total_done. exact (H σ Hσ). Qed.

  (** Sequence: the postcondition `R` of the first program is the precondition of what follows. *)
  Lemma triple_then {A B} (P : assertion) (R : A -> assertion) (p : program A) (f : A -> program B)
      (Q : B -> assertion) :
    {{ P }} p {{ R }} -> (forall a, {{ R a }} f a {{ Q }}) -> {{ P }} and_then p f {{ Q }}.
  Proof.
    intros Hp Hf σ Hσ. apply total_then. eapply total_wand; [exact (Hp σ Hσ) |].
    intros a σ' Ha. exact (Hf a σ' Ha).
  Qed.

  (** The outcomes that are no value (an exception thrown, a `return` on its way out of its method) pass a
      program that waits for a value: where `R` holds of one, `Q` holds of it. *)
  Definition escapes {A B} (R : outcome A -> assertion) (Q : outcome B -> assertion) : Prop :=
    forall σ, (forall e, R (Threw e) σ -> Q (Threw e) σ) /\
              (forall v from, R (Returning v from) σ -> Q (Returning v from) σ).

  (** Sequence on a value (`x <~ m ;; f x`): `f` runs where `m` gave a value; another outcome is the result. *)
  Lemma triple_then_value {A B} (P : assertion) (R : outcome A -> assertion) (m : program (outcome A))
      (f : A -> program (outcome B)) (Q : outcome B -> assertion) :
    {{ P }} m {{ R }} -> (forall a, {{ R (Ok a) }} f a {{ Q }}) -> escapes R Q ->
    {{ P }} and_then_value m f {{ Q }}.
  Proof.
    intros Hm Hf Hesc. unfold and_then_value. eapply triple_then; [exact Hm |].
    intros [a | e | v from].
    - exact (Hf a).
    - apply triple_done. intros σ. apply (Hesc σ).
    - apply triple_done. intros σ. apply (Hesc σ).
  Qed.

  (** ** One rule for each form of statement *)

  Variable T : table.
  (** The program of a statement of the code. *)
  Local Notation run := (Anf.run T).

  (** A function begun (`Anf.enter`): its body, in the environment it begins in (`Anf.entry`). *)
  Lemma triple_enter (P : assertion) this sc args f (Q : outcome val -> assertion) :
    List.length args = List.length (Anf.f_params f) ->
    {{ P }} run (Anf.entry this sc (Anf.f_params f) args) (Anf.f_body f) {{ Q }} ->
    {{ P }} Anf.enter T this sc args f {{ Q }}.
  Proof.
    intros Hsize H. rewrite Anf.enter_entering. unfold Anf.entering.
    rewrite (proj2 (Nat.eqb_eq _ _) Hsize). exact H.
  Qed.

  (** `Return a`: the value the atom names meets the postcondition. *)
  Lemma triple_return (P : assertion) env a (Q : outcome val -> assertion) :
    Anf.bound env a = true -> (forall σ, P σ -> Q (Ok (Anf.eval_atom env a)) σ) ->
    {{ P }} run env (Anf.Return a) {{ Q }}.
  Proof. intros Hb H. rewrite Anf.run_statement. cbn. rewrite Hb. apply triple_done. exact H. Qed.

  (** `Bind x p next` (`val x = p ; next`): `next` runs with `x` bound to the value `p` gave. *)
  Lemma triple_bind (P : assertion) (R : outcome val -> assertion) env x p next (Q : outcome val -> assertion) :
    {{ P }} run env p {{ R }} ->
    (forall v, {{ R (Ok v) }} run (Anf.with_val env x v) next {{ Q }}) ->
    escapes R Q ->
    {{ P }} run env (Anf.Bind x p next) {{ Q }}.
  Proof. intros Hp Hnext Hesc. rewrite Anf.run_statement. cbn. eapply triple_then_value; eassumption. Qed.

  (** `Op p`: the program of the operation (`Anf.exec_prim`), which the rules of the operations are of. *)
  Lemma triple_operation (P : assertion) env p (Q : outcome val -> assertion) :
    forallb (Anf.bound env) (Anf.prim_atoms p) = true ->
    {{ P }} Anf.exec_prim T env p {{ Q }} -> {{ P }} run env (Anf.Op p) {{ Q }}.
  Proof. intros Hb H. rewrite Anf.run_statement. cbn. rewrite Hb. exact H. Qed.

  (** `If a yes no`: the branch the truth value of `a` chooses. *)
  Lemma triple_if (P : assertion) env a (b : bool) yes no (Q : outcome val -> assertion) :
    Anf.bound env a = true -> Anf.eval_atom env a = VBool b ->
    {{ P }} run env (if b then yes else no) {{ Q }} ->
    {{ P }} run env (Anf.If a yes no) {{ Q }}.
  Proof.
    intros Hb Ha H. rewrite (Anf.run_statement T env (Anf.If a yes no)). cbn. rewrite Hb, Ha. cbn.
    destruct b; exact H.
  Qed.

  (** `Unapply n a names found missed` (a pattern with an extractor): `found` with the parts bound where the
      extractor took the value, `missed` where it did not. *)
  Lemma triple_unapply (P : assertion) (R : outcome (option (list val)) -> assertion) env n a names found missed
      (Q : outcome val -> assertion) :
    Anf.bound env a = true ->
    {{ P }} Prims.unapplied T n (Anf.eval_atom env a) {{ R }} ->
    (forall parts, {{ R (Ok (Some parts)) }} run (Anf.with_vals env names parts) found {{ Q }}) ->
    {{ R (Ok None) }} run env missed {{ Q }} ->
    (forall parts σ, R (Ok (Some parts)) σ -> List.length parts = List.length names) ->
    escapes R Q ->
    {{ P }} run env (Anf.Unapply n a names found missed) {{ Q }}.
  Proof.
    intros Hb Hparts Hfound Hmissed Hsize Hesc. rewrite Anf.run_statement. cbn. rewrite Hb. cbn.
    eapply triple_then_value; [exact Hparts | | exact Hesc].
    intros [parts |]; [| exact Hmissed].
    intros σ Hσ. rewrite (proj2 (Nat.eqb_eq _ _) (Hsize parts σ Hσ)). exact (Hfound parts σ Hσ).
  Qed.

  (** `Join x shared next` (a join point): `next`, with `x` naming the program of `shared`. *)
  Lemma triple_join (P : assertion) env x shared next (Q : outcome val -> assertion) :
    {{ P }} run (Anf.with_join env x (run env shared)) next {{ Q }} ->
    {{ P }} run env (Anf.Join x shared next) {{ Q }}.
  Proof. intros H. rewrite Anf.run_statement. exact H. Qed.

  (** `Jump x`: the program the join point `x` names. *)
  Lemma triple_jump (P : assertion) env x shared (Q : outcome val -> assertion) :
    Anf.assoc (Anf.e_joins env) x = Some shared -> {{ P }} shared {{ Q }} ->
    {{ P }} run env (Anf.Jump x) {{ Q }}.
  Proof. intros Hx H. rewrite Anf.run_statement. cbn. rewrite Hx. exact H. Qed.

  (** A body with a handler (`Anf.catching`): the handler runs where the body threw; another outcome of the
      body is the result. *)
  Lemma triple_catching (P : assertion) (R : outcome val -> assertion) body handler
      (Q : outcome val -> assertion) :
    {{ P }} body {{ R }} ->
    (forall x, {{ R (Threw x) }} handler x (exception_value x) {{ Q }}) ->
    (forall σ, (forall v, R (Ok v) σ -> Q (Ok v) σ) /\
               (forall v from, R (Returning v from) σ -> Q (Returning v from) σ)) ->
    {{ P }} Anf.catching body handler {{ Q }}.
  Proof.
    intros Hbody Hhandler Hrest. unfold Anf.catching. eapply triple_then; [exact Hbody |].
    intros [v | x | v from].
    - apply triple_done. intros σ. apply (Hrest σ).
    - rewrite exn_val_gives. cbn. exact (Hhandler x).
    - apply triple_done. intros σ. apply (Hrest σ).
  Qed.

  (** A body with a finaliser (`Anf.finally`): the finaliser runs however the body ended. The result is the
      body's where the finaliser gave a value, and the finaliser's where it threw or returned. *)
  Lemma triple_finally (P : assertion) (R : outcome val -> assertion) body last (Q : outcome val -> assertion) :
    {{ P }} body {{ R }} ->
    (forall o, {{ R o }} last {{ fun o' σ => match o' with Ok _ => Q o σ | _ => Q o' σ end }}) ->
    {{ P }} Anf.finally body last {{ Q }}.
  Proof.
    intros Hbody Hlast. unfold Anf.finally. eapply triple_then; [exact Hbody |].
    intros o. eapply triple_then; [exact (Hlast o) |].
    intros [v | e | v from]; apply triple_done; intros σ H; exact H.
  Qed.

  (** `Try body (Some (thrown, caught, handler)) None` (`try body catch handler`). *)
  Lemma triple_try_catch (P : assertion) (R : outcome val -> assertion) env body thrown caught handler
      (Q : outcome val -> assertion) :
    {{ P }} run env body {{ R }} ->
    (forall x, {{ R (Threw x) }}
       run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler {{ Q }}) ->
    (forall σ, (forall v, R (Ok v) σ -> Q (Ok v) σ) /\
               (forall v from, R (Returning v from) σ -> Q (Returning v from) σ)) ->
    {{ P }} run env (Anf.Try body (Some (thrown, caught, handler)) None) {{ Q }}.
  Proof. intros Hbody Hhandler Hrest. rewrite Anf.run_statement. cbn. eapply triple_catching; eassumption. Qed.

  (** `Try body None (Some last)` (`try body finally last`). *)
  Lemma triple_try_finally (P : assertion) (R : outcome val -> assertion) env body last
      (Q : outcome val -> assertion) :
    {{ P }} run env body {{ R }} ->
    (forall o, {{ R o }} run env last {{ fun o' σ => match o' with Ok _ => Q o σ | _ => Q o' σ end }}) ->
    {{ P }} run env (Anf.Try body None (Some last)) {{ Q }}.
  Proof. intros Hbody Hlast. rewrite Anf.run_statement. cbn. eapply triple_finally; eassumption. Qed.

  (** `Try body (Some (thrown, caught, handler)) (Some last)` (`try body catch handler finally last`): `M` is
      what holds after the body and its handler, before the finaliser. *)
  Lemma triple_try_catch_finally (P : assertion) (R M : outcome val -> assertion) env body thrown caught handler
      last (Q : outcome val -> assertion) :
    {{ P }} run env body {{ R }} ->
    (forall x, {{ R (Threw x) }}
       run (Anf.with_val (Anf.with_exn env thrown x) caught (exception_value x)) handler {{ M }}) ->
    (forall σ, (forall v, R (Ok v) σ -> M (Ok v) σ) /\
               (forall v from, R (Returning v from) σ -> M (Returning v from) σ)) ->
    (forall o, {{ M o }} run env last {{ fun o' σ => match o' with Ok _ => Q o σ | _ => Q o' σ end }}) ->
    {{ P }} run env (Anf.Try body (Some (thrown, caught, handler)) (Some last)) {{ Q }}.
  Proof.
    intros Hbody Hhandler Hrest Hlast. rewrite Anf.run_statement. cbn.
    eapply triple_finally; [eapply triple_catching; eassumption | exact Hlast].
  Qed.

  (** What a loop's condition must leave: `Continue` where it gave `true`, the loop's result (the unit value)
      where it gave `false`, and its own outcome where it threw or returned. A condition gives no other value. *)
  Definition after_condition (Continue : assertion) (Q : outcome val -> assertion) (o : outcome val) : assertion :=
    fun σ =>
      match o with
      | Ok (VBool true) => Continue σ
      | Ok (VBool false) => Q (Ok VUnit) σ
      | Ok _ => False
      | _ => Q o σ
      end.

  (** What a loop's body must leave: `Again` where it gave a value, and its own outcome where it threw or
      returned. *)
  Definition after_body (Again : assertion) (Q : outcome val -> assertion) (o : outcome val) : assertion :=
    fun σ => match o with Ok _ => Again σ | _ => Q o σ end.

  (** `While condition body`: `Invariant n` holds at the head of the loop, where `n` bounds the turns that
      are left; `Continue n` holds where the condition gave `true`; a turn of the body leaves the invariant
      at a smaller bound. So the loop ends. *)
  Lemma triple_while (Invariant Continue : nat -> assertion) env condition body (Q : outcome val -> assertion) :
    (forall n, {{ Invariant n }} run env condition {{ after_condition (Continue n) Q }}) ->
    (forall n, {{ Continue n }} run env body {{ after_body (fun σ => exists m, m < n /\ Invariant m σ) Q }}) ->
    {{ fun σ => exists n, Invariant n σ }} run env (Anf.While condition body) {{ Q }}.
  Proof.
    intros Hcondition Hbody σ [n Hσ]. revert σ Hσ.
    induction n as [n IH] using lt_wf_ind. intros σ Hσ.
    rewrite Anf.run_statement. cbn. apply total_loop. unfold unfold_loop, Anf.turn.
    apply total_then, total_then. eapply total_wand; [exact (Hcondition n σ Hσ) |].
    intros [v | e | v from] σ1 H1; cbn in H1.
    - destruct v; try contradiction. destruct b.
      + apply total_then. eapply total_wand; [exact (Hbody n σ1 H1) |].
        intros [v | e | v from] σ2 H2; cbn in H2.
        * destruct H2 as (m & Hm & H2). apply total_done. specialize (IH m Hm σ2 H2).
          rewrite Anf.run_statement in IH. exact IH.
        * apply total_done, total_done. exact H2.
        * apply total_done, total_done. exact H2.
      + apply total_done, total_done. exact H1.
    - apply total_done, total_done. exact H1.
    - apply total_done, total_done. exact H1.
  Qed.

End Triple.
