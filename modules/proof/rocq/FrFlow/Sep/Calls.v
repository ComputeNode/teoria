(** The logic's rules for a call of the code: the function a call runs, entered, and a function's triple used
    where the function is called.

    A function has one statement, of its call: `P ⊢ wpc t (Conforms.run known c arg) E Ψ`. It is proven by
    entering the function (`wpc_method`, `wpc_function`, `wpc_init`, `wpc_thunk`, by the equations of
    `Code/Entry.v`) and going through its statements (`Sep/Statements.v`), and used at a call by `wpc_called`,
    with whatever the triple does not name kept beside it. *)

From iris.proofmode Require Import proofmode.
From Stdlib Require Import List.
From FrFlow.Jvm Require Import Prog.
From FrFlow.Sep Require Export Statements.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Export Entry.
From FrFlow.Code Require Anf Prims.

(** What a function's steps leave, as what the call gives: its value, or what it threw; a `return` is of the
    method `k` the function is. *)
Definition leaving {Σ : gFunctors} (k : string) (Φ : res → iProp Σ) (o : outcome val) : iProp Σ :=
  match o with
  | Ok v => Φ (inr v)
  | Threw x => Φ (inl x)
  | Returning v from => ⌜from = k⌝ ∗ Φ (inr v)
  end.

Section calls.
  Context `{!jvmGS code obj Σ}.
  Context (T : table) (known : classes).
  Context (named : String.string → list val → option (Machine.program code obj (Machine.res code obj))).

  (** The code's functions: what each call runs. *)
  Context (u : Anf.functions) (coded : bodies known = Anf.bodies T u).

  (** Weakest precondition of code: of a program, with the code's calls run by `Conforms.run known`. *)
  Abbreviation wpc := (wpP (Conforms.run known) named).

  (** A function's steps, then how the call ends (`Entry.left`). *)
  Lemma wpc_left t (body : program (outcome val)) k E Φ :
    wpc t body E (leaving k Φ) ⊢ wpc t (and_then body (left k)) E Φ.
  Proof.
    iIntros "H". iApply wpP_then. iApply (wpP_wand with "H").
    iIntros ([v | x | v from]) "H"; unfold left, leave; simpl; [by iApply wpP_done ..|].
    iDestruct "H" as "[-> H]". rewrite String.eqb_refl. by iApply wpP_done.
  Qed.

  (** A method called on an object or on a module: its function, from its first step. *)
  Lemma wpc_method t (s : sym) (on : val) (args : list val) cls d b E Φ :
    class_of_object on = Some cls → Meaning.captured on = ok [] →
    match on with VCode _ => False | _ => True end →
    impl T cls s = Some d → Anf.fn_method u (def_sym d) = Some b →
    wpc t (Anf.enter T (Some on) [] args b) E (leaving (key (def_sym d)) Φ)
    ⊢ wpc t (Conforms.run known (Method s) (VList (on :: args))) E Φ.
  Proof.
    intros Hcls Hcap Hon Himpl Hfn.
    rewrite (enter_method T known u coded s on args cls d b Hcls Hcap Hon Himpl Hfn). apply wpc_left.
  Qed.

  (** A method called by the name of one it overrides: the call by its own name. *)
  Lemma wpc_overridden t (s s' : sym) (on : val) (args : list val) cls d b E Φ :
    class_of_object on = Some cls → match on with VCode _ => False | _ => True end →
    impl T cls s = Some d → impl T cls s' = Some d → Anf.fn_method u (def_sym d) = Some b →
    wpc t (Conforms.run known (Method s') (VList (on :: args))) E Φ
    ⊢ wpc t (Conforms.run known (Method s) (VList (on :: args))) E Φ.
  Proof.
    intros Hcls Hon Hs Hs' Hfn.
    by rewrite (enter_overridden T known u coded s s' on args cls d b Hcls Hon Hs Hs' Hfn).
  Qed.

  (** A function value called: its function, from its first step. *)
  Lemma wpc_function t (d : tree) (sc : scope) g (args : list val) s b E Φ :
    body_of d = Some (Ident s) → Anf.fn_lambda u s = Some b →
    wpc t (Anf.enter T None sc args b) E (leaving (key (def_sym d)) Φ)
    ⊢ wpc t (Conforms.run known (Fn d sc g) (VList args)) E Φ.
  Proof.
    intros Hbody Hfn. rewrite (enter_function T known u coded d sc g args s b Hbody Hfn). apply wpc_left.
  Qed.

  (** A class's initialiser, run on an object just made: its function, from its first step. *)
  Lemma wpc_init t (cls : string) (this : val) (args : list val) b E Φ :
    Anf.fn_init u cls = Some b → Meaning.captured this = ok [] →
    wpc t (Anf.enter T (Some this) [] args b) E (leaving "" Φ)
    ⊢ wpc t (Conforms.run known (Init cls) (VList (this :: args))) E Φ.
  Proof. intros Hfn Hcap. rewrite (enter_init T known u coded cls this args b Hfn Hcap). apply wpc_left. Qed.

  (** An argument passed by name, run: its function, from its first step. *)
  Lemma wpc_thunk t (s : sym) (sc : scope) (arg : val) b E Φ :
    Anf.fn_thunk u s = Some b →
    wpc t (Anf.enter T None sc [] b) E (leaving "" Φ) ⊢ wpc t (Conforms.run known (Thunk (Ident s) sc) arg) E Φ.
  Proof. intros Hfn. rewrite (enter_thunk T known u coded s sc arg b Hfn). apply wpc_left. Qed.

  (** A call, by what is proven of the program it runs: what follows it has what that program leaves, and
      whatever the proof of the call was not given (the frame). *)
  Lemma wpc_called {A} t (c : code) arg (k : Machine.res code obj → program A) E Ψ Φ :
    ▷ wpc t (Conforms.run known c arg) E Ψ -∗ ▷ (∀ r, Ψ r -∗ wpc t (k r) E Φ) -∗
    wpc t (Call c arg k) E Φ.
  Proof. iIntros "H K". iApply wpc_call. iNext. iApply wpP_then. iApply (wpP_wand with "H K"). Qed.

  (** A call, by the triple of the function it runs: the triple is stated once, of the call, and used at each
      place the function is called. *)
  Lemma wpc_called_by {A} t (c : code) arg (k : Machine.res code obj → program A) E (P : iProp Σ) Ψ Φ :
    (P ⊢ wpc t (Conforms.run known c arg) E Ψ) →
    ▷ P -∗ ▷ (∀ r, Ψ r -∗ wpc t (k r) E Φ) -∗ wpc t (Call c arg k) E Φ.
  Proof. iIntros (Htriple) "HP K". iApply (wpc_called with "[HP] K"). iNext. by iApply Htriple. Qed.

End calls.
