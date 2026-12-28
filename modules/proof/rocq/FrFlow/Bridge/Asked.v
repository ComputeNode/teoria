(** What is asked of a run, as a check of its history.

    An execution of the code (`Conforms`) says more of a call than the machine's step does: that the arguments
    of a method of the code are of its parameters' types, that what a call gives is of the type its signature
    says, that an object named is one that was made, with the class it is named with. The machine does not
    check these: the JVM does, when it loads the code. Here each is a check of the history (`asked`), computed
    from the history alone: what the laws of an execution are proven from, of a run whose history passes.

    - A call begun is one an execution has (`Events.shown`), and runs what the laws of calls say a call of its
      label on its values runs (`Checks.agreed`). A method taken as what a thread runs is called by no call of
      the code's.
    - A call's result is of the type its label says, where a call of the code waits for it.
    - A call of the code performs, itself, only operations on objects of the code; what the library runs for a
      definition from outside touches no object that only the code touches.
    - A variable is made with its one field, and read and written there; what a call of the code reads of a
      field is of the field's class.
    - Each object an event names was made, with the class it is named with (`placed`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

#[local] Arguments Follows.inside {code obj} t past.
#[local] Arguments begins {code obj} e.

Section Asked.

  Variable T : table.
  Variable known : classes.

  (** The state the run began in. *)
  Variable σ0 : state.

  (** ** The calls of a history *)

  (** The event that begins the call numbered `c`. *)
  Fixpoint beginning (h : mhistory) (c : nat) : option mevent :=
    match h with
    | [] => None
    | (_, e) :: rest =>
        match begins e with
        | Some c' => if Nat.eqb c' c then Some e else beginning rest c
        | None => beginning rest c
        end
    end.

  (** Whether the call numbered `c` is one of the code: a call of a closure. A call of a definition from outside
      runs what the library says, and its steps are the JDK's own. *)
  Definition of_the_code (h : mhistory) (c : nat) : bool :=
    match beginning h c with Some (Began _ _ _) => true | _ => false end.

  (** Whether the thread `t` is in no call of the code's: in none, or in one of a definition from outside. *)
  Definition outside (h : mhistory) (t : tid) : bool :=
    match Follows.inside t h with c :: _ => negb (of_the_code h c) | [] => true end.

  (** Whether the call that made the innermost call of `t` is no call of the code's. *)
  Definition caller_outside (h : mhistory) (t : tid) : bool :=
    match Follows.inside t h with _ :: c :: _ => negb (of_the_code h c) | _ => true end.

  (** Whether the result of the call numbered `c` is of the type its label says. *)
  Definition typed_end (h : mhistory) (c : nat) (x : res) : bool :=
    match beginning h c with
    | Some (BeganLabelled _ m _) => returns_b known m x
    | Some (Began _ (Method s) _) | Some (Began _ (Bound s _) _) => returns_b known (label_of s) x
    | _ => true
    end.

  (** ** What is asked *)

  (** Each object named was made, with the class it is named with. *)
  Definition placed (h : mhistory) (vs : list val) : bool :=
    forallb (fun v => match v with
      | VObj (Ref c r) => match class_of_place σ0 h r with Some cls => String.eqb cls c | None => false end
      | _ => true
      end) vs.

  (** An object named in a list that passes `placed` has its class in the history. *)
  Lemma placed_some (h : mhistory) (vs : list val) (c : string) (r : nat) :
    placed h vs = true -> In (vref c r) vs -> class_of_place σ0 h r = Some c.
  Proof.
    unfold placed. rewrite forallb_forall. intros Hp Hin. specialize (Hp _ Hin). cbn in Hp.
    destruct (class_of_place σ0 h r) as [cls |]; [| discriminate Hp]. apply String.eqb_eq in Hp. subst.
    reflexivity.
  Qed.

  (** An operation on an object is one an execution has: a variable is made with its one field, and read and
      written there; what a call of the code reads of a field is of the field's class. `out` says the thread
      is in no call of the code's; `cls` is the class of the object at each place. *)
  Definition op_ok {X : Type} (out : bool) (cls : nat -> string) (o : op X) : X -> bool :=
    match o in Machine.op _ _ X return X -> bool with
    | ObjNew c fields => fun _ =>
        negb (is_var c) || match fields with [(f, _)] => String.eqb f var_field | _ => false end
    | ObjGet r f => fun x =>
        (negb (is_var (cls r)) || String.eqb f var_field) &&
        (out || match x with inr v => field_typed_b T known (cls r) f v | inl _ => true end)
    | ObjSet r f _ => fun _ => negb (is_var (cls r)) || String.eqb f var_field
    | _ => fun _ => true
    end.

  (** An operation on an object that only the code touches (`Conforms.private_b`) is in a call of the code. *)
  Definition op_inside {X : Type} (out : bool) (cls : nat -> string) (o : op X) : bool :=
    negb out ||
    match o with
    | ObjNew c _ => negb (private_b T c)
    | ObjGet r _ | ObjMark r _ | ObjSet r _ _ | Enter r _ _ => negb (private_b T (cls r))
    | _ => true
    end.

  (** What is asked of `e`, done by the thread `t` after the history `h`. *)
  Definition asked_at (h : mhistory) (t : tid) (e : mevent) : bool :=
    match e with
    | Began _ f arg =>
        match shown known f arg with
        | Some (m, vs, act) =>
            agreed T known m vs (Some act) && placed h vs &&
            match f with Bound _ _ => outside h t | _ => true end
        | None => false
        end
    | BeganLabelled _ label args => agreed T known label args None && placed h args
    | Tracing.Returned c r => (caller_outside h t || typed_end h c r) && placed h (mentioned r)
    | Performed o x =>
        let after := h ++ [(t, e)] in
        (outside h t || is_said o) && op_ok (outside h t) (class_in σ0 h) o x &&
        op_inside (outside h t) (class_in σ0 after) o && placed after (op_vals (class_in σ0 after) o x)
    end.

  (** What is asked of a history given latest event first: of each event, after those before it. *)
  Fixpoint asked_back (latest_first : mhistory) : bool :=
    match latest_first with
    | [] => true
    | (t, e) :: older => asked_back older && asked_at (rev older) t e
    end.

  (** What is asked of a history. *)
  Definition asked (h : mhistory) : bool := asked_back (rev h).

  (** With one more event: what was asked, and what is asked of the event. *)
  Lemma asked_more (h : mhistory) (t : tid) (e : mevent) :
    asked (h ++ [(t, e)]) = asked h && asked_at h t e.
  Proof. unfold asked. rewrite rev_unit. cbn. rewrite rev_involutive. reflexivity. Qed.

  (** What is asked of a history is asked of each of its events, after those before it. *)
  Lemma asked_each (h before after : mhistory) (t : tid) (e : mevent) :
    asked h = true -> h = before ++ (t, e) :: after -> asked before = true /\ asked_at before t e = true.
  Proof.
    revert h. induction after as [| x after IH] using rev_ind; intros h H ->.
    - rewrite asked_more in H. apply andb_true_iff in H. exact H.
    - destruct x as [t' e']. rewrite app_comm_cons, app_assoc, asked_more in H.
      apply andb_true_iff in H as [H _]. exact (IH _ H eq_refl).
  Qed.

End Asked.
