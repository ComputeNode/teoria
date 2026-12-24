(** A step of a thread of calls, as what it did.

    A step is said by what was done, with the values themselves (`action`): a call responded, a call made, an
    operation on an object. The event is the action written with the references known (`render`), and it stays
    the same however the references grow afterwards (`render_more`). `shape` is the three steps a thread of
    calls has, each with what is checked of it. `Turns.turn_shape` says every turn the machine takes is one of
    the three; the laws of an execution are proven from that (`Bridge`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** What a step did *)

(** By the thread `t`, in its call made at `i`: the call responded with `x`; a call made by the label `m`,
    showing the values `shown`; the operation `o` on an object, which gave `x` and left the state `σ`. *)
Inductive action :=
  | Responds (t : tid) (i : Z) (x : res)
  | Calls (t : tid) (i : Z) (m : string) (shown : list val)
  | Does (t : tid) (i : Z) (X : Type) (o : op X) (x : X) (σ : state).
Arguments Does t i {X} o x σ.

(** The thread that did it. *)
Definition actor (act : action) : tid :=
  match act with Responds t _ _ | Calls t _ _ _ | Does t _ _ _ _ => t end.

(** The moment at which the call it was done in was made. *)
Definition within (act : action) : Z :=
  match act with Responds _ i _ | Calls _ i _ _ | Does _ i _ _ _ => i end.

(** The values its event names. *)
Definition mentions (act : action) : list val :=
  match act with
  | Responds t _ x => VTid t :: mentioned x
  | Calls t _ _ shown => VTid t :: shown
  | Does t _ o x σ => VTid t :: op_vals σ o x
  end.

Section Steps.

  Variable T : table.
  Variable known : classes.
  Variable named : string -> list val -> option (program res).

  (** The event, written with the references `R`. *)
  Definition render (R : list (Z * val)) (act : action) : Event :=
    match act with
    | Responds t i x => Event_Respond (name_of R (VTid t)) i (response R x) []
    | Calls t i m shown => Event_Invoke (name_of R (VTid t)) (Some i) (Invocation_mk m (map (name_of R) shown))
    | Does t i o x σ => op_said T (name_of R (VTid t)) i σ R o x
    end.

  (** ** The event stays as the references grow *)

  Lemma render_more (R more : list (Z * val)) (act : action) :
    (forall v, In v (mentions act) -> has_name R v) -> render (R ++ more) act = render R act.
  Proof.
    intros H. assert (forall v, In v (mentions act) -> name_of (R ++ more) v = name_of R v) as Hn.
    { intros v Hv. apply name_of_more, H, Hv. }
    destruct act as [t i x | t i m shown | t i X o x σ]; cbn [render mentions] in *.
    - rewrite (Hn (VTid t)) by (left; reflexivity). f_equal.
      destruct x as [e | v]; cbn [response mentioned] in *; f_equal; apply Hn; right; left; reflexivity.
    - rewrite (Hn (VTid t)) by (left; reflexivity). do 2 f_equal.
      apply map_ext_in. intros v Hv. apply Hn. right. exact Hv.
    - rewrite (Hn (VTid t)) by (left; reflexivity).
      assert (forall v, In v (op_vals σ o x) -> name_of (R ++ more) v = name_of R v) as Ho.
      { intros v Hv. apply Hn. right. exact Hv. }
      clear Hn H. destruct o; cbn [op_said op_vals] in *; try reflexivity.
      + destruct x as [e | r]; [reflexivity |]. rewrite (Ho (vref cls r)) by (left; reflexivity). f_equal.
        apply map_ext_in. intros fv Hfv. f_equal. apply Ho. right. apply in_map. exact Hfv.
      + destruct x as [e | v]; [reflexivity |].
        rewrite (Ho (vref (class_in σ r) r)) by (left; reflexivity).
        rewrite (Ho v) by (right; left; reflexivity). reflexivity.
      + rewrite (Ho (vref (class_in σ r) r)) by (left; reflexivity). reflexivity.
      + rewrite (Ho (vref (class_in σ r) r)) by (left; reflexivity).
        rewrite (Ho v) by (right; left; reflexivity). reflexivity.
      + rewrite (Ho (vref (class_in σ r) r)) by (left; reflexivity). f_equal.
        destruct x as [e | [v |]]; try reflexivity. f_equal. apply Ho. right. left. reflexivity.
  Qed.

  (** ** The three steps *)

  (** A call made where the program `p` stands: of what is outside the code, by its label, running what the
      library says; of a method; of a function applied. With how the call is kept (`kind`), its label, the
      values it shows, what the laws are asked of it (`act`), the program it runs, and what follows it. *)
  Inductive calls (p : program res)
      : kind -> string -> list val -> option intent -> program res -> (res -> program res) -> Prop :=
    | calls_outside m args k lp :
        settles known p (Perform (ExtCall 0 m args) k) -> named m args = Some lp ->
        calls p (Outer m) m args None lp k
    | calls_method s on args k :
        settles known p (Call (Method s) (VList (on :: args)) k) ->
        calls p (Meth s) (label_of s) (receiver on ++ args) (Some (method_act known s on args))
          (does known (method_act known s on args)) k
    | calls_function c arg k m :
        settles known p (Call c arg k) -> applied c arg -> called_as c arg m ->
        calls p Func m (VCode c :: arguments arg) (Some (AsFunction c (arguments arg)))
          (does known (AsFunction c (arguments arg))) k.

  (** One step of the thread `t`, in its call `top` with `p` left of it and the calls `under` waiting, at the
      moment `w`: what it did, what the thread becomes, the state, and the threads started. *)
  Inductive shape (w : Z) (nxt : nat) (σ : state) (t : tid) (top : call) (p : program res)
      (under : list (call * (res -> program res))) : action -> thread -> state -> list thread -> Prop :=
    | shape_respond x :
        settles known p (Done x) -> answer_ok known top under x = true ->
        shape w nxt σ t top p under (Responds t (made top) x)
          (match under with [] => Returned t x | (c, k) :: rest => Active t c (k x) rest end)
          (match under with [] => terminate σ t | _ :: _ => σ end) []
    | shape_call kd m shown act lp k :
        calls p kd m shown act lp k -> agreed T known m shown act = true ->
        shape w nxt σ t top p under (Calls t (made top) m shown)
          (Active t (CallOf w kd) lp ((top, k) :: under)) σ []
    | shape_op X (o : op X) k x σ' :
        settles known p (Perform o k) -> (outside_ top || is_said o) = true ->
        oprun t nxt o σ = Did x σ' -> op_ok T known top σ o x = true -> op_inside T top σ' o = true ->
        shape w nxt σ t top p under (Does t (made top) o x σ') (Active t top (k x) under) σ' (started σ o).

  (** The thread that steps, once named, is written the same when the values of its event are named too. *)
  Lemma own_named (refs : list (Z * val)) (t : tid) (vs : list val) :
    name_of (extend (extend refs [VTid t]) vs) (VTid t) = name_of (extend refs [VTid t]) (VTid t).
  Proof.
    destruct (extend_more (extend refs [VTid t]) vs) as [more ->]. apply name_of_more.
    apply extend_names. left. reflexivity.
  Qed.

  (** A thread that ends leaves the objects as they were. *)
  Lemma objects_terminate (σ : state) (t : tid) : s_obj (terminate σ t) = s_obj σ.
  Proof. unfold terminate. destruct (s_th σ t); reflexivity. Qed.

  (** The objects named are objects of the heap after a thread ends as they were before. *)
  Lemma placed_terminate (σ : state) (t : tid) (vs : list val) : placed_in (terminate σ t) vs = placed_in σ vs.
  Proof. unfold placed_in. rewrite objects_terminate. reflexivity. Qed.

  (** A call the laws are asked of runs what they are asked: not the library's program. *)
  Lemma calls_does (p : program res) kd m shown x lp k : calls p kd m shown (Some x) lp k -> lp = does known x.
  Proof. intros H. inversion H; subst; reflexivity. Qed.

  (** Such a call is kept as one of the code: its steps are events. *)
  Lemma calls_inside (p : program res) kd m shown x lp k w :
    calls p kd m shown (Some x) lp k -> outside_ (CallOf w kd) = false.
  Proof. intros H. inversion H; subst; reflexivity. Qed.

End Steps.
