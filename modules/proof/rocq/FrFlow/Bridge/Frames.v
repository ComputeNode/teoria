(** A thread as the calls it is in, and what an execution asks of each step.

    The machine of `FrFlow.Jvm.Machine` runs a call of the code in place: what the method does and what follows
    the call become one program. An execution (`Conforms`) has the call as an event, the caller waiting for its
    response. To prove that a run of the machine is an execution, a thread of the machine is read here as the
    calls it is in (`thread`): the call on top, with what is left of its program, and under it each caller with
    what it does once answered. A step of such a thread (`Steps.shape`) is one event of an execution:

    - a call of a method or of a function of the code is made: the caller waits, and the call is on top;
    - a call of what is outside the code, named by its label, is made the same way: on top is the program the
      library has for the label, whose steps are the JDK's own and are no events, but for the objects of the
      code it makes, reads and writes, and for the functions it applies;
    - an operation on an object of the code is its event;
    - a call that ends responds, and its caller goes on.

    What makes no event in an execution makes no step: a loop's turn, an initialiser run where an object is
    made, an argument a primitive takes by name (`Conforms.settles`).

    The checks here are those a step must pass (`Checks`): the values are of the types the code says, a call
    runs what the laws of `Conforms` say a call of its label runs, each object named is of its class, a
    variable is read and written as the one field it is. `Observed` runs the machine and makes these checks;
    a step that fails one stops the run, saying why.

    Nothing here runs: this file is the vocabulary of the proof. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Frames.

  Variable T : table.
  Variable known : classes.

  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).

  (** What a call runs: the program the code has for it (`Conforms.run`). *)
  Local Abbreviation run := (Conforms.run known).

  (** ** Threads *)

  (** How a call was made: by nothing of the execution (a thread's first); by its label, running what the
      library says; as a method, by its definition; as a function applied. *)
  Inductive kind := Root | Outer (label : string) | Meth (s : sym) | Func.

  (** A call: the moment it was made at, and how. A thread's first call is made before any moment. *)
  Record call := CallOf { made : Z; kind_ : kind }.

  (** A call that runs the library's program: its steps are the JDK's own. *)
  Definition outside_ (c : call) : bool :=
    match kind_ c with Root | Outer _ => true | Meth _ | Func => false end.

  (** What the call's result is, by how it was made: of the type its label says. *)
  Definition typed_by (c : call) : res -> Prop :=
    match kind_ c with
    | Outer m => returns known m
    | Meth s => returns known (label_of s)
    | Root | Func => fun _ => True
    end.

  (** The same as a check: whether the call's result is of the type its label says. *)
  Definition typed_ok (c : call) (x : res) : bool :=
    match kind_ c with
    | Outer m => returns_b known m x
    | Meth s => returns_b known (label_of s) x
    | Root | Func => true
    end.

  (** A thread: the call it is in, what is left of that call's program, and the calls that wait under it, each
      with what it does once answered; or ended, with what it gave. *)
  Inductive thread :=
    | Active (t : tid) (top : call) (left : program res) (under : list (call * (res -> program res)))
    | Returned (t : tid) (gave : res).

  (** What a thread started runs first: the function it was made for, called by nothing of the execution. *)
  Definition root (t : tid) (c : code) : thread :=
    Active t (CallOf (-1) Root)
      (match c with
       | Bound s on => Call (Method s) (VList [on]) (fun r => Done r)
       | _ => Call c (VList []) (fun r => Done r)
       end) [].

  (** ** Events *)

  Definition class_in (σ : state) (r : nat) : string :=
    match s_obj σ r with Some (cls, _) => cls | None => "" end.

  (** The value the event of a response names: what was returned, or the exception thrown. *)
  Definition mentioned (x : res) : list val := match x with inr v => [v] | inl e => [exception_value e] end.

  (** The response an event has for a result, written with the references known: returned, or threw. *)
  Definition response (refs : list (Z * val)) (x : res) : Response :=
    match x with
    | inr v => Response_Returned (name_of refs v)
    | inl e => Response_Threw (name_of refs (exception_value e))
    end.

  (** The operations that are events of an execution: those on the objects of the code. *)
  Definition is_said {X : Type} (o : op X) : bool :=
    match o with
    | ObjNew _ _ | ObjGet _ _ | ObjMark _ _ | ObjSet _ _ _ | Enter _ _ _ => true
    | _ => false
    end.

  (** The values such an operation's event names. *)
  Definition op_vals {X : Type} (σ : state) (o : op X) : X -> list val :=
    match o in Machine.op _ _ X return X -> list val with
    | ObjNew cls fields => fun x => match x with inr r => vref cls r :: map snd fields | inl _ => [] end
    | ObjGet r f => fun x => vref (class_in σ r) r :: match x with inr v => [v] | inl _ => [] end
    | ObjMark r f => fun _ => [vref (class_in σ r) r]
    | ObjSet r f v => fun _ => [vref (class_in σ r) r; v]
    | Enter r f what => fun x => vref (class_in σ r) r :: match x with inr (Some v) => [v] | _ => [] end
    | _ => fun _ => []
    end.

  (** Its event, by the thread `a` in the call made at `i`; nothing happens where the operation is no event. *)
  Definition op_said {X : Type} (a : Value) (i : Z) (σ : state) (refs : list (Z * val)) (o : op X)
      : X -> Event :=
    match o in Machine.op _ _ X return X -> Event with
    | ObjNew cls fields => fun x =>
        match x with
        | inr r => Event_Make a (Some i) (name_of refs (vref cls r)) cls
            (map (fun fv => Held_mk (field_label T cls (fst fv)) (name_of refs (snd fv))) fields)
        | inl _ => Event_Stutter
        end
    | ObjGet r f => fun x =>
        match x with
        | inr v => Event_Read a (Some i) (name_of refs (vref (class_in σ r) r))
            (field_label T (class_in σ r) f) (name_of refs v)
        | inl _ => Event_Stutter
        end
    | ObjMark r f => fun _ =>
        Event_Mark a (Some i) (name_of refs (vref (class_in σ r) r)) (field_label T (class_in σ r) f)
    | ObjSet r f v => fun _ =>
        Event_Write a (Some i) (name_of refs (vref (class_in σ r) r)) (field_label T (class_in σ r) f)
          (name_of refs v)
    | Enter r f what => fun x =>
        Event_Enter a (Some i) (name_of refs (vref (class_in σ r) r)) (field_label T (class_in σ r) f)
          (match x with inr (Some v) => Some (name_of refs v) | _ => None end)
    | _ => fun _ => Event_Stutter
    end.

  (** A call named by its label alone, with what follows it. *)
  Definition labelled_call {X : Type} (o : op X)
      : (X -> program res) -> option (string * list val * (res -> program res)) :=
    match o in Machine.op _ _ X return (X -> program res) -> option (string * list val * (res -> program res)) with
    | ExtCall 0%nat label args => fun k => Some (label, args, k)
    | _ => fun _ => None
    end.

  (** The thread an operation starts. *)
  Definition started {X : Type} (σ : state) (o : op X) : list thread :=
    match o with
    | ThreadStart u =>
        match s_th σ u with
        | Some (Thread c TNew _) => [root u c]
        | _ => []
        end
    | _ => []
    end.

  (** ** What a step is taken on *)

  (** Each object named is one of the heap, of the class it is named with. *)
  Definition placed_in (σ : state) (vs : list val) : bool :=
    forallb (fun v => match v with
      | VObj (Ref c r) => match s_obj σ r with Some (cls, _) => String.eqb cls c | None => false end
      | _ => true
      end) vs.

  (** An operation on an object is one an execution has: a variable is made with its one field, and read and
      written there; what a call of the code reads of a field is of the field's class. *)
  Definition op_ok {X : Type} (top : call) (σ : state) (o : op X) : X -> bool :=
    match o in Machine.op _ _ X return X -> bool with
    | ObjNew cls fields => fun _ =>
        negb (is_var cls) || match fields with [(f, _)] => String.eqb f var_field | _ => false end
    | ObjGet r f => fun x =>
        (negb (is_var (class_in σ r)) || String.eqb f var_field) &&
        (outside_ top || match x with inr v => field_typed_b T known (class_in σ r) f v | inl _ => true end)
    | ObjSet r f _ => fun _ => negb (is_var (class_in σ r)) || String.eqb f var_field
    | _ => fun _ => true
    end.

  (** An operation on an object that only the code touches (`Conforms.private_b`) is in a call of the code:
      what the library runs for a call from outside makes, reads and writes no such object. *)
  Definition op_inside {X : Type} (top : call) (σ : state) (o : op X) : bool :=
    negb (outside_ top) ||
    match o with
    | ObjNew cls _ => negb (private_b T cls)
    | ObjGet r _ | ObjMark r _ | ObjSet r _ _ | Enter r _ _ => negb (private_b T (class_in σ r))
    | _ => true
    end.

  (** A call that responds gives what its label says, where a call of the code waits for it. *)
  Definition answer_ok (top : call) (under : list (call * (res -> program res))) (x : res) : bool :=
    match under with
    | (c, _) :: _ => outside_ c || typed_ok top x
    | [] => true
    end.

  (** Why a step is refused that names an object the heap has not, or has of another class. *)
  Definition unplaced : string := "a reference to no object of its class".

  (** What a call of a method runs: the method on what it is called on; a function, where it is called on one
      by the method of an interface a function is taken as. *)
  Definition method_act (s : sym) (on : val) (args : list val) : intent :=
    match on with
    | VCode f => if applies known (label_of s) then AsFunction f args else AsMethod s on args
    | _ => AsMethod s on args
    end.

End Frames.

(** ** The first thread *)

Section Start.

  Variable T : table.
  (** The first thread: what `Run.first_thread` does (the object `main` is of, then `main` on it), called by nothing
      of the execution. *)
  Definition first_thread (main : sym) : thread :=
    Active first (CallOf (-1) Root) (Run.first_thread T main) [].

End Start.
