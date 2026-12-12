(** The values of an execution as values of the code: a naming, and the classes a statement knows.

    An execution's values are the model's (`Executions.Value`); the code runs on the machine's (`Value.val`).
    A naming (`naming`) says which value of the code each value of the execution is: each names at most one,
    and each value of the code has at most one name. Numbers, texts, truth values and unit are named by
    themselves. `classes` lists the classes a statement was read with: which have an identity, which are
    thrown; `of_class` and `returns` say what is known of a value by its class. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside.
Require FrFlow.Scala.Jdk.
Import ListNotations.
Open Scope string_scope.

(** ** Names *)

(** Which value of the code a value of the execution is, and the class of the object at each place. What the
    JDK throws is known by its class alone, here as in the code's values. *)
Record naming := Naming {
  val_of : Value -> option val;
  class_at : nat -> string;
  of_unit : val_of Value_Unit_ = Some VUnit;
  of_bool : forall b : bool, val_of (Value_Bool_ (b = true)) = Some (VBool b);
  of_int : forall z, val_of (Value_Int_ z) = Some (vint z);
  of_str : forall s, val_of (Value_Str s) = Some (vstr s);
  of_thrown : forall cls, val_of (Value_Thrown cls) = Some (VExn (made_exn cls));
  of_null : val_of Value_Null = Some vnull;
  one_name : forall x y v, val_of x = Some v -> val_of y = Some v -> x = y;
  ref_class : forall x c r, val_of x = Some (vref c r) -> class_at r = c }.

(** The value `x` of the execution is the value `v` of the code. *)
Definition names (N : naming) (x : Value) (v : val) : Prop := val_of N x = Some v.

(** A value of the execution names at most one value of the code. *)
Lemma names_one (N : naming) x v w : names N x v -> names N x w -> v = w.
Proof. unfold names. intros H1 H2. rewrite H1 in H2. injection H2. auto. Qed.


(** A response is the result. *)
Definition gives (N : naming) (a : Response) (x : res) : Prop :=
  match a, x with
  | Response_Returned y, inr v => names N y v
  | Response_Threw y, inl e => names N y (exception_value e)
  | _, _ => False
  end.

(** ** Types

    What the JVM keeps of types, as far as a proof needs it: a truth value, a number and unit are those. What
    is known of a class the code mentions is read from its class file where the code is read (`classes`):
    whether its objects are known by their identity, whether it is a class of what is thrown, and which method
    a function is called by where it is taken as an interface. Of any other type nothing is said. *)

Record classes := Classes {
  identities : list string;    (* classes of the JDK that keep `Object`'s `equals`: an object is itself, no data *)
  throwables : list string;    (* classes of what is thrown *)
  functions : list string;     (* the one method of each interface a function is taken as: its class and name *)
  heirs : list string;         (* classes outside the JDK below one known by its identity, or functions *)
  objects : list string;       (* classes above an object the code names: a Scala `object` is a value of them *)
  bodies : code -> option (val -> program res) }.   (* what a call runs, where the code is given as programs *)

(** A class of the JDK whose objects are known by their identity. *)
Definition reference (known : classes) (cls : string) : bool := existsb (String.eqb cls) (identities known).

(** A value known by its identity: a thread, an object from outside, no object, or an object of the code that
    is not the place of a variable or of a lazy value. *)
Definition identity (v : val) : Prop :=
  match v with
  | VTid _ | VObj (Ext _ _) | VObj Null => True
  | VObj (Ref c _) => is_var c = false /\ c <> lazy_class   (* an object: not the place of a variable *)
  | _ => False
  end.

(** A type that says nothing of what its values are (`Any`, a value passed where any is taken), and the class
    of an object that is alone of its class. *)
Definition general (cls : string) : bool :=
  existsb (String.eqb cls) ["java.lang.Object"; "scala.Any"; "scala.AnyRef"; "scala.AnyVal"; "scala.Nothing";
    "scala.Null"; "scala.Matchable"; "scala.runtime.BoxedUnit"].

(** The class of an object that is alone of its class: its name ends with `$`. *)
Fixpoint module_class (cls : string) : bool :=
  match cls with
  | EmptyString => false
  | String c EmptyString => Ascii.eqb c "$"%char
  | String _ rest => module_class rest
  end.

(** Scala's own types of functions, of the arities code is read with. *)
Definition function_class (cls : string) : bool :=
  existsb (String.eqb cls) ["scala.Function0"; "scala.Function1"; "scala.Function2"; "scala.Function3";
    "scala.Function4"; "scala.Function5"; "scala.ContextFunction1"; "scala.ContextFunction2";
    "scala.ContextFunction3"].

(** A class of what is thrown, and a value of one: none, or an exception. *)
Definition throwable (known : classes) (cls : string) : bool := existsb (String.eqb cls) (throwables known).

(** A value of any class is itself where a name holds it (the place of a variable and an argument passed by
    name are values of no class): that much is said even of a type that says nothing else. A set of Scala that
    does not change is the data it is made of; an option is none, some value (itself where a name holds it,
    as any value of a class is), or no object. A value of any
    other class is also one a call can be made on: neither unit nor an object named alone, but where the
    class is above an object the code names (`objects`): a Scala `object` is a value of the classes its class
    inherits from, and the code read passes some as such. That no other class has one among its values is
    assumed of what calls the code. A value of a type
    of functions is a function made where it is written (in the code or outside it), itself where a name holds
    it (no method that a name alone calls), or an object of a class of the code that is one. A value of a class
    of the JDK known by its identity is an object of the code only where the code has a class below it. *)
Definition of_class (known : classes) (cls : string) (v : val) : Prop :=
  if String.eqb cls "scala.Unit" then v = VUnit
  else if String.eqb cls "scala.Boolean" then exists b, v = VBool b
  else if String.eqb cls "scala.Int" then exists z, v = vint z
  else if reference known cls then identity v /\ forall c r, v = vref c r -> In c (heirs known)
  else if general cls || module_class cls then held v = ok v
  else if throwable known cls then v = vnull \/ exists e, Jdk.as_exn v = Some e
  else if String.eqb cls c_set then exists xs, v = vdata c_set [VList xs]
  else if function_class cls then
    (exists d e g, v = VCode (Fn d e g) /\ held v = ok v) \/ (exists c r, v = vref c r /\ In c (heirs known))
  else if String.eqb cls "scala.Option" then
    v = LibraryData.none \/ (exists x, v = LibraryData.some x /\ held x = ok x) \/ v = vnull
  else if existsb (String.eqb cls) (objects known)
    then held v = ok v /\ (receiver v = [v] \/ exists m, v = VObj (Module m))
    else held v = ok v /\ receiver v = [v].

(** A call on a value known by its identity is made on that value. *)
Lemma identity_receiver (v : val) : identity v -> receiver v = [v].
Proof.
  destruct v as [| | | | o | |]; try contradiction; try reflexivity. destruct o; try contradiction; reflexivity.
Qed.

(** A reference is itself where a name holds it: no variable to read, no function to call. *)
Lemma held_identity (v : val) : identity v -> held v = ok v.
Proof.
  destruct v as [| | | | o | |]; try contradiction; try reflexivity. destruct o; try contradiction; try reflexivity.
  intros [H1 H2]. unfold held. rewrite H1, (proj2 (String.eqb_neq _ _) H2). reflexivity.
Qed.

(** What a signature says a definition gives: what follows its last colon. *)
Fixpoint after_last (s : string) : option string :=
  match s with
  | EmptyString => None
  | String c rest =>
      match after_last rest with
      | Some r => Some r
      | None => if Ascii.eqb c ":"%char then Some rest else None
      end
  end.

(** What a method's result is, by its signature: a value returned is of the class the signature says; an object
    of the code thrown is known by its identity. *)
Definition returns (known : classes) (method : string) (x : res) : Prop :=
  match x with
  | inr v => match after_last method with Some cls => of_class known cls v | None => True end
  | inl (Thrown cls r) => identity (vref cls r)
  | inl _ => True
  end.

(** The method a function is called by where the code applies it itself (a local method called by its name, a
    function it holds applied): one name, whatever interface the function is of. What applies it from outside
    the code names the interface's method. *)
Definition function_apply : string := "scala.Function apply".

(** A call of a function is by the method of the interface it is taken as: of Scala's own function types, or
    of an interface with one method. Of these a call runs the function's body. *)
Definition applies (known : classes) (method : string) : bool :=
  existsb (fun p => String.prefix p method) (["scala.Function0 apply "; "scala.Function1 apply ";
    "scala.Function2 apply "; "scala.Function3 apply "; "scala.ContextFunction1 apply ";
    "scala.ContextFunction2 apply "; function_apply] ++ functions known).

(** The method an argument passed by name is called by: `Function0.apply`. *)
Definition by_name_apply : string := "scala.Function0 apply :java.lang.Object".
