(** What a Scala value is when the code runs, and what a piece of code gives.

    What code does (`FrFlow.Code.Anf`) is a program over the JVM's operations (`FrFlow.Jvm.Machine`).
    The machine leaves open what a closure and the program's data are; here they are said.

    - A value of the JVM's heap is a reference with its class (`Ref`): an object of the program, whose fields
      are in the machine's state, or an object of a class from outside, known by its protocol. A `var` is an
      object of the program with one field.
    - Scala's immutable data (an option, a tuple, a list, an `Either`) is the data itself (`Data`): two of them
      are told apart by what they hold, as their `equals` does, and nothing reads their identity.
    - A function is the tree of its definition with the variables in scope where it was made (`Fn`); an
      argument passed by name is its tree with those variables (`Thunk`). A method is named (`Method`): which
      body runs is found when it is called, from the class of what it is called on. *)

From Stdlib Require Import String List ZArith Bool DecimalString Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Scala.Tree FrFlow.Scala.Equal.
Import ListNotations.
Open Scope string_scope.
Set Warnings "-register-all".

(** The closures of a Scala program (`code`) and its data (`obj`): each holds the machine's values over both. *)
Inductive code :=
  (* a function made where it is written: its definition, the variables in scope, and the functions made in
     the same block, which it may call *)
  | Fn (def : tree) (scope : list (string * Machine.val code obj)) (group : list tree)
  (* an argument passed by name *)
  | Thunk (body : tree) (scope : list (string * Machine.val code obj))
  (* a method, called with what it is called on and its arguments *)
  | Method (s : sym)
  (* a method of one object: what a thread made from that object runs *)
  | Bound (s : sym) (on : Machine.val code obj)
  (* what making an object of a class runs: its parents' and its own initialisers *)
  | Init (cls : string)
with obj :=
  | Ref (cls : string) (r : nat)                   (* an object of the program: its class, its place *)
  | Ext (cls : string) (r : nat)                   (* an object of a class from outside: its class, its place *)
  | Int (z : Z)
  | Long (z : Z)
  | Big (z : Z)                                    (* a `BigInt`: a whole number of any size *)
  | Str (s : string)
  | Text                                           (* a text built from values: not known *)
  | Null
  | Data (constructor : string) (args : list (Machine.val code obj))
  | Module (name : string)                         (* an object that has no state of its own *)
  | ClassOf (name : string).

(** A value of a Scala program: the machine's, over these closures and these data. *)
Definition val : Type := Machine.val code obj.
(** The variables in scope: each a name and its value. *)
Definition scope : Type := list (string * val).

(** Whether two values are the same. *)
Fixpoint exn_eq_dec (a b : exn) : {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, Nat.eq_dec. Defined.

Section ValueEq.
  Variables (code obj : Type).
  Variable code_dec : forall a b : code, {a = b} + {a <> b}.
  Variable obj_dec : forall a b : obj, {a = b} + {a <> b}.

  (** Whether two values of the machine are the same, given that for its closures and for its data. *)
  Fixpoint value_eq_dec (a b : Machine.val code obj) {struct a} : {a = b} + {a <> b}.
  Proof. decide equality; auto using bool_dec, Nat.eq_dec, exn_eq_dec, list_eq_dec. Defined.
End ValueEq.

(** Whether two closures of a Scala program are the same (`code_eq_dec`), and two of its data (`obj_eq_dec`). *)
Fixpoint code_eq_dec (a b : code) {struct a} : {a = b} + {a <> b}
with obj_eq_dec (a b : obj) {struct a} : {a = b} + {a <> b}.
Proof.
  - decide equality; try (apply list_eq_dec; apply pair_eq_dec); try apply value_eq_dec;
      auto using string_dec, sym_eq_dec, tree_eq_dec, list_eq_dec.
  - decide equality; try (apply list_eq_dec; apply value_eq_dec);
      auto using string_dec, Nat.eq_dec, Z.eq_dec.
Defined.

(** Whether two values of a Scala program are the same. *)
Definition val_eq_dec : forall a b : val, {a = b} + {a <> b} := value_eq_dec code obj code_eq_dec obj_eq_dec.

(** Value equality as a truth value: true where the two values are the same. *)
Definition val_eqb (a b : val) : bool := if val_eq_dec a b then true else false.

(** `val_eqb` is true of two values exactly where they are equal. *)
Lemma val_eqb_eq a b : val_eqb a b = true <-> a = b.
Proof. unfold val_eqb. destruct (val_eq_dec a b); split; congruence. Qed.

(** `val_eqb` is true of a value and itself. *)
Lemma val_eqb_refl a : val_eqb a a = true.
Proof. apply val_eqb_eq. reflexivity. Qed.

(** Whether two threads, or two places of the heap, are the same: named, so that a proof that walks a program
    is asked the question rather than shown how it is computed. *)
Definition same_place (a b : nat) : bool := Nat.eqb a b.

(** What running a piece of code gives: a value, or an exception thrown, or a `return` on its way out of the
    method `from`. *)
Inductive outcome (A : Type) : Type :=
  | Ok (a : A)
  | Threw (e : exn)
  | Returning (v : val) (from : string).
Arguments Ok {A} a.
Arguments Threw {A} e.
Arguments Returning {A} v from.

(** What a call or a thread gives: an exception (`inl`) or a value (`inr`). *)
Definition res : Type := Machine.res code obj.

(** A program of the machine that ends with an `A`. *)
Definition program (A : Type) : Type := Machine.program code obj A.

(** The program that gives the value `a` and does nothing. *)
Definition ok {A : Type} (a : A) : program (outcome A) := Done (Ok a).
(** The program that throws `e` and does nothing else. *)
Definition throw {A : Type} (e : exn) : program (outcome A) := Done (Threw e).
(** One program and then another on its value: `m`, then what `f` gives of the value `m` gave. An exception
    thrown, or a `return` on its way out, passes `f` by. *)
Definition and_then_value {A B : Type} (m : program (outcome A)) (f : A -> program (outcome B)) : program (outcome B) :=
  and_then m (fun o =>
    match o with Ok a => f a | Threw e => Done (Threw e) | Returning v from => Done (Returning v from) end).

(** A call of an operation of the machine: one step. *)
Definition perform {Y : Type} (o : Machine.op code obj (exn + Y)) : program (outcome Y) :=
  Perform o (fun r => match r with inl e => Done (Threw e) | inr y => Done (Ok y) end).

(** A call of a closure. *)
Definition invoke (c : code) (arg : val) : program (outcome val) :=
  Call c arg (fun r => match r with inl e => Done (Threw e) | inr v => Done (Ok v) end).

(** Code this meaning does not cover: it may do anything (`Chaos`). A proof passes it only where it cannot be
    reached; a run stops at it. Nothing is given a meaning it does not have. *)
Definition stuck {A : Type} (why : string) : program (outcome A) := Perform (Chaos (outcome A) why) (fun r => Done r).

Declare Scope meaning_scope.
(** `x <~ m ;; k`: `m`, then `k`, where `x` is the value `m` gave (`and_then_value`). *)
Notation "x <~ m ;; k" := (and_then_value m (fun x => k))
  (at level 20, m at level 100, k at level 200) : meaning_scope.
Open Scope meaning_scope.


(** ** Names

    A variable in scope is named by a text: a definition made inside a method by its name and its number, the
    object a method runs on by its class. *)

(** A natural number as text, in decimal. *)
Definition nat_text (n : nat) : string := NilEmpty.string_of_uint (Nat.to_uint n).

(** The text a definition is named by in a scope: a local's name, `#` and its number; a member's owner, `.` and
    its name. *)
Definition key (s : sym) : string :=
  match s with
  | Local name id => name ++ "#" ++ nat_text id
  | Member owner name _ => owner ++ "." ++ name
  | NoSym => ""
  end.


(** The value of the variable named `k` in a scope: of the first so named, if there is one. *)
Fixpoint lookup (e : scope) (k : string) : option val :=
  match e with
  | [] => None
  | (k', v) :: rest => if String.eqb k' k then Some v else lookup rest k
  end.

(** ** The values the code writes *)

(** Value of an `Int`: the whole number `z` as an `Int`. *)
Definition vint (z : Z) : val := VObj (Int z).
(** Value of a `Long`: the whole number `z` as a `Long`. *)
Definition vlong (z : Z) : val := VObj (Long z).
(** Value of a `BigInt`: the whole number `z` as a `BigInt`. *)
Definition vbig (z : Z) : val := VObj (Big z).
(** Value of a string: the text `s`. *)
Definition vstr (s : string) : val := VObj (Str s).
(** The value `null`: no object. *)
Definition vnull : val := VObj Null.
(** Value of data: what the constructor `c` makes of `args`. *)
Definition vdata (c : string) (args : list val) : val := VObj (Data c args).
(** Value of some: data that holds one value, as a step of a traversal gives the element it passes
    (`Jdk.concurrent_set`). *)
Definition vsome (v : val) : val := vdata "Some" [v].
(** Value of none: data that holds nothing, as a step of a traversal gives when no element is left. *)
Definition vnone : val := vdata "None" [].
(** Value of a reference: the object of the program of class `cls` at the place `r`. *)
Definition vref (cls : string) (r : nat) : val := VObj (Ref cls r).
(** Value of an external reference: the object of the class `cls` from outside at the place `r`. *)
Definition vext (cls : string) (r : nat) : val := VObj (Ext cls r).

(** Scala's `Int` and `Long` wrap around. *)
Definition wrap (bits : Z) (z : Z) : Z :=
  let m := Z.pow 2 bits in let r := Z.modulo z m in if Z.ltb r (Z.pow 2 (bits - 1)) then r else (r - m)%Z.
(** The `Int` a whole number is, wrapped to 32 bits. *)
Definition int_of (z : Z) : val := vint (wrap 32 z).
(** The `Long` a whole number is, wrapped to 64 bits. *)
Definition long_of (z : Z) : val := vlong (wrap 64 z).

(** An `Int` from 0 that stays in range is the number it is. *)
Lemma wrap_small (z : Z) : (0 <= z < 2147483648)%Z -> wrap 32 z = z.
Proof.
  intros Hz. unfold wrap. change (2 ^ 32)%Z with 4294967296%Z. change (2 ^ (32 - 1))%Z with 2147483648%Z.
  rewrite Z.mod_small; [| lia]. destruct (z <? 2147483648)%Z eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

(** The value of a constant; none of a `Float` or a `Double`. *)
Definition of_const (c : const) : option val :=
  match c with
  | CUnit => Some VUnit
  | CNull => Some vnull
  | CBool b => Some (VBool b)
  | CByte z | CShort z | CChar z | CInt z => Some (vint z)
  | CLong z => Some (vlong z)
  | CString s => Some (vstr s)
  | CClassOf name => Some (VObj (ClassOf name))
  | CFloat _ | CDouble _ => None
  end.

(** A variable is an object with one field. Its class says the class of what it holds, where the code says
    one: what a read of it gives is of that class. *)
Definition var_class : string := "<var>".
(** The field of a variable's object that holds the variable's value. *)
Definition var_field : string := "value".
(** Whether `c` is the class of a variable's object. *)
Definition is_var (c : string) : bool := String.prefix var_class c.
(** The class of what a variable holds, where the variable's class `c` says one: what follows `<var>:` in it. *)
Definition var_holds (c : string) : option string :=
  if String.prefix (var_class ++ ":") c then Some (String.substring 6 (String.length c - 6) c) else None.

(** A `lazy val` written in a method is an object that holds its value once it has one, and until then what
    gives it. *)
Definition lazy_class : string := "<lazy>".
(** The field that holds the lazy value once it has one. *)
Definition lazy_field : string := "value".
(** The field that holds what gives the lazy value. *)
Definition thunk_field : string := "<thunk>".

(** The variables in scope where an object of a class written inside a method was made, kept in the object. *)
Definition scope_field : string := "<scope>".
(** A scope as a value: the list of its variables, each a name and a value. *)
Definition scope_val (e : scope) : val := VList (map (fun kv => vdata "" [vstr (fst kv); snd kv]) e).
(** The scope a value is, where `scope_val` made it; of any other value, no variable. *)
Definition val_scope (v : val) : scope :=
  match v with
  | VList entries => flat_map (fun entry => match entry with
      | VObj (Data _ [VObj (Str k); x]) => [(k, x)]
      | _ => [] end) entries
  | _ => []
  end.
