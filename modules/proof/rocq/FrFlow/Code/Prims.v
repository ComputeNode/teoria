(** What the operations of the code's statements do (`Anf.prim`, `Anf.exec_prim`).

    Code is normalised into functions of statements (`frflow.core.anf.Normalize`, `Anf.stmt`), which `Anf.run`
    runs. A statement that is an operation, on values, does what is written here: a program of the machine's
    operations, which is what the JVM is taken to do for it. What the code's classes, methods and fields are is
    read of the table. *)

From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Library FrFlow.Code.Outside.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.
Open Scope meaning_scope.

(** A value given: `ok`, of a value. *)
Abbreviation give v := (@ok val v) (only parsing).

(** What the code says of values, for a definition from outside: how two are compared, and whether one is of a
    class. *)
Definition context (T : table) : Meaning.context :=
  Context (equal T) (fun x cls => instance T LibraryData.supers x (TyRef cls)).

(** ** Calls outside the code *)

(** Each argument a definition takes by name is a thunk: `lazy` says which it takes so. *)
Definition thunks (lazy : list bool) (args : list val) : bool :=
  forallb (fun given => match given with
    | (true, VCode (Thunk _ _)) => true
    | (true, _) => false
    | (false, _) => true
    end) (combine lazy args).

(** A definition from outside called. An argument it takes by name is given as a thunk; one given
    evaluated there is stuck. *)
Definition call_extern (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : program (outcome val) :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p =>
          if thunks (p_by_name p) args then p_run p (context T) on targs args
          else stuck "an argument taken by name, given evaluated"
      | None =>
          match args with
          | [] =>
              if String.eqb signature "" || String.eqb signature "package"
              then ok (VObj (Module (owner ++ "." ++ name)))
              else stuck ("a definition from outside with no meaning here: " ++ owner ++ "." ++ name)
          | _ => stuck ("a definition from outside with no meaning here: " ++ owner ++ "." ++ name)
          end
      end
  | _ => stuck "a definition from outside that is no member"
  end.

(** Where the code is read, a definition from outside is taken to take the arguments `lazy` by name, which
    decides how each argument is written (a thunk, or a value): it is so where the library says the same. *)
Definition takes (s : sym) (lazy : list bool) : bool :=
  match s with
  | Member owner name signature =>
      match Outside.outside owner name signature with
      | Some p => if list_eq_dec Bool.bool_dec (p_by_name p) lazy then true else false
      | None => match lazy with [] => true | _ => false end
      end
  | _ => false
  end.

(** Whether a member called with no argument is a value the object's class holds under the member's name: a
    `val` of a class implements a member without parameters of what the class inherits (SLS 5.1.4). *)
Definition val_member (T : table) (on : val) (s : sym) (args : list val) : bool :=
  match on, s, args with
  | VObj (Ref cls _), Member _ name _, [] =>
      match named T cls name with Some (ValDef _ flags _ _) => negb (flagged "Module" flags) | _ => false end
  | _, _, _ => false
  end.

(** A method declared outside, called on a value: the object's own, where it is an object of the code that has
    it as a method or holds it as a value. *)
Definition call_override (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) : program (outcome val) :=
  match implemented T on s with
  | Some d =>
      if existsb by_name (params d) then stuck "an argument taken by name, given evaluated"
      else call_method s on args
  | None => if val_member T on s args then call_method s on args else call_extern T s on targs args
  end.

(** ** What is said of every value *)

(** A truth value computed, as a value of the code. *)
Definition truth (m : program (outcome bool)) : program (outcome val) := b <~ m ;; ok (VBool b).
(** Equal: `a == b`. *)
Definition eq_ (T : table) (a b : val) : program (outcome val) := truth (equal T a b).
(** Not equal: `a != b`. *)
Definition ne_ (T : table) (a b : val) : program (outcome val) := truth (r <~ equal T a b ;; ok (negb r)).
(** Reference equal: `a eq b`. Two objects of the code are the same where they are of one class at one place;
    any other two values are compared as data, where that tells. *)
Definition ref_eq (T : table) (a b : val) : program (outcome val) :=
  match a, b with
  | VObj (Ref c r), VObj (Ref c' r') => ok (VBool (String.eqb c c' && same_place r r'))
  | _, _ =>
      match same_val T 1 a b with
      | Some r => ok (VBool r)
      | None => stuck "two objects compared for identity that this meaning cannot tell apart"
      end
  end.
(** Whether a value is of a type: `v.isInstanceOf[t]`. *)
Definition instance_of (T : table) (v : val) (t : ty) : program (outcome val) :=
  match instance T LibraryData.supers v t with
  | Some b => ok (VBool b)
  | None => stuck "a test of a type that is not a class"
  end.
(** A value taken as of a type: `v.asInstanceOf[t]`. It is the value, unless it is known not to be of the type
    and is not `null`: then `ClassCastException` is thrown. *)
Definition cast (T : table) (v : val) (t : ty) : program (outcome val) :=
  match instance T LibraryData.supers v t with
  | Some false => match v with VObj Null => ok v | _ => throw (Machine.Other "java.lang.ClassCastException") end
  | _ => ok v
  end.

(** ** Variables, fields, objects *)

(** What a name gives that holds `v` (`Meaning.held`): what a variable holds, what a lazy value or an argument
    taken by name evaluates to. *)
Definition get_var (T : table) (v : val) : program (outcome val) := Meaning.held v.
(** A field of an object read. *)
Definition get_field (T : table) (v : val) (name : string) : program (outcome val) := Meaning.get_field v name.
(** A field of an object assigned (`Meaning.set_field`). *)
Definition set_field (T : table) (v : val) (name : string) (x : val) : program (outcome val) :=
  Meaning.set_field T v name x.
(** A method of the code called on a value. *)
Definition call_method (T : table) (s : sym) (on : val) (args : list val) : program (outcome val) :=
  Meaning.call_method s on args.
(** Module object: the one object of a module's class, named (`Meaning.module_obj`). *)
Definition module_obj (T : table) (cls : string) : program (outcome val) := Meaning.module_obj T cls.
(** The variables an object of a class written inside a method was made among. *)
Definition captured (T : table) (on : val) : program (outcome scope) := Meaning.captured on.

(** A variable made: an object of one field, which holds `v`. *)
Definition new_var (T : table) (cls : string) (v : val) : program (outcome val) :=
  r <~ perform (ObjNew cls [(var_field, v)]) ;; ok (vref cls r).

(** A variable assigned: in two steps, its field marked and then the value stored. *)
Definition set_var (T : table) (x v : val) : program (outcome val) :=
  match x with
  | VObj (Ref _ r) => _ <~ perform (ObjMark r var_field) ;; _ <~ perform (ObjSet r var_field v) ;; ok VUnit
  | _ => stuck "an assignment to what is no variable"
  end.

(** A function made in the code, called. *)
Definition apply_ (T : table) (f : val) (args : list val) : program (outcome val) :=
  match f with
  | VCode c => invoke c (VList args)
  | _ => stuck "a call of what is no function"
  end.

(** An object of a class of the code made: one of a class written inside a method keeps
    the variables in scope where it is made. *)
Definition new_ (T : table) (cls : string) (kept : scope) (vs : list val) : program (outcome val) :=
  r <~ perform (ObjNew cls (fields_of T cls ++ if is_local cls then [(scope_field, scope_val kept)] else [])) ;;
  _ <~ invoke (Init cls) (VList (vref cls r :: vs)) ;;
  ok (vref cls r).

(** The initialiser of a class called on an object: an initialiser calls so that of each class of the code its
    class inherits from. *)
Definition init_ (T : table) (cls : string) (this : val) (vs : list val) : program (outcome val) :=
  invoke (Init cls) (VList (this :: vs)).

(** ** What a function captures *)

(** A captured variable. It is asked for where it is in scope (`Anf.bound`). *)
Definition captured_value (sc : scope) (k : string) : val := match lookup sc k with Some v => v | None => VUnit end.

(** ** Control *)

(** `return v`, out of the method `from`. *)
Definition return_from (T : table) (v : val) (from : string) : program (outcome val) := Done (Returning v from).
(** An exception a handler caught, thrown again. *)
Definition rethrow (T : table) (x : exn) : program (outcome val) := throw x.
(** A value that no case of a `match` takes: `MatchError` is thrown. *)
Definition match_error (T : table) : program (outcome val) := throw (Machine.Other "scala.MatchError").

(** ** Patterns *)

(** What an extractor gave, taken apart into the `n` parts its pattern has (`Anf.Unapply`):
    nothing, where it gave that the value is not taken. *)
Definition unapplied (T : table) (n : nat) (r : val) : program (outcome (option (list val))) :=
  let sized (xs : list val) : program (outcome (option (list val))) :=
    if Nat.eqb (List.length xs) n then ok (Some xs)
    else stuck "a pattern with more or fewer parts than the value" in
  match r with
  | VBool b => ok (if b then Some (repeat VUnit n) else None)
  | VObj (Data c xs) =>
      if String.eqb c "scala.None$" then ok None
      else if String.eqb c "scala.Some" then
        if Nat.eqb n 1
        then match xs with [_] => sized xs | _ => stuck "an extractor's result that does not fit the pattern" end
        else match xs with
             | [VObj (Data _ parts)] => sized parts
             | _ => stuck "an extractor's result that does not fit the pattern"
             end
      else sized xs
  | VObj (Ref _ _) => xs <~ components T r 1 n ;; sized xs
  | VList (x :: xs) => sized [x; VList xs]
  | _ => stuck "an extractor's result that is no option, no truth value and no product"
  end.
