(** What a program takes from outside itself, found by the definition called: the meaning of a call of a
    definition of the JDK or of Scala's library (`Meaning.primitive`), from its owner and its name.

    The meanings are in the files this one exports: the library's data (`LibraryData`), collections, options and
    `Either`s (`LibraryCollections`), the JDK's classes and arrays (`LibraryJdk`), numbers, truth values, texts,
    data made and taken apart, and the rest (`LibraryValues`). Here they are put together:

    - `outside` is the meaning of a definition: the JDK's where it has one (`jdk`), one step among the steps of
      other threads; else what is computed and is no such step (`pure`): an array's, data's, a number's, a
      collection's.
    - `of_label` is what the machine runs for a call of the JDK that a program leaves unsaid, as one operation
      named by its label.

    A definition that is not here has no meaning: a call of it is `stuck`. *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk.
Require Export FrFlow.Scala.LibraryData FrFlow.Scala.LibraryCollections FrFlow.Scala.LibraryJdk.
Require Export FrFlow.Scala.LibraryValues.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** ** What a definition from outside does

    The JDK's by its contract; a concurrent set's by what it holds; a collection's by its name; then the data
    and the rest. What is only named (an object of the library) is a name. *)

(** Whether `owner` is of Scala's collections: a name inside `scala.collection`. A member of one is given a
    meaning only on a value this library made (`LibraryValues.makes`): a list, a vector, a set, a map that do
    not change. On any other value it is stuck. *)
Definition is_collection (owner : string) : bool := String.prefix "scala.collection" owner.

(** What is no object of the JDK with state of its own, nor a thread: arrays, data, numbers and texts,
    collections that do not change. A call of one is computed; it is no step among other threads' steps. *)
Definition pure (owner name : string) : option primitive :=
  let plain (r : Run) : option primitive := Some (Prim [] r) in
  let lazy (p : list bool * Run) : option primitive := Some (Prim (fst p) (snd p)) in
  match array owner name with
  | Some r => plain r
  | None =>
  match product owner name with
  | Some r => plain r
  | None =>
  match constant owner name with
  | Some v => plain (fun _ _ _ _ => ok v)
  | None =>
  match scalar owner name with
  | Some p => lazy p
  | None =>
  match (if String.eqb owner "scala.Option" || String.eqb owner c_some || String.eqb owner c_none
         then option_method name else None) with
  | Some p => lazy p
  | None =>
  match (if String.eqb owner "scala.util.Either" || String.eqb owner c_left || String.eqb owner c_right
         then either_method name else None) with
  | Some p => lazy p
  | None =>
  match misc owner name with
  | Some p => lazy p
  | None =>
  if is_collection owner then
    match factory name, map_method name, collection name with
    | None, None, None => None
    | _, _, _ =>
        Some (Prim (if String.eqb name "getOrElse" then [false; true] else []) (fun ctx v ts args =>
          match v with
          | VObj (Module _) => match factory name with Some r => r ctx v ts args | None => wrong name end
          | _ =>
              match (if is_map v then map_method name else None) with
              | Some r => r ctx v ts args
              | None => match collection name with Some r => r ctx v ts args | None => wrong name end
              end
          end))
    end
  else None
  end end end end end end end.

(** A definition from outside, by its owner and its name: every definition of one name is taken to do the same,
    whatever its signature. *)
Definition outside (owner name signature : string) : option primitive :=
  match jdk owner name with
  | Some r => Some (Prim [] r)
  | None => pure owner name
  end.

(** ** A call named by its label

    A program may leave a call of the JDK unsaid, as one operation named by the definition called
    (`ExtCall 0 label args`, the label an owner, a name and a signature with a space between: what an execution
    of code has, `FrFlow.Code.Outside`). `of_label` is what the machine then runs for it: what `jdk` says of the
    owner and the name, on the object the call is made on (the first of `args`; none for a constructor and for
    a method of an object alone of its class, whose owner ends in `$`) and the rest. *)

(** A text up to its first space, and what follows the space. *)
Fixpoint upto_space (s : string) : string * string :=
  match s with
  | EmptyString => (EmptyString, EmptyString)
  | String c rest =>
      if Ascii.eqb c " "%char then (EmptyString, rest)
      else let (a, b) := upto_space rest in (String c a, b)
  end.

(** Whether a text ends in `$`, as the name of the class of an object alone of its class does. *)
Fixpoint ends_in_dollar (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c EmptyString => Ascii.eqb c "$"%char
  | String _ rest => ends_in_dollar rest
  end.

(** The context of a call that no program stands behind: no two values are equal, and no value's class is known. *)
Definition no_context : context := Context (fun _ _ => ok false) (fun _ _ => None).

(** What the machine runs for the call labelled `label` with `args`, where `jdk` knows the owner and the name:
    an exception thrown ends it as one; a `return` on its way out has no meaning. *)
Definition of_label (label : string) (args : list val) : option (Machine.program code obj (Machine.res code obj)) :=
  let (owner, rest) := upto_space label in
  let (name, _) := upto_space rest in
  let ended (m : program (outcome val)) : Machine.program code obj (Machine.res code obj) :=
    and_then m (fun o => match o with
      | Ok v => Done (inr v)
      | Threw x => Done (inl x)
      | Returning _ _ => Perform (Chaos _ "a call from outside ended as a return does") (fun r => Done r)
      end) in
  match jdk owner name with
  | Some run =>
      if String.eqb name "<init>" || ends_in_dollar owner
      then Some (ended (run no_context (VObj (Module owner)) [] args))
      else match args with
        | on :: more => Some (ended (run no_context on [] more))
        | [] => None
        end
  | None => None
  end.
