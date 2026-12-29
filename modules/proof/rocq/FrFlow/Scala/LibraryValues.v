(** The meaning of a call on a number, a truth value or a text, of data made and taken apart, and of the rest
    of the library: functions applied, exceptions made and thrown, durations.

    A number wraps as the JVM's does. A text built from values is not known (`Text`). *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk.
Require Import FrFlow.Scala.LibraryData FrFlow.Scala.LibraryCollections FrFlow.Scala.LibraryJdk.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** ** Numbers, truth values, texts *)

(** What the operation `name` gives of two numbers, each an `Int` or a `Long`, or both a `BigInt`: a number of the
    wider kind, wrapped, or a truth value. None where it is no operation of a number, or divides by zero. *)
Definition number (name : string) (a b : val) : option val :=
  let called (n : string) := String.eqb name n in
  let go (x y : Z) (made : Z -> val) : option val :=
    let both (f : Z -> Z -> Z) : option val := Some (made (f x y)) in
    let test (f : Z -> Z -> bool) : option val := Some (VBool (f x y)) in
    if called "+" then both Z.add
    else if called "-" then both Z.sub
    else if called "*" then both Z.mul
    else if called "/" then (if Z.eqb y 0%Z then None else both Z.quot)
    else if called "%" then (if Z.eqb y 0%Z then None else both Z.rem)
    else if called "<" then test Z.ltb
    else if called "<=" then test Z.leb
    else if called ">" then test Z.gtb
    else if called ">=" then test Z.geb
    else if called "==" then test Z.eqb
    else if called "!=" then test (fun p q => negb (Z.eqb p q))
    else if called "max" then both Z.max
    else if called "min" then both Z.min
    else None in
  match a, b with
  | VObj (Int x), VObj (Int y) => go x y int_of
  | VObj (Int x), VObj (Long y) | VObj (Long x), VObj (Int y) | VObj (Long x), VObj (Long y) => go x y long_of
  | VObj (Big x), VObj (Big y) => go x y vbig
  | _, _ => None
  end.

(** The operations of a number, of the three kinds. *)
Definition arithmetic : list string :=
  ["+"; "-"; "*"; "/"; "%"; "<"; "<="; ">"; ">="; "=="; "!="; "max"; "min"].

(** A method of a number, a truth value or a text, by its owner and its name, with which of its arguments it
    takes by name: `&&` and `||` take theirs so. A division by zero throws `ArithmeticException`. The larger and
    the smaller of two `Int`s or two `Long`s are methods of the objects `Int` and `Long`, given both numbers. *)
Definition scalar (owner name : string) : option (list bool * Run) :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  let known (names : list string) := existsb (String.eqb name) names in
  if (at_ "scala.Int" || at_ "scala.Long") && known ["+"; "-"; "*"; "/"; "%"; "<"; "<="; ">"; ">="; "=="; "!=";
      "max"; "min"; "unary_-"; "toLong"; "toInt"] then
    Some ([], fun _ v _ args => match args with
      | [w] => match number name v w with
          | Some r => ok r
          | None =>
              if called "/" || called "%" then throw (Machine.Other "java.lang.ArithmeticException") else wrong name
          end
      | [] => match v with
          | VObj (Int x) =>
              if called "unary_-" then ok (int_of (- x)%Z) else if called "toLong" then ok (vlong x)
              else if called "toInt" then ok v else wrong name
          | VObj (Long x) =>
              if called "unary_-" then ok (long_of (- x)%Z) else if called "toInt" then ok (int_of x)
              else if called "toLong" then ok v else wrong name
          | _ => wrong name end
      | _ => wrong name end)
  (* a `Char`, a `Short` or a `Byte` is a number of 32 bits here: two are compared as the numbers they are *)
  else if (at_ "scala.Char" || at_ "scala.Short" || at_ "scala.Byte") && known ["<"; "<="; ">"; ">="; "=="; "!="] then
    Some ([], fun _ v _ args => match args with
      | [w] => match number name v w with Some r => ok r | None => wrong name end
      | _ => wrong name end)
  (* `a.max(b)` and `a.min(b)` of two `Int`s or two `Long`s are methods of the object `Int` or `Long` (Scala 3.10),
     each `java.lang.Math`'s of the same name: the larger, the smaller of the two *)
  else if at_ "scala.Int$" && known ["max"; "min"] then
    Some ([], fun _ _ _ args => match args with
      | [VObj (Int x); VObj (Int y)] => ok (vint (if called "max" then Z.max x y else Z.min x y))
      | _ => wrong name end)
  else if at_ "scala.Long$" && known ["max"; "min"] then
    Some ([], fun _ _ _ args => match args with
      | [VObj (Long x); VObj (Long y)] => ok (vlong (if called "max" then Z.max x y else Z.min x y))
      | _ => wrong name end)
  else if at_ "scala.math.BigInt$" && known ["apply"; "int2bigInt"; "long2bigInt"] then
    Some ([], fun _ _ _ args => match args with
      | [VObj (Int x)] | [VObj (Long x)] => ok (vbig x)
      | _ => wrong name end)
  else if (at_ "scala.math.BigInt" || at_ "scala.math.Ordered") && known ("unary_-" :: arithmetic) then
    Some ([], fun _ v _ args => match v, args with
      | VObj (Big _), [w] => match number name v w with
          | Some r => ok r
          | None =>
              if called "/" || called "%" then throw (Machine.Other "java.lang.ArithmeticException") else wrong name
          end
      | VObj (Big x), [] => if called "unary_-" then ok (vbig (- x)%Z) else wrong name
      | _, _ => wrong name end)
  else if at_ "scala.Boolean" then
    if called "&&" then Some ([true], fun _ v _ args => match v, args with
      | VBool true, [d] => apply_fn d []
      | VBool false, [_] => ok (VBool false)
      | _, _ => wrong name end)
    else if called "||" then Some ([true], fun _ v _ args => match v, args with
      | VBool false, [d] => apply_fn d []
      | VBool true, [_] => ok (VBool true)
      | _, _ => wrong name end)
    else if called "unary_!" then Some ([], fun _ v _ _ => match v with
      | VBool b => ok (VBool (negb b))
      | _ => wrong name end)
    else if called "==" then Some ([], fun _ v _ args => match v, args with
      | VBool a, [VBool b] => ok (VBool (Bool.eqb a b))
      | _, _ => wrong name end)
    else if called "!=" then Some ([], fun _ v _ args => match v, args with
      | VBool a, [VBool b] => ok (VBool (negb (Bool.eqb a b)))
      | _, _ => wrong name end)
    else None
  else if at_ "java.lang.String" && called "+" then
    Some ([], fun _ v _ args => match v, args with
      | VObj (Str a), [VObj (Str b)] => ok (vstr (String.append a b))
      | _, [_] => ok (VObj Text)
      | _, _ => wrong name end)
  else if at_ "scala.StringContext$" && called "apply" then Some ([], fun _ _ _ _ => ok (VObj Text))
  else if at_ "scala.StringContext" && called "s" then Some ([], fun _ _ _ _ => ok (VObj Text))
  else None.

(** ** Data made and taken apart *)

(** A member of data or of its companion, by its owner and its name: data made (`apply`) and taken apart
    (`unapply`), a part of a tuple, a `Some`, a `Left` or a `Right` read, an option made, what a `Try` holds. *)
(** How many parts a tuple of the class `owner` has, from 2 to 22 (SLS 12.3.3); none of any other class. With
    `companion`, the same of the object that makes one. *)
Definition tuple_arity (companion : bool) (owner : string) : option nat :=
  find (fun n => String.eqb owner (if companion then cat (tuple n) "$" else tuple n)) (seq 2 21).

(** Which part of a tuple of `n` parts the name `_1` to `_n` is, counted from 0; none of any other name. *)
Definition tuple_part (n : nat) (name : string) : option nat :=
  option_map pred (find (fun k => String.eqb name (cat "_" (nat_text k))) (seq 1 n)).

Definition product (owner name : string) : option Run :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  let made (c : string) : option Run :=
    if called "apply" then Some (fun _ _ _ args => ok (vdata c args))
    else if called "unapply" then Some (fun _ _ _ args => match args with [x] => ok x | _ => wrong name end)
    else None in
  let part (i : nat) : option Run := Some (fun _ v _ _ => match v with
    | VObj (Data _ xs) => match nth_error xs i with Some x => ok x | None => wrong name end
    | _ => wrong name end) in
  let tuple_made (n : nat) : option Run :=
    if called "apply" then Some (fun _ _ _ args =>
      if Nat.eqb (List.length args) n then ok (vdata (tuple n) args) else wrong name)
    else if called "unapply" then Some (fun _ _ _ args => match args with [x] => ok x | _ => wrong name end)
    else None in
  if at_ "scala.Some$" then made c_some
  else if at_ "scala.util.Left$" then made c_left
  else if at_ "scala.util.Right$" then made c_right
  else if at_ "scala.util.Success$" then made c_success
  else if at_ "scala.util.Failure$" then made c_failure
  else if at_ "scala.Some" || at_ c_left || at_ c_right then (if called "value" || called "_1" then part 0 else None)
  else
  match tuple_arity true owner, tuple_arity false owner with
  | Some n, _ => tuple_made n
  | None, Some n => match tuple_part n name with Some i => part i | None => None end
  | None, None =>
  if at_ "scala.collection.immutable.::$" then
    if called "apply" then Some (fun _ _ _ args => match args with
      | [x; VList xs] => ok (VList (x :: xs))
      | _ => wrong name end)
    else if called "unapply" then Some (fun _ _ _ args => match args with [x] => ok x | _ => wrong name end)
    else None
  else if at_ "scala.Option$" && called "apply" then Some (fun _ _ _ args => match args with
    | [x] => ok (if val_eqb x vnull then none else some x)   (* asked of the value whole: not looked into *)
    | _ => wrong name end)
  else if at_ "scala.Option$" && called "empty" then Some (fun _ _ _ _ => ok none)
  else if at_ "scala.util.Try" && called "get" then Some (fun _ v _ _ => match v with
    | VObj (Data c [x]) =>
        if String.eqb c c_success then ok x
        else match as_exn x with Some e => throw e | None => wrong name end
    | _ => wrong name end)
  else None
  end.

(** The collections this library says anything of, each by the object that makes it: a list, a vector, a set and
    a map that do not change. An object of any other name makes nothing here: an `Iterator`, a buffer. *)
Definition makes (on : val) : option (list val -> val) :=
  match on with
  | VObj (Module m) =>
      let at_ (cls : string) := String.eqb m cls || String.eqb m (cls ++ "$") in
      if at_ "scala.collection.immutable.List" || at_ "scala.collection.immutable.Seq" then Some (fun xs => VList xs)
      else if at_ c_vector then Some (fun xs => vdata c_vector [VList xs])
      else if at_ c_set then Some (fun xs => vdata c_set [VList xs])
      else if at_ c_map then Some (fun xs => vdata c_map [VList xs])
      else None
  | _ => None
  end.

(** A collection made by its companion: `List(…)`, `Vector.empty`, `Set.empty`, `Map.empty`. *)
Definition factory (name : string) : option Run :=
  if String.eqb name "empty" then Some (fun _ v _ _ => match makes v with
    | Some made => ok (made [])
    | None => wrong name end)
  else if String.eqb name "apply" then Some (fun _ v _ args => match makes v, args with
    | Some made, [VList xs] => ok (made xs)
    | _, _ => wrong name end)
  else None.

(** ** What is named and not called: an object of the library, a constant *)

Definition constant (owner name : string) : option val :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  if at_ "scala" && called "None" then Some none
  else if at_ "scala.package$" && called "Nil" then Some (VList [])
  else if at_ "scala.package$" && called "BigInt" then Some (VObj (Module "scala.math.BigInt$"))
  else if at_ "scala.package$" && called "List" then Some (VObj (Module "scala.collection.immutable.List$"))
  else if at_ "scala.package$" && called "Vector" then Some (VObj (Module "scala.collection.immutable.Vector$"))
  else if at_ "scala.package$" && called "Seq" then Some (VObj (Module "scala.collection.immutable.List$"))
  else if at_ "scala.package$" && called "Left" then Some (VObj (Module "scala.util.Left$"))
  else if at_ "scala.package$" && called "Right" then Some (VObj (Module "scala.util.Right$"))
  else if at_ "scala.package$" && called "::" then Some (VObj (Module "scala.collection.immutable.::$"))
  else if at_ "scala.Predef$" && called "Set" then Some (VObj (Module "scala.collection.immutable.Set$"))
  else if at_ "scala.Predef$" && called "Map" then Some (VObj (Module "scala.collection.immutable.Map$"))
  else if at_ "scala.concurrent.duration.Duration$" && called "Inf" then Some (vdata c_forever [])
  else if at_ "scala.compiletime.package$package$" && called "uninitialized" then Some vnull
  else None.

(** ** The rest: functions applied, exceptions made and thrown, what is not fatal, durations *)

Definition misc (owner name : string) : option (list bool * Run) :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  let plain (f : Run) : option (list bool * Run) := Some ([], f) in
  if called "apply" && (at_ "scala.Function0" || at_ "scala.Function1" || at_ "scala.Function2"
      || at_ "scala.Function3" || at_ "scala.ContextFunction1" || at_ "scala.ContextFunction2") then
    plain (fun _ v _ args => apply_fn v args)
  else if at_ "java.lang.Runnable" && called "run" then plain (fun _ v _ _ => apply_fn v [])
  else if at_ "<special-ops>" && called "throw" then plain (fun _ _ _ args => match args with
    | [x] => match as_exn x with
        | Some e => throw e
        | None =>   (* `throw null` throws a NullPointerException *)
            if val_eqb x vnull then throw (Machine.Other "java.lang.NullPointerException")
            else wrong "a throw of what is no exception"
        end
    | _ => wrong name end)
  else if called "<init>" && (existsb (String.eqb "java.lang.Throwable") (supers owner)
      || at_ "java.lang.Throwable") then
    plain (fun _ _ _ _ => ok (VExn (made_exn owner)))
  else if at_ "java.lang.Object" && called "<init>" then plain (fun _ _ _ _ => ok VUnit)
  else if at_ "scala.util.control.NonFatal$" && called "unapply" then plain (fun _ _ _ args => match args with
    | [VExn InterruptedException] => ok none
    | [x] => ok (some x)
    | _ => wrong name end)
  else if at_ "scala.util.control.NonFatal$" && called "apply" then plain (fun _ _ _ args => match args with
    | [VExn InterruptedException] => ok (VBool false)
    | [_] => ok (VBool true)
    | _ => wrong name end)
  else if at_ "scala.Predef$" && called "println" then plain (fun _ _ _ _ => ok VUnit)
  else if at_ "scala.Predef$" && called "identity" then plain (fun _ _ _ args => match args with
    | [x] => ok x
    | _ => wrong name end)
  else if at_ "scala.Predef$" && called "classOf" then plain (fun _ _ ts _ => match ts with
    | [t] => match ty_class t with Some c => ok (VObj (ClassOf c)) | None => wrong name end
    | _ => wrong name end)
  else if at_ "java.lang.Class" && called "isInstance" then plain (fun ctx v _ args => match v, args with
    | VObj (ClassOf c), [x] => match c_isa ctx x c with
        | Some b => ok (VBool b)
        | None => wrong "a test of a class on a value whose class is not known" end
    | _, _ => wrong name end)
  else if at_ "scala.reflect.ClassTag$" && called "apply" then plain (fun _ _ _ args => match args with
    | [x] => ok (vdata "scala.reflect.ClassTag" [x])
    | _ => wrong name end)
  else if at_ "scala.reflect.ClassTag" && called "runtimeClass" then plain (fun _ v _ _ => match v with
    | VObj (Data _ [x]) => ok x
    | _ => wrong name end)
  else if at_ "scala.concurrent.duration.package$" && called "DurationLong" then
    plain (fun _ _ _ args => match args with [x] => ok x | _ => wrong name end)
  else if at_ "scala.concurrent.duration.package$" && called "DurationInt" then
    plain (fun _ _ _ args => match args with [VObj (Int x)] => ok (vlong x) | _ => wrong name end)
  else if at_ "scala.concurrent.duration.DurationConversions" then
    let scaled (factor : Z) : option (list bool * Run) := plain (fun _ v _ _ => match v with
      | VObj (Long x) | VObj (Int x) => ok (vdata c_duration [long_of (x * factor)%Z])
      | _ => wrong name end) in
    if called "nanos" || called "nanoseconds" || called "nano" || called "nanosecond" then scaled 1%Z
    else if called "micros" || called "microseconds" || called "micro" || called "microsecond" then scaled 1000%Z
    else if called "millis" || called "milliseconds" || called "milli" || called "millisecond" then
      scaled 1000000%Z
    else if called "seconds" || called "second" then scaled 1000000000%Z
    else if called "minutes" || called "minute" then scaled 60000000000%Z
    else if called "hours" || called "hour" then scaled 3600000000000%Z
    else if called "days" || called "day" then scaled 86400000000000%Z
    else None
  else if (at_ "scala.concurrent.duration.Duration" || at_ c_duration)
      && (called "toMillis" || called "toNanos" || called "isFinite") then
    plain (fun _ v _ _ => match v with
      | VObj (Data _ [VObj (Long ns)]) =>
          if called "toMillis" then ok (long_of (Z.quot ns 1000000%Z))
          else if called "toNanos" then ok (vlong ns)
          else if called "isFinite" then ok (VBool true)
          else wrong name
      | VObj (Data _ []) => if called "isFinite" then ok (VBool false) else wrong name
      | _ => wrong name end)
  else if at_ "scala.util.Either$.LeftProjection" && called "getOrElse" then
    Some ([true], fun _ v _ args => match v, args with
      | VObj (Data _ [VObj (Data c [x])]), [d] => if String.eqb c c_left then ok x else apply_fn d []
      | _, _ => wrong name end)
  else if at_ "scala.runtime.ScalaRunTime$" && called "_toString" then plain (fun _ _ _ _ => ok (VObj Text))
  else if called "toString" then plain (fun _ _ _ _ => ok (VObj Text))
  else None.
