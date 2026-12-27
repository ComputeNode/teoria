(** The meaning of a call of a collection of Scala's library: a list, an option, a vector, a set, a map.

    A collection is data, and a method of it is the function it is. A method that takes a function calls it,
    item by item (`first`, `any`, `keep`, `each`, `fold`). *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk.
Require Import FrFlow.Scala.LibraryData.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** ** Collections

    A list is its elements; a vector, a set and a map are data over a list of theirs. *)

(** The elements of a collection; none of a value that is no collection. *)
Definition elems (v : val) : option (list val) :=
  match v with
  | VList xs => Some xs
  | VObj (Data _ [VList xs]) => Some xs
  | _ => None
  end.

(** The same kind of collection as `like`, with other elements. *)
Definition rebuilt (like : val) (xs : list val) : val :=
  match like with
  | VObj (Data c [VList _]) => vdata c [VList xs]
  | _ => VList xs
  end.

(** `f` called on each item in turn: what it gave of each, in order. *)
Fixpoint each (f : val -> program (outcome val)) (xs : list val) : program (outcome (list val)) :=
  match xs with
  | [] => ok []
  | x :: rest => y <~ f x ;; ys <~ each f rest ;; ok (y :: ys)
  end.

(** Whether `p` holds of some item: `p` called on each in turn, up to the first it holds of. *)
Fixpoint any (p : val -> program (outcome bool)) (xs : list val) : program (outcome bool) :=
  match xs with
  | [] => ok false
  | x :: rest => b <~ p x ;; if b then ok true else any p rest
  end.

(** The items `p` holds of, in order: `p` called on each in turn. *)
Fixpoint keep (p : val -> program (outcome bool)) (xs : list val) : program (outcome (list val)) :=
  match xs with
  | [] => ok []
  | x :: rest => b <~ p x ;; ys <~ keep p rest ;; ok (if b then x :: ys else ys)
  end.

(** The first item `p` holds of, if there is one: `p` called on each in turn, up to that one. *)
Fixpoint first (p : val -> program (outcome bool)) (xs : list val) : program (outcome (option val)) :=
  match xs with
  | [] => ok None
  | x :: rest => b <~ p x ;; if b then ok (Some x) else first p rest
  end.

(** `f` called on `acc` and each item in turn, each result given to the next call: the last result. *)
Fixpoint fold (f : val -> val -> program (outcome val)) (acc : val) (xs : list val) : program (outcome val) :=
  match xs with
  | [] => ok acc
  | x :: rest => acc' <~ f acc x ;; fold f acc' rest
  end.

(** The truth value a function gave; any other value is a call not as its meaning takes it. *)
Definition truth (v : val) : program (outcome bool) :=
  match v with VBool b => ok b | _ => wrong "a function that gave no truth value" end.

(** Whether a collection keeps its elements in the order they are read here: a list, a vector. A set and a map
    do not, so nothing is said of a part of one taken by place. *)
Definition in_order (v : val) : bool :=
  match v with
  | VList _ => true
  | VObj (Data c [VList _]) => String.eqb c c_vector
  | _ => false
  end.

(** A method of a collection, by its name: the same for a list, a vector, a set, whatever declares it. *)
Definition collection (name : string) : option Run :=
  let on (f : Eq -> val -> list val -> list val -> program (outcome val)) : option Run :=
    Some (fun ctx v _ args => match elems v with Some xs => f (c_eq ctx) v xs args | None => wrong name end) in
  let called (n : string) := String.eqb name n in
  if called "foreach" then on (fun _ _ xs args => match args with
    | [f] => _ <~ each (fun x => apply_fn f [x]) xs ;; ok VUnit
    | _ => wrong name end)
  else if called "map" then on (fun _ v xs args => match args with
    | [f] => ys <~ each (fun x => apply_fn f [x]) xs ;; ok (rebuilt v ys)
    | _ => wrong name end)
  else if called "flatMap" then on (fun _ v xs args => match args with
    | [f] =>
        ys <~ each (fun x => apply_fn f [x]) xs ;;
        ok (rebuilt v (flat_map (fun y => match elems y with Some zs => zs | None => [] end) ys))
    | _ => wrong name end)
  else if called "exists" then on (fun _ _ xs args => match args with
    | [f] => b <~ any (fun x => r <~ apply_fn f [x] ;; truth r) xs ;; ok (VBool b)
    | _ => wrong name end)
  else if called "forall" then on (fun _ _ xs args => match args with
    | [f] => b <~ any (fun x => r <~ apply_fn f [x] ;; t <~ truth r ;; ok (negb t)) xs ;; ok (VBool (negb b))
    | _ => wrong name end)
  else if called "filter" then on (fun _ v xs args => match args with
    | [f] => ys <~ keep (fun x => r <~ apply_fn f [x] ;; truth r) xs ;; ok (rebuilt v ys)
    | _ => wrong name end)
  else if called "find" then on (fun _ _ xs args => match args with
    | [f] => y <~ first (fun x => r <~ apply_fn f [x] ;; truth r) xs ;;
        ok (match y with Some x => some x | None => none end)
    | _ => wrong name end)
  else if called "foldLeft" then on (fun _ _ xs args => match args with
    | [z; f] => fold (fun acc x => apply_fn f [acc; x]) z xs
    | _ => wrong name end)
  else if called "isEmpty" then on (fun _ _ xs _ => ok (VBool (match xs with [] => true | _ => false end)))
  else if called "nonEmpty" then on (fun _ _ xs _ => ok (VBool (match xs with [] => false | _ => true end)))
  else if called "size" || called "length" then on (fun _ _ xs _ => ok (int_of (Z.of_nat (List.length xs))))
  else if called "head" then on (fun _ _ xs _ => match xs with
    | x :: _ => ok x
    | [] => throw NoSuchElementException end)
  else if called "headOption" then on (fun _ _ xs _ => ok (match xs with x :: _ => some x | [] => none end))
  else if called "tail" then on (fun _ v xs _ => match xs with
    | _ :: rest => ok (rebuilt v rest)
    | [] => throw (Machine.Other "java.lang.UnsupportedOperationException") end)
  else if called "reverse" then on (fun _ v xs _ => ok (rebuilt v (rev xs)))
  else if called "take" then on (fun _ v xs args => match args with
    | [VObj (Int n)] => if in_order v then ok (rebuilt v (firstn (Z.to_nat n) xs)) else wrong name
    | _ => wrong name end)
  else if called "drop" then on (fun _ v xs args => match args with
    | [VObj (Int n)] => if in_order v then ok (rebuilt v (skipn (Z.to_nat n) xs)) else wrong name
    | _ => wrong name end)
  else if called "splitAt" then on (fun _ v xs args => match args with
    | [VObj (Int n)] =>
        if in_order v
        then ok (pair (rebuilt v (firstn (Z.to_nat n) xs)) (rebuilt v (skipn (Z.to_nat n) xs)))
        else wrong name
    | _ => wrong name end)
  else if called "toList" then on (fun _ _ xs _ => ok (VList xs))
  else if called "toVector" then on (fun _ _ xs _ => ok (vdata c_vector [VList xs]))
  else if called "toSeq" then on (fun _ v _ _ => ok v)
  else if called "::" then on (fun _ _ xs args => match args with [x] => ok (VList (x :: xs)) | _ => wrong name end)
  else if called ":+" || called "appended" then on (fun _ v xs args => match args with
    | [x] => ok (rebuilt v (xs ++ [x]))
    | _ => wrong name end)
  else if called "+:" || called "prepended" then on (fun _ v xs args => match args with
    | [x] => ok (rebuilt v (x :: xs))
    | _ => wrong name end)
  else if called "++" || called "concat" then on (fun _ v xs args => match args with
    | [w] => match elems w with Some ys => ok (rebuilt v (xs ++ ys)) | None => wrong name end
    | _ => wrong name end)
  (* `xs ::: ys` is `ys.:::(xs)`: of a list, the list of its argument's elements, then its own *)
  else if called ":::" then on (fun _ v xs args => match v, args with
    | VList _, [VList ys] => ok (VList (ys ++ xs))
    | _, _ => wrong name end)
  else if called "apply" then on (fun _ _ xs args => match args with
    | [VObj (Int i)] => match nth_error xs (Z.to_nat i) with
        | Some x => ok x
        | None => throw (Machine.Other "java.lang.IndexOutOfBoundsException") end
    | _ => wrong name end)
  else if called "contains" then on (fun eq _ xs args => match args with
    | [x] => b <~ any (fun y => eq y x) xs ;; ok (VBool b)
    | _ => wrong name end)
  else if called "+" || called "incl" then on (fun eq v xs args => match args with
    | [x] => b <~ any (fun y => eq y x) xs ;; ok (if b then v else rebuilt v (xs ++ [x]))
    | _ => wrong name end)
  else if called "-" || called "excl" then on (fun eq v xs args => match args with
    | [x] => ys <~ keep (fun y => b <~ eq y x ;; ok (negb b)) xs ;; ok (rebuilt v ys)
    | _ => wrong name end)
  else None.

(** A map: its entries, each a pair. *)
Definition entry_key (e : val) : val := match e with VObj (Data _ [k; _]) => k | _ => VUnit end.
(** The value of an entry: the second of its pair. *)
Definition entry_value (e : val) : val := match e with VObj (Data _ [_; v]) => v | _ => VUnit end.

(** The value of the first entry whose key is `k` by `eq`, if there is one. *)
Fixpoint find_entry (eq : Eq) (k : val) (es : list val) : program (outcome (option val)) :=
  match es with
  | [] => ok None
  | e :: rest => b <~ eq (entry_key e) k ;; if b then ok (Some (entry_value e)) else find_entry eq k rest
  end.

(** A method of a map, by its name. *)
Definition map_method (name : string) : option Run :=
  let on (f : Eq -> list val -> list val -> program (outcome val)) : option Run :=
    Some (fun ctx v _ args => match v with
      | VObj (Data _ [VList es]) => f (c_eq ctx) es args
      | _ => wrong name end) in
  let called (n : string) := String.eqb name n in
  let without (eq : Eq) (k : val) (es : list val) : program (outcome (list val)) :=
    keep (fun e => b <~ eq (entry_key e) k ;; ok (negb b)) es in
  if called "get" then on (fun eq es args => match args with
    | [k] => r <~ find_entry eq k es ;; ok (match r with Some v => some v | None => none end)
    | _ => wrong name end)
  else if called "contains" then on (fun eq es args => match args with
    | [k] => r <~ find_entry eq k es ;; ok (VBool (match r with Some _ => true | None => false end))
    | _ => wrong name end)
  else if called "apply" then on (fun eq es args => match args with
    | [k] => r <~ find_entry eq k es ;;
        match r with Some v => ok v | None => throw NoSuchElementException end
    | _ => wrong name end)
  else if called "getOrElse" then on (fun eq es args => match args with
    | [k; d] => r <~ find_entry eq k es ;; match r with Some v => ok v | None => apply_fn d [] end
    | _ => wrong name end)
  else if called "updated" then on (fun eq es args => match args with
    | [k; v] => rest <~ without eq k es ;; ok (vdata c_map [VList (rest ++ [pair k v])])
    | _ => wrong name end)
  else if called "+" then on (fun eq es args => match args with
    | [VObj (Data _ [k; v])] => rest <~ without eq k es ;; ok (vdata c_map [VList (rest ++ [pair k v])])
    | _ => wrong name end)
  else if called "removed" || called "-" then on (fun eq es args => match args with
    | [k] => rest <~ without eq k es ;; ok (vdata c_map [VList rest])
    | _ => wrong name end)
  else None.

(** Whether a value is a map. *)
Definition is_map (v : val) : bool :=
  match v with VObj (Data c _) => String.eqb c c_map | _ => false end.

(** A method of an option. *)
Definition option_method (name : string) : option (list bool * Run) :=
  let called (n : string) := String.eqb name n in
  let on (lazy : list bool) (f : option val -> list val -> program (outcome val)) : option (list bool * Run) :=
    Some (lazy, fun _ v _ args => match v with
      | VObj (Data c xs) =>
          if String.eqb c c_none then f None args
          else match xs with [x] => f (Some x) args | _ => wrong name end
      | _ => wrong name end) in
  if called "getOrElse" then on [true] (fun o args => match o, args with
    | Some x, _ => ok x
    | None, [d] => apply_fn d []
    | _, _ => wrong name end)
  else if called "orElse" then on [true] (fun o args => match o, args with
    | Some x, _ => ok (some x)
    | None, [d] => apply_fn d []
    | _, _ => wrong name end)
  else if called "isDefined" || called "nonEmpty" then
    on [] (fun o _ => ok (VBool (match o with Some _ => true | None => false end)))
  else if called "isEmpty" then on [] (fun o _ => ok (VBool (match o with Some _ => false | None => true end)))
  else if called "get" then on [] (fun o _ => match o with Some x => ok x | None => throw NoSuchElementException end)
  else if called "map" then on [] (fun o args => match o, args with
    | Some x, [f] => y <~ apply_fn f [x] ;; ok (some y)
    | None, [_] => ok none
    | _, _ => wrong name end)
  else if called "flatMap" then on [] (fun o args => match o, args with
    | Some x, [f] => apply_fn f [x]
    | None, [_] => ok none
    | _, _ => wrong name end)
  else if called "foreach" then on [] (fun o args => match o, args with
    | Some x, [f] => _ <~ apply_fn f [x] ;; ok VUnit
    | None, [_] => ok VUnit
    | _, _ => wrong name end)
  else if called "fold" then on [true] (fun o args => match o, args with
    | Some x, [_; f] => apply_fn f [x]
    | None, [d; _] => apply_fn d []
    | _, _ => wrong name end)
  else if called "toList" then on [] (fun o _ => ok (VList (match o with Some x => [x] | None => [] end)))
  else None.

(** A method of an `Either`. *)
Definition either_method (name : string) : option (list bool * Run) :=
  let called (n : string) := String.eqb name n in
  let on (lazy : list bool) (f : bool -> val -> list val -> program (outcome val)) : option (list bool * Run) :=
    Some (lazy, fun _ v _ args => match v with
      | VObj (Data c [x]) => f (String.eqb c c_right) x args
      | _ => wrong name end) in
  if called "isLeft" then on [] (fun right _ _ => ok (VBool (negb right)))
  else if called "isRight" then on [] (fun right _ _ => ok (VBool right))
  else if called "getOrElse" then on [true] (fun right x args => match args with
    | [d] => if right then ok x else apply_fn d []
    | _ => wrong name end)
  else if called "map" then on [] (fun right x args => match args with
    | [f] => if right then y <~ apply_fn f [x] ;; ok (vdata c_right [y]) else ok (vdata c_left [x])
    | _ => wrong name end)
  else if called "left" then on [] (fun right x _ => ok (vdata "scala.util.Either$.LeftProjection"
    [vdata (if right then c_right else c_left) [x]]))
  else if called "fold" then on [] (fun right x args => match args with
    | [f; g] => apply_fn (if right then g else f) [x]
    | _ => wrong name end)
  else None.
