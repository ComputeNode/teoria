(** What the operations of code do to Scala's values: the tests of a value's class, equality, a value computed
    once, an object's fields, the objects that are modules, and a call of a member.

    Code is statements (`FrFlow/Code/Anf.v`); an operation of a statement is a program of the machine's operations
    written with the definitions here (`FrFlow/Code/Prims.v`). A call of a method is a call of the closure
    `Method`: which statement runs is found when it is called, from the class of what it is called on
    (`Anf.member`).

    What the code takes from outside the program (the JDK, Scala's library) is a `primitive`: for each
    definition, what a call of it does (`Library.v`). A definition with no meaning here is `stuck`: it may do
    anything, so a proof passes it only where it is not reached, and a run stops at it.

    One thing is not as the JVM has it: an object with values of its own (a module) is made before the program
    starts (`Run.state0`), where the JVM makes it when it is first used. *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** Concatenation: the text `a`, then the text `b`. *)
Definition cat (a b : string) : string := String.append a b.

(** A definition from outside the program: which of its arguments it takes by name, and what a call does,
    given what the program says of values (`context`), what it is called on, its type arguments and its
    arguments. *)
Record context := Context {
  c_eq : val -> val -> program (outcome bool);              (* how two values are compared: `==` *)
  c_isa : val -> string -> option bool }.   (* whether a value is of a class *)

(** A primitive: which of its arguments it takes by name (`p_by_name`), and what a call of it does (`p_run`). *)
Record primitive := Prim {
  p_by_name : list bool;
  p_run : context -> val -> list ty -> list val -> program (outcome val) }.

Section Meaning.

  Variable T : table.
  (** What a class from outside inherits from. *)
  Variable supers : string -> list string.

  (** ** Values *)

  (** The class a value is of, when the code runs. *)
  Definition exn_class (x : exn) : string :=
    match x with
    | InterruptedException => "java.lang.InterruptedException"
    | ExecutionException _ => "java.util.concurrent.ExecutionException"
    | IllegalStateException => "java.lang.IllegalStateException"
    | IllegalThreadStateException => "java.lang.IllegalThreadStateException"
    | NullPointerException => "java.lang.NullPointerException"
    | NoSuchElementException => "java.util.NoSuchElementException"
    | Machine.Other c => c
    | Thrown _ _ => "java.lang.Throwable"
    end.

  (** The class of a value; none of `null` and of a closure. *)
  Definition class_of_val (v : val) : option string :=
    match v with
    | VUnit => Some "scala.Unit"
    | VBool _ => Some "scala.Boolean"
    | VTid _ => Some "java.lang.Thread"
    | VExn x => Some (exn_class x)
    | VList [] => Some "scala.collection.immutable.Nil$"
    | VList _ => Some "scala.collection.immutable.::"
    | VObj (Ref c _) | VObj (Ext c _) => Some c
    | VObj (Int _) => Some "scala.Int"
    | VObj (Long _) => Some "scala.Long"
    | VObj (Big _) => Some "scala.math.BigInt"
    | VObj (Str _) | VObj Text => Some "java.lang.String"
    | VObj (Data c _) => Some c
    | VObj (Module m) => Some m
    | VObj (ClassOf _) => Some "java.lang.Class"
    | VObj Null | VCode _ => None
    end.

  (** Whether a class from outside is `target` or inherits from it. *)
  Definition outside_is (cls target : string) : bool :=
    String.eqb cls target || existsb (String.eqb target) (supers cls).

  (** Whether a value of class `cls` is a `target`: an object of the program by what its class inherits from in
      the program and what those inherit from outside; any other value by what `supers` says of its class. *)
  Definition is_a (v : val) (cls target : string) : bool :=
    String.eqb target "scala.Any" || String.eqb target "java.lang.Object" || String.eqb target "scala.AnyRef"
      || match v with
         | VObj (Ref _ _) => existsb (fun a => outside_is a target) (own T cls)
         | _ => outside_is cls target
         end.

  (** Whether a value is of a type, as far as the JVM can tell when the code runs: a type parameter is not
      tested. `None`: not known here. *)
  Fixpoint instance (v : val) (t : ty) : option bool :=
    match t with
    | TyRef name => match class_of_val v with
        | Some c => Some (is_a v c name)
        | None => match v with VObj Null => Some false | _ => None end
        end
    | TyAlias _ named => instance v named
    | TyLambda _ body => instance v body
    | TyApp c _ => instance v c
    | TyAnnot u _ => instance v u
    | TyOr a b => match instance v a, instance v b with
        | Some x, Some y => Some (x || y)
        | _, _ => None
        end
    | TyAnd a b => match instance v a, instance v b with
        | Some x, Some y => Some (x && y)
        | _, _ => None
        end
    | _ => None
    end.

  (** Whether data of the class `c` holds its elements in no order: a set and a map that do not change
      (`LibraryData.c_set`, `c_map`), each data over the list of its elements, or of its entries. Two sets are
      equal where each holds every element of the other, and two maps where each has every entry of the other,
      whatever order they were put in (`scala.collection.Set.equals`, `Map.equals`). *)
  Definition unordered (c : string) : bool :=
    String.eqb c "scala.collection.immutable.Set" || String.eqb c "scala.collection.immutable.Map".

  (** Two values compared as data: `None` where it is for a method of the code to say (an object of a class
      with its own `equals`), or is not known (two functions, two texts not both known). A text is only a
      text, and a function only itself: neither is `null`, a number or another object. Two sets, and two maps,
      are compared by what they hold, in whatever order (`unordered`). *)
  Fixpoint same_val (fuel : nat) (a b : val) : option bool :=
    match fuel with
    | 0 => None
    | S fuel' =>
        let all := fix all (xs ys : list val) : option bool :=
          match xs, ys with
          | [], [] => Some true
          | x :: xs', y :: ys' => match same_val fuel' x y with
              | Some true => all xs' ys'
              | other => other
              end
          | _, _ => Some false
          end in
        (* whether `x` is the same as one of `ys` *)
        let among := fix among (x : val) (ys : list val) : option bool :=
          match ys with
          | [] => Some false
          | y :: ys' => match same_val fuel' x y with
              | Some false => among x ys'
              | other => other
              end
          end in
        (* whether each of `xs` is the same as one of `ys` *)
        let within := fix within (xs ys : list val) : option bool :=
          match xs with
          | [] => Some true
          | x :: xs' => match among x ys with
              | Some true => within xs' ys
              | other => other
              end
          end in
        match a, b with
        | VUnit, VUnit => Some true
        | VBool x, VBool y => Some (Bool.eqb x y)
        | VTid x, VTid y => Some (same_place x y)
        | VExn x, VExn y => Some (if exn_eq_dec x y then true else false)
        | VList xs, VList ys => all xs ys
        | VObj (Int x), VObj (Int y) | VObj (Long x), VObj (Long y) => Some (Z.eqb x y)
        | VObj (Int x), VObj (Long y) | VObj (Long x), VObj (Int y) => Some (Z.eqb x y)
        | VObj (Big x), VObj (Big y) | VObj (Big x), VObj (Int y) | VObj (Big x), VObj (Long y)
        | VObj (Int x), VObj (Big y) | VObj (Long x), VObj (Big y) => Some (Z.eqb x y)
        | VObj (Str x), VObj (Str y) => Some (String.eqb x y)
        | VObj Null, VObj Null => Some true
        | VObj (Ext c r), VObj (Ext c' r') => Some (same_place r r' && String.eqb c c')
        | VObj (Ref c r), VObj (Ref c' r') => if same_place r r' && String.eqb c c' then Some true else
            match named T c "equals" with Some _ => None | None => Some false end
        | VObj (Data c xs), VObj (Data c' ys) =>
            if String.eqb c c' then
              if unordered c then
                match xs, ys with
                | [VList xs'], [VList ys'] =>
                    match within xs' ys' with Some true => within ys' xs' | other => other end
                | _, _ => None
                end
              else all xs ys
            else Some false
        | VObj (Module m), VObj (Module m') => Some (String.eqb m m')
        | VObj (ClassOf c), VObj (ClassOf c') => Some (String.eqb c c')
        | VObj Text, VObj Text | VObj Text, VObj (Str _) | VObj (Str _), VObj Text | VCode _, VCode _ => None
        | VObj (Ref c _), VObj Text | VObj (Ref c _), VCode _ =>
            match named T c "equals" with Some _ => None | None => Some false end
        | VObj Text, _ | _, VObj Text | VCode _, _ | _, VCode _ => Some false
        | _, _ => Some false
        end
    end.

  (** What an object's `equals` gives: the method the code has for its class. *)
  Definition by_equals (d : tree) (a b : val) : program (outcome bool) :=
    r <~ invoke (Method (def_sym d)) (VList [a; b]) ;;
    match r with VBool x => ok x | _ => stuck "equals gave no truth value" end.

  (** Two values that are not compared as data alone, because they hold objects of classes with their own
      `equals`: a list and data are compared part by part, in order, up to the first parts that differ, and
      an object by its class's `equals`. Nothing is said of two sets or two maps that are not compared as data
      alone: which elements of the two the JVM compares is not said here. *)
  Fixpoint deep_equal (fuel : nat) (a b : val) : program (outcome bool) :=
    match fuel with
    | 0 => stuck "two values compared that this meaning cannot compare"
    | S fuel' =>
        let all := fix all (xs ys : list val) : program (outcome bool) :=
          match xs, ys with
          | [], [] => ok true
          | x :: xs', y :: ys' => r <~ deep_equal fuel' x y ;; if r then all xs' ys' else ok false
          | _, _ => ok false
          end in
        match a, b with
        | VObj (Ref c r), VObj (Ref c' r') =>
            if same_place r r' && String.eqb c c' then ok true else
            match named T c "equals" with Some d => by_equals d a b | None => ok false end
        | VList xs, VList ys => all xs ys
        | VObj (Data c xs), VObj (Data c' ys) =>
            if String.eqb c c' then
              if unordered c then
                match same_val 64 a b with
                | Some r => ok r
                | None => stuck "two sets or two maps compared that this meaning cannot compare"
                end
              else all xs ys
            else ok false
        | _, _ =>
            match same_val 64 a b with
            | Some r => ok r
            | None => stuck "two values compared that this meaning cannot compare"
            end
        end
    end.

  (** `a == b`: the `equals` of `a`'s class where the code gives it one, else the comparison of data, and of
      data that holds such objects part by part. *)
  Definition equal (a b : val) : program (outcome bool) :=
    let plain := match same_val 64 a b with
      | Some r => ok r
      | None => deep_equal 64 a b
      end in
    match a, b with
    | VObj (Ref c r), VObj (Ref c' r') =>
        if same_place r r' && String.eqb c c' then ok true else
        match named T c "equals" with
        | Some d => by_equals d a b
        | None => plain
        end
    | _, _ => plain
    end.

  (** ** Variables, objects, fields *)

  (** A lazy value read: its value, or `compute` run by the thread that is the first to read it; if that
      throws, the next read runs it again. *)
  Definition lazily (r : nat) (name : string) (what : once) (compute : program (outcome val)) : program (outcome val) :=
    x <~ perform (Enter r name what) ;;
    match x with
    | Some v => ok v
    | None => and_then compute (fun o => match o with
        | Ok v => _ <~ perform (ObjSet r name v) ;; ok v
        | other => and_then (perform (ObjSet r (entered name) VUnit)) (fun _ => Done other)
        end)
    end.

  (** What a name gives that holds `v`: a `var` is the object that holds its value, a `lazy val` the object
      that holds it once it is evaluated, an argument passed by name is run, a function written with no
      parameter list is called; any other value is itself. *)
  Definition held (v : val) : program (outcome val) :=
    match v with
    | VObj (Ref c r) =>
        if is_var c then perform (ObjGet r var_field)
        else if String.eqb c lazy_class then
          lazily r lazy_field OfMethod (
            th <~ perform (ObjGet r thunk_field) ;;
            match th with VCode c => invoke c VUnit | _ => stuck "a lazy value with nothing that gives it" end)
        else ok (VObj (Ref c r))
    | VCode (Thunk b sc) => invoke (Thunk b sc) VUnit
    | VCode (Fn (DefDef s flags [] type body overridden) sc group) =>
        invoke (Fn (DefDef s flags [] type body overridden) sc group) (VList [])
    | v => ok v
    end.

  (** The one object of a module's class: a place of the heap if it has state, else its name. *)
  Definition module_val (cls : string) : val :=
    match module_at T cls with Some r => vref cls r | None => VObj (Module cls) end.

  (** Where an object keeps that it is initialised. *)
  Definition init_field : string := "<init>".

  (** An object named. One that runs something when it is made is initialised by the first thread to name it,
      as the JVM initialises a class (JLS 12.4.2): a thread that names it meanwhile waits, the thread that
      initialises it sees it as it is so far. If its initialiser throws, that thread gets
      `ExceptionInInitializerError`, and every later naming `NoClassDefFoundError`. *)
  Definition module_init (cls : string) (r : nat) : program (outcome val) :=
    x <~ perform (Enter r init_field OfClass) ;;
    match x with
    | Some VUnit => ok (vref cls r)
    | Some _ => throw (Machine.Other "java.lang.NoClassDefFoundError")
    | None =>
        Call (Init cls) (VList [vref cls r]) (fun made => match made with
          | inr _ => _ <~ perform (ObjSet r init_field VUnit) ;; ok (vref cls r)
          | inl _ =>
              _ <~ perform (ObjSet r init_field (VBool false)) ;;
              throw (Machine.Other "java.lang.ExceptionInInitializerError")
          end)
    end.

  (** A module named: its object at its place, initialised first where making it runs something; its name where
      it has no state. *)
  Definition module_obj (cls : string) : program (outcome val) :=
    match module_at T cls with
    | Some r => if needs_init T cls then module_init cls r else ok (vref cls r)
    | None => ok (VObj (Module cls))
    end.

  (** The fields an object of a class has when it is made, each with what the JVM gives a field not yet
      assigned: zero, false, or no object. A lazy value is no field until it is evaluated. *)
  Definition unset (t : ty) : val :=
    match ty_class t with
    | Some c =>
        if String.eqb c "scala.Int" || String.eqb c "scala.Short" || String.eqb c "scala.Byte"
           || String.eqb c "scala.Char" then vint 0
        else if String.eqb c "scala.Long" then vlong 0
        else if String.eqb c "scala.Boolean" then VBool false
        else if String.eqb c "scala.Unit" then VUnit
        else vnull
    | None => vnull
    end.

  (** The fields of a new object of class `cls`: each value its class and the classes of the program it
      inherits from declare, unset. *)
  Definition fields_of (cls : string) : list (string * val) :=
    flat_map (fun name => match class_of T name with
      | Some c => flat_map (fun d => match d with
          | ValDef _ flags t _ =>
              if flagged "Lazy" flags || flagged "Module" flags then [] else [(def_name d, unset t)]
          | _ => [] end) (class_body c)
      | None => [] end) (own T cls).

  (** A field read: of an object of the program, one step of the machine; of any other value, stuck. *)
  Definition get_field (v : val) (name : string) : program (outcome val) :=
    match v with
    | VObj (Ref _ r) => perform (ObjGet r name)
    | _ => stuck (cat "a field read of what is no object: " name)
    end.

  (** Whether a field of a class is declared `volatile`. *)
  Definition volatile (cls name : string) : bool :=
    match named T cls name with Some d => flagged "@scala.volatile" (def_flags d) | None => false end.

  (** A field assigned: in two steps, the field marked and then the value stored, unless the field is volatile
      (`Machine.writing`). So is a variable of a method, and an element of an array (`LibraryJdk`). *)
  Definition set_field (v : val) (name : string) (x : val) : program (outcome val) :=
    match v with
    | VObj (Ref cls r) =>
        if volatile cls name then _ <~ perform (ObjSet r name x) ;; ok VUnit
        else _ <~ perform (ObjMark r name) ;; _ <~ perform (ObjSet r name x) ;; ok VUnit
    | _ => stuck (cat "a field assigned of what is no object: " name)
    end.

  (** A class written inside a method: its objects keep the variables in scope where they are made. *)
  Definition is_local (cls : string) : bool :=
    existsb (fun a => Ascii.eqb a "#"%char) (list_ascii_of_string cls).

  (** ** Calls *)

  (** A call of the method `s` on `on` with `args`: the closure `Method s`, called with all of them. *)
  Definition call_method (s : sym) (on : val) (args : list val) : program (outcome val) :=
    invoke (Method s) (VList (on :: args)).

  (** The method of the program that a call of `s` on `v` runs: `v` is an object of the program whose class
      has one. *)
  Definition implemented (v : val) (s : sym) : option tree :=
    match v with VObj (Ref cls _) => impl T cls s | _ => None end.

  (** A thrown exception as the value a handler is given: an object of a class of the program is its place. *)
  Definition exn_val (x : exn) : program (outcome val) :=
    match x with
    | Thrown cls r => ok (vref cls r)
    | _ => ok (VExn x)
    end.

  (** The value a handler is given for the exception `x` it caught: what `exn_val x` gives. *)
  Definition exception_value (x : exn) : val :=
    match x with
    | Thrown cls r => vref cls r
    | _ => VExn x
    end.

  (** `exn_val x` is the program that gives `exception_value x` and does nothing. *)
  Lemma exn_val_gives (x : exn) : exn_val x = ok (exception_value x).
  Proof. destruct x; reflexivity. Qed.

  (** A component of a value taken apart by a pattern: of an object of the program, its member `_1`, `_2`, …. *)
  Definition component (v : val) (i : nat) : program (outcome val) :=
    match v with
    | VObj (Ref cls r) =>
        match named T cls (cat "_" (nat_text i)) with
        | Some (ValDef _ _ _ _ as d) => get_field v (def_name d)
        | Some (DefDef _ _ _ _ _ _ as d) => call_method (def_sym d) v []
        | _ => stuck "an object taken apart that has no such part"
        end
    | _ => stuck "a value taken apart that is no object"
    end.

  (** `count` components of a value, from the one numbered `from` on, in order. *)
  Fixpoint components (v : val) (from count : nat) : program (outcome (list val)) :=
    match count with
    | 0 => ok []
    | S count' => x <~ component v from ;; xs <~ components v (S from) count' ;; ok (x :: xs)
    end.

  (** ** What a closure runs *)

  (** What a closure runs where this meaning does not cover the call: it may do anything (`Chaos`). *)
  Definition stuck_call (why : string) : Machine.program code obj (Machine.res code obj) :=
    Perform (Chaos (Machine.res code obj) why) (fun r => Done r).

  (** A body's outcome as what a call gives: its value, or what it threw; a `return` ends the method it is of. *)
  Definition leave (k : string) (m : program (outcome val)) : Machine.program code obj (Machine.res code obj) :=
    and_then m (fun o => match o with
      | Ok v => Done (inr v)
      | Threw x => Done (inl x)
      | Returning v from => if String.eqb from k then Done (inr v) else stuck_call "a return out of another method"
      end).

  (** The variables an object of a class written inside a method was made among. *)
  Definition captured (on : val) : program (outcome scope) :=
    match on with
    | VObj (Ref cls r) => if is_local cls then v <~ perform (ObjGet r scope_field) ;; ok (val_scope v) else ok []
    | _ => ok []
    end.

  (** The class of what a method of the program is called on: an object of the program's, or a module's name;
      none of any other value. *)
  Definition class_of_object (on : val) : option string :=
    match on with VObj (Ref c _) => Some c | VObj (Module m) => Some m | _ => None end.

End Meaning.
