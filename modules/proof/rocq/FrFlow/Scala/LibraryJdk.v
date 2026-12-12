(** The meaning of a call of a class of the JDK, and of an array.

    A member of the JDK is one operation of the machine, named by the definition called (`Jdk.v` says what
    the machine runs for it). An array is an object of the machine with its items as fields. *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk.
Require Import FrFlow.Scala.LibraryData FrFlow.Scala.LibraryCollections.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** ** The JDK

    An object of a class of the JDK is a reference with its class. A call of a method its protocol knows
    (`Jdk.v`) is one step of the machine (`ExtCall`), and nothing more is assumed of it. A thread is the
    machine's own. What takes a function of the program (a traversal, `updateAndGet`) is the loop the class
    documents, over the protocol's steps: the function's steps are the program's, among other threads'. *)

(** An exception a method gave, as a value: one that is an object of the program is that object. *)
Definition back (x : exn) : program (outcome val) :=
  match x with
  | Thrown cls r => ok (vref cls r)
  | _ => ok (VExn x)
  end.

(** A value a method gave: an exception among them as a value (`back`), any other as it is. *)
Definition given (v : val) : program (outcome val) := match v with VExn x => back x | _ => ok v end.

(** A method of an object of the JDK. *)
Definition ext_call (r : nat) (name : string) (args : list val) : program (outcome val) :=
  v <~ perform (ExtCall r name args) ;; given v.

(** A loop: `body` gives the next state, or the result. *)
Definition oloop {S : Type} (body : S -> program (outcome (S + val))) (s : S) : program (outcome val) :=
  Loop (fun s => and_then (body s) (fun o => match o with
    | Ok (inl s') => Done (inl s')
    | Ok (inr v) => Done (inr (Ok v))
    | Threw x => Done (inr (Threw x))
    | Returning v from => Done (inr (Returning v from))
    end)) s (fun r => Done r).

(** A traversal of a concurrent set: one element at a time, by its protocol's `next`. *)
Definition traverse (r : nat) (f : val -> program (outcome val)) : program (outcome val) :=
  oloop (fun passed : list val =>
    x <~ perform (ExtCall r "next" [VList passed]) ;;
    match x with
    | VObj (Data _ [a]) => b <~ given a ;; _ <~ f b ;; ok (inl (a :: passed))
    | _ => ok (inr VUnit)
    end) [].

(** A program that gives nothing, as one that gives the unit value. *)
Definition unit_of (m : program (outcome unit)) : program (outcome val) := _ <~ m ;; ok VUnit.
(** A program that gives a truth value, as one that gives it as a value. *)
Definition truth_of (m : program (outcome bool)) : program (outcome val) := b <~ m ;; ok (VBool b).

(** A new object of a class of the JDK, with no argument. *)
Definition made_of (p : protocol) : program (outcome val) := r <~ perform (ExtNew p []) ;; ok (vext (p_class p) r).

(** Threads, and what else is the machine's own. *)
Definition threads (owner name : string) : option Run :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  let known (names : list string) := existsb (String.eqb name) names in
  let run (f : val -> list ty -> list val -> program (outcome val)) : option Run :=
    Some (fun _ v ts args => f v ts args) in
  if at_ "java.lang.Thread$" && called "currentThread" then run (fun _ _ _ => t <~ perform CurrentThread ;; ok (VTid t))
  else if at_ "java.lang.Thread$" && called "sleep" then run (fun _ _ _ => unit_of (perform ThreadSleep))
  else if at_ "java.lang.Thread$" && called "interrupted" then run (fun _ _ _ => truth_of (perform ThreadInterrupted))
  else if at_ "java.lang.Thread$" && called "yield" then run (fun _ _ _ => unit_of (perform ThreadYield))
  else if at_ "java.lang.Thread$" && called "ofVirtual" then
    run (fun _ _ _ => made_of (stateless "java.lang.Thread$.Builder"))
  else if at_ "java.lang.Thread$.Builder" && called "factory" then
    run (fun _ _ _ => made_of (stateless "java.util.concurrent.ThreadFactory"))
  else if at_ "java.util.concurrent.ThreadFactory" && called "newThread" then run (fun _ _ args => match args with
    | [VCode c] => t <~ perform (NewThread c) ;; ok (VTid t)
    | [VObj (Ref cls r)] =>
        t <~ perform (NewThread (Bound (Member "java.lang.Runnable" "run" ":scala.Unit") (vref cls r))) ;; ok (VTid t)
    | _ => wrong "newThread" end)
  else if at_ "java.lang.Thread" && known ["start"; "interrupt"; "join"; "getName"] then
    run (fun v _ _ => match v with
      | VTid u =>
          if called "start" then unit_of (perform (ThreadStart u))
          else if called "interrupt" then unit_of (perform (ThreadInterrupt u))
          else if called "join" then unit_of (perform (ThreadJoin u))
          else ok (VObj Text)
      | _ => wrong name end)
  else if at_ "java.util.concurrent.locks.LockSupport$" && called "park" then run (fun _ _ _ => unit_of (perform Park))
  else if at_ "java.lang.System$" && called "nanoTime" then run (fun _ _ _ => z <~ perform NanoTime ;; ok (vlong z))
  else None.

(** Whether `owner` is a class a traversal of a concurrent set is called by: the set's own, or one it inherits
    `forEach` from. *)
Definition traversed (owner : string) : bool :=
  String.eqb owner "java.lang.Iterable" || String.eqb owner "java.util.Set" || String.eqb owner "java.util.Collection"
  || String.eqb owner (p_class concurrent_set)
  || String.eqb owner "java.util.concurrent.ConcurrentHashMap$.CollectionView".

(** A member of the JDK, by its owner and its name: a thread's, a constructor of a class with a protocol, the
    loops over a protocol's steps (`updateAndGet`, `forEach`), an exception's, then a method a protocol knows. *)
Definition jdk (owner name : string) : option Run :=
  let at_ (cls : string) := String.eqb owner cls in
  let called (n : string) := String.eqb name n in
  let run (f : val -> list ty -> list val -> program (outcome val)) : option Run :=
    Some (fun _ v ts args => f v ts args) in
  let made (p : protocol) : option Run :=
    run (fun _ _ args => r <~ perform (ExtNew p args) ;; ok (vext (p_class p) r)) in
  match threads owner name with
  | Some r => Some r
  | None =>
      if called "<init>" then match class_named owner with Some p => made p | None => None end
      else if at_ "java.util.concurrent.ConcurrentHashMap$" && called "newKeySet" then
        run (fun _ _ _ => r <~ perform (ExtNew concurrent_set []) ;; ok (vext (p_class concurrent_set) r))
      else if at_ (p_class atomic_reference) && called "updateAndGet" then
        (* the JDK's loop: read, apply, compare and set; again if another thread came between *)
        run (fun v _ args => match v, args with
          | VObj (Ext _ r), [f] =>
              oloop (fun _ : unit =>
                cur <~ ext_call r "get" [] ;;
                next <~ apply_fn f [cur] ;;
                done <~ perform (ExtCall r "compareAndSet" [cur; next]) ;;
                ok (match done with VBool true => inr next | _ => inl tt end)) tt
          | _, _ => wrong name end)
      else if traversed owner && called "forEach" then
        run (fun v _ args => match v, args with
          | VObj (Ext _ r), [f] => traverse r (fun x => apply_fn f [x])
          | _, _ => wrong name end)
      else if at_ "java.lang.Throwable" && called "addSuppressed" then
        (* not modelled: an exception keeps no other *)
        run (fun v _ args => match as_exn v, args with
          | Some _, [x] => match as_exn x with Some _ => ok VUnit | None => wrong name end
          | _, _ => wrong name end)
      else if at_ "java.lang.Throwable" && called "getCause" then run (fun v _ _ => match v with
        | VExn (ExecutionException cause) => back cause
        | _ => ok vnull end)
      else match class_with owner name with
        | Some _ => run (fun v _ args => match v with
            | VObj (Ext _ r) => ext_call r name args
            | _ => wrong name end)
        | None => None
        end
  end.

(** ** Arrays

    An array is an object of the JVM that can be written: a place per index, and its length. *)

(** The class an array's object has in the heap. *)
Definition h_array := "scala.Array".

(** The items of an array as fields: each under its index, counted from `i`. *)
Fixpoint indexed (i : nat) (xs : list val) : list (string * val) :=
  match xs with
  | [] => []
  | x :: rest => (nat_text i, x) :: indexed (S i) rest
  end.

(** A new array of the items `xs`: a new object with its length and each item under its index. *)
Definition new_array (xs : list val) : program (outcome val) :=
  r <~ perform (ObjNew h_array (("length", vint (Z.of_nat (List.length xs))) :: indexed 0 xs)) ;; ok (vref h_array r).

(** Array elements: `n` items of the array at the place `r`, read one by one from the index `i` on. *)
Fixpoint array_elems (r : nat) (n i : nat) : program (outcome (list val)) :=
  match n with
  | 0 => ok []
  | S n' => x <~ perform (ObjGet r (nat_text i)) ;; rest <~ array_elems r n' (S i) ;; ok (x :: rest)
  end.

(** The length of the array at the place `r`, read from the array's object. *)
Definition array_length (r : nat) : program (outcome Z) :=
  n <~ perform (ObjGet r "length") ;; match n with VObj (Int z) => ok z | _ => wrong "length" end.

(** A method of an array, by its owner and its name: an array made, its length, a copy, an item read, and an
    item written in two steps as a field is. An index out of the array throws. *)
Definition array (owner name : string) : option Run :=
  let called (n : string) := String.eqb name n in
  let out_of_bounds : program (outcome val) := throw (Machine.Other "java.lang.ArrayIndexOutOfBoundsException") in
  if String.eqb owner "scala.Array$" && called "apply" then Some (fun _ _ _ args => match args with
    | VList xs :: _ => new_array xs
    | _ => wrong name end)
  else if String.eqb owner h_array then Some (fun _ v _ args => match v, args with
    | VObj (Ref _ r), [] =>
        n <~ array_length r ;;
        if called "length" then ok (vint n)
        else if called "clone" then xs <~ array_elems r (Z.to_nat n) 0 ;; new_array xs
        else wrong name
    | VObj (Ref _ r), [VObj (Int i)] =>
        n <~ array_length r ;;
        if called "apply" then
          if (0 <=? i)%Z && (i <? n)%Z then perform (ObjGet r (nat_text (Z.to_nat i))) else out_of_bounds
        else wrong name
    | VObj (Ref _ r), [VObj (Int i); x] =>
        n <~ array_length r ;;
        if called "update" then
          if (0 <=? i)%Z && (i <? n)%Z
          then unit_of (_ <~ perform (ObjMark r (nat_text (Z.to_nat i))) ;;
                        perform (ObjSet r (nat_text (Z.to_nat i)) x))
          else out_of_bounds
        else wrong name
    | _, _ => wrong name end)
  else None.
