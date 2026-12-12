(** The library's data: the classes of an option, a tuple, a list, an `Either`, and values read as what an
    operation takes.

    Scala's data is data of the machine (`Value.vdata`), named by its class. Here are the names of the classes,
    the values made of them (`some`, `none`, …), and what a class of the library inherits from (`supers`). *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope meaning_scope.

(** Equality: how two values are compared, as a program that gives a truth value. *)
Definition Eq : Type := val -> val -> program (outcome bool).
(** What a call of a definition from outside does, given what the program says of values, what it is called on,
    its type arguments and its arguments (`Meaning.p_run`). *)
Definition Run : Type := context -> val -> list ty -> list val -> program (outcome val).

(** A call from outside that is not as its meaning takes it (other arguments, another kind of value): stuck. *)
Definition wrong {A : Type} (what : string) : program (outcome A) :=
  stuck (cat "a call from outside not as its meaning takes it: " what).

(** ** Classes of the data *)

(** Class of `Some`. *)
Definition c_some := "scala.Some".
(** Class of `None`. *)
Definition c_none := "scala.None$".
(** Class of `Left`. *)
Definition c_left := "scala.util.Left".
(** Class of `Right`. *)
Definition c_right := "scala.util.Right".
(** Class of a vector. *)
Definition c_vector := "scala.collection.immutable.Vector".
(** Class of an immutable set. *)
Definition c_set := "scala.collection.immutable.Set".
(** Class of an immutable map. *)
Definition c_map := "scala.collection.immutable.Map".
(** Class of `Success`. *)
Definition c_success := "scala.util.Success".
(** Class of `Failure`. *)
Definition c_failure := "scala.util.Failure".
(** Class of a finite duration. *)
Definition c_duration := "scala.concurrent.duration.FiniteDuration".
(** Class of the duration with no end (`Duration.Inf`). *)
Definition c_forever := "scala.concurrent.duration.Duration$.Infinite".
(** The class of a tuple of `n` parts. *)
Definition tuple (n : nat) : string := cat "scala.Tuple" (nat_text n).

(** `Some(v)`. *)
Definition some (v : val) : val := vdata c_some [v].
(** `None`. *)
Definition none : val := vdata c_none [].
(** The tuple of `a` and `b`. *)
Definition pair (a b : val) : val := vdata (tuple 2) [a; b].

(** What a class from outside inherits from, as far as the code tests it. *)
Definition supers (cls : string) : list string :=
  let throwable := ["java.lang.Throwable"] in
  let exception := "java.lang.Exception" :: throwable in
  let runtime := "java.lang.RuntimeException" :: exception in
  if String.eqb cls "java.lang.InterruptedException" then exception
  else if String.eqb cls "java.util.concurrent.ExecutionException" then exception
  else if String.eqb cls "java.util.concurrent.TimeoutException" then exception
  else if String.eqb cls "java.lang.Exception" then throwable
  else if String.eqb cls "java.lang.RuntimeException" then exception
  else if String.eqb cls "java.lang.IllegalStateException" then runtime
  else if String.eqb cls "java.lang.IllegalArgumentException" then runtime
  else if String.eqb cls "java.lang.IllegalThreadStateException" then "java.lang.IllegalArgumentException" :: runtime
  else if String.eqb cls "java.lang.NullPointerException" then runtime
  else if String.eqb cls "java.lang.ClassCastException" then runtime
  else if String.eqb cls "java.lang.IndexOutOfBoundsException" then runtime
  else if String.eqb cls "java.lang.ArrayIndexOutOfBoundsException" then
    "java.lang.IndexOutOfBoundsException" :: runtime
  else if String.eqb cls "java.lang.ArithmeticException" then runtime
  else if String.eqb cls "java.lang.UnsupportedOperationException" then runtime
  else if String.eqb cls "java.util.NoSuchElementException" then runtime
  else if String.eqb cls "scala.MatchError" then runtime
  else if String.eqb cls "java.lang.Error" then throwable
  else if String.eqb cls c_some || String.eqb cls c_none then ["scala.Option"; "scala.Product"]
  else if String.eqb cls c_left || String.eqb cls c_right then ["scala.util.Either"; "scala.Product"]
  else if String.eqb cls c_success || String.eqb cls c_failure then ["scala.util.Try"; "scala.Product"]
  else if String.eqb cls "scala.collection.immutable.::" || String.eqb cls "scala.collection.immutable.Nil$" then
    ["scala.collection.immutable.List"; "scala.collection.immutable.Seq"; "scala.collection.Seq";
     "scala.collection.Iterable"; "scala.collection.IterableOnce"]
  else if String.eqb cls c_vector then
    ["scala.collection.immutable.Seq"; "scala.collection.Seq"; "scala.collection.Iterable";
     "scala.collection.IterableOnce"]
  else if String.eqb cls c_duration || String.eqb cls c_forever then ["scala.concurrent.duration.Duration"]
  else [].

(** ** Values read as what an operation takes *)

(** An exception of a class of the JDK, made. *)
Definition made_exn (cls : string) : exn :=
  if String.eqb cls "java.lang.InterruptedException" then InterruptedException
  else if String.eqb cls "java.lang.IllegalStateException" then IllegalStateException
  else if String.eqb cls "java.lang.IllegalThreadStateException" then IllegalThreadStateException
  else if String.eqb cls "java.lang.NullPointerException" then NullPointerException
  else if String.eqb cls "java.util.NoSuchElementException" then NoSuchElementException
  else Machine.Other cls.

(** A function value called. *)
Definition apply_fn (f : val) (args : list val) : program (outcome val) :=
  match f with
  | VCode c => invoke c (VList args)
  | _ => wrong "what is applied is no function"
  end.
