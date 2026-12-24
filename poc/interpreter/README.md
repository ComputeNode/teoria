# Interpreters, and a tracing interpreter made from any interpreter

This directory is a proof of concept: a small, complete trial of one design, kept apart from FrFlow's Rocq library
(`modules/proof/rocq/FrFlow`). It uses nothing from the library and the library uses nothing from it. Its purpose is
to decide whether the library should be rebuilt on this design.

The design:

1. Code is read as a **program**: a tree that says which operations are performed and which functions are called,
   in which order. A program does not say what an operation does, or what a call runs.
2. An **interpreter** says those two things. It is a record of two functions over a state it chooses.
3. The **plain interpreter** is the simplest one. Its state is the memory.
4. The **tracing interpreter** is a function from interpreters to interpreters. Given any interpreter, it gives one
   that does the same and also keeps a history of what was done.
5. **One machine** runs threads under any interpreter.
6. **One judgment**, `ends`, proves what a program ends with, under any interpreter.
7. **Two theorems** say that the runs under a tracing interpreter and the runs under the interpreter it was made
   from are the same runs.
8. **One law of every history** is proven of every run under a tracing interpreter, for any number of threads in
   any order: each call is begun once, and ends at most once, after it began.

Each file compiles and none has an `Admitted` proof. The only axiom used is functional extensionality (two
functions that give the same result for every argument are equal), and the law of histories uses no axiom.

| File | Lines | What it holds |
|---|---|---|
| `Poc/Program.v` | 78 | values, operations, programs, `and_then` |
| `Poc/Anf.v` | 156 | a small language, and the program each of its terms is |
| `Poc/Interpreter.v` | 202 | the interpreter record, the plain and the tracing interpreter, the machine |
| `Poc/Ends.v` | 263 | the judgment `ends`, its rules, what it means on the machine |
| `Poc/Same.v` | 243 | traced runs and plain runs are the same runs |
| `Poc/Laws.v` | 410 | a law of every history, proven of every traced run |
| `Poc/Examples.v` | 265 | four functions, proven under both interpreters |
| `Poc/Axioms.v` | 17 | prints the axioms the main statements rest on |

To check it, with Rocq 9 on the path:

```bash
./check.sh
```

## How to read the code in this document

Every block of Rocq code below is copied from the files as they stand, except two blocks in section 2 that are
marked as Rocq's output. Every name used in a block is defined by a block of this document, or is one of Rocq's
own, listed here.

- `nat`: a whole number from 0 up. `S n` is `n + 1`.
- `Z`: a whole number, negative or not. `(n <? m)%Z` is the truth value of "`n` is less than `m`".
- `bool`: a truth value, `true` or `false`.
- `string`: text, written in quotes. `String.eqb x y` is the truth value of "`x` and `y` are the same text".
- `unit`: the type with one value, `tt`. It is what an operation gives when it has nothing to give.
- `A * B`: the pairs `(a, b)`. `fst` gives the first part and `snd` the second. `%type` after such a type tells Rocq
  that `*` is between types and not between numbers.
- `A + B`: a value of `A`, written `inl a`, or a value of `B`, written `inr b`.
- `option A`: `Some a`, or `None`. `option_map f` applies `f` to what a `Some` holds.
- `list A`: `[]` is the empty list, `[a; b]` a list of two, `a :: l` (also `cons a l`) is `a` put before `l`, and
  `l ++ l'` is `l` followed by `l'`. `List.length l` is how many it holds. `nth_error l n` is `Some` of what is at
  place `n`, counted from 0, or `None` when the list is shorter.
- `In x l`: `x` is in the list `l`. `NoDup l`: nothing is in `l` two times. `Forall P l`: `P` holds of everything
  in `l`. `Forall2 R l l'`: the lists `l` and `l'` are as long as each other, and `R` holds of their elements one
  by one.
- `map f l` applies `f` to everything in `l`. `flat_map f l` applies `f`, which gives a list each time, and joins
  the lists. `seq 0 n` is the list `0, 1, ...` of `n` numbers. `length l` is `List.length l`. `pair t` is the
  function that gives `(t, x)` of `x`.
- `{| a := x; b := y |}`: a record whose field `a` is `x` and whose field `b` is `y`.
- `Type` is the type of types. `Prop` is the type of statements. `forall`, `exists`, `/\`, `\/` and `->` are "for
  every", "there is", "and", "or" and "implies". `False` is the statement that never holds, and `<>` is "is not".
- `Definition` names a value. `Fixpoint` names a function that calls itself. `Inductive` lists the forms a value of
  a new type can have. `Record` is a type of values with named fields. `Lemma`, `Theorem` and `Corollary` state
  something proven; the text between `Proof.` and `Qed.` is its proof.
- `match o in op X return T with` is a `match` whose result type `T` depends on which form `o` has.

## 1. Programs (`Poc/Program.v`)

A thread is known by a number.

```coq
Definition tid := nat.
```

A value is nothing, a whole number, a truth value, the place of a memory cell, or a thread.

```coq
Inductive val :=
  | VUnit
  | VInt (n : Z)
  | VBool (b : bool)
  | VRef (r : nat)
  | VThread (t : tid).
```

An operation is one thing code asks of the machine. Its type says what it gives back: an `op nat` gives a number.

```coq
Inductive op : Type -> Type :=
  (* a cell made, holding `v`: gives its place *)
  | NewCell (v : val) : op nat
  (* what the cell at `r` holds *)
  | ReadCell (r : nat) : op val
  (* the cell at `r` made to hold `v` *)
  | WriteCell (r : nat) (v : val) : op unit
  (* a thread started, to call `f` with `args`: gives the thread *)
  | Spawn (f : string) (args : list val) : op tid
  (* the time: any whole number *)
  | Clock : op Z
  (* the end of the call numbered `c`, of `f`, which gave `v`: a mark an interpreter may put in, with no effect *)
  | CallEnded (c : nat) (f : string) (v : val) : op unit
  (* code with no meaning: no interpreter gives it a step *)
  | Wrong (X : Type) (why : string) : op X.
```

`Clock` is the one operation here with more than one outcome: the time may be any whole number. `CallEnded` is not
written by code. An interpreter may put it into a program, with the number it gave the call (section 3).

A program that ends with a value of type `A`:

```coq
Inductive prog (A : Type) : Type :=
  | Done (a : A)
  | Perform (X : Type) (o : op X) (k : X -> prog A)
  | Loop (S B : Type) (body : S -> prog (S + B)) (s : S) (k : B -> prog A)
  | Call (f : string) (args : list val) (k : val -> prog A).

Arguments Done {A} a.
Arguments Perform {A X} o k.
Arguments Loop {A S B} body s k.
Arguments Call {A} f args k.
```

- `Done a` has ended, with `a`.
- `Perform o k` performs the operation `o`, then goes on as `k x`, where `x` is what `o` gave.
- `Loop body s k` runs `body s`. If that gives `inl s'`, the loop runs again from `s'`. If it gives `inr b`, the
  loop is over and the program goes on as `k b`.
- `Call f args k` calls the function named `f`, then goes on as `k v`, where `v` is what the call gave. The program
  holds only the name: it does not hold the function's code.

The `Arguments` lines say which arguments are left out where a constructor is used, because Rocq can find them: the
types `A`, `X`, `S` and `B`. So the document writes `Perform o k`, and not `Perform A X o k`.

`and_then p f` is the program `p` followed by the program `f a`, where `a` is what `p` ended with.

```coq
Fixpoint and_then {A B : Type} (p : prog A) (f : A -> prog B) : prog B :=
  match p with
  | Done a => f a
  | Perform o k => Perform o (fun x => and_then (k x) f)
  | Loop body s k => Loop body s (fun b => and_then (k b) f)
  | Call g args k => Call g args (fun v => and_then (k v) f)
  end.
```

Three programs one after the other are the same program however they are grouped:

```coq
Lemma and_then_assoc {A B C : Type} (p : prog A) (f : A -> prog B) (g : B -> prog C) :
  and_then (and_then p f) g = and_then p (fun a => and_then (f a) g).
```

`unfold_loop body s k` is one turn of a loop: the body, then (`after_turn`) the loop again or what follows it.

```coq
Definition after_turn {A S B : Type} (body : S -> prog (S + B)) (k : B -> prog A) (r : S + B) : prog A :=
  match r with inl s' => Loop body s' k | inr b => k b end.

Definition unfold_loop {A S B : Type} (body : S -> prog (S + B)) (s : S) (k : B -> prog A) : prog A :=
  and_then (body s) (after_turn body k).
```

`wrong why` is the program of code that has no meaning. It performs `Wrong`, which no interpreter gives a step.

```coq
Definition wrong {A : Type} (why : string) : prog A := Perform (Wrong A why) Done.
```

## 2. A small language (`Poc/Anf.v`)

The language is in A-normal form: every argument is a name or a literal (an `atom`), and every computation is given
a name by a `Let` before it is used. So the order in which things happen is written in the term.

```coq
Inductive atom :=
  | Var (x : string)
  | Lit (v : val).

Inductive prim := Add | Less.

Inductive bound :=
  | Prim (p : prim) (a b : atom)
  | Make (a : atom)
  | Read (a : atom)
  | Write (a b : atom)
  | Now
  | CallOf (f : string) (args : list atom)
  | SpawnOf (f : string) (args : list atom).

Inductive term :=
  | Ret (a : atom)
  | Let (x : string) (b : bound) (rest : term)
  | If (a : atom) (yes no : term)
  | While (condition body rest : term).
```

- A `bound` is what a `Let` names: a primitive (`Add`, `Less`) applied to two atoms, a cell made, read or written,
  the time (`Now`), a function called, or a thread started.
- A `term` is a result (`Ret`), a computation named and then the rest (`Let`), a choice (`If`), or a loop and then
  the rest (`While`).

### The values of names

An `env` gives the values of the names in scope, the latest first. `lookup` finds the value of a name, `value` the
value of an atom, `values` the values of several atoms. Each gives `None` when a name has no value.

```coq
Definition env := list (string * val).

Fixpoint lookup (e : env) (x : string) : option val :=
  match e with
  | [] => None
  | (y, v) :: rest => if String.eqb x y then Some v else lookup rest x
  end.

Definition value (e : env) (a : atom) : option val :=
  match a with Var x => lookup e x | Lit v => Some v end.

Fixpoint values (e : env) (atoms : list atom) : option (list val) :=
  match atoms with
  | [] => Some []
  | a :: rest =>
      match value e a, values e rest with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.
```

`apply_prim` is what a primitive gives. It gives `None` when an argument is not a whole number.

```coq
Definition apply_prim (p : prim) (x y : val) : option val :=
  match p, x, y with
  | Add, VInt a, VInt b => Some (VInt (a + b))
  | Less, VInt a, VInt b => Some (VBool (a <? b)%Z)
  | _, _, _ => None
  end.
```

### The program a term is

`run_bound e b` is the program of what a `Let` names. A primitive is computed and performs nothing. A cell made,
read or written, the time, and a thread started, are each one operation. A call is a `Call` with the function's
name.

```coq
Definition run_bound (e : env) (b : bound) : prog val :=
  match b with
  | Prim p a b =>
      match value e a, value e b with
      | Some x, Some y =>
          match apply_prim p x y with Some v => Done v | None => wrong "a primitive on what it is not of" end
      | _, _ => wrong "a name with no value"
      end
  | Make a =>
      match value e a with
      | Some v => Perform (NewCell v) (fun r => Done (VRef r))
      | None => wrong "a name with no value"
      end
  | Read a =>
      match value e a with
      | Some (VRef r) => Perform (ReadCell r) Done
      | _ => wrong "a read of what is no cell"
      end
  | Write a b =>
      match value e a, value e b with
      | Some (VRef r), Some v => Perform (WriteCell r v) (fun _ => Done VUnit)
      | _, _ => wrong "a write to what is no cell"
      end
  | Now => Perform Clock (fun n => Done (VInt n))
  | CallOf f args =>
      match values e args with
      | Some vs => Call f vs Done
      | None => wrong "a name with no value"
      end
  | SpawnOf f args =>
      match values e args with
      | Some vs => Perform (Spawn f vs) (fun u => Done (VThread u))
      | None => wrong "a name with no value"
      end
  end.
```

`denote e t` is the program the term `t` is, where `e` gives the values of the names in scope.

```coq
Fixpoint denote (e : env) (t : term) : prog val :=
  match t with
  | Ret a => match value e a with Some v => Done v | None => wrong "a name with no value" end
  | Let x b rest => and_then (run_bound e b) (fun v => denote ((x, v) :: e) rest)
  | If a yes no =>
      match value e a with
      | Some (VBool true) => denote e yes
      | Some (VBool false) => denote e no
      | _ => wrong "a choice on what is no truth value"
      end
  | While condition body rest =>
      Loop (fun _ : unit =>
              and_then (denote e condition) (fun c =>
                match c with
                | VBool true => and_then (denote e body) (fun _ => Done (inl tt))
                | VBool false => Done (inr tt)
                | _ => wrong "a loop on what is no truth value"
                end))
           tt (fun _ : unit => denote e rest)
  end.
```

A `While` is a `Loop` that carries nothing from one turn to the next (its state is of type `unit`). A turn runs the
condition. If it gives `true`, the turn runs the body and gives `inl tt`: another turn. If it gives `false`, the
turn gives `inr tt`: the loop is over, and `rest` follows.

### Functions

A function is the names of its parameters, and its body. The code is a table of functions by name. `bind` pairs
the parameters with the arguments of a call. `body_of C f args` is the program a call of `f` with `args` runs: the
body of `f` in the table `C`, with its parameters bound.

```coq
Record function := { params : list string; body : term }.

Definition code := string -> option function.

Fixpoint bind (names : list string) (args : list val) : option env :=
  match names, args with
  | [], [] => Some []
  | x :: names', v :: args' => option_map (cons (x, v)) (bind names' args')
  | _, _ => None
  end.

Definition body_of (C : code) (f : string) (args : list val) : prog val :=
  match C f with
  | Some fn =>
      match bind (params fn) args with
      | Some e => denote e (body fn)
      | None => wrong "a call with more or fewer arguments than parameters"
      end
  | None => wrong "a call of a function there is none of"
  end.
```

### An example

The function `deposit` of the examples (`Poc/Examples.v`):

```coq
Definition deposit : function := {|
  params := ["account"; "amount"];
  body :=
    Let "old" (Read (Var "account"))
   (Let "new" (Prim Add (Var "old") (Var "amount"))
   (Let "written" (Write (Var "account") (Var "new"))
   (Ret (Var "new")))) |}.
```

Called with the cell `r` and the amount `a`, it is this program. This block is Rocq's output for
`body_of bank "deposit" [VRef r; VInt a]`, where `bank` is the table of the examples (section 8):

```coq
Perform (ReadCell r)
  (fun x : val =>
   and_then
     match
       match x with
       | VInt a0 => Some (VInt (a0 + a))
       | _ => None
       end
     with
     | Some v => Done v
     | None => wrong "a primitive on what it is not of"
     end
     (fun v : val => Perform (WriteCell r v) (fun _ : unit => Done v)))
```

It reads the cell. If what it read is a whole number `a0`, it writes `a0 + a` and ends with it. If not, it is
`wrong` and has no step.

A call is not replaced by the function called. `twice`, which calls `deposit` two times, is this program (Rocq's
output for `body_of bank "twice" [VRef r; VInt a]`):

```coq
Call "deposit" [VRef r; VInt a]
  (fun _ : val =>
   Call "deposit" [VRef r; VInt a] (fun v : val => Done v))
```

## 3. Interpreters (`Poc/Interpreter.v`)

```coq
Record interpreter := {
  state : Type;
  perform : forall X : Type, tid -> op X -> state -> X -> state -> Prop;
  call : tid -> string -> list val -> state -> prog val * state }.

Arguments perform _ {X} _ _ _ _ _.
```

- `state` is what the interpreter keeps between steps. `state I` is the type of the states of the interpreter `I`.
- `perform I t o σ x σ'` says: the operation `o`, performed by the thread `t` in the state `σ`, may give `x` and
  leave the state `σ'`. It is a relation, so an operation may have several outcomes, or none: then it has no step
  there. The `Arguments` line lets the type `X` be left out.
- `call I t f args σ` is the program a call of `f` by the thread `t` runs, with the state once the call has begun.

### The plain interpreter

Its state is a `heap`: the list of the cells, each at its place in the list, and a count of the threads started so
far.

```coq
Record heap := { cells : list val; threads : nat }.
```

`update l r v` is the list `l` with `v` at the place `r`. `wrote h r v` is the heap `h` with the cell at `r` holding
`v`.

```coq
Fixpoint update (l : list val) (r : nat) (v : val) : list val :=
  match l, r with
  | [], _ => []
  | _ :: rest, O => v :: rest
  | x :: rest, S r' => x :: update rest r' v
  end.

Definition wrote (h : heap) (r : nat) (v : val) : heap :=
  {| cells := update (cells h) r v; threads := threads h |}.
```

`does o h x h'` says: the operation `o`, in the heap `h`, may give `x` and leave the heap `h'`.

```coq
Definition does {X : Type} (o : op X) (h : heap) : X -> heap -> Prop :=
  match o in op X return X -> heap -> Prop with
  | NewCell v => fun r h' => r = List.length (cells h) /\ h' = {| cells := cells h ++ [v]; threads := threads h |}
  | ReadCell r => fun v h' => nth_error (cells h) r = Some v /\ h' = h
  | WriteCell r v => fun _ h' => nth_error (cells h) r <> None /\ h' = wrote h r v
  | Spawn _ _ => fun u h' => u = threads h /\ h' = {| cells := cells h; threads := S (threads h) |}
  | Clock => fun _ h' => h' = h
  | CallEnded _ _ _ => fun _ h' => h' = h
  | Wrong _ _ => fun _ _ => False
  end.
```

A new cell goes at the end of the list, and its place is the length of the list before it. A read or a write of a
place with no cell has no outcome. A `Spawn` gives the count of threads as the new thread's number. `Clock` may
give any whole number. The mark `CallEnded` changes nothing.

The plain interpreter of the code `C`: an operation does what `does` says, and a call runs the body of the
function called.

```coq
Definition plain (C : code) : interpreter := {|
  state := heap;
  perform := fun X _ o h x h' => does o h x h';
  call := fun _ f args h => (body_of C f args, h) |}.
```

### The tracing interpreter

An `event` is one thing a thread did. A `history` is the events in the order they happened, each with the thread
that did it. The beginning and the end of a call carry the call's number.

```coq
Inductive event :=
  | Made (r : nat) (v : val)                         (* a cell made at `r`, holding `v` *)
  | WasRead (r : nat) (v : val)                      (* the cell at `r` read, holding `v` *)
  | Written (r : nat) (v : val)                      (* `v` written to the cell at `r` *)
  | Spawned (f : string) (args : list val) (u : tid) (* the thread `u` started, to call `f` *)
  | Timed (n : Z)                                    (* the time asked, which was `n` *)
  | Began (c : nat) (f : string) (args : list val)   (* the call numbered `c`, of `f`, begun *)
  | Ended (c : nat) (f : string) (v : val).          (* the call numbered `c`, of `f`, ended, giving `v` *)

Definition history := list (tid * event).
```

`begun past` is the numbers of the calls the history `past` has the beginning of. `answered past` is the numbers
of the calls it has the end of.

```coq
Definition begun (past : history) : list nat :=
  flat_map (fun te => match snd te with Began c _ _ => [c] | _ => [] end) past.

Definition answered (past : history) : list nat :=
  flat_map (fun te => match snd te with Ended c _ _ => [c] | _ => [] end) past.
```

`event_of o x` is the event of the operation `o`, which gave `x`. `seen t o x` is what that operation, performed by
the thread `t`, adds to a history: one event, or nothing for `Wrong`.

```coq
Definition event_of {X : Type} (o : op X) : X -> option event :=
  match o in op X return X -> option event with
  | NewCell v => fun r => Some (Made r v)
  | ReadCell r => fun v => Some (WasRead r v)
  | WriteCell r v => fun _ => Some (Written r v)
  | Spawn f args => fun u => Some (Spawned f args u)
  | Clock => fun n => Some (Timed n)
  | CallEnded c f v => fun _ => Some (Ended c f v)
  | Wrong _ _ => fun _ => None
  end.

Definition seen {X : Type} (t : tid) (o : op X) (x : X) : history :=
  match event_of o x with Some e => [(t, e)] | None => [] end.
```

`ended c f v` is the mark of the end of the call numbered `c`, of `f`, that gave `v`, as a program: it performs
`CallEnded c f v` and ends with `v`.

```coq
Definition ended (c : nat) (f : string) (v : val) : prog val := Perform (CallEnded c f v) (fun _ => Done v).

Definition tracing (I : interpreter) : interpreter := {|
  state := (state I * history)%type;
  perform := fun X t o s x s' => perform I t o (fst s) x (fst s') /\ snd s' = snd s ++ seen t o x;
  call := fun t f args s =>
    let (p, σ) := call I t f args (fst s) in
    let c := List.length (begun (snd s)) in
    (and_then p (ended c f), (σ, snd s ++ [(t, Began c f args)])) |}.
```

`tracing I` keeps `I`'s state and a history. It asks `I` what each operation may do and what each call runs, so it
knows nothing of cells or of the code.

Three points of the definition matter.

**An operation and its event are one step.** `perform` relates the new state of `I` and the longer history
together. No other thread can step between an operation and its record, so the order of the history is the order in
which the operations happened.

**The end of a call needs a mark.** The machine (section 4) runs a call as the function's program followed by the
rest of the caller's program, joined by `and_then`. When the function's program ends, `and_then (Done v) k` is `k v`
by computation: no step lies between the function's last step and the caller's next one, and nothing in the run
shows that a call ended. So `tracing I` runs, instead of the function's program `p`, the program
`and_then p (ended c f)`: `p`, then the operation `CallEnded c f v`, where `v` is what `p` gave. Performing that
operation is a step, and `perform` records it as `Ended c f v`.

**A call's number is in its mark.** The number of a call is how many calls the history has the beginning of. The
mark put after the function's program carries that number, so the end of the call is recorded with it. The
interpreter keeps no stack of calls: the marks left in a thread's program are the calls the thread is in.

The plain interpreter puts in no mark, so a plain run has no extra steps.

The mark is an operation like any other, so an interpreter must say what it does. `skips_marks I` says that under
`I` it has one outcome, which changes nothing. The plain interpreter meets it. Both are in `Poc/Ends.v`.

```coq
Definition skips_marks (I : interpreter) : Prop :=
  forall t c f v σ x σ', perform I t (CallEnded c f v) σ x σ' <-> σ' = σ.

Lemma plain_skips_marks (C : code) : skips_marks (plain C).
```

## 4. The machine (`Poc/Interpreter.v`)

A thread is running what is left of its program, or has finished with a value.

```coq
Inductive thread :=
  | Running (t : tid) (p : prog val)
  | Finished (t : tid) (v : val).
```

`started o x` is the threads the operation `o`, which gave `x`, starts: for a `Spawn`, one thread, numbered `x`,
that calls the function; for any other operation, none.

```coq
Definition started {X : Type} (o : op X) : X -> list thread :=
  match o in op X return X -> list thread with
  | Spawn f args => fun u => [Running u (Call f args Done)]
  | _ => fun _ => []
  end.
```

`step I e σ e' σ' new` says: the thread `e`, in the state `σ` under the interpreter `I`, may take one step to `e'`,
leaving the state `σ'` and starting the threads `new`. It holds of nothing for a thread that cannot step.

```coq
Definition step (I : interpreter) (e : thread) (σ : state I) (e' : thread) (σ' : state I)
    (new : list thread) : Prop :=
  match e with
  | Finished _ _ => False
  | Running t p =>
      match p with
      | Done v => e' = Finished t v /\ σ' = σ /\ new = []
      | Perform o k => exists x, perform I t o σ x σ' /\ e' = Running t (k x) /\ new = started o x
      | Loop body s k => e' = Running t (unfold_loop body s k) /\ σ' = σ /\ new = []
      | Call f args k =>
          let (p', σ1) := call I t f args σ in e' = Running t (and_then p' k) /\ σ' = σ1 /\ new = []
      end
  end.
```

A `config` is the threads there are, and the state. `moves I c c'` says the machine goes from `c` to `c'` by one
step of one of its threads, whichever: the thread `e`, with the threads `before` and `after` it in the list, steps
to `e'`, and the threads it started (`new`) are put at the end. `reaches I c c'` says the machine goes from `c` to
`c'` in any number of such steps.

```coq
Definition config (I : interpreter) : Type := (list thread * state I)%type.

Inductive moves (I : interpreter) : config I -> config I -> Prop :=
  | move before e after σ e' σ' new :
      step I e σ e' σ' new ->
      moves I (before ++ e :: after, σ) (before ++ e' :: after ++ new, σ').

Inductive reaches (I : interpreter) : config I -> config I -> Prop :=
  | reaches_refl c : reaches I c c
  | reaches_step c c' c'' : reaches I c c' -> moves I c' c'' -> reaches I c c''.
```

There is one machine. The interpreter is its parameter.

## 5. Proving what a program ends with (`Poc/Ends.v`)

`ends I t p σ Q` says: the program `p`, run by the thread `t` alone from the state `σ` under `I`, ends, and the
value and the state it ends with meet `Q`, whatever its operations give.

```coq
Inductive ends (I : interpreter) (t : tid) {A : Type} : prog A -> state I -> (A -> state I -> Prop) -> Prop :=
  | ends_done a σ Q :
      Q a σ -> ends I t (Done a) σ Q
  | ends_perform X (o : op X) k σ Q :
      (exists x σ', perform I t o σ x σ') ->
      (forall x σ', perform I t o σ x σ' -> started o x = []) ->
      (forall x σ', perform I t o σ x σ' -> ends I t (k x) σ' Q) ->
      ends I t (Perform o k) σ Q
  | ends_loop S B (body : S -> prog (S + B)) s k σ Q :
      ends I t (unfold_loop body s k) σ Q -> ends I t (Loop body s k) σ Q
  | ends_call f args k σ p σ' Q :
      call I t f args σ = (p, σ') -> ends I t (and_then p k) σ' Q ->
      ends I t (Call f args k) σ Q.
```

There is one rule for each form of program, so a proof follows the code. The rule for an operation has three
premises: the operation has some outcome; no outcome starts a thread; and after every outcome the rest of the
program ends meeting `Q`.

More rules are proven from these, for every interpreter.

For an operation with one outcome:

```coq
Lemma ends_perform_one (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ x σ'
    (Q : A -> state I -> Prop) :
  perform I t o σ x σ' -> (forall y σ'', perform I t o σ y σ'' -> y = x /\ σ'' = σ') ->
  started o x = [] -> ends I t (k x) σ' Q ->
  ends I t (Perform o k) σ Q.
```

What a program ends with meets everything that follows from `Q`:

```coq
Lemma ends_wand (I : interpreter) (t : tid) {A : Type} (p : prog A) σ (Q Q' : A -> state I -> Prop) :
  ends I t p σ Q -> (forall a σ', Q a σ' -> Q' a σ') -> ends I t p σ Q'.
```

If `p` ends meeting `R`, and from every value and state that meet `R` the program `f a` ends meeting `Q`, then
`and_then p f` ends meeting `Q`:

```coq
Lemma ends_then (I : interpreter) (t : tid) {A B : Type} (p : prog A) σ (R : A -> state I -> Prop) :
  ends I t p σ R ->
  forall (f : A -> prog B) (Q : B -> state I -> Prop),
    (forall a σ', R a σ' -> ends I t (f a) σ' Q) -> ends I t (and_then p f) σ Q.
```

The same for a call and what follows it. This is how a statement proven of a function is used where the function
is called:

```coq
Lemma ends_call_then (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ
    (R : val -> state I -> Prop) (Q : A -> state I -> Prop) :
  ends I t (Call f args Done) σ R -> (forall v σ', R v σ' -> ends I t (k v) σ' Q) ->
  ends I t (Call f args k) σ Q.
```

What `ends` means on the machine: every run that finishes meets `Q`, and a run that finishes exists.

```coq
Theorem ends_only (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q ->
  forall u v σ', reaches I ([Running t p], σ) ([Finished u v], σ') -> Q v σ'.

Theorem ends_reaches (I : interpreter) (t : tid) (p : prog val) σ (Q : val -> state I -> Prop) :
  ends I t p σ Q -> exists v σ', reaches I ([Running t p], σ) ([Finished t v], σ') /\ Q v σ'.
```

Under a tracing interpreter the state is a pair, and `Q` may speak of the history. These rules say what a step
adds to it. They are proven from the rules above; they are not new rules of `ends`. In them, `past` is the history
so far.

```coq
Lemma ends_perform_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past
    (Q : A -> state (tracing I) -> Prop) :
  (exists x σ', perform I t o σ x σ') ->
  (forall x σ', perform I t o σ x σ' -> started o x = []) ->
  (forall x σ', perform I t o σ x σ' -> ends (tracing I) t (k x) (σ', past ++ seen t o x) Q) ->
  ends (tracing I) t (Perform o k) (σ, past) Q.

Lemma ends_perform_one_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past
    x σ' (Q : A -> state (tracing I) -> Prop) :
  perform I t o σ x σ' -> (forall y σ'', perform I t o σ y σ'' -> y = x /\ σ'' = σ') ->
  started o x = [] -> ends (tracing I) t (k x) (σ', past ++ seen t o x) Q ->
  ends (tracing I) t (Perform o k) (σ, past) Q.

Lemma ends_call_traced (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ past p σ'
    (Q : A -> state (tracing I) -> Prop) :
  skips_marks I ->
  call I t f args σ = (p, σ') ->
  ends (tracing I) t p (σ', past ++ [(t, Began (length (begun past)) f args)])
    (fun v s => ends (tracing I) t (k v) (fst s, snd s ++ [(t, Ended (length (begun past)) f v)]) Q) ->
  ends (tracing I) t (Call f args k) (σ, past) Q.
```

The last reads: the beginning of the call is added to the history with its number, the function's program runs,
the end of the call is added with the same number and what it gave, and then the rest of the caller runs.

For the operations of the plain interpreter, and of the tracing interpreter over it, the examples use these:

```coq
Lemma ends_read (C : code) (t : tid) {A : Type} (r : nat) (k : val -> prog A) (h : heap) (v : val)
    (Q : A -> heap -> Prop) :
  nth_error (cells h) r = Some v -> ends (plain C) t (k v) h Q ->
  ends (plain C) t (Perform (ReadCell r) k) h Q.

Lemma ends_write (C : code) (t : tid) {A : Type} (r : nat) (v old : val) (k : unit -> prog A) (h : heap)
    (Q : A -> heap -> Prop) :
  nth_error (cells h) r = Some old -> ends (plain C) t (k tt) (wrote h r v) Q ->
  ends (plain C) t (Perform (WriteCell r v) k) h Q.

Lemma ends_clock (C : code) (t : tid) {A : Type} (k : Z -> prog A) (h : heap) (Q : A -> heap -> Prop) :
  (forall n, ends (plain C) t (k n) h Q) -> ends (plain C) t (Perform Clock k) h Q.

Lemma ends_read_traced (C : code) (t : tid) {A : Type} (r : nat) (k : val -> prog A) (h : heap)
    (past : history) (v : val) (Q : A -> heap * history -> Prop) :
  nth_error (cells h) r = Some v -> ends (tracing (plain C)) t (k v) (h, past ++ [(t, WasRead r v)]) Q ->
  ends (tracing (plain C)) t (Perform (ReadCell r) k) (h, past) Q.

Lemma ends_write_traced (C : code) (t : tid) {A : Type} (r : nat) (v old : val) (k : unit -> prog A)
    (h : heap) (past : history) (Q : A -> heap * history -> Prop) :
  nth_error (cells h) r = Some old ->
  ends (tracing (plain C)) t (k tt) (wrote h r v, past ++ [(t, Written r v)]) Q ->
  ends (tracing (plain C)) t (Perform (WriteCell r v) k) (h, past) Q.

Lemma ends_clock_traced (C : code) (t : tid) {A : Type} (k : Z -> prog A) (h : heap) (past : history)
    (Q : A -> heap * history -> Prop) :
  (forall n, ends (tracing (plain C)) t (k n) (h, past ++ [(t, Timed n)]) Q) ->
  ends (tracing (plain C)) t (Perform Clock k) (h, past) Q.
```

## 6. Traced runs and plain runs are the same runs (`Poc/Same.v`)

`marked pT p` says that the program `pT` is the program `p` with marks put in. Its first four rules say that the two
programs have the same form; the last says that `pT` has a mark first.

```coq
Inductive marked {A : Type} : prog A -> prog A -> Prop :=
  | marked_done a : marked (Done a) (Done a)
  | marked_perform X (o : op X) kT k :
      (forall x, marked (kT x) (k x)) -> marked (Perform o kT) (Perform o k)
  | marked_loop S B (body : S -> prog (S + B)) s kT k :
      (forall b, marked (kT b) (k b)) -> marked (Loop body s kT) (Loop body s k)
  | marked_call f args kT k :
      (forall v, marked (kT v) (k v)) -> marked (Call f args kT) (Call f args k)
  | marked_mark c f v kT p :
      marked (kT tt) p -> marked (Perform (CallEnded c f v) kT) p.
```

A traced thread matches a plain one (`related_thread`) when both are the same thread and the traced one runs the
plain one's program with marks put in, or both have finished with the same value. A traced machine matches a plain
one (`related cT c`) when their threads match one by one and the traced state is the plain state with a history.

```coq
Inductive related_thread : thread -> thread -> Prop :=
  | related_running t pT p : marked pT p -> related_thread (Running t pT) (Running t p)
  | related_finished t v : related_thread (Finished t v) (Finished t v).

Definition related {I : interpreter} (cT : config (tracing I)) (c : config I) : Prop :=
  Forall2 related_thread (fst cT) (fst c) /\ fst (snd cT) = snd c.
```

For any interpreter `I` that meets `skips_marks`, any number of threads, and operations with any number of
outcomes:

```coq
Theorem traced_run_is_run (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I))
    (c : config I) :
  related cT c -> reaches (tracing I) cT cT' -> exists c', reaches I c c' /\ related cT' c'.

Theorem run_has_trace (I : interpreter) (Skips : skips_marks I) (c c' : config I)
    (cT : config (tracing I)) :
  related cT c -> reaches I c c' -> exists cT', reaches (tracing I) cT cT' /\ related cT' c'.
```

The first: whatever the traced machine does, the plain machine does, once the history and the marks are left out.
So a statement proven of every plain run holds of every traced run. The second: whatever the plain machine does,
the traced machine does, and has a history of it. So a history is a history of a run of the plain machine, and not
of some other machine.

The proofs are by one step. A step of a traced thread is a mark (the plain thread does not move) or the same step
of the plain thread: the lemma `traced_step` of the file. A step of a plain thread is the same step of the traced
thread, after the marks the traced thread has first: the lemma `past_marks` of the file.

For one thread that starts from an empty history, the two theorems give:

```coq
Corollary traced_result_is_plain_result (I : interpreter) (Skips : skips_marks I) (t : tid)
    (p : prog val) (σ : state I) (v : val) (s : state (tracing I)) :
  reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], s) ->
  reaches I ([Running t p], σ) ([Finished t v], fst s).

Corollary plain_result_has_trace (I : interpreter) (Skips : skips_marks I) (t : tid)
    (p : prog val) (σ σ' : state I) (v : val) :
  reaches I ([Running t p], σ) ([Finished t v], σ') ->
  exists past, reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], (σ', past)).
```

## 7. A law of every history (`Poc/Laws.v`)

The law says of a history: no number is given to two calls; no call ends two times; and a call that ends was begun
earlier, by the same thread, of the same function.

```coq
Definition calls_answered_once (past : history) : Prop :=
  NoDup (begun past) /\
  NoDup (answered past) /\
  forall before t c f v after,
    past = before ++ (t, Ended c f v) :: after -> exists args, In (t, Began c f args) before.
```

It is proven of the history of every run under `tracing I`, and not of chosen examples. The proof needs to say
which calls a thread is in. That is read from the thread's program: `pending p cs` says that the marks the program
`p` still performs are those of the calls `cs`, each with its number and its function, in that order, whatever its
operations give. `is_mark o` says whether the operation `o` is a mark.

```coq
Definition is_mark {X : Type} (o : op X) : bool :=
  match o with CallEnded _ _ _ => true | _ => false end.

Inductive pending (A : Type) : prog A -> list (nat * string) -> Prop :=
  | pending_done a : pending A (Done a) []
  | pending_perform X (o : op X) k cs :
      is_mark o = false -> (forall x, pending A (k x) cs) -> pending A (Perform o k) cs
  | pending_mark c f v k cs :
      pending A (k tt) cs -> pending A (Perform (CallEnded c f v) k) ((c, f) :: cs)
  | pending_loop S B (body : S -> prog (S + B)) s k cs :
      (forall s', pending (S + B) (body s') []) -> (forall b, pending A (k b) cs) ->
      pending A (Loop body s k) cs
  | pending_call f args k cs :
      (forall v, pending A (k v) cs) -> pending A (Call f args k) cs.

Arguments pending {A} p cs.
```

The law needs one thing of the interpreter: what a call runs has no mark of its own (`clean_calls`). The plain
interpreter meets it, because the program of a term has none.

```coq
Definition clean_calls (I : interpreter) : Prop :=
  forall t f args σ, pending (fst (call I t f args σ)) [].

Lemma denote_clean (t : term) : forall e : env, pending (denote e t) [].

Lemma plain_clean_calls (C : code) : clean_calls (plain C).
```

A `debt` is a mark a thread still has to perform: the thread, and the call's number and function. `owes e D` says
the thread `e` has the marks `D` to perform: those of its program, or none when it has finished.

```coq
Definition debt : Type := (tid * (nat * string))%type.

Definition owed (t : tid) (cs : list (nat * string)) : list debt := map (pair t) cs.

Inductive owes : thread -> list debt -> Prop :=
  | owes_running t p cs : pending p cs -> owes (Running t p) (owed t cs)
  | owes_finished t v : owes (Finished t v) [].
```

`good past D` is what holds, at every point of a run, of the history `past` and the marks `D` that all the threads
still have to perform:

```coq
Record good (past : history) (D : list debt) : Prop := {
  numbered : begun past = seq 0 (length (begun past));
  distinct : NoDup (answered past ++ map (fun d => fst (snd d)) D);
  owed_begun : forall t c f, In (t, (c, f)) D -> exists args, In (t, Began c f args) past;
  ended_begun : forall before t c f v after,
    past = before ++ (t, Ended c f v) :: after -> exists args, In (t, Began c f args) before;
  begun_covered : forall t c f args,
    In (t, Began c f args) past -> In c (answered past) \/ In (t, (c, f)) D }.
```

- `numbered`: the calls begun are numbered 0, 1, 2 and on, in the order they began.
- `distinct`: the calls that ended and the calls of the marks still to perform are all different.
- `owed_begun`: a mark still to perform is of a call its thread began.
- `ended_begun`: a call that ended was begun earlier, by the same thread, of the same function.
- `begun_covered`: a call that was begun has ended, or its thread has its mark still to perform.

It holds of the empty history with no mark. Each kind of step keeps it: a step that is neither the beginning nor
the end of a call changes neither side; the beginning of a call adds its event and its mark; the end of a call adds
its event and performs its mark (the lemmas `good_other`, `good_began`, `good_ended` and `step_keeps` of the file).

The law, of every run that starts from threads with no mark to perform and an empty history, for any interpreter
that meets `clean_calls`, any number of threads, and any order of their steps:

```coq
Theorem traced_calls_answered_once (I : interpreter) (Clean : clean_calls I) (l : list thread)
    (σ : state I) (c' : config (tracing I)) :
  Forall (fun e => owes e []) l ->
  reaches (tracing I) (l, (σ, [])) c' -> calls_answered_once (snd (snd c')).
```

And when every thread has finished, every call that was begun has ended:

```coq
Theorem finished_calls_answered (I : interpreter) (Clean : clean_calls I) (l : list thread)
    (σ : state I) (c' : config (tracing I)) :
  Forall (fun e => owes e []) l ->
  reaches (tracing I) (l, (σ, [])) c' ->
  (forall e, In e (fst c') -> exists t v, e = Finished t v) ->
  forall t c f args, In (t, Began c f args) (snd (snd c')) -> In c (answered (snd (snd c'))).
```

For any code under the plain interpreter, and for a thread that is to call a function:

```coq
Corollary code_calls_answered_once (C : code) (l : list thread) (h : heap)
    (c' : config (tracing (plain C))) :
  Forall (fun e => owes e []) l ->
  reaches (tracing (plain C)) (l, (h, [])) c' -> calls_answered_once (snd (snd c')).

Lemma call_owes_nothing (t : tid) (f : string) (args : list val) : owes (Running t (Call f args Done)) [].
```

Neither theorem uses an axiom.

## 8. Examples (`Poc/Examples.v`)

The code is four functions: `deposit` (section 2); `twice`, which calls `deposit` two times; `count`, a loop that
calls `deposit` with 1 until the account holds a limit; `stamp`, which writes the time to an account. `bank` is the
table that holds them.

```coq
Definition twice : function := {|
  params := ["account"; "amount"];
  body :=
    Let "first" (CallOf "deposit" [Var "account"; Var "amount"])
   (Let "second" (CallOf "deposit" [Var "account"; Var "amount"])
   (Ret (Var "second"))) |}.

Definition count_body : term :=
  While (Let "now" (Read (Var "account"))
        (Let "below" (Prim Less (Var "now") (Var "limit"))
        (Ret (Var "below"))))
        (Let "paid" (CallOf "deposit" [Var "account"; Lit (VInt 1)])
        (Ret (Lit VUnit)))
        (Let "last" (Read (Var "account"))
        (Ret (Var "last"))).

Definition count : function := {| params := ["account"; "limit"]; body := count_body |}.

Definition stamp : function := {|
  params := ["account"];
  body :=
    Let "now" Now
   (Let "written" (Write (Var "account") (Var "now"))
   (Ret (Var "now"))) |}.

Definition bank : code := fun f =>
  if String.eqb f "deposit" then Some deposit
  else if String.eqb f "twice" then Some twice
  else if String.eqb f "count" then Some count
  else if String.eqb f "stamp" then Some stamp
  else None.
```

`holds h r v` says the cell at `r` of the heap `h` holds `v`. A cell that is written holds what was written.

```coq
Definition holds (h : heap) (r : nat) (v : val) : Prop := nth_error (cells h) r = Some v.

Lemma holds_wrote (h : heap) (r : nat) (old v : val) : holds h r old -> holds (wrote h r v) r v.
```

| Statement | Interpreter | What it says |
|---|---|---|
| `deposit_adds` | `plain bank` | gives `n + a`; the heap is the old one with `n + a` written |
| `twice_adds` | `plain bank` | gives `n + a + a`; the account holds it |
| `count_fills` | `plain bank` | from an account not above the limit: gives the limit; the account holds it |
| `stamp_writes` | `plain bank` | gives some whole number; the account holds it |
| `deposit_trace` | `tracing (plain bank)` | as `deposit_adds`, and the history grows by the four events of a deposit |
| `twice_trace` | `tracing (plain bank)` | gives `n + a + a`, and the history grows by ten events, in order |
| `stamp_trace` | `tracing (plain bank)` | the history grows by four events, with the time that was given |
| `twice_history` | the machine, traced | every traced run of `twice` that finishes has exactly that history |
| `twice_runs_traced` | the machine, traced | a traced run of `twice` that finishes exists |
| `twice_adds_when_traced` | the machine, traced | `twice_adds` holds of every traced run |
| `two_threads_answered_once` | the machine, traced, two threads | the law of section 7 holds of every run |
| `two_threads_all_answered` | the machine, traced, two threads | when both have finished, every call has ended |

### Under the plain interpreter

```coq
Lemma deposit_adds (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  ends (plain bank) t (Call "deposit" [VRef r; VInt a] Done) h
    (fun v h' => v = VInt (n + a) /\ h' = wrote h r (VInt (n + a))).
Proof.
  intros H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_read; [exact H |]. cbn.
  eapply ends_write; [exact H |]. cbn.
  apply ends_done. split; reflexivity.
Qed.
```

The proof, line by line:

1. Take the premise as `H`. Use the rule for a call, `ends_call`: `reflexivity` finds by computation what the
   interpreter's `call` gives, and `cbn` computes the body of `deposit` into its program.
2. Use the rule for a read, `ends_read`, with `H` for what the cell holds. `cbn` computes what is left of the
   program.
3. Use the rule for a write, `ends_write`.
4. The program has ended (`ends_done`), and the value and the heap are as claimed.

`twice_adds` uses `deposit_adds` two times, through `ends_call_then`. It does not look inside `deposit`.

```coq
Lemma twice_adds (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  ends (plain bank) t (Call "twice" [VRef r; VInt a] Done) h
    (fun v h' => v = VInt (n + a + a) /\ holds h' r (VInt (n + a + a))).
Proof.
  intros H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_adds; exact H |]. intros v h1 [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_adds; eapply holds_wrote; exact H |]. intros v h2 [-> ->]. cbn.
  apply ends_done. split; [reflexivity |]. eapply holds_wrote. eapply holds_wrote. exact H.
Qed.
```

`count_fills` is proven from `count_turns`, which is by induction on how far the account is below the limit.

```coq
Lemma count_turns (t : tid) (r : nat) (limit : Z) (m : nat) :
  forall (n : Z) (h : heap), holds h r (VInt n) -> (limit - n = Z.of_nat m)%Z ->
  ends (plain bank) t (denote [("account", VRef r); ("limit", VInt limit)] count_body) h
    (fun v h' => v = VInt limit /\ holds h' r (VInt limit)).

Lemma count_fills (t : tid) (r : nat) (n limit : Z) (h : heap) :
  holds h r (VInt n) -> (n <= limit)%Z ->
  ends (plain bank) t (Call "count" [VRef r; VInt limit] Done) h
    (fun v h' => v = VInt limit /\ holds h' r (VInt limit)).
```

`stamp` performs `Clock`, which may give any whole number. Its statement is of every outcome: the result is some
whole number `n`, and the account holds that same `n`.

```coq
Lemma stamp_writes (t : tid) (r : nat) (old : val) (h : heap) :
  holds h r old ->
  ends (plain bank) t (Call "stamp" [VRef r] Done) h
    (fun v h' => exists n, v = VInt n /\ h' = wrote h r (VInt n)).
Proof.
  intros H. eapply ends_call; [reflexivity |]. cbn.
  apply ends_clock. intros n. cbn.
  eapply ends_write; [exact H |]. cbn.
  apply ends_done. exists n. split; reflexivity.
Qed.
```

### Under the tracing interpreter

`deposit_events t c r n a` is what a deposit of `a` by the thread `t`, to the account at `r` which held `n`, adds
to the history, as the call numbered `c`.

```coq
Definition deposit_events (t : tid) (c r : nat) (n a : Z) : history :=
  [ (t, Began c "deposit" [VRef r; VInt a]);
    (t, WasRead r (VInt n));
    (t, Written r (VInt (n + a)));
    (t, Ended c "deposit" (VInt (n + a))) ].

Lemma deposit_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "deposit" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a) /\
                s = (wrote h r (VInt (n + a)), past ++ deposit_events t (length (begun past)) r n a)).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_read_traced; [exact H |]. cbn.
  eapply ends_write_traced; [exact H |]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |].
  unfold deposit_events. rewrite <- !app_assoc. reflexivity.
Qed.
```

The proof has the steps of `deposit_adds`, with the rules for a tracing interpreter. The last line puts the history
in the form of the statement.

`twice_trace` is proven from `deposit_trace`, used two times. It does not look inside `deposit`. The calls are
numbered in the order they began: `twice` first, then each deposit.

```coq
Lemma twice_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "twice" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a + a) /\
                snd s = past ++ [(t, Began (length (begun past)) "twice" [VRef r; VInt a])]
                             ++ deposit_events t (S (length (begun past))) r n a
                             ++ deposit_events t (S (S (length (begun past)))) r (n + a) a
                             ++ [(t, Ended (length (begun past)) "twice" (VInt (n + a + a)))]).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_trace; exact H |]. intros v s [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_trace; eapply holds_wrote; exact H |]. intros v s [-> ->]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |]. cbn.
  rewrite begun_deposit, begun_one_more, <- !app_assoc. reflexivity.
Qed.
```

`begun_deposit` and `begun_one_more`, used in its last line, count the calls of a history:

```coq
Lemma begun_one_more (past : history) (t : tid) (c : nat) (f : string) (args : list val) :
  length (begun (past ++ [(t, Began c f args)])) = S (length (begun past)).

Lemma begun_deposit (past : history) (t : tid) (c r : nat) (n a : Z) :
  length (begun (past ++ deposit_events t c r n a)) = S (length (begun past)).
```

The history of a stamp has the time that was given, whichever it was:

```coq
Lemma stamp_trace (t : tid) (r : nat) (old : val) (h : heap) (past : history) :
  holds h r old ->
  ends (tracing (plain bank)) t (Call "stamp" [VRef r] Done) (h, past)
    (fun v s => exists n, v = VInt n /\
                snd s = past ++ [ (t, Began (length (begun past)) "stamp" [VRef r]);
                                  (t, Timed n);
                                  (t, Written r (VInt n));
                                  (t, Ended (length (begun past)) "stamp" (VInt n)) ]).
```

### Of runs of the machine

`ends_only` and `ends_reaches` turn `twice_trace` into statements about runs of the traced machine:

```coq
Theorem twice_history (t u : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished u v], s) ->
  snd s = [(t, Began 0 "twice" [VRef r; VInt a])]
            ++ deposit_events t 1 r n a ++ deposit_events t 2 r (n + a) a
            ++ [(t, Ended 0 "twice" (VInt (n + a + a)))].

Theorem twice_runs_traced (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  exists s, reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, []))
                    ([Finished t (VInt (n + a + a))], s).
```

`twice_adds_when_traced` uses no proof made under the tracing interpreter. It takes `twice_adds`, proven under the
plain interpreter, and section 6:

```coq
Theorem twice_adds_when_traced (t : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished t v], s) ->
  v = VInt (n + a + a) /\ holds (fst s) r (VInt (n + a + a)).
Proof.
  intros H R. apply traced_result_is_plain_result in R; [| apply plain_skips_marks].
  exact (ends_only _ _ _ _ _ (twice_adds t r n a h H) _ _ _ R).
Qed.
```

### Two threads

Two threads work on one account: one calls `twice`, the other `stamp`. Their steps may come in any order, and what
the account holds at the end depends on the order and on the time. Nothing here says what they come to. The law of
section 7 holds of every run all the same, and so does its second part once both have finished.

```coq
Theorem two_threads_answered_once (r : nat) (a : Z) (h : heap) (c' : config (tracing (plain bank))) :
  reaches (tracing (plain bank))
    ([Running 0 (Call "twice" [VRef r; VInt a] Done); Running 1 (Call "stamp" [VRef r] Done)], (h, [])) c' ->
  calls_answered_once (snd (snd c')).
Proof.
  apply code_calls_answered_once. repeat constructor; apply call_owes_nothing.
Qed.

Theorem two_threads_all_answered (r : nat) (a : Z) (h : heap) (c' : config (tracing (plain bank))) :
  reaches (tracing (plain bank))
    ([Running 0 (Call "twice" [VRef r; VInt a] Done); Running 1 (Call "stamp" [VRef r] Done)], (h, [])) c' ->
  (forall e, In e (fst c') -> exists t v, e = Finished t v) ->
  forall t c f args, In (t, Began c f args) (snd (snd c')) -> In c (answered (snd (snd c'))).
Proof.
  apply finished_calls_answered; [apply plain_clean_calls |].
  repeat constructor; apply call_owes_nothing.
Qed.
```

## 9. How this compares with a tagless final interpreter

In the tagless final style, an interpreter is a record of operations over a result type `F`, a program is a
function that works for every such record, and a new interpreter can be made from an existing one.

What is the same here: the interpreter is a record (`perform`, `call`); the meaning of operations and of calls is
in the record, and neither in the type of programs nor in the machine; `tracing` is a function from records to
records, and it does not look inside the record it is given.

What differs: a program here is data (`prog`), and the machine takes it apart one step at a time. A program is not
a function from an interpreter to a result. There are two reasons.

- Threads. Between two steps of a thread, another thread may step. The machine must hold, for every thread, what is
  left of its program, as a value. A function from an interpreter to a result `F A` runs from start to end and
  leaves nothing to hold, unless `F A` is itself a type of programs, which is `prog`.
- Proofs. The rules of `ends` and the relation `marked` go by the form of a program. A function has no form to go
  by.

## 10. What this does not show

- **One law, not the library's ten.** The law of section 7 is one of the laws the library's events rules rest on
  (`Code/Conforms.v`). The others are not stated here.
- **An event does not say which call it happened in.** The library's events do. Here that can be read from the
  history (the last call the thread began and has not ended), or the tracing interpreter can keep it. Neither was
  tried.
- **No types.** Nothing says that an argument is of its parameter's type, which the library's laws about calls do
  say. A tracing interpreter that stopped on a wrong type would no longer have the same runs as the plain one, so
  those laws need a premise that the code is well typed.
- **`ends` is for one thread alone.** Its rule for operations needs that no outcome starts a thread, so it does not
  cover a `Spawn`. Of several threads, sections 6 and 7 are proven, and nothing about results.
- **Nothing waits.** There is `Spawn`, and no join, lock or blocking operation.
- **The mark is in the one type of operations.** Code could perform `CallEnded` itself; `denote` never produces it,
  and section 7 needs that (`clean_calls`). Separate types for code's operations and an interpreter's own were not
  tried.
- **`tracing (tracing I)` is not covered** by section 6: `tracing I` records the mark, so it does not meet
  `skips_marks`.
- **The language is small.** No exceptions, objects, classes or library calls; five forms of value.

## 11. Where each part stands in the library today

| Here | In `modules/proof/rocq/FrFlow` today |
|---|---|
| `prog`, `and_then` | `Jvm/Prog.v`, the same four forms |
| `interpreter`, `plain`, `step` | `Jvm/Machine.v`: the same record with one field more (`labelled`: what a call of a definition from outside the code, named by its label, runs), the plain interpreter of the JVM, the machine over any interpreter |
| `tracing` | `Jvm/Tracing.v`: made of any interpreter, as here |
| `Same.v` | `Jvm/Same.v`: the same two theorems, of the library's machine |
| `ends` | `Rules/Total.v` (`ends`, `total`), of the plain interpreter only |
| `Laws.v` | `Jvm/Laws.v`: the same law, of the library's machine. The ten laws of `Code/Conforms.v` are proven of runs with `tracing`, of generated code (`Bridge/Generated.v`) |

The library's machine now has the shape of this one: thread start and thread end are operations, so the machine
reads and changes no state itself. The library has no second machine: `Bridge/Observed.v` runs this one with
`tracing`, and `Bridge/` proves that what such a run does meets the laws of `Code/Conforms.v`. In that proof a
thread is read as the calls it is in (`Bridge/Frames.v`, `Bridge/Steps.v`); that reading is not run.

## 12. What to decide next

1. How the laws about types are stated: with a premise that the code is well typed, or only of runs where every
   check passes.
2. Whether proofs about events are made with `ends` under `tracing I`, as `twice_trace`, or from the laws.
3. Where the mark of a call's end lives: in the one type of operations, as here and in the library, or in a type
   of its own.
