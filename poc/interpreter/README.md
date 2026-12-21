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

Each file compiles, none has an `Admitted` proof, and the only axiom used is functional extensionality (two
functions that give the same result for every argument are equal).

| File | Lines | What it holds |
|---|---|---|
| `Poc/Program.v` | 76 | values, operations, programs, `and_then` |
| `Poc/Anf.v` | 154 | a small language, and the program each of its terms is |
| `Poc/Interpreter.v` | 192 | the interpreter record, the plain and the tracing interpreter, the machine |
| `Poc/Ends.v` | 157 | the judgment `ends`, its rules, what it means on the machine |
| `Poc/Same.v` | 241 | traced runs and plain runs are the same runs |
| `Poc/Examples.v` | 192 | three functions, proven under both interpreters |
| `Poc/Axioms.v` | 12 | prints the axioms the main statements rest on |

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
- `Forall2 R l l'`: the lists `l` and `l'` are as long as each other, and `R` holds of their elements one by one.
- `{| a := x; b := y |}`: a record whose field `a` is `x` and whose field `b` is `y`.
- `Type` is the type of types. `Prop` is the type of statements. `forall`, `exists`, `/\`, `\/` and `->` are "for
  every", "there is", "and", "or" and "implies".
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
  (* the end of a call of `f`, which gave `v`: a mark an interpreter may put in, with no effect *)
  | CallEnded (f : string) (v : val) : op unit
  (* code with no meaning: no interpreter gives it a step *)
  | Wrong (X : Type) (why : string) : op X.
```

`CallEnded` is not written by code. An interpreter may put it into a program (section 3).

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
  | CallOf (f : string) (args : list atom)
  | SpawnOf (f : string) (args : list atom).

Inductive term :=
  | Ret (a : atom)
  | Let (x : string) (b : bound) (rest : term)
  | If (a : atom) (yes no : term)
  | While (condition body rest : term).
```

- A `bound` is what a `Let` names: a primitive (`Add`, `Less`) applied to two atoms, a cell made, read or written, a
  function called, or a thread started.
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
read or written, and a thread started, are each one operation. A call is a `Call` with the function's name.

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
`body_of bank "deposit" [VRef r; VInt a]`, where `bank` is the table of the examples (section 7):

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
  perform : forall X : Type, tid -> op X -> state -> option (X * state);
  call : tid -> string -> list val -> state -> prog val * state }.

Arguments perform _ {X} _ _ _.
```

- `state` is what the interpreter keeps between steps. `state I` is the type of the states of the interpreter `I`.
- `perform I t o σ` is what the operation `o`, performed by the thread `t` in the state `σ`, gives, with the state
  after it. `None` means the operation has no step there. The `Arguments` line lets the type `X` be left out.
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

`do_op o h` is what the operation `o` gives in the heap `h`, with the heap after it.

```coq
Definition do_op {X : Type} (o : op X) (h : heap) : option (X * heap) :=
  match o in op X return option (X * heap) with
  | NewCell v => Some (List.length (cells h), {| cells := cells h ++ [v]; threads := threads h |})
  | ReadCell r => match nth_error (cells h) r with Some v => Some (v, h) | None => None end
  | WriteCell r v => match nth_error (cells h) r with Some _ => Some (tt, wrote h r v) | None => None end
  | Spawn _ _ => Some (threads h, {| cells := cells h; threads := S (threads h) |})
  | CallEnded _ _ => Some (tt, h)
  | Wrong _ _ => None
  end.
```

A new cell goes at the end of the list, and its place is the length of the list before it. A read or a write of a
place with no cell has no step. A `Spawn` gives the count of threads as the new thread's number. The mark
`CallEnded` changes nothing.

The plain interpreter of the code `C`: an operation does what `do_op` says, and a call runs the body of the
function called.

```coq
Definition plain (C : code) : interpreter := {|
  state := heap;
  perform := fun X _ o h => do_op o h;
  call := fun _ f args h => (body_of C f args, h) |}.
```

### The tracing interpreter

An `event` is one thing a thread did. A `history` is the events in the order they happened, each with the thread
that did it.

```coq
Inductive event :=
  | Made (r : nat) (v : val)                         (* a cell made at `r`, holding `v` *)
  | WasRead (r : nat) (v : val)                      (* the cell at `r` read, holding `v` *)
  | Written (r : nat) (v : val)                      (* `v` written to the cell at `r` *)
  | Spawned (f : string) (args : list val) (u : tid) (* the thread `u` started, to call `f` *)
  | Began (f : string) (args : list val)             (* a call of `f` begun *)
  | Ended (f : string) (v : val).                    (* a call of `f` ended, giving `v` *)

Definition history := list (tid * event).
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
  | CallEnded f v => fun _ => Some (Ended f v)
  | Wrong _ _ => fun _ => None
  end.

Definition seen {X : Type} (t : tid) (o : op X) (x : X) : history :=
  match event_of o x with Some e => [(t, e)] | None => [] end.
```

`ended f v` is the mark of the end of a call of `f` that gave `v`, as a program: it performs `CallEnded f v` and
ends with `v`.

```coq
Definition ended (f : string) (v : val) : prog val := Perform (CallEnded f v) (fun _ => Done v).

Definition tracing (I : interpreter) : interpreter := {|
  state := (state I * history)%type;
  perform := fun X t o s =>
    match perform I t o (fst s) with
    | Some (x, σ) => Some (x, (σ, snd s ++ seen t o x))
    | None => None
    end;
  call := fun t f args s =>
    let (p, σ) := call I t f args (fst s) in
    (and_then p (ended f), (σ, snd s ++ [(t, Began f args)])) |}.
```

`tracing I` keeps `I`'s state and a history. It asks `I` what each operation does and what each call runs, so it
knows nothing of cells or of the code.

Two points of the definition matter.

**An operation and its event are one step.** `perform` returns the new state of `I` and the longer history
together. No other thread can step between an operation and its record, so the order of the history is the order in
which the operations happened.

**The end of a call needs a mark.** The machine (section 4) runs a call as the function's program followed by the
rest of the caller's program, joined by `and_then`. When the function's program ends, `and_then (Done v) k` is `k v`
by computation: no step lies between the function's last step and the caller's next one, and nothing in the run
shows that a call ended. So `tracing I` runs, instead of the function's program `p`, the program
`and_then p (ended f)`: `p`, then the operation `CallEnded f v`, where `v` is what `p` gave. Performing that
operation is a step, and `perform` records it as `Ended f v`.

The plain interpreter puts in no mark, so a plain run has no extra steps.

The mark is an operation like any other, so an interpreter must say what it does. `skips_marks I` says that under
`I` it does nothing. The plain interpreter meets it. Both are in `Poc/Ends.v`.

```coq
Definition skips_marks (I : interpreter) : Prop :=
  forall t f v σ, perform I t (CallEnded f v) σ = Some (tt, σ).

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

`step I e σ` is one step of the thread `e` in the state `σ` under the interpreter `I`: the thread after it, the
state after it, and the threads it started. It is `None` for a thread that cannot step.

```coq
Definition step (I : interpreter) (e : thread) (σ : state I) : option (thread * state I * list thread) :=
  match e with
  | Finished _ _ => None
  | Running t p =>
      match p with
      | Done v => Some (Finished t v, σ, [])
      | Perform o k =>
          match perform I t o σ with
          | Some (x, σ') => Some (Running t (k x), σ', started o x)
          | None => None
          end
      | Loop body s k => Some (Running t (unfold_loop body s k), σ, [])
      | Call f args k => let (p', σ') := call I t f args σ in Some (Running t (and_then p' k), σ', [])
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
      step I e σ = Some (e', σ', new) ->
      moves I (before ++ e :: after, σ) (before ++ e' :: after ++ new, σ').

Inductive reaches (I : interpreter) : config I -> config I -> Prop :=
  | reaches_refl c : reaches I c c
  | reaches_step c c' c'' : reaches I c c' -> moves I c' c'' -> reaches I c c''.
```

There is one machine. The interpreter is its parameter.

## 5. Proving what a program ends with (`Poc/Ends.v`)

`ends I t p σ Q` says: the program `p`, run by the thread `t` alone from the state `σ` under `I`, ends, and the
value and the state it ends with meet `Q`.

```coq
Inductive ends (I : interpreter) (t : tid) {A : Type} : prog A -> state I -> (A -> state I -> Prop) -> Prop :=
  | ends_done a σ Q :
      Q a σ -> ends I t (Done a) σ Q
  | ends_perform X (o : op X) k σ x σ' Q :
      perform I t o σ = Some (x, σ') -> started o x = [] -> ends I t (k x) σ' Q ->
      ends I t (Perform o k) σ Q
  | ends_loop S B (body : S -> prog (S + B)) s k σ Q :
      ends I t (unfold_loop body s k) σ Q -> ends I t (Loop body s k) σ Q
  | ends_call f args k σ p σ' Q :
      call I t f args σ = (p, σ') -> ends I t (and_then p k) σ' Q ->
      ends I t (Call f args k) σ Q.
```

There is one rule for each form of program, so a proof follows the code. Three more rules are proven from them,
for every interpreter.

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

Under a tracing interpreter the state is a pair, and `Q` may speak of the history. Two rules say what a step adds
to it. They are proven from the rules above; they are not new rules of `ends`. In them, `past` is the history so
far.

```coq
Lemma ends_perform_traced (I : interpreter) (t : tid) {A X : Type} (o : op X) (k : X -> prog A) σ past x σ'
    (Q : A -> state (tracing I) -> Prop) :
  perform I t o σ = Some (x, σ') -> started o x = [] ->
  ends (tracing I) t (k x) (σ', past ++ seen t o x) Q ->
  ends (tracing I) t (Perform o k) (σ, past) Q.

Lemma ends_call_traced (I : interpreter) (t : tid) {A : Type} f args (k : val -> prog A) σ past p σ'
    (Q : A -> state (tracing I) -> Prop) :
  skips_marks I ->
  call I t f args σ = (p, σ') ->
  ends (tracing I) t p (σ', past ++ [(t, Began f args)])
    (fun v s => ends (tracing I) t (k v) (fst s, snd s ++ [(t, Ended f v)]) Q) ->
  ends (tracing I) t (Call f args k) (σ, past) Q.
```

The second reads: the beginning of the call is added to the history, the function's program runs, the end of the
call is added with what it gave, and then the rest of the caller runs.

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
  | marked_mark f v kT p :
      marked (kT tt) p -> marked (Perform (CallEnded f v) kT) p.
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

For any interpreter `I` that meets `skips_marks`, and any number of threads:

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

## 7. Examples (`Poc/Examples.v`)

The code is three functions: `deposit` (section 2); `twice`, which calls `deposit` two times; `count`, a loop that
calls `deposit` with 1 until the account holds a limit. `bank` is the table that holds them.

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

Definition bank : code := fun f =>
  if String.eqb f "deposit" then Some deposit
  else if String.eqb f "twice" then Some twice
  else if String.eqb f "count" then Some count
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
| `deposit_trace` | `tracing (plain bank)` | as `deposit_adds`, and the history grows by the four events of a deposit |
| `twice_trace` | `tracing (plain bank)` | gives `n + a + a`, and the history grows by ten events, in order |
| `twice_history` | the machine, traced | every traced run of `twice` that finishes has exactly that history |
| `twice_runs_traced` | the machine, traced | a traced run of `twice` that finishes exists |
| `twice_adds_when_traced` | the machine, traced | `twice_adds` holds of every traced run |

### Under the plain interpreter

```coq
Lemma deposit_adds (t : tid) (r : nat) (n a : Z) (h : heap) :
  holds h r (VInt n) ->
  ends (plain bank) t (Call "deposit" [VRef r; VInt a] Done) h
    (fun v h' => v = VInt (n + a) /\ h' = wrote h r (VInt (n + a))).
Proof.
  intros H. unfold holds in H. eapply ends_call; [reflexivity |]. cbn.
  eapply ends_perform; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  eapply ends_perform; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  apply ends_done. split; reflexivity.
Qed.
```

The proof, line by line:

1. Take the premise as `H`, as the equation it stands for (`nth_error (cells h) r = Some (VInt n)`). Use the rule
   for a call, `ends_call`: `reflexivity` finds by computation what the interpreter's `call` gives, and `cbn`
   computes the body of `deposit` into its program.
2. Use the rule for an operation, `ends_perform`, for the read. Its first premise is what `perform` gives, found
   with `H`. Its second is that the operation starts no thread. `cbn` computes what is left of the program.
3. The same for the write.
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

### Under the tracing interpreter

`deposit_events t r n a` is what a deposit of `a` by the thread `t`, to the account at `r` which held `n`, adds to
the history.

```coq
Definition deposit_events (t : tid) (r : nat) (n a : Z) : history :=
  [ (t, Began "deposit" [VRef r; VInt a]);
    (t, WasRead r (VInt n));
    (t, Written r (VInt (n + a)));
    (t, Ended "deposit" (VInt (n + a))) ].

Lemma deposit_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "deposit" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a) /\ s = (wrote h r (VInt (n + a)), past ++ deposit_events t r n a)).
Proof.
  intros H. unfold holds in H.
  eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_perform_traced; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  eapply ends_perform_traced; [cbn; rewrite H; reflexivity | reflexivity |]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |].
  unfold deposit_events. rewrite <- !app_assoc. reflexivity.
Qed.
```

The proof has the steps of `deposit_adds`, with the rules for a tracing interpreter. The last line puts the history
in the form of the statement.

`twice_trace` is proven from `deposit_trace`, used two times. It does not look inside `deposit`.

```coq
Lemma twice_trace (t : tid) (r : nat) (n a : Z) (h : heap) (past : history) :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "twice" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a + a) /\
                snd s = past ++ [(t, Began "twice" [VRef r; VInt a])]
                             ++ deposit_events t r n a
                             ++ deposit_events t r (n + a) a
                             ++ [(t, Ended "twice" (VInt (n + a + a)))]).
Proof.
  intros H. eapply ends_call_traced; [apply plain_skips_marks | reflexivity |]. cbn.
  eapply ends_call_then; [apply deposit_trace; exact H |]. intros v s [-> ->]. cbn.
  eapply ends_call_then; [apply deposit_trace; eapply holds_wrote; exact H |]. intros v s [-> ->]. cbn.
  apply ends_done. cbn. apply ends_done. split; [reflexivity |]. cbn.
  rewrite <- !app_assoc. reflexivity.
Qed.
```

### Of runs of the machine

`ends_only` and `ends_reaches` turn `twice_trace` into statements about runs of the traced machine:

```coq
Theorem twice_history (t u : tid) (r : nat) (n a : Z) (h : heap) (v : val) (s : heap * history) :
  holds h r (VInt n) ->
  reaches (tracing (plain bank)) ([Running t (Call "twice" [VRef r; VInt a] Done)], (h, [])) ([Finished u v], s) ->
  snd s = [(t, Began "twice" [VRef r; VInt a])]
            ++ deposit_events t r n a ++ deposit_events t r (n + a) a
            ++ [(t, Ended "twice" (VInt (n + a + a)))].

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

## 8. How this compares with a tagless final interpreter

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

## 9. What this does not show

- **An operation here has one outcome.** `perform` is a function. In the library an operation may have several
  outcomes. `perform` would become a relation; `tracing` would be built the same way; `ends` would have to hold for
  every outcome. This was not tried.
- **`ends` is for one thread alone.** Its rule for operations needs `started o x = []`, so it does not cover a
  `Spawn`. Of several threads, only section 6 is proven. No example has two threads.
- **Nothing waits.** There is `Spawn`, and no join, lock or blocking operation.
- **No general laws of histories.** The examples prove exact histories. A law of every history, such as "each
  `Began` of a call that returns is followed by its `Ended`", is neither stated nor proven. The library's events
  rules rest on such laws (`Code/Conforms.v`).
- **No types.** Nothing says that an argument is of its parameter's type, which the library's laws about calls do
  say.
- **The mark is in the one type of operations.** Code could perform `CallEnded` itself; `denote` never produces it.
  Separate types for code's operations and an interpreter's own were not tried.
- **`tracing (tracing I)` is not covered** by section 6: `tracing I` records the mark, so it does not meet
  `skips_marks`.
- **The language is small.** No exceptions, objects, classes or library calls; five forms of value.

## 10. Where each part stands in the library today

| Here | In `modules/proof/rocq/FrFlow` today |
|---|---|
| `prog`, `and_then` | `Jvm/Prog.v`, the same four forms |
| `interpreter`, `plain`, `step` | `Jvm/Machine.v`: one fixed meaning of operations and of calls, in the machine |
| `ends` | `Rules/Total.v` (`ends`, `total`), for that one machine |
| `tracing`, `Same.v` | `Bridge/`: a second machine with a stack of calls per thread, and a proof about its events |
| `event`, `history` | `Code/Conforms.v`: events and the laws of a history |

In the library, the machine that the result proofs are about and the machine that produces events are two
machines, written separately. Here they are one machine under two interpreters, and the second interpreter is made
from the first.

## 11. What to decide next

1. Whether the library's machine takes an interpreter record as here, with calls answered by the interpreter.
2. Whether `perform` is a relation, for operations with several outcomes.
3. Where the mark of a call's end lives: in the one type of operations, as here, or in a type of its own.
4. Which laws of histories are stated once for every `tracing I`, and proven once.
5. Whether proofs about events are made with `ends` under `tracing I`, as `twice_trace`, or from those laws.
