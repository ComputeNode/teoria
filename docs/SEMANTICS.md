# The meaning FrFlow gives to code

This document says how FrFlow gives Scala code a meaning in Rocq, and how a statement about that code is
proven. It follows the Rocq library in `modules/proof/rocq/FrFlow`, from the bottom up. Every definition that
appears in a code block is explained before or directly after the block. The Rocq code blocks are the
library's own text; a `...` marks lines left out.

Three words are used in one sense only:

| word | meaning | Rocq type |
|---|---|---|
| **code** | what the developer wrote in Scala, read from its TASTy | none: it is the input |
| **statement** | a piece of that code in A-normal form (section 3) | `Anf.stmt` |
| **program** | a tree of the machine's operations: what is still to run (section 1) | `program A` |

The path from one to the next:

```
Scala code
  --(the compiler, in Scala: modules/proof)-->  functions of statements       Anf.func, Anf.stmt
  --(Anf.run, in Rocq)----------------------->  a program                     program (outcome val)
  --(Machine.step, in Rocq)------------------>  runs of the machine           states, threads
```

`Anf.run` is the meaning of the code: it is one recursive function, with one equation for each form of
statement. Everything that is proven of code is proven of the program `Anf.run` gives.

Rocq's own notation, as the code blocks use it:

| notation | meaning |
|---|---|
| `Definition name (x : A) : B := e` | `name` is the function that takes an `x` of type `A` to `e`, of type `B` |
| `Inductive T := \| C (x : A) \| ...` | the type `T`: a value of it is made by one of the constructors listed; `x` only names what `C` is given |
| `Record T := C { f : A; g : B }` | the type `T` of records; a value is written `C a b`, and `f v` is the field `f` of the record `v` |
| `Lemma name : statement` | a statement proven in the library; the proof is not shown unless the section is about it |
| `Notation "..." := (e) (at level n) : scope` | a way of writing `e`; the levels say how tightly it binds, and `scope` names the set of notations it is in |
| `let x := e in e'` | `e'`, with `x` naming `e` |
| `forall x, P`, `exists x, P`, `P /\ Q`, `P \/ Q`, `P -> Q` | for every, for some, and, or, implies |
| `fun x => e` | the function that takes `x` to `e` |
| `match v with \| C x => e \| ... end` | by cases on which constructor `v` was made with |
| `option A`: `Some a`, `None` | a value that may be absent |
| `list A`: `[]`, `x :: xs`, `[a; b]` | lists; `map`, `List.length` and `forallb` (true of every element) are functions on them |
| `A + B`: `inl a`, `inr b` | one of two types |
| `A * B`: `(a, b)` | a pair |
| `unit`: `tt` | the type with one value |
| `bool`, `nat`, `Z`, `string` | truth values, natural numbers, whole numbers, texts |
| `negb`, `Nat.eqb`, `String.eqb` | "not" on `bool`; equality of two `nat`s and of two `string`s as a `bool` |
| `(e)%Z` | the operators in `e` are those of `Z` |
| `σ` | a state of the machine; `Q`, `P`, `R` name pre- and postconditions where they are introduced |

Contents:

1. [The machine and its programs](#1-the-machine-and-its-programs)
2. [What a piece of code gives: outcomes](#2-what-a-piece-of-code-gives-outcomes)
3. [Code as data: atoms, operations, statements](#3-code-as-data-atoms-operations-statements)
4. [The environment](#4-the-environment)
5. [The program a statement is](#5-the-program-a-statement-is)
6. [Functions and calls](#6-functions-and-calls)
7. [What is proven of a program](#7-what-is-proven-of-a-program)
8. [Triples](#8-triples)
9. [Two proofs with triples](#9-two-proofs-with-triples)
10. [How a step of the code is checked](#10-how-a-step-of-the-code-is-checked)
11. [Calls, several threads, and the rules without ownership](#11-calls-several-threads-and-the-rules-without-ownership)
12. [The files, by layer](#12-the-files-by-layer)
13. [What the meaning does not cover](#13-what-the-meaning-does-not-cover)

---

## 1. The machine and its programs

Files: `Jvm/Prog.v`, `Jvm/Machine.v`.

### 1.1 Programs

A program is a tree. It is done, or it runs one operation and goes on with what the operation gave, or it runs a
loop, or it calls a closure:

```coq
Inductive prog (A : Type) : Type :=
  | Done (a : A)
  | Perform (X : Type) (o : Op X) (k : X -> prog A)
  | Loop (S B : Type) (body : S -> prog (S + B)) (s : S) (k : B -> prog A)
  | Call (c : code) (arg : V) (k : R -> prog A).
```

- `A` is the type of what the program ends with.
- `Done a`: the program has ended, with `a`.
- `Perform o k`: run the operation `o`. `Op X` is the type of operations that give an `X`; `k` is the rest of the
  program, given what the operation gave.
- `Loop body s k`: run `body` from the loop's state `s`. The body ends with `inl s'` (run the body again, from
  `s'`) or with `inr b` (the loop is over; go on with `k b`). `S + B` is Rocq's sum type: `inl` holds an `S`,
  `inr` a `B`.
- `Call c arg k`: call the closure `c` with the argument `arg`, and go on with `k` of what the call gave. `code`
  is the type of closures, `V` of arguments, `R` of what a call gives.

`Op`, `code`, `V` and `R` are parameters of `prog`. The machine fixes them (section 1.3).

Two functions on programs are used everywhere:

```coq
Fixpoint and_then {A B : Type} (p : prog A) (f : A -> prog B) : prog B :=
  match p with
  | Done a => f a
  | Perform o k => Perform o (fun x => and_then (k x) f)
  | Loop body s k => Loop body s (fun b => and_then (k b) f)
  | Call c arg k => Call c arg (fun r => and_then (k r) f)
  end.

Definition unfold_loop {A S B : Type} (body : S -> prog (S + B)) (s : S) (k : B -> prog A) : prog A :=
  and_then (body s) (fun r => match r with inl s' => Loop body s' k | inr b => k b end).
```

- `and_then p f` is one program after another: `p`, then the program `f` gives of what `p` ended with.
- `unfold_loop body s k` is one turn of a loop: the body, then the loop again or what follows it.

### 1.2 Values and the state

```coq
Inductive val :=
  | VUnit
  | VBool (b : bool)
  | VTid (t : tid)
  | VExn (e : exn)
  | VObj (o : obj)
  | VCode (c : code)
  | VList (vs : list val).
```

A value is unit, a truth value, a thread (`tid` is a thread's number), an exception (`exn`), one of the code's
data (`obj`), a closure, or a list of values. `code` and `obj` are parameters of the machine; for Scala they are
fixed in `Scala/Value.v`:

- `obj` is `Ref cls r` (an object of a class of the code: its class and the place `r` it is at), `Int z`,
  `Long z`, `Str s`, `Null`, `Data constructor args` (a value of the library such as `Some(x)`), and a few
  more.
- `code` is `Fn` (a lambda), `Thunk` (an argument passed by name), `Method s` (a method), `Bound s on` (a method
  of one object), `Init cls` (what making an object of the class `cls` runs).

Short names for common values: `vint z` is `VObj (Int z)`; `vref cls r` is `VObj (Ref cls r)`.

```coq
Definition object : Type := string * list (string * val).

Record state := State {
  s_th : tid -> option thread;
  s_obj : nat -> option object;
  s_ext : nat -> option held;
  s_wrong : option string }.
```

- An `object` is a class name and its fields, each a name and a value.
- `s_th σ t` is the thread numbered `t` in the state `σ`, if there is one. A `thread` is what it runs, where it
  is in its life (made, started, ended) and its interrupt status.
- `s_obj σ r` is the object at the place `r`: the heap of the code's objects.
- `s_ext σ r` is an object of a class from outside the code (the JDK), kept with the state its class's
  protocol gives it (`held`).
- `s_wrong σ` says why the state has gone wrong, if it has.

`set_obj σ r o` is the state `σ` with the object `o` at the place `r`. `field fields name` is the value of the
field `name`, if there is one.

### 1.3 Operations

```coq
Inductive op : Type -> Type :=
  | CurrentThread : op (exn + tid)
  | NewThread (c : code) : op (exn + tid)
  | ThreadStart (u : tid) : op (exn + unit)
  | ThreadBody : op code
  | ThreadExit : op unit
  ...
  | ObjNew (cls : string) (fields : list (string * val)) : op (exn + nat)
  | ObjGet (r : nat) (name : string) : op (exn + val)
  | ObjMark (r : nat) (name : string) : op (exn + unit)
  | ObjSet (r : nat) (name : string) (v : val) : op (exn + unit)
  ...
  | ExtCall (r : nat) (method : string) (args : list val) : op (exn + val)
  | CallEnded (c : nat) (r : exn + val) : op unit
  | Chaos (X : Type) (what : string) : op X.
```

Each operation is typed by what it gives: for most, an exception or a result (`exn + X`).

- `ThreadBody` gives what the thread that performs it was made to run. `ThreadExit` marks that thread as not
  alive. A started thread performs both (`thread_main`, below).

- `ObjNew cls fields` makes an object and gives its place.
- `ObjGet r name` reads a field.
- A write of a field is two operations: `ObjMark r name` marks the field as being written by this thread, and
  `ObjSet r name v` stores the value and takes the mark off. A read or a write of a field another thread has
  marked goes wrong. So a run in which nothing goes wrong has no data race on a field (JLS 17.4.5).
- `ExtCall r method args` calls the method named `method` of the object from outside the code at the place `r`,
  with the arguments `args`. No object is at the place 0: `ExtCall 0 label args` is a call of a definition from
  outside the code that is named by its label alone (a method of the JDK, of Scala's library). It is no
  operation the machine performs: it takes a step only where the interpreter has a program for the label
  (section 1.5).
- `CallEnded c r` is a mark, which code does not write. An interpreter may put it after what a call runs
  (the tracing interpreter does, below). It changes nothing.
- `Chaos X what` is code with no meaning: it may give anything, and it marks the state as gone wrong.

What an operation does is a relation, `opstep t o σ x σ'`: the operation `o`, run by the thread `t` in the state
`σ`, may give `x` and leave the state `σ'`.

```coq
Definition res : Type := (exn + val)%type.
Definition program (A : Type) : Type := prog op code val res A.
```

- `res` is what a call or a thread gives: an exception (`inl`) or a value (`inr`).
- `program A` is `prog` with the machine's operations, closures called with a value and giving a `res`. From
  here on "program" means a value of this type.

### 1.4 Interpreters

The machine runs programs with an interpreter. The machine reads and changes no state itself: everything that
does is an operation or a call, and the interpreter says what each does.

```coq
Record interpreter := Interpreter {
  states : Type;
  perform : forall X : Type, tid -> op X -> states -> X -> states -> Prop;
  call : tid -> code -> val -> states -> program res * states;
  labelled : tid -> string -> list val -> states -> option (program res * states) }.
```

- `states I` is the type of what the interpreter `I` keeps between steps.
- `perform I t o σ x σ'`: the operation `o`, performed by the thread `t` in the state `σ`, may give `x` and
  leave the state `σ'`.
- `call I t c arg σ` is the program a call of the closure `c` with `arg` by the thread `t` runs, with the state
  once the call has begun.
- `labelled I t label args σ` is the same for a call of a definition from outside the code named by its label
  alone (`ExtCall 0 label args`), where the interpreter has a program for the label. So code leaves what such
  a definition does unsaid, as one operation, and the interpreter says what it is.

The plain interpreter is the JVM of sections 1.2 and 1.3. Its states are `state`, an operation does what
`opstep` says, and a call runs its program and changes nothing. `program_of : code -> val -> program res` is
the program each closure runs; section 6 says what it is for code. `library` is the program of each
definition from outside that has one (`Scala/Library.v`, `of_label`).

```coq
Definition plain (program_of : code -> val -> program res)
    (library : string -> list val -> option (program res)) : interpreter := {|
  states := state;
  perform := fun X t o σ x σ' => opstep t o σ x σ';
  call := fun _ c arg σ => (program_of c arg, σ);
  labelled := fun _ label args σ => option_map (fun p => (p, σ)) (library label args) |}.
```

The tracing interpreter (`Jvm/Tracing.v`) is made of any interpreter `I`. It keeps `I`'s state and a history.

```coq
Inductive event :=
  | Performed (X : Type) (o : op code obj X) (x : X)
  | Began (c : nat) (f : code) (arg : val code obj)
  | BeganLabelled (c : nat) (label : string) (args : list (val code obj))
  | Returned (c : nat) (r : res code obj).

Definition history : Type := list (tid * event).

Definition recording (traced : code -> val code obj -> bool) (I : interpreter code obj)
    : interpreter code obj := {|
  states := (states I * history)%type;
  perform := fun X t o s x s' => perform I t o (fst s) x (fst s') /\ snd s' = snd s ++ seen t o x;
  call := fun t f arg s =>
    if traced f arg then
      let c := List.length (begun (snd s)) in
      (and_then (fst (call I t f arg (fst s))) (ended c),
       (snd (call I t f arg (fst s)), snd s ++ [(t, Began c f arg)]))
    else (fst (call I t f arg (fst s)), (snd (call I t f arg (fst s)), snd s));
  labelled := fun t label args s =>
    let c := List.length (begun (snd s)) in
    match labelled I t label args (fst s) with
    | Some (p, σ) => Some (and_then p (ended c), (σ, snd s ++ [(t, BeganLabelled c label args)]))
    | None => None
    end |}.

Definition tracing (I : interpreter code obj) : interpreter code obj := recording (fun _ _ => true) I.
```

- An `event` is one thing a thread did: an operation with what it gave, the beginning of a call (of a closure,
  or of a definition from outside by its label), or the end of a call. A `history` is the events in the order
  they happened, each with the thread that did it.
- `seen t o x` is what the operation `o`, which gave `x`, adds to a history: `Returned c r` for the mark
  `CallEnded c r`, and `Performed o x` for any other operation.
- `begun past` is the numbers of the calls the history `past` has the beginning of. A call's number is how many
  calls had begun before it.
- `ended c` is the mark as a program: `fun r => Perform (CallEnded c r) (fun _ => Done r)`.
- An operation does under `recording traced I` what it does under `I`, and its event is added in the same
  step.
- `traced f arg` says whether a call of the closure `f` with `arg` is recorded. A call that is recorded runs
  what it runs under `I`, and then its mark. The mark is needed because the end of a call is no step of the
  machine: `and_then (Done r) k` is `k r`. Performing the mark is a step, recorded as the call's end with the
  call's number. A call that is not recorded runs what it runs under `I` and nothing more: it is part of the
  call that makes it. A call by a label is recorded.
- `tracing I` records every call.

`Jvm/Same.v` proves that the machine with `tracing I` and the machine with `I` have the same runs, for any `I`
under which the mark changes nothing (`skips_marks I`; the plain interpreter meets it), any number of threads
and any order of their steps:

```coq
Theorem traced_run_is_run (I : interpreter) (Skips : skips_marks I) (cT cT' : config (tracing I))
    (c : config I) :
  related cT c -> reaches (tracing I) cT cT' -> exists c', reaches I c c' /\ related cT' c'.

Theorem run_has_trace (I : interpreter) (Skips : skips_marks I) (c c' : config I) (cT : config (tracing I)) :
  related cT c -> reaches I c c' -> exists cT', reaches (tracing I) cT cT' /\ related cT' c'.
```

`related cT c` says the two machines match: their threads run the same programs but for marks put in, and the
state of the first is the state of the second with a history. `config` and `reaches` are defined below.

`Jvm/Laws.v` proves one law of the history of every run with `recording traced I`, whichever calls are
recorded, for any number of threads in any order: no number is given to two calls, no call ends two times, and
a call that ends was begun earlier, by the same thread.

```coq
Definition begins (e : event) : option nat :=
  match e with Began c _ _ | BeganLabelled c _ _ => Some c | _ => None end.

Definition began_by (t : tid) (c : nat) (past : history) : Prop :=
  exists e, In (t, e) past /\ begins e = Some c.

Definition calls_answered_once (past : history) : Prop :=
  NoDup (begun past) /\
  NoDup (answered past) /\
  forall before t c v after, past = before ++ (t, Returned c v) :: after -> began_by t c before.

Theorem traced_calls_answered_once (I : interpreter) (Clean : clean_calls I)
    (traced : code -> val code obj -> bool) (l : list running) (σ : states I)
    (c' : config (recording traced I)) :
  Forall (fun e => owes e []) l ->
  reaches (recording traced I) (l, (σ, [])) c' -> calls_answered_once (snd (snd c')).
```

- `begins e` is the number of the call the event `e` is the beginning of. `began_by t c past` says the thread
  `t` began the call numbered `c` in the history `past`.
- `answered past` is the numbers of the calls the history has the end of.
- `clean_calls I` says that what a call runs under `I`, of a closure or by a label, has no mark of its own.
- `owes e []` says the thread `e` has no mark to perform: it runs a program with none, or has ended.

`Jvm/Follows.v` proves a second law of every such history: each call does what its program says.

```coq
Inductive did :=
  | Did (X : Type) (o : op code obj X) (x : X)
  | Called (c : nat) (f : code) (arg : val code obj)
  | CalledLabelled (c : nat) (label : string) (args : list (val code obj))
  | Got (c : nat) (r : res)
  | Gave (r : res).

Inductive stage :=
  | Runs (p : program res)
  | Waits (c : nat) (k : res -> program res)
  | Over.

Inductive takes : stage -> did -> stage -> Prop :=
  | takes_did p X (o : op code obj X) k x : settles p (Perform o k) -> takes (Runs p) (Did o x) (Runs (k x))
  | takes_called p f arg k c : settles p (Call f arg k) -> takes (Runs p) (Called c f arg) (Waits c k)
  | takes_called_labelled p label args k c :
      settles p (Perform (ExtCall 0 label args) k) -> takes (Runs p) (CalledLabelled c label args) (Waits c k)
  | takes_got c k r : takes (Waits c k) (Got c r) (Runs (k r))
  | takes_gave p r : settles p (Done r) -> takes (Runs p) (Gave r) Over.

Theorem calls_follow (l : list running) (σ : states I) (c' : config (recording traced I)) :
  (forall t p, In (Running t p) l -> pending p []) ->
  reaches (recording traced I) (l, (σ, [])) c' ->
  (forall c, reaches (recording traced I) (l, (σ, [])) c -> reaches (recording traced I) c c' ->
     NoDup (map thread_id (fst c))) ->
  forall c, c < length (begun (snd (snd c'))) ->
    exists q st, begun_as (snd (snd c')) c q /\ steps (Runs q) (own c (snd (snd c'))) st.
```

- A `did` is one thing a call does itself: an operation with what it gave (`Did`); a call it makes, of a
  closure or by a label, with the number the call is given (`Called`, `CalledLabelled`); the answer of a call it
  made (`Got`); its own end (`Gave`). What happens inside a call it makes is not its own.
- `own c past` is what the call numbered `c` does itself in the history `past`, in order. It is computed from
  the history: an operation and a call made are the own of the innermost call their thread is in, and the end
  of a call is that call's own end and the answer its caller gets.
- A `stage` is where a call is: running what is left of its program (`Runs p`), waiting for the call numbered
  `c` with what it does once answered (`Waits c k`), or over.
- `takes st d st'`: the thing done `d` takes the call from the stage `st` to `st'`. An operation is the one the
  program performs next; a call made is the one the program makes next; the answer is that of the call it waits
  for; its end is its program's result. `settles p p'` says `p'` is `p` past some turns of its loops and some
  calls that are not recorded, each replaced by what it runs: these are steps with no event. `steps st ds st'`
  is `takes`, one thing after another.
- `begun_as past c q` says the call numbered `c` was begun in `past`, and `q` is the program `I` has for it, in
  some state: of the closure called, or of the label.
- `pending p []` says the program `p` has no mark; `thread_id e` is the thread the running or ended thread `e`
  is; `begun past` is the numbers of the calls begun.

The theorem: in every run from threads whose programs have no mark and an empty history, where no two threads
are the same thread in any configuration the run passes, each call begun runs a program `q` the interpreter
has for it, and what the call does itself is the steps of `q`, from its first. It is proven for any interpreter
with `clean_calls` and any choice of the calls recorded, and knows nothing of Scala.

`Jvm/Threads.v` proves the premise about threads of the plain interpreter, of a run that has not gone wrong
(`plain_apart`): `ThreadStart` starts a thread that was made and not started, so no thread is started two
times. With it the law has no premise about the run but that it has not gone wrong:

```coq
Theorem plain_calls_follow (l : list running) (σ : state) (c' : config (recording traced I)) :
  (forall f arg, pending (program_of f arg) []) ->
  (forall label args p, library label args = Some p -> pending p []) ->
  (forall t p, In (Running t p) l -> pending p []) ->
  NoDup (map thread_id l) -> (forall th, In th l -> was_started σ (thread_id th)) ->
  reaches (recording traced I) (l, (σ, [])) c' -> s_wrong (fst (snd c')) = None ->
  forall c, c < length (begun (snd (snd c'))) ->
    exists q st, begun_as I (snd (snd c')) c q /\ steps I traced (Runs q) (own c (snd (snd c'))) st.
```

Here `I` is `plain program_of library`. The first two premises say the programs of the closures and of the
labels have no mark (proven of generated code and of the library, `Code/Unmarked.v`). The next three are of
the start: the threads' programs have no mark, no two threads are the same thread, and each was started
(`was_started σ u`: the state `σ` has the thread `u`, started or ended). `s_wrong (fst (snd c')) = None` says
the state the run comes to has not gone wrong; a state that has gone wrong may be any state.

This is the law `follows` of `Code/Conforms.v`, said of the machine's own history. `Follows.calls_follow_at`
says the same thing by thing: each call recorded has a stage before each thing the history has (`at_ j`, the
stage before the thing at the place `j`), and what that thing is to the call (`part_at c h j`: nothing, or what
the call does itself there) takes it from `at_ j` to `at_ (S j)`.

The laws of `Code/Conforms.v` (`docs/EXECUTIONS.md`) are proven from it, of every run of the machine
(`Bridge/Conformance.v`):

```coq
Definition machine : interpreter code obj := recording traced (plain (Conforms.run known) named).

Theorem machine_conforms (l : list running) (c' : config (machine known named)) :
  (forall t p, In (Running t p) l -> pending p []) ->
  NoDup (map thread_id l) -> (forall th, In th l -> was_started σ0 (thread_id th)) ->
  reaches (machine known named) (l, (σ0, [])) c' -> s_wrong (fst (snd c')) = None ->
  asked T known σ0 (snd (snd c')) = true ->
  runs T known (H T known σ0 (snd (snd c'))).
```

- `T` is the table of the code, and `known` what is known of its classes with its functions. `named` is the
  library: the program of a call named by its label (section 1.4). `σ0` is the state the run begins in, `l` its
  threads, and `c'` any configuration the machine reaches: the threads, the state and the history.
- `machine known named` (`Bridge/Sound.v`) is the one machine with the plain interpreter of the code and the
  library, recording the calls an execution has. `traced f arg` (`Bridge/Events.v`) is false of two calls,
  which are part of the call that makes them and have no event: a class's initialiser (`Init`), and an
  argument passed by name that is evaluated where it stands (`Thunk` called with no arguments).
- `runs T known h` (`Code/Conforms.v`) says the history `h : Z -> Event` is an execution of the code: it meets
  the ten laws, under some naming of its values.
- `H T known σ0 h` (`Bridge/Follow.v`) is the machine's history `h` written as such a history: the event at the
  moment `w` is the event of the thing at the place `w` of `h`. Nothing happens (`Event_Stutter`) before the
  history, after it, and where the thing is no event of an execution. So a moment of the execution is a place
  of the machine's history.
- `asked T known σ0 h` (`Bridge/Asked.v`) is a truth value computed from the history. It is described below.

The event of one thing of the history (`Bridge/Events.v`), done by the thread `t` after the history `h`:

```coq
Definition event_at (R : list (Z * val)) (h : mhistory) (t : tid) (e : mevent) : Event :=
  let a := name_of R (VTid t) in
  let i := around h t in
  match e with
  | Began _ f arg =>
      match shown f arg with
      | Some (m, vs, _) => Event_Invoke a (Some i) (Invocation_mk m (map (name_of R) vs))
      | None => Event_Stutter
      end
  | BeganLabelled _ label args => Event_Invoke a (Some i) (Invocation_mk label (map (name_of R) args))
  | Tracing.Returned c r => Event_Respond a (moment h c) (response R r) []
  | Performed o x => op_said a i (class_in (h ++ [(t, e)])) R o x
  end.
```

- `mhistory` and `mevent` are the machine's history and its events, over Scala's closures and data.
- `R` is the references the events give to the values they name (`refs h`: one for each object, function and
  thread, in the order the history names them), and `name_of R v` is how an event writes the value `v`: itself
  where it is a number, a truth value or a text, else its reference.
- `around h t` is the moment the innermost call the thread `t` is in was made at, or -1 where it is in none.
  `moment h c` is the moment the call numbered `c` was made at: the place of its beginning in `h`.
- `shown f arg` is a call of a closure as an execution shows it: its label, the values it shows, and what it
  runs. A method shows the object it is called on and its arguments, under the method's label; a function
  shows itself and its arguments, under the label of the method a function is applied by.
- `response R r` is a result as an event writes it: returned, or threw.
- `op_said a i cls R o x` is the event of an operation on an object of the code: an object made, a field read,
  marked or written, a name entered. `cls` gives the class of the object at each place, and `class_in h` is
  that class as the history has it: the one the object began with, or the one it was made with. Any other
  operation is no event.

What is asked of the history (`asked`) is asked of each thing it has, after those before it:

- A call begun is one an execution has (`shown` gives it a label), and it runs what the laws of calls say a call
  of its label on its values runs, with arguments of its parameters' types (`Checks.agreed`).
- A method taken as what a thread runs is begun by no call of the code.
- A call made by a call of the code gives, when it ends, a result of the type its label says.
- An operation performed inside a call of the code is one on an object of the code; a variable is made with its
  one field, and read and written there; what is read of a field is of the field's class.
- An operation on an object that only the code touches is inside a call of the code.
- Each object an event names is in the history, with the class it is named with: it was there at the start,
  or it was made.

The theorem takes these of the code and of the library (`Bridge/Generated.v` proves them of generated code):

- no function of the code and no definition of the library performs the mark of a call's end;
- a method called on a function the code wrote, taken as an object, runs the function (section 6.2);
- a method taken as what a thread runs (`Bound s on`) runs the method on the object;
- a function runs the same on what it is called with as on the list of its arguments;
- the state the run begins in has no variable.

How it is proven:

1. `Follows.calls_follow_at` gives each call the history begins its stages. `Follow.call_follows` shows that
   the call made at the moment of its beginning follows the program of its closure, as `Conforms.follows`
   says: an event of the call's own takes it to its next stage, and any other event leaves it.
2. The laws of calls (`run_method_calls`, `run_module_calls`, `run_function_calls`, `run_value_calls`,
   `run_constructor_calls`, `run_never_atomic`) follow, with what is asked of a call begun. The law of
   responses (`run_answered_once`) follows from `traced_calls_answered_once`.
3. The laws of objects are proven from what each step of the machine leaves of the heap, by an induction over
   the runs of the plain interpreter (`Threads.plain_run_ind`): an object is made where none was
   (`Sound.run_sound`, for `run_made_once`), and each read of a variable gave what the history last put there
   (`Held.run_held`, for `run_variables_hold`). `run_fields_private` follows from what is asked of an operation.

For generated code, from where a program starts (`Bridge/Generated.v`):

```coq
Theorem generated_conforms (main : sym) (c' : config (machine known of_label)) :
  no_variable_modules T = true ->
  reaches (machine known of_label) (start T known of_label main) c' ->
  s_wrong (fst (snd c')) = None ->
  asked T known (state0 T (Method main)) (snd (snd c')) = true ->
  runs T known (H T known (state0 T (Method main)) (snd (snd c'))).
```

- `known` has the functions generated for the code (the theorem's premise, not shown:
  `Naming.bodies known = Anf.bodies T u`). `of_label` is the library of `Scala/Library.v`.
- `start T known of_label main` (`Bridge/Runner.v`) is where a program starts: one thread, which calls the
  method `main` on its object and then ends, in the state `state0 T (Method main)`, with no history.
  `state0` (`Scala/Run.v`) has the first thread, started, and each object of the code with state at its place.
- `no_variable_modules T` says no object of the code with state is of a class named as a variable's is. It is
  decided by computing over the table.

The theorem does not say that a run of real code passes what is asked, nor that it does not go wrong. That is
checked run by run. `Bridge/Runner.v` has a function that takes steps of the machine one after another
(`execute`: at most `fuel` turns, the thread of each turn chosen by `order`), and proves that it takes only
steps of the machine (`execute_reaches`). The Ox client programs are run with it under four orders, and for
each run Rocq computes that every thread ended, that the first gave what the JVM gave, that the state has not
gone wrong and that the history passes `asked` (`OxRunSuite`). The runner is used for these tests only: no
theorem rests on it.

### 1.5 Steps

```coq
Inductive running :=
  | Running (t : tid) (p : program res)
  | Ended (t : tid) (r : res).

Definition thread_main : program res :=
  Perform ThreadBody (fun c => Call c (VList []) (fun r => Perform ThreadExit (fun _ => Done r))).

Definition started {X : Type} (o : op X) : X -> list running :=
  match o in op X return X -> list running with
  | ThreadStart u => fun x => match x with inr _ => [Running u thread_main] | inl _ => [] end
  | _ => fun _ => []
  end.
```

- A thread is `Running t p` (the thread `t`, with the program `p` still to run) or `Ended t r`.
- `thread_main` is what a started thread runs (`Thread.run`): it reads what it was made to run, calls it, and
  then is not alive.
- `started o x` is the threads the operation `o` starts when it gives `x`: one, for a `ThreadStart` that
  returned.

One step of one thread, with the interpreter `I`:

```coq
Definition step (e : running) (σ : states I) (e' : running) (σ' : states I) (new : list running) : Prop :=
  match e with
  | Ended _ _ => False
  | Running t p =>
      match p with
      | Done r => e' = Ended t r /\ σ' = σ /\ new = []
      | Perform o k =>
          (exists x, perform I t o σ x σ' /\ e' = Running t (k x) /\ new = started o x) \/
          runs_named t o k e' σ σ' new
      | Loop body s k => e' = Running t (unfold_loop body s k) /\ σ' = σ /\ new = []
      | Call c arg k =>
          e' = Running t (and_then (fst (call I t c arg σ)) k) /\ σ' = snd (call I t c arg σ) /\ new = []
      end
  end.
```

`step I e σ e' σ' new` says: the thread `e` in the state `σ` can take a step that leaves it as `e'`, the
state as `σ'`, and starts the threads `new`.

- `Done r`: the thread has ended with `r`. The state is as it was.
- `Perform o k`: the interpreter performs the operation, and the thread goes on with `k x`. Or the operation is
  `ExtCall 0 label args` and the interpreter has a program `p` for the label (`labelled I t label args σ =
  Some (p, σ')`): the thread goes on with `p` and then `k` (`runs_named`).
- `Loop`: one turn is unfolded.
- `Call c arg k`: the thread goes on with the program the interpreter gives for the call, then `k`.

```coq
Definition config : Type := list running * states I.

Inductive moves : config -> config -> Prop :=
  | move before e after σ e' σ' new :
      step e σ e' σ' new ->
      moves (before ++ e :: after, σ) (before ++ e' :: after ++ new, σ').

Inductive reaches : config -> config -> Prop :=
  | reaches_refl c : reaches c c
  | reaches_step c c' c'' : reaches c c' -> moves c' c'' -> reaches c c''.
```

A `config` is the threads there are and the state. `moves` is one step of one of the threads, any of them.
`reaches` is any number of such steps: a run of the machine. Outside `Jvm/Machine.v` these are written with the
interpreter, as in `reaches (plain program_of library) c c'`.

---

## 2. What a piece of code gives: outcomes

File: `Scala/Value.v`.

A piece of Scala code gives a value, or throws, or executes a `return` that is on its way out of a method:

```coq
Inductive outcome (A : Type) : Type :=
  | Ok (a : A)
  | Threw (e : exn)
  | Returning (v : val) (from : string).
```

`Returning v from` is the `return v` of the method named `from`, until it reaches the end of that method. The
program of a piece of code has the type `program (outcome val)`.

```coq
Definition ok {A : Type} (a : A) : program (outcome A) := Done (Ok a).
Definition throw {A : Type} (e : exn) : program (outcome A) := Done (Threw e).

Definition and_then_value {A B : Type} (m : program (outcome A)) (f : A -> program (outcome B))
    : program (outcome B) :=
  and_then m (fun o =>
    match o with Ok a => f a | Threw e => Done (Threw e) | Returning v from => Done (Returning v from) end).

Notation "x <~ m ;; k" := (and_then_value m (fun x => k))
  (at level 20, m at level 100, k at level 200) : meaning_scope.

Definition perform {Y : Type} (o : Machine.op code obj (exn + Y)) : program (outcome Y) :=
  Perform o (fun r => match r with inl e => Done (Threw e) | inr y => Done (Ok y) end).

Definition invoke (c : code) (arg : val) : program (outcome val) :=
  Call c arg (fun r => match r with inl e => Done (Threw e) | inr v => Done (Ok v) end).

Definition stuck {A : Type} (why : string) : program (outcome A) :=
  Perform (Chaos (outcome A) why) (fun r => Done r).
```

- `ok a` gives the value `a` and does nothing. `throw e` throws.
- `and_then_value m f`, written `x <~ m ;; k` (a notation of the scope `meaning_scope`, which the library's
  files open): run `m`; where it gave a value `x`, run `k`. An exception or a `return` passes `k` by and is the
  result. This is how an exception leaves the code after the place it was thrown at without a rule for every
  statement.
- `perform o` is one operation of the machine as a piece of code: its exception is thrown, its result (of the
  type `Y`) is the value.
- `invoke c arg` is a call of a closure, in the same way.
- `stuck why` is code this meaning does not cover: the operation `Chaos`. Nothing can be proven of a program
  that reaches it (section 7), so no code is given a meaning it does not have.

---

## 3. Code as data: atoms, operations, statements

File: `Code/Anf.v`. The compiler (in Scala, `modules/proof`) reads each method, each class initialiser, each
lambda and each argument passed by name from the TASTy and writes it as a function:

```coq
Record func := Func { f_params : list string; f_body : stmt }.
```

`f_params` are the names of the parameters, `f_body` is a statement. A function is written `Func params body`.

The statements are in A-normal form: the operands of an operation are already values, and the order of
evaluation is written out as a chain of `Bind`s. Three types say this.

**Atoms** name a value without doing anything:

```coq
Inductive atom :=
  | AVar (x : string)
  | AVal (v : val)
  | AList (vs : list atom)
  | AClosure (stub : tree) (captures : list (string * atom)) (more : bool)
  | AThunk (function : sym) (captures : list (string * atom)) (more : bool)
  | ACaptured (key : string).
```

`AVar x` is the local `x`. `AVal v` is a value written in the code (a literal). `AList` is several atoms in
order. `AClosure stub captures more` is a lambda: `stub` is its definition as TASTy holds it (a `tree`), and
`captures` are the variables it captures, each a name and the atom that gives its value; where `more` is `true`
it also captures everything the function that makes it has captured. `AThunk function captures more` is an
argument passed by name, in the same way: `function` is the name (a `sym`) of the definition that computes it.
`ACaptured key` is a variable this function captured from the place it was made at.

**Operations** act on what atoms name:

```coq
Inductive prim :=
  | PCallExtern (s : sym) (on : atom) (targs : list ty) (args : list atom)
  ...
  | PGetVar (a : atom)
  | PGetField (a : atom) (name : string)
  | PSetField (a : atom) (name : string) (b : atom)
  | PCallMethod (s : sym) (on : atom) (args : list atom)
  | PModule (cls : string)
  | PNewVar (cls : string) (a : atom)
  | PSetVar (x a : atom)
  | PApply (f : atom) (args : list atom)
  | PNew (cls : string) (captures : list (string * atom)) (more : bool) (args : list atom)
  ...
```

`PCallExtern s on targs args` calls the definition `s` from outside the code (the JDK, Scala's library) on the
object `on`, with the type arguments `targs` (each a `ty`) and the arguments `args`.
`PGetVar`, `PNewVar` and `PSetVar` read, make and write a `var`. `PGetField` and `PSetField` read and write a
field. `PCallMethod` calls a method of the code. `PModule` names a Scala `object`. `PApply` calls a function
value. `PNew cls captures more args` makes an object of the class `cls`; `captures` and `more` are the variables
the class captures, as for `AClosure`. The full list has 20 operations; the ones left out are equality, type tests,
casts, a call by the name of an overridden method, an initialiser, `return`, rethrow and match error.

**Statements**:

```coq
Inductive stmt :=
  | Return (a : atom)
  | Bind (x : string) (p next : stmt)
  | Op (p : prim)
  | If (a : atom) (yes no : stmt)
  | Unapply (n : nat) (a : atom) (names : list string) (found missed : stmt)
  | Join (x : string) (shared next : stmt)
  | Jump (x : string)
  | Abort (why : string)
  | Try (body : stmt) (handler : option (string * string * stmt)) (finalizer : option stmt)
  | While (c body : stmt).
```

| form | Scala it comes from |
|---|---|
| `Return a` | the value `a` as the result of a block |
| `Bind x p next` | `val x = p; next` |
| `Op p` | one operation |
| `If a yes no` | `if a then yes else no` |
| `Unapply n a names found missed` | a pattern with an extractor: `found` with the parts bound, else `missed` |
| `Join x shared next` | code that several branches of a `match` end in: `shared`, named `x` |
| `Jump x` | a branch that goes on with the code named `x` |
| `Abort why` | code the compiler does not read |
| `Try body handler finalizer` | `try body catch handler finally finalizer` |
| `While c body` | `while c do body` |

An example. The Scala method

```scala
def larger(a: Int, b: Int): Int = if a > b then a else b
```

is read as

```coq
Definition m_Numbers_larger_34 : func :=
  Func ["a_1"; "b_2"]
    (Bind "test_3"
       (Op (PCallExtern (Member "scala.Int" ">" "scala.Int:scala.Boolean") (AVar "a_1") [] [(AVar "b_2")]))
     (If (AVar "test_3")
        (Return (AVar "a_1"))
        (Return (AVar "b_2")))).
```

`Member owner name signature` is the name of a definition: here `>` of `scala.Int`. The comparison is one
operation, its result is bound to the local `test_3`, and the `if` branches on that local.

---

## 4. The environment

File: `Code/Anf.v`. A statement is run in an environment: what its names stand for.

```coq
Record environment := Environment {
  e_captured : scope;
  e_locals : scope;
  e_exns : list (string * exn);
  e_joins : list (string * program (outcome val)) }.
```

- `scope` is `list (string * val)`: names with their values.
- `e_captured`: the variables the function captured where it was made.
- `e_locals`: what the locals hold.
- `e_exns`: the exceptions the handlers in scope caught, for a rethrow.
- `e_joins`: the join points in scope. A join point is kept as the program of its statement.

```coq
Definition with_val (env : environment) (x : string) (v : val) : environment :=
  Environment (e_captured env) ((x, v) :: e_locals env) (e_exns env) (e_joins env).
```

`with_val env x v` is `env` with one more local: `x` holds `v`. `with_exn` and `with_join` add a caught
exception and a join point in the same way; `with_vals env names values` adds several locals.

```coq
Fixpoint eval_atom (env : environment) (a : atom) : val :=
  match a with
  | AVar x => match lookup (e_locals env) x with Some v => v | None => VUnit end
  | AVal v => v
  | AList vs => VList (map (eval_atom env) vs)
  ...
  end.

Fixpoint bound (env : environment) (a : atom) : bool :=
  match a with
  | AVar x => match lookup (e_locals env) x with Some _ => true | None => false end
  | AVal _ => true
  | AList vs => forallb (bound env) vs
  ...
  end.
```

- `eval_atom env a` is the value the atom names. `lookup scope x` is the value of the first entry named `x`.
- `bound env a` says whether every variable the atom names is in scope. `forallb` is "true of every element".
- `eval_atom` gives `VUnit` for a variable that is not in scope only so that it is a total function. No
  statement uses that value: each statement checks `bound` first and goes wrong where it is false (section 5).

---

## 5. The program a statement is

File: `Code/Anf.v`. This is the meaning of the code.

```coq
Definition statement (run : environment -> stmt -> program (outcome val)) (env : environment) (s : stmt) :
    program (outcome val) :=
  match s with
  | Return a => if bound env a then ok (eval_atom env a) else unbound
  | Bind x p next => v <~ run env p ;; run (with_val env x v) next
  | Op p => if forallb (bound env) (prim_atoms p) then exec_prim env p else unbound
  | If a yes no =>
      if negb (bound env a) then unbound else
      match eval_atom env a with
      | VBool true => run env yes
      | VBool false => run env no
      | _ => stuck "a condition that gave no truth value"
      end
  | Unapply n a names found missed =>
      if negb (bound env a) then unbound else
      parts <~ Prims.unapplied T n (eval_atom env a) ;;
      match parts with
      | Some vs =>
          if Nat.eqb (List.length vs) (List.length names) then run (with_vals env names vs) found
          else stuck "a pattern with more or fewer parts than the value"
      | None => run env missed
      end
  | Join x shared next => run (with_join env x (run env shared)) next
  | Jump x => match assoc (e_joins env) x with Some shared => shared | None => stuck "a jump to no join point" end
  | Abort why => stuck why
  | Try body handler last =>
      let tried :=
        match handler with
        | Some (thrown, caught, h) =>
            catching (run env body) (fun x v => run (with_val (with_exn env thrown x) caught v) h)
        | None => run env body
        end in
      match last with Some f => finally tried (run env f) | None => tried end
  | While c body => Loop (turn (run env c) (run env body)) tt (fun o => Done o)
  end.

Fixpoint run (env : environment) (s : stmt) : program (outcome val) := statement run env s.

Lemma run_statement (env : environment) (s : stmt) : run env s = statement run env s.
```

`statement` says what the program of a statement is, given the program of each statement inside it (its
parameter `run`). `run` is `statement` of itself. `run_statement` is the equation of `run`; the proofs take
each step of the code by it (section 10). All three are in a section with the variable `T : table`, the table of
the code's classes and members, so outside the section they are `Anf.run T env s` and `Anf.run_statement T env
s`.

The ten equations, one by one:

- **`Return a`**: the value the atom names. `unbound` is `stuck "a variable that is not in scope"`.
- **`Bind x p next`**: the program of `p`, then the program of `next` with `x` bound to the value `p` gave.
  Where `p` threw or returned, `next` does not run (`<~`, section 2).
- **`Op p`**: the program of the operation. `prim_atoms p` are the atoms the operation is on. `exec_prim env p`
  evaluates them and gives a program of machine operations, defined once for each operation in
  `Code/Prims.v`. Three of them:

  ```coq
  Definition get_var (T : table) (v : val) : program (outcome val) := Meaning.held v.

  Definition new_var (T : table) (cls : string) (v : val) : program (outcome val) :=
    r <~ perform (ObjNew cls [(var_field, v)]) ;; ok (vref cls r).

  Definition set_var (T : table) (x v : val) : program (outcome val) :=
    match x with
    | VObj (Ref _ r) => _ <~ perform (ObjMark r var_field) ;; _ <~ perform (ObjSet r var_field v) ;; ok VUnit
    | _ => stuck "an assignment to what is no variable"
    end.
  ```

  A `var` is an object with one field (`var_field` is the name `"value"`). Making it is `ObjNew`; writing it is
  a mark and a store; reading it (`Meaning.held`, of a reference to a `var`) is `perform (ObjGet r var_field)`.
- **`If a yes no`**: the branch the truth value chooses.
- **`Unapply`**: `Prims.unapplied` runs the extractor numbered `n` on the value; it gives the parts
  (`Some vs`) or no match (`None`).
- **`Join x shared next`**: `next`, in an environment where `x` names the program of `shared`. The program is
  built with the environment of the place the join point is declared at, so a join point is lexically scoped.
- **`Jump x`**: the program the environment has under `x`. `assoc` looks a name up in a list.
- **`Abort why`**: `stuck`.
- **`Try body handler last`**: `handler`, if there is one, is `(thrown, caught, h)`: `thrown` names the exception
  for a rethrow, `caught` is the handler's variable, and `h` is the handler's statement. `tried` is the body with
  its handler; `last` is the `finally` statement, if there is one. Both are built from two functions on programs:

  ```coq
  Definition catching (body : program (outcome val)) (handler : exn -> val -> program (outcome val)) :
      program (outcome val) :=
    and_then body (fun o =>
      match o with
      | Threw x => v <~ exn_val x ;; handler x v
      | _ => Done o
      end).

  Definition finally (body last : program (outcome val)) : program (outcome val) :=
    and_then body (fun o => and_then last (fun o' => match o' with Ok _ => Done o | _ => Done o' end)).
  ```

  `catching body handler`: the body; where it threw `x`, the handler, given the exception and the value the
  handler's variable is bound to (`exn_val x`: the exception as a value). `finally body last`: the body, then
  `last` however the body ended; the result is the body's outcome, unless `last` itself throws or returns.
- **`While c body`**: the machine's `Loop`, whose body is one turn:

  ```coq
  Definition turn (condition body : program (outcome val)) (_ : unit) :
      Machine.program code obj (unit + outcome val) :=
    and_then condition (fun o =>
      match o with
      | Ok (VBool true) => and_then body (fun o' => match o' with Ok _ => Done (inl tt) | _ => Done (inr o') end)
      | Ok (VBool false) => Done (inr (Ok VUnit))
      | Ok _ => and_then (stuck "a condition that gave no truth value") (fun o' => Done (inr o'))
      | _ => Done (inr o)
      end).
  ```

  The loop has no state of its own (`unit`; `tt` is its one value). A turn runs the condition. Where it gave
  `true`, the body runs, and the turn ends with `inl tt` (another turn) unless the body threw or returned.
  Where it gave `false`, the loop ends with the unit value. An exception or a `return` ends the loop with that
  outcome.

---

## 6. Functions and calls

Files: `Code/Anf.v`, `Scala/Meaning.v`, `Code/Conforms.v`.

### 6.1 A function begun

```coq
Definition entry (this : option val) (sc : scope) (params : list string) (args : list val) : environment :=
  with_vals (Environment sc (match this with Some on => [("this", on)] | None => [] end) [] []) params args.

Definition entering (run : environment -> stmt -> program (outcome val)) (this : option val) (sc : scope)
  (args : list val) (f : func) : program (outcome val) :=
  if Nat.eqb (List.length args) (List.length (f_params f))
  then run (entry this sc (f_params f) args) (f_body f)
  else stuck "a call given other than what the definition takes".

Definition enter (T : table) (this : option val) (sc : scope) (args : list val) (f : func) :
    program (outcome val) :=
  entering (run T) this sc args f.

Lemma enter_entering T this sc args f : enter T this sc args f = entering (run T) this sc args f.
```

- `entry this sc params args` is the environment a function begins in: the captured variables `sc`, the local
  `this` where the function is called on an object, and each parameter bound to its argument.
- `entering run this sc args f` is the function begun, given the program of each statement: the program of its
  body in that environment. A call with another number of arguments than parameters is `stuck`.
- `enter T this sc args f` is `entering` with `Anf.run T`. `enter_entering` is its equation.

So the program of `larger(a, b)`, called on no object and capturing nothing, is

```coq
Anf.enter T None [] [vint a; vint b] m_Numbers_larger_34
```

### 6.2 What a call runs

A method called is a closure `Method s` called with a list: the object, then the arguments. The plain
interpreter asks `program_of` for its program (section 1.4). For code, `program_of` is `Conforms.run known`:

```coq
Definition run (c : code) (arg : val) : program res :=
  match bodies known c with
  | Some p => p arg
  | None => stuck_call "a call of what the code has no function for"
  end.
```

- `known : classes` is a record of what is known of the code's classes. Its field `bodies` gives the program of
  each closure. The compiler generates it as `Anf.bodies T u`, where `u : Anf.functions` is the table of the
  code's functions (its methods, initialisers, lazy values, lambdas and thunks, each with its name).
- `Anf.bodies T u (Method s)` finds the function the object's class has for the method `s` and runs
  `Anf.enter` of it with the object as `this` (`Anf.member`, `Anf.on_object`). Where the object is a function
  the code wrote, the call runs the function (`Anf.closure`): it is the one call it is on the JVM, and an
  execution has one event for it.
- A member that the class of the object it is called on has no definition of is a call outside the code: the
  object is of a structure given no class (section 7.2). `Anf.outside_member` makes it one operation,
  `ExtCall 0` of the member's label on the object and the arguments, as a call of any other definition from
  outside is (`Outside.called`).
- `stuck_call why` is `Chaos` for a call.

A function's program ends with an `outcome`; a call gives a `res`. `leave` turns the first into the second at
the end of a method:

```coq
Definition leave (k : string) (m : program (outcome val)) : Machine.program code obj (Machine.res code obj) :=
  and_then m (fun o => match o with
    | Ok v => Done (inr v)
    | Threw x => Done (inl x)
    | Returning v from => if String.eqb from k then Done (inr v) else stuck_call "a return out of another method"
    end).
```

`k` is the method's name. A value is the call's result, an exception is thrown to the caller, and a `return` of
this method ends it with its value.

---

## 7. What is proven of a program

File: `Rules/Total.v`.

```coq
Inductive ends {A : Type} : program A -> state -> (A -> state -> Prop) -> Prop :=
  | ends_done a σ (Q : A -> state -> Prop) : Q a σ -> ends (Done a) σ Q
  | ends_perform X (o : Machine.op code obj X) (k : X -> program A) σ (Q : A -> state -> Prop) :
      (exists x σ', opstep t o σ x σ') ->
      (forall x, Machine.started o x = []) ->
      (forall x σ', opstep t o σ x σ' -> ends (k x) σ' Q) ->
      ends (Perform o k) σ Q
  | ends_loop S B (body : S -> program (S + B)) s (k : B -> program A) σ (Q : A -> state -> Prop) :
      ends (unfold_loop body s k) σ Q -> ends (Loop body s k) σ Q
  | ends_call c arg (k : res -> program A) σ (Q : A -> state -> Prop) :
      steps c = false -> ends (and_then (program_of c arg) k) σ Q -> ends (Call c arg k) σ Q
  | ends_apart ...
  | ends_named label args (k : res -> program A) p σ (Q : A -> state -> Prop) :
      library_runs label args = Some p -> ends (and_then p k) σ Q -> ends (Perform (ExtCall 0 label args) k) σ Q.
```

`ends p σ Q`: the program `p`, run by the thread `t` from the state `σ`, ends, and what it gives with the state
it leaves meets `Q`. `Q : A -> state -> Prop` is a postcondition. `t` and `program_of` are variables of the
section. It is an inductive definition, so the program ends after finitely many steps: this is total
correctness.

The machine it speaks of runs with the plain interpreter of the code and of a library:

```coq
Class library : Type :=
  library_runs : string -> list val -> option (Machine.program code obj (Machine.res code obj)).

Instance no_library : library | 100 := unnamed.
```

- A `library` gives the program of a call of a definition from outside the code, by its label and the values
  it is given, or nothing. It is a parameter of `ends`, found by Rocq where a statement names none.
- `no_library` (`unnamed` is the function that gives nothing) is what Rocq finds then: no definition from
  outside has a program, and code that calls one does not end in this sense.

- `ends_done`: a program that is done meets `Q` when its result and the state do.
- `ends_perform`: the operation can take a step, it starts no thread, and after every step it can take the
  rest of the program ends meeting `Q`. `Chaos` can give anything and leave any state that has gone wrong, so
  a program that reaches it meets no useful `Q`.
- `ends_loop`: one turn of the loop, unfolded.
- `ends_call`: the program of the closure, then the rest. (`steps` and `ends_apart` are for a thread among
  others: a call can be marked as a step that the other threads move the state before. With no others,
  `steps c` is `false` for every `c`. See `Total.interference`.)
- `ends_named`: a call of a definition from outside, named by its label: the library's program for it, then
  the rest. No operation of the machine takes a step at the place 0, so this is the only rule for such a call.

```coq
Definition finite (σ : state) : Prop :=
  exists n, forall r, n <= r -> s_th σ r = None /\ s_obj σ r = None /\ s_ext σ r = None.

Definition total {A : Type} (p : program A) (σ : state) (Q : A -> state -> Prop) : Prop :=
  finite σ -> ends p σ (fun a σ' => finite σ' /\ Q a σ').
```

- `finite σ`: the state has room: from some number on it has no thread and no object. So `ObjNew` can always
  find a free place.
- `total p σ Q`: from a state with room, `p` ends in a state with room, meeting `Q`. Every statement about a
  method that is run by one thread is a `total`.

### 7.1 A definition from outside, stated

Code calls definitions the compiler does not read: methods of the JDK and of Scala's library. For some the
meaning computes a value in place (`Scala/Library*.v`: arithmetic, comparisons, lists that do not change).
A call of any other is the one operation `ExtCall 0 label args`, and a proof passes it only by what is
stated of the library's program for the label. Two forms of statement exist (`Code/Assumed.v`): of a
function, here, and of a member of an object with state (section 7.2). The first:

```coq
Definition is_function (f : A -> R) : Prop :=
  forall t σ args a,
    cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
    exists p, library_runs label args = Some p /\
      total program_of t (others := no_others) p σ
        (fun r σ' => σ' = σ /\ exists v, r = inr v /\ read gives (s_obj σ) v = Some (f a)).
```

- `label` is the definition's label: what declares it, its name and its signature, as the tree read from the
  code names it.
- `given : params A` is the readings of the values the definition is given, in order, what it is called on
  first. A reading (`Code/Reading.v`) reads a value of the machine as a typed value: `r_int` reads an `Int`, a
  `Char`, a `Short` or a `Byte` as the number it is, `r_prop` a truth value as the proposition that it is true,
  `r_string` a text. `read_params given h args = Some a` says the values `args` are read as the tuple `a`, in
  the heap `h`. `gives` is the reading of what the definition returns.
- `cased stated_enums h` says the cases of the enums those readings read are made in `h`. With readings of
  numbers, truth values and texts there is none, and it holds of every heap.
- `others := no_others` says the library's program is run with no other thread taking a step.
- The statement: called by any thread `t`, from any state `σ`, on values read as `a`, the library has a
  program for the label, which ends, returns a value read as `f a`, and leaves the state as it was. So the
  definition is the function `f` of what it is given.

The rule a proof passes such a call by:

```coq
Lemma total_function {B} (f : A -> R) t σ args a (k : res -> program B) (Q : B -> state -> Prop) :
  is_function f -> cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
  (forall v, read gives (s_obj σ) v = Some (f a) -> total program_of t (others := no_others) (k (inr v)) σ Q) ->
  total program_of t (others := no_others) (Perform (ExtCall 0 label args) k) σ Q.
```

The code goes on, in the same state, with a value `v` read as `f a`. The tactic `alone_stated fact` applies it.

A statement is written in Scala, over real code (`frflow.dsl.compiled.source.Outside`):

```scala
val stated: List[OutsideFunction] = List(
  Outside.taken((c: Char) => Predef.charWrapper(c)),
  Outside.function((c: scala.runtime.RichChar) => c.isWhitespace)("whitespace"))
```

- The function written is one call of the definition on the function's parameters. It is only read, by a
  macro: the definition is named as the tree read from the code names it, and each value is read by its type
  (`OutsideFunction`, `frflow.core.analysis`). A value class, such as `RichChar`, is read as what it holds:
  the JVM makes no object of it.
- `Outside.function(code)(name)` states that the definition is some function of what it takes, named `name`,
  of which nothing else is said. `Outside.taken(code)` states that it returns the one value it takes.

`frflow.proof.rocq.OutsideModule` generates the Rocq from it, a class of what is stated of a library:

```coq
Class stated {lib : library} : Type := Stated {
  whitespace : Z -> Prop;
  stated_charWrapper :
    is_function (Conforms.run Code_classes) "scala.LowPriorityImplicits charWrapper scala.Char:scala.Char"
      (p_cons r_int p_nil) r_int (fun given => (fst given));
  stated_isWhitespace :
    is_function (Conforms.run Code_classes) "scala.runtime.RichChar isWhitespace :scala.Boolean"
      (p_cons r_int p_nil) r_prop (fun given => whitespace (fst given)) }.
```

- `Code_classes` is what is known of the code's classes, with its functions (section 6.2). `p_cons r p_nil` is
  the readings of one value, read by `r`.
- A proof about the code is of any library with an instance of `stated`: `Context {lib : library}
  {said : stated}`. Nothing about the two definitions is written in Rocq by hand.

`examples/scodec/rocq/Scodec/Truthy.v` is such a proof: what `Bases.Alphabets.Truthy.toIndex` of scodec-bits
gives, whose code tests `c.isWhitespace`.

What this does not do:

- It is a statement of one kind: a function that changes nothing. A definition that reads or changes an
  object from outside has no statement in this form.
- Nothing shows that the JDK or Scala's library does what is stated. A statement is an assumption.
- One such statement can hold: where the values given are read the same in every heap and each typed result
  is read of some value in every heap, as numbers, texts and truth values are, some library makes the
  definition the function `f` (`function_possible`). Nothing shows that one library has every statement a
  proof takes together.
- Rocq shows no example of code that calls such a definition: it has no program for it. Examples of such code
  are judged on the JVM, where the definition itself runs.

In a model (`FrModel`), a word is given a definition from outside:

```scala
val capitals = Declaration[String => String]("a text in capitals")

val aNameIsShownInCapitals = Node.claim("A label shows a name in capitals.")(
  forall((name: Term[String]) => labels.shown(name) === capitals(name)))

val model: FrModel = FrModel("Labels")(aNameIsShownInCapitals, labels.define(lifted[Capitals]),
  capitals.outside((s: String) => s.toUpperCase))
```

- `labels` is a structure whose class `Capitals` is read from its TASTy; its method `shown` is
  `name.toUpperCase`.
- `capitals.outside(code)` says the word `capitals` is what `String.toUpperCase` gives. The function written is
  one call of the definition on its parameters, typed as the word is. It names the definition for Rocq, and it
  is what runs for the word when an example is judged on the JVM.
- A statement that binds the word binds a library first, and takes of that library that the definition is the
  word (`Assumed.function_of`, which is `is_function` with the library written out). The obligation generated
  for the claim:

```coq
Definition aNameIsShownInCapitals_Obl_impl : Prop :=
  forall (the_library : Total.library),
  forall (labels_shown : Labelling -> string -> string), forall (capitals : string -> string),
  forall (o_labels_shown_0 : Computes.computed Code_labels_shown
            (fun state arguments => (labels_shown state (fst arguments), state))),
  forall (o_capitals_0 : Assumed.function_of Code_run the_library
            "java.lang.String toUpperCase :java.lang.String"%string
            (Computes.p_cons Reading.r_string Computes.p_nil) Reading.r_string
            (fun given => capitals (fst given))),
  aNameIsShownInCapitals_claim labels_shown capitals.
```

- `Computes.computed Code_labels_shown f` says `f` is what the method `shown` of the code read computes
  (`Code/Computes.v`), on the machine with the library bound. `Code_run` is `Conforms.run` of the model's code.
- The proof is written by hand (`modules/testing/src/test/rocq/Proofs/Labels`): the method is stepped through,
  and the call of `toUpperCase` is passed by `o_capitals_0` (`alone_stated`).
- The hypothesis is generated where each value the word takes has a reading and what it gives is a number
  (a `BigInt`, an `Int`, a `Long`, a `Char`), a text, a truth value or nothing. A result that is an object
  would have to be in the state before the call, since the definition is taken to change nothing: of such a
  result the statement could not hold. A word of any other type (one that gives a record, a list) gets no
  hypothesis, and a claim that needs it is not provable.

### 7.2 A structure given no class, stated

A structure is a trait of the developer's with a word for each member (`docs/LIFTED.md`). One given no class
(`warehouse.provided`) stands for an object whose code is not read: a library's, or one behind a remote call.
What is known of it is what the model assumes of its members.

```scala
trait Warehouse extends Mutable:
  def units: BigInt
  update def take(count: BigInt): Boolean

final class FilledShelf(warehouse: Warehouse^, var filled: BigInt) extends Shelf:
  update def fill(count: BigInt): Boolean =
    val taken = warehouse.take(count)
    if taken then filled = filled + count
    taken

val takenWhenHad = Node.assumption("The warehouse takes units out exactly when it has them.")(
  forall((count: Term[BigInt]) => warehouse.take(count).result === (count <= warehouse.units)))

val model: FrModel = FrModel("Stock")(takenWhenHad, filledWhenHad.assuming(takenWhenHad),
  warehouse.provided, shelf.define(lifted[FilledShelf](warehouse)))
```

- `FilledShelf` is read from its TASTy. `warehouse.take(count)` in it is a member called on an object whose
  class has no definition of `take`: one operation, `ExtCall 0` (section 6.2).
- An object of the structure is taken to be of the class named as the trait is, and is read as what it holds,
  with no field named:

```coq
Definition unread : Type := list (string * val).

Definition read_unread (h : heap) (v : val) : option unread :=
  match v with
  | VObj (Ref c r) =>
      match h r with
      | Some (c', vs) => if String.eqb c cls && String.eqb c' cls then Some vs else None
      | None => None
      end
  | _ => None
  end.
```

- `cls` is the class. `h r` is the object at the place `r`: its class and its fields, each a name and a value.
  `r_unread cls` is the reading made of `read_unread` (`Code/Reading.v`). In the generated modules the type
  of the structure's states is `unread`, and a word of a member is a function over it.
- What is stated of a member (`Code/Assumed.v`):

```coq
Definition is_member (cls : string) (m : unread -> A -> R * unread) : Prop :=
  forall t σ r fs args a,
    s_obj σ r = Some (cls, fs) ->
    cased stated_enums (s_obj σ) -> read_params given (s_obj σ) args = Some a ->
    exists p, library_runs label (VObj (Ref cls r) :: args) = Some p /\
      total program_of t (others := no_others) p σ
        (fun res σ' => σ' = set_obj σ r (cls, snd (m fs a)) /\
           exists v, res = inr v /\ read gives (s_obj σ') v = Some (fst (m fs a))).
```

- `label`, `given` and `gives` are as in `is_function`. `s_obj σ r = Some (cls, fs)` says the object at `r` is
  of the class and holds `fs`. `m fs a` is a pair: what the member gives, and what the object holds after.
- `set_obj σ r o` is the state `σ` with the object `o` at the place `r`. So the member changes that one object
  and nothing else.
- `member_of` is `is_member` with the library written out, as `function_of` is `is_function`.
- `total_member` is the rule for the call: the code goes on with a value read as `fst (m fs a)`, in a state
  whose heap is as it was but at `r`, where the object holds `snd (m fs a)`. In a proof, `alone_outside` turns
  the member call into the `ExtCall`, and `alone_member fact` applies the rule.

The obligation of a claim binds a library and takes `member_of` for each member word it binds. For the claim
on the shelf (lines broken here):

```coq
forall (the_library : Total.library), ...
forall (o_warehouse_take_0 : Assumed.member_of Code_run the_library
          "frflow.eval.stock.Stock$.Warehouse take scala.math.BigInt:scala.Boolean"%string
          "frflow.eval.stock.Stock$.Warehouse"%string
          (Computes.p_cons Reading.r_Z Computes.p_nil) Reading.r_prop
          (fun state given => warehouse_take state (fst given))),
forall (h_takenWhenHad : takenWhenHad_claim warehouse_take warehouse_units),
filledWhenHad_claim shelf_held shelf_fill warehouse_units filledShelf_warehouse_held.
```

- `warehouse_take : Warehouse -> Z -> Prop * Warehouse` is the word of `take`: what it gives, and the
  warehouse after. `Warehouse` is `unread`.
- `h_takenWhenHad` is the assumption of the model. The proof (`modules/testing/src/test/rocq/Proofs/Stock`)
  steps through `fill`, passes the call of `take` by `o_warehouse_take_0`, and rewrites by `h_takenWhenHad`.

That the assumptions can hold is asked once for the model:

```coq
Definition Whole_Obl_consistent_0 : Prop :=
  exists (the_library : Total.library),
  exists (warehouse_take : Warehouse -> Z -> Prop * Warehouse), exists (warehouse_units : Warehouse -> Z),
    Assumed.member_of Code_run the_library "... take ..." "...Warehouse" ... /\
    Assumed.member_of Code_run the_library "... units ..." "...Warehouse" ... /\
    takenWhenHad_claim warehouse_take warehouse_units.
```

- It says: some library, and some meaning of the two words, make the members what the words are and the
  assumption true. For this model it is proven by hand (`Proofs/Stock/Whole.v`) with a library that answers
  each call at once (`Assumed.member_answers`).

Limits:

- The state of such a structure is what its one object holds. An object it reaches is no part of it: a member
  that changes another object is not stated by this form.
- A member takes and gives numbers, texts, truth values or nothing, as an outside function does.
- An example of code that calls such a member is not run: nothing gives the JVM an object of the structure.
- The rule is for a thread with no others.

### 7.3 A member of the library written as plain Scala

A member that runs a function it is given (`foldLeft`) cannot be stated as a function of values: what it gives
depends on code. Such a member can be written as plain Scala and read as the rest of the code is. Where the
code is normalised, a method of the code then stands for the definition from outside
(`frflow.core.anf.Normalize.standing`): a call of the definition becomes a call of the method, on what the
call is made on and then its arguments.

```scala
object Models:
  def foldLeft[A, B](xs: List[A], z: B, f: (B, A) => B): B =
    var folded = z
    var rest = xs
    while rest.nonEmpty do
      folded = f(folded, rest.head)
      rest = rest.tail
    folded
```

- With `("scala.collection.LinearSeqOps", "foldLeft")` standing as `Models.foldLeft`, the code
  `xs.foldLeft(0)(f)` is normalised as `PCallMethod (Member "...Models$" "foldLeft" ...) model [xs; 0; f]`,
  where it was `PCallExtern (Member "scala.collection.LinearSeqOps" "foldLeft" ...)`. Rocq is given the code
  only: nothing in the machine changes.
- This is used by one test only (`OxRunSuite`: the client programs give in Rocq what they give on the JVM, the
  fold run as this code). A model's own code is normalised with no stand-in.

The lemmas `total_done`, `total_then`, `total_perform`, `total_loop`, `total_call` and `total_wand` (a weaker
postcondition) are the rules of `ends` for `total`.

---

## 8. Triples

Files: `Sep/Wp.v` (what a proof owns), `Sep/Total.v`, `Sep/TotalCode.v`, `Sep/TotalStatements.v`.

A statement of section 7 speaks of whole states: its `Q` takes the state. A triple speaks only of the objects it
names. It is written in a separation logic built on Iris (https://iris-project.org).
`docs/SEP-TUTORIAL.md` teaches the logic from the start; this section says what it is and lists its rules.

### 8.1 Assertions

An assertion says what a proof owns. Its type is `iProp Σ`; `Σ` is a parameter of Iris that lists the kinds of
ownership in use, the same everywhere here.

```coq
Definition obj_at `{!jvmGS code obj Σ} (r : nat) (dq : dfrac) (o : Machine.object code obj) : iProp Σ :=
  ghost_map_elem jvm_obj r dq o.

Notation "r ↦obj dq o" := (obj_at r dq o)
  (at level 20, dq custom dfrac at level 1, format "r  ↦obj dq  o") : bi_scope.
```

- `r ↦obj{dq} o` owns the share `dq` of the object `o` at the place `r`. `r ↦obj o`, with no share written, owns
  it whole. An object is its class and its fields: `(cls, fields)` (section 1.2). Who owns an object whole may
  write it; any share lets it be read.
- `ghost_map_elem` is Iris's ownership of one entry of a map, and `jvm_obj` names the map of the machine's
  objects. `` `{!jvmGS code obj Σ} `` says that this ownership is among those of `Σ`.

Assertions are put together with Iris's notation:

| notation | meaning |
|---|---|
| `P ∗ Q` | `P` and `Q`, of separate things: no object is owned by both |
| `P -∗ Q` | `Q`, once `P` is given too |
| `⌜φ⌝` | the fact `φ` of Rocq; it owns nothing |
| `∃ x, P`, `∀ x, P`, `λ x, e` | for some, for every, and `fun x => e`, as in Rocq |
| `P ⊢ Q` | from `P`, `Q`. This is a statement of Rocq; `⊢ Q` is `Q` from nothing |
| `□ P` | `P`, which owns nothing and so can be used any number of times |
| `P ==∗ Q` | given `P`, `Q` holds after what is owned is updated |

The fields of an object are a list of names and values. Four functions on it are used below (`Jvm/Machine.v`):
`field fields name` is the value under `name`, if there is one. `writer fields name` is the thread that has
marked the field as being written, if one has (section 1.3: a write is a mark, then a store).
`with_field fields name v` is the fields with `v` under `name`, and `writing name` is the name the mark is
kept under. `written fields name v` is the fields with `v` under `name` and no mark.

### 8.2 The judgment

```coq
Definition twpP {A : Type} (t : tid) (p : program A) (Φ : A → iProp Σ) : iProp Σ :=
  ∀ σ, jvm_interp σ ==∗
    ∃ Q : A → state → Prop, ⌜ends t p σ Q⌝ ∗ ∀ a σ', ⌜Q a σ'⌝ ==∗ jvm_interp σ' ∗ Φ a.
```

- `jvm_interp σ` is the logic's account of the state `σ`: it ties what the assertions say is owned to the
  objects and threads of `σ`.
- `twpP t p Φ`: from any state `σ` the logic has an account of, the program `p`, run by the thread `t`, ends
  (`ends`, section 7) in states that some `Q` describes; and from each of them the account holds again, with
  the postcondition `Φ` of the result. `Φ` takes the result and gives an assertion.
- `twpc` is `twpP` with the code's calls run by `Conforms.run known` (section 6.2). A proof file writes
  `Notation twpc := (twpP (Conforms.run known))`.

A **triple** with the precondition `P` is the entailment `P ⊢ twpc t p Φ`: from what `P` owns, `p` ends, and
`Φ` holds of what it gives. It is of total correctness. Nothing is assumed: `twpP` is a definition, and every
rule below is a lemma.

What a triple gives of the machine:

```coq
Theorem twp_total Σ `{!jvmGpreS code obj Σ} {A} (t : tid) (p : Machine.program code obj A)
    (σ : Machine.state code obj) (Q : A → Machine.state code obj → Prop) :
  s_wrong σ = None → s_ext σ 0 = None →
  (∀ `{!jvmGS code obj Σ} (objects : gmap nat (Machine.object code obj))
      (outside : gmap nat (Machine.held code obj)) (threads : gmap tid (code * tstatus)),
     (∀ r, objects !! r = s_obj σ r) → (∀ r, outside !! r = s_ext σ r) →
     (∀ u, threads !! u = status_of (s_th σ u)) →
     ⊢ ([∗ map] r ↦ o ∈ objects, r ↦obj o) -∗ ([∗ map] r ↦ h ∈ outside, r ↦ext h) -∗
       ([∗ map] u ↦ cs ∈ threads, thread_is u cs.1 cs.2) -∗
       twpP program_of t p (λ a, ∀ σ', jvm_interp σ' -∗ ⌜Q a σ'⌝)) →
  total program_of t p σ Q.
```

A proof of `twpP`, given ownership of every object (`r ↦obj o`), every object from outside (`r ↦ext h`) and
every thread (`thread_is`) of the state `σ`, gives `total` of section 7: the program ends from `σ`, and `Q`
holds of its result and the state it ends in. `gmap` is a finite map, `m !! r` its entry at `r`, and
`[∗ map] r ↦ o ∈ m, P` is `P` of every entry, joined by `∗`. `jvmGpreS` says that `Σ` has room for the logic's
ownership. The two first premises hold of every state the logic has an account of: the state has not gone
wrong, and no object from outside is at the place 0. The theorem uses no axiom.

### 8.3 The rules

**Rules of any program** (`Sep/Total.v`):

| rule | what it says |
|---|---|
| `twpP_done` | `Done a` meets `Φ` where `Φ a` holds |
| `twpP_then` | `and_then p f`: `p`, with the triple of `f a` as its postcondition |
| `twpP_wand` | a weaker postcondition |
| `twpP_frame` | what the program is not given is still owned after it |
| `twpP_loop`, `twpP_call` | one turn of a loop, unfolded; a call, as the program it runs and what follows |

The frame rule in full:

```coq
Lemma twpP_frame {A} t (p : program A) Φ R : R -∗ twpP t p Φ -∗ twpP t p (λ a, R ∗ Φ a).
```

`R` is anything the proof owns and does not give to `p`. After `p` it is still owned, beside `Φ`. This is why a
triple names only what its program touches.

**Rules of statements**, one for each form, of the program `Anf.run T env s` (written `run env s` below;
`Sep/TotalStatements.v`):

| rule | statement | premises |
|---|---|---|
| `twpc_enter` | `Anf.enter T this sc args f` | as many arguments as parameters; the triple of the body in `Anf.entry ...` |
| `twpc_return` | `Return a` | `a` is bound; `Φ` of the value |
| `twpc_bind` | `Bind x p next` | the triple of `p`, with the triple of `next` as its postcondition (below) |
| `twpc_operation` | `Op p` | the atoms are bound; the triple of `Anf.exec_prim T env p` |
| `twpc_if` | `If a yes no` | `a` names `VBool b`; the triple of the branch `b` chooses |
| `twpc_unapply` | `Unapply ...` | the triple of the extractor, with `found` or `missed` after it |
| `twpc_join` | `Join x shared next` | the triple of `next` with `x` naming the program of `shared` |
| `twpc_jump` | `Jump x` | the environment has a program under `x`; its triple |
| `twpc_try_catch`, `twpc_try_finally`, `twpc_try_catch_finally` | `Try ...` | the triple of the body; one of the handler for every exception; one of the finaliser for every outcome |
| `twpc_while` | `While condition body` | an invariant with a bound (below) |

`Abort` has no rule: nothing is proven of code with no meaning.

Two of them in full:

```coq
Definition on_value {A B} (Φv : A → iProp Σ) (Φ : outcome B → iProp Σ) (o : outcome A) : iProp Σ :=
  match o with
  | Ok a => Φv a
  | Threw e => Φ (Threw e)
  | Returning v from => Φ (Returning v from)
  end.

Lemma twpc_bind t env x p next Φ :
  twpc t (run env p) (on_value (λ v, twpc t (run (Anf.with_val env x v) next) Φ) Φ)
  ⊢ twpc t (run env (Anf.Bind x p next)) Φ.
```

`on_value Φv Φ o` is `Φv a` where the outcome `o` is a value `a`, and `Φ o` where it is an exception or a
`return`. So the postcondition of `p` is: where `p` gave a value `v`, `next` runs with `x` bound to it and
meets `Φ`; where `p` threw or returned, that outcome is the result of the whole statement, and meets `Φ`
itself.

```coq
Definition after_condition (Continue : iProp Σ) (Φ : outcome val → iProp Σ) (o : outcome val) : iProp Σ :=
  match o with
  | Ok (VBool true) => Continue
  | Ok (VBool false) => Φ (Ok VUnit)
  | Ok _ => False
  | _ => Φ o
  end.

Definition after_body (Again : iProp Σ) (Φ : outcome val → iProp Σ) (o : outcome val) : iProp Σ :=
  match o with Ok _ => Again | _ => Φ o end.

Lemma twpc_while t env condition body (Invariant Continue : nat → iProp Σ) Φ (n : nat) :
  □ (∀ n, Invariant n -∗ twpc t (run env condition) (after_condition (Continue n) Φ)) -∗
  □ (∀ n, Continue n -∗
       twpc t (run env body) (after_body (∃ m : nat, ⌜(m < n)%nat⌝ ∗ Invariant m) Φ)) -∗
  Invariant n -∗ twpc t (run env (Anf.While condition body)) Φ.
```

- `Invariant n` holds at the head of the loop; `n` bounds the turns that are left.
- `after_condition (Continue n) Φ` is what the condition must leave: `Continue n` where it gave `true`; `Φ` of
  the unit value where it gave `false` (the loop is over); `Φ` of its own outcome where it threw or returned.
- `after_body Again Φ` is what the body must leave: `Again` where it gave a value, and the rule takes for
  `Again` the invariant at a smaller bound `m < n`; `Φ` of its own outcome where it threw or returned.
- The two premises are under `□`: each is used once for every turn.
- Because the bound gets smaller at every turn, the loop ends.

**Rules of the machine's operations** (`Sep/Total.v`), each proven from what the machine says the operation
does (`opstep`, section 1.3). Those section 9 uses:

| rule | operation | what it says |
|---|---|---|
| `twp_obj_new` | `ObjNew cls fields` | gives a place `r`, and `r ↦obj (cls, fields)`, owned whole |
| `twp_obj_get` | `ObjGet r name` | given a share of the object whose field `name` holds `v` unmarked: gives `v`, and the share back |
| `twp_obj_mark` | `ObjMark r name` | given the object whole, the field unmarked: the object with the field marked by this thread |
| `twp_obj_set` | `ObjSet r name v` | given the object whole, the field marked by this thread or unmarked: the object with `v` in the field and no mark |

```coq
Lemma twp_obj_get t r name dq cls fields v Φ :
  field fields name = Some v → writer fields name = None →
  r ↦obj{dq} (cls, fields) -∗ (r ↦obj{dq} (cls, fields) -∗ Φ (inr v)) -∗
  twpp t (Perform (ObjGet r name) Done) Φ.
```

`twpp` is `twpP`. The rule takes the share, and what must hold after the read: given the share back, `Φ` of
the value read (`inr v`: the operation answered with a value and no exception).

**Tactics** (`Sep/TotalCode.v`). A proof goes through a function as it runs, with four tactics:

| tactic | what it does |
|---|---|
| `twpc_steps` | computes the program of the code as far as the operation it runs first (section 10) |
| `twpc_op` | computes that operation to the machine operations it is made of |
| `twpc_var` | turns the read of a `var` into the read of its field: `Perform (ObjGet r "value") ...` |
| `twpc_perform` | splits off the machine operation the program begins with, for that operation's rule |

---

## 9. Two proofs with triples

File: `modules/project/src/test/resources/rocq/Ends.v`, checked by `SepLogicSuite`. The file fixes the
context once:

```coq
Context `{!jvmGS code obj Σ}.
Context (T : table) (known : classes).
Notation twpc := (twpP (Conforms.run known)).
```

`T` is the table of the code's classes and `known` what is known of them. The thread `t` is an argument of
each lemma.

### 9.1 Code that only computes

```scala
def larger(a: Int, b: Int): Int = if a > b then a else b
```

```coq
Lemma larger_is_max t (a b : Z) :
  ⊢ twpc t (Anf.enter T None [] [vint a; vint b] m_Numbers_larger_34) (λ o, ⌜o = Ok (vint (Z.max a b))⌝).
```

Owning nothing (`⊢`), the program of `larger(a, b)` ends, and its outcome `o` is the value `Z.max a b`. `Z` is
Rocq's type of whole numbers.

```coq
Proof.
  iStartProof.
  twpc_steps. twpc_op.
  destruct (a >? b)%Z eqn:Hgt.
  - twpc_steps. iApply twpP_done. iPureIntro.
    apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
  - twpc_steps. iApply twpP_done. iPureIntro.
    rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
Qed.
```

Line by line:

1. `iStartProof` begins a proof of an assertion. Iris's tactics begin with `i`; `iApply` uses a lemma or a
   hypothesis whose conclusion is the goal, and `iPureIntro` turns a goal `⌜φ⌝` into the goal `φ` of Rocq.
2. `twpc_steps. twpc_op.`: the function begins, and its first operation, the comparison `a_1 > b_2`, is
   computed. The program now branches on `a >? b`, the comparison of `Z` as a `bool`.
3. `destruct ... eqn:Hgt` takes the two cases and keeps which one it is as the hypothesis `Hgt`.
4. In each case `twpc_steps` computes the branch to `Done (Ok (vint a))` or `Done (Ok (vint b))`, and
   `twpP_done` ends it: what is left is that this value is `Z.max a b`. The rest is Rocq's library about `Z`:
   `Z.gtb_lt` and `Z.ltb_ge` turn a comparison that is a `bool` into the statement `b < a` or `a <= b`,
   `Z.gtb_ltb` writes `a >? b` as `b <? a`, `Z.max_l` and `Z.max_r` say which argument `Z.max` is, and `lia`
   decides the arithmetic.

### 9.2 A loop

```scala
def countUp(n: Int): Int =
  var i = 0
  while i < n do i = i + 1
  i
```

read as

```coq
Definition m_Numbers_countUp_35 : func :=
  Func ["n_1"]
    (Bind "i_2"
       (Op (PNewVar "<var>:scala.Int" (AVal (vint (0)%Z))))
     (Bind "_"
        (While
           (Bind "on_3"
              (Op (PGetVar (AVar "i_2")))
            (Op (PCallExtern (Member "scala.Int" "<" "scala.Int:scala.Boolean") (AVar "on_3") [] [(AVar "n_1")])))
           (Bind "value_5"
              (Bind "on_4"
                 (Op (PGetVar (AVar "i_2")))
               (Op (PCallExtern (Member "scala.Int" "+" "scala.Int:scala.Int") (AVar "on_4") [] [(AVal (vint (1)%Z))])))
            (Op (PSetVar (AVar "i_2") (AVar "value_5")))))
      (Op (PGetVar (AVar "i_2"))))).
```

```coq
Lemma countUp_ends t (n : Z) :
  (0 <= n < 2147483648)%Z →
  ⊢ twpc t (Anf.enter T None [] [vint n] m_Numbers_countUp_35) (λ o, ⌜o = Ok (vint n)⌝).
```

For `n` from 0 in the range of `Int`, the program of `countUp(n)` ends and gives `n`. The triple says both.

The `var` is an object of the class `"<var>:scala.Int"` with the field `value`. That the object at the place
`ri` is that variable and holds `i`, owned whole, is the assertion

```coq
ri ↦obj ("<var>:scala.Int", [("value", vint i)])
```

The proof, as far as the head of the loop:

```coq
Proof.
  intros Hn. iStartProof.
  (* var i = 0: an object with one field, owned *)
  twpc_steps. twpc_op.
  twpc_perform. iApply twp_obj_new. iIntros (ri) "Hi". cbn [and_then].
  (* to the head of the loop, and what holds there: the turns left are `n - i` *)
  twpc_steps.
  iAssert (∃ i : Z, ⌜(0 <= i <= n)%Z⌝ ∗ ri ↦obj ("<var>:scala.Int", [("value", vint i)]))%I
    with "[Hi]" as (i) "[%Hi Hi]".
  { iExists 0%Z. iFrame "Hi". iPureIntro. lia. }
  remember (Z.to_nat (n - i)) as left eqn:Hleft.
  iInduction left as [left] "IH" using lt_wf_ind forall (i Hi Hleft).
```

- `var i = 0` is the operation `PNewVar`, computed to `Perform (ObjNew ...) ...`. `twp_obj_new` gives a place
  `ri` and the ownership of the new object; `iIntros (ri) "Hi"` names them. (`cbn [and_then]` tidies the
  program that is left.)
- `iAssert` states what holds at the head of the loop, at every turn: the variable holds some `i` from 0 to
  `n`. It holds now with `i` being 0.
- The turns left are `n - i` (`Z.to_nat` turns a whole number into a natural number). `iInduction ... using
  lt_wf_ind` is induction on that number: the hypothesis `"IH"` says the loop ends from any head with fewer
  turns left. This is where the proof says that the loop ends; the rule `twpc_while` packages the same
  induction.

One turn:

```coq
  (* a turn of the loop; the test: i < n *)
  iApply twpc_turn.
  twpc_steps. twpc_op. twpc_var.
  twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
  twpc_steps. twpc_op.
  destruct (i <? n)%Z eqn:Hlt.
  - (* the body: i = i + 1, then the head again, with one turn fewer left *)
    twpc_steps. twpc_op. twpc_var.
    twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
    twpc_steps. twpc_op.
    apply Z.ltb_lt in Hlt. rewrite (wrap_small (i + 1)); [| lia].
    twpc_steps. twpc_op.
    twpc_perform. iApply (twp_obj_mark with "Hi"); [done |]. iIntros "Hi". cbn [and_then].
    twpc_perform. iApply (twp_obj_set with "Hi"); [done |]. iIntros "Hi". cbn [and_then].
    iApply ("IH" $! (Z.to_nat (n - (i + 1))) with "[%] [%] [%] Hi"); [lia | lia | done].
  - (* the loop is left: i is read and returned *)
    apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia.
    twpc_steps. twpc_op. twpc_var.
    twpc_perform. iApply (twp_obj_get with "Hi"); [done | done |]. iIntros "Hi". cbn [and_then].
    iApply twpP_done. done.
Qed.
```

1. `twpc_turn` unfolds one turn of the loop: the condition, then the body or the exit.
2. The condition reads the variable: `twpc_var` turns the read into `ObjGet`, `twp_obj_get` takes the object
   `"Hi"` and gives it back, and its two premises (the field holds `vint i`, and is unmarked) are `done`. The
   comparison `i < n` is computed, and the two cases of `i <? n` follow.
3. In the body, `i + 1` on `Int` wraps around at 32 bits (`wrap 32 (i + 1)`); `wrap_small` says that a number
   from 0 in the range of `Int` is itself. The write of the variable is a mark (`twp_obj_mark`), then a store
   (`twp_obj_set`).
4. The body is done, and the program is at the head of the loop again. `"IH"` applies: the variable holds
   `i + 1`, and `n - (i + 1)` turns are left, fewer than before. The three `[%]` are its three facts, which
   `lia` and `done` prove.
5. Where the condition gave `false`, `i` is `n`. The variable is read, and its value is the result.

The whole proof is 32 lines.

---

## 10. How a step of the code is checked

File: `Rules/Walk.v`. This section is about the proofs' machinery; nothing in it changes the meaning.

A goal about code holds a program such as `Anf.run T env (Bind x p next)`. To go on, a proof needs the program
this is: the program of `p`, then the rest. The tactic `anf_step` (which `twpc_steps`, `wpc_steps` and
`alone_steps` call) replaces the program in the goal by the program computed as far as the operation it runs
first.

Rocq checks a whole proof again when it ends (`Qed`). If a step only claimed "this program computes to that
one", Rocq would have to find the computation itself at `Qed`, and it finds it by unfolding `Anf.run` wherever
it stands. Where a `match` waits on a value that is not known, Rocq goes into every branch and runs the code
there too. On code with many branches this does not finish.

So a step is a proof, not a claim. It has two parts:

1. **What is computed before a statement begins** (an operation that returned, a `match` on a value that is
   now known) unfolds neither `Anf.run` nor `Anf.enter`. This part is left to Rocq.
2. **A statement begun** is one use of a lemma. The program in the goal that begins with a statement,
   `Anf.run T env s`, is rewritten with `Anf.run_statement` (section 5):

   ```
   Anf.run T env s = Anf.statement T (Anf.run T) env s
   ```

   and one that begins with a function, `Anf.enter T this sc args f`, with `Anf.enter_entering` (section 6).
   The right side is written out for the form of statement `s` is; the statements inside it stay as
   `Anf.run T env' s'`, not begun. When Rocq checks the proof it follows the rewrite: it compares the right side
   of the lemma with what the tactic wrote out, and both name the statements inside by `Anf.run`, so neither is
   unfolded.

One declaration supports this:

```coq
Strategy 1 [run enter].
```

It tells Rocq that, where it compares two programs, it should unfold `Anf.run` and `Anf.enter` after everything
else. What they are compared with is most often the same term, and unfolding other names first finds that out.

The names in `Walk.v`: `anf_head_by` computes part 1; `anf_statement` and `anf_entered` write out the right
side of the two lemmas for one statement or function; `anf_begin_by` rewrites the goal with the lemma;
`anf_step_by` puts the two parts together, a statement at a time, until the program begins with an operation;
`anf_step` and `anf_whole_step` are its two uses (the operation left as the code names it, or unfolded to the
machine's operations).

---

## 11. Calls, several threads, and the rules without ownership

### 11.1 A call, by the triple of the function it runs

`Code/Entry.v` says what program a call of the code is, as an equation between programs. For a method:

```coq
Lemma enter_method (s : sym) (on : val) (args : list val) cls d b :
  class_of_object on = Some cls -> Meaning.captured on = ok [] ->
  match on with VCode _ => False | _ => True end ->
  impl T cls s = Some d -> Anf.fn_method u (def_sym d) = Some b ->
  Conforms.run known (Method s) (VList (on :: args))
  = and_then (Anf.enter T (Some on) [] args b) (left (key (def_sym d))).
```

The call of the method `s` on the object `on`, of the class `cls`, is the function `b` that the class has for
`s` (`impl`, `Anf.fn_method`), begun on `on` with the arguments (`Anf.enter`, section 6.1), followed by
`left k`: how a call ends (`leave`, section 6.2), where `k` is the method's name. `u` is the code's functions.
The file has the same equation for a function value (`enter_function`), an initialiser (`enter_init`) and an
argument passed by name (`enter_thunk`). Every rule for a call is proven from these equations.

A function's triple is stated once, of its call, and used wherever the function is called
(`Sep/TotalCode.v`):

```coq
Lemma twpc_called_by {A} t (c : code) arg (k : Machine.res code obj → program A) (P : iProp Σ) Ψ Φ :
  (P ⊢ twpc t (Conforms.run known c arg) Ψ) →
  P -∗ (∀ r, Ψ r -∗ twpc t (k r) Φ) -∗ twpc t (Call c arg k) Φ.
```

The first premise is the triple of the call: from `P`, the call of `c` with `arg` gives a result that meets
`Ψ`. The caller gives `P`, and proves what follows the call (`k r`) from `Ψ r`. What the caller owns and does
not give is still owned after the call, by the frame rule. Two proofs use it:

- `examples/scodec`: the loop of `ByteVector.View.foreach` of scodec-bits calls two objects it knows only by
  their triples, and ends having given a function each byte of a view.
- `Transfer.v`, beside `Ends.v`: `Bank.transfer` is proven from the triples of the two methods it calls, with
  the rule of the same name for the judgment of section 11.2 (`wpc_called_by`, `Sep/Calls.v`).

### 11.2 Several threads: the partial judgment

Files: `Sep/Wp.v`, `Sep/Rules.v`, `Sep/Code.v`, `Sep/Statements.v`, `Sep/Adequacy.v`.

`twpc` is of one thread alone. For code that shares objects between threads the logic has a second judgment,
with the same assertions:

```
wpc t p E Φ
```

`wpc t p E Φ`: the thread `t` may run the program `p`, and if `p` ends, what it gives meets the postcondition
`Φ`. (`E` is Iris's mask of invariants; it is `⊤`, all of them, in every statement here.) An invariant is an
assertion several threads share: each may use what it owns for one step, and must leave it holding.

Two differences from `twpc`:

- It is of partial correctness: it says nothing of whether `p` ends. Its rule for a loop, `wpc_while`, asks
  for an invariant and no bound.
- `Sep/Adequacy.v` proves what a proof in it gives of the machine with all its threads: in every run, nothing
  goes wrong (`jvm_adequacy`), and so no run has a data race on a field (`jvm_race_free`).

Its rules have the names of section 8.3 without the `t`: `wpc_bind`, `wpc_while`, `wpc_called_by` for
statements and calls (`Sep/Statements.v`, `Sep/Calls.v`); `wp_obj_get`, `wp_obj_new`, `wp_obj_mark`,
`wp_obj_set` and the thread operations (`Sep/Rules.v`); the tactics `wpc_steps`, `wpc_op`, `wpc_var` and
`wpc_perform` (`Sep/Code.v`). `docs/SEP-TUTORIAL.md` goes through proofs in it.

A proof in `twpc` cannot be used inside a proof in `wpc`: the two judgments share assertions, not proofs.

### 11.3 The rules without ownership

Files: `Rules/AloneRules.v`, `Rules/Alone.v`. The proofs of the examples `payments` and `links` use them.

These rules are stated of `total` (section 7) directly, over whole states, with no assertions of ownership.
A goal is a `total` of a program from a state `σ`, and each rule takes a fact about `σ`:

| name | kind | what it does |
|---|---|---|
| `alone_steps` | tactic | computes the program of the code as far as the operation it runs first (section 10) |
| `alone_op` | tactic | computes that operation, followed by something, to the machine operations it is made of |
| `alone_last` | tactic | the same for a function's last operation, which nothing follows |
| `alone_var` | tactic | turns the read of a `var` into the read of its field: `Perform (ObjGet r "value") ...` |
| `alone_read` | lemma | `ObjGet r name` gives `v`, where the state has the object at `r` and its field `name` holds `v` unmarked |
| `alone_new` | lemma | `ObjNew cls fields`: for every free place `r`, the rest runs from `set_obj σ r (cls, fields)` |
| `alone_mark` | lemma | `ObjMark r name`: the rest runs from the state with the field marked by this thread |
| `alone_set` | lemma | `ObjSet r name v`: the rest runs from the state with `v` in the field and no mark |
| `total_done` | lemma | `Done a` meets `Q` where `Q a σ` holds |

They have no frame rule: a proof about one object says what holds of the state as a whole, and a statement
about a function it calls must say what the function leaves unchanged. Both rule sets end in the same `total`:
a triple of section 8 gives it by `twp_total`.

---

## 12. The files, by layer

All under `modules/proof/rocq/FrFlow`. The directories are layers, in this order: a file imports files of its
own directory and of the directories before it. There are two exceptions, both in `Code/`: `Computes.v` rests on
`Rules/Total.v` and `Rules/Among.v`, and the three `Witness*.v` files rest on `Rules/Walk.v`.

**`Jvm/` — the machine.** Nothing here knows Scala.

| file | contents |
|---|---|
| `Prog.v` | programs: `prog`, `and_then`, `unfold_loop` |
| `Machine.v` | values, threads, the state, the operations and what each may do (`opstep`), the interpreter record, the plain interpreter, a thread's step, runs |
| `Tracing.v` | events, a history, and the tracing interpreter made of any interpreter |
| `Same.v` | the machine with a tracing interpreter and the machine with the interpreter it was made of have the same runs |
| `Laws.v` | a law of every history of a tracing interpreter: each call is begun once, and ends at most once, after it began |
| `Follows.v` | a second law: what each call does itself is the steps of the program the call runs |
| `Threads.v` | under the plain interpreter no two threads are the same thread; the second law of the plain interpreter |
| `Races.v` | a data race as the machine finds it |

**`Scala/` — Scala's values and library on the machine.**

| file | contents |
|---|---|
| `Tree.v`, `Equal.v`, `Program.v`, `Table.v` | TASTy trees, the definitions of some code, and the table that finds a class's members |
| `Value.v` | `code`, `obj`, `outcome`, `ok`, `and_then_value`, `perform`, `stuck` |
| `Meaning.v` | what operations do to Scala's values: fields, `lazy val`, equality, `leave` |
| `Jdk.v` | what is assumed of the JDK's classes, as protocols |
| `LibraryData.v`, `LibraryCollections.v`, `LibraryJdk.v`, `LibraryValues.v`, `Library.v` | the meaning of each definition of Scala's library and the JDK that code may call |
| `Run.v` | the machine's steps as a function, for running code in Rocq |

**`Code/` — code as statements, and what an execution of it is.**

| file | contents |
|---|---|
| `Anf.v` | atoms, operations, statements, the environment, `run`, `enter`, the functions of some code |
| `Prims.v` | what each operation of a statement does |
| `Outside.v`, `Classes.v` | calls of what is outside the code; what the code's classes have, by computing |
| `Naming.v`, `Conforms.v` | an execution (a history of events) and the laws that make it one of the code |
| `Reading.v`, `ReadingFacts.v`, `ReadingEnums.v`, `ReadingTactics.v` | a machine value read as a typed value of a model |
| `Computes.v` | a method of the code computes a function of a model |
| `Assumed.v` | what is stated of a definition from outside: it is a function of what it is given (section 7.1), or a member of an object that is not read (section 7.2) |
| `Entry.v` | the program a call of the code is, as an equation (section 11.1) |
| `UnmarkedLibrary.v`, `Unmarked.v` | no program of the library or of generated code performs a call-end mark (section 1.4) |
| `WitnessWritten.v`, `WitnessGoes.v`, `Witness.v` | an execution written out, shown to be one of the code |

**`Rules/` — proof rules over the programs.**

| file | contents |
|---|---|
| `Total.v` | `ends`, `total`, and a thread among others (`interference`) |
| `AloneRules.v`, `Alone.v` | a rule for each machine operation and each kind of call, over whole states; the tactics that apply them (section 11.3) |
| `Among.v` | a call among other threads' steps |
| `Functions.v`, `Collections.v` | rules of the library's functions that are given functions |
| `WalkBasics.v`, `WalkCalls.v`, `Walk.v` | facts about executions; the step of the code (section 10) |
| `Meets.v`, `Logic.v` | what holds at every event of a call (safety), and its tactics |
| `Live.v` | what a call does in time (liveness) |
| `Rest.v`, `Sequential.v` | the execution in which nothing happens; one import for sequential proofs |

**`Sep/` — the separation logic.** `Wp.v` (what is owned, section 8.1); `Total.v`, `TotalCode.v`,
`TotalStatements.v` (the total judgment, section 8); `Calls.v` (section 11.1); `Lang.v`, `Rules.v`, `Code.v`,
`Statements.v`, `Adequacy.v` (the partial judgment, section 11.2).

**`Bridge/` — a run of the machine is an execution of the code.**

| file | what it has |
|---|---|
| `Names.v` | the references a history gives to its values, and the naming they are |
| `Checks.v` | what the laws of calls say a call of a label on its values runs (`agreed`), as a check |
| `Events.v` | a history of the machine written as the events of an execution, one at each place |
| `Asked.v` | what is asked of a history (`asked`) |
| `Objects.v`, `Sound.v`, `Held.v` | what every history has of objects and of variables, from the machine's steps |
| `Follow.v` | each call follows its program (`call_follows`), and the ten laws of the history |
| `Conformance.v`, `Generated.v` | `machine_conforms`, and `generated_conforms` for generated code |
| `Runner.v` | steps of the machine taken one after another (`execute`), to run programs in tests |

`Base.v` is what generated files are written with. `Executions.v` is generated from a model's vocabulary.

---

## 13. What the meaning does not cover

- **Code the compiler does not read** is `Abort`, which is `Chaos`. A proof cannot pass through it; it is not
  wrong, it is missing.
- **A definition from outside with no meaning in `Scala/Library*.v`** is a call named by its label, which
  takes no step unless the library a proof is given has a program for it. A proof passes it only by what is
  stated of that library (section 7.1). A member called on an object whose class does not define it is such a
  call (section 7.2).
- **A variable out of scope, a jump to no join point, a condition that is no truth value, a call with the wrong
  number of arguments** are `stuck` too. Code the Scala compiler accepted does none of these; the checks are
  there so that `run` is defined on every statement, also one the compiler would never produce.
- **`Int` arithmetic wraps** (`wrap 32`), as on the JVM. A proof that wants `i + 1` to be the number `i + 1`
  shows the number is in range (section 9.2).
- **A triple of section 8 is of one thread.** Code that shares objects between threads is proven with `wpc`
  (section 11.2), which says nothing of whether the code ends, or with the rules of a thread among others
  (`Rules/Among.v`).
- **The rules of section 11.3 have no frame rule.** A proof with them says what holds of the state as a whole.
- **Scala's collections** have a meaning only as a list, a vector, a set or a map that do not change
  (`Scala/LibraryCollections.v`), and a member of any other collection is `stuck`. 22 programs compare the
  entries with the JVM (`OxRunSuite`); they do not cover every entry. Known to be false of the JVM: a set or a
  map made with the same element or key twice keeps both; `apply` of a set gives the element at a place;
  `List(1, 2) == Vector(1, 2)` is false; `head`, `tail` and `foreach` of a set or a map follow the order it
  was built in.
- **A `val` of an object from outside** is one named value, read without an event (`Outside.named_only`). On the
  JVM the read is a call of a getter. Two such `val`s that hold the same object compare unequal here.
- **What the JDK does** is assumed, class by class, in `Scala/Jdk.v`. Nothing is proven of the JDK itself.
