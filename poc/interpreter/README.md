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

Everything below is in the Rocq files of this directory. Each compiles, none has an `Admitted` proof, and the only
axiom used is functional extensionality (two functions that give the same result for every argument are equal).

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

## 1. Programs

A value is nothing, a whole number, a truth value, the place of a memory cell, or a thread. A thread is known by a
number (`tid`).

```coq
Inductive val := VUnit | VInt (n : Z) | VBool (b : bool) | VRef (r : nat) | VThread (t : tid).
```

An operation is one thing code asks of the machine. Its type says what it gives back: `op nat` gives a number.

```coq
Inductive op : Type -> Type :=
  | NewCell (v : val) : op nat                       (* a cell made, holding v: gives its place *)
  | ReadCell (r : nat) : op val                      (* what the cell at r holds *)
  | WriteCell (r : nat) (v : val) : op unit          (* the cell at r made to hold v *)
  | Spawn (f : string) (args : list val) : op tid    (* a thread started, to call f: gives the thread *)
  | CallEnded (f : string) (v : val) : op unit       (* a mark: a call of f ended and gave v *)
  | Wrong (X : Type) (why : string) : op X.          (* code with no meaning: it has no step *)
```

`CallEnded` is not written by code. An interpreter may put it into a program (section 3).

A program that ends with a value of type `A`:

```coq
Inductive prog (A : Type) : Type :=
  | Done (a : A)
  | Perform (X : Type) (o : op X) (k : X -> prog A)
  | Loop (S B : Type) (body : S -> prog (S + B)) (s : S) (k : B -> prog A)
  | Call (f : string) (args : list val) (k : val -> prog A).
```

- `Done a` has ended, with `a`.
- `Perform o k` performs the operation `o`, then goes on as `k x`, where `x` is what `o` gave.
- `Loop body s k` runs `body s`. If that gives `inl s'`, the loop runs again from `s'`. If it gives `inr b`, the
  loop is over and the program goes on as `k b`.
- `Call f args k` calls the function named `f`, then goes on as `k v`, where `v` is what the call gave. The program
  holds only the name: it does not hold the function's code.

`and_then p f` is `p` followed by `f a`, where `a` is what `p` ended with. `unfold_loop body s k` is one turn of a
loop: `body s`, then the loop again or `k`.

## 2. A small language

The language is in A-normal form: every argument is a name or a literal (an `atom`), and every computation is given
a name by a `Let` before it is used. So the order in which things happen is written in the term.

```coq
Inductive atom := Var (x : string) | Lit (v : val).
Inductive prim := Add | Less.

Inductive bound :=                       (* what a Let names *)
  | Prim (p : prim) (a b : atom)
  | Make (a : atom) | Read (a : atom) | Write (a b : atom)
  | CallOf (f : string) (args : list atom)
  | SpawnOf (f : string) (args : list atom).

Inductive term :=
  | Ret (a : atom)
  | Let (x : string) (b : bound) (rest : term)
  | If (a : atom) (yes no : term)
  | While (condition body rest : term).
```

A function is the names of its parameters and a term, its body. The code is a table of functions by name
(`code := string -> option function`).

`denote e t` is the program the term `t` is, where `e` gives the values of the names in scope. `body_of C f args` is
the program a call of `f` runs: the body of `f` in the table `C`, with the parameters bound to `args`.

The function `deposit` of the examples:

```coq
Definition deposit : function := {|
  params := ["account"; "amount"];
  body :=
    Let "old" (Read (Var "account"))
   (Let "new" (Prim Add (Var "old") (Var "amount"))
   (Let "written" (Write (Var "account") (Var "new"))
   (Ret (Var "new")))) |}.
```

Called with the cell `r` and the amount `a`, it is this program (Rocq's own output, shortened where the value read
is not a whole number):

```coq
Perform (ReadCell r) (fun x =>
  (* x is VInt n *) Perform (WriteCell r (VInt (n + a))) (fun _ => Done (VInt (n + a))))
```

A call is not replaced by the function called. `twice`, which calls `deposit` two times, is the program

```coq
Call "deposit" [VRef r; VInt a] (fun _ => Call "deposit" [VRef r; VInt a] (fun v => Done v))
```

## 3. Interpreters

```coq
Record interpreter := {
  state : Type;
  perform : forall X : Type, tid -> op X -> state -> option (X * state);
  call : tid -> string -> list val -> state -> prog val * state }.
```

- `state` is what the interpreter keeps between steps.
- `perform t o σ` is what the operation `o`, performed by the thread `t` in the state `σ`, gives, with the state
  after it. `None` means the operation has no step there (a read of a cell that was never made).
- `call t f args σ` is the program a call of `f` by the thread `t` runs, with the state once the call has begun.

### The plain interpreter

Its state is a `heap`: the list of the cells, and a count of the threads started so far. `do_op o h` is what the
operation `o` does to the heap `h`; for the mark `CallEnded` it changes nothing.

```coq
Definition plain (C : code) : interpreter := {|
  state := heap;
  perform := fun X _ o h => do_op o h;
  call := fun _ f args h => (body_of C f args, h) |}.
```

### The tracing interpreter

An `event` is one thing a thread did: `Made r v`, `WasRead r v`, `Written r v`, `Spawned f args u`, `Began f args`
(a call begun), `Ended f v` (a call ended, with what it gave). A `history` is a list of events in the order they
happened, each with the thread that did it. `seen t o x` is the one-event history of the operation `o` by the thread
`t`, which gave `x`.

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
`I` it does nothing. The plain interpreter meets it.

```coq
Definition skips_marks (I : interpreter) : Prop :=
  forall t f v σ, perform I t (CallEnded f v) σ = Some (tt, σ).
```

## 4. The machine

A thread is running what is left of its program, or has finished with a value.

```coq
Inductive thread := Running (t : tid) (p : prog val) | Finished (t : tid) (v : val).
```

`step I e σ` is one step of the thread `e` in the state `σ` under the interpreter `I`: the thread after it, the
state after it, and the threads it started. `started o x` is the thread a `Spawn` starts, and no thread for any
other operation.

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

A `config` is the threads there are and the state. `moves I c c'` says the machine goes from `c` to `c'` by one
step of one of its threads, whichever. `reaches I c c'` says it goes from `c` to `c'` in any number of such steps.

There is one machine. The interpreter is its parameter.

## 5. Proving what a program ends with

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

There is one rule for each form of program, so a proof follows the code. Proven from them, for every interpreter:

- `ends_then`: if `p` ends meeting `R`, and from every value and state that meet `R` the program `f a` ends meeting
  `Q`, then `and_then p f` ends meeting `Q`.
- `ends_call_then`: the same for a call and what follows it. This is how a statement proven of a function is used
  where the function is called.
- `ends_wand`: what a program ends with meets everything that follows from `Q`.

What `ends` means on the machine:

```coq
Theorem ends_only I t p σ Q :
  ends I t p σ Q -> forall u v σ', reaches I ([Running t p], σ) ([Finished u v], σ') -> Q v σ'.

Theorem ends_reaches I t p σ Q :
  ends I t p σ Q -> exists v σ', reaches I ([Running t p], σ) ([Finished t v], σ') /\ Q v σ'.
```

Every run that finishes meets `Q`, and a run that finishes exists.

Under a tracing interpreter the state is a pair, and `Q` may speak of the history. Two rules say what a step adds
to it. They are proven from the rules above; they are not new rules of `ends`.

```coq
Lemma ends_perform_traced I t o k σ past x σ' Q :
  perform I t o σ = Some (x, σ') -> started o x = [] ->
  ends (tracing I) t (k x) (σ', past ++ seen t o x) Q ->
  ends (tracing I) t (Perform o k) (σ, past) Q.

Lemma ends_call_traced I t f args k σ past p σ' Q :
  skips_marks I ->
  call I t f args σ = (p, σ') ->
  ends (tracing I) t p (σ', past ++ [(t, Began f args)])
    (fun v s => ends (tracing I) t (k v) (fst s, snd s ++ [(t, Ended f v)]) Q) ->
  ends (tracing I) t (Call f args k) (σ, past) Q.
```

The second reads: the beginning of the call is added to the history, the function's program runs, the end of the
call is added with what it gave, and then the rest of the caller runs.

## 6. Traced runs and plain runs are the same runs

`marked pT p` says that the program `pT` is the program `p` with marks put in. A traced thread *matches* a plain
one (`related_thread`) when both are the same thread and the traced one runs the plain one's program with marks put
in, or both have finished with the same value. A traced machine matches a plain one (`related cT c`) when their
threads match one by one and the traced state is the plain state with a history.

For any interpreter `I` that meets `skips_marks`, and any number of threads:

```coq
Theorem traced_run_is_run I (Skips : skips_marks I) cT cT' c :
  related cT c -> reaches (tracing I) cT cT' -> exists c', reaches I c c' /\ related cT' c'.

Theorem run_has_trace I (Skips : skips_marks I) c c' cT :
  related cT c -> reaches I c c' -> exists cT', reaches (tracing I) cT cT' /\ related cT' c'.
```

The first: whatever the traced machine does, the plain machine does, once the history and the marks are left out.
So a statement proven of every plain run holds of every traced run. The second: whatever the plain machine does,
the traced machine does, and has a history of it. So a history is a history of a run of the plain machine, and not
of some other machine.

The proofs are by one step: a step of a traced thread is a mark (the plain thread does not move) or the same step
of the plain thread (`traced_step`); a step of a plain thread is the same step of the traced thread, after the
marks the traced thread has first (`past_marks`).

For one thread that starts from an empty history, the two theorems give:

```coq
Corollary traced_result_is_plain_result I (Skips : skips_marks I) t p σ v s :
  reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], s) ->
  reaches I ([Running t p], σ) ([Finished t v], fst s).

Corollary plain_result_has_trace I (Skips : skips_marks I) t p σ σ' v :
  reaches I ([Running t p], σ) ([Finished t v], σ') ->
  exists past, reaches (tracing I) ([Running t p], (σ, [])) ([Finished t v], (σ', past)).
```

## 7. Examples

The code is three functions in the table `bank`: `deposit` (section 2); `twice`, which calls `deposit` two times;
`count`, a loop that calls `deposit` with 1 until the account holds a limit. `holds h r v` says the cell at `r` of
the heap `h` holds `v`. `wrote h r v` is the heap `h` after `v` is written to the cell at `r`.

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

A proof under the plain interpreter:

```coq
Lemma deposit_adds t r n a h :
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

The same function under the tracing interpreter. The proof has the same steps, with the tracing rules:

```coq
Definition deposit_events t r n a : history :=
  [ (t, Began "deposit" [VRef r; VInt a]);
    (t, WasRead r (VInt n));
    (t, Written r (VInt (n + a)));
    (t, Ended "deposit" (VInt (n + a))) ].

Lemma deposit_trace t r n a h past :
  holds h r (VInt n) ->
  ends (tracing (plain bank)) t (Call "deposit" [VRef r; VInt a] Done) (h, past)
    (fun v s => v = VInt (n + a) /\ s = (wrote h r (VInt (n + a)), past ++ deposit_events t r n a)).
```

`twice_trace` is proven from `deposit_trace`, used two times through `ends_call_then`; it does not look inside
`deposit`. Its history is

```coq
past ++ [(t, Began "twice" [VRef r; VInt a])]
     ++ deposit_events t r n a
     ++ deposit_events t r (n + a) a
     ++ [(t, Ended "twice" (VInt (n + a + a)))]
```

`twice_adds_when_traced` uses no proof made under the tracing interpreter. It takes `twice_adds`, proven under the
plain interpreter, and section 6:

```coq
Theorem twice_adds_when_traced t r n a h v s :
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
