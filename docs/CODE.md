# Code in the prover: statements and their programs

## 1. Scope

This document specifies the form in which compiled Scala is given to Rocq for a model whose statements are
about an execution of code ([EXECUTIONS.md](EXECUTIONS.md)), and what that form means. The Ox model
(`examples/ox`) is the model that uses it.

- Sections 2 to 6 specify the data and the program a statement is.
- Section 7 specifies what the operations do, and where that differs from the JVM.
- Section 8 specifies the machine that runs threads, and how a data race is detected.
- Sections 9 and 10 describe the connection to executions and the proof rules.
- Sections 11 to 13 list the generated files, the tests and the limits.
- Section 14 lists work that is designed and not implemented, or implemented in part.

[SEMANTICS.md](SEMANTICS.md) explains the same definitions from the start, each with its Rocq text, and the
rules for proving a triple of a statement.

A class given as a structure's code (`lifted[Class]`, [LIFTED.md](LIFTED.md)) is read into the same form and
given the same meaning: a claim on one of its members is a statement about what the member's method
computes (section 10). LIFTED.md specifies that use.

## 2. Terms

| Term | Definition |
|---|---|
| tree | A TASTy file as the tree the compiler typed (`FrFlow/Scala/Tree.v`). Nothing is chosen or dropped where it is read. |
| table | The classes, members and inheritance that the trees define (`FrFlow/Scala/Table.v`, `build`). |
| function | One callable piece of the code after normalisation: a method, the initialiser of a class, a member that is a `lazy val`, a lambda or local `def`, or an argument passed by name. Its parameters and a statement (`Anf.func`). |
| atom | A local by its name, a value, a list of atoms, a function value, a by-name argument, or a captured variable (`Anf.atom`). An atom is evaluated without running an operation. |
| operation | One thing the machine is asked to do, on atoms: a field read or written, an object made, a call, a comparison, a type test (`Anf.prim`). |
| statement | The code of a function's body, as data (`Anf.stmt`). A function is its parameters and its body (`Anf.func`). |
| captured scope | The variables a function value, a by-name argument or an object of a local class holds, as a list of pairs of a key and a value. |
| environment | The captured variables, the locals, the exceptions caught and the join points in scope, at one point of a function (`Anf.environment`). |
| program | A tree of machine operations (`FrFlow/Jvm/Prog.v`): it returns, runs one operation and continues, loops, or calls a closure. |

## 3. Pipeline

```
TASTy of the code, unchanged
  -> trees                     frflow.dsl.compiled.source          Code/<file>.v
  -> functions in A-normal form  frflow.core.anf.Normalize         Code/Functions.v
  -> table and class facts     computed in Rocq from the trees     Code.v
```

The normalisation reads the trees as data. It does not use the Scala compiler interface.

It is written in final style (Carette, Kiselyov and Shan, 2009). It builds no data type of its own: for each
tree it calls the operations of the interface `Anf[A, S]` (`A`: what an atom is, `S`: what a statement is), and
its result is the code for every implementation of that interface (`Code`). The implementations:

| Interpreter | An atom is | A statement is | Gives |
|---|---|---|---|
| `RocqAnf` (`frflow.proof.rocq`) | its Rocq text | its lines | `Code/Functions.v` |
| `Closures` | the closure definitions in it | those in it, in order | the definitions Rocq is given once, under a name |
| `OutsideCalls` | whether it is a thunk | the calls outside the code in it | `Code_outside` (section 12, test 3) |

`Closures` and `OutsideCalls` are two instances of one interpreter that gathers (`Gathered`).

The following is decided when the code is read:

| Decided when the code is read | Left to the statement's program |
|---|---|
| what a name refers to: a local value, a variable of a captured scope, a field, a method, an object, a definition from outside | the value read |
| which arguments a method of the code takes by name | evaluation of the argument |
| the order of evaluation of receiver and arguments | the operations |
| the cases of a `match` and what each binds | which case takes the value |
| the fields a constructor assigns, and the order of parents and member initialisers | the writes |
| the class of an object made by `new` | the object |

The following is not decided when the code is read, and is what an operation does (section 7): equality of
values, type tests, the method an object's class has for a call, whether a definition from outside takes an
argument by name, and every operation on objects, variables and threads.

A function the normalisation cannot read is listed with the reason (`Normalized.refused`) and is left out. A
call of it may do anything (section 6).

## 4. Statements

Statements are in let-normal form (A-normal form; monadic normal form): the operands of an operation are atoms,
and the order of evaluation is the order of `Bind`. The names are those of the literature.

| Form | Meaning | Name from |
|---|---|---|
| `Return a` | the value of `a` | the unit of a monad |
| `Bind x p next` | run `p`; with its result as `x`, run `next` | the bind of a monad |
| `Op p` | the operation `p` | an operation of an effect |
| `If a yes no` | `yes` if `a` is true, `no` if it is false | |
| `Unapply n a names found missed` | take the result `a` of an extractor apart into `n` parts; `found` with the parts as `names`, or `missed` | Scala's `unapply` |
| `Join x shared next`, `Jump x` | `shared` under the name `x`; `Jump x` in `next` runs it, with the locals of the place `x` was declared at (the cases of a `match` that share a body) | join points |
| `Try body handler finalizer` | `try`, with what handles an exception and what runs last | |
| `While c body` | `while` | |
| `Abort why` | code with no meaning here: anything may happen | Dijkstra's `abort` |

Atoms: `AVar` (a local), `AVal` (a value), `AList`, `AClosure` (a function value with the variables it
captures), `AThunk` (a by-name argument), `ACaptured` (a captured variable).

`a && b` is `If a b false` and `a || b` is `If a true b`: the right side is evaluated in place, only where
the left side does not decide (JLS 15.23, 15.24). An argument passed by name, to a method of the code or to a
definition from outside, is an `AThunk`.

Operations (`Anf.prim`), by group:

| Group | Operations |
|---|---|
| calls | `PCallMethod` (a method of the code), `PCallExtern` (a definition from outside), `PCallOverride` (a member declared outside that an object of the code may override, or hold as a value), `PApply` (a function value), `PNew`, `PInit` |
| comparisons, types | `PEq`, `PNe`, `PRefEq` (`eq`), `PInstanceOf` (also a type pattern), `PCast` |
| fields, variables | `PGetField`, `PSetField`, `PNewVar`, `PGetVar`, `PSetVar`, `PModule` (an `object`) |
| control | `PReturnFrom` (Scala's `return`, with the method it leaves), `PRethrow`, `PMatchError` |

Example, from `ox.internal.ThreadHerd`:

```scala
private def assertOnOwnerThread(): Unit =
  val current = Thread.currentThread()
  if current ne herdOwner then throw new IllegalStateException("...")
```

```coq
Definition m_ThreadHerd_assertOnOwnerThread_86 : func :=
  Func []
    (Bind "current_2"
       (Bind "on_1"
          (Op (PCallExtern (Member "java.lang" "Thread" "") (AVal VUnit) [] []))
        (Op (PCallExtern (Member "java.lang.Thread$" "currentThread" ":java.lang.Thread") (AVar "on_1") [] [])))
     (Bind "test_4"
        (Bind "arg_3"
           (Op (PGetField (AVar "this") "herdOwner"))
         (Op (PNe (AVar "current_2") (AVar "arg_3"))))
      (If (AVar "test_4")
         (Bind "arg_5"
            (Op (PCallExtern (Member "java.lang.IllegalStateException" "<init>" "...") (AVal VUnit) []
                   [(AVal (vstr "..."))]))
          (Op (PCallExtern (Member "<special-ops>" "throw" "java.lang.Throwable:scala.Nothing") (AVal VUnit) []
                 [(AVar "arg_5")])))
         (Return (AVal VUnit))))).
```

## 5. The program of a statement

`Anf.run : table -> environment -> stmt -> program (outcome val)` (`FrFlow/Code/Anf.v`) gives the program a
statement is, in an environment. It is one recursive function with one equation per form of statement:

| Statement | Its program |
|---|---|
| `Return a` | returns the value of the atom `a` |
| `Bind x p next` | the program of `p`; if it gives a value, the program of `next` with `x` bound to that value; an exception or a `return` is the result |
| `Op p` | the program of the operation, on the values of its operands (`Anf.exec_prim`, `Prims.v`) |
| `If a yes no` | the program of `yes` or of `no`, by the truth value of `a` |
| `Unapply n a names found missed` | the test of the pattern; the program of `found` with the parts bound, or of `missed` |
| `Join x shared next` | the program of `next`, with `x` bound to the program of `shared` |
| `Jump x` | the program `x` is bound to |
| `Try body handler last` | the program of `body`; an exception it throws goes to `handler` (`Anf.catching`); `last` runs however the rest ended (`Anf.finally`) |
| `While c body` | the machine's loop (`Loop`) of one turn (`Anf.turn`): `c`, then `body` if `c` gave `true` |
| `Abort why` | `stuck why` |

Rules:

1. An equation does not inspect a statement inside the one it is for. `Anf.statement` is the equations with
   the recursive call as a parameter; `Anf.run` is its fixed point (`Anf.run_statement`).
2. A result is a value, an exception, or a `return` with the method it leaves (`outcome`). Only `Bind`, `Try`
   and `While` look at a result that is not a value.
3. An environment is extended, never changed: `next` of a `Bind` runs in the environment of the `Bind` with one
   more local. A local is therefore in scope where the code binds it and nowhere else, and the program of a
   `while` loop's turn is the same at every turn.
4. A statement that needs what it does not have aborts: it runs `stuck`, which is the operation `Chaos`. That
   is a condition that is no truth value, a jump to no join point, or an atom that names a variable out of
   scope (`Anf.bound`). No lookup has a default.
5. A function begins with its parameters bound to the arguments (`Anf.enter`). A call given another number of
   arguments aborts.

The machine (section 8) runs the program among the programs of other threads.

## 6. Calls

A call is the program operation `Call c arg`, where `c` is a closure:

| Closure | What it runs (`Anf.bodies`) |
|---|---|
| `Method s`, on an object and arguments | `Anf.member`: the statement of the definition that the object's class has for `s` (`Table.impl`: the nearest definition that is `s` or overrides it). A member that is a value is read; one that is a `lazy val` is computed by its statement the first time. A function value used as an object with one method is applied: the call runs the function. |
| `Bound s on` | the same, with no arguments: what a thread made from an object runs |
| `Init cls`, on an object and arguments | the statement of the initialiser of `cls` |
| `Fn d sc []` | the lambda's function, with the captured scope `sc` |
| `Thunk (Ident u) sc` | the thunk's function, with the captured scope `sc` |

Closures. `d` is the lambda's definition with the name of its function in the place of its body. That name is
the class the lambda is written in together with the lambda's local name; a local
name is unique within a file, and a class is in one file.

A function begins in the environment `Anf.entry` builds: the object as the local `this`, the captured scope as
the captured variables, and the parameters bound to the arguments. A method and an initialiser read the
captured scope of their object first (`Prims.captured`); only an object of a class written inside a method has
one.

A member declared outside the files read (a trait's, a JDK interface's) and called on a value is
`PCallOverride` where some class of the files has a method for it or holds a value under its name, and
`PCallExtern` otherwise. `Prims.call_override` decides at the call, by the object: a method of the object's
class that is the member or overrides it is called (`Table.impl`); with no argument, a value the class holds
under the member's name is read (`Prims.val_member`: a `val` implements a member without parameters, SLS 5.1.4);
on any other value the call is one outside the code.

A call of a closure the code has no statement for runs `Chaos`: any event may follow. A proof passes such a
call only where it shows the call is not reached, and a run of the machine stops at it and says why.

## 7. Operations

What an operation does is a program of machine operations (`FrFlow/Code/Prims.v`, over the definitions of
`FrFlow/Scala/Meaning.v`).

- Values are not typed: unit, a truth value, a number, a text, a thread, a list, data of a class of Scala's
  library (an option, a tuple, an `Either`), a closure, an exception, or an object of a class of the code,
  which is a place in the heap with its class (`FrFlow/Scala/Value.v`).
- An object of a class of the code is made by `ObjNew`. A field read is one machine operation (`ObjGet`). A
  field write is specified in section 8. A `var` of a method is an object with one field.
- A `lazy val` is evaluated by the first thread that reads it; a thread that reads it meanwhile waits. Of a
  member, an interrupt ends the wait with `InterruptedException`; of one written in a method, it does not. If
  the evaluation throws, the next read evaluates again. This is what Scala 3.10 does on JDK 21
  (`examples/ox/probe/LazyProbe.scala`).
- A type test asks whether the class of the value inherits from the class named, by the table for a class of
  the code and by `LibraryData.supers` for a class from outside. A type alias is read with the type it names.
- A definition from outside the code (the JDK, Scala's library) does what `FrFlow/Scala/Library.v` and the files
  it exports say of it, by its owner, name and signature (`Outside.outside`). A method of the JDK with state is
  the operation of its contract (`FrFlow/Scala/Jdk.v`), and nothing more is assumed of it. A definition with no
  entry is `stuck`.
- In a model's executions, a call of the JDK is one operation named by the definition called
  (`FrFlow/Code/Outside.v`); what it gives is said by the model's assumptions.

Differences from the JVM:

| Subject | Here | JVM |
|---|---|---|
| initialisation of a Scala `object` with state | by the first thread, before the program starts | when the object is first used |
| a text built from values (`s"..."`, `toString`) | an unknown text, equal to nothing | the text |
| an exception of the JDK | its class only | message, stack, suppressed exceptions |
| numbers | `Int` and `Long` wrap; no floating point | as specified |
| `sleep` | one step, which an interrupt ends | waits |
| `nanoTime` | a number that does not decrease | the clock |

The first difference is observable only if an initialiser does more than make objects. Those of the five files
the Ox model reads do not.

## 8. Machine and data races

The machine (`FrFlow/Jvm/Machine.v`) holds the threads, each with its program, and the heap. A step is one
operation of one thread. `FrFlow/Scala/Run.v` gives each operation one thing it does and an order of turns, so
that a program can be run.

The JVM runs a program as an interleaving of its threads' steps only if no such interleaving has a data race
(JLS 17.4.5). The machine therefore does not make a plain write one step:

1. A write of a field that is not `@volatile`, of a `var` of a method, or of an array element is two
   operations: the thread marks the field as being written (`ObjMark`), then stores the value (`ObjSet`),
   which removes the mark.
2. A read or a write of a marked field goes wrong.
3. A volatile field is written in one step. So is what a `lazy val` or a class initialiser guards.

Argued and not proven: two accesses that the JLS calls a race can be brought to overlap in some run of the
machine, so that no overlap in any run means no race in the sense of the JLS.

## 9. Executions

An execution is a history of events ([EXECUTIONS.md](EXECUTIONS.md)). `Conforms.runs T known history` says the
history is an execution of the code with table `T` and class facts `known`, where `known` holds `Anf.bodies T
functions` (`FrFlow/Code/Conforms.v`). Every statement of a model about the code takes it as a hypothesis.

1. `Conforms.run known c arg` is the program `Anf.bodies` gives for `c`, or `Chaos` where it gives none.
2. A function value is the code's (`written`) if the code has a statement for it.
3. The laws of `conforms` say what each call of the code runs (a method, a method of an object alone of its
   class, a function, a constructor, a member that is a value), that an object is made once and a call
   answered once, what a variable touched by one thread holds, and that only calls of the code touch the
   objects of the code (`fields_private`, 9.1).
4. The machine (`FrFlow/Jvm/Machine.v`) with the plain interpreter records the calls an execution has
   (`FrFlow/Jvm/Tracing.v`, `FrFlow/Bridge/Sound.v`), and its history is written as the events of an execution,
   one at each place (`FrFlow/Bridge/Events.v`). `generated_conforms` (`FrFlow/Bridge/Generated.v`) proves that
   the history of every run of generated code that has not gone wrong and passes what is asked of it
   (`FrFlow/Bridge/Asked.v`) satisfies `Conforms.runs`: for any table and any order of the threads' steps. The
   proof uses the axioms `classic`, `constructive_definite_description` and `functional_extensionality_dep`.
5. What is asked of a history is computed from it. A run is checked by running it (`FrFlow/Bridge/Runner.v`) and
   computing the check; the theorem is not about the runner.

### 9.1 What only the code touches

`fields_private`: an event that makes, reads, marks, writes or enters an object is direct in a call of the code
(`of_code`) where the object's class is private: a class of the code that is no object alone of its class, or
the place of a variable (`private_b`).

| Term | Definition |
|---|---|
| call of the code (`of_code i`) | The event at `i` is a call that a law gives the program of: a method on an object whose class has it, a function the code wrote, the constructor of a class of the code, a member that is a value of its class. Or it is a call by the label of a method that an object alone of its class, with no state, has. |

Basis: the JVM gives access to a private field only to the class that declares it (JVMS 5.4.4), and Scala
compiles each field as private, with methods to read and write it. A variable captured by a function is a
private reference of the code written where it is declared.

1. What is asked of a history has the rule at each operation and at each call of a closure
   (`Asked.op_inside`, `Checks.coded`). `machine_conforms` proves the rule of every run whose history passes.
2. A call of a method declared in a trait, on a Scala `object`, does not name the object. The label then does
   not say whether the call is on an object of the code. Such a call counts as a call of the code if some
   object alone of its class in the code has the method. The rule therefore does not exclude that code outside
   the model, called by such a label, touches a private object.
3. Not covered: reflection; a `var` of a class of the code assigned by code that is not read (the call that
   writes it is not one a law gives the program of); the fields of an object alone of its class.


## 10. Proof rules

A proof about a function goes through its operations with the rules of `FrFlow/Rules/Meets.v` (what holds at each event
of a call) and `FrFlow/Rules/Live.v` (what a call does in time).

1. The program of the function is computed as far as the operation it runs first (`Walk.anf_step_by`, used by
   `meets_head` and `leads_head`). A local bound, the operands of an operation evaluated and a branch on a
   known value are part of that computation: no rule is applied for them.
2. The proof states what holds at each operation the function runs, with one rule per kind of operation
   (`meets_read`, `meets_op`, `meets_called`, `meets_method`, `meets_function`, `meets_done`).
3. A `while` loop is taken by `meets_while`: the invariant is stated over the moments of the execution.
4. A model's witness, an execution written out, is shown to be one of the code with the tactics of
   `FrFlow/Code/Witness.v`.

A proof about a method called by one thread, alone, from a state where its object and arguments are read as
typed values uses the rules of total correctness instead (`FrFlow/Rules/Total.v`: every run from the state ends,
and ends in the postcondition): `AloneRules.v` (one rule per kind of operation), `Alone.v` (the tactics that
apply them), `Collections.v` (the list operations that take a function) and `Sequential.v`, which exports them.
A call made among other callers is a run in which the others move before each of its steps
(`FrFlow/Rules/Among.v`); the same rules hold of it, with what is relied on of the others and guaranteed of each
step (`Total.interference`). What such a proof establishes of a method, and how a claim of a model is stated
over it, is in [LIFTED.md](LIFTED.md), "A claim proven of the code as it runs" and "A call among other callers".

## 11. Generated files

| File | Content |
|---|---|
| `Code/<file>.v` | the tree of one TASTy file |
| `Code/Functions.v` | one definition of type `func` per function; the table `Code_functions`; the list `Code_outside` and the lemma `Code_outside_agrees` (section 12, test 3) |
| `Code.v` | `Code_table`, `Code_classes` and `Code_runs history` |

## 12. Tests

| Code | Functions | Not normalised |
|---|---|---|
| the five files of Ox the Ox model reads | 99 | 0 |
| Ox 1.1.0, 116 files | 2929 | 3 methods that make a `lazy val` inside a method |

1. Proofs. The 121 proof files of the Ox model compile against the statements and their programs, each
   within the memory limit of the check (4000 MB).
2. Comparison with the JVM (`OxRunSuite`). The whole of Ox and 25 client programs are normalised.
   The machine of section 9 runs each client program under four orders of thread turns. Rocq proves by
   computation that each run ends and gives the number the same method gave on the JVM. Of the 25 programs,
   18 use Ox's operators and 7 observe a law of containment or cancellation. No run stops at a check of
   section 9 or at a data race.
3. Definitions from outside. The normalisation decides how each argument of a call from outside is given from a
   table of the library members that take an argument by name. `Code_outside` lists each definition from
   outside that the code calls with what the normalisation found. `Code_outside_agrees` proves by computation
   that the library says the same of each.
4. Trees (`OxSourceSuite`). Every tree of Ox's TASTy is read once: the count of each form equals the count of
   the compiler's own traversal (116 files, 38939 trees). Rocq checks that the trees are closed and that Ox
   takes 513 definitions from outside.
5. Printer (`AnfPrintSuite`), stored output for sample classes and the two counts above (`AnfSuite`).

## 13. Limits

- The normalisation is tested and not proven. There is no semantics of the trees in Rocq to
  compare it with.
- Test 2 covers the functions that the 25 client programs reach, under four orders, with the JDK doing one of the
  things its contracts allow.
- The comparison runs are over the whole of Ox. The Ox model's statements are over the five files it reads,
  with the rest of Ox as what is outside. No run has been made with that division.
- That what a model assumes of the JDK holds of the JDK is read against its documentation and code
  (`examples/ox/JDK.md`), not derived.
- The trees remain the source of the table and of the analyses of `FrFlow/Scala/Program.v` (what a definition
  reaches, what the code takes from outside). No definition gives the body of a method in a tree a meaning.

## 14. Designed; implemented in part

### 14.1 Absence of data races, from the code

Present state. The Ox model proves three statements of the form "no thread reads, marks or writes X while
another thread is writing it" (`noRaceOnAHerdsVals`, `noRaceOnAScopesVals`, `noRaceOnClosingsVariables`). The
proofs rest on five assumptions that are specific to Ox and are justified by reading Ox's code:

| Assumption | Content |
|---|---|
| `aHerdsValsAreAssignedWhereItIsMade`, `aScopesValsAreAssignedWhereItIsMade` | a `val` is written only by the thread that makes the object, inside the call that makes it |
| `aHerdsValsAreReadByItsCode` | a `val` of a herd is read only by a method of the herd called on it, or by the function `startThread` hands its factory |
| `aScopesValsAreReadOnceItIsConstructed` | a `val` of a scope is read only after its constructor has returned it |
| `closingKeepsItsVariableToItself` | a variable that `closing` makes is touched only by the thread that called `closing` |

Target. Each assumption is replaced by a rule of the JVM that holds for every class, and a statement about
Ox's code that is computed from the statements of its functions.

| Rule of the JVM, for every class | Source |
|---|---|
| R1. A `val` is written only inside the constructor of its class, by the thread that makes the object. | JVMS 6.5 `putfield`; 4.10.2.4 |
| R2. A field of a class is read and written only by code written in that class. A local variable is read and written only by the method that declares it and the functions written in that method. | JVMS 5.4.4; Scala compiles every field as private and a captured variable as a private reference |
| R3. A function value exists only after the code that writes it has evaluated it, and holds the variables that code had. | no reference is forged |

| Statement about the code, per function | Obtained by |
|---|---|
| S1. The fields a function reads and writes, and on which object: the object it was called on, or one it made. | computation on the function's statement |
| S2. The values a function hands to other code: arguments, results, values written to fields. | computation on the function's statement |

Open points:

1. Statements of a model are over the history of events, in which a function of the code is an opaque value.
   R2 and R3 need the naming of values that conformance quantifies existentially.
2. R2 is in `conforms` in a coarser form (9.1): only calls of the code touch the objects of the code. Which
   function of the code touches which field follows from the statements (S1). R3 is not in `conforms`.
3. A call that reaches `stuck` may make any event. S1 and S2 hold of a function only together with a proof that
   the function does not reach `stuck` for inputs of the types conformance gives.
4. The computation of S1 and S2 needs one proof that it is sound: the program of the statement reads, writes
   and hands on only what was computed.

### 14.2 A separation logic over the programs of statements

Implemented (`FrFlow/Sep`, checked by `SepLogicSuite`; needs Iris, `bin/setup-iris.sh`):

| File | Content |
|---|---|
| `Lang.v` | The machine's threads as a language of Iris. One step is `Machine.step`. |
| `Wp.v` | What the logic owns of the machine's state: each object of the code, each object from outside, each thread. `wpP t p E Φ`: the thread `t` running the program `p` does not go wrong, and if `p` ends with `a` then `Φ a` holds. |
| `Rules.v` | One rule per operation of the machine, proven from what the machine says the operation does. |
| `Code.v` | The rules for a statement: a turn of a `while` loop (`wpc_turn`), a call of the code (`wpc_call`). The tactics that go through a statement: `wpc_steps`, `wpc_op`, `wpc_var`, `wpc_perform`. |
| `Statements.v` | One rule per form of statement: `wpc_enter`, `wpc_return`, `wpc_bind`, `wpc_operation`, `wpc_if`, `wpc_unapply`, `wpc_join`, `wpc_jump`, `wpc_try_catch`, `wpc_try_finally`, `wpc_try_catch_finally`, `wpc_while`. |
| `Adequacy.v` | `jvm_adequacy`: if the logic proves the first thread of a program, no run of the machine from its start goes wrong. `jvm_race_free`: and no such run has a data race (section 8). Both are proven without axioms. |

The logic is over runs of the machine of section 8. It is not connected to executions:

1. A model's statements are about every history that satisfies `Conforms.runs`. The runs of the machine are
   some of those histories (`machine_conforms`), not all: conformance leaves open what a call from outside the
   code gives and what code outside the model's files does. A property the logic proves of every run of the
   machine is therefore not a property of every execution.
2. For the logic to prove a statement of a model, it has to be over a semantics whose runs include every
   execution: the calls of the code as threads, and one more thread that makes any event conformance allows
   of what is outside. Ownership of a field in that semantics needs the rules R2 and R3 of 14.1 in `conforms`,
   since without them conformance lets any actor write any field.
3. Four proofs of statements read from code are written in the logic, as tests of the rules, over the sample
   classes: a field write (`Deposit.v`), and code that computes, a field read and a loop (`Tutorial.v`, both in
   `modules/project/src/test/resources/rocq/`). [SEP-TUTORIAL.md](SEP-TUTORIAL.md) explains how such a claim
   and its proof are written. No proof about Ox is written in the logic.

Order of work: R3 in `conforms` with the proof in `machine_conforms` (R2 is done, 9.1); the semantics of
point 2 above and the proof that every execution is one of its runs; the logic instantiated over it; the three
race statements of 14.1 proven in it.

### 14.3 Declarations without trees

The table is computed from the trees. Class and member declarations emitted as data beside the statements
would remove the trees from the generated files and from the type of closures.
