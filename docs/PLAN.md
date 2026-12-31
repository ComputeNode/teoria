# Plan: scaling FrFlow to larger code

This plan follows from proving statements about code of scodec-bits and cats-kernel, and from reading 16 library
jars (58,098 functions) with the front end. It lists the steps agreed or proposed since, in the order to take
them. Each step says what changes, where, and when it is done. A step marked *not checked* rests on something
that was not tried.

Terms used below:

- **outside definition**: a class, object, method or value that the code calls and FrFlow did not read.
- **statement**: what is said of a definition (what a call of it returns, how it changes state). A proof that
  uses a definition uses only its statement.
- **total**: the code ends, and its result is right. **Partial**: if the code ends, its result is right.

## What was found

| # | finding | measured |
|---|---|---|
| 1 | The library of outside definitions is written by hand in Rocq, and two of its defaults make false statements provable. | `sumTwice`: JVM 6, proven 12. `sameFirst`: JVM false, proven true. |
| 2 | A function has no statement that a caller can use: no rule for a call, no frame. | A loop over a view needed 3 extra hypotheses and 10 lines per write. |
| 3 | A pattern with alternatives doubles the code per alternative. | 12 alternatives: 12,286 statements. |
| 4 | The table of classes is built by one computation. | cats-kernel: 11.4 GB. |
| 5 | Stepping through a function costs time quadratic in its length. | 90 statements: 42 s. |

## Part A. Pattern alternatives (finding 3)

**A1. One join point per alternative.** `NormalizePatterns.alternatives` names "try the remaining alternatives"
once and jumps to it.

- Status: done (commit `c34c2dc`).
- Measured: 12 alternatives give 37 statements (before: 12,286).

## Part B. Outside definitions: nothing has a meaning by default (finding 1)

Every outside definition is in one of four states:

| state | what gives the meaning | for what |
|---|---|---|
| primitive | a function in Rocq | arithmetic and comparison on `Int`, `Long`, `Char`, `Boolean`; arrays; `throw`; identity; building and taking apart `::`, `Some`, tuples |
| read | its code, from TASTy | Scala libraries the code depends on |
| stated | a statement written in Scala | the JDK, the Scala library |
| unknown | nothing: a call of it is stuck | everything else |

**B1. An unknown member is stuck.** In `Code/Outside.v`, a name with no signature becomes a module value only
when the tree says it is an object or a package. Today any such name does, so `t._1` on a 5-tuple is read as an
object named `scala.Tuple5._1`.

- Needs: the front end records whether a name is an object, a `val` or a method. For the Scala library this is
  read from its TASTy (*not checked*: reading that jar failed on one form of type; only symbols are needed).
- Done when: the statement about `sameFirst` is no longer provable, and the tests pass.
- Status: applied, in a narrower form. The front end writes `object`, `package` or `value` in the place of a
  signature (`SourceSyms`); `value` is a `val` of an object. `Outside.named_only` accepts only those three, so
  a `val` of a class from outside, and a `var`, are read by a call: `t._1` is no object.
- Open: a `val` of an object from outside is still read as one named value, without an event. On the JVM the
  read is a call of a getter. The model of Ox's threads reads three such `val`s of Ox that it does not read
  the code of (`ox.internal.currentScope`, `ox.oxThreadFactory`, `ErrorModeSupervisorResult.Success`). Read as
  calls they are events, and nine proofs of that model then fail, among them those of the two claims that list
  the calls a function makes (`theWalkUpCallsFour`, `theTreeCheckCallsFour`). Whether those two claims still
  hold as stated was not checked. Two such `val`s that hold the same object also compare unequal here.

**B2. Collections by exact class.** In `Scala/Library.v`, `is_collection` matches the prefix
`scala.collection`, so an `Iterator` is read as an immutable list. Replace the prefix with the list of classes
the table is true of.

- Done when: the statement "`sumTwice` gives 12" is no longer provable.
- Status: applied, in another form. `is_collection` keeps the prefix; a collection is made only by the objects
  `LibraryValues.makes` lists (a list, a vector, a set, a map that do not change), so `Iterator(...)` makes
  nothing and a member called on it is stuck. `sumTwice` itself is not in the repository and was not run again.

**B3. Tuples of every arity.** Generate what `LibraryValues.product` writes by hand for 2 to 4.

- Status: applied, for 2 to 22 parts (`tuple_arity`, `tuple_part`).

**B4. Test every entry of the library against the JVM.** One small Scala function per entry, run on the JVM,
compared with what the model computes, as `OxRunSuite` does for Ox.

- Done when: every entry of `Library.pure` has a test, and a wrong entry fails it.
- Status: started. 22 programs (`OxLibraryClients`: `clients/Values.scala`, `clients/Collections.scala`) are
  run as the Ox client programs are and compared with the JVM. They do not cover every entry, and no check
  lists the entries without a test. They found five faults, now fixed: `:::` joined in the wrong order;
  `Int.max` had no entry; two sets, or two maps, were equal only when built in the same order; a call `f()` of
  a function written inside a method gave the function (in the front end); and `Map.getOrElse` took what it
  falls back to already evaluated.
- Known and not fixed, read off the library and not tested: a set or a map made with the same element or key
  twice keeps both; `apply` of a set gives the element at a place; `List(1, 2) == Vector(1, 2)` is false;
  `head`, `tail` and `foreach` of a set or a map follow the order it was built in.

**B5. List the state of each outside definition a model uses.** A command prints, for a model, each outside
definition its code calls and its state. What is stated and not proven is listed as an assumption.

- Status: done in part.
  - Done. `outside` prints the definitions from outside that the code read for a model calls
    (`OutsideUse.of`, from `OutsideCalls` over the code normalised). First those a word is given
    (`capitals.outside(…)`, a member of a structure given no class): each is taken to be the word, which
    nothing proves, and is listed as assumed. Then those the model states nothing of.
  - Not done. Of a definition the model states nothing of, the command does not say whether FrFlow's library
    computes it or nothing is known of it: that is known in Rocq only (`Library.pure`), and the tool does not
    ask Rocq. The list is of all the code read, also code no claim reaches (a companion's `given`, the
    `writeReplace` the compiler gives an object).

## Part C. Statements about outside definitions, written in Scala (finding 1)

The Ox example already writes assumptions about JDK calls in Scala (`theCurrentScopeIsReadAndSet`,
`.about(About.jdk)`), and the generated theorems take them as hypotheses. That covers claims about events only.

**C1. Use such an assumption in a claim about a result.** A claim about `.result` or `.after` is proven with
`total`, where an outside call is stuck (`Rules/Total.v` fixes `named` to none). The generator hands each
assumption about an outside member to the rule for calls.

- Done when: the proof about `Truthy.toIndex` uses a statement of `isWhitespace` written in Scala, with no
  hypothesis written in Rocq.
- Status: done, for a proof written by hand and for the claims of a model, with the limits listed last.
  - The total judgment takes a library (`Total.library`): what runs for a call of a definition from outside,
    by its label. `ends_named` is the rule for such a call. With no library named, Rocq finds the empty one,
    and every earlier statement means what it meant. The rules of code (`Rules/`), `Computes` and the total
    separation logic (`Sep/Total*.v`) hold for any library.
  - The machine: a call on the place 0 is no operation; only the interpreter gives it a step.
  - `Code/Assumed.v`: `is_function`, the statement that a definition from outside is a function of what it is
    given and changes nothing, and `total_function`, the rule that passes a call of it.
  - Scala: `Outside.function` and `Outside.taken` (`frflow.dsl.compiled.source`) state it over real code, read
    by a macro; `OutsideModule` (`frflow.proof.rocq`) prints the Rocq, a class `stated` of a library.
  - `examples/scodec/rocq/Scodec/Truthy.v` proves what `Truthy.toIndex` gives from the statements of
    `Predef.charWrapper` and `RichChar.isWhitespace` written in `ScodecSuite`. Nothing about them is written
    in Rocq.
  - The library now compares two `Char`s, two `Short`s and two `Byte`s (`LibraryValues.scalar`), which the code
    of `ignore` does; a client program tests it against the JVM (`Values.charOrder`).
  - In a model: `capitals.outside((s: String) => s.toUpperCase)` gives a word a definition from outside
    (`Code.Outside`). A statement that binds the word binds a library and takes that the definition is the word
    (`Stated`, `LowerComputes.stated`). The sample `LabelsModel` (a class that calls `String.toUpperCase`) is
    proven end to end from it (`PricesRocqSuite`), and its examples hold on the JVM, where the definition runs.
  - Limits. The statement is assumed. One such statement can hold (`Assumed.function_possible`); nothing checks
    that some library has every statement of a model. The hypothesis is generated only where the word gives a
    plain value (a number of any size, a text, a truth value, nothing).
    Rocq shows no example of code that calls such a definition. The scodec proof is still stated by hand: its
    code calls `c.isWhitespace`, two calls of Scala's library, and a word is given one call. A definition that
    changes state is C2.

**C2. An outside object with state.** Generate the Rocq for a structure that is `provided`: a trait, its
`Declaration`, and assumptions on its members. The model accepts this today; the Rocq is not generated.

- Then: the records in `Scala/LibraryJdk.v` (`AtomicBoolean`, `Semaphore`) become statements in Scala, and
  `Iterator`, `ArrayBuffer` and `StringBuilder` get statements.
- Done when: `sumTwice` is proven to give 6.
- Status: the first sentence is done; what follows "Then" and the "done when" are not.
  - Done. A structure given no class has a type in the generated modules (what its object holds, unread:
    `Reading.unread`, `r_unread`), each of its members carries the member as the code read names it
    (`Code.Member`), and a statement that binds a member word takes that the member is the word and changes
    that object alone (`Assumed.is_member`, `member_of`). A member called on an object whose class does not
    define it is a call outside the code (`Anf.outside_member`); before, it was `Chaos`. The sample
    `StockModel` (a shelf that holds a warehouse given no class) is proven end to end, and what is assumed of
    the warehouse is shown possible (`PricesRocqSuite`, `Proofs/Stock`).
  - Not done. The records of `Scala/LibraryJdk.v` are still written in Rocq. No class of a library
    (`Iterator`, `ArrayBuffer`, `StringBuilder`) is stated: a structure is a trait of the developer's, and
    those are not. `sumTwice` is not in the repository and is not proven.
  - Limits. The state of such a structure is its one object; a member takes and gives plain values; no example
    runs such code; the rule is for a thread with no others.

**C3. Terms for the types these statements speak of.** `Int`, `Long`, `Char`, arrays, and tuples above two are
not readable today.

- Status: done for `Int`, `Long` and `Char`; not done for arrays and tuples above two.
  - A class read may hold and take them (`FrSpec[Int]`, `FrSpec[Long]`, `FrSpec[Char]`), and each is read as the
    number it is (`ReadAs.Int32`, `ReadAs.Int64`; `Reading.r_int`, `r_long`). The sample `LabelsModel` holds an
    `Int` and a `Char`, compares two `Int`s, and calls `Character.isWhitespace` of a `Char`; its claims are
    proven (`PricesRocqSuite`).
  - A statement compares two of them for equality only. Order and arithmetic on them are not in the terms: the
    code's wrap around, and `Z` does not.
  - An array is an object that changes, so reading one needs the heap; a tuple of three or more needs a reading
    of an object of `scala.Tuple3` and above. Neither is built.

**C4. Members that run a function they are given** (`map`, `foldLeft`, `foreach`). A statement cannot say what
they return, because the function is code. Give each a model written as plain Scala, read from TASTy and run
in place of the library's code, and test it against the real member on the JVM.

- First: check that the front end can run one function in place of another (*not checked*).
- Open: whether proofs through these models stay as short as today's `alone_map` and `alone_fold`.
- Decided: each such member gets a model written as plain Scala.
- Status: the first step is done, for one member; the rest is not.
  - Done. The front end runs a method of the code in place of a definition from outside
    (`Normalize.standing`): a call of the definition is normalised as a call of the method, on what the call
    is made on and then its arguments. `foldLeft` of a list is written as plain Scala (`clients.Models`, a
    loop over `nonEmpty`, `head` and `tail`), compared with `List.foldLeft` on the JVM (`ModelsSuite`), and
    run in its place in every client program and in Ox's code: each program still gives in Rocq what it gives
    on the JVM (`OxRunSuite`).
  - Not done. Only `foldLeft` has a model, and it is a test's: a model's code (`lifted[Class]`) is still
    normalised with no stand-in, so its proofs use the library's `foldLeft` and `alone_fold` as before.
    `map`, `foreach` and the other members have no model. The open question is not answered: no proof goes
    through a model yet.
  - Found. An object that holds a model must hold nothing else: its initialiser runs where a program first
    calls it, and one that builds a `Map` calls definitions Rocq has no meaning for.

**C5. Read the code of Scala libraries a jar depends on.** A call from cats-core into cats-kernel
(`Semigroup.combine`) is unknown today. Read the dependency's TASTy as the code's own.

- Status: done for a dependency the model names; not tried on cats.
  - `lifted[C].withCodeOf[D]` reads the class with the code of the place `D` was compiled into (a directory
    of classes, a jar): the files of the classes the code names are read from either place, however far
    (`ReadCode.reaching`, `Inspect.places`). A call into that place is then a call of the code, entered in a
    proof as any other. The sample `LoadsModel` (a class that inherits a method from a class compiled into
    another module's tests) is proven through the method read there (`LoadsSuite`, `Proofs/Loads`).
  - Not done. No dependency is read unless named. cats-kernel was not read: finding 4 (the table of classes
    of cats-kernel took 11.4 GB) stands, and reading from one class only what it reaches was not measured
    there.

**C6. Reduce `Scala/Library*.v` to primitives.** After C2 to C4, remove from its 1,000 lines what is now stated
or modelled in Scala.

- Status: not started. Nothing can be removed yet: C2 moved no record of `Scala/LibraryJdk.v` to Scala, and
  C4 has one model that only a test uses. The entries stay until a model's code runs the Scala models and its
  proofs go through them.

## Part D. One logic for code with a heap (finding 2)

Target: one language of assertions (objects a thread owns, `∗`) with two judgments, and the rules for events.

| judgment | says | for |
|---|---|---|
| total, one thread alone | the call ends, with this result and these objects | claims about what a member gives |
| partial, any threads (`wpP`, exists) | if the call ends, the postcondition holds; no data race | invariants shared between threads |
| events (`meets`, `leads`, exist) | what holds at each event of a call | claims as in Ox |

**D1. Entering a method or a closure, as an equation between programs.** Move the facts behind
`alone_method`, `alone_function`, `alone_overridden`, `alone_value`, `alone_init` and `alone_thunk` out of
those rules into lemmas in `Code/`, so every logic uses them.

- Status: applied (`Code/Entry.v`; `Rules/AloneRules.v` proves its rules from it).

**D2. One statement per function, on its call.** A function's triple is about `this.m(args)`. A caller uses it
with the rule for a call (`wpc_call`) and the frame rule (`wpP_frame`).

- Done when: a proof in `Sep/` calls a method of the code using only that method's triple.
- Status: done for one sample. `Bank.transfer` is proven from the triples of `Account.withdraw` and
  `Account.deposit`, each stated once of its call (`Transfer.v` of the test's samples, `wpc_called_by`). No
  proof of an example model uses the rule yet.

**D3. The total judgment in `Sep/`.** Defined from `Total.ends`:

```coq
Definition twpP (p : program A) (Φ : A -> iProp Σ) : iProp Σ :=
  ∀ σ, interp σ ==∗ ∃ Q, ⌜ends p σ Q⌝ ∗ ∀ a σ', ⌜Q a σ'⌝ ==∗ interp σ' ∗ Φ a.
```

- Checked in a scratch file of 143 lines: the rules for a result, sequencing, a weaker postcondition, frame,
  an operation, a call and a loop, and the theorem that a proof gives `ends p σ Q`.
- To write: the rules of 12 operations, each with "a step exists" (250 to 300 lines); the statement rules
  (about 200); `while` with a bound (about 40); the tactics (about 100). About 700 to 900 lines in all.
- Limit: a total proof cannot be reused in a proof about several threads. Today's `total` has the same limit.
- Status: written (`Sep/Total.v`, `Sep/TotalCode.v`, `Sep/TotalStatements.v`, 803 lines). `twp_total`, the
  theorem that a proof gives `ends p σ Q`, uses no axiom. No rule for thread start, thread end or the mark of a
  call's end. Two proofs use it: `Numbers.countUp` of the samples ends (`Ends.v`), and the loop over a view of
  scodec-bits (D4).

**D4. Prove the loop over a view again, in the new logic.** `View.foreach` of scodec-bits, with the triple
sketched earlier.

- Done when: the proof needs none of the hypotheses `keeps`, `fed_owned`, `own_made`.
- Status: done. `examples/scodec` holds the proof (`rocq/Scodec/View.v`, `foreach_feeds`), in the total
  judgment; `ScodecSuite` reads the jar, generates its code and has Rocq check the proof. The function given
  is any `f` with a triple over what it owns (`Fed k`); the proof has none of the three hypotheses. It takes
  32 s; the code of the whole jar compiles in about 100 s.

**D5. Remove `Rules/Triple.v`**, which no example proof uses, and update `docs/SEMANTICS.md` (sections 8 to
11) and `docs/SEP-TUTORIAL.md`. The proofs of payments and links keep the `alone_*` rules; moving them is
optional, since both logics end in the same `total`.

- Status: done. `Rules/Triple.v` and its sample `Triples.v` are removed. In `docs/SEMANTICS.md`, sections 8 and
  9 are now the triples of the separation logic, with the two proofs redone in the total judgment (`Ends.v`);
  section 11 has the rule for a call, the partial judgment, and the rules without ownership that payments and
  links use.

## Part E. Size (findings 4 and 5): no design yet

**E1. The table of classes.** Built by one `vm_compute`, it needs 11.4 GB for cats-kernel. Direction to try:
build it for the classes a proof reaches, not for the whole jar.

**E2. The cost of stepping.** D2 removes stepping through callees. Stepping through one long function stays
quadratic; no fix is proposed yet.

## Part F. Claims about events, on the same machine as triples

Today the rules for events (`meets`, `leads`) are proven from a definition of an execution as a history that
meets laws (`Code/Conforms.v`). No theorem relates that definition to the machine the triples are about.
`docs/ONE-MACHINE.md` describes this gap.

**F1. The machine records its events.** Each step gives the event it makes (a call made, a call ended, a
field read or written), and the events so far are part of the state. This is step 1 of `docs/ONE-MACHINE.md`.

- Status: done in another form. The machine takes an interpreter; the tracing interpreter made of any
  interpreter keeps the history (`Jvm/Tracing.v`). The laws of `Code/Conforms.v` are proven of every run with
  it (`Bridge/Conformance.v`), and of generated code (`Bridge/Generated.v`); `docs/SEMANTICS.md`, section 1.4.

**F2. One rule of `Meets.v`, derived from the partial judgment.** With the events in the state, "what a call
did" is "what it added to the events": a postcondition. What holds at every event, also of a call that does
not end, is an invariant. Try one rule (*not checked*).

- Open: a caller from outside the code, who may call any method in any order (`docs/ONE-MACHINE.md`, 4.1).
- Done when: the rule keeps its statement, so the proofs of Ox that use it stay as they are.
- Status: the first step is done, in another form. The rules of `Meets.v` rest on one law of
  `Code/Conforms.v`, `follows`: the events a call makes itself are the steps of its program. `Jvm/Follows.v`
  proves that law of the machine's own history (`calls_follow`), for any interpreter, every run and any number
  of threads, with one premise: no two threads are the same thread. `Jvm/Threads.v` proves that premise of the
  plain interpreter, of a run that has not gone wrong (`plain_calls_follow`). The two files are 1,298 lines and
  use no axiom but functional extensionality.
- The re-base of `Bridge/` on that law is done. The theorem (`Conformance.machine_conforms`): for every run
  of the machine with `recording traced (plain (run known) named)` that has not gone wrong and whose history
  passes what is asked of it, the events of its history are an execution of the code (`Conforms.runs`). No
  function runs the machine in the statement or in the proof.

  | step | file | state |
  |---|---|---|
  | The tracing interpreter records the calls it is told to (`recording traced I`); the two laws of `Jvm/` hold for any choice | `Jvm/Tracing.v`, `Laws.v`, `Follows.v`, `Threads.v` | done |
  | The law of every call, event by event, with what holds of the calls a thread is in | `Jvm/Follows.v` (`calls_follow_at`, `stacks`) | done |
  | The events of a history, as a function: one event for each thing the history has, so a moment is a place in the history | `Bridge/Events.v` | done |
  | What is asked of a run, as a check of its history | `Bridge/Asked.v` | done |
  | What every history has of objects and of variables, from the machine's steps | `Bridge/Objects.v`, `Sound.v`, `Held.v` | done |
  | `Conforms.follows` of every recorded call of the code, from `calls_follow_at`; then the ten laws | `Bridge/Follow.v` | done |
  | The theorem; generated code meets its premises | `Bridge/Conformance.v`, `Generated.v` | done |
  | The client programs are run by a function proven to take steps of the machine, and each run is checked | `Bridge/Runner.v`, `OxRunSuite` | done |
  | `Observed.v`, `Runs.v`, `Woven.v`, `Turns.v`, `Frames.v`, `Steps.v`, `Stages.v`, `Kept.v`, `Bridge.v`, `Executed.v`, `Heap.v` | | deleted |

- Sizes. `Bridge/` was 4,559 lines and is 3,786. `Jvm/Follows.v` and `Jvm/Threads.v`, which the new proof
  rests on, are 1,336 lines. So the proof is not shorter. What changed: the laws are proven of the machine's
  own runs, and the function that runs programs is outside the proof.
- One change to the meaning of code came with it: a method called on a function the code wrote, taken as an
  object (`f.apply(x)`), runs the function's body as that call (`Anf.closure`, `Anf.member`). Before, it made
  a second call of the machine, which an execution has no event for.
- Not done: the rules of `Meets.v` are still proven from `Code/Conforms.v` and are not restated over the
  machine. `machine_conforms` connects the two: what `Meets.v` proves of every execution of the code holds of
  every run of the machine that passes.

**F3. Decide on the rest of `Meets.v`, and on `Live.v`.** Claims that something happens in time, among other
threads, fit neither judgment of Part D. They keep rules of their own, proven on the machine's runs.

## Order

1. A1 (commit).
2. B1, B2: they stop false proofs. Then B3, B4.
3. C1, then C2 and C3.
4. D1, D2, D3, D4, then D5.
5. C4, C5, C6, B5.
6. E1, E2, once D4 shows what a larger proof costs.
7. F3. F1 and F2 are done.

## Decisions open

- B1: a `val` of an object from outside stays a named value for now. Reading it as a call would not show a
  data race: none of the three reads in the model of Ox's threads is one on the JVM (`currentScope` is a final
  field; `oxThreadFactory` is a `lazy val`; `Success` is a case of an enum). What a call would not show either
  is what the initialiser of `oxThreadFactory` does: it reads `customThreadFactory`, a `var` that
  `setOxThreadFactory` writes with no lock. The model does not read that file. Where the whole of Ox is read,
  `Ox/Tree/Memory.v` lists that variable as assumed to be set before the first scope is opened.
- F3: not decided.
