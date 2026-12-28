# Statements about code that takes time

A model of threaded code, or of any code where what holds depends on when, is written with the module
`modules/executions`: its packages `frflow.values` (what code handles), `frflow.executions` (an execution and the
words of a call) and `frflow.code` (real code written in a statement). This page says what a statement speaks
of, how one is written, how real code is named in it, and what is built and what is not.
`examples/ox/src/main/scala/ox` is a model written this way (`examples/ox/README.md`).

The names are the literature's: an execution is the Java Language Specification's word for a program as it
runs; its history is a sequence of invocation and response events (Herlihy and Wing); an event that is neither
is internal (nested words), and one in which nothing happens is a stutter (TLA+); what code handles is a value,
a piece of data or a reference to an object (the JVM specification).

## An execution

An execution is the events of a program as it runs, one from each moment to the next, each by one actor (a
thread). A moment is a number: how many events there have been. A statement is about one arbitrary execution,
whose events are `history`, a declared word like any other:

```scala
val history = Declaration[BigInt => Event]("the event at each moment of the execution")
```

An `Event` is a method invoked (`Invoke`), a method invoked and responding at once (`Atomic`), an invocation
responded to (`Respond`), an object of the code made (`Make`), a field of one read (`Read`), a write of one begun
and done (`Mark`, `Write`), what is initialised once asked for (`Enter`), anything else an actor does
(`Internal`), or nothing (`Stutter`). An event of a call says which pending call of its actor makes it (`inside`).
An `Invocation` is the method and its arguments, what it is invoked on first. An invocation is responded to with
a `Response`: `Returned(value)` or `Threw(exception)`. What code handles is a `Value`: `Unit`, `Bool`, `Int`,
`Str`, or a `Reference` to an object.

All of this is FrFlow's own DSL: data types, one declared word, and `stated` definitions over it. FrFlow generates
its Rocq as it does any model's (`Domain/Def_calledBy.v`, …), and nothing in FrFlow's core knows it. The types
have one Rocq text, `FrFlow/Executions.v`, generated from the Scala and kept as generated (`LibrarySuite`): a
model's `Types.v` imports it, so that FrFlow's library can speak of an execution in any model's types. A case
named as a type of Rocq's or Lean's prelude is written with a `_` after it there (`Value_Bool_`), as any such
name of a model is.

## Three kinds of expression

| Kind | Type | Written as |
|---|---|---|
| Looking at what cannot change | `Term[A]`; of an object, `Obj[C]` | `h.field("threads")`, `x + 1`, `live(t, h, w)` |
| Looking at what can change | `Changing[A]`, read with `.at(w)` | `h.field("count").at(w)` |
| Doing | `Call[A]` | `s.add(x)`, `code()`, `supervised(body)` |

- A moment is a `Moment` (a `Term[BigInt]`). Moments are compared with `<` and `<=`.
- An `Obj[C]` says which object, not what is in it. In Rocq every object and piece of data is a `Value`.
- A word of the model that depends on the moment takes the moment as an argument: `elements(s, w)`.

## What a call has

A `Call[A]` names which calls of the execution are meant. `call.by(t)` is those `t` makes.

| Word | Meaning |
|---|---|
| `call.called(w)` | A call is made at `w`. |
| `call.completed(from, response, to)` | The call made at `from` completes at `to` with `response`. |
| `call.everyCall((from, response, to) => p)` | `p` of every completed call. |
| `call.atomic((before, after) => effect)` | What a library calls atomic: every call that returns takes effect at one moment during it, `effect` said of the moment before and the moment after. |
| `call.calledBefore(w)`, `call.returnedBefore(w)` | A call was made before `w`; a call has returned by `w`. |
| `call.pendingAt(w)`, `call.pendingSince(from, w)` | A call made before `w`, or the call made at `from`, has not completed by `w`. |
| `call.inProgress(w)` | A call is made at `w`, or is pending at `w`. |
| `call.calledWithin(from, to)`, `call.completedWithin(from, to)`, `call.returnedWithin(v, from, to)` | Within the two moments. |
| `call.spawned(w)` | The event into `w` spawns the call for its actor, to make on its own. |
| `outer.calls(inner, w)` | At `w` a pending call of `outer` makes the call `inner` itself. |
| `call.itselfCallsOnly(made => p)` | Each call that a call itself makes is one `p` says; `other.isCall(made)` says it is a call of `other`. |
| `call.excludes(other)` | While a call is pending, its caller makes no call of `other`. |
| `oneAtATime(t)` | The actor does one thing at a time: what it does (a call, an object made, a field read or written) while a call of its own is pending, that call does itself, or the actor does while a call that call itself made is pending. A model assumes it of its threads. |
| `call.keepsWhatItMakesToItself` | What a call itself makes, only its caller reads and writes: a variable of the call's own. |

## Real code in a statement

A method, function or constructor applied to the statement's terms is written as the code is, typed against the
real classes, and read as the call it is. It is never run.

```scala
import frflow.{Call as _, *}
import frflow.code.*
import frflow.code.InCode.given
import frflow.executions.*
import frflow.values.*

val aThreadIsStartedOnce = Node.assumption("A thread is started at most once.")(
  forall((t: Obj[Thread], a: Moment, b: Moment) =>
    (t.start().called(a) && t.start().called(b)) implies (a === b)))
```

- The call is named by the method's declarer, name and signature, as the tree read from the code's TASTy names
  it (`"java.lang.Thread start :scala.Unit"`): a statement and the code agree on what a method is called.
- What the call takes is the statement's terms and constants in order, what it is called on first.
- Code given by name is written `code.byName` (`h.startThread(code.byName)`); running it is `code()`.
- `call(...)` reads code as a call where no word of a call follows it.
- `o.method[A]("name")` is a call of the method of `o`'s class named so: a statement may name a method code
  outside the class may not, as `o.field("name")` does of fields.
- `thrown[InterruptedException]` is an exception of the class as the JDK throws it, known by its class alone
  (an execution does not tell two of one class apart); `noObject` is `null`.
- `applicationOf(f, x)` is a call by which the code applies a function itself: a local method called by its
  name, a function it holds applied. An execution names every such call by one method; what applies a function
  from outside the code names the interface's method (`r.run()`).
- `methodOf[C](_.add(???))` is the name of a method as the code names it; `calledOn(o, method, w)` says a call of
  the method named `method` is made on `o` at `w`, whatever else it is given.
- `methodCalled(scoped(???)(???))` is the name of the method the code written applies, of a package's method or
  a companion's, where what it takes cannot be written as terms: `Call.of[A](methodCalled(…), arguments*)` is
  then the call.

### A call takes time

No call is one event. A method the JDK says is atomic is assumed to take effect at one moment between its
call and its return, and others act meanwhile:

```scala
val addingIsAtomic = Node.assumption(
  "Adding to a concurrent set is atomic: at one moment during the call, the element is put in the set.")(
  forall((s: Obj[ConcurrentSet], x: Obj[AnyRef]) =>
    s.add(x).atomic((before, after) => forall((y: Term[Value]) =>
      elements(s, after).contains(y) === (y === x.asValue || elements(s, before).contains(y))))))
```

A call that is not atomic in the JDK (`isEmpty`, which sums counters one after another) can then be said as it
is: what it answers when an `add` is in progress during it is not assumed. What changes an object besides the
calls a model names is said of the object, not left out: a set's content is assumed to change only by `add` and
`remove` where the set is one made by `newKeySet` on which nothing else is called (`plainSet`), and that a
herd's set is such a set is a claim about Ox.
- A field is read by its name: `h.field("threads")` of a `val`, `h.field("count").at(w)` of a `var`. A statement
  may name a field code outside the class may not. To speak of a class private to a package, the model is
  written in that package (`package ox.threads` for `ox.internal.ThreadHerd`).

## A model, and its check

A model over an execution is a `FrModel` like any other: roots, combining claims, and at the bottom the claims on the
code's methods and the assumptions (on the JDK, on who calls the code, on the execution itself). `check` asks:

- of each claim with parts, the step from its parts (`<node>_Obl_complete`): proven by hand in the claim's proof
  file, in plain Rocq over the generated definitions;
- of each claim about the execution with no part, the claim itself of every execution of the code (the same
  name, with no part to take): with no proof it stands unproven (`it is not proven of the code's executions`),
  and the model is not complete. Such a claim never counts as saying what a Declaration is, whatever it mentions;
- of each hand-proven step, that its parts can hold together (`<node>_Obl_feasible`). FrFlow tries it itself, with
  the execution in which nothing happens (`frflow_feasible`, `FrFlow/Rules/Rest.v`): parts that say what follows an
  event hold of it. A proof file gives it only where that does not go through;
- of the model, that what it states at the bottom can hold together (`Whole_Obl_consistent_0`).

A statement names a method or a field of the code by its label (`owner name signature`, `owner name`), a text.
A proof does not paste it: FrFlow writes a name for each label the model's statements hold
(`FrFlowGen/<Model>/Labels.v`, a module `L` of abbreviations, imported with the model's `Domain`), and a proof
writes `L.ThreadHerd_startThread`, `L.KeySetView_add`, `L.ThreadHerd_threads`. A name is its class's last name
and the definition's own (a constructor is `new`), with how many things it takes where two would share a name.
To Rocq an abbreviation is the text itself, so a statement and a proof that names it read the same.

An execution in which nothing happens meets every statement of the form "after a call, …", so it proves the last two.
That shows the statements do not contradict each other, and no more. An execution in which things happen shows
more, and is written out: its events as a list (`FrFlow.Code.WitnessWritten`: `history_of`), which value of the
code each of its references is (`naming_of`), and each call of it shown to follow its program one event after
another (`FrFlow.Code.WitnessGoes`: `goes`, with `own_at`, `answer_at` and `rests`); which method a call is of is
found by its label (`impl_labelled`, `module_labelled`, `constructor_labelled`), and what a statement says of the
execution is taken apart down to the events written (`FrFlow.Code.Witness`: `reveal`, `absent`, `scan`);
`conforms_written` then shows the execution to be one of the code, law by law, following each call to where it
rests (`go`). The events need not be written by hand either: the history of a run of the machine
is written out as an execution, with a theorem that it is one of the code (`FrFlow.Bridge.Events`,
`FrFlow.Bridge.Generated`). Ox's model shows
what it states at the bottom of one such execution, in which a herd is made and closed
(`examples/ox/rocq/Proofs/OxThreads/Whole.v`). A proof so made writes the program left at each step into its
term: one of 27 events is light, one of 80 (a fork still running when its herd is closed) outgrows the memory
FrFlow gives a compile, and is not kept.

`modules/executions/src/test` has a model with no code (a concurrent set known by its assumptions) and a model
of code read from its TASTy (a latch), each checked end to end;
`examples/ox/src/test/scala/ox/threads/ThreadsSuite.scala` checks the model of Ox's threads.

## An execution of code

A model says which code its execution is of. The code is read from its TASTy, as it was compiled, into the trees
the compiler typed; nothing of it is written again:

```scala
val latch: FrModel = FrModel("Latch")(
  enterFindsItOpen, …,
  history.executing(lifted[Latch]))
```

FrFlow then generates, beside the model's statements, the trees (`FrFlowGen/<Model>/Code/<file>.v`), the
code as data (`Code/Functions.v`: one statement for each method, initialiser, function and argument passed by
name; its program is `Anf.run`'s, [CODE.md](CODE.md)), and
`Code.v`: the files, the table of what they define, and `Code_runs history`, "the execution is one of this code".
Every statement that binds `history` takes that as a hypothesis (`o_history_0`), and consistency is asked of an
execution of the code.

What it is for an execution to be one of some code is said once, in FrFlow's Rocq library, for any code
(`FrFlow/Code/Conforms.v`). The program a call runs is the program its function's statement is
(`FrFlow/Code/Anf.v`). A call of what the code has no statement for may do anything:

- A call of a method of the code on an object the code made, or of a function the code wrote, is made by one
  actor. The events that actor makes directly inside the call are the steps of the method's program, in order:
  an object made, a field read or written, a call made and its response. Other actors' events, and what happens
  inside the calls it makes, come between; nothing is said of how they interleave.
- A call makes no event of its own before it is made, nor after it has responded.
- A call of what is outside the code (the JDK, a class not read) is an event with any response of its type.
  What it gives is what the model assumes of it, in the model's own words (`getGivesTheFlag`).
- The execution's values name the code's: each at most one, numbers, texts and truth values themselves.
- What is known of a class the code mentions is read from its class file where the code is read, and generated
  beside the trees (`Code_classes`): the classes of the JDK whose objects are known by their identity (they can
  be made and keep `Object`'s `equals`), the classes of what is thrown, and the one method of each interface a
  function can be taken as. No class is listed by hand; a class outside the JDK that extends one of the first
  and says what `equals` is is not considered.
- Code whose meaning is not given (`Chaos`) may make any event: a proof passes it only where it is not reached.
- A call of a member that is a value of its class, on an object of the code, runs what reads the value
  (`value_calls`).
- An object of a class of the code that is no object alone of its class, and the place of a variable, are made,
  read, marked, written and entered only inside a call of the code (`fields_private`). The JVM keeps a field to
  the class that declares it and a variable to the code written where it is declared; reflection is not
  covered, nor a `var` of such a class assigned by code that is not read.

A claim of the code is then a claim with parts like any other: its parts are the assumptions it needs, and its
step is proven in its proof file. The proof says what holds at every event the call makes itself, and goes
through the method's program once, by one rule for each thing a program does next (`FrFlow/Rules/Meets.v`):

| the program | the rule | what the rule gives the rest of the proof |
|---|---|---|
| reads a field | `meets_read` | the event, the value read, its type |
| calls what is outside the code | `meets_called` | the call's event, its response, the result's type |
| calls a method of the code, a function | `meets_method`, `meets_function` | the call's event and its response |
| makes an object, writes a field | `meets_op` | the event |
| loops | `meets_while` | what holds from each turn on, taken of every later turn |
| has its result | `meets_done` | the call's response |
| (anything) | `meets_from` | nothing: the claim holds at every moment from here on |

Each rule asks that the claim hold at the operation's own event, and that the rest of the program meet it.
Where what is claimed holds at every moment from one on (a call has completed, whatever follows), nothing is
left to go through (`meets_from`).
`method_meets`, `module_meets` and `function_meets` start a proof: a call of a method of the code on an object,
of a method of an object alone of its class that has no state (a package's, a companion's), or of a function the
code wrote, meets
a claim at every event of its own if its program does. The tactic `step` applies the rule of what the
program does next (computing only that); `pass` does the same at an event the claim says nothing of, and
`miss` shows that it says nothing. What a call of another method of the code gives is a lemma of that method,
proven the same way and used where it is called (`assertNotShuttingDown_returns`).

A proof does not count the events it passes: `pass_to L.KeySetView_add` passes each event before the program's
next call of the label named (a method of the code, or what is outside it), and `pass_to_loop` each before its
next loop. A change to what a method does before that call then leaves the proof as it is.

`enterReadsItOpen` is proven so of `Latch.enter`'s tree; of Ox's `ThreadHerd`, as its jar has it
(`examples/ox/rocq/Proofs/OxThreads`): `startThreadReadsTheFlagUnset`, `closingSetsTheFlagItself`,
`startThreadAddsWhatItsFactoryMade`, `startThreadAddsBeforeItStarts`,
`theForkFunctionRemovesTheCurrentThread`, `closingEndsOnceFoundEmpty` and `closingSetsTheFlagOnlyToTrue`. The
fifth goes through a function the code wrote, the one `startThread` hands the thread factory, known to be the
code's because the code has a statement for it. The sixth goes through a `while` loop, by `meets_while`: what
holds from each turn on is that the turn comes after the call; a turn asks the set whether it is empty, and on a
yes the claim holds from there on. The last goes through all of closing: its loop, and past it the read of a
local variable that is thrown if it holds an exception.

A call of the constructor of a class of the code, from outside it, is a call of the code too
(`new ThreadHerd(f)` in a statement): it makes the object, runs the class's initialisers on it, each writing a
field, and returns it. So what a field is given when the object is made is proven of the class's tree: a herd's
flag is what `new AtomicBoolean(false)` returned to the call that made the herd (`aHerdsFlagIsNew`). Where the
code itself makes an object, that is part of the call that makes it.

What a model must still say itself, as assumptions:

- that a method of a class is called only on an object the code made (`l.isMadeWhenCalled`, of every method
  of the class): the JVM's type safety, where nothing outside the code extends the class;
- that a `val` is read as what it holds (`l.readsItsValsAsHeld`, of every `val` of the class), and holds what
  it is given when the object is made (`l.holdsWhatItsValsAreGiven`);
- that a method of a class is called only on an object that is ready for it, where what makes the object
  matters (`l.whenCalled(w => l.isConstructed(w))`: a call of its constructor has returned it);
- what each method of the JDK it speaks of does.

## Where the library says it

FrFlow's Rocq library (`modules/proof/rocq/FrFlow`), by what each directory is about:

| directory | what it holds |
|---|---|
| `Scala/` | the trees read from TASTy, the table of what they define, the values of a run, and what the JDK and Scala's library do |
| `Jvm/` | the program a call runs (`Prog.v`), the machine that runs programs with an interpreter (`Machine.v`), the interpreter that keeps a history (`Tracing.v`, `Same.v`, `Laws.v`), a data race (`Races.v`) |
| `Code/` | what an execution of code is (`Naming.v`, `Conforms.v`, `Outside.v`), what its classes have (`Classes.v`), code as statements and the program each is (`Anf.v`), what each operation of a statement does (`Prims.v`), and an execution written out and shown to be one (`WitnessWritten.v`, `WitnessGoes.v`, `Witness.v`) |
| `Rules/` | the rules a proof of a claim uses: the facts about executions they start from (`WalkBasics.v`), a call from one moment to a later one (`WalkCalls.v`), the step of the code (`Walk.v`), what holds at each event of a call (`Meets.v`) and the tactics that apply its rules (`Logic.v`), what a call does in time (`Live.v`), the execution in which nothing happens (`Rest.v`) |
| `Bridge/` | the history of a run of the machine written as events (`Events.v`), what is asked of it (`Asked.v`), and that every run that passes is an execution of the code (`Conformance.v`: `machine_conforms`; `Generated.v`: `generated_conforms`) |
| `Sep/` | a separation logic over the machine, in Iris: its rules, and that what it proves has no data race ([CODE.md](CODE.md), 14.2). No model's proof imports it |

A proof file imports from `Scala/`, `Code/` and `Rules/`, and `Jvm/Prog.v` and `Jvm/Machine.v`.

## What is not built

- **Who else touches what a class keeps to itself.** That only a class's own methods call methods on an object it
  holds in a private field is not derived from the trees: a model states it as an assumption, of the one field
  (`h.isConstructed(w) implies h.keepsToItself(flag)(…)`: a call on what the field holds is made by a method of
  the object, itself, or by what the model names beside: a function the object's code wrote and handed out). From it, and from what each method calls itself (`m.itselfCallsOnly(…)`, proven of the
  method's tree), what is called on the field's object, and by which method, is proven
  (`onlyClosingSetsTheFlag`). With capture checking the assumption is what the compiler would say.
- **What the heap holds**, but for a variable of one thread. What a thread reads of a local `var` is what was
  last written there, or what the variable was made holding, where that thread alone made the variable and
  writes it (`variables_hold`, a law of an execution of the code: the order of one thread's own actions, JLS
  17.4.5). That only one thread touches a variable a function holds is not derived: a model states it
  (`call.keepsWhatItMakesToItself`). Of a variable two threads write, and of a field of an object, a read is an
  event with any value of its type: a claim that needs the value a field holds is not proven of the code.
- **A function the code is given** (a parameter of one of Scala's function types) is a function made where it
  is written, in the code or outside it: applying it is a call, of which nothing is known unless the code wrote
  it. An object of a class of the code that is a function is told apart by the class files (`heirs`).
- **The `apply` the compiler writes for a case class** is in no tree read: a call of it is a call of what is
  outside the code, and what it makes holds is assumed where a model needs it.
- **A value of a class is no Scala `object`**, but where the code names an object of that class or below it
  (`objects`, told by the class files: Ox passes `NoErrorMode` as an `ErrorMode`). A call on a value that is an
  object names no object, as a call on an object named where it is called does: so of a parameter of such a
  class, a proof has both cases (`typed`). Of every other class it is assumed of what calls the code.
- **What a method of the code gives** is of the class its signature names, as what it is given is of the
  classes of its parameters (`meets_method_typed`). What a call throws, where it is an object of the code, is an
  object like any other: no variable, no value not yet evaluated.
- **A handler for every `Throwable`** (`case e: Throwable`) takes whatever is thrown without looking at it: what
  is thrown is a `Throwable`, whatever it is (JLS 14.18).
- **What a method outside the code gives** is known by the class its signature names: a truth value, a number,
  unit, a reference, what is thrown, and an option (none, some value, or no object). A method with no parameter
  clause is named with the class of what it gives (`ox.OxUnsupervised parent :scala.Option`), which the
  compiler's signature leaves out.
- **A call of an inline method** is a call in the tree read from TASTy, which is written before the compiler
  expands it (one expanded while typing, `transparent`, is read expanded). The model has it as a call of a method
  outside the code; a statement names it by writing the call (`ox.discard(x)`), which is read unexpanded too.
- **A method of what is outside taking an argument by name** is read as taking it evaluated. The right side of
  `||` and `&&` is run in place, when the left side leaves it to decide: no call is an event of it.
- **Three laws of an execution are given**, with what it is to be one of the code: a call is responded to at
  most once, and after it is made; and what a variable of one thread holds (above). That what an actor does is
  nested in its calls (`oneAtATime`), that a call nobody calls
  begins only once handed over: a model that needs one states it as an assumption.
- **That an object of the code is made only by its constructor** is not said of an execution: a model states
  it as an assumption (`o.whenCalled(w => o.isConstructed(w))`).
- **No claim of no data race** is generated.
- **Nothing happens in time** unless a model assumes it. An execution in which every thread stops for good is
  one of the code. A model says what moves, as assumptions: of a call of code, that pending and waiting for no
  call it made, it makes its next event (`call.proceeds`: its thread is given its turn); of a call of what is
  outside the code, that it is responded to (`call.responds`). What a call of code then comes to is proven by
  going through its program (`FrFlow.Rules.Live`: `leads`, with a rule for each thing a program does next, as
  `Meets` has for what holds at each event). A call that is seen to make an event has been responded to in each
  call it made before it.
- **The old vocabulary of a structure's calls** (`.result`, `.after`, `.in`, `.steps`, `.amongOthers`) is still
  what the sequential examples are written in. It is to go.
