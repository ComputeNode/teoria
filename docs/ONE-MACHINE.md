# Proposal: one machine that records what it does

**Status: a proposal, written before the machine took an interpreter.** Since then the first part of it is in
the library in another form: the machine **A** of section 1 runs with an interpreter (`Jvm/Machine.v`), the
tracing interpreter made of any interpreter records operations and the beginning and end of calls
(`Jvm/Tracing.v`), and the two have the same runs (`Jvm/Same.v`). `docs/SEMANTICS.md`, section 1.4, describes
it. Steps 2 and 3 of section 5 are done too, and D1 with them: the machine **B** is removed, and
`machine_conforms` is proven of every run of **A** (`Bridge/Conformance.v`), from a law of calls proven of
**A** itself (`Jvm/Follows.v`). The events are a function of the history **A** records (`Bridge/Events.v`), and
the checks are a function of that history (`Bridge/Asked.v`). A function that takes steps of **A** one after
another remains, to run programs in tests (`Bridge/Runner.v`); no theorem rests on it. D2 is not done. The
sections below describe the library as it was before these steps. The sizes are line counts of the files as they were, and
every estimate of work is an estimate.

`docs/SEMANTICS.md` describes the library as it is. This document uses its words: **code**, **statement**,
**program**, and **the machine**.

## 1. What the library has today

The library says three times what it is for code to run.

| | where | what it is | what is proven on it |
|---|---|---|---|
| **A** | `Jvm/Machine.v` (`step`) | the machine: a relation between states. A call is run in place: the program of the method and what follows the call become one program. No step says "a call began" or "a call ended". | `Rules/Total.v`, `Rules/Triple.v`, `Rules/AloneRules.v`, `Rules/Among.v`, `Sep/` |
| **B** | `Bridge/Frames.v` with `Scala/Run.v` and `Bridge/Checks.v` | a second machine, as a function that can be run: a thread is a stack of calls, and every step writes one event. It takes a step only where the checks of `Checks.v` pass. | it is run on code and compared with the JVM (`OxRunSuite`) |
| **C** | `Code/Conforms.v` (`conforms`, `runs`) | no machine: an execution is a history, a function from moments to events (`Z -> Event`), that meets ten laws. The laws of calls say: the events an actor makes directly inside a call are the steps of the method's program, in order. | `Rules/Meets.v`, `Rules/WalkCalls.v`, `Rules/Live.v` (safety and liveness of a model's claims), `Code/Witness*.v` (an execution written out) |

Every claim of a model about an execution is proven from **C**. `Bridge/` (3,246 lines: `Bridge.v`, `Kept.v`,
`Stages.v`, `Steps.v`, `Heap.v`, `Names.v`, `Executed.v`, and the machine **B** itself in `Frames.v` and
`Checks.v`) proves one theorem, `machine_conforms`: the events **B** writes are an execution in the sense of
**C**.

What is missing between them:

- **A** and **B** are not related by any theorem. They share the operations (`Scala/Run.v` proves that what
  **B** does at an operation is something **A** allows, `oprun_sound`), but not calls, loops or threads.
- **A** and **C** are not related by any theorem. A claim about what a method computes (`Code/Computes.v`) is
  stated and proven on **A** alone; a claim about an execution is stated and proven from **C** alone.

So a triple proven on **A** and a claim proven from **C** speak of the same code, through the same
`Anf.run`, but of two different accounts of running it.

## 2. The proposal

One machine, **A**, extended with what **B** has and **A** lacks:

1. **A thread is a stack of calls.** `Running t p` becomes a thread with a list of frames; each frame holds
   what is left of a call's program and which call it is. `Call c arg k` pushes a frame; a frame that is `Done`
   pops, and the caller goes on with `k`.
2. **Every step gives an event, or none.** `step` gets one more result: the event of the step (`Event_Invoke`
   for a call made, `Event_Respond` for one that ended, `Event_Make`, `Event_Read`, `Event_Mark`,
   `Event_Write`, `Event_Enter` for the operations on the code's objects), or nothing (a turn of a loop, an
   operation of the JDK's own).
3. **A history is the trace of a run.** `runs T known history` is defined as: `history` is the sequence of
   events of some run of the machine. It is no longer a conjunction of laws.

Then:

- **B** is not a second machine. It is the machine as a function: `Scala/Run.v` picks, at each step, one of
  the steps the relation allows, and a lemma says so (as `oprun_sound` says today for operations). `Frames.v`
  goes; what `OxRunSuite` runs is that function.
- **C**'s laws are no longer the definition of an execution. Section 3 says what they become.
- `Bridge/` goes: there is nothing to bridge.

## 3. What the laws of `Conforms` become

There are two ways, and the choice decides how much work the change is.

**D1. The laws stay, as theorems.** `conforms` stays as it is stated, and one theorem proves it of every trace
of the machine. `Meets.v`, `WalkCalls.v`, `Live.v` and the proofs of every example stay as they are.

- This is the theorem `Bridge/` proves today of **B**. Its proof would be moved onto the one machine. Most of
  `Bridge.v`, `Kept.v`, `Stages.v`, `Heap.v` and `Names.v` (about 2,100 lines) is that proof, and it does not
  get shorter because the machine has a different name.
- What goes: `Frames.v` and the parts of `Checks.v` and `Steps.v` that restate the machine (about 900 lines).
- What is gained: one machine. A triple and a claim about a history are about the same runs.

**D2. The laws go; the rules are proven on traces.** The rules of `Meets.v` and `Live.v` (one rule for each
thing a call's program does next) are proven directly of the machine's traces, where "the events of a call are
the steps of its program" holds by how a frame runs. `WalkCalls.v` (590 lines), whose lemmas derive that from
the laws, goes with `Bridge/`.

- What goes: `Bridge/` (3,246 lines), the laws in `Conforms.v` (about 300 lines), `WalkCalls.v` (590), and
  most of `Witness*.v` (916 lines; section 4.4).
- What is rewritten: the proofs of the rules in `Meets.v` (484 lines) and `Live.v` (610). Their statements
  can stay, so the proofs of the examples can stay.
- What is new: the two things section 4.1 and 4.2 describe, which D1 does not need.

## 4. What is not known yet

### 4.1 Histories that do not start at `main`

A model's claim is about any execution in which the code's methods are called: by callers that are not the
code, in any order, with any arguments the types allow, among any other events. The laws of **C** say nothing
of who calls. The machine runs a closed program from its start.

For D2, "the trace of some run" must cover those histories. The machine needs a thread that stands for
everything outside the code: at any step it may call any method of the code on any object with any arguments,
and a call of what is outside the code may give any value its assumptions allow. `Chaos` and `ExtCall` are
close to this but are not it: `Chaos` marks the state as gone wrong, and a caller from outside must not.

Not known: how to state "any arguments the types allow" for a caller from outside without a typing judgement
for values (today the laws say it call by call, through the naming and `Reading`).

D1 does not need this: the laws stay the interface, and the theorem is "every trace meets them", as today.

### 4.2 Time and liveness

A history is a function from `Z`. It has no first moment and may go on for ever. `Live.v` proves that
something happens eventually, from assumptions about what the other actors do. A trace of the machine is a
list, or a run that goes on for ever if the definition is coinductive.

Not known: the definition of an infinite run that `Live.v`'s rules can be proven on, and how its fairness is
stated. D1 does not need this either.

### 4.3 What a step may assume of the values

`Frames.v` takes a step only where `Checks.v` passes: a value is of the type the code says, an object named
is of its class, a variable is read as the one field it is. The laws promise the same of an execution, and the
rules of `Meets.v` use it (a call gives a value of the class its signature names).

On one machine these checks are either steps that go wrong where they fail (and every theorem is about runs in
which nothing goes wrong, as in `Sep/Adequacy.v`), or a typing invariant proven once of every run. The first
is small. The second is a type-soundness proof for the statements, which the library does not have.

### 4.4 Executions written out

`Code/Witness*.v` (916 lines) show that a model's assumptions can hold together: an execution is written out
event by event and shown to meet the laws. With D2 a witness is a run: it is computed by `Scala/Run.v`, and
its trace is an execution by definition. The tactics that check each law of a written history would go.

Not checked: whether every witness the examples have today is the trace of a run that the function in
`Run.v` produces (a witness can order the threads' steps in a way the function's scheduler would have to be
told).

### 4.5 The rules that exist on A

Changing `step` changes what `Rules/Total.v` (`ends`), `Sep/Wp.v` and `Sep/Rules.v` are proven from. With
frames, `ends_call` is no longer "the program of the closure, then the rest" by one unfolding: it is a push,
the callee's run, and a pop. The rules' statements can stay; their proofs (about 900 lines in `Total.v`,
`Wp.v`, `Rules.v` and `Adequacy.v`) are redone, and the logic's language (`Sep/Lang.v`) has the frames in its
expressions.

A way to keep those proofs: keep today's `step` as it is and define the trace on it by marking where a call
begins and ends inside the program (a program constructor for "a call ends here"). Then no frames are needed,
`and_then (program_of c arg) k` stays the step of a call, and only `Done` at the end of a callee's program
gives the response event. Not checked: whether a `return` that leaves a method, an exception, and a thread
started inside a call are all marked correctly this way.

## 5. A way to do it in steps

Each step leaves the library checking.

1. **Events on the machine (no frames).** Add the event of a step to `Machine.step`, with a marker for the end
   of a call (section 4.5). `Total`, `Triple` and `Sep` ignore the event. Size: `Machine.v`, `Prog.v`, and the
   proofs that take `step` apart. Risk: low to moderate.
2. **`Frames` is the machine, run.** Prove that the function in `Frames.v` picks steps of `Machine.step` and
   writes the same events. Then **B** is **A** as a function, by a theorem. Size: one simulation proof. This
   closes the first gap of section 1.
3. **D1: `machine_conforms` on the one machine.** Move the proof in `Bridge/` from `Frames` to `Machine`.
   `Frames.v` and the restating parts of `Checks.v` and `Steps.v` go. After this step there is one machine, and
   the laws are theorems about it.
4. **Decide D2.** With steps 1 to 3 done, the questions of sections 4.1 and 4.2 can be tried on one rule of
   `Meets.v` and one of `Live.v` before anything is removed.

Steps 1 to 3 remove the second machine (about 900 lines) and relate everything that is proven to one account
of running. They do not remove `Bridge/`'s proof. Only D2 does that, and D2 depends on answers this document
does not have.

## 6. What to decide

1. Whether one machine is worth steps 1 to 3 on its own: about 900 lines fewer, one simulation proof more,
   and the proofs of `Total` and `Sep` touched.
2. Whether to try D2 after that, on one rule first.
3. Whether the checks of section 4.3 are steps that go wrong, or a typing invariant.

My reading: steps 1 and 2 are the part with a clear gain and a bounded cost, because they join **A** and
**B** by a theorem, which the library lacks today. D2 is the part that removes the most, and it is the part I
cannot size without a prototype of the caller from outside (4.1).
