# Using FrFlow

The reference for the DSL, the command line and what it checks. The [README](../README.md) explains the idea;
[DAG.md](DAG.md) is the design of the graph.

FrFlow is in two layers. [FrFlow (core)](#frflow-core) is the method and its tools: the graph, the proofs, the
decisions, the CLI and the web view, used by a developer with no AI. [With an AI agent](#with-an-ai-agent) is a layer
on top, which a project enables, for an agent that proposes the nodes and writes the code and proofs.

## FrFlow (core)

### Running

Requirements: JDK 17+, sbt, and Rocq 9 (`rocq` on the `PATH`, or `FRFLOW_ROCQ`; `opam install rocq-prover`). One
compile of a module may use `FRFLOW_ROCQ_MEMORY` megabytes (4000 when not given): a proof search that outgrows it is
reported of its lemma. `FRFLOW_ROCQ_JOBS` compiles run at once (one fewer than the machine's processors when not
given). `bin/frflow PROJECT COMMAND`
runs a project's CLI on the terminal, with colors and the interactive review, compiling with sbt on first use and
after a change; `sbt "PROJECT/run COMMAND"` runs it through sbt, plain. `--help` lists the commands. A project is
`examples/PROJECT`; FrFlow's own (`links`, `payments`, `ox`) are there too.

FrFlow's own tests: `sbt test` runs the fast ones (under a minute); the ones that run Rocq end to end (tagged `Rocq`)
run with `sbt rocqTest`; `sbt testAll` runs both. Per module, `sbt core/test`, `sbt project/test` and so on; eval's
is `sbt evaluation/test`, since `eval/…` is sbt's own command (it would evaluate the rest as Scala).

Run sbt and `bin/frflow` from the build's root (the directory holding `build.sbt`). A model records the files its
nodes, code and vocabulary are written in when it is compiled, relative to the directory the compiler runs in, and
the CLI makes them relative to the project's directory when it runs, from the directory it runs in; both are the
build's root under `bin/frflow`, `sbt "PROJECT/run …"` and `serve`. A run from another directory (an IDE's run
configuration, say) would place them wrongly: `status` would warn of the model's own files as ungoverned.

### Commands

| | command | what it does |
|---|---|---|
| read | `tree [NODE]` | the graph from the roots (or from NODE): each node's mark, kind, review state and statement |
| | `show NODE [--full]`, `diff NODE` | a node in about a screen (`--full`: all of it); what moved since it was decided |
| | `inbox`, `find WORDS\|PATH` | what waits for the developer, in the order to decide it; the nodes that govern a file, or mention some words |
| | `stands [NODE]` | what the node, or each root, stands on at the bottom: the assumptions it is proven from, and the claims below it that are not proven |
| | `outside` | the definitions from outside the code read calls: those a word of the model is given (`capitals.outside(…)`, a structure given no class), each taken to be the word, which nothing proves; then those the model states nothing of |
| decide | `review` | decide what waits, node by node: `[a]ccept [r]eject [s]kip [v]iew [q]uit` |
| | `accept NODE... [--revisit NODE...]`, `reject NODE`, `confirm`, `revisit NODE`, `gone NODE` | one decision, with `-m REASON`; asked to confirm on a terminal, `--yes` without one |
| | `deciders --as NAME`, `rebase` | list your key as the project's first decider; accept the ledger as it reads now as where its history starts |
| prove | `render`, `check [NODE]`, `scaffold NODE` | write the Rocq; prove each node, recording the results; stubs for what the last check left open |
| | `status`, `ci`, `export` | the tree, the warnings and the summary (exit 1 unless complete); `check` then `status`; the snapshot `.frflow/kb.json` |

`--as NAME` names who decides (default: `FRFLOW_AS`); `FRFLOW_ROOT` overrides the project's directory, and
`FRFLOW_SEED` the searches' seed (a number, or `fresh`). The commands that decide, and the web view, ask for it when
neither is set. The web view is not a command: it is an sbt task, `sbt "PROJECT/serve [--port N] [--as NAME]"`
([Web view](#web-view)).

### Starting a project

1. `sbt "frflowInit NAME --as YOU"` sets up an empty project in `examples/NAME`: a FrModel with no nodes, its main
   object, a class for its examples, its line in `build.sbt`, and, with `--as`, the deciders' list naming your key
   (`.frflow/deciders`, signed by it: commit it). Then `sbt reload`.
2. Write the root statements: a small set of claims, each one idea, in the domain's words, over `Declaration`s where
   the purpose is more general than the code.
3. Refine each into parts that together imply it, down to claims about the code, and give each `Definition` its
   meaning. `check` proves each step; `review` decides each node, parents first.

A project's README is ordinary documentation: FrFlow neither reads nor tracks it. The decided statement of the
purpose is the roots and their refinements.

### Output and exit codes

On a terminal the output has colors and Unicode and fits the terminal's width: formulas, diffs and decisions wrap,
other lines are cut (`show --full` shows them whole). `--plain`, `NO_COLOR` or `TERM=dumb` turn this off. Off a
terminal (CI, agents, a pipe) the output is plain ASCII and no line is cut. `--json` on `check` and `status` prints
the result as JSON.

Each node's mark: `+` proven, `x` fails, `o` not proven, `?` not checked yet, `-` nothing to prove, `!` to
decide.

Exit codes: 0 fine; 1 something is not accepted or proven, or a decision was refused; 2 a usage error or an unknown
node; 3 no Rocq.

### Statements

A model imports one facade, `import frflow.*`. There are three kinds of node (owner's decisions §15), each named by the
`val` it is assigned to:

| Kind | Written | Checked |
|---|---|---|
| claim | `Node.claim(statement)(formula)`; one with no parents is a root | proven in Rocq from its parts (`complete`), or of the proven code it mentions (`impl`) |
| assumption | `Node.assumption(statement)(formula)` | trusted: the world outside the code, an outside system's promise, what comes from outside; Rocq takes it as given |
| design | `Node.design(statement)(files*)` | none: a decision about code no proof covers; a change to the files it governs brings it back |

Edges: `.refines(parents*)` makes a node a part of each parent (several parents, several roots: a directed acyclic
graph), and `.from(parts*)` on a claim says the same from the other side, where the claim is stated ("this is
proven from these"; a part may be declared after the claim); `.assuming(assumptions*)` lists the assumptions its check rests on, which FrFlow derives and checks
(`PremiseMissing`, `PremiseNotNeeded`); `.replaces(other)` marks an alternative, so accepting one rejects the other.
`.about(kind)` says what an assumption is about, in the model's own words (the JDK, who uses the code): nothing is
checked by it, and a model lists its assumptions by it (`examples/ox` writes its README's list from it). `stands
[NODE]` prints what a node, or each root, stands on at the bottom: the assumptions it is proven from, and the
claims below it that are not proven.
A claim of `always` placed with `.refines` is a **rule** below the statement it serves, not a part of its step: Rocq
has its rule of every value already, and `show` lists it under "Rules it uses". A node has no reason field: why it
holds is the reason given with its signed decision.

Statements are about two kinds of values:

| Value | Written | What it is |
|---|---|---|
| `Declaration` | `val booked = Declaration[List[Booking]]("the bookings made, as the world stands")`, `val granted = Declaration[(RoomBookings, Booking) => Boolean]("…")` | a word of the model, of any type: what statements speak of and code calls. One the model gives no meaning is known by what the statements say of it; called by code, it is a function from outside |
| `Definition` | `granted.define { (held, request) => … }`, `book.define(bookIfGranted)` | a Declaration with a meaning (a subtype of it), listed in the FrModel beside the nodes; a word gets one, once |
| `define { … }` | `val free = define { (bookings: Term[List[Booking]], request: Term[Booking]) => … }` | a Definition declared and defined at once, named as its val, up to six inputs: a definition in Rocq, run as Scala by the evaluator |
| `stated { … }` | `val viewFollows = stated { (lib: Term[Library], p: Term[PersonId], d: Term[DocId]) => mayView(p, d) === letsView(lib, p, d) }` | a define whose body may apply a Declaration, so a statement can name a line over Declarations; used only in statements, as a Declaration is (plain code or a `define` calling it does not compile); a definition in Rocq taking the Declarations it applies |

Quantifiers: `forall((x: Term[A]) => …)`, every possible value (to six variables); `exists((x: Term[A]) => …)`, some
value (to six variables); and `always`, every value that the code FrFlow covers can produce:
`always[T](x => …)` of a type (every value of `T` that can be made). What always holds of a variable's type is a
premise below a `forall` and a conjunct below an `exists` (`exists b, bookingsEndAfterStart b /\ …`). An `always` is a
node's whole formula, one rule per node.

### Writing formulas

Formulas and proven code are terms: a `Term[A]` is an expression of type `A`, printed as Rocq for the proofs and
evaluated as Scala for the examples and the searches. A domain type is a case class or an enum that `derives RocqType`.
Lambda parameters are annotated (`(b: Term[Booking]) => …`), so the term knows its type; FrFlow reads their names off
the lambda.

| Write | For | In Rocq |
|---|---|---|
| `x === y`, `x =!= y` | equality (`==` between terms does not compile) | `=`, `<>` |
| `&&`, `\|\|`, `!`, `a implies b` | logic; `implies` is a word, so `a && b implies c` is `(a && b) implies c` | `/\`, `\/`, `~`, `->` |
| `b.start`, `make[RoomBookings](room, bookings)`, `b.updated(_.end, e)` | a field, a record built from terms, a copy with one field changed | `room_of b`, `RoomBookings_mk`, `with_end b e` |
| `when(c)(a).otherwise(b)` | a conditional on a term (a term has no truth value while the formula is built) | `ite c a b` |
| `e.on[Event.Expired](at => …)` | a match on an enum, its cases named, `.type` for a case without fields | `match` |
| `let(v)(x => …)` | a value shared, named | `let x := v in …` |
| `some(x)`, `none[A]`, `o.getOrElse(d)`, `o.isDefined`, `o.forall(…)`, `o.exists(…)` | options | `option` |
| `o.fold(d)(x => …)`, and as its fold: `o.map(…)`, `o.filter(…)`, `o.filterNot(…)`, `o.contains(x)`, `o.isEmpty`, `o.toList` | an option's value, or `d` | `match o with \| None => … \| Some x => … end` |
| `xs.forall(…)`, `exists`, `filter`, `map`, `foldLeft`, `contains`, `isEmpty`, `length`, `::`, `++`, `:+` | lists | `list` |
| `xs.pairwise(r)`, `xs.allDistinct` | `r` of every two elements, the earlier first; no element twice | `List_Pairwise`, `NoDup` |
| `m.get(k)`, `m.getOrElse(k, d)`, `m.updated(k, v)`, `s.contains(x)`, `s.union(t)` | maps and sets (not iterated) | functions `K -> option V`, `A -> Prop` |
| `+`, `-`, `<`, `<=`, `>`, `>=` on `BigInt` | arithmetic; an `Int` literal is a `Term[BigInt]` where one is expected | `Z` |
| `===`, `=!=` on `Int`, `Long`, `Char` | equality only: Scala's wrap around, and the `Z` they are read as does not | `Z` |

A define is called by name (`covers(b, t)`) and passed where a function is expected (`held.pairwise(apart)`,
`xs.forall(isOpen)`).

### Structures

A value with members (a service, a store) is a structure: a trait of the developer's, and `Declaration[Trait]("…")`
typed by its members. In a statement, `limits.authorise(p).result` is what a call gives, `.after` the structure
after it, `.in(state)` the same from a given state, `limits.current` the structure as it stands, and
`.amongOthers(run => …)` every step of the call among other calls. A claim on a structure is said of the structure
in every state. A claim on a class that holds one asks it as the holder has it
(`ledger.total.in(handler.handle(p).after)`), and so of a structure that one holds in turn, however far down;
`ledger.in(state)` is the held structure whole, as a state of its holder has it.

What a statement may not say, refused where it is written: an `always` inside a formula. FrFlow states safety
properties: "eventually" is out of scope for now.

### Giving a Declaration its meaning

Each is a Definition of the Declaration, listed in the FrModel beside its nodes
(`FrModel("Shortener")(shortenIsIdempotent, …, shortener.define(lifted[RetiringLinks]))`); `kb.defining(…)` is the same model with more
listed.

| Written | Code | Claims mentioning it are |
|---|---|---|
| `granted.define(grantIfFree)`, `granted.define { (held, request) => … }`, `limits.define(lifted[RecordedLimits])` | a `define`, lifted code, a define written there, or a class read for a structure | proven of the code in Rocq |
| `load.define(lifted[DoubledLoad].withCodeOf[Doubling])` | a class read with the code of another place it calls into: the directory or jar `Doubling` was compiled into | proven of the code in Rocq, the code read there included |
| `trashKeeps.defineValue(BigInt(30 * 86400))` | a value | stated with the value |
| `grants.provided` | a value given where the code runs | stated for every value provided |
| `warehouse.provided`, of a structure | no class is read: an object from a library or behind a remote call | stated for every such object; a statement about a class that holds it takes that each member it calls is the model's word of it and changes that object alone |
| `capitals.outside((s: String) => s.toUpperCase)` | a definition from outside the code: the function written is one call of it on its parameters | stated for every function the definition may be; a statement about code read that calls it takes that the definition is that function and changes nothing, which nothing proves; the word gives a number, a text, a truth value or nothing |

A `define` is its own meaning, and needs no listing. `.withGenerator(gen.describedAs("…"))` gives the searches' values of a type
(`Gen.oneOf`, `for` over generators); the values drawn meet every `always` on their type.

**A type's contract.** Every type of a value in compiled code has an `FrSpec`: the type's `RocqType` with its
contract, a rule over the value written with the DSL (`where`); `derives FrSpec` gives one with no contract. A node
states the contract (`contractOf[T]`, an `always[T]`):

```scala
final case class Booking(room: String, start: BigInt, end: BigInt)
object Booking:
  given FrSpec[Booking] = FrSpec.derived[Booking].where(b => b.start < b.end)

val bookingsEndAfterStart = Node.assumption("Every booking ends after it starts.")(contractOf[Booking])
```

**Plain Scala, compiled.** A service is written as one value, a structure: a trait of its
members (a `caps.Mutable` when a member changes it, a plain trait when none does), `Declaration[Trait]("…")` typed
by them (`limits.authorise(p).result`, `.after`, `.in(state)`,
`.steps`, `.amongOthers(run => …)`), claims on that word, and its Definition `limits.define(lifted[Class])`,
the class that implements it, read from its TASTy as the model is built, which Rocq proves meets them
([the link shortener](../examples/links/README.md), [LIFTED.md](LIFTED.md) "A structure: a value with members").

**Values from outside.** Statements are about values, never about a function's inputs. What comes from outside has a
type, and what is trusted of it is an assumption of `always` on that type
(`Node.assumption("Every booking ends after it starts.")(always[Booking](b => b.start < b.end))`). Every value covered
code makes or stores of that type is still proven to meet it, so an assumption cannot hide a bug in the code.

### What Rocq proves

`check` writes the model's Rocq under `rocq/FrFlowGen/<Model>/` and compiles it with `rocq compile`, each module
after those it imports; what it compiles is kept under `rocq/_build/`, and a module is compiled again only when its
text, or that of a module it imports, changed. Each node's obligations:

| Obligation | Of | Says |
|---|---|---|
| `complete` | a claim with parts | its parts, with the assumptions it lists, imply it |
| `needed_<part>` | each part | the step needs it |
| `impl` | a claim mentioning proven code | the code meets it, its parts and the claims about what the code calls as hypotheses |
| `root_impl` | the roots | the code meets them, through the claims saying what each Declaration is |
| `made_<maker>` | an `always[T]` | every value a proven define makes of `T` meets it |
| `outside` | a claim of `always[T]` whose `T`s come from outside | what is assumed of them gives it |
| `consistent_<i>` | each group of statements at the bottom sharing an open value | some meaning of every open value makes them all hold |
| `inhabited_<node>`, `satisfiable_<i>_<node>` | an `always`; a condition `A` in `A implies B` | some value meets it; it can hold |
| `example_<set>_<i>` | each example: the `i`th of its class (`example_GrantedExamples_0`), a try | for every meaning of what it mentions, the claims constraining them give its fact |
| `example_<set>_<i>_opposite` | each example, a try | the same claims give its negation: they contradict it |

The tries (`vacuous`, `restates`, `clash`, `unsat`, `idle`) look for a statement that says nothing, restates its
part, contradicts another, or holds whatever is done; each is reported as shown or not shown. They are tried again
only when what they state changed (the node, its parts, what those mention): a change to a proof or to FrFlow's
library tries nothing again, and removing `rocq/_build/` tries everything again. Of a step proven by hand, no
`needed_<part>` is tried: it is automation's to show, of a step automation proves. A step Rocq does not
prove is "open", with what Rocq said; one refuted is "failed", with the case Rocq confirms.

A proof FrFlow's tactics do not find is written by hand in `rocq/Proofs/<Model>/<node>.v`: a lemma
`<node>_Proofs_<obligation>` stating `<node>_Obl_<obligation>` proves that obligation. `scaffold NODE` writes a stub
for each obligation the last check left open. Lemmas shared between proofs go in `rocq/Proofs/<Model>/Lemmas.v`, which
may also hold functions written by hand that its lemmas speak of (`Definition`, `Fixpoint`: a model of a method). A
proof file holds imports and lemmas with their proofs, nothing else (no `Axiom`, no `Admitted`), and what each proof
rests on is audited (`Print Assumptions`): classical logic and extensionality only. Generated Rocq is never edited;
`rocq/_CoqProject` lets an editor open a proof file against what the last check compiled.

A claim about a member of a class whose values all have a reading is stated over the class's code as it runs, and is
proven by hand ([LIFTED.md](LIFTED.md), "A claim proven of the code as it runs"): `Lemmas.v` holds, for each method,
a lemma that goes through its code (`Lemmas_<member>_runs`) and the function it computes, its model lemma
(`Lemmas_Model_<member>`, as `limits_authorise`), and a claim's proof file rewrites with the second. Rocq shows an
example or a condition about such members through their model lemmas; one about a member with none is not
shown. `examples/links` and `examples/payments` are written this way.

**Consistency gates the proof.** A group not proven is a failure: the whole model's proof is red, and so is every
statement proven from parts over a Declaration while a group below it is not proven. Witnesses are derived where they
can be (an equation, a bound, a fixed value, proven code); otherwise the group is proven by hand
(`consistent_<i>` in a proof file).

### Examples

Examples are ordinary tests beside the model, read by `check` and checked against the code and, in Rocq, against the
claims:

```scala
class LinksExamples extends FrFlowExamples(links):
  private val one = shortener.holding(RetiringLinks(List(Link(Code(0), home)), Nil))

  example("a URL shortened again: its code, and nothing changed"):
    val asked = shortener.shorten(home).in(one)
    (asked.result is Code(0)) && asked.changesNothing
```

`example(name, d := v)` sets a provided Definition's value; such an example is checked in Scala only. An example
whose values break a rule on their type is refused. Nothing depends on examples: the theory and its Rocq are the same
without them. Each comes to one of three outcomes:

- `+` it passes: the code holds it, and Rocq shows the claims give it (or a proof file proves it);
- `o` the claims do not decide it within the budget, and the code does not fail it: reported and counted apart
  ("Examples: 10/99 pass; 89 not decided by the claims"), no failure;
- `x` it fails: the code does not hold it, or Rocq shows the claims contradict it (its `_opposite`), or shows both
  it and its opposite (the claims are inconsistent there): `check` and `status` exit 1.

A fact only about Declarations has no code to run: the claims giving it, it passes.

An example the claims do not decide is not wrong: leave it as it is (a proof of `example_<set>_<i>` in
`Proofs/<Model>/Whole.v` decides it). Each class of examples is made with its constructor without arguments (an
`object`, as it is); `status` warns of each class among the test classes it cannot make, and why. It cannot tell
which model such a class is of (it cannot make it to ask), so a class of examples the tests make with arguments (a
parametrised set, for a variant of the model) turns `status` red: give it a constructor without arguments too, on
the model as written, or keep it out of the test classes `check` reads (a suite's own test sources, not the
model's). Two classes of one
model of one name are refused (their theorems would be one). In a project `init` made, the examples also run with `sbt PROJECT/test` (FrFlow's test framework,
which `init` adds). FrFlow's own are not run that way: their model projects (`linksModel`, …) have no test
framework, since testing's tests depend on them; their examples run in testing's `ExamplesSuite` (`sbt test`).

### Decisions

The developer decides every node. Whoever writes a node proposes it; only a decision signed by a listed decider's key
accepts it. `.frflow/ledger.json` holds each decision: who, the reason, the alternatives rejected, the commit, a
signature, and the decision before it.

- **Who decides.** `.frflow/deciders` lists the keys whose decisions count, signed by a listed key, and is committed;
  a decision by a key not listed there, or not verified, does not count, and `status` says so. The key is kept
  outside the repository (`~/.config/frflow/signing.key`, or `FRFLOW_KEY`).
- **Order.** A node waits until what it rests on is accepted; a parent is decided before its parts, a premise before
  what assumes it.
- **Mechanical decisions.** A node under review whose own content did not change, that Rocq proves again: one batch,
  `confirm`.
- **Refused.** A decision on a node that moved since the developer saw it; a reason of fewer than three words;
  a decider not listed; a ledger whose committed
  history was rewritten (a listed decider runs `rebase`).

A decision binds the reason to the hash of what the developer saw. Whatever moves under it brings the node back, with
the cause:

| Cause | What moved |
|---|---|
| `self` | what the node says: its statement, its formula, the meaning of what it mentions |
| `above` | the meaning of what it rests on |
| `parts` | its list of parts |
| `code` | the code it governs: the files of a design |
| `revisit` | the developer said a change elsewhere may affect it |
| `merged` | two branches decided it, and the merge kept both |

Rewording a statement whose formula is unchanged does not cascade below; a change of meaning does. Accepting a change
lists the decisions below it that it acts on, and the developer marks those it may affect (`--revisit`).

### What is trusted, and the limits

Trusted: the assumptions and the design decisions the developer accepted; FrFlow's reading of the code and its
translation to Rocq, which are tested and not proven (by the examples, and by FrFlow's own suite, which runs classes
on the JVM against the Rocq read from them: [LIFTED.md](LIFTED.md)). Not
modelled: liveness ("eventually"), time, values inside a map, a set or a function reached by an `always[T]`
(refused).

### Warnings

`status` exits 1 unless every node is accepted and proven, consistency is proven, and there is no warning. The
warnings:

- no signing key; `.frflow/deciders` not as committed; the ledger's base not committed; a decision that does not count;
- a source file governed by two nodes, or by none (the model's own files aside: where its nodes, its FrModel and
  the code given its Definitions are written, and a file holding only vocabulary, each Declaration, Definition,
  `define` and domain type recording its name and file, and each helper whose result type is written `Term[…]` (or
  a function returning one) counting as vocabulary); a governed file that does not exist (`show` marks it missing
  under the design's "Files it governs");
- a proof file of no node;
- consistency not proven;
- a node nothing checks; a node that restates its part.

### CI

Committed: the Scala, `.frflow/ledger.json`, `.frflow/deciders`, `.frflow/ledger-base` (after a rebase), the agent
layer's records if used, and `rocq/Proofs`; the rest is derived (`.frflow/checks.json`, `kb.json`,
`rocq/FrFlowGen`, `rocq/_build`). CI runs `ci`, caching `.frflow/checks.json` and `rocq/_build`, so only what changed
is proven again.

```
bin/frflow NAME ci
```

FrFlow's own CI (`.github/workflows/ci.yml`) runs the size budgets (`bin/budget.py modules examples`), `sbt test` and
`sbt rocqTest`.

### Web view

`sbt "PROJECT/serve [--port N] [--as NAME]"` serves the developer's flow in a browser, from the project's main object
in a JVM of its own: the graph with each node's state, a node with its diff since it was decided, the inbox, and the
decisions with their reasons. It listens on localhost (port 8765 by default) and prints a link with a random token,
which every route asks for. A layer on top adds its routes, behind the same token, and its script.

The page is a client of the same API as the CLI (`FrFlowApi`), so a decision is signed and recorded as `accept`
records it, and the CLI can run beside it. Once the model's sources change, the page says so and refuses decisions
until it is restarted.

### Modules

One sbt project each, under `modules/`, each with its own top package (`frflow.<module>`) and its name as sbt id, but
`eval`'s, `evaluation` (`eval` is an sbt command); the module graph is in
`build.sbt`, and what each may name of another in `project/architecture.conf`, which core's `ArchitectureSuite` checks:

```text
   core ◄── dsl ◄── eval ◄── testing        (facade `frflow.*` in eval)
    ▲  ▲
    │  └── proof
    └───── decision
   wire ─► proof, decision, eval
   project ─► proof, testing, decision, wire
   api ─► project ;  cli, web ─► api ;  agent ─► cli, web
```

- `core`: names, types, the term algebras and their interpreters, the IR, statements, validation, checking,
  consistency.
- `dsl`: what a model is written in: terms, nodes, flows, state models, the FrModel, the macros; elaboration.
- `proof`: obligations, the generated AST and its Rocq printer, lowering, layout, reading Rocq's report, the judges;
  the Rocq library (`modules/proof/rocq`).
- `eval`: the Scala meaning of terms, examples, flows run on models; the facade `frflow.*`.
- `testing`: generators, the witness and refutation searches, the examples' test framework.
- `decision`: content, the ledger, the deciders, review, the rule of each command.
- `wire`: the files under `.frflow/` and the snapshot, with explicit codecs.
- `project` (package `frflow.project`): the imperative shell: the project's files, Rocq, git, the keys and the
  ledger, each with a live and an in-memory interpreter; the analysis; check, status, decide and export.
- `api`: `Reading`, `Deciding` and `Proving` over a project, and the views; front ends see nothing else.
- `cli`, `web`: the command line (`FrFlowApp`, the composition root) and the web view.
- `agent`: the AI agent's layer, on top of `cli` and `web`. No other module depends on it.

FrFlow's examples are projects under `examples/<name>`, each in two sbt projects so FrFlow's suites can test it
with no cycle in the build: its model (`<name>Model`: `src/main`, its examples in `src/test`, its proofs in
`rocq/Proofs`), which testing's tests depend on, and its command line (`<name>`, its main object in `app`). The
shortener and the payment stream are checked whole in Rocq by `LinksRocqSuite` and `PaymentsRocqSuite` (project's
tests, `sbt rocqTest`).

## With an AI agent

The agent layer (`modules/agent`, package `frflow.agent`) adds what an agent working in the project needs: its
commands, the developer's requests to it, the conversation the idea comes from, and their parts of `inbox`, `show`,
`review`, `status` and the web view. It keeps its own files, `.frflow/requests.json` and `.frflow/conversation.json`;
the core does not read them. The agent's rules are in [`.claude/skills/frflow/SKILL.md`](../.claude/skills/frflow/SKILL.md).

### Enabling it

A project enables it on its main object, and depends on the module in `build.sbt` (`example(NAME)` does, by default;
`example(NAME, layers = Nil)` does not):

```scala
object toyCli extends frflow.cli.FrFlowApp(frModel, root = "examples/toy", extensions = List(frflow.agent.Agent))
```

`sbt "frflowInitAgent NAME --as YOU"` sets up a new project this way. The layer is an `Extension` of the core's: a
`CliExtension` (its commands, and what it adds to a view) and a `WebExtension` (its routes and script).

### Its commands

| | command | what it does |
|---|---|---|
| developer | `ask NODE TEXT`, `ask --idea TEXT`, `close REQUEST...` | ask the agent for a change; close an answer read |
| | `conversation` | what you told the agent, its questions with the answers it assumed, and yours |
| | `review` | also offers to ask the agent for a change instead of deciding |
| agent | `said TEXT`, `asked QUESTION --assume ANSWER`, `replied QUESTION TEXT` | record the conversation the idea comes from |
| | `context NODE` | everything on a node (`show --full`), with its requests |
| | `answer REQUEST\|NODE TEXT` | reply to a request, or tell the developer of work they did not ask for |

A node asked of the agent waits with the agent, not in the developer's queue, until it answers or the node changes.
A rejected node, and a revisit, are listed for the agent in `inbox`.

### Starting a project with the agent

1. `sbt "frflowInitAgent NAME --as YOU"` sets up an empty project with the agent layer.
2. The developer tells the agent the idea in chat. The agent asks what it needs, a few questions at a time, each with
   the answer it assumes, and records the conversation as it goes (`said`, `asked`, `replied`), in
   `.frflow/conversation.json`. It is a record, not a decision, and no file refers to it.
3. The agent drafts the project's README from the conversation and proposes the roots and their first parts. The
   developer decides each node; the README is ordinary documentation.

### In the web view

With the layer, the page lists the agent's open questions (answered in chat) and the requests, offers to ask the
agent for a change on a node or on the whole idea, and shows the nodes with the agent. Agents use the CLI, not the web
view.
