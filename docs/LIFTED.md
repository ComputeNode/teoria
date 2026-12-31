# A class given as code: structures and `FrSpec`

The code at the bottom of the refinement graph is given in one of two ways: code written with the DSL
(`define`), and a class of plain Scala (`lifted[Class]`). This document is about the second: a class
implementing a trait, read from its TASTy into A-normal form as the model is built ([CODE.md](CODE.md)). A
statement about a member of the class is a statement about what that code computes on the machine CODE.md
specifies. The class stays the Scala it is, and the JVM runs it.

Statements, and the contracts of types, are written with the DSL: a statement needs `forall` and `exists`, which
have no Scala value, so the one language that says them says everything that is stated. Plain Scala is the code;
the DSL is what is said of it.

## The pipeline

```text
Scala source
   │  scalac
   ▼
class file ──────────► the JVM      (what production runs, and what evaluates an example)
TASTy (the class as it was typed, bodies included)
   │  the reader (`dsl.compiled.source`): each file as a tree, unchanged
   ▼
trees ──► functions in A-normal form (`core.anf.Normalize`) ──► `FrFlowGen/<Model>/Code/`
                                                                (the code Rocq proves things of)
```

The files read are the class's and those of the classes its code names. The trait a structure is declared by is
not among them.

Beside the code, FrFlow reads the class's shape, and no body (`dsl.compiled.steps.ClassCode`, over
`scala3-tasty-inspector`, which a project that builds a model names as a dependency):

- the trait the class implements, and the record its state is: named as the trait, one field for each
  parameter of the constructor, each with its type's `FrSpec` (found in the type's companion, `Specs`);
- each member's method, by the name the code read gives it, and whether a call may change the object
  (`update`);
- the structures the class holds (the fields whose type is a structure), and the members of them that each
  method's code calls (`Called`).

A type in the state that has no `FrSpec` is a `NotRead`, naming the file and line. A function the normalisation
does not read is listed with the reason and left out; a call of it may do anything (CODE.md, section 3).

No macro runs where the class is lifted, no Scala is generated, and no compiler option is needed: the input is
the TASTy the Scala compiler wrote beside the class file, so FrFlow never resolves a name or an overload
itself. A class in a library's jar is read the same way.

## What a member is, in Rocq and on the JVM

A member's word (`limits_authorise`) is a function on typed values: of the structure and the member's inputs,
the result, and of an `update` member the structure after it.

- **In Rocq** a claim that mentions a member is asked of every function the member's method computes
  ("A claim proven of the code as it runs", below). This needs a reading of each type the member takes, gives
  and holds. A member over a type with no reading is refused when the model is built (`MemberNotRead`).
- **On the JVM** an example is evaluated by calling the class's own method (`OnJvm`): the state is an object of
  the class, made from its fields' values, and the result and the fields after the call are what the example
  is judged by. An example about one schedule of other calls (`call.among(between)`, `call.steps`) is run by
  the class too (`Scheduled`): each structure the class holds is behind a stand-in that, before each call the
  member makes of it but the first, puts the held structures in the state the schedule gives. Rocq is not
  asked about such an example.

So a class is read once, into A-normal form. What a statement's own terms are (the DSL's, `core.term`) is
unchanged: a statement is lowered to Rocq, and evaluated in Scala, as it was.

**What is trusted.** The Scala compiler and the JVM, and Rocq's kernel; the reading of TASTy into A-normal
form, the program each statement is and the machine that runs it, which are tested against the JVM and not
proven (CODE.md, section 12); that inputs are data (no `null`, strings well formed); and the assumptions the
developer accepted.

**How the reading is tested.** `frflow.eval.agree` holds classes with a member for each kind of Scala read, and
one that changes state and holds two structures. Each member is run on the JVM on drawn inputs, and the result
(and the state after) is stated as an example (`AgreeExamples`, in `sbt test`). Rocq must show the same of the
code read (`AgreeRocqSuite`, in `sbt rocqTest`) where the member has its model lemma, must not show the
opposite, and must show the opposite of a result the class does not give. It covers the classes written there
on the inputs drawn, not every program.

## `FrSpec`: a type's spec and contract

Every type a class's state holds, and every type a member takes or gives, must have an `FrSpec`. It is the type's `RocqType` (what the type is in the
term language and in the prover) with its contract: the rule every value of the type meets.

```scala
final case class Order(id: OrderId, sku: Sku, units: BigInt, amount: BigInt)

object Order:
  given FrSpec[Order] = FrSpec.derived[Order].where(o => o.units > 0 && o.amount > 0)
```

- `derives FrSpec` (or `FrSpec.derived[T]`) gives a case class or an enum its spec with no contract, as
  `derives RocqType` gives its `RocqType`. The standard types' specs are given (`Boolean`, `BigInt`, `Int`, `Long`,
  `Char`, `String`, `Unit`, and `List`, `Option`, `Set`, `Map`, pairs and `Either` of types that have one).
- An id has a type of its own: `opaque type PaymentId = String` with
  `object PaymentId extends FrSpec.Opaque[PaymentId, String]`, both at the top level of one file. The companion
  makes a value (`PaymentId("p1")`), reads it (`id.value`) and gives the spec, that of the type it is over: Scala
  tells a payment's id from a card's, and the term language and Rocq read each as the string it is.
- `where(v => …)` states the contract with the DSL, over a `Term` of the type: its fields, the DSL's operations,
  `forall` and `exists`. It is what a statement's formula is written in.
- `contractOf[T]` is the contract as a node's formula, `always[T]` of the rule. The developer decides it as any
  statement: an assumption for a type whose values come from outside, a claim for one the code makes (Rocq then
  proves every value the covered code makes meets it, `made_`). From there it is FrFlow's `always[T]`: a hypothesis
  of every statement about such values, and what the tests' generated values meet.

A spec does not put its contract into the model by itself: only the developer's signed decisions do, so a contract
enters when a node states it.

## What Scala is read

A method's body is read as CODE.md specifies: its sections 4 to 7 list the statements and the operations of the
machine, and section 13 what it does not do. Nothing more is asked of a body for the class to be given as a
structure's code. What limits a member is its types:

- the class's state holds values of types that have an `FrSpec`;
- a member's inputs, its result and the state have a reading (the table under "A claim proven of the code as it
  runs"): `Boolean`, `BigInt`, `Int`, `Long`, `Char`, `String`, `Unit`, a list, an option, a pair, a case
  class, an enum, an opaque type over one of these, and the class given for a structure.

[ROCQ.md](ROCQ.md) says how a statement's terms read in Rocq.

## Services: code that changes a store

A service method that changes state is read the way Aeneas reads `&mut`: the state passed in and returned, with no
state monad. A service is written as a structure: a Declaration of a trait, defined by a class.
[The link shortener](../examples/links/README.md) is one such structure, three members with claims on each and on
how they relate; [the payment stream](../examples/payments/README.md) is a processor over three services, proven
through redelivery, a crash at any step and a second instance. The files compile with capture and separation
checking; what uses the checkers is experimental (`-experimental` for the project, or `@experimental` on the
definitions).

### A structure: a value with members

A structure is a value with members, some of them functions. A trait says what members it has, a `Declaration` of
the trait's type is the structure in the model, the claims are on that word through its members, and a class that
implements the trait is its Definition. The word is logic's: the trait is a signature, the claims a theory over
it, the class a structure the theory is proven of. A service is written as one.

```scala
trait Links extends caps.Mutable:                                      // the members: nothing of FrFlow's
  update def shorten(url: Url): Code
  def resolve(code: Code): Option[Url]
  update def remove(code: Code): Unit

object Links:
  val shortener = Declaration[Links]("the link shortener: …")         // the structure in the model
  val shortenedCodeResolves = Node.claim("The code a URL is given leads to that URL.")(
    forall((u: Term[Url]) => shortener.shorten(u).andThen(code => shortener.resolve(code)) === some(u)))

final class RetiringLinks(var issued: List[Link], var retired: List[Code]) extends Links: …   // a value for it

FrModel("Shortener")(…, shortener.define(lifted[RetiringLinks]))
```

- `Declaration[T]` of a trait of the developer's is typed by the trait's members: each is called in a statement
  as the trait declares it and gives a `Call`. A `Call` is the member's result (`result`); `after` is the
  structure once it is made; `in(state)` makes it on a given state of the structure; called plainly it is made on
  the structure as it stands (`limits.current`). Each member is a word of its own (`limits_authorise`): a
  function of the structure that gives the result, and of an `update` member the structure after it.
- A trait with a member that changes it extends Scala's `caps.Mutable` and marks that member `update`, in a file
  with capture and separation checking. A trait no member changes extends nothing (`trait Pricing { def
  price(item: Item): BigInt }`): it is taken for a structure when it is not sealed, has no `FrSpec` of its own,
  and its members are over domain types. Any other type declared is a plain word.
- A claim is said of the structure in every state: "the structure as it stands" is a variable the claim is closed
  over. So a claim is one that code holding the structure can rely on, whatever state it holds it in; and a fact
  of every state ("no card is over its limit") is stated as what each call keeps.
- `lifted[C].withCodeOf[D]` reads the class with the code of the place `D` was compiled into (a library the
  class calls into, named by one of its classes): a call into it runs the code read there. Without it, a call
  into another place is a call outside the code.
- `lifted[RecordedLimits]` reads the class from the TASTy the Scala compiler wrote beside its class file, as
  the model is built ("The pipeline", above). Its state is a record named as the trait, a field for each of the
  constructor's. `limits.define(…)` gives each member's word its method of the code read, and Rocq proves the
  code meets every claim that mentions the member ("A claim proven of the code as it runs", below). An example
  is evaluated by calling the class on the JVM.
- A class made with other structures is given their words, in the order its constructor takes them:
  `lifted[StreamPaymentHandler](limits, ledger, offsets)`. A call of a member of a structure it holds is a call
  of the method the class given for that structure has for it; the claims on what is held are stated as the
  holder's claim's parts (`.refines`), and it is proven from them ("A class that holds structures", below). One
  class is given for a trait in a model: the trait's record is that class's fields.
- A claim on a structure made of others is said through their interfaces, asked as it has them:
  `ledger.posted(p.id).in(handler.handle(p).after)` is `posted` of the ledger the handler holds, after the call,
  and a structure read as it stands beside its holder (`ledger.total` beside `handler.handle(p)`) is the one
  held. So a trait needs no member for the proofs' sake: `PaymentHandler` has `handle` alone, and what a claim
  needs more than once ("a payment is applied") is a definition in the model. Which structure holds which is said
  where the class is lifted with their words; one read as it stands beside two holders is refused.
- Holding composes, so what is passed to a constructor is reached however far down. A counter's class is given a
  basket, whose class is given a price list: `pricing.price(i).in(counter.ring(i).after)` is the price list of the
  basket the counter holds, and `pricing.price(i)` beside `counter.ring(i)` is the same one as it stands. In Rocq
  it is each holding's word applied in turn (`basket_holds_pricing (counter_holds_basket counter)`), a word being
  the class's field read. `basket.in(state)` is a held structure whole, as its holder has it, for saying the way
  one holder at a time (`pricing.in(basket.in(counter.current))`); a structure held more than one way from a
  holder is refused until the way is said. Such a claim is proven from the claims on what is held, which are
  stated as its parts (`.refines`). The test model is `CounterModel`, proven in `PricesRocqSuite`.
- A member that changes the structure takes steps: a class that holds no structure makes its change in one, a
  class made of structures takes one for each call it makes of a member that changes one of them. `call.steps`
  is each step, the structure as the step found it and as it left it; a crash leaves the structure as one of
  them did. `call.amongOthers(run => …)` says what holds of every call made among other callers, who may act
  before each step; `run.steps` is its steps and `run.others` what the others did before each, for a claim to
  say what it takes of them. What it takes, a claim over the structure's own steps shows it grants. Where the
  member's values all have a reading, this is stated over the code as it runs ("A call among other callers",
  below).
- `call.among(between)` is the call under one schedule, for an example: the others leave the structure as
  `between` says before a step, by the step's number. It is run by the class on the JVM (`Scheduled`), where a
  step is each call the class makes of what it holds (a query too) and nobody acts before the first. Rocq is
  not asked about it; what holds under every schedule is a claim (`amongOthers`).
- An example gives a state as an object of the class:
  `limits.holding(RecordedLimits(BigInt(100), Nil))`, and a schedule as `limits.nobody.updated(BigInt(2), left)`.
  The evaluator holds a state as its fields' values, so two states are equal when their fields are.
- A member no claim mentions has its code (an example may call it), and nothing is proven of it.
- A structure's states are typed by the structure's name (`limits.State`, `limits.Schedule`), not by its trait:
  Scala's capture checking reads a `caps.Mutable` trait named in a type as a capability.

A structure no class is read for is `provided` (`ledger.provided`, listed in the model as a Definition is): one
from a library or behind a remote call, known by what is assumed of it (`Node.assumption`, said of it in every
state as a claim is). A class that holds it is read and proven from those assumptions: a call of one of its
members is a call outside the code, passed in a proof by the hypothesis that the member is the model's word of
it and changes that object alone (`docs/SEMANTICS.md`, section 7.2). A state of such a structure is what its
object holds, unread. That the assumptions can hold is asked of Rocq once for the model (`consistent_<i>`), and
is proven by hand where no witness is found. An example of code that calls such a member is not run.

Not built in this shape: two classes for one trait in one model.

### A claim proven of the code as it runs

A claim that mentions a member of a class is stated over the code read into A-normal form
([CODE.md](CODE.md)). Every value the member takes, gives and holds has a reading.

**Readings** (`FrFlow/Code/Reading.v`, `ReadingEnums.v`; generated `FrFlowGen/<Model>/Readings.v`). A reading of
a type `X` reads a value of the machine, in a heap, as a value of `X`, or not at all. The generated file has one
per type of the model that has one:

| Scala | Read as |
|---|---|
| `String`, an opaque type over it | `string` |
| `BigInt` | `Z` |
| `Int`, `Long`, `Char` | `Z`: the number it is (a `Char`, the number of its code unit) |
| `Boolean` | `Prop` |
| `Unit` | `unit` |
| `List[A]`, `Option[A]`, a pair | the list, option or pair of what `A` is read as |
| a case class, the class given for a structure | a record: an object of the class, each field read |
| a structure given no class | what its object holds, unread: its fields, each a name and a value |
| an enum | an inductive type: an object of the class of one of its cases; of a case with no field, the object the enum's module holds for it |

The code read adds, subtracts and compares `Int`s and `Long`s as the JVM does, wrapping around; a statement
compares two of them for equality only, since the `Z` it reads them as does not wrap.

A type with no reading: an array, a map, a set, `Either`, a tuple of three or more, a function, a sealed
trait with an `object` among its cases. A member that takes, gives or holds a value of such a type is refused when
the model is built (`MemberNotRead`).

*A case with no field* (`Delivery.Collected`) is one object. Scala makes it when the enum's module
(`Delivery$`) is initialised and keeps it in the module's field of the case's name; a `match` on it compares
objects (the Scala 3 Reference, "Enumerations"). The machine does the same, so the reading speaks of the module:
the generated `e_<Type>` says where the module's object is, the module's class, the class of those objects and
the cases' names, and a value is read as the case whose field of the module holds it (`ReadingEnums.r_cases`).
Such a reading is only meaningful where the module is initialised (`Reading.cases_made`), and that is part of
what a call is taken from (below).

**The statement.** A claim is a proposition over functions on typed values, one function for each member it
mentions (`<node>_claim`). A member that does not change its object is a function `State -> args -> Result`;
one that does (`update`) is `State -> args -> Result * State`. The obligation asks the claim of every function
a method of the code computes:

```coq
Definition commitMovesPast_Obl_impl : Prop :=
  forall (committed : ConsumerOffsets -> Z) (commit : ConsumerOffsets -> Z -> unit * ConsumerOffsets),
  Computes.computed Code_offsets_committed (fun state arguments => (committed state, state)) ->
  Computes.computed Code_offsets_commit (fun state arguments => commit state (fst arguments)) ->
  commitMovesPast_claim committed commit.
```

`Code_offsets_commit` is the method as the model's generated file of readings describes it
(`FrFlowGen/<Model>/Readings.v`, a `Computes.method`): what runs a call of the code, the method by the name the
code's module gives it, and how the object, the arguments and the result are read as typed values.

```coq
Definition Code_offsets_commit :=
  Computes.Method_of Code_run r_ConsumerOffsets (Computes.p_cons Reading.r_Z Computes.p_nil) Reading.r_unit
    CommittedOffset.commit.
```

`Computes.computed` (`FrFlow/Code/Computes.v`) is said over the machine's runs alone. A *call* of a method is a
run in which one thread calls it, alone, from a state where the object and the arguments are read as typed
values and the module of every enum those readings speak of is initialised (`Computes.ready`), and which
returns a result and leaves the object read as typed values. A call made before such a module was first named
is not among them: nothing is claimed of it. A function is *computed* by the
method when, of every object and arguments some call is of, what the function gives is what one of those calls
gave and left.

**The proof** is written by hand, in the node's proof file. A statement over the code that has no proof is left
open at once (`frflow_by_hand`); no search is run on it. A proof may use either of the following, or both.

1. *Go through the code.* A lemma about a call names the code as `Code_run`, a method and a class by the names
   the code's module gives them (`CommittedOffset.commit`, `CommittedOffset.class`), and no more than it needs:
   `evaluates Code_run method receiver arguments property` and `evaluates_to … value` say what a call that only
   computes gives, whichever thread makes it and whatever the state, which it leaves as it was; a receiver of a
   class without fields is any `object Class.class`. A call that reads or changes the state is stated with
   `total Code_run thread (Code_run (Method method) (VList (receiver :: arguments))) state post`, which names
   the thread and the state. The rules of `FrFlow/Rules/AloneRules.v` and the tactics of `FrFlow/Rules/Alone.v`
   take a function of the code step by step, from a state in which its arguments are read; each reads the code
   from the goal: `alone_enter` (a method, from its first step), `alone_run` (as far as
   the code goes by itself), `alone_branch`, `alone_called` and `alone_called_as` (a call, by a lemma proven of
   what it runs; the second where the call names a trait's member), `alone_into` (a call, run in place),
   `alone_compare` and `alone_compared` (two objects of different classes compared, by the first's `equals`),
   `alone_assign` (a field written), `alone_make`, `alone_made` and `alone_parent` (an object made),
   `alone_entering` and `alone_reentered` (a class's initialisation, begun by the thread and met again by it),
   `alone_init_among` (the initialiser of an object of a class written in a method), `alone_end`. A value read as an enum is taken apart by `read_enum`, a goal for each case, and what a call
   takes of an enum's module by `cased_open`. `FrFlow/Rules/Collections.v` has
   the rule of each operation of a list that takes a function (`alone_find`, `alone_filter`, `alone_exists`,
   `alone_map`, `alone_fold`, `alone_contains`).
2. *Name a function and prove it is what the method computes.* `Computes.models` says that every call of the
   method from a readable state ends with what a named function gives. Where it is proven, any function the
   method computes is that one (`Computes.computed_model`), and the claim is then a statement about a function
   written in Rocq. The shared lemmas of a model (`Proofs/<Model>/Lemmas.v`) hold these: for each member a lemma
   that it is modelled (`Lemmas_<member>_runs`) and the equation that follows, its model lemma
   (`Lemmas_Model_<member>`, the member named as statements bind it: `Lemmas_Model_limits_authorise`).

   A function with a recursion is written in `Lemmas.v` itself (`Definition`, `Fixpoint`), the one file of
   proofs that may hold one; no generated statement mentions it.
3. *State a contract and prove it of every call.* `Computes.meets M requires ensures` says that every call of
   the method from a readable state that meets `requires` ends, with a result and an object after it that meet
   `ensures`. What any function the method computes gives then meets it (`Computes.computed_meets`). No
   function is named.

The second and the third are tools, not requirements: the statement mentions neither a named function nor a
contract. `modules/testing/src/test/rocq/Proofs/Sorting/sortedAscends.v` proves one claim both ways.

**Examples and conditions.** An example, and a condition shown possible, about such a member are asked the same
way: of every function the code computes for it (`Whole/Spec.v`, `forall member…, Computes.computed … ->`).
FrFlow's automation does not go through code, so Rocq
decides such a statement only where it is told what the code computes: where every member the statement
reaches has a model lemma, each is replaced by the function its lemma gives (`frflow_modelled`, `modelled_by`,
in `FrFlow/Code/Computes.v`), a member before the members its code calls, and the statement is then decided as
one about functions written in Rocq. Where a member has none, an example is not tried and a condition is not
shown. A model lemma is of the member and of the members its method calls, each taken to be
computed by its method:

```coq
Lemma Lemmas_Model_handler_handle handle authorise post commit :
  Computes.computed Code_handler_handle (fun state arguments => handle state (fst arguments)) ->
  Computes.computed Code_limits_authorise (fun state arguments => authorise state (fst arguments)) -> … ->
  forall s p, handle s p = ….
```

What is met through model lemmas counts only while every shared lemma is proven.

**A class that holds structures.** Where the holder's own member is stated over the code, so is each member of a
held structure that the claim or one of its parts mentions: it is tied to the code of the class given for that
structure. The parts' claims are hypotheses about those same functions, so a holder's claim is proven from them:

```coq
Lemma moneyIsConserved_Proofs_impl : moneyIsConserved_Obl_impl.
Proof.
  unfold moneyIsConserved_Obl_impl, moneyIsConserved_claim.
  intros total handle post Ctotal Chandle Cpost keeps h p.
  destruct Lemmas_authorise_computed as [authorise Cauth]. destruct Lemmas_commit_computed as [commit Ccommit].
  rewrite !(Lemmas_Model_handler_handle _ _ _ _ Chandle Cauth Cpost Ccommit).
  unfold streamPaymentHandler_ledger_held. cbn.
  destruct (classic (fst (authorise (PaymentHandler_limits h) p))) as [yes | no].
  - rewrite (ite_true _ _ _ yes). apply keeps.
  - rewrite (ite_false _ _ _ no). reflexivity.
Qed.
```

`Lemmas_Model_handler_handle` says what `handle` computes by any functions the code of the limits, the ledger and the
offsets computes; it is proven once, by going through `handle`'s code and applying at each call the lemma about
that method's run (its result, the object after it, and that every object of another class is as it was). `keeps`
is the part `postKeepsTotal`, said of `post`. The claim is proven of the classes the model gives: a structure
held is the class given for it, not any structure that meets the claims on it.

**A call among other callers.** `call.amongOthers(run => body)` is a word of the member,
`<structure>_<member>_amongOthers`, applied to the state, the arguments and `body` as a function of the run. In
an obligation asked of the code the word stands as what the code's runs say (`Computes.among_all`):

```coq
noStepMakesMoney_claim
  (fun state argument0 => Computes.among_all Code_handler_handle
     (Computes.calls_of Code_table [Member "payments.RecordedLimits" "authorise" …; …])
     (Computes.vals Code_table) state (argument0, tt))
  ledger_total streamPaymentHandler_ledger_held
```

- *A step* is a call of a member that changes a structure the class holds (`Computes.calls_of`, by the methods
  of the classes given for them); of a class that holds none, the call of the member itself.
- *A run among others* (`FrFlow/Rules/Among.v`, `among`) is the thread's run on the machine in which, at each
  step, the others move first and the step then runs alone to its return. Between two steps the thread moves as
  the machine does. The run tells, for each step, the state the thread had come to, the state the others left
  and the state the step left.
- *What is taken of the others' moves* (`Computes.left_by`), and nothing more: the state they leave is one the
  thread can go on from; every object is still there, of its class, each field the code declares a `val`
  holding what it held (`Computes.vals`; the Scala Language Specification, 4.1); the arguments are read as
  they were; the object is read as a typed value. What a claim takes beyond this it says of `run.others`.
- `Computes.among_all st a B`: every such run of the member, on an object and arguments read as `st` and `a`,
  that returns gives a result; the result, the object after, the steps and the others' moves are read as typed
  values (`run`: `((result, after), (steps, others))`, a step from the object the others left to the object
  the step left, a move from the object the thread had come to); and `B` holds of them.

The proof is by rely and guarantee (Jones, "Tentative steps toward a development method for interfering
programs", 1983). `Total.total` takes what is relied on of the others and guaranteed of each step
(`Total.interference`): a call that is no step runs in place, and a step is proven from every state the others
may leave, with its guarantee (`Total.total_apart`). `Computes.among_rg` gives `among_all` from the method gone
through under them: in every run in which each of the others' moves is one relied on, each step is one
guaranteed. The tactics of `FrFlow/Rules/Alone.v` for it: `among_moved` (the others move: what is read again,
and what a `val` still holds), `among_called_as` (a step, by a lemma proven of what it runs alone),
`among_guarantee`. Of a member that is its own step, `Computes.among_one` gives `among_all` from the function
the method computes: the others move once, before it.

Three things differ from a schedule of an example (`call.among(between)`): the others may act before the first
step too; what they leave is held to what is listed above, where a schedule may name any state; and only the
calls that change a held structure are steps.

**A call through a trait.** The trait a structure is declared by is not among the files read. A member called
through it (`limits.authorise(payment)`, `limits.dailyLimit`) is run as the method the object's class has for
it, or as the read of the value the class holds under that name (a `val` implements a member without parameters,
SLS 5.1.4); on an object of no class of the code it is a call outside the code (`Prims.call_override`).

## Compared with Aeneas, and with Stainless

[Aeneas](https://github.com/AeneasVerif/aeneas) reads Rust's MIR after borrow checking and turns loans into
values passed and returned, so the pure translation of an imperative program is a consequence of the type
system. Scala's counterpart is experimental (capture and separation checking, which the traits of structures
use); beyond it purity is a convention. So FrFlow does not translate a class into a pure function: the class is
kept as code the machine runs, with a heap, and the pure function a claim speaks of is one the proof shows
the method computes (`Computes.computed`). Stainless verifies a fragment of Scala ("PureScala") against contract
annotations on the functions; here the proofs are in the repository beside the refinement graph, in Rocq, and
the property proven is the claims of the graph above the code.

## What is not built yet

1. **A developer's own class run against the code read.** FrFlow's suite runs its own classes on the JVM and
   holds Rocq to what they gave (above). `check` does the same only on a project's examples: it does not draw
   inputs for each member.
2. **Recursion in a `define`.** The term language has no fixed point (iteration is a list's operations). A
   method of a class may call itself: its code is run step by step.
3. **A function outside a class.** A decision rule that is not a member of a structure is written with the DSL
   (`define`). Reading a plain function from its TASTy, as a class is, is not built.
4. **Members known by their contract.** A method whose body is not read (a library's): a call of it is a call
   outside the code, of which nothing is known unless the model says it. A word can be given such a method
   (`capitals.outside((s: String) => s.toUpperCase)`): it is taken to be a function of what it is given that
   changes nothing, and a statement about a class whose code calls it takes that as a hypothesis
   (`docs/SEMANTICS.md`, section 7.1). A structure given no class is the same for an object with state
   (section 7.2). Not built: such a statement of a class of a library itself (an `Iterator`); showing an example of such code in Rocq, which has no program for the method.
5. **More of code that changes state.** Not yet: a search for the schedule that breaks a contract, and a
   contract over two calls at once (a call among others is read one call at a time).
6. **More readings.** An array, a map, a set, `Either`, a tuple of three or more: a member over one of
   them is refused. A statement has no order and no arithmetic on an `Int`, a `Long` or a `Char`. That an enum's module, once named, holds its cases as `e_<Type>` says is not proven by
   FrFlow: it is what a call is taken from. It can be proven of a model's enum by running the module's
   initialiser (`Proofs/Rates/Lemmas.v`, `Lemmas_Delivery_made`, in FrFlow's tests); no obligation asks it.
7. **More of other callers.** A claim over other callers (`call.amongOthers`) is stated over the code as it
   runs. A schedule of an example (`call.among(between)`) and the steps of a call not made among others
   (`call.steps`) are run by the class on the JVM, and Rocq is not asked about them. The other callers act only
   before a step, a step being a whole call of a held structure's member: callers that are threads of the
   machine, acting inside a step, are not built. Nothing is proven of whether a call among others returns, and
   a condition said inside `amongOthers` (`A` in `A implies B`) is not shown possible: no run of the code is
   exhibited for it.
8. **One meaning of an example.** An example is evaluated by the class on the JVM and, in Rocq, shown of the
   code read. What holds the two together is the suites that compare the machine with the JVM (CODE.md,
   section 12) and `AgreeRocqSuite`, not a proof.

## Where the code is

| What | Where |
|---|---|
| `FrSpec`, `Contract`, `contractOf` | `modules/dsl/src/main/scala/frflow/dsl/lifted/` |
| `lifted[Class]`, `holding`: a class read from its TASTy as the model is built | `modules/dsl/src/main/scala/frflow/dsl/compiled/` (`source`: the trees; `steps`: the class's shape) |
| The code in A-normal form | `modules/core/src/main/scala/frflow/core/anf/`; [CODE.md](CODE.md) |
| A member run by its class on the JVM, alone and among a schedule's calls | `modules/dsl/src/main/scala/frflow/dsl/lifted/steps/` (`OnJvm`, `Scheduled`) |
| A statement's term language and its interpreters | `modules/core/src/main/scala/frflow/core/term/` (`algebra`, `language`, `interpret`, `optimize`) |
| The prover's syntax, the lowering into it, its interpreters | `modules/proof/src/main/scala/frflow/proof/prover/` (`ast`, `term`, `lower`) and `proof/rocq/` |
| A structure's Declaration, `Call`, `State` | `modules/dsl/src/main/scala/frflow/dsl/structure/`; `StructureSuite`, `FrSpecSuite` |
| What a method of the code computes; readings; rules for code run by one thread | `modules/proof/rocq/FrFlow/Code/` (`Computes.v`, `Reading.v`, `ReadingFacts.v`, `ReadingEnums.v`, `ReadingTactics.v`) and `FrFlow/Rules/` (`Total.v`, `AloneRules.v`, `Alone.v`, `Collections.v`, `Sequential.v`) |
| Which members are stated over the code, and the generated readings | `modules/proof/src/main/scala/frflow/proof/terms/` (`Computes`), `core/analysis/ReadAs.scala`, `proof/rocq/ReadingsModule.scala`; `ComputedSuite` |
| A service proven of its claims | `examples/links/`; `LinksSuite`; `LinksRocqSuite` and the other Rocq suites in `frflow.project.services` |
| Services proven among other calls | `examples/payments/`; `PaymentsSuite`; `PaymentsRocqSuite` |
