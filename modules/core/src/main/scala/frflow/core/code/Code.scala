package frflow.core.code

import frflow.core.expr.Value
import frflow.core.name.{DefName, SymbolName}

/** What is known of the classes code mentions, read from their class files: the classes of the JDK whose objects
  * are known by their identity (they keep `Object`'s `equals`), the classes of what is thrown, the one method
  * of each interface a function can be taken as (`"java.lang.Runnable run "`), and the classes outside the JDK
  * that are below a class known by its identity, or are functions of Scala's (an object of the code may be of
  * one), and the classes above a Scala `object` the code names (that object is a value of them).
  */
final case class ClassFacts(identities: List[String], throwables: List[String], functions: List[String],
    heirs: List[String], objects: List[String]):
  def ++(more: ClassFacts): ClassFacts = ClassFacts((identities ++ more.identities).distinct.sorted,
    (throwables ++ more.throwables).distinct.sorted, (functions ++ more.functions).distinct.sorted,
    (heirs ++ more.heirs).distinct.sorted, (objects ++ more.objects).distinct.sorted)

object ClassFacts:
  val none: ClassFacts = ClassFacts(Nil, Nil, Nil, Nil, Nil)

/** A file of code read from its TASTy: its name, the tree it holds, and what is known of the classes it
  * mentions.
  */
final case class ReadUnit(name: String, tree: Datum, classes: ClassFacts)

/** What a call of a method may do to the object it is called on: it only asks of it, or it may change it. */
enum Effect:
  case Asks, Changes

/** A method of a class of the code read, as the code names it (`Member owner name signature`), and what a call of
  * it may do to its object.
  */
final case class Method(owner: String, name: String, signature: String, effect: Effect)

/** What gives a Definition its meaning (owner §15): proven code (a define), a member of a class whose code is
  * read (`Computed`: what the method of that code computes, in every statement asked of the code; `calls` are the
  * members of the structures the class holds that the method's code calls; `onJvm` is the class's own method,
  * called with the state and the inputs as Scala holds them), a value fixed in the model, a value provided where
  * the code runs (bound by examples, passed in production), an execution of code read from its TASTy
  * (`Executing`: every statement about it is stated of an execution of that code, and Rocq says what that is), or
  * what holds of every call of a member made among other calls (`Among`: the member's word, and the words of the
  * members a call of which is one of its steps), or a member run among the calls one schedule gives
  * (`Scheduled`: the class's own method, run on the JVM with the others' doings put between its steps; what an
  * example about one interleaving is judged by, and nothing in Rocq says what it gives), or what a definition
  * from outside the code gives (`Outside`: the definition as the code read names it, and that definition itself,
  * called on the JVM; it is assumed to be a function of what it is given that changes nothing, and a statement
  * about code that calls it takes that), or a member of a structure given no class (`Member`: the member as the
  * code read names it; a statement about code that calls it takes that the member is the word, of the object's
  * state and what it is given, and changes that object alone).
  */
enum Code:
  case Proven(define: DefName)
  case Computed(method: Method, units: List[ReadUnit], calls: List[SymbolName], onJvm: List[Any] => Any)
  case Valued(value: Value)
  case Provided
  case Executing(units: List[ReadUnit])
  case Among(member: SymbolName, steps: List[SymbolName])
  case Scheduled(member: SymbolName, onJvm: List[Any] => Any)
  case Outside(method: Method, onJvm: List[Any] => Any)
  case Member(method: Method)

  /** The define that says what it gives, if any. */
  def proven: Option[DefName] = this match
    case Proven(d) => Some(d)
    case _         => None

  /** The proven code as it is named where it is shown: a define's name, a method of the code read as
    * `Class.method`.
    */
  def named: Option[String] = this match
    case Proven(d)            => Some(d.value)
    case Computed(m, _, _, _) => Some(s"${m.owner.split('.').last.stripSuffix("$")}.${m.name}")
    case _                    => None

  /** Whether it is a member of a class of the code read: the code says what it gives. */
  def codeAlone: Boolean = this match
    case Computed(_, _, _, _) => true
    case _                    => false

  /** Whether proven code says what it gives: a define, or the code read alone. */
  def coded: Boolean = proven.nonEmpty || codeAlone

  /** Whether it is a value from outside the model: one provided where the code runs, what a definition from
    * outside the code gives, or a member of a structure given no class.
    */
  def provided: Boolean = this match
    case Provided | Outside(_, _) | Member(_) => true
    case _                                    => false
