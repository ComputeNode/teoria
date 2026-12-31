package frflow.proof.prover.lower

import cats.syntax.all.*
import frflow.core.code.{Effect, Method}
import frflow.core.name.{KbName, SymbolName, TypeName}
import frflow.proof.prover.ast.{Binding, Names, ProverName, Syntax}
import frflow.core.analysis.ReadAs
import frflow.proof.terms.{Among, Computes, Stated}

/** That a member of a structure is what a method of the code read computes (`FrFlow/Code/Computes.v`):
  * `(Computes.computed Code_<member> (fun state arguments => …))`, the first the method as the model's module of
  * readings describes it (`rocq.ReadingsModule`), the last the member as the library takes one: from the state and
  * the arguments, one pair inside another, the result and the state after. A member that only asks leaves the
  * state as it was. The library's names are written with the module each is in, so that no name of the model is
  * read as one.
  */
final class LowerComputes[E](kb: KbName, naming: Naming)(using syntax: Syntax[E]):
  private val atoms = new Atoms(syntax)
  import atoms.{call, const}

  def apply(c: Computes): E =
    val (st, a) =
      (Naming.helper("state", Set.empty), Naming.helper("arguments", Set.empty)).tupled.runA(naming).value
    val asked = call(syntax.name(Names.ident(c.member.value)), syntax.name(st) :: c.takes.indices.toList.map(i =>
      syntax.dot(List.fill(i)("2").foldLeft(syntax.name(a))(syntax.dot(_, _)), "1")))
    val gives = if c.method.effect == Effect.Changes then asked else syntax.tuple(List(asked, syntax.name(st)))
    call(const("FrFlow.Code.Computes.computed"), List(described(c),
      syntax.paren(syntax.fun(List(Binding.Bare(st), Binding.Bare(a)), gives))))

  /** The member's method as the model's module of readings describes it: what runs each call, how the object,
    * the arguments and the result are read, and the method.
    */
  private def described(c: Computes): E =
    syntax.const(Names.path(kb.value, "Code", LowerComputes.described(c.member).text))

  private def member(m: Method): E =
    call(const("FrFlow.Scala.Tree.Member"), List(m.owner, m.name, m.signature).map(syntax.str))

  /** What holds of every call of a member made among other calls (`Computes.among_all`), as a function of the
    * state, each argument and what is asked of such a call: `(fun state argument0 … => Computes.among_all
    * Code_<member> (Computes.calls_of K.Code.table [steps]) (Computes.vals K.Code.table) state (argument0, (…,
    * tt)))`. A step is a call of one of `steps`; what the other calls leave as it was of an object is each field
    * the code declares a `val`.
    */
  def among(a: Among): E =
    val (st, as) = (Naming.helper("state", Set.empty),
      a.member.takes.indices.toList.traverse(i => Naming.helper(s"argument$i", Set.empty))).tupled.runA(naming).value
    val table = syntax.const(Names.path(kb.value, "Code", "table"))
    val args = as.foldRight(syntax.name(Names.builtin("()")))((x, rest) => syntax.tuple(List(syntax.name(x), rest)))
    syntax.paren(syntax.fun((st :: as).map(Binding.Bare(_)), call(const("FrFlow.Code.Computes.among_all"),
      List(described(a.member),
        call(const("FrFlow.Code.Computes.calls_of"), List(table, syntax.listLit(a.steps.map(member)))),
        call(const("FrFlow.Code.Computes.vals"), List(table)), syntax.name(st), args))))

  /** That a word is what a definition from outside the code gives (`FrFlow/Code/Assumed.v`):
    * `(Assumed.function_of K.Code.Code_run library "label" readings reading (fun given => word given.1 …))`: of
    * the library the statement binds, the definition is that function of the values it is given, one pair inside
    * another. Of a member of a structure given no class, `(Assumed.member_of … "label" "class" readings reading
    * (fun state given => …))`: what the member gives and the state it leaves, of the state and the values given.
    */
  def stated(s: Stated): E =
    val (st, given_) =
      (Naming.helper("state", Set.empty), Naming.helper("given", Set.empty)).tupled.runA(naming).value
    val taken = s.takes.indices.toList.map(i =>
      syntax.dot(List.fill(i)("2").foldLeft(syntax.name(given_))(syntax.dot(_, _)), "1"))
    val readings = s.takes.foldRight(const("FrFlow.Code.Computes.p_nil"))((r, rest) =>
      call(const("FrFlow.Code.Computes.p_cons"), List(reading(r), rest)))
    val word = syntax.name(Names.ident(s.word.value))
    val leading = List(syntax.const(Names.path(kb.value, "Code", "run")), syntax.name(LowerComputes.library),
      syntax.str(s.label))
    s.on.fold(call(const("FrFlow.Code.Assumed.function_of"), leading ++ List(readings, reading(s.gives),
      syntax.paren(syntax.fun(List(Binding.Bare(given_)), call(word, taken)))))) { cls =>
      val asked = call(word, syntax.name(st) :: taken)
      val gives = if s.changes then asked else syntax.tuple(List(asked, syntax.name(st)))
      call(const("FrFlow.Code.Assumed.member_of"), leading ++ List(syntax.str(cls), readings, reading(s.gives),
        syntax.paren(syntax.fun(List(Binding.Bare(st), Binding.Bare(given_)), gives))))
    }

  /** A reading, from the library's and the model's own of its domain types (`r_<Type>`). */
  def reading(r: ReadAs): E = r match
    case ReadAs.Number       => const("FrFlow.Code.Reading.r_Z")
    case ReadAs.Int32        => const("FrFlow.Code.Reading.r_int")
    case ReadAs.Int64        => const("FrFlow.Code.Reading.r_long")
    case ReadAs.Text         => const("FrFlow.Code.Reading.r_string")
    case ReadAs.Truth        => const("FrFlow.Code.Reading.r_prop")
    case ReadAs.Nothing      => const("FrFlow.Code.Reading.r_unit")
    case ReadAs.ListOf(a)    => call(const("FrFlow.Code.Reading.r_list"), List(reading(a)))
    case ReadAs.OptionOf(a)  => call(const("FrFlow.Code.Reading.r_option"), List(reading(a)))
    case ReadAs.PairOf(a, b) => call(const("FrFlow.Code.Reading.r_pair"), List(reading(a), reading(b)))
    case ReadAs.Data(n)      => syntax.const(List(LowerComputes.reading(n)))
    case ReadAs.Unread(n)    => syntax.const(List(LowerComputes.reading(n)))

object LowerComputes:
  /** The name of the description of a member's method, as the model's module of readings declares it. */
  def described(member: SymbolName): ProverName = Names.ident(member.value)

  /** The library a statement binds where it binds a word that a definition from outside gives. */
  val library: ProverName = Names.builtin("the_library")

  /** Its binder, before the words: what the statement takes of them, and of the code read, is of that library
    * (`FrFlow/Rules/Total.v`, `library`).
    */
  def ofLibrary[E](using syntax: Syntax[E]): Binding[E] =
    Binding.Explicit(library, new Atoms(syntax).const("FrFlow.Rules.Total.library"))

  /** The name of a domain type's reading, as the model's module of readings declares it. */
  def reading(n: TypeName): ProverName = Names.builtin("r_" + Names.ident(n.value).text)
