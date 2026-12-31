package frflow.core.analysis

import frflow.core.code.{Code, Effect, Method}
import frflow.core.expr.{Binder, Value}
import frflow.core.{Kb, Lang}
import frflow.core.name.{DefName, NodeId, SourceText, SymbolName, TypeName, VarId}
import frflow.core.Nodes.*
import frflow.core.spec.Written
import frflow.core.term.language.{Final, Sym}
import frflow.core.ty.Ty
import frflow.core.vocab.{Define, DefineForm, Sort}

/** One theory per problem of the vocabulary and of the two kinds of values. */
object ValueCases:
  private def id(s: String) = NodeId(s)
  private def name(s: String) = SymbolName(s)
  private val root = plain("root")
  private val test = Ty.FnOf(List(Lang.big), Ty.Bool)

  /** `∀ x, d(x)`. */
  def holdsOf(id: String, d: String): frflow.core.spec.Node = claim(id)(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.forall[BigInt]("x", Lang.big)(x => l.call(l.sym[BigInt => Boolean](d, test), x))))

  /** A define over one number calling the symbol `d` on it. */
  def calling(define: String, d: String): Define =
    val x = Binder(VarId.level(0), "x", Lang.big)
    val body: Final[Boolean] = [T[_]] => (s: Sym[T]) => s.app(s.param[BigInt => Boolean](name(d), test), s.free(x))
    Define(DefName(define), Written.lambda(List(x), body, SourceText(define)), DefineForm.Function)

  private val connected = claim("connected")(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.s.eq(l.sym[String]("connection", Ty.Str), l.str("db"))))

  /** `top` is proven of `grant`'s code, which calls `free`, from a part about `free` and one about nothing. */
  val proven: Kb = Kb.of(holdsOf("top", "granted"), holdsOf("aboutFree", "free"), plain("stray"))
    .naming(definition("granted", test), definition("free", test))
    .declaring(_.copy(defines = List(calling("grant", "free"))))
    .coding(name("granted") -> Code.Proven(DefName("grant")), name("free") -> Code.Provided)
    .linking(partOf("aboutFree", "top"), partOf("stray", "top"))

  /** `f`'s code calls `g` and `g`'s calls `f`: the claim on each rests on the claim on the other. */
  val mutual: Kb = Kb.of(holdsOf("aboutF", "f"), holdsOf("aboutG", "g"))
    .naming(definition("f", test), definition("g", test))
    .declaring(_.copy(defines = List(calling("fCode", "g"), calling("gCode", "f"))))
    .coding(name("f") -> Code.Proven(DefName("fCode")), name("g") -> Code.Proven(DefName("gCode")))

  /** `∀ x, inc(x) ∧ f(x)`: a claim on `f`, whose code calls `inc`, and on `inc` too. */
  def above(id: String): frflow.core.spec.Node = claim(id)(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.forall[BigInt]("x", Lang.big)(x => l.s.and(l.call(l.sym[BigInt => Boolean]("inc", test), x),
      l.call(l.sym[BigInt => Boolean]("f", test), x)))))

  /** Two such claims about the same code, siblings: neither is a fact about a callee of the other's code. */
  val siblings: Kb = Kb.of(above("fAbove"), above("fAboveToo"))
    .naming(definition("f", test), definition("inc", test))
    .declaring(_.copy(defines = List(calling("fCode", "inc"))))
    .coding(name("f") -> Code.Proven(DefName("fCode")), name("inc") -> Code.Provided)

  /** `∀ x, w(x) ∧ d(x)`: a claim on `d` that mentions the word `w` too. */
  def withWord(id: String, d: String): frflow.core.spec.Node = claim(id)(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.forall[BigInt]("x", Lang.big)(x => l.s.and(l.call(l.sym[BigInt => Boolean]("w", test), x),
      l.call(l.sym[BigInt => Boolean](d, test), x)))))

  /** `f`'s code and `g`'s each call `w`, and the claim on each mentions `w`: each claim is among the statements
    * constraining what the other's code calls, though it is about code the other's does not reach.
    */
  val sharedWord: Kb = Kb.of(withWord("aboutF", "f"), withWord("aboutG", "g"))
    .naming(definition("f", test), definition("g", test), definition("w", test))
    .declaring(_.copy(defines = List(calling("fCode", "w"), calling("gCode", "w"))))
    .coding(name("f") -> Code.Proven(DefName("fCode")), name("g") -> Code.Proven(DefName("gCode")),
      name("w") -> Code.Provided)

  private val int = Ty.Num(frflow.core.ty.NumKind.Int32)
  /** `¬ ∀ (x : Int), x = x`: a Scala `Int` said to exist. */
  private val notAll = claim("notAll")(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.s.not(l.forall[Int]("x", int)(x => l.s.eq(x, x)))))

  private val keys = Ty.SetOf(Ty.Str)
  private val sized = Ty.FnOf(List(keys), Ty.Bool)
  /** `∀ (x : Set[String]), fits(x)`: a member of a class read that takes a set, which has no reading. */
  private val ofSized = claim("ofSized")(Lang.formula([T[_]] => (l: Lang[T]) =>
    l.forall[Set[String]]("x", keys)(x => l.call(l.sym[Set[String] => Boolean]("fits", sized), x))))
  private val fits = Code.Computed(Method("shop.Till", "fits", "(Lscala/collection/immutable/Set;)Z", Effect.Asks),
    Nil, Nil, _ => true)

  val all: List[ProblemCase] = List(
    ProblemCase(Kb.of(ofSized).naming(definition("fits", sized)).coding(name("fits") -> fits),
      List(Problem.MemberNotRead(name("fits"), keys))),
    ProblemCase(Kb.of(notAll).naming(declaration("count", Ty.ListOf(int))),
      List(Problem.SaidToExist(int, Problem.Place.Variable(id("notAll"))),
        Problem.SaidToExist(Ty.ListOf(int), Problem.Place.Value("count")))),
    ProblemCase(mutual, List(Problem.RestsOnItself(List(id("aboutF"), id("aboutG"))))),
    ProblemCase(Kb.of(root).naming(declaration("frflow_auto", test))
      .declaring(v => v.copy(sorts = List(Sort(TypeName("Except"), "an outcome")),
        defines = List(calling("Obl", "frflow_auto")))),
      List(Problem.ReservedName("Except"), Problem.ReservedName("frflow_auto"), Problem.ReservedName("Obl"))),
    ProblemCase(Kb.of(root).naming(declaration("access", test), declaration("access", test)),
      List(Problem.DeclaredTwice("access"))),
    ProblemCase(Kb.of(connected).naming(codeOnly("connection")).coding(name("connection") -> Code.Provided),
      List(Problem.CodeOnlyInStatement(id("connected"), name("connection"), "Connection"))),
    ProblemCase(Kb.of(root).naming(definition("granted", test)), List(Problem.Undefined(name("granted")))),
    ProblemCase(Kb.of(holdsOf("admits", "admitted")).naming(declaration("allowed", test), definition("admitted", test))
      .declaring(_.copy(defines = List(calling("admit", "allowed"))))
      .coding(name("admitted") -> Code.Proven(DefName("admit"))),
      List(Problem.DeclarationInCode(DefName("admit"), name("allowed")))),
    ProblemCase(Kb.of(root).naming(definition("limit", Lang.big)).coding(name("limit") -> Code.Valued(Value.Num(3))),
      List(Problem.CodeWithoutClaim(name("limit")))))
