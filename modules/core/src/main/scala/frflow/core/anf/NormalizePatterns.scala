package frflow.core.anf

import frflow.core.code.Datum
import frflow.core.code.Datum.{Of, Text}

/** A `match` and a `try` normalised: which case takes a value is decided when the code runs; what each case
  * binds is known here.
  */
private[anf] trait NormalizePatterns[A, S] extends NormalizeFunctions[A, S]:
  import Tree.*

  /** The cases in order: the first whose pattern takes the value and whose guard holds. */
  def matched(v: A, cases: List[Tree])(using Scope): R = tryEach(v, cases, does(alg.matchError))

  private def tryEach(v: A, cases: List[Tree], none: R)(using e: Scope): R = cases match
    case Nil                             => none
    case CaseDef(p, guard, body) :: rest =>
      val next = e.names.fresh("next")
      val jump = does(alg.jump(next))
      val here = (inner: Scope) => guarded(guard, body, jump)(using inner)
      does(alg.join(next, stmt(tryEach(v, rest, none)), stmt(taken(p, v, jump)(here))))
    case _                               => abort("a case that is no case")

  private def guarded(guard: Option[Tree], body: Tree, otherwise: R)(using Scope): R = guard match
    case None    => expr(body)
    case Some(g) => bind(expr(g), "guard")(b => does(alg.iff(b, stmt(expr(body)), stmt(otherwise))))

  /** A pattern on a value: `hit` in the scope it leaves where it takes the value, `miss` where it does not. */
  private def taken(p: Tree, v: A, miss: R)(hit: Scope => R)(using e: Scope): R = p match
    case Wildcard                             => hit(e)
    case Bind(s, inner)                       =>
      taken(inner, v, miss)(after => hit(after.having(s.key, Bound.Plain(v))))
    case Literal(Of("CFloat" | "CDouble", _)) => abort("a floating-point constant in a pattern")
    case Literal(c)                           => tested(does(alg.equal(v, constantOf(c))), miss)(hit(e))
    case TypeTest(inner, ty)                  => typeTested(v, ty, miss)(taken(inner, v, miss)(hit))
    case Typed(inner, ty)                     => typeTested(v, ty, miss)(taken(inner, v, miss)(hit))
    case Alternatives(ps)                     => alternatives(ps, v, miss)(hit)
    case u: Unapply                           => unapplied(u, v, miss)(hit)
    case Ident(s)                             =>
      bind(ident(s, Nil, Nil), "same")(x => tested(does(alg.equal(v, x)), miss)(hit(e)))
    case Select(on, s)                        =>
      bind(select(expr(on), s, Nil, Nil), "same")(x => tested(does(alg.equal(v, x)), miss)(hit(e)))
    case _                                    => abort("a pattern of a form with no meaning here")

  /** Several patterns with one body: the body is a join point each of them jumps to. */
  private def alternatives(ps: List[Tree], v: A, miss: R)(hit: Scope => R)(using e: Scope): R =
    val found = e.names.fresh("found")
    val shared = stmt(hit(e))
    val jump = does(alg.jump(found))
    val each = ps.foldRight(miss) { (q, otherwise) =>
      val next = e.names.fresh("other")
      does(alg.join(next, stmt(otherwise), stmt(taken(q, v, does(alg.jump(next)))(_ => jump))))
    }
    does(alg.join(found, shared, stmt(each)))

  private def constantOf(c: Datum): A = c match
    case Of("CUnit", _) => alg.unit
    case _              => alg.const(c)

  private def tested(test: R, miss: R)(hit: => R)(using Scope): R =
    bind(test, "is")(b => does(alg.iff(b, stmt(hit), stmt(miss))))

  private def typeTested(v: A, ty: Datum, miss: R)(hit: => R)(using Scope): R =
    tested(does(alg.instanceOf(v, ty)), miss)(hit)

  /** An extractor's pattern: the extractor is called on the value, and what it gives is taken apart. */
  private def unapplied(u: Unapply, v: A, miss: R)(hit: Scope => R)(using e: Scope): R =
    bind(applied(u.f, Nil, List(Left(v))), "extracted") { r =>
      val names = u.ps.map(_ => e.names.fresh("part"))
      val each = u.ps.zip(names).foldRight(hit)((part, rest) => after =>
        taken(part._1, alg.variable(part._2), miss)(rest)(using after))
      does(alg.unapply(r, names, stmt(each(e)), stmt(miss)))
    }

  /** A handler's pattern that takes whatever is thrown: `_: Throwable`, named or not. */
  private def takesAll(p: Tree): Boolean = p match
    case Typed(Wildcard, ty)    => allThrown(ty)
    case TypeTest(Wildcard, ty) => allThrown(ty)
    case Bind(_, q)             => takesAll(q)
    case _                      => false

  private def allThrown(ty: Datum): Boolean = ty match
    case Of("TyRef", List(Text(name))) => name == "java.lang.Throwable"
    case Of("TyAlias", List(_, named)) => allThrown(named)
    case Of("TyAnnot", List(u, _))     => allThrown(u)
    case _                             => false

  private def namedAll(p: Tree, v: A, e: Scope): Scope = p match
    case Bind(s, q) => namedAll(q, v, e).having(s.key, Bound.Plain(v))
    case _          => e

  def tried(t: Try)(using e: Scope): R =
    val handler = Option.when(t.cases.nonEmpty) {
      val (thrown, caught) = (e.names.fresh("thrown"), e.names.fresh("caught"))
      Handler(thrown, caught, stmt(handled(alg.variable(caught), t.cases, does(alg.rethrow(thrown)))))
    }
    does(alg.tryy(stmt(expr(t.body)), handler, t.last.map(l => stmt(expr(l)))))

  private def handled(v: A, cases: List[Tree], none: R)(using e: Scope): R = cases match
    case Nil                             => none
    case CaseDef(p, guard, body) :: rest =>
      val next = e.names.fresh("next")
      val jump = does(alg.jump(next))
      val here = (inner: Scope) => guarded(guard, body, jump)(using inner)
      val later = stmt(handled(v, rest, none))
      does(alg.join(next, later, stmt(if takesAll(p) then here(namedAll(p, v, e)) else taken(p, v, jump)(here))))
    case _                               => abort("a handler that is no case")
