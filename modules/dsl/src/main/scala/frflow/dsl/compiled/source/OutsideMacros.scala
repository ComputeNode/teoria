package frflow.dsl.compiled.source

import frflow.core.analysis.OutsideFunction
import frflow.core.analysis.OutsideFunction.{Is, Member, Read}
import frflow.core.code.{Effect, Method}
import frflow.dsl.structure.StructureMacros
import scala.quoted.*

/** The definition a function written in a statement calls, read from its typed tree (`Outside`). */
object OutsideMacros:
  def stated[F: Type](code: Expr[F], is: Expr[Is])(using Quotes): Expr[OutsideFunction] = Reading().stated(code, is)

  def method[F: Type](code: Expr[F])(using Quotes): Expr[Method] = Reading().method(code)

  /** Each member of the structure `T` as the tree read names it: one that changes the structure (Scala's
    * `update`) as a method that changes, any other as one that asks.
    */
  def members[T: Type](using Quotes): Expr[Map[String, Method]] =
    import quotes.reflect.*
    val named = StructureMacros.members(TypeRepr.of[T]).map { (m, _, _) =>
      val List(owner, name, signature) = MemberName.of(m): @unchecked
      val effect = if m.flags.is(Flags.Mutable) then '{ Effect.Changes } else '{ Effect.Asks }
      '{ ${ Expr(m.name) } -> Method(${ Expr(owner) }, ${ Expr(name) }, ${ Expr(signature) }, $effect) }
    }
    '{ ${ Expr.ofList(named) }.toMap }

  private final class Reading(using val q: Quotes):
    import q.reflect.*

    def stated[F](code: Expr[F], is: Expr[Is]): Expr[OutsideFunction] =
      val (params, body, member) = called(code)
      val named = '{ Member(${ Expr(member(0)) }, ${ Expr(member(1)) }, ${ Expr(member(2)) }) }
      val takes = Expr.ofList(params.map(p => read(p.tpt.tpe)))
      '{ OutsideFunction($named, $takes, ${ read(body.tpe) }, $is) }

    /** The definition, as a method that only asks: it is taken to change nothing. */
    def method[F](code: Expr[F]): Expr[Method] =
      val member = called(code)._3
      '{ Method(${ Expr(member(0)) }, ${ Expr(member(1)) }, ${ Expr(member(2)) }, Effect.Asks) }

    /** The function's parameters, its body, and the definition the body calls on them, as the tree read names
      * it.
      */
    private def called[F](code: Expr[F]): (List[ValDef], Term, List[String]) = bare(code.asTerm) match
      case Lambda(params, body) =>
        val (definition, on, args) = applied(bare(body))
        val taken = (on.filter(given_(params)).toList ++ args).map(bare)
        if taken.map(_.symbol) != params.map(_.symbol) then
          report.errorAndAbort(s"The code is one call of a definition on the parameters, in order: ${body.show}")
        (params, body, MemberName.of(definition))
      case other                =>
        report.errorAndAbort(s"A definition from outside is stated by a function that calls it: ${other.show}")

    /** Whether what the definition is called on is one of the parameters: an object named by its path is not. */
    private def given_(params: List[ValDef])(on: Term): Boolean = params.exists(_.symbol == bare(on).symbol)

    /** The tree without what the compiler wraps it in. */
    private def bare(t: Term): Term = t match
      case Inlined(_, Nil, inner) => bare(inner)
      case Typed(inner, _)        => bare(inner)
      case Block(Nil, inner)      => bare(inner)
      case other                  => other

    /** What is called, what it is called on, and its arguments. */
    private def applied(t: Term): (Symbol, Option[Term], List[Term]) = t match
      case Apply(f, args)  => applied(f) match { case (s, on, before) => (s, on, before ++ args) }
      case TypeApply(f, _) => applied(f)
      case Select(on, _)   => (t.symbol, Some(on), Nil)
      case Ident(_)        => (t.symbol, None, Nil)
      case other           => report.errorAndAbort(s"The code is one call of a definition: ${other.show}")

    /** How a value of the type is read. A value class is read as what it holds: the JVM makes no object of it. */
    private def read(tpe: TypeRepr): Expr[Read] = tpe.widen.dealias match
      case t if t =:= TypeRepr.of[Boolean] => '{ Read.Truth }
      case t if t =:= TypeRepr.of[String]  => '{ Read.Text }
      case t if t =:= TypeRepr.of[Unit]    => '{ Read.Nothing }
      case t if t =:= TypeRepr.of[BigInt]  => '{ Read.Number }
      case t if t =:= TypeRepr.of[Long]    => '{ Read.Int64 }
      case t if small.exists(t =:= _)      => '{ Read.Int32 }
      case t                               =>
        held(t).fold(report.errorAndAbort(s"No reading of a value of the type ${t.show}"))(read)

    private def small: List[TypeRepr] =
      List(TypeRepr.of[Int], TypeRepr.of[Char], TypeRepr.of[Short], TypeRepr.of[Byte])

    /** The type of what a value class holds. */
    private def held(t: TypeRepr): Option[TypeRepr] =
      val cls = t.typeSymbol
      val fields = if cls.isClassDef then cls.primaryConstructor.paramSymss.flatten.filter(_.isTerm) else Nil
      fields match
        case List(one) if t.baseClasses.contains(defn.AnyValClass) => Some(t.memberType(cls.fieldMember(one.name)))
        case _                                                    => None
