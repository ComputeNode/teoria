package frflow.eval.run

import frflow.core.code.{Code, Values}
import frflow.core.example.Given
import frflow.core.expr.Lambda
import frflow.core.name.SymbolName
import frflow.core.spec.Written
import frflow.core.Theory
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType
import frflow.eval.{Fn, ScalaValue}
import frflow.eval.term.Semantics

/** The values code reads, made explicitly for the examples and the searches (there is no ambient scope): the
  * meaning of each Definition with one (its proven code run by the evaluator, its fixed value), and the values given
  * (an example's, a search's), which win. A `define` is run by the evaluator wherever it is called: there is nothing
  * to wire for it.
  */
final class Wiring(semantics: Semantics, t: Theory):

  def values(supplied: Values): Values =
    lazy val all: Values = Values(meanings(() => all)) ++ supplied
    all

  /** The values given (an example's), each as Scala holds it, typed by its declaration. */
  def supplied(gs: List[Given]): Values = Values(gs.map(g => g.symbol -> held(g)).toMap)

  /** Each Definition with a meaning wiring can make: its proven define run by `Semantics`, its value. */
  private def meanings(values: () => Values): Map[SymbolName, () => Any] =
    t.code.attached.toList.flatMap((d, a) => runs(d, a.code).map(d -> _))
      .map((d, make) => d -> (() => make(values()))).toMap

  /** The code a Definition runs as, built from the values it reads: its proven define, or its fixed value. */
  private def runs(d: SymbolName, code: Code): Option[Values => AnyRef] = code match
    case Code.Valued(v) => typeOf(d).map(ty => _ => Fn.ref(semantics.literal(v, ty)))
    case Code.Provided | Code.Member(_) | Code.Executing(_) | Code.Among(_, _) => None
    case Code.Computed(_, _, _, call)                         =>
      typeOf(d).collect { case Ty.FnOf(ins, _) => called(ins.size, call) }
    case Code.Scheduled(_, call)                              =>
      typeOf(d).collect { case Ty.FnOf(ins, _) => called(ins.size, call) }
    case Code.Outside(_, call)                                =>
      typeOf(d).collect { case Ty.FnOf(ins, _) => called(ins.size, call) }
    case other          => other.proven.flatMap(t.vocabulary.define).map(x => proven(x.written))

  /** A member run by its class on the JVM, as a function of the state and the inputs. */
  private def called(arity: Int, call: List[Any] => Any): Values => AnyRef =
    _ => Fn.of[AnyRef](arity)(given_ => ScalaValue(call(given_.map(_.unwrap))))

  private def held(g: Given): () => Any =
    val v = semantics.literal(g.value, typeOf(g.symbol).getOrElse(Ty.Unit)).unwrap
    () => v

  private def typeOf(d: SymbolName): Option[Ty] =
    t.vocabulary.symbol(d).map(_.ty).collect { case SymbolType.Typed(ty) => ty }

  private def proven(w: Written[Lambda]): Values => AnyRef =
    val f = semantics.lambda(w)
    values => Fn.of[AnyRef](w.value.arity)(f.called(values))
