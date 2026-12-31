package frflow.dsl.compiled

import cats.syntax.all.*
import frflow.dsl.lifted.{FrSpec, NotRead}
import frflow.dsl.structure.StructureMacros
import scala.quoted.*

/** The types of a class given for a structure, read from its TASTy (`steps.ClassCode`): which are structures,
  * the fields the class's state is made of, and the spec of each type a state holds. `loader` is where the class
  * came from, and so where its types' specs are found (`Specs`).
  */
final class ClassTypes[Q <: Quotes & Singleton](val q: Q, loader: ClassLoader):
  import q.reflect.*
  given Quotes = q

  /** The structure a type is or implements: the trait of the developer's that a Declaration takes for one
    * (`StructureMacros.isStructure`).
    */
  def structureOf(t: TypeRepr): Option[Symbol] =
    t.baseClasses.find(c => StructureMacros.structured(using q)(c.typeRef, data(_).nonEmpty))

  /** The fields a class's state is made of: its constructor's parameters, in order. */
  def stateFields(c: Symbol): List[Symbol] =
    c.primaryConstructor.paramSymss.flatten.filter(_.isTerm).map(p => c.fieldMember(p.name))

  /** The spec of a type a state holds, or the refusal naming it: a structure's, its record where its class is
    * known (`records`, by the structure's name), else its name alone; a standard type's; a type of the
    * developer's, the one its companion gives.
    */
  def spec(t: TypeRepr, at: Tree, records: Map[String, FrSpec[Any]]): FrSpec[Any] =
    structureOf(t).map(s => records.getOrElse(s.fullName, FrSpec.named[Any](s.name))).orElse(data(t)).getOrElse(
      NotRead.raise(using q)(s"FrFlow: a class read cannot hold a value of type ${t.show}, which has no FrSpec: " +
        "derive one (`derives FrSpec`) or give one in its companion",
        Some(at)))

  /** The spec of a type of data: a standard type's, or the one the type's companion gives. */
  private def data(t: TypeRepr): Option[FrSpec[Any]] =
    def of(a: TypeRepr): Option[FrSpec[Any]] = data(a)
    val standard: Option[FrSpec[?]] = t.dealias match
      case s if s =:= TypeRepr.of[Boolean]                    => Some(FrSpec[Boolean])
      case s if s =:= TypeRepr.of[BigInt]                     => Some(FrSpec[BigInt])
      case s if s =:= TypeRepr.of[Int]                        => Some(FrSpec[Int])
      case s if s =:= TypeRepr.of[Long]                       => Some(FrSpec[Long])
      case s if s =:= TypeRepr.of[Char]                       => Some(FrSpec[Char])
      case s if s =:= TypeRepr.of[String]                     => Some(FrSpec[String])
      case s if s =:= TypeRepr.of[Unit]                       => Some(FrSpec[Unit])
      case AppliedType(c, List(a, b)) if named(c, "scala.Tuple2") => (of(a), of(b)).mapN(FrSpec.pair[Any](_, _))
      case AppliedType(c, List(a)) if named(c, "scala.Option")    => of(a).map(FrSpec.option[Any](_))
      case AppliedType(c, List(a)) if named(c, ClassTypes.list)   => of(a).map(FrSpec.list[Any](_))
      case AppliedType(c, List(a)) if named(c, ClassTypes.set)    => of(a).map(FrSpec.set[Any](_))
      case AppliedType(c, List(k, v)) if named(c, ClassTypes.map) => (of(k), of(v)).mapN(FrSpec.map[Any](_, _))
      case _                                                  => None
    standard.orElse(Specs.given_(loader, t.typeSymbol.fullName)).map(_.asInstanceOf[FrSpec[Any]])

  private def named(c: TypeRepr, cls: String): Boolean = c.typeSymbol == Symbol.requiredClass(cls)

object ClassTypes:
  private val (list, set, map) = ("scala.collection.immutable.List", "scala.collection.immutable.Set",
    "scala.collection.immutable.Map")
