package frflow.core.analysis

import cats.syntax.all.*
import frflow.core.Theory
import frflow.core.code.{Code, CodeTable}
import frflow.core.name.TypeName
import frflow.core.ty.{DataType, NumKind, Ty}
import frflow.core.vocab.SymbolType

/** How a value of the machine the code read runs on is read as a typed value (`FrFlow/Code/Reading.v`): a number
  * of any size, a number of 32 bits or fewer (an `Int`, a `Char`) or of 64 (a `Long`), each as the number it is,
  * a text, a truth value, nothing; a list, an option, a pair of what is read; a value of a domain
  * type: a record, an object of its class read field by field; an enum, an object of the class of one of its
  * cases, or, of a case that holds nothing, the object the enum's module holds for it; an object of a structure
  * given no class: what it holds, unread.
  */
enum ReadAs:
  case Number, Int32, Int64, Text, Truth, Nothing

  /** Whether what is read is no object: a number, a text, a truth value or nothing. */
  def plain: Boolean = this match
    case Number | Int32 | Int64 | Text | Truth | Nothing => true
    case _                                               => false
  case ListOf(of: ReadAs)
  case OptionOf(of: ReadAs)
  case PairOf(first: ReadAs, second: ReadAs)
  case Data(name: TypeName)
  case Unread(name: TypeName)

object ReadAs:
  /** The reading of a type's values; none of a type with a value the library has no reading of yet: a map, a
    * set, an either, a tuple of more than two, a function, an opaque type, a sealed trait with an object among
    * its cases.
    */
  def of(t: Theory, ty: Ty): Option[ReadAs] = within(t, Set.empty)(ty)

  private def within(t: Theory, inside: Set[TypeName])(ty: Ty): Option[ReadAs] = ty match
    case Ty.Bool                  => Some(Truth)
    case Ty.Str                   => Some(Text)
    case Ty.Unit                  => Some(Nothing)
    case Ty.Num(NumKind.Big)      => Some(Number)
    case Ty.Num(NumKind.Int64)    => Some(Int64)
    case Ty.Num(_)                => Some(Int32)
    case Ty.ListOf(a)             => within(t, inside)(a).map(ListOf(_))
    case Ty.OptionOf(a)           => within(t, inside)(a).map(OptionOf(_))
    case Ty.TupleOf(List(a, b))   => (within(t, inside)(a), within(t, inside)(b)).mapN(PairOf(_, _))
    case Ty.Data(n) if unread(t).contains(n) => Some(Unread(n))
    case Ty.Data(n) if !inside(n) =>
      fields(t, n).filter(_.forall(f => within(t, inside + n)(f).nonEmpty)).as(Data(n))
    case _                        => None

  /** The structures given no class, each with the class its objects are taken to be of: the structure's trait,
    * as the code read names it.
    */
  def unread(t: Theory): Map[TypeName, String] = t.code.attached.toList.flatMap { (s, a) =>
    (a.code, t.vocabulary.symbol(s).map(_.ty)) match
      case (Code.Member(m), Some(SymbolType.Typed(Ty.FnOf(Ty.Data(n) :: _, _)))) => List(n -> m.owner)
      case _                                                                     => Nil
  }.toMap

  /** The types of what an object of a domain type holds: a record's fields; an enum's cases' fields, where the
    * class of the cases that hold nothing is known.
    */
  private def fields(t: Theory, n: TypeName): Option[List[Ty]] = t.vocabulary.dataType(n).collect {
    case DataType.Product(_, _, fs)                                                        => fs.map(_.ty)
    case s: DataType.Sum if s.cases.forall(_.fields.nonEmpty) || bare(t.code, s).nonEmpty =>
      s.cases.toList.flatMap(_.fields.map(_.ty))
  }

  /** The class of the objects of an enum's cases that hold nothing: the one class Scala makes them of
    * (`<Enum>$._$$anon`, the Scala 3 Reference, "Enumerations"), where the code read defines exactly one.
    */
  def bare(code: CodeTable, s: DataType.Sum): Option[String] =
    code.defined.filter(_.startsWith(s"${s.scalaName}$$._$$$$anon")) match
      case List(cls) => Some(cls)
      case _         => None

  /** The domain types a reading reads, each after those its fields are read as, once. */
  def data(t: Theory, r: ReadAs): List[TypeName] = r match
    case Number | Int32 | Int64 | Text | Truth | Nothing => Nil
    case Unread(_)                                       => Nil
    case ListOf(a)                       => data(t, a)
    case OptionOf(a)                     => data(t, a)
    case PairOf(a, b)                    => (data(t, a) ++ data(t, b)).distinct
    case Data(n)                         =>
      (fields(t, n).toList.flatten.flatMap(of(t, _)).flatMap(data(t, _)) :+ n).distinct
