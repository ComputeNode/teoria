package frflow.dsl.lifted

import frflow.core.name.TypeName
import frflow.core.ty.Ty
import frflow.dsl.build.{AsWritten, Declarations, Source}
import frflow.dsl.term.{RocqType, Term}
import scala.annotation.implicitNotFound
import scala.deriving.Mirror

/** A type's contract: the rule every value of the type meets, as a function of the value's term, with the text it
  * was written as.
  */
final case class Contract[A](rule: Term[A] => Term[Boolean], written: AsWritten)

/** What a Scala type is to FrFlow: its place in the term language (it is the type's `RocqType`), and its contract,
  * the rule every value of the type meets, written as a statement is, over the value's term (`where`). Every type of
  * a value in code FrFlow reads has one: the standard types' are given here; a case class or an enum derives its own
  * (`derives FrSpec`), or gives it in its companion with its contract
  * (`given FrSpec[Booking] = FrSpec.derived[Booking].where(b => b.start < b.end)`). A node states the contract
  * (`contractOf[Booking]`): an assumption of a type from outside, a claim of one the code makes.
  *
  * Laws: `where` changes the contract only (`ty`, `declares` and `fields` stay the type's); a spec made by
  * `derived`, or given here, has no contract.
  */
@implicitNotFound("FrFlow: ${A} is used in code FrFlow reads but has no FrSpec: add `derives FrSpec` to its " +
  "declaration, or give one in its companion (`given FrSpec[…] = FrSpec.derived[…].where(v => …)`)")
final class FrSpec[A] private (of: RocqType[A], val contract: Option[Contract[A]]) extends RocqType[A]:
  def ty: Ty = of.ty
  def declares: Declarations = of.declares
  override def fields: List[RocqType.Field[A, ?]] = of.fields

  /** The same type, every value of it meeting `rule`: a rule over the value's term, written as a statement is
    * (`b => b.start < b.end`, `forall`, `exists`). A spec has one contract, the last given.
    */
  inline def where(inline rule: Term[A] => Term[Boolean]): FrSpec[A] = ruled(Contract(rule, Source.of(rule)))

  /** What `where` makes. */
  def ruled(c: Contract[A]): FrSpec[A] = new FrSpec(of, Some(c))

object FrSpec:
  def apply[A](using s: FrSpec[A]): FrSpec[A] = s

  /** A type's spec with no contract: every value of the type is one that can occur. */
  def of[A](t: RocqType[A]): FrSpec[A] = new FrSpec(t, None)

  /** A case class's or an enum's, derived where it is declared (`derives FrSpec`), as its `RocqType` is; refused
    * of a type that declares its own `equals` (`==` in code FrFlow reads is data's).
    */
  inline def derived[T](using Mirror.Of[T]): FrSpec[T] =
    Structural.check[T]
    of(RocqType.derived[T])

  /** The companion of an opaque type (`opaque type PaymentId = String` with
    * `object PaymentId extends FrSpec.Opaque[PaymentId, String]`, both at the top level of one file): how a value
    * of it is made and read, and its spec, that of the type it is over. So Scala tells a payment's id from a
    * card's, and the term language and the prover read each as what it is over.
    */
  trait Opaque[T, U](using is: T =:= U, from: U =:= T, over: FrSpec[U]):
    def apply(value: U): T = from(value)
    extension (t: T) def value: U = is(t)
    given spec: FrSpec[T] = from.substituteCo[FrSpec](over)

  /** A type known by its name alone (a structure's: its fields are those of the class given for it). */
  def named[A](name: String): FrSpec[A] = of(RocqType.of[A](Ty.Data(TypeName(name))))

  /** A pair's, a list's and a map's spec from their parts', said outright where a part has no given (a structure's),
    * typed by what the reading that asks knows them as.
    */
  def pair[R](a: FrSpec[?], b: FrSpec[?]): FrSpec[R] = both[Any, Any](a.asInstanceOf[FrSpec[Any]],
    b.asInstanceOf[FrSpec[Any]]).asInstanceOf[FrSpec[R]]
  def list[R](a: FrSpec[?]): FrSpec[R] = many[Any](a.asInstanceOf[FrSpec[Any]]).asInstanceOf[FrSpec[R]]
  def map[R](k: FrSpec[?], v: FrSpec[?]): FrSpec[R] = keyed[Any, Any](k.asInstanceOf[FrSpec[Any]],
    v.asInstanceOf[FrSpec[Any]]).asInstanceOf[FrSpec[R]]

  def option[R](a: FrSpec[?]): FrSpec[R] =
    given FrSpec[Any] = a.asInstanceOf[FrSpec[Any]]
    summon[FrSpec[Option[Any]]].asInstanceOf[FrSpec[R]]
  def set[R](a: FrSpec[?]): FrSpec[R] =
    given FrSpec[Any] = a.asInstanceOf[FrSpec[Any]]
    summon[FrSpec[Set[Any]]].asInstanceOf[FrSpec[R]]

  private def both[A, B](a: FrSpec[A], b: FrSpec[B]): FrSpec[(A, B)] =
    given FrSpec[A] = a
    given FrSpec[B] = b
    summon[FrSpec[(A, B)]]

  private def many[A](a: FrSpec[A]): FrSpec[List[A]] =
    given FrSpec[A] = a
    summon[FrSpec[List[A]]]

  private def keyed[K, V](k: FrSpec[K], v: FrSpec[V]): FrSpec[Map[K, V]] =
    given FrSpec[K] = k
    given FrSpec[V] = v
    summon[FrSpec[Map[K, V]]]

  given FrSpec[Boolean] = of(RocqType[Boolean])
  given FrSpec[BigInt] = of(RocqType[BigInt])
  given FrSpec[Int] = of(RocqType[Int])
  given FrSpec[Long] = of(RocqType[Long])
  given FrSpec[Char] = of(RocqType[Char])
  given FrSpec[String] = of(RocqType[String])
  given FrSpec[Unit] = of(RocqType[Unit])
  given [A](using a: FrSpec[A]): FrSpec[List[A]] = of(RocqType[List[A]])
  given [A](using a: FrSpec[A]): FrSpec[Option[A]] = of(RocqType[Option[A]])
  given [A](using a: FrSpec[A]): FrSpec[Set[A]] = of(RocqType[Set[A]])
  given [K, V](using k: FrSpec[K], v: FrSpec[V]): FrSpec[Map[K, V]] = of(RocqType[Map[K, V]])
  given [A, B](using a: FrSpec[A], b: FrSpec[B]): FrSpec[(A, B)] = of(RocqType[(A, B)])
  given [A, B](using a: FrSpec[A], b: FrSpec[B]): FrSpec[Either[A, B]] = of(RocqType[Either[A, B]])
