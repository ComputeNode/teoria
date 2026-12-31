package frflow.proof.terms

import cats.syntax.all.*
import frflow.core.analysis.ReadAs
import frflow.core.code.{Code, Effect, Method}
import frflow.core.name.SymbolName
import frflow.core.Theory
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType

/** A word that is what a definition from outside the code gives (`FrFlow/Code/Assumed.v`): the definition, and
  * how each value it takes and what it gives are read as the word's typed values. `on` is none of a function
  * (`function_of`); of a member of a structure given no class (`member_of`) it is the class the structure's
  * objects are taken to be of.
  */
final case class Stated(word: SymbolName, method: Method, takes: List[ReadAs], gives: ReadAs, on: Option[String]):
  /** The label a call of the definition is named by (`FrFlow/Code/Outside.v`, `label`). */
  def label: String = s"${method.owner} ${method.name} ${method.signature}"

  /** Whether the word gives the object's state after the call beside what the call gives: a member that
    * changes its structure.
    */
  def changes: Boolean = on.nonEmpty && method.effect == Effect.Changes

object Stated:
  /** Of a word given a definition from outside (`Code.Outside`) that is a function whose inputs have a reading
    * and whose result is no object: a number, a text, a truth value or nothing; and of a member of a structure
    * given no class (`Code.Member`), the same of what it takes and gives beside the structure. None of any other
    * word. A result that is an object would have to be there before the call, since nothing else is taken to
    * change: of such a result the statement could not hold, and anything would follow from it.
    */
  def of(t: Theory, s: SymbolName): Option[Stated] =
    (t.code.attached.get(s).map(_.code), t.vocabulary.symbol(s).map(_.ty)).tupled.collect {
      case (Code.Outside(m, _), SymbolType.Typed(Ty.FnOf(ins, out)))           =>
        read(t, ins, out).map(Stated(s, m, _, _, None))
      case (Code.Member(m), SymbolType.Typed(Ty.FnOf(Ty.Data(n) :: ins, out))) =>
        val gives = out match
          case Ty.TupleOf(List(result, _)) if m.effect == Effect.Changes => result
          case result                                                    => result
        read(t, ins, gives).map(Stated(s, m, _, _, ReadAs.unread(t).get(n)))
    }.flatten

  /** How the values taken and the value given are read, where each has a reading and what is given is no object. */
  private def read(t: Theory, ins: List[Ty], out: Ty): Option[(List[ReadAs], ReadAs)] =
    (ins.traverse(ReadAs.of(t, _)), ReadAs.of(t, out).filter(_.plain)).tupled
