package frflow.proof.terms

import cats.syntax.all.*
import frflow.core.analysis.ReadAs
import frflow.core.code.{Code, Method}
import frflow.core.name.SymbolName
import frflow.core.Theory
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType

/** A word that is what a definition from outside the code gives (`FrFlow/Code/Assumed.v`, `function_of`): the
  * definition, and how each value it takes and what it gives are read as the word's typed values.
  */
final case class Stated(word: SymbolName, method: Method, takes: List[ReadAs], gives: ReadAs):
  /** The label a call of the definition is named by (`FrFlow/Code/Outside.v`, `label`). */
  def label: String = s"${method.owner} ${method.name} ${method.signature}"

object Stated:
  /** Of a word given a definition from outside (`Code.Outside`) that is a function whose inputs have a reading
    * and whose result is a plain value: a number, a text, a truth value or nothing. None of any other word. A
    * result that is an object would have to be there before the call, since the definition is taken to change
    * nothing: of such a result the statement could not hold, and anything would follow from it.
    */
  def of(t: Theory, s: SymbolName): Option[Stated] =
    (t.code.attached.get(s).map(_.code), t.vocabulary.symbol(s).map(_.ty)).tupled.collect {
      case (Code.Outside(m, _), SymbolType.Typed(Ty.FnOf(ins, out))) =>
        (ins.traverse(ReadAs.of(t, _)), ReadAs.of(t, out).filter(plain)).mapN(Stated(s, m, _, _))
    }.flatten

  private def plain(r: ReadAs): Boolean = r match
    case ReadAs.Number | ReadAs.Text | ReadAs.Truth | ReadAs.Nothing => true
    case _                                                           => false
