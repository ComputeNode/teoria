package frflow.core.analysis

import frflow.core.Theory
import frflow.core.anf.{Defined, Normalize, OutsideCalls, Sym, Tree}
import frflow.core.code.Code
import frflow.core.name.SymbolName

/** A definition from outside the code that the code read calls, as the tree read names it, with the word of the
  * model given it, if one is. Where a word is given it, every statement about code that calls it takes that the
  * definition is the word (`Code.Outside`, `Code.Member`): an assumption nothing proves. Where none is, the model
  * states nothing of it.
  */
final case class OutsideUse(owner: String, name: String, signature: String, stated: Option[SymbolName])

object OutsideUse:
  /** Each definition from outside that the code read for the model calls, and each one a word is given, once, in
    * the order of their names. Left out: an object or a package the code only names, which is no call; and a
    * member a class of the code read defines or holds as a value, a call of which runs the object's own.
    */
  def of(t: Theory): List[OutsideUse] =
    val stated = t.code.attached.toList.sortBy(_._1.value).flatMap((s, a) => a.code match
      case Code.Outside(m, _) => List((m.owner, m.name, m.signature) -> s)
      case Code.Member(m)     => List((m.owner, m.name, m.signature) -> s)
      case _                  => Nil).toMap
    val called = t.code.read.map(_.tree) match
      case Nil   => Nil
      case trees =>
        val table = Defined(trees.map(Tree.of))
        OutsideCalls.of(Normalize(trees)).map(_._1).collect {
          case s @ Sym.Member(owner, name, signature) if !Set("object", "package")(signature) &&
              !table.implementedSomewhere(s) && !table.heldSomewhere(s) => (owner, name, signature)
        }
    (called ++ stated.keys).distinct.sorted.map(k => OutsideUse(k._1, k._2, k._3, stated.get(k)))
