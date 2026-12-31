package frflow.dsl.compiled.source

import frflow.core.code.Datum
import frflow.dsl.compiled.Inspect
import scala.annotation.tailrec
import scala.quoted.Quotes

/** Compiled Scala read as the trees its TASTy holds, whole: each TASTy file of the place a class was compiled
  * into (a directory, a jar), as the data `modules/proof/rocq/FrFlow/Scala/Tree.v` declares. Nothing is chosen
  * in the reading: every form of tree and of type has its constructor, a form with none is refused, and so the
  * data is the code. What the code means is said in Rocq, of this data.
  */
object ReadSource:
  /** Every TASTy file where `cls` was compiled into: its path, and the tree it holds. */
  def apply(cls: Class[?]): List[(String, Datum)] = only(cls, _ => true)

  /** The same, of the files of a directory of classes whose paths `keep` takes. */
  def only(cls: Class[?], keep: String => Boolean): List[(String, Datum)] =
    Inspect.files(cls, keep)(q => files =>
      files.sortBy(_._1).map((path, ast) => path -> Reader[q.type](q).tree(ast)))

  /** The files `first` takes and, however far, those the trees read lead to (`next` says which, of a tree), each
    * read on its own: its tree is the same whatever is read beside it.
    */
  def reaching(from: List[Class[?]], first: String => Boolean)(next: Datum => String => Boolean)
      : List[(String, Datum)] =
    Inspect.places(from, _ => true)(q => files =>
      @tailrec def more(read: List[(String, Datum)], wanted: String => Boolean): List[(String, Datum)] =
        files.filter((path, _) => wanted(path) && !read.exists(_._1 == path)).map((path, ast) =>
          path -> Reader[q.type](q).tree(ast)) match
          case Nil   => read.sortBy(_._1)
          case fresh =>
            val led = fresh.map((_, tree) => next(tree))
            more(read ++ fresh, path => led.exists(_(path)))
      more(Nil, first))

  private final class Reader[Q <: Quotes & Singleton](val q: Q) extends SourceDefs
