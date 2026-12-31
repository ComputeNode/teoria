package frflow.core.anf

import scala.collection.mutable

/** What every part of the normalisation shares: the interpreter it builds with, the table of what the files
  * define, the functions found inside the one being normalised, and the small steps statements are built of.
  */
private[anf] trait NormalizeBase[A, S]:
  val table: Defined
  val alg: Anf[A, S]
  /** The methods of the code that stand for definitions from outside it (`Normalize.standing`). */
  val stands: Map[(String, String), (String, String)]

  type R = Result[A, S]
  type Scope = Env[A]

  protected val nested: mutable.ListBuffer[AnfFunction[S]] = mutable.ListBuffer.empty
  private var functions = 0

  /** The class whose code is being normalised. */
  protected var within: String = ""

  protected def numbered(): Int =
    functions += 1
    functions

  def refuse(why: String): Nothing = throw Refused(why)

  def value(a: A): R = Result.Value(a)
  def does(s: S): R = Result.Computation(s)
  def abort(why: String): R = does(alg.abort(why))

  /** An expression as a statement: a value is returned. */
  def stmt(r: R): S = r match
    case Result.Value(a)       => alg.ret(a)
    case Result.Computation(s) => s

  /** `of`, then `next` of what it gave. What is a value already is not given a name. */
  def bind(of: R, hint: String)(next: A => R)(using e: Scope): R = of match
    case Result.Value(a)       => next(a)
    case Result.Computation(s) =>
      val x = e.names.fresh(hint)
      does(alg.bind(x, s, stmt(next(alg.variable(x)))))

  /** `of`, then `next`: what `of` gave is dropped. */
  def after(of: R)(next: R): R = of match
    case Result.Value(_)       => next
    case Result.Computation(s) => does(alg.bind("_", s, stmt(next)))

  /** Each expression in turn, then `next` of what they gave. */
  def each(of: List[R], hint: String)(next: List[A] => R)(using Scope): R = of match
    case Nil       => next(Nil)
    case r :: rest => bind(r, hint)(a => each(rest, hint)(as => next(a :: as)))

  /** A variable in scope, read: nothing where it is not in scope. */
  def lookup(key: String)(using e: Scope): Option[R] = e.bound.get(key) match
    case Some(Bound.Plain(a, _))                         => Some(value(a))
    case Some(Bound.Made(a, d, _)) if d.paramss.nonEmpty => Some(value(a))
    case Some(b)                                         => Some(does(alg.getVar(b.atom)))
    case None                                            =>
      Option.when(e.capturing)(does(alg.getVar(alg.captured(key))))

  def read(key: String)(using Scope): R = lookup(key).getOrElse(abort(s"a variable that is not in scope: $key"))

  /** The scope of a function that captures what is in scope here. */
  def inside(e: Scope, names: Names): Scope =
    Env(e.bound.map((k, b) => k -> b.capturedAs(alg.captured(k))), capturing = true, names)
