package frflow.dsl.compiled.source

import frflow.core.analysis.OutsideFunction
import frflow.core.code.Method

/** What is stated of a definition from outside the code, written over real code: a function whose body is one
  * call of the definition on its parameters, what it is called on first. The definition is named as the tree read
  * from the code names it, and each value is read by its type. The code is only read, never run.
  */
object Outside:
  /** The definition the code calls returns, changes nothing, and what it returns is some function of what it
    * takes, named `function`: `Outside.function((c: RichChar) => c.isWhitespace)("whitespace")`.
    */
  inline def function[F](inline code: F)(function: String): OutsideFunction =
    ${ OutsideMacros.stated[F]('code, '{ OutsideFunction.Is.Named(function) }) }

  /** The definition the code calls returns the one value it takes, and changes nothing: a conversion the JVM
    * makes no object for, `Outside.taken((c: Char) => Predef.charWrapper(c))`.
    */
  inline def taken[F](inline code: F): OutsideFunction =
    ${ OutsideMacros.stated[F]('code, '{ OutsideFunction.Is.Taken }) }

  /** The definition the code calls, as the tree read from the code names it. */
  inline def method[F](inline code: F): Method = ${ OutsideMacros.method[F]('code) }

  /** The members of a structure, each by its name as the code read names a call of it. */
  inline def members[T]: Map[String, Method] = ${ OutsideMacros.members[T] }

  /** A function of Scala as one of the list of what it is given, for what runs the definition on the JVM. */
  def onJvm(function: Any): List[Any] => Any = function match
    case f: Function1[Any, Any] @unchecked           => { case List(a) => f(a); case other => unfit(other) }
    case f: Function2[Any, Any, Any] @unchecked      => { case List(a, b) => f(a, b); case other => unfit(other) }
    case f: Function3[Any, Any, Any, Any] @unchecked => { case List(a, b, c) => f(a, b, c); case other => unfit(other) }
    case other                                       => _ => other

  private def unfit(given_ : List[Any]): Nothing =
    throw IllegalStateException(s"FrFlow bug: a definition from outside given ${given_.size} values")
