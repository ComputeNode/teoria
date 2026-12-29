package frflow.dsl.compiled.source

import frflow.core.analysis.OutsideFunction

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
