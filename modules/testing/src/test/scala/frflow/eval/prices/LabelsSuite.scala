package frflow.eval.prices

import frflow.core.analysis.{OutsideUse, Validate}
import frflow.core.code.{Code, Effect, Method}
import frflow.core.name.SymbolName
import scala.annotation.experimental

/** A word given by a definition from outside the code (`capitals.outside(_.toUpperCase)`): the model is valid,
  * the word is given the definition as the tree read from the code names it, and on the JVM it is that definition.
  */
@experimental class LabelsSuite extends munit.FunSuite:
  private lazy val elaborated =
    LabelsModel.model.elaborated.fold(es => fail(es.toChain.toList.mkString("; ")), identity)

  test("a model with a word a definition from outside gives is valid") {
    assertEquals(Validate(elaborated).fold(_.toChain.toList.map(_.toString), _ => Nil), Nil)
  }

  test("the word is given the definition the code calls, named as the code read names it, and what runs it") {
    elaborated.theory.code.attached.get(SymbolName("capitals")).map(_.code) match
      case Some(Code.Outside(method, onJvm)) =>
        assertEquals(method, Method("java.lang.String", "toUpperCase", ":java.lang.String", Effect.Asks))
        assertEquals(onJvm(List("ada")), "ADA")
      case other                             => fail(s"capitals is given $other")
  }

  test("the definitions from outside the code calls: those a word is given, and those nothing is stated of") {
    val uses = OutsideUse.of(elaborated.theory).map(u => s"${u.owner}.${u.name}" -> u.stated.map(_.value))
    assertEquals(uses, List("java.lang.Character$.isWhitespace" -> Some("whitespace"),
      "java.lang.String.toUpperCase" -> Some("capitals"), "scala.Int.==" -> None,
      // the `writeReplace` the compiler gives the object `Labels` calls it
      "scala.runtime.ModuleSerializationProxy.<init>" -> None))
  }
