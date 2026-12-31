package frflow.eval.prices

import frflow.*
import scala.annotation.experimental

/** Labels as a structure whose class calls `String.toUpperCase` and `Character.isWhitespace`: the words
  * `capitals` and `whitespace` are what those definitions give, and the claims on the class are proven from that.
  * The class holds an `Int` and a `Char`, read as the numbers they are.
  */
@experimental object LabelsModel:
  import Labels.{Capitals, Labelling}

  val labels = Declaration[Labelling]("the labels: how a name is shown on one")
  val capitals = Declaration[String => String]("a text in capitals")
  val whitespace = Declaration[Char => Boolean]("whether a character is whitespace")

  val aNameIsShownInCapitals = Node.claim("A label shows a name in capitals.")(
    forall((name: Term[String]) => labels.shown(name) === capitals(name)))

  val aGapIsWhitespace = Node.claim("A character leaves a gap exactly when it is whitespace.")(
    forall((character: Term[Char]) => labels.gap(character) === whitespace(character)))

  val aNameFillsAtTheWidth = Node.claim("A name takes the whole width exactly when it is as long as the label.")(
    forall((length: Term[Int]) => labels.fills(length) === (length === labels.width)))

  val model: FrModel = FrModel("Labels")(aNameIsShownInCapitals, aGapIsWhitespace, aNameFillsAtTheWidth,
    labels.define(lifted[Capitals]), capitals.outside((s: String) => s.toUpperCase),
    whitespace.outside((c: Char) => Character.isWhitespace(c)))
