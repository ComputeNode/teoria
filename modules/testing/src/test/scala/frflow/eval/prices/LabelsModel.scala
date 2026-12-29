package frflow.eval.prices

import frflow.*
import scala.annotation.experimental

/** Labels as a structure whose class calls `String.toUpperCase`: the word `capitals` is what that definition
  * gives, and the claim on the class is proven from that.
  */
@experimental object LabelsModel:
  import Labels.{Capitals, Labelling}

  val labels = Declaration[Labelling]("the labels: how a name is shown on one")
  val capitals = Declaration[String => String]("a text in capitals")

  val aNameIsShownInCapitals = Node.claim("A label shows a name in capitals.")(
    forall((name: Term[String]) => labels.shown(name) === capitals(name)))

  val model: FrModel = FrModel("Labels")(aNameIsShownInCapitals, labels.define(lifted[Capitals]),
    capitals.outside((s: String) => s.toUpperCase))
