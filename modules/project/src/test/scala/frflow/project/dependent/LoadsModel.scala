package frflow.project.dependent

import frflow.*
import frflow.eval.stock.Doubling
import scala.annotation.experimental

/** The load as a structure whose class is read with the code of the place `Doubling` is compiled into: the call
  * of `doubled` runs the code read there.
  */
@experimental object LoadsModel:
  import Loads.{DoubledLoad, Load}

  val load = Declaration[Load]("the load: what a count of units weighs")

  val aLoadIsTwiceTheCountAndTheTare = Node.claim("A count of units weighs twice the count and the tare.")(
    forall((count: Term[BigInt]) => load.of(count) === count + count + load.tare))

  val model: FrModel = FrModel("Loads")(aLoadIsTwiceTheCountAndTheTare,
    load.define(lifted[DoubledLoad].withCodeOf[Doubling]))

  /** The same class read alone: the call of `doubled` is a call outside the code. */
  val alone: FrModel = FrModel("Loads")(aLoadIsTwiceTheCountAndTheTare, load.define(lifted[DoubledLoad]))
