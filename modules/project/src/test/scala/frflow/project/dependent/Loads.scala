package frflow.project.dependent

import frflow.eval.stock.Doubling
import scala.annotation.experimental

/** A structure whose class calls code compiled into another place: a method it inherits from `Doubling`. */
@experimental object Loads:
  /** A load: what a count of units weighs. */
  trait Load:
    /** What a count of units weighs: twice the count, and the weight of what holds them. */
    def of(count: BigInt): BigInt
    /** The weight of what holds the units. */
    def tare: BigInt

  final class DoubledLoad(val tare: BigInt) extends Doubling, Load:
    def of(count: BigInt): BigInt = doubled(count) + tare
