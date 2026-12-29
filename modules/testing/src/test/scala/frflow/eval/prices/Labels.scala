package frflow.eval.prices

import scala.annotation.experimental

/** A structure whose class calls a definition from outside the code that the meaning of code computes nothing
  * for: `String.toUpperCase`.
  */
@experimental object Labels:
  /** Labels: how a name is shown on one. */
  trait Labelling:
    /** The name as a label shows it. */
    def shown(name: String): String
    /** How many labels fit a sheet. */
    def perSheet: BigInt

  final class Capitals(val perSheet: BigInt) extends Labelling:
    def shown(name: String): String = name.toUpperCase
