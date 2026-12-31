package frflow.eval.prices

import scala.annotation.experimental

/** A structure whose class calls definitions from outside the code that the meaning of code computes nothing
  * for (`String.toUpperCase`, `Character.isWhitespace`), and holds numbers of a fixed size: an `Int`, a `Char`.
  */
@experimental object Labels:
  /** Labels: how a name is shown on one. */
  trait Labelling:
    /** The name as a label shows it. */
    def shown(name: String): String
    /** How many labels fit a sheet. */
    def perSheet: BigInt
    /** How many characters wide a label is. */
    def width: Int
    /** The character put between two names. */
    def between: Char
    /** Whether a name of so many characters takes the whole width. */
    def fills(length: Int): Boolean
    /** Whether a character leaves a gap on a label. */
    def gap(character: Char): Boolean

  final class Capitals(val perSheet: BigInt, val width: Int, val between: Char) extends Labelling:
    def shown(name: String): String = name.toUpperCase
    def fills(length: Int): Boolean = length == width
    def gap(character: Char): Boolean = Character.isWhitespace(character)
