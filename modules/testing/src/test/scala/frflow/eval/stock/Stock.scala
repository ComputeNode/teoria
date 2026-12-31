package frflow.eval.stock

import language.experimental.captureChecking
import language.experimental.separationChecking
import caps.Mutable
import scala.annotation.experimental

/** A structure with state that no class is read for (a warehouse behind a remote call), and a structure whose
  * class holds it and calls its members.
  */
@experimental object Stock:
  /** A warehouse: known only by what is assumed of it. */
  trait Warehouse extends Mutable:
    /** How many units it has. */
    def units: BigInt
    /** Takes units out if it has them: whether it did. */
    update def take(count: BigInt): Boolean

  /** A shelf: it is filled from the warehouse it holds. */
  trait Shelf extends Mutable:
    /** Fills the shelf with units of the warehouse: whether the warehouse had them. */
    update def fill(count: BigInt): Boolean
    /** How many units are on the shelf. */
    def held: BigInt

  final class FilledShelf(warehouse: Warehouse^, var filled: BigInt) extends Shelf:
    update def fill(count: BigInt): Boolean =
      val taken = warehouse.take(count)
      if taken then filled = filled + count
      taken
    def held: BigInt = filled
