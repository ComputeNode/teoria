package frflow.eval.stock

import frflow.*
import scala.annotation.experimental

/** The warehouse as a structure given no class: what is assumed of its members is all that is known of it. The
  * shelf's class holds it, and the claim on the shelf is proven from those assumptions.
  */
@experimental object StockModel:
  import Stock.{FilledShelf, Shelf, Warehouse}

  val warehouse = Declaration[Warehouse]("the warehouse: the units it has")
  val shelf = Declaration[Shelf]("the shelf: the units put on it")

  val takenWhenHad = Node.assumption("The warehouse takes units out exactly when it has them.")(
    forall((count: Term[BigInt]) => warehouse.take(count).result === (count <= warehouse.units)))

  val filledWhenHad = Node.claim("Filling the shelf puts the units on it exactly when the warehouse has them.")(
    forall((count: Term[BigInt]) =>
      shelf.held.in(shelf.fill(count).after) ===
        when(count <= warehouse.units)(shelf.held + count).otherwise(shelf.held)))

  val model: FrModel = FrModel("Stock")(takenWhenHad, filledWhenHad.assuming(takenWhenHad),
    warehouse.provided, shelf.define(lifted[FilledShelf](warehouse)))
