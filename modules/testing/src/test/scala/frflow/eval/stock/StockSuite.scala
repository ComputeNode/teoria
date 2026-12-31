package frflow.eval.stock

import frflow.core.analysis.{OutsideUse, ReadAs, Validate}
import frflow.core.code.{Code, Effect, Method}
import frflow.core.name.{SymbolName, TypeName}
import frflow.core.ty.Ty
import scala.annotation.experimental

/** A structure given no class, held by a class that is read: the model is valid, each member of the structure is
  * given the member as the code read names a call of it, and an object of the structure is read as what it holds.
  */
@experimental class StockSuite extends munit.FunSuite:
  private lazy val elaborated =
    StockModel.model.elaborated.fold(es => fail(es.toChain.toList.mkString("; ")), identity)
  private val warehouse = "frflow.eval.stock.Stock$.Warehouse"

  test("a model whose class holds a structure given no class is valid") {
    assertEquals(Validate(elaborated).fold(_.toChain.toList.map(_.toString), _ => Nil), Nil)
  }

  test("each member of a structure given no class is given the member the code read calls") {
    val code = elaborated.theory.code.attached.view.mapValues(_.code).toMap
    assertEquals(code.get(SymbolName("warehouse_take")),
      Some(Code.Member(Method(warehouse, "take", "scala.math.BigInt:scala.Boolean", Effect.Changes))))
    assertEquals(code.get(SymbolName("warehouse_units")),
      Some(Code.Member(Method(warehouse, "units", ":scala.math.BigInt", Effect.Asks))))
  }

  test("an object of a structure given no class is read as what it holds, by the class named as its trait") {
    val t = elaborated.theory
    assertEquals(ReadAs.unread(t), Map(TypeName("Warehouse") -> warehouse))
    assertEquals(ReadAs.of(t, Ty.Data(TypeName("Warehouse"))), Some(ReadAs.Unread(TypeName("Warehouse"))))
    assertEquals(ReadAs.of(t, Ty.Data(TypeName("Shelf"))), Some(ReadAs.Data(TypeName("Shelf"))))
  }

  test("the members of a structure given no class are listed as definitions from outside, each with its word") {
    val uses = OutsideUse.of(elaborated.theory).collect { case u if u.stated.nonEmpty =>
      s"${u.owner}.${u.name}" -> u.stated.map(_.value) }
    assertEquals(uses,
      List(s"$warehouse.take" -> Some("warehouse_take"), s"$warehouse.units" -> Some("warehouse_units")))
  }
