package frflow.eval.prices

import frflow.core.analysis.Validate
import scala.annotation.experimental

/** A structure with no class, known by an assumption: the class that holds it is read, the structure it holds
  * as what its object holds, unread.
  */
@experimental class TrustedPricesSuite extends munit.FunSuite:
  test("a basket over a price list that is only assumed of is valid: the price list is read as what it holds") {
    val elaborated = TrustedPricesModel.model.elaborated.fold(es => fail(es.toChain.toList.mkString("; ")), identity)
    assertEquals(Validate(elaborated).fold(_.toChain.toList.map(_.toString), _ => Nil), Nil)
  }
