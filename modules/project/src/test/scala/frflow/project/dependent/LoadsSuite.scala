package frflow.project.dependent

import frflow.core.code.Code
import frflow.project.{Live, Ported, Projects}
import scala.annotation.experimental
import scala.concurrent.duration.*

/** A class that calls code compiled into another place (`lifted[C].withCodeOf[D]`): the code of that place is
  * read with the class's, and the claim on the class is proven through it.
  */
@experimental class LoadsSuite extends munit.CatsEffectSuite:
  override val munitIOTimeout: Duration = 60.minutes

  private def read(model: frflow.FrModel): List[String] =
    model.elaborated.fold(es => fail(es.toChain.toList.mkString("; ")), identity).theory.code.attached.values
      .map(_.code).collect { case Code.Computed(_, units, _, _) => units.map(_.name) }.flatten.toList.distinct.sorted

  test("the code of the other place is read with the class's; read alone, the class's file is all that is read") {
    assertEquals(read(LoadsModel.model), List("frflow_eval_stock_Doubling", "frflow_project_dependent_Loads"))
    assertEquals(read(LoadsModel.alone), List("frflow_project_dependent_Loads"))
  }

  test("the claim on a class that calls into another place is proven through the code read there".tag(Live)) {
    Ported.run(Projects.elaborated(LoadsModel.model), Nil, Ported.ofTests("Loads")).map(r =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r)))
  }
