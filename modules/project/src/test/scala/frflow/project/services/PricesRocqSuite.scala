package frflow.project.services

import frflow.dsl.example.FrFlowExamples
import frflow.dsl.kb.FrModel
import frflow.eval.prices.{CounterExamples, CounterModel, PricesExamples, PricesModel, RatesExamples}
import frflow.eval.prices.{LabelsExamples, LabelsModel, RatesModel}
import frflow.eval.stock.StockModel
import frflow.eval.run.OnCode
import frflow.project.{Live, Ported, Projects}
import frflow.proof.obligation.ObligationName
import frflow.proof.verdict.ObligationStatus
import scala.annotation.experimental
import scala.concurrent.duration.*

/** A structure no member changes (a plain trait, no `caps.Mutable`) and a structure whose class holds it, one whose
  * class holds that one in turn, and one whose class matches on an enum and an option, checked by Rocq end to end:
  * each class is proven to meet the claims on its word, and the examples hold in Rocq too. What is asked of the
  * code read of a class is proven by hand, in the proof files kept beside the models (`Ported.ofTests`). And a
  * structure whose class calls a definition from outside the code: its claim is proven from what the model takes
  * of that definition, and its examples hold on the JVM. And a structure whose class holds one given no class:
  * its claim is proven from what is assumed of that one, which is shown to be possible.
  */
@experimental class PricesRocqSuite extends munit.CatsEffectSuite:
  override val munitIOTimeout: Duration = 60.minutes

  test("the claims on a structure no member changes, and on one that holds it, are proven".tag(Live)) {
    proven(PricesModel.model, PricesExamples())
  }

  test("the claims on a structure that reaches another through the one it holds are proven".tag(Live)) {
    proven(CounterModel.model, CounterExamples())
  }

  test("the claims on a structure whose class matches on an enum and an option are proven".tag(Live)) {
    proven(RatesModel.model, RatesExamples())
  }

  test("a claim on a structure whose class calls a definition from outside is proven from what is taken of it"
    .tag(Live)) {
    val examples = LabelsExamples().elaborated.fold(e => throw AssertionError(e.toString), identity)
    val elaborated = Projects.elaborated(LabelsModel.model)
    Ported.run(elaborated, examples, Ported.ofTests("Labels")).map { r =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r))
      assertEquals(r.computed.examples.map(_._2).distinct, List(OnCode.Holds))
      // Rocq has no program for the definition, so it shows no example of code that calls it.
      examples.foreach(e => assertEquals(r.wholeCheck.flatMap(_.results.find(_.name ==
        ObligationName.Example(e.of, e.at))).map(_.status), Some(ObligationStatus.NotShown), e.name))
    }
  }

  test("the claim on a class that holds a structure given no class is proven from what is assumed of it"
    .tag(Live)) {
    val elaborated = Projects.elaborated(StockModel.model)
    Ported.run(elaborated, Nil, Ported.ofTests("Stock")).map { r =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r))
      // What is assumed of the structure can hold: some library has such members (proven by hand, `Whole.v`).
      assertEquals(r.wholeCheck.toList.flatMap(_.results).map(x => x.name -> x.status),
        List(ObligationName.Consistent(0) -> ObligationStatus.Proven))
    }
  }

  private def proven(model: FrModel, written: FrFlowExamples) =
    val examples = written.elaborated.fold(e => throw AssertionError(e.toString), identity)
    val elaborated = Projects.elaborated(model)
    Ported.run(elaborated, examples, Ported.ofTests(elaborated.theory.name.value)).map { r =>
      assertEquals(Ported.unproven(r), Map.empty, Ported.table(r))
      assertEquals(r.computed.examples.map(_._2).distinct, List(OnCode.Holds))
      examples.foreach(e => assertEquals(r.wholeCheck.flatMap(_.results.find(_.name ==
        ObligationName.Example(e.of, e.at))).map(_.status), Some(ObligationStatus.Shown), e.name))
    }
