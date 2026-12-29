package frflow.eval.prices

import frflow.*
import scala.annotation.experimental

/** The labels at work: the class is run as it is, and so is the definition from outside its code calls. */
@experimental class LabelsExamples extends FrFlowExamples(LabelsModel.model):
  import Labels.Capitals
  import LabelsModel.{capitals, labels}

  private val sheet = labels.holding(Capitals(BigInt(24)))

  example("a name is shown in capitals"):
    labels.shown("ada").in(sheet) is "ADA"

  example("what is shown is the name in capitals, as the library has it"):
    (labels.shown("ada").in(sheet) === capitals("ada")) is true
