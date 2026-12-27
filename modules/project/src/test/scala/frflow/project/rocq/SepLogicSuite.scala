package frflow.project.rocq

import java.nio.file.{Files, Path}

/** The separation logic over the machine (`modules/proof/rocq/FrFlow/Sep`): the machine's threads as a language
  * of Iris, a rule for each of its operations proven from what the machine says the operation does, the rules for
  * a step of a statement and for a call of the code, and the theorem that takes a proof in the logic to every run
  * of the machine, of which none goes wrong or has a data race. Then proofs in it of statements read from code:
  * `Account.deposit` of the sample classes (`Deposit.v`), `Bank.transfer` from the triples of the two methods it
  * calls (`Transfer.v`), that `Numbers.countUp` ends (`Ends.v`) and the proofs of `docs/SEP-TUTORIAL.md`
  * (`Tutorial.v`), over the statements `AnfSuite` keeps; and the proofs with triples of `docs/SEMANTICS.md`
  * (`Triples.v`), which need no Iris. The suite needs Iris (`bin/setup-iris.sh`), and is left out where Rocq does
  * not find it.
  */
class SepLogicSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(30, "min")

  private def kept(name: String): String =
    Files.readString(Path.of("modules/project/src/test/resources/rocq").resolve(name))

  test(("Rocq checks the logic: each operation's rule from its step, the rules of statements, adequacy, and a " +
      "proof of a statement read from code").tag(Rocq)) {
    assume(ThreadsRocq.hasIris, "Iris is not installed: bin/setup-iris.sh")
    val proven = List("Samples/Functions.v" -> kept("Samples.v"), "Samples/Deposit.v" -> kept("Deposit.v"),
      "Samples/Transfer.v" -> kept("Transfer.v"), "Samples/Ends.v" -> kept("Ends.v"),
      "Samples/Tutorial.v" -> kept("Tutorial.v"), "Samples/Triples.v" -> kept("Triples.v"))
    assertEquals(ThreadsRocq.failing(proven, SepLogicSuite.library), None)
  }

object SepLogicSuite:
  /** The files of the library the logic and its proofs are over, in the order Rocq reads them. */
  val library: List[String] = List("Base", "Executions", "Jvm/Prog", "Jvm/Machine", "Jvm/Races", "Scala/Tree",
    "Scala/Program", "Scala/Table", "Scala/Equal", "Scala/Value", "Scala/Meaning", "Scala/Jdk", "Scala/LibraryData",
    "Scala/LibraryCollections", "Scala/LibraryJdk", "Scala/LibraryValues", "Scala/Library", "Code/Outside",
    "Code/Naming", "Code/Conforms", "Code/Classes", "Code/Prims", "Code/Anf", "Code/Entry", "Rules/WalkBasics",
    "Rules/WalkCalls", "Rules/Walk", "Sep/Lang", "Sep/Wp", "Sep/Rules", "Sep/Adequacy", "Sep/Code", "Sep/Statements",
    "Sep/Calls", "Rules/Total", "Sep/Total", "Sep/TotalCode", "Sep/TotalStatements", "Rules/Triple", "Code/Reading",
    "Code/ReadingFacts", "Code/ReadingEnums", "Code/ReadingTactics", "Rules/Among", "Code/Computes", "Rules/Functions",
    "Rules/AloneRules", "Rules/Alone")
