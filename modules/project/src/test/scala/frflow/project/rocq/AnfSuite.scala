package frflow.project.rocq

import frflow.core.code.Datum
import frflow.core.anf.{Closures, Code, Normalize, Normalized}
import frflow.dsl.compiled.source.ReadSource
import frflow.project.Live
import frflow.proof.rocq.AnfModule
import java.nio.file.{Files, Path}

/** Code read from its trees into A-normal form (`frflow.core.anf.Normalize`): the sample classes, whose
  * functions are kept and checked by Rocq, and Ox, of which what is normalised is counted. That a function, run
  * step after step, does what the code does on the JVM is tested where the code is run (`OxRunSuite`).
  * `FRFLOW_ROCQ_WRITE=1` writes the kept file anew.
  */
class AnfSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(10, "min")

  private val kept = Path.of("modules/project/src/test/resources/rocq/Samples.v")
  private def trees(of: List[(String, Datum)]): List[Datum] = of.sortBy(_._1).map(_._2)
  private lazy val samples_ : Code =
    Normalize(trees(ReadSource.only(classOf[samples.Scenarios], _.contains("/rocq/samples/"))))
  private lazy val text: String = AnfModule(samples_)

  /** The code counted: each function, by an interpreter that builds little. */
  private def counted(code: Code): Normalized[?] = code(Closures)

  private lazy val ox_ : List[(String, Datum)] = ReadSource(classOf[ox.Ox])
  private val read = Set("ox/internal/ThreadHerd.tasty", "ox/OxError.tasty", "ox/unsupervised$package.tasty",
    "ox/supervised$package.tasty", "ox/fork$package.tasty")

  test("the functions of the sample classes are the ones kept, and nothing of the samples is left out") {
    if sys.env.contains("FRFLOW_ROCQ_WRITE") then Files.writeString(kept, text): Unit
    assertEquals(text, Files.readString(kept))
    assertEquals(counted(samples_).refused, Nil)
  }

  test("of the five files of Ox the Ox model reads, every method, initialiser, function and argument by name is " +
    "normalised: 99 functions") {
    val model = counted(Normalize(trees(ox_.filter((path, _) => read.exists(path.endsWith)))))
    assertEquals((model.functions.size, model.refused), (99, Nil))
  }

  test("of the whole of Ox, all is normalised but three methods that make a lazy value: 2929 functions") {
    val ox = counted(Normalize(trees(ox_)))
    assertEquals(ox.refused.map(_._2).distinct, List("a lazy value made in a method"))
    assertEquals(ox.refused.map(_._1).sorted, List("ox.flow.FlowOps.groupedWeightedWithin",
      "ox.flow.FlowTextOps.decodeStringUtf8", "ox.flow.internal.groupByImpl$package$.groupByImpl"))
    assertEquals(ox.functions.size, 2929)
  }

  test("Rocq checks the functions of the sample classes".tag(Live)) {
    val library = List("Base", "Executions", "Jvm/Prog", "Jvm/Machine", "Scala/Tree", "Scala/Program", "Scala/Table",
      "Scala/Equal", "Scala/Value", "Scala/Meaning", "Scala/Jdk", "Scala/LibraryData", "Scala/LibraryCollections",
      "Scala/LibraryJdk", "Scala/LibraryValues", "Scala/Library", "Code/Outside", "Code/Prims", "Code/Anf")
    assertEquals(ThreadsRocq.failing(List("Samples/Functions.v" -> text), library), None)
  }
