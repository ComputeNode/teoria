package frflow.project.rocq

import frflow.core.code.Datum
import frflow.decision.content.Sha
import frflow.dsl.compiled.source.CountSource
import java.nio.file.Files
import java.nio.file.Path

/** The whole of Ox 1.1.0 (`com.softwaremill.ox:core_3:1.1.0`), read from the TASTy of its jar into Rocq as the
  * trees the compiler typed (`modules/proof/rocq/FrFlow/Scala/Tree.v`), a Rocq file for each TASTy file, nothing
  * chosen or left out. The files are generated here and not kept; `FRFLOW_ROCQ_WRITE=1` writes them beside the
  * files kept by hand, for an editor to open those against.
  */
class OxSourceSuite extends munit.FunSuite:
  override val munitTimeout = scala.concurrent.duration.Duration(60, "min")

  private val out = Path.of(sys.env.getOrElse("FRFLOW_OX_TREES", "examples/ox/rocq/Ox/Tree"))
  private def read: List[(String, Datum)] = OxSource.read

  /** The constructors of `tree`: the forms counted (those of `sym`, `ty` and `const` are not trees). */
  private val forms = Set("Ident", "Select", "SelectOuter", "This", "Super", "Literal", "New", "Apply", "TypeApply",
    "NamedArg", "Typed", "Assign", "Block", "Closure", "If", "Match", "SummonFrom", "Try", "Return", "While",
    "Repeated", "Inlined", "ValDef", "DefDef", "TypeDef", "ClassDef", "PackageClause", "Imported", "Exported",
    "TypeTree", "CaseDef", "Bind", "Unapply", "Alternatives", "TypeTest", "Wildcard", "Other")

  private def others(d: Datum): Int = d.constructors.count(_ == "Other")

  test("every tree of Ox's TASTy is read, once: the compiler's own traversal counts the same of each form") {
    val mine = read.flatMap(_._2.constructors).filter(forms).groupBy(identity).view.mapValues(_.size).toMap
    assertEquals(mine, CountSource(classOf[_root_.ox.Ox]))
    assertEquals(read.map(_._2).map(others).sum, 0)
    assertEquals((read.size, mine.values.sum), (116, 38939))
  }

  test("the files generated from Ox's trees are what they were: the trees, their index, what Ox takes from outside") {
    val generated = OxSource.trees ++ OxSource.beside
    if sys.env.contains("FRFLOW_ROCQ_WRITE") then
      Files.createDirectories(out)
      generated.foreach((name, text) => Files.writeString(out.resolve(name), text))
    assertEquals(Sha(generated.map((name, text) => s"$name\n$text").mkString("\u0000")).take(16), "1dc54852a47a9151")
    assertEquals((OxSource.trees.size, OxSource.outside.size), (116, 513))
  }

  /** The files kept by hand beside the trees, each checked by Rocq against what it computes from them. */
  private val kept = List("Kernel.v", "Assumed.v", "Memory.v")

  /** The library the files are over: the trees, and what is computed from them. */
  private val library = List("Jvm/Prog", "Jvm/Machine", "Scala/Tree", "Scala/Program", "Scala/Table", "Scala/Equal",
    "Scala/Value", "Scala/Meaning", "Scala/Jdk", "Scala/LibraryData", "Scala/LibraryCollections", "Scala/LibraryJdk",
    "Scala/LibraryValues", "Scala/Library")

  test(("Rocq reads every file, and checks that Ox's trees are closed, what they take from outside, the kernel, " +
      "what it assumes of the JDK, and its variables").tag(Rocq)) {
    val all = OxSource.trees ++ OxSource.beside ++ kept.map(n => n -> Files.readString(out.resolve(n)))
    assertEquals(ThreadsRocq.failing(all.map((name, text) => s"Ox/Tree/$name" -> text), library), None)
  }
