package frflow.proof.layout

import frflow.core.name.{DefName, KbName, NodeId, RelPath}
import frflow.proof.prover.ast.{ModuleName, Names}

/** Where each generated module and each authored proof file lives. */
final case class Layout(kb: KbName):
  private def generated(rest: String*): ModuleName = ModuleName(Names.path("FrFlowGen" :: kb.value :: rest.toList*))
  def types: ModuleName = generated("Types")
  /** The code read for a model that speaks of its execution, or whose structures are given classes: its files as
    * trees, what they define, and what an execution of it is.
    */
  def code: ModuleName = generated("Code")
  def codeUnit(name: String): ModuleName = generated("Code", name)
  /** How the values of the code read are read as the model's typed values (`rocq.ReadingsModule`). */
  def readings: ModuleName = generated("Readings")
  /** The names of what the statements call by a label (`rocq.LabelModules`). */
  def labels: ModuleName = generated("Labels")
  /** Every define's module: what a proof file imports to state things about the domain. */
  def domain: ModuleName = generated("Domain")
  def define(d: DefName): ModuleName = generated("Domain", s"Def_${d.value}")
  def rootImpl: ModuleName = generated("RootImpl")
  /** What is asked of the theory as a whole: consistency, vacuity, the examples; and what FrFlow proves of it. */
  def wholeSpec: ModuleName = generated("Whole", "Spec")
  def whole: ModuleName = generated("Whole")
  /** An example tried against the claims, beside `whole`: each in a module of its own, named as its lemma, so
    * that they are tried side by side.
    */
  def wholeCheck(lemma: String): ModuleName = generated("Whole", "Checks", lemma)
  /** The developer's proofs of what is asked of the theory as a whole (owner §39: a consistency group FrFlow cannot
    * witness), `rocq/Proofs/<Model>/Whole.v`, and the module printing what each rests on.
    */
  def wholeProofs: ModuleName = ModuleName(Names.path("Proofs", kb.value, "Whole"))
  def wholeAudit: ModuleName = generated("Whole", "Audit")
  def ofNode(n: NodeId, part: NodePart): ModuleName = generated(n.value, part.toString)
  /** A step refuted on a case (`RefutesModule`). */
  def refutes(n: NodeId): ModuleName = generated(n.value, "Refutes")
  def proofs(n: NodeId): ModuleName = ModuleName(Names.path("Proofs", kb.value, n.value))
  def lemmas: ModuleName = ModuleName(Names.path("Proofs", kb.value, "Lemmas"))
  def proofsDir: RelPath = RelPath.fromIdentifiers("rocq", s"Proofs/${kb.value}")

object Layout:
  /** The library's modules a statement of the code read names things of, each by the module it is in: loaded, and
    * never imported, so that no name of a model is read as the library's.
    */
  val ofCode: List[ModuleName] = List("Code" -> "Computes", "Code" -> "Reading", "Code" -> "ReadingEnums",
    "Code" -> "Conforms", "Scala" -> "Tree").map((in, m) => ModuleName(Names.path("FrFlow", in, m)))

  /** The library's modules a statement names where it binds a word a definition from outside the code gives. */
  val ofOutside: List[ModuleName] =
    List("Code" -> "Assumed", "Rules" -> "Total").map((in, m) => ModuleName(Names.path("FrFlow", in, m)))
