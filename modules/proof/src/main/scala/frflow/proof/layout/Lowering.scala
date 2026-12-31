package frflow.proof.layout

import frflow.core.analysis.outside.{Guards, Reads}
import frflow.core.analysis.Reserved
import frflow.core.analysis.resolution.Resolved
import frflow.core.code.Code
import frflow.core.name.{KbName, NodeId, SymbolName}
import frflow.core.spec.Range
import frflow.core.term.interpret.Guard
import frflow.core.term.language.Sym
import frflow.core.ty.Ty
import frflow.core.vocab.SymbolType
import frflow.proof.obligation.Prop
import frflow.proof.prover.ast.{LExpr, ModuleName, Names}
import frflow.proof.prover.lower.{LowerComputes, LowerEnv, LowerProp, Naming}
import frflow.proof.prover.term.Printed
import frflow.proof.terms.{Among, Computes, Stated, TermTable}

/** How one FrModel is lowered, computed once for every module: its environment, the names a binder may not take
  * (every symbol, every domain type), what always holds of what each statement is about, and the lowering of
  * propositions. `canonical` names every variable by the order it is bound (`Naming`): the lowering a node's content
  * prints its meaning with.
  */
final class Lowering(val resolved: Resolved, val table: TermTable, canonical: Boolean = false):
  private val v = resolved.theory.vocabulary
  val kb: KbName = resolved.theory.name
  val layout: Layout = Layout(kb)
  /** The defines a rule calls, and those of them lowered twice (`RuleSide`). */
  val ruleSide: RuleSide = RuleSide.of(resolved)
  val env: LowerEnv = LowerEnv(kb,
    d => table.defines.get(d).toList.flatMap(_.symbols.map(s => Names.ident(s.value))), v.dataType, ruleSide.twice)

  /** A variable takes no name a symbol, the FrModel's namespace or a name the generated files write themselves
    * (`Reserved`) prints as, and no domain type's.
    */
  val naming: Naming = Naming.over(v.symbols.map(_.name.value).toSet ++ Reserved.names + kb.value,
    (v.types.map(_.typeName.value) ++ v.sorts.map(_.name.value)).toSet).copy(canonical = canonical)

  /** What always holds that a statement takes. */
  val guards: List[Guard] = Guards.of(resolved.theory)

  /** The values provided where the code runs a statement mentions: what always holds of each is a hypothesis. */
  def provided(n: NodeId): List[(SymbolName, Ty)] = Reads.provided(resolved.theory, n)
  val props: LowerProp[LExpr] = LowerProp[LExpr](table, env, naming, LowerProp.Values(fromOutside,
    s => resolved.theory.code.attached.get(s).exists(a => a.code.coded || (a.code match
      case Code.Valued(_) | Code.Among(_, _) => true
      case other                             => other.provided)),
    s => Computes.of(resolved.theory, s).map(LowerComputes[LExpr](kb, naming)(_)).toList,
    s => Among.of(resolved.theory, s).map(LowerComputes[LExpr](kb, naming).among(_)),
    s => Stated.of(resolved.theory, s).nonEmpty))

  /** What a module holding these statements imports for those of the code read: the code, how its values are
    * read, and the library's modules they name.
    */
  def ofCode(statements: List[Prop]): List[ModuleName] =
    val stated = statements.exists(bindsLibrary)
    val any = stated || statements.exists {
      case Prop.OfCode(_, _) => true
      case _                 => false
    }
    if any then layout.code :: layout.readings :: Layout.ofCode ++ (if stated then Layout.ofOutside else Nil)
    else Nil

  /** Whether a statement binds a library: it binds a word a definition from outside the code gives. */
  def bindsLibrary(p: Prop): Boolean = props.opens(p).symbols.exists(s => Stated.of(resolved.theory, s).nonEmpty)

  def node(n: NodeId): Boolean = resolved.theory.node(n).nonEmpty
  def isDefine(name: String): Boolean = v.defines.exists(d => d.name.value == name ||
    ruleSide.twice(d.name) && LowerEnv.guarded(d.name).value == name)

  /** What a statement takes of a value where it binds it: of an execution of code read, that it is one (`runs`);
    * of a value provided where the code runs, what always holds of it.
    */
  private def fromOutside(s: SymbolName): List[LExpr] = runs(s).toList ++ always(s) ++
    Stated.of(resolved.theory, s).map(LowerComputes[LExpr](kb, naming).stated(_)).toList

  /** `(Code.runs s)`, of a word that is an execution of the code read: what the generated `Code` module says. */
  private def runs(s: SymbolName): Option[LExpr] =
    resolved.theory.code.attached.get(s).map(_.code).collect { case Code.Executing(_) =>
      LExpr.Paren(LExpr.App(LExpr.Const(Names.path(kb.value, "Code", "runs")),
        List(LExpr.Name(Names.ident(s.value))))) }

  /** What always holds of a value provided where the code runs, at its symbol: a value from outside (owner §21). */
  private def always(s: SymbolName): List[LExpr] =
    val t = resolved.theory
    val provided = t.code.attached.get(s).exists(_.code.provided)
    v.symbol(s).map(_.ty).collect { case SymbolType.Typed(ty) if provided => ty }.toList.flatMap(ty =>
      Guards.byAlways(t).filter((n, _) => t.node(n).flatMap(_.statement.range).exists {
        case Range.Made(u) => Guards.applies(t, u, ty)
        case _             => false
      }).map((_, g) => Printed.formula[LExpr, Boolean](env, naming)([T[_]] => (sym: Sym[T]) =>
        g.of[T, Any](ty, sym).fold(sym.bool(true))(_(sym.param[Any](s, ty))))))
