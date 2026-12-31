package frflow.proof.layout

import frflow.core.analysis.resolution.Resolved
import frflow.core.name.{ProverNames, NodeId}
import frflow.proof.prover.ast.*
import frflow.proof.prover.lower.{Atoms, LowerKeeps, LowerObligation, LowerType}
import frflow.proof.prover.term.{ProverTerm, Printed, Scope}
import frflow.proof.obligation.*
import frflow.proof.terms.{Conjoined, TermTable}

/** The modules of one node, from its obligations: `Spec` (its claim, each conjunct a try names, what `cover_` and
  * `made_` declare, and every obligation's statement), `Auto` (`complete` by automation), `Impl` (`impl`),
  * `Theorems` (`holds`: its claim from its leaves), `Checks` (the other obligations) and `Tries` (the tries within
  * their budget), each proof's axioms audited beside it. `Checks` and `Tries` import no composition, so they are
  * judged whether or not `complete` goes through; `Tries` names what the node states alone, no proof, so a change
  * to a proof tries nothing again. An authored obligation's theorem is the proof file's.
  */
object NodeModules:
  def of(r: Resolved, table: TermTable, o: NodeObligations): List[ProverModule] = of(Lowering(r, table), o)

  def of(l: Lowering, o: NodeObligations): List[ProverModule] =
    List(Some(spec(l, o)), auto(l, o), impl(l, o), theorems(l, o), checks(l, o), tries(l, o)).flatten

  private def module(l: Lowering, n: NodeId, part: NodePart, decls: List[Decl]): ProverModule =
    val name = l.layout.ofNode(n, part)
    val spec = Option.when(part != NodePart.Spec)(l.layout.ofNode(n, NodePart.Spec)).toList
    val namespace = if part == NodePart.Spec then Names.path(l.kb.value, n.value)
      else Names.path(l.kb.value, n.value, part.toString)
    val m = Imports.onto(l, ProverModule(name, Nil, Preamble.generated, namespace, Nil, decls))
    m.copy(imports = (m.imports ++ spec).distinct)

  private def spec(l: Lowering, o: NodeObligations): ProverModule =
    // A trusted fact states no claim (a schedule's module holds its freezing try only).
    val said = l.resolved.theory.node(o.node).filter(_.statement.stated).flatMap(_.statement.said)
    val rule = l.resolved.theory.node(o.node).exists(_.statement.rule)
    val params = claimParams(l, o.node)
    // A rule's claim is `True`: Rocq has it of every value already, as a guard, and its `∀` over every value is false
    // of any rule some value breaks; what is asked of it is `cover_`, `made_`, `start_` and `inhabited_`.
    val claim = said.map(f => Decl.Def(defs, Names.builtin("claim"), params, Atoms.name("Prop"),
      if rule then Atoms.name("True")
      else Printed.claim(l.env, l.naming, l.guards, l.provided(o.node))(f.term)))
    val indices = o.tried.map(_.name).collect { case ObligationName.Tried(TryKind.RestatesConjunct(_, i)) => i }
    val conjuncts = said.toList.flatMap(f => Conjoined.of(f.term, ProverTerm[LExpr](l.env)).zipWithIndex.collect {
      case (c, i) if indices.contains(i + 1) =>
        Decl.Def(defs, Names.builtin(ProverNames.conjunct(i + 1)), params, Atoms.name("Prop"), c(Scope(0, l.naming)))
    })
    val declared = o.required.flatMap(x => kept(x.goal)).flatMap(lowered(l, _))
    val obligations = (o.required ++ o.tried).map(LowerObligation(l.props)(_))
    val m = module(l, o.node, NodePart.Spec, claim.toList ++ conjuncts ++ declared ++ obligations :+ Decl.MatchEqns)
    m.copy(imports = (m.imports ++ l.ofCode((o.required ++ o.tried).map(_.goal))).distinct)

  /** The binders of a node's claim: its opaque types, then its symbols, as `LowerProp` applies it. */
  private def claimParams(l: Lowering, n: NodeId): List[LBinder] =
    val terms = l.table.claims.getOrElse(n, frflow.proof.terms.OpenTerms.empty)
    Option.when(terms.sorts.nonEmpty)(LBinder.Several(terms.sorts.map(s => Names.ident(s.value)), Atoms.name("Type")))
      .toList ++ terms.symbols.map(s => LBinder.Explicit(Names.ident(s.value), LowerType.binder(l.table.typeOf(s))))

  /** What `made_` states: the `makes_<maker>` the statement applies. */
  private def kept(p: Prop): List[Prop.Makes] = p match
    case m: Prop.Makes      => List(m)
    case Prop.Forall(_, b)  => kept(b)
    case Prop.OfCode(_, b)  => kept(b)
    case Prop.Implies(_, c) => kept(c)
    case _                  => Nil

  private def lowered(l: Lowering, m: Prop.Makes): List[Decl] =
    List(LowerKeeps(l.env, l.table, l.naming).makes(m)).flatMap {
      case Decl.Namespace(_, ds) => ds // declared in the node's own namespace: the `always`'s
      case other                 => List(other)
    }

  /** `complete` by FrFlow's automation, and its audit; or, proven in the developer's file, only the audit of that
    * proof (`Print Assumptions`), as every required obligation is judged.
    */
  private def auto(l: Lowering, o: NodeObligations): Option[ProverModule] =
    o.required.find(_.name == ObligationName.Complete).map(x =>
      if x.discharge == Discharge.Authored then module(l, o.node, NodePart.Auto,
        List(Decl.PrintAxioms(Names.path(l.kb.value, o.node.value, "Proofs", "complete"))))
      else module(l, o.node, NodePart.Auto, List(theorem(l, o.node, x), audit(l, o.node, NodePart.Auto, "complete"))))

  private def impl(l: Lowering, o: NodeObligations): Option[ProverModule] =
    o.required.find(_.name == ObligationName.Impl).map(x => module(l, o.node, NodePart.Impl,
      List(theorem(l, o.node, x), audit(l, o.node, NodePart.Impl, "impl"))))

  private def theorems(l: Lowering, o: NodeObligations): Option[ProverModule] =
    val c = Composition(l)
    o.required.find(_.name == ObligationName.Complete).filter(_ => c.composed(o.node)).map { x =>
      val complete = if x.discharge == Discharge.Authored then path(l, o.node, "Proofs", "complete")
        else path(l, o.node, "Auto", "complete")
      val holds = Decl.Documented(s"${o.node.value} holds of every world meeting what is below it.",
        Decl.Theorem(Nil, Names.builtin("holds"), Nil, l.props.statement(c.holds(o.node)),
          Proof.Below(c.holdsProof(o.node, complete, x.goal)), Break.SameLine))
      module(l, o.node, NodePart.Theorems, List(holds, composed, audit(l, o.node, NodePart.Theorems, "composed")))
    }

  /** What is audited once `holds` is read: a lemma of nothing (`0 = 0`, which names nothing a domain term could
    * be named as), so that the audit says Rocq read the composition whole and costs nothing. `holds` itself is
    * not audited: its proof is `complete`, audited in `Auto`, applied to its parts' `holds`, and an audit of it
    * reads every proof below the node again, at each node above them. What those proofs rest on is judged where
    * each is checked, and a node is proven only once its parts are.
    */
  private val composed: Decl = Decl.Documented("Rocq read the composition whole.",
    Decl.Theorem(Nil, Names.builtin("composed"), Nil, LExpr.Infix(LOp.Eq, LExpr.Num(0), LExpr.Num(0)), Proof.Rfl,
      Break.SameLine))

  private def checks(l: Lowering, o: NodeObligations): Option[ProverModule] =
    val others = o.required.filterNot(x => x.name == ObligationName.Complete || x.name == ObligationName.Impl)
    val proven = others.flatMap(x => List(theorem(l, o.node, x), audit(l, o.node, NodePart.Checks,
      LowerObligation.name(x.name).text)))
    val rest = Option.when(others.exists(atRest(l, _)))(ExecutionsLibrary.rest).toList
    Option.when(proven.nonEmpty)(module(l, o.node, NodePart.Checks, proven)).map(m =>
      m.copy(imports = m.imports ++ rest))

  /** A `feasible` FrFlow tries of a model about executions: the execution in which nothing happens meets parts
    * that say what follows an event (`frflow_feasible`, the library's).
    */
  private def atRest(l: Lowering, x: Obligation): Boolean = x.name == ObligationName.Feasible &&
    x.discharge == Discharge.Auto && l.resolved.theory.vocabulary.types.exists(ExecutionsLibrary.has)

  private def tries(l: Lowering, o: NodeObligations): Option[ProverModule] =
    val tried = o.tried.map(x => x.discharge match
      case Discharge.Attempt(h) => Decl.Budgeted(h, theorem(l, o.node, x))
      case _                    => theorem(l, o.node, x))
    Option.when(tried.nonEmpty)(module(l, o.node, NodePart.Tries, tried))

  /** `theorem name : Obl.name`, by FrFlow's automation or by the proof file's theorem of that name. A statement
    * about the code read has no automation: until the proof file proves it, it stands open at once
    * (`frflow_by_hand`).
    */
  private def theorem(l: Lowering, n: NodeId, x: Obligation): Decl =
    val name = LowerObligation.name(x.name)
    val tried = if atRest(l, x) then "frflow_feasible" else if ofCode(x.goal) then "frflow_by_hand" else "frflow_auto"
    val proof = if x.discharge == Discharge.Authored then Proof.Below(path(l, n, "Proofs", name.text))
      else Proof.Tactics(List(tried))
    Decl.Theorem(Nil, name, Nil, LExpr.Const(List(Names.builtin("Obl"), name)), proof, Break.SameLine)

  private def ofCode(p: Prop): Boolean = p match
    case Prop.OfCode(_, _) => true
    case _                 => false

  private def audit(l: Lowering, n: NodeId, part: NodePart, name: String): Decl =
    Decl.PrintAxioms(Names.path(l.kb.value, n.value, part.toString, name))

  private def path(l: Lowering, n: NodeId, module: String, name: String): LExpr =
    LExpr.Const(Names.path(l.kb.value, n.value, module, name))

  private val defs: List[Attr] = List(Attr.FrflowDefs)
