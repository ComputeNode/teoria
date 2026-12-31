package frflow.core.anf

import frflow.core.code.Datum
import scala.collection.mutable

/** Code normalised (`docs/CODE.md`, `FrFlow/Code/Anf.v`): one function per method, per initialiser of a class,
  * per member of a class computed once, per lambda and per argument passed by name. What the code's trees say
  * of names, of the order of evaluation and of patterns is read here; what depends on values is left to the
  * operations. The result is the code for every interpreter (`Code`): the trees are read once, and each
  * interpreter is given the same calls. A function that is not normalised is left out, with the reason.
  */
object Normalize:
  def apply(files: List[Datum]): Code = standing(files, Map.empty)

  /** The same, where methods of the code stand for definitions from outside it: a call of a definition `stands`
    * names (by what declares it and its name) runs the method given for it (by its object's class and its
    * name), on what the call is made on and then its arguments. A member of Scala's library that runs a function
    * it is given is written so, as plain Scala, and read as the rest of the code is.
    */
  def standing(files: List[Datum], stands: Map[(String, String), (String, String)]): Code =
    val table = Defined(files.map(Tree.of))
    [A, S] => (alg: Anf[A, S]) => Normalizer(table, alg, stands).all()

  private final class Normalizer[A, S](val table: Defined, val alg: Anf[A, S],
      val stands: Map[(String, String), (String, String)]) extends NormalizePatterns[A, S]:
    import Tree.*
    private val found: mutable.ListBuffer[AnfFunction[S]] = mutable.ListBuffer.empty
    private val refused: mutable.ListBuffer[(String, String)] = mutable.ListBuffer.empty

    def all(): Normalized[S] =
      table.everyClass.foreach { c =>
        within = c.name
        function(s"init ${c.name}")(initialiser(c))
        c.body.foreach {
          case d @ DefDef(s: Sym.Member, _, _, Some(body), _)           => function(s.key)(method(c, d, body))
          case ValDef(s, flags, _, Some(rhs)) if flags.contains("Lazy") => function(s.key)(once(c, s, rhs))
          case _                                                        => ()
        }
      }
      Normalized(found.toList, refused.toList)

    /** One function and those written inside it, kept together or left out together. */
    private def function(what: String)(make: => AnfFunction[S]): Unit =
      nested.clear()
      try
        val made = make
        found += made
        found ++= nested
      catch case e: Refused => refused += (what -> e.why)

    /** The scope a member's body is read in: `this`, of each class the object is of. */
    private def ofThis(c: ClassDef, names: Names): Scope =
      val self = table.own(c.name).map(a => s"this:$a" -> Bound.Plain(alg.variable("this")))
      Env(self.toMap, capturing = true, names)

    private def named(owner: String, name: String): String =
      s"${Plain(owner.split('.').last)}_${Plain(name)}_${numbered()}"

    private def method(c: ClassDef, d: DefDef, body: Tree): AnfFunction[S] =
      val names = Names()
      val params = Defined.params(d).map(p => (p, names.fresh(p.s.key.takeWhile(_ != '#'))))
      val result = stmt(expr(body)(using ofThis(c, names).havingAll(params.map(parameter))))
      AnfFunction(FunctionKind.Method(d.s), "m_" + named(c.name, d.s.key.split('.').last), params.map(_._2), result)

    /** A member of a class computed once, when it is first read (`Anf.member`). */
    private def once(c: ClassDef, s: Sym, rhs: Tree): AnfFunction[S] =
      val result = stmt(expr(rhs)(using ofThis(c, Names())))
      AnfFunction(FunctionKind.Lazy(s), "lazy_" + named(c.name, name(s)), Nil, result)

    /** What making an object of a class runs on it. */
    private def initialiser(c: ClassDef): AnfFunction[S] =
      val names = Names()
      val ps = c.ctor match
        case d: DefDef => Defined.params(d).map(p => (p, names.fresh(p.s.key.takeWhile(_ != '#'))))
        case _         => Nil
      given Scope = ofThis(c, names).havingAll(ps.map(parameter))
      val result = stmt(accessors(c, ps)(parents(c)(members(c.body)(value(alg.unit)))))
      AnfFunction(FunctionKind.Init(c.name), "init_" + named(c.name, "new"), ps.map(_._2), result)

    private def written(name: String, a: A): R = does(alg.setField(alg.variable("this"), name, a))

    /** The constructor's parameters that are fields, written. */
    private def accessors(c: ClassDef, ps: List[(ValDef, String)])(next: R): R =
      val given_ = ps.map((p, x) => name(p.s) -> x).toMap
      c.body.foldRight(next) {
        case (ValDef(s, flags, _, None), rest) if flags.contains("ParamAccessor") =>
          given_.get(name(s)).fold(rest)(x => after(written(name(s), alg.variable(x)))(rest))
        case (_, rest)                                                            => rest
      }

    private def name(s: Sym): String = s match
      case Sym.Member(_, n, _) => n
      case Sym.Local(n, _)     => n
      case Sym.NoSym           => ""

    /** Each parent that is a class of the code, initialised with what it is given. */
    private def parents(c: ClassDef)(next: R)(using Scope): R = c.parents.foldRight(next) { (p, rest) =>
      Defined.made(p).flatMap(Defined.tyClass).filter(table.classOf(_).isDefined).fold(rest)(parent =>
        each(Defined.spineArgs(p).map(expr), "arg")(vs =>
          after(does(alg.init(parent, alg.variable("this"), vs)))(rest)))
    }

    /** The values and statements of a class's body, in order. */
    private def members(body: List[Tree])(next: R)(using Scope): R = body.foldRight(next) {
      case (ValDef(s, flags, _, Some(rhs)), rest) =>
        if flags.contains("Lazy") || flags.contains("Module") then rest
        else bind(expr(rhs), name(s))(v => after(written(name(s), v))(rest))
      case (_: ValDef | _: DefDef | _: ClassDef | Unmeant("TypeDef" | "Imported" | "Exported"), rest) => rest
      case (other, rest)                          => after(expr(other))(rest)
    }
