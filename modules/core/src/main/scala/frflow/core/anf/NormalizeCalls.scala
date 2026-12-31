package frflow.core.anf

import frflow.core.code.Datum

/** A call normalised: what a member is, and which arguments it takes by name, is read of the table here. */
private[anf] trait NormalizeCalls[A, S] extends NormalizeExprs[A, S]:
  import Tree.*

  def applied(f: Tree, targs: List[Datum], args: List[Given])(using Scope): R = f match
    case Apply(g, more)        => applied(g, targs, more.map(Right(_)) ++ args)
    case TypeApply(g, ts)      => applied(g, ts, args)
    case Select(New(ty), ctor) => construct(ty, ctor, targs, args)
    case Select(on, s)         => select(expr(on), s, targs, args)
    case Ident(s) if called(s) => local(s, args)
    case Ident(s)              => ident(s, targs, args)
    case Typed(g, _)           => applied(g, targs, args)
    case _                     => abort("a call of what is neither a name nor a member")

  /** Whether a name is a function written in the code that takes arguments: applied, also to none (`f()`), it is
    * called.
    */
  private def called(s: Sym)(using e: Scope): Boolean = (s, e.bound.get(s.key)) match
    case (Sym.Local(_, _), Some(Bound.Made(_, d, _))) => d.paramss.nonEmpty
    case (Sym.Local(_, _), None)                      =>
      e.capturing && table.localDef(within, s).exists(_.paramss.nonEmpty)
    case _                                            => false

  /** The arguments of a call in order: one taken by name is a thunk, the others are evaluated. */
  def evaluated(byName: List[Boolean], args: List[Given])(next: List[A] => R)(using Scope): R = args match
    case Nil       => next(Nil)
    case a :: rest =>
      val more = (v: A) => evaluated(byName.drop(1), rest)(vs => next(v :: vs))
      (byName.headOption.contains(true), a) match
        case (true, Right(t)) => more(thunk(t))
        case (true, Left(_))  => refuse("a value given where an argument is taken by name")
        case (_, Right(t))    => bind(expr(t), "arg")(more)
        case (_, Left(v))     => more(v)

  private def takenByName(d: DefDef): List[Boolean] = Defined.params(d).map(Defined.byName)

  def select(on: R, s: Sym, targs: List[Datum], args: List[Given])(using Scope): R = s match
    case Sym.Member(owner, name, _) => table.kindOf(s) match
      case Kind.Method(d) =>
        bind(on, "on")(v => evaluated(takenByName(d), args)(vs => does(alg.callMethod(s, v, vs))))
      case Kind.Field     => bind(on, "on")(v => does(alg.getField(v, name)))
      case Kind.Lazy      => bind(on, "on")(v => does(alg.callMethod(s, v, Nil)))
      case Kind.Module(c) => does(alg.moduleObject(c))
      case Kind.Inner     => abort(s"an object declared in a class, one for each object of the class: $name")
      case Kind.Outside   => stood(owner -> name, on, args).orElse(universal(owner -> name)(on, targs, args))
        .getOrElse(bind(on, "on")(v =>
          if table.implementedSomewhere(s) || (args.isEmpty && table.heldSomewhere(s)) then
            evaluated(Nil, args)(vs => does(alg.callOverride(s, v, targs, vs)))
          else outside(s, v, targs, args)))
    case _                          => abort("a member that is no member")

  def ident(s: Sym, targs: List[Datum], args: List[Given])(using Scope): R = s match
    case Sym.Local(_, _) if args.isEmpty => read(s.key)
    case Sym.Local(_, _)                 => local(s, args)
    case Sym.Member(owner, name, _)      => table.kindOf(s) match
      case Kind.Module(c) => does(alg.moduleObject(c))
      case Kind.Outside   =>
        universal(owner -> name)(abort("nothing to compare"), targs, args)
          .getOrElse(outside(s, alg.unit, targs, args))
      case _              => select(thisOf(owner), s, targs, args)
    case Sym.NoSym                       => abort("a name that names nothing")

  /** A call of a definition from outside that a method of the code stands for: the method, called on its
    * object, given what the call is made on and then the arguments.
    */
  private def stood(member: (String, String), on: R, args: List[Given])(using Scope): Option[R] =
    stands.get(member).flatMap((cls, name) => table.methodOf(cls, name).map(cls -> _)).map { (cls, d) =>
      bind(does(alg.moduleObject(cls)), "model")(model => bind(on, "on")(v =>
        evaluated(takenByName(d).drop(1), args)(vs => does(alg.callMethod(d.s, model, v :: vs)))))
    }

  /** A function written in the code, called. One of an enclosing method, called from a class written inside
    * it, is found among what the class captured.
    */
  private def local(s: Sym, args: List[Given])(using e: Scope): R = e.bound.get(s.key) match
    case Some(Bound.Made(f, d, _)) => evaluated(takenByName(d), args)(vs => does(alg.applyClosure(f, vs)))
    case Some(_)                   => abort(s"a call of what is no function: ${s.key}")
    case None                      => table.localDef(within, s).filter(_ => e.capturing) match
      case Some(d) =>
        evaluated(takenByName(d), args)(vs => does(alg.applyClosure(alg.captured(s.key), vs)))
      case None    => abort(s"a function that is not in scope: ${s.key}")

  /** What is said of every value, and so is no method of a class. */
  private def universal(member: (String, String))(on: R, targs: List[Datum], args: List[Given])(using Scope)
      : Option[R] =
    val (owner, name) = member
    val two = (compare: (A, A) => S) => bind(on, "left")(v => evaluated(Nil, args) {
      case List(w) => does(compare(v, w))
      case _       => abort(s"a comparison with other than one argument: $name")
    })
    val typed = (test: (A, Datum) => S, otherwise: A => R) => bind(on, "on")(v => targs match
      case List(t) => does(test(v, t))
      case _       => otherwise(v))
    if !Set("scala.Any", "java.lang.Object", "scala.AnyRef")(owner) then None
    else name match
      case "=="                              => Some(two(alg.equal))
      case "!="                              => Some(two(alg.notEqual))
      case "eq"                              => Some(two(alg.sameReference))
      case "isInstanceOf"                    =>
        Some(typed(alg.instanceOf, _ => abort("isInstanceOf with other than one type")))
      case "asInstanceOf" | "$asInstanceOf$" => Some(typed(alg.cast, value))
      case _                                 => None

  /** The members of Scala's library that take an argument by name (`Library.pure`): what an option, an either
    * or a map falls back to. That the library says the same of every definition the code calls is checked in Rocq
    * (`Prims.takes`), of the calls `OutsideCalls` finds.
    */
  private def byNameOf(owner: String, name: String): List[Boolean] =
    val option = Set("scala.Option", "scala.Some", "scala.None$")(owner) && Set("getOrElse", "orElse", "fold")(name)
    val either = Set("scala.util.Either", "scala.util.Left", "scala.util.Right",
      "scala.util.Either$.LeftProjection")(owner) && name == "getOrElse"
    val map = owner.startsWith("scala.collection") && name == "getOrElse"
    if option || either then List(true) else if map then List(false, true) else Nil

  /** `a && b` and `a || b`: the right side is evaluated only where the left does not decide (JLS 15.23, 15.24). */
  private def shortCut(name: String, on: A, right: Tree)(using Scope): R =
    val decided = (b: Boolean) => alg.ret(alg.const(Datum.of("CBool", Datum.Truth(b))))
    if name == "&&" then does(alg.iff(on, stmt(expr(right)), decided(false)))
    else does(alg.iff(on, decided(true), stmt(expr(right))))

  /** A definition from outside called. */
  def outside(s: Sym, on: A, targs: List[Datum], args: List[Given])(using Scope): R = s match
    case Sym.Member("scala.Boolean", name @ ("&&" | "||"), _) => args match
      case List(Right(right)) => shortCut(name, on, right)
      case _                  => abort(s"$name with other than one argument")
    case Sym.Member(owner, name, _) =>
      evaluated(byNameOf(owner, name), args)(vs => does(alg.callExtern(s, on, targs, vs)))
    case _                          => abort("a definition from outside that is no member")
