package frflow.proof.rocq

import frflow.core.anf.Sym
import frflow.core.name.TypeName
import frflow.core.ty.{DataType, Field}
import frflow.proof.layout.{Layout, Lowering}
import frflow.proof.prover.ast.*
import frflow.proof.prover.lower.LowerComputes
import frflow.proof.rocq.RocqNames.Scope
import frflow.core.analysis.ReadAs
import frflow.proof.terms.Computes

/** How the values of the code read are read as a model's typed values (`FrFlow/Code/Reading.v`): for each domain
  * type the members a method of the code computes hold, take or give, its reading `r_<Type>`. A record is read of
  * an object of its class, each field read as its type's values, as the record made of them; an enum as
  * `EnumReadings` says. A structure's state is the record of the objects of the class given for it. A type is read
  * after those its fields are read as. Where an enum has a case that holds nothing, the readings speak of the
  * code's table: where the enum's module is.
  */
object ReadingsModule:
  def of(l: Lowering): Option[ProverModule] =
    val t = l.resolved.theory
    val computed = Computes.all(t)
    val read = computed.flatMap(c => c.holds :: c.gives :: c.takes)
    val types = read.flatMap(ReadAs.data(t, _)).distinct.flatMap(t.vocabulary.dataType)
    val readings = ReadAs.unread(t).toList.sortBy(_._1.value).map(unread) ++ types.map {
      case p: DataType.Product => record(l, p)
      case s: DataType.Sum     => EnumReadings.of(l, s)
    }
    val methods = if computed.isEmpty then Nil else computed.map(method(l, CodeModules.names(l), _))
    val code = Option.when(computed.nonEmpty)(List(l.layout.code, CodeModules.functions(l))).toList.flatten
    Option.when(readings.nonEmpty)(ProverModule(l.layout.readings, l.layout.types :: code ++ library,
      Preamble.generated, Names.path(l.kb.value), Nil, List(Decl.Rocq((readings ++ methods).mkString("\n\n")))))

  /** The library's modules of readings and of what a method computes, named by their names. */
  private val library: List[ModuleName] =
    Layout.ofCode.filter(m => m.dotted.contains(".Reading") || m.dotted.endsWith(".Computes"))

  /** The name of the description of a member's method, as a statement names it (`LowerComputes`). */
  private def described(c: Computes): String =
    "Code_" + RocqNames.identifier(LowerComputes.described(c.member).text)

  /** A member's method as the library takes one (`Computes.method`): what runs a call, how the object, the
    * arguments and the result are read, and the method by the name the code's module gives it.
    */
  private def method(l: Lowering, names: CodeNames, c: Computes): String =
    val symbol = Sym.Member(c.method.owner, c.method.name, c.method.signature)
    val taken = c.takes.foldRight("Computes.p_nil")((r, rest) => s"(Computes.p_cons ${text(l, r)} $rest)")
    s"""(** `${c.member.value}` as the code computes it: the method, and how its object, its arguments and its result
       |    are read. *)
       |Definition ${described(c)} :=
       |  Computes.Method_of Code_run ${text(l, c.holds)} $taken ${text(l, c.gives)}
       |    ${names.method.getOrElse(symbol, member(c))}.
       |#[global] Hint Unfold ${described(c)} : frflow_methods.""".stripMargin

  /** A method the code's module gives no name: one a trait declares and its classes define. */
  private def member(c: Computes): String =
    List(c.method.owner, c.method.name, c.method.signature).map(RocqAnf.text(_) + "%string")
      .mkString("(FrFlow.Scala.Tree.Member ", " ", ")")

  private def typeName(d: DataType): String = RocqNames.identifier(Names.ident(d.typeName.value).text)
  private def tuple(xs: List[String]): String = xs.foldRight("tt")((x, rest) => s"($x, $rest)")

  /** An object of a class, each of the fields read as its type's values. */
  private[rocq] def obj(l: Lowering, cls: String, fields: List[Field]): String =
    val read = fields.foldRight("Reading.f_nil")((f, rest) => s"(Reading.f_cons ${RocqAnf.text(f.name)}%string " +
      s"${ReadAs.of(l.resolved.theory, f.ty).fold("")(text(l, _))} $rest)")
    s"(Reading.r_object ${RocqAnf.text(cls)}%string $read eq_refl)"

  /** An object of a structure given no class: what it holds, unread. */
  private def unread(name: TypeName, cls: String): String =
    val typed = RocqNames.identifier(Names.ident(name.value).text)
    s"""(** An object of $cls, a structure given no class, as a $typed: what it holds, unread. *)
       |Definition ${RocqNames.identifier(LowerComputes.reading(name).text)} : Reading.reading $typed :=
       |  Reading.r_unread ${RocqAnf.text(cls)}%string.""".stripMargin

  private def record(l: Lowering, p: DataType.Product): String =
    val name = typeName(p)
    val gets = p.fields.map(f => s"${name}_${RocqNames.identifier(Names.ident(f.name).text)}")
    val xs = p.fields.indices.toList.map(i => s"x${i + 1}")
    s"""(** An object of ${p.scalaName} as a $name: each of its fields read. *)
       |Definition ${RocqNames.identifier(LowerComputes.reading(p.name).text)} : Reading.reading $name :=
       |  Reading.r_iso ${obj(l, p.scalaName, p.fields)}
       |    (fun '${tuple(xs)} => ${(s"${name}_mk" :: xs).mkString(" ")})
       |    (fun x => ${tuple(gets.map(g => s"$g x"))})
       |    (fun x => match x with ${(s"${name}_mk" :: xs.map(_ => "_")).mkString(" ")} => eq_refl end).""".stripMargin

  /** A reading as Rocq's text of the term a statement names it by. */
  private def text(l: Lowering, r: ReadAs): String =
    RocqExpr(RocqNames.of(Nil))(LowerComputes[LExpr](l.kb, l.naming).reading(r))(using Scope(Nil, Nil, Set.empty))
