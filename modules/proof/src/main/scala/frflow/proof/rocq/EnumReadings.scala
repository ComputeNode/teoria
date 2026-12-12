package frflow.proof.rocq

import frflow.core.ty.{Ctor, DataType}
import frflow.proof.layout.Lowering
import frflow.proof.prover.ast.Names
import frflow.proof.prover.lower.LowerComputes
import frflow.core.analysis.ReadAs

/** How an enum's values are read (`FrFlow/Code/Reading.v`). A case that holds something is an object of its class
  * (`<Enum>$.<Case>`), read as its fields. A case that holds nothing is the object the enum's module holds in the
  * field of the case's name (`r_cases`); the enum is told by `e_<Type>`: where its module's object is, the
  * module's class, the class of those objects and the cases' names. A value is one of the first alternative or
  * one of those after it: the cases that hold nothing together first, then each class.
  */
object EnumReadings:
  /** One alternative: its reading, the class of its objects, and that none of them is an object of a class. */
  private final case class Alt(read: String, cls: String, apart: String => String)

  /** A case as a term of the alternatives, and what it binds. */
  private final case class Shape(made: String, binds: List[String], at: String)

  private def typeName(s: DataType.Sum): String = RocqNames.identifier(Names.ident(s.name.value).text)
  private def enumName(s: DataType.Sum): String = s"e_${typeName(s)}"
  private def module(s: DataType.Sum): String = s"${s.scalaName}$$"

  /** Whether the reading of an enum speaks of its module: it has a case that holds nothing. */
  def ofModule(s: DataType.Sum): Boolean = s.cases.exists(_.fields.isEmpty)

  def of(l: Lowering, s: DataType.Sum): String =
    val (bare, holding) = s.cases.toList.partition(_.fields.isEmpty)
    val objects = holding.map { c =>
      val cls = s"${module(s)}.${c.name.value}"
      Alt(ReadingsModule.obj(l, cls, c.fields), cls, other => s"(Reading.objects_disjoint " +
        s"${RocqAnf.text(cls)}%string _ _ ${RocqAnf.text(other)}%string _ _ eq_refl)")
    }
    val cases = Option.when(bare.nonEmpty)(Alt(s"(ReadingEnums.r_cases ${enumName(s)} eq_refl)", "", other =>
      s"(ReadingEnums.cases_object_disjoint ${enumName(s)} eq_refl ${RocqAnf.text(other)}%string _ _ eq_refl)"))
    val told = ReadAs.bare(l.resolved.theory.code, s).filter(_ => bare.nonEmpty).map(enumOf(s, _, bare))
    val count = objects.size + cases.size
    val none = Option.when(bare.nonEmpty)(nth(0, count == 1, nth(bare.size, true, "e")) + " => match e with end")
    (told.toList :+ reading(s, cases.toList ++ objects, shapes(s, bare, holding), none)).mkString("\n\n")

  private def enumOf(s: DataType.Sum, cls: String, bare: List[Ctor]): String =
    val names = bare.foldRight("nil")((c, rest) => s"(cons ${RocqAnf.text(c.name.value)}%string $rest)")
    s"""(** The cases of ${s.scalaName} that hold nothing:
       |    the objects its module holds, one in the field of each case's name. *)
       |Definition ${enumName(s)} : Reading.enum := Eval vm_compute in
       |  Reading.Enum
       |    (match FrFlow.Scala.Table.module_at Code_table ${RocqAnf.text(module(s))}%string with
       |     | Some r => r | None => O end)
       |    ${RocqAnf.text(module(s))}%string ${RocqAnf.text(cls)}%string $names.""".stripMargin

  private def paren(t: String): String = if t.startsWith("(") || !t.contains(" ") then t else s"($t)"
  private def tuple(xs: List[String]): String = xs.foldRight("tt")((x, rest) => s"($x, $rest)")

  /** The `i`th of some alternatives, the last of them or not. */
  private def nth(i: Int, last: Boolean, t: String): String =
    (0 until i).foldLeft(if last then t else s"inl ${paren(t)}")((inner, _) =>
      s"inr ${paren(inner)}")

  private def shapes(s: DataType.Sum, bare: List[Ctor], holding: List[Ctor]): List[Shape] =
    val first = if bare.isEmpty then 0 else 1
    val count = holding.size + first
    val name = (c: Ctor) => RocqNames.constructor(s.name.value, c.name.value)
    bare.zipWithIndex.map((c, j) => Shape(name(c), Nil, nth(0, count == 1, nth(j, false, "tt")))) ++
      holding.zipWithIndex.map { (c, i) =>
        val xs = c.fields.indices.toList.map(k => s"x${k + 1}")
        Shape(name(c), xs, nth(i + first, i + first == count - 1, tuple(xs)))
      }

  /** The reading: one of the alternatives, as the case it is. `none` is the arm of no case at all. */
  private def reading(s: DataType.Sum, alts: List[Alt], cases: List[Shape], none: Option[String]): String =
    def made(c: Shape, binds: List[String]) = (c.made :: binds).mkString(" ")
    val to = (cases.map(c => s"${c.at} => ${made(c, c.binds)}") ++ none).mkString(" | ")
    val from = cases.map(c => s"${made(c, c.binds)} => ${c.at}").mkString(" | ")
    val back = cases.map(c => s"${made(c, c.binds.map(_ => "_"))} => eq_refl").mkString(" | ")
    val held = none.fold("")(_ => ", or the\n    object its module holds for a case that holds nothing")
    s"""(** A value of ${s.scalaName} as a ${typeName(s)}: an object of the class of one of its cases$held. *)
       |Definition ${RocqNames.identifier(LowerComputes.reading(s.name).text)} : Reading.reading ${typeName(s)} :=
       |  Reading.r_iso ${either(alts)}
       |    (fun x => match x with $to end)
       |    (fun x => match x with $from end)
       |    (fun x => match x with $back end).""".stripMargin

  /** One of the first alternative, or one of the others. */
  private def either(alts: List[Alt]): String = alts match
    case a :: Nil    => a.read
    case a :: others => s"(Reading.r_either ${a.read} ${either(others)} ${apart(a, others.map(_.cls))})"
    case Nil         => ""

  /** That one of an alternative is none of the objects of the other classes. */
  private def apart(a: Alt, others: List[String]): String = others match
    case c :: Nil  => a.apart(c)
    case c :: more => s"(Reading.either_disjoint _ _ _ _ ${a.apart(c)} ${apart(a, more)})"
    case Nil       => ""
