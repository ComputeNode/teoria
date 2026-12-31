package frflow.dsl.compiled.steps

import frflow.core.code.{Effect, Method}
import frflow.core.name.{DefName, SymbolName, TypeName}
import frflow.core.ty.Ty
import frflow.dsl.build.{AsWritten, Source, WrittenAt}
import frflow.dsl.compiled.ClassTypes
import frflow.dsl.compiled.source.{MemberName, ReadCode}
import frflow.dsl.lifted.{FrSpec, Lifting, NotRead}
import frflow.dsl.lifted.steps.{OnJvm, Scheduled, StructureCode, StructureType}
import frflow.dsl.structure.{Lifted, StructureDeclaration, StructureMacros}
import frflow.dsl.term.{RocqType, Term}
import frflow.dsl.vocab.Definition as Defined
import scala.quoted.Quotes

/** A class that implements a structure, read from its TASTy (`lifted[RecordedLimits]`). Its state is the record
  * of its constructor's fields; each member is its method of the code read. A class that holds structures is
  * given the word of each, in the order its constructor takes them: a call of a held structure's member is a
  * call of that word's, so the class is proven from the claims on the structures it is made with.
  */
object ClassCode:
  /** The class named, read: its state, its members' methods, and what it holds. The files of its code are read
    * but those of the structures' traits, whose members' bodies are the classes'.
    */
  def of(q: Quotes, lifted: Lifted[?]): StructureCode[Any] =
    val types = ClassTypes[q.type](q, lifted.cls.getClassLoader)
    import q.reflect.*
    val cls = Symbol.requiredClass(lifted.cls.getName.replace('$', '.'))
    val (trt, held) = (implemented(types)(cls), holding(types)(cls))
    given_(cls.name, held.map((f, s) => (f.name, s.name)), lifted.words)
    val wiring = held.map(_._1.name).zip(lifted.words).toMap
    val state = record(types, Map.empty)(cls, lifted.cls)
    val alone = OnJvm(lifted.cls, trt.name, types.stateFields(cls).map(_.name))
    val among = Scheduled(alone, wiring.view.mapValues(_.members.filter(_.changes).map(_.name).toSet).toMap)
    val parts = wiring.toList.map((field, word) => StructureCode.Held(word.name, word.words,
      StructureDeclaration.held(state, word.name, word.rocqType), part(q, state)(cls, field)))
    new StructureCode[Any](cls.name, state, parts, StructureCode.Ran(
      ReadCode.reaching(lifted.cls :: lifted.beside, (trt :: held.map(_._2)).map(_.fullName).toSet),
      methods(q, wiring)(cls, trt), alone.call, among.call))

  /** What the class holds in a field given a word: a function of the class's state, the field's part of it. */
  private def part(q: Quotes, state: FrSpec[Any])(cls: q.reflect.Symbol, field: String): Defined[?] =
    val structure = state.ty match
      case Ty.Data(name) => name.value
      case other         => other.toString
    val f = state.fields.find(_.selector.name == field).get.asInstanceOf[RocqType.Field[Any, Any]]
    val at = WrittenAt.in(Source.path(cls.pos.fold("")(p => Source.relative(p.sourceFile.path))))
    val written = AsWritten(cls.fieldMember(field).pos.flatMap(_.sourceCode).getOrElse(field),
      List(decapitalized(structure)))
    Lifting.one[Any, Any](DefName(s"${decapitalized(cls.name)}_${field}_held"), at, written)(Term.select(_, f))(
      using state, f.rocqType.asInstanceOf[FrSpec[Any]])

  private def decapitalized(name: String): String = name.take(1).toLowerCase + name.drop(1)

  /** Each member's method as the code read names it, by the member's name: the class's method, or the field it
    * has the member as; with the members of the structures the class holds that it calls (`Called`).
    */
  private def methods(q: Quotes, wiring: Map[String, StructureDeclaration[?]])(cls: q.reflect.Symbol,
      trt: q.reflect.Symbol): Map[String, (Method, List[SymbolName])] =
    import q.reflect.*
    StructureMacros.members(using q)(trt.typeRef).flatMap { (m, _, _) =>
      cls.declaredMethod(m.name).headOption.orElse(Option(cls.fieldMember(m.name)).filter(_.exists)).map { made =>
        val List(owner, name, signature) = MemberName.of(using q)(made): @unchecked
        val effect = if m.flags.is(Flags.Mutable) then Effect.Changes else Effect.Asks
        m.name -> (Method(owner, name, signature, effect), Called.by(q, wiring)(made))
      }
    }.toMap

  /** The record an object of a class that implements a structure has as a state of it: its constructor's fields,
    * an object among them that implements a structure the record of that object's own class.
    */
  def state(q: Quotes, made: Any): FrSpec[Any] =
    val types = ClassTypes[q.type](q, made.getClass.getClassLoader)
    import q.reflect.*
    val cls = Symbol.requiredClass(made.getClass.getName.replace('$', '.'))
    val held = holding(types)(cls).map((f, structure) =>
      structure.fullName -> state(q, StructureType.read(made, f.name))).toMap
    record(types, held)(cls, made.getClass)

  /** The record the state of a class that implements a structure is: named as the structure, a field for each of
    * the class's constructor's, in order. `records`: of a structure held, the record of its class where known.
    */
  private def record[Q <: Quotes & Singleton](types: ClassTypes[Q], records: Map[String, FrSpec[Any]])(
      cls: types.q.reflect.Symbol, made: Class[?]): FrSpec[Any] =
    val (name, fields) = (implemented(types)(cls).name, types.stateFields(cls))
    val names = fields.map(_.name)
    StructureType.record[Any]((name, cls.fullName, cls.pos.map(p => Source.relative(p.sourceFile.path))), made,
      fields.zipWithIndex.map { (f, i) =>
        val spec = types.spec(cls.typeRef.memberType(f), cls.tree, records)
        RocqType.Field[Any, Any](StructureType.selector[Any, Any]((f.name, i), (name, names), spec.ty), spec)
      })

  /** The fields of a class that hold structures, each with its structure, in the order the constructor takes
    * them.
    */
  private def holding[Q <: Quotes & Singleton](types: ClassTypes[Q])(cls: types.q.reflect.Symbol)
      : List[(types.q.reflect.Symbol, types.q.reflect.Symbol)] =
    types.stateFields(cls).flatMap(f => types.structureOf(cls.typeRef.memberType(f)).map(f -> _))

  /** Refused unless `words` are one for each structure the class holds, each a word of its field's structure. */
  private def given_(cls: String, held: List[(String, String)], words: List[StructureDeclaration[?]]): Unit =
    val asked = s"`lifted[$cls](${held.map(_._1).mkString(", ")})`"
    if held.size != words.size then throw NotRead(s"FrFlow: $cls holds ${held.size} structures and is " +
      s"given ${words.size} words: give the word of each, in order ($asked)")
    held.zip(words).foreach { case ((field, structure), w) =>
      if w.rocqType.ty != Ty.Data(TypeName(structure)) then throw NotRead(s"FrFlow: $cls holds $field, a " +
        s"$structure, and is given ${w.name.value}, which is no word of that structure ($asked)")
    }

  /** The structure a class implements. */
  private def implemented[Q <: Quotes & Singleton](types: ClassTypes[Q])(cls: types.q.reflect.Symbol)
      : types.q.reflect.Symbol =
    types.structureOf(cls.typeRef).filter(_ != cls).getOrElse(throw NotRead(s"FrFlow: ${cls.name} implements " +
      "no structure: a trait of the developer's whose members are over domain types"))
