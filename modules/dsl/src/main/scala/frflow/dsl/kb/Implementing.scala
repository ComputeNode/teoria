package frflow.dsl.kb

import cats.syntax.all.*
import frflow.core.code.{Attachment, Code, Method}
import frflow.core.name.{RelPath, SymbolName}
import frflow.dsl.build.{Declarations, Deferred, Fault, Site}
import frflow.dsl.lifted.steps.StructureCode
import frflow.dsl.structure.StructureDeclaration
import frflow.dsl.vocab.{Declaration, Definition}

/** What a Definition listed in a FrModel gives it (`Defining`): each word's meaning, once. Only a word with no
  * meaning where it is written takes one.
  */
object Implementing:
  /** `d` given `proven`: a define or a program; or, of a structure, the class that implements it, each member's
    * Definition given the member's method of the code read, and of a member that changes the structure, its
    * Definition among the calls a schedule gives the method as the class runs it, whether or not a statement
    * mentions it; and of each structure the class holds, the word that is what it holds given the field read.
    * The structure itself has no value in the model: a claim on it is said of the structure in every state
    * (`Standing`).
    */
  def proven(kb: FrModel, d: Declaration[?], proven: Definition[?], at: RelPath): FrModel = (d, proven) match
    case (structure: StructureDeclaration[?], given_ : StructureCode[?]) =>
      val holding = kb.holding(given_.held.map(h =>
        FrModel.Holding(structure.name, h.part, h.word.name, h.members)(h.word)))
      val held = given_.held.map(h => h.word -> code(h.word, Some(h.code), at))
      val coded = (members(structure, given_.ran, at) ++ held).foldLeft(holding) { case (k, (word, code)) =>
        k.attachMember(word.name, declared(word, code.andThen(a =>
          Deferred((given_.state.declares |+| word.notes.declares, a).validNec))))
      }
      amongOthers(coded, structure, given_.held.flatMap(_.members), at)
    case _                                                                   =>
      attach(kb, d.word, code(d.word, Some(proven), at))

  /** Of each member that changes the structure, what holds of its calls among others (`Code.Among`). A step of
    * such a call is a call it makes of a member of a structure the class holds (`held`, those members' words);
    * of a class that holds none, the call itself.
    */
  private def amongOthers(kb: FrModel, structure: StructureDeclaration[?], held: List[SymbolName], at: RelPath)
      : FrModel =
    structure.members.filter(_.changes).foldLeft(kb) { (k, m) =>
      val (word, member) = (structure.amongOthers(m.name), structure.member(m.name).name)
      k.attachMember(word.name, declared(word, Deferred((structure.rocqType.declares |+| word.notes.declares,
        Attachment(Code.Among(member, if held.isEmpty then List(member) else held), at)).validNec)))
    }

  /** What each member's word is given: its method of the code read, with what that calls of the structures the
    * class holds; then, of each member that changes the structure, what its word among a schedule's calls is
    * given: the same method, as the class runs it among them. A member the class has no method for is refused.
    */
  private def members(structure: StructureDeclaration[?], ran: StructureCode.Ran, at: RelPath)
      : List[(Definition[?], Deferred[Attachment])] =
    val read = structure.members.map(m => (m, structure.member(m.name), ran.methods.get(m.name)))
    val alone = read.map((_, word, method) => word -> method.fold(code(word, None, at))((m, calls) =>
      Deferred.pure(Attachment(Code.Computed(m, ran.units, calls, ran.onJvm(m)), at))))
    val among = read.collect { case (m, word, Some((method, _))) if m.changes =>
      structure.among(m.name) -> Deferred.pure(Attachment(Code.Scheduled(word.name, ran.scheduled(method)), at))
    }
    alone ++ among

  /** A structure provided where the code runs: each member's word provided, with the member as the code read
    * names a call of it (`Code.Member`; `methods`, by the member's name).
    */
  def provided(kb: FrModel, structure: StructureDeclaration[?], methods: Map[String, Method], at: RelPath): FrModel =
    structure.members.foldLeft(kb) { (k, m) =>
      val word = structure.member(m.name)
      val code = methods.get(m.name).fold(Code.Provided)(Code.Member(_))
      k.attachMember(word.name, declared(word, Deferred.pure(Attachment(code, at))))
    }

  private def code(d: Definition[?], proven: Option[Definition[?]], at: RelPath): Deferred[Attachment] =
    proven.flatMap(p => p.onTheSpot.map(p -> _)).fold(Deferred.failed(Site.Meaning(d.name),
      Fault.NotProvenCode(proven.fold(d.name.value)(_.name.value)))) { (p, spot) =>
      Deferred((Declarations.define(spot.name, spot.lambda) |+| p.at.declares(p.name.value),
        Attachment(spot.code, at)).validNec)
    }

  /** The meaning given `d`, unless `d` has its own where it is written; a code-only `d` declared with it. */
  def attach(kb: FrModel, d: Definition[?], a: Deferred[Attachment]): FrModel = kb.attach(d.name, declared(d, a))

  private def declared(d: Definition[?], a: Deferred[Attachment]): Deferred[Attachment] =
    d.onTheSpot.fold(a.andThen(x => Deferred((d.declares, x).validNec)))(_ =>
      Deferred.failed(Site.Meaning(d.name), Fault.MeantWhereWritten(d.name.value)))
