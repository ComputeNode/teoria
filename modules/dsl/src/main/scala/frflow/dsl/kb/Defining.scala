package frflow.dsl.kb

import frflow.core.code.{Attachment, Code, ReadUnit}
import frflow.core.name.RelPath
import frflow.dsl.build.{Deferred, Site, Source}
import frflow.dsl.compiled.source.{Outside, ReadCode}
import frflow.dsl.compiled.steps.ClassSyntax
import frflow.dsl.node.Spans
import frflow.dsl.structure.{Lifted, StructureDeclaration}
import frflow.dsl.shape.Defines
import frflow.dsl.term.Reify
import frflow.dsl.vocab.{Declaration, Definition}
import scala.annotation.publicInBinary

/** A Declaration given its meaning (`granted.define { … }`): the declaration's word, and what a FrModel that lists
  * it beside its nodes takes the word to mean (`gives`).
  */
final class Defined[A] @publicInBinary private[kb] (val of: Declaration[A], private[kb] val gives: FrModel)
    extends Definition[A](of.name, of.described, None, of.word.at)(using of.rocqType)

/** How a Declaration is given its meaning (owner §15), each a Definition of it, listed in the FrModel beside the
  * nodes and checked against every claim mentioning the Declaration: `define` (a define, lifted code, a class read
  * for a structure; the prover proves it, `impl`), `defineValue` (a value fixed in the model), `provided` (a value
  * provided where the code runs).
  */
object Defining:
  /** The files the classes named were compiled into, each once, by name. */
  def read(code: List[Lifted[?]]): List[ReadUnit] =
    code.flatMap(l => ReadCode.of(l.cls)).distinctBy(_.name).sortBy(_.name)

  extension [A](d: Declaration[A])
    /** `d` is `code`, which Rocq proves meets each claim mentioning `d`; the files `code` is written in are the
      * model's own.
      */
    inline def define(code: Definition[A]): Definition[A] = Defining.proven(d, code, Spans.relative(Source.file))

    /** `granted.define { (held, request) => … }`: `d` is the define written here, named as its val. */
    inline def define(inline body: Defines.Lam[A]): Definition[A] =
      Defining.proven(d, Defines.of[A](body), Spans.relative(Source.file))

    /** `d` is `value`, fixed in the model. */
    inline def defineValue(value: A): Definition[A] =
      val at = Spans.relative(Source.file)
      Defined(d, Implementing.attach(FrModel.part, d.word, Reify(d.rocqType, value).fold(
        Deferred.failed(Site.Meaning(d.name), _), v => Deferred.pure(Attachment(Code.Valued(v), at)))))

    /** The value of `d` is provided where the code runs: bound by an example, passed in production; Rocq states
      * every claim for each.
      */
    inline def provided: Definition[A] = Defined(d, Implementing.attach(FrModel.part, d.word,
      Deferred.pure(Attachment(Code.Provided, Spans.relative(Source.file)))))

    /** `d` is what a definition from outside the code gives: `upper.outside((s: String) => s.toUpperCase)`. The
      * code is one call of the definition on its parameters; it is read to name the definition, and an example
      * runs it. The definition is assumed to be a function of what it is given that changes nothing: a statement
      * about code that calls it takes that, and nothing proves it.
      */
    inline def outside(inline code: A): Definition[A] =
      Defined(d, Implementing.attach(FrModel.part, d.word, Deferred.pure(Attachment(
        Code.Outside(Outside.method(code), Outside.onJvm(code)), Spans.relative(Source.file)))))

    /** `d` is an execution of the code of the classes named (`history.executing(lifted[Latch])`), each read from
      * its TASTy: every statement about `d` is stated of an execution of that code. Nothing of the code is
      * written again or changed, and the order the classes are named in does not matter.
      */
    inline def executing(code: Lifted[?]*): Definition[A] = Defined(d, FrModel.part.executing(d.name,
      Deferred.pure(Attachment(Code.Executing(Defining.read(code.toList)), Spans.relative(Source.file)))))

  extension [T](d: StructureDeclaration[T])
    /** The structure `d` is the class read here (`limits.define(lifted[RecordedLimits])`): each member's code, which
      * Rocq proves meets each claim mentioning the member.
      */
    inline def define[C <: T](code: Lifted[C]): Definition[T] =
      Defined(d, Implementing.proven(FrModel.part, d, ClassSyntax.compiled(code), Spans.relative(Source.file)))
    /** The structure `d` is provided where the code runs (a library's, a remote service): no class is read for it.
      * It is known by what is assumed of it, and Rocq states every claim of a structure that holds it for each
      * such structure.
      */
    inline def provided: Definition[T] =
      Defined(d, Implementing.provided(FrModel.part, d, Outside.members[T], Spans.relative(Source.file)))

  /** `d` given `code`, in the model file `at`. */
  def proven[A](d: Declaration[A], code: Definition[A], at: RelPath): Definition[A] =
    Defined(d, Implementing.proven(FrModel.part, d, code, at))
