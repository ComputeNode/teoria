package frflow.project.rocq

import frflow.core.name.NodeId
import frflow.core.ty.{NumKind, Ty}
import frflow.project.Projects
import frflow.project.pipeline.Analysis
import frflow.proof.layout.NodePart
import frflow.core.analysis.ReadAs
import scala.annotation.experimental

/** A structure given a class (`lifted[C]`): what `impl` asks of its members is asked of the methods of the class's
  * code read, each value of the code read as the member's typed value. A member with a value the library has no
  * reading of yet stays as its define; in a holder's `impl` the members its parts mention are tied to the code too,
  * and what holds of a member's calls among others is what the code's runs say.
  */
@experimental class ComputedSuite extends munit.FunSuite:
  private lazy val links = Projects.bare(Projects.links)
  private lazy val payments = Projects.bare(Projects.elaborated(_root_.payments.payments))
  private lazy val rates = Projects.bare(Projects.elaborated(frflow.eval.prices.RatesModel.model))
  private lazy val sorting = Projects.bare(Projects.elaborated(frflow.eval.sorting.SortingModel.model))

  private def spec(a: Analysis, node: String): String =
    a.rocq.text(a.lowering.layout.ofNode(NodeId(node), NodePart.Spec)).getOrElse(fail(s"no Spec of $node"))
  private def impl(a: Analysis, node: String): String =
    spec(a, node).linesIterator.dropWhile(!_.contains(s"${node}_Obl_impl : Prop")).drop(1).next()

  test("impl takes each member to be what its method of the code read computes") {
    val asked = impl(links, "shortenedCodeResolves")
    assert(asked.startsWith("  forall (shortener_resolve : Links -> Code -> (option Url)), "), asked)
    assert(asked.contains("(Computes.computed Code_shortener_resolve (fun state arguments => " +
      "((shortener_resolve state (fst (arguments))), state)))"), asked)
    assert(asked.endsWith("(shortenedCodeResolves_claim shortener_resolve shortener_shorten)."), asked)
    assert(!spec(links, "shortenedCodeResolves").contains("retiringLinks_"))
    assert(spec(links, "shortenedCodeResolves").contains("(** Every result of the code read for shortener_resolve " +
      "and the code read for shortener_shorten meets shortenedCodeResolves. *)"))
  }

  test("a member that changes its structure gives the result with the state after, as the library takes one") {
    assert(impl(links, "shortenIsIdempotent").contains(
      "(fun state arguments => (shortener_shorten state (fst (arguments))))"))
  }

  test("a member with no input is given nothing, and one with two a pair inside a pair") {
    val asked = impl(payments, "fittingIsAuthorised")
    assert(asked.contains("(Computes.computed Code_limits_dailyLimit (fun state arguments => " +
      "((limits_dailyLimit state), state)))"), asked)
    assert(asked.contains("(fun state arguments => ((limits_spent state (fst (arguments)) " +
      "(fst ((snd (arguments))))), state))"), asked)
  }

  test("what else is asked of the node is as it was, and names no code read") {
    val others = spec(links, "shortenedCodeResolves").linesIterator.filterNot(_.contains("Computes.computed")).toList
    assert(others.exists(_.contains("shortenedCodeResolves_Obl_vacuous")))
    assert(!others.exists(l => l.contains("Code_classes") || l.contains("r_Links")))
  }

  test("a record is read as the object of its class, a structure's state as that of the class given for it") {
    val readings = links.rocq.text(links.lowering.layout.readings).getOrElse(fail("no readings"))
    assert(readings.contains("Definition r_Links : Reading.reading Links :=\n  Reading.r_iso (Reading.r_object " +
      "\"links.RetiringLinks\"%string (Reading.f_cons \"issued\"%string (Reading.r_list r_Link) (Reading.f_cons " +
      "\"retired\"%string (Reading.r_list r_Code) Reading.f_nil)) eq_refl)"), readings)
    assert(readings.indexOf("Definition r_Code") < readings.indexOf("Definition r_Link "), readings)
    assert(readings.contains("Definition Code_shortener_resolve :=\n  Computes.Method_of Code_run r_Links " +
      "(Computes.p_cons r_Code Computes.p_nil) (Reading.r_option r_Url)\n    RetiringLinks.resolve."), readings)
  }

  test("an enum whose every case holds something is read as an object of the class of one of its cases") {
    val readings = payments.rocq.text(payments.lowering.layout.readings).getOrElse(fail("no readings"))
    assert(readings.contains("Definition r_Account : Reading.reading Account :=\n  Reading.r_iso " +
      "(Reading.r_either (Reading.r_object \"payments.Account$.OfCard\"%string"), readings)
    assert(readings.contains("inl (x1, tt) => Account_OfCard x1 | inr (x1, tt) => Account_OfMerchant x1"), readings)
    assert(readings.indexOf("Definition r_Account") < readings.indexOf("Definition r_Posting"), readings)
  }

  test("a case of an enum that holds nothing is read as the object the enum's module holds for it") {
    val readings = rates.rocq.text(rates.lowering.layout.readings).getOrElse(fail("no readings"))
    assert(readings.contains("Require Export FrFlowGen.Rates.Code."), readings)
    assert(readings.contains("Definition e_Delivery : Reading.enum := Eval vm_compute in\n  Reading.Enum\n" +
      "    (match FrFlow.Scala.Table.module_at Code_table \"frflow.eval.prices.Rates$.Delivery$\"%string with"),
      readings)
    assert(readings.contains("(cons \"Collected\"%string nil)."), readings)
    assert(readings.contains("Reading.r_iso (Reading.r_either (ReadingEnums.r_cases e_Delivery eq_refl) " +
      "(Reading.r_either (Reading.r_object \"frflow.eval.prices.Rates$.Delivery$.Posted\"%string"), readings)
    assert(readings.contains("(ReadingEnums.cases_object_disjoint e_Delivery eq_refl " +
      "\"frflow.eval.prices.Rates$.Delivery$.Posted\"%string _ _ eq_refl)"), readings)
    assert(readings.contains("(fun x => match x with inl (inl tt) => Delivery_Collected | inr (inl (x1, tt)) => " +
      "Delivery_Posted x1 | inr (inr (x1, (x2, tt))) => Delivery_Courier x1 x2 | inl (inr e) => match e with end " +
      "end)"), readings)
    val asked = impl(rates, "noVoucherChargesTheFee")
    assert(asked.contains("(Computes.computed Code_rates_fee (fun state arguments => "), asked)
    assert(readings.contains("Definition Code_rates_fee :=\n  Computes.Method_of Code_run r_Rating " +
      "(Computes.p_cons r_Parcel Computes.p_nil) Reading.r_Z\n    ListedRates.fee."), readings)
  }

  test("a holder's impl takes each member its parts mention to be what the code read computes") {
    val asked = impl(payments, "handledIsApplied")
    assert(asked.contains("(Computes.computed Code_handler_handle (fun state arguments => "), asked)
    assert(asked.contains("(Computes.computed Code_limits_authorise (fun state arguments => " +
      "(limits_authorise state (fst (arguments)))))"), asked)
    assert(asked.contains("(authorisedIsRecorded_claim limits_decided limits_authorise limits_approved)"), asked)
  }

  test("what holds of a member's calls among others stands as what the runs of the code read say") {
    val asked = impl(payments, "noStepMakesMoney")
    assert(asked.contains("(noStepMakesMoney_claim (fun state argument0 => (Computes.among_all " +
      "Code_handler_handle (Computes.calls_of Code_table [(Tree.Member \"payments.RecordedLimits\"%string " +
      "\"authorise\"%string"), asked)
    assert(asked.contains("\"commit\"%string \"scala.math.BigInt:scala.Unit\"%string)]) (Computes.vals " +
      "Code_table) state (argument0, tt))) ledger_total streamPaymentHandler_ledger_held)."), asked)
    assert(asked.contains("(postKeepsTotal_claim ledger_total ledger_post)"), asked)
    assert(!asked.contains("forall (handler_handle_amongOthers"), asked)
    assert(!asked.contains("\"total\"%string \":scala.math.BigInt\"%string);"), "a member that only asks is no step")
  }

  test("a member whose body no define holds is asked of the code read alone, and has no define") {
    val asked = impl(sorting, "sortedAscends")
    assertEquals(asked, "  forall (sorter_sort : Sorter -> (list Z) -> (list Z)), forall (o_sorter_sort_0 : " +
      "(Computes.computed Code_sorter_sort (fun state arguments => ((sorter_sort state (fst (arguments))), " +
      "state)))), (sortedAscends_claim sorter_sort).")
    val code = sorting.decided.theory.code.attached.values.map(_.code).toList
    assert(code.forall(c => c.codeAlone && c.coded && c.proven.isEmpty), code)
    assertEquals(sorting.decided.theory.vocabulary.defines.map(_.name.value), Nil)
  }

  test("a type with a value the library has no reading of has no reading") {
    val v = payments.decided.theory
    List(Ty.SetOf(Ty.Str), Ty.MapOf(Ty.Str, Ty.Bool), Ty.EitherOf(Ty.Str, Ty.Bool),
      Ty.TupleOf(List(Ty.Str, Ty.Str, Ty.Str)), Ty.FnOf(List(Ty.Str), Ty.Bool)).foreach(t =>
      assertEquals(ReadAs.of(v, t), None, t.toString))
    assertEquals(List(NumKind.Int32, NumKind.Char16, NumKind.Int64, NumKind.Big).map(k => ReadAs.of(v, Ty.Num(k))),
      List(ReadAs.Int32, ReadAs.Int32, ReadAs.Int64, ReadAs.Number).map(Some(_)))
    assertEquals(ReadAs.of(v, Ty.ListOf(Ty.OptionOf(Ty.Str))), Some(ReadAs.ListOf(ReadAs.OptionOf(ReadAs.Text))))
  }

  test("the code read is the class's file and those of the classes its code names, not the structure's trait's") {
    val units = links.decided.theory.code.read.map(_.name)
    assertEquals(units, List("links_Code", "links_Issued", "links_Link", "links_RetiringLinks", "links_Url"))
    val code = links.rocq.text(links.lowering.layout.code).getOrElse(fail("no code"))
    assert(code.contains("Definition Code_classes : classes :=") && !code.contains("Code_runs"), code)
  }
