package frflow.cli.text

import frflow.cli.term.Style
import frflow.core.analysis.OutsideUse

/** The definitions from outside the code read calls (`outside`): first those a word of the model is given, each
  * an assumption nothing proves, then those the model states nothing of.
  */
object OutsideText:
  def lines(uses: List[OutsideUse], st: Style): List[String] =
    val (stated, bare) = uses.partition(_.stated.nonEmpty)
    if uses.isEmpty then List(st.dim("The code read calls no definition from outside it."))
    else
      Lines.section(s"Assumed (${stated.size}): taken to be the word, and nothing proves it",
        stated.map(u => s"${named(u)}  ${st.dim("is")} ${u.stated.fold("")(_.value)}"), st) ++
        Lines.section(s"Not stated (${bare.size}): FrFlow's library says what each gives, or a call of it takes " +
          "no step and nothing is proven of code that reaches it", bare.map(named), st)

  private def named(u: OutsideUse): String = s"${u.owner}.${u.name}"
