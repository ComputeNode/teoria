package frflow.core.analysis

/** The names the generated prover files write themselves, unescaped, beside the vocabulary's: the namespace of the
  * obligations (`Obl`), the type of an outcome (`Except`), FrFlow's attributes and tactics, and the library a
  * statement binds (`the_library`). A domain type, value or define named so would be captured.
  */
object Reserved:
  val names: Set[String] = Set("Obl", "Except", "frflow_defs", "frflow_witness", "frflow_auto", "frflow_intro",
    "frflow_match_eqns", "frflow_give", "frflow_case", "frflow_split", "frflow_simpl", "frflow_close",
    "frflow_example", "frflow_evaluate", "frflow_values", "frflow_rewrite", "frflow_backward", "Frflow_def",
    "frflow_def", "frflow_true", "frflow_false", "frflow_run", "frflow_cbv", "frflow_code", "frflow_alone",
    "frflow_refuted", "frflow_feasible", "frflow_at_rest", "frflow_rest_witness", "frflow_rest_break",
    "frflow_rest_part", "frflow_by_hand", "frflow_modelled", "modelled_by", "frflow_methods", "the_library")
