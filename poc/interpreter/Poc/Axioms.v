(** The axioms the main statements rest on. Compiling this file prints them. `ends_only` and `ends_reaches`
    rest on none. The others rest on functional extensionality (two functions that give the same for every
    argument are the same) and on nothing else. *)

Require Import Poc.Ends Poc.Same Poc.Examples.

Print Assumptions ends_only.
Print Assumptions ends_reaches.
Print Assumptions traced_run_is_run.
Print Assumptions run_has_trace.
Print Assumptions count_fills.
Print Assumptions twice_history.
Print Assumptions twice_adds_when_traced.
