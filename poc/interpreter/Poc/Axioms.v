(** The axioms the main statements rest on. Compiling this file prints them. Each rests on no axiom, or on
    functional extensionality (two functions that give the same for every argument are the same) and on
    nothing else. *)

Require Import Poc.Ends Poc.Same Poc.Laws Poc.Examples.

Print Assumptions ends_only.
Print Assumptions ends_reaches.
Print Assumptions traced_run_is_run.
Print Assumptions run_has_trace.
Print Assumptions traced_calls_answered_once.
Print Assumptions finished_calls_answered.
Print Assumptions count_fills.
Print Assumptions stamp_trace.
Print Assumptions twice_history.
Print Assumptions twice_adds_when_traced.
Print Assumptions two_threads_all_answered.
