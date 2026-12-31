(** The programs of generated code perform no mark of a call's end.

    The mark of a call's end (`Machine.CallEnded`) is put into a program by the tracing interpreter alone
    (`FrFlow.Jvm.Tracing`). What a call runs must have none of its own, for each call to end once in a history
    (`Laws.clean_calls`, `Laws.traced_calls_answered_once`). Here it is shown of code: each operation of a
    statement (`Prims`), each statement (`Anf.run`) and each function of the code (`Anf.bodies`) is a program
    with no mark, `pending p []`. With the same of the library (`UnmarkedLibrary`), the plain interpreter of
    generated code is one under which what a call runs has no mark (`generated_clean`).

    A join point is a program the environment holds, so a statement has no mark where no join point of its
    environment has one (`clean_joins`); a function begins with no join point. *)

From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Laws.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Library.
Require FrFlow.Code.Outside FrFlow.Code.Prims FrFlow.Code.Anf FrFlow.Code.Conforms.
Require Export FrFlow.Code.UnmarkedLibrary.
Import ListNotations.
Open Scope string_scope.
Open Scope meaning_scope.

#[local] Arguments pending {code obj A} p cs.
#[local] Arguments clean_calls {code obj} I.

(** ** What takes a program, or a function that gives one

    Each has no mark where what it takes has none. *)

(** A truth value computed, as a value of the code, has no mark, where what computes it has none. *)
Lemma truth_value_unmarked (m : program (outcome bool)) : pending m [] -> pending (Prims.truth m) [].
Proof. intros Hm. unfold Prims.truth; unmarked. Qed.

(** `try` has no mark, where neither its body nor its handler has one. *)
Lemma catching_unmarked (body : program (outcome val)) (handler : exn -> val -> program (outcome val)) :
  pending body [] -> (forall x v, pending (handler x v) []) -> pending (Anf.catching body handler) [].
Proof. intros Hb Hh. unfold Anf.catching; unmarked. Qed.

(** `finally` has no mark, where neither its body nor its finaliser has one. *)
Lemma finally_unmarked (body last : program (outcome val)) :
  pending body [] -> pending last [] -> pending (Anf.finally body last) [].
Proof. intros Hb Hl. unfold Anf.finally; unmarked. Qed.

(** One turn of `while` has no mark, where neither its condition nor its body has one. *)
Lemma turn_unmarked (condition body : program (outcome val)) (u : unit) :
  pending condition [] -> pending body [] -> pending (Anf.turn condition body u) [].
Proof. intros Hc Hb. unfold Anf.turn; unmarked. Qed.

(** The definitions of the library and of code that take a program, each applied where the program is one. *)
Ltac unmarked_given ::=
  first [unmarked_given_library | apply truth_value_unmarked | apply catching_unmarked | apply finally_unmarked
        | apply turn_unmarked].

(** ** The operations of a statement (`Prims`) *)

(** The comparison of the context of code has no mark. *)
Lemma context_clean (T : table) : clean_context (Prims.context T).
Proof. intros a b. apply equal_unmarked. Qed.
#[export] Hint Resolve context_clean : unmarked.

(** A definition from outside called has no mark. *)
Lemma call_extern_unmarked (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) :
  pending (Prims.call_extern T s on targs args) [].
Proof. unfold Prims.call_extern; unmarked. Qed.
#[export] Hint Resolve call_extern_unmarked : unmarked.

(** A method declared outside, called on a value, has no mark of its own. *)
Lemma call_override_unmarked (T : table) (s : sym) (on : val) (targs : list ty) (args : list val) :
  pending (Prims.call_override T s on targs args) [].
Proof. unfold Prims.call_override; unmarked. Qed.

(** `a == b`, as a value of the code, has no mark. *)
Lemma eq_unmarked (T : table) (a b : val) : pending (Prims.eq_ T a b) [].
Proof. unfold Prims.eq_; unmarked. Qed.

(** `a != b` has no mark. *)
Lemma ne_unmarked (T : table) (a b : val) : pending (Prims.ne_ T a b) [].
Proof. unfold Prims.ne_; unmarked. Qed.

(** `a eq b` has no mark. *)
Lemma ref_eq_unmarked (T : table) (a b : val) : pending (Prims.ref_eq T a b) [].
Proof. unfold Prims.ref_eq; unmarked. Qed.

(** A test of a value's type has no mark. *)
Lemma instance_of_unmarked (T : table) (v : val) (t : ty) : pending (Prims.instance_of T v t) [].
Proof. unfold Prims.instance_of; unmarked. Qed.

(** A value taken as of a type has no mark. *)
Lemma cast_unmarked (T : table) (v : val) (t : ty) : pending (Prims.cast T v t) [].
Proof. unfold Prims.cast; unmarked. Qed.

(** A variable made has no mark. *)
Lemma new_var_unmarked (T : table) (cls : string) (v : val) : pending (Prims.new_var T cls v) [].
Proof. unfold Prims.new_var; unmarked. Qed.

(** A variable assigned has no mark. *)
Lemma set_var_unmarked (T : table) (x v : val) : pending (Prims.set_var T x v) [].
Proof. unfold Prims.set_var; unmarked. Qed.

(** A function made in the code, called, has no mark of its own. *)
Lemma apply_unmarked (T : table) (f : val) (args : list val) : pending (Prims.apply_ T f args) [].
Proof. unfold Prims.apply_; unmarked. Qed.

(** An object of a class of the code made has no mark of its own. *)
Lemma new_unmarked (T : table) (cls : string) (kept : scope) (vs : list val) : pending (Prims.new_ T cls kept vs) [].
Proof. unfold Prims.new_; unmarked. Qed.

(** What an extractor gave, taken apart, has no mark. *)
Lemma unapplied_unmarked (T : table) (n : nat) (r : val) : pending (Prims.unapplied T n r) [].
Proof. unfold Prims.unapplied; unmarked. Qed.
#[export] Hint Resolve call_override_unmarked eq_unmarked ne_unmarked ref_eq_unmarked instance_of_unmarked
  cast_unmarked new_var_unmarked set_var_unmarked apply_unmarked new_unmarked unapplied_unmarked : unmarked.

(** An operation of a statement has no mark. *)
Lemma exec_prim_unmarked (T : table) (env : Anf.environment) (p : Anf.prim) : pending (Anf.exec_prim T env p) [].
Proof.
  unfold Anf.exec_prim, Prims.get_var, Prims.get_field, Prims.set_field, Prims.call_method, Prims.module_obj,
    Prims.init_, Prims.return_from, Prims.rethrow, Prims.match_error.
  unmarked.
Qed.
#[export] Hint Resolve exec_prim_unmarked : unmarked.

(** ** A statement (`Anf.run`) *)

(** An environment of which no join point has a mark. *)
Definition clean_joins (env : Anf.environment) : Prop :=
  forall (x : string) (p : program (outcome val)), Anf.assoc (Anf.e_joins env) x = Some p -> pending p [].

(** One more local leaves the join points as they were. *)
Lemma clean_joins_with_val (env : Anf.environment) (x : string) (v : val) :
  clean_joins env -> clean_joins (Anf.with_val env x v).
Proof. intros J. exact J. Qed.

(** One more caught exception leaves the join points as they were. *)
Lemma clean_joins_with_exn (env : Anf.environment) (x : string) (e : exn) :
  clean_joins env -> clean_joins (Anf.with_exn env x e).
Proof. intros J. exact J. Qed.

(** Several more locals leave the join points as they were. *)
Lemma clean_joins_with_vals (env : Anf.environment) (xs : list string) (vs : list val) :
  clean_joins env -> clean_joins (Anf.with_vals env xs vs).
Proof.
  revert env vs. induction xs as [| x xs IH]; intros env [| v vs] J; cbn [Anf.with_vals]; try exact J.
  apply IH, clean_joins_with_val, J.
Qed.

(** One more join point with no mark: no join point has one. *)
Lemma clean_joins_with_join (env : Anf.environment) (x : string) (shared : program (outcome val)) :
  clean_joins env -> pending shared [] -> clean_joins (Anf.with_join env x shared).
Proof.
  intros J Hs y p. cbn [Anf.with_join Anf.e_joins Anf.assoc].
  destruct (String.eqb x y); [intros E; injection E as <-; exact Hs | apply J].
Qed.

(** A function begins with no join point. *)
Lemma clean_joins_entry (this : option val) (sc : scope) (params : list string) (args : list val) :
  clean_joins (Anf.entry this sc params args).
Proof. unfold Anf.entry. apply clean_joins_with_vals. intros x p E. discriminate E. Qed.
#[export] Hint Resolve clean_joins_with_val clean_joins_with_exn clean_joins_with_vals
  clean_joins_with_join clean_joins_entry : unmarked.

(** A statement has no mark, in an environment of which no join point has one. *)
Fixpoint run_unmarked (T : table) (s : Anf.stmt) {struct s} :
  forall env : Anf.environment, clean_joins env -> pending (Anf.run T env s) [].
Proof.
  intros env J. rewrite Anf.run_statement. unfold Anf.statement, Anf.unbound.
  destruct s as [a | x p next | p | a yes no | n a names found missed | x shared next | x | why
                | body [[[thrown caught] h] |] [f |] | c body];
    repeat match goal with
    | s' : Anf.stmt |- _ =>
        lazymatch goal with
        | _ : forall env', clean_joins env' -> pending (Anf.run T env' s') [] |- _ => fail
        | _ => pose proof (run_unmarked T s')
        end
    end;
    clear run_unmarked; pose proof (Jump := J); unfold clean_joins in Jump; unmarked.
Qed.
#[export] Hint Resolve run_unmarked : unmarked.

(** ** A function of the code (`Anf.bodies`) *)

(** A function of the code begun has no mark. *)
Lemma enter_unmarked (T : table) (this : option val) (sc : scope) (args : list val) (f : Anf.func) :
  pending (Anf.enter T this sc args f) [].
Proof. unfold Anf.enter, Anf.entering; unmarked. Qed.
#[export] Hint Resolve enter_unmarked : unmarked.

(** A function begun on an object has no mark. *)
Lemma on_object_unmarked (T : table) (on : val) (args : list val) (s : Anf.func) :
  pending (Anf.on_object T on args s) [].
Proof. unfold Anf.on_object, Prims.captured; unmarked. Qed.
#[export] Hint Resolve on_object_unmarked : unmarked.

(** A function made where it is written runs a program with no mark. *)
Lemma closure_unmarked (T : table) (u : Anf.functions) (c : code) (f : val -> program res) (arg : val) :
  Anf.closure T u c = Some f -> pending (f arg) [].
Proof. unfold Anf.closure, option_map; each_found; unmarked. Qed.

(** A member called on an object from outside the code has no mark. *)
Lemma outside_member_unmarked (s : sym) (on : val) (args : list val) : pending (Anf.outside_member s on args) [].
Proof.
  unfold Anf.outside_member. destruct s; try apply stuck_call_unmarked.
  apply leave_unmarked, perform_unmarked.
Qed.
#[export] Hint Resolve outside_member_unmarked : unmarked.

(** A member of an object, called, has no mark. *)
Lemma member_unmarked (T : table) (u : Anf.functions) (s : sym) (on : val) (args : list val) :
  pending (Anf.member T u s on args) [].
Proof.
  unfold Anf.member. destruct on.
  6: { destruct (Anf.closure T u c) as [f |] eqn:B; [exact (closure_unmarked T u c f _ B) | unmarked]. }
  all: unmarked.
Qed.
#[export] Hint Resolve member_unmarked : unmarked.

(** A function of the code runs a program with no mark. *)
Theorem code_unmarked (T : table) (u : Anf.functions) (c : code) (f : val -> program res) (arg : val) :
  Anf.bodies T u c = Some f -> pending (f arg) [].
Proof.
  destruct c; cbn [Anf.bodies]; try (exact (closure_unmarked T u _ f arg));
    unfold option_map; each_found; unmarked.
Qed.

(** ** The interpreter of generated code *)

(** What a call runs has no mark, of code whose functions are those of generated code: also where the code
    has no function for the call, and anything may happen. *)
Lemma run_known_unmarked (T : table) (u : Anf.functions) (known : Naming.classes) (c : code) (arg : val) :
  Naming.bodies known = Anf.bodies T u -> pending (Conforms.run known c arg) [].
Proof.
  intros E. unfold Conforms.run. rewrite E.
  destruct (Anf.bodies T u c) as [f |] eqn:B; [exact (code_unmarked T u c f arg B) | apply stuck_call_unmarked].
Qed.

(** Under the plain interpreter of generated code with the library, what a call runs has no mark. *)
Theorem generated_clean (T : table) (u : Anf.functions) (known : Naming.classes) :
  Naming.bodies known = Anf.bodies T u ->
  clean_calls (Machine.plain (Conforms.run known) Library.of_label).
Proof.
  intros E. apply plain_clean_calls; [intros c arg; exact (run_known_unmarked T u known c arg E) |].
  exact library_unmarked.
Qed.
