(** The programs of the library perform no mark of a call's end.

    The mark of a call's end (`Machine.CallEnded`) is put into a program by the tracing interpreter alone
    (`FrFlow.Jvm.Tracing`). Here it is shown of each definition a program takes from outside itself (`Library`,
    `Code.Outside`) and of what the operations of code are written with (`Meaning`): the program it is has no
    mark, `pending p []` (`FrFlow.Jvm.Laws`). `library_unmarked` says it of a call named by its label.

    A definition is a tree of binds, matches and the machine's operations, none of them the mark. The tactic
    `unmarked` walks such a tree: it takes a bind, a loop and a call apart, takes each case of a match, and
    ends at an operation or at a definition already shown to have no mark (the hints `unmarked`). *)

From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Laws.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Jdk FrFlow.Scala.Library.
Require FrFlow.Code.Outside.
Import ListNotations.
Open Scope string_scope.
Open Scope meaning_scope.

#[local] Arguments pending {code obj A} p cs.

(** ** The parts a program is made of *)

(** An operation that gives an exception or a result is no mark: a mark gives nothing. *)
Lemma result_no_mark {Y : Type} (o : Machine.op code obj (exn + Y)) : is_mark code obj o = false.
Proof.
  assert (H : forall (X : Type) (o' : Machine.op code obj X), is_mark code obj o' = true -> X = unit).
  { intros X o'. destruct o'; cbn; intros E; try discriminate E. reflexivity. }
  destruct (is_mark code obj o) eqn:E; [| reflexivity]. apply H in E.
  assert (D : forall a b : exn + Y, a = b) by (rewrite E; intros [] []; reflexivity).
  discriminate (D (inl InterruptedException) (inl IllegalStateException)).
Qed.

(** The program that gives a value has no mark. *)
Lemma ok_unmarked {A : Type} (a : A) : pending (ok a) [].
Proof. apply pending_done. Qed.

(** The program that throws has no mark. *)
Lemma throw_unmarked {A : Type} (e : exn) : pending (@throw A e) [].
Proof. apply pending_done. Qed.

(** A call of an operation of the machine has no mark. *)
Lemma perform_unmarked {Y : Type} (o : Machine.op code obj (exn + Y)) : pending (perform o) [].
Proof. apply pending_perform; [apply result_no_mark |]. intros [e | y]; apply pending_done. Qed.

(** A call of a closure has no mark of its own. *)
Lemma invoke_unmarked (c : code) (arg : val) : pending (invoke c arg) [].
Proof. apply pending_call. intros [e | v]; apply pending_done. Qed.

(** Code with no meaning has no mark. *)
Lemma stuck_unmarked {A : Type} (why : string) : pending (@stuck A why) [].
Proof. apply pending_perform; [reflexivity |]. intros r. apply pending_done. Qed.

(** One program and then another on its value has no mark, where neither has one. *)
Lemma bind_unmarked {A B : Type} (m : program (outcome A)) (f : A -> program (outcome B)) :
  pending m [] -> (forall a, pending (f a) []) -> pending (and_then_value m f) [].
Proof.
  intros Hm Hf. apply pending_after_clean; [exact Hm |].
  intros [a | e | v from]; [apply Hf | |]; apply pending_done.
Qed.

(** ** What a definition from outside is given, and what it does *)

(** A context whose comparison of two values has no mark. *)
Abbreviation clean_context ctx := (forall a b : val, pending (c_eq ctx a b) []).

(** What a call of a definition from outside does has no mark, in a context whose comparison has none. *)
Definition clean_run (r : Run) : Prop :=
  forall (ctx : context) (v : val) (ts : list ty) (args : list val),
    clean_context ctx -> pending (r ctx v ts args) [].

(** A call that has no mark, made: its program has none. *)
Lemma clean_run_made (r : Run) (ctx : context) (v : val) (ts : list ty) (args : list val) :
  clean_run r -> clean_context ctx -> pending (r ctx v ts args) [].
Proof. intros H C. exact (H ctx v ts args C). Qed.

(** ** The tactic *)

(** The definitions shown to have no mark. *)
Create HintDb unmarked.
#[export] Hint Resolve ok_unmarked throw_unmarked perform_unmarked invoke_unmarked stuck_unmarked : unmarked.

(** A definition that takes a program, or a function that gives one, and has no mark where what it takes has
    none, is applied: which those are is said below, once each is shown (`unmarked_given_library`). *)
Ltac unmarked_given := fail.

(** One step: the outermost part of the program is taken apart, or it is a definition known to have no mark. *)
Ltac unmarked_step :=
  match goal with
  | |- pending (Done _) _ => apply pending_done
  | |- pending (Perform _ _) _ => apply pending_perform; [reflexivity | intros]
  | |- pending (Loop _ _ _) _ => apply pending_loop; intros
  | |- pending (Call _ _ _) _ => apply pending_call; intros
  | |- pending (and_then _ _) _ => apply pending_after_clean; [| intros]
  | |- pending (and_then_value _ _) _ => apply bind_unmarked; [| intros]
  | |- pending (match (match ?x with _ => _ end) with _ => _ end) _ =>
      first [is_var x; destruct x | destruct x eqn:?]
  | |- pending (match ?x with _ => _ end) _ => first [is_var x; destruct x | destruct x eqn:?]
  | |- pending (match ?x with _ => _ end _) _ => first [is_var x; destruct x | destruct x eqn:?]
  | |- pending (?r _ _ _ _) _ =>
      first [is_var r | match r with p_run _ => idtac end];
      apply (clean_run_made r); [solve [eauto with unmarked] | solve [eauto with unmarked]]
  | |- _ => solve [eauto with unmarked]
  | |- _ => unmarked_given; intros
  end.

(** A program has no mark: its parts are taken apart one after another. *)
Ltac unmarked := intros; repeat (cbv beta iota zeta; unmarked_step).

(** A definition found by its name, among several: each case of the search is taken, and what was found is
    left to be shown. *)
Ltac each_found :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- match (match ?x with _ => _ end) with _ => _ end = Some _ -> _ => destruct x eqn:?
    | |- match ?x with _ => _ end = Some _ -> _ => destruct x eqn:?
    | |- None = Some _ -> _ => let E := fresh in intros E; discriminate E
    | |- Some _ = Some _ -> _ => let E := fresh in intros E; injection E as <-
    end).

(** ** What takes a program, or a function that gives one

    Each has no mark where what it takes has none. *)

(** A lazy value read has no mark, where what computes it has none. *)
Lemma lazily_unmarked (r : nat) (name : string) (what : once) (compute : program (outcome val)) :
  pending compute [] -> pending (lazily r name what compute) [].
Proof. unfold lazily; unmarked. Qed.

(** A body's outcome as what a call gives has no mark, where the body has none. *)
Lemma leave_unmarked (k : string) (m : program (outcome val)) : pending m [] -> pending (leave k m) [].
Proof. unfold leave, stuck_call; unmarked. Qed.

(** A function called on each item has no mark, where no call of it has one. *)
Lemma each_unmarked (f : val -> program (outcome val)) (xs : list val) :
  (forall x, pending (f x) []) -> pending (each f xs) [].
Proof. intros Hf. induction xs as [| x xs IH]; cbn [each]; unmarked. Qed.

(** Whether a test holds of some item has no mark, where no call of the test has one. *)
Lemma any_unmarked (p : val -> program (outcome bool)) (xs : list val) :
  (forall x, pending (p x) []) -> pending (any p xs) [].
Proof. intros Hp. induction xs as [| x xs IH]; cbn [any]; unmarked. Qed.

(** The items a test holds of have no mark, where no call of the test has one. *)
Lemma keep_unmarked (p : val -> program (outcome bool)) (xs : list val) :
  (forall x, pending (p x) []) -> pending (keep p xs) [].
Proof. intros Hp. induction xs as [| x xs IH]; cbn [keep]; unmarked. Qed.

(** The first item a test holds of has no mark, where no call of the test has one. *)
Lemma first_unmarked (p : val -> program (outcome bool)) (xs : list val) :
  (forall x, pending (p x) []) -> pending (first p xs) [].
Proof. intros Hp. induction xs as [| x xs IH]; cbn [first]; unmarked. Qed.

(** A function called on a result and each item in turn has no mark, where no call of it has one. *)
Lemma fold_unmarked (f : val -> val -> program (outcome val)) (acc : val) (xs : list val) :
  (forall a x, pending (f a x) []) -> pending (fold f acc xs) [].
Proof. intros Hf. revert acc. induction xs as [| x xs IH]; intros acc; cbn [fold]; unmarked. Qed.

(** An entry of a map found by its key has no mark, where the comparison of two values has none. *)
Lemma find_entry_unmarked (eq : Eq) (k : val) (es : list val) :
  (forall a b, pending (eq a b) []) -> pending (find_entry eq k es) [].
Proof. intros Heq. induction es as [| e es IH]; cbn [find_entry]; unmarked. Qed.

(** An exception a method gave, as a value, has no mark. *)
Lemma back_unmarked (x : exn) : pending (back x) [].
Proof. unfold back; unmarked. Qed.
#[export] Hint Resolve back_unmarked : unmarked.

(** A value a method gave has no mark. *)
Lemma given_unmarked (v : val) : pending (given v) [].
Proof. unfold given; unmarked. Qed.
#[export] Hint Resolve given_unmarked : unmarked.

(** A loop has no mark, where no turn of its body has one. *)
Lemma oloop_unmarked {S : Type} (body : S -> program (outcome (S + val))) (s : S) :
  (forall s', pending (body s') []) -> pending (oloop body s) [].
Proof. intros Hbody. unfold oloop; unmarked. Qed.

(** A program that gives nothing, as one that gives the unit value, has no mark, where it has none. *)
Lemma unit_of_unmarked (m : program (outcome unit)) : pending m [] -> pending (unit_of m) [].
Proof. intros Hm. unfold unit_of; unmarked. Qed.

(** A program that gives a truth value, as one that gives a value, has no mark, where it has none. *)
Lemma truth_of_unmarked (m : program (outcome bool)) : pending m [] -> pending (truth_of m) [].
Proof. intros Hm. unfold truth_of; unmarked. Qed.

(** A traversal of a concurrent set has no mark, where no call of the function it takes has one. *)
Lemma traverse_unmarked (r : nat) (f : val -> program (outcome val)) :
  (forall x, pending (f x) []) -> pending (traverse r f) [].
Proof. intros Hf. unfold traverse. apply oloop_unmarked. unmarked. Qed.

(** The definitions of the library above, each applied where the program is one of them. *)
Ltac unmarked_given_library :=
  first [apply lazily_unmarked | apply leave_unmarked | apply each_unmarked | apply any_unmarked
        | apply keep_unmarked | apply first_unmarked | apply fold_unmarked | apply find_entry_unmarked
        | apply oloop_unmarked | apply unit_of_unmarked | apply truth_of_unmarked | apply traverse_unmarked].

(** From here on the tactic applies them. *)
Ltac unmarked_given ::= unmarked_given_library.

(** ** Values: equality, fields, objects (`Meaning`) *)

(** A call from outside not as its meaning takes it has no mark. *)
Lemma wrong_unmarked {A : Type} (what : string) : pending (@wrong A what) [].
Proof. apply stuck_unmarked. Qed.
#[export] Hint Resolve wrong_unmarked : unmarked.

(** An object's `equals`, called, has no mark of its own. *)
Lemma by_equals_unmarked (d : tree) (a b : val) : pending (by_equals d a b) [].
Proof. unfold by_equals; unmarked. Qed.
#[export] Hint Resolve by_equals_unmarked : unmarked.

(** Two values compared part by part have no mark. *)
Lemma deep_equal_unmarked (T : table) (fuel : nat) (a b : val) : pending (deep_equal T fuel a b) [].
Proof.
  revert a b. induction fuel as [| fuel IH]; intros a b; [apply stuck_unmarked |]. cbn [deep_equal].
  match goal with |- context [?all] => is_fix all;
    assert (All : forall xs ys, pending (all xs ys) []) by (induction xs; intros [| y ys]; unmarked) end.
  unmarked.
Qed.
#[export] Hint Resolve deep_equal_unmarked : unmarked.

(** `a == b` has no mark. *)
Lemma equal_unmarked (T : table) (a b : val) : pending (equal T a b) [].
Proof. unfold equal; unmarked. Qed.
#[export] Hint Resolve equal_unmarked : unmarked.

(** What a name gives that holds a value has no mark. *)
Lemma held_unmarked (v : val) : pending (held v) [].
Proof. unfold held; unmarked. Qed.

(** An object named, initialised first, has no mark of its own. *)
Lemma module_init_unmarked (cls : string) (r : nat) : pending (module_init cls r) [].
Proof. unfold module_init; unmarked. Qed.
#[export] Hint Resolve held_unmarked module_init_unmarked : unmarked.

(** A module named has no mark. *)
Lemma module_obj_unmarked (T : table) (cls : string) : pending (module_obj T cls) [].
Proof. unfold module_obj; unmarked. Qed.

(** A field read has no mark. *)
Lemma get_field_unmarked (v : val) (name : string) : pending (get_field v name) [].
Proof. unfold get_field; unmarked. Qed.

(** A field assigned has no mark. *)
Lemma set_field_unmarked (T : table) (v : val) (name : string) (x : val) : pending (set_field T v name x) [].
Proof. unfold set_field; unmarked. Qed.

(** A call of a method has no mark of its own. *)
Lemma call_method_unmarked (s : sym) (on : val) (args : list val) : pending (call_method s on args) [].
Proof. unfold call_method; unmarked. Qed.

(** A thrown exception as a value has no mark. *)
Lemma exn_val_unmarked (x : exn) : pending (exn_val x) [].
Proof. unfold exn_val; unmarked. Qed.
#[export] Hint Resolve module_obj_unmarked get_field_unmarked set_field_unmarked call_method_unmarked
  exn_val_unmarked : unmarked.

(** A component of a value taken apart has no mark. *)
Lemma component_unmarked (T : table) (v : val) (i : nat) : pending (component T v i) [].
Proof. unfold component; unmarked. Qed.
#[export] Hint Resolve component_unmarked : unmarked.

(** Several components of a value have no mark. *)
Lemma components_unmarked (T : table) (v : val) (from count : nat) : pending (components T v from count) [].
Proof. revert from. induction count as [| count IH]; intros from; cbn [components]; unmarked. Qed.

(** What a closure runs where the meaning does not cover the call has no mark. *)
Lemma stuck_call_unmarked (why : string) : pending (stuck_call why) [].
Proof. unfold stuck_call; unmarked. Qed.

(** The variables an object was made among, read, have no mark. *)
Lemma captured_unmarked (on : val) : pending (captured on) [].
Proof. unfold captured; unmarked. Qed.
#[export] Hint Resolve components_unmarked stuck_call_unmarked captured_unmarked : unmarked.

(** ** Collections (`LibraryData`, `LibraryCollections`) *)

(** A function value called has no mark of its own. *)
Lemma apply_fn_unmarked (f : val) (args : list val) : pending (apply_fn f args) [].
Proof. unfold apply_fn; unmarked. Qed.

(** The truth value a function gave has no mark. *)
Lemma truth_unmarked (v : val) : pending (truth v) [].
Proof. unfold truth; unmarked. Qed.
#[export] Hint Resolve apply_fn_unmarked truth_unmarked : unmarked.

(** A method of a collection has no mark. *)
Lemma collection_unmarked (name : string) (r : Run) : collection name = Some r -> clean_run r.
Proof. unfold collection; each_found; unfold clean_run; unmarked. Qed.

(** A method of a map has no mark. *)
Lemma map_method_unmarked (name : string) (r : Run) : map_method name = Some r -> clean_run r.
Proof. unfold map_method; each_found; unfold clean_run; unmarked. Qed.

(** A method of an option has no mark. *)
Lemma option_method_unmarked (name : string) (p : list bool * Run) :
  option_method name = Some p -> clean_run (snd p).
Proof. unfold option_method; each_found; unfold clean_run; cbn [snd]; unmarked. Qed.

(** A method of an `Either` has no mark. *)
Lemma either_method_unmarked (name : string) (p : list bool * Run) :
  either_method name = Some p -> clean_run (snd p).
Proof. unfold either_method; each_found; unfold clean_run; cbn [snd]; unmarked. Qed.
#[export] Hint Resolve collection_unmarked map_method_unmarked option_method_unmarked either_method_unmarked
  : unmarked.

(** ** The JDK and arrays (`LibraryJdk`) *)

(** A method of an object of the JDK has no mark. *)
Lemma ext_call_unmarked (r : nat) (name : string) (args : list val) : pending (ext_call r name args) [].
Proof. unfold ext_call; unmarked. Qed.

(** A new object of a class of the JDK has no mark. *)
Lemma made_of_unmarked (p : protocol) : pending (made_of p) [].
Proof. unfold made_of; unmarked. Qed.
#[export] Hint Resolve ext_call_unmarked made_of_unmarked : unmarked.

(** A method of a thread, and what else is the machine's own, has no mark. *)
Lemma threads_unmarked (owner name : string) (r : Run) : threads owner name = Some r -> clean_run r.
Proof. unfold threads; each_found; unfold clean_run; unmarked. Qed.
#[export] Hint Resolve threads_unmarked : unmarked.

(** A member of the JDK has no mark. *)
Lemma jdk_unmarked (owner name : string) (r : Run) : jdk owner name = Some r -> clean_run r.
Proof. unfold jdk; each_found; eauto with unmarked; unfold clean_run; unmarked. Qed.

(** A new array has no mark. *)
Lemma new_array_unmarked (xs : list val) : pending (new_array xs) [].
Proof. unfold new_array; unmarked. Qed.

(** The items of an array, read one by one, have no mark. *)
Lemma array_elems_unmarked (r n i : nat) : pending (array_elems r n i) [].
Proof. revert i. induction n as [| n IH]; intros i; cbn [array_elems]; unmarked. Qed.

(** The length of an array, read, has no mark. *)
Lemma array_length_unmarked (r : nat) : pending (array_length r) [].
Proof. unfold array_length; unmarked. Qed.
#[export] Hint Resolve jdk_unmarked new_array_unmarked array_elems_unmarked array_length_unmarked : unmarked.

(** A method of an array has no mark. *)
Lemma array_unmarked (owner name : string) (r : Run) : array owner name = Some r -> clean_run r.
Proof. unfold array; each_found; unfold clean_run; unmarked. Qed.

(** ** Numbers, data and the rest (`LibraryValues`) *)

(** A method of a number, a truth value or a text has no mark. *)
Lemma scalar_unmarked (owner name : string) (p : list bool * Run) : scalar owner name = Some p -> clean_run (snd p).
Proof. unfold scalar; each_found; unfold clean_run; cbn [snd]; unmarked. Qed.

(** A member of data or of its companion has no mark. *)
Lemma product_unmarked (owner name : string) (r : Run) : product owner name = Some r -> clean_run r.
Proof. unfold product; each_found; unfold clean_run; unmarked. Qed.

(** A collection made by its companion has no mark. *)
Lemma factory_unmarked (name : string) (r : Run) : factory name = Some r -> clean_run r.
Proof. unfold factory; each_found; unfold clean_run; unmarked. Qed.

(** A function applied, an exception made or thrown, a duration: none has a mark. *)
Lemma misc_unmarked (owner name : string) (p : list bool * Run) : misc owner name = Some p -> clean_run (snd p).
Proof. unfold misc; each_found; unfold clean_run; cbn [snd]; unmarked. Qed.
#[export] Hint Resolve array_unmarked scalar_unmarked product_unmarked factory_unmarked misc_unmarked : unmarked.

(** ** A definition from outside, by its name (`Library`, `Code.Outside`) *)

(** What is computed and is no step among other threads' steps has no mark. *)
Lemma pure_unmarked (owner name : string) (p : primitive) : pure owner name = Some p -> clean_run (p_run p).
Proof. unfold pure; each_found; cbn [p_run]; eauto with unmarked; unfold clean_run; unmarked. Qed.

(** A definition from outside, as the library has it, has no mark. *)
Lemma library_outside_unmarked (owner name signature : string) (p : primitive) :
  Library.outside owner name signature = Some p -> clean_run (p_run p).
Proof. unfold Library.outside; each_found; cbn [p_run]; eauto using pure_unmarked with unmarked. Qed.

(** A definition from outside, as an execution of code has it, has no mark: what is computed, or one operation. *)
Lemma outside_unmarked (owner name signature : string) (p : primitive) :
  Outside.outside owner name signature = Some p -> clean_run (p_run p).
Proof.
  unfold Outside.outside, Outside.called; each_found; cbn [p_run]; eauto using pure_unmarked.
  unfold clean_run; unmarked.
Qed.
#[export] Hint Resolve pure_unmarked library_outside_unmarked outside_unmarked : unmarked.

(** The comparison of the context no program stands behind has no mark. *)
Lemma no_context_clean : clean_context no_context.
Proof. intros a b. apply ok_unmarked. Qed.
#[export] Hint Resolve no_context_clean : unmarked.

(** A definition of the library runs a program with no mark. *)
Theorem library_unmarked (label : string) (args : list val) (p : program res) :
  of_label label args = Some p -> pending p [].
Proof. unfold of_label; each_found; unmarked. Qed.
