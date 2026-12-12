(** The program of code, computed as far as the operation it runs first (`anf_step`).

    The tactics of every logic start here: they compute the program of a statement (`Anf.run`) to its first
    operation, a loop, or a branch on a value that is not known, and leave the rest as it is. The facts about
    executions they rest on are in `WalkBasics.v` and `WalkCalls.v`. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii Lia Classical_Prop ProofIrrelevanceFacts.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Equal FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside FrFlow.Code.Conforms.
Require Export FrFlow.Code.Classes.
Require FrFlow.Scala.Jdk FrFlow.Code.Anf.
Require Export FrFlow.Rules.WalkBasics FrFlow.Rules.WalkCalls.
Import ListNotations.
Open Scope string_scope.

(** ** The program of code, computed

    The program of a statement is computed as far as the operation it runs first, a loop, or a branch on a
    value that is not known: `Bind` is one program after another (`and_then`), and a program that only returns
    is passed to what follows it. Nothing but what a statement's program is made of is unfolded. *)

(** What an environment and the atoms of a statement are made of. *)
Ltac anf_data p :=
  eval lazy beta iota zeta delta [Anf.eval_atom Anf.eval_atoms Anf.eval_captures Anf.captured_scope
    Anf.with_val Anf.with_vals Anf.with_exn Anf.with_join Anf.bound Anf.prim_atoms forallb Anf.assoc
    Anf.e_captured Anf.e_locals Anf.e_exns Anf.e_joins lookup Prims.captured_value String.eqb Ascii.eqb Bool.eqb
    Nat.eqb length map app negb andb orb fst snd Anf.exec_prim] in p.

(** Whether a statement is written out: which form it is of is known. *)
Ltac anf_written s :=
  lazymatch s with
  | Anf.Return _ => constr:(true)
  | Anf.Bind _ _ _ => constr:(true)
  | Anf.Op _ => constr:(true)
  | Anf.If _ _ _ => constr:(true)
  | Anf.Unapply _ _ _ _ _ => constr:(true)
  | Anf.Join _ _ _ => constr:(true)
  | Anf.Jump _ => constr:(true)
  | Anf.Abort _ => constr:(true)
  | Anf.Try _ _ _ => constr:(true)
  | Anf.While _ _ => constr:(true)
  | _ => constr:(false)
  end.

(** The equation of a statement's form (`Anf.statement`), with the statements inside it left as they are: `run`
    is the program of each of them. Its environments and the operands of its operation are written out. *)
Ltac anf_statement T run r s :=
  let p := eval lazy head beta iota zeta delta [Anf.statement and_then_value ok Anf.eval_atom Anf.eval_atoms
    Anf.eval_captures Anf.captured_scope Anf.with_val Anf.with_vals Anf.with_exn Anf.with_join Anf.bound
    Anf.prim_atoms forallb Anf.assoc Anf.e_captured Anf.e_locals Anf.e_exns Anf.e_joins lookup
    Prims.captured_value String.eqb Ascii.eqb Bool.eqb Nat.eqb length map app negb andb orb fst snd Anf.exec_prim]
    in (Anf.statement T run r s) in
  anf_data p.

(** A function begun (`Anf.entering`): the program of its body, its parameters bound. *)
Ltac anf_entered run this sc args f :=
  let f' := eval hnf in f in
  let p := eval lazy head beta iota zeta delta [Anf.entering Anf.f_params Anf.f_body length Nat.eqb]
    in (Anf.entering run this sc args f') in
  lazymatch p with
  | run ?r ?s =>
      let r' := eval lazy beta iota zeta delta [Anf.entry Anf.with_vals Anf.with_val Anf.f_params Anf.e_captured
        Anf.e_locals Anf.e_exns Anf.e_joins] in r in
      let s' := eval lazy head beta iota delta [Anf.f_body] in s in
      constr:(run r' s')
  | _ => p
  end.

(** A program whose sequencing (`and_then`) a reduction of the goal left unfolded, with `and_then` named again. *)
Ltac anf_named p :=
  match p with
  | ?f _ _ ?m ?k => let _ := match goal with _ => is_fix f end in constr:(and_then m k)
  | _ => p
  end.

(** A program computed as far as what it does first, with no statement begun: it returns, runs an operation
    (`Perform`), calls, begins a loop, goes by a value that is not known, or is the program of a statement
    (`run`) or of a function (`enter`) that has not begun. `whd` computes the head of a program that is not
    code (an operation's, the library's). *)
Ltac anf_head_by whd run enter p :=
  let p := anf_named p in
  lazymatch p with
  | and_then ?m ?k =>
      let m' := anf_head_by whd run enter m in
      lazymatch m' with
      | Done ?a => let p' := eval lazy head beta iota in (k a) in anf_head_by whd run enter p'
      | Perform ?o ?h => constr:(Perform o (fun x => and_then (h x) k))
      | Call ?c ?arg ?h => constr:(Call c arg (fun x => and_then (h x) k))
      | Loop ?body ?s ?h => constr:(Loop body s (fun x => and_then (h x) k))
      | _ => constr:(and_then m' k)
      end
  | run _ _ _ => p
  | enter _ _ _ _ _ => p
  | Anf.catching _ _ => let p' := eval lazy head beta delta [Anf.catching] in p in anf_head_by whd run enter p'
  | Anf.finally _ _ => let p' := eval lazy head beta delta [Anf.finally] in p in anf_head_by whd run enter p'
  | Anf.turn _ _ _ => let p' := eval lazy head beta delta [Anf.turn] in p in anf_head_by whd run enter p'
  | unfold_loop _ _ _ => let p' := eval lazy head beta delta [unfold_loop] in p in anf_head_by whd run enter p'
  | and_then_value _ _ =>
      let p' := eval lazy head beta delta [and_then_value] in p in anf_head_by whd run enter p'
  | ok _ => let p' := eval lazy head beta delta [ok] in p in anf_head_by whd run enter p'
  | Done _ => p
  | Perform _ _ => p
  | Loop _ _ _ => p
  | Call _ _ _ => p
  | _ =>
      let p' := whd p in
      lazymatch p' with
      | and_then _ _ => anf_head_by whd run enter p'
      | Anf.catching _ _ => anf_head_by whd run enter p'
      | Anf.finally _ _ => anf_head_by whd run enter p'
      | Anf.turn _ _ _ => anf_head_by whd run enter p'
      | unfold_loop _ _ _ => anf_head_by whd run enter p'
      | and_then_value _ _ => anf_head_by whd run enter p'
      | ok _ => anf_head_by whd run enter p'
      | _ => p'
      end
  end.

(** ** A step of the code, as a proof

    Rocq checks a proof again when it ends (`Qed`). A step that only said "the program computes to this" would
    leave Rocq to find the computation itself, and it finds it by running the code along every branch a value
    not known leaves open. So a statement begins by a lemma, and the goal is rewritten with it:

    - `Anf.run_statement : Anf.run T env s = Anf.statement T (Anf.run T) env s`, and
    - `Anf.enter_entering : Anf.enter T this sc args f = Anf.entering (Anf.run T) this sc args f`.

    What Rocq computes between two statements unfolds neither `Anf.run` nor `Anf.enter`. *)

(** What a program runs first: the program before every `and_then`. *)
Ltac anf_first p :=
  let p := anf_named p in
  lazymatch p with
  | and_then ?m _ => anf_first m
  | _ => p
  end.

(** What a program that begins with a statement or a function of the code begins as (`anf_statement`,
    `anf_entered`), with the lemma that says so. *)
Ltac anf_begun first :=
  lazymatch first with
  | Anf.run ?T ?r ?s =>
      let q := anf_statement T (Anf.run T) r s in constr:((q, Anf.run_statement T r s))
  | Anf.enter ?T ?this ?sc ?args ?f =>
      let q := anf_entered (Anf.run T) this sc args f in constr:((q, Anf.enter_entering T this sc args f))
  end.

(** The program `p` of the goal, which begins with a statement or a function of the code: what it runs first is
    replaced by what the lemma says it is, and `after` goes on from the program that is left. *)
Ltac anf_begin_by p after :=
  let first := anf_first p in
  let begun := anf_begun first in
  lazymatch begun with
  | (?q, ?E) =>
      let around := eval pattern first in p in
      lazymatch around with
      | ?rest _ =>
          let left := eval lazy head beta in (rest q) in
          pattern p;
          lazymatch goal with
          | |- ?whole _ =>
              refine (@eq_ind_r _ q (fun x => whole (rest x)) _ first _);
              [ change_no_check (whole left); lazy head beta; after left | exact_no_check E ]
          end
      end
  end.

(** Whether a program begins with a statement that is written out, or with a function of the code. *)
Ltac anf_begins p :=
  let first := anf_first p in
  lazymatch first with
  | Anf.run _ _ ?s => anf_written s
  | Anf.enter _ _ _ _ _ => constr:(true)
  | _ => constr:(false)
  end.

(** The program `p` of the goal, computed as far as what it does first (`anf_head_by whd`) in its place.
    What is computed before a statement begins unfolds neither `Anf.run` nor `Anf.enter` (`whd` must not), and
    is left to Rocq; a program that then begins with a statement is taken on by `anf_begin_by`, a statement at
    a time, until none does. Fails where there is nothing to compute. *)
Ltac anf_step_by whd p :=
  let p' := anf_head_by whd (@Anf.run) (@Anf.enter) p in
  let begins := anf_begins p' in
  tryif constr_eq p p'
  then lazymatch begins with false => fail "nothing to compute" | true => idtac end
  else (pattern p; lazymatch goal with |- ?motive _ => change_no_check (motive p') end; lazy head beta);
  lazymatch begins with
  | false => idtac
  | true =>
      anf_begin_by p' ltac:(fun left => try (anf_step_by whd left))
  end.

(** A program of code as far as the operation it runs first, the operation left as the code names it. *)
Ltac anf_step p := anf_step_by ltac:(fun q => eval lazy head beta iota in q) p.

(** A program as far as what it does first, what an operation or the library is made of unfolded. *)
Ltac anf_whole_step p :=
  anf_step_by ltac:(fun q =>
    eval lazy head beta iota zeta delta -[and_then and_then_value unfold_loop Anf.catching Anf.finally
      Anf.turn Anf.run Anf.enter] in q) p.
