(** Proofs with triples (`FrFlow/Rules/Triple.v`) of statements read from the sample classes (`Samples.v`, the
    statements `AnfSuite` keeps): the examples of `docs/SEMANTICS.md`.

    A triple `{{ P }} p {{ Q }}` says: from every state that meets `P`, the program `p` ends, and what it gives
    with the state it leaves meets `Q`. The structure of the code (a `val`, an `if`, a `while`) is taken by the
    rule of its statement; a stretch of straight code is taken by opening the triple (`intros σ H`: a state `σ`
    that meets the precondition) and going through the program operation by operation (`Rules/Alone.v`). *)

From Stdlib Require Import String List ZArith Lia.
From FrFlow.Jvm Require Import Prog Machine.
From FrFlow.Scala Require Import Tree Program Table Value Meaning.
From FrFlow.Code Require Import Conforms.
From FrFlow.Code Require Anf.
From FrFlow.Rules Require Import Total Triple AloneRules Alone.
Require Import Samples.Functions.
Import ListNotations.
Open Scope string_scope.

Section triples.
  (** The table of the code's classes, what is known of them, and the thread that runs the code. *)
  Context (T : table) (known : classes) (t : tid).

  (** The triple of thread `t`, with the code's calls run by `Conforms.run known`. *)
  #[warnings="-closed-notation-not-level-0"]
  Notation "{{ P }} p {{ Q }}" := (triple (Conforms.run known) t P p Q)
    (at level 20, P at level 200, p at level 200, Q at level 200).

  (** ** 1. Code that only computes

      ```scala
      def larger(a: Int, b: Int): Int = if a > b then a else b
      ```

      Read from its TASTy (`m_Numbers_larger_34`):

      ```
      Func ["a_1"; "b_2"]
        (Bind "test_3" (Op (PCallExtern (Member "scala.Int" ">" ...) (AVar "a_1") [] [AVar "b_2"]))
           (If (AVar "test_3") (Return (AVar "a_1")) (Return (AVar "b_2"))))
      ```

      Called with two `Int`s from any state, it gives the larger. *)
  Lemma larger_is_max (a b : Z) :
    {{ fun _ => True }}
      Anf.enter T None [] [vint a; vint b] m_Numbers_larger_34
    {{ fun o _ => o = Ok (vint (Z.max a b)) }}.
  Proof.
    (* the function begins: its body, with `a_1` and `b_2` bound *)
    apply triple_enter; [reflexivity |].
    unfold m_Numbers_larger_34. cbn [Anf.f_params Anf.f_body Anf.entry Anf.with_vals Anf.with_val].
    (* val test_3 = a_1 > b_2: after it, the value is the truth value of a > b *)
    eapply triple_bind with (R := fun o _ => o = Ok (VBool (a >? b)%Z)).
    - apply triple_operation; [reflexivity |].
      intros σ _. alone_last. apply total_done. reflexivity.
    - (* if test_3 then a_1 else b_2 *)
      intros v. apply triple_fact. intros [= ->].
      eapply triple_if; [reflexivity | reflexivity |].
      destruct (a >? b)%Z eqn:Hgt; (apply triple_return; [reflexivity |]); intros σ _; cbn.
      + apply Z.gtb_lt in Hgt. rewrite Z.max_l; [reflexivity | lia].
      + rewrite Z.gtb_ltb in Hgt. apply Z.ltb_ge in Hgt. rewrite Z.max_r; [reflexivity | lia].
    - (* the comparison neither throws nor returns from the method *)
      intros σ. split; intros; discriminate.
  Qed.

  (** ** 2. A loop

      ```scala
      def countUp(n: Int): Int =
        var i = 0
        while i < n do i = i + 1
        i
      ```

      A `var` is an object with one field, `value`. `holds r i` says of a state that the object at place `r`
      is the variable, and that it holds `i`. *)
  Definition holds (r : nat) (i : Z) : assertion :=
    fun σ => s_obj σ r = Some ("<var>:scala.Int", [("value", vint i)]).

  (** Called with an `n` from 0 in the range of `Int`, `countUp` ends and gives `n`. The triple says both: a
      triple is total correctness. The invariant of the loop names a bound on the turns that are left,
      `n - i`, which each turn makes smaller. *)
  Lemma countUp_counts (n : Z) :
    (0 <= n < 2147483648)%Z ->
    {{ fun _ => True }}
      Anf.enter T None [] [vint n] m_Numbers_countUp_35
    {{ fun o _ => o = Ok (vint n) }}.
  Proof.
    intros Hn. apply triple_enter; [reflexivity |].
    unfold m_Numbers_countUp_35. cbn [Anf.f_params Anf.f_body Anf.entry Anf.with_vals Anf.with_val].
    (* var i = 0: after it, the value is a reference to a variable that holds 0 *)
    eapply triple_bind with (R := fun o σ => exists r, o = Ok (vref "<var>:scala.Int" r) /\ holds r 0 σ).
    - apply triple_operation; [reflexivity |].
      intros σ _. alone_last.
      eapply alone_new. intros r Hr. cbn [and_then]. apply total_done.
      exists r. split; [reflexivity | apply set_obj_same].
    - intros v. apply triple_exists. intros r. apply triple_given. intros [= ->].
      (* the loop, then the read of `i`: after the loop, the variable holds n *)
      eapply triple_bind with (R := fun o σ => o = Ok VUnit /\ holds r n σ).
      + (* the invariant: the variable holds some i from 0 to n, and n - i turns are left *)
        eapply triple_consequence with
          (P := fun σ => exists turns, (fun turns σ =>
                   exists i, (0 <= i <= n)%Z /\ turns = Z.to_nat (n - i) /\ holds r i σ) turns σ).
        { intros σ Hr. exists (Z.to_nat n), 0%Z. repeat split; [lia | lia | f_equal; lia | exact Hr]. }
        2: { intros o σ H. exact H. }
        eapply triple_while with
          (Continue := fun turns σ => exists i, (0 <= i < n)%Z /\ turns = Z.to_nat (n - i) /\ holds r i σ).
        * (* the condition, i < n: it reads the variable and compares *)
          intros turns σ (i & Hi & Hturns & Hr).
          alone_steps. alone_op. alone_var.
          eapply alone_read; [exact Hr | reflexivity |]. cbn [and_then].
          alone_steps. alone_last. apply total_done. unfold after_condition.
          destruct (i <? n)%Z eqn:Hlt.
          -- apply Z.ltb_lt in Hlt. exists i. repeat split; [lia | lia | exact Hturns | exact Hr].
          -- apply Z.ltb_ge in Hlt. assert (i = n) as -> by lia. split; [reflexivity | exact Hr].
        * (* the body, i = i + 1: it reads the variable, adds, marks the field and writes it *)
          intros turns σ (i & Hi & Hturns & Hr).
          alone_steps. alone_op. alone_var.
          eapply alone_read; [exact Hr | reflexivity |]. cbn [and_then].
          alone_steps. alone_op. rewrite (wrap_small (i + 1)); [| lia].
          alone_steps. alone_last.
          eapply alone_mark; [exact Hr | reflexivity |]. cbn [and_then].
          eapply alone_set; [apply set_obj_same | left; reflexivity |]. cbn [and_then].
          apply total_done. exists (Z.to_nat (n - (i + 1))). split; [lia |].
          exists (i + 1)%Z. repeat split; [lia | lia | apply set_obj_same].
      + (* i: the variable is read, and holds n *)
        intros v. apply triple_given. intros _. intros σ Hr.
        alone_steps. alone_last. alone_var.
        eapply alone_read; [exact Hr | reflexivity |]. cbn [and_then].
        apply total_done. reflexivity.
      + (* the loop neither throws nor returns from the method *)
        intros σ. split; [intros e [H _] | intros v0 from [H _]]; discriminate H.
    - (* nor does making the variable *)
      intros σ. split; [intros e (r & H & _) | intros v0 from (r & H & _)]; discriminate H.
  Qed.
End triples.
