(** A race, found by the machine: one thread writes a field of an object while another reads it.

    The writer marks the field and then stores; the reader reads. In the run where the reader's turn comes
    between the writer's two steps, the reader is at a field that is being written (`Machine.races`), and its
    step goes wrong. *)

From Stdlib Require Import String List.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Import ListNotations.
Open Scope string_scope.

Section example.
  Let code : Type := unit.
  Let obj : Type := unit.
  Let program_of (c : code) (arg : val code obj) : program code obj (res code obj) := Done (inr VUnit).
  Let named (label : string) (args : list (val code obj)) : option (program code obj (res code obj)) := None.

  (** The writer: it marks the field `x` of the object at the place 0, then stores `true` in it. *)
  Definition writes : program code obj (res code obj) :=
    Perform (ObjMark 0 "x") (fun _ => Perform (ObjSet 0 "x" (VBool true)) (fun _ => Done (inr VUnit))).
  (** The reader: it reads the field `x` of the object at the place 0 and ends with what it read. *)
  Definition reads : program code obj (res code obj) := Perform (ObjGet 0 "x") (fun r => Done r).

  (** The state before the two run: one object, of class `C`, at the place 0, with `false` in its field `x`. *)
  Definition before : state code obj :=
    State (fun _ => None) (fun r => match r with 0 => Some ("C", [("x", VBool false)]) | _ => None end)
      (fun _ => None) None.

  (** The writer and the reader, run from `before`, reach a configuration with a race. *)
  Lemma a_race_is_reached :
    exists c, reaches (Machine.plain program_of) named ([Running 0 writes; Running 1 reads], before) c /\ races c.
  Proof.
    exists ([Running 0 (Perform (ObjSet 0 "x" (VBool true)) (fun _ => Done (inr VUnit))); Running 1 reads],
            set_obj before 0 ("C", with_field [("x", VBool false)] (writing "x") (VTid 0))).
    split.
    - eapply reaches_step; [apply reaches_refl |].
      apply (move (Machine.plain program_of) named [] (Running 0 writes) [Running 1 reads] before
               (Running 0 (Perform (ObjSet 0 "x" (VBool true)) (fun _ => Done (inr VUnit)))) _ []).
      cbn. left. exists (inr tt). auto.
    - exists 1, _, (ObjGet 0 "x"), (fun r => Done r). split; [right; left; reflexivity |].
      cbn. eexists _, _, 0. split; [reflexivity |]. split; [reflexivity | discriminate].
  Qed.

  (** And so a state that has gone wrong. *)
  Lemma the_race_goes_wrong :
    exists c, reaches (Machine.plain program_of) named ([Running 0 writes; Running 1 reads], before) c /\
              s_wrong (snd c) <> None.
  Proof.
    destruct a_race_is_reached as (c & Hc & Hrace). destruct (race_goes_wrong program_of named Hrace) as (c' & Hm & Hw).
    exists c'. split; [eapply reaches_step; eassumption | exact Hw].
  Qed.
End example.
