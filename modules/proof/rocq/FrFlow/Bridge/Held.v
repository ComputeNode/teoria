(** What a variable holds, by the history of the machine.

    A variable is an object with one field. What it holds after a history is what the history last put there:
    the value it was made with, or the value last written (`holds`). In a run of the machine with the plain
    interpreter that has not gone wrong, whose history passes what is asked of it, each read of a variable gave
    what the history before it says the variable holds (`run_held`, `reads_hold`). It is proven with the heap:
    each variable of the heap holds what the history says. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows FrFlow.Jvm.Threads.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events FrFlow.Bridge.Asked.
Require Import FrFlow.Bridge.Objects FrFlow.Bridge.Sound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** What a history puts in a variable *)

(** What an event puts in the variable at the place `r`: what an object made there holds in the field of a
    variable, or what is written there. *)
Definition puts (e : mevent) (r : nat) : option val :=
  match e with
  | Performed o x =>
      match o in Machine.op _ _ X return X -> option val with
      | ObjNew _ fields => fun x =>
          match x with inr r' => if Nat.eqb r' r then field fields var_field else None | inl _ => None end
      | ObjSet r' _ v => fun _ => if Nat.eqb r' r then Some v else None
      | _ => fun _ => None
      end x
  | _ => None
  end.

(** What a history given latest event first last put there. *)
Fixpoint put_back (latest_first : mhistory) (r : nat) : option val :=
  match latest_first with
  | [] => None
  | (_, e) :: older => match puts e r with Some v => Some v | None => put_back older r end
  end.

(** What the variable at the place `r` holds after a history. *)
Definition holds (h : mhistory) (r : nat) : option val := put_back (rev h) r.

(** After one more event: what the event puts there, or else what it held. *)
Lemma holds_more (h : mhistory) (t : tid) (e : mevent) (r : nat) :
  holds (h ++ [(t, e)]) r = match puts e r with Some v => Some v | None => holds h r end.
Proof. unfold holds. rewrite rev_unit. reflexivity. Qed.

(** The field read by an event, and what the read gave. *)
Definition read_of (e : mevent) : option (nat * string * val) :=
  match e with
  | Performed o x =>
      match o in Machine.op _ _ X return X -> option (nat * string * val) with
      | ObjGet r f => fun x => match x with inr v => Some (r, f, v) | inl _ => None end
      | _ => fun _ => None
      end x
  | _ => None
  end.

(** What a variable holds was put there by an event of the history, and no later event puts anything there. *)
Lemma holds_last (p : mhistory) (r : nat) (v : val) :
  holds p r = Some v ->
  exists k t e, nth_error p k = Some (t, e) /\ puts e r = Some v /\
    forall k' t' e', (k < k')%nat -> nth_error p k' = Some (t', e') -> puts e' r = None.
Proof.
  induction p as [| [t e] p IH] using rev_ind; [discriminate |].
  rewrite holds_more. destruct (puts e r) as [v' |] eqn:Ep.
  - intros [= ->]. exists (List.length p), t, e.
    split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity |]. split; [exact Ep |].
    intros k' t' e' L Hn.
    assert (k' < List.length (p ++ [(t, e)]))%nat as Lt by (apply nth_error_Some; rewrite Hn; discriminate).
    rewrite length_app in Lt. cbn in Lt. lia.
  - intros Hh. destruct (IH Hh) as (k & t0 & e0 & Hn & Hp & Later).
    assert (k < List.length p)%nat as Lk by (apply nth_error_Some; rewrite Hn; discriminate).
    exists k, t0, e0. split; [rewrite nth_error_app1 by lia; exact Hn |]. split; [exact Hp |].
    intros k' t' e' L Hn'. destruct (Nat.lt_ge_cases k' (List.length p)) as [Lt | Ge].
    + rewrite nth_error_app1 in Hn' by exact Lt. exact (Later k' t' e' L Hn').
    + assert (k' < List.length (p ++ [(t, e)]))%nat as Lt by (apply nth_error_Some; rewrite Hn'; discriminate).
      rewrite length_app in Lt. cbn in Lt. assert (k' = List.length p) as -> by lia.
      rewrite nth_error_app2, Nat.sub_diag in Hn' by lia. injection Hn' as <- <-. exact Ep.
Qed.

(** An event that puts a value in a variable makes the variable holding it, or writes it there. *)
Lemma puts_cases (e : mevent) (r : nat) (v : val) :
  puts e r = Some v ->
  (exists cls fields, e = Performed (ObjNew cls fields) (inr r) /\ field fields var_field = Some v) \/
  (exists f x, e = Performed (ObjSet r f v) x).
Proof.
  destruct e as [X o x | | |]; try discriminate. destruct o; try discriminate; cbn.
  - destruct x as [e0 | r']; [discriminate |]. destruct (Nat.eqb r' r) eqn:Er; [| discriminate].
    apply Nat.eqb_eq in Er. subst r'. intros Hf. left. eauto.
  - match goal with |- context [Nat.eqb ?a r] => destruct (Nat.eqb a r) eqn:Er end; [| discriminate].
    apply Nat.eqb_eq in Er. subst. intros [= <-]. right. eexists _, _. reflexivity.
Qed.

(** An operation that leaves the objects, or changes only an object's marks, puts nothing in a variable. *)
Lemma puts_nothing (X : Type) (o : op X) (x : X) (r : nat) :
  match op_effect o x with Nothing | Touched _ => True | _ => False end -> puts (Performed o x) r = None.
Proof. destruct o; cbn; try reflexivity; try contradiction. destruct x; [reflexivity | contradiction]. Qed.

(** A read the machine performed, which left a state that has not gone wrong, gave what the field held, and
    left the state. *)
Lemma opstep_read (t : tid) (r : nat) (f : string) (σ : state) (x : exn + val) (σ' : state) :
  opstep t (ObjGet r f) σ x σ' -> s_wrong σ' = None ->
  exists cls fs v, s_obj σ r = Some (cls, fs) /\ field fs f = Some v /\ x = inr v /\ σ' = σ.
Proof.
  cbn. intros Hop W.
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : went_wrong _ |- _ => contradiction
         | H : match ?e with _ => _ end |- _ => destruct e eqn:?
         end; subst.
  all: do 3 eexists; repeat split; eauto.
Qed.

Section Held.

  Variable T : table.
  Variable known : classes.
  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).
  (** The state the run began in. It has no variable. *)
  Variable σ0 : state.
  Hypothesis no_variables : forall r cls fs, s_obj σ0 r = Some (cls, fs) -> is_var cls = false.

  (** Each variable of the heap holds what the history says. *)
  Definition heap_holds (σ : state) (h : mhistory) : Prop :=
    forall r cls fs, s_obj σ r = Some (cls, fs) -> is_var cls = true -> field fs var_field = holds h r.

  (** Each read of a variable gave what the history before it says the variable holds. *)
  Definition reads_hold (h : mhistory) : Prop :=
    forall before t e after r f v cls,
      h = before ++ (t, e) :: after -> read_of e = Some (r, f, v) ->
      class_of_place σ0 before r = Some cls -> is_var cls = true -> holds before r = Some v.

  (** What every step of a run keeps. *)
  Definition held (σ : state) (h : mhistory) : Prop :=
    kept σ0 σ h /\ (asked T known σ0 h = true -> heap_holds σ h /\ reads_hold h).

  (** It holds of the start. *)
  Lemma held_start : held σ0 [].
  Proof.
    split; [exact (kept_start σ0) |]. intros _. split.
    - intros r cls fs Hr Hvar. rewrite (no_variables _ _ _ Hr) in Hvar. discriminate Hvar.
    - intros before t e after r f v cls Eq. destruct before; discriminate Eq.
  Qed.

  (** An event that leaves the state, puts nothing in a variable and reads none keeps it. *)
  Lemma held_quiet (σ : state) (h : mhistory) (t : tid) (e : mevent) :
    (forall r, puts e r = None) -> read_of e = None -> kept σ0 σ (h ++ [(t, e)]) -> held σ h ->
    held σ (h ++ [(t, e)]).
  Proof.
    intros Hp Hr K [_ IH]. split; [exact K |]. rewrite asked_more. intros A.
    apply andb_true_iff in A as [A _]. destruct (IH A) as [Hh Hrd]. split.
    - intros r cls fs Hs Hvar. rewrite holds_more, Hp. exact (Hh r cls fs Hs Hvar).
    - intros before t' e' after r f v cls Eq Rd. apply last_or_before in Eq.
      destruct Eq as [(_ & [= _ <-] & _) | (after' & _ & Eq)]; [rewrite Hr in Rd; discriminate Rd |].
      exact (Hrd _ _ _ _ _ _ _ _ Eq Rd).
  Qed.

  (** The class the history has for the object at a place is its class in the heap. *)
  Lemma class_here (σ : state) (h : mhistory) (r : nat) (cls : string) (fs : list (string * val)) :
    kept σ0 σ h -> s_obj σ r = Some (cls, fs) -> class_of_place σ0 h r = Some cls /\ class_in σ0 h r = cls.
  Proof. intros [_ C] Hs. unfold class_in. rewrite (C r), Hs. auto. Qed.

  (** An operation performed keeps it. *)
  Lemma held_performed (σ : state) (h : mhistory) (t : tid) (X : Type) (o : op X) (x : X) (σ' : state) :
    held σ h -> opstep t o σ x σ' -> s_wrong σ' = None -> held σ' (h ++ seen t o x).
  Proof.
    intros Hd Hop W. pose proof (kept_performed σ0 σ h t X o x σ' (proj1 Hd) Hop W) as K'.
    assert (seen t o x = [(t, Performed o x)] \/
            exists c r, seen t o x = [(t, Tracing.Returned c r)] /\ σ' = σ) as [Es | (c & r & Es & ->)].
    { destruct o; cbn; auto. right. cbn in Hop. eauto. }
    2: { rewrite Es in *. apply held_quiet; [reflexivity | reflexivity | exact K' | exact Hd]. }
    rewrite Es in *. destruct Hd as [K IH]. split; [exact K' |]. rewrite asked_more. intros A.
    apply andb_true_iff in A as [A Ae]. destruct (IH A) as [Hh Hrd].
    cbn [asked_at] in Ae. apply andb_true_iff in Ae as [Ae _]. apply andb_true_iff in Ae as [Ae _].
    apply andb_true_iff in Ae as [_ Ok].
    pose proof (opstep_effect t X o σ x σ' Hop W) as Eff. split.
    - intros r cls fs Hs Hvar. rewrite holds_more.
      destruct (op_effect o x) as [| c fields r0 | r0 f0 v0 | r0] eqn:Ee.
      + rewrite puts_nothing by (rewrite Ee; exact Logic.I). rewrite Eff in Hs. exact (Hh r cls fs Hs Hvar).
      + destruct Eff as [Free Ch]. rewrite Ch in Hs.
        destruct o; try discriminate Ee. destruct x as [e0 | r1]; [discriminate Ee |]. injection Ee as -> -> ->.
        cbn [puts]. destruct (Nat.eq_dec r r0) as [-> | Ne].
        * injection Hs as <- <-. rewrite Nat.eqb_refl. cbn in Ok. rewrite Hvar in Ok. cbn in Ok.
          destruct fields as [| [f1 v1] [|]]; try discriminate Ok. apply String.eqb_eq in Ok. subst f1.
          cbn. rewrite ?String.eqb_refl. reflexivity.
        * replace (Nat.eqb r0 r) with false by (symmetry; apply Nat.eqb_neq; auto).
          exact (Hh r cls fs Hs Hvar).
      + destruct Eff as (cls0 & fs0 & Hs0 & Ch). rewrite Ch in Hs.
        destruct o; try discriminate Ee; try (destruct x; discriminate Ee). injection Ee as -> -> ->.
        cbn [puts]. destruct (Nat.eq_dec r r0) as [-> | Ne].
        * injection Hs as <- <-. rewrite Nat.eqb_refl.
          destruct (class_here σ h r0 cls0 fs0 K Hs0) as [_ Ec]. cbn in Ok. rewrite Ec, Hvar in Ok. cbn in Ok.
          apply String.eqb_eq in Ok. subst f0. apply field_written.
        * replace (Nat.eqb r0 r) with false by (symmetry; apply Nat.eqb_neq; auto).
          exact (Hh r cls fs Hs Hvar).
      + rewrite puts_nothing by (rewrite Ee; exact Logic.I).
        destruct Eff as (cls0 & fs0 & fs1 & Hs0 & Hf & Ch). rewrite Ch in Hs.
        destruct (Nat.eq_dec r r0) as [-> | Ne]; [| exact (Hh r cls fs Hs Hvar)].
        injection Hs as <- <-. rewrite Hf. exact (Hh r0 cls0 fs0 Hs0 Hvar).
    - intros before t' e' after r f v cls Eq Rd Hc Hvar. apply last_or_before in Eq.
      destruct Eq as [(-> & [= _ ->] & _) | (after' & _ & Eq)]; [| exact (Hrd _ _ _ _ _ _ _ _ Eq Rd Hc Hvar)].
      destruct o; try discriminate Rd. destruct x as [e0 | v1]; [discriminate Rd |]. injection Rd as -> -> ->.
      destruct (opstep_read t r f σ _ σ' Hop W) as (cls0 & fs & v0 & Hs & Hf & [= <-] & _).
      destruct (class_here σ h r cls0 fs K Hs) as [Ec Ei]. rewrite Ec in Hc. injection Hc as ->.
      cbn in Ok. rewrite Ei, Hvar in Ok. cbn in Ok. apply andb_true_iff in Ok as [Ok _].
      apply String.eqb_eq in Ok. subst f. rewrite <- (Hh r cls fs Hs Hvar). exact Hf.
  Qed.

  (** The history of every run of the machine that has not gone wrong keeps it. *)
  Theorem run_held (l : list (Machine.running code obj)) (c' : Machine.config (machine known named)) :
    Machine.reaches (machine known named) (l, (σ0, [])) c' -> s_wrong (fst (snd c')) = None ->
    held (fst (snd c')) (snd (snd c')).
  Proof.
    intros R W. apply (Threads.plain_run_ind code obj (Conforms.run known) named traced held l σ0); try assumption.
    - exact held_start.
    - intros σ h t X o x σ' Hd Hop Wo. exact (held_performed σ h t X o x σ' Hd Hop Wo).
    - intros σ h t c f arg Tr Hd. apply held_quiet; [reflexivity | reflexivity | | exact Hd].
      apply kept_began; [reflexivity | reflexivity | | exact (proj1 Hd)]. intros c0 f0 arg0 [= _ <- <-]. exact Tr.
    - intros σ h t c label args Hd. apply held_quiet; [reflexivity | reflexivity | | exact Hd].
      apply kept_began; [reflexivity | reflexivity | intros; discriminate | exact (proj1 Hd)].
  Qed.

End Held.
