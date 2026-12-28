(** What the history of every run of the machine has, of the operations on objects.

    Of a run of the machine with the plain interpreter that has not gone wrong (`sound`): an object made, a
    field read, marked or written gave a result and no exception; and an object is made at a place where none
    was, neither at the start nor made before; and a call begun is one that is recorded (`Events.traced`). It
    is proven by what each operation leaves of the heap
    (`Objects.opstep_effect`): the class of the object at each place, as the history has it
    (`Events.class_of_place`), is its class in the heap. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows FrFlow.Jvm.Threads.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Events FrFlow.Bridge.Objects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Whether what an operation on an object gave is a result: an object made, a field read, marked or written
    gave no exception. *)
Definition gave_result (e : mevent) : bool :=
  match e with
  | Performed o x =>
      match o in Machine.op _ _ X return X -> bool with
      | ObjNew _ _ => fun x => match x with inr _ => true | inl _ => false end
      | ObjGet _ _ => fun x => match x with inr _ => true | inl _ => false end
      | ObjMark _ _ => fun x => match x with inr _ => true | inl _ => false end
      | ObjSet _ _ _ => fun x => match x with inr _ => true | inl _ => false end
      | _ => fun _ => true
      end x
  | _ => true
  end.

(** An operation the machine performed, which left a state that has not gone wrong, gave a result. *)
Lemma opstep_result (t : tid) (X : Type) (o : op X) (σ : state) (x : X) (σ' : state) :
  opstep t o σ x σ' -> s_wrong σ' = None -> gave_result (Performed o x) = true.
Proof.
  destruct o; cbn; intros H W; try reflexivity.
  all: repeat match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : exists _, _ |- _ => destruct H
       | H : went_wrong _ |- _ => contradiction
       | H : match ?e with _ => _ end |- _ => destruct e eqn:?
       end; subst; reflexivity.
Qed.

Section Sound.

  Variable known : classes.
  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).
  (** The state the run began in. *)
  Variable σ0 : state.

  (** The machine: the plain interpreter of the code and the library, recording the calls an execution has. *)
  Definition machine : interpreter code obj := recording traced (plain (Conforms.run known) named).

  (** What the history of a run has, of the operations on objects. *)
  Record sound (h : mhistory) : Prop := {
    results : forall before t e after, h = before ++ (t, e) :: after -> gave_result e = true;
    fresh : forall before t e after r cls,
      h = before ++ (t, e) :: after -> makes e = Some (r, cls) -> class_of_place σ0 before r = None;
    recorded : forall before t c f arg after, h = before ++ (t, Began c f arg) :: after -> traced f arg = true }.

  (** The class of the object at each place in the heap is the one the history has for it. *)
  Definition classes_agree (σ : state) (h : mhistory) : Prop :=
    forall r, class_of_place σ0 h r = match s_obj σ r with Some (cls, _) => Some cls | None => None end.

  (** The class an object was made with, after one more event. *)
  Lemma class_made_last (h : mhistory) (t : tid) (e : mevent) (r : nat) :
    class_made (h ++ [(t, e)]) r =
    match class_made h r with
    | Some cls => Some cls
    | None => match makes e with Some (r', cls) => if Nat.eqb r' r then Some cls else None | None => None end
    end.
  Proof.
    induction h as [| [t' e'] h IH]; cbn.
    - destruct (makes e) as [[r' cls] |]; [destruct (Nat.eqb r' r) |]; reflexivity.
    - destruct (makes e') as [[r' cls] |]; [destruct (Nat.eqb r' r); [reflexivity |] |]; exact IH.
  Qed.

  (** An event that makes no object leaves the class of each. *)
  Lemma class_of_place_same (h : mhistory) (t : tid) (e : mevent) (r : nat) :
    makes e = None -> class_of_place σ0 (h ++ [(t, e)]) r = class_of_place σ0 h r.
  Proof.
    intros H. unfold class_of_place. rewrite class_made_last, H.
    destruct (s_obj σ0 r) as [[c fs] |]; [reflexivity |]. destruct (class_made h r); reflexivity.
  Qed.

  (** A longer history by an event that gave a result and makes no object, or makes one at a free place, is
      sound. *)
  Lemma sound_more (h : mhistory) (t : tid) (e : mevent) :
    sound h -> gave_result e = true ->
    (forall r cls, makes e = Some (r, cls) -> class_of_place σ0 h r = None) ->
    (forall c f arg, e = Began c f arg -> traced f arg = true) ->
    sound (h ++ [(t, e)]).
  Proof.
    intros [Hr Hf Hc] Hg Hm Ht. split.
    - intros before t' e' after H. apply last_or_before in H.
      destruct H as [(_ & [= _ <-] & _) | (after' & _ & H)]; [exact Hg | exact (Hr _ _ _ _ H)].
    - intros before t' e' after r cls H. apply last_or_before in H.
      destruct H as [(-> & [= _ <-] & _) | (after' & _ & H)]; [apply Hm | exact (Hf _ _ _ _ r cls H)].
    - intros before t' c f arg after H. apply last_or_before in H.
      destruct H as [(_ & [= _ E] & _) | (after' & _ & H)]; [exact (Ht c f arg (eq_sym E)) | exact (Hc _ _ _ _ _ _ H)].
  Qed.

  (** What every step of a run keeps. *)
  Definition kept (σ : state) (h : mhistory) : Prop := sound h /\ classes_agree σ h.

  (** It holds of the start. *)
  Lemma kept_start : kept σ0 [].
  Proof.
    split; [split; intros before; intros; destruct before; discriminate |].
    intros r. unfold class_of_place. cbn. destruct (s_obj σ0 r) as [[c fs] |]; reflexivity.
  Qed.

  (** A call begun keeps it. *)
  Lemma kept_began (σ : state) (h : mhistory) (t : tid) (e : mevent) :
    makes e = None -> gave_result e = true -> (forall c f arg, e = Began c f arg -> traced f arg = true) ->
    kept σ h -> kept σ (h ++ [(t, e)]).
  Proof.
    intros Hm Hg Ht [S C]. split.
    - apply sound_more; [exact S | exact Hg | | exact Ht]. intros r cls H. rewrite Hm in H. discriminate H.
    - intros r. rewrite class_of_place_same by exact Hm. apply C.
  Qed.

  (** An operation performed keeps it. *)
  Lemma kept_performed (σ : state) (h : mhistory) (t : tid) (X : Type) (o : op X) (x : X) (σ' : state) :
    kept σ h -> opstep t o σ x σ' -> s_wrong σ' = None -> kept σ' (h ++ seen t o x).
  Proof.
    intros [S C] Hop W.
    pose proof (opstep_effect t X o σ x σ' Hop W) as Eff.
    pose proof (opstep_result t X o σ x σ' Hop W) as Res.
    assert (seen t o x = [(t, Performed o x)] \/
            exists c r, seen t o x = [(t, Tracing.Returned c r)] /\ σ' = σ) as [-> | (c & r & -> & ->)].
    { destruct o; cbn; auto. right. cbn in Hop. eauto. }
    2: { apply kept_began; [reflexivity | reflexivity | intros; discriminate | split; assumption]. }
    destruct (makes (Performed o x)) as [[r0 cls0] |] eqn:Em.
    - assert (exists fields, op_effect o x = Made cls0 fields r0) as [fields Ee].
      { destruct o; try discriminate Em. destruct x; [discriminate Em |]. injection Em as <- <-. eexists. reflexivity. }
      rewrite Ee in Eff. destruct Eff as [Free Ch].
      assert (class_of_place σ0 h r0 = None) as Fr by (rewrite C, Free; reflexivity).
      split.
      + apply sound_more; [exact S | exact Res | | intros; discriminate].
        intros r cls H. rewrite Em in H. injection H as <- <-. exact Fr.
      + intros r. rewrite Ch. unfold class_of_place in *. rewrite class_made_last, Em.
        destruct (Nat.eq_dec r r0) as [-> | Ne].
        * rewrite Nat.eqb_refl. destruct (s_obj σ0 r0) as [[c fs] |]; [discriminate Fr |]. rewrite Fr. reflexivity.
        * specialize (C r). unfold class_of_place in C.
          replace (Nat.eqb r0 r) with false by (symmetry; apply Nat.eqb_neq; auto).
          destruct (s_obj σ0 r) as [[c fs] |]; [exact C |]. destruct (class_made h r); exact C.
    - split.
      + apply sound_more; [exact S | exact Res | | intros; discriminate].
        intros r cls H. rewrite Em in H. discriminate H.
      + intros r. rewrite class_of_place_same by exact Em. rewrite C.
        destruct (op_effect o x) as [| cls fields r1 | r1 f v | r1] eqn:Ee.
        * rewrite Eff. reflexivity.
        * destruct o; try discriminate Ee. destruct x; discriminate.
        * destruct Eff as (cls & fs & E1 & Ch). rewrite Ch.
          destruct (Nat.eq_dec r r1) as [-> |]; [rewrite E1 |]; reflexivity.
        * destruct Eff as (cls & fs & fs' & E1 & _ & Ch). rewrite Ch.
          destruct (Nat.eq_dec r r1) as [-> |]; [rewrite E1 |]; reflexivity.
  Qed.

  (** The history of every run of the machine that has not gone wrong is sound. *)
  Theorem run_sound (l : list (Machine.running code obj)) (c' : Machine.config machine) :
    Machine.reaches machine (l, (σ0, [])) c' -> s_wrong (fst (snd c')) = None -> sound (snd (snd c')).
  Proof.
    intros R W. apply (Threads.plain_run_ind code obj (Conforms.run known) named traced kept l σ0); try assumption.
    - exact kept_start.
    - intros σ h t X o x σ' K Hop Wo. exact (kept_performed σ h t X o x σ' K Hop Wo).
    - intros σ h t c f arg Tr K. apply kept_began; [reflexivity | reflexivity | | exact K].
      intros c0 f0 arg0 [= _ <- <-]. exact Tr.
    - intros σ h t c label args K. apply kept_began; [reflexivity | reflexivity | intros; discriminate | exact K].
  Qed.

End Sound.
