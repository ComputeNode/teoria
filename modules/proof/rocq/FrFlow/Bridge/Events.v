(** The events of a run, read off the history the machine keeps.

    The machine run with `Tracing.recording` keeps a history: each operation a thread performed, and the
    beginning and the end of each call recorded. An execution of the code (`Conforms`) is the event at each
    moment. Here the two are joined by a function: `events h` is the events of the history `h`, one for each
    thing the history has, at the same place, so the moment of an event is its place in the history.

    - Which calls are recorded (`traced`): every call but a class's initialiser run where an object is made, and
      an argument evaluated where it stands. An execution has no event for these two: what they do is part of
      the call that makes them (`Conforms.settles`).
    - A call begun is the event that the call is made (`Event_Invoke`), by its label, showing its values
      (`shown`); a call ended is its response; an operation on an object of the code is its event; any other
      operation is no event (`Event_Stutter`).
    - An event says which call it is made in: the innermost call its thread is in (`Follows.inside`), by the
      moment that call was made at (`moment`), or -1 where the thread is in none.
    - Values are written by the references the events give them, in the order the events name them (`refs`). *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing FrFlow.Jvm.Laws.
Require FrFlow.Jvm.Follows.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The machine's events and histories, over the code's closures and data. *)
Abbreviation mevent := (Tracing.event code obj).
Abbreviation mhistory := (Tracing.history code obj).

#[local] Arguments Follows.inside {code obj} t past.
#[local] Arguments begins {code obj} e.

(** ** Which calls are recorded *)

(** A call that an execution has an event for: any but a class's initialiser, and an argument passed by name
    that is evaluated where it stands. *)
Definition traced (c : code) (arg : val) : bool :=
  match c, arg with
  | Init _, _ => false
  | Thunk _ _, VList [] => false
  | _, _ => true
  end.

Section Events.

  Variable T : table.
  Variable known : classes.

  (** What a call of a method runs: the method on what it is called on; a function, where it is called on one
      by the method of an interface a function is taken as. *)
  Definition meant (s : sym) (on : val) (args : list val) : intent :=
    match on with
    | VCode f => if applies known (label_of s) then AsFunction f args else AsMethod s on args
    | _ => AsMethod s on args
    end.

  (** The method a function is called by where it is applied. *)
  Definition applied_by (c : code) (arg : val) : string :=
    match c, arg with Thunk _ _, VUnit => by_name_apply | _, _ => function_apply end.

  (** A call of a closure as an execution shows it: its label, the values it shows, and what it runs. A method
      taken as what a thread runs is a call of the method on its object. *)
  Definition shown (c : code) (arg : val) : option (string * list val * intent) :=
    match c, arg with
    | Method s, VList (on :: args) => Some (label_of s, receiver on ++ args, meant s on args)
    | Bound s on, _ => Some (label_of s, receiver on, meant s on [])
    | Fn _ _ _, _ | Thunk _ _, _ => Some (applied_by c arg, VCode c :: arguments arg, AsFunction c (arguments arg))
    | _, _ => None
    end.

  (** ** The objects of a history *)

  (** The object an event makes: its place and its class. *)
  Definition makes (e : mevent) : option (nat * string) :=
    match e with
    | Performed o x =>
        match o in Machine.op _ _ X return X -> option (nat * string) with
        | ObjNew cls _ => fun x => match x with inr r => Some (r, cls) | inl _ => None end
        | _ => fun _ => None
        end x
    | _ => None
    end.

  (** The class the object at the place `r` was made with in a history. *)
  Fixpoint class_made (h : mhistory) (r : nat) : option string :=
    match h with
    | [] => None
    | (_, e) :: rest =>
        match makes e with
        | Some (r', cls) => if Nat.eqb r' r then Some cls else class_made rest r
        | None => class_made rest r
        end
    end.

  (** The state the run began in. *)
  Variable σ0 : state.

  (** The class of the object at a place, after a history: the one it began with, or the one it was made
      with. *)
  Definition class_of_place (h : mhistory) (r : nat) : option string :=
    match s_obj σ0 r with
    | Some (cls, _) => Some cls
    | None => class_made h r
    end.

  (** The class of the object at a place; of no object, the empty name. *)

  Definition class_in (h : mhistory) (r : nat) : string :=
    match class_of_place h r with Some cls => cls | None => "" end.

  (** ** Moments *)

  (** The place in a history, counted from `j`, of the event that begins the call numbered `c`. *)
  Fixpoint place_of (h : mhistory) (c : nat) (j : nat) : option nat :=
    match h with
    | [] => None
    | (_, e) :: rest =>
        match begins e with
        | Some c' => if Nat.eqb c' c then Some j else place_of rest c (S j)
        | None => place_of rest c (S j)
        end
    end.

  (** The moment the call numbered `c` was made at; -1 where the history has no such call. *)
  Definition moment (h : mhistory) (c : nat) : Z :=
    match place_of h c 0 with Some j => Z.of_nat j | None => -1 end.

  (** The moment of the innermost call the thread `t` is in after a history; -1 where it is in none. *)
  Definition around (h : mhistory) (t : tid) : Z :=
    match Follows.inside t h with c :: _ => moment h c | [] => -1 end.

  (** ** The event of each thing a history has *)

  (** The value the event of a response names: what was returned, or the exception thrown. *)
  Definition mentioned (x : res) : list val := match x with inr v => [v] | inl e => [exception_value e] end.

  (** The response an event has for a result, written with the references known: returned, or threw. *)
  Definition response (R : list (Z * val)) (x : res) : Response :=
    match x with
    | inr v => Response_Returned (name_of R v)
    | inl e => Response_Threw (name_of R (exception_value e))
    end.

  (** The operations that are events of an execution: those on the objects of the code. *)
  Definition is_said {X : Type} (o : op X) : bool :=
    match o with
    | ObjNew _ _ | ObjGet _ _ | ObjMark _ _ | ObjSet _ _ _ | Enter _ _ _ => true
    | _ => false
    end.

  (** The values such an operation's event names, where `cls` is the class of the object at each place. *)
  Definition op_vals {X : Type} (cls : nat -> string) (o : op X) : X -> list val :=
    match o in Machine.op _ _ X return X -> list val with
    | ObjNew c fields => fun x => match x with inr r => vref c r :: map snd fields | inl _ => [] end
    | ObjGet r f => fun x => vref (cls r) r :: match x with inr v => [v] | inl _ => [] end
    | ObjMark r f => fun _ => [vref (cls r) r]
    | ObjSet r f v => fun _ => [vref (cls r) r; v]
    | Enter r f what => fun x => vref (cls r) r :: match x with inr (Some v) => [v] | _ => [] end
    | _ => fun _ => []
    end.

  (** Its event, by the thread named `a` in the call made at `i`; nothing happens where the operation is no
      event. *)
  Definition op_said {X : Type} (a : Value) (i : Z) (cls : nat -> string) (R : list (Z * val)) (o : op X)
      : X -> Event :=
    match o in Machine.op _ _ X return X -> Event with
    | ObjNew c fields => fun x =>
        match x with
        | inr r => Event_Make a (Some i) (name_of R (vref c r)) c
            (map (fun fv => Held_mk (field_label T c (fst fv)) (name_of R (snd fv))) fields)
        | inl _ => Event_Stutter
        end
    | ObjGet r f => fun x =>
        match x with
        | inr v => Event_Read a (Some i) (name_of R (vref (cls r) r)) (field_label T (cls r) f) (name_of R v)
        | inl _ => Event_Stutter
        end
    | ObjMark r f => fun _ => Event_Mark a (Some i) (name_of R (vref (cls r) r)) (field_label T (cls r) f)
    | ObjSet r f v => fun _ =>
        Event_Write a (Some i) (name_of R (vref (cls r) r)) (field_label T (cls r) f) (name_of R v)
    | Enter r f what => fun x =>
        Event_Enter a (Some i) (name_of R (vref (cls r) r)) (field_label T (cls r) f)
          (match x with inr (Some v) => Some (name_of R v) | _ => None end)
    | _ => fun _ => Event_Stutter
    end.

  (** The values the event of `e`, done by the thread `t` after the history `h`, names. *)
  Definition mentions (h : mhistory) (t : tid) (e : mevent) : list val :=
    VTid t ::
    match e with
    | Began _ f arg => match shown f arg with Some (_, vs, _) => vs | None => [] end
    | BeganLabelled _ _ args => args
    | Tracing.Returned _ r => mentioned r
    | Performed o x => op_vals (class_in (h ++ [(t, e)])) o x
    end.

  (** The event of `e`, done by the thread `t` after the history `h`, written with the references `R`. *)
  Definition event_at (R : list (Z * val)) (h : mhistory) (t : tid) (e : mevent) : Event :=
    let a := name_of R (VTid t) in
    let i := around h t in
    match e with
    | Began _ f arg =>
        match shown f arg with
        | Some (m, vs, _) => Event_Invoke a (Some i) (Invocation_mk m (map (name_of R) vs))
        | None => Event_Stutter
        end
    | BeganLabelled _ label args => Event_Invoke a (Some i) (Invocation_mk label (map (name_of R) args))
    | Tracing.Returned c r => Event_Respond a (moment h c) (response R r) []
    | Performed o x => op_said a i (class_in (h ++ [(t, e)])) R o x
    end.

  (** ** The references and the events of a history *)

  (** The references the events of a history give, the history given latest event first. *)
  Fixpoint refs_back (latest_first : mhistory) : list (Z * val) :=
    match latest_first with
    | [] => []
    | (t, e) :: older => extend (refs_back older) (mentions (rev older) t e)
    end.

  (** The references the events of a history give to the values they name. *)
  Definition refs (h : mhistory) : list (Z * val) := refs_back (rev h).

  (** With one more event: the references so far, and one for each value the event names that had none. *)
  Lemma refs_more (h : mhistory) (t : tid) (e : mevent) : refs (h ++ [(t, e)]) = extend (refs h) (mentions h t e).
  Proof. unfold refs. rewrite rev_unit. cbn. rewrite rev_involutive. reflexivity. Qed.

  (** The events of a history written with the references `R`, the history given latest event first. *)
  Fixpoint events_back (R : list (Z * val)) (latest_first : mhistory) : list Event :=
    match latest_first with
    | [] => []
    | (t, e) :: older => events_back R older ++ [event_at R (rev older) t e]
    end.

  (** The events of a history, written with the references `R`. *)
  Definition events_with (R : list (Z * val)) (h : mhistory) : list Event := events_back R (rev h).

  (** The events of a history: each written with the references the whole history gives. *)
  Definition events (h : mhistory) : list Event := events_with (refs h) h.

  Lemma events_more (R : list (Z * val)) (h : mhistory) (t : tid) (e : mevent) :
    events_with R (h ++ [(t, e)]) = events_with R h ++ [event_at R h t e].
  Proof. unfold events_with. rewrite rev_unit. cbn. rewrite rev_involutive. reflexivity. Qed.

  (** A history has one event for each thing it has. *)
  Lemma events_length (R : list (Z * val)) (h : mhistory) : List.length (events_with R h) = List.length h.
  Proof.
    induction h as [| [t e] h IH] using rev_ind; [reflexivity |].
    rewrite events_more, !length_app, IH. reflexivity.
  Qed.

  (** The event at a place is that of what the history has there, after what it has before. *)
  Lemma event_nth (R : list (Z * val)) (h : mhistory) (j : nat) (t : tid) (e : mevent) :
    nth_error h j = Some (t, e) -> nth j (events_with R h) Event_Stutter = event_at R (firstn j h) t e.
  Proof.
    induction h as [| [t' e'] h IH] using rev_ind; intros H; [destruct j; discriminate H |].
    rewrite events_more. destruct (Nat.lt_ge_cases j (List.length h)) as [Lt | Ge].
    - rewrite app_nth1 by (rewrite events_length; exact Lt). rewrite nth_error_app1 in H by exact Lt.
      rewrite firstn_app. replace (j - List.length h)%nat with 0%nat by lia. cbn. rewrite app_nil_r.
      apply IH. exact H.
    - assert (j = List.length h) as ->.
      { assert (j < List.length (h ++ [(t', e')]))%nat as L by (apply nth_error_Some; rewrite H; discriminate).
        rewrite length_app in L. cbn in L. lia. }
      rewrite app_nth2 by (rewrite events_length; lia). rewrite events_length, Nat.sub_diag. cbn.
      rewrite nth_error_app2, Nat.sub_diag in H by lia. injection H as <- <-.
      rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  (** ** In a longer history *)

  (** The class an object was made with stays. *)
  Lemma class_made_more (h more : mhistory) (r : nat) (cls : string) :
    class_made h r = Some cls -> class_made (h ++ more) r = Some cls.
  Proof.
    induction h as [| [t e] h IH]; cbn; [discriminate |]. destruct (makes e) as [[r' c] |]; [| exact IH].
    destruct (Nat.eqb r' r); [auto | exact IH].
  Qed.

  (** The class of an object stays. *)
  Lemma class_of_place_more (h more : mhistory) (r : nat) (cls : string) :
    class_of_place h r = Some cls -> class_of_place (h ++ more) r = Some cls.
  Proof.
    unfold class_of_place. destruct (s_obj σ0 r) as [[c fs] |]; [auto | apply class_made_more].
  Qed.

  (** The place of a call's beginning stays. *)
  Lemma place_of_more (h more : mhistory) (c j k : nat) :
    place_of h c j = Some k -> place_of (h ++ more) c j = Some k.
  Proof.
    revert j. induction h as [| [t e] h IH]; intros j; cbn; [discriminate |].
    destruct (begins e) as [c' |]; [destruct (Nat.eqb c' c); [auto |] |]; apply IH.
  Qed.

End Events.
