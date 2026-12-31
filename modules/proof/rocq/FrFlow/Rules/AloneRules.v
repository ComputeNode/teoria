(** The rules of code run by one thread (`Total.total`): one for each operation of the machine, and for a call.

    A function of the code is the program of its body (`Anf.run`). An operation of it is that operation's
    program, by the rule here of each operation of the machine it is made of (`alone_get`, `alone_set`,
    `alone_new`, …); a call runs the function the code has for it (`alone_method`, `alone_function`, …). The
    state is the machine's: a rule says what an operation needs of it and what it leaves.

    The rules hold whatever the other threads do (`Total.interference`). With no others a call is run in place
    (`alone_call`, in the section `Quiet`). *)

From Stdlib Require Import String List ZArith Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Code.Conforms FrFlow.Code.Outside FrFlow.Code.Reading FrFlow.Code.ReadingFacts.
Require Import FrFlow.Code.ReadingEnums FrFlow.Code.ReadingTactics.
Require FrFlow.Code.Anf FrFlow.Code.Prims.
Require Import FrFlow.Code.Computes.
Require Export FrFlow.Code.Entry.
Require Import FrFlow.Rules.Walk FrFlow.Rules.Total FrFlow.Rules.Among FrFlow.Rules.Functions.
Import ListNotations.

(** The machine's states, with Scala's code and values. *)
Definition state : Type := Machine.state code obj.

(** The heap with one more object, or one object changed. *)
Lemma finite_set_obj (σ : state) r o : finite σ -> finite (set_obj σ r o).
Proof.
  intros [n H]. exists (S (Nat.max n r)). intros r' Hr'. destruct (H r' ltac:(lia)) as (Ht & Ho & He).
  cbn. unfold upd. destruct (Nat.eq_dec r' r); [lia | auto].
Qed.

(** A state with room has a place that holds no object. *)
Lemma finite_room (σ : state) : finite σ -> exists r, s_obj σ r = None.
Proof. intros [n H]. exists n. apply (H n). lia. Qed.

(** An object set at a place: the state holds it there. *)
Lemma set_obj_same (σ : state) r o : s_obj (set_obj σ r o) r = Some o.
Proof. cbn. unfold upd. destruct (Nat.eq_dec r r); [reflexivity | contradiction]. Qed.

(** An object set at a place: the other places hold what they held. *)
Lemma set_obj_other (σ : state) r r' o : r' <> r -> s_obj (set_obj σ r o) r' = s_obj σ r'.
Proof. intros Hne. cbn. unfold upd. destruct (Nat.eq_dec r' r); [contradiction | reflexivity]. Qed.

Section Alone.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  (** The rules of a function's steps and of the machine's operations hold whatever the others do
      (`Total.interference`); `alone` is the thread with the others of the statement, `quiet` the thread with
      none. A call is run in place where there are none (`alone_call`), and apart among others
      (`alone_apart`). *)
  Context {others : interference}.

  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** `total` of the thread running the code's functions, with the others of the statement. *)
  Abbreviation alone := (total (Conforms.run known) t).
  (** `total` of the thread running the code's functions, with no others. *)
  Abbreviation quiet := (total (Conforms.run known) t (others := no_others)).

  (** ** One program after another *)

  (** Two programs one after the other, then a third: the first, then the two others one after the other. *)
  Lemma alone_assoc {A B C} (p : program A) (f : A -> program B) (g : B -> program C) σ (Q : C -> state -> Prop) :
    alone (and_then p (fun a => and_then (f a) g)) σ Q -> alone (and_then (and_then p f) g) σ Q.
  Proof. rewrite and_then_assoc. exact (fun H => H). Qed.

  (** ** The machine's operations on objects *)

  (** A field read. *)
  Lemma alone_get {A} r name cls fields v (k : exn + val -> program A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> writer fields name = None -> field fields name = Some v ->
    alone (k (inr v)) σ Q -> alone (Perform (ObjGet r name) k) σ Q.
  Proof.
    intros Ho Hw Hf H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho, Hw, Hf.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A field read, of an object read while no thread writes it. *)
  Lemma alone_read {A} r name cls fields v (k : exn + val -> program A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> plain fields name = Some v ->
    alone (k (inr v)) σ Q -> alone (Perform (ObjGet r name) k) σ Q.
  Proof. intros Ho Hp. destruct (plain_field _ _ _ Hp). eapply alone_get; eassumption. Qed.

  (** A class's initialisation or a lazy value entered, where it has its value: the value. *)
  Lemma alone_entered {A} r name what cls fields v (k : exn + option val -> program A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = Some v ->
    alone (k (inr (Some v))) σ Q -> alone (Perform (Enter r name what) k) σ Q.
  Proof.
    intros Ho Hf H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho, Hf.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A class's initialisation or a lazy value entered, where it has no value and no thread evaluates it: the
      thread is the one that evaluates it. *)
  Lemma alone_entering {A} r name what cls fields (k : exn + option val -> program A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = None -> holder fields name = None ->
    alone (k (inr None)) (set_obj σ r (cls, with_field fields (entered name) (VTid t))) Q ->
    alone (Perform (Enter r name what) k) σ Q.
  Proof.
    intros Ho Hf Hh H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho, Hf, Hh.
    - eauto.
    - intros x σ' F [-> ->]. split; [apply finite_set_obj; exact F | exact H].
  Qed.

  (** A class's initialisation entered by the thread that runs it: the class is to it as good as initialised
      (JLS 12.4.2). *)
  Lemma alone_reentered {A} r name cls fields (k : exn + option val -> program A) (σ : state)
      (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> field fields name = None -> holder fields name = Some t ->
    alone (k (inr (Some VUnit))) σ Q -> alone (Perform (Enter r name OfClass) k) σ Q.
  Proof.
    intros Ho Hf Hh H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho, Hf, Hh.
    - eauto.
    - intros x σ' F (_ & -> & ->). auto.
  Qed.

  (** A field marked as being written. *)
  Lemma alone_mark {A} r name cls fields (k : exn + unit -> program A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> writer fields name = None ->
    alone (k (inr tt)) (set_obj σ r (cls, with_field fields (writing name) (VTid t))) Q ->
    alone (Perform (ObjMark r name) k) σ Q.
  Proof.
    intros Ho Hw H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho, Hw.
    - eauto.
    - intros x σ' F [-> ->]. split; [apply finite_set_obj; exact F | exact H].
  Qed.

  (** A field written, by the thread that marked it or with no mark. *)
  Lemma alone_set {A} r name (v : val) cls fields (k : exn + unit -> program A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> (writer fields name = Some t \/ writer fields name = None) ->
    alone (k (inr tt)) (set_obj σ r (cls, Machine.written fields name v)) Q ->
    alone (Perform (ObjSet r name v) k) σ Q.
  Proof.
    intros Ho Hw H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho.
    - intros _. destruct Hw as [-> | ->]; [rewrite Nat.eqb_refl |]; eauto.
    - intros x σ' F. destruct Hw as [-> | ->]; [rewrite Nat.eqb_refl |]; intros [-> ->];
        (split; [apply finite_set_obj; exact F | exact H]).
  Qed.

  (** An object made: at any place that held none. *)
  Lemma alone_new {A} cls fields (k : exn + nat -> program A) (σ : state) (Q : A -> state -> Prop) :
    (forall r, s_obj σ r = None -> alone (k (inr r)) (set_obj σ r (cls, fields)) Q) ->
    alone (Perform (ObjNew cls fields) k) σ Q.
  Proof.
    intros H. apply total_perform; [reflexivity | |]; cbn.
    - intros F. destruct (finite_room σ F) as [r Hr]. exists (inr r), (set_obj σ r (cls, fields)), r. auto.
    - intros x σ' F (r & Hr & -> & ->). split; [apply finite_set_obj; exact F | exact (H r Hr)].
  Qed.

  (** A field assigned (`Meaning.set_field`), of an object no thread writes: the heap is as it was but at the
      object, which holds the value in the field and is as it was in the fields apart from it. *)
  Lemma alone_write {A} cls r name (x old : val) fields (k : outcome val -> program A) (σ : state) Q :
    Meaning.volatile T cls name = false -> s_obj σ r = Some (cls, fields) -> plain fields name = Some old ->
    (forall σ' fields', put (s_obj σ) r (cls, fields') (s_obj σ') -> plain fields' name = Some x ->
       (forall m, apart m name = true -> plain fields' m = plain fields m) -> alone (k (Ok VUnit)) σ' Q) ->
    alone (and_then (Prims.set_field T (VObj (Ref cls r)) name x) k) σ Q.
  Proof.
    intros Hv Ho Hp H. destruct (plain_field _ _ _ Hp) as [Hw _].
    unfold Prims.set_field, Meaning.set_field. rewrite Hv. cbn.
    eapply alone_mark; [exact Ho | exact Hw |]. cbn.
    eapply alone_set.
    - cbn. unfold upd. destruct (Nat.eq_dec r r); [reflexivity | contradiction].
    - left. unfold writer. rewrite field_with_same. reflexivity.
    - cbn. apply (H _ (Machine.written (with_field fields (writing name) (VTid t)) name x)).
      + split; cbn; unfold upd.
        * destruct (Nat.eq_dec r r); [reflexivity | contradiction].
        * intros r' Hne. destruct (Nat.eq_dec r' r); [contradiction | reflexivity].
      + apply plain_written_same.
      + intros m Hm. apply plain_written_other. exact Hm.
  Qed.

  (** An object made: at a place that held none, and the heap is otherwise as it was. *)
  Lemma alone_fresh {A} cls fields (k : exn + nat -> program A) (σ : state) (Q : A -> state -> Prop) :
    (forall r σ', s_obj σ r = None -> put (s_obj σ) r (cls, fields) (s_obj σ') -> alone (k (inr r)) σ' Q) ->
    alone (Perform (ObjNew cls fields) k) σ Q.
  Proof.
    intros H. apply alone_new. intros r Hr. apply H; [exact Hr |]. split; cbn; unfold upd.
    - destruct (Nat.eq_dec r r); [reflexivity | contradiction].
    - intros r' Hne. destruct (Nat.eq_dec r' r); [contradiction | reflexivity].
  Qed.

  (** An object's class. *)
  Lemma alone_class {A} r cls fields (k : exn + string -> program A) (σ : state) (Q : A -> state -> Prop) :
    s_obj σ r = Some (cls, fields) -> alone (k (inr cls)) σ Q -> alone (Perform (ObjClass r) k) σ Q.
  Proof.
    intros Ho H. apply total_perform; [reflexivity | |]; cbn; rewrite Ho.
    - eauto.
    - intros x σ' F [-> ->]. auto.
  Qed.

  (** A call of the library that only computes, with what it gives: the code goes on with that value. *)
  Lemma alone_computes {A} (call : program (outcome val)) (value : val) (rest : outcome val -> program A) σ
      (Q : A -> state -> Prop) :
    call = ok value -> alone (rest (Ok value)) σ Q -> alone (and_then call rest) σ Q.
  Proof. intros -> H. exact H. Qed.

  (** A call among others that is no step: run in place. *)
  Lemma alone_inplace {A} (c : code) arg (k : Machine.res code obj -> program A) σ (Q : A -> state -> Prop) :
    steps c = false -> alone (and_then (Conforms.run known c arg) k) σ Q -> alone (Call c arg k) σ Q.
  Proof. apply total_inplace. Qed.

  (** A step among others: the others move first, as relied on; the call is run apart, with none, from the
      state they leave, which has room; what it leaves is as guaranteed, and the program goes on. *)
  Lemma alone_apart {A} (c : code) arg (k : Machine.res code obj -> program A) σ (Q : A -> state -> Prop) :
    steps c = true ->
    (forall σ1, finite σ -> rely σ σ1 ->
       finite σ1 /\
       quiet (Conforms.run known c arg) σ1 (fun r σ2 => guarantee σ σ1 σ2 /\ alone (k r) σ2 Q)) ->
    alone (Call c arg k) σ Q.
  Proof. apply total_apart. Qed.

  (** ** A function of the code, begun *)

  Variable u : Anf.functions.
  Hypothesis coded : bodies known = Anf.bodies T u.

  (** A method called on an object or on a module: its function, from its first step. *)
  Lemma alone_method (s : sym) (on : val) (args : list val) cls d b (σ : state) Q :
    class_of_object on = Some cls -> Meaning.captured on = ok [] ->
    match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    alone (and_then (Anf.enter T (Some on) [] args b) (left (key (def_sym d)))) σ Q ->
    alone (Conforms.run known (Method s) (VList (on :: args))) σ Q.
  Proof.
    intros Hcls Hcap Hon Himpl Hfn H.
    rewrite (enter_method T known u coded s on args cls d b Hcls Hcap Hon Himpl Hfn). exact H.
  Qed.

  (** A method called by the name of one it overrides (a trait's member, called on an object of a class that
      has it): the function the object's class has for it is run, as when it is called by its own name. *)
  Lemma alone_overridden (s s' : sym) (on : val) (args : list val) cls d b (σ : state) Q :
    alone (Conforms.run known (Method s') (VList (on :: args))) σ Q ->
    class_of_object on = Some cls -> match on with VCode _ => False | _ => True end ->
    impl T cls s = Some d -> impl T cls s' = Some d -> Anf.fn_method u (def_sym d) = Some b ->
    alone (Conforms.run known (Method s) (VList (on :: args))) σ Q.
  Proof.
    intros H Hcls Hon Hs Hs' Hfn.
    rewrite (enter_overridden T known u coded s s' on args cls d b Hcls Hon Hs Hs' Hfn). exact H.
  Qed.

  (** A value of an object's class called as a member: the field read. *)
  Lemma alone_value (s : sym) cls r name fields v (σ : state) Q :
    Anf.member T u s (VObj (Ref cls r)) [] = leave "" (Meaning.get_field (VObj (Ref cls r)) name) ->
    s_obj σ r = Some (cls, fields) -> plain fields name = Some v -> Q (inr v) σ ->
    alone (Conforms.run known (Method s) (VList [VObj (Ref cls r)])) σ Q.
  Proof.
    intros Hm Ho Hp HQ. rewrite (enter_value T known u coded s cls r name Hm).
    unfold leave, Meaning.get_field, perform. cbn [and_then].
    eapply alone_read; [exact Ho | exact Hp |]. apply total_done. exact HQ.
  Qed.

  (** A function value called. *)
  Lemma alone_function (d : tree) (sc : scope) g (args : list val) s b (σ : state) Q :
    body_of d = Some (Ident s) -> Anf.fn_lambda u s = Some b ->
    alone (and_then (Anf.enter T None sc args b) (left (key (def_sym d)))) σ Q ->
    alone (Conforms.run known (Fn d sc g) (VList args)) σ Q.
  Proof. intros Hbody Hfn H. rewrite (enter_function T known u coded d sc g args s b Hbody Hfn). exact H. Qed.

  (** A class's initialiser, run on an object just made. *)
  Lemma alone_init (cls : string) (this : val) (args : list val) b (σ : state) Q :
    Anf.fn_init u cls = Some b -> Meaning.captured this = ok [] ->
    alone (and_then (Anf.enter T (Some this) [] args b) (left "")) σ Q ->
    alone (Conforms.run known (Init cls) (VList (this :: args))) σ Q.
  Proof. intros Hfn Hcap H. rewrite (enter_init T known u coded cls this args b Hfn Hcap). exact H. Qed.

  (** A class's initialiser, run on an object of a class written inside a method: among the variables the object
      was made among. *)
  Lemma alone_init_among (cls c : string) (r : nat) fields (sc : val) (args : list val) b (σ : state) Q :
    Anf.fn_init u cls = Some b -> Meaning.is_local c = true ->
    s_obj σ r = Some (c, fields) -> plain fields scope_field = Some sc ->
    alone (and_then (Anf.enter T (Some (VObj (Ref c r))) (val_scope sc) args b) (left "")) σ Q ->
    alone (Conforms.run known (Init cls) (VList (VObj (Ref c r) :: args))) σ Q.
  Proof.
    intros Hfn Hloc Ho Hp H.
    replace (Conforms.run known (Init cls) (VList (VObj (Ref c r) :: args)))
      with (leave "" (Anf.on_object T (VObj (Ref c r)) args b))
      by (symmetry; exact (enter_init_on T known u coded cls (VObj (Ref c r)) args b Hfn)).
    unfold Anf.on_object, Prims.captured, Meaning.captured. rewrite Hloc.
    unfold left, leave, and_then_value, perform, ok in *; cbn [and_then] in *.
    eapply alone_read; [exact Ho | exact Hp |]. cbn [and_then]. exact H.
  Qed.

  (** An argument passed by name, run. *)
  Lemma alone_thunk (s : sym) (sc : scope) (arg : val) b (σ : state) Q :
    Anf.fn_thunk u s = Some b ->
    alone (and_then (Anf.enter T None sc [] b) (left "")) σ Q ->
    alone (Conforms.run known (Thunk (Ident s) sc) arg) σ Q.
  Proof. intros Hfn H. rewrite (enter_thunk T known u coded s sc arg b Hfn). exact H. Qed.

End Alone.

(** ** With no others

    A call is run in place; two values are compared by what their comparison yields. *)

Section Quiet.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** `total` of the thread running the code's functions, with no others. *)
  Abbreviation quiet := (total (Conforms.run known) t (others := no_others)).

  (** A call: the function the code has for it. *)
  Lemma alone_call {A} (c : code) arg (k : Machine.res code obj -> program A) σ (Q : A -> state -> Prop) :
    quiet (and_then (Conforms.run known c arg) k) σ Q -> quiet (Call c arg k) σ Q.
  Proof. apply total_call. Qed.

  (** Two objects of a class of the code compared, where they are not the same object: by the class's
      `equals`. *)
  Lemma alone_equals (c : string) (r1 r2 : nat) (d : tree) (σ : state) (R : bool -> state -> Prop) :
    Nat.eqb r1 r2 = false -> named T c "equals" = Some d ->
    quiet (Conforms.run known (Method (def_sym d)) (VList [VObj (Ref c r1); VObj (Ref c r2)])) σ
      (fun r σ' => exists b, r = inr (VBool b) /\ R b σ') ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c r2))) σ R.
  Proof.
    intros Hne Hd H. unfold equal, same_place. rewrite Hne, Hd. cbn [andb]. unfold by_equals.
    apply yields_then, total_call, total_then. eapply total_wand; [exact H |].
    intros r σ' (b & -> & Hb). apply total_done. apply yields_done. exact Hb.
  Qed.

  (** An object of a class of the code compared with one of another class: by its class's `equals`. *)
  Lemma alone_equals_other (c c' : string) (r1 r2 : nat) (d : tree) (σ : state) (R : bool -> state -> Prop) :
    String.eqb c c' = false -> named T c "equals" = Some d ->
    quiet (Conforms.run known (Method (def_sym d)) (VList [VObj (Ref c r1); VObj (Ref c' r2)])) σ
      (fun r σ' => exists b, r = inr (VBool b) /\ R b σ') ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c' r2))) σ R.
  Proof.
    intros Hne Hd H. unfold equal. rewrite Hne, Hd, Bool.andb_false_r. unfold by_equals.
    apply yields_then, total_call, total_then. eapply total_wand; [exact H |].
    intros r σ' (b & -> & Hb). apply total_done. apply yields_done. exact Hb.
  Qed.

  (** An object compared with itself. *)
  Lemma yields_equal_same (c : string) (r : nat) (σ : state) (R : bool -> state -> Prop) :
    R true σ -> yields (Conforms.run known) t (equal T (VObj (Ref c r)) (VObj (Ref c r))) σ R.
  Proof.
    intros H. unfold equal, same_place. rewrite Nat.eqb_refl, String.eqb_refl. apply yields_done. exact H.
  Qed.

  (** Two objects compared, the first of a class with no `equals` of its own: whether they are one object. *)
  Lemma yields_equal_identity (c c' : string) (r1 r2 : nat) (σ : state) (R : bool -> state -> Prop) :
    named T c "equals" = None -> R (Nat.eqb r1 r2 && String.eqb c c') σ ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c' r2))) σ R.
  Proof.
    intros Hd H. unfold equal, same_place.
    destruct (Nat.eqb r1 r2 && String.eqb c c') eqn:E; [apply yields_done; exact H |].
    rewrite Hd. cbn [same_val]. unfold same_place. rewrite E, Hd. apply yields_done. exact H.
  Qed.

  (** Two options compared, each of an object of a class with its own `equals`: as the two objects compare. *)
  Lemma yields_equal_some (c : string) (r1 r2 : nat) d (σ : state) (R : bool -> state -> Prop) :
    named T c "equals" = Some d ->
    yields (Conforms.run known) t (equal T (VObj (Ref c r1)) (VObj (Ref c r2))) σ R ->
    yields (Conforms.run known) t
      (equal T (LibraryData.some (VObj (Ref c r1))) (LibraryData.some (VObj (Ref c r2)))) σ R.
  Proof.
    intros Hd H. unfold equal in H. unfold equal, LibraryData.some, vdata.
    cbn [same_val deep_equal unordered orb String.eqb Ascii.eqb Bool.eqb LibraryData.c_some] in *.
    rewrite String.eqb_refl, Hd in *. destruct (same_place r1 r2); cbn [andb] in *; [exact H |].
    apply yields_then. eapply yields_wand; [exact H |]. intros [|] σ' HR; apply yields_done; exact HR.
  Qed.

  (** Two values compared (`==`, `!=`): what their comparison yields, then what follows. *)
  Lemma alone_eq {A} (a b : val) (k : outcome val -> program A) (σ : state) (Q : A -> state -> Prop) :
    yields (Conforms.run known) t (equal T a b) σ (fun r σ' => quiet (k (Ok (VBool r))) σ' Q) ->
    quiet (and_then (Prims.eq_ T a b) k) σ Q.
  Proof.
    intros H. apply total_after. unfold Prims.eq_, Prims.truth. apply yields_then.
    eapply yields_wand; [exact H |]. intros r σ' Hr. apply yields_done. exact Hr.
  Qed.

  (** Two values compared for difference (`!=`): the opposite of what their comparison yields, then what
      follows. *)
  Lemma alone_ne {A} (a b : val) (k : outcome val -> program A) (σ : state) (Q : A -> state -> Prop) :
    yields (Conforms.run known) t (equal T a b) σ (fun r σ' => quiet (k (Ok (VBool (negb r)))) σ' Q) ->
    quiet (and_then (Prims.ne_ T a b) k) σ Q.
  Proof.
    intros H. apply total_after. unfold Prims.ne_, Prims.truth. apply yields_then, yields_then.
    eapply yields_wand; [exact H |]. intros r σ' Hr. apply yields_done, yields_done. exact Hr.
  Qed.

  Variable u : Anf.functions.
  Hypothesis coded : bodies known = Anf.bodies T u.

  (** A member without parameters called, by a name the code read does not settle, on an object whose class
      holds it as a value: the value is read. *)
  Lemma alone_val {A} owner name sig cls r targs (k : outcome val -> program A) x flags ty rhs c fields v (σ : state)
      (Q : A -> state -> Prop) :
    impl T cls (Member owner name sig) = None -> named T cls name = Some (ValDef x flags ty rhs) ->
    flagged "Module" flags = false -> flagged "Lazy" flags = false ->
    s_obj σ r = Some (c, fields) -> plain fields name = Some v ->
    quiet (k (Ok v)) σ Q ->
    quiet (and_then (Prims.call_override T (Member owner name sig) (VObj (Ref cls r)) targs []) k) σ Q.
  Proof.
    intros Himpl Hnamed Hmodule Hlazy Ho Hp H.
    unfold Prims.call_override, Meaning.implemented, Prims.val_member. rewrite Himpl, Hnamed, Hmodule.
    cbn [negb]. unfold Prims.call_method, Meaning.call_method, invoke. cbn [and_then].
    apply alone_call, total_then.
    match goal with |- total _ _ ?p _ _ =>
      replace p with (Anf.member T u (Member owner name sig) (VObj (Ref cls r)) [])
        by (unfold Conforms.run; rewrite coded; reflexivity)
    end.
    assert (class_of_object (VObj (Ref cls r)) = Some cls) as Hcls by reflexivity.
    unfold Anf.member. rewrite Hcls, Himpl. lazy zeta beta iota. rewrite Hnamed.
    assert (quiet (leave "" (Meaning.get_field (VObj (Ref cls r)) name)) σ
      (fun res σ' => quiet (and_then (match res with inl e => Done (Threw e) | inr w => Done (Ok w) end) k) σ' Q))
      as Hread.
    { unfold leave, Meaning.get_field, perform. cbn [and_then]. eapply alone_read; [exact Ho | exact Hp |].
      cbn [and_then]. apply total_done. cbn [and_then]. exact H. }
    destruct rhs; [rewrite Hlazy |]; exact Hread.
  Qed.

  (** A member called on an object from outside the code, whose class has no definition of it: the call is the
      definition from outside, one operation on the object and the arguments (`Anf.outside_member`). *)
  Lemma alone_outside_member {A} owner name sig cls r (args : list val) (k : Machine.res code obj -> program A)
      (σ : state) (Q : A -> state -> Prop) :
    impl T cls (Member owner name sig) = None ->
    match named T cls name with Some (ValDef _ _ _ _) => False | _ => True end ->
    quiet (Perform (ExtCall 0 (label owner name sig) (VObj (Ref cls r) :: args)) k) σ Q ->
    quiet (Call (Method (Member owner name sig)) (VList (VObj (Ref cls r) :: args)) k) σ Q.
  Proof.
    intros Himpl Hnamed H. apply alone_call.
    match goal with |- total _ _ (and_then ?p _) _ _ =>
      replace p with (Anf.member T u (Member owner name sig) (VObj (Ref cls r)) args)
        by (unfold Conforms.run; rewrite coded; reflexivity)
    end.
    assert (class_of_object (VObj (Ref cls r)) = Some cls) as Hcls by reflexivity.
    unfold Anf.member. rewrite Hcls, Himpl. lazy zeta beta iota.
    assert (and_then (Anf.outside_member (Member owner name sig) (VObj (Ref cls r)) args) k
            = Perform (ExtCall 0 (label owner name sig) (VObj (Ref cls r) :: args)) k) as E.
    { unfold Anf.outside_member, leave, perform. cbn [and_then]. f_equal.
      apply FunctionalExtensionality.functional_extensionality. intros [e | v]; reflexivity. }
    destruct (named T cls name) as [d |]; [destruct d |]; try contradiction; rewrite E; exact H.
  Qed.

End Quiet.
