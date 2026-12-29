(** The rules of a list's methods that are given a function, as the code calls them (`Total.total`).

    The code calls a method of the library by its name (`Prims.call_extern`); what the call runs is the
    library's program for it (each rule's first premise, computed where the rule is used). Each rule here says
    what such a call
    gives where the function it is given gives, of each element, what a function on values gives: the list's
    own function of that one. What holds of the state before (`I`) holds after, where each call keeps it. *)

From Stdlib Require Import String List.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Library.
Require Import FrFlow.Code.Conforms.
Require FrFlow.Code.Prims.
Require Import FrFlow.Rules.Total FrFlow.Rules.Functions.
Import ListNotations.
Open Scope string_scope.

Section Collections.

  Variable T : table.
  Variable known : classes.
  Variable t : tid.
  (** What runs for a call of a definition from outside the code. *)
  Context {lib : library}.

  (** The machine's states, with Scala's code and values. *)
  Abbreviation state := (Machine.state code obj).
  (** The machine's programs, with Scala's code and values. *)
  Abbreviation program := (Machine.program code obj).
  (** `total` of the thread running the code's functions. *)
  Abbreviation alone := (total (Conforms.run known) t).

  Variable I : state -> Prop.

  (** The function `c` gives, of each of `xs`, the truth value `f` gives, and keeps `I`. *)
  Definition tested (c : code) (f : val -> bool) (xs : list val) : Prop :=
    forall x σ, In x xs -> I σ ->
      alone (Conforms.run known c (VList [x])) σ (fun r σ' => exists b, r = inr (VBool b) /\ b = f x /\ I σ').

  (** The function `c` gives, of each of `xs`, the value `g` gives, and keeps `I`. *)
  Definition mapped (c : code) (g : val -> val) (xs : list val) : Prop :=
    forall x σ, In x xs -> I σ ->
      alone (Conforms.run known c (VList [x])) σ (fun r σ' => r = inr (g x) /\ I σ').

  (** A function that is `tested`, called on an element for a truth value, yields what `f` gives of the
      element, and keeps `I`. *)
  Lemma tested_yields c f xs x σ :
    tested c f xs -> In x xs -> I σ ->
    yields (Conforms.run known) t (r <~ apply_fn (VCode c) [x] ;; truth r) σ (fun b σ' => b = f x /\ I σ').
  Proof. intros H Hin HI. apply yields_test. eapply total_wand; [exact (H x σ Hin HI) |]. cbn. eauto. Qed.

  (** A function that is `mapped`, called on an element, yields what `g` gives of the element, and keeps `I`. *)
  Lemma mapped_yields c g xs x σ :
    mapped c g xs -> In x xs -> I σ ->
    yields (Conforms.run known) t (apply_fn (VCode c) [x]) σ (fun y σ' => y = g x /\ I σ').
  Proof.
    intros H Hin HI. apply yields_call. eapply total_wand; [exact (H x σ Hin HI) |].
    intros r σ' [-> HI']. eauto.
  Qed.

  Variables (A : Type) (s : sym) (targs : list ty) (xs : list val) (c : code) (k : outcome val -> program A).

  (** `find`: the first element of which the function gives true, as an option. *)
  Lemma alone_find (f : val -> bool) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [VCode c] =
      (y <~ first (fun x => r <~ apply_fn (VCode c) [x] ;; truth r) xs ;;
       ok (match y with Some x => some x | None => none end)) ->
    I σ -> tested c f xs ->
    (forall σ', I σ' -> alone (k (Ok (match find f xs with Some x => some x | None => none end))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [VCode c]) k) σ Q.
  Proof.
    intros -> HI Hc Hk. apply total_after, yields_then.
    eapply yields_wand; [apply (yields_first _ _ I _ f); [exact HI |]; intros; apply (tested_yields c f xs); auto |].
    intros y σ' [-> HI']. apply yields_done. auto.
  Qed.

  (** `filter`: the elements of which the function gives true, in order. *)
  Lemma alone_filter (f : val -> bool) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [VCode c] =
      (ys <~ keep (fun x => r <~ apply_fn (VCode c) [x] ;; truth r) xs ;; ok (VList ys)) ->
    I σ -> tested c f xs ->
    (forall σ', I σ' -> alone (k (Ok (VList (filter f xs)))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [VCode c]) k) σ Q.
  Proof.
    intros -> HI Hc Hk. apply total_after, yields_then.
    eapply yields_wand; [apply (yields_keep _ _ I _ f); [exact HI |]; intros; apply (tested_yields c f xs); auto |].
    intros y σ' [-> HI']. apply yields_done. auto.
  Qed.

  (** `exists`: whether the function gives true of some element. *)
  Lemma alone_exists (f : val -> bool) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [VCode c] =
      (b <~ any (fun x => r <~ apply_fn (VCode c) [x] ;; truth r) xs ;; ok (VBool b)) ->
    I σ -> tested c f xs ->
    (forall σ', I σ' -> alone (k (Ok (VBool (existsb f xs)))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [VCode c]) k) σ Q.
  Proof.
    intros -> HI Hc Hk. apply total_after, yields_then.
    eapply yields_wand; [apply (yields_any _ _ I _ f); [exact HI |]; intros; apply (tested_yields c f xs); auto |].
    intros y σ' [-> HI']. apply yields_done. auto.
  Qed.

  (** `contains`: whether an element is the value given, as the code's own equality tells each (`p`). *)
  Lemma alone_contains p (x : val) (f : val -> bool) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [x] = (b <~ any p xs ;; ok (VBool b)) ->
    I σ ->
    (forall y σ1, In y xs -> I σ1 -> yields (Conforms.run known) t (p y) σ1 (fun b σ2 => b = f y /\ I σ2)) ->
    (forall σ', I σ' -> alone (k (Ok (VBool (existsb f xs)))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [x]) k) σ Q.
  Proof.
    intros -> HI Hp Hk. apply total_after, yields_then.
    eapply yields_wand; [apply (yields_any _ _ I _ f); [exact HI | exact Hp] |].
    intros y σ' [-> HI']. apply yields_done. auto.
  Qed.

  (** `map`: what the function gives of each element, in order. *)
  Lemma alone_map (g : val -> val) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [VCode c] =
      (ys <~ each (fun x => apply_fn (VCode c) [x]) xs ;; ok (VList ys)) ->
    I σ -> mapped c g xs ->
    (forall σ', I σ' -> alone (k (Ok (VList (map g xs)))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [VCode c]) k) σ Q.
  Proof.
    intros -> HI Hc Hk. apply total_after, yields_then.
    eapply yields_wand; [apply (yields_each _ _ I _ g); [exact HI |]; intros; apply (mapped_yields c g xs); auto |].
    intros y σ' [-> HI']. apply yields_done. auto.
  Qed.

  (** A fold: what is carried through the list meets `J` at each element. *)
  Lemma alone_fold (g : val -> val -> val) (J : val -> Prop) (z : val) σ (Q : A -> state -> Prop) :
    Prims.call_extern T s (VList xs) targs [z; VCode c] = fold (fun acc x => apply_fn (VCode c) [acc; x]) z xs ->
    I σ -> J z ->
    (forall acc x σ1, In x xs -> J acc -> I σ1 ->
       alone (Conforms.run known c (VList [acc; x])) σ1 (fun r σ2 => r = inr (g acc x) /\ J (g acc x) /\ I σ2)) ->
    (forall σ', I σ' -> J (fold_left g xs z) -> alone (k (Ok (fold_left g xs z))) σ' Q) ->
    alone (and_then (Prims.call_extern T s (VList xs) targs [z; VCode c]) k) σ Q.
  Proof.
    intros -> HI HJ Hc Hk. apply total_after.
    eapply yields_wand; [apply (yields_fold _ _ I _ g J); [exact HI | exact HJ |] |].
    - intros acc x σ1 Hin Hacc HI1. apply yields_call. eapply total_wand; [exact (Hc acc x σ1 Hin Hacc HI1) |].
      intros r σ2 (-> & HJ2 & HI2). eauto.
    - intros y σ' (-> & HJ' & HI'). auto.
  Qed.

End Collections.
