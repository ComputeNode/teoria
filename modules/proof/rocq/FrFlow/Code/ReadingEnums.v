(** The cases of an enum that hold nothing, read (`r_cases`), and a heap in which they are made (`cased_start`).

    A case of an enum that holds nothing is one object, made when the enum's module is initialised. `r_cases`
    reads such an object as the case it is, one of the names (`one_of`). `cased_start` gives a heap in which
    the cases of given enums are made: the heap a run of the code starts from. *)

From Stdlib Require Import String List ZArith Lia Bool Classical ClassicalDescription PropExtensionality.
Require Import FrFlow.Jvm.Machine FrFlow.Scala.Value FrFlow.Scala.Library.
Require Import FrFlow.Code.Reading FrFlow.Code.ReadingFacts.
Import ListNotations.
Open Scope string_scope.
Open Scope bool_scope.

(** ** The cases of an enum that hold nothing, read *)

(** One of the cases named. *)
Fixpoint one_of (names : list string) : Type :=
  match names with [] => Empty_set | _ :: rest => (unit + one_of rest)%type end.

(** The name of the case. *)
Fixpoint case_name (names : list string) : one_of names -> string :=
  match names with
  | [] => fun x => match x with end
  | n :: rest => fun x => match x with inl _ => n | inr y => case_name rest y end
  end.

(** The name of a case is one of the names. *)
Lemma case_name_in names (x : one_of names) : In (case_name names x) names.
Proof. induction names as [| n rest IH]; [destruct x |]. destruct x as [u | y]; cbn; auto. Qed.

Section Cases.
  Variable e : enum.
  Hypothesis ok : distinct (e_names e) = true.

  (** A field holds the object of the cases' class at `r`. *)
  Definition holds_at (ms : list (string * val)) (n : string) (r : nat) : bool :=
    match plain ms n with
    | Some (VObj (Ref c r')) => String.eqb c (e_class e) && Nat.eqb r' r
    | _ => false
    end.

  (** `holds_at` is true exactly where the field holds the object of the cases' class at `r`, and no thread
      writes it. *)
  Lemma holds_at_true ms n r : holds_at ms n r = true <-> plain ms n = Some (VObj (Ref (e_class e) r)).
  Proof.
    unfold holds_at. split; intros H.
    - read_cases H. apply andb_prop in H as [Hc Hr]. apply String.eqb_eq in Hc. apply Nat.eqb_eq in Hr.
      subst. reflexivity.
    - rewrite H, String.eqb_refl, Nat.eqb_refl. reflexivity.
  Qed.

  (** The case whose field holds the object at `r`: the first of the names. *)
  Fixpoint which (names : list string) (ms : list (string * val)) (r : nat) : option (one_of names) :=
    match names with
    | [] => None
    | n :: rest => if holds_at ms n r then Some (inl tt) else option_map inr (which rest ms r)
    end.

  (** The field of the case `which` gives holds the object at `r`. *)
  Lemma which_held names ms r (x : one_of names) :
    which names ms r = Some x -> plain ms (case_name names x) = Some (VObj (Ref (e_class e) r)).
  Proof.
    induction names as [| n rest IH]; [destruct x |]. cbn. destruct (holds_at ms n r) eqn:E.
    - intros H. injection H as <-. apply holds_at_true. exact E.
    - destruct (which rest ms r) as [y |]; [| discriminate]. intros H. injection H as <-. exact (IH y eq_refl).
  Qed.

  (** Where the field of each name holds an object of the cases' class, a different one for each, every case
      has its field hold an object that `which` gives the case of. *)
  Lemma which_made (ms : list (string * val)) names :
    distinct names = true ->
    (forall n, In n names -> exists r, plain ms n = Some (VObj (Ref (e_class e) r))) ->
    (forall n n' v, In n names -> In n' names -> plain ms n = Some v -> plain ms n' = Some v -> n = n') ->
    forall x : one_of names,
      exists r, plain ms (case_name names x) = Some (VObj (Ref (e_class e) r)) /\ which names ms r = Some x.
  Proof.
    induction names as [| n rest IH]; intros Hd Hn Ha x; [destruct x |].
    cbn in Hd. apply andb_prop in Hd as [Hfresh Hd]. destruct x as [[] | y].
    - destruct (Hn n (or_introl eq_refl)) as (r & Hp). exists r. split; [exact Hp |]. cbn.
      rewrite (proj2 (holds_at_true ms n r) Hp). reflexivity.
    - destruct (IH Hd (fun m Hm => Hn m (or_intror Hm))
        (fun a b v Ha' Hb' => Ha a b v (or_intror Ha') (or_intror Hb')) y) as (r & Hp & Hw).
      exists r. split; [exact Hp |]. cbn. destruct (holds_at ms n r) eqn:Eh; [| rewrite Hw; reflexivity].
      apply holds_at_true in Eh. pose proof (case_name_in rest y) as Hin.
      pose proof (Ha n (case_name rest y) _ (or_introl eq_refl) (or_intror Hin) Eh Hp) as En.
      apply Bool.negb_true_iff in Hfresh. assert (existsb (String.eqb n) rest = true) as Hc; [| congruence].
      apply existsb_exists. exists (case_name rest y). split; [exact Hin | apply String.eqb_eq; exact En].
  Qed.

  (** A case is read of the object the enum's module holds in the field of the case's name. *)
  Definition read_case (h : heap) (v : val) : option (one_of (e_names e)) :=
    match v with
    | VObj (Ref c r) =>
        match h (e_place e) with
        | Some (m, ms) =>
            if String.eqb c (e_class e) && String.eqb m (e_module e) then which (e_names e) ms r else None
        | None => None
        end
    | _ => None
    end.

  (** Read case, inverted: a value read as a case is an object of the cases' class, the one `which` gives the
      case of in the fields of the enum's module. *)
  Lemma read_case_inv h v x :
    read_case h v = Some x ->
    exists r ms, v = VObj (Ref (e_class e) r) /\ h (e_place e) = Some (e_module e, ms) /\
      which (e_names e) ms r = Some x.
  Proof.
    unfold read_case. intros H. read_cases H.
    match goal with Ec : (_ && _) = true |- _ =>
      apply andb_prop in Ec as [E1 E2]; apply String.eqb_eq in E1, E2; subst end.
    eauto.
  Qed.

  (** An object of the cases' class is read as the case `which` gives of it in the fields of the enum's module. *)
  Lemma read_case_of h r ms x :
    h (e_place e) = Some (e_module e, ms) -> which (e_names e) ms r = Some x ->
    read_case h (VObj (Ref (e_class e) r)) = Some x.
  Proof. unfold read_case. intros -> H. rewrite !String.eqb_refl. exact H. Qed.

  (** A case is read the same while the objects of the module's class are as they were. *)
  Lemma case_kept h h' v x : read_case h v = Some x -> agree [e_module e] h h' -> read_case h' v = Some x.
  Proof.
    intros H Ha. apply read_case_inv in H as (r & ms & -> & Hm & Hw).
    apply (read_case_of h' r ms); [apply (Ha _ _ _ Hm); left; reflexivity | exact Hw].
  Qed.

  (** Every case is read of some object, in a heap with room where the enum's cases are made. *)
  Lemma case_made h x : room h -> cased [e] h -> exists h' v, extends h h' /\ room h' /\ read_case h' v = Some x.
  Proof.
    intros Hr Hc. destruct (Hc e (or_introl eq_refl)) as (ms & Hm & _ & Hn & Ha).
    assert (forall n, In n (e_names e) -> exists r, plain ms n = Some (VObj (Ref (e_class e) r))) as Hn'.
    { intros n Hin. destruct (Hn n Hin) as (r & fs & Hp & _). eauto. }
    destruct (which_made ms (e_names e) ok Hn' Ha x) as (r & _ & Hw).
    exists h, (VObj (Ref (e_class e) r)). repeat split; auto using extends_refl.
    exact (read_case_of h r ms x Hm Hw).
  Qed.

  (** Reading of an enum's cases that hold nothing: each read of the object the module holds in its field. *)
  Definition r_cases : reading (one_of (e_names e)) :=
    Reading _ read_case [e_module e] [e] case_kept case_made.

  (** A value read as a case is the object the module holds in the case's field. *)
  Lemma read_cases_inv h v x :
    read r_cases h v = Some x ->
    exists r ms, v = VObj (Ref (e_class e) r) /\ h (e_place e) = Some (e_module e, ms) /\
      plain ms (case_name (e_names e) x) = Some v.
  Proof.
    intros H. apply read_case_inv in H as (r & ms & -> & Hm & Hw). exists r, ms.
    repeat split; auto. exact (which_held _ _ _ _ Hw).
  Qed.

  (** No object of another class is read as a case. *)
  Lemma cases_object_disjoint {X} cls (fs : fields X) okf :
    String.eqb (e_class e) cls = false -> disjoint r_cases (r_object cls fs okf).
  Proof.
    intros Hne h v a b Ha Hb. apply read_case_inv in Ha as (r & ms & -> & _).
    apply read_object_inv in Hb as (r' & vs & E & _). injection E as E _.
    rewrite E, String.eqb_refl in Hne. discriminate.
  Qed.
End Cases.

(** ** A heap in which the cases of given enums are made *)

(** Enum equality, decided: two enums are the same or they are not. *)
Lemma enum_eq_dec (e e' : enum) : {e = e'} + {e <> e'}.
Proof. decide equality; auto using Nat.eq_dec, string_dec, list_eq_dec. Defined.

(** The names of an enum's cases are those of fields, and none is where a class keeps that it is initialised. *)
Definition enum_ok (e : enum) : bool := clean ("<init>" :: e_names e).

(** Each enum is well formed, and no two of them have their module at the same place. *)
Definition enums_ok (es : list enum) : bool :=
  forallb (fun e => enum_ok e && forallb (fun e' =>
    negb (Nat.eqb (e_place e) (e_place e')) || (if enum_eq_dec e e' then true else false)) es) es.

(** Two lists of one length, paired item by item: the first parts of the pairs are the first list. *)
Lemma combine_fst {A B} (xs : list A) (ys : list B) : length xs = length ys -> map fst (combine xs ys) = xs.
Proof.
  revert ys. induction xs as [| x xs IH]; intros [| y ys] H; cbn in *; try discriminate; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

(** What a function gives of `k` numbers in a row is `k` values. *)
Lemma numbered_length {B} (f : nat -> B) s k : length (map f (seq s k)) = k.
Proof. revert s. induction k as [| k IH]; intros s; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** A list's items paired with what a function gives of the numbers from `s` on: the item at `j` is paired with
    what it gives of `s + j`. *)
Lemma numbered_in {A B} (xs : list A) (f : nat -> B) s j x :
  nth_error xs j = Some x -> In (x, f (s + j)) (combine xs (map f (seq s (length xs)))).
Proof.
  revert s j. induction xs as [| y xs IH]; intros s [| j] H; cbn in *; try discriminate.
  - injection H as ->. rewrite Nat.add_0_r. auto.
  - right. rewrite Nat.add_succ_r. exact (IH (S s) j H).
Qed.

(** The cases of one enum made, in a heap that has nothing at its module's place: the module's object there,
    and an object for each case past the heap's bound. *)
Lemma cases_start e h n :
  enum_ok e = true -> (forall r, n <= r -> h r = None) -> e_place e < n -> h (e_place e) = None ->
  exists h' n', extends h h' /\ (forall r, n' <= r -> h' r = None) /\ n <= n' /\ cases_made e h' /\
    (forall r, r < n -> r <> e_place e -> h' r = h r).
Proof.
  intros Hok Hn Hp Hfree.
  pose (k := length (e_names e)).
  pose (fs := ("<init>", VUnit : val) ::
    combine (e_names e) (map (fun j => VObj (Ref (e_class e) (n + j)) : val) (seq 0 k))).
  pose (h' := fun r => if Nat.eqb r (e_place e) then Some (e_module e, fs)
    else if Nat.leb n r && Nat.ltb r (n + k) then Some (e_class e, @nil (string * val)) else h r).
  assert (forall name, In name (e_names e) ->
    exists j, j < k /\ nth_error (e_names e) j = Some name /\
      plain fs name = Some (VObj (Ref (e_class e) (n + j)))) as Hheld.
  { intros name Hin. destruct (In_nth_error _ _ Hin) as [j Hj]. exists j.
    split; [apply nth_error_Some; congruence |]. split; [exact Hj |].
    apply clean_plain.
    - unfold fs. cbn [map fst]. rewrite combine_fst by (rewrite numbered_length; reflexivity). exact Hok.
    - right. exact (numbered_in (e_names e) (fun j => VObj (Ref (e_class e) (n + j))) 0 j name Hj). }
  exists h', (n + k). split; [| split; [| split; [lia | split]]].
  - intros r o Ho. unfold h'. destruct (Nat.eqb r (e_place e)) eqn:E1; [apply Nat.eqb_eq in E1; congruence |].
    destruct (Nat.leb n r && Nat.ltb r (n + k)) eqn:E2; [| exact Ho].
    apply andb_prop in E2 as [E2 _]. apply Nat.leb_le in E2. rewrite (Hn r E2) in Ho. discriminate.
  - intros r Hr. unfold h'. destruct (Nat.eqb r (e_place e)) eqn:E1; [apply Nat.eqb_eq in E1; lia |].
    replace (Nat.ltb r (n + k)) with false by (symmetry; apply Nat.ltb_ge; lia).
    rewrite andb_false_r. apply Hn. lia.
  - exists fs. split; [unfold h'; rewrite Nat.eqb_refl; reflexivity |]. split; [reflexivity |]. split.
    + intros name Hin. destruct (Hheld name Hin) as (j & Hj & _ & Hpl). exists (n + j), [].
      split; [exact Hpl |]. unfold h'.
      replace (Nat.eqb (n + j) (e_place e)) with false by (symmetry; apply Nat.eqb_neq; lia).
      replace (Nat.leb n (n + j)) with true by (symmetry; apply Nat.leb_le; lia).
      replace (Nat.ltb (n + j) (n + k)) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
    + intros a b v Ha Hb Hpa Hpb. destruct (Hheld a Ha) as (ja & _ & Hna & Ea).
      destruct (Hheld b Hb) as (jb & _ & Hnb & Eb). rewrite Ea in Hpa. rewrite Eb in Hpb.
      rewrite <- Hpa in Hpb. injection Hpb as E. assert (ja = jb) as -> by lia. congruence.
  - intros r Hr Hne. unfold h'. replace (Nat.eqb r (e_place e)) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
    replace (Nat.leb n r) with false by (symmetry; apply Nat.leb_gt; lia). reflexivity.
Qed.

(** Each of the enums `enums_ok` holds of is well formed. *)
Lemma enums_ok_in all e : enums_ok all = true -> In e all -> enum_ok e = true.
Proof.
  intros H Hin. unfold enums_ok in H. rewrite forallb_forall in H. apply (H e) in Hin.
  apply andb_prop in Hin as [Hin _]. exact Hin.
Qed.

(** Two of the enums `enums_ok` holds of that have their module at the same place are one enum. *)
Lemma enums_ok_same all e e' :
  enums_ok all = true -> In e all -> In e' all -> e_place e = e_place e' -> e = e'.
Proof.
  intros H Hin Hin' Hp. unfold enums_ok in H. rewrite forallb_forall in H. apply (H e) in Hin.
  apply andb_prop in Hin as [_ Hall]. rewrite forallb_forall in Hall. apply (Hall e') in Hin'.
  rewrite Hp, Nat.eqb_refl in Hin'. cbn in Hin'. destruct (enum_eq_dec e e'); [assumption | discriminate].
Qed.

(** A heap bounded by `n`, above the places of the modules of the enums `all`, in which the cases are made of
    each of them whose module is there: some heap with room that has its objects has the cases of `es` made. *)
Lemma cased_from all : enums_ok all = true -> forall es, (forall e, In e es -> In e all) -> forall h n,
  (forall r, n <= r -> h r = None) -> (forall e, In e all -> e_place e < n) ->
  (forall e, In e all -> h (e_place e) <> None -> cases_made e h) ->
  exists h', extends h h' /\ room h' /\ cased es h'.
Proof.
  intros Hok es. induction es as [| e rest IH]; intros Hin h n Hn Hlt Hinv.
  - exists h. split; [apply extends_refl |]. split; [exists n; exact Hn | apply cased_nil].
  - assert (In e all) as He by (apply Hin; left; reflexivity).
    assert (forall e', In e' rest -> In e' all) as Hrest by (intros e' H'; apply Hin; right; exact H').
    destruct (h (e_place e)) as [o |] eqn:Eo.
    + destruct (IH Hrest h n Hn Hlt Hinv) as (h' & Hext & Hroom & Hc). exists h'. repeat split; auto.
      intros e' [<- | H']; [| exact (Hc e' H')].
      apply (cases_extends e h h'); [| exact Hext]. apply Hinv; [exact He | congruence].
    + destruct (cases_start e h n (enums_ok_in all e Hok He) Hn (Hlt e He) Eo)
        as (h1 & n1 & Hext1 & Hn1 & Hle & Hmade & Hframe).
      destruct (IH Hrest h1 n1 Hn1) as (h' & Hext & Hroom & Hc).
      * intros e' H'. specialize (Hlt e' H'). lia.
      * intros e' H' Hocc. destruct (Nat.eq_dec (e_place e') (e_place e)) as [Ep | Ep].
        -- rewrite (enums_ok_same all e' e Hok H' He Ep). exact Hmade.
        -- apply (cases_extends e' h h1); [| exact Hext1]. apply Hinv; [exact H' |].
           rewrite <- (Hframe (e_place e') (Hlt e' H') Ep). exact Hocc.
      * exists h'. split; [exact (extends_trans _ _ _ Hext1 Hext) |]. split; [exact Hroom |].
        intros e' [<- | H']; [exact (cases_extends e h1 h' Hmade Hext) | exact (Hc e' H')].
Qed.

(** The place of the module of each of the enums is below one more than the greatest of their places. *)
Lemma place_below (es : list enum) e : In e es -> e_place e < S (fold_right Nat.max 0 (map e_place es)).
Proof.
  induction es as [| e' es IH]; [intros [] |]. cbn. intros [<- | Hin]; [lia |]. specialize (IH Hin). lia.
Qed.

(** Some heap with room has the cases of the enums made. *)
Theorem cased_start es : enums_ok es = true -> exists h, room h /\ cased es h.
Proof.
  intros Hok.
  destruct (cased_from es Hok es (fun e H => H) (fun _ => None) (S (fold_right Nat.max 0 (map e_place es))))
    as (h & _ & Hroom & Hc); [reflexivity | apply place_below | intros e _ H; destruct H; reflexivity |].
  exists h. auto.
Qed.
