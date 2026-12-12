Require Export FrFlowGen.Shortener.Readings.
Require Export FrFlowGen.Shortener.Code.
Require Import FrFlowGen.Shortener.Code.Functions.
Require Import FrFlow.Rules.Sequential.

(** What the proofs of the shortener share.

    First, what its code computes. Each function of the code is gone through as it runs, alone, from a state
    in which its arguments are read as typed values: what it gives is read as what a function on those typed
    values gives. Of the three members this says which function each computes (`Lemmas_Model_shortener_resolve`,
    `Lemmas_Model_shortener_remove`, `Lemmas_Model_shortener_shorten`). Then, what those functions do: what finding in a list gives,
    what filtering out a code leaves to find, that a new code's number is above every code it is computed
    from, and the two cases of shortening. *)

(** ** Lists *)

(** What a find gives is in the list and meets the condition. *)
Lemma Lemmas_find_some {A : Type} (p : A -> Prop) (xs : list A) (x : A) :
  List_find p xs = Some x -> In x xs /\ p x.
Proof.
  induction xs as [| y ys ih]; intros h; [discriminate |].
  rewrite List_find_cons in h. destruct (classic (p y)) as [py | npy].
  - rewrite (ite_true _ _ _ py) in h. injection h as <-. split; [left; reflexivity | exact py].
  - rewrite (ite_false _ _ _ npy) in h. destruct (ih h) as [i px]. split; [right; exact i | exact px].
Qed.

(** A find that gives nothing: no member meets the condition. *)
Lemma Lemmas_find_none {A : Type} (p : A -> Prop) (xs : list A) :
  List_find p xs = None -> forall x, In x xs -> ~ p x.
Proof.
  induction xs as [| y ys ih]; intros h x i; [destruct i |].
  rewrite List_find_cons in h. destruct (classic (p y)) as [py | npy].
  - rewrite (ite_true _ _ _ py) in h. discriminate.
  - rewrite (ite_false _ _ _ npy) in h. destruct i as [<- | i]; [exact npy | exact (ih h x i)].
Qed.

(** A find whose first member meets the condition gives it. *)
Lemma Lemmas_find_head {A : Type} (p : A -> Prop) (x : A) (xs : list A) : p x -> List_find p (x :: xs) = Some x.
Proof. intros h. rewrite List_find_cons. exact (ite_true _ _ _ h). Qed.

(** With the links of one code filtered out, the first link of another code is the one it was. *)
Lemma Lemmas_find_filter_other (xs : list Link) (c d : Code) :
  c <> d ->
  List_find (fun l => Link_code l = d) (List_filter (fun l => ~ Link_code l = c) xs) =
    List_find (fun l => Link_code l = d) xs.
Proof.
  intros cd. induction xs as [| x xs ih]; [reflexivity |].
  rewrite List_filter_cons. destruct (classic (Link_code x = c)) as [xc | xc].
  - assert (nk : ~ ~ Link_code x = c) by (intros n; exact (n xc)).
    rewrite (ite_false _ _ _ nk). rewrite ih. rewrite List_find_cons.
    assert (xd : ~ Link_code x = d) by (intros e; apply cd; rewrite <- xc; exact e).
    rewrite (ite_false _ _ _ xd). reflexivity.
  - rewrite (ite_true _ _ _ xc). rewrite !List_find_cons. rewrite ih. reflexivity.
Qed.

(** With the links of a code filtered out, no link of that code is found. *)
Lemma Lemmas_find_filter_same (xs : list Link) (c : Code) :
  List_find (fun l => Link_code l = c) (List_filter (fun l => ~ Link_code l = c) xs) = None.
Proof.
  induction xs as [| x xs ih]; [reflexivity |].
  rewrite List_filter_cons. destruct (classic (Link_code x = c)) as [xc | xc].
  - assert (nk : ~ ~ Link_code x = c) by (intros n; exact (n xc)).
    rewrite (ite_false _ _ _ nk). exact ih.
  - rewrite (ite_true _ _ _ xc). rewrite List_find_cons. rewrite (ite_false _ _ _ xc). exact ih.
Qed.

(** The number the shortener computes is at least what it starts from. *)
Lemma Lemmas_fold_ge (xs : list Code) (init : Z) :
  init <= fold_left (fun top c => if Code_number c >=? top then Code_number c + 1 else top) xs init.
Proof.
  revert init. induction xs as [| x xs ih]; intros init; cbn [fold_left]; [lia |].
  specialize (ih (if Code_number x >=? init then Code_number x + 1 else init)).
  destruct (Z.geb_spec (Code_number x) init); lia.
Qed.

(** The number computed is above every code it is computed from, so a code made of it is none of them. *)
Lemma Lemmas_fresh (xs : list Code) (init : Z) (x : Code) :
  In x xs ->
  Code_mk (fold_left (fun top c => if Code_number c >=? top then Code_number c + 1 else top) xs init) <> x.
Proof.
  intros i. revert init. induction xs as [| y ys ih]; intros init e; [destruct i |].
  cbn [fold_left] in e. destruct i as [<- | i]; [| exact (ih i _ e)].
  pose proof (Lemmas_fold_ge ys (if Code_number y >=? init then Code_number y + 1 else init)) as g.
  apply (f_equal Code_number) in e. cbn [Code_number] in e. destruct (Z.geb_spec (Code_number y) init); lia.
Qed.

(** ** The code, run *)

(** Two codes compared (`==`): equal exactly when they are the same code. *)
Lemma Lemmas_equal_Code thread (before : state) a b c1 c2 :
  read r_Code (s_obj before) a = Some c1 -> read r_Code (s_obj before) b = Some c2 ->
  yields Code_run thread (equal Code_table a b) before (fun r after => (r = true <-> c1 = c2) /\ after = before).
Proof.
  intros Ha Hb. read_open Ha. read_open Hb. apply read_Z_inv in Hv as ->. apply read_Z_inv in Hv0 as ->.
  destruct (Nat.eqb r r0) eqn:Esame.
  - apply Nat.eqb_eq in Esame. subst r0. unfold equal, same_place. rewrite Nat.eqb_refl. cbn.
    apply yields_done. split; [| reflexivity]. split; [| reflexivity]. intros _.
    rewrite Hr in Hr0. injection Hr0 as <-. rewrite Hp in Hp0. injection Hp0 as E. congruence.
  - eapply (alone_equals Code_table Code_classes thread); [exact Esame | vm_compute; reflexivity |].
    cbn [def_sym]. alone_enter.
    alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
    rewrite Z.eqb_eq. split; congruence.
Qed.

(** Two URLs compared: equal exactly when they are the same URL. *)
Lemma Lemmas_equal_Url thread (before : state) a b u1 u2 :
  read r_Url (s_obj before) a = Some u1 -> read r_Url (s_obj before) b = Some u2 ->
  yields Code_run thread (equal Code_table a b) before (fun r after => (r = true <-> u1 = u2) /\ after = before).
Proof.
  intros Ha Hb. read_open Ha. read_open Hb. apply read_string_inv in Hv as ->. apply read_string_inv in Hv0 as ->.
  destruct (Nat.eqb r r0) eqn:Esame.
  - apply Nat.eqb_eq in Esame. subst r0. unfold equal, same_place. rewrite Nat.eqb_refl. cbn.
    apply yields_done. split; [| reflexivity]. split; [| reflexivity]. intros _.
    rewrite Hr in Hr0. injection Hr0 as <-. rewrite Hp in Hp0. injection Hp0 as E. congruence.
  - eapply (alone_equals Code_table Code_classes thread); [exact Esame | vm_compute; reflexivity |].
    cbn [def_sym]. alone_enter.
    alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
    change (String.eqb s s0 = true <-> Url_mk s = Url_mk s0). rewrite String.eqb_eq. split; congruence.
Qed.

(** A link's code is what its object holds as its code. *)
Lemma Lemmas_read_code h v l : read r_Link h v = Some l -> read r_Code h (held_in h "code" v) = Some (Link_code l).
Proof. intros H. read_open H. erewrite held_in_plain by eassumption. exact Hv. Qed.

(** `l => l.code == code`, in `Issued.leadsTo`. *)
Lemma Lemmas_code_is thread (before : state) g vl l vc c vi vt vu :
  read r_Link (s_obj before) vl = Some l -> read r_Code (s_obj before) vc = Some c ->
  total Code_run thread
    (Code_run
       (Fn stub_1 [("code#1", vc); ("issued#0", vi); ("this:java.lang.Object", vt); ("this:links.Issued$", vu)] g)
       (VList [vl])) before
    (fun r after => exists b, r = inr (VBool b) /\ (b = true <-> Link_code l = c) /\ after = before).
Proof.
  intros Hl Hc. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run.
  apply alone_eq. eapply yields_wand; [eapply Lemmas_equal_Code; eassumption |]. intros b after [Hb ->].
  alone_run. alone_end. eauto.
Qed.

(** `l => l.url`, in `Issued.leadsTo`. *)
Lemma Lemmas_url_of thread (before : state) g sc vl l :
  read r_Link (s_obj before) vl = Some l ->
  total Code_run thread (Code_run (Fn stub_2 sc g) (VList [vl])) before
    (fun r after => exists v, r = inr v /\ read r_Url (s_obj before) v = Some (Link_url l) /\ after = before).
Proof.
  intros Hl. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end. eauto.
Qed.

(** `Issued.leadsTo`: the URL of the first link with the code, and nothing changes. *)
Lemma Lemmas_leadsTo thread (before : state) vi vc ls c :
  read (r_list r_Link) (s_obj before) vi = Some ls -> read r_Code (s_obj before) vc = Some c ->
  total Code_run thread
    (Code_run
       (Method Issued_.leadsTo)
       (VList [VObj (Module Issued_.class); vi; vc])) before
    (fun r after => exists v, r = inr v /\ after = before /\
       read (r_option r_Url) (s_obj before) v = Some (option_map Link_url (List_find (fun l => Link_code l = c) ls))).
Proof.
  intros Hi Hc. apply read_list_inv in Hi as (vs & -> & Hvs). unfold List_find.
  alone_enter.
  alone_run.
  eapply (alone_find Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Link (s_obj before)
                 (fun l => if excluded_middle_informative (Link_code l = c) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hvs Hin) as (l & Hl & _).
    eapply total_wand; [eapply Lemmas_code_is; eassumption |]. intros r after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity].
    unfold tested_as. rewrite Hl. destruct (excluded_middle_informative (Link_code l = c)) as [E | E].
    + apply Hb. exact E.
    + destruct b; [destruct E; apply Hb; reflexivity | reflexivity].
  - intros after ->. pose proof (read_all_find _ _ _ _ _ _ Hvs (tested_as_tests r_Link (s_obj before) vs
      (fun l => if excluded_middle_informative (Link_code l = c) then true else false))) as Hf.
    match type of Hf with match ?e with _ => _ end => destruct e as [v |] end.
    + destruct Hf as (l & Hl & ->). alone_run. alone_op.
      alone_called Lemmas_url_of; [exact Hl |]. intros r after (u & -> & Hu & ->).
      alone_run. alone_end. eexists. split; [reflexivity |]. split; [reflexivity |].
      exact (read_some r_Url _ _ _ Hu).
    + rewrite Hf. alone_run. alone_op. alone_run. alone_end.
      eexists. split; [reflexivity |]. split; reflexivity.
Qed.

(** `l => l.code`, in `Issued.above`. *)
Lemma Lemmas_code_of thread (before : state) g sc vl l :
  read r_Link (s_obj before) vl = Some l ->
  total Code_run thread (Code_run (Fn stub_3 sc g) (VList [vl])) before
    (fun r after => r = inr (held_in (s_obj before) "code" vl) /\ after = before).
Proof.
  intros Hl. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end. erewrite held_in_plain by eassumption. auto.
Qed.

(** `(top, c) => if c.number >= top then c.number + 1 else top`, in `Issued.above`. *)
Lemma Lemmas_step thread (before : state) g sc x top c :
  read r_Code (s_obj before) x = Some c ->
  total Code_run thread (Code_run (Fn stub_4 sc g) (VList [vbig top; x])) before
    (fun r after => r = inr (vbig (if Code_number c >=? top then Code_number c + 1 else top)) /\ after = before).
Proof.
  intros Hc. read_open Hc. apply read_Z_inv in Hv as ->.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_branch; alone_run; alone_end; cbn [Code_number]; rewrite E; auto.
Qed.

(** `Issued.above`: the number above every code given and every code removed, and nothing changes. *)
Lemma Lemmas_above thread (before : state) vi vr ls cs :
  read (r_list r_Link) (s_obj before) vi = Some ls -> read (r_list r_Code) (s_obj before) vr = Some cs ->
  total Code_run thread
    (Code_run
       (Method Issued_.above)
       (VList [VObj (Module Issued_.class); vi; vr])) before
    (fun r after => after = before /\ r = inr (vbig (fold_left
       (fun top c => if Code_number c >=? top then Code_number c + 1 else top) (map Link_code ls ++ cs)%list 0))).
Proof.
  intros Hi Hr. apply read_list_inv in Hi as (vs & -> & Hvs). apply read_list_inv in Hr as (ws & -> & Hws).
  alone_enter.
  alone_run.
  eapply (alone_map Code_table Code_classes thread (fun after => after = before)) with (g := held_in (s_obj before) "code");
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hvs Hin) as (l & Hl & _).
    eapply total_wand; [eapply Lemmas_code_of; eassumption |]. intros r after [-> ->]. auto.
  - intros state1 ->. alone_run.
    assert (read_all r_Code (s_obj before) vs1 = Some (map Link_code ls ++ cs)%list) as Hall.
    { subst vs1 vs0. apply read_all_app; [| exact Hws]. eapply read_all_map; [exact Hvs |].
      intros v x _ Hx. apply Lemmas_read_code. exact Hx. }
    eapply (alone_fold Code_table Code_classes thread (fun after => after = before))
      with (g := fun acc x => match read r_Z (s_obj before) acc, read r_Code (s_obj before) x with
                              | Some top, Some c => vbig (if Code_number c >=? top then Code_number c + 1 else top)
                              | _, _ => acc
                              end)
           (J := fun acc => exists top, acc = vbig top);
      [reflexivity | reflexivity | exists 0; reflexivity | |].
    + intros acc x state1 Hin [top ->] ->. destruct (read_all_in _ _ _ _ _ Hall Hin) as (c & Hc & _).
      eapply total_wand; [eapply Lemmas_step; exact Hc |]. intros r after [-> ->]. rewrite Hc. cbn. eauto.
    + intros state1 -> _. alone_run. alone_end. split; [reflexivity |]. f_equal. subst vs2.
      eapply (read_Z_inv (s_obj before)), (read_all_fold r_Code r_Z); [exact Hall | | reflexivity].
      intros acc b v x Hacc _ Hx. rewrite Hacc, Hx. reflexivity.
Qed.

(** `Code(n)`: a new object, read as the code of that number; every object there was is as it was. *)
Lemma Lemmas_new_Code thread (before : state) n :
  total Code_run thread
    (Code_run (Method Code_.apply)
       (VList [VObj (Ref Code_.class 1); vbig n])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Code (s_obj after) v = Some (Code_mk n)).
Proof.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  alone_made. alone_run. alone_end.
  pose proof (put_again _ _ _ _ _ _ Hput Hput0) as Hboth.
  eexists. split; [reflexivity |]. split; [exact (put_extends _ _ _ _ Hnone Hboth) |]. read_close.
Qed.

(** `Link(code, url)`: a new object, read as that link; every object there was is as it was. *)
Lemma Lemmas_new_Link thread (before : state) vc vu c u :
  read r_Code (s_obj before) vc = Some c -> read r_Url (s_obj before) vu = Some u ->
  total Code_run thread
    (Code_run (Method Link_.apply)
       (VList [VObj (Ref Link_.class 2); vc; vu])) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Link (s_obj after) v = Some (Link_mk c u)).
Proof.
  intros Hc Hu.
  alone_enter.
  alone_run.
  alone_make.
  alone_run. alone_assign. alone_run.
  alone_assign. alone_run.
  alone_made. alone_run. alone_end.
  pose proof (put_again _ _ _ _ _ _ (put_again _ _ _ _ _ _ Hput Hput0) Hput1) as Hall.
  pose proof (put_extends _ _ _ _ Hnone Hall) as Hext.
  eexists. split; [reflexivity |]. split; [exact Hext |]. read_close; eapply kept_extends; eassumption.
Qed.

(** `l => Issued.leadsTo(held, l.code) == Some(url)`, in `shorten`. *)
Lemma Lemmas_leads thread (before : state) g vl l vh ls vu u vt :
  read r_Link (s_obj before) vl = Some l -> read (r_list r_Link) (s_obj before) vh = Some ls ->
  read r_Url (s_obj before) vu = Some u ->
  total Code_run thread
    (Code_run
       (Fn stub_5 [("held#5", vh); ("this:java.lang.Object", vt); ("this:links.Links", vt);
                   ("this:links.RetiringLinks", vt); ("url#4", vu)] g)
       (VList [vl])) before
    (fun r after => after = before /\ r = inr (VBool (if excluded_middle_informative
       (option_map Link_url (List_find (fun k => Link_code k = Link_code l) ls) = Some u) then true else false))).
Proof.
  intros Hl Hh Hu. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run.
  alone_called Lemmas_leadsTo; [eassumption | eassumption |]. intros outcome state1 (v1 & -> & -> & Hv1).
  alone_run.
  apply read_option_inv in Hv1. cbn [Link_code].
  destruct (List_find (fun k => Link_code k = c) ls) as [l' |]; cbn [option_map] in *.
  - destruct Hv1 as (x & -> & Hx). apply alone_eq.
    eapply yields_wand.
    + read_ref Hx. read_ref Hu. eapply yields_equal_some; [vm_compute; reflexivity |].
      eapply Lemmas_equal_Url; eassumption.
    + intros b after [Hb ->]. alone_run. alone_end. split; [reflexivity |]. do 2 f_equal.
      destruct (excluded_middle_informative (Some (Link_url l') = Some u)) as [E | E].
      * apply Hb. congruence.
      * destruct b; [destruct E; f_equal; apply Hb; reflexivity | reflexivity].
  - subst v1. alone_run. alone_end. split; [reflexivity |]. do 2 f_equal.
    destruct (excluded_middle_informative (None = Some u)) as [E | E]; [discriminate | reflexivity].
Qed.

(** `l => l.code`, in `shorten`. *)
Lemma Lemmas_known thread (before : state) g sc vl l :
  read r_Link (s_obj before) vl = Some l ->
  total Code_run thread (Code_run (Fn stub_6 sc g) (VList [vl])) before
    (fun r after => r = inr (held_in (s_obj before) "code" vl) /\ after = before).
Proof.
  intros Hl. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run. alone_end. erewrite held_in_plain by eassumption. auto.
Qed.

(** `Code(Issued.above(held, retired))`, the code `shorten` gives when none leads to the URL: a new object. *)
Lemma Lemmas_new_code thread (before : state) vk vt vu arg st ws :
  read r_Links (s_obj before) vt = Some st -> read_all r_Link (s_obj before) ws = Some (Links_issued st) ->
  total Code_run thread
    (Code_run
       (Thunk (Ident (Local "<by-name>" 52))
          [("held#5", VList ws); ("known#6", vk); ("this:java.lang.Object", vt); ("this:links.Links", vt);
           ("this:links.RetiringLinks", vt); ("url#4", vu)]) arg) before
    (fun outcome after => exists v, outcome = inr v /\ extends (s_obj before) (s_obj after) /\
       read r_Code (s_obj after) v = Some (Code_mk (fold_left
         (fun top c => if Code_number c >=? top then Code_number c + 1 else top)
         (map Link_code (Links_issued st) ++ Links_retired st)%list 0))).
Proof.
  intros Hs Hws. read_open Hs. cbn [Links_issued Links_retired] in *.
  eapply (alone_thunk Code_table Code_classes thread Code_functions eq_refl); [reflexivity |].
  alone_run.
  alone_called Lemmas_above; [apply read_list_of; exact Hws | eassumption |]. intros outcome state1 [-> ->].
  alone_run.
  alone_called Lemmas_new_Code. intros outcome state1 (vc & -> & Hext & Hvc).
  alone_run. alone_end. subst. eauto.
Qed.

(** `l => l.code != code`, in `remove`. *)
Lemma Lemmas_code_is_not thread (before : state) g vl l vc c vt :
  read r_Link (s_obj before) vl = Some l -> read r_Code (s_obj before) vc = Some c ->
  total Code_run thread
    (Code_run
       (Fn stub_7 [("code#13", vc); ("this:java.lang.Object", vt); ("this:links.Links", vt);
                   ("this:links.RetiringLinks", vt)] g)
       (VList [vl])) before
    (fun r after => exists b, r = inr (VBool b) /\ (b = false <-> Link_code l = c) /\ after = before).
Proof.
  intros Hl Hc. read_open Hl.
  eapply (alone_function Code_table Code_classes thread Code_functions eq_refl); [reflexivity | reflexivity |].
  alone_run.
  apply alone_ne. eapply yields_wand; [eapply Lemmas_equal_Code; eassumption |]. intros b after [Hb ->].
  alone_run. alone_end. eexists. split; [reflexivity |]. split; [| reflexivity].
  cbn. rewrite <- Hb. destruct b; cbn; split; congruence.
Qed.

(** ** What each member computes *)

(** Every call of `resolve` ends with where the code leads, and changes nothing. *)
Lemma Lemmas_resolve_runs :
  Computes.models Code_shortener_resolve
    (fun state arguments => (option_map Link_url (List_find (fun l => Link_code l = fst arguments) (Links_issued state)), state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst. read_open Hs.
  alone_enter.
  alone_run.
  alone_called Lemmas_leadsTo; [eassumption | eassumption |].
  intros outcome state1 (w & -> & -> & Hw). alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [exact Hw | exact Hst].
Qed.

(** Every call of `remove` ends with the links of the code filtered out and the code among those removed. *)
Lemma Lemmas_remove_runs :
  Computes.models Code_shortener_remove
    (fun state arguments => (tt, Links_mk (List_filter (fun l => ~ Link_code l = fst arguments) (Links_issued state))
                       (fst arguments :: Links_retired state))).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. read_open Hs.
  apply read_list_inv in Hv0 as (ws & -> & Hws). apply read_list_inv in Hv1 as (xs & -> & Hxs).
  unfold List_filter. cbn [fst snd Links_issued Links_retired].
  alone_enter.
  alone_run.
  eapply (alone_filter Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Link (s_obj before)
                 (fun l => if excluded_middle_informative (~ Link_code l = c) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (l' & Hl & _).
    eapply total_wand; [eapply Lemmas_code_is_not; eassumption |]. intros outcome after (b & -> & Hb & ->).
    exists b. split; [reflexivity |]. split; [| reflexivity].
    unfold tested_as. rewrite Hl. destruct (excluded_middle_informative (~ Link_code l' = c)) as [E | E].
    + destruct b; [reflexivity | destruct E; apply Hb; reflexivity].
    + apply NNPP in E. apply Hb. exact E.
  - intros state1 ->. alone_run.
    alone_assign. alone_run.
    alone_assign. alone_run. alone_end.
    pose proof (put_again _ _ _ _ _ _ Hput Hput0) as Hboth. subst vs0.
    eexists. split; [reflexivity |]. split; [reflexivity |]. read_close.
    + eapply (read_put _ _ _ _ _ _ _ _ _ Hr Hboth); [reflexivity |].
      apply read_list_of, read_all_filter; [exact Hws | apply tested_as_tests].
    + eapply (read_put _ _ _ _ _ _ _ _ _ Hr Hboth); [reflexivity |].
      apply read_list_of, read_all_cons; assumption.
Qed.

(** Every call of `shorten` ends with the code of the first link whose code leads to the URL and nothing
    changed, or, where there is none, with a new code above every code given and removed, its link put first. *)
Lemma Lemmas_shorten_runs :
  Computes.models Code_shortener_shorten
    (fun state arguments =>
       match List_find (fun l => option_map Link_url
               (List_find (fun k => Link_code k = Link_code l) (Links_issued state)) = Some (fst arguments)) (Links_issued state) with
       | Some l => (Link_code l, state)
       | None =>
           let k := Code_mk (fold_left (fun top c => if Code_number c >=? top then Code_number c + 1 else top)
                               (map Link_code (Links_issued state) ++ Links_retired state)%list 0) in
           (k, Links_mk (Link_mk k (fst arguments) :: Links_issued state) (Links_retired state))
       end).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. rename v into vu. pose proof Hs as Hst. read_open Hs.
  apply read_list_inv in Hv0 as (ws & -> & Hws).
  unfold Computes.gave. cbn [fst snd Links_issued Links_retired].
  match goal with |- context [List_find ?p l] => set (found := List_find p l) end.
  alone_enter.
  alone_run.
  pose proof (read_all_find _ _ _ _ _ _ Hws (tested_as_tests r_Link (s_obj before) ws (fun x => if
    excluded_middle_informative (option_map Link_url (List_find (fun k => Link_code k = Link_code x) l) = Some u)
    then true else false))) as Hf.
  eapply (alone_find Code_table Code_classes thread (fun after => after = before))
    with (f := tested_as r_Link (s_obj before) (fun x => if excluded_middle_informative
      (option_map Link_url (List_find (fun k => Link_code k = Link_code x) l) = Some u) then true else false));
    [reflexivity | reflexivity | |].
  - intros x state1 Hin ->. destruct (read_all_in _ _ _ _ _ Hws Hin) as (l' & Hl & _).
    eapply total_wand; [eapply Lemmas_leads; [exact Hl | apply read_list_of; exact Hws | exact Hv] |].
    intros outcome after [-> ->]. eexists. split; [reflexivity |]. split; [| reflexivity].
    unfold tested_as. rewrite Hl. reflexivity.
  - intros state1 ->. match type of Hf with match ?e with _ => _ end => destruct e as [vl |] end.
    + destruct Hf as (l' & Hl & Hfind). change (found = Some l') in Hfind. rewrite Hfind.
      alone_run. alone_op.
      alone_called Lemmas_known; [exact Hl |]. intros outcome state1 [-> ->].
      alone_run. alone_op. alone_run. alone_end.
      eexists. split; [reflexivity |]. split; [apply Lemmas_read_code; exact Hl | exact Hst].
    + change (found = None) in Hf. rewrite Hf. alone_run. alone_op. alone_run. alone_op.
      alone_called Lemmas_new_code; [exact Hst | exact Hws |]. intros outcome state1 (vcode & -> & Hext & Hcode).
      alone_run.
      alone_called Lemmas_new_Link; [exact Hcode | exact (kept_extends _ _ _ _ _ Hv Hext) |].
      intros outcome state2 (vlink & -> & Hext2 & Hlink).
      alone_run.
      pose proof (Hext2 _ _ (Hext _ _ Hr)) as Hr2. pose proof (extends_trans _ _ _ Hext Hext2) as Hboth.
      alone_assign. alone_run. alone_end.
      eexists. split; [reflexivity |]. cbn [fst snd Links_issued Links_retired] in *. split.
      * eapply (read_put _ _ _ _ _ _ _ _ _ Hr2 Hput); [reflexivity |]. exact (kept_extends _ _ _ _ _ Hcode Hext2).
      * read_close.
        -- eapply (read_put _ _ _ _ _ _ _ _ _ Hr2 Hput); [reflexivity |].
           apply read_list_of, read_all_cons; [exact Hlink |].
           exact (kept_extends (r_list r_Link) _ _ (VList ws) _ Hws Hboth).
        -- eapply (read_put _ _ _ _ _ _ _ _ _ Hr2 Hput); [reflexivity |]. exact (kept_extends _ _ _ _ _ Hv1 Hboth).
Qed.

(** A function `resolve` computes is that one: where the code's first link leads. *)
Lemma Lemmas_Model_shortener_resolve (resolve : Links -> Code -> option Url) :
  Computes.computed Code_shortener_resolve (fun state arguments => (resolve state (fst arguments), state)) ->
  forall s c, resolve s c = option_map Link_url (List_find (fun l => Link_code l = c) (Links_issued s)).
Proof. intros H s c. exact (f_equal fst (computed_model _ _ _ Lemmas_resolve_runs H eq_refl s (c, tt))). Qed.

(** A function `remove` computes is that one. *)
Lemma Lemmas_Model_shortener_remove (remove : Links -> Code -> unit * Links) :
  Computes.computed Code_shortener_remove (fun state arguments => remove state (fst arguments)) ->
  forall s c, remove s c =
    (tt, Links_mk (List_filter (fun l => ~ Link_code l = c) (Links_issued s)) (c :: Links_retired s)).
Proof. intros H s c. exact (computed_model _ _ _ Lemmas_remove_runs H eq_refl s (c, tt)). Qed.

(** A function `shorten` computes is that one. *)
Lemma Lemmas_Model_shortener_shorten (shorten : Links -> Url -> Code * Links) :
  Computes.computed Code_shortener_shorten (fun state arguments => shorten state (fst arguments)) ->
  forall s u, shorten s u =
    match List_find (fun l => option_map Link_url
            (List_find (fun k => Link_code k = Link_code l) (Links_issued s)) = Some u) (Links_issued s) with
    | Some l => (Link_code l, s)
    | None =>
        let k := Code_mk (fold_left (fun top c => if Code_number c >=? top then Code_number c + 1 else top)
                            (map Link_code (Links_issued s) ++ Links_retired s)%list 0) in
        (k, Links_mk (Link_mk k u :: Links_issued s) (Links_retired s))
    end.
Proof. intros H s u. exact (computed_model _ _ _ Lemmas_shorten_runs H eq_refl s (u, tt)). Qed.

(** ** What the members do *)

(** A code that leads somewhere is the code of a link. *)
Lemma Lemmas_resolve_some (s : Links) (c : Code) :
  option_map Link_url (List_find (fun l => Link_code l = c) (Links_issued s)) <> None ->
  exists l, In l (Links_issued s) /\ Link_code l = c.
Proof.
  intros h. destruct (List_find (fun l => Link_code l = c) (Links_issued s)) as [l |] eqn:hf; [| contradiction].
  exists l. exact (Lemmas_find_some _ _ _ hf).
Qed.

(** Shortening a URL, in its two cases: a code that leads to it already is given, and nothing changes; or none
    does, and a code that is none of those given or removed is given, its link put first. *)
Lemma Lemmas_shorten_cases (shorten : Links -> Url -> Code * Links) :
  Computes.computed Code_shortener_shorten (fun state arguments => shorten state (fst arguments)) ->
  forall s u,
  (exists l, In l (Links_issued s) /\
     option_map Link_url (List_find (fun k => Link_code k = Link_code l) (Links_issued s)) = Some u /\
     shorten s u = (Link_code l, s)) \/
  ((forall l, In l (Links_issued s) ->
      option_map Link_url (List_find (fun k => Link_code k = Link_code l) (Links_issued s)) <> Some u) /\
     exists k, (forall x, In x (map Link_code (Links_issued s) ++ Links_retired s)%list -> k <> x) /\
       shorten s u = (k, Links_mk (Link_mk k u :: Links_issued s) (Links_retired s))).
Proof.
  intros H s u. rewrite (Lemmas_Model_shortener_shorten _ H).
  match goal with |- context [List_find ?p (Links_issued s)] =>
    destruct (List_find p (Links_issued s)) as [l |] eqn:hk end.
  - left. exists l. apply Lemmas_find_some in hk. destruct hk as [i hp]. auto.
  - right. split; [intros l i; exact (Lemmas_find_none _ _ hk l i) |].
    eexists. split; [| reflexivity]. intros x i. apply Lemmas_fresh. exact i.
Qed.

(** Shortening the URL of the first link gives its code, and changes nothing. *)
Lemma Lemmas_shorten_first (shorten : Links -> Url -> Code * Links) :
  Computes.computed Code_shortener_shorten (fun state arguments => shorten state (fst arguments)) ->
  forall k u xs r, shorten (Links_mk (Link_mk k u :: xs) r) u = (k, Links_mk (Link_mk k u :: xs) r).
Proof.
  intros H k u xs r. rewrite (Lemmas_Model_shortener_shorten _ H). cbn [Links_issued].
  erewrite Lemmas_find_head; [reflexivity |]. cbn [Link_code]. erewrite Lemmas_find_head; reflexivity.
Qed.
