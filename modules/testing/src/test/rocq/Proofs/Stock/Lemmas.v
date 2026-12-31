Require Export FrFlowGen.Stock.Readings.
Require Export FrFlowGen.Stock.Code.
Require Import FrFlowGen.Stock.Code.Functions.
Require Import FrFlow.Rules.Sequential.
Require Import FrFlow.Code.Assumed.

(** `fill`, of a count: the warehouse the shelf holds is asked to take the units, and the shelf holds them where
    it did. The warehouse is given no class: its `take` is passed by what is taken of it (`alone_outside`,
    `alone_member`), which leaves the warehouse's object holding what `take` leaves and every other object as
    it was. *)
Lemma Lemmas_fill_runs (lib : Total.library) (take : Warehouse -> Z -> Prop * Warehouse) :
  Assumed.member_of Code_run lib
    "frflow.eval.stock.Stock$.Warehouse take scala.math.BigInt:scala.Boolean"%string
    "frflow.eval.stock.Stock$.Warehouse"%string
    (Computes.p_cons Reading.r_Z Computes.p_nil) Reading.r_prop (fun state given => take state (fst given)) ->
  Computes.models Code_shelf_fill (fun state arguments =>
    (fst (take (Shelf_warehouse state) (fst arguments)),
     Shelf_mk (snd (take (Shelf_warehouse state) (fst arguments)))
       (ite (fst (take (Shelf_warehouse state) (fst arguments)))
          (Shelf_filled state + fst arguments) (Shelf_filled state)))).
Proof.
  intros Htake thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  apply read_unread_inv in Hv0 as (r0 & -> & Hr0).
  alone_enter. alone_run.
  alone_outside. alone_member Htake. intros state1 v Hput Hread. cbn beta in Hput, Hread.
  cbn [fst snd Shelf_warehouse Shelf_filled].
  apply read_prop_inv in Hread as (b & -> & Hb).
  assert (r <> r0) as Hne by (intros ->; rewrite Hr0 in Hr; discriminate).
  assert (s_obj state1 r = Some ("frflow.eval.stock.Stock$.FilledShelf"%string, vs)) as Hr1
    by (rewrite (proj2 Hput r Hne); exact Hr).
  pose proof (proj1 Hput) as Hw1.
  cbn [fst] in Hput, Hb, Hw1.
  destruct b; alone_run.
  - alone_assign. alone_run. alone_end.
    pose proof (eq_refl true) as Htaken. rewrite <- Hb in Htaken.
    eexists. split; [reflexivity |]. cbn [fst snd Shelf_warehouse Shelf_filled]. split.
    + apply read_prop_of. tauto.
    + rewrite ite_true by exact Htaken. read_close.
      apply read_unread_of. rewrite (proj2 Hput0 r0 (not_eq_sym Hne)). exact Hw1.
  - alone_end.
    assert (false <> true) as Htaken by discriminate. rewrite <- Hb in Htaken.
    eexists. split; [reflexivity |]. cbn [fst snd Shelf_warehouse Shelf_filled]. split.
    + apply read_prop_of. split; [discriminate | tauto].
    + rewrite ite_false by exact Htaken. read_close.
      apply read_unread_of. exact Hw1.
Qed.

(** `held`: the units the shelf holds. *)
Lemma Lemmas_held_runs {lib : Total.library} :
  Computes.models Code_shelf_held (fun state arguments => (Shelf_filled state, state)).
Proof.
  intros thread before receiver arguments st a (_ & Hs & Hargs). read_args Hargs. pose proof Hs as Hst.
  read_open Hs. read_plain.
  alone_enter. alone_run. alone_end.
  eexists. split; [reflexivity |]. split; [reflexivity | exact Hst].
Qed.

(** What the code computes for `held` is the units the shelf holds. *)
Lemma Lemmas_Model_shelf_held {lib : Total.library} (held : Shelf -> Z) :
  Computes.computed Code_shelf_held (fun state arguments => (held state, state)) ->
  forall s, held s = Shelf_filled s.
Proof. intros H s. exact (f_equal fst (computed_model _ _ _ Lemmas_held_runs H eq_refl s tt)). Qed.

(** What the code computes for `fill`, where the warehouse's `take` is the member `take`. *)
Lemma Lemmas_Model_shelf_fill (lib : Total.library) (take : Warehouse -> Z -> Prop * Warehouse)
    (fill : Shelf -> Z -> Prop * Shelf) :
  Assumed.member_of Code_run lib
    "frflow.eval.stock.Stock$.Warehouse take scala.math.BigInt:scala.Boolean"%string
    "frflow.eval.stock.Stock$.Warehouse"%string
    (Computes.p_cons Reading.r_Z Computes.p_nil) Reading.r_prop (fun state given => take state (fst given)) ->
  Computes.computed Code_shelf_fill (fun state arguments => fill state (fst arguments)) ->
  forall s count, fill s count =
    (fst (take (Shelf_warehouse s) count),
     Shelf_mk (snd (take (Shelf_warehouse s) count))
       (ite (fst (take (Shelf_warehouse s) count)) (Shelf_filled s + count) (Shelf_filled s))).
Proof.
  intros Htake H s count.
  exact (computed_model _ _ _ (Lemmas_fill_runs lib take Htake) H eq_refl s (count, tt)).
Qed.
