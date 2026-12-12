(** Whether two trees or two types are the same: decided, so that whether two values are is decided too
    (`Value.val_eq_dec`: a function holds its tree), and a protocol that compares what it is given with what it
    holds (`compareAndSet`, a set's `contains`) is a function.

    Two values are the same when they are written the same: the JVM compares two references by which object
    each is, and so may tell apart two that are the same here. A protocol that compares says so where it
    matters. *)

From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Scala.Tree.
Import ListNotations.

(** Whether two options are the same, given that for what an option holds. *)
Definition option_eq_dec {A : Type} (dec : forall a b : A, {a = b} + {a <> b}) (x y : option A)
    : {x = y} + {x <> y}.
Proof. decide equality. Defined.

(** Whether two pairs are the same, given that for each of a pair's two parts. *)
Definition pair_eq_dec {A B : Type} (da : forall a b : A, {a = b} + {a <> b})
    (db : forall a b : B, {a = b} + {a <> b}) (x y : A * B) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

(** Whether two references to a definition (`sym`) are the same. *)
Definition sym_eq_dec (a b : sym) : {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, Nat.eq_dec. Defined.

(** Whether two constants are the same. *)
Definition const_eq_dec (a b : const) : {a = b} + {a <> b}.
Proof. decide equality; auto using string_dec, Z.eq_dec, bool_dec. Defined.

(** Whether two types are the same. *)
Fixpoint ty_eq_dec (a b : ty) {struct a} : {a = b} + {a <> b}.
Proof.
  decide equality; auto using string_dec, sym_eq_dec, const_eq_dec, list_eq_dec.
Defined.

(** Whether two trees are the same. *)
Fixpoint tree_eq_dec (a b : tree) {struct a} : {a = b} + {a <> b}.
Proof.
  decide equality;
    auto using string_dec, sym_eq_dec, const_eq_dec, ty_eq_dec, Nat.eq_dec, bool_dec, list_eq_dec, option_eq_dec.
Defined.
