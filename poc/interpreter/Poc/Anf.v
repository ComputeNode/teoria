(** A small language in A-normal form, and the program each term is.

    In A-normal form every argument is a name or a literal (an `atom`), and every computation is named by a
    `Let` before it is used. So the order in which things happen is written in the term.

    `denote` reads a term as a program (`Program.prog`). It gives a call no meaning: a call of `f` is the
    program `Call f args`. What a call runs is said by an interpreter, from the table of functions
    (`body_of`). *)

From Stdlib Require Import String List ZArith.
Require Import Poc.Program.
Import ListNotations.
Local Open Scope string_scope.

(** A name, or a literal value. *)
Inductive atom :=
  | Var (x : string)
  | Lit (v : val).

(** Arithmetic and comparison on whole numbers. *)
Inductive prim := Add | Less.

(** What a `Let` names: a primitive applied, a cell made, read or written, the time, a function called, a
    thread started. *)
Inductive bound :=
  | Prim (p : prim) (a b : atom)
  | Make (a : atom)
  | Read (a : atom)
  | Write (a b : atom)
  | Now
  | CallOf (f : string) (args : list atom)
  | SpawnOf (f : string) (args : list atom).

(** A term: a result; a computation named, then the rest; a choice; a loop, then the rest. *)
Inductive term :=
  | Ret (a : atom)
  | Let (x : string) (b : bound) (rest : term)
  | If (a : atom) (yes no : term)
  | While (condition body rest : term).

(** The values of the names in scope, the latest first. *)
Definition env := list (string * val).

(** The value of a name. *)
Fixpoint lookup (e : env) (x : string) : option val :=
  match e with
  | [] => None
  | (y, v) :: rest => if String.eqb x y then Some v else lookup rest x
  end.

(** The value of an atom. *)
Definition value (e : env) (a : atom) : option val :=
  match a with Var x => lookup e x | Lit v => Some v end.

(** The values of several atoms. *)
Fixpoint values (e : env) (atoms : list atom) : option (list val) :=
  match atoms with
  | [] => Some []
  | a :: rest =>
      match value e a, values e rest with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

(** What a primitive gives. *)
Definition apply_prim (p : prim) (x y : val) : option val :=
  match p, x, y with
  | Add, VInt a, VInt b => Some (VInt (a + b))
  | Less, VInt a, VInt b => Some (VBool (a <? b)%Z)
  | _, _, _ => None
  end.

(** The program of what a `Let` names. *)
Definition run_bound (e : env) (b : bound) : prog val :=
  match b with
  | Prim p a b =>
      match value e a, value e b with
      | Some x, Some y =>
          match apply_prim p x y with Some v => Done v | None => wrong "a primitive on what it is not of" end
      | _, _ => wrong "a name with no value"
      end
  | Make a =>
      match value e a with
      | Some v => Perform (NewCell v) (fun r => Done (VRef r))
      | None => wrong "a name with no value"
      end
  | Read a =>
      match value e a with
      | Some (VRef r) => Perform (ReadCell r) Done
      | _ => wrong "a read of what is no cell"
      end
  | Write a b =>
      match value e a, value e b with
      | Some (VRef r), Some v => Perform (WriteCell r v) (fun _ => Done VUnit)
      | _, _ => wrong "a write to what is no cell"
      end
  | Now => Perform Clock (fun n => Done (VInt n))
  | CallOf f args =>
      match values e args with
      | Some vs => Call f vs Done
      | None => wrong "a name with no value"
      end
  | SpawnOf f args =>
      match values e args with
      | Some vs => Perform (Spawn f vs) (fun u => Done (VThread u))
      | None => wrong "a name with no value"
      end
  end.

(** The program a term is, with the values of the names in scope. *)
Fixpoint denote (e : env) (t : term) : prog val :=
  match t with
  | Ret a => match value e a with Some v => Done v | None => wrong "a name with no value" end
  | Let x b rest => and_then (run_bound e b) (fun v => denote ((x, v) :: e) rest)
  | If a yes no =>
      match value e a with
      | Some (VBool true) => denote e yes
      | Some (VBool false) => denote e no
      | _ => wrong "a choice on what is no truth value"
      end
  | While condition body rest =>
      Loop (fun _ : unit =>
              and_then (denote e condition) (fun c =>
                match c with
                | VBool true => and_then (denote e body) (fun _ => Done (inl tt))
                | VBool false => Done (inr tt)
                | _ => wrong "a loop on what is no truth value"
                end))
           tt (fun _ : unit => denote e rest)
  end.

(** A function: the names of its parameters, and its body. *)
Record function := { params : list string; body : term }.

(** The functions there are, by name. *)
Definition code := string -> option function.

(** The parameters with the values they are given; none where there are more of one than of the other. *)
Fixpoint bind (names : list string) (args : list val) : option env :=
  match names, args with
  | [], [] => Some []
  | x :: names', v :: args' => option_map (cons (x, v)) (bind names' args')
  | _, _ => None
  end.

(** The program a call of `f` with `args` runs: the function's body, with its parameters bound. *)
Definition body_of (C : code) (f : string) (args : list val) : prog val :=
  match C f with
  | Some fn =>
      match bind (params fn) args with
      | Some e => denote e (body fn)
      | None => wrong "a call with more or fewer arguments than parameters"
      end
  | None => wrong "a call of a function there is none of"
  end.
