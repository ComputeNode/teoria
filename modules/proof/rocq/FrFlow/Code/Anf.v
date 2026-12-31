(** Code in A-normal form, as data, and the program a statement is.

    Each method, initialiser of a class, lambda and argument passed by name of the code is a function (`func`):
    its parameters and a statement (`stmt`). What the code reads of its TASTy is already read: a name is the
    local it is bound to, a field, a method, an object or a definition from outside; an argument is given
    evaluated or as a thunk; a pattern is the tests it makes.

    The statements are in A-normal form (Flanagan, Sabry, Duba and Felleisen, PLDI 1993; with nested `Bind`s it
    is the monadic normal form of Danvy, 2003): the operands of an operation are values (`atom`), and the order
    of evaluation is the order of `Bind`. `Return` and `Bind` are the unit and the bind of a monad; `Op` is one
    operation; `Join` and `Jump` are a join point and a jump to it.

    The meaning of a statement is the program of the machine it is (`run`), in an environment (`environment`): one
    equation for each form of statement. `Bind` is one program after another, `While` the machine's loop, `Try`
    a function on what its body gives. A variable that is not in scope is no value: a statement that needs one
    goes wrong.

    The operations (`prim`) are the machine's: a field read or written, an object made, a call. What each does
    is said once, in `Prims.v`, as a program of the machine's operations. *)

From Stdlib Require Import String List ZArith Bool.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value FrFlow.Scala.Meaning.
Require Import FrFlow.Scala.Library FrFlow.Code.Outside.
Require FrFlow.Code.Prims.
Import ListNotations.
Open Scope string_scope.
Open Scope meaning_scope.
Set Warnings "-register-all".

(** ** The data *)

(** What a statement names without doing anything: a local, a value written in the code, some of them in
    order, a closure or a thunk with the variables it captures (`more`: and those the function that makes it
    captured itself), or a captured variable. *)
Inductive atom :=
  | AVar (x : string)
  | AVal (v : val)
  | AList (vs : list atom)
  | AClosure (stub : tree) (captures : list (string * atom)) (more : bool)
  | AThunk (function : sym) (captures : list (string * atom)) (more : bool)
  | ACaptured (key : string).

(** An operation, on what the atoms name. *)
Inductive prim :=
  | PCallExtern (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | PCallOverride (s : sym) (on : atom) (targs : list ty) (args : list atom)
  | PEq (a b : atom)
  | PNe (a b : atom)
  | PRefEq (a b : atom)
  | PInstanceOf (a : atom) (t : ty)
  | PCast (a : atom) (t : ty)
  | PGetVar (a : atom)
  | PGetField (a : atom) (name : string)
  | PSetField (a : atom) (name : string) (b : atom)
  | PCallMethod (s : sym) (on : atom) (args : list atom)
  | PModule (cls : string)
  | PNewVar (cls : string) (a : atom)
  | PSetVar (x a : atom)
  | PApply (f : atom) (args : list atom)
  | PNew (cls : string) (captures : list (string * atom)) (more : bool) (args : list atom)
  | PInit (cls : string) (this : atom) (args : list atom)
  | PReturnFrom (a : atom) (from : string)
  | PRethrow (thrown : string)
  | PMatchError.

(** A statement: code in A-normal form. *)
Inductive stmt :=
  | Return (a : atom)                                       (* the result: the unit of the monad *)
  | Bind (x : string) (p next : stmt)                       (* val x = p ; next *)
  | Op (p : prim)                                           (* one operation *)
  | If (a : atom) (yes no : stmt)
  | Unapply (n : nat) (a : atom) (names : list string) (found missed : stmt)
  | Join (x : string) (shared next : stmt)                  (* a join point: `shared`, under a name `next` jumps to *)
  | Jump (x : string)
  | Abort (why : string)                                    (* code with no meaning here: anything may happen *)
  | Try (body : stmt) (handler : option (string * string * stmt)) (finalizer : option stmt)
  | While (c body : stmt).

(** ** The environment *)

(** The environment: the variables the function captures, what its locals hold, the exceptions its handlers caught
    and the join points in scope. A join point is the program of its statement at the place it was declared at:
    a jump to it runs that program, so a join point is lexically scoped. *)
Record environment := Environment {
  e_captured : scope;
  e_locals : scope;
  e_exns : list (string * exn);
  e_joins : list (string * program (outcome val)) }.

(** What a list of named things holds under a name: the first. *)
Fixpoint assoc {A : Type} (xs : list (string * A)) (k : string) : option A :=
  match xs with
  | [] => None
  | (k', a) :: rest => if String.eqb k' k then Some a else assoc rest k
  end.

(** The environment with one more local: `x` holds `v`. *)
Definition with_val (env : environment) (x : string) (v : val) : environment :=
  Environment (e_captured env) ((x, v) :: e_locals env) (e_exns env) (e_joins env).
(** The environment with one more caught exception: `x` names `e`. *)
Definition with_exn (env : environment) (x : string) (e : exn) : environment :=
  Environment (e_captured env) (e_locals env) ((x, e) :: e_exns env) (e_joins env).
(** The environment with one more join point: a jump to `x` runs `shared`. *)
Definition with_join (env : environment) (x : string) (shared : program (outcome val)) : environment :=
  Environment (e_captured env) (e_locals env) (e_exns env) ((x, shared) :: e_joins env).

(** The environment with several more locals: each name holds the value at its place. *)
Fixpoint with_vals (env : environment) (xs : list string) (vs : list val) : environment :=
  match xs, vs with
  | x :: xs', v :: vs' => with_vals (with_val env x v) xs' vs'
  | _, _ => env
  end.

(** The variables a closure made here captures: `entries`, and with `more` those this function captured. *)
Definition captured_scope (env : environment) (entries : scope) (more : bool) : scope :=
  (entries ++ (if more then e_captured env else []))%list.

(** What an atom names. *)
Fixpoint eval_atom (env : environment) (a : atom) : val :=
  match a with
  | AVar x => match lookup (e_locals env) x with Some v => v | None => VUnit end   (* in scope: `bound` *)
  | AVal v => v
  | AList vs => VList (map (eval_atom env) vs)
  | AClosure stub captures more =>
      let entries := map (fun kv => let '(k, a') := kv in (k, eval_atom env a')) captures in
      VCode (Fn stub (captured_scope env entries more) [])
  | AThunk function captures more =>
      let entries := map (fun kv => let '(k, a') := kv in (k, eval_atom env a')) captures in
      VCode (Thunk (Ident function) (captured_scope env entries more))
  | ACaptured key => Prims.captured_value (e_captured env) key
  end.

(** What several atoms name, in order. *)
Definition eval_atoms (env : environment) (xs : list atom) : list val := map (eval_atom env) xs.

(** Whether every variable an atom names is in scope. A statement that evaluates an atom that names a variable
    out of scope goes wrong (`run`): `eval_atom` is asked for no such atom. *)
Fixpoint bound (env : environment) (a : atom) : bool :=
  match a with
  | AVar x => match lookup (e_locals env) x with Some _ => true | None => false end
  | AVal _ => true
  | AList vs => forallb (bound env) vs
  | AClosure _ kept _ | AThunk _ kept _ => forallb (fun kv => let '(_, a') := kv in bound env a') kept
  | ACaptured key => match lookup (e_captured env) key with Some _ => true | None => false end
  end.

(** The atoms an operation is on. *)
Definition prim_atoms (p : prim) : list atom :=
  match p with
  | PCallExtern _ on _ args | PCallOverride _ on _ args | PCallMethod _ on args | PApply on args
  | PInit _ on args => on :: args
  | PEq a b | PNe a b | PRefEq a b | PSetField a _ b | PSetVar a b => [a; b]
  | PInstanceOf a _ | PCast a _ | PGetVar a | PGetField a _ | PNewVar _ a | PReturnFrom a _ => [a]
  | PNew _ kept _ args => (map snd kept ++ args)%list
  | PModule _ | PRethrow _ | PMatchError => []
  end.

(** The variables a closure or an object made here captures, each with what its atom names. *)
Definition eval_captures (env : environment) (kept : list (string * atom)) (more : bool) : scope :=
  captured_scope env (map (fun kv => let '(k, a) := kv in (k, eval_atom env a)) kept) more.

(** ** The program a statement is *)

(** Code with no meaning, reached: the run has gone wrong (`stuck`, the machine's `Chaos`). *)
Definition unbound : program (outcome val) := stuck "a variable that is not in scope".

(** `try`: the body; an exception it throws is bound, as the object it is, for the handler. *)
Definition catching (body : program (outcome val)) (handler : exn -> val -> program (outcome val)) :
    program (outcome val) :=
  and_then body (fun o =>
    match o with
    | Threw x => v <~ exn_val x ;; handler x v
    | _ => Done o
    end).

(** `finally`: the body, then the finaliser however the body ended; the result is the body's, unless the
    finaliser throws or returns from the method. *)
Definition finally (body last : program (outcome val)) : program (outcome val) :=
  and_then body (fun o => and_then last (fun o' => match o' with Ok _ => Done o | _ => Done o' end)).

(** One turn of `while`: the condition, then the body where it holds. `inl` is another turn, `inr` what the
    loop gives. *)
Definition turn (condition body : program (outcome val)) (_ : unit) :
    Machine.program code obj (unit + outcome val) :=
  and_then condition (fun o =>
    match o with
    | Ok (VBool true) => and_then body (fun o' => match o' with Ok _ => Done (inl tt) | _ => Done (inr o') end)
    | Ok (VBool false) => Done (inr (Ok VUnit))
    | Ok _ => and_then (stuck "a condition that gave no truth value") (fun o' => Done (inr o'))
    | _ => Done (inr o)
    end).

Section Run.

  Variable T : table.

  (** What an operation does: a program of the machine's operations (`Prims.v`). *)
  Definition exec_prim (env : environment) (p : prim) : program (outcome val) :=
    match p with
    | PCallExtern s on targs args => Prims.call_extern T s (eval_atom env on) targs (eval_atoms env args)
    | PCallOverride s on targs args => Prims.call_override T s (eval_atom env on) targs (eval_atoms env args)
    | PEq a b => Prims.eq_ T (eval_atom env a) (eval_atom env b)
    | PNe a b => Prims.ne_ T (eval_atom env a) (eval_atom env b)
    | PRefEq a b => Prims.ref_eq T (eval_atom env a) (eval_atom env b)
    | PInstanceOf a t => Prims.instance_of T (eval_atom env a) t
    | PCast a t => Prims.cast T (eval_atom env a) t
    | PGetVar a => Prims.get_var T (eval_atom env a)
    | PGetField a name => Prims.get_field T (eval_atom env a) name
    | PSetField a name b => Prims.set_field T (eval_atom env a) name (eval_atom env b)
    | PCallMethod s on args => Prims.call_method T s (eval_atom env on) (eval_atoms env args)
    | PModule cls => Prims.module_obj T cls
    | PNewVar cls a => Prims.new_var T cls (eval_atom env a)
    | PSetVar x a => Prims.set_var T (eval_atom env x) (eval_atom env a)
    | PApply f args => Prims.apply_ T (eval_atom env f) (eval_atoms env args)
    | PNew cls kept more args => Prims.new_ T cls (eval_captures env kept more) (eval_atoms env args)
    | PInit cls this args => Prims.init_ T cls (eval_atom env this) (eval_atoms env args)
    | PReturnFrom a from => Prims.return_from T (eval_atom env a) from
    | PRethrow thrown =>
        match assoc (e_exns env) thrown with
        | Some x => Prims.rethrow T x
        | None => stuck "what was thrown, where nothing was"
        end
    | PMatchError => Prims.match_error T
    end.

  (** The program of a statement, in an environment, given the program of each statement inside it (`run`):
      one equation for each form of statement. *)
  Definition statement (run : environment -> stmt -> program (outcome val)) (env : environment) (s : stmt) :
      program (outcome val) :=
    match s with
    | Return a => if bound env a then ok (eval_atom env a) else unbound
    | Bind x p next => v <~ run env p ;; run (with_val env x v) next
    | Op p => if forallb (bound env) (prim_atoms p) then exec_prim env p else unbound
    | If a yes no =>
        if negb (bound env a) then unbound else
        match eval_atom env a with
        | VBool true => run env yes
        | VBool false => run env no
        | _ => stuck "a condition that gave no truth value"
        end
    | Unapply n a names found missed =>
        if negb (bound env a) then unbound else
        parts <~ Prims.unapplied T n (eval_atom env a) ;;
        match parts with
        | Some vs =>
            if Nat.eqb (List.length vs) (List.length names) then run (with_vals env names vs) found
            else stuck "a pattern with more or fewer parts than the value"
        | None => run env missed
        end
    | Join x shared next => run (with_join env x (run env shared)) next
    | Jump x => match assoc (e_joins env) x with Some shared => shared | None => stuck "a jump to no join point" end
    | Abort why => stuck why
    | Try body handler last =>
        let tried :=
          match handler with
          | Some (thrown, caught, h) =>
              catching (run env body) (fun x v => run (with_val (with_exn env thrown x) caught v) h)
          | None => run env body
          end in
        match last with Some f => finally tried (run env f) | None => tried end
    | While c body => Loop (turn (run env c) (run env body)) tt (fun o => Done o)
    end.

  (** The program of a statement, in an environment: `statement`, of itself for the statements inside. *)
  Fixpoint run (env : environment) (s : stmt) : program (outcome val) := statement run env s.

  (** The equation of `run`: the program of a statement is `statement` of it, with `run` for the statements
      inside. The proofs take each step of the code by this equation (`Walk.anf_step`). *)
  Lemma run_statement (env : environment) (s : stmt) : run env s = statement run env s.
  Proof. destruct s; reflexivity. Qed.

End Run.

(** ** The functions of some code *)

(** A function of the code: its parameters, and its body. *)
Record func := Func { f_params : list string; f_body : stmt }.

(** The functions of some code, as a table: each method with its definition's name, each initialiser with its
    class, each value of a class that is computed once with its definition's name, each lambda and each thunk
    with the function's name, which the value holds in the place of a body. *)
Record functions := Functions {
  code_methods : list (sym * func);
  code_initialisers : list (string * func);
  code_lazy_values : list (sym * func);
  code_lambdas : list (sym * func);
  code_thunks : list (sym * func) }.

(** The function a table has under a name: the first. *)
Fixpoint listed {K : Type} (same : K -> K -> bool) (name : K) (entries : list (K * func)) : option func :=
  match entries with
  | [] => None
  | (k, f) :: rest => if same name k then Some f else listed same name rest
  end.

(** The function of a method. *)
Definition fn_method (u : functions) (s : sym) : option func := listed sym_eqb s (code_methods u).
(** The function of a class's initialiser. *)
Definition fn_init (u : functions) (cls : string) : option func := listed String.eqb cls (code_initialisers u).
(** The function of a value of a class that is computed once. *)
Definition fn_lazy (u : functions) (s : sym) : option func := listed sym_eqb s (code_lazy_values u).
(** The function of a lambda. *)
Definition fn_lambda (u : functions) (s : sym) : option func := listed sym_eqb s (code_lambdas u).
(** The function of a thunk: an argument passed by name. *)
Definition fn_thunk (u : functions) (s : sym) : option func := listed sym_eqb s (code_thunks u).

(** The names a generated file gives the classes of the code and their methods (`CodeNames`), unfolded where a
    proof enters a method (`Alone.alone_enter`). *)
Create HintDb frflow_code.

(** The environment a function begins in: the variables it captures, `this` where it is called on an object,
    and its parameters bound to the arguments. *)
Definition entry (this : option val) (sc : scope) (params : list string) (args : list val) : environment :=
  with_vals (Environment sc (match this with Some on => [("this", on)] | None => [] end) [] []) params args.

(** A function begun, given the program of each statement (`run`): the program of its body in the environment
    it begins in. A call that gives other than as many arguments as the function has parameters goes wrong. *)
Definition entering (run : environment -> stmt -> program (outcome val)) (this : option val) (sc : scope)
  (args : list val) (f : func) : program (outcome val) :=
  if Nat.eqb (List.length args) (List.length (f_params f))
  then run (entry this sc (f_params f) args) (f_body f)
  else stuck "a call given other than what the definition takes".

(** A function of the code begun: the program of its body, its parameters bound. *)
Definition enter (T : table) (this : option val) (sc : scope) (args : list val) (f : func) :
    program (outcome val) :=
  entering (run T) this sc args f.

(** The equation of `enter`, which the proofs begin a function by (`Walk.anf_step`). *)
Lemma enter_entering T this sc args f : enter T this sc args f = entering (run T) this sc args f.
Proof. reflexivity. Qed.

(** Where Rocq compares two programs it unfolds `run` and `enter` after everything else: unfolding them runs
    the code, and what they are compared with is most often what a step of the code left of them. *)
Strategy 1 [run enter].

(** A function begun on an object: with `this`, and the variables the object captured. *)
Definition on_object (T : table) (on : val) (args : list val) (s : func) : program (outcome val) :=
  sc <~ Prims.captured T on ;; enter T (Some on) sc args s.

(** What a function made where it is written runs: the function of its definition, begun with the variables
    in scope where it was made. *)
Definition closure (T : table) (u : functions) (c : code) : option (val -> program res) :=
  match c with
  | Fn d sc _ =>
      match body_of d with
      | Some (Ident s) => option_map (fun b arg =>
          leave (key (def_sym d)) (enter T None sc (match arg with VList vs => vs | _ => [] end) b))
          (fn_lambda u s)
      | _ => None
      end
  | Thunk (Ident s) sc => option_map (fun b _ => leave "" (enter T None sc [] b)) (fn_thunk u s)
  | _ => None
  end.

(** A member that the class of the object it is called on has no definition of: the object comes from outside
    the code (a structure given no class), and the call is a call of a definition from outside, one operation
    named by the member's label, on the object and the arguments (`Outside.called`). *)
Definition outside_member (s : sym) (on : val) (args : list val) : program res :=
  match s with
  | Member owner name signature => leave "" (perform (ExtCall 0 (label owner name signature) (on :: args)))
  | _ => stuck_call (cat "a method the object's class does not have: " (key s))
  end.

(** A member of an object, called. A method is the function of the definition the object's class has for it.
    A value of the class is read; one computed once is computed by its function the first time. A function
    used as an object with one method is applied: the call runs the function, as the one call it is on the
    JVM. A member the object's class does not define is a call outside the code (`outside_member`). Where the
    code has no function for what the class defines, anything may happen. *)
Definition member (T : table) (u : functions) (s : sym) (on : val) (args : list val) : program res :=
  match on with
  | VCode f =>
      match closure T u f with
      | Some p => p (VList args)
      | None => stuck_call "a call of what the code has no function for"
      end
  | _ =>
      match class_of_object on with
      | Some cls =>
          match impl T cls s with
          | Some d =>
              match fn_method u (def_sym d) with
              | Some b => leave (key (def_sym d)) (on_object T on args b)
              | None => stuck_call (cat "a method the code has no statement for: " (key s))
              end
          | None =>
              let name := match s with Member _ n _ => n | _ => "" end in
              match named T cls name, on with
              | Some (ValDef x flags _ (Some _)), VObj (Ref _ r) =>
                  if flagged "Lazy" flags then
                    match fn_lazy u x with
                    | Some b => leave "" (lazily r name OfMember (on_object T on [] b))
                    | None => stuck_call (cat "a value computed once that the code has no statement for: " (key s))
                    end
                  else leave "" (get_field on name)
              | Some (ValDef _ _ _ None), _ => leave "" (get_field on name)
              | _, _ => outside_member s on args
              end
          end
      | None => stuck_call (cat "a method of the program called on what is no object of it: " (key s))
      end
  end.

(** What a call runs: the function it names. *)
Definition bodies (T : table) (u : functions) (c : code) : option (val -> program res) :=
  match c with
  | Method s => Some (fun arg =>
      match arg with
      | VList (on :: args) => member T u s on args
      | _ => stuck_call "a method called on nothing"
      end)
  | Bound s on => Some (fun _ => member T u s on [])
  | Init cls => option_map (fun b arg =>
      match arg with
      | VList (this :: args) => leave "" (on_object T this args b)
      | _ => stuck_call "an initialiser called on no object"
      end) (fn_init u cls)
  | Fn _ _ _ | Thunk _ _ => closure T u c
  end.
