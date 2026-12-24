(** The machine, run with the tracing interpreter, and each step written out as an event of an execution.

    A thread here is a thread of the machine (`Machine.running`): its program is the one the tracing interpreter
    (`Jvm/Tracing.v`) leaves, in which each call is followed by its mark. Beside it are kept the calls the thread
    is in that are events of an execution, each with its number (`seat`). Nothing else is kept of a thread: what
    a call does when it is answered is in the thread's program, after the call's mark.

    A turn of a thread (`turn`) takes the machine's steps up to the first that is an event: the turn of a loop,
    a call the execution has no event for (`Conforms.settles`) and the mark of such a call are steps with no
    event. The step that is an event is checked as an execution has it (`Frames.op_ok`, `Checks.agreed`); a step
    that is not so stops the run, saying why.

    `run_observed` runs the threads in turn and gives the events with how the run ended. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine FrFlow.Jvm.Tracing.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Scala.Run.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk FrFlow.Code.Witness.
Require Import FrFlow.Bridge.Names FrFlow.Bridge.Checks FrFlow.Bridge.Frames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** What a started thread does once what it was made to run has given `r`: it is not alive, and has given `r`. *)
Definition leaves (r : res) : program res := Perform ThreadExit (fun _ => Done r).

Section Observed.

  Variable T : table.
  Variable known : classes.

  (** What the library runs for a call named by its label. *)
  Variable named : string -> list val -> option (program res).

  (** What a call runs: the program the code has for it (`Conforms.run`). *)
  Local Abbreviation run := (Conforms.run known).

  (** ** Threads *)

  (** A thread of the machine, with what is kept beside it. `Fresh`: started, and not yet run. `Going`: running
      `left`, in the calls `calls` that are events, the last made first, each with its number. `Left`: ended. *)
  Inductive seat :=
    | Fresh (t : tid) (left : program res)
    | Going (t : tid) (left : program res) (calls : list (nat * call))
    | Left (t : tid) (gave : res).

  (** The thread of the machine a seat holds. *)
  Definition thread_of (s : seat) : Machine.running code obj :=
    match s with
    | Fresh t p | Going t p _ => Machine.Running t p
    | Left t r => Machine.Ended t r
    end.

  (** The call a thread is in: the last made of its calls that are events, or its first, made by nothing of the
      execution. *)
  Definition top_of (calls : list (nat * call)) : call :=
    match calls with (_, c) :: _ => c | [] => CallOf (-1) Root end.

  (** The mark at the head of a program: the call's number, what the call gave, and what follows the mark. *)
  Definition mark_of {X : Type} (o : op X) : (X -> program res) -> option (nat * res * program res) :=
    match o in Machine.op _ _ X return (X -> program res) -> option (nat * res * program res) with
    | CallEnded c x => fun k => Some (c, x, k tt)
    | _ => fun _ => None
    end.

  (** Whether the operation is the one a thread ends by. *)
  Definition is_exit {X : Type} (o : op X) : bool := match o with ThreadExit => true | _ => false end.

  (** What a thread gave, where it has just ended: it is in no call that is an event, the operation was the one
      a thread ends by, and nothing is left of its program. *)
  Definition gave_at_exit {X : Type} (calls : list (nat * call)) (o : op X) (rest : program res) : option res :=
    match calls, is_exit o, rest with
    | [], true, Done r => Some r
    | _, _, _ => None
    end.

  (** What follows the operation a thread begins by, given what the thread was made to run. *)
  Definition body_then {X : Type} (o : op X) : (X -> program res) -> option (code -> program res) :=
    match o in Machine.op _ _ X return (X -> program res) -> option (code -> program res) with
    | ThreadBody => fun k => Some k
    | _ => fun _ => None
    end.

  (** A call of the closure `c` begun as the tracing interpreter begins it, the `count`-th call of the run: what
      the call runs, its mark, and what follows. *)
  Definition begun_call (count : nat) (c : code) (arg : val) (k : res -> program res) : program res :=
    and_then (and_then (run c arg) (ended count)) k.

  (** The call a program stands at, begun: the `count`-th call of the run. *)
  Definition call_begun (count : nat) (p : program res) : option (program res) :=
    match p with Call c arg k => Some (begun_call count c arg k) | _ => None end.

  (** The threads an operation starts. *)
  Definition started_seats {X : Type} (σ : state) (o : op X) : list seat :=
    match o with
    | ThreadStart u =>
        match s_th σ u with
        | Some (Thread c TNew _) => [Fresh u thread_main]
        | _ => []
        end
    | _ => []
    end.

  (** ** One turn *)

  Inductive turned :=
    | Turned (s : seat) (σ : state) (count : nat) (refs : list (Z * val)) (new : list seat) (e : Event)
    | Waited
    | Refused (why : string).

  (** The turn, where the check passed; else no turn, saying why. *)
  Definition checked (ok : bool) (why : string) (s : turned) : turned := if ok then s else Refused why.

  (** A call made at `w` by the thread `t` (named `a`) in the calls `calls`, the `number`-th call of the run:
      the thread goes on with `p`; the event shows the values `shown`. `count` is how many calls have begun. *)
  Definition pushed (w : Z) (σ : state) (refs : list (Z * val)) (t : tid) (a : Value) (calls : list (nat * call))
      (number count : nat) (kd : kind) (p : program res) (m : string) (shown : list val) : turned :=
    let refs1 := extend refs shown in
    checked (placed_in σ shown) unplaced
      (Turned (Going t p ((number, CallOf w kd) :: calls)) σ count refs1 []
         (Event_Invoke a (Some (made (top_of calls))) (Invocation_mk m (map (name_of refs1) shown)))).

  (** A call of the method `s` on `on`, begun as `p`. Where the call is of a function taken as an object with
      one method, what it runs is a call of that function, which is begun too: an execution has one call there. *)
  Definition method_called (w : Z) (σ : state) (refs : list (Z * val)) (t : tid) (a : Value)
      (calls : list (nat * call)) (count : nat) (p : program res) (s : sym) (on : val) (args : list val) : turned :=
    let act := method_act known s on args in
    let shown := receiver on ++ args in
    checked (agreed T known (label_of s) shown (Some act)) (disagreement T known (label_of s) shown (Some act))
      (match act with
       | AsMethod _ _ _ => pushed w σ refs t a calls count (S count) (Meth s) p (label_of s) shown
       | AsFunction _ _ =>
           match call_begun (S count) p with
           | Some p' => pushed w σ refs t a calls count (S (S count)) (Meth s) p' (label_of s) shown
           | None => Refused "a function taken as an object, called by what is no call of it"
           end
       end).

  (** One turn of a thread that runs `p` in the calls `calls`, at the moment `w`: the machine's steps up to the
      first that is an event, the event, and what the thread, the state and the references become; or it waits;
      or why it has no turn. `next` is a number no thread and no object has, `count` how many calls have begun. *)
  Fixpoint turn (fuel : nat) (w : Z) (next : nat) (σ : state) (count : nat) (refs0 : list (Z * val)) (t : tid)
      (p : program res) (calls : list (nat * call)) : turned :=
    match fuel with
    | O => Refused "too many steps that are no event"
    | S fuel' =>
        let refs := extend refs0 [VTid t] in
        let a := name_of refs (VTid t) in
        let top := top_of calls in
        match p with
        | Done _ => Refused "a thread that ended without leaving"
        | Loop body s k => turn fuel' w next σ count refs0 t (unfold_loop body s k) calls
        | Call c arg k =>
            let p' := begun_call count c arg k in
            match c, arg with
            | Init _, _ | Thunk _ _, VList [] => turn fuel' w next σ (S count) refs0 t p' calls
            | Method s, VList (on :: args) => method_called w σ refs t a calls count p' s on args
            | Fn _ _ _, _ | Thunk _ _, _ =>
                let m := match c, arg with Thunk _ _, VUnit => by_name_apply | _, _ => function_apply end in
                let act := AsFunction c (arguments arg) in
                checked (agreed T known m (VCode c :: arguments arg) (Some act))
                  (disagreement T known m (VCode c :: arguments arg) (Some act))
                  (pushed w σ refs t a calls count (S count) Func p' m (VCode c :: arguments arg))
            | _, _ => Refused "a call of what is no method and no function"
            end
        | Perform o k =>
            match mark_of o k with
            | Some (c, x, rest) =>
                match calls with
                | (n, answered) :: under =>
                    if Nat.eqb c n then
                      let refs1 := extend refs (mentioned x) in
                      checked (outside_ (top_of under) || typed_ok known answered x)
                        "a result that is not of the type its call gives"
                        (checked (placed_in σ (mentioned x)) unplaced
                           (Turned (Going t rest under) σ count refs1 []
                              (Event_Respond a (made answered) (response refs1 x) [])))
                    else turn fuel' w next σ count refs0 t rest calls
                | [] => turn fuel' w next σ count refs0 t rest calls
                end
            | None =>
                match labelled_call o k with
                | Some (label, args, k') =>
                    match named label args with
                    | Some lp =>
                        checked (agreed T known label args None) (disagreement T known label args None)
                          (pushed w σ refs t a calls count (S count) (Outer label)
                             (and_then (and_then lp (ended count)) k') label args)
                    | None => Refused (cat "a call from outside with no meaning in the library: " label)
                    end
                | None =>
                    if outside_ top || is_said o then
                      match oprun t next o σ with
                      | Did x σ' =>
                          match gave_at_exit calls o (k x) with
                          | Some r =>
                              let refs1 := extend refs (mentioned r) in
                              checked (placed_in σ' (mentioned r)) unplaced
                                (Turned (Left t r) σ' count refs1 [] (Event_Respond a (-1) (response refs1 r) []))
                          | None =>
                              let refs1 := extend refs (op_vals σ' o x) in
                              checked (op_ok T known top σ o x) "an operation on an object that an execution has not"
                                (checked (op_inside T top σ' o)
                                   "an operation on an object of the code, outside its calls"
                                (checked (placed_in σ' (op_vals σ' o x)) unplaced
                                   (Turned (Going t (k x) calls) σ' count refs1 (started_seats σ o)
                                      (op_said T a (made top) σ' refs1 o x))))
                          end
                      | Run.Waits => Waited
                      | Cannot why => Refused why
                      end
                    else Refused "an operation that is no event, in a call of the code"
                end
            end
        end
    end.

  (** How many steps with no event a turn takes at most. *)
  Definition patience : nat := 1000.

  (** The first turn of a started thread: it reads what it was made to run, and calls it. A thread made for a
      method of an object calls that method on it. *)
  Definition first_turn (w : Z) (next : nat) (σ : state) (count : nat) (refs0 : list (Z * val)) (t : tid)
      (p : program res) : turned :=
    match p with
    | Perform o k =>
        match body_then o k, s_th σ t with
        | Some k', Some th =>
            match k' (t_code th) with
            | Call (Bound s on) arg k1 =>
                let refs := extend refs0 [VTid t] in
                method_called w σ refs t (name_of refs (VTid t)) [] count
                  (begun_call count (Bound s on) arg k1) s on []
            | p' => turn patience w next σ count refs0 t p' []
            end
        | _, _ => Refused "a thread that does not begin by what it was made to run"
        end
    | _ => Refused "a thread that does not begin by what it was made to run"
    end.

  (** One turn of a seat. *)
  Definition turn_of (w : Z) (next : nat) (σ : state) (count : nat) (refs : list (Z * val)) (s : seat) : turned :=
    match s with
    | Fresh t p => first_turn w next σ count refs t p
    | Going t p calls => turn patience w next σ count refs t p calls
    | Left _ _ => Waited
    end.

  (** ** Threads in turn *)

  (** The threads that have not ended, each with its place. *)
  Fixpoint alive_seats (seats : list seat) (i : nat) : list (nat * tid) :=
    match seats with
    | [] => []
    | (Fresh t _ | Going t _ _) :: rest => (i, t) :: alive_seats rest (S i)
    | Left _ _ :: rest => alive_seats rest (S i)
    end.

  (** What each thread that has ended gave. *)
  Fixpoint gave_seats (seats : list seat) : list (tid * res) :=
    match seats with
    | [] => []
    | Left t r :: rest => (t, r) :: gave_seats rest
    | _ :: rest => gave_seats rest
    end.

  (** Which thread a turn tries first. *)
  Variable order : nat -> nat.

  (** A turn of some thread, one after another. `past` is the events so far, the last first; the moment is how
      many there are. What it gives: how the run ended, the events in order, and the references they name. *)
  Fixpoint run_observed (fuel : nat) (seats : list seat) (σ : state) (count : nat) (refs : list (Z * val))
      (next turn_ idle : nat) (past : list Event) : verdict * list Event * list (Z * val) :=
    let over (v : verdict) := (v, rev past, refs) in
    match fuel with
    | O => over (Unfinished (gave_seats seats))
    | S fuel' =>
        match alive_seats seats 0 with
        | [] => over (Finished (gave_seats seats) (List.length past))
        | alive =>
            let n := List.length alive in
            if Nat.leb n idle then over (Deadlock (map snd alive) (gave_seats seats) (List.length past)) else
            match nth_error alive (Nat.modulo (order turn_ + idle) n) with
            | Some (i, t) =>
                match nth_error seats i with
                | Some s =>
                    match turn_of (Z.of_nat (List.length past)) next σ count refs s with
                    | Turned s' σ' count' refs' new e =>
                        run_observed fuel' (firstn i seats ++ s' :: skipn (S i) seats ++ new) σ' count' refs'
                          (S next) (S turn_) 0 (e :: past)
                    | Waited => run_observed fuel' seats σ count refs next turn_ (S idle) past
                    | Refused why => over (Stopped why t (List.length past))
                    end
                | None => over (Unfinished (gave_seats seats))
                end
            | None => over (Unfinished (gave_seats seats))
            end
        end
    end.

End Observed.

(** ** A program, started *)

Section Start.

  Variable T : table.
  Variable known : classes.
  Variable named : string -> list val -> option (program res).

  (** The first thread: what `Run.first_thread` does (the object `main` is of, then `main` on it), and then it
      is not alive. *)
  Definition first_seat (main : sym) : seat := Going first (and_then (Run.first_thread T main) leaves) [].

  (** The program run from `main`, for at most `fuel` turns, the threads taking turns as `order` says. *)
  Definition execute (order : nat -> nat) (fuel : nat) (main : sym) : verdict * list Event * list (Z * val) :=
    run_observed T known named order fuel [first_seat main] (state0 T (Method main)) 0 []
      (S (List.length (stateful_modules T))) 0 0 [].

End Start.
