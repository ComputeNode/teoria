(** The JVM as a program meets it: threads, the heap of the program's objects, and objects of classes from
    outside the program, each known by its protocol.

    A program (`FrFlow.Jvm.Prog`) calls operations. An operation is one step of its thread, taken among the
    steps of other threads: that a field read or a method of a concurrent class is one step is what the memory
    model gives a program with no data race (JLS 17.4.5) and what the classes' documentation says of them.

    - **Threads** are the JVM's own: made, started once, interrupted, joined, ended. `opstep` says what each
      operation on them may do.
    - **An object of the program** is its class and its fields; a field is read and assigned. A `lazy val` and
      the initialisation of a class are entered by one thread at a time (`Enter`).
    - **An object of a class from outside** (an `AtomicBoolean`, a `CompletableFuture`) has a state only its
      methods read, and a `protocol`: for each method, from the object's state and the arguments, what the call
      gives and how it leaves the object, or that it does not return yet. A protocol is what is assumed of the
      class. It is a function, so that a program can be run (`FrFlow.Scala.Run`); where the class may do one of
      several things, the function takes a number that says which, and a step is the function at some number.
    - **Going wrong.** A program whose meaning is not known (`Chaos`), a method called as its protocol does not
      know it, a field read that the object has not: the state is marked (`s_wrong`), and nothing more is said
      of it. A proof shows the mark is never set.

    The machine runs programs with an `interpreter`: what it keeps between steps, what each operation may do,
    and what each call runs: of a closure, and of a definition from outside named by its label. The machine
    reads and changes no state itself. `plain` is the interpreter of the JVM as described above.
    `FrFlow.Jvm.Tracing` makes, of any interpreter, one that also keeps the history of what the threads did.

    Not modelled: a thread ended from outside (`Thread.stop`), errors of the JVM itself (`OutOfMemoryError`,
    `StackOverflowError`), an exception's message, stack and suppressed exceptions. *)

From Stdlib Require Import ZArith List Bool String.
Require Import FrFlow.Jvm.Prog.
Import ListNotations.

Set Implicit Arguments.
Set Warnings "-register-all".

(** Thread identifier: the number a thread is known by. *)
Definition tid := nat.

(** What can be thrown: an exception of the JDK by its class, or an object of a class of the program. *)
Inductive exn :=
  | InterruptedException
  | ExecutionException (cause : exn)
  | IllegalStateException
  | IllegalThreadStateException
  | NullPointerException
  | NoSuchElementException
  | Other (class : string)
  | Thrown (class : string) (r : nat).

(** What is done once, by one thread at a time: a `lazy val` of an object evaluated, one written in a method, a
    class initialised. *)
Inductive once := OfMember | OfMethod | OfClass.

Section Machine.

  (** What is the program's: the closures it makes (`code`), and its data (`obj`). *)
  Variables code obj : Type.

  (** A value: unit, a truth value, a thread, an exception, one of the program's data, a closure, or a list of
      values. *)
  Inductive val :=
    | VUnit
    | VBool (b : bool)
    | VTid (t : tid)
    | VExn (e : exn)
    | VObj (o : obj)
    | VCode (c : code)
    | VList (vs : list val).

  (** ** Threads *)

  (** Thread status: where a thread is in its life: made, started, ended. *)
  Inductive tstatus := TNew | TStarted | TTerminated.

  (** What a thread runs, where it is in its life, its interrupt status. *)
  Record thread := Thread { t_code : code; t_status : tstatus; t_intr : bool }.

  (** ** Objects of classes from outside *)

  (** What a call of a method does. *)
  Inductive reply (S : Type) : Type :=
    | Gives (x : exn + val) (s : S)     (* it returns or throws, and leaves its object so *)
    | Waits                             (* it does not return yet; an interrupt of the caller ends the wait *)
    | Interrupted                       (* it throws InterruptedException and clears the caller's status *)
    | Unknown.                          (* the protocol has no such method, or not of such arguments *)
  Arguments Gives {S} x s.
  Arguments Waits {S}.
  Arguments Interrupted {S}.
  Arguments Unknown {S}.

  (** A class from outside: the methods known of it, the state of an object of it, what a new one is, and what a
      call of each method does
      given the caller, whether the caller is interrupted, the object's state, the arguments, and which of the
      things the class may do it does. *)
  Record protocol := Protocol {
    p_class : string;
    p_methods : list string;
    p_state : Type;
    p_new : list val -> option p_state;
    p_call : string -> tid -> bool -> p_state -> list val -> nat -> reply p_state }.

  (** An object from outside: its protocol and its state. *)
  Record held := Held { h_protocol : protocol; h_state : p_state h_protocol }.

  (** ** The state *)

  (** An object of the program: its class, and its fields, each a name and a value. *)
  Definition object : Type := string * list (string * val).

  (** The machine's state: the threads (`s_th`), the program's objects (`s_obj`) and the objects from outside
      (`s_ext`), each by its number, and why the state has gone wrong, if it has (`s_wrong`). *)
  Record state := State {
    s_th : tid -> option thread;
    s_obj : nat -> option object;
    s_ext : nat -> option held;
    s_wrong : option string }.

  (** Update: the function `f`, but with `v` at `k`. *)
  Definition upd {B : Type} (f : nat -> B) (k : nat) (v : B) : nat -> B :=
    fun x => if Nat.eq_dec x k then v else f x.

  (** Set thread: the state with `th` as the thread `u`. *)
  Definition set_th σ u th := State (upd (s_th σ) u (Some th)) (s_obj σ) (s_ext σ) (s_wrong σ).
  (** Set object: the state with `o` as the program's object at the place `r`. *)
  Definition set_obj σ r o := State (s_th σ) (upd (s_obj σ) r (Some o)) (s_ext σ) (s_wrong σ).
  (** Set external: the state with `h` as the object from outside at the place `r`. *)
  Definition set_ext σ r h := State (s_th σ) (s_obj σ) (upd (s_ext σ) r (Some h)) (s_wrong σ).

  (** The value of the field `name`, if the fields have one so named. *)
  Fixpoint field (fields : list (string * val)) (name : string) : option val :=
    match fields with
    | [] => None
    | (n, v) :: rest => if String.eqb n name then Some v else field rest name
    end.

  (** The fields with `v` as the value of `name`: in the field's place if there is one, else added at the end. *)
  Fixpoint with_field (fields : list (string * val)) (name : string) (v : val) : list (string * val) :=
    match fields with
    | [] => [(name, v)]
    | (n, v0) :: rest => if String.eqb n name then (n, v) :: rest else (n, v0) :: with_field rest name v
    end.

  (** The fields without any named `name`. *)
  Fixpoint without_field (fields : list (string * val)) (name : string) : list (string * val) :=
    match fields with
    | [] => []
    | (n, v0) :: rest => if String.eqb n name then without_field rest name else (n, v0) :: without_field rest name
    end.

  (** ** A field written

      The JVM promises that a program runs as its threads' steps taken one after another only if no run of it
      so has a data race: two threads at the same field, one of them writing it, with nothing that orders
      them (JLS 17.4.5). So a write of a field is two steps here, unless the field is `volatile`: the thread
      marks the field as being written (`ObjMark`), then stores the value (`ObjSet`), which takes the mark
      off. A read or a write of a field that is marked goes wrong. A program of which no run goes wrong
      therefore has no run where a write of a field overlaps another thread's read or write of it.

      A volatile field, a class's being initialised and a lazy value (`Enter`) are written in one step: the
      JVM orders those. *)
  (** Where an object keeps which thread is writing `name`. *)
  Definition writing (name : string) : string := (name ++ "<writing>")%string.
  (** The thread that is writing `name`, if one has marked the field. *)
  Definition writer (fields : list (string * val)) (name : string) : option tid :=
    match field fields (writing name) with Some (VTid u) => Some u | _ => None end.
  (** The fields once `name` is written: its value, and no mark. *)
  Definition written (fields : list (string * val)) (name : string) (v : val) : list (string * val) :=
    without_field (with_field fields name v) (writing name).

  (** A field written is that field's; the others are as they were. *)
  Lemma field_with_same (fields : list (string * val)) (name : string) (v : val) :
    field (with_field fields name v) name = Some v.
  Proof.
    induction fields as [| [n v0] rest IH]; cbn; [rewrite String.eqb_refl; reflexivity |].
    destruct (String.eqb n name) eqn:E; cbn; rewrite E; [reflexivity | exact IH].
  Qed.

  (** A write of the field `n` leaves a field of another name `m` as it was. *)
  Lemma field_with_other (fields : list (string * val)) (n m : string) (v : val) :
    n <> m -> field (with_field fields n v) m = field fields m.
  Proof.
    intros Hne. induction fields as [| [k v0] rest IH]; cbn.
    - destruct (String.eqb_spec n m); [contradiction | reflexivity].
    - destruct (String.eqb_spec k n) as [-> | Hk]; cbn.
      + destruct (String.eqb_spec n m); [contradiction | reflexivity].
      + destruct (String.eqb k m); [reflexivity | exact IH].
  Qed.

  (** The fields without `n` have a field of another name `m` as it was. *)
  Lemma field_without_other (fields : list (string * val)) (n m : string) :
    n <> m -> field (without_field fields n) m = field fields m.
  Proof.
    intros Hne. induction fields as [| [k v0] rest IH]; cbn; [reflexivity |].
    destruct (String.eqb_spec k n) as [-> | Hk]; cbn.
    - destruct (String.eqb_spec n m); [contradiction | exact IH].
    - destruct (String.eqb k m); [reflexivity | exact IH].
  Qed.

  (** Where an object keeps which thread has entered `name`. *)
  Definition entered (name : string) : string := (name ++ "<entered>")%string.
  (** The thread that has entered `name`, if one has. *)
  Definition holder (fields : list (string * val)) (name : string) : option tid :=
    match field fields (entered name) with Some (VTid u) => Some u | _ => None end.

  (** The interrupt status of the thread `t`; not set, of a thread there is not. *)
  Definition interrupted σ (t : tid) : bool :=
    match s_th σ t with Some th => t_intr th | None => false end.

  (** The caller's interrupt status cleared, as a method that throws `InterruptedException` leaves it. *)
  Definition clear_intr σ (t : tid) : state :=
    match s_th σ t with Some th => set_th σ t (Thread (t_code th) (t_status th) false) | None => σ end.

  (** The state with the thread `t` ended; as it was, if there is no such thread. *)
  Definition terminate σ (t : tid) : state :=
    match s_th σ t with Some th => set_th σ t (Thread (t_code th) TTerminated (t_intr th)) | None => σ end.

  (** The state is marked as gone wrong. *)
  Definition went_wrong (σ : state) : Prop := s_wrong σ <> None.

  (** ** The operations *)

  (** An operation, typed by what a call of it gives: an exception or a result. `Chaos` gives anything. *)
  Inductive op : Type -> Type :=
    (* threads *)
    | CurrentThread : op (exn + tid)                         (* Thread.currentThread() *)
    | NewThread (c : code) : op (exn + tid)                  (* ThreadFactory.newThread(runnable) *)
    | ThreadStart (u : tid) : op (exn + unit)                (* thread.start() *)
    | ThreadBody : op code                                   (* Thread.run(): what this thread was made to run *)
    | ThreadExit : op unit                                   (* this thread ends *)
    | ThreadInterrupt (u : tid) : op (exn + unit)            (* thread.interrupt() *)
    | ThreadJoin (u : tid) : op (exn + unit)                 (* thread.join() *)
    | ThreadSleep : op (exn + unit)                          (* Thread.sleep(millis) *)
    | ThreadInterrupted : op (exn + bool)                    (* Thread.interrupted() *)
    | ThreadYield : op (exn + unit)                          (* Thread.yield() *)
    | Park : op (exn + unit)                                 (* LockSupport.park() *)
    | NanoTime : op (exn + Z)                                (* System.nanoTime() *)
    (* an object of the program *)
    | ObjNew (cls : string) (fields : list (string * val)) : op (exn + nat)
    | ObjGet (r : nat) (name : string) : op (exn + val)
    | ObjMark (r : nat) (name : string) : op (exn + unit)   (* the first step of a write that is not volatile *)
    | ObjSet (r : nat) (name : string) (v : val) : op (exn + unit)
    | ObjClass (r : nat) : op (exn + string)
    | Enter (r : nat) (name : string) (what : once) : op (exn + option val)
    (* an object of a class from outside *)
    | ExtNew (p : protocol) (args : list val) : op (exn + nat)
    | ExtCall (r : nat) (method : string) (args : list val) : op (exn + val)
    (* the mark an interpreter may put after what a call runs: the call numbered `c` gave `r` *)
    | CallEnded (c : nat) (r : exn + val) : op unit
    (* a program with no meaning *)
    | Chaos (X : Type) (what : string) : op X.

  (** What one call may do, made by thread `t` in state `σ`: its result and the state it leaves. No step: the
      call does not return yet. *)
  Definition opstep (t : tid) (X : Type) (o : op X) : state -> X -> state -> Prop :=
    match o in op X return state -> X -> state -> Prop with

    | CurrentThread => fun σ x σ' => x = inr t /\ σ' = σ

    (* A thread that did not exist, not started, not interrupted. *)
    | NewThread c => fun σ x σ' => exists u,
        s_th σ u = None /\ x = inr u /\ σ' = set_th σ u (Thread c TNew false)

    (* A thread not started starts; any other throws IllegalThreadStateException. *)
    | ThreadStart u => fun σ x σ' =>
        match s_th σ u with
        | Some (Thread c TNew i) => x = inr tt /\ σ' = set_th σ u (Thread c TStarted i)
        | _ => x = inl IllegalThreadStateException /\ σ' = σ
        end

    (* What a thread runs is what it was made with. *)
    | ThreadBody => fun σ x σ' =>
        match s_th σ t with
        | Some th => x = t_code th /\ σ' = σ
        | None => went_wrong σ'
        end

    (* The thread is not alive from here on. *)
    | ThreadExit => fun σ x σ' => σ' = terminate σ t

    (* The status of a started thread is set. Of a thread not alive the documentation says it "need not have any
       effect": it is set or left. *)
    | ThreadInterrupt u => fun σ x σ' => x = inr tt /\
        match s_th σ u with
        | Some (Thread c TStarted i) => σ' = set_th σ u (Thread c TStarted true)
        | Some (Thread c s i) => σ' = set_th σ u (Thread c s true) \/ σ' = σ
        | None => σ' = σ
        end

    (* Returns once the thread is not alive (JLS 17.4.5: its actions come before the return); or the caller,
       interrupted, throws InterruptedException with its status cleared. *)
    | ThreadJoin u => fun σ x σ' =>
        (x = inr tt /\ σ' = σ /\
           match s_th σ u with Some (Thread _ TStarted _) => False | _ => True end) \/
        (x = inl InterruptedException /\ interrupted σ t = true /\ σ' = clear_intr σ t)

    (* Returns, or the caller, interrupted, throws. Nothing is assumed of time. *)
    | ThreadSleep => fun σ x σ' =>
        (x = inr tt /\ σ' = σ) \/
        (x = inl InterruptedException /\ interrupted σ t = true /\ σ' = clear_intr σ t)

    (* The caller's status, cleared. *)
    | ThreadInterrupted => fun σ x σ' => x = inr (interrupted σ t) /\ σ' = clear_intr σ t

    (* A hint to the scheduler. *)
    | ThreadYield => fun σ x σ' => x = inr tt /\ σ' = σ

    (* Returns when unparked, when the caller is interrupted, or "spuriously (that is, for no reason)": it is
       taken to return at any time. *)
    | Park => fun σ x σ' => x = inr tt /\ σ' = σ

    (* Some number. *)
    | NanoTime => fun σ x σ' => exists z, x = inr z /\ σ' = σ

    (* An object of the program: a place that held none. *)
    | ObjNew cls fields => fun σ x σ' => exists r, s_obj σ r = None /\ x = inr r /\ σ' = set_obj σ r (cls, fields)
    | ObjGet r name => fun σ x σ' =>
        match s_obj σ r with
        | Some (cls, fields) =>
            match writer fields name, field fields name with
            | None, Some v => x = inr v /\ σ' = σ
            | _, _ => went_wrong σ'                     (* no such field; or a read of a field being written *)
            end
        | None => went_wrong σ'
        end
    | ObjMark r name => fun σ x σ' =>
        match s_obj σ r with
        | Some (cls, fields) =>
            match writer fields name with
            | None => x = inr tt /\ σ' = set_obj σ r (cls, with_field fields (writing name) (VTid t))
            | Some _ => went_wrong σ'                   (* two writes of a field at once *)
            end
        | None => went_wrong σ'
        end
    | ObjSet r name v => fun σ x σ' =>
        match s_obj σ r with
        | Some (cls, fields) =>
            match writer fields name with
            | Some u => if Nat.eqb u t then x = inr tt /\ σ' = set_obj σ r (cls, written fields name v)
                        else went_wrong σ'              (* a write of a field another thread is writing *)
            | None => x = inr tt /\ σ' = set_obj σ r (cls, written fields name v)
            end
        | None => went_wrong σ'
        end
    | ObjClass r => fun σ x σ' =>
        match s_obj σ r with
        | Some (cls, fields) => x = inr cls /\ σ' = σ
        | None => went_wrong σ'
        end

    (* What one thread at a time evaluates: its value if it has one; else the caller is the one that evaluates
       it, if no thread is; else the caller waits. Of a member (`scala.runtime.LazyVals`) the wait is one an
       interrupt ends; of a `lazy val` written in a method (`scala.runtime.LazyRef`, a monitor) it is not, and
       the thread that holds it enters again; of a class being initialised (JLS 12.4.2) it is not, and to the
       thread that holds it the class is as good as initialised. The thread that evaluates then writes the value
       (`ObjSet`), or gives the place up. Run on the JVM in `examples/ox/probe/LazyProbe.scala`. *)
    | Enter r name what => fun σ x σ' =>
        match s_obj σ r with
        | Some (cls, fields) =>
            match field fields name, holder fields name with
            | Some v, _ => x = inr (Some v) /\ σ' = σ
            | None, None => x = inr None /\ σ' = set_obj σ r (cls, with_field fields (entered name) (VTid t))
            | None, Some u =>
                match what with
                | OfMember => x = inl InterruptedException /\ interrupted σ t = true /\ σ' = clear_intr σ t
                | OfMethod => u = t /\ x = inr None /\ σ' = σ
                | OfClass => u = t /\ x = inr (Some VUnit) /\ σ' = σ
                end
            end
        | None => went_wrong σ'
        end

    (* An object from outside: a place that held none, in the state its protocol gives a new one. No object is
       at the place 0: a call "on" it is a call named by its label alone (`named`, below). *)
    | ExtNew p args => fun σ x σ' =>
        match p_new p args with
        | Some s => exists r, r <> 0 /\ s_ext σ r = None /\ x = inr r /\ σ' = set_ext σ r (Held p s)
        | None => went_wrong σ'
        end

    (* A method of it: what its protocol says, at some one of the things the class may do. A call on the place
       0 is no operation: only the interpreter gives it a step, by its label (`runs_named`). *)
    | ExtCall r method args => fun σ x σ' =>
        r <> 0 /\
        match s_ext σ r with
        | Some (Held p s) => exists choice,
            match p_call p method t (interrupted σ t) s args choice with
            | Gives y s' => x = y /\ σ' = set_ext σ r (Held p s')
            | Waits => x = inl InterruptedException /\ interrupted σ t = true /\ σ' = clear_intr σ t
            | Interrupted => x = inl InterruptedException /\ σ' = clear_intr σ t
            | Unknown => went_wrong σ'
            end
        | None => went_wrong σ'
        end

    (* A mark changes nothing. *)
    | CallEnded _ _ => fun σ x σ' => σ' = σ

    | Chaos _ _ => fun σ x σ' => went_wrong σ'
    end.

  (** ** Interpreters *)

  (** Result: what a call of a closure or a thread gives: an exception or a value. *)
  Definition res : Type := (exn + val)%type.
  (** A program of the machine: over its operations, with closures called with a value and giving a result. *)
  Definition program (A : Type) : Type := prog op code val res A.

  (** An interpreter: what it keeps between steps (`states`); what an operation performed by a thread in a
      state may give, and the state it leaves (`perform`); the program a call of a closure by a thread runs,
      with the state once the call has begun (`call`); and the same for a call of a definition from outside
      the code, named by its label alone (`ExtCall 0 label args`), where it has a program for the label
      (`labelled`). So code can leave what a definition from outside does unsaid, as one operation, and the
      interpreter say what it is. *)
  Record interpreter := Interpreter {
    states : Type;
    perform : forall X : Type, tid -> op X -> states -> X -> states -> Prop;
    call : tid -> code -> val -> states -> program res * states;
    labelled : tid -> string -> list val -> states -> option (program res * states) }.
  Arguments perform _ {X} _ _ _ _ _.

  (** The plain interpreter of code whose closures run what `program_of` says, with the programs `library` has
      for the definitions from outside: an operation does what `opstep` says, and a call runs its program and
      changes nothing. *)
  Definition plain (program_of : code -> val -> program res)
      (library : string -> list val -> option (program res)) : interpreter := {|
    states := state;
    perform := fun X t o σ x σ' => opstep t o σ x σ';
    call := fun _ c arg σ => (program_of c arg, σ);
    labelled := fun _ label args σ => option_map (fun p => (p, σ)) (library label args) |}.

  (** ** Threads' steps *)

  (** A thread: running what is left of its program, or ended with what it gave. *)
  Inductive running :=
    | Running (t : tid) (p : program res)
    | Ended (t : tid) (r : res).

  (** What a started thread runs (`Thread.run`): it calls what it was made to run, and then is not alive. *)
  Definition thread_main : program res :=
    Perform ThreadBody (fun c => Call c (VList []) (fun r => Perform ThreadExit (fun _ => Done r))).

  (** The thread an operation starts, given what the operation gave: `thread.start()` that returned starts the
      thread. *)
  Definition started {X : Type} (o : op X) : X -> list running :=
    match o in op X return X -> list running with
    | ThreadStart u => fun x => match x with inr _ => [Running u thread_main] | inl _ => [] end
    | _ => fun _ => []
    end.

  Section Steps.

  (** The interpreter the machine runs with. *)
  Variable I : interpreter.

  (** A call named by its label alone, begun by thread `t`: the thread goes on with the program the interpreter
      has for the label and then with what follows the call, in the state the interpreter gives; no thread is
      started. *)
  Definition runs_named {X : Type} (t : tid) (o : op X)
      : (X -> program res) -> running -> states I -> states I -> list running -> Prop :=
    match o in op X return (X -> program res) -> running -> states I -> states I -> list running -> Prop with
    | ExtCall 0 label args => fun k e' σ σ' new =>
        exists p, labelled I t label args σ = Some (p, σ') /\ e' = Running t (and_then p k) /\ new = []
    | _ => fun _ _ _ _ _ => False
    end.

  (** One step of one thread: an operation as the interpreter performs it, a call named by its label begun, a
      turn of a loop, a call of a closure begun as the interpreter says, or the thread's end. The machine reads
      and changes no state itself. *)
  Definition step (e : running) (σ : states I) (e' : running) (σ' : states I) (new : list running) : Prop :=
    match e with
    | Ended _ _ => False
    | Running t p =>
        match p with
        | Done r => e' = Ended t r /\ σ' = σ /\ new = []
        | Perform o k =>
            (exists x, perform I t o σ x σ' /\ e' = Running t (k x) /\ new = started o x) \/
            runs_named t o k e' σ σ' new
        | Loop body s k => e' = Running t (unfold_loop body s k) /\ σ' = σ /\ new = []
        | Call c arg k =>
            e' = Running t (and_then (fst (call I t c arg σ)) k) /\ σ' = snd (call I t c arg σ) /\ new = []
        end
    end.

  (** The threads there are, and the state. Any thread that can step may; no order is assumed. *)
  Definition config : Type := list running * states I.

  (** One step of the machine: one of the threads steps, and the threads it starts come after the others. *)
  Inductive moves : config -> config -> Prop :=
    | move before e after σ e' σ' new :
        step e σ e' σ' new ->
        moves (before ++ e :: after, σ) (before ++ e' :: after ++ new, σ').

  (** What the machine comes to from a configuration, in any number of steps. *)
  Inductive reaches : config -> config -> Prop :=
    | reaches_refl c : reaches c c
    | reaches_step c c' c'' : reaches c c' -> moves c' c'' -> reaches c c''.

  (** A move, then a run from where it leads, is a run. *)
  Lemma reaches_first (c c' c'' : config) : moves c c' -> reaches c' c'' -> reaches c c''.
  Proof.
    intros M R. induction R.
    - eapply reaches_step; [apply reaches_refl | exact M].
    - eapply reaches_step; [apply IHR; exact M | eassumption].
  Qed.

  (** A run, then a run from where it leads, is a run. *)
  Lemma reaches_then (a b c : config) : reaches a b -> reaches b c -> reaches a c.
  Proof.
    intros Hab Hbc. induction Hbc as [c | c c1 c2 Hbc IH M]; [exact Hab |].
    eapply reaches_step; [exact (IH Hab) | exact M].
  Qed.

  (** A run stays where it is, or is a first move and a run from where it leads. *)
  Lemma reaches_from (c c'' : config) : reaches c c'' -> c = c'' \/ exists c', moves c c' /\ reaches c' c''.
  Proof.
    intros R. induction R.
    - left. reflexivity.
    - right. destruct IHR as [-> | (c1 & M & R1)].
      + exists c''. split; [assumption | apply reaches_refl].
      + exists c1. split; [assumption |]. eapply reaches_step; eassumption.
  Qed.

  End Steps.

  Arguments runs_named I {X} t o _ _ _ _ _.
  Arguments step : clear implicits.
  Arguments moves : clear implicits.
  Arguments move : clear implicits.
  Arguments reaches : clear implicits.
  Arguments reaches_refl : clear implicits.
  Arguments reaches_step : clear implicits.

  (** ** Races

      A thread is at a field another writes when what it does next reads or writes a field that another
      thread has marked (`writing`): that thread's write overlaps this one's read or write. The threads race
      then, and the next step of this thread goes wrong. So a program of which no run goes wrong has no run
      with a race (`no_race`). *)
  Section Races.

  (** What each closure runs, and what each definition from outside named by its label alone runs. *)
  Variable program_of : code -> val -> program res.
  Variable library : string -> list val -> option (program res).

  (** The plain interpreter of them, and its configurations. *)
  Let I : interpreter := plain program_of library.
  Let config : Type := config I.

  (** The operation `o` of thread `t` reads or writes a field that another thread has marked as being written. *)
  Definition at_written {X : Type} (t : tid) (o : op X) (σ : state) : Prop :=
    match o with
    | ObjGet r name | ObjMark r name | ObjSet r name _ =>
        exists cls fields u, s_obj σ r = Some (cls, fields) /\ writer fields name = Some u /\ u <> t
    | _ => False
    end.

  (** Some thread of the configuration is next to do an operation at a field another thread is writing. *)
  Definition races (c : config) : Prop :=
    exists t X (o : op X) (k : X -> program res), In (Running t (Perform o k)) (fst c) /\ at_written t o (snd c).

  (** A configuration with a race has a step to a state gone wrong. *)
  Lemma race_goes_wrong (c : config) :
    races c -> exists c', moves I c c' /\ s_wrong (snd c') <> None.
  Proof.
    destruct c as [pool σ]. intros (t & X & o & k & Hin & Hat). cbn in Hin, Hat.
    apply in_split in Hin as (before & after & ->).
    pose (σ' := State (s_th σ) (s_obj σ) (s_ext σ) (Some "a data race"%string)).
    assert (s_wrong σ' <> None) as Hwrong by (cbn; discriminate).
    assert (exists x, opstep t o σ x σ') as (x & Hop).
    { destruct o; try contradiction; destruct Hat as (cls & fields & u & Ho & Hw & Hne).
      - exists (inr VUnit). cbn. rewrite Ho, Hw. destruct (field fields name); exact Hwrong.
      - exists (inr tt). cbn. rewrite Ho, Hw. exact Hwrong.
      - exists (inr tt). cbn. rewrite Ho, Hw.
        destruct (Nat.eqb u t) eqn:E; [apply Nat.eqb_eq in E; contradiction | exact Hwrong]. }
    exists (before ++ Running t (k x) :: after ++ started o x, σ'). split; [| exact Hwrong].
    apply (move I before (Running t (Perform o k)) after σ (Running t (k x)) σ' (started o x)).
    cbn. left. exists x. auto.
  Qed.

  (** Where no state reached from a configuration has gone wrong, no configuration reached from it has a race. *)
  Lemma no_race (c0 : config) :
    (forall c, reaches I c0 c -> s_wrong (snd c) = None) ->
    forall c, reaches I c0 c -> ~ races c.
  Proof.
    intros Hright c Hc Hrace. destruct (race_goes_wrong Hrace) as (c' & Hm & Hw).
    apply Hw, Hright. eapply reaches_step; eassumption.
  Qed.

  End Races.

End Machine.

Arguments VUnit {code obj}.
Arguments VBool {code obj} b.
Arguments VTid {code obj} t.
Arguments VExn {code obj} e.
Arguments VObj {code obj} o.
Arguments VCode {code obj} c.
Arguments VList {code obj} vs.
Arguments NewThread {code obj} c.
Arguments ExtNew {code obj} p args.
Arguments Gives {code obj S} x s.
Arguments Waits {code obj S}.
Arguments Interrupted {code obj S}.
Arguments Unknown {code obj S}.
Arguments CurrentThread {code obj}.
Arguments ThreadStart {code obj} u.
Arguments ThreadBody {code obj}.
Arguments ThreadExit {code obj}.
Arguments CallEnded {code obj} c r.
Arguments thread_main {code obj}.
Arguments perform {code obj} _ {X} _ _ _ _ _.
Arguments runs_named {code obj} I {X} t o _ _ _ _ _.
Arguments step {code obj} I e σ e' σ' new.
Arguments config {code obj} I.
Arguments moves {code obj} I _ _.
Arguments move {code obj} I before e after σ e' σ' new _.
Arguments reaches {code obj} I _ _.
Arguments reaches_refl {code obj} I c.
Arguments reaches_step {code obj} I c c' c'' _ _.
Arguments race_goes_wrong {code obj} program_of library {c} _.
Arguments ThreadInterrupt {code obj} u.
Arguments ThreadJoin {code obj} u.
Arguments ThreadSleep {code obj}.
Arguments ThreadInterrupted {code obj}.
Arguments ThreadYield {code obj}.
Arguments Park {code obj}.
Arguments NanoTime {code obj}.
Arguments ObjNew {code obj} cls fields.
Arguments ObjGet {code obj} r name.
Arguments ObjMark {code obj} r name.
Arguments ObjSet {code obj} r name v.
Arguments ObjClass {code obj} r.
Arguments Enter {code obj} r name what.
Arguments ExtCall {code obj} r method args.
Arguments Chaos {code obj} X what.
