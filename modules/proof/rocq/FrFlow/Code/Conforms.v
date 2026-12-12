(** An execution of the code.

    A model speaks of an execution: the event at each moment (`FrFlow.Executions`, generated from the model's
    vocabulary). Here is what it is for an execution to be one of some code (`conforms`, `runs`): the code is
    the table of what its files define, and what is known of its classes, with the program each call of it
    runs (`Naming.classes`, `run`).

    It is said call by call. A call of a method of the code, or of a function the code wrote, is made by one
    actor; the events that actor makes directly inside the call are the steps of the method's program, in
    order, one event for each operation: an object made, a field read or written, a call made and its response
    (`op_event`, `takes`, `follows`). Events of other actors, and events inside the calls the call makes, come
    between; nothing is said here of how they interleave. A call of what is outside the code (the JDK, a class
    not read) is an event with any response: what it gives is what the model assumes of it. Code with no
    meaning here (`Chaos`) may make any event.

    Each kind of call of the code has its law (`method_calls`, `module_calls`, `value_calls`, `function_calls`,
    `constructor_calls`). The other laws say that a call of the code is no event made and responded to at once,
    that an object is made once and a call responded to once, what a thread reads of a variable, and that the
    objects of the code's classes are touched only in calls of the code (`fields_private`).

    The execution's values are the code's by a naming, which is in `Naming.v` and exported from here. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Ascii.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library FrFlow.Code.Outside.
Require FrFlow.Scala.Jdk.
Require Export FrFlow.Code.Naming.
Import ListNotations.
Open Scope string_scope.

Section Conforms.

  (** The code: the table of what its files define (`Table.build`, computed where the files are), and what is
      known of its classes, with each of its functions (`bodies`). *)
  Variable T : table.
  Variable known : classes.
  (** What a call runs: the program the code has for it (`bodies`: its function, run step after step).
      Of what the code has none for, anything may happen. *)
  Definition run (c : code) (arg : val) : program res :=
    match bodies known c with
    | Some p => p arg
    | None => stuck_call "a call of what the code has no function for"
    end.

  Variable N : naming.

  (** A field as an execution names it: the class that declares it, and its name. *)
  Definition field_label (cls name : string) : string :=
    match named T cls name with
    | Some d => match def_sym d with Member owner n _ => owner ++ " " ++ n | _ => name end
    | None => name
    end.

  (** The class of what a field holds: of a variable, the class it was declared with. *)
  Definition field_class (cls name : string) : option string :=
    if is_var cls then var_holds cls else
    match named T cls name with
    | Some (ValDef _ _ t _) => ty_class t
    | _ => None
    end.

  (** A value is of the class of what the field holds, where that class is known. *)
  Definition field_typed (cls name : string) (v : val) : Prop :=
    match field_class cls name with Some c => of_class known c v | None => True end.

  (** The object at a place, as the execution names it. *)
  Definition at_place (y : Value) (r : nat) : Prop := names N y (vref (class_at N r) r).

  (** The fields an object is made with, as the execution names them: each by its label, with the name of what
      it holds. *)
  Definition holding (cls : string) (fields : list (string * val)) (hs : list Executions.Held) : Prop :=
    Forall2 (fun fv h => Held_field h = field_label cls (fst fv) /\ names N (Held_value h) (snd fv)) fields hs.

  (** ** The event of an operation *)

  (** The event an operation is, in the call made at `i` by `a`, with what the operation gives: an object made,
      a field read, marked, written or entered. No other operation is an event here. *)
  Definition op_event (a : Value) (i : Z) {X : Type} (o : Machine.op code obj X) : X -> Event -> Prop :=
    match o in Machine.op _ _ X return X -> Event -> Prop with
    | ObjNew cls fields => fun x e => exists r y hs,
        x = inr r /\ class_at N r = cls /\ names N y (vref cls r) /\ holding cls fields hs /\
        e = Event_Make a (Some i) y cls hs
    | ObjGet r f => fun x e => exists v y yo,
        x = inr v /\ at_place yo r /\ names N y v /\ field_typed (class_at N r) f v /\
        e = Event_Read a (Some i) yo (field_label (class_at N r) f) y
    | ObjMark r f => fun x e => exists yo,
        x = inr tt /\ at_place yo r /\ e = Event_Mark a (Some i) yo (field_label (class_at N r) f)
    | ObjSet r f v => fun x e => exists yo y,
        x = inr tt /\ at_place yo r /\ names N y v /\
        e = Event_Write a (Some i) yo (field_label (class_at N r) f) y
    | Enter r f what => fun x e => exists yo found,
        at_place yo r /\ e = Event_Enter a (Some i) yo (field_label (class_at N r) f) found /\
        match found, x with
        | None, inr None => True
        | Some y, inr (Some v) => names N y v
        | None, inl _ => True
        | _, _ => False
        end
    | _ => fun _ _ => False
    end.

  (** An operation with no event: what is not said here (a thread of the machine's own, an object of a class
      from outside by its protocol, code with no meaning). A call that reaches one may make any event. *)
  Definition unsaid {X : Type} (o : Machine.op code obj X) : Prop :=
    match o with
    | ObjNew _ _ | ObjGet _ _ | ObjMark _ _ | ObjSet _ _ _ | Enter _ _ _ | ExtCall _ _ _ => False
    | _ => True
    end.

  (** ** A call's steps *)

  (** What a program does next, past what makes no event: a loop's turn, an initialiser run where an object is
      made, an argument that a primitive of the language takes by name evaluated where it stands (the right side
      of `&&` and `||`). *)
  Inductive settles : program res -> program res -> Prop :=
    | settled p : settles p p
    | settles_loop (S B : Type) (body : S -> Machine.program code obj (S + B)) s k p :
        settles (unfold_loop body s k) p -> settles (Loop body s k) p
    | settles_init cls arg k p :
        settles (and_then (run (Init cls) arg) k) p -> settles (Call (Init cls) arg k) p
    | settles_forced b sc k p :
        settles (and_then (run (Thunk b sc) (VList [])) k) p -> settles (Call (Thunk b sc) (VList []) k) p.

  (** Where a call is: running what is left of its program; waiting for the response of a call it made;
      ended; or lost, in code with no meaning. *)
  Inductive stage :=
    | Running (p : program res)
    | Waiting (called : Z) (typed : res -> Prop) (k : res -> program res)
    | Ended
    | Lost.

  (** The arguments a call is given: the values of the list it is made with. *)
  Definition arguments (arg : val) : list val := match arg with VList vs => vs | _ => [] end.

  (** A function applied as a call of its own: not an argument a primitive takes by name, which is evaluated
      where it stands. *)
  Definition applied (c : code) (arg : val) : Prop :=
    match c, arg with
    | Thunk _ _, VList [] => False
    | Fn _ _ _, _ | Thunk _ _, _ => True
    | _, _ => False
    end.

  (** The method a function is called by where the code applies it: a by-name argument's is
      `Function0.apply`; any other's is `function_apply`. Both apply a function (`applies`), so what the call
      does is the function's body. *)
  Definition called_as (c : code) (arg : val) (method : string) : Prop :=
    match c, arg with
    | Thunk _ _, VUnit => method = by_name_apply
    | _, _ => method = function_apply
    end.

  (** One event of the call made at `i` by `a`, at the moment `w`: the call goes from one stage to the next. *)
  Inductive takes (a : Value) (i w : Z) (e : Event) : stage -> stage -> Prop :=
    | takes_op p X (o : Machine.op code obj X) k x :
        settles p (Perform o k) -> op_event a i o x e -> takes a i w e (Running p) (Running (k x))
    | takes_invoke p m args k ys :
        settles p (Perform (ExtCall 0 m args) k) -> Forall2 (names N) ys args ->
        e = Event_Invoke a (Some i) (Invocation_mk m ys) ->
        takes a i w e (Running p) (Waiting w (returns known m) k)
    | takes_atomic p m args k ys r spawns x :
        settles p (Perform (ExtCall 0 m args) k) -> Forall2 (names N) ys args ->
        e = Event_Atomic a (Some i) (Invocation_mk m ys) r spawns -> gives N r x -> returns known m x ->
        takes a i w e (Running p) (Running (k x))
    | takes_method p s on args k ys :
        settles p (Call (Method s) (VList (on :: args)) k) -> Forall2 (names N) ys (receiver on ++ args) ->
        e = Event_Invoke a (Some i) (Invocation_mk (label_of s) ys) ->
        takes a i w e (Running p) (Waiting w (returns known (label_of s)) k)
    | takes_function p c arg k m y ys :
        settles p (Call c arg k) -> applied c arg -> called_as c arg m -> names N y (VCode c) ->
        Forall2 (names N) ys (arguments arg) ->
        e = Event_Invoke a (Some i) (Invocation_mk m (y :: ys)) ->
        takes a i w e (Running p) (Waiting w (fun _ => True) k)
    | takes_response called typed k r spawns x :
        e = Event_Respond a called r spawns -> gives N r x -> typed x ->
        takes a i w e (Waiting called typed k) (Running (k x))
    | takes_end p x r :
        settles p (Done x) -> e = Event_Respond a i r [] -> gives N r x -> takes a i w e (Running p) Ended
    | takes_unsaid p X (o : Machine.op code obj X) k :
        settles p (Perform o k) -> unsaid o -> takes a i w e (Running p) Lost
    | takes_lost : takes a i w e Lost Lost.

  (** An event the call made at `i` by `a` makes itself: not one inside a call it makes. *)
  Definition direct (a : Value) (i : Z) (e : Event) : Prop :=
    match e with
    | Event_Invoke b inside _ | Event_Atomic b inside _ _ _ | Event_Make b inside _ _ _
    | Event_Read b inside _ _ _ | Event_Mark b inside _ _ | Event_Write b inside _ _ _
    | Event_Enter b inside _ _ _ => b = a /\ inside = Some i
    | Event_Respond b invoked _ _ => b = a /\ invoked = i
    | Event_Internal _ | Event_Stutter => False
    end.

  (** The response of the call it waits for. *)
  Definition answers (st : stage) (a : Value) (e : Event) : Prop :=
    match st, e with
    | Waiting called _ _, Event_Respond b invoked _ _ => b = a /\ invoked = called
    | _, _ => False
    end.

  (** An event of the call's own, at a stage: one it makes itself, or the response of the call it waits for. *)
  Definition its (st : stage) (a : Value) (i : Z) (e : Event) : Prop := direct a i e \/ answers st a e.

  Variable history : Z -> Event.

  (** The call made at `i` by `a` runs `p`: it makes no event of its own before it is made, nor after it has
      responded; at each moment after it is made, the call is at a stage; an event of its own takes it to the
      next, and any other event leaves it where it is. *)
  Definition follows (a : Value) (i : Z) (p : program res) : Prop :=
    (forall w, w <= i -> ~ direct a i (history w)) /\
    (forall k w r spawns, history k = Event_Respond a i r spawns -> k < w -> ~ direct a i (history w)) /\
    exists at_ : Z -> stage,
      at_ (i + 1) = Running p /\
      forall w, i < w ->
        (its (at_ w) a i (history w) -> takes a i w (history w) (at_ w) (at_ (w + 1))) /\
        (~ its (at_ w) a i (history w) -> at_ (w + 1) = at_ w).

  (** ** The calls of the code *)

  (** What a method's arguments are, by its parameters: one passed by name is a function. *)
  Definition passed (d : tree) (args : list val) : Prop :=
    Forall2 (fun p v =>
      if by_name p then exists b sc, v = VCode (Thunk b sc)
      else match p with
        | ValDef _ _ t _ => match ty_class t with Some c => of_class known c v | None => True end
        | _ => True
        end) (params d) args.

  (** A closure the code wrote: the code has a function for it. *)
  Definition written (c : code) : Prop :=
    match c with
    | Fn _ _ _ | Thunk _ _ => bodies known c <> None
    | _ => False
    end.

  (** The name a member is called by. *)
  Definition member_name (s : sym) : string := match s with Member _ name _ => name | _ => "" end.

  (** A member that is a value of the class, with no method of the code for it: a call of it reads the value,
      which is computed the first time where it is lazy (`Anf.member`). *)
  Definition value_of (cls : string) (s : sym) : bool :=
    match impl T cls s with
    | Some _ => false
    | None => match named T cls (member_name s) with Some (ValDef _ _ _ _) => true | _ => false end
    end.

  (** A call of a method of the code, on an object of the code whose class has it: its arguments are values of
      the code, of the method's parameters' types, and the call runs the method on them. *)
  Definition method_calls : Prop :=
    forall i a inside s cls r d y ys,
      history i = Event_Invoke a inside (Invocation_mk (label_of s) (y :: ys)) ->
      names N y (vref cls r) -> impl T cls s = Some d ->
      exists args, Forall2 (names N) ys args /\ passed d args /\
        follows a i (run (Method s) (VList (vref cls r :: args))).

  (** A call of a method of an object that is alone of its class and has no state: the call names no object.
      One with state is an object of the heap, and a call of its method is made on it (`method_calls`). *)
  Definition module_calls : Prop :=
    forall i a inside owner name signature c d ys,
      history i = Event_Invoke a inside (Invocation_mk (label owner name signature) ys) ->
      class_of T owner = Some c -> is_module c = true -> module_at T owner = None ->
      impl T owner (Member owner name signature) = Some d ->
      exists args, Forall2 (names N) ys args /\ passed d args /\
        follows a i (run (Method (Member owner name signature)) (VList (module_val T owner :: args))).

  (** A call of a member that is a value of the class, on an object of the code: it runs what reads the value. *)
  Definition value_calls : Prop :=
    forall i a inside s cls r y,
      history i = Event_Invoke a inside (Invocation_mk (label_of s) [y]) ->
      names N y (vref cls r) -> value_of cls s = true ->
      follows a i (run (Method s) (VList [vref cls r])).

  (** What a function is given, by its parameters: as a method's arguments are. *)
  Definition given (c : code) (args : list val) : Prop :=
    match c with Fn d _ _ => passed d args | _ => True end.

  (** A call of a function the code wrote. *)
  Definition function_calls : Prop :=
    forall i a inside m c y ys,
      history i = Event_Invoke a inside (Invocation_mk m (y :: ys)) ->
      applies known m = true -> names N y (VCode c) -> written c ->
      exists args, Forall2 (names N) ys args /\ given c args /\ follows a i (run c (VList args)).

  (** What a call of the constructor of a class of the code runs: the object is made, the class's initialiser
      runs on it, and the call gives the object. *)
  Definition constructs (cls : string) (args : list val) : program res :=
    Perform (ObjNew cls (fields_of T cls)) (fun x =>
      match x with
      | inr r => Call (Init cls) (VList (vref cls r :: args)) (fun made =>
          Done (match made with inr _ => inr (vref cls r) | inl e => inl e end))
      | inl e => Done (inl e)
      end).

  (** A call of the constructor of a class of the code, from outside it: it runs what making an object of the
      class runs, and is no event made and responded to at once. Where the code itself makes an object, that is
      part of the call that makes it, and no call of its own. *)
  Definition constructor_calls : Prop :=
    (forall i a inside cls c signature ys,
      history i = Event_Invoke a inside (Invocation_mk (label cls "<init>" signature) ys) ->
      class_of T cls = Some c -> is_module c = false ->
      exists args, Forall2 (names N) ys args /\
        match class_ctor c with Some ctor => passed ctor args | None => True end /\
        follows a i (constructs cls args)) /\
    (forall w a inside cls c signature ys resp spawns,
      history w = Event_Atomic a inside (Invocation_mk (label cls "<init>" signature) ys) resp spawns ->
      class_of T cls = Some c -> is_module c = false -> False).

  (** A call of the code is no event made and responded to at once. *)
  Definition never_atomic : Prop :=
    forall w a inside m ys resp spawns,
      history w = Event_Atomic a inside (Invocation_mk m ys) resp spawns ->
      (forall s cls r d y ys', m = label_of s -> ys = y :: ys' -> names N y (vref cls r) ->
         impl T cls s = Some d -> False) /\
      (forall owner name signature c d, m = label owner name signature -> class_of T owner = Some c ->
         is_module c = true -> impl T owner (Member owner name signature) = Some d -> False) /\
      (forall c y ys', applies known m = true -> ys = y :: ys' -> names N y (VCode c) -> written c -> False).

  (** An object the execution says is made is an object of the code, made once. *)
  Definition made_once : Prop :=
    (forall w b inside y cls hs, history w = Event_Make b inside y cls hs -> exists r, names N y (vref cls r)) /\
    (forall w w' b inside y cls hs b' inside' cls' hs',
        history w = Event_Make b inside y cls hs -> history w' = Event_Make b' inside' y cls' hs' -> w = w').

  (** A call is responded to at most once, after it is made. *)
  Definition answered_once : Prop :=
    (forall k k' a called r r' spawns spawns',
      history k = Event_Respond a called r spawns -> history k' = Event_Respond a called r' spawns' -> k = k') /\
    (forall k a called r spawns, history k = Event_Respond a called r spawns -> called < k).

  (** What a thread reads of a variable is what was last written there, or else what the variable was made
      holding, where that thread alone made the variable and writes it: the order of one thread's own actions
      (JLS 17.4.5). Nothing is said of a variable that two threads write, nor of a field of an object. *)
  Definition variables_hold : Prop :=
    forall w a inside yo f y cls r,
      history w = Event_Read a inside yo f y -> names N yo (vref cls r) -> is_var cls = true ->
      (forall k b ins cls' hs, history k = Event_Make b ins yo cls' hs -> b = a) ->
      (forall k b ins f' y', history k = Event_Write b ins yo f' y' -> b = a) ->
      (exists k ins, k < w /\ history k = Event_Write a ins yo f y /\
         forall k' b ins' y', k < k' -> k' < w -> history k' <> Event_Write b ins' yo f y') \/
      ((forall k b ins y', k < w -> history k <> Event_Write b ins yo f y') /\
       exists k b ins cls', history k = Event_Make b ins yo cls' [Held_mk f y]).

  (** ** What only the code touches *)

  (** A class whose objects only calls of the code touch: a class of the code that is no object alone of its
      class, or the place of a variable. The JVM keeps a field to the class that declares it, and a variable to
      the method that declares it and the functions written there (JVMS 5.4.4; Scala compiles a field as
      private, with methods to read and write it). Reflection is not covered. *)
  Definition private_b (cls : string) : bool :=
    is_var cls || match class_of T cls with Some c => negb (is_module c) | None => false end.

  (** The call made at `i` is one of the code: one a law above says the program of, or a call by the label of a
      method that an object alone of its class, with no state, has. A call does not name such an object, so
      where the method is declared above it (`ErrorMode.isError`, called on `NoErrorMode`) the label does not
      say which object is called: the call is the code's if it is on one of the code's. *)
  Definition of_code (i : Z) : Prop :=
    exists a inside m ys, history i = Event_Invoke a inside (Invocation_mk m ys) /\
      ((exists s cls r d y ys', m = label_of s /\ ys = y :: ys' /\ names N y (vref cls r) /\
          impl T cls s = Some d) \/
       (exists o name signature owner c d, m = label o name signature /\ class_of T owner = Some c /\
          is_module c = true /\ module_at T owner = None /\
          impl T owner (Member o name signature) = Some d) \/
       (exists c y ys', applies known m = true /\ ys = y :: ys' /\ names N y (VCode c) /\ written c) \/
       (exists cls c signature, m = label cls "<init>" signature /\ class_of T cls = Some c /\
          is_module c = false) \/
       (exists s cls r y, m = label_of s /\ ys = [y] /\ names N y (vref cls r) /\ value_of cls s = true)).

  (** The object an event makes, reads, marks, writes or enters, with the call the event is in. *)
  Definition touched (e : Event) : option (option Z * Value) :=
    match e with
    | Event_Make _ inside y _ _ | Event_Read _ inside y _ _ | Event_Mark _ inside y _
    | Event_Write _ inside y _ _ | Event_Enter _ inside y _ _ => Some (inside, y)
    | _ => None
    end.

  (** An object of such a class is made, read, marked, written and entered only in a call of the code. *)
  Definition fields_private : Prop :=
    forall w inside yo cls r,
      touched (history w) = Some (inside, yo) -> names N yo (vref cls r) -> private_b cls = true ->
      exists i, inside = Some i /\ of_code i.

  (** The execution is one of the code. *)
  Definition conforms : Prop :=
    method_calls /\ module_calls /\ function_calls /\ never_atomic /\ made_once /\ answered_once /\
    constructor_calls /\ variables_hold /\ value_calls /\ fields_private.

End Conforms.

(** Where Rocq compares two programs it unfolds `run` after everything else: a generated file gives it a name
    of its own (`Code_run`), and comparing the two by running the function called would run the code. *)
Strategy 1 [run].

(** The execution is one of the code read: under some naming of its values. *)
Definition runs (T : table) (known : classes) (history : Z -> Event) : Prop :=
  exists N : naming, conforms T known N history.
