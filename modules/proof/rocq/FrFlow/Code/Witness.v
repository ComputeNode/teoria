(** An execution written out, shown to be one of the code: the tactics.

    That a model's assumptions can hold together is shown by an execution that meets them. The one in which
    nothing happens meets most assumptions by saying nothing; it shows little. An execution in which things
    happen is written out event by event, with which value of the code each of its references is
    (`WitnessWritten.v`: `history_of`, `naming_of`), and each call of it is shown to follow its program, one
    event of its own after another (`WitnessGoes.v`: `goes`, `follows_of`). Both are exported from here.

    Here are the tactics that show such an execution to be one of the code, and what a model says of it:

    - `scan`, `break`, `reveal`, `absent`: what is said to be in the execution, taken apart into one case for
      each event written out;
    - `follows_go`: the call made at a moment follows its program;
    - `law_methods` to `law_private`: each law of `Conforms`, and `conforms_written` all of them;
    - `responded`: a call made has been responded to by some moment. *)

From FrFlow Require Import Executions.
From Stdlib Require Import String List ZArith Bool Lia Classical PropExtensionality.
Require Import FrFlow.Jvm.Prog FrFlow.Jvm.Machine.
Require Import FrFlow.Scala.Tree FrFlow.Scala.Program FrFlow.Scala.Table FrFlow.Scala.Value.
Require Import FrFlow.Scala.Meaning FrFlow.Scala.Library.
Require Import FrFlow.Code.Outside FrFlow.Code.Conforms FrFlow.Code.Classes FrFlow.Rules.Walk.
Require FrFlow.Code.Anf.
Require Export FrFlow.Code.WitnessWritten FrFlow.Code.WitnessGoes.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** ** Each event of an execution written out *)

(** The event at a moment: one case for each event written that can be the one said. *)
Ltac scan H :=
  lazymatch type of H with
  | history_of ?evs ?w = _ =>
      let E := fresh "E" in let e := fresh "e" in let m := fresh "m" in let Em := fresh "Em" in
      destruct (history_among evs w) as [E | E]; revert H E; generalize (history_of evs w); intros e H E;
      [ rewrite E in H; discriminate H
      | remember w as m eqn:Em in E; lazy in E;
        repeat (let Ew := fresh "Ew" in
          destruct E as [[Ew ->] | E]; [first [discriminate H | subst m; first [subst w | idtac]] |]);
        try destruct E ]
  end.

(** What two responses, or two truth values, said to be the same tell. *)
Ltac learn :=
  repeat match goal with
    | H : Response_Returned _ = Response_Returned _ |- _ => injection H as H
    | H : Response_Threw _ = Response_Threw _ |- _ => injection H as H
    | H : Value_Bool_ _ = Value_Bool_ _ |- _ => injection H as H
    end;
  subst.

(** What is said to be in the execution, taken apart down to the events it speaks of: one case for each way
    the events written out make it so, with what that tells. *)
Ltac break H :=
  lazymatch type of H with
  | _ \/ _ => destruct H as [H | H]; break H
  | _ /\ _ =>
      let H' := fresh "B" in
      destruct H as [H H']; revert H'; break H;
      lazymatch goal with
      | |- ?P -> _ => let Hn := fresh "B" in intro Hn; lazymatch goal with Hm : P |- _ => break Hm end
      end
  | exists _, _ => let x := fresh "x" in destruct H as [x H]; break H
  | history_of _ _ = _ => scan H; inversion H; subst; clear H; learn
  | ?x = _ => first [is_var x; subst x | idtac]
  | _ = ?x => first [is_var x; subst x | idtac]
  | _ => idtac
  end.
(** What a model says is in the execution, in the model's own words: its definitions unfolded, then taken apart
    (`break`). *)
Ltac reveal H := autounfold with frflow_defs in H; break H.

(** Nothing in the execution written out is what is said. *)
Ltac absent H := solve [reveal H].

(** One of the cases offered holds, by `tac`. *)
Ltac somewhere tac := first [solve [tac] | left; somewhere tac | right; somewhere tac].

(** A truth value of an execution is the proposition it stands for. *)
Lemma truth_is (P Q : Prop) : (P <-> Q) -> Value_Bool_ P = Value_Bool_ Q.
Proof. intros H. f_equal. apply propositional_extensionality. exact H. Qed.

(** The event at the moment `w`, in what is known and what is asked: one case for each event written out. *)
Ltac scan_at w :=
  let go evs :=
    let E := fresh "E" in let e := fresh "e" in let Ee := fresh "Ee" in
    pose proof (history_among evs w) as E; remember (history_of evs w) as e eqn:Ee in *; clear Ee;
    destruct E as [-> | E];
    [ | lazy in E;
        repeat (let Ew := fresh "Ew" in destruct E as [[Ew ->] | E]; [first [subst w | idtac] |]);
        try destruct E ] in
  lazymatch goal with
  | _ : context [history_of ?evs w] |- _ => go evs
  | |- context [history_of ?evs w] => go evs
  end.

(** No event written out is the call's own, where the moments asked of leave none. *)
Ltac no_direct Hits :=
  lazymatch type of Hits with
  | direct _ _ (history_of ?evs ?w) =>
      let E := fresh "E" in let e := fresh "e" in
      destruct (history_among evs w) as [E | E]; revert Hits E; generalize (history_of evs w); intros e Hits E;
      [ rewrite E in Hits; exact Hits
      | lazy in E;
        repeat (destruct E as [[-> ->] | E];
          [first [out_of_order | cbn in Hits; solve [intuition (first [congruence | lia])]] |]);
        exact (False_ind _ E) ]
  end.

(** The call made at a moment follows its program: none of its own events is before it nor after its response,
    and it goes on from its program to where it rests. *)
Ltac follows_go :=
  apply follows_of;
  [ let w := fresh "w" in let Hw := fresh "Hw" in let Hits := fresh "Hits" in
    intros w Hw Hits; no_direct Hits
  | let k := fresh "k" in let w := fresh "w" in let r := fresh "r" in let sp := fresh "sp" in
    let H := fresh "H" in let Hk := fresh "Hk" in let Hits := fresh "Hits" in
    intros k w r sp H Hk Hits; scan H; no_direct Hits
  | solve [go] ].

(** ** An execution written out is one of the code

    Each law of `Conforms`, of an execution written out: one case for each event the law speaks of. A call of a
    method or of a function of the code is found by its label and by what its first argument names, and
    followed from its program to where it rests. *)

(** Each call of a method of the code, on an object of the code, runs the method. *)
Ltac law_methods :=
  let H := fresh "H" in let Hy := fresh "Hy" in let Himpl := fresh "Himpl" in
  let Hm := fresh "Hm" in let Hin := fresh "Hin" in let Hr := fresh "Hr" in
  intros ? ? ? ? ? ? ? ? ? H Hy Himpl; scan H; injection H as <- <- Hm <- <-;
  first
    [ solve [lazy in Hy; discriminate Hy]
    | solve [pose proof (plain_not_referred _ _ Hy) as Hr; discriminate Hr]
    | lazy in Hy; injection Hy as <- <-;
      pose proof (impl_labelled _ _ _ _ Himpl) as Hin; rewrite <- Hm in Hin; vm_compute in Hin;
      repeat (lazymatch type of Hin with _ \/ _ => destruct Hin as [Hin | Hin] end);
      first
        [ solve [destruct Hin]
        | subst; vm_compute in Himpl; first
            [ discriminate Himpl
            | injection Himpl as <-; eexists; split; [fact | split; [fact | follows_go]] ] ] ].

(** No call is of a method of an object alone of its class. *)
Ltac law_modules :=
  let H := fresh "H" in let Hc := fresh "Hc" in let Hmod := fresh "Hmod" in let Himpl := fresh "Himpl" in
  let Hm := fresh "Hm" in let Hin := fresh "Hin" in
  intros ? ? ? ? ? ? ? ? ? H Hc Hmod _ Himpl; pose proof (module_labelled _ _ _ _ _ _ Hc Hmod Himpl) as Hin;
  scan H; injection H as <- <- Hm <-; rewrite <- Hm in Hin; vm_compute in Hin; destruct Hin.

(** Each call that applies a function runs it. *)
Ltac law_functions :=
  let H := fresh "H" in let Happ := fresh "Happ" in let Hy := fresh "Hy" in let Hw := fresh "Hw" in
  let Hr := fresh "Hr" in
  intros ? ? ? ? ? ? ? H Happ Hy Hw; scan H; injection H as <- <- <- <- <-;
  first
    [ solve [vm_compute in Happ; discriminate Happ]
    | solve [lazy in Hy; discriminate Hy]
    | solve [pose proof (plain_not_referred _ _ Hy) as Hr; discriminate Hr]
    | lazy in Hy; injection Hy as <-; eexists; split; [fact | split; [fact | follows_go]] ].

(** No call made and responded to at once is one of the code. *)
Ltac law_atomic :=
  let H := fresh "H" in
  intros ? ? ? ? ? ? ? H; scan H; injection H as <- <- <- <- <- <-;
  (split;
   [ let Hm := fresh "Hm" in let Hys := fresh "Hys" in let Hy := fresh "Hy" in let Himpl := fresh "Himpl" in
     let Hr := fresh "Hr" in
     intros ? ? ? ? ? ? Hm Hys Hy Himpl;
     first [ discriminate Hys | injection Hys as <- <-; lazy in Hy; discriminate Hy
           | injection Hys as <- <-; pose proof (plain_not_referred _ _ Hy) as Hr; discriminate Hr ]
   | split;
     [ let Hm := fresh "Hm" in let Hc := fresh "Hc" in let Hmod := fresh "Hmod" in let Himpl := fresh "Himpl" in
       let Hin := fresh "Hin" in
       intros ? ? ? ? ? Hm Hc Hmod Himpl; pose proof (module_labelled _ _ _ _ _ _ Hc Hmod Himpl) as Hin;
       rewrite <- Hm in Hin; vm_compute in Hin; destruct Hin
     | let Happ := fresh "Happ" in let Hys := fresh "Hys" in let Hy := fresh "Hy" in let Hr := fresh "Hr" in
       intros ? ? ? Happ Hys Hy ?;
       first [ solve [vm_compute in Happ; discriminate Happ] | discriminate Hys
             | injection Hys as <- <-; lazy in Hy; discriminate Hy
             | injection Hys as <- <-; pose proof (plain_not_referred _ _ Hy) as Hr; discriminate Hr ] ] ]).

(** An object said to be made is one of the code, made once. *)
Ltac law_made :=
  let H := fresh "H" in let H' := fresh "H'" in
  split;
  [ intros ? ? ? ? ? ? H; scan H; injection H as <- <- <- <- <-; eexists; unfold names; reflexivity
  | intros ? ? ? ? ? ? ? ? ? ? ? H H'; scan H; injection H as <- <- <- <- <-; scan H';
    first [reflexivity | discriminate H'] ].

(** A call is responded to at most once, after it is made. *)
Ltac law_answered :=
  let H := fresh "H" in let H' := fresh "H'" in
  split;
  [ intros ? ? ? ? ? ? ? ? H H'; scan H; injection H as <- <- <- <-; scan H'; first [reflexivity | discriminate H']
  | intros ? ? ? ? ? H; scan H; injection H as <- <- <- <-; lia ].

(** A call of a constructor of a class of the code runs what making an object of the class runs. *)
Ltac law_constructors :=
  let H := fresh "H" in let Hc := fresh "Hc" in let Hmod := fresh "Hmod" in let Hm := fresh "Hm" in
  let Hin := fresh "Hin" in
  split;
  [ intros ? ? ? ? ? signature ? H Hc Hmod; pose proof (constructor_labelled _ _ signature _ Hc) as Hin;
    scan H; injection H as <- <- Hm <-; rewrite <- Hm in Hin; vm_compute in Hin;
    repeat (lazymatch type of Hin with _ \/ _ => destruct Hin as [Hin | Hin] end);
    first [ solve [destruct Hin]
          | subst; vm_compute in Hc; injection Hc as <-; eexists; split; [fact | split; [fact | follows_go]] ]
  | intros ? ? ? ? ? signature ? ? ? H Hc Hmod; pose proof (constructor_labelled _ _ signature _ Hc) as Hin;
    scan H; injection H as <- <- Hm <- <- <-; rewrite <- Hm in Hin; vm_compute in Hin; destruct Hin ].

(** Some moment from `n` on, within the fuel given, is one `tac` shows to be as asked. *)
Ltac seek n fuel tac :=
  lazymatch fuel with
  | O => fail "no such moment"
  | S ?f => first [exists n; tac | let n' := eval lazy in (n + 1) in seek n' f tac]
  end.

(** No event written out, at the moments asked of, is the write said. *)
Ltac no_write :=
  let Hw := fresh "Hw" in
  intros; intro Hw; scan Hw; first [discriminate Hw | lia].

(** What is read of a variable is what was last written there, or what it was made holding. *)
Ltac law_variables :=
  let H := fresh "H" in let Hyo := fresh "Hyo" in let Hvar := fresh "Hvar" in
  intros ? ? ? ? ? ? ? ? H Hyo Hvar ? ?; scan H; injection H as <- <- <- <- <-;
  first
    [ solve [lazy in Hyo; discriminate Hyo]
    | lazy in Hyo; injection Hyo as <- <-; first
        [ discriminate Hvar
        | right; split; [no_write | seek 0 400%nat ltac:(do 3 eexists; reflexivity)]
        | left; seek 0 400%nat ltac:(eexists; split; [lia | split; [reflexivity | no_write]]) ] ].

(** No call is of a member that is a value of its class. *)
Ltac law_values :=
  let H := fresh "H" in let Hy := fresh "Hy" in let Hv := fresh "Hv" in let Hin := fresh "Hin" in
  let Hr := fresh "Hr" in
  intros ? ? ? ? ? ? ? H Hy Hv; scan H; injection H; clear H; intros; subst;
  first
    [ discriminate
    | solve [lazy in Hy; discriminate Hy]
    | solve [pose proof (plain_not_referred _ _ Hy) as Hr; discriminate Hr]
    | lazy in Hy; injection Hy as <- <-;
      lazymatch goal with
      | Hm : _ = label_of _ |- _ =>
          pose proof (value_labelled _ _ _ _ Hv (eq_sym Hm) ltac:(vm_compute; discriminate)) as Hin
      end;
      vm_compute in Hin; discriminate Hin ].

(** Each event on an object that only the code touches is in a call of the code: of a method of the object
    shown first, of a constructor, or of a function the code wrote. *)
Ltac law_private :=
  let Ht := fresh "Ht" in let Hyo := fresh "Hyo" in let Hp := fresh "Hp" in let E := fresh "E" in
  let e := fresh "e" in let m := fresh "m" in let Em := fresh "Em" in let Hr := fresh "Hr" in
  intros ? ? ? ? ? Ht Hyo Hp;
  lazymatch type of Ht with
  | touched (history_of ?evs ?w) = _ =>
      destruct (history_among evs w) as [E | E]; revert Ht E; generalize (history_of evs w); intros e Ht E;
      [ rewrite E in Ht; discriminate Ht
      | remember w as m eqn:Em in E; lazy in E;
        repeat (let Ew := fresh "Ew" in
          destruct E as [[Ew ->] | E];
          [first [solve [cbn [touched] in Ht; discriminate Ht] | subst m; first [subst w | idtac]] |]);
        try destruct E ]
  end;
  cbn [touched] in Ht; injection Ht as <- <-;
  first
    [ solve [lazy in Hyo; discriminate Hyo]
    | solve [pose proof (plain_not_referred _ _ Hyo) as Hr; discriminate Hr]
    | lazy in Hyo; injection Hyo as <- <-; first
        [ solve [vm_compute in Hp; discriminate Hp]
        | eexists; split; [reflexivity |]; first
            [ solve [eapply of_code_method;
                [lazy; reflexivity | unfold names; reflexivity | vm_compute; reflexivity]]
            | solve [eapply of_code_made; [lazy; reflexivity | vm_compute; reflexivity]]
            | solve [eapply of_code_function;
                [lazy; reflexivity | vm_compute; reflexivity | unfold names; reflexivity
                | intro Hr; vm_compute in Hr; discriminate Hr]] ] ] ].

(** The execution written out is one of the code, under the naming given. *)
Ltac conforms_written :=
  split; [law_methods | split; [law_modules | split; [law_functions | split; [law_atomic | split; [law_made |
    split; [law_answered | split; [law_constructors | split; [law_variables | split; [law_values |
      law_private]]]]]]]]].

(** ** What a model says of an execution written out

    A model's words are its own (generated with it): these go by their shape, once unfolded. *)

(** The moment at which the call made at `i` by `a` is responded to, among the events written from `n` on. *)
Ltac respond_of evs a i n fuel k :=
  lazymatch fuel with
  | O => fail "the call is not responded to"
  | S ?f =>
      let e := eval lazy in (history_of evs n) in
      lazymatch e with
      | Event_Respond a i _ _ => k n
      | _ => let n' := eval lazy in (n + 1) in respond_of evs a i n' f k
      end
  end.

(** A call made has been responded to by some moment. *)
Ltac responded :=
  lazymatch goal with
  | |- exists to, _ (history_of ?evs) ?c ?from to =>
      let c' := eval lazy in c in let i' := eval lazy in from in let n := eval lazy in (i' + 1) in
      respond_of evs c' i' n 400%nat ltac:(fun r =>
        let r1 := eval lazy in (r + 1) in
        exists r1; autounfold with frflow_defs; exists r; do 2 eexists; split; [lia | reflexivity])
  end.
