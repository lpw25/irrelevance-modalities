(** * Soundness of the translation of IGTT into MLTT + SProp + unit-η. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes.

Scheme wf_mut := Induction for wf Sort Prop
  with isty_mut := Induction for isty Sort Prop
  with typ_mut := Induction for typ Sort Prop
  with tyeq_mut := Induction for tyeq Sort Prop
  with tmeq_mut := Induction for tmeq Sort Prop.
Combined Scheme igtt_mut from wf_mut, isty_mut, typ_mut, tyeq_mut, tmeq_mut.

(** Semantic well-formedness of a context: the layers its phase provides. *)
Definition Pwf (G : ctx) : Prop :=
  twf (ctxE G) /\ (1 <= ph G -> twf (ctxC G)) /\ (ph G = 2 -> twf (ctxV G)).

Definition Pisty G A k : Prop :=
  Pwf G -> tty (ctxE G) (E A) (codeTy k) /\ (ph G = 2 -> tty (ctxC G) (C A) (PredTy k (Ec A))).

Definition Ptyp G t A k : Prop :=
  Pwf G ->
  tty (ctxE G) (E t) (Ele k (E A)) /\
  (1 <= ph G -> tty (ctxC G) (C t) (Elc k (Ec A) (Ec t))) /\
  (ph G = 2 -> tty (ctxV G) (V t) (Elv k (Cv A) (Ev t) (Cv t))).

Definition Ptyeq G A B k : Prop :=
  Pwf G -> teq (ctxE G) (E A) (E B) (codeTy k) /\ (ph G = 2 -> teq (ctxC G) (C A) (C B) (PredTy k (Ec A))).

Definition Ptmeq G a b A k : Prop :=
  Pwf G -> teq (ctxE G) (E a) (E b) (Ele k (E A)) /\
  (1 <= ph G -> teq (ctxC G) (C a) (C b) (Elc k (Ec A) (Ec a))).

Theorem soundness :
  (forall G, wf G -> Pwf G) /\
  (forall G A k, isty G A k -> Pisty G A k) /\
  (forall G t A k, typ G t A k -> Ptyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ptyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ptmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  all: admit.
Admitted.
