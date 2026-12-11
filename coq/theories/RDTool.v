(** * A toolkit for building target terms (deep conservativity).

    The deep readback produces terms of the target theory [N]
    ([TTyping.v]) together with their typing derivations. This file
    collects derived operations on identity types (transport, [ap],
    inverse, composition) with their typing rules, and a tactic for the
    de Bruijn algebra of [ttm]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas.

(** ** De Bruijn algebra

    [tsimpl] rewrites renamings and instantiations into substitutions
    and composes them; equal substitutions are then compared pointwise
    by [tsubst_ext]. *)

Lemma tren_tsubst_eq r t : tren r t = tsubst (fun n => tV (r n)) t.
Proof. apply tren_as_tsubst. Qed.

Ltac tunfold := unfold tinst, tinst2, twk in *.

Ltac tsimpl :=
  tunfold;
  repeat first [ rewrite tsubst_tsubst | rewrite tsubst_tren | rewrite tren_tsubst | rewrite tren_tren ];
  repeat rewrite tren_tsubst_eq.

(** Equality of two substitution instances of one term. *)
Ltac tsub_ext :=
  tsimpl; first [ reflexivity | apply tsubst_ext; intros [|[|[|[|?]]]]; cbn; tsimpl; try reflexivity ].

Lemma tinst_twk_gen t a : tinst (twk t) a = t.
Proof. apply tinst_twk. Qed.

Lemma tinst2_twk2 t a b : tinst2 (twk (twk t)) a b = t.
Proof. tsimpl. apply tsubst_id_ext. reflexivity. Qed.

Lemma tinst2_twk1 t a b : tinst2 (twk t) a b = tinst t a.
Proof. tsub_ext. Qed.

(** ** Basic typing helpers *)

Lemma T_conv' G t A B s : tty G t A -> teq G A B (tSort s) -> tty G t B.
Proof. intros; eapply T_conv; eauto. Qed.

Lemma T_eqty G t A B : tty G t A -> A = B -> tty G t B.
Proof. intros H <-; exact H. Qed.

Lemma twf_of G t A : tty G t A -> twf G.
Proof. apply ty_wf. Qed.

(** Typing of identity types and reflexivity. *)
Lemma T_id' G A a b i : tty G A (tSort (TU i)) -> tty G a A -> tty G b A -> tty G (tId A a b) (tSort (TU i)).
Proof. apply T_id. Qed.

Lemma T_refl' G A a i : tty G A (tSort (TU i)) -> tty G a A -> tty G tRefl (tId A a a).
Proof. intros _ H. eapply T_refl; exact H. Qed.

(** The context of a based [J] motive. *)
Definition Jc (G : list ttm) (A a : ttm) : list ttm := tId (twk A) (twk a) (tV 0) :: A :: G.

Lemma twf_Jc G A a i : tty G A (tSort (TU i)) -> tty G a A -> twf (Jc G A a).
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG.
  assert (HG' : twf (A :: G)) by (eapply twf_cons; eauto).
  eapply twf_cons; [exact HG'|]. eapply T_id.
  - eapply T_wk'; [exact HA | exact HA | reflexivity].
  - eapply T_wk'; [exact Ha | exact HA | reflexivity].
  - eapply T_var; [exact HG' | reflexivity].
Qed.

(** ** Transport

    [tr P e x : P[b]] for [x : P[a]] and [e : Id(A, a, b)], where [P]
    binds one variable. *)
Definition tr (P e x : ttm) : ttm := tJ (twk P) x e.

Lemma T_tr G A a b P e x i s :
  tty G A (tSort (TU i)) -> tty G a A -> tty (A :: G) P (tSort s) ->
  tty G e (tId A a b) -> tty G x (tinst P a) -> tty G (tr P e x) (tinst P b).
Proof.
  intros HA Ha HP He Hx. unfold tr.
  replace (tinst P b) with (tinst2 (twk P) b e) by apply tinst2_twk1.
  eapply T_J; [exact HA | exact Ha | | | exact He].
  - eapply T_wk'; [exact HP | | reflexivity].
    eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity]
                 | eapply T_wk'; [exact Ha | exact HA | reflexivity]
                 | eapply T_var; [eapply twf_cons; [eapply ty_wf; exact HA | exact HA] | reflexivity]].
  - rewrite tinst2_twk1. exact Hx.
Qed.

(** Transport along [refl] computes. *)
Lemma E_tr_refl G A a P x i s :
  tty G A (tSort (TU i)) -> tty G a A -> tty (A :: G) P (tSort s) -> tty G x (tinst P a) ->
  teq G (tr P tRefl x) x (tinst P a).
Proof.
  intros HA Ha HP Hx. unfold tr.
  replace (tinst P a) with (tinst2 (twk P) a tRefl) by apply tinst2_twk1.
  eapply E_J_beta; [exact HA | exact Ha | | rewrite tinst2_twk1; exact Hx].
  eapply T_wk'; [exact HP | | reflexivity].
  eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity]
               | eapply T_wk'; [exact Ha | exact HA | reflexivity]
               | eapply T_var; [eapply twf_cons; [eapply ty_wf; exact HA | exact HA] | reflexivity]].
Qed.

(** ** Coercion along a path of types

    [coe e x : B] for [e : Id(U, A, B)] and [x : A]: transport in the
    family [El y] of the universe. *)
Definition coe (e x : ttm) : ttm := tr (tV 0) e x.

Lemma T_coe G A B e x i :
  twf G -> tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) ->
  tty G e (tId (tSort (TU i)) A B) -> tty G x A -> tty G (coe e x) B.
Proof.
  intros HG HA HB He Hx. unfold coe.
  change B with (tinst (tV 0) B).
  eapply T_tr with (A := tSort (TU i)) (s := TU i); [ | exact HA | | exact He | exact Hx].
  - apply T_sortU; exact HG.
  - eapply T_var; [eapply twf_cons; [exact HG | apply T_sortU; exact HG] | reflexivity].
Qed.
