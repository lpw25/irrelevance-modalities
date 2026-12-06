(** * Reflexivity of the layer-e relation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe MLRe NNfE NNfEAux MNf MLReProps.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

Lemma redTy_isty_r2 G A B k : redTy G A B k -> isty G B k.
Proof. intros (_ & _ & H & _); exact H. Qed.

Lemma redTy_isty_l2 G A B k : redTy G A B k -> isty G A k.
Proof. intros (_ & H & _ & _); exact H. Qed.

Lemma redTy_refl_whnf2 G A B k : redTy G A B k -> redTy G B B k.
Proof. intros (_ & _ & H & _). repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Section Refl.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : forall G X k P, rec G X k P -> pEq P X.

  Theorem LR_tmrefl2 G A k P : LR2 l rec G A k P -> forall t, pTm P t -> pTmEq P t t.
  Proof.
    induction 1; intros t Ht;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall t, pTm ?P0 t -> pTmEq ?P0 t t |- _ =>
             apply (PE_tmeq12 _ _ _ _ E), IH, (PE_tm22 _ _ _ E), Ht end; fail);
      cbn in *; unfold irrTm, irrTmEq, funTmEq, sigTmEq, exTmEq2, exTm2 in *; destr2;
      splits2; try assumption; try (apply eq_refl'; assumption).
    all: try (apply eq_refl'; apply Ht).
    all: try (unfold funTm, sigTm in Ht); destr2; intros Hk;
      repeat match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr2.
    (* universe *)
    - splits2; try assumption.
      match goal with H : inhabited _ |- _ => destruct H as [X0] end.
      eexists. splits2; [constructor; exact X0 | eexists; constructor; exact X0 | apply (Hrec _ _ _ _ X0)].
    (* neutral *)
    - eexists; eexists; splits2; try eassumption. apply neNf_refl; assumption.
    (* unit *)
    - split; assumption.
    (* pi *)
    - intros ?D ?r ?w ?a ?h ?Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
      match goal with Ha : forall D r w a h, elimOk _ _ _ _ _ _ _ _ -> pTm _ _ |- _ => apply Ha; assumption end.
    (* fall *)
    - intros ?D ?r ?w ?a ?h ?Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
      match goal with Ha : forall D r w a h, elimOk _ _ _ _ _ _ _ _ -> pTm _ _ |- _ => apply Ha; assumption end.
    (* exists *)
    - eexists; eexists. splits2; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [(a & u & -> & W) | Hn] end.
      + left. exists a, u, a, u. splits2; [reflexivity | reflexivity |].
        intros D0 r0 w0. destruct (W D0 r0 w0) as [h0 Hs]. exists h0, h0. split; [exact Hs|]. split; [exact Hs|].
        match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH; exact Hs end.
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; assumption.
    (* sig *)
    - intros D0 r0 w0 Ho.
      match goal with Hc : forall D r w, projOk _ _ _ _ _ _ _ _ _ _ _ -> exists h, _ |- _ => destruct (Hc D0 r0 w0 Ho) as [h0 Hs] end.
      split.
      + match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. exact h0.
      + intros h1. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
        match goal with XG : forall D r w a h, LR2 _ _ _ _ _ _ |- _ =>
          destruct (LR_irrel2 _ _ _ _ _ _ (XG D0 r0 w0 _ h0) _ (XG D0 r0 w0 _ h1)) as [_ [E _]] end.
        apply E. exact Hs.
    (* sum *)
    - eexists; eexists. splits2; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[a [-> Ha]] | [[b [-> Hb]] | Hn]] end.
      + left. eexists; eexists. splits2; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right; left. eexists; eexists. splits2; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t, IH2 : forall t, pTm _ t -> pTmEq _ t t |- _ =>
          first [apply IH2; assumption | apply IH; assumption] end.
      + right; right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; assumption.
    (* id *)
    - eexists; eexists. splits2; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[x1 [Ex [Hx [Hax Hbx]]]] | Hn] end.
      + left. exists x1, x1. splits2; auto.
        all: match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; assumption.
    (* open *)
    - splits2; try assumption.
      match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
    (* flat *)
    - eexists; eexists. splits2; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[a [-> Ha]] | Hn] end.
      + left. eexists; eexists. splits2; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; assumption.
    (* sharp *)
    - splits2; try assumption.
      match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
  Qed.

  Theorem LR_tyrefl2 G A k P : LR2 l rec G A k P -> pEq P A.
  Proof.
    induction 1;
      try (match goal with E : PackEq ?P0 ?Q, IH : pEq ?P0 _ |- pEq ?Q _ => exact (PE_eq12 _ _ _ E IH) end; fail);
      cbn; unfold binderEq; splits2;
      try (apply tyeq_refl; first [assumption | eapply redTy_isty_l2; eassumption]);
      try assumption.
    all: try (eexists; splits2; [eassumption | assumption | apply tyeq_refl; eapply redTy_isty_r2; eassumption
                                 | destruct nf as [v Hv]; exists v; split; exact Hv]).
    all: try (eexists; splits2; [eassumption | assumption | apply tyeq_refl; eapply redTy_isty_r2; eassumption]).
    all: try (do 2 eexists; splits2; [eassumption | assumption | assumption]).
    all: try (do 3 eexists; splits2; [eassumption | assumption | eapply LR_tmrefl2; eassumption | eapply LR_tmrefl2; eassumption]).
    all: try (eexists; splits2; [eassumption | assumption]).
    all: try (do 2 eexists; splits2; [eassumption | assumption | eapply LR_tmrefl2; eassumption]).
    all: do 2 eexists; splits2; [eassumption | | assumption].
  Qed.
End Refl.
