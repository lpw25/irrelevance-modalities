(** * Layer C: reflexivity of the relation, and the algebra of normal
    forms of neutrals. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps NLReRefl
  CTy CNf CNfDet CNfAux CLR CLRProps.

(** ** Normal forms of neutrals *)

Lemma neNfC0_refl G n A k : neNfC0 G n A k -> neNfC20 G n n A k.
Proof. intros (v & T & kn & H & Hs & E). exists v, T, kn, T, kn. repeat split; assumption. Qed.

Lemma neNfC20_l G n m A k : neNfC20 G n m A k -> neNfC0 G n A k.
Proof. intros (v & T & kn & T' & kn' & H & Hs & E & _). exists v, T, kn. repeat split; assumption. Qed.

Lemma neNfC20_r G n m A k : neNfC20 G n m A k -> neNfC0 G m A k.
Proof. intros (v & T & kn & T' & kn' & _ & _ & _ & H & Hs & E). exists v, T', kn'. repeat split; assumption. Qed.

Lemma neNfC20_sym G n m A k : neNfC20 G n m A k -> neNfC20 G m n A k.
Proof.
  intros (v & T & kn & T' & kn' & H & Hs & E & H' & Hs' & E'). exists v, T', kn', T, kn. repeat split; assumption.
Qed.

Lemma neNfC20_trans G n m o A k : neNfC20 G n m A k -> neNfC20 G m o A k -> neNfC20 G n o A k.
Proof.
  intros (v & T & kn & T' & kn' & H & Hs & E & H' & Hs' & E') (v2 & T2 & kn2 & T2' & kn2' & H2 & Hs2 & E2 & H2' & Hs2' & E2').
  destruct (proj1 (proj2 (proj2 nfC_det)) _ _ _ _ _ H' _ _ _ H2) as (-> & _ & _).
  exists v2, T, kn, T2', kn2'. repeat split; assumption.
Qed.

Lemma neNfC_refl G n A k : neNfC G n A k -> neNfC2 G n n A k.
Proof. intros H D r w. exact (neNfC0_refl _ _ _ _ (H D r w)). Qed.

Lemma neNfC2_l G n m A k : neNfC2 G n m A k -> neNfC G n A k.
Proof. intros H D r w. exact (neNfC20_l _ _ _ _ _ (H D r w)). Qed.

Lemma neNfC2_r G n m A k : neNfC2 G n m A k -> neNfC G m A k.
Proof. intros H D r w. exact (neNfC20_r _ _ _ _ _ (H D r w)). Qed.

Lemma neNfC2_sym G n m A k : neNfC2 G n m A k -> neNfC2 G m n A k.
Proof. intros H D r w. exact (neNfC20_sym _ _ _ _ _ (H D r w)). Qed.

Lemma neNfC2_trans G n m o A k : neNfC2 G n m A k -> neNfC2 G m o A k -> neNfC2 G n o A k.
Proof. intros H H' D r w. exact (neNfC20_trans _ _ _ _ _ _ (H D r w) (H' D r w)). Qed.

(** Normal forms of neutrals depend on their type only up to equality. *)
Section NeNfIff.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma tyeqk_iffC0 G' A' B' T kn : tyeq G' A' B' k -> samecls kn k -> tyeqk G' T A' kn <-> tyeqk G' T B' kn.
  Proof.
    intros HAB' Hs. split; intros E; (eapply tyeqk_trans; [exact E|]); apply (tyeqk_of _ _ _ _ _ Hs);
      [exact HAB' | apply tyeq_sym; exact HAB'].
  Qed.

  Lemma neNfC_iff n : neNfC G n A k <-> neNfC G n B k.
  Proof.
    split; intros H D r w; destruct (H D r w) as (v & T & kn & Hn & Hs & E); exists v, T, kn; (split; [exact Hn|]);
      (split; [exact Hs|]); apply (tyeqk_iffC0 _ _ _ _ _ (ren_tyeq _ _ _ _ _ _ HAB w) Hs); exact E.
  Qed.

  Lemma neNfC2_iff n m : neNfC2 G n m A k <-> neNfC2 G n m B k.
  Proof.
    split; intros H D r w; destruct (H D r w) as (v & T & kn & T' & kn' & Hn & Hs & E & Hn' & Hs' & E');
      exists v, T, kn, T', kn';
      repeat split; try assumption;
      first [apply (tyeqk_iffC0 _ _ _ _ _ (ren_tyeq _ _ _ _ _ _ HAB w) Hs)
            | apply (tyeqk_iffC0 _ _ _ _ _ (ren_tyeq _ _ _ _ _ _ HAB w) Hs')]; assumption.
  Qed.
End NeNfIff.

(** ** Normal forms at every weakening *)

Lemma nfK_refl G t A k : nfK G t A k -> nfK2 G t t A k.
Proof. intros H D r w. destruct (H D r w) as [v Hv]. exists v. split; exact Hv. Qed.

Lemma nfTK_refl G A k : nfTK G A k -> nfTK2 G A A k.
Proof. intros H D r w. destruct (H D r w) as [v Hv]. exists v. split; exact Hv. Qed.

Lemma nfK2_l G t u A k : nfK2 G t u A k -> nfK G t A k.
Proof. intros H D r w. destruct (H D r w) as [v [Hv _]]. exists v. exact Hv. Qed.

Lemma nfK2_r G t u A k : nfK2 G t u A k -> nfK G u A k.
Proof. intros H D r w. destruct (H D r w) as [v [_ Hv]]. exists v. exact Hv. Qed.

Lemma nfTK2_l G A B k : nfTK2 G A B k -> nfTK G A k.
Proof. intros H D r w. destruct (H D r w) as [v [Hv _]]. exists v. exact Hv. Qed.

Lemma nfTK2_r G A B k : nfTK2 G A B k -> nfTK G B k.
Proof. intros H D r w. destruct (H D r w) as [v [_ Hv]]. exists v. exact Hv. Qed.

Lemma nfK2_sym G t u A k : nfK2 G t u A k -> nfK2 G u t A k.
Proof. intros H D r w. destruct (H D r w) as [v [H1 H2]]. exists v. split; assumption. Qed.

Lemma nfTK2_sym G A B k : nfTK2 G A B k -> nfTK2 G B A k.
Proof. intros H D r w. destruct (H D r w) as [v [H1 H2]]. exists v. split; assumption. Qed.

Lemma nfK2_trans G t u o A k : nfK2 G t u A k -> nfK2 G u o A k -> nfK2 G t o A k.
Proof.
  intros H H' D r w. destruct (H D r w) as [v [H1 H2]], (H' D r w) as [v' [H3 H4]].
  rewrite (proj1 nfC_det _ _ _ _ _ H2 _ _ H3 (samecls_refl _)) in H1. exists v'. split; assumption.
Qed.

Lemma nfTK2_trans G A B C k : nfTK2 G A B k -> nfTK2 G B C k -> nfTK2 G A C k.
Proof.
  intros H H' D r w. destruct (H D r w) as [v [H1 H2]], (H' D r w) as [v' [H3 H4]].
  rewrite (nfT_det _ _ _ _ _ _ H2 H3 (samecls_refl _)) in H1. exists v'. split; assumption.
Qed.

(** ** Reflexivity *)

Theorem LRC_tmrefl G A k P : LRC G A k P -> forall t, pTm P t -> pTmEq P t t.
Proof.
  induction 1; intros t Ht;
    try (match goal with E : PackEq ?P0 ?Q, IH : forall t, pTm ?P0 t -> pTmEq ?P0 t t |- _ =>
           apply (PE_tmeq1 _ _ _ _ E), IH, (PE_tm2 _ _ _ E), Ht end; fail).
  (* prop *)
  - cbn in *. unfold irrTm, irrTmEq in *. repeat split; try assumption. apply eq_refl'; assumption.
  (* U *)
  - cbn in *. destruct Ht as (T & Hv & Hs).
    split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
    split; [exact (nfK_refl _ _ _ _ Hv) | exact (nfTK_refl _ _ _ Hs)].
  (* ne *)
  - cbn in *. destruct Ht as (T & nn & R & Hn & Hnf). split; [exact T|]. split; [exact T|].
    split; [apply eq_refl'; exact T|]. exists nn, nn.
    split; [exact R|]. split; [exact R|]. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
  (* unit *)
  - cbn in *. repeat split; try assumption. apply eq_refl'; assumption.
  (* pi *)
  - cbn in *. destruct Ht as (T & Ha & Hb) eqn:EHt. split; [exact (conj T (conj Ha Hb))|].
    split; [exact (conj T (conj Ha Hb))|]. split; [apply eq_refl'; exact T|].
    intros D' r' w' a' h' Ho.
    match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. apply Ha; exact Ho.
  (* sig *)
  - cbn in *. destruct Ht as (T & Hc) eqn:EHt. split; [exact (conj T Hc)|]. split; [exact (conj T Hc)|].
    split; [apply eq_refl'; exact T|].
    intros D0 r0 w0 Ho. destruct (Hc D0 r0 w0 Ho) as [h0 Hs]. split.
    + match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. exact h0.
    + intros h1. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
      destruct (LRC_irrel _ _ _ _ (l1 D0 r0 w0 _ h0) _ (l1 D0 r0 w0 _ h1)) as [_ [E _]].
      apply E. exact Hs.
  (* sum *)
  - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|].
    split; [apply eq_refl'; exact T|]. exists w0, w0. split; [exact R|]. split; [exact R|].
    destruct Hc as [[a [-> Ha]] | [[b [-> Hb]] | [Hn Hnf]]].
    + left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. auto.
    + right; left. exists b, b. split; [reflexivity|]. split; [reflexivity|]. auto.
    + right; right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
  (* id *)
  - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|].
    split; [apply eq_refl'; exact T|]. exists w0, w0. split; [exact R|]. split; [exact R|].
    destruct Hc as [[x [-> Hx]] | [Hn Hnf]].
    + left. exists x, x. split; [reflexivity|]. split; [reflexivity|]. auto.
    + right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
  (* param *)
  - cbn in *. unfold famTmEqC. split; [exact Ht|]. split; [exact Ht|]. split; [apply eq_refl'; apply Ht|].
    destruct Ht as (T & (w0 & R & Hw) & Ha & Hab & Hirr). split.
    + exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hw as [Hw | [Hn Hnf]]; [left; split; exact Hw|].
      right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    + intros D' r' w' a ha. destruct (Ha D' r' w' a ha) as (Ta & Hva & Hsa).
      split; [exact Ta|]. split; [exact Ta|]. split; [apply eq_refl'; exact Ta|].
      split; [exact (nfK_refl _ _ _ _ Hva) | exact (nfTK_refl _ _ _ Hsa)].
Qed.

Theorem LRC_tyrefl G A k P : LRC G A k P -> pEq P A.
Proof.
  induction 1; try (match goal with E : PackEq ?P0 ?Q, IH : pEq ?P0 _ |- pEq ?Q _ => exact (PE_eq1 _ _ _ E IH) end);
    cbn; unfold binderEqC; repeat match goal with |- _ /\ _ => split end;
    try (apply tyeq_refl; first [assumption | eapply redTy_isty_l; eassumption]);
    try assumption.
  (* ne *)
  - exists N. split; [exact r|]. split; [exact n0 | apply tyeq_refl; eapply redTy_isty_r; eassumption].
  (* pi, sig *)
  - exists F, Gc. split; [exact r|]. split; assumption.
  - exists F, Gc. split; [exact r|]. split; assumption.
  (* sum *)
  - exists A1, A2. split; [exact r|]. split; assumption.
  (* id *)
  - exists A0, a, b. split; [exact r|]. split; [exact IHLRC|]. split; apply eq_refl'; assumption.
  (* param *)
  - exists I. split; [exact r | assumption].
Qed.
