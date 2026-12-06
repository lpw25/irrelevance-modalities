(** * Phase c: reflexivity of the relation, and normal forms of neutrals. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NLRe NNfE
  NDecl MLReProps MLReWk MLReRefl CTy CNf CNfDet CNfAux CLR CLRProps.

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
  destruct (proj2 (proj2 nfC_det) _ _ _ _ _ H' _ _ _ H2) as (-> & _ & _).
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

Section NeNfIff.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma tyeqk_iffC0 G' A' B' T kn : tyeq G' A' B' k -> samecls kn k -> tyeqk G' T A' kn <-> tyeqk G' T B' kn.
  Proof.
    intros HAB' Hs. split; intros E; (eapply tyeqk_trans; [exact E|]); apply (tyeqk_of _ _ _ _ _ Hs);
      [exact HAB' | apply tyeq_sym; exact HAB'].
  Qed.

  Lemma tyeqk_iffC T kn : samecls kn k -> tyeqk G T A kn <-> tyeqk G T B kn.
  Proof. apply tyeqk_iffC0. exact HAB. Qed.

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

(** Normal forms at every weakening. *)
Lemma nfK_refl G t A k : nfK G t A k -> nfK2 G t t A k.
Proof. intros H D r w. destruct (H D r w) as [v Hv]. exists v. split; exact Hv. Qed.

(** Common normal forms are transitive. *)
Lemma nfC_common_trans G t u v A k a b : nfC G t A k a -> nfC G u A k a -> nfC G u A k b -> nfC G v A k b ->
  nfC G t A k b.
Proof. intros H1 H2 H3 H4. rewrite (proj1 nfC_det _ _ _ _ _ H2 _ _ H3 (samecls_refl _)) in H1. exact H1. Qed.

(** ** Reflexivity *)

Section Refl.

  Theorem LRC_tmrefl G A k P : LRC G A k P -> forall t, pTm P t -> pTmEq P t t.
  Proof.
    induction 1; intros t Ht.
    (* prop *)
    - cbn in *. unfold irrTm, irrTmEq in *. repeat split; try assumption. apply eq_refl'; assumption.
    (* U *)
    - cbn in *. destruct Ht as (T & Hv).
      split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|]. exact (nfK_refl _ _ _ _ Hv).
    (* ne *)
    - cbn in *. destruct Ht as (T & nn & R & Hn & Hnf). split; [exact T|]. split; [exact T|].
      split; [apply eq_refl'; exact T|]. exists nn, nn. split; [exact R|]. split; [exact R|]. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* unit *)
    - cbn in *. repeat split; try assumption. apply eq_refl'; assumption.
    (* pi *)
    - cbn in *. destruct Ht as (T & Ha & Hb) eqn:EHt. split; [exact (conj T (conj Ha Hb))|].
      split; [exact (conj T (conj Ha Hb))|]. split; [apply eq_refl'; exact T|].
      intros D' r' w' a' h' Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. apply Ha; exact Ho.
    (* fall *)
    - cbn in *. destruct Ht as (T & Ha & Hb) eqn:EHt. split; [exact (conj T (conj Ha Hb))|].
      split; [exact (conj T (conj Ha Hb))|]. split; [apply eq_refl'; exact T|].
      intros D' r' w' a' h' Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. apply Ha; exact Ho.
    (* exists *)
    - cbn in *. unfold exTmC in Ht. unfold exTmEqC. destruct Ht as (T & w0 & R & Hc).
      split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hc as [(a & u & -> & W) | [Hn Hnf]].
      + left. exists a, u, a, u. split; [reflexivity|]. split; [reflexivity|].
        intros D0 r0 w1. destruct (W D0 r0 w1) as [h0 Hs]. exists h0, h0. split; [exact Hs|]. split; [exact Hs|].
        match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH; exact Hs end.
      + right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* sig *)
    - cbn in *. destruct Ht as (T & Hc) eqn:EHt. split; [exact (conj T Hc)|]. split; [exact (conj T Hc)|].
      split; [apply eq_refl'; exact T|].
      intros D0 r0 w0 Ho. destruct (Hc D0 r0 w0 Ho) as [h0 Hs]. split.
      + match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. exact h0.
      + intros h1. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. destruct (LRC_irrel _ _ _ _ (l1 D0 r0 w0 _ h0) _ (l1 D0 r0 w0 _ h1)) as [_ [E _]].
        apply E. exact Hs.
    (* sum *)
    - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hc as [[a [-> Ha]] | [[b [-> Hb]] | [Hn Hnf]]].
      + left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right; left. exists b, b. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right; right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* id *)
    - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hc as [[x [-> Hx]] | [Hn Hnf]].
      + left. exists x, x. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* openc *)
    - cbn in *. destruct Ht as (T & Hu). repeat split; try assumption; [apply eq_refl'; exact T | auto].
    (* opene *)
    - cbn in *. repeat split; try assumption. apply eq_refl'; assumption.
    (* closed *)
    - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hc as [[a [-> Ha]] | [Hn Hnf]].
      + left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* flat *)
    - cbn in *. destruct Ht as (T & w0 & R & Hc). split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exists w0, w0. split; [exact R|]. split; [exact R|].
      destruct Hc as [[a [-> Ha]] | [Hn Hnf]].
      + left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Hn|]. split; [exact Hn|]. apply neNfC_refl; exact Hnf.
    (* sharp *)
    - cbn in *. destruct Ht as (T & Hu). repeat split; try assumption; [apply eq_refl'; exact T | auto].
    (* conv *)
    - apply (PE_tmeq12 _ _ _ _ E), IHLRC, (PE_tm22 _ _ _ E), Ht.
  Qed.

  Theorem LRC_tyrefl G A k P : LRC G A k P -> pEq P A.
  Proof.
    induction 1; cbn.
    (* prop *)
    - split; [exact i | apply tyeq_refl; exact i].
    (* U *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r) | exact r].
    (* ne *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists N. split; [exact r|]. split; [exact n0|].
      apply tyeq_refl; exact (redTy_isty_r2 _ _ _ _ r).
    (* unit *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r) | exact r].
    (* pi *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists F, Gc. split; [exact r|]. split; auto.
    (* fall *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists F, Gc. split; [exact r|]. split; auto.
    (* exists *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists F, Gc. split; [exact r|]. split; auto.
    (* sig *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists F, Gc. split; [exact r|]. split; auto.
    (* sum *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A1, A2. split; [exact r|]. split; auto.
    (* id *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0, a, b.
      split; [exact r|]. split; [auto|]. split; apply eq_refl'; assumption.
    (* openc *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0. split; [exact r | auto].
    (* opene *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0. split; [exact r|]. apply tyeq_refl; exact i.
    (* closed *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0. split; [exact r | auto].
    (* flat *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0. split; [exact r | auto].
    (* sharp *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0. split; [exact r | auto].
    (* conv *)
    - exact (PE_eq12 _ _ _ E IHLRC).
  Qed.
End Refl.
