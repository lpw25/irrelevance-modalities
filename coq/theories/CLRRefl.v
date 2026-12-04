(** * Phase c: reflexivity of the relation, and normal forms of neutrals. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NLRe NNfE
  MLReProps MLReWk MLReRefl CTy CNf CNfDet CNfAux CLR CLRProps.

(** ** Normal forms of neutrals *)

Lemma neNfC_refl G n A k : neNfC G n A k -> neNfC2 G n n A k.
Proof. intros (v & T & kn & H & Hs & E). exists v, T, kn, T, kn. repeat split; assumption. Qed.

Lemma neNfC2_l G n m A k : neNfC2 G n m A k -> neNfC G n A k.
Proof. intros (v & T & kn & T' & kn' & H & Hs & E & _). exists v, T, kn. repeat split; assumption. Qed.

Lemma neNfC2_r G n m A k : neNfC2 G n m A k -> neNfC G m A k.
Proof. intros (v & T & kn & T' & kn' & _ & _ & _ & H & Hs & E). exists v, T', kn'. repeat split; assumption. Qed.

Lemma neNfC2_sym G n m A k : neNfC2 G n m A k -> neNfC2 G m n A k.
Proof.
  intros (v & T & kn & T' & kn' & H & Hs & E & H' & Hs' & E'). exists v, T', kn', T, kn. repeat split; assumption.
Qed.

Lemma neNfC2_trans G n m o A k : neNfC2 G n m A k -> neNfC2 G m o A k -> neNfC2 G n o A k.
Proof.
  intros (v & T & kn & T' & kn' & H & Hs & E & H' & Hs' & E') (v2 & T2 & kn2 & T2' & kn2' & H2 & Hs2 & E2 & H2' & Hs2' & E2').
  destruct (proj2 (proj2 nfC_det) _ _ _ _ _ H' _ _ _ H2) as (-> & _ & _).
  exists v2, T, kn, T2', kn2'. repeat split; assumption.
Qed.

Section NeNfIff.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma tyeqk_iffC T kn : samecls kn k -> tyeqk G T A kn <-> tyeqk G T B kn.
  Proof.
    intros Hs. split; intros E; (eapply tyeqk_trans; [exact E|]); apply (tyeqk_of _ _ _ _ _ Hs);
      [exact HAB | apply tyeq_sym; exact HAB].
  Qed.

  Lemma neNfC_iff n : neNfC G n A k <-> neNfC G n B k.
  Proof.
    split; intros (v & T & kn & H & Hs & E); exists v, T, kn; (split; [exact H|]); (split; [exact Hs|]);
      apply (tyeqk_iffC _ _ Hs); exact E.
  Qed.

  Lemma neNfC2_iff n m : neNfC2 G n m A k <-> neNfC2 G n m B k.
  Proof.
    split; intros (v & T & kn & T' & kn' & H & Hs & E & H' & Hs' & E'); exists v, T, kn, T', kn';
      repeat split; try assumption; first [apply (tyeqk_iffC _ _ Hs) | apply (tyeqk_iffC _ _ Hs')]; assumption.
  Qed.
End NeNfIff.

(** Common normal forms are transitive. *)
Lemma nfC_common_trans G t u v A k a b : nfC G t A k a -> nfC G u A k a -> nfC G u A k b -> nfC G v A k b ->
  nfC G t A k b.
Proof. intros H1 H2 H3 H4. rewrite (proj1 nfC_det _ _ _ _ _ H2 _ _ H3 (samecls_refl _)) in H1. exact H1. Qed.

(** ** Reflexivity *)

Section Refl.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : forall G X k P, rec G X k P -> pEq P X.

  Theorem LRC_tmrefl G A k P : LRC l rec G A k P -> forall t, pTm P t -> pTmEq P t t.
  Proof.
    induction 1; intros t Ht.
    (* prop *)
    - cbn in *. unfold irrTm, irrTmEq in *. repeat split; try assumption. apply eq_refl'; assumption.
    (* U *)
    - cbn in *. destruct Ht as (T & [v Hv] & P0 & X0).
      split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|]. split; [exists v; split; assumption|].
      exists P0. split; [exact X0|]. split; [exists P0; exact X0 | apply (Hrec _ _ _ _ X0)].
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
    (* sig *)
    - cbn in *. destruct Ht as (T & Hc) eqn:EHt. split; [exact (conj T Hc)|]. split; [exact (conj T Hc)|].
      split; [apply eq_refl'; exact T|].
      intros D0 r0 w0 Ho. destruct (Hc D0 r0 w0 Ho) as [h0 Hs]. split.
      + match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. exact h0.
      + intros h1. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. destruct (LRC_irrel _ _ _ _ _ _ (l1 D0 r0 w0 _ h0) _ (l1 D0 r0 w0 _ h1)) as [_ [E _]].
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
    (* ext *)
    - cbn in *. destruct Ht as (T & Ho). split; [exact T|]. split; [exact T|]. split; [apply eq_refl'; exact T|].
      exact Ho.
    (* conv *)
    - apply (PE_tmeq12 _ _ _ _ E), IHLRC, (PE_tm22 _ _ _ E), Ht.
  Qed.

  Theorem LRC_tyrefl G A k P : LRC l rec G A k P -> pEq P A.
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
      intros D r0 w0. cbn. apply tyeq_refl. exact (renc_isty _ _ _ _ _ i1 w0).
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
    (* ext *)
    - split; [apply tyeq_refl; exact (redTy_isty_l2 _ _ _ _ r)|]. exists A0, b. split; [exact r|]. split; auto.
      apply eq_refl'; exact p.
    (* conv *)
    - exact (PE_eq12 _ _ _ E IHLRC).
  Qed.
End Refl.

Lemma false_rec_eqC : forall (G : ctx) (X : tm) (k : kind) (P : Pack), (fun _ _ _ _ => False) G X k P -> pEq P X.
Proof. intros; contradiction. Qed.

Theorem LRCl_tyrefl l : forall G A k P, LRCl l G A k P -> pEq P A.
Proof.
  destruct l; cbn; intros G A k P X; exact (LRC_tyrefl _ _ _ _ _ _ X).
Qed.

Theorem LRCl_tmrefl l G A k P t : LRCl l G A k P -> pTm P t -> pTmEq P t t.
Proof.
  destruct l; cbn; intros X;
    [exact (LRC_tmrefl 0 _ false_rec_eqC _ _ _ _ X t) | exact (LRC_tmrefl (S l) _ (LRCl_tyrefl l) _ _ _ _ X t)].
Qed.
