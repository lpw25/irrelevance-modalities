(** * Fundamental lemma, layer 0: structural rules, universes, codes, cumulativity. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid.

(** ** Variables, conversion, weakening *)

Lemma v_var G n A k : wf G -> lookup G n A k -> VT G (tvar n) A k.
Proof. intros _ Hl. vstart. exact (VS_var _ _ _ _ V n A k (lookup_nth _ _ _ _ Hl)). Qed.

Lemma VS_tyeq G A B k D s s' : tyeq G A B k -> wf D -> haspred D Pe -> VS D s s' G ->
  isty D (subst s B) k /\ tyeq D (subst s A) (subst s B) k.
Proof.
  intros E Hw Hp V. pose proof (VS_e _ _ _ _ (tyeq_wf _ _ _ _ E) Hw Hp V) as Ve.
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ E D _ _ Hw Hp (VSubEq_refl_l _ _ _ _ Ve))
    as [P [Q (X & Y & EP)]].
  split; [exact (proj2 (proj2 (LRl_wf _ _ _ _ _ Y))) | exact (LRl_escEq _ _ _ _ _ _ X EP)].
Qed.

Lemma v_conv G t A B k : VT G t A k -> tyeq G A B k -> VT G t B k.
Proof.
  intros Vt E. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & H)].
  destruct (VS_tyeq _ _ _ _ _ _ _ E Hw Hp V) as [HiB EAB].
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp HiB) as [Q Y].
  exists Q. split; [exact Y|].
  apply (LRl_conv_g _ _ _ _ _ _ _ X Y (LRgl_pEq _ _ _ _ _ _ X (le_n _) EAB)). exact H.
Qed.

Lemma v_wk G t A k B k' : VT G t A k -> VT (evar B k' :: G) (wk t) (wk A) k.
Proof.
  intros Vt. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (Vt D _ _ Hw Hp V).
Qed.

(** ** Universes *)

Lemma U_pack D k' : wf D -> haspred D Pe ->
  exists P, L (rank (usort k')) D (tsort k') (usort k') P /\
    (forall X Y, typ D X (tsort k') (usort k') -> typ D Y (tsort k') (usort k') ->
       tmeq D X Y (tsort k') (usort k') -> hasnfg phc X -> hasnfg phc Y -> pTmEq P X Y) /\
    (forall X Y, pTmEq P X Y -> hasnfg phc X /\ hasnfg phc Y).
Proof.
  intros Hw Hp. rewrite rank_usort_S.
  exists (uPackg phc D (tsort k') (usort k') (LRgl phc False (rank k')) k'). split.
  - cbn. apply LRgU; try assumption; [apply notP_usort | apply redTy_refl_g, isty_sort, Hw | apply kle_refl | lia].
  - split; [| intros X Y H; cbn in H; destruct H as (_ & _ & _ & Hr);
              destruct (Hr (notP_usort k')) as (N1 & N2 & _); split; assumption].
    intros X Y HX HY HXY NX NY. cbn. splits; try assumption. intros _. splits; [exact NX | exact NY |].
    destruct (packable (ph:=phc) (fi:=False) (rank k') D X k' (le_n _) Hw Hp (decode _ _ _ HX)) as [P0 [X0 C0]].
    destruct (packable (ph:=phc) (fi:=False) (rank k') D Y k' (le_n _) Hw Hp (decode _ _ _ HY)) as [P1 [X1 _]].
    exists P0. splits; [constructor; exact X0 | exists P1; constructor; exact X1 |].
    apply C0; [exact (decode _ _ _ HY) | exact (tyeq_decode _ _ _ _ HXY)].
Qed.

Lemma hasnf_canon t : canonical t -> hasnfg phc t.
Proof. intros H. exists t. split; [constructor | apply canonical_whnf; exact H]. Qed.

(** A code is valid as soon as its instances have normal forms. *)
Lemma VT_code G X k' : typ G X (tsort k') (usort k') ->
  (forall D s s', wf D -> haspred D Pe -> VS D s s' G -> hasnfg phc (subst s X) /\ hasnfg phc (subst s' X)) ->
  VT G X (tsort k') (usort k').
Proof.
  intros HX HN. apply VT_intro; [apply isty_sort, (typ_wf _ _ _ _ HX)|].
  intros D s s' P Hw Hp V Y. cbn [subst] in Y |- *.
  destruct (U_pack D k' Hw Hp) as [U (XU & HU & _)].
  apply (LRgl_irrel _ _ _ _ _ _ XU Y).
  destruct (VS_typ _ _ _ _ _ _ _ HX Hw Hp V) as (H1 & H2 & H3 & _). cbn [subst] in H1, H2, H3.
  destruct (HN D s s' Hw Hp V) as [N1 N2]. apply HU; assumption.
Qed.

Lemma VT_hasnf G X k' D s s' : VT G X (tsort k') (usort k') -> wf D -> haspred D Pe -> VS D s s' G ->
  hasnfg phc (subst s X) /\ hasnfg phc (subst s' X).
Proof.
  intros VX Hw Hp V. destruct (VX D s s' Hw Hp V) as [P (Y & H)]. cbn [subst] in Y.
  destruct (U_pack D k' Hw Hp) as [U (XU & _ & HU)].
  exact (HU _ _ (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Y XU) H)).
Qed.

Lemma v_codeform G X k' : typ G X (tsort k') (usort k') -> canonical X ->
  (forall s, canonical (subst s X)) -> VT G X (tsort k') (usort k').
Proof. intros HX _ Hc. apply VT_code; [exact HX|]. intros; split; apply hasnf_canon, Hc. Qed.

Lemma v_cumul G A k k' : typ G A (tsort k') (usort k') -> VT G A (tsort k) (usort k) -> VT G A (tsort k') (usort k').
Proof. intros HA VA. apply VT_code; [exact HA|]. intros D s s' Hw Hp V. exact (VT_hasnf _ _ _ _ _ _ VA Hw Hp V). Qed.

(** ** Cumulativity of terms *)

Lemma v_lift G t A k k' : kle k k' -> VT G t A k -> VT G t A k'.
Proof.
  intros Hk Vt. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & H)].
  destruct (LRl_cumul_g _ _ _ _ _ _ X Hk) as [P' [X' (_ & _ & S3)]].
  destruct (LRl_mono_g _ (rank k') _ _ _ _ (rank_kle _ _ Hk) X') as [P'' [X'' E]].
  exists P''. split; [exact X''|]. apply E, S3, H.
Qed.

(** Lowering the recorded sort. *)
Lemma v_lower G t A k k' : kle k k' -> isty G A k -> VT G t A k' -> VT G t A k.
Proof.
  intros Hk HA Vt. apply VT_intro; [exact HA|]. intros D s s' P0 Hw Hp V X0.
  destruct (Vt D s s' Hw Hp V) as [P1 (X1 & H1)].
  destruct (LRl_cumul_rev_g _ _ _ _ _ _ X0 Hk) as [P0' [X0' (_ & _ & R2)]].
  destruct (LRl_mono_g _ (rank k') _ _ _ _ (rank_kle _ _ Hk) X0') as [Q [Y EQ]].
  pose proof (LRgl_irrel _ _ _ _ _ _ X1 Y) as E1.
  pose proof (proj2 (proj2 (LRgl_wf _ _ _ _ _ X0))) as HiA.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X1 H1) as [h1 h2].
  apply R2; [eapply typ_lower; [apply kle_kleq0; exact Hk | exact HiA | exact (LRgl_escTm _ _ _ _ _ _ X1 h1)]
            | eapply typ_lower; [apply kle_kleq0; exact Hk | exact HiA | exact (LRgl_escTm _ _ _ _ _ _ X1 h2)] |].
  apply (PE_tmeq2 _ _ _ _ EQ). apply E1. exact H1.
Qed.
