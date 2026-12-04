(** * Fundamental lemma, layer e: [Π] introduction. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund5 NFund6.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Valid types from valid terms and equalities *)

Lemma VTm_VTy G t u A k : VTmEq G t u A k -> VTy G A k.
Proof. intros Vt. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & E & _)]. exists P. split; assumption. Qed.

Lemma VTyEq_VTy G A B k : VTyEq G A B k -> VTy G A k.
Proof.
  intros VAB. vstart. destruct (VTyEq_at _ _ _ _ _ _ _ VAB Hw Hp V) as [P (X & _ & E & _)].
  exists P. split; assumption.
Qed.

Lemma VTyEq_VTy_r G A B k : VTyEq G A B k -> VTy G B k.
Proof. intros VAB. exact (VTyEq_VTy _ _ _ _ (f_tyeq_sym _ _ _ _ VAB)). Qed.

(** Valid types are valid codes. *)
Lemma VTyEq_code G A A' k : VTyEq G A A' k -> VTmEq G A A' (tsort k) (usort k).
Proof.
  intros VAB. vstart. cbn [subst].
  destruct (VTyEq_at _ _ _ _ _ _ _ VAB Hw Hp V) as [P (X & E & _ & HiA & HiA' & HAA')].
  destruct (VAB D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [_ [Q (_ & Y & _)]].
  exact (univ_intro D k _ _ P Q Hw Hp X Y E (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp HiA')
           (tyeq_code_e _ _ _ _ Hp HAA')).
Qed.

Lemma VTy_code G A k : VTy G A k -> VTm G A (tsort k) (usort k).
Proof. intros VA. exact (VTyEq_code _ _ _ _ (f_tyeq_refl _ _ _ VA)). Qed.

Lemma f_tycong_pi G A A' B B' kA kB : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' kB ->
  VTyEq G (tpi kA kB A B) (tpi kA kB A' B') (kpi kA kB).
Proof. intros VA VB. apply f_tyeq_decode, f_cong_pi; apply VTyEq_code; assumption. Qed.

Lemma VTy_pi G A kA B kB : VTy G A kA -> VTy (evar A kA :: G) B kB -> VTy G (tpi kA kB A B) (kpi kA kB).
Proof. intros VA VB. exact (VTyEq_VTy _ _ _ _ (f_tycong_pi _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VB))). Qed.

(** ** Bodies under a binder *)

Lemma V_body G A kA b1 b2 B kB D s s' F : VTy G A kA -> VTmEq (evar A kA :: G) b1 b2 B kB ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  (forall E r (w : wren E r D) P1, LRl (rank kA) E (ren r (subst s A)) kA P1 -> pEq P1 (ren r F)) ->
  forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B)) b) /\
      pTmEq Q (inst1 (ren (upr r) (subst (ups s) b1)) a) (inst1 (ren (upr r) (subst (ups s') b2)) b).
Proof.
  intros VA Vb Hw Hp V HAF E r w a b P X H.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r _ _ _ _ VE)) as [P2 (X2 & _)].
  assert (X1' : LRl (rank kA) E (ren r (subst s A)) kA P1) by (rewrite ren_subst; exact X1).
  pose proof (LRl_conv _ _ _ _ _ _ _ X1' X (HAF E r w P1 X1')) as PE.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 (PE_tmeq2 _ _ _ _ PE H)) as V'.
  destruct (Vb E _ _ HwE HpE V') as [Q (Y & EQ & HQ)].
  repeat rewrite subst_kripke in Y. repeat rewrite subst_kripke in EQ. repeat rewrite subst_kripke in HQ.
  exists Q. splits; assumption.
Qed.

(** The domain of one substitution seen from another. *)
Lemma HAF_sub G A k D s s' : VTy G A k -> wf D -> haspred D Pe -> VSubEq D s' s G ->
  forall E r (w : wren E r D) P1, LRl (rank k) E (ren r (subst s' A)) k P1 -> pEq P1 (ren r (subst s A)).
Proof.
  intros VA Hw Hp V E r w P1 X1.
  destruct (VTy_ren _ _ _ _ _ _ E r VA Hw Hp V w) as [P (X & EP)].
  exact (pEq_irr _ _ _ _ _ _ _ X X1 EP).
Qed.

(** ** β-redexes *)

Lemma beta_redTm E F t Cod kA kB c T : typ (evar F kA :: E) t Cod kB -> isty (evar F kA :: E) Cod kB ->
  typ E c F kA -> tyeq E (inst1 Cod c) T kB -> redTm E (tapp kB (tlam kB F t) c) (inst1 t c) T kB.
Proof.
  intros Ht HC Hc HT. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Ht)) as [_ HF].
  unfold redTm. splits.
  - eapply reds_step; [apply r_beta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ (ty_lam _ _ _ _ _ _ HF Ht) Hc HC) HT).
  - eapply ty_conv; [exact (ty_subst _ _ _ _ _ _ _ Ht Hc) | exact HT].
  - exact (eq_conv _ _ _ _ _ _ (pi_beta _ _ _ _ _ _ _ Ht Hc) HT).
Qed.

Lemma lam_pair G A kA B kB b1 b2 D s s1 s2 F1 F2 :
  VTy G A kA -> VTy (evar A kA :: G) B kB -> VTmEq (evar A kA :: G) b1 b2 B kB ->
  wf D -> haspred D Pe -> VSubEq D s s1 G -> VSubEq D s1 s2 G ->
  isty D F1 kA -> isty D F2 kA -> tyeq D (subst s A) F1 kA -> tyeq D (subst s A) F2 kA ->
  forall E r (w : wren E r D) a c P R, LRl (rank kA) E (ren r (subst s A)) kA P -> pTmEq P a c ->
  LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB R ->
  pTmEq R (tapp kB (ren r (tlam kB F1 (subst (ups s1) b1))) a) (tapp kB (ren r (tlam kB F2 (subst (ups s2) b2))) c).
Proof.
  intros VA VB Vb Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c P R XP Hac XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_refl_r _ _ _ _ V1) as V11. pose proof (VSubEq_refl_r _ _ _ _ V12) as V22.
  (* the bodies *)
  destruct (V_body _ _ _ _ _ _ _ _ _ _ _ VA Vb Hw Hp V12
              (HAF_sub _ _ _ _ _ _ VA Hw Hp (VSubEq_sym _ _ _ _ V1)) E r w a c P XP Hac) as [Q (YQ & EQ & HQ)].
  (* the codomain at [s] and at [s1] *)
  destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl _ _ _ VB) Hw Hp V1
              (HAF_refl _ _ _ _ _ _ VA Hw Hp V1) E r w a a P XP (LRl_tmrefl _ _ _ _ _ _ XP
                (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XP Hac)))) as [Q1 [_ (Y1 & _ & E1)]].
  pose proof (pEq_irr _ _ _ _ _ _ _ Y1 XR E1) as ER1.
  pose proof (LRl_conv _ _ _ _ _ _ _ XR YQ ER1) as RQ.
  pose proof (PE_tmeq2 _ _ _ _ RQ HQ) as HQ'. pose proof (PE_eq2 _ _ _ RQ EQ) as ER2.
  destruct (elem_at _ _ _ _ _ _ _ XP Hac) as (ta & tc & _).
  (* the domains *)
  destruct (VA D s s1 Hw Hp V1) as [PA1 (XA1 & EA1)].
  destruct (VA D s1 s2 Hw Hp V12) as [PA2 (XA2 & EA2)].
  pose proof (LRl_escEq _ _ _ _ _ _ XA1 EA1) as T01.
  pose proof (LRl_escEq _ _ _ _ _ _ XA2 EA2) as T12.
  assert (Hs1 : tyeq D (subst s1 A) F1 kA) by (eapply tyeq_trans; [apply tyeq_sym; exact T01 | exact HAF1]).
  assert (Hs2 : tyeq D (subst s2 A) F2 kA)
    by (eapply tyeq_trans; [apply tyeq_sym; eapply tyeq_trans; [exact T01 | exact T12] | exact HAF2]).
  (* typing of the bodies *)
  destruct (ext_ok D _ _ Hw Hp HF1) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HF2) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V11 HF1 Hs1) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V22 HF2 Hs2) as W2.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (VTmEq_refl_l _ _ _ _ _ Vb) Hw1 Hp1 W1) as (Tb1 & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vb) Hw2 Hp2 W2) as (Tb2 & _).
  destruct (VB _ _ _ Hw1 Hp1 W1) as [PB1 (XB1 & _)]. destruct (VB _ _ _ Hw2 Hp2 W2) as [PB2 (XB2 & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB1))) as IB1. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB2))) as IB2.
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF1 w) w) as R1.
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF2 w) w) as R2.
  (* the two β-reductions *)
  pose proof (LRl_antired _ _ _ _ _ XR) as AR.
  pose proof (beta_redTm _ _ _ _ _ _ a _ (ren_typ _ _ _ _ _ _ Tb1 R1) (ren_isty _ _ _ _ _ IB1 R1)
                (ty_conv _ _ _ _ _ ta (ren_tyeq _ _ _ _ _ _ HAF1 w))
                (tyeq_sym _ _ _ _ (LRl_escEq _ _ _ _ _ _ XR ER1))) as red1.
  pose proof (beta_redTm _ _ _ _ _ _ c _ (ren_typ _ _ _ _ _ _ Tb2 R2) (ren_isty _ _ _ _ _ IB2 R2)
                (ty_conv _ _ _ _ _ tc (ren_tyeq _ _ _ _ _ _ HAF2 w))
                (tyeq_sym _ _ _ _ (LRl_escEq _ _ _ _ _ _ XR ER2))) as red2.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XR HQ') as [h1 h2].
  destruct (AR _ _ red1 h1) as [_ H1]. destruct (AR _ _ red2 h2) as [_ H2].
  cbn [ren].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XR H1 (LRl_tmtrans _ _ _ _ _ _ _ _ XR HQ' (LRl_tmsym _ _ _ _ _ _ _ XR H2))).
Qed.
