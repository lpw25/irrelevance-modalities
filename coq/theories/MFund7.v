(** * Fundamental lemma, layer e: [Π] introduction. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund5 MFund6.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Valid types from valid terms and equalities *)

Lemma VTm_VTy2 G t u A k : VTmEq2 G t u A k -> VTy2 G A k.
Proof. intros Vt. vstart2. destruct (Vt D s s' Hw Hp V) as [P (X & E & _)]. exists P. split; assumption. Qed.

Lemma VTyEq_VTy2 G A B k : VTyEq2 G A B k -> VTy2 G A k.
Proof.
  intros VAB. vstart2. destruct (VTyEq_at2 _ _ _ _ _ _ _ VAB Hw Hp V) as [P (X & _ & E & _)].
  exists P. split; assumption.
Qed.

Lemma VTyEq_VTy_r2 G A B k : VTyEq2 G A B k -> VTy2 G B k.
Proof. intros VAB. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_sym2 _ _ _ _ VAB)). Qed.

(** Valid types are valid codes. *)
Lemma VTyEq_code2 G A A' k : VTyEq2 G A A' k -> VTmEq2 G A A' (tsort k) (usort k).
Proof.
  intros VAB. vstart2. cbn [subst].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAB Hw Hp V) as [P (X & E & _ & HiA & HiA' & HAA')].
  destruct (VAB D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [_ [Q (_ & Y & _)]].
  exact (univ_intro2 D k _ _ P Q Hw Hp X Y E (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp HiA')
           (tyeq_code_e _ _ _ _ Hp HAA')).
Qed.

Lemma VTy_code2 G A k : VTy2 G A k -> VTm2 G A (tsort k) (usort k).
Proof. intros VA. exact (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA)). Qed.

Lemma f_tycong_pi2 G A A' B B' kA kB : VTyEq2 G A A' kA -> VTyEq2 (evar A kA :: G) B B' kB ->
  VTyEq2 G (tpi kA kB A B) (tpi kA kB A' B') (kpi kA kB).
Proof. intros VA VB. apply f_tyeq_decode2, f_cong_pi2; apply VTyEq_code2; assumption. Qed.

Lemma VTy_pi2 G A kA B kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTy2 G (tpi kA kB A B) (kpi kA kB).
Proof. intros VA VB. exact (VTyEq_VTy2 _ _ _ _ (f_tycong_pi2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB))). Qed.

(** ** Bodies under a binder *)

Lemma V_body2 G A kA b1 b2 B kB D s s' F : VTy2 G A kA -> VTmEq2 (evar A kA :: G) b1 b2 B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  (forall E r (w : wren E r D) P1, LRl2 (rank kA) E (ren r (subst s A)) kA P1 -> pEq P1 (ren r F)) ->
  forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B)) b) /\
      pTmEq Q (inst1 (ren (upr r) (subst (ups s) b1)) a) (inst1 (ren (upr r) (subst (ups s') b2)) b).
Proof.
  intros VA Vb Hw Hp V HAF E r w a b P X H.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r2 _ _ _ _ VE)) as [P2 (X2 & _)].
  assert (X1' : LRl2 (rank kA) E (ren r (subst s A)) kA P1) by (rewrite ren_subst; exact X1).
  pose proof (LRl_conv2 _ _ _ _ _ _ _ X1' X (HAF E r w P1 X1')) as PE.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 (PE_tmeq22 _ _ _ _ PE H)) as V'.
  destruct (Vb E _ _ HwE HpE V') as [Q (Y & EQ & HQ)].
  repeat rewrite subst_kripke2 in Y. repeat rewrite subst_kripke2 in EQ. repeat rewrite subst_kripke2 in HQ.
  exists Q. splits2; assumption.
Qed.

(** The domain of one substitution seen from another. *)
Lemma HAF_sub2 G A k D s s' : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s' s G ->
  forall E r (w : wren E r D) P1, LRl2 (rank k) E (ren r (subst s' A)) k P1 -> pEq P1 (ren r (subst s A)).
Proof.
  intros VA Hw Hp V E r w P1 X1.
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P (X & EP)].
  exact (pEq_irr2 _ _ _ _ _ _ _ X X1 EP).
Qed.

(** ** β-redexes *)

Lemma beta_redTm2 E F t Cod kA kB c T : typ (evar F kA :: E) t Cod kB -> isty (evar F kA :: E) Cod kB ->
  typ E c F kA -> tyeq E (inst1 Cod c) T kB -> redTm E (tapp kB (tlam kB F t) c) (inst1 t c) T kB.
Proof.
  intros Ht HC Hc HT. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Ht)) as [_ HF].
  unfold redTm. splits2.
  - eapply reds_step; [apply r_beta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ (ty_lam _ _ _ _ _ _ HF Ht) Hc HC) HT).
  - eapply ty_conv; [exact (ty_subst _ _ _ _ _ _ _ Ht Hc) | exact HT].
  - exact (eq_conv _ _ _ _ _ _ (pi_beta _ _ _ _ _ _ _ Ht Hc) HT).
Qed.

Lemma lam_pair2 G A kA B kB b1 b2 D s s1 s2 F1 F2 :
  VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTmEq2 (evar A kA :: G) b1 b2 B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G ->
  isty D F1 kA -> isty D F2 kA -> tyeq D (subst s A) F1 kA -> tyeq D (subst s A) F2 kA ->
  forall E r (w : wren E r D) a c P R, LRl2 (rank kA) E (ren r (subst s A)) kA P -> pTmEq P a c ->
  LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB R ->
  pTmEq R (tapp kB (ren r (tlam kB F1 (subst (ups s1) b1))) a) (tapp kB (ren r (tlam kB F2 (subst (ups s2) b2))) c).
Proof.
  intros VA VB Vb Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c P R XP Hac XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_refl_r2 _ _ _ _ V1) as V11. pose proof (VSubEq_refl_r2 _ _ _ _ V12) as V22.
  (* the bodies *)
  destruct (V_body2 _ _ _ _ _ _ _ _ _ _ _ VA Vb Hw Hp V12
              (HAF_sub2 _ _ _ _ _ _ VA Hw Hp (VSubEq_sym2 _ _ _ _ V1)) E r w a c P XP Hac) as [Q (YQ & EQ & HQ)].
  (* the codomain at [s] and at [s1] *)
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V1
              (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V1) E r w a a P XP (LRl_tmrefl2 _ _ _ _ _ _ XP
                (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP Hac)))) as [Q1 [_ (Y1 & _ & E1)]].
  pose proof (pEq_irr2 _ _ _ _ _ _ _ Y1 XR E1) as ER1.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR YQ ER1) as RQ.
  pose proof (PE_tmeq22 _ _ _ _ RQ HQ) as HQ'. pose proof (PE_eq22 _ _ _ RQ EQ) as ER2.
  destruct (elem_at2 _ _ _ _ _ _ _ XP Hac) as (ta & tc & _).
  (* the domains *)
  destruct (VA D s s1 Hw Hp V1) as [PA1 (XA1 & EA1)].
  destruct (VA D s1 s2 Hw Hp V12) as [PA2 (XA2 & EA2)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ XA1 EA1) as T01.
  pose proof (LRl_escEq2 _ _ _ _ _ _ XA2 EA2) as T12.
  assert (Hs1 : tyeq D (subst s1 A) F1 kA) by (eapply tyeq_trans; [apply tyeq_sym; exact T01 | exact HAF1]).
  assert (Hs2 : tyeq D (subst s2 A) F2 kA)
    by (eapply tyeq_trans; [apply tyeq_sym; eapply tyeq_trans; [exact T01 | exact T12] | exact HAF2]).
  (* typing of the bodies *)
  destruct (ext_ok2 D _ _ Hw Hp HF1) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HF2) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V11 HF1 Hs1) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V22 HF2 Hs2) as W2.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ Vb) Hw1 Hp1 W1) as (Tb1 & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vb) Hw2 Hp2 W2) as (Tb2 & _).
  destruct (VB _ _ _ Hw1 Hp1 W1) as [PB1 (XB1 & _)]. destruct (VB _ _ _ Hw2 Hp2 W2) as [PB2 (XB2 & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB1))) as IB1. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB2))) as IB2.
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF1 w) w) as R1.
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF2 w) w) as R2.
  (* the two β-reductions *)
  pose proof (LRl_antired2 _ _ _ _ _ XR) as AR.
  pose proof (beta_redTm2 _ _ _ _ _ _ a _ (ren_typ _ _ _ _ _ _ Tb1 R1) (ren_isty _ _ _ _ _ IB1 R1)
                (ty_conv _ _ _ _ _ ta (ren_tyeq _ _ _ _ _ _ HAF1 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER1))) as red12.
  pose proof (beta_redTm2 _ _ _ _ _ _ c _ (ren_typ _ _ _ _ _ _ Tb2 R2) (ren_isty _ _ _ _ _ IB2 R2)
                (ty_conv _ _ _ _ _ tc (ren_tyeq _ _ _ _ _ _ HAF2 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER2))) as red2.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR HQ') as [h1 h2].
  destruct (AR _ _ red12 h1) as [_ H1]. destruct (AR _ _ red2 h2) as [_ H2].
  cbn [ren].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR HQ' (LRl_tmsym2 _ _ _ _ _ _ _ XR H2))).
Qed.

(** ** The [Π] pack at a substitution *)

Lemma pi_pack_at2 G A kA B kB D s : notP (kpi kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank (kpi kA kB)) D (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB)
      (piPack2 D kA kB (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (decode _ _ _ (ty_piform _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB))) as Hi.
  refine (proj1 (Pi_LR_pack2 D kA kB _ _ _ _ Hw Hp Hk HiA HiB Hi Hi (tyeq_refl _ _ _ Hi) _ _ _)).
  - intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w).
  - intros E r w a b P X H.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a b P X H) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
Qed.

Lemma rel_notP2 k : rel k -> notP k.
Proof. destruct k; cbn; auto. Qed.

(** The components of the [Π] pack at a substitution, at the canonical levels. *)
Lemma pi_comps2 G A kA B kB D s : notP (kpi kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r (subst s A)) kA P /\
     PackEq P (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w)) /\
  (forall E r (w : wren E r D) a (h : pTm (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w) a),
     exists R, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB R /\
     PackEq R (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (kpi kA kB)) E r w a h)).
Proof.
  intros Hk VA VB Hw Hp V. destruct (rank_pi2 kA kB (kpi kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  assert (HF : forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r (subst s A)) kA P /\
     PackEq P (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w)).
  { intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P (X & _)].
    exists P. split; [exact X | exact (proj2 (to_canonl2 _ _ _ _ _ _ HrA X))]. }
  split; [exact HF|]. intros E r w a h. destruct (HF E r w) as [P (X & EP)].
  pose proof (PE_tm22 _ _ _ EP h) as h0.
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
              E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h0)) as [Q [_ (Y & _ & _)]].
  exists Q. split; [exact Y | exact (proj2 (to_canonl2 _ _ _ _ _ _ HrB Y))].
Qed.

(** ** λ *)

Lemma f_cong_lam2 G A A' b b' B kA kB : VTyEq2 G A A' kA -> VTmEq2 (evar A kA :: G) b b' B kB ->
  VTmEq2 G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Proof.
  intros VAe Vb. pose proof (VTyEq_VTy2 _ _ _ _ VAe) as VA. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (VTy_pi2 _ _ _ _ _ VA VB) as VP.
  vstart2. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (VP D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp V) as [PA (XA & _ & _ & HiA & HiA' & HAA')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp Vr) as [PAr (XAr & _ & _ & HiAr & _ & HA's)].
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA') as [Hw2 Hp2].
  destruct (ext_ok2 D _ _ Hw Hp HiAr) as [Hw3 Hp3].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HA's) as W2.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr HiAr (tyeq_refl _ _ _ HiAr)) as W3.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 W1) as (Tb & _ & Tbb').
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vb) Hw2 Hp2 W2) as (Tb' & _ & _).
  destruct (VB _ _ _ Hw3 Hp3 W3) as [PB3 (XB3 & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB3))) as HiB3.
  pose proof (ty_lam _ _ _ _ _ _ HiA Tb) as TF.
  pose proof (ty_lam _ _ _ _ _ _ HiA' Tb') as TG0.
  assert (EG : tyeq D (tpi kA kB (subst s' A') (subst (ups s') B)) (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB)).
  { apply tyeq_sym. eapply tyeq_trans; [exact (LRl_escEq2 _ _ _ _ _ _ X0 E0)|].
    apply tyeq_decode. apply cong_pi; [exact (tyeq_code_e _ _ _ _ Hp HA's) | apply eq_refl'; exact (isty_code_e _ _ _ Hp3 HiB3)]. }
  pose proof (ty_conv _ _ _ _ _ TG0 EG) as TG.
  pose proof (cong_lam _ _ _ _ _ _ _ _ HAA' Tbb') as TFG.
  destruct (rel_dec2 (kpi kA kB)) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (pi_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  exists (piPack2 D kA kB (subst s A) (subst (ups s) B)). splits2; [exact PI | exact (pEq_irr2 _ _ _ _ _ _ _ X0 PI E0) |].
  assert (LP : forall s1 s2 F1 F2 b1 b2, VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G -> isty D F1 kA -> isty D F2 kA ->
     tyeq D (subst s A) F1 kA -> tyeq D (subst s A) F2 kA -> VTmEq2 (evar A kA :: G) b1 b2 B kB ->
     forall E r w a c (h : pTm (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w) a),
       pTmEq (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w) a c ->
       pTmEq (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (kpi kA kB)) E r w a h)
         (tapp kB (ren r (tlam kB F1 (subst (ups s1) b1))) a) (tapp kB (ren r (tlam kB F2 (subst (ups s2) b2))) c)).
  { intros s1 s2 F1 F2 b1 b2 V1 V12 HF1 HF2 HAF1 HAF2 Vb12 E r w a c h Hac.
    destruct (HPF E r w) as [P (X & EP)]. destruct (HPG E r w a h) as [R (XR & ER)].
    apply (PE_tmeq12 _ _ _ _ ER).
    exact (lam_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb12 Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c P R X
             (PE_tmeq22 _ _ _ _ EP Hac) XR). }
  assert (PFr : forall E r w a, pTm (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w) a ->
     pTmEq (piPF2 D (subst s A) kA (rank (kpi kA kB)) E r w) a a).
  { intros E r w a h. destruct (HPF E r w) as [P (X & EP)].
    apply (PE_tmeq12 _ _ _ _ EP). apply (LRl_tmrefl2 _ _ _ _ _ _ X). exact (PE_tm22 _ _ _ EP h). }
  assert (PGt : forall E r w a h x y,
     pTmEq (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (kpi kA kB)) E r w a h) x y ->
     pTm (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (kpi kA kB)) E r w a h) x).
  { intros E r w a h x y H. destruct (HPG E r w a h) as [R (XR & ER)].
    apply (PE_tm12 _ _ _ ER). exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H))). }
  pose proof (tyeq_refl _ _ _ HiA) as RA.
  unfold piPack2. cbn [pTmEq]. unfold funTmEq, funTm. splits2.
  - exact TF.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) I).
    + intros E r w a h _. eapply PGt.
      exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA (VTmEq_refl_l2 _ _ _ _ _ Vb) E r w a a h (PFr E r w a h)).
    + intros E r w a c h hc [[]|Hac] _ _.
      exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA (VTmEq_refl_l2 _ _ _ _ _ Vb) E r w a c h Hac).
  - exact TG.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) I).
    + intros E r w a h _. eapply PGt.
      exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' (VTmEq_refl_r2 _ _ _ _ _ Vb) E r w a a h (PFr E r w a h)).
    + intros E r w a c h hc [[]|Hac] _ _.
      exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' (VTmEq_refl_r2 _ _ _ _ _ Vb) E r w a c h Hac).
  - exact TFG.
  - intros _ E r w a h _.
    exact (LP s s' _ _ _ _ Vl V HiA HiA' RA HAA' Vb E r w a a h (PFr E r w a h)).
Qed.

Lemma f_lam2 G A b B kA kB : isty G A kA -> VTy2 G A kA -> VTm2 (evar A kA :: G) b B kB ->
  VTm2 G (tlam kB A b) (tpi kA kB A B) (kpi kA kB).
Proof. intros _ VA Vb. exact (f_cong_lam2 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) Vb). Qed.
