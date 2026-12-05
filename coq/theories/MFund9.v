(** * Fundamental lemma, layer e: [∀] introduction and elimination. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5
  MFund6 MFund7 MFund8.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** [∀] types *)

Lemma f_tycong_fall2 G A A' B B' kA k : VTyEq2 G A A' kA -> VTyEq2 (evar A kA :: G) B B' k ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k -> VTyEq2 G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).
Proof. intros VA VB VC VC'. apply f_tyeq_decode2, f_cong_fall2; try apply VTyEq_code2; assumption. Qed.

Lemma VTy_fall2 G A B kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTy2 G (tfall kA k A B) (kpi kA k).
Proof.
  intros VA VB VC.
  exact (VTyEq_VTy2 _ _ _ _ (f_tycong_fall2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB) VC VC)).
Qed.

Lemma fall_pack_at2 G A kA B k D s : notP (kpi kA k) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank (kpi kA k)) D (tfall kA k (subst s A) (subst (ups s) B)) (kpi kA k)
      (fallPack2 D kA k (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA VC Hw Hp V) as Cs.
  pose proof (decode _ _ _ (ty_fallform_adm _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB) Cs)) as Hi.
  refine (proj1 (Fall_LR_pack2 D kA k _ _ _ _ Hw Hp Hk HiA HiB Cs Hi Hi (tyeq_refl _ _ _ Hi) _ _ _)).
  - intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w).
  - intros E r w a b P X Ha Hb. exact (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp V E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
Qed.

(** ** Instantiation redexes *)

Lemma Lbeta_redTm2 E F t Cod kA k c T : isty E F kA -> typ (evar F kA :: E) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: E) (wk t) (ren (upr S) t) (wk Cod) k ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: E) (wk Cod) (ren (upr S) Cod) k ->
  isty (evar F kA :: E) Cod k -> typ E c F kA -> tyeq E (inst1 Cod c) T k ->
  redTm E (tinst k (tLam kA k F t) c) (inst1 t c) T k.
Proof.
  intros HF Ht Hirr Hcs HC Hc HT. unfold redTm. splits2.
  - eapply reds_step; [apply r_ibeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_inst_adm _ _ _ _ _ _ _ (ty_Lam_adm _ _ _ _ _ _ HF Ht Hirr Hcs) Hc HC Hcs) HT).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Ht Hc) HT).
  - exact (eq_conv _ _ _ _ _ _ (fall_beta_adm _ _ _ _ _ _ _ HF Ht Hirr Hcs Hc) HT).
Qed.

(** The syntactic premises of [Λ], renamed into a later world. *)
Lemma Lam_ren2 D F t Cod kA k E r : isty D F kA -> typ (evar F kA :: D) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk t) (ren (upr S) t) (wk Cod) k ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Cod) (ren (upr S) Cod) k ->
  isty (evar F kA :: D) Cod k -> wren E r D ->
  isty E (ren r F) kA /\ typ (evar (ren r F) kA :: E) (ren (upr r) t) (ren (upr r) Cod) k /\
  tmeq (erestr Pc :: evar (wk (ren r F)) kA :: evar (ren r F) kA :: E)
       (wk (ren (upr r) t)) (ren (upr S) (ren (upr r) t)) (wk (ren (upr r) Cod)) k /\
  tyeq (erestr Pc :: evar (wk (ren r F)) kA :: evar (ren r F) kA :: E)
       (wk (ren (upr r) Cod)) (ren (upr S) (ren (upr r) Cod)) k /\
  isty (evar (ren r F) kA :: E) (ren (upr r) Cod) k.
Proof.
  intros HF Ht Hirr Hcs HC w. pose proof (ren_isty _ _ _ _ _ HF w) as HF'.
  pose proof (wren_up_isty _ _ _ _ _ HF' w) as W1.
  assert (HF2 : isty (evar (ren r F) kA :: E) (ren (upr r) (wk F)) kA).
  { rewrite ren_wk. apply isty_wk; exact HF'. }
  pose proof (wren_restr Pc _ _ _ (wren_up_isty _ _ _ _ _ HF2 W1)) as W3.
  pose proof (ren_tmeq _ _ _ _ _ _ _ Hirr W3) as R.
  rewrite !ren_wk, ren_uprS_wk_ren in R.
  splits2; [exact HF' | exact (ren_typ _ _ _ _ _ _ Ht W1) | exact R | exact (cst_ren2 _ _ _ _ _ _ _ HF Hcs w)
          | exact (ren_isty _ _ _ _ _ HC W1)].
Qed.

(** ** Validity of the irrelevance premise of [Λ] *)

Definition VIrr2 G A b B kA k : Prop :=
  VTmEq2 (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k.

(** The syntactic premises of [Λ] at a substitution, the codomain taken at [s0]. *)
Lemma Lam_syn2 G A b B kA k D s0 s F : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s0 s G -> isty D F kA -> tyeq D (subst s0 A) F kA ->
  typ (evar F kA :: D) (subst (ups s) b) (subst (ups s0) B) k /\
  isty (evar F kA :: D) (subst (ups s0) B) k /\
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s0) B)) k /\
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s0) B)) (ren (upr S) (subst (ups s0) B)) k.
Proof.
  intros VA VB Vb Vi VC Hw Hp V HF HAF.
  pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vs. pose proof (VSubEq_refl_l2 _ _ _ _ V) as V0.
  destruct (VA D s s0 Hw Hp (VSubEq_sym2 _ _ _ _ V)) as [PA (XA & EA)].
  assert (HAFs : tyeq D (subst s A) F kA)
    by (eapply tyeq_trans; [exact (LRl_escEq2 _ _ _ _ _ _ XA EA) | exact HAF]).
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W0.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vs HF HAFs) as Ws.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Ws) as (Tb & _).
  destruct (VB _ _ _ Hw1 Hp1 W0) as [PB (XB & EB)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ XB EB) as TBB.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A kA VA) Hw1 Hp1 Ws HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk F) kA :: evar F kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vi Hw2 Hp2 W3) as (_ & _ & Tirr).
  rewrite !subst_wk, <- ren_uprS_subst in Tirr.
  splits2.
  - exact (ty_conv _ _ _ _ _ Tb (tyeq_sym _ _ _ _ TBB)).
  - exact HiB.
  - apply eq_wkr. eapply eq_conv; [exact Tirr|]. apply tyeq_wk; [apply tyeq_sym; exact TBB | exact HwF].
  - exact (VCst_esc'2 _ _ _ _ _ _ _ _ VA VC Hw Hp V0 HF HAF).
Qed.

(** Moving an argument, through the irrelevance premise. *)
Lemma Lam_move2 G A b B kA k E t a c P : VTy2 G A kA -> VIrr2 G A b B kA k ->
  wf E -> haspred E Pe -> VSubEq2 E t t G ->
  LRl2 (rank kA) E (subst t A) kA P -> pTm P a -> pTm P c ->
  exists Q, LRl2 (rank k) E (subst (scons a t) B) k Q /\
    pTmEq Q (subst (scons a t) b) (subst (scons c t) b).
Proof.
  intros VA Vi Hw Hp V XA Ha Hc.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA XA (LRl_tyrefl2 _ _ _ _ _ XA) (LRl_tmrefl2 _ _ _ _ _ _ XA Ha)) as V1.
  assert (XA' : LRl2 (rank kA) E (subst (scons a t) (wk A)) kA P) by (rewrite subst_wk12, shift_scons2; exact XA).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XA' XA' (LRl_tyrefl2 _ _ _ _ _ XA')
                (LRl_tmrefl2 _ _ _ _ _ _ XA Hc)) as V2.
  destruct (Vi E _ _ Hw Hp (conj V2 (hp_erase _ Hp))) as [Q (Y & _ & HQ)].
  rewrite !subst_wk12, !shift_scons2, subst_scons2_uprS2 in HQ. rewrite subst_wk12, shift_scons2 in Y.
  exists Q. split; assumption.
Qed.

(** Reducible elements of the domain at one substitution are reducible2 at another. *)
Lemma dom_move2 G A kA D s s' E r (w : wren E r D) P P' a : VTy2 G A kA -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) E (ren r (subst s A)) kA P -> LRl2 (rank kA) E (ren r (subst s' A)) kA P' -> pTm P a -> pTm P' a.
Proof.
  intros VA Hw Hp V X X' h.
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P1 (X1 & E1)].
  pose proof (pEq_irr2 _ _ _ _ _ _ _ X1 X E1) as E1'.
  exact (PE_tm12 _ _ _ (LRl_conv2 _ _ _ _ _ _ _ X X' E1') h).
Qed.

Lemma Lam_pair2 G A kA B k b1 b2 D s s1 s2 F1 F2 :
  VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VTmEq2 (evar A kA :: G) b1 b2 B k ->
  VIrr2 G A b1 B kA k -> VIrr2 G A b2 B kA k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G ->
  isty D F1 kA -> isty D F2 kA -> tyeq D (subst s A) F1 kA -> tyeq D (subst s A) F2 kA ->
  forall E r (w : wren E r D) a c P R, LRl2 (rank kA) E (ren r (subst s A)) kA P -> pTm P a -> pTm P c ->
  LRl2 (rank k) E (inst1 (ren (upr r) (subst (ups s) B)) a) k R ->
  pTmEq R (tinst k (ren r (tLam kA k F1 (subst (ups s1) b1))) a)
          (tinst k (ren r (tLam kA k F2 (subst (ups s2) b2))) c).
Proof.
  intros VA VB Vb Vi1 Vi2 VC Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c P R X Ha Hc XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_refl_r2 _ _ _ _ V1) as V11. pose proof (VSubEq_refl_r2 _ _ _ _ V12) as V22.
  pose proof (LRl_escTm2 _ _ _ _ _ _ X Ha) as ta. pose proof (LRl_escTm2 _ _ _ _ _ _ X Hc) as tc.
  (* the domains *)
  destruct (VA D s s1 Hw Hp V1) as [PA1 (XA1 & EA1)]. destruct (VA D s1 s2 Hw Hp V12) as [PA2 (XA2 & EA2)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ XA1 EA1) as T01. pose proof (LRl_escEq2 _ _ _ _ _ _ XA2 EA2) as T12.
  pose proof (tyeq_trans _ _ _ _ _ T01 T12) as T02.
  assert (Hs1 : tyeq D (subst s1 A) F1 kA) by (eapply tyeq_trans; [apply tyeq_sym; exact T01 | exact HAF1]).
  assert (Hs2 : tyeq D (subst s2 A) F2 kA) by (eapply tyeq_trans; [apply tyeq_sym; exact T02 | exact HAF2]).
  (* the arguments at [s2] *)
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V11 w) as [P1 (X1 & _)].
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V22 w) as [P2 (X2 & _)].
  pose proof (dom_move2 _ _ _ _ _ _ _ _ w _ _ _ VA Hw Hp V12 X1 X2
                (dom_move2 _ _ _ _ _ _ _ _ w _ _ _ VA Hw Hp V1 X X1 Ha)) as Ha2.
  pose proof (dom_move2 _ _ _ _ _ _ _ _ w _ _ _ VA Hw Hp V12 X1 X2
                (dom_move2 _ _ _ _ _ _ _ _ w _ _ _ VA Hw Hp V1 X X1 Hc)) as Hc2.
  (* the bodies at [a] *)
  destruct (V_body2 _ _ _ _ _ _ _ _ _ _ _ VA Vb Hw Hp V12
              (HAF_sub2 _ _ _ _ _ _ VA Hw Hp (VSubEq_sym2 _ _ _ _ V1)) E r w a a P X
              (LRl_tmrefl2 _ _ _ _ _ _ X Ha)) as [Q (YQ & EQ & HQ)].
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V1
              (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V1) E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X Ha))
    as [Q1 [_ (Y1 & _ & E1)]].
  pose proof (pEq_irr2 _ _ _ _ _ _ _ Y1 XR E1) as ER1.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR YQ ER1) as RQ.
  pose proof (PE_tmeq22 _ _ _ _ RQ HQ) as HQ'. pose proof (PE_eq22 _ _ _ RQ EQ) as ER2.
  (* moving [a] to [c] in the second body *)
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V22) as V2E.
  pose proof X2 as X2'. rewrite ren_subst in X2'.
  destruct (Lam_move2 _ _ _ _ _ _ _ _ a c _ VA Vi2 HwE HpE V2E X2' Ha2 Hc2) as [Q2 (Y2 & H2)].
  rewrite !subst_kripke2 in Y2, H2. rewrite subst_kripke2 in H2.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR Y2 ER2) as RQ2.
  pose proof (PE_tmeq22 _ _ _ _ RQ2 H2) as H2'.
  (* the codomain at [c] *)
  destruct (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp V22 E r w a c P2 X2 Ha2 Hc2) as [Q3 (Y3 & E3)].
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR Y3 ER2) as RQ3.
  pose proof (PE_eq22 _ _ _ RQ3 E3) as ER3.
  (* the two reductions *)
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Vi1 VC Hw Hp V11 HF1 Hs1)
    as (Tb1 & HC1 & Hi1 & Hc1).
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi2 VC Hw Hp V22 HF2 Hs2)
    as (Tb2 & HC2 & Hi2 & Hc2').
  destruct (Lam_ren2 _ _ _ _ _ _ E r HF1 Tb1 Hi1 Hc1 HC1 w) as (HF1' & Tb1' & Hi1' & Hc1' & HC1').
  destruct (Lam_ren2 _ _ _ _ _ _ E r HF2 Tb2 Hi2 Hc2' HC2 w) as (HF2' & Tb2' & Hi2' & Hc2'' & HC2').
  pose proof (LRl_antired2 _ _ _ _ _ XR) as AR.
  pose proof (Lbeta_redTm2 _ _ _ _ _ _ a _ HF1' Tb1' Hi1' Hc1' HC1'
                (ty_conv _ _ _ _ _ ta (ren_tyeq _ _ _ _ _ _ HAF1 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER1))) as red1.
  pose proof (Lbeta_redTm2 _ _ _ _ _ _ c _ HF2' Tb2' Hi2' Hc2'' HC2'
                (ty_conv _ _ _ _ _ tc (ren_tyeq _ _ _ _ _ _ HAF2 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER3))) as red2.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR HQ') as [h1 _].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR H2') as [_ h2].
  destruct (AR _ _ red1 h1) as [_ K1]. destruct (AR _ _ red2 h2) as [_ K2].
  cbn [ren].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR K1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR HQ'
          (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR H2' (LRl_tmsym2 _ _ _ _ _ _ _ XR K2)))).
Qed.

(** ** Λ *)

Lemma f_cong_Lam2 G A A' b b' B kA k : VTyEq2 G A A' kA -> VTmEq2 (evar A kA :: G) b b' B k ->
  VIrr2 G A b B kA k -> VIrr2 G A b' B kA k -> VCst2 G A B kA k ->
  VTmEq2 G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros VAe Vb Vi Vi' VC. pose proof (VTyEq_VTy2 _ _ _ _ VAe) as VA. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (VTy_fall2 _ _ _ _ _ VA VB VC) as VP.
  vstart2. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (VP D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp V) as [PA (XA & _ & _ & HiA & HiA' & HAA')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp Vr) as [PAr (XAr & _ & _ & HiAr & _ & HA's)].
  pose proof (tyeq_refl _ _ _ HiA) as RA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiAr) as [Hw3 Hp3].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA RA) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr HiAr (tyeq_refl _ _ _ HiAr)) as W3.
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Vi VC Hw Hp Vl HiA RA) as (Tb & _ & Irb & Cb).
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi' VC Hw Hp Vr HiA' HA's)
    as (Tb' & _ & Irb' & Cb').
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi' VC Hw Hp V HiA RA) as (_ & _ & Irbs & _).
  pose proof (VCst_esc'2 _ _ _ _ _ _ _ _ VA VC Hw Hp Vr HiAr (tyeq_refl _ _ _ HiAr)) as C3.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 W1) as (_ & _ & Tbb').
  destruct (VB _ _ _ Hw3 Hp3 W3) as [PB3 (XB3 & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB3))) as HiB3.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HiA Tb Irb Cb) as TF.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HiA' Tb' Irb' Cb') as TG0.
  assert (EG : tyeq D (tfall kA k (subst s' A') (subst (ups s') B)) (tfall kA k (subst s A) (subst (ups s) B))
                 (kpi kA k)).
  { apply tyeq_sym. eapply tyeq_trans; [exact (LRl_escEq2 _ _ _ _ _ _ X0 E0)|].
    apply tyeq_decode. apply cong_fall; [exact (tyeq_code_e _ _ _ _ Hp HA's) | apply eq_refl'; exact (isty_code_e _ _ _ Hp3 HiB3)
                                       | exact (tyeq_phase_sharp _ _ _ _ _ C3) | exact (tyeq_phase_sharp _ _ _ _ _ Cb')]. }
  pose proof (ty_conv _ _ _ _ _ TG0 EG) as TG.
  pose proof (cong_Lam_adm _ _ _ _ _ _ _ _ HAA' Tbb' Irb Irbs Cb) as TFG.
  destruct (rel_dec2 (kpi kA k)) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as FI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  exists (fallPack2 D kA k (subst s A) (subst (ups s) B)). splits2; [exact FI | exact (pEq_irr2 _ _ _ _ _ _ _ X0 FI E0) |].
  assert (LP : forall s1 s2 F1 F2 b1 b2, VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G -> isty D F1 kA -> isty D F2 kA ->
     tyeq D (subst s A) F1 kA -> tyeq D (subst s A) F2 kA -> VTmEq2 (evar A kA :: G) b1 b2 B k ->
     VIrr2 G A b1 B kA k -> VIrr2 G A b2 B kA k ->
     forall E r w a c (h : pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) E r w) a),
       pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) E r w) c ->
       pTmEq (piPG2 D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)) E r w a h)
         (tinst k (ren r (tLam kA k F1 (subst (ups s1) b1))) a) (tinst k (ren r (tLam kA k F2 (subst (ups s2) b2))) c)).
  { intros s1 s2 F1 F2 b1 b2 V1 V12 HF1 HF2 HAF1 HAF2 Vb12 Vi1 Vi2 E r w a c h hc.
    destruct (HPF E r w) as [P (X & EP)]. destruct (HPG E r w a h) as [R (XR & ER)].
    apply (PE_tmeq12 _ _ _ _ ER).
    exact (Lam_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb12 Vi1 Vi2 VC Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c P R X
             (PE_tm22 _ _ _ EP h) (PE_tm22 _ _ _ EP hc) XR). }
  assert (PGt : forall E r w a h x y,
     pTmEq (piPG2 D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)) E r w a h) x y ->
     pTm (piPG2 D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)) E r w a h) x).
  { intros E r w a h x y H. destruct (HPG E r w a h) as [R (XR & ER)].
    apply (PE_tm12 _ _ _ ER). exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H))). }
  pose proof (VTmEq_refl_l2 _ _ _ _ _ Vb) as Vbb. pose proof (VTmEq_refl_r2 _ _ _ _ _ Vb) as Vbb'.
  unfold fallPack2. cbn [pTmEq]. unfold funTmEq, funTm. splits2.
  - exact TF.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) I).
    + intros E r w a h _. eapply PGt. exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA Vbb Vi Vi E r w a a h h).
    + intros E r w a c h hc _ _ _. exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA Vbb Vi Vi E r w a c h hc).
  - exact TG.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) I).
    + intros E r w a h _. eapply PGt. exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' Vbb' Vi' Vi' E r w a a h h).
    + intros E r w a c h hc _ _ _. exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' Vbb' Vi' Vi' E r w a c h hc).
  - exact TFG.
  - intros _ E r w a h _. exact (LP s s' _ _ _ _ Vl V HiA HiA' RA HAA' Vb Vi Vi' E r w a a h h).
Qed.

Lemma f_Lam2 G A b B kA k : VTy2 G A kA -> VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k -> VCst2 G A B kA k ->
  VTm2 G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof. intros VA Vb Vi VC. exact (f_cong_Lam2 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) Vb Vi Vi VC). Qed.

(** ** Instantiation

    Arguments need not be equal: at [¶e] (hence [¶c]) the instantiations
    of a function at any two arguments are equal ([∀-Irr]). *)

Lemma f_cong_inst_irr2 G f f' a a' A B kA k : VTmEq2 G f f' (tfall kA k A B) (kpi kA k) ->
  VTm2 G a A kA -> VTm2 G a' A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTmEq2 G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va Va' VB VC. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VB Va) as VBa.
  vstart2. rewrite !subst_inst1. cbn [subst].
  destruct (VBa D s s' Hw Hp V) as [P0 (X0 & E0)]. rewrite !subst_inst1 in X0, E0.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp V) as (Tf & Tf' & Tff'). cbn [subst] in Tf, Tf', Tff'.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA VC Hw Hp Vl) as Cs.
  pose proof (tyeq_phase_sharp _ _ _ _ _ Cs) as Cs'.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA)) as [ha _].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V (le_n _) XA)) as [_ ha'].
  pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha') as Ta'.
  (* the codomain does not depend on the argument *)
  pose proof (wren_id _ Hw) as wid.
  assert (XA0 : LRl2 (rank kA) D (ren (fun n => n) (subst s A)) kA PA) by (rewrite ren_id; exact XA).
  destruct (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp Vl D _ wid _ _ PA XA0 ha ha') as [Qa (Ya & Ea)].
  rewrite ren_upr_id2 in Ya, Ea.
  pose proof (LRl_escEq2 _ _ _ _ _ _ Ya Ea) as Eaa'.
  pose proof (ty_inst_adm _ _ _ _ _ _ _ Tf Ta HiB Cs) as TF.
  pose proof (ty_conv _ _ _ _ _ (ty_inst_adm _ _ _ _ _ _ _ Tf' Ta' HiB Cs) (tyeq_sym _ _ _ _ Eaa')) as TG.
  assert (Hpc : haspred D Pc) by (apply hp_erase; exact Hp).
  assert (Hirr : forall f0, typ D f0 (tfall kA k (subst s A) (subst (ups s) B)) (kpi kA k) ->
            tmeq D (tinst k f0 (subst s a)) (tinst k f0 (subst s' a')) (inst1 (subst (ups s) B) (subst s a)) k)
    by (intros f0 Hf0; exact (fall_irr_adm _ _ _ _ _ _ _ _ Hpc Hf0 HiB Cs' Ta Ta')).
  assert (TFG : tmeq D (tinst k (subst s f) (subst s a)) (tinst k (subst s' f') (subst s' a'))
                  (inst1 (subst (ups s) B) (subst s a)) k).
  { eapply Typing.eq_trans; [exact (Hirr _ Tf)|].
    eapply eq_conv; [exact (cong_inst _ _ _ _ _ _ _ _ _ Tff' (eq_refl' _ _ _ _ Ta') HiB Cs') |].
    apply tyeq_sym; exact Eaa'. }
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_kpi2 kA _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as FI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & _ & Hff)]. cbn [subst] in Xf, Hff.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf FI Hff) as H. unfold fallPack2 in H. cbn [pTmEq] in H.
  unfold funTmEq, funTm in H.
  destruct H as (_ & (_ & Hg) & _ & Hfg).
  destruct (Hg Hrk) as (_ & _ & Hg3). specialize (Hfg Hrk).
  destruct (HPF D (fun n => n) wid) as [PF0 (XF0 & EF0)].
  pose proof (LRl_irrel2 _ _ _ _ _ _ XA0 XF0) as EAF.
  assert (h : pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) D (fun n => n) wid) (subst s a))
    by (apply (PE_tm12 _ _ _ EF0), (PE_tm12 _ _ _ EAF); exact ha).
  assert (h' : pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) D (fun n => n) wid) (subst s' a'))
    by (apply (PE_tm12 _ _ _ EF0), (PE_tm12 _ _ _ EAF); exact ha').
  assert (Hok : elimOk (tfall kA k (subst s A) (subst (ups s) B)) (kpi kA k) (tinst k) (subst (ups s) B) k
                  D (fun n => n) (subst s a)).
  { unfold elimOk, codT. rewrite ren_id, ren_upr_id2. split.
    - intros f0 Hf0. exact (ty_inst_adm _ _ _ _ _ _ _ Hf0 Ta HiB Cs).
    - intros f0 g0 Hfg0. exact (cong_inst _ _ _ _ _ _ _ _ _ Hfg0 (eq_refl' _ _ _ _ Ta) HiB Cs'). }
  assert (Hok2 : elimOk2 (tfall kA k (subst s A) (subst (ups s) B)) (kpi kA k) (tinst k) (subst (ups s) B) k
                  D (fun n => n) (subst s a) (subst s' a')).
  { unfold elimOk2, codT. rewrite ren_id, ren_upr_id2. intros f0 Hf0. split.
    - exact (ty_conv _ _ _ _ _ (ty_inst_adm _ _ _ _ _ _ _ Hf0 Ta' HiB Cs) (tyeq_sym _ _ _ _ Eaa')).
    - exact (Hirr _ Hf0). }
  pose proof (Hfg D (fun n => n) wid _ h Hok) as H1.
  pose proof (Hg3 D (fun n => n) wid _ _ h h' (or_introl I) Hok Hok2) as H2.
  destruct (HPG D (fun n => n) wid _ h) as [R (XR & ER)].
  pose proof (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H1) (PE_tmeq22 _ _ _ _ ER H2)) as H12.
  rewrite !ren_id in H12. rewrite ren_upr_id2 in XR.
  exists P0. splits2; [exact X0 | exact E0 | exact (pTmEq_irr2 _ _ _ _ _ _ _ _ XR X0 H12)].
Qed.

Lemma f_cong_inst2 G f f' a a' A B kA k : VTmEq2 G f f' (tfall kA k A B) (kpi kA k) -> VTmEq2 G a a' A kA ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTmEq2 G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va VB VC.
  exact (f_cong_inst_irr2 _ _ _ _ _ _ _ _ _ Vf (VTmEq_refl_l2 _ _ _ _ _ Va) (VTmEq_refl_r2 _ _ _ _ _ Va) VB VC).
Qed.

Lemma f_inst2 G f a A B kA k : VTm2 G f (tfall kA k A B) (kpi kA k) -> VTm2 G a A kA ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G (tinst k f a) (inst1 B a) k.
Proof. apply f_cong_inst2. Qed.

Lemma f_fall_irr2 G A B f a b kA k : haspred G Pc -> VTm2 G f (tfall kA k A B) (kpi kA k) ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G a A kA -> VTm2 G b A kA ->
  VTmEq2 G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof. intros _ Vf VB VC Va Vb. exact (f_cong_inst_irr2 _ _ _ _ _ _ _ _ _ Vf Va Vb VB VC). Qed.

(** ** β *)

Lemma f_fall_beta2 G A b B a kA k : VTy2 G A kA -> VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k ->
  VCst2 G A B kA k -> VTm2 G a A kA -> VTmEq2 G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros VA Vb Vi VC Va. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vb Va) as Vba.
  vstart2. destruct (Vba D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB Vb Vi VC Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Tb & HC & Ir & Cs).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  assert (red : redTm D (subst s (tinst k (tLam kA k A b) a)) (subst s (inst1 b a)) (subst s (inst1 B a)) k).
  { pose proof X0 as X0'. rewrite subst_inst1 in X0'.
    rewrite !subst_inst1. cbn [subst].
    apply (Lbeta_redTm2 D (subst s A) (subst (ups s) b) (subst (ups s) B) kA k (subst s a)); try assumption.
    apply tyeq_refl. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0'))). }
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** ** η *)

Lemma f_fall_eta2 G A B f g kA k : VTy2 G A kA -> VTm2 G f (tfall kA k A B) (kpi kA k) ->
  VTm2 G g (tfall kA k A B) (kpi kA k) ->
  VTmEq2 (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k -> VCst2 G A B kA k ->
  VTmEq2 G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros VA Vf Vg Ve VC. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VB.
  vstart2. destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Ef & _)]. cbn [subst] in Xf, Ef |- *.
  exists Pf. splits2; [exact Xf | exact Ef |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp Vl) as (Tf & _). cbn [subst] in Tf.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vg Hw Hp V) as (_ & Tg & _). cbn [subst] in Tg.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw1 Hp1 W) as (_ & _ & Tfg). cbn [subst] in Tfg.
  rewrite !subst_wk in Tfg.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA VC Hw Hp Vl) as Cs.
  pose proof (fall_eta _ _ _ _ _ _ _ HiA Tf Tg Tfg (tyeq_phase_sharp _ _ _ _ _ Cs)) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H => Hr (match k as k0 return rel (kpi kA k0) -> rel k0 with
          | kT _ => fun _ => I | kG _ => fun H => H | kP => fun H => H end H)) Xf Tf Tg TFG). }
  pose proof (rel_kpi2 kA _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as FI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ FI Xf).
  destruct (Vf D s s Hw Hp Vl) as [Pf' (Xf' & _ & Hff)]. cbn [subst] in Xf', Hff.
  destruct (Vg D s s' Hw Hp V) as [Pg (Xg & _ & Hgg)]. cbn [subst] in Xg, Hgg.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf' FI Hff) as Hf. pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xg FI Hgg) as Hg.
  unfold fallPack2 in Hf, Hg |- *. cbn [pTmEq] in Hf, Hg |- *. unfold funTmEq in Hf, Hg |- *.
  destruct Hf as (Hf1 & _). destruct Hg as (_ & Hg2 & _).
  splits2; [exact Hf1 | exact Hg2 | exact TFG |].
  intros _ E r w a h _.
  destruct (HPG E r w a h) as [R (XR & ER)].
  apply (PE_tmeq12 _ _ _ _ ER).
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r2 _ _ _ _ VE)) as [P2 (X2 & _)].
  destruct (HPF E r w) as [P (XP & EP)].
  assert (X1' : LRl2 (rank kA) E (ren r (subst s A)) kA P1) by (rewrite ren_subst; exact X1).
  pose proof (PE_tm22 _ _ _ (LRl_irrel2 _ _ _ _ _ _ X1' XP) (PE_tm22 _ _ _ EP h)) as h1.
  pose proof (LRl_tmrefl2 _ _ _ _ _ _ X1 h1) as Ha.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 Ha) as V'.
  destruct (Ve E _ _ HwE HpE V') as [Q (Y & _ & HQ)].
  cbn [subst] in HQ. rewrite !subst_wk12, !shift_scons2 in HQ.
  rewrite <- !ren_subst in HQ. rewrite subst_kripke2 in Y.
  exact (pTmEq_irr2 _ _ _ _ _ _ _ _ Y XR HQ).
Qed.
