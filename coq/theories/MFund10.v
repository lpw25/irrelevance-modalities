(** * Fundamental lemma, layer e: open and closed modalities, extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NRenC NDecl NCode NLift NLRe NLReProps NLReReflect NNfESound MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5
  MFund6 MFund7 MFund8 MFundSum.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma holds_e2 P : holds phe P = true.
Proof. destruct P; reflexivity. Qed.

Lemma VSubEq_restr2 D s s' G P : haspred D Pe -> VSubEq2 D s s' G -> VSubEq2 D s s' (erestr P :: G).
Proof. intros Hp V. split; [exact V | exact (haspred_any2 _ P Hp)]. Qed.

Lemma nonrel_pred2 P i : ~ rel (kpred P i).
Proof. destruct P; cbn; intros []. Qed.

(** A non-relevant judgement at a substitution: typing suffices. *)
Lemma nonrel_V2 G t u A k : ~ rel k -> VTy2 G A k ->
  (forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
     typ D (subst s t) (subst s A) k /\ typ D (subst s' u) (subst s A) k /\
     tmeq D (subst s t) (subst s' u) (subst s A) k) ->
  VTmEq2 G t u A k.
Proof.
  intros Hr VA H. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  destruct (H D s s' Hw Hp V) as (H1 & H2 & H3).
  exists P. splits2; [exact X | exact E | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X H1 H2 H3)].
Qed.

(** ** Open modalities *)

Lemma VTy_open2 G P A k : VTy2 (erestr P :: G) A k -> VTy2 G (topen P k A) k.
Proof. intros VA. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_open2 _ _ _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA))))). Qed.

Lemma open_LR2 D P k A PA : notP k -> wf D -> haspred D Pe -> LRl2 (rank k) D A k PA ->
  LRl2 (rank k) D (topen P k A) k (openPack D (topen P k A) k PA k P A).
Proof.
  intros Hk Hw Hp XA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  apply LRl_open2; try assumption; [| apply kle_refl2].
  apply redTy_refl2, decode, ty_openform, ty_wkr, isty_code_e; assumption.
Qed.

Lemma unbox_box_red2 D P a A k : haspred D Pe -> typ D a A k -> isty D A k ->
  redTm D (tunbox P (tbox P a)) a A k.
Proof.
  intros Hp Ha HA. unfold redTm. splits2.
  - eapply reds_step; [apply r_unboxbeta | apply reds_refl].
  - apply ty_unbox; [apply ty_box, ty_wkr; exact Ha | apply haspred_any2; exact Hp | exact HA].
  - exact Ha.
  - apply open_beta; [exact Ha | apply haspred_any2; exact Hp].
Qed.

Lemma f_cong_box2 G P a a' A k : VTmEq2 (erestr P :: G) a a' A k -> VTmEq2 G (tbox P a) (tbox P a') (topen P k A) k.
Proof.
  intros Va. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (VTy_open2 _ _ _ _ VA) as VO.
  vstart2. cbn [subst].
  destruct (VO D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  pose proof (VSubEq_restr2 _ _ _ _ P Hp V) as Vr. pose proof (VSubEq_restr2 _ _ _ _ P Hp (VSubEq_refl_l2 _ _ _ _ V)) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vr) as (Ta & Ta' & Taa').
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ P _ _ _ Ta)) as TF.
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ P _ _ _ Ta')) as TG.
  pose proof (cong_box _ _ _ _ _ _ (eq_wkr _ P _ _ _ _ Taa')) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  pose proof (open_LR2 D P k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
  exists (openPack D (topen P k (subst s A)) k PA k P (subst s A)).
  splits2; [exact OP | exact (pEq_irr2 _ _ _ _ _ _ _ X0 OP E0) |].
  cbn. splits2; try assumption. intros _.
  splits2; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) I) | exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) I) |].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vr (le_n _) XA) as Haa.
  pose proof (LRl_antired2 _ _ _ _ _ XA) as AR.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (unbox_box_red2 _ P _ _ _ Hp Ta HiA) h1) as [_ H1].
  destruct (AR _ _ (unbox_box_red2 _ P _ _ _ Hp Ta' HiA) h2) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Haa (LRl_tmsym2 _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_box2 G P a A k : VTm2 (erestr P :: G) a A k -> VTm2 G (tbox P a) (topen P k A) k.
Proof. apply f_cong_box2. Qed.

Lemma f_cong_unbox2 G P a a' A k : VTmEq2 G a a' (topen P k A) k -> haspred G P -> VTy2 G A k ->
  VTmEq2 G (tunbox P a) (tunbox P a') A k.
Proof.
  intros Va _ VA. pose proof (VTy_open2 _ _ _ _ (f_isty_wkr2 _ P _ _ VA)) as VO.
  vstart2. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa'). cbn [subst] in Ta, Ta', Taa'.
  pose proof (ty_unbox _ _ _ _ _ Ta (haspred_any2 _ P Hp) HiA) as TF.
  pose proof (ty_unbox _ _ _ _ _ Ta' (haspred_any2 _ P Hp) HiA) as TG.
  pose proof (cong_unbox _ _ _ _ _ _ Taa' (haspred_any2 _ P Hp) HiA) as TFG.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr XA TF TG TFG)].
  pose proof (open_LR2 D P k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & _ & Ha)]. cbn [subst] in Xa, Ha.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xa OP Ha) as H. cbn in H.
  destruct H as (_ & _ & _ & H). destruct (H Hr) as (_ & _ & H'). exact H'.
Qed.

Lemma f_unbox2 G P a A k : VTm2 G a (topen P k A) k -> haspred G P -> VTy2 G A k -> VTm2 G (tunbox P a) A k.
Proof. apply f_cong_unbox2. Qed.

Lemma f_open_beta2 G P a A k : VTm2 G a A k -> haspred G P -> VTmEq2 G (tunbox P (tbox P a)) a A k.
Proof.
  intros Va _. vstart2. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |]. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as (Ta & _).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0))) as HiA.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ (unbox_box_red2 _ P _ _ _ Hp Ta HiA) h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_open_eta2 G P a b A k : VTm2 G a (topen P k A) k -> VTm2 G b (topen P k A) k ->
  VTmEq2 (erestr P :: G) (tunbox P a) (tunbox P b) A k -> VTmEq2 G a b (topen P k A) k.
Proof.
  intros Va Vb Ve. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VA.
  vstart2. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & _)]. cbn [subst] in X0, E0 |- *.
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_restr2 _ _ _ _ P Hp V) as Vr. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp V) as (_ & Tb & _). cbn [subst] in Tb.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw Hp Vr) as (_ & _ & Tab). cbn [subst] in Tab.
  pose proof (open_eta _ _ _ _ _ _ Ta Tb (eq_wkr _ P _ _ _ _ Tab)) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 Ta Tb TFG)].
  destruct (VA D s s Hw Hp (VSubEq_restr2 _ _ _ _ P Hp Vl)) as [PA (XA & _)].
  pose proof (open_LR2 D P k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ OP X0).
  destruct (Va D s s Hw Hp Vl) as [Pa (Xa & _ & Ha)]. cbn [subst] in Xa, Ha.
  destruct (Vb D s s' Hw Hp V) as [Pb (Xb & _ & Hb)]. cbn [subst] in Xb, Hb.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xa OP Ha) as Ha'. pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xb OP Hb) as Hb'.
  cbn in Ha', Hb' |- *. destruct Ha' as (_ & _ & _ & Ha'). destruct Hb' as (_ & _ & _ & Hb').
  splits2; [exact Ta | exact Tb | exact TFG |]. intros _.
  destruct (Ha' Hr) as (wa & _ & _). destruct (Hb' Hr) as (_ & wb & _).
  splits2; [exact wa | exact wb |].
  destruct (Ve D s s' Hw Hp Vr) as [Pe (Xe & _ & He)]. cbn [subst] in He.
  exact (pTmEq_irr2 _ _ _ _ _ _ _ _ Xe XA He).
Qed.

(** ** Closed modalities *)

Lemma VTy_closed2 G P A k : VTy2 G A k -> VTy2 G (tclosed P k A) (kpred P (lvl k)).
Proof. intros VA. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_closed2 _ P _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA))))). Qed.

Lemma inst1_boxinst2 P B a : inst1 (boxinst P B) a = inst1 B (tcbox P a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma boxinst_ren2 P C : inst1 (ren (upr S) C) (tcbox P (tvar 0)) = boxinst P C.
Proof. unfold inst1, boxinst. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma tyeq_boxinst2 D X k P C C' i : tyeq (evar (tclosed P k X) (kpred P (lvl k)) :: D) C C' (kpred P i) ->
  isty D X k -> tyeq (evar X k :: D) (boxinst P C) (boxinst P C') (kpred P i).
Proof.
  intros H HX. destruct (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ H)) as [HwD HC].
  assert (Hw1 : wf (evar X k :: D)) by (constructor; assumption).
  pose proof (wren_wk1 _ _ _ Hw1) as w1.
  pose proof (ren_isty _ _ _ _ _ HC w1) as HC'.
  pose proof (wren_up_isty _ _ _ _ _ HC' w1) as W.
  pose proof (ren_tyeq _ _ _ _ _ _ H W) as R.
  assert (Hc : typ (evar X k :: D) (tcbox P (tvar 0)) (ren S (tclosed P k X)) (kpred P (lvl k))).
  { cbn [ren]. apply ty_cbox. apply ty_var; [exact Hw1 | exact (look_here X k D)]. }
  pose proof (tyeq_subst _ _ _ _ _ _ _ R Hc) as T. rewrite !boxinst_ren2 in T. exact T.
Qed.

Lemma f_cong_cbox2 G P a a' A k : VTmEq2 G a a' A k ->
  VTmEq2 G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros Va. apply nonrel_V2; [apply nonrel_pred2 | exact (VTy_closed2 _ P _ _ (VTm_VTy2 _ _ _ _ _ Va)) |].
  intros D s s' Hw Hp V. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  splits2; [apply ty_cbox; exact Ta | apply ty_cbox; exact Ta' | apply cong_cbox; exact Taa'].
Qed.

Lemma f_cbox2 G P a A k : VTm2 G a A k -> VTm2 G (tcbox P a) (tclosed P k A) (kpred P (lvl k)).
Proof. apply f_cong_cbox2. Qed.

Lemma f_cong_letbox2 G P A B B' a a' b b' k i : VTy2 G A k ->
  VTyEq2 (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' (kpred P i) ->
  VTmEq2 G a a' (tclosed P k A) (kpred P (lvl k)) ->
  VTmEq2 (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  VTmEq2 G (tletbox P B a b) (tletbox P B' a' b') (inst1 B a) (kpred P i).
Proof.
  intros VA VB Va Vb. pose proof (VTy_closed2 _ P _ _ VA) as VC.
  apply nonrel_V2; [apply nonrel_pred2 | exact (f_isty_subst2 _ _ _ _ _ _ (VTyEq_VTy2 _ _ _ _ VB) (VTmEq_refl_l2 _ _ _ _ _ Va)) |].
  intros D s s' Hw Hp V. rewrite subst_inst1. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VC D s s' Hw Hp V) as [PC (XC & EC)].
  destruct (VC D s' s' Hw Hp Vr) as [PC' (XC' & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC))) as HiC. cbn [subst] in HiC.
  destruct (ext_ok2 D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VC Hw Hp V HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W2.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VB Hw1 Hp1 W1) as [_ (_ & _ & _ & HiB & HiB' & HBB')].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa'). cbn [subst] in Ta, Ta', Taa'.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as (Tb & Tb' & Tbb'). rewrite subst_boxinst in Tb, Tb', Tbb'.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XC) as Haa.
  destruct (VB D _ _ Hw Hp (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XC XC' EC Haa)) as [P1 [_ (X1 & _ & E1)]].
  pose proof (LRl_escEq2 _ _ _ _ _ _ X1 E1) as T1. rewrite !subst_scons2 in T1.
  splits2.
  - exact (ty_letbox _ _ _ _ _ _ _ _ HiA Ta HiB Tb).
  - eapply ty_conv; [| apply tyeq_sym; exact T1].
    exact (ty_letbox _ _ _ _ _ _ _ _ HiA Ta' HiB'
             (ty_conv _ _ _ _ _ Tb' (tyeq_boxinst2 _ _ _ _ _ _ _ HBB' HiA))).
  - exact (cong_letbox _ _ _ _ _ _ _ _ _ _ _ HiA HBB' Taa' Tbb').
Qed.

Lemma f_letbox2 G P A B a b k i : VTy2 G A k -> VTm2 G a (tclosed P k A) (kpred P (lvl k)) ->
  VTy2 (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  VTm2 (evar A k :: G) b (boxinst P B) (kpred P i) -> VTm2 G (tletbox P B a b) (inst1 B a) (kpred P i).
Proof. intros VA Va VB Vb. exact (f_cong_letbox2 _ _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Va Vb). Qed.

Lemma f_closed_beta2 G P A B a b k i : VTm2 G a A k ->
  VTy2 (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  VTm2 (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VTmEq2 G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) (kpred P i).
Proof.
  intros Va VB Vb. pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vb Va) as Vrhs. rewrite inst1_boxinst2 in Vrhs.
  pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (VTy_closed2 _ P _ _ VA) as VC.
  apply nonrel_V2; [apply nonrel_pred2 | exact (VTm_VTy2 _ _ _ _ _ Vrhs) |].
  intros D s s' Hw Hp V.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vrhs Hw Hp V) as (_ & T2 & T12).
  repeat rewrite subst_inst1 in T2. repeat rewrite subst_inst1 in T12. repeat rewrite subst_inst1.
  cbn [subst] in T2, T12 |- *.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VC D s s Hw Hp Vl) as [PC (XC & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC))) as HiC. cbn [subst] in HiC.
  destruct (ext_ok2 D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VC Hw Hp Vl HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W2.
  destruct (VB _ _ _ Hw1 Hp1 W1) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as (Tb & _). rewrite subst_boxinst in Tb.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  splits2.
  - exact (ty_letbox _ _ _ _ _ _ _ _ HiA (ty_cbox _ P _ _ _ Ta) HiB Tb).
  - exact T2.
  - eapply eq_trans; [exact (closed_beta _ _ _ _ _ _ _ _ Ta HiB Tb) | exact T12].
Qed.

(** ** Extension types *)

Lemma VTy_ext2 G P A b k : VTy2 G A k -> VTm2 (erestr P :: G) b A k -> VTy2 G (text P k A b) (kpred P (lvl k)).
Proof. intros VA Vb. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_ext2 _ P _ _ _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA)) Vb))). Qed.

Lemma outS_red2 D P A a b k : haspred D Pe -> typ D a (text P k A b) (kpred P (lvl k)) -> typ D b A k -> isty D A k ->
  redTm D (toutS P b a) b A k.
Proof.
  intros Hp Ha Hb HA. unfold redTm. splits2.
  - eapply reds_step; [apply r_outSirr, holds_e2 | apply reds_refl].
  - exact (ty_outS _ _ _ _ _ _ Ha (ty_wkr _ P _ _ _ Hb) HA).
  - exact Hb.
  - exact (ext_irr _ _ _ _ _ _ (haspred_any2 _ P Hp) Ha (ty_wkr _ P _ _ _ Hb)).
Qed.

Lemma typ_restr_flat_in_e2 D P t A k : haspred D Pe -> typ (erestr P :: D) t A k -> typ (erestr P :: elock Mflat :: D) t A k.
Proof.
  intros Hp H. pose proof (typ_wf _ _ _ _ H) as Hw. pose proof (wf_inv_restr _ _ Hw) as HwD.
  pose proof (ren_typ _ _ _ _ _ _ H (wren_restr P _ _ _ (wren_flat_in_phase _ HwD (hp_erase _ Hp)))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma tmeq_restr_flat_in_e2 D P t u A k : haspred D Pe -> tmeq (erestr P :: D) t u A k ->
  tmeq (erestr P :: elock Mflat :: D) t u A k.
Proof.
  intros Hp H. pose proof (tmeq_wf _ _ _ _ _ H) as Hw. pose proof (wf_inv_restr _ _ Hw) as HwD.
  pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_restr P _ _ _ (wren_flat_in_phase _ HwD (hp_erase _ Hp)))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma f_cong_inS2 G P A a a' b k : VTmEq2 G a a' A k -> VTmEq2 (erestr P :: G) a b A k ->
  VTmEq2 G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Proof.
  intros Va Vab. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (VTmEq_refl_r2 _ _ _ _ _ Vab) as Vb.
  apply nonrel_V2; [apply nonrel_pred2 | exact (VTy_ext2 _ _ _ _ _ VA Vb) |].
  intros D s s' Hw Hp V. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vab Hw Hp (VSubEq_restr2 _ _ _ _ P Hp (VSubEq_refl_l2 _ _ _ _ V))) as (_ & Tb & Tab).
  destruct (VA D s s' Hw Hp V) as [PA0 (XA0 & _)].
  pose proof (isty_flat_in_e _ _ _ Hp (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA0)))) as HiA.
  pose proof (ty_wkr _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp Tb)) as Tb'.
  splits2.
  - exact (ty_inS_adm _ _ _ _ _ _ Ta (eq_wkr _ P _ _ _ _ Tab) HiA Tb').
  - exact (ty_inS_adm _ _ _ _ _ _ Ta' (eq_wkr _ P _ _ _ _ (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Taa') Tab)) HiA Tb').
  - exact (cong_inS_adm _ _ _ _ _ _ _ Taa' (eq_wkr _ P _ _ _ _ Tab) HiA Tb').
Qed.

Lemma f_inS2 G P A a b k : VTm2 G a A k -> VTmEq2 (erestr P :: G) a b A k ->
  VTm2 G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof. apply f_cong_inS2. Qed.

Lemma f_cong_outS2 G P A a a' b b' k : VTmEq2 G a a' (text P k A b) (kpred P (lvl k)) -> VTmEq2 (erestr P :: G) b b' A k ->
  VTy2 G A k -> VTmEq2 G (toutS P b a) (toutS P b' a') A k.
Proof.
  intros Va Vb VA. vstart2. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  pose proof (VSubEq_restr2 _ _ _ _ P Hp V) as Vr.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vr) as (Tb & Tb' & Tbb').
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & _). cbn [subst] in Ta, Ta'.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vb Hw Hp Vr (le_n _) XA) as Hbb.
  assert (Ta'' : typ D (subst s' a') (text P k (subst s A) (subst s' b')) (kpred P (lvl k))).
  { eapply ty_conv; [exact Ta'|]. apply tyeq_decode. apply cong_ext;
      [apply eq_refl'; exact (typ_flat_in_e _ _ _ _ Hp (isty_code_e _ _ _ Hp HiA))
      | exact (eq_wkr _ P _ _ _ _ (tmeq_flat_in_e _ _ _ _ _ Hp Tbb'))]. }
  pose proof (LRl_antired2 _ _ _ _ _ XA) as AR.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Hbb) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (outS_red2 _ _ _ _ _ _ Hp Ta Tb HiA) h1) as [_ H1].
  destruct (AR _ _ (outS_red2 _ _ _ _ _ _ Hp Ta'' Tb' HiA) h2) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Hbb (LRl_tmsym2 _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_outS2 G P A a b k : VTm2 G a (text P k A b) (kpred P (lvl k)) -> VTm2 (erestr P :: G) b A k ->
  VTy2 G A k -> VTm2 G (toutS P b a) A k.
Proof. apply f_cong_outS2. Qed.

Lemma f_ext_beta2 G P A a b k : VTm2 G a A k -> VTmEq2 (erestr P :: G) a b A k ->
  VTm2 G (tinS P a) (text P k A b) (kpred P (lvl k)) -> VTmEq2 G (toutS P b (tinS P a)) a A k.
Proof.
  intros Va Vab Vin. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  vstart2. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vin Hw Hp Vl) as (T1 & _). cbn [subst] in T1.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vab Hw Hp (VSubEq_restr2 _ _ _ _ P Hp Vl)) as (_ & Tb & _).
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ (f_eq_sym2 _ _ _ _ _ Vab) Hw Hp (VSubEq_restr2 _ _ _ _ P Hp V) (le_n _) XA) as Hba.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Hba) as (_ & _ & _ & h1 & _).
  destruct (LRl_antired2 _ _ _ _ _ XA _ _ (outS_red2 _ _ _ _ _ _ Hp T1 Tb HiA) h1) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 Hba).
Qed.

Lemma f_ext_eta2 G P A a b c k : VTm2 G a (text P k A c) (kpred P (lvl k)) ->
  VTm2 G b (text P k A c) (kpred P (lvl k)) -> VTmEq2 G (toutS P c a) (toutS P c b) A k ->
  VTmEq2 G a b (text P k A c) (kpred P (lvl k)).
Proof.
  intros Va Vb Ve. apply nonrel_V2; [apply nonrel_pred2 | exact (VTm_VTy2 _ _ _ _ _ Va) |].
  intros D s s' Hw Hp V. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vl) as (Tb & _). cbn [subst] in Tb.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp V) as (_ & Tb' & Tbb'). cbn [subst] in Tb', Tbb'.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw Hp Vl) as (_ & _ & Tcab). cbn [subst] in Tcab.
  splits2; [exact Ta | exact Tb' | eapply eq_trans; [exact (ext_eta _ _ _ _ _ _ _ Ta Tb Tcab) | exact Tbb']].
Qed.

Lemma f_ext_irr2 G P A a b k : haspred G P -> VTm2 G a (text P k A b) (kpred P (lvl k)) ->
  VTm2 (erestr P :: G) b A k -> VTmEq2 G (toutS P b a) b A k.
Proof.
  intros _ Va Vb. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VA.
  vstart2. pose proof (VSubEq_restr2 _ _ _ _ P Hp V) as Vr.
  destruct (VA D s s' Hw Hp Vr) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vr) as (Tb & _).
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vb Hw Hp Vr (le_n _) XA) as Hbb.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Hbb) as (_ & _ & _ & h1 & _).
  destruct (LRl_antired2 _ _ _ _ _ XA _ _ (outS_red2 _ _ _ _ _ _ Hp Ta Tb HiA) h1) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 Hbb).
Qed.

(** ** The flat modality *)

(** Worlds under a [♭]-lock: at [¶e] every variable is crisp, so a valid
    substitution into [Γ] is also one at [♭, Δ]. *)

Lemma VEnt_pw2 D s1 s1' s2 s2' A k : (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  VEnt2 D s1 s1' A k -> VEnt2 D s2 s2' A k.
Proof.
  intros E E' [P [P' (X & X' & Eq & H)]].
  rewrite (subst_ext A (shift2 s1) (shift2 s2) (fun n => E (S n))) in X.
  rewrite (subst_ext A (shift2 s1') (shift2 s2') (fun n => E' (S n))) in X', Eq.
  rewrite E, E' in H. exists P, P'. splits2; assumption.
Qed.

Lemma VSubEq_pw_both2 D G : forall s1 s1' s2 s2', (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  (VSubEq2 D s1 s1' G -> VSubEq2 D s2 s2' G) /\ (VSubEqC2 D s1 s1' G -> VSubEqC2 D s2 s2' G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s1 s1' s2 s2' E E'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw2 _ _ _ _ _ _ _ E E' Ee)].
  - exact (proj2 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _ _ _ E E') V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _ _ _ E E') V) | exact H].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw2 _ _ _ _ _ _ _ E E' Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw2 _ _ _ _ _ _ _ E E' Ee)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _ _ _ E E') V) | exact (proj2 (IH _ _ _ _ E E') V)].
  - exact (proj2 (IH _ _ _ _ E E') V).
  - exact (proj1 (IH _ _ _ _ E E') V).
  - exact (proj1 (IH _ _ _ _ E E') V).
Qed.

Lemma VSubEq_pw2 D s1 s1' s2 s2' G : (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  VSubEq2 D s1 s1' G -> VSubEq2 D s2 s2' G.
Proof. intros E E'. exact (proj1 (VSubEq_pw_both2 D G s1 s1' s2 s2' E E')). Qed.

Lemma wf_flat2 D : wf D -> wf (elock Mflat :: D).
Proof. intros H. exact (wf_lock _ _ H). Qed.

Lemma hp_flat2 D : haspred D Pe -> haspred (elock Mflat :: D) Pe.
Proof. intros H. exact (hp_lock _ _ _ H). Qed.

Lemma VSubEq_flat02 D s s' G : wf D -> haspred D Pe -> VSubEq2 D s s' G -> VSubEq2 (elock Mflat :: D) s s' G.
Proof.
  intros Hw Hp V. pose proof (VSubEq_wk2 _ _ _ _ _ _ (wren_flat_in_phase _ Hw (hp_erase _ Hp)) V) as V'.
  exact (VSubEq_pw2 _ _ _ _ _ _ (fun n => ren_id (s n)) (fun n => ren_id (s' n)) V').
Qed.

(** A valid substitution at [Δ] is one into [♭Γ] at [♭Δ]. *)
Lemma VSubEq_flat2 D s s' G : wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  VSubEq2 (elock Mflat :: D) s s' (elock Mflat :: G).
Proof. intros Hw Hp V. exact (VSubEq_lock2 Mflat _ _ _ _ (VSubEq_flat02 _ _ _ _ Hw Hp V)). Qed.

Lemma VSubEq_lockF2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s s' (elock Mflat :: G).
Proof. exact (VSubEq_lock2 Mflat D s s' G). Qed.

Lemma VTy_unlock2 m G A k : VTy2 (elock m :: G) A k -> VTy2 G A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_lock2 m _ _ _ _ V)). Qed.
Lemma VTm_unlock2 m G t A k : VTm2 (elock m :: G) t A k -> VTm2 G t A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_lock2 m _ _ _ _ V)). Qed.
Lemma VTyEq_unlock2 m G A B k : VTyEq2 (elock m :: G) A B k -> VTyEq2 G A B k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_lock2 m _ _ _ _ V)). Qed.
Lemma VTmEq_unlock2 m G t u A k : VTmEq2 (elock m :: G) t u A k -> VTmEq2 G t u A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_lock2 m _ _ _ _ V)). Qed.

Lemma VSubEq_unflat2 D s s' G : wf D -> VSubEq2 (elock Mflat :: D) s s' G -> VSubEq2 D s s' G.
Proof.
  intros Hw V. pose proof (VSubEq_wk2 _ _ _ _ _ _ (wren_flat_out _ Hw) V) as V'.
  exact (VSubEq_pw2 _ _ _ _ _ _ (fun n => ren_id (s n)) (fun n => ren_id (s' n)) V').
Qed.

(** Packs2 move between [Δ] and [♭, Δ] (at [¶e]). *)
Lemma LRl_flat_in2 L D A k P : wf D -> haspred D Pe -> LRl2 L D A k P ->
  exists P', LRl2 L (elock Mflat :: D) A k P' /\ PackWk2 (fun n => n) P P'.
Proof.
  intros Hw Hp X. destruct (LRl_wk2 _ _ _ _ _ X _ _ (wren_flat_in_phase _ Hw (hp_erase _ Hp))) as [P' (X' & W)].
  rewrite ren_id in X'. exists P'. split; assumption.
Qed.

Lemma LRl_flat_out2 L D A k P : wf D -> LRl2 L (elock Mflat :: D) A k P ->
  exists P', LRl2 L D A k P' /\ PackWk2 (fun n => n) P P'.
Proof.
  intros Hw X. destruct (LRl_wk2 _ _ _ _ _ X _ _ (wren_flat_out _ Hw)) as [P' (X' & W)].
  rewrite ren_id in X'. exists P'. split; assumption.
Qed.

Lemma PackWk_id_tmeq2 P P' t u : PackWk2 (fun n => n) P P' -> pTmEq P t u -> pTmEq P' t u.
Proof. intros (_ & _ & W) H. pose proof (W _ _ H) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma PackWk_id_eq2 P P' B : PackWk2 (fun n => n) P P' -> pEq P B -> pEq P' B.
Proof. intros (W & _ & _) H. pose proof (W _ H) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma LRl_flat2 l G A k k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tflat k0 A0) k ->
  kle k0 k -> LRl2 l (elock Mflat :: G) A0 k0 PA -> LRl2 l G A k (flatPack2 G A k PA k0 A0).
Proof. intros. destruct l; cbn in *; apply LRflat2; assumption. Qed.

Lemma flat_isty2 D A k : haspred D Pe -> isty (elock Mflat :: D) A k -> isty D (tflat k A) k.
Proof. intros Hp Hi. apply decode, ty_flatform, isty_code_e; [apply hp_flat2; exact Hp | exact Hi]. Qed.

Lemma flat_LR2 D k F PA : notP k -> wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) F k PA ->
  LRl2 (rank k) D (tflat k F) k (flatPack2 D (tflat k F) k PA k F).
Proof.
  intros Hk Hw Hp XA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  apply LRl_flat2; try assumption; [| apply kle_refl2].
  apply redTy_refl2, flat_isty2; assumption.
Qed.

Lemma flat_LR_any2 D k F PA : wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) F k PA ->
  exists PF, LRl2 (rank k) D (tflat k F) k PF.
Proof.
  intros Hw Hp XA. destruct (notP_dec2 k) as [Hk|Hk].
  - eexists. exact (flat_LR2 _ _ _ _ Hk Hw Hp XA).
  - subst k. eexists. apply LRl_prop2; try assumption.
    apply flat_isty2; [exact Hp | exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA)))].
Qed.

Lemma flat_eq2 D k A A' PA PA' PF : wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) A k PA ->
  LRl2 (rank k) (elock Mflat :: D) A' k PA' -> pEq PA A' -> LRl2 (rank k) D (tflat k A) k PF -> pEq PF (tflat k A').
Proof.
  intros Hw Hp XA XA' EA XF.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA'))) as HiA'.
  pose proof (tyeq_decode _ _ _ _ (cong_flat _ _ _ _ (tyeq_code_e _ _ _ _ (hp_flat2 _ Hp) (LRl_escEq2 _ _ _ _ _ _ XA EA)))) as E.
  pose proof (flat_isty2 _ _ _ Hp HiA') as Hi'.
  destruct (notP_dec2 k) as [Hk|Hk].
  - apply (pEq_irr2 _ _ _ _ _ _ _ (flat_LR2 _ _ _ _ Hk Hw Hp XA) XF).
    cbn [pEq flatPack2]. split; [exact E|]. exists A'. split; [apply redTy_refl2; exact Hi' | exact EA].
  - subst k. apply (pEq_irr2 _ _ _ _ _ _ _ (LRl_prop2 _ _ _ Hw Hp (flat_isty2 _ _ _ Hp (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))))) XF).
    cbn. split; assumption.
Qed.

(** Irrelevant kinds: any two terms are equal. *)
Lemma nonrel_irr2 D a b A k : ~ rel k -> haspred D Pe -> isty D A k -> typ D a A k -> typ D b A k -> tmeq D a b A k.
Proof.
  intros Hr Hp HA Ha Hb. destruct k as [i|i|]; [contradiction Hr; exact I | |].
  - exact (ghost_irr _ _ _ _ _ Hp HA Ha Hb).
  - exact (prop_irr _ _ _ _ (hp_erase _ Hp) HA Ha Hb).
Qed.

(** Introduction and inversion for the flat pack. *)
Lemma fint_in2 D k A PA PF a a' : wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) A k PA ->
  LRl2 (rank k) D (tflat k A) k PF -> pTmEq PA a a' -> pTmEq PF (tfint a) (tfint a').
Proof.
  intros Hw Hp XA XF H. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (elem_at2 _ _ _ _ _ _ _ XA H) as (ta & ta' & taa & _).
  pose proof (ty_fint _ _ _ _ HiA ta) as T1. pose proof (ty_fint _ _ _ _ HiA ta') as T2.
  pose proof (cong_fint _ _ _ _ _ HiA taa) as T12.
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr XF T1 T2 T12)].
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ (flat_LR2 _ _ _ _ (rel_notP2 _ Hr) Hw Hp XA) XF).
  cbn [pTmEq flatPack2]. splits2; try assumption. intros _. exists (tfint a), (tfint a').
  splits2; [apply redTm_refl2; exact T1 | apply redTm_refl2; exact T2 |].
  left. exists a, a'. splits2; [reflexivity | reflexivity | exact H].
Qed.

Lemma reds_whnf_refl2 ph t w : reds ph t w -> whnf ph t -> whnf ph w -> w = t.
Proof. intros R Ht Hw. exact (reds_whnf_det2 _ _ _ _ R Hw (reds_refl _ _) Ht). Qed.

Lemma fint_out2 D k A PA PF a a' : rel k -> wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) A k PA ->
  LRl2 (rank k) D (tflat k A) k PF -> pTmEq PF (tfint a) (tfint a') -> pTmEq PA a a'.
Proof.
  intros Hr Hw Hp XA XF H.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XF (flat_LR2 _ _ _ _ (rel_notP2 _ Hr) Hw Hp XA) H) as H'.
  cbn [pTmEq flatPack2] in H'. destruct H' as (_ & _ & _ & H').
  destruct (H' Hr) as (wt & wu & (R1 & _) & (R2 & _) & [(a0 & a0' & -> & -> & Ha) | ([N1 C1] & _)]).
  - pose proof (reds_whnf_refl2 _ _ _ R1 I I) as E1. pose proof (reds_whnf_refl2 _ _ _ R2 I I) as E2.
    injection E1 as ->. injection E2 as ->. exact Ha.
  - pose proof (reds_whnf_refl2 _ _ _ R1 I N1) as E1. subst wt. exfalso. exact (C1 I).
Qed.

(** Elements of the flat pack are reducible2 to introductions or neutrals. *)
Lemma flat_elem2 D k A PA PF t : rel k -> wf D -> haspred D Pe -> LRl2 (rank k) (elock Mflat :: D) A k PA ->
  LRl2 (rank k) D (tflat k A) k PF -> pTm PF t ->
  exists w, redTm D t w (tflat k A) k /\ ((exists a, w = tfint a /\ pTm PA a) \/ (neutral phe w /\ neNf D w (tflat k A))).
Proof.
  intros Hr Hw Hp XA XF H.
  pose proof (PE_tm12 _ _ _ (LRl_irrel2 _ _ _ _ _ _ XF (flat_LR2 _ _ _ _ (rel_notP2 _ Hr) Hw Hp XA)) H) as H'.
  cbn [pTm flatPack2] in H'. exact (proj2 H' Hr).
Qed.

(** *** Formation and introduction *)

Lemma flat_at2 D k A A' : wf D -> haspred D Pe -> CodeAt2 (elock Mflat :: D) A A' k ->
  CodeAt2 D (tflat k A) (tflat k A') k.
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_flatform _ _ _ HA) as TX. pose proof (ty_flatform _ _ _ HA') as TY.
  pose proof (cong_flat _ _ _ _ HAA) as TXY.
  unfold CodeAt2. splits2; [exact TX | exact TY | exact TXY |].
  destruct (notP_dec2 k) as [Hk|Hk].
  - exists (flatPack2 D (tflat k A) k PA k A). split.
    + apply LRl_flat2; try assumption; [apply redTy_refl2, decode, TX | apply kle_refl2].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'. splits2; [apply redTy_refl2, decode, TY | exact EA].
  - subst k. apply prop_LR2; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
Qed.

Lemma f_cong_flat2 G A A' k : VTmEq2 (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEq2 G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply flat_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA (elock Mflat :: D) s s' (wf_flat2 _ Hw) (hp_flat2 _ Hp) (VSubEq_flat2 _ _ _ _ Hw Hp V)).
  - exact (VCode_at2 _ A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) (elock Mflat :: D) s s' (wf_flat2 _ Hw) (hp_flat2 _ Hp)
             (VSubEq_flat2 _ _ _ _ Hw Hp V)).
Qed.

Lemma f_flatform2 G A k : VTm2 (elock Mflat :: G) A (tsort k) (usort k) -> VTm2 G (tflat k A) (tsort k) (usort k).
Proof. apply f_cong_flat2. Qed.

Lemma VTy_flat2 G A k : VTy2 (elock Mflat :: G) A k -> VTy2 G (tflat k A) k.
Proof. intros VA. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_flat2 _ _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA))))). Qed.

Lemma f_cong_fint2 G A a a' k : VTy2 (elock Mflat :: G) A k -> VTmEq2 (elock Mflat :: G) a a' A k ->
  VTmEq2 G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros VA Va. vstart2. cbn [subst].
  pose proof (VSubEq_flat2 _ _ _ _ Hw Hp V) as Vf. pose proof (wf_flat2 _ Hw) as Hwf. pose proof (hp_flat2 _ Hp) as Hpf.
  destruct (VA (elock Mflat :: D) s s' Hwf Hpf Vf) as [PA (XA & EA)].
  destruct (VA (elock Mflat :: D) s' s' Hwf Hpf (VSubEq_refl_r2 _ _ _ _ Vf)) as [PA' (XA' & _)].
  destruct (flat_LR_any2 _ _ _ _ Hw Hp XA) as [PF XF].
  exists PF. splits2; [exact XF | exact (flat_eq2 _ _ _ _ _ _ _ Hw Hp XA XA' EA XF) |].
  apply (fint_in2 _ _ _ _ _ _ _ Hw Hp XA XF).
  exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hwf Hpf Vf (le_n _) XA).
Qed.

Lemma f_fint2 G A a k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) a A k ->
  VTm2 G (tfint a) (tflat k A) k.
Proof. apply f_cong_fint2. Qed.

(** ** Crisp substitution *)

Lemma VSubEq_cinst2 D s s' G A k a : wf D -> haspred D Pe -> VSubEq2 D s s' G -> VTm2 (elock Mflat :: G) a A k ->
  VSubEq2 D (scons (subst s a) s) (scons (subst s' a) s') (ecrisp A k :: G).
Proof. intros Hw Hp V Va. exact (VSubEq_inst2 D s s' G A k a Hw Hp V (VTm_unlock2 _ _ _ _ _ Va)). Qed.

Lemma f_isty_csubst2 G A k B k' a : VTy2 (ecrisp A k :: G) B k' -> VTm2 (elock Mflat :: G) a A k -> VTy2 G (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_cinst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_csubst2 G A k t B k' a : VTm2 (ecrisp A k :: G) t B k' -> VTm2 (elock Mflat :: G) a A k ->
  VTm2 G (inst1 t a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_cinst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_tyeq_csubst2 G A k B B' k' a : VTyEq2 (ecrisp A k :: G) B B' k' -> VTm2 (elock Mflat :: G) a A k ->
  VTyEq2 G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_cinst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_eq_csubst2 G A k t u B k' a : VTmEq2 (ecrisp A k :: G) t u B k' -> VTm2 (elock Mflat :: G) a A k ->
  VTmEq2 G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_cinst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.

(** ** The sharp modality *)

Lemma LRl_sharp2 l G A k k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tsharp k0 A0) k ->
  kle k0 k -> LRl2 l G A0 k0 PA -> LRl2 l G A k (sharpPack G A k PA k0 A0).
Proof. intros. destruct l; cbn in *; apply LRsharp2; assumption. Qed.

Lemma sharp_isty2 D A k : haspred D Pe -> isty D A k -> isty D (tsharp k A) k.
Proof. intros Hp Hi. apply decode, ty_sharpform, isty_code_e; assumption. Qed.

Lemma sharp_LR2 D k F PA : notP k -> wf D -> haspred D Pe -> LRl2 (rank k) D F k PA ->
  LRl2 (rank k) D (tsharp k F) k (sharpPack D (tsharp k F) k PA k F).
Proof.
  intros Hk Hw Hp XA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  apply LRl_sharp2; try assumption; [| apply kle_refl2]. apply redTy_refl2, sharp_isty2; assumption.
Qed.

Lemma sharp_at2 D k A A' : wf D -> haspred D Pe -> CodeAt2 D A A' k -> CodeAt2 D (tsharp k A) (tsharp k A') k.
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_sharpform _ _ _ HA) as TX. pose proof (ty_sharpform _ _ _ HA') as TY.
  pose proof (cong_sharp _ _ _ _ HAA) as TXY.
  unfold CodeAt2. splits2; [exact TX | exact TY | exact TXY |].
  destruct (notP_dec2 k) as [Hk|Hk].
  - exists (sharpPack D (tsharp k A) k PA k A). split.
    + apply LRl_sharp2; try assumption; [apply redTy_refl2, decode, TX | apply kle_refl2].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'. splits2; [apply redTy_refl2, decode, TY | exact EA].
  - subst k. apply prop_LR2; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
Qed.

Lemma f_cong_sharp2 G A A' k : VTmEq2 G A A' (tsort k) (usort k) ->
  VTmEq2 G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply sharp_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp V).
  - exact (VCode_at2 _ A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp V).
Qed.

Lemma f_sharpform2 G A k : VTm2 G A (tsort k) (usort k) -> VTm2 G (tsharp k A) (tsort k) (usort k).
Proof. apply f_cong_sharp2. Qed.

Lemma VTy_sharp2 G A k : VTy2 G A k -> VTy2 G (tsharp k A) k.
Proof. intros VA. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_sharp2 _ _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA))))). Qed.

Lemma sel_ty2 D A M k : haspred D Pe -> isty D A k -> typ D M (tsharp k A) k -> typ D (tsel M) A k.
Proof. intros Hp Hi HM. apply ty_sel; [apply isty_flat_in_e | apply typ_flat_in_e]; assumption. Qed.

Lemma sint_ty2 D A a k : isty D A k -> typ D a A k -> typ D (tsint a) (tsharp k A) k.
Proof. intros Hi Ha. exact (ty_sint _ _ _ _ Hi (typ_sharp_in _ _ _ _ Ha)). Qed.

Lemma sel_sint_red2 D A a k : haspred D Pe -> isty D A k -> typ D a A k -> redTm D (tsel (tsint a)) a A k.
Proof.
  intros Hp Hi Ha. unfold redTm. splits2.
  - eapply reds_step; [apply r_selbeta | apply reds_refl].
  - exact (sel_ty2 _ _ _ _ Hp Hi (sint_ty2 _ _ _ _ Hi Ha)).
  - exact Ha.
  - apply sharp_beta; [apply isty_flat_in_e | apply typ_flat_in_e]; assumption.
Qed.

Lemma f_cong_sint2 G A a a' k : VTy2 G A k -> VTmEq2 (elock Msharp :: G) a a' A k ->
  VTmEq2 G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros VA Va. pose proof (VTy_sharp2 _ _ _ VA) as VS.
  vstart2. cbn [subst].
  destruct (VS D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (VA D s s Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [PA (XA & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  pose proof (sint_ty2 _ _ _ _ HiA Ta) as TF. pose proof (sint_ty2 _ _ _ _ HiA Ta') as TG.
  pose proof (cong_sint _ _ _ _ _ HiA (tmeq_sharp_in _ _ _ _ _ Taa')) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (sharp_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as SP.
  exists (sharpPack D (tsharp k (subst s A)) k PA k (subst s A)).
  splits2; [exact SP | exact (pEq_irr2 _ _ _ _ _ _ _ X0 SP E0) |].
  cbn [pTmEq sharpPack]. splits2; try assumption. intros _.
  splits2; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) I) | exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) I) |].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  pose proof (LRl_antired2 _ _ _ _ _ XA) as AR.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (sel_sint_red2 _ _ _ _ Hp HiA Ta) h1) as [_ H1].
  destruct (AR _ _ (sel_sint_red2 _ _ _ _ Hp HiA Ta') h2) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Haa (LRl_tmsym2 _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_sint2 G A a k : VTy2 G A k -> VTm2 (elock Msharp :: G) a A k -> VTm2 G (tsint a) (tsharp k A) k.
Proof. apply f_cong_sint2. Qed.

Lemma f_cong_sel2 G A M M' k : VTy2 (elock Mflat :: G) A k -> VTmEq2 (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEq2 G (tsel M) (tsel M') A k.
Proof.
  intros VA VM. vstart2. destruct (VA D s s' Hw Hp (VSubEq_lock2 Mflat _ _ _ _ V)) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VM Hw Hp (VSubEq_lock2 Mflat _ _ _ _ V)) as (TM & TM' & TMM'). cbn [subst] in TM, TM', TMM'.
  pose proof (sel_ty2 _ _ _ _ Hp HiA TM) as TF. pose proof (sel_ty2 _ _ _ _ Hp HiA TM') as TG.
  pose proof (cong_sel _ _ _ _ _ (isty_flat_in_e _ _ _ Hp HiA) (tmeq_flat_in_e _ _ _ _ _ Hp TMM')) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr XA TF TG TFG)].
  pose proof (sharp_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as SP.
  destruct (VM D s s' Hw Hp (VSubEq_lock2 Mflat _ _ _ _ V)) as [Pm (Xm & _ & Hm)]. cbn [subst] in Xm, Hm.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xm SP Hm) as H. cbn [pTmEq sharpPack] in H.
  destruct H as (_ & _ & _ & H). destruct (H Hr) as (_ & _ & H'). exact H'.
Qed.

Lemma f_sel2 G A M k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) M (tsharp k A) k -> VTm2 G (tsel M) A k.
Proof. apply f_cong_sel2. Qed.

Lemma f_sharp_beta2 G A a k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) a A k ->
  VTmEq2 G (tsel (tsint a)) a A k.
Proof.
  intros VA Va. vstart2. destruct (Va D s s' Hw Hp (VSubEq_lock2 Mflat _ _ _ _ V)) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |]. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp ((VSubEq_lock2 Mflat _ _ _ _ (VSubEq_refl_l2 _ _ _ _ V)))) as (Ta & _).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0))) as HiA.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ (sel_sint_red2 _ _ _ _ Hp HiA Ta) h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_sharp_eta2 G A M k : VTy2 G A k -> VTm2 G M (tsharp k A) k -> VTmEq2 G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros VA VM. vstart2. destruct (VM D s s' Hw Hp V) as [P0 (X0 & E0 & H0)]. cbn [subst] in X0, E0, H0 |- *.
  exists P0. splits2; [exact X0 | exact E0 |].
  destruct (VA D s s Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [PA (XA & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VM Hw Hp V) as (TM & TM' & TMM'). cbn [subst] in TM, TM', TMM'.
  pose proof (sint_ty2 _ _ _ _ HiA (sel_ty2 _ _ _ _ Hp HiA TM')) as TS.
  pose proof (Typing.eq_trans _ _ _ _ _ _ TMM' (sharp_eta _ _ _ _ HiA TM')) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TM TS TFG)].
  pose proof (sharp_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as SP.
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ SP X0).
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ X0 SP H0) as H. cbn [pTmEq sharpPack] in H.
  destruct H as (_ & _ & _ & H). destruct (H Hr) as (w1 & _ & Hsel).
  cbn [pTmEq sharpPack]. splits2; [exact TM | exact TS | exact TFG |]. intros _.
  splits2; [exact w1 | exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TS) I) |].
  pose proof (proj2 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Hsel)) as h2.
  destruct (LRl_antired2 _ _ _ _ _ XA _ _ (sel_sint_red2 _ _ _ _ Hp HiA (sel_ty2 _ _ _ _ Hp HiA TM')) h2) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Hsel (LRl_tmsym2 _ _ _ _ _ _ _ XA H2)).
Qed.

(** ** Elimination of the flat modality *)

Lemma subst_flatinst_any2 s C : subst s (flatinst C) = subst (scons (tfint (s 0)) (shift2 s)) C.
Proof. unfold flatinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma subst_scons_flatinst2 m s C : subst (scons m s) (flatinst C) = inst1 (subst (ups s) C) (tfint m).
Proof. rewrite subst_flatinst_any2. exact (subst_scons2 (tfint m) s C). Qed.

(** Extending a valid substitution under a crisp binder. *)
Lemma VSubEq_cup2 G A k D s s' F : VTy2 (elock Mflat :: G) A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty (elock Mflat :: D) F k -> tyeq D (subst s A) F k ->
  VSubEq2 (ecrisp F k :: D) (ups s) (ups s') (ecrisp A k :: G).
Proof.
  intros VA Hw Hp V HF HAF.
  assert (Hw1 : wf (ecrisp F k :: D)) by (apply wf_crisp; assumption).
  pose proof (wren_wkc _ _ _ Hw1) as w.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as V1.
  pose proof (wren_haspred _ _ _ _ w Hp) as Hp1.
  destruct (VA (ecrisp F k :: D) (fun n => ren S (s n)) (fun n => ren S (s' n)) Hw1 Hp1 (VSubEq_lock2 Mflat _ _ _ _ (V1))) as [P (X & E)].
  destruct (VA (ecrisp F k :: D) (fun n => ren S (s' n)) (fun n => ren S (s' n)) Hw1 Hp1 ((VSubEq_lock2 Mflat _ _ _ _ (VSubEq_refl_r2 _ _ _ _ V1))))
    as [P' (X' & _)].
  assert (Ht : typ (ecrisp F k :: D) (tvar 0) (subst (fun n => ren S (s n)) A) k).
  { rewrite <- ren_subst. apply ty_conv with (A := wk F).
    - apply ty_var; [exact Hw1 | apply look_chere].
    - unfold wk. apply tyeq_sym. exact (ren_tyeq _ _ _ _ _ _ HAF w). }
  assert (H0 : pTmEq P (tvar 0) (tvar 0)).
  { eapply LRl_reflect_eq2; [exact X | exact Ht | exact Ht | apply ne_var2 | apply ne_var2 | apply eq_refl'; exact Ht |].
    intros Hk. apply neNf_refl. eapply var_nf; [exact Hw1 | apply look_chere |  exact Hk |].
    rewrite <- ren_subst. unfold wk. apply tyeq_sym. exact (ren_tyeq _ _ _ _ _ _ HAF w). }
  exact (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 X X' E H0).
Qed.

(** The motive at the introduction of the crisp variable. *)
Lemma flat_VSubEq_fint2 G A k D s s' : VTy2 (elock Mflat :: G) A k -> wf D -> haspred D Pe ->
  VSubEq2 D s s' (ecrisp A k :: G) ->
  VSubEq2 D (scons (tfint (s 0)) (shift2 s)) (scons (tfint (s' 0)) (shift2 s')) (evar (tflat k A) k :: G).
Proof.
  intros VA Hw Hp V. cbn in V. destruct V as [V0 [P [P' (X & X' & E & H)]]].
  pose proof (VSubEq_flat2 _ _ _ _ Hw Hp V0) as Vf.
  destruct (VA (elock Mflat :: D) (shift2 s) (shift2 s') (wf_flat2 _ Hw) (hp_flat2 _ Hp) Vf) as [PA (XA & EA)].
  destruct (VA (elock Mflat :: D) (shift2 s') (shift2 s') (wf_flat2 _ Hw) (hp_flat2 _ Hp) (VSubEq_refl_r2 _ _ _ _ Vf))
    as [PA' (XA' & _)].
  destruct (flat_LR_any2 _ _ _ _ Hw Hp XA) as [PF XF].
  destruct (flat_LR_any2 _ _ _ _ Hw Hp XA') as [PF' XF'].
  destruct (LRl_flat_in2 _ _ _ _ _ Hw Hp X) as [Pf (Xf & Wf)].
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf XA (PackWk_id_tmeq2 _ _ _ _ Wf H)) as H'.
  apply (VSubEq_ext2 D (shift2 s) (shift2 s') G (tflat k A) k _ _ PF PF' V0 XF XF' (flat_eq2 _ _ _ _ _ _ _ Hw Hp XA XA' EA XF)).
  exact (fint_in2 _ _ _ _ _ _ _ Hw Hp XA XF H').
Qed.

Lemma flat_inst_eq2 G A k C C' kC : VTy2 (elock Mflat :: G) A k -> VTyEq2 (evar (tflat k A) k :: G) C C' kC ->
  VTyEq2 (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros VA VC. vstart2. rewrite !subst_flatinst_any2.
  exact (VC D _ _ Hw Hp (flat_VSubEq_fint2 _ _ _ _ _ _ VA Hw Hp V)).
Qed.

Lemma flet_reds2 ph kC k A C M M' N : fletirr ph k A = None -> reds ph M M' ->
  reds ph (tflet kC k A C M N) (tflet kC k A C M' N).
Proof. intros Hk. induction 1; [constructor | econstructor; [apply r_flet; eassumption | assumption]]. Qed.

(** The body at reducibly equal crisp elements. *)
Lemma flet_body2 G A k C N N' kC D s s' m m' PA : VTy2 (elock Mflat :: G) A k ->
  VTmEq2 (ecrisp A k :: G) N N' (flatinst C) kC -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank k) D (subst s A) k PA -> pTmEq PA m m' ->
  exists Q, LRl2 (rank kC) D (inst1 (subst (ups s) C) (tfint m)) kC Q /\
    pTmEq Q (inst1 (subst (ups s) N) m) (inst1 (subst (ups s') N') m').
Proof.
  intros VA VN Hw Hp V XA H.
  destruct (VA D s s' Hw Hp (VSubEq_lockF2 _ _ _ _ V)) as [PAD (XAD & EAD)].
  destruct (VA D s' s' Hw Hp (VSubEq_lockF2 _ _ _ _ (VSubEq_refl_r2 _ _ _ _ V))) as [PAD' (XAD' & _)].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XAD XAD' EAD (pTmEq_irr2 _ _ _ _ _ _ _ _ XA XAD H)) as V'.
  destruct (VN D (scons m s) (scons m' s') Hw Hp V') as [Q (YQ & _ & HQ)].
  rewrite subst_scons_flatinst2 in YQ. rewrite !subst_scons2 in HQ. exists Q. split; assumption.
Qed.

(** The motive at reducibly equal scrutinees. *)
Lemma flet_motive2 G A k C kC D s m m' PF : VTy2 (evar (tflat k A) k :: G) C kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s G -> LRl2 (rank k) D (tflat k (subst s A)) k PF -> pTmEq PF m m' ->
  exists Pc, LRl2 (rank kC) D (inst1 (subst (ups s) C) m) kC Pc /\ pEq Pc (inst1 (subst (ups s) C) m').
Proof.
  intros VC Hw Hp V XF H.
  pose proof (VSubEq_ext2 D s s G (tflat k A) k _ _ _ _ V XF XF (LRl_tyrefl2 _ _ _ _ _ XF) H) as Vw.
  destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons2 in XP, EP. exists P. split; assumption.
Qed.

Lemma fletirr_nonrel2 k A d : fletirr phe k A = Some d -> ~ rel k.
Proof. destruct k; cbn; intros H; [discriminate | intros [] | intros []]. Qed.

Lemma f_flat_beta2 G A C a N k kC : VTy2 (elock Mflat :: G) A k -> VTy2 (evar (tflat k A) k :: G) C kC ->
  VTm2 (elock Mflat :: G) a A k -> VTm2 (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEq2 G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros VA VC Va VN.
  pose proof (f_ty_csubst2 _ _ _ _ _ _ _ VN Va) as Vr. rewrite inst1_flatinst in Vr.
  pose proof (VTy_flat2 _ _ _ VA) as VX.
  vstart2. destruct (Vr D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  pose proof (wf_flat2 _ Hw) as Hwf. pose proof (hp_flat2 _ Hp) as Hpf.
  pose proof (VSubEq_flat2 _ _ _ _ Hw Hp Vl) as Vf.
  destruct (VA _ s s Hwf Hpf Vf) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hwf Hpf Vf) as (Ta & _).
  destruct (VX D s s Hw Hp Vl) as [PX (XX & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XX))) as HiX.
  cbn [subst] in HiX.
  destruct (ext_ok2 D _ _ Hw Hp HiX) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp Vl HiX (tyeq_refl _ _ _ HiX)) as W1.
  destruct (VC _ _ _ Hw1 Hp1 W1) as [PC (XC & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC))) as HiC.
  pose proof (wf_crisp _ _ _ Hw HiA) as Hw2. pose proof (hp_crisp (subst s A) k _ _ Hp) as Hp2.
  pose proof (VSubEq_cup2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ (isty_flat_out _ _ _ HiA))) as W2.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VN Hw2 Hp2 W2) as (TN & _). rewrite subst_flatinst in TN.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  pose proof (LRl_escTm2 _ _ _ _ _ _ X0 h0) as Tr.
  repeat rewrite subst_inst1 in X0. repeat rewrite subst_inst1 in H0. repeat rewrite subst_inst1 in Tr.
  repeat rewrite subst_inst1 in h0. repeat rewrite subst_inst1. cbn [subst] in X0, H0, Tr, h0 |- *.
  pose proof (ty_fint _ _ _ _ HiA Ta) as Tfa.
  pose proof (ty_flet _ _ _ _ _ _ _ HiA HiC Tfa TN) as TL.
  destruct (fletirr phe k (subst s A)) as [d|] eqn:Ed.
  - pose proof (fletirr_e_ok D _ _ _ Hp Ed) as Hok. pose proof (fletirr_nonrel2 _ _ _ Ed) as Hnk.
    pose proof (fletirr_ok_typ _ _ _ _ (fletirr_ok_lock _ _ _ _ Hok) HiA) as Td.
    destruct (VA D s s Hw Hp (VSubEq_lockF2 _ _ _ _ Vl)) as [PAD (XAD & _)].
    pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XAD))) as HiAD.
    pose proof (typ_flat_out _ _ _ _ Td) as TdD. pose proof (typ_flat_out _ _ _ _ Ta) as TaD.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XAD TdD TaD (fletirr_ok_irr _ _ _ _ _ _ _ Hok HiAD TdD TaD)) as Hda.
    destruct (flet_body2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VN Hw Hp Vl XAD Hda) as [Q (YQ & HQ)].
    pose proof (ty_fint _ _ _ _ HiA Td) as Tfd.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XX Tfd Tfa (fletirr_ok_irr _ _ _ _ _ _ _ Hok HiX Tfd Tfa)) as Hfda.
    destruct (flet_motive2 _ _ _ _ _ _ _ _ _ _ VC Hw Hp Vl XX Hfda) as [Pc (XPc & EPc)].
    pose proof (pTmEq_conv2 _ _ _ _ _ _ _ _ _ YQ X0 (pEq_irr2 _ _ _ _ _ _ _ XPc YQ EPc) HQ) as HQ0.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 _].
    assert (red : redTm D (tflet kC k (subst s A) (subst (ups s) C) (tfint (subst s a)) (subst (ups s) N))
                    (inst1 (subst (ups s) N) d) (inst1 (subst (ups s) C) (tfint (subst s a))) kC).
    { unfold redTm. splits2.
      - eapply reds_step; [apply r_fletirr; exact Ed | apply reds_refl].
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - exact (flet_irr_eq _ _ _ _ _ _ _ _ Hok (flat_isty2 _ _ _ Hp HiA) HiA HiC Tfa TN). }
    destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h1) as [_ H1].
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 HQ0 H0)).
  - assert (red : redTm D (tflet kC k (subst s A) (subst (ups s) C) (tfint (subst s a)) (subst (ups s) N))
                    (inst1 (subst (ups s) N) (subst s a)) (inst1 (subst (ups s) C) (tfint (subst s a))) kC).
    { unfold redTm. splits2.
      - eapply reds_step; [apply r_fletbeta; exact Ed | apply reds_refl].
      - exact TL.
      - exact Tr.
      - exact (flat_beta _ _ _ _ _ _ _ HiA HiC Ta TN). }
    destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** [let u♭ ≔ M in N]: by the scrutinee if it is relevant, and directly
    (it reduces to the body at a canonical element) if not. *)
Lemma f_cong_flet2 G A A' C C' M M' N N' k kC :
  VTy2 (elock Mflat :: G) A k -> VTyEq2 (elock Mflat :: G) A A' k -> VTyEq2 (evar (tflat k A) k :: G) C C' kC ->
  VTmEq2 G M M' (tflat k A) k -> VTmEq2 (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEq2 G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros VA VAA VCe VM VN.
  pose proof (VTy_flat2 _ _ _ VA) as VX. pose proof (VTyEq_VTy2 _ _ _ _ VCe) as VC.
  pose proof (VTyEq_VTy_r2 _ _ _ _ VCe) as VC'.
  pose proof (VTmEq_refl_r2 _ _ _ _ _ VN) as VN2.
  pose proof (flat_inst_eq2 _ _ _ _ _ _ VA VCe) as VCf.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VC (VTmEq_refl_l2 _ _ _ _ _ VM)) as VCt.
  vstart2.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl0. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr0.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  pose proof (wf_flat2 _ Hw) as Hwf. pose proof (hp_flat2 _ Hp) as Hpf.
  pose proof (VSubEq_flat2 _ _ _ _ Hw Hp V) as Vf. pose proof (VSubEq_flat2 _ _ _ _ Hw Hp Vr0) as Vfr.
  destruct (VA _ s s' Hwf Hpf Vf) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAA Hwf Hpf Vf) as [PA1 (_ & _ & _ & _ & HiA' & HAA')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAA Hwf Hpf Vfr) as [PA2 (_ & _ & _ & _ & _ & HAs')].
  pose proof (flat_isty2 _ _ _ Hp HiA) as HiX. pose proof (flat_isty2 _ _ _ Hp HiA') as HiX'.
  pose proof (tyeq_decode _ _ _ _ (cong_flat _ _ _ _ (tyeq_code_e _ _ _ _ Hpf HAA'))) as HX.
  pose proof (tyeq_decode _ _ _ _ (cong_flat _ _ _ _ (tyeq_code_e _ _ _ _ Hpf HAs'))) as HXs.
  (* the motives *)
  destruct (ext_ok2 D _ _ Hw Hp HiX) as [Hw0 Hp0].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp V HiX (tyeq_refl _ _ _ HiX)) as W0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCe Hw0 Hp0 W0) as [_ (_ & _ & _ & HiC & _ & HCC)].
  destruct (ext_ok2 D _ _ Hw Hp HiX') as [Hw0' Hp0'].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp Vr0 HiX' HXs) as W0'.
  destruct (VC' _ _ _ Hw0' Hp0' W0') as [PC' (XC' & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC'))) as HiC'.
  (* the bodies *)
  pose proof (wf_crisp _ _ _ Hw HiA) as Hw1. pose proof (hp_crisp (subst s A) k _ _ Hp) as Hp1.
  pose proof (VSubEq_cup2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ (isty_flat_out _ _ _ HiA))) as W1.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VN Hw1 Hp1 W1) as (TN & _ & HNN). rewrite subst_flatinst in TN, HNN.
  pose proof (wf_crisp _ _ _ Hw HiA') as Hw2. pose proof (hp_crisp (subst s' A') k _ _ Hp) as Hp2.
  pose proof (VSubEq_cup2 _ _ _ _ _ _ _ VA Hw Hp Vr0 HiA' (tyeq_flat_out _ _ _ _ HAs')) as W2.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VN2 Hw2 Hp2 W2) as (TN0 & _).
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCf Hw2 Hp2 W2) as [_ (_ & _ & _ & _ & _ & EqN)].
  pose proof (ty_conv _ _ _ _ _ TN0 EqN) as TN'. rewrite subst_flatinst in TN'.
  (* the scrutinees *)
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VM Hw Hp V) as (TM & TM' & HMM). cbn [subst] in TM, TM', HMM.
  pose proof (ty_conv _ _ _ _ _ TM' HX) as TM''.
  destruct (VX D s s' Hw Hp V) as [PX (XX & EX)].
  destruct (VX D s' s' Hw Hp Vr0) as [PX' (XX' & _)].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ VM Hw Hp V (le_n _) XX) as HMX.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XX XX' EX HMX) as VM'.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCe Hw Hp VM') as [_ (_ & _ & _ & _ & _ & HT)].
  rewrite !subst_scons2 in HT.
  pose proof (ty_flet _ _ _ _ _ _ _ HiA HiC TM TN) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA' HiC' TM'' TN') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA HAA' HCC HMM HNN) as Ecc.
  destruct (rel_dec2 kC) as [HrC|HrC]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ HrC X0 TL TR Ecc)].
  assert (HCf : forall w, pTmEq PX (subst s M) w -> pEq P0 (inst1 (subst (ups s) C) w)).
  { intros w Hw'. destruct (flet_motive2 _ _ _ _ _ _ _ _ _ _ VC Hw Hp Vl0 XX Hw') as [Pc (XP & EP)].
    exact (pEq_irr2 _ _ _ _ _ _ _ XP X0 EP). }
  pose proof (LRl_antired2 _ _ _ _ _ X0) as AR.
  pose proof (tyeq_refl _ _ _ HiC) as RC. pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ TN) as RN. pose proof (eq_refl' _ _ _ _ TN') as RN'.
  destruct (fletirr phe k (subst s A)) as [d|] eqn:Ed.
  - (* an irrelevant scrutinee: both sides reduce to the body at a canonical element *)
    pose proof (fletirr_e_ok D _ _ _ Hp Ed) as Hok. pose proof (fletirr_nonrel2 _ _ _ Ed) as Hnk.
    set (d' := match k with kG _ => tdummy (subst s' A') | _ => tstar end).
    assert (Ed' : fletirr phe k (subst s' A') = Some d') by (unfold d'; destruct k; cbn in Ed |- *; congruence).
    pose proof (fletirr_e_ok D _ _ _ Hp Ed') as Hok'.
    pose proof (fletirr_ok_typ _ _ _ _ (fletirr_ok_lock _ _ _ _ Hok) HiA) as Td.
    pose proof (fletirr_ok_typ _ _ _ _ (fletirr_ok_lock _ _ _ _ Hok') HiA') as Td'.
    destruct (VA D s s' Hw Hp (VSubEq_lockF2 _ _ _ _ V)) as [PAD (XAD & _)].
    pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XAD))) as HiAD.
    pose proof (typ_flat_out _ _ _ _ Td) as TdD.
    pose proof (ty_conv _ _ _ _ _ (typ_flat_out _ _ _ _ Td') (tyeq_sym _ _ _ _ (tyeq_flat_out _ _ _ _ HAA'))) as TdD'.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XAD TdD TdD' (fletirr_ok_irr _ _ _ _ _ _ _ Hok HiAD TdD TdD')) as Hdd.
    destruct (flet_body2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VN Hw Hp V XAD Hdd) as [Q (YQ & HQ)].
    pose proof (ty_fint _ _ _ _ HiA Td) as Tfd.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XX TM Tfd (fletirr_ok_irr _ _ _ _ _ _ _ Hok HiX TM Tfd)) as HMd.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ X0 YQ (HCf _ HMd)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
    assert (redL : redTm D (tflet kC k (subst s A) (subst (ups s) C) (subst s M) (subst (ups s) N))
                     (inst1 (subst (ups s) N) d) (inst1 (subst (ups s) C) (subst s M)) kC).
    { unfold redTm. splits2.
      - eapply reds_step; [apply r_fletirr; exact Ed | apply reds_refl].
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - exact (flet_irr_eq _ _ _ _ _ _ _ _ Hok HiX HiA HiC TM TN). }
    assert (redR : redTm D (tflet kC k (subst s' A') (subst (ups s') C') (subst s' M') (subst (ups s') N'))
                     (inst1 (subst (ups s') N') d') (inst1 (subst (ups s) C) (subst s M)) kC).
    { unfold redTm. splits2.
      - eapply reds_step; [apply r_fletirr; exact Ed' | apply reds_refl].
      - exact TR.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
      - exact (eq_conv _ _ _ _ _ _ (flet_irr_eq _ _ _ _ _ _ _ _ Hok' HiX' HiA' HiC' TM'' TN') (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
  - (* a relevant scrutinee: by its weak-head normal form *)
    pose proof (fletirr_e_none _ _ Ed) as Hrk.
    pose proof (fletirr_e_rel _ (subst s' A') Hrk) as Ed'.
    pose proof (flat_LR2 D k _ _ (rel_notP2 _ Hrk) Hw Hp XA) as FP.
    set (FPk := flatPack2 D (tflat k (subst s A)) k PA k (subst s A)) in *.
    pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XX FP HMX) as Hs.
    pose proof Hs as Hs'. unfold FPk in Hs'. cbn [pTmEq flatPack2] in Hs'. destruct Hs' as (_ & _ & _ & Hrel).
    destruct (Hrel Hrk) as [wt [wu (red1 & red2 & Hc)]].
    pose proof red1 as (R1 & _ & Twt & Eew). pose proof red2 as (R2 & _ & Twu & Eew').
    pose proof (eq_conv _ _ _ _ _ _ Eew' HX) as Eew''.
    pose proof (ty_conv _ _ _ _ _ Twu HX) as Twu'.
    pose proof (inst_cong_code _ _ _ _ _ _ _ Hp HiX HiC Eew TM Twt) as SI1c.
    pose proof (tyeq_decode _ _ _ _ SI1c) as SI1.
    pose proof (tyeq_decode _ _ _ _ (inst_cong_code _ _ _ _ _ _ _ Hp HiX' HiC' Eew'' TM'' Twu')) as SI2.
    pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
    destruct Hc as [[m [m' (-> & -> & Hmm)]] | (Nt & Nu & Hnn)].
    + destruct (elem_at2 _ _ _ _ _ _ _ XA Hmm) as (tm & tm' & _ & hm & _).
      assert (hS : pTm FPk (tfint m)).
      { unfold FPk. cbn [pTm flatPack2]. split; [exact Twt|]. intros _. exists (tfint m).
        split; [apply redTm_refl2; exact Twt | left; exists m; split; [reflexivity | exact hm]]. }
      pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ FP XX (proj2 (LRl_antired2 _ _ _ _ _ FP _ _ red1 hS))) as Hew.
      destruct (VA D s s' Hw Hp (VSubEq_lockF2 _ _ _ _ V)) as [PAD (XAD & _)].
      destruct (LRl_flat_out2 _ _ _ _ _ Hw XA) as [PAo (XAo & Wo)].
      pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XAo XAD (PackWk_id_tmeq2 _ _ _ _ Wo Hmm)) as HmmD.
      destruct (flet_body2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VN Hw Hp V XAD HmmD) as [Q (YQ & HQ)].
      pose proof (LRl_conv2 _ _ _ _ _ _ _ X0 YQ (HCf _ Hew)) as PQ.
      pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
      destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
      assert (redL : redTm D (tflet kC k (subst s A) (subst (ups s) C) (subst s M) (subst (ups s) N))
                       (inst1 (subst (ups s) N) m) (inst1 (subst (ups s) C) (subst s M)) kC).
      { unfold redTm. splits2.
        - eapply reds_trans; [exact (flet_reds2 _ _ _ _ _ _ _ _ Ed R1) |
                              eapply reds_step; [apply r_fletbeta; exact Ed | apply reds_refl]].
        - exact TL.
        - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
        - eapply eq_trans; [exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA (tyeq_refl _ _ _ HiA) RC Eew RN)|].
          exact (eq_conv _ _ _ _ _ _ (flat_beta _ _ _ _ _ _ _ HiA HiC tm TN) (tyeq_sym _ _ _ _ SI1)). }
      assert (redR : redTm D (tflet kC k (subst s' A') (subst (ups s') C') (subst s' M') (subst (ups s') N'))
                       (inst1 (subst (ups s') N') m') (inst1 (subst (ups s) C) (subst s M)) kC).
      { unfold redTm. splits2.
        - eapply reds_trans; [exact (flet_reds2 _ _ _ _ _ _ _ _ Ed' R2) |
                              eapply reds_step; [apply r_fletbeta; exact Ed' | apply reds_refl]].
        - exact TR.
        - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
        - eapply eq_trans.
          + exact (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA' (tyeq_refl _ _ _ HiA') RC' Eew'' RN')
                     (tyeq_sym _ _ _ _ HT)).
          + exact (eq_conv _ _ _ _ _ _ (flat_beta _ _ _ _ _ _ _ HiA' HiC' (ty_conv _ _ _ _ _ tm' HAA') TN')
                     (tyeq_sym _ _ _ _ HTw)). }
      pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
      exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
    + pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA HiC Twt TN) (tyeq_sym _ _ _ _ SI1)) as Tcw.
      pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA' HiC' Twu' TN') (tyeq_sym _ _ _ _ HTw)) as Tcw'.
      pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eew) (eq_trans _ _ _ _ _ _ HMM Eew')) as Eww.
      pose proof (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA HAA' HCC Eww HNN) (tyeq_sym _ _ _ _ SI1)) as Ecw.
      assert (Hnf : rel kC -> neNf2 D (tflet kC k (subst s A) (subst (ups s) C) wt (subst (ups s) N))
                       (tflet kC k (subst s' A') (subst (ups s') C') wu (subst (ups s') N')) (inst1 (subst (ups s) C) (subst s M))).
      { intros HkC. destruct Hnn as (vn & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2).
        destruct (VCe _ _ _ Hw0 Hp0 W0) as [PC [QC (XC & _ & EC)]].
        destruct (LRl_code_eq2 _ _ _ _ _ XC _ EC) as (vC & HC1 & HC2).
        destruct (VN _ _ _ Hw1 Hp1 W1) as [QN (YN & _ & HQN)].
        destruct (LRl_esc_eq2 _ _ _ _ _ YN _ _ HQN) as (vN & HN1 & HN2). rewrite subst_flatinst in HN1, HN2.
        pose proof (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HiX' (tyeq_sym _ _ _ _ HX)) as HC2'.
        pose proof (tyeq_ctx_conv _ _ _ _ _ _ _ HCC HiX' (tyeq_sym _ _ _ _ HX)) as HCC'.
        pose proof (flatinst_tyeq _ _ _ _ _ _ Hp HiA' HCC') as HCf'.
        pose proof (nfE_cctx _ _ _ _ _ _ _ _ _ Hp HN2 HiA' (tyeq_sym _ _ _ _ HAA') (tyeq_sym _ _ _ _ HCf')) as HN2'.
        exists (tflet kC k tstar vC vn vN), (inst1 (subst (ups s) C) wt), kC,
          (inst1 (subst (ups s') C') wu), kC. splits2.
        - eapply nfneE_flet; eassumption.
        - exact HkC.
        - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact SI1.
        - eapply nfneE_flet; [exact Hv2 | exact Hkn2 | exact Hrk | exact (tyeqc_trans _ _ _ _ Hc2 (tyeqc_rel _ _ _ _ Hrk HX))
                              | exact Twu' | exact HiA' | exact HC2' | exact HN2'].
        - exact HkC.
        - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact HTw. }
      pose proof (refl_ne2 _ _ _ _ _ _ _ X0 Tcw Tcw' (ne_flet _ _ _ _ _ _ Ed Nt) (ne_flet _ _ _ _ _ _ Ed' Nu) Ecw Hnf) as Hn.
      destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 Hn) as [h1 h2].
      assert (redL : redTm D (tflet kC k (subst s A) (subst (ups s) C) (subst s M) (subst (ups s) N))
                       (tflet kC k (subst s A) (subst (ups s) C) wt (subst (ups s) N)) (inst1 (subst (ups s) C) (subst s M)) kC).
      { unfold redTm. splits2; [exact (flet_reds2 _ _ _ _ _ _ _ _ Ed R1) | exact TL | exact Tcw |].
        exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA (tyeq_refl _ _ _ HiA) RC Eew RN). }
      assert (redR : redTm D (tflet kC k (subst s' A') (subst (ups s') C') (subst s' M') (subst (ups s') N'))
                       (tflet kC k (subst s' A') (subst (ups s') C') wu (subst (ups s') N')) (inst1 (subst (ups s) C) (subst s M)) kC).
      { unfold redTm. splits2; [exact (flet_reds2 _ _ _ _ _ _ _ _ Ed' R2) | exact TR | exact Tcw' |].
        exact (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA' (tyeq_refl _ _ _ HiA') RC' Eew'' RN')
                 (tyeq_sym _ _ _ _ HT)). }
      pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
      exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
Qed.

Lemma f_flet2 G A C M N k kC :
  VTy2 (elock Mflat :: G) A k -> VTy2 (evar (tflat k A) k :: G) C kC ->
  VTm2 G M (tflat k A) k -> VTm2 (ecrisp A k :: G) N (flatinst C) kC -> VTm2 G (tflet kC k A C M N) (inst1 C M) kC.
Proof.
  intros VA VC VM VN.
  exact (f_cong_flet2 _ _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VC) VM VN).
Qed.

Lemma VTm_unlock_restr2 P m G t A k : VTm2 (erestr P :: elock m :: G) t A k -> VTm2 (erestr P :: G) t A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTyEq_unlock_restr2 P m G A B k : VTyEq2 (erestr P :: elock m :: G) A B k -> VTyEq2 (erestr P :: G) A B k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTmEq_unlock_restr2 P m G t u A k : VTmEq2 (erestr P :: elock m :: G) t u A k -> VTmEq2 (erestr P :: G) t u A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
