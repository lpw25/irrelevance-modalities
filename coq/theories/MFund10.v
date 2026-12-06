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

(** ** Open modalities: [○ₑ] (the contracted [○] is transparent, see [NFundST]) *)

Lemma VTy_open_e2 G A k : VTy2 (erestr Pe :: G) A k -> VTy2 G (topen Pe k A) k.
Proof. intros VA. exact (VTyEq_VTy2 _ _ _ _ (f_tyeq_decode2 _ _ _ _ (f_cong_open_e2 _ _ _ _ (VTyEq_code2 _ _ _ _ (f_tyeq_refl2 _ _ _ VA))))). Qed.

Lemma open_LR2 D k A PA : notP k -> wf D -> haspred D Pe -> LRl2 (rank k) D A k PA ->
  LRl2 (rank k) D (topen Pe k A) k (openPack D (topen Pe k A) k PA k Pe A).
Proof.
  intros Hk Hw Hp XA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  apply LRl_open2; try assumption; try reflexivity; [| apply kle_refl2].
  apply redTy_refl2, decode, ty_openform, ty_wkr, isty_code_e; assumption.
Qed.

Lemma unbox_box_red2 D a A k : haspred D Pe -> typ D a A k -> isty D A k ->
  redTm D (tunbox Pe (tbox Pe a)) a A k.
Proof.
  intros Hp Ha HA. unfold redTm. splits2.
  - eapply reds_step; [apply r_unboxbeta; reflexivity | apply reds_refl].
  - apply ty_unbox; [apply ty_box, ty_wkr; exact Ha | apply haspred_any2; exact Hp | exact HA].
  - exact Ha.
  - apply open_beta; [exact Ha | apply haspred_any2; exact Hp].
Qed.

Lemma f_cong_box_e2 G a a' A k : VTmEq2 (erestr Pe :: G) a a' A k -> VTmEq2 G (tbox Pe a) (tbox Pe a') (topen Pe k A) k.
Proof.
  intros Va. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (VTy_open_e2 _ _ _ VA) as VO.
  vstart2. cbn [subst].
  destruct (VO D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  pose proof (VSubEq_restr2 _ _ _ _ Pe Hp V) as Vr. pose proof (VSubEq_restr2 _ _ _ _ Pe Hp (VSubEq_refl_l2 _ _ _ _ V)) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vr) as (Ta & Ta' & Taa').
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ Pe _ _ _ Ta)) as TF.
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ Pe _ _ _ Ta')) as TG.
  pose proof (cong_box _ _ _ _ _ _ (eq_wkr _ Pe _ _ _ _ Taa')) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  pose proof (open_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
  exists (openPack D (topen Pe k (subst s A)) k PA k Pe (subst s A)).
  splits2; [exact OP | exact (pEq_irr2 _ _ _ _ _ _ _ X0 OP E0) |].
  cbn. splits2; try assumption. intros _.
  splits2; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) eq_refl) | exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) eq_refl) |].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vr (le_n _) XA) as Haa.
  pose proof (LRl_antired2 _ _ _ _ _ XA) as AR.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (unbox_box_red2 _ _ _ _ Hp Ta HiA) h1) as [_ H1].
  destruct (AR _ _ (unbox_box_red2 _ _ _ _ Hp Ta' HiA) h2) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Haa (LRl_tmsym2 _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_box_e2 G a A k : VTm2 (erestr Pe :: G) a A k -> VTm2 G (tbox Pe a) (topen Pe k A) k.
Proof. apply f_cong_box_e2. Qed.

Lemma f_cong_unbox_e2 G a a' A k : VTmEq2 G a a' (topen Pe k A) k -> VTy2 G A k ->
  VTmEq2 G (tunbox Pe a) (tunbox Pe a') A k.
Proof.
  intros Va VA. pose proof (VTy_open_e2 _ _ _ (f_isty_wkr2 _ Pe _ _ VA)) as VO.
  vstart2. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa'). cbn [subst] in Ta, Ta', Taa'.
  pose proof (ty_unbox _ _ _ _ _ Ta (haspred_any2 _ Pe Hp) HiA) as TF.
  pose proof (ty_unbox _ _ _ _ _ Ta' (haspred_any2 _ Pe Hp) HiA) as TG.
  pose proof (cong_unbox _ _ _ _ _ _ Taa' (haspred_any2 _ Pe Hp) HiA) as TFG.
  exists PA. splits2; [exact XA | exact EA |]. cbn [subst].
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr XA TF TG TFG)].
  pose proof (open_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & _ & Ha)]. cbn [subst] in Xa, Ha.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xa OP Ha) as H. cbn in H.
  destruct H as (_ & _ & _ & H). destruct (H Hr) as (_ & _ & H'). exact H'.
Qed.

Lemma f_unbox_e2 G a A k : VTm2 G a (topen Pe k A) k -> VTy2 G A k -> VTm2 G (tunbox Pe a) A k.
Proof. apply f_cong_unbox_e2. Qed.

Lemma f_open_beta_e2 G a A k : VTm2 G a A k -> VTmEq2 G (tunbox Pe (tbox Pe a)) a A k.
Proof.
  intros Va. vstart2. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |]. cbn [subst].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as (Ta & _).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0))) as HiA.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ (unbox_box_red2 _ _ _ _ Hp Ta HiA) h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_open_eta_e2 G a b A k : VTm2 G a (topen Pe k A) k -> VTm2 G b (topen Pe k A) k ->
  VTmEq2 (erestr Pe :: G) (tunbox Pe a) (tunbox Pe b) A k -> VTmEq2 G a b (topen Pe k A) k.
Proof.
  intros Va Vb Ve. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VA.
  vstart2. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & _)]. cbn [subst] in X0, E0 |- *.
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_restr2 _ _ _ _ Pe Hp V) as Vr. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp V) as (_ & Tb & _). cbn [subst] in Tb.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw Hp Vr) as (_ & _ & Tab). cbn [subst] in Tab.
  pose proof (open_eta _ _ _ _ _ _ Ta Tb (eq_wkr _ Pe _ _ _ _ Tab)) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 Ta Tb TFG)].
  destruct (VA D s s Hw Hp (VSubEq_restr2 _ _ _ _ Pe Hp Vl)) as [PA (XA & _)].
  pose proof (open_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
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

(** ** The flat modality *)

(** Worlds under a [♭]-lock: at [¶ₑ] every variable is crisp, so a valid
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

(** Packs2 move between [Δ] and [♭, Δ] (at [¶ₑ]). *)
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

Lemma flat_isty2 D A k : haspred D Pe -> isty (elock Mflat :: D) A k -> isty D (tflat k A) k.
Proof. intros Hp Hi. apply decode, ty_flatform, isty_code_e; [apply hp_flat2; exact Hp | exact Hi]. Qed.

Lemma nonrel_irr2 D a b A k : ~ rel k -> haspred D Pe -> isty D A k -> typ D a A k -> typ D b A k -> tmeq D a b A k.
Proof.
  intros Hr Hp HA Ha Hb. destruct k as [i|i|]; [contradiction Hr; exact I | |].
  - exact (ghost_irr _ _ _ _ _ Hp HA Ha Hb).
  - exact (prop_irr _ _ _ _ (hp_erase _ Hp) HA Ha Hb).
Qed.

(** Introduction and inversion for the flat pack. *)
Lemma reds_whnf_refl2 ph t w : reds ph t w -> whnf ph t -> whnf ph w -> w = t.
Proof. intros R Ht Hw. exact (reds_whnf_det2 _ _ _ _ R Hw (reds_refl _ _) Ht). Qed.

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

Lemma sharp_isty2 D A k : haspred D Pe -> isty D A k -> isty D (tsharp k A) k.
Proof. intros Hp Hi. apply decode, ty_sharpform, isty_code_e; assumption. Qed.

Lemma sel_ty2 D A M k : haspred D Pe -> isty D A k -> typ D M (tsharp k A) k -> typ D (tsel M) A k.
Proof. intros Hp Hi HM. apply ty_sel; [apply isty_flat_in_e | apply typ_flat_in_e]; assumption. Qed.

Lemma sint_ty2 D A a k : isty D A k -> typ D a A k -> typ D (tsint a) (tsharp k A) k.
Proof. intros Hi Ha. exact (ty_sint _ _ _ _ Hi (typ_sharp_in _ _ _ _ Ha)). Qed.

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

Lemma VTm_unlock_restr2 P m G t A k : VTm2 (erestr P :: elock m :: G) t A k -> VTm2 (erestr P :: G) t A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTyEq_unlock_restr2 P m G A B k : VTyEq2 (erestr P :: elock m :: G) A B k -> VTyEq2 (erestr P :: G) A B k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTmEq_unlock_restr2 P m G t u A k : VTmEq2 (erestr P :: elock m :: G) t u A k -> VTmEq2 (erestr P :: G) t u A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (conj (VSubEq_lock2 m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
