(** * Fundamental lemma, layer e: open and closed modalities, extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma holds_e P : holds phe P = true.
Proof. destruct P; reflexivity. Qed.

Lemma VSubEq_restr D s s' G P : haspred D Pe -> VSubEq D s s' G -> VSubEq D s s' (erestr P :: G).
Proof. intros Hp V. split; [exact V | exact (haspred_any _ P Hp)]. Qed.

Lemma nonrel_pred P i : ~ rel (kpred P i).
Proof. destruct P; cbn; intros []. Qed.

(** A non-relevant judgement at a substitution: typing suffices. *)
Lemma nonrel_V G t u A k : ~ rel k -> VTy G A k ->
  (forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
     typ D (subst s t) (subst s A) k /\ typ D (subst s' u) (subst s A) k /\
     tmeq D (subst s t) (subst s' u) (subst s A) k) ->
  VTmEq G t u A k.
Proof.
  intros Hr VA H. vstart. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  destruct (H D s s' Hw Hp V) as (H1 & H2 & H3).
  exists P. splits; [exact X | exact E | exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X H1 H2 H3)].
Qed.

(** ** Open modalities *)

Lemma VTy_open G P A k : VTy (erestr P :: G) A k -> VTy G (topen P k A) k.
Proof. intros VA. exact (VTyEq_VTy _ _ _ _ (f_tyeq_decode _ _ _ _ (f_cong_open _ _ _ _ _ (VTyEq_code _ _ _ _ (f_tyeq_refl _ _ _ VA))))). Qed.

Lemma open_LR D P k A PA : notP k -> wf D -> haspred D Pe -> LRl (rank k) D A k PA ->
  LRl (rank k) D (topen P k A) k (openPack D (topen P k A) k PA k P A).
Proof.
  intros Hk Hw Hp XA. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  apply LRl_open; try assumption; [| apply kle_refl].
  apply redTy_refl, decode, ty_openform, ty_wkr, isty_code_e; assumption.
Qed.

Lemma unbox_box_red D P a A k : haspred D Pe -> typ D a A k -> isty D A k ->
  redTm D (tunbox P (tbox P a)) a A k.
Proof.
  intros Hp Ha HA. unfold redTm. splits.
  - eapply reds_step; [apply r_unboxbeta | apply reds_refl].
  - apply ty_unbox; [apply ty_box, ty_wkr; exact Ha | apply haspred_any; exact Hp | exact HA].
  - exact Ha.
  - apply open_beta; [exact Ha | apply haspred_any; exact Hp].
Qed.

Lemma f_cong_box G P a a' A k : VTmEq (erestr P :: G) a a' A k -> VTmEq G (tbox P a) (tbox P a') (topen P k A) k.
Proof.
  intros Va. pose proof (VTm_VTy _ _ _ _ _ Va) as VA. pose proof (VTy_open _ _ _ _ VA) as VO.
  vstart. cbn [subst].
  destruct (VO D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  pose proof (VSubEq_restr _ _ _ _ P Hp V) as Vr. pose proof (VSubEq_restr _ _ _ _ P Hp (VSubEq_refl_l _ _ _ _ V)) as Vl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vr) as (Ta & Ta' & Taa').
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ P _ _ _ Ta)) as TF.
  pose proof (ty_box _ _ _ _ _ (ty_wkr _ P _ _ _ Ta')) as TG.
  pose proof (cong_box _ _ _ _ _ _ (eq_wkr _ P _ _ _ _ Taa')) as TFG.
  destruct (rel_dec k) as [Hr|Hr].
  2: { exists P0. splits; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  pose proof (open_LR D P k _ _ (rel_notP _ Hr) Hw Hp XA) as OP.
  exists (openPack D (topen P k (subst s A)) k PA k P (subst s A)).
  splits; [exact OP | exact (pEq_irr _ _ _ _ _ _ _ X0 OP E0) |].
  cbn. splits; try assumption. intros _.
  splits; [exact (wnf_whnf _ _ _ _ _ (redTm_refl _ _ _ _ TF) I) | exact (wnf_whnf _ _ _ _ _ (redTm_refl _ _ _ _ TG) I) |].
  intros _. pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vr (le_n _) XA) as Haa.
  pose proof (LRl_antired _ _ _ _ _ XA) as AR.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (unbox_box_red _ P _ _ _ Hp Ta HiA) h1) as [_ H1].
  destruct (AR _ _ (unbox_box_red _ P _ _ _ Hp Ta' HiA) h2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans _ _ _ _ _ _ _ _ XA Haa (LRl_tmsym _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_box G P a A k : VTm (erestr P :: G) a A k -> VTm G (tbox P a) (topen P k A) k.
Proof. apply f_cong_box. Qed.

Lemma f_cong_unbox G P a a' A k : VTmEq G a a' (topen P k A) k -> haspred G P -> VTy G A k ->
  VTmEq G (tunbox P a) (tunbox P a') A k.
Proof.
  intros Va _ VA. pose proof (VTy_open _ _ _ _ (f_isty_wkr _ P _ _ VA)) as VO.
  vstart. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa'). cbn [subst] in Ta, Ta', Taa'.
  pose proof (ty_unbox _ _ _ _ _ Ta (haspred_any _ P Hp) HiA) as TF.
  pose proof (ty_unbox _ _ _ _ _ Ta' (haspred_any _ P Hp) HiA) as TG.
  pose proof (cong_unbox _ _ _ _ _ _ Taa' (haspred_any _ P Hp) HiA) as TFG.
  exists PA. splits; [exact XA | exact EA |]. cbn [subst].
  destruct (rel_dec k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr XA TF TG TFG)].
  pose proof (open_LR D P k _ _ (rel_notP _ Hr) Hw Hp XA) as OP.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & _ & Ha)]. cbn [subst] in Xa, Ha.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Xa OP Ha) as H. cbn in H.
  destruct H as (_ & _ & _ & H). destruct (H Hr) as (_ & _ & H'). exact (H' eq_refl).
Qed.

Lemma f_unbox G P a A k : VTm G a (topen P k A) k -> haspred G P -> VTy G A k -> VTm G (tunbox P a) A k.
Proof. apply f_cong_unbox. Qed.

Lemma f_open_beta G P a A k : VTm G a A k -> haspred G P -> VTmEq G (tunbox P (tbox P a)) a A k.
Proof.
  intros Va _. vstart. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits; [exact X0 | exact E0 |]. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l _ _ _ _ V)) as (Ta & _).
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ X0))) as HiA.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired _ _ _ _ _ X0 _ _ (unbox_box_red _ P _ _ _ Hp Ta HiA) h0) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_open_eta G P a b A k : VTm G a (topen P k A) k -> VTm G b (topen P k A) k ->
  VTmEq (erestr P :: G) (tunbox P a) (tunbox P b) A k -> VTmEq G a b (topen P k A) k.
Proof.
  intros Va Vb Ve. pose proof (VTm_VTy _ _ _ _ _ Ve) as VA.
  vstart. destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & _)]. cbn [subst] in X0, E0 |- *.
  exists P0. splits; [exact X0 | exact E0 |].
  pose proof (VSubEq_restr _ _ _ _ P Hp V) as Vr. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp V) as (_ & Tb & _). cbn [subst] in Tb.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp Vr) as (_ & _ & Tab). cbn [subst] in Tab.
  pose proof (open_eta _ _ _ _ _ _ Ta Tb (eq_wkr _ P _ _ _ _ Tab)) as TFG.
  destruct (rel_dec k) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 Ta Tb TFG)].
  destruct (VA D s s Hw Hp (VSubEq_restr _ _ _ _ P Hp Vl)) as [PA (XA & _)].
  pose proof (open_LR D P k _ _ (rel_notP _ Hr) Hw Hp XA) as OP.
  apply (pTmEq_irr _ _ _ _ _ _ _ _ OP X0).
  destruct (Va D s s Hw Hp Vl) as [Pa (Xa & _ & Ha)]. cbn [subst] in Xa, Ha.
  destruct (Vb D s s' Hw Hp V) as [Pb (Xb & _ & Hb)]. cbn [subst] in Xb, Hb.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Xa OP Ha) as Ha'. pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Xb OP Hb) as Hb'.
  cbn in Ha', Hb' |- *. destruct Ha' as (_ & _ & _ & Ha'). destruct Hb' as (_ & _ & _ & Hb').
  splits; [exact Ta | exact Tb | exact TFG |]. intros _.
  destruct (Ha' Hr) as (wa & _ & _). destruct (Hb' Hr) as (_ & wb & _).
  splits; [exact wa | exact wb |]. intros _.
  destruct (Ve D s s' Hw Hp Vr) as [Pe (Xe & _ & He)]. cbn [subst] in He.
  exact (pTmEq_irr _ _ _ _ _ _ _ _ Xe XA He).
Qed.

(** ** Closed modalities *)

Lemma VTy_closed G P A k : VTy G A k -> VTy G (tclosed P k A) (kpred P (lvl k)).
Proof. intros VA. exact (VTyEq_VTy _ _ _ _ (f_tyeq_decode _ _ _ _ (f_cong_closed _ P _ _ _ (VTyEq_code _ _ _ _ (f_tyeq_refl _ _ _ VA))))). Qed.

Lemma inst1_boxinst P B a : inst1 (boxinst P B) a = inst1 B (tcbox P a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma boxinst_ren P C : inst1 (ren (upr S) C) (tcbox P (tvar 0)) = boxinst P C.
Proof. unfold inst1, boxinst. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma tyeq_boxinst D X k P C C' i : tyeq (evar (tclosed P k X) (kpred P (lvl k)) :: D) C C' (kpred P i) ->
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
  pose proof (tyeq_subst _ _ _ _ _ _ _ R Hc) as T. rewrite !boxinst_ren in T. exact T.
Qed.

Lemma f_cong_cbox G P a a' A k : VTmEq G a a' A k ->
  VTmEq G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros Va. apply nonrel_V; [apply nonrel_pred | exact (VTy_closed _ P _ _ (VTm_VTy _ _ _ _ _ Va)) |].
  intros D s s' Hw Hp V. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  splits; [apply ty_cbox; exact Ta | apply ty_cbox; exact Ta' | apply cong_cbox; exact Taa'].
Qed.

Lemma f_cbox G P a A k : VTm G a A k -> VTm G (tcbox P a) (tclosed P k A) (kpred P (lvl k)).
Proof. apply f_cong_cbox. Qed.

Lemma f_cong_letbox G P A B B' a a' b b' k i : VTy G A k ->
  VTyEq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' (kpred P i) ->
  VTmEq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  VTmEq (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  VTmEq G (tletbox P B a b) (tletbox P B' a' b') (inst1 B a) (kpred P i).
Proof.
  intros VA VB Va Vb. pose proof (VTy_closed _ P _ _ VA) as VC.
  apply nonrel_V; [apply nonrel_pred | exact (f_isty_subst _ _ _ _ _ _ (VTyEq_VTy _ _ _ _ VB) (VTmEq_refl_l _ _ _ _ _ Va)) |].
  intros D s s' Hw Hp V. rewrite subst_inst1. cbn [subst].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (VC D s s' Hw Hp V) as [PC (XC & EC)].
  destruct (VC D s' s' Hw Hp Vr) as [PC' (XC' & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XC))) as HiC. cbn [subst] in HiC.
  destruct (ext_ok D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VC Hw Hp V HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W2.
  destruct (VTyEq_at _ _ _ _ _ _ _ VB Hw1 Hp1 W1) as [_ (_ & _ & _ & HiB & HiB' & HBB')].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa'). cbn [subst] in Ta, Ta', Taa'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as (Tb & Tb' & Tbb'). rewrite subst_boxinst in Tb, Tb', Tbb'.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XC) as Haa.
  destruct (VB D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XC XC' EC Haa)) as [P1 [_ (X1 & _ & E1)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X1 E1) as T1. rewrite !subst_scons in T1.
  splits.
  - exact (ty_letbox _ _ _ _ _ _ _ _ HiA Ta HiB Tb).
  - eapply ty_conv; [| apply tyeq_sym; exact T1].
    exact (ty_letbox _ _ _ _ _ _ _ _ HiA Ta' HiB'
             (ty_conv _ _ _ _ _ Tb' (tyeq_boxinst _ _ _ _ _ _ _ HBB' HiA))).
  - exact (cong_letbox _ _ _ _ _ _ _ _ _ _ _ HiA HBB' Taa' Tbb').
Qed.

Lemma f_letbox G P A B a b k i : VTy G A k -> VTm G a (tclosed P k A) (kpred P (lvl k)) ->
  VTy (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  VTm (evar A k :: G) b (boxinst P B) (kpred P i) -> VTm G (tletbox P B a b) (inst1 B a) (kpred P i).
Proof. intros VA Va VB Vb. exact (f_cong_letbox _ _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl _ _ _ VB) Va Vb). Qed.

Lemma f_closed_beta G P A B a b k i : VTm G a A k ->
  VTy (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  VTm (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VTmEq G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) (kpred P i).
Proof.
  intros Va VB Vb. pose proof (f_ty_subst _ _ _ _ _ _ _ Vb Va) as Vrhs. rewrite inst1_boxinst in Vrhs.
  pose proof (VTm_VTy _ _ _ _ _ Va) as VA. pose proof (VTy_closed _ P _ _ VA) as VC.
  apply nonrel_V; [apply nonrel_pred | exact (VTm_VTy _ _ _ _ _ Vrhs) |].
  intros D s s' Hw Hp V.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vrhs Hw Hp V) as (_ & T2 & T12).
  repeat rewrite subst_inst1 in T2. repeat rewrite subst_inst1 in T12. repeat rewrite subst_inst1.
  cbn [subst] in T2, T12 |- *.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (VC D s s Hw Hp Vl) as [PC (XC & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XC))) as HiC. cbn [subst] in HiC.
  destruct (ext_ok D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VC Hw Hp Vl HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W2.
  destruct (VB _ _ _ Hw1 Hp1 W1) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as (Tb & _). rewrite subst_boxinst in Tb.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  splits.
  - exact (ty_letbox _ _ _ _ _ _ _ _ HiA (ty_cbox _ P _ _ _ Ta) HiB Tb).
  - exact T2.
  - eapply eq_trans; [exact (closed_beta _ _ _ _ _ _ _ _ Ta HiB Tb) | exact T12].
Qed.

(** ** Extension types *)

Lemma VTy_ext G P A b k : VTy G A k -> VTm (erestr P :: G) b A k -> VTy G (text P k A b) (kpred P (lvl k)).
Proof. intros VA Vb. exact (VTyEq_VTy _ _ _ _ (f_tyeq_decode _ _ _ _ (f_cong_ext _ P _ _ _ _ _ (VTyEq_code _ _ _ _ (f_tyeq_refl _ _ _ VA)) Vb))). Qed.

Lemma outS_red D P A a b k : haspred D Pe -> typ D a (text P k A b) (kpred P (lvl k)) -> typ D b A k -> isty D A k ->
  redTm D (toutS P b a) b A k.
Proof.
  intros Hp Ha Hb HA. unfold redTm. splits.
  - eapply reds_step; [apply r_outSirr, holds_e | apply reds_refl].
  - exact (ty_outS _ _ _ _ _ _ Ha (ty_wkr _ P _ _ _ Hb) HA).
  - exact Hb.
  - exact (ext_irr _ _ _ _ _ _ (haspred_any _ P Hp) Ha (ty_wkr _ P _ _ _ Hb)).
Qed.

Lemma f_cong_inS G P A a a' b k : VTmEq G a a' A k -> VTmEq (erestr P :: G) a b A k ->
  VTmEq G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Proof.
  intros Va Vab. pose proof (VTm_VTy _ _ _ _ _ Va) as VA. pose proof (VTmEq_refl_r _ _ _ _ _ Vab) as Vb.
  apply nonrel_V; [apply nonrel_pred | exact (VTy_ext _ _ _ _ _ VA Vb) |].
  intros D s s' Hw Hp V. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vab Hw Hp (VSubEq_restr _ _ _ _ P Hp (VSubEq_refl_l _ _ _ _ V))) as (_ & _ & Tab).
  splits.
  - exact (ty_inS _ _ _ _ _ _ Ta (eq_wkr _ P _ _ _ _ Tab)).
  - exact (ty_inS _ _ _ _ _ _ Ta' (eq_wkr _ P _ _ _ _ (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Taa') Tab))).
  - exact (cong_inS _ _ _ _ _ _ _ Taa' (eq_wkr _ P _ _ _ _ Tab)).
Qed.

Lemma f_inS G P A a b k : VTm G a A k -> VTmEq (erestr P :: G) a b A k ->
  VTm G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof. apply f_cong_inS. Qed.

Lemma f_cong_outS G P A a a' b k : VTmEq G a a' (text P k A b) (kpred P (lvl k)) -> VTm (erestr P :: G) b A k ->
  VTy G A k -> VTmEq G (toutS P b a) (toutS P b a') A k.
Proof.
  intros Va Vb VA. vstart. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  exists PA. splits; [exact XA | exact EA |]. cbn [subst].
  pose proof (VSubEq_restr _ _ _ _ P Hp V) as Vr.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp Vr) as (Tb & Tb' & Tbb').
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & _). cbn [subst] in Ta, Ta'.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp Vr (le_n _) XA) as Hbb.
  assert (Ta'' : typ D (subst s' a') (text P k (subst s A) (subst s' b)) (kpred P (lvl k))).
  { eapply ty_conv; [exact Ta'|]. apply tyeq_decode. apply cong_ext;
      [apply eq_refl'; exact (isty_code_e _ _ _ Hp HiA) | exact (eq_wkr _ P _ _ _ _ Tbb')]. }
  pose proof (LRl_antired _ _ _ _ _ XA) as AR.
  destruct (elem_at _ _ _ _ _ _ _ XA Hbb) as (_ & _ & _ & h1 & h2).
  destruct (AR _ _ (outS_red _ _ _ _ _ _ Hp Ta Tb HiA) h1) as [_ H1].
  destruct (AR _ _ (outS_red _ _ _ _ _ _ Hp Ta'' Tb' HiA) h2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA H1 (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hbb (LRl_tmsym _ _ _ _ _ _ _ XA H2))).
Qed.

Lemma f_outS G P A a b k : VTm G a (text P k A b) (kpred P (lvl k)) -> VTm (erestr P :: G) b A k ->
  VTy G A k -> VTm G (toutS P b a) A k.
Proof. apply f_cong_outS. Qed.

Lemma f_ext_beta G P A a b k : VTm G a A k -> VTmEq (erestr P :: G) a b A k ->
  VTm G (tinS P a) (text P k A b) (kpred P (lvl k)) -> VTmEq G (toutS P b (tinS P a)) a A k.
Proof.
  intros Va Vab Vin. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  vstart. destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  exists PA. splits; [exact XA | exact EA |]. cbn [subst].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vin Hw Hp Vl) as (T1 & _). cbn [subst] in T1.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vab Hw Hp (VSubEq_restr _ _ _ _ P Hp Vl)) as (_ & Tb & _).
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ (f_eq_sym _ _ _ _ _ Vab) Hw Hp (VSubEq_restr _ _ _ _ P Hp V) (le_n _) XA) as Hba.
  destruct (elem_at _ _ _ _ _ _ _ XA Hba) as (_ & _ & _ & h1 & _).
  destruct (LRl_antired _ _ _ _ _ XA _ _ (outS_red _ _ _ _ _ _ Hp T1 Tb HiA) h1) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA H1 Hba).
Qed.

Lemma f_ext_eta G P A a b c k : VTm G a (text P k A c) (kpred P (lvl k)) ->
  VTm G b (text P k A c) (kpred P (lvl k)) -> VTmEq G (toutS P c a) (toutS P c b) A k ->
  VTmEq G a b (text P k A c) (kpred P (lvl k)).
Proof.
  intros Va Vb Ve. apply nonrel_V; [apply nonrel_pred | exact (VTm_VTy _ _ _ _ _ Va) |].
  intros D s s' Hw Hp V. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp Vl) as (Tb & _). cbn [subst] in Tb.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp V) as (_ & Tb' & Tbb'). cbn [subst] in Tb', Tbb'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp Vl) as (_ & _ & Tcab). cbn [subst] in Tcab.
  splits; [exact Ta | exact Tb' | eapply eq_trans; [exact (ext_eta _ _ _ _ _ _ _ Ta Tb Tcab) | exact Tbb']].
Qed.

Lemma f_ext_irr G P A a b k : haspred G P -> VTm G a (text P k A b) (kpred P (lvl k)) ->
  VTm (erestr P :: G) b A k -> VTmEq G (toutS P b a) b A k.
Proof.
  intros _ Va Vb. pose proof (VTm_VTy _ _ _ _ _ Vb) as VA.
  vstart. pose proof (VSubEq_restr _ _ _ _ P Hp V) as Vr.
  destruct (VA D s s' Hw Hp Vr) as [PA (XA & EA)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  exists PA. splits; [exact XA | exact EA |]. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l _ _ _ _ V)) as (Ta & _). cbn [subst] in Ta.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp Vr) as (Tb & _).
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp Vr (le_n _) XA) as Hbb.
  destruct (elem_at _ _ _ _ _ _ _ XA Hbb) as (_ & _ & _ & h1 & _).
  destruct (LRl_antired _ _ _ _ _ XA _ _ (outS_red _ _ _ _ _ _ Hp Ta Tb HiA) h1) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA H1 Hbb).
Qed.
