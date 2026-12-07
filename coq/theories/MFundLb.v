(** * Fundamental lemma, layer e (second relation): elimination of the closed modalities.

    [letbox] on the contracted closed modality [●] has a propositional
    motive, so its validity is a matter of typing. The erased closed
    modality [●ₑA] is a ghost type: at [¶ₑ] its elements are all equal, and
    [letbox_ₑ] reduces to its body at the error point of [A] ([NRed.v]).
    Its rules are valid by anti-reduction; the constancy premise of the
    body moves it between the error point and any other point ([β]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift ShapeTransparency NLRe
  NLReReflect MLRe NNfE NNfEAux NNfERen NNfESound MNf MNfHead MLReProps MLReWk MLReRefl MLReConv MLReReflect MLReAnti
  MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5 MFund6 MFund7 MFund8 MFund9 MFundSig MFundSum
  MFund10 MFundCoe MFundST.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Closed types and their elements *)

Lemma VTyEq_closed2 G P A A' k : VTyEq2 G A A' k -> VTyEq2 G (tclosed P k A) (tclosed P k A') (kpred P (lvl k)).
Proof. intros VA. exact (f_tyeq_decode2 _ _ _ _ (f_cong_closed2 _ P _ _ _ (VTyEq_code2 _ _ _ _ VA))). Qed.

(** At [¶ₑ] the elements of a ghost type are all equal. *)
Lemma f_ghost_eq2 G a b A i : VTy2 G A (kG i) -> VTm2 G a A (kG i) -> VTm2 G b A (kG i) -> VTmEq2 G a b A (kG i).
Proof.
  intros VA Va Vb. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits2; [exact X | exact E|].
  pose proof (VTm_typ_l2 _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r2 _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel (kG i) => H) X Ha Hb).
  apply ghost_irr; try assumption. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))).
Qed.

Lemma subst_boxinst_any2 s P B : subst s (boxinst P B) = subst (scons (tcbox P (s 0)) (shift2 s)) B.
Proof. unfold boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** The family at [box x], for equal families. *)
Lemma VTyEq_boxinst2 G P A B B' k kC : VTy2 G A k -> VTyEq2 (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' kC ->
  VTyEq2 (evar A k :: G) (boxinst P B) (boxinst P B') kC.
Proof.
  intros VA VB. vstart2. destruct V as [V0 (PA & PA' & XA & XA' & EA & Ha)].
  pose proof (VTy_closed2 _ P _ _ VA) as VC.
  destruct (VC D _ _ Hw Hp V0) as [PC (XC & EC)].
  destruct (VC D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V0)) as [PC' (XC' & _)].
  assert (Hb : pTmEq PC (tcbox P (s 0)) (tcbox P (s' 0))).
  { destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Ha) as [h h'].
    apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (nonrel_pred2 P (lvl k)) XC); cbn [subst].
    - apply ty_cbox. exact (LRl_escTm2 _ _ _ _ _ _ XA h).
    - apply ty_cbox. exact (LRl_escTm2 _ _ _ _ _ _ XA h').
    - apply cong_cbox. exact (LRl_escTmEq2 _ _ _ _ _ _ _ XA Ha). }
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V0 XC XC' EC Hb) as V1.
  rewrite !subst_boxinst_any2. exact (VB D _ _ Hw Hp V1).
Qed.

(** ** The syntactic premises at a substitution *)

Lemma lb_parts2 G P A B a b k kC D s : VTy2 G A k -> VTm2 G a (tclosed P k A) (kpred P (lvl k)) ->
  VTy2 (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC -> VTm2 (evar A k :: G) b (boxinst P B) kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  isty D (subst s A) k /\ typ D (subst s a) (tclosed P k (subst s A)) (kpred P (lvl k)) /\
  isty (evar (tclosed P k (subst s A)) (kpred P (lvl k)) :: D) (subst (ups s) B) kC /\
  typ (evar (subst s A) k :: D) (subst (ups s) b) (boxinst P (subst (ups s) B)) kC.
Proof.
  intros VA Va VB Vb Hw Hp V.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta. cbn [subst] in Ta.
  pose proof (VTy_closed2 _ P _ _ VA) as VC.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VC Hw Hp V) as HiC. cbn [subst] in HiC.
  destruct (ext_ok2 D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VC Hw Hp V HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W2.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VB Hw1 Hp1 W1) as HiB.
  pose proof (Vesc2 _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as Tb. rewrite subst_boxinst in Tb.
  splits2; assumption.
Qed.

(** ** [letbox] on [●]: a proposition *)

Lemma f_cong_letbox2 G A A' B B' a a' b b' k : VTyEq2 G A A' k ->
  VTyEq2 (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B B' kP ->
  VTmEq2 G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
  VTmEq2 (evar A k :: G) b b' (boxinst Pc B) kP ->
  VTmEq2 G (tletbox Pc k kP A B a b) (tletbox Pc k kP A' B' a' b') (inst1 B a) kP.
Proof.
  intros VAA VBB Va Vb.
  pose proof (VTyEq_VTy2 _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r2 _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_closed2 _ Pc _ _ _ VAA) as VCC.
  pose proof (VTyEq_VTy2 _ _ _ _ VBB) as VB.
  pose proof (f_ctxconv_ty2 _ _ _ _ _ _ (VTyEq_VTy_r2 _ _ _ _ VBB) VCC) as VB'.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Va) VCC) as Va'.
  pose proof (f_ctxconv_tm2 _ _ _ _ _ _ _ (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vb)
                (VTyEq_boxinst2 _ _ _ _ _ _ _ VA VBB)) VAA) as Vb'.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ VBB Va) as VT.
  apply nonrel_V2; [intros [] | exact (VTyEq_VTy2 _ _ _ _ VT) |].
  intros D s s' Hw Hp V. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (lb_parts2 _ _ _ _ _ _ _ _ _ _ VA (VTmEq_refl_l2 _ _ _ _ _ Va) VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Hw Hp Vl)
    as (HiA & Ta & HiB & Tb).
  destruct (lb_parts2 _ _ _ _ _ _ _ _ _ _ VA' Va' VB' Vb' Hw Hp Vr) as (HiA' & Ta' & HiB' & Tb').
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VT Hw Hp V) as [_ (_ & _ & _ & _ & _ & HT)].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAA Hw Hp V) as [_ (_ & _ & _ & _ & _ & HAA)].
  pose proof (VTy_closed2 _ Pc _ _ VA) as VC.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VC Hw Hp V) as HiC. cbn [subst] in HiC.
  destruct (ext_ok2 D _ _ Hw Hp HiC) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VC Hw Hp V HiC (tyeq_refl _ _ _ HiC)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W2.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VBB Hw1 Hp1 W1) as [_ (_ & _ & _ & _ & _ & HBB)].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (_ & _ & Taa). cbn [subst] in Taa.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw2 Hp2 W2) as (_ & _ & Tbb). rewrite subst_boxinst in Tbb.
  repeat rewrite subst_inst1 in HT. repeat rewrite subst_inst1. cbn [subst].
  splits2.
  - exact (ty_letbox _ _ _ _ _ _ HiA Ta HiB Tb).
  - eapply ty_conv; [exact (ty_letbox _ _ _ _ _ _ HiA' Ta' HiB' Tb') | apply tyeq_sym, HT].
  - exact (cong_letbox _ _ _ _ _ _ _ _ _ _ HAA HBB Taa Tbb).
Qed.

Lemma f_letbox2 G A B a b k : VTy2 G A k -> VTm2 G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
  VTy2 (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
  VTm2 (evar A k :: G) b (boxinst Pc B) kP -> VTm2 G (tletbox Pc k kP A B a b) (inst1 B a) kP.
Proof.
  intros VA Va VB Vb. exact (f_cong_letbox2 _ _ _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB) Va Vb).
Qed.

(** ** [letbox_ₑ]: the body at the error point *)

(** Validity of the constancy premise [Γ, i, j, 🔒♯, ¶ₑ ⊢ b ≡ b[j/i]]
    (under a phase the [♯]-lock is invisible). *)
Definition VIrrE2 G A B b k kC : Prop :=
  VTmEq2 (erestr Pe :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC.

(** The constancy premise at a substitution, over a domain equal to the substituted one. *)
Lemma lb_cst_esc2 G A B b k kC D s F : VTy2 G A k -> VIrrE2 G A B b k kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s G -> isty D F k -> tyeq D (subst s A) F k ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk F) k :: evar F k :: D)
    (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (boxinst Pe (subst (ups s) B))) kC.
Proof.
  intros VA Vi Hw Hp V HF HAF.
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W0.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F k :: D) (subst (ups s) (wk A)) (wk F) k)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A k VA) Hw1 Hp1 W0 HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk F) k :: evar F k :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pe :: evar (wk A) k :: evar A k :: G)) by (split; [exact W2 | exact Hp2]).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vi Hw2 Hp2 W3) as (_ & _ & T).
  rewrite !subst_wk, <- ren_uprS_subst, subst_boxinst in T.
  apply tmeq_phase_sharp, eq_wkr. exact T.
Qed.

(** The typing of [letbox_ₑ] and its reduction at a substitution. *)
Lemma lbE_syn2 G A B a b k kC D s : VTy2 G A k -> VTm2 G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  VTy2 (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC -> VTm2 (evar A k :: G) b (boxinst Pe B) kC ->
  VIrrE2 G A B b k kC -> wf D -> haspred D Pe -> VSubEq2 D s s G ->
  typ D (subst s (tletbox Pe k kC A B a b)) (subst s (inst1 B a)) kC /\
  tmeq D (subst s (tletbox Pe k kC A B a b)) (subst s (inst1 b (errt k A))) (subst s (inst1 B a)) kC.
Proof.
  intros VA Va VB Vb Vi Hw Hp V.
  destruct (lb_parts2 _ _ _ _ _ _ _ _ _ _ VA Va VB Vb Hw Hp V) as (HiA & Ta & HiB & Tb).
  pose proof (lb_cst_esc2 _ _ _ _ _ _ _ _ _ VA Vi Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as Hc.
  rewrite !subst_inst1, subst_errt2. cbn [subst].
  split; [exact (ty_letboxE _ _ _ _ _ _ _ HiA Ta HiB Tb Hc) |].
  exact (letboxE_st _ _ _ _ _ _ _ Hp HiA Ta HiB Tb Hc).
Qed.

Lemma f_letboxE_red2 G A B a b k kC : VTy2 G A k -> VTm2 G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  VTy2 (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC -> VTm2 (evar A k :: G) b (boxinst Pe B) kC ->
  VIrrE2 G A B b k kC ->
  VTmEq2 G (tletbox Pe k kC A B a b) (inst1 b (errt k A)) (inst1 B a) kC.
Proof.
  intros VA Va VB Vb Vi. pose proof (f_errt2 _ _ _ VA) as Vr.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vb Vr) as VR0. rewrite inst1_boxinst2 in VR0.
  pose proof (VTy_closed2 _ Pe _ _ VA) as VC.
  pose proof (f_ghost_eq2 _ _ _ _ _ VC (f_cbox2 _ Pe _ _ _ Vr) Va) as Vbx.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VB) Vbx) as EC.
  pose proof (f_ty_conv2 _ _ _ _ _ VR0 EC) as VR.
  apply f_red2; [| exact VR].
  vstart2. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (lbE_syn2 _ _ _ _ _ _ _ _ _ VA Va VB Vb Vi Hw Hp Vl) as (Tl & El).
  pose proof (Vesc2 _ _ _ _ _ _ _ VR Hw Hp V) as Tr.
  apply red12; [| exact Tl | exact Tr | exact El].
  rewrite subst_inst1, subst_errt2. cbn [subst]. apply r_letbox_st, holds_e2.
Qed.

Lemma f_letboxE2 G A B a b k kC : VTy2 G A k -> VTm2 G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  VTy2 (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC -> VTm2 (evar A k :: G) b (boxinst Pe B) kC ->
  VIrrE2 G A B b k kC -> VTm2 G (tletbox Pe k kC A B a b) (inst1 B a) kC.
Proof.
  intros VA Va VB Vb Vi. exact (VTmEq_refl_l2 _ _ _ _ _ (f_letboxE_red2 _ _ _ _ _ _ _ VA Va VB Vb Vi)).
Qed.

(** The constancy premise moves the body between two points. *)
Lemma f_lb_move2 G A B b k kC x y : VTy2 G A k -> VIrrE2 G A B b k kC -> VTm2 G x A k -> VTm2 G y A k ->
  VTmEq2 G (inst1 b x) (inst1 b y) (inst1 B (tcbox Pe x)) kC.
Proof.
  intros VA Vi Vx Vy. vstart2.
  destruct (VA D s s' Hw Hp V) as [PA (XA & EA)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [PA' (XA' & _)].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vx Hw Hp V (le_n _) XA) as Hx.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vy Hw Hp V (le_n _) XA) as Hy.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA XA' EA Hx) as V1.
  assert (XA1 : LRl2 (rank k) D (subst (scons (subst s x) s) (wk A)) k PA) by (rewrite subst_wk12, shift_scons2; exact XA).
  assert (XA1' : LRl2 (rank k) D (subst (scons (subst s' x) s') (wk A)) k PA') by (rewrite subst_wk12, shift_scons2; exact XA').
  assert (EA1 : pEq PA (subst (scons (subst s' x) s') (wk A))) by (rewrite subst_wk12, shift_scons2; exact EA).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XA1 XA1' EA1 Hy) as V2.
  destruct (Vi D _ _ Hw Hp (conj V2 Hp)) as [Q (Y & EQ & HQ)].
  rewrite !subst_wk12, !shift_scons2 in Y, EQ. rewrite subst_wk12, shift_scons2, subst_scons2_uprS2 in HQ.
  rewrite <- inst1_boxinst2, !subst_inst1'2. exists Q. splits2; assumption.
Qed.

Lemma f_closed_betaE2 G A B a b k kC : VTm2 G a A k ->
  VTy2 (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  VTm2 (evar A k :: G) b (boxinst Pe B) kC -> VIrrE2 G A B b k kC ->
  VTmEq2 G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC.
Proof.
  intros Va VB Vb Vi. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_letboxE_red2 _ _ _ _ _ _ _ VA (f_cbox2 _ Pe _ _ _ Va) VB Vb Vi) as E1.
  pose proof (f_lb_move2 _ _ _ _ _ _ _ _ VA Vi Va (f_errt2 _ _ _ VA)) as E2.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_sym2 _ _ _ _ _ E2)).
Qed.

(** ** [letbox_ₑ]: congruence *)

(** The constancy premise over equal domains and families. *)
Lemma VSubEq_ctxconv22 G A A' k D s s' : VTyEq2 G A A' k -> wf D -> haspred D Pe ->
  VSubEq2 D s s' (erestr Pe :: evar (wk A') k :: evar A' k :: G) ->
  VSubEq2 D s s' (erestr Pe :: evar (wk A) k :: evar A k :: G).
Proof.
  intros VAA Hw Hp [[V0 HE] Hp'].
  pose proof (VSubEq_ctxconv2 _ _ _ _ _ _ _ VAA Hw Hp V0) as V0'.
  split; [| exact Hp'].
  exact (VSubEq_ctxconv2 _ _ _ _ _ _ _ (f_tyeq_wk2 _ _ _ _ A k VAA) Hw Hp (conj V0' HE)).
Qed.

Lemma VIrrE_conv2 G A A' B B' b k kC : VIrrE2 G A B b k kC -> VTyEq2 G A A' k ->
  VTyEq2 (evar A k :: G) (boxinst Pe B) (boxinst Pe B') kC -> VIrrE2 G A' B' b k kC.
Proof.
  intros Vi VAA VBB.
  pose proof (f_eq_conv2 _ _ _ _ _ _ Vi (f_tyeq_wkr2 _ Pe _ _ _ (f_tyeq_wk2 _ _ _ _ (wk A) k VBB))) as Vi'.
  vstart2. exact (Vi' D s s' Hw Hp (VSubEq_ctxconv22 _ _ _ _ _ _ _ VAA Hw Hp V)).
Qed.

(** Both sides reduce to their bodies at the error points, which the
    congruence of the bodies and of the domains relates. *)
Lemma f_cong_letboxE2 G A A' B B' a a' b b' k kC : VTyEq2 G A A' k ->
  VTyEq2 (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
  VTmEq2 G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
  VTmEq2 (evar A k :: G) b b' (boxinst Pe B) kC ->
  VIrrE2 G A B b k kC -> VIrrE2 G A B b' k kC ->
  VTmEq2 G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros VAA VBB Va Vb Vi Vi'.
  pose proof (VTyEq_VTy2 _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r2 _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_closed2 _ Pe _ _ _ VAA) as VCC.
  pose proof (VTyEq_VTy2 _ _ _ _ VBB) as VB.
  pose proof (VTyEq_boxinst2 _ _ _ _ _ _ _ VA VBB) as VBx.
  pose proof (f_ctxconv_ty2 _ _ _ _ _ _ (VTyEq_VTy_r2 _ _ _ _ VBB) VCC) as VB'.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Va) VCC) as Va'.
  pose proof (f_ctxconv_tm2 _ _ _ _ _ _ _ (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vb) VBx) VAA) as Vb'.
  pose proof (VIrrE_conv2 _ _ _ _ _ _ _ _ Vi' VAA VBx) as Vi''.
  pose proof (f_errt2 _ _ _ VA) as Vr.
  pose proof (VTy_closed2 _ Pe _ _ VA) as VC.
  pose proof (f_ghost_eq2 _ _ _ _ _ VC (f_cbox2 _ Pe _ _ _ Vr) (VTmEq_refl_l2 _ _ _ _ _ Va)) as Vbx.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VB) Vbx) as EC.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ VBB Va) as VT.
  pose proof (f_letboxE_red2 _ _ _ _ _ _ _ VA (VTmEq_refl_l2 _ _ _ _ _ Va) VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Vi) as E1.
  pose proof (f_eq_subst2 _ _ _ _ _ _ _ _ Vb Vr) as E2. rewrite inst1_boxinst2 in E2.
  pose proof (f_cong_exfalso2 _ _ _ _ _ _ VAA (f_star_empty2 G)) as Hrr.
  pose proof (f_eq_subst22 _ _ _ _ _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vb) Hrr) as E3. rewrite inst1_boxinst2 in E3.
  pose proof (f_letboxE_red2 _ _ _ _ _ _ _ VA' Va' VB' Vb' Vi'') as E4.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ (f_eq_conv2 _ _ _ _ _ _ E2 EC)
          (f_eq_trans2 _ _ _ _ _ _ (f_eq_conv2 _ _ _ _ _ _ E3 EC)
             (f_eq_sym2 _ _ _ _ _ (f_eq_conv2 _ _ _ _ _ _ E4 (f_tyeq_sym2 _ _ _ _ VT)))))).
Qed.
