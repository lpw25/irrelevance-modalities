(** * Normalisation at phase c: [letbox]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundSum NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux NCMisc NCMod.

Lemma lb_inst1_boxinst P B a : inst1 (boxinst P B) a = inst1 B (tcbox P a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma lb_sub a s P B : subst (scons a s) (boxinst P B) = inst1 (subst (ups s) B) (tcbox P a).
Proof. rewrite subst_scons, subst_boxinst, lb_inst1_boxinst. reflexivity. Qed.

Lemma lb_reds ph P B b e e' : reds ph e e' -> reds ph (tletbox P B e b) (tletbox P B e' b).
Proof. induction 1; [constructor | econstructor; [apply r_letbox; eassumption | assumption]]. Qed.

Lemma lb_ne ph P B b w : neutral ph w -> neutral ph (tletbox P B w b).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn [whnf]. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; exfalso; apply Hc; exact I.
Qed.

Section LbSide.
  Variables (D : ctx) (k : kind) (i : nat) (A B b e w : tm).
  Hypotheses (Hp : haspred D Pe) (HiA : isty D A k)
    (HiB : isty (evar (tclosed Pe k A) (kG (lvl k)) :: D) B (kG i))
    (Tb : typ (evar A k :: D) b (boxinst Pe B) (kG i))
    (Re : redTmg phc D e w (tclosed Pe k A) (kG (lvl k))).

  Let HiX : isty D (tclosed Pe k A) (kG (lvl k)) := decode _ _ _ (ty_closedform _ Pe _ _ (isty_code_e _ _ _ Hp HiA)).

  Lemma lb_side_ne : redTmg phc D (tletbox Pe B e b) (tletbox Pe B w b) (inst1 B e) (kG i).
  Proof.
    destruct Re as (R & Te & Tw & Eew).
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiB Eew Te Tw) as SI.
    unfold redTmg. splits.
    - exact (lb_reds _ _ _ _ _ _ R).
    - exact (ty_letbox _ Pe _ _ _ _ _ _ HiA Te HiB Tb).
    - exact (ty_conv _ _ _ _ _ (ty_letbox _ Pe _ _ _ _ _ _ HiA Tw HiB Tb) (tyeq_sym _ _ _ _ SI)).
    - exact (cong_letbox _ Pe _ _ _ _ _ _ _ _ _ HiA (tyeq_refl _ _ _ HiB) Eew (eq_refl' _ _ _ _ Tb)).
  Qed.

  Lemma lb_side_cbox x : w = tcbox Pe x -> typ D x A k ->
    redTmg phc D (tletbox Pe B e b) (inst1 b x) (inst1 B e) (kG i).
  Proof.
    intros Ew tx. destruct Re as (R0 & Te & Tw & Eew).
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiB Eew Te Tw) as SI.
    destruct lb_side_ne as (R & T1 & _ & E1). rewrite Ew in R, E1, SI.
    pose proof (ty_subst _ _ _ _ _ _ _ Tb tx) as Tbx. rewrite lb_inst1_boxinst in Tbx.
    unfold redTmg. splits.
    - eapply reds_trans; [exact R | eapply reds_step; [apply r_letboxbeta | apply reds_refl]].
    - exact T1.
    - exact (ty_conv _ _ _ _ _ Tbx (tyeq_sym _ _ _ _ SI)).
    - eapply Typing.eq_trans; [exact E1|].
      exact (eq_conv _ _ _ _ _ _ (closed_beta _ Pe _ _ _ _ _ _ tx HiB Tb) (tyeq_sym _ _ _ _ SI)).
  Qed.
End LbSide.

Lemma v_letbox G P A B a b k i : isty G A k -> typ G a (tclosed P k A) (kpred P (lvl k)) ->
  isty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  typ (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VT G a (tclosed P k A) (kpred P (lvl k)) -> VT (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VT G (tletbox P B a b) (inst1 B a) (kpred P i).
Proof.
  intros HA Ta HB Tb Va Vb. pose proof (ty_letbox _ _ _ _ _ _ _ _ HA Ta HB Tb) as Tl.
  destruct P; [apply v_prop; exact Tl|]. cbn [kpred] in *.
  vstart.
  destruct (VS_typ _ _ _ _ _ _ _ Tl Hw Hp V) as (T1 & T2 & T12 & EqT).
  pose proof (typ_isty_e _ _ _ _ Hp T1) as HiT.
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank (kG i)) _ _ _ (le_n _) Hw Hp HiT) as [P0 X0].
  exists P0. split; [exact X0|].
  pose proof (typ_wf _ _ _ _ Ta) as HG.
  pose proof (VS_refl_r _ _ _ _ HG Hw Hp V) as Vr0.
  rewrite subst_inst1 in X0. rewrite subst_inst1 in HiT. rewrite !subst_inst1 in EqT.
  cbn [subst] in T1, T2, T12 |- *.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & HiA' & EA).
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (_ & HiB1). cbn [subst] in HiB1.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp Vr0) as (_ & HiB2). cbn [subst] in HiB2.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp V) as (_ & Tb1 & _). rewrite subst_boxinst in Tb1.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp Vr0) as (_ & Tb2 & _). rewrite subst_boxinst in Tb2.
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (_ & _ & _ & EX). cbn [subst] in EX.
  (* the scrutinee *)
  pose proof (canon0_L (rank (kG (lvl k))) _ _ _ (rank_lvl k) Hw Hp HiA) as XAh.
  pose proof (closed_pack _ _ _ _ Hw Hp XAh (rank_lvl k)) as XC.
  assert (XC' : L (rank (kG (lvl k))) D (subst s (tclosed Pe k A)) (kG (lvl k))
                  (closedPackg phc D (tclosed Pe k (subst s A)) (kG (lvl k)) (C0 (rank (kG (lvl k))) D (subst s A) k)
                     k Pe (subst s A))) by exact XC.
  pose proof (VT_any _ _ _ _ _ _ _ _ Va Hw Hp V XC') as Hs.
  cbn [pTmEq closedPackg] in Hs. destruct Hs as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wt [wu (red1 & red2 & Hc)]].
  pose proof (redTm0_conv _ _ _ _ _ _ red2 EX) as red2'.
  pose proof (decode _ _ _ (ty_closedform _ Pe _ _ (isty_code_e _ _ _ Hp HiA))) as HiX.
  destruct Hc as [[x [x' (-> & -> & Hxx)]] | [Nt Nu]].
  - pose proof (canon0_L (rank k) _ _ _ (le_n _) Hw Hp HiA) as XA.
    pose proof (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XAh (rank_lvl k) (le_n _) XA) Hxx) as Hxx'.
    destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XA Hxx') as [hx hx'].
    pose proof (LRgl_escTm _ _ _ _ _ _ XA hx) as tx. pose proof (LRgl_escTm _ _ _ _ _ _ XA hx') as tx'.
    pose proof (lb_side_cbox _ _ _ _ _ _ _ _ Hp HiA HiB1 Tb1 red1 x eq_refl tx) as RL.
    pose proof (lb_side_cbox _ _ _ _ _ _ _ _ Hp HiA' HiB2 Tb2 red2' x' eq_refl (ty_conv _ _ _ _ _ tx' EA)) as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    pose proof (VS_ext _ _ _ _ _ _ _ _ _ V XA Hxx') as V'.
    destruct (Vb D _ _ Hw Hp V') as [Q (YQ & HQ)].
    rewrite lb_sub in YQ. rewrite !subst_scons in HQ.
    destruct red1 as (_ & Te1 & Tw1 & Eew).
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiB1 (Typing.eq_sym _ _ _ _ _ Eew) Tw1 Te1) as SI.
    pose proof (L_conv _ _ _ _ _ _ _ _ _ YQ X0 (le_n _) SI HQ) as HQ0.
    exact (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR' HQ0).
  - pose proof (lb_side_ne _ _ _ _ _ _ _ _ Hp HiA HiB1 Tb1 red1) as RL.
    pose proof (lb_side_ne _ _ _ _ _ _ _ _ Hp HiA' HiB2 Tb2 red2') as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR').
    pose proof RL as (_ & _ & Tn1 & En1). pose proof RR' as (_ & _ & Tn2 & En2).
    apply (proj2 (LRgl_reflect _ _ _ _ _ X0)); [exact Tn1 | exact Tn2 | apply lb_ne; assumption
                                                 | apply lb_ne; assumption |].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact En1|].
    eapply Typing.eq_trans; [| exact En2].
    eapply eq_conv; [exact T12|]. rewrite subst_inst1. apply tyeq_refl. exact HiT.
Qed.
