(** * Normalisation at phase c: sums. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundSum NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux.

(** ** The sum pack *)

Definition sumPack0 (D : ctx) (k : kind) (A B : tm) : Pack :=
  sumPackg phc D (tsum k A B) k (C0 (rank k) D A k) k (C0 (rank k) D B k) A B.

Lemma sum_isty D k A B : haspred D Pe -> sumsort k -> isty D A k -> isty D B k -> isty D (tsum k A B) k.
Proof.
  intros Hp Hk HA HB. exact (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code_e _ _ _ Hp HA) (isty_code_e _ _ _ Hp HB))).
Qed.

Lemma sumsort_notP k : sumsort k -> notP k.
Proof. destruct k; cbn; auto. Qed.

Lemma sum_pack0 D k A B : wf D -> haspred D Pe -> sumsort k -> isty D A k -> isty D B k ->
  L (rank k) D (tsum k A B) k (sumPack0 D k A B).
Proof.
  intros Hw Hp Hk HA HB. apply LRgl_recg.
  apply (LRgsum phc False _ _ D (tsum k A B) k k A B (C0 (rank k) D A k) (C0 (rank k) D B k)); try assumption.
  - apply redTy_refl_g, sum_isty; assumption.
  - apply kle_refl.
  - apply canon0; [lia | assumption ..].
  - apply canon0; [lia | assumption ..].
Qed.

(** ** Injections *)

Lemma v_inl G A B a k : sumsort k -> isty G B k -> typ G a A k -> VT G a A k -> VT G (tinl k a) (tsum k A B) k.
Proof.
  intros Hk HB Ta Va. vstart. cbn [subst].
  pose proof (ty_inl _ _ _ _ _ Hk HB Ta) as Ti.
  destruct (VS_typ _ _ _ _ _ _ _ Ti Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & _).
  pose proof (typ_isty_e _ _ _ _ Hp Ta1) as HiA.
  destruct (VS_isty _ _ _ _ _ _ HB Hw Hp V) as (HiB & _).
  exists (sumPack0 D k (subst s A) (subst s B)). split; [apply sum_pack0; assumption|].
  pose proof (VT_any _ _ _ _ _ _ _ _ Va Hw Hp V (canon0_L (rank k) _ _ _ (le_n _) Hw Hp HiA)) as Haa.
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  exists (tinl k (subst s a)), (tinl k (subst s' a)). splits; [apply redTm0_refl; assumption ..|].
  left. exists (subst s a), (subst s' a). splits; [reflexivity | reflexivity | exact Haa].
Qed.

Lemma v_inr G A B b k : sumsort k -> isty G A k -> typ G b B k -> VT G b B k -> VT G (tinr k b) (tsum k A B) k.
Proof.
  intros Hk HA Tb Vb. vstart. cbn [subst].
  pose proof (ty_inr _ _ _ _ _ Hk HA Tb) as Ti.
  destruct (VS_typ _ _ _ _ _ _ _ Ti Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp V) as (Tb1 & _).
  pose proof (typ_isty_e _ _ _ _ Hp Tb1) as HiB.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  exists (sumPack0 D k (subst s A) (subst s B)). split; [apply sum_pack0; assumption|].
  pose proof (VT_any _ _ _ _ _ _ _ _ Vb Hw Hp V (canon0_L (rank k) _ _ _ (le_n _) Hw Hp HiB)) as Hbb.
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  exists (tinr k (subst s b)), (tinr k (subst s' b)). splits; [apply redTm0_refl; assumption ..|].
  right. left. exists (subst s b), (subst s' b). splits; [reflexivity | reflexivity | exact Hbb].
Qed.

(** ** [case] at a single substitution *)

Lemma sum_ne_case_g ph k kC A B C l r w : neutral ph w -> neutral ph (tcase k kC A B C l r w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; auto.
Qed.

Section CaseSide.
  Variables (D : ctx) (k kC : kind) (A B C l r e w : tm).
  Hypotheses (Hk : sumsort k) (Hok : elimok k kC) (Hp : haspred D Pe)
    (HiA : isty D A k) (HiB : isty D B k) (HiC : isty (evar (tsum k A B) k :: D) C kC)
    (Tl : typ (evar A k :: D) l (subst (sinlI k) C) kC) (Tr : typ (evar B k :: D) r (subst (sinrI k) C) kC)
    (Re : redTmg phc D e w (tsum k A B) k).

  Let Te : typ D e (tsum k A B) k := proj1 (proj2 Re).
  Let Tw : typ D w (tsum k A B) k := proj1 (proj2 (proj2 Re)).
  Let Eew : tmeq D e w (tsum k A B) k := proj2 (proj2 (proj2 Re)).
  Let HiX : isty D (tsum k A B) k := sum_isty _ _ _ _ Hp Hk HiA HiB.

  Lemma case_side_ne : redTmg phc D (tcase k kC A B C l r e) (tcase k kC A B C l r w) (inst1 C e) kC.
  Proof.
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC Eew Te Tw) as SI.
    unfold redTmg. splits.
    - exact (sum_reds_case _ _ _ _ _ _ _ _ _ _ (proj1 Re)).
    - exact (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Te).
    - exact (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Tw) (tyeq_sym _ _ _ _ SI)).
    - exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiB)
               (tyeq_refl _ _ _ HiC) (eq_refl' _ _ _ _ Tl) (eq_refl' _ _ _ _ Tr) Eew).
  Qed.

  Lemma case_side_inl a : w = tinl k a -> typ D a A k ->
    redTmg phc D (tcase k kC A B C l r e) (inst1 l a) (inst1 C e) kC.
  Proof.
    intros Ew Ta. destruct case_side_ne as (R & T1 & _ & E1).
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC Eew Te Tw) as SI.
    rewrite Ew in R, E1, SI.
    pose proof (ty_subst _ _ _ _ _ _ _ Tl Ta) as Tla. rewrite sum_inst_inl in Tla.
    unfold redTmg. splits.
    - eapply reds_trans; [exact R | eapply reds_step; [apply r_casel | apply reds_refl]].
    - exact T1.
    - exact (ty_conv _ _ _ _ _ Tla (tyeq_sym _ _ _ _ SI)).
    - eapply Typing.eq_trans; [exact E1|].
      exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Ta) (tyeq_sym _ _ _ _ SI)).
  Qed.

  Lemma case_side_inr b : w = tinr k b -> typ D b B k ->
    redTmg phc D (tcase k kC A B C l r e) (inst1 r b) (inst1 C e) kC.
  Proof.
    intros Ew Tb. destruct case_side_ne as (R & T1 & _ & E1).
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC Eew Te Tw) as SI.
    rewrite Ew in R, E1, SI.
    pose proof (ty_subst _ _ _ _ _ _ _ Tr Tb) as Trb. rewrite sum_inst_inr in Trb.
    unfold redTmg. splits.
    - eapply reds_trans; [exact R | eapply reds_step; [apply r_caser | apply reds_refl]].
    - exact T1.
    - exact (ty_conv _ _ _ _ _ Trb (tyeq_sym _ _ _ _ SI)).
    - eapply Typing.eq_trans; [exact E1|].
      exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Tb) (tyeq_sym _ _ _ _ SI)).
  Qed.
End CaseSide.

(** ** [case] *)

Lemma v_case G A B C l r e k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  typ G e (tsum k A B) k ->
  VT (evar A k :: G) l (subst (sinlI k) C) kC -> VT (evar B k :: G) r (subst (sinrI k) C) kC ->
  VT G e (tsum k A B) k -> VT G (tcase k kC A B C l r e) (inst1 C e) kC.
Proof.
  intros Hk Hok HA HB HC Tl Tr Te Vl Vr Ve. pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HA HB HC Tl Tr Te) as Tc.
  vstart.
  destruct (VS_typ _ _ _ _ _ _ _ Tc Hw Hp V) as (T1 & T2 & T12 & EqT).
  pose proof (typ_isty_e _ _ _ _ Hp T1) as HiT.
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kC) _ _ _ (le_n _) Hw Hp HiT) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kC) as [HkC|HkC]; [| subst kC; exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12)].
  pose proof (typ_wf _ _ _ _ Te) as HG.
  pose proof (VS_refl_r _ _ _ _ HG Hw Hp V) as Vr0.
  rewrite subst_inst1 in X0. rewrite subst_inst1 in HiT. rewrite !subst_inst1 in EqT. cbn [subst] in T1, T2, T12 |- *.
  (* the premises at each side *)
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & HiA' & EA).
  destruct (VS_isty _ _ _ _ _ _ HB Hw Hp V) as (HiB & HiB' & EB).
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HC Hw Hp V) as (_ & HiC). cbn [subst] in HiC.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HC Hw Hp Vr0) as (_ & HiC'). cbn [subst] in HiC'.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tl Hw Hp V) as (_ & Tl1 & _). rewrite subst_sinl in Tl1.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tl Hw Hp Vr0) as (_ & Tl2 & _). rewrite subst_sinl in Tl2.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tr Hw Hp V) as (_ & Tr1 & _). rewrite subst_sinr in Tr1.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tr Hw Hp Vr0) as (_ & Tr2 & _). rewrite subst_sinr in Tr2.
  destruct (VS_typ _ _ _ _ _ _ _ Te Hw Hp V) as (_ & _ & _ & EX). cbn [subst] in EX.
  (* the scrutinee *)
  pose proof (sum_pack0 _ _ _ _ Hw Hp Hk HiA HiB) as XS.
  assert (XS' : L (rank k) D (subst s (tsum k A B)) k (sumPack0 D k (subst s A) (subst s B))) by exact XS.
  pose proof (VT_any _ _ _ _ _ _ _ _ Ve Hw Hp V XS') as Hs.
  unfold sumPack0 in Hs. cbn [pTmEq sumPackg] in Hs. destruct Hs as (_ & _ & _ & Hrel). destruct (Hrel (sumsort_notP _ Hk)) as [wt [wu (red1 & red2 & Hc)]].
  pose proof (redTm0_conv _ _ _ _ _ _ red2 EX) as red2'.
  set (cs := tcase k kC (subst s A) (subst s B) (subst (ups s) C) (subst (ups s) l) (subst (ups s) r) (subst s e)) in *.
  set (cs' := tcase k kC (subst s' A) (subst s' B) (subst (ups s') C) (subst (ups s') l) (subst (ups s') r) (subst s' e)) in *.
  pose proof (proj1 (proj2 (proj2 red1))) as Twt.
  pose proof (proj2 (proj2 (proj2 red1))) as Eew.
  pose proof (sum_isty _ _ _ _ Hp Hk HiA HiB) as HiX.
  destruct Hc as [[a [a' (-> & -> & Haa)]] | [[b [b' (-> & -> & Hbb)]] | [Nt Nu]]].
  - pose proof (canon0_L (rank k) _ _ _ (le_n _) Hw Hp HiA) as XA.
    destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XA Haa) as [ha ha'].
    pose proof (LRgl_escTm _ _ _ _ _ _ XA ha) as ta. pose proof (LRgl_escTm _ _ _ _ _ _ XA ha') as ta'.
    pose proof (case_side_inl _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA HiB HiC Tl1 Tr1 red1 a eq_refl ta) as RL.
    pose proof (case_side_inl _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA' HiB' HiC' Tl2 Tr2 red2' a' eq_refl
                  (ty_conv _ _ _ _ _ ta' EA)) as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    pose proof (VS_ext _ _ _ _ _ _ _ _ _ V XA Haa) as V'.
    destruct (Vl D _ _ Hw Hp V') as [Q (YQ & HQ)].
    rewrite sum_sub_inl' in YQ. rewrite !subst_scons in HQ.
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC (Typing.eq_sym _ _ _ _ _ Eew) Twt (proj1 (proj2 red1))) as SI.
    pose proof (L_conv _ _ _ _ _ _ _ _ _ YQ X0 (le_n _) SI HQ) as HQ0.
    exact (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR' HQ0).
  - pose proof (canon0_L (rank k) _ _ _ (le_n _) Hw Hp HiB) as XB.
    destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XB Hbb) as [hb hb'].
    pose proof (LRgl_escTm _ _ _ _ _ _ XB hb) as tb. pose proof (LRgl_escTm _ _ _ _ _ _ XB hb') as tb'.
    pose proof (case_side_inr _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA HiB HiC Tl1 Tr1 red1 b eq_refl tb) as RL.
    pose proof (case_side_inr _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA' HiB' HiC' Tl2 Tr2 red2' b' eq_refl
                  (ty_conv _ _ _ _ _ tb' EB)) as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    pose proof (VS_ext _ _ _ _ _ _ _ _ _ V XB Hbb) as V'.
    destruct (Vr D _ _ Hw Hp V') as [Q (YQ & HQ)].
    rewrite sum_sub_inr' in YQ. rewrite !subst_scons in HQ.
    pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC (Typing.eq_sym _ _ _ _ _ Eew) Twt (proj1 (proj2 red1))) as SI.
    pose proof (L_conv _ _ _ _ _ _ _ _ _ YQ X0 (le_n _) SI HQ) as HQ0.
    exact (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR' HQ0).
  - pose proof (case_side_ne _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA HiB HiC Tl1 Tr1 red1) as RL.
    pose proof (case_side_ne _ _ _ _ _ _ _ _ _ _ Hk Hok Hp HiA' HiB' HiC' Tl2 Tr2 red2') as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR').
    pose proof RL as (_ & T1' & Tn1 & En1). pose proof RR' as (_ & T2' & Tn2 & En2).
    apply (proj2 (LRgl_reflect _ _ _ _ _ X0)); [exact Tn1 | exact Tn2 | apply sum_ne_case_g; assumption
                                                 | apply sum_ne_case_g; assumption |].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact En1|].
    eapply Typing.eq_trans; [exact (eq_conv _ _ _ _ _ _ T12 ltac:(rewrite subst_inst1; apply tyeq_refl; exact HiT)) | exact En2].
Qed.
