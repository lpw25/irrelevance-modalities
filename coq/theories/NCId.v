(** * Normalisation at phase c: identity types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFund6 NFundId NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux.

(** ** The identity pack *)

Definition idPack0 (D : ctx) (kA : kind) (A a b : tm) : Pack :=
  idPackg phc D (tid kA A a b) (kT (lvl kA)) (C0 (rank (kT (lvl kA))) D A kA) kA A a b.

Lemma id_isty D kA A a b : haspred D Pe -> isty D A kA -> typ D a A kA -> typ D b A kA ->
  isty D (tid kA A a b) (kT (lvl kA)).
Proof. intros Hp HA Ta Tb. exact (decode _ _ _ (ty_idform _ _ _ _ _ (isty_code_e _ _ _ Hp HA) Ta Tb)). Qed.

Lemma id_pack0 D kA A a b : wf D -> haspred D Pe -> isty D A kA -> typ D a A kA -> typ D b A kA ->
  L (rank (kT (lvl kA))) D (tid kA A a b) (kT (lvl kA)) (idPack0 D kA A a b).
Proof.
  intros Hw Hp HA Ta Tb. apply LRgl_recg.
  apply (LRgid phc False _ _ D (tid kA A a b) (kT (lvl kA)) kA A a b (C0 (rank (kT (lvl kA))) D A kA)); try assumption.
  - exact I.
  - apply redTy_refl_g, id_isty; assumption.
  - apply kle_refl.
  - apply canon0; [exact (rank_lvl kA) | assumption ..].
Qed.

(** Validity at any higher level. *)
Lemma VT_any_l G t A k D s s' l P : VT G t A k -> wf D -> haspred D Pe -> VS D s s' G ->
  L l D (subst s A) k P -> rank k <= l -> pTmEq P (subst s t) (subst s' t).
Proof.
  intros Vt Hw Hp V X Hl. destruct (Vt D s s' Hw Hp V) as [P0 (X0 & H)].
  exact (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ X0 (le_n _) Hl X) H).
Qed.

(** Two reflexivities. *)
Lemma refl_rel0 D kA A a b x y : wf D -> haspred D Pe -> isty D A kA -> typ D a A kA -> typ D b A kA ->
  pTmEq (C0 (rank (kT (lvl kA))) D A kA) x y ->
  tmeq D a x A kA -> tmeq D b x A kA -> tmeq D a y A kA -> tmeq D b y A kA ->
  pTmEq (idPack0 D kA A a b) (trefl kA x) (trefl kA y).
Proof.
  intros Hw Hp HA Ta Tb Hxy Hax Hbx Hay Hby.
  pose proof (canon0_L (rank (kT (lvl kA))) _ _ _ (rank_lvl kA) Hw Hp HA) as XA.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XA Hxy) as [hx hy].
  pose proof (LRgl_escTm _ _ _ _ _ _ XA hx) as tx. pose proof (LRgl_escTm _ _ _ _ _ _ XA hy) as ty.
  pose proof (LRgl_escTmEq _ _ _ _ _ _ _ XA Hxy) as txy.
  pose proof (isty_code_e _ _ _ Hp HA) as TA.
  assert (Ex : tyeq D (tid kA A x x) (tid kA A a b) (kT (lvl kA))).
  { apply tyeq_decode, cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact Hax | apply Typing.eq_sym; exact Hbx]. }
  assert (Ey : tyeq D (tid kA A y y) (tid kA A a b) (kT (lvl kA))).
  { apply tyeq_decode, cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact Hay | apply Typing.eq_sym; exact Hby]. }
  pose proof (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HA tx) Ex) as T1.
  pose proof (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HA ty) Ey) as T2.
  unfold idPack0. cbn [pTmEq idPackg]. splits; [exact T1 | exact T2 | exact (eq_conv _ _ _ _ _ _ (cong_refl _ _ _ _ _ HA txy) Ex) |].
  intros _. exists (trefl kA x), (trefl kA y). splits; [apply redTm0_refl; assumption ..|].
  left. exists x, y. splits; [reflexivity | reflexivity | assumption ..].
Qed.

(** ** refl *)

Lemma v_refl G A a k : isty G A k -> typ G a A k -> VT G a A k -> VT G (trefl k a) (tid k A a a) (kT (lvl k)).
Proof.
  intros HA Ta Va. vstart. cbn [subst].
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & Taa & _).
  exists (idPack0 D k (subst s A) (subst s a) (subst s a)). split; [apply id_pack0; assumption|].
  pose proof (canon0_L (rank (kT (lvl k))) _ _ _ (rank_lvl k) Hw Hp HiA) as XA.
  pose proof (VT_any_l _ _ _ _ _ _ _ _ _ Va Hw Hp V XA (rank_lvl k)) as Haa.
  pose proof (eq_refl' _ _ _ _ Ta1) as E1.
  exact (refl_rel0 _ _ _ _ _ _ _ Hw Hp HiA Ta1 Ta1 Haa E1 E1 Taa Taa).
Qed.

(** ** J *)

Lemma J_motive_eq D A kA B kB a1 b1 e1 a2 b2 e2 : haspred D Pe -> isty D A kA -> isty (Jctx D A kA) B kB ->
  tmeq D a1 a2 A kA -> tmeq D b1 b2 A kA -> tmeq D e1 e2 (tid kA A a1 b1) (kT (lvl kA)) ->
  tyeq D (inst3 B a1 b1 e1) (inst3 B a2 b2 e2) kB.
Proof.
  intros Hp HA HB Ha Hb He. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (proj1 (proj2 fundamental) _ _ _ HA) as VA.
  assert (Ha' : forall P, LRl (rank kA) D (subst tvar A) kA P -> pTmEq P a1 a2)
    by (intros P X; rewrite subst_id in X; exact (e_tmeq _ _ _ _ _ _ _ X (le_n _) Ha)).
  assert (Hb' : forall P, LRl (rank kA) D (subst tvar A) kA P -> pTmEq P b1 b2)
    by (intros P X; rewrite subst_id in X; exact (e_tmeq _ _ _ _ _ _ _ X (le_n _) Hb)).
  assert (He' : forall Q, LRl (rank (kT (lvl kA))) D (tid kA (subst tvar A) a1 b1) (kT (lvl kA)) Q -> pTmEq Q e1 e2)
    by (intros Q Y; rewrite subst_id in Y; exact (e_tmeq _ _ _ _ _ _ _ Y (le_n _) He)).
  pose proof (idj_sub3 D A kA D tvar tvar _ _ _ _ _ _ VA Hw Hp (VSubEq_id _ Hw Hp) Ha' Hb' He') as Vs.
  destruct (proj1 (proj2 fundamental) _ _ _ HB D _ _ Hw Hp Vs) as [P (X & E)].
  exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma ne_J_g ph kA kB A B d a b w : neutral ph w -> neutral ph (tJ kA kB A B d a b w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

Section JSide.
  Variables (D : ctx) (kA kB : kind) (A B d a b e w : tm).
  Hypotheses (Hp : haspred D Pe) (HiA : isty D A kA) (HiB : isty (Jctx D A kA) B kB)
    (Td : typ (evar A kA :: D) d (reflinst kA B) kB) (Ta : typ D a A kA) (Tb : typ D b A kA)
    (Re : redTmg phc D e w (tid kA A a b) (kT (lvl kA))).

  Let Te : typ D e (tid kA A a b) (kT (lvl kA)) := proj1 (proj2 Re).
  Let Tw : typ D w (tid kA A a b) (kT (lvl kA)) := proj1 (proj2 (proj2 Re)).
  Let Eew : tmeq D e w (tid kA A a b) (kT (lvl kA)) := proj2 (proj2 (proj2 Re)).

  Lemma J_side_ne : redTmg phc D (tJ kA kB A B d a b e) (tJ kA kB A B d a b w) (inst3 B a b e) kB.
  Proof.
    pose proof (J_motive_eq _ _ _ _ _ _ _ _ _ _ _ Hp HiA HiB (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Eew) as EM.
    unfold redTmg. splits.
    - exact (idj_reds_J _ _ _ _ _ _ _ _ _ _ (proj1 Re)).
    - exact (ty_J _ _ _ _ _ _ _ _ _ HiA HiB Td Ta Tb Te).
    - exact (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HiA HiB Td Ta Tb Tw) (tyeq_sym _ _ _ _ EM)).
    - exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiB) (eq_refl' _ _ _ _ Td)
               (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Eew).
  Qed.

  Section Refl.
    Variable x : tm.
    Hypotheses (Ew : w = trefl kA x) (Hax : tmeq D a x A kA) (Hbx : tmeq D b x A kA).

    Let Hba : tmeq D b a A kA := Typing.eq_trans _ _ _ _ _ _ Hbx (Typing.eq_sym _ _ _ _ _ Hax).

    Let Hea : tmeq D e (trefl kA a) (tid kA A a b) (kT (lvl kA)).
    Proof.
      pose proof Eew as E. rewrite Ew in E. eapply Typing.eq_trans; [exact E|].
      eapply eq_conv; [exact (cong_refl _ _ _ _ _ HiA (Typing.eq_sym _ _ _ _ _ Hax))|].
      apply tyeq_decode, cong_id;
        [apply eq_refl'; exact (isty_code_e _ _ _ Hp HiA) | apply Typing.eq_sym; exact Hax | apply Typing.eq_sym; exact Hbx].
    Defined.

    Lemma J_side_refl_ty : tyeq D (inst3 B a a (trefl kA a)) (inst3 B a b e) kB.
    Proof.
      apply tyeq_sym. exact (J_motive_eq _ _ _ _ _ _ _ _ _ _ _ Hp HiA HiB (eq_refl' _ _ _ _ Ta) Hba Hea).
    Qed.

    Lemma J_side_refl : redTmg phc D (tJ kA kB A B d a b e) (inst1 d a) (inst3 B a b e) kB.
    Proof.
      pose proof J_side_refl_ty as ER. destruct J_side_ne as (R & T1 & _ & _).
      rewrite Ew in R.
      pose proof (ty_subst _ _ _ _ _ _ _ Td Ta) as Tda. rewrite idj_inst1_reflinst in Tda.
      unfold redTmg. splits.
      - eapply reds_trans; [exact R | eapply reds_step; [apply r_Jbeta | apply reds_refl]].
      - exact T1.
      - exact (ty_conv _ _ _ _ _ Tda ER).
      - eapply Typing.eq_trans.
        + exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiB) (eq_refl' _ _ _ _ Td)
                   (eq_refl' _ _ _ _ Ta) Hba Hea).
        + exact (eq_conv _ _ _ _ _ _ (J_beta _ _ _ _ _ _ _ HiA HiB Td Ta) ER).
    Qed.
  End Refl.
End JSide.

Lemma J_body_isty G A kA B kB D s s' : isty G A kA -> isty (Jctx G A kA) B kB -> wf D -> haspred D Pe ->
  VS D s s' G -> isty (Jctx D (subst s A) kA) (subst (ups_n 3 s) B) kB.
Proof.
  intros HA HB Hw Hp V. pose proof (isty_wf _ _ _ HA) as HG.
  pose proof (VSubEq_refl_l _ _ _ _ (VS_e _ _ _ _ HG Hw Hp V)) as Ve.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (idj_up3 _ _ _ _ _ _ _ (proj1 (proj2 fundamental) _ _ _ HA) Hw Hp Ve HiA (tyeq_refl _ _ _ HiA))
    as (Hw3 & Hp3 & W3).
  destruct (proj1 (proj2 fundamental) _ _ _ HB _ _ _ Hw3 Hp3 W3) as [P (X & _)].
  exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

Lemma v_J G A B d a b e kA kB : isty G A kA -> isty (Jctx G A kA) B kB ->
  typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> typ G b A kA ->
  typ G e (tid kA A a b) (kT (lvl kA)) ->
  VT (evar A kA :: G) d (reflinst kA B) kB -> VT G a A kA -> VT G e (tid kA A a b) (kT (lvl kA)) ->
  VT G (tJ kA kB A B d a b e) (inst3 B a b e) kB.
Proof.
  intros HA HB Td Ta Tb Te Vd Va Ve. pose proof (ty_J _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Te) as Tc.
  vstart.
  destruct (VS_typ _ _ _ _ _ _ _ Tc Hw Hp V) as (T1 & T2 & T12 & EqT).
  pose proof (typ_isty_e _ _ _ _ Hp T1) as HiT.
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kB) _ _ _ (le_n _) Hw Hp HiT) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kB) as [HkB|HkB]; [| subst kB; exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12)].
  pose proof (typ_wf _ _ _ _ Ta) as HG.
  pose proof (VS_refl_r _ _ _ _ HG Hw Hp V) as Vr0.
  rewrite idj_inst3, <- idj_inst3g in X0. rewrite idj_inst3, <- idj_inst3g in HiT.
  rewrite !idj_inst3 in EqT. rewrite <- (idj_inst3g s) in EqT. rewrite <- (idj_inst3g s') in EqT.
  cbn [subst] in T1, T2, T12 |- *.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & HiA' & EA).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & _ & Taa & _).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp Vr0) as (Ta2 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp V) as (Tb1 & _ & Tbb & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp Vr0) as (Tb2 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Te Hw Hp V) as (_ & _ & _ & EX). cbn [subst] in EX.
  pose proof (J_body_isty _ _ _ _ _ _ _ _ HA HB Hw Hp V) as HiB1.
  pose proof (J_body_isty _ _ _ _ _ _ _ _ HA HB Hw Hp Vr0) as HiB2.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Td Hw Hp V) as (_ & Td1 & _). rewrite subst_reflinst in Td1.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Td Hw Hp Vr0) as (_ & Td2 & _). rewrite subst_reflinst in Td2.
  (* the scrutinee *)
  pose proof (id_pack0 _ _ _ _ _ Hw Hp HiA Ta1 Tb1) as XI.
  assert (XI' : L (rank (kT (lvl kA))) D (subst s (tid kA A a b)) (kT (lvl kA))
                  (idPack0 D kA (subst s A) (subst s a) (subst s b))) by exact XI.
  pose proof (VT_any _ _ _ _ _ _ _ _ Ve Hw Hp V XI') as Hs.
  unfold idPack0 in Hs. cbn [pTmEq idPackg] in Hs. destruct Hs as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (red1 & red2 & Hc)]].
  pose proof (redTm0_conv _ _ _ _ _ _ red2 EX) as red2'.
  destruct Hc as [[x [y (-> & -> & Hxy & Hax & Hbx & Hay & Hby)]] | [Np Nq]].
  - assert (Hay' : tmeq D (subst s' a) y (subst s' A) kA)
      by (eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Taa | exact Hay] | exact EA]).
    assert (Hby' : tmeq D (subst s' b) y (subst s' A) kA)
      by (eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Tbb | exact Hby] | exact EA]).
    pose proof (J_side_refl _ _ _ _ _ _ _ _ _ _ Hp HiA HiB1 Td1 Ta1 Tb1 red1 x eq_refl Hax Hbx) as RL.
    pose proof (J_side_refl_ty _ _ _ _ _ _ _ _ _ Hp HiA HiB1 Ta1 red1 x eq_refl Hax Hbx) as ER.
    pose proof (J_side_refl _ _ _ _ _ _ _ _ _ _ Hp HiA' HiB2 Td2 Ta2 Tb2 red2' y eq_refl Hay' Hby') as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    pose proof (canon0_L (rank kA) _ _ _ (le_n _) Hw Hp HiA) as XA.
    pose proof (VT_any _ _ _ _ _ _ _ _ Va Hw Hp V XA) as Haa.
    pose proof (VS_ext _ _ _ _ _ _ _ _ _ V XA Haa) as V'.
    destruct (Vd D _ _ Hw Hp V') as [Q (YQ & HQ)].
    rewrite idj_reflinst, <- idj_inst3g in YQ. rewrite !subst_scons in HQ.
    pose proof (L_conv _ _ _ _ _ _ _ _ _ YQ X0 (le_n _) ER HQ) as HQ0.
    exact (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR' HQ0).
  - pose proof (J_side_ne _ _ _ _ _ _ _ _ _ _ Hp HiA HiB1 Td1 Ta1 Tb1 red1) as RL.
    pose proof (J_side_ne _ _ _ _ _ _ _ _ _ _ Hp HiA' HiB2 Td2 Ta2 Tb2 red2') as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ X0 RL RR').
    pose proof RL as (_ & T1' & Tn1 & En1). pose proof RR' as (_ & T2' & Tn2 & En2).
    apply (proj2 (LRgl_reflect _ _ _ _ _ X0)); [exact Tn1 | exact Tn2 | apply ne_J_g; assumption
                                                 | apply ne_J_g; assumption |].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact En1|].
    eapply Typing.eq_trans; [| exact En2].
    eapply eq_conv; [exact T12|]. rewrite idj_inst3, <- idj_inst3g. apply tyeq_refl. exact HiT.
Qed.

(** ** H *)

Lemma ne_H_g ph P k a w : neutral ph w -> neutral ph (tH P k a w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn [whnf]. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

Section HSide.
  Variables (D : ctx) (P : pred) (k : kind) (A a b e w : tm).
  Hypotheses (Hp : haspred D Pe) (HiA : isty D A k) (Ta : typ D a A k) (Tb : typ D b A k)
    (Re : redTmg phc D e w (tid k (topen P k A) (tbox P a) (tbox P b)) (kT (lvl k))).

  Lemma H_side_ne : redTmg phc D (tH P k a e) (tH P k a w) (tid k A a b) (kT (lvl k)).
  Proof.
    destruct Re as (R & Te & Tw & Eew). unfold redTmg. splits.
    - exact (idj_reds_H _ _ _ _ _ _ R).
    - exact (idj_ty_H _ _ _ _ _ _ _ Hp Ta Tb Te).
    - exact (idj_ty_H _ _ _ _ _ _ _ Hp Ta Tb Tw).
    - exact (idj_cong_H _ _ _ _ _ _ _ _ _ Hp Ta Tb (eq_refl' _ _ _ _ Ta) Eew).
  Qed.

  Lemma H_side_refl x : w = trefl k x -> typ D x (topen P k A) k ->
    tmeq D (tbox P a) x (topen P k A) k -> tmeq D (tbox P b) x (topen P k A) k ->
    tmeq D a b A k /\ redTmg phc D (tH P k a e) (trefl k a) (tid k A a b) (kT (lvl k)).
  Proof.
    intros Ew tx Hax Hbx. destruct (idj_H_red _ _ _ _ _ _ _ Hp HiA Ta Tb tx Hax Hbx) as [Eab Eb].
    split; [exact Eab|]. destruct H_side_ne as (R & T1 & _ & E1). rewrite Ew in R, E1.
    assert (Er : tyeq D (tid k A a a) (tid k A a b) (kT (lvl k))).
    { apply tyeq_decode, cong_id; [apply eq_refl'; exact (isty_code_e _ _ _ Hp HiA) | apply eq_refl'; exact Ta | exact Eab]. }
    unfold redTmg. splits.
    - eapply reds_trans; [exact R | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
    - exact T1.
    - exact (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HiA Ta) Er).
    - exact (Typing.eq_trans _ _ _ _ _ _ E1 Eb).
  Qed.
End HSide.

Lemma v_H G P A a b e k : typ G a A k -> typ G b A k ->
  typ G e (tid k (topen P k A) (tbox P a) (tbox P b)) (kT (lvl k)) ->
  typ G (tH P k a e) (tid k A a b) (kT (lvl k)) ->
  VT G a A k -> VT G e (tid k (topen P k A) (tbox P a) (tbox P b)) (kT (lvl k)) ->
  VT G (tH P k a e) (tid k A a b) (kT (lvl k)).
Proof.
  intros Ta Tb Te TH Va Ve. vstart.
  destruct (VS_typ _ _ _ _ _ _ _ TH Hw Hp V) as (T1 & T2 & T12 & EqT).
  pose proof (typ_wf _ _ _ _ Ta) as HG.
  pose proof (VS_refl_r _ _ _ _ HG Hw Hp V) as Vr0.
  cbn [subst] in T1, T2, T12, EqT |- *.
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2s & Taa & EA).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp Vr0) as (Ta2 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp V) as (Tb1 & Tb2s & Tbb & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp Vr0) as (Tb2 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Te Hw Hp V) as (_ & _ & _ & EX). cbn [subst] in EX.
  pose proof (typ_isty_e _ _ _ _ Hp Ta1) as HiA. pose proof (typ_isty_e _ _ _ _ Hp Ta2) as HiA'.
  exists (idPack0 D k (subst s A) (subst s a) (subst s b)). split; [apply id_pack0; assumption|].
  (* the scrutinee *)
  pose proof (idj_open_ty _ P _ _ Hp HiA) as HiO.
  pose proof (id_pack0 _ _ _ _ _ Hw Hp HiO (idj_box_ty _ P _ _ _ Ta1) (idj_box_ty _ P _ _ _ Tb1)) as XI.
  assert (XI' : L (rank (kT (lvl k))) D (subst s (tid k (topen P k A) (tbox P a) (tbox P b))) (kT (lvl k))
                  (idPack0 D k (topen P k (subst s A)) (tbox P (subst s a)) (tbox P (subst s b)))) by exact XI.
  pose proof (VT_any _ _ _ _ _ _ _ _ Ve Hw Hp V XI') as Hs.
  unfold idPack0 in Hs. cbn [pTmEq idPackg] in Hs. destruct Hs as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (red1 & red2 & Hc)]].
  pose proof (redTm0_conv _ _ _ _ _ _ red2 EX) as red2'.
  destruct Hc as [[x [y (-> & -> & Hxy & Hax & Hbx & Hay & Hby)]] | [Np Nq]].
  - pose proof (canon0_L (rank (kT (lvl k))) _ _ _ (rank_lvl k) Hw Hp HiO) as XO.
    destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XO Hxy) as [hx hy].
    pose proof (LRgl_escTm _ _ _ _ _ _ XO hx) as tx. pose proof (LRgl_escTm _ _ _ _ _ _ XO hy) as ty.
    pose proof (cong_box _ P _ _ _ _ (eq_wkr _ P _ _ _ _ Taa)) as Baa.
    pose proof (cong_box _ P _ _ _ _ (eq_wkr _ P _ _ _ _ Tbb)) as Bbb.
    destruct (H_side_refl _ _ _ _ _ _ _ _ Hp HiA Ta1 Tb1 red1 x eq_refl tx Hax Hbx) as [Eab RL].
    assert (Eid : tyeq D (tid k (topen P k (subst s A)) (tbox P (subst s a)) (tbox P (subst s b)))
                    (tid k (topen P k (subst s A)) (tbox P (subst s' a)) (tbox P (subst s' b))) (kT (lvl k)))
      by (apply tyeq_decode, cong_id; [apply eq_refl'; exact (isty_code_e _ _ _ Hp HiO) | exact Baa | exact Bbb]).
    pose proof (redTm0_conv _ _ _ _ _ _ red2 Eid) as red2s.
    assert (Hay' : tmeq D (tbox P (subst s' a)) y (topen P k (subst s A)) k)
      by (eapply Typing.eq_trans; [apply Typing.eq_sym; exact Baa | exact Hay]).
    assert (Hby' : tmeq D (tbox P (subst s' b)) y (topen P k (subst s A)) k)
      by (eapply Typing.eq_trans; [apply Typing.eq_sym; exact Bbb | exact Hby]).
    destruct (H_side_refl _ _ _ _ _ _ _ _ Hp HiA Ta2s Tb2s red2s y eq_refl ty Hay' Hby') as [_ RR].
    assert (Eid2 : tyeq D (tid k (subst s A) (subst s' a) (subst s' b)) (tid k (subst s A) (subst s a) (subst s b))
                     (kT (lvl k)))
      by (apply tyeq_decode, cong_id; [apply eq_refl'; exact (isty_code_e _ _ _ Hp HiA)
                                      | apply Typing.eq_sym; exact Taa | apply Typing.eq_sym; exact Tbb]).
    pose proof (redTm0_conv _ _ _ _ _ _ RR Eid2) as RR'.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ (id_pack0 _ _ _ _ _ Hw Hp HiA Ta1 Tb1) RL RR').
    pose proof (canon0_L (rank (kT (lvl k))) _ _ _ (rank_lvl k) Hw Hp HiA) as XA.
    pose proof (VT_any_l _ _ _ _ _ _ _ _ _ Va Hw Hp V XA (rank_lvl k)) as Haa.
    pose proof (Typing.eq_sym _ _ _ _ _ Eab) as Eba.
    exact (refl_rel0 _ _ _ _ _ _ _ Hw Hp HiA Ta1 Tb1 Haa (eq_refl' _ _ _ _ Ta1) Eba Taa (Typing.eq_trans _ _ _ _ _ _ Eba Taa)).
  - pose proof (H_side_ne _ _ _ _ _ _ _ _ Hp Ta1 Tb1 red1) as RL.
    pose proof (H_side_ne _ _ _ _ _ _ _ _ Hp Ta2 Tb2 red2') as RR.
    pose proof (redTm0_conv _ _ _ _ _ _ RR (tyeq_sym _ _ _ _ EqT)) as RR'.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ (id_pack0 _ _ _ _ _ Hw Hp HiA Ta1 Tb1) RL RR').
    pose proof RL as (_ & _ & Tn1 & En1). pose proof RR' as (_ & _ & Tn2 & En2).
    apply (proj2 (LRgl_reflect _ _ _ _ _ (id_pack0 _ _ _ _ _ Hw Hp HiA Ta1 Tb1)));
      [exact Tn1 | exact Tn2 | apply ne_H_g; assumption | apply ne_H_g; assumption |].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact En1|].
    eapply Typing.eq_trans; [exact T12 | exact En2].
Qed.
