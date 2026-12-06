(** * Fundamental lemma, layer e: [coe].

    At [¶ₑ] (hence [¶]) every [coe] reduces to its argument, and the
    family is constant on reducible arguments ([Cst_fam]), so
    [coe e v : P(y)] is reducible as [v : P(x)]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8 NFund9 NFund10.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Conversion of the last context entry *)

Lemma VSubEq_ctxconv G A A' k D s s' : VTyEq G A A' k -> wf D -> haspred D Pe ->
  VSubEq D s s' (evar A' k :: G) -> VSubEq D s s' (evar A k :: G).
Proof.
  intros VAA' Hw Hp [V0 (P & P' & X & X' & E & H)]. split; [exact V0|].
  pose proof (VTyEq_VTy _ _ _ _ VAA') as VA.
  destruct (VA D _ _ Hw Hp V0) as [Q (Y & EY)].
  destruct (VA D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V0)) as [Q' (Y' & _)].
  destruct (VAA' D _ _ Hw Hp (VSubEq_refl_l _ _ _ _ V0)) as [Q1 [Q2 (Y1 & Y2 & E12)]].
  exists Q, Q'. split; [exact Y|]. split; [exact Y'|]. split; [exact EY|].
  apply (PE_tmeq2 _ _ _ _ (LRl_conv _ _ _ _ _ _ _ Y X (pEq_irr _ _ _ _ _ _ _ Y1 Y E12))). exact H.
Qed.

Lemma f_ctxconv_ty G A A' kA B k : VTy (evar A kA :: G) B k -> VTyEq G A A' kA -> VTy (evar A' kA :: G) B k.
Proof. intros VB VAA'. vstart. exact (VB D s s' Hw Hp (VSubEq_ctxconv _ _ _ _ _ _ _ VAA' Hw Hp V)). Qed.

Lemma f_ctxconv_tm G A A' kA t B k : VTm (evar A kA :: G) t B k -> VTyEq G A A' kA -> VTm (evar A' kA :: G) t B k.
Proof. intros VB VAA'. vstart. exact (VB D s s' Hw Hp (VSubEq_ctxconv _ _ _ _ _ _ _ VAA' Hw Hp V)). Qed.

Lemma f_ctxconv_eq G A A' kA t u B k : VTmEq (evar A kA :: G) t u B k -> VTyEq G A A' kA ->
  VTmEq (evar A' kA :: G) t u B k.
Proof. intros VB VAA'. vstart. exact (VB D s s' Hw Hp (VSubEq_ctxconv _ _ _ _ _ _ _ VAA' Hw Hp V)). Qed.

Lemma f_ctxconv_tyeq G A A' kA B B' k : VTyEq (evar A kA :: G) B B' k -> VTyEq G A A' kA ->
  VTyEq (evar A' kA :: G) B B' k.
Proof. intros VB VAA'. vstart. exact (VB D s s' Hw Hp (VSubEq_ctxconv _ _ _ _ _ _ _ VAA' Hw Hp V)). Qed.

(** ** Substitution of equal arguments *)

Lemma f_tyeq_subst2 G A kA B B' k a a' : VTyEq (evar A kA :: G) B B' k -> VTmEq G a a' A kA ->
  VTyEq G (inst1 B a) (inst1 B' a') k.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'.
  destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTmEq_refl_r _ _ _ _ _ Va D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P' (X' & _ & _)].
  destruct (VB D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X X' E H)) as [Q1 [Q2 (Y1 & _ & E1)]].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VTmEq_refl_r _ _ _ _ _ Va D s s Hw Hp Vl) as [P2 (X2 & E2 & H2)].
  destruct (VTyEq_VTy_r _ _ _ _ VB D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ Vl X2 X2 E2 H2)) as [Q3 (Y3 & _)].
  exists Q1, Q3. splits; assumption.
Qed.

(** ** The constancy premise at two arguments *)

Lemma f_cst_inst G A P x y kA k : VTy G A kA -> VCst G A P kA k -> VTm G x A kA -> VTm G y A kA ->
  VTy (evar A kA :: G) P k -> VTyEq G (inst1 P x) (inst1 P y) k.
Proof.
  intros VA VC Vx Vy VP.
  pose proof (f_isty_subst _ _ _ _ _ _ VP Vx) as VPx. pose proof (f_isty_subst _ _ _ _ _ _ VP Vy) as VPy.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VPx D s s Hw Hp Vl) as [P1 (X1 & _)].
  destruct (VPy D s s' Hw Hp V) as [Q (Y & EY)].
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA (VTm_in _ _ _ _ _ _ _ _ _ _ Vx Hw Hp Vl (le_n _) XA)) as [hx _].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA (VTm_in _ _ _ _ _ _ _ _ _ _ Vy Hw Hp Vl (le_n _) XA)) as [hy _].
  pose proof (wren_id _ Hw) as wid.
  assert (XA0 : LRl (rank kA) D (ren (fun n => n) (subst s A)) kA PA) by (rewrite ren_id; exact XA).
  destruct (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp Vl D _ wid _ _ PA XA0 hx hy) as [Q0 (Y0 & E0)].
  rewrite ren_upr_id in Y0, E0. rewrite <- !subst_inst1 in Y0, E0.
  exists P1, Q. split; [exact X1|]. split; [exact Y|].
  pose proof (pEq_irr _ _ _ _ _ _ _ Y0 X1 E0) as E1.
  exact (PE_eq2 _ _ _ (LRl_conv _ _ _ _ _ _ _ X1 Y E1) EY).
Qed.

(** ** [coe] reduces to its argument *)

Lemma f_coe_irr G A P x y e v kA k : VTy G A kA -> VTy (evar A kA :: G) P k -> VCst G A P kA k ->
  VTm G x A kA -> VTm G y A kA -> VTm G e (tid kA A x y) (kT (lvl kA)) -> VTm G v (inst1 P x) k ->
  VTmEq G (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros VA VP VC Vx Vy Ve Vv.
  pose proof (f_cst_inst _ _ _ _ _ _ _ VA VC Vx Vy VP) as VPxy.
  pose proof (f_eq_conv _ _ _ _ _ _ Vv VPxy) as Vv'.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (Vv' D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vx Hw Hp Vl) as (Tx & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vy Hw Hp Vl) as (Ty & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp Vl) as (Te & _). cbn [subst] in Te.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vv Hw Hp Vl) as (Tv & _). rewrite subst_inst1 in Tv.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vv' Hw Hp Vl) as (Tv' & _).
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VP _ _ _ Hw1 Hp1 W) as [PP (XP & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XP))) as HiP.
  pose proof (tyeq_phase_sharp _ _ _ _ _ (VCst_esc _ _ _ _ _ _ _ VA VC Hw Hp Vl)) as Cs.
  pose proof (ty_coe _ _ _ _ _ _ _ _ _ HiA HiP Cs Tx Ty Te Tv) as TC.
  pose proof (coe_irr_adm _ _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiP Cs Tx Ty Te Tv) as EC.
  rewrite <- subst_inst1 in TC, EC.
  assert (R : redTm D (subst s (tcoe kA k A P x y e v)) (subst s v) (subst s (inst1 P y)) k).
  { cbn [subst]. repeat split; [apply reds_one, r_coe, holds_e | exact TC | exact Tv' | exact EC]. }
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 H0) as [hv _].
  destruct (LRl_antired _ _ _ _ _ X0 _ _ R hv) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_coe G A P x y e v kA k : VTy G A kA -> VTy (evar A kA :: G) P k -> VCst G A P kA k ->
  VTm G x A kA -> VTm G y A kA -> VTm G e (tid kA A x y) (kT (lvl kA)) -> VTm G v (inst1 P x) k ->
  VTm G (tcoe kA k A P x y e v) (inst1 P y) k.
Proof.
  intros VA VP VC Vx Vy Ve Vv. pose proof (f_coe_irr _ _ _ _ _ _ _ _ _ VA VP VC Vx Vy Ve Vv) as H.
  exact (f_eq_trans _ _ _ _ _ _ H (f_eq_sym _ _ _ _ _ H)).
Qed.

Lemma f_cong_coe G A A' P P' x x' y y' e e' v v' kA k :
  VTyEq G A A' kA -> VTyEq (evar A kA :: G) P P' k -> VCst G A P kA k -> VCst G A' P' kA k ->
  VTmEq G x x' A kA -> VTmEq G y y' A kA -> VTmEq G e e' (tid kA A x y) (kT (lvl kA)) ->
  VTmEq G v v' (inst1 P x) k ->
  VTmEq G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k.
Proof.
  intros VAA VPP VC VC' Vx Vy Ve Vv.
  pose proof (VTyEq_VTy _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_VTy _ _ _ _ VPP) as VP.
  pose proof (f_ctxconv_ty _ _ _ _ _ _ (VTyEq_VTy_r _ _ _ _ VPP) VAA) as VP'.
  pose proof (VTmEq_refl_l _ _ _ _ _ Vx) as Vx1. pose proof (VTmEq_refl_l _ _ _ _ _ Vy) as Vy1.
  pose proof (f_coe_irr _ _ _ _ _ _ _ _ _ VA VP VC Vx1 Vy1 (VTmEq_refl_l _ _ _ _ _ Ve)
                (VTmEq_refl_l _ _ _ _ _ Vv)) as E1.
  pose proof (f_eq_conv _ _ _ _ _ _ Vv (f_cst_inst _ _ _ _ _ _ _ VA VC Vx1 Vy1 VP)) as E2.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vx) VAA) as Vx2.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vy) VAA) as Vy2.
  pose proof (f_tyeq_decode _ _ _ _ (f_cong_id _ _ _ _ _ _ _ _ (VTyEq_code _ _ _ _ VAA) Vx Vy)) as VId.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Ve) VId) as Ve2.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vv) (f_tyeq_subst2 _ _ _ _ _ _ _ _ VPP Vx)) as Vv2.
  pose proof (f_coe_irr _ _ _ _ _ _ _ _ _ VA' VP' VC' Vx2 Vy2 Ve2 Vv2) as E3.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_eq_sym _ _ _ _ _ E3) (f_tyeq_sym _ _ _ _ (f_tyeq_subst2 _ _ _ _ _ _ _ _ VPP Vy))) as E3'.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ E2 E3')).
Qed.
