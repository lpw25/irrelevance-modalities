(** * Phase c, fundamental lemma: [coe].

    At phase c every [coe] reduces to its argument, and the family is
    constant under [¶], so [coe e v : P(y)] is related as [v : P(x)]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFundMain MLReProps MLReWk MComplete NNfE NNfERen
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundFall CFundSum CFundId.

(** The context of constancy premises. *)
Definition cst_ctx (G : ctx) (A : tm) (kA : kind) : ctx :=
  erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G.

Lemma cst_ctx_isty G A kA B C k : tyeq (cst_ctx G A kA) B C k -> isty G A kA.
Proof.
  intros H. pose proof (tyeq_wf _ _ _ _ H) as Hw. unfold cst_ctx in Hw.
  exact (proj2 (wf_inv_var _ _ _ (proj1 (wf_inv_var _ _ _ (wf_inv_lock _ _ (wf_inv_restr _ _ Hw)))))).
Qed.

(** The constancy premise at a world. *)
Lemma cst_at G A B kA k D s : isty G A kA ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  wf D -> haspred D Pc -> VSubEqC D s s G ->
  tyeq (cst_ctx D (subst s A) kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros HA Hc Hw Hp V. unfold cst_ctx. apply tyeq_phase_sharp.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA _].
  exact (fall_cst_at _ _ _ _ _ _ _ _ HA (tyeq_phase_unsharp _ _ _ _ _ Hc) Hw Hp V HiA (tyeq_refl _ _ _ HiA)).
Qed.

(** [coe] reduces at a world. *)
Lemma coe_red D A P x y e v kA k : haspred D Pc ->
  isty D A kA -> isty (evar A kA :: D) P k -> tyeq (cst_ctx D A kA) (wk P) (ren (upr S) P) k ->
  typ D x A kA -> typ D y A kA -> typ D e (tid kA A x y) (kT (lvl kA)) -> typ D v (inst1 P x) k ->
  tyeq D (inst1 P x) (inst1 P y) k /\ redTmC D (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros Hp HA HP Hc Tx Ty Te Tv. unfold cst_ctx in Hc.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Hc) Tx Ty) as Exy.
  split; [exact Exy|]. split; [apply reds_one, r_coe; reflexivity|].
  split; [exact (ty_coe _ _ _ _ _ _ _ _ _ HA HP Hc Tx Ty Te Tv)|].
  split; [exact (ty_conv _ _ _ _ _ Tv Exy)|].
  exact (coe_irr_adm _ _ _ _ _ _ _ _ _ Hp HA HP Hc Tx Ty Te Tv).
Qed.

(** The data of a [coe] at a world. *)
Lemma coe_at G A P x y e v kA k D s : ~ haspred G Pe -> isty G A kA -> isty (evar A kA :: G) P k ->
  tyeq (cst_ctx G A kA) (wk P) (ren (upr S) P) k ->
  VTmC G x A kA -> VTmC G y A kA -> VTmC G e (tid kA A x y) (kT (lvl kA)) -> VTmC G v (inst1 P x) k ->
  wf D -> haspred D Pc -> VSubEqC D s s G ->
  tyeq D (subst s (inst1 P x)) (subst s (inst1 P y)) k /\
  redTmC D (subst s (tcoe kA k A P x y e v)) (subst s v) (subst s (inst1 P y)) k.
Proof.
  intros Hn HA HP Hc Vx Vy Ve Vv Hw Hp V.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA _].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw0.
  destruct (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HP W0) as [HiP _].
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp V) as Cs.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx Hn Hw Hp V) as Tx.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vy Hn Hw Hp V) as Ty.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hn Hw Hp V) as Te. cbn [subst] in Te.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vv Hn Hw Hp V) as Tv. rewrite subst_inst1 in Tv.
  rewrite !subst_inst1. cbn [subst].
  exact (coe_red _ _ _ _ _ _ _ _ _ Hp HiA HiP Cs Tx Ty Te Tv).
Qed.

(** ** [coe-Irr] *)

Lemma f_coe_irrC G A P x y e v kA k : isty G A kA -> isty (evar A kA :: G) P k ->
  tyeq (cst_ctx G A kA) (wk P) (ren (upr S) P) k ->
  VTmC G x A kA -> VTmC G y A kA -> VTmC G e (tid kA A x y) (kT (lvl kA)) -> VTmC G v (inst1 P x) k ->
  VTmEqC G (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros HA HP Hc Vx Vy Ve Vv. vstartC.
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  destruct (coe_at _ _ _ _ _ _ _ _ _ _ _ Hn HA HP Hc Vx Vy Ve Vv Hw Hp Vl) as [Exy R].
  destruct (coe_at _ _ _ _ _ _ _ _ _ _ _ Hn HA HP Hc Vx Vy Ve Vv Hw Hp Vr) as [Exy' _].
  destruct (Vv Hn D s s' Hw Hp V) as [Pv (Xv & Ev & Hv)].
  pose proof (LRC_pEq _ _ _ _ _ Xv Ev) as Ev'.
  destruct (packability _ _ _ Hp (proj2 (c_tyeq_isty _ _ _ _ Hp Exy))) as [P0 X0].
  exists P0. split; [exact X0|]. split.
  - apply (LRC_pEq_complete _ _ _ _ X0).
    exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ Exy) (tyeq_trans _ _ _ _ _ Ev' Exy')).
  - pose proof (LRC_conv _ _ _ _ _ _ Xv X0 (LRC_pEq_complete _ _ _ _ Xv _ Exy)) as PE.
    pose proof (PE_tmeq1 _ _ _ _ PE Hv) as Hv0.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hv0) as [h _].
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 (proj2 (LRC_anti _ _ _ _ X0 _ _ R h)) Hv0).
Qed.

Lemma f_coeC G A P x y e v kA k : isty G A kA -> isty (evar A kA :: G) P k ->
  tyeq (cst_ctx G A kA) (wk P) (ren (upr S) P) k ->
  VTmC G x A kA -> VTmC G y A kA -> VTmC G e (tid kA A x y) (kT (lvl kA)) -> VTmC G v (inst1 P x) k ->
  VTmC G (tcoe kA k A P x y e v) (inst1 P y) k.
Proof.
  intros HA HP Hc Vx Vy Ve Vv. pose proof (f_coe_irrC _ _ _ _ _ _ _ _ _ HA HP Hc Vx Vy Ve Vv) as H.
  exact (VTmEqC_trans _ _ _ _ _ _ H (VTmEqC_sym _ _ _ _ _ H)).
Qed.

(** ** Congruence *)

Lemma f_cong_coeC G A A' P P' x x' y y' e e' v v' kA k :
  tyeq G A A' kA -> tyeq (evar A kA :: G) P P' k ->
  tyeq (cst_ctx G A kA) (wk P) (ren (upr S) P) k -> tyeq (cst_ctx G A' kA) (wk P') (ren (upr S) P') k ->
  VTmEqC G x x' A kA -> VTmEqC G y y' A kA -> VTmEqC G e e' (tid kA A x y) (kT (lvl kA)) ->
  VTmEqC G v v' (inst1 P x) k ->
  VTmEqC G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k.
Proof.
  intros EA EP Hc Hc' Vx Vy Ve Vv.
  pose proof (cst_ctx_isty _ _ _ _ _ _ Hc) as HA. pose proof (cst_ctx_isty _ _ _ _ _ _ Hc') as HA'.
  vstartC.
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  (* the left side *)
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EAs].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw0.
  pose proof (hp_var (subst s A) kA _ _ Hp) as Hp0.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ EP W0) as EPs.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ (tyeq_l _ _ _ _ EP) W0) as EPs1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp Vl) as W1.
  pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp0 (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ (tyeq_l _ _ _ _ EP) W1))) as HiP.
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vl) as Cs.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Vx) as Vx1. pose proof (VTmEqC_refl_l _ _ _ _ _ Vy) as Vy1.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Ve) as Ve1. pose proof (VTmEqC_refl_l _ _ _ _ _ Vv) as Vv1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx1 Hn Hw Hp Vl) as Tx.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vy1 Hn Hw Hp Vl) as Ty.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve1 Hn Hw Hp Vl) as Te. cbn [subst] in Te.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vv1 Hn Hw Hp Vl) as Tv. rewrite subst_inst1 in Tv.
  destruct (coe_red _ _ _ _ _ _ _ _ _ Hp HiA HiP Cs Tx Ty Te Tv) as [Exy R].
  (* the right side *)
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA Vr) as EA2.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA' Vr) as [HiA' _].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp Vr) as W2. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp Vr) as Hw2.
  pose proof (subst_tyeq_c _ _ _ Hw2 (hp_var _ _ _ _ Hp) _ _ _ _ EP W2) as EP2.
  pose proof (sum_ctx_isty _ _ _ _ _ _ Hw HiA' (tyeq_sym _ _ _ _ EA2)
                (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EP2))) as HiP'.
  pose proof (cst_at _ _ _ _ _ _ _ HA' Hc' Hw Hp Vr) as Cs'.
  pose proof (VTmEqC_refl_r _ _ _ _ _ Vx) as Vx2. pose proof (VTmEqC_refl_r _ _ _ _ _ Vy) as Vy2.
  pose proof (VTmEqC_refl_r _ _ _ _ _ Ve) as Ve2. pose proof (VTmEqC_refl_r _ _ _ _ _ Vv) as Vv2.
  pose proof (ty_conv _ _ _ _ _ (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx2 Hn Hw Hp Vr) EA2) as Tx'.
  pose proof (ty_conv _ _ _ _ _ (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vy2 Hn Hw Hp Vr) EA2) as Ty'.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vx Hn Hw Hp Vr) as Exx'.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vy Hn Hw Hp Vr) as Eyy'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve2 Hn Hw Hp Vr) as Te'. cbn [subst] in Te'.
  pose proof (ty_conv _ _ _ _ _ Te' (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw EA2 (e_tmeq _ _ _ _ _ Exx') (e_tmeq _ _ _ _ _ Eyy'))) as Te''.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vv2 Hn Hw Hp Vr) as Tv'. rewrite subst_inst1 in Tv'.
  pose proof (ty_conv _ _ _ _ _ Tv' (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EP2 (e_tmeq _ _ _ _ _ Exx'))) as Tv''.
  destruct (coe_red _ _ _ _ _ _ _ _ _ Hp HiA' HiP' Cs' Tx' Ty' Te'' Tv'') as [_ R'].
  (* the types *)
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vy Hn Hw Hp V) as Eyy.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vy1 Hn Hw Hp V) as Eyy1.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EPs (e_tmeq _ _ _ _ _ Eyy)) as ET.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EPs1 (e_tmeq _ _ _ _ _ Eyy1)) as ET1.
  rewrite !subst_inst1. cbn [subst].
  destruct (packability _ _ _ Hp (proj2 (c_tyeq_isty _ _ _ _ Hp Exy))) as [P0 X0].
  exists P0. split; [exact X0|]. split; [exact (LRC_pEq_complete _ _ _ _ X0 _ ET1)|].
  destruct (Vv Hn D s s' Hw Hp V) as [Pv (Xv & _ & Hv)]. rewrite subst_inst1 in Xv.
  pose proof (LRC_conv _ _ _ _ _ _ Xv X0 (LRC_pEq_complete _ _ _ _ Xv _ Exy)) as PE.
  pose proof (PE_tmeq1 _ _ _ _ PE Hv) as Hv0.
  destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hv0) as [h1 h2].
  pose proof (redTmC_conv _ _ _ _ _ _ R' (tyeq_sym _ _ _ _ ET)) as R2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X0 (proj2 (LRC_anti _ _ _ _ X0 _ _ R h1))
           (LRC_tmtrans _ _ _ _ _ _ _ X0 Hv0 (LRC_tmsym _ _ _ _ _ _ X0 (proj2 (LRC_anti _ _ _ _ X0 _ _ R2 h2))))).
Qed.
