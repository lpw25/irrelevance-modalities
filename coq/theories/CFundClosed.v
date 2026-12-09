(** * Layer C, fundamental lemma: the closed modality [●].

    [●A] is a proposition, so its elements are related at every
    [¶]-world. Its eliminator [letbox] reduces there to its body at the
    error point of [A]; the irrelevance premise of the body relates that
    point to any other, which gives [●]-β. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST CFundFall.

(** ** The type and the code [●A] *)

Lemma f_cong_closedC G A A' k : VTmEqC G A A' (tsort k) (usort k) ->
  VTmEqC G (tclosed k A) (tclosed k A') (tsort kP) (usort kP).
Proof.
  intros VA. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp V) as (TA & TA' & EAs & NA & _).
  pose proof (ty_closedform _ _ _ TA) as T1. pose proof (ty_closedform _ _ _ TA') as T2.
  split; [exact T1|]. split; [exact T2|]. split; [exact (cong_closed _ _ _ _ EAs)|]. split.
  - apply nfK2_whnf_code; [exact T1 | exact T2|]. intros E r w. cbn [ren].
    destruct (NA E r w) as (v & n1 & n2). cbn [ren] in n1, n2.
    exists (tclosed k v). split; apply nfcC_closed; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
  - intros E r w. exists tstar.
    split; apply nfT_prop; [exact (ren_isty _ _ _ _ _ (decode _ _ _ T1) w) | exact (ren_isty _ _ _ _ _ (decode _ _ _ T2) w)].
Qed.

Lemma f_closedformC G A k : VTmC G A (tsort k) (usort k) -> VTmC G (tclosed k A) (tsort kP) (usort kP).
Proof. exact (f_cong_closedC G A A k). Qed.

(** ** [letbox] *)

Lemma inst1_boxinst B a : inst1 (boxinst B) a = inst1 B (tcbox a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** The motive at a scrutinee and at the box of any point, at a [¶]-world. *)
Lemma closed_inst_tyeq D A B a x k kC : haspred D -> isty (evar (tclosed k A) kP :: D) B kC ->
  typ D a (tclosed k A) kP -> typ D x A k -> tyeq D (inst1 B a) (inst1 (boxinst B) x) kC.
Proof.
  intros Hp HB Ta Tx. rewrite inst1_boxinst. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HC].
  pose proof (ty_cbox _ _ _ _ Tx) as Tbx.
  exact (inst_cong _ _ _ _ _ _ _ HC HB Ta Tbx (prop_irr _ _ _ _ Hp HC Ta Tbx)).
Qed.

Lemma letbox_redC D A B a b k kC : haspred D -> isty D A k -> typ D a (tclosed k A) kP ->
  isty (evar (tclosed k A) kP :: D) B kC -> typ (evar A k :: D) b (boxinst B) kC ->
  tmeq (cctx D A k) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  redTmC D (tletbox k kC A B a b) (inst1 b (errt k A)) (inst1 B a) kC.
Proof.
  intros Hp HA Ta HB Tb Ib. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_letbox_st; reflexivity|].
  exact (letbox_st _ _ _ _ _ _ _ Hp HA Ta HB Tb Ib).
Qed.

(** The premises of [letbox] at a world. *)
Lemma letbox_at G A B B' b b' k kC D s s' : isty G A k -> tyeq (evar (tclosed k A) kP :: G) B B' kC ->
  tmeq (evar A k :: G) b b' (boxinst B) kC -> tmeq (cctx G A k) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  wf D -> haspred D -> VSubC D s s' G ->
  isty D (subst s A) k /\ isty (evar (tclosed k (subst s A)) kP :: D) (subst (ups s) B) kC /\
  typ (evar (subst s A) k :: D) (subst (ups s) b) (boxinst (subst (ups s) B)) kC /\
  tmeq (cctx D (subst s A) k) (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (boxinst (subst (ups s) B))) kC.
Proof.
  intros HA EB Eb Ib Hw Hp V.
  pose proof (decode _ _ _ (ty_closedform _ _ _ (isty_code _ _ _ HA))) as HC.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  pose proof (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HC Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ EB
                (VSubC_up _ _ _ _ _ _ HC Hw Hp V)) as EBs.
  pose proof (subst_tmeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ _ Eb
                (VSubC_up _ _ _ _ _ _ HA Hw Hp V)) as Ebs.
  pose proof (irr_at _ _ _ _ _ _ _ _ _ HA Ib Hw Hp V) as Ibs.
  rewrite subst_boxinst in Ebs, Ibs.
  split; [exact HAs|]. split; [exact (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) EBs))|].
  split; [exact (proj1 (c_tmeq_typ _ _ _ _ _ (hp_var _ _ _ Hp) Ebs)) | exact Ibs].
Qed.

Lemma f_cong_letboxC G A A' B B' a a' b b' k kC :
  tmeq G (tletbox k kC A B a b) (tletbox k kC A' B' a' b') (inst1 B a) kC ->
  tyeq G A A' k -> tyeq (evar (tclosed k A) kP :: G) B B' kC -> tmeq G a a' (tclosed k A) kP ->
  tmeq (evar A k :: G) b b' (boxinst B) kC -> tmeq (cctx G A k) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  VTyEqC G A A' k -> VTmEqC (evar A k :: G) b b' (boxinst B) kC ->
  VTmEqC G (tletbox k kC A B a b) (tletbox k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros E0 EA EB Ea Eb Ib VA Vb. pose proof (cctx_isty _ _ _ (tmeq_wf _ _ _ _ _ Ib)) as HA.
  pose proof (f_errtC _ _ _ _ VA EA) as Ve.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            redTmC D (subst s (tletbox k kC A B a b)) (subst s (inst1 b (errt k A))) (subst s (inst1 B a)) kC /\
            tyeq D (subst s (inst1 B a)) (subst s (inst1 (boxinst B) (errt k A))) kC).
  { intros D s s' Hw Hp V.
    destruct (letbox_at _ _ _ _ _ _ _ _ _ _ _ HA EB Eb Ib Hw Hp V) as (HAs & HBs & Tbs & Ibs).
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ea (VSubC_refl_l _ _ _ _ V)))) as Tas.
    cbn [subst] in Tas. rewrite !subst_inst1, subst_boxinst. cbn [subst]. split.
    - exact (letbox_redC _ _ _ _ _ _ _ Hp HAs Tas HBs Tbs Ibs).
    - exact (closed_inst_tyeq _ _ _ _ _ _ _ Hp HBs Tas (errt_typ_c _ _ _ Hp HAs)). }
  apply (VTmEqC_red2 _ _ (inst1 b (errt k A)) _ (inst1 b' (errt k A'))).
  - intros D s s' Hw Hp V. exact (proj1 (W D s s' Hw Hp V)).
  - intros D s s' Hw Hp V. destruct (W D s s' Hw Hp V) as [(_ & _ & _ & R) EB'].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E0 (VSubC_refl_l _ _ _ _ V)) as E0s.
    destruct (Ve D s s Hw Hp (VSubC_refl_l _ _ _ _ V)) as [PA (XA & EPA & He)].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Eb (VSubC_ext _ _ _ _ _ _ _ _ _ (VSubC_refl_l _ _ _ _ V) XA EPA He)) as Ebs.
    rewrite <- !subst_inst1' in Ebs.
    apply (redTmC_of_eq _ _ _ _ _ Hp); [rewrite subst_inst1; cbn [subst]; apply reds_one, r_letbox_st; reflexivity|].
    exact (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ E0s)
             (Typing.eq_trans _ _ _ _ _ _ R (eq_conv _ _ _ _ _ _ Ebs (tyeq_sym _ _ _ _ EB')))).
  - apply (VTmEqC_conv_at _ _ _ _ _ _ (f_eq_subst2C _ _ _ _ _ _ _ _ _ Vb Ve)). intros D s s' Hw Hp V _ _.
    split; [exact (proj2 (W D s s' Hw Hp V)) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.

Lemma f_letboxC G A B a b k kC : typ G (tletbox k kC A B a b) (inst1 B a) kC -> isty G A k ->
  typ G a (tclosed k A) kP -> isty (evar (tclosed k A) kP :: G) B kC -> typ (evar A k :: G) b (boxinst B) kC ->
  tmeq (cctx G A k) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  VTyC G A k -> VTmC (evar A k :: G) b (boxinst B) kC -> VTmC G (tletbox k kC A B a b) (inst1 B a) kC.
Proof.
  intros T HA Ta HB Tb Ib VA Vb.
  exact (f_cong_letboxC _ _ _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ T) (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB)
           (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Ib VA Vb).
Qed.

Lemma f_closed_betaC G A B a b k kC :
  tmeq G (tletbox k kC A B (tcbox a) b) (inst1 b a) (inst1 B (tcbox a)) kC ->
  isty (evar (tclosed k A) kP :: G) B kC -> typ (evar A k :: G) b (boxinst B) kC ->
  tmeq (cctx G A k) (wk b) (ren (upr S) b) (wk (boxinst B)) kC -> typ G a A k ->
  VTyC G A k -> VIrrC G A b (boxinst B) k kC -> VTmC G a A k ->
  VTmEqC G (tletbox k kC A B (tcbox a) b) (inst1 b a) (inst1 B (tcbox a)) kC.
Proof.
  intros E0 HB Tb Ib Ta VA VI Va. pose proof (cctx_isty _ _ _ (tmeq_wf _ _ _ _ _ Ib)) as HA.
  pose proof (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA)) as Ve.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            redTmC D (subst s (tletbox k kC A B (tcbox a) b)) (subst s (inst1 b (errt k A))) (subst s (inst1 B (tcbox a))) kC /\
            tyeq D (subst s (inst1 B (tcbox a))) (subst s (inst1 (boxinst B) (errt k A))) kC).
  { intros D s s' Hw Hp V.
    destruct (letbox_at _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Tb) Ib Hw Hp V)
      as (HAs & HBs & Tbs & Ibs).
    pose proof (ty_cbox _ _ _ _ (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta V))) as Tas.
    rewrite !subst_inst1, subst_boxinst. cbn [subst]. split.
    - exact (letbox_redC _ _ _ _ _ _ _ Hp HAs Tas HBs Tbs Ibs).
    - exact (closed_inst_tyeq _ _ _ _ _ _ _ Hp HBs Tas (errt_typ_c _ _ _ Hp HAs)). }
  apply (VTmEqC_red_l _ _ (inst1 b (errt k A))); [intros D s s' Hw Hp V; exact (proj1 (W D s s' Hw Hp V))|].
  apply (VTmEqC_conv_at _ _ _ _ _ _ (VIrrC_inst _ _ _ _ _ _ _ _ VI Ve Va)). intros D s s' Hw Hp V _ _.
  split; [exact (proj2 (W D s s' Hw Hp V)) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.
