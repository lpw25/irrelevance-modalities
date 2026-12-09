(** * Layer C, fundamental lemma: the eliminator of [♭].

    At a [¶]-world [♭A] has the shape of [A], [let ♭u = M in N] reduces
    to [N[M/u]], and the crisp variable [u] is substituted by an element
    of [A]: the [♭]-lock is transparent there. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST CFundFall.

(** Crisp substitution of related elements of [A], at the [¶]-worlds. *)
Lemma f_eq_csubst2C G A k t u B k' a a' : VTmEqC (ecrisp A k :: G) t u B k' -> VTmEqC G a a' A k ->
  VTmEqC G (inst1 t a) (inst1 u a') (inst1 B a) k'.
Proof.
  intros Vt Va. vstartC. rewrite !subst_inst1'.
  destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (Vt D _ _ Hw Hp (VSubC_cext _ _ _ _ _ _ _ _ _ V X E H)) as [Q (Y & _ & HY)].
  destruct (VTmEqC_refl_l _ _ _ _ _ Va D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  destruct (Vt D _ _ Hw Hp (VSubC_cext _ _ _ _ _ _ _ _ _ V X0 E0 H0)) as [Q' (Y' & EY' & _)].
  exists Q'. split; [exact Y'|]. split; [exact EY'|]. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Y _ Y') HY).
Qed.

(** [C[♭M] ≡ C[M]] at a [¶]-world. *)
Lemma flat_inst_tyeq D A C M k kC : haspred D -> isty (elock Mflat :: D) A k ->
  isty (evar (tflat k A) k :: D) C kC -> typ D M (tflat k A) k -> tyeq D (inst1 C (tfint M)) (inst1 C M) kC.
Proof.
  intros Hp HA HC TM. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (typ_flat_in_phase _ _ _ _ Hp (ty_conv _ _ _ _ _ TM (st_flat_ty _ _ _ Hp (isty_flat_out _ _ _ HA)))) as TMf.
  pose proof (st_fint_gen _ _ _ _ Hp HA TMf) as E.
  exact (inst_cong _ _ _ _ _ _ _ HF HC (ty_fint _ _ _ _ HA TMf) TM E).
Qed.

Lemma flet_redC D A C M N k kC : haspred D -> isty (elock Mflat :: D) A k ->
  isty (evar (tflat k A) k :: D) C kC -> typ D M (tflat k A) k -> typ (ecrisp A k :: D) N (flatinst C) kC ->
  redTmC D (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC TM TN. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_flet_st; reflexivity|].
  exact (flet_st _ _ _ _ _ _ _ Hp HA HC TM TN).
Qed.

(** The premises of [let ♭] at a world. *)
Lemma flet_at G A C C' N N' k kC D s s' : isty (elock Mflat :: G) A k ->
  tyeq (evar (tflat k A) k :: G) C C' kC -> tmeq (ecrisp A k :: G) N N' (flatinst C) kC ->
  wf D -> haspred D -> VSubC D s s' G ->
  isty (elock Mflat :: D) (subst s A) k /\ isty (evar (tflat k (subst s A)) k :: D) (subst (ups s) C) kC /\
  typ (ecrisp (subst s A) k :: D) (subst (ups s) N) (flatinst (subst (ups s) C)) kC.
Proof.
  intros HA EC EN Hw Hp V. pose proof (isty_flat_c _ _ _ HA) as HF.
  split; [exact (isty_flat_in _ _ _ Hp (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA (VSubC_lock Mflat _ _ _ _ V))))|].
  pose proof (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HF Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ EC
                (VSubC_up _ _ _ _ _ _ HF Hw Hp V)) as ECs.
  split; [exact (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) ECs))|].
  pose proof (subst_tmeq_c _ _ _ (wf_cextC _ _ _ _ _ _ HA Hw Hp V) (hp_crisp _ _ _ Hp) _ _ _ _ _ EN
                (VSubC_cup _ _ _ _ _ _ HA Hw Hp V)) as ENs.
  rewrite subst_flatinst in ENs. exact (proj1 (c_tmeq_typ _ _ _ _ _ (hp_crisp _ _ _ Hp) ENs)).
Qed.

Lemma f_cong_fletC G A A' C C' M M' N N' k kC :
  tmeq G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC ->
  isty (elock Mflat :: G) A k -> tyeq (evar (tflat k A) k :: G) C C' kC ->
  tmeq G M M' (tflat k A) k -> tmeq (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEqC G M M' (tflat k A) k -> VTmEqC (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEqC G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros E0 HA EC EM EN VM VN.
  pose proof (transp_out _ _ (transp_flat k) _ _ _ _ (isty_flat_out _ _ _ HA) VM) as VM0.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            redTmC D (subst s (tflet kC k A C M N)) (subst s (inst1 N M)) (subst s (inst1 C M)) kC /\
            tyeq D (subst s (inst1 C (tfint M))) (subst s (inst1 C M)) kC).
  { intros D s s' Hw Hp V. destruct (flet_at _ _ _ _ _ _ _ _ _ _ _ HA EC EN Hw Hp V) as (HAs & HCs & TNs).
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ EM (VSubC_refl_l _ _ _ _ V)))) as TMs.
    cbn [subst] in TMs. rewrite !subst_inst1. cbn [subst]. split.
    - exact (flet_redC _ _ _ _ _ _ _ Hp HAs HCs TMs TNs).
    - exact (flat_inst_tyeq _ _ _ _ _ _ Hp HAs HCs TMs). }
  apply (VTmEqC_red2 _ _ (inst1 N M) _ (inst1 N' M')).
  - intros D s s' Hw Hp V. exact (proj1 (W D s s' Hw Hp V)).
  - intros D s s' Hw Hp V. destruct (W D s s' Hw Hp V) as [(_ & _ & _ & R) EF].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E0 (VSubC_refl_l _ _ _ _ V)) as E0s.
    destruct (VM0 D s s Hw Hp (VSubC_refl_l _ _ _ _ V)) as [P (X & EP & HM)].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ EN (VSubC_cext _ _ _ _ _ _ _ _ _ (VSubC_refl_l _ _ _ _ V) X EP HM)) as ENs.
    rewrite <- !subst_inst1', inst1_flatinst in ENs.
    apply (redTmC_of_eq _ _ _ _ _ Hp); [rewrite subst_inst1; cbn [subst]; apply reds_one, r_flet_st; reflexivity|].
    exact (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ E0s)
             (Typing.eq_trans _ _ _ _ _ _ R (eq_conv _ _ _ _ _ _ ENs EF))).
  - pose proof (f_eq_csubst2C _ _ _ _ _ _ _ _ _ VN VM0) as Vm. rewrite inst1_flatinst in Vm.
    apply (VTmEqC_conv_at _ _ _ _ _ _ Vm). intros D s s' Hw Hp V _ _.
    split; [exact (tyeq_sym _ _ _ _ (proj2 (W D s s' Hw Hp V))) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.

Lemma f_fletC G A C M N k kC : typ G (tflet kC k A C M N) (inst1 C M) kC -> isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  VTmC G M (tflat k A) k -> VTmC (ecrisp A k :: G) N (flatinst C) kC -> VTmC G (tflet kC k A C M N) (inst1 C M) kC.
Proof.
  intros T HA HC TM TN VM VN.
  exact (f_cong_fletC _ _ _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ T) HA (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ TM)
           (eq_refl' _ _ _ _ TN) VM VN).
Qed.

Lemma f_flat_betaC G A C a N k kC : tmeq G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC ->
  isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  typ (elock Mflat :: G) a A k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  VTmC (elock Mflat :: G) a A k -> VTmC (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEqC G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros E0 HA HC Ta TN Va VN. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as Va0.
  pose proof (transp_out _ _ (transp_flat k) _ _ _ _ (isty_flat_out _ _ _ HA)
                (f_st_fintC _ _ _ _ Va0 (transp_into _ _ (transp_flat k) _ _ _ _ Va0))) as Vfa.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            redTmC D (subst s (tflet kC k A C (tfint a) N)) (subst s (inst1 N (tfint a))) (subst s (inst1 C (tfint a))) kC /\
            tyeq D (subst s (inst1 C (tfint (tfint a)))) (subst s (inst1 C (tfint a))) kC).
  { intros D s s' Hw Hp V.
    destruct (flet_at _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ TN) Hw Hp V) as (HAs & HCs & TNs).
    pose proof (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta (VSubC_lock Mflat _ _ _ _ V))) as Tas.
    pose proof (ty_fint _ _ _ _ HAs (typ_flat_in _ _ _ _ Hp Tas)) as TMs.
    rewrite !subst_inst1. cbn [subst]. split.
    - exact (flet_redC _ _ _ _ _ _ _ Hp HAs HCs TMs TNs).
    - exact (flat_inst_tyeq _ _ _ _ _ _ Hp HAs HCs TMs). }
  apply (VTmEqC_red_l _ _ (inst1 N (tfint a))); [intros D s s' Hw Hp V; exact (proj1 (W D s s' Hw Hp V))|].
  pose proof (f_eq_csubst2C _ _ _ _ _ _ _ _ _ VN Vfa) as Vm. rewrite inst1_flatinst in Vm.
  apply (VTmEqC_conv_at _ _ _ _ _ _ Vm). intros D s s' Hw Hp V _ _.
  split; [exact (tyeq_sym _ _ _ _ (proj2 (W D s s' Hw Hp V))) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.
