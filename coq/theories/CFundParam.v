(** * Layer C, fundamental lemma: parameterised types.

    At a [¶]-world an element of [Param(I)] is a family of codes over [I]
    with a normal form, whose applications to related elements of [I]
    are related codes and whose applications to any two elements of [I]
    have one shape ([CLR.famTmC]). A [λ]-family has this property by the
    validity of its body, and of its constancy premise for the shapes;
    [param_beta] computes its applications. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundParam NFundMain
  ShapeTransparency CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect
  CLRPack CLRAnti CInv CValid CFund0 CFundSort CFundSig CFundST CFundFall.

Lemma param_notP kI k : notP (kpi kI (usort k)).
Proof. rewrite parK. exact Logic.I. Qed.

(** ** The type and the code [Param(I)] *)

Lemma f_tyeq_paramC G I I' kI k : VTyEqC G I I' kI ->
  VTyEqC G (tparam kI k I) (tparam kI k I') (kpi kI (usort k)).
Proof.
  intros VI. vstartC. destruct (VI D s s' Hw Hp V) as (v & N1 & N2). exists (tparam kI k v). cbn [subst].
  split; eapply (nfT_param _ _ _ _ _ _ _ (param_notP kI k)).
  - exact (redTy_refl _ _ _ (param_isty _ _ _ k (nfT_isty _ _ _ _ N1))).
  - exact N1.
  - exact (redTy_refl _ _ _ (param_isty _ _ _ k (nfT_isty _ _ _ _ N2))).
  - exact N2.
Qed.

Lemma f_cong_paramC G I I' kI k : VTmEqC G I I' (tsort kI) (usort kI) ->
  VTmEqC G (tparam kI k I) (tparam kI k I') (tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof.
  intros VI. pose proof (f_tyeq_paramC _ _ _ _ k (f_tyeq_decodeC _ _ _ _ VI)) as VT.
  apply codeVC. intros D s s' Hw Hp V.
  destruct (codeVC_out _ _ _ _ _ _ _ VI Hw Hp V) as (T1 & T2 & E & N & _). cbn [subst].
  pose proof (ty_paramform _ _ _ k T1) as P1. pose proof (ty_paramform _ _ _ k T2) as P2.
  split; [exact P1|]. split; [exact P2|]. split; [exact (cong_param _ _ _ _ k E)|]. split.
  - apply nfK2_whnf_code; [exact P1 | exact P2|]. intros E0 r w. cbn [ren].
    destruct (N E0 r w) as (v & n1 & n2). exists (tparam kI k v).
    split; apply nfcC_param; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
  - exact (VTyEqC_K _ _ _ _ _ _ _ VT Hw Hp V).
Qed.

Lemma f_paramformC G I kI k : VTmC G I (tsort kI) (usort kI) ->
  VTmC G (tparam kI k I) (tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof. exact (f_cong_paramC G I I kI k). Qed.

(** ** Families at a world *)

Lemma pbeta_redC E X Y a kI k : haspred E -> isty E X kI -> typ (evar X kI :: E) Y (tsort k) (usort k) ->
  tyeq (cctx E X kI) (wk Y) (ren (upr S) Y) k -> typ E a X kI ->
  redTmC E (tpapp kI k (tplam kI k X Y) a) (inst1 Y a) (tsort k) (usort k).
Proof.
  intros Hp HX TY C Ta. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_pbeta|].
  exact (param_beta _ _ _ _ _ _ HX TY C Ta).
Qed.

(** A [λ]-family whose body has related codes at related arguments, and
    one shape at any two arguments, is an element of [Param(I₀)]. *)
Lemma plam_famC D X I0 kI k T0 PI : haspred D -> tyeq D X I0 kI ->
  typ (evar X kI :: D) T0 (tsort k) (usort k) -> tyeq (cctx D X kI) (wk T0) (ren (upr S) T0) k ->
  nfK (evar I0 kI :: D) T0 (tsort k) (usort k) ->
  (forall E r (w : wren E r D), LRC E (ren r I0) kI (PI E r w)) ->
  (forall E r (w : wren E r D) a b, pTmEq (PI E r w) a b ->
     pTmEq (uPackC E (tsort k) (usort k) k) (inst1 (ren (upr r) T0) a) (inst1 (ren (upr r) T0) b)) ->
  (forall E r (w : wren E r D) a b, pTm (PI E r w) a -> pTm (PI E r w) b ->
     exists v, nfT E (inst1 (ren (upr r) T0) a) k v /\ nfT E (inst1 (ren (upr r) T0) b) k v) ->
  famTmC D (tparam kI k I0) (kpi kI (usort k)) PI kI k (tplam kI k X T0).
Proof.
  intros Hp EX TT C NT XI Heq Hsh. destruct (c_tyeq_isty _ _ _ _ Hp EX) as [HX HI0].
  assert (EP : forall E r, wren E r D ->
            tyeq E (tparam kI k (ren r X)) (tparam kI k (ren r I0)) (kpi kI (usort k))).
  { intros E r w. pose proof (ren_tyeq _ _ _ _ _ _ EX w) as EXr. destruct (c_tyeq_isty _ _ _ _ (wren_haspred _ _ _ w Hp) EXr) as [H1 H2].
    exact (tyeq_param _ _ _ _ _ EXr (param_isty _ _ _ k H1) (param_isty _ _ _ k H2)). }
  (* the application at a world reduces to the body *)
  assert (R : forall E r (w : wren E r D) a, pTm (PI E r w) a ->
            redTmC E (tpapp kI k (ren r (tplam kI k X T0)) a) (inst1 (ren (upr r) T0) a) (tsort k) (usort k)).
  { intros E r w a h. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_isty _ _ _ _ _ HX w) as HXr.
    pose proof (ty_conv _ _ _ _ _ (LRC_pTm _ _ _ _ _ (XI E r w) h)
                  (tyeq_sym _ _ _ _ (ren_tyeq _ _ _ _ _ _ EX w))) as Ta.
    pose proof (ren_typ _ _ _ _ _ _ TT (wren_up_isty _ _ _ _ _ HXr w)) as TTr.
    exact (pbeta_redC _ _ _ _ _ _ HpE HXr TTr (cst_ren_st _ _ _ _ _ _ _ w HX C) Ta). }
  pose proof (ty_conv _ _ _ _ _ (ty_plam _ _ _ _ _ HX TT C)
                (tyeq_param _ _ _ _ _ EX (param_isty _ _ _ k HX) (param_isty _ _ _ k HI0))) as TF.
  split; [exact TF|]. split; [|split; [|split]].
  - intros E r w. cbn [ren]. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_isty _ _ _ _ _ HX w) as HXr. pose proof (ren_isty _ _ _ _ _ HI0 w) as HI0r.
    destruct (NT _ _ (wren_up_isty _ _ _ _ _ HI0r w)) as (vT & nT). cbn [ren] in nT.
    exists (tplam kI k tstar vT). eapply (nfC_plam _ _ _ _ _ _ _ _ _ _ (param_notP kI k)).
    + exact (redTy_refl _ _ _ (param_isty _ _ _ k HI0r)).
    + apply redTmC_refl. exact (ty_conv _ _ _ _ _ (ren_typ _ _ _ _ _ _ (ty_plam _ _ _ _ _ HX TT C) w) (EP E r w)).
    + exact (ren_tyeq _ _ _ _ _ _ EX w).
    + exact (cst_ren_st _ _ _ _ _ _ _ w HX C).
    + exact nT.
  - intros E r w a h. pose proof (LRC_univ _ k (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp)) as XU.
    apply (LRC_anti_tm _ _ _ _ _ _ XU (R E r w a h)).
    exact (proj1 (LRC_pTmEq_pTm _ _ _ _ XU _ _ (Heq E r w a a (LRC_tmrefl _ _ _ _ (XI E r w) _ h)))).
  - intros E r w a b H. pose proof (LRC_univ _ k (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp)) as XU.
    destruct (LRC_pTmEq_pTm _ _ _ _ (XI E r w) _ _ H) as [ha hb].
    exact (sig_anti_eq _ _ _ _ _ _ _ _ XU (R E r w a ha) (R E r w b hb) (Heq E r w a b H)).
  - intros E r w a b ha hb E' r' w'.
    destruct (LRC_wk _ _ _ _ (XI E r w) _ _ w') as (P' & X' & (_ & Wt & _)).
    pose proof (wren_comp _ _ _ _ _ w' w) as w2.
    assert (Hirr : PackEq P' (PI E' (fun n => r' (r n)) w2)).
    { apply (LRC_irrel _ _ _ _ X'). rewrite ren_ren. exact (XI E' _ w2). }
    pose proof (PE_tm1 _ _ _ Hirr (Wt a ha)) as ha'. pose proof (PE_tm1 _ _ _ Hirr (Wt b hb)) as hb'.
    destruct (Hsh E' _ w2 _ _ ha' hb') as (v & N1 & N2).
    pose proof (R E' _ w2 _ ha') as (Ra & Ta & _ & Ea). pose proof (R E' _ w2 _ hb') as (Rb & Tb & _ & Eb).
    exists v.
    change (ren r' (tpapp kI k (ren r (tplam kI k X T0)) a)) with (tpapp kI k (ren r' (ren r (tplam kI k X T0))) (ren r' a)).
    change (ren r' (tpapp kI k (ren r (tplam kI k X T0)) b)) with (tpapp kI k (ren r' (ren r (tplam kI k X T0))) (ren r' b)).
    rewrite !ren_ren. split.
    + exact (nfT_anti _ _ _ _ N1 _ (reds_phc_phs _ _ Ra) (decode _ _ _ Ta) (tyeq_decode _ _ _ _ Ea)).
    + exact (nfT_anti _ _ _ _ N2 _ (reds_phc_phs _ _ Rb) (decode _ _ _ Tb) (tyeq_decode _ _ _ _ Eb)).
Qed.

(** The body of a family at a Kripke extension, related arguments. *)
Lemma VTmEqC_kripke G I T T' kI k D s s' E r P a b : isty G I kI ->
  VTmEqC (evar I kI :: G) T T' (tsort k) (usort k) -> wf D -> haspred D -> VSubC D s s' G -> wren E r D ->
  LRC E (ren r (subst s I)) kI P -> pTmEq P a b ->
  pTmEq (uPackC E (tsort k) (usort k) k) (inst1 (ren (upr r) (subst (ups s) T)) a) (inst1 (ren (upr r) (subst (ups s') T')) b).
Proof.
  intros HI VT Hw Hp V w X H. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ VT HwE HpE (VSubC_kripke _ _ _ _ _ _ _ _ _ _ _ HI Hw Hp V w X H)
                (LRC_univ _ _ HwE HpE)) as R.
  rewrite !subst_kripke in R. exact R.
Qed.

(** The constancy of a family at a Kripke extension: one shape at any two arguments. *)
Lemma VCstC_kripke G I T kI k D s E r P a b : isty G I kI -> VCstC G I T kI k -> wf D -> haspred D ->
  VSubC D s s G -> wren E r D -> LRC E (ren r (subst s I)) kI P -> pTm P a -> pTm P b ->
  exists v, nfT E (inst1 (ren (upr r) (subst (ups s) T)) a) k v /\ nfT E (inst1 (ren (upr r) (subst (ups s) T)) b) k v.
Proof.
  intros HI VC Hw Hp V w X ha hb. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
  pose proof (VSubC_kripke _ _ _ _ _ _ _ _ _ _ _ HI Hw Hp V w X (LRC_tmrefl _ _ _ _ X _ ha)) as V1.
  pose proof (LRC_tyrefl _ _ _ _ X) as EX.
  rewrite ren_subst in X, EX.
  assert (X' : LRC E (subst (scons a (fun n => ren r (s n))) (wk I)) kI P) by (rewrite subst_wk1; exact X).
  assert (EX' : pEq P (subst (scons a (fun n => ren r (s n))) (wk I))) by (rewrite subst_wk1; exact EX).
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V1 X' EX' (LRC_tmrefl _ _ _ _ X _ hb)) as V2.
  destruct (VC E _ _ HwE HpE (conj (VSubC_lock Msharp _ _ _ _ V2) HpE)) as (v & N1 & N2).
  rewrite subst_wk1 in N1.
  change (shift (scons b (scons a (fun n => ren r (s n))))) with (scons a (fun n => ren r (s n))) in N1.
  rewrite subst_kripke in N1. rewrite subst_scons2_uprS, subst_kripke in N2.
  exists v. split; [exact N1 | exact N2].
Qed.

(** ** Elements: [λ]-families *)

Lemma f_cong_plamC G I I' T T' kI k : tyeq G I I' kI -> tmeq (evar I kI :: G) T T' (tsort k) (usort k) ->
  tyeq (cctx G I kI) (wk T) (ren (upr S) T) k -> tyeq (cctx G I kI) (wk T') (ren (upr S) T') k ->
  VTmEqC (evar I kI :: G) T T' (tsort k) (usort k) -> VCstC G I T kI k ->
  VTmEqC G (tplam kI k I T) (tplam kI k I' T') (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros EI ET C C' VT VC. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HI.
  vstartC. pose proof (VSubC_refl_l _ _ _ _ V) as Vl. pose proof (VSubC_refl_r _ _ _ _ V) as Vr.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HI V)) as HIs.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EI V) as EIs.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EI Vr) as EIr.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ (tyeq_refl _ _ _ HI) V) as EII.
  destruct (c_tyeq_isty _ _ _ _ Hp EIr) as [HIr HI'r].
  pose proof (param_isty _ _ _ k HIs) as HPs.
  pose proof (packability_canon _ _ _ Hp HPs) as X.
  exists (canonC D (tparam kI k (subst s I)) (kpi kI (usort k))). split; [exact X|]. cbn [subst].
  split; [apply (LRC_pEq_complete _ _ _ _ X); exact (tyeq_param _ _ _ _ _ EII HPs (param_isty _ _ _ k (proj2 (c_tyeq_isty _ _ _ _ Hp EII))))|].
  destruct (inv_paramC _ _ _ _ X _ _ _ (param_notP kI k) (redTy_refl _ _ _ HPs)) as (PI & XI & PE).
  apply (PE_tmeq2 _ _ _ _ PE). cbn [pTmEq paramPackC].
  (* the bodies at the world, from the code [T ≡ T'] *)
  pose proof (VSubC_up _ _ _ _ _ _ HI Hw Hp V) as VU. pose proof (wf_extC _ _ _ _ _ _ HI Hw Hp V) as Hw1.
  destruct (codeVC_out _ _ _ _ _ _ _ VT Hw1 (hp_var _ _ _ Hp) VU) as (TT & TT' & ETs & NT & _).
  pose proof (Cs := cst_at _ _ _ _ _ _ _ _ HI C Hw Hp V).
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ TT' HI'r (tyeq_sym _ _ _ _ EIs)) as TT''.
  pose proof (cst_cong _ _ _ _ _ _ _ Hp EIr (tyeq_refl _ _ _ (isty_ctx_conv _ _ _ _ _ _ (decode _ _ _ TT') HIr (tyeq_sym _ _ _ _ EII)))
                (cst_at _ _ _ _ _ _ _ _ HI C' Hw Hp Vr)) as Cs'0.
  pose proof (cst_cong _ _ _ _ _ _ _ Hp (tyeq_sym _ _ _ _ EIs) (tyeq_refl _ _ _ (decode _ _ _ TT'')) Cs'0) as Cs'.
  (* related codes at related arguments, and shapes *)
  assert (Heq : forall E r (w : wren E r D) a b, pTmEq (PI E r w) a b ->
            pTmEq (uPackC E (tsort k) (usort k) k) (inst1 (ren (upr r) (subst (ups s) T)) a) (inst1 (ren (upr r) (subst (ups s) T)) b)).
  { intros E r w a b H. exact (VTmEqC_kripke _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI (VTmEqC_refl_l _ _ _ _ _ VT) Hw Hp Vl w (XI E r w) H). }
  assert (Hmix : forall E r (w : wren E r D) a b, pTmEq (PI E r w) a b ->
            pTmEq (uPackC E (tsort k) (usort k) k) (inst1 (ren (upr r) (subst (ups s) T)) a) (inst1 (ren (upr r) (subst (ups s') T')) b)).
  { intros E r w a b H. exact (VTmEqC_kripke _ _ _ _ _ _ _ _ _ _ _ _ _ _ HI VT Hw Hp V w (XI E r w) H). }
  assert (Heq' : forall E r (w : wren E r D) a b, pTmEq (PI E r w) a b ->
            pTmEq (uPackC E (tsort k) (usort k) k) (inst1 (ren (upr r) (subst (ups s') T')) a) (inst1 (ren (upr r) (subst (ups s') T')) b)).
  { intros E r w a b H. pose proof (LRC_univ _ k (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp)) as XU.
    destruct (LRC_pTmEq_pTm _ _ _ _ (XI E r w) _ _ H) as [ha hb].
    pose proof (Hmix E r w a a (LRC_tmrefl _ _ _ _ (XI E r w) _ ha)) as M1.
    pose proof (Hmix E r w b b (LRC_tmrefl _ _ _ _ (XI E r w) _ hb)) as M2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ XU (LRC_tmsym _ _ _ _ _ _ XU M1)
             (LRC_tmtrans _ _ _ _ _ _ _ XU (Heq E r w a b H) M2)). }
  assert (Hsh : forall E r (w : wren E r D) a b, pTm (PI E r w) a -> pTm (PI E r w) b ->
            exists v, nfT E (inst1 (ren (upr r) (subst (ups s) T)) a) k v /\ nfT E (inst1 (ren (upr r) (subst (ups s) T)) b) k v).
  { intros E r w a b ha hb. exact (VCstC_kripke _ _ _ _ _ _ _ _ _ _ _ _ HI VC Hw Hp Vl w (XI E r w) ha hb). }
  assert (Hsh' : forall E r (w : wren E r D) a b, pTm (PI E r w) a -> pTm (PI E r w) b ->
            exists v, nfT E (inst1 (ren (upr r) (subst (ups s') T')) a) k v /\ nfT E (inst1 (ren (upr r) (subst (ups s') T')) b) k v).
  { intros E r w a b ha hb. pose proof (wren_wf _ _ _ w) as HwE.
    pose proof (LRC_univ _ k HwE (wren_haspred _ _ _ w Hp)) as XU.
    destruct (Hsh E r w a b ha hb) as (v & N1 & N2).
    destruct (proj2 (proj2 (proj2 (proj2 (univC_out _ _ _ _ _ XU (Hmix E r w a a (LRC_tmrefl _ _ _ _ (XI E r w) _ ha))))))
                E _ (wren_id _ HwE)) as (va & Na1 & Na2).
    destruct (proj2 (proj2 (proj2 (proj2 (univC_out _ _ _ _ _ XU (Hmix E r w b b (LRC_tmrefl _ _ _ _ (XI E r w) _ hb))))))
                E _ (wren_id _ HwE)) as (vb & Nb1 & Nb2).
    rewrite !ren_id in Na1. rewrite !ren_id in Na2. rewrite !ren_id in Nb1. rewrite !ren_id in Nb2.
    rewrite <- (nfT_det _ _ _ _ _ _ N1 Na1 (samecls_refl k)) in Na2.
    rewrite <- (nfT_det _ _ _ _ _ _ N2 Nb1 (samecls_refl k)) in Nb2.
    exists v. split; [exact Na2 | exact Nb2]. }
  pose proof (plam_famC _ _ _ _ _ _ PI Hp (tyeq_refl _ _ _ HIs) TT Cs (nfK2_l _ _ _ _ _ NT) XI Heq Hsh) as F1.
  pose proof (plam_famC _ _ _ _ _ _ PI Hp (tyeq_sym _ _ _ _ EIs) TT'' Cs'0 (nfK2_r _ _ _ _ _ NT) XI Heq' Hsh') as F2.
  split; [exact F1|]. split; [exact F2|].
  split; [exact (cong_plam _ _ _ _ _ _ _ EIs ETs Cs Cs')|]. split.
  - intros E r w. cbn [ren]. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_isty _ _ _ _ _ HIs w) as HIsr.
    destruct (NT _ _ (wren_up_isty _ _ _ _ _ HIsr w)) as (vT & nT1 & nT2). cbn [ren] in nT1, nT2.
    exists (tplam kI k tstar vT).
    destruct F1 as (TF1 & _). destruct F2 as (TF2 & _).
    split; eapply (nfC_plam _ _ _ _ _ _ _ _ _ _ (param_notP kI k)).
    + exact (redTy_refl _ _ _ (param_isty _ _ _ k HIsr)).
    + apply redTmC_refl. exact (ren_typ _ _ _ _ _ _ TF1 w).
    + exact (tyeq_refl _ _ _ HIsr).
    + exact (cst_ren_st _ _ _ _ _ _ _ w HIs Cs).
    + exact nT1.
    + exact (redTy_refl _ _ _ (param_isty _ _ _ k HIsr)).
    + apply redTmC_refl. exact (ren_typ _ _ _ _ _ _ TF2 w).
    + exact (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EIs) w).
    + exact (cst_ren_st _ _ _ _ _ _ _ w HI'r Cs'0).
    + exact nT2.
  - intros E r w a h. pose proof (LRC_univ _ k (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp)) as XU.
    destruct F1 as (_ & _ & H1 & _). destruct F2 as (_ & _ & H2 & _).
    pose proof (LRC_tmrefl _ _ _ _ (XI E r w) _ h) as haa.
    pose proof (LRC_wf _ _ _ _ (XI E r w)) as (HwE & HpE & _).
    pose proof (ren_isty _ _ _ _ _ HIs w) as HIsr.
    pose proof (LRC_pTm _ _ _ _ _ (XI E r w) h) as Ta.
    pose proof (ren_typ _ _ _ _ _ _ TT (wren_up_isty _ _ _ _ _ HIsr w)) as TTr.
    pose proof (ren_isty _ _ _ _ _ HI'r w) as HI'sr.
    pose proof (ren_typ _ _ _ _ _ _ TT'' (wren_up_isty _ _ _ _ _ HI'sr w)) as TTr'.
    pose proof (ty_conv _ _ _ _ _ Ta (ren_tyeq _ _ _ _ _ _ EIs w)) as Ta'.
    eapply (sig_anti_eq _ _ _ _ _ _ _ _ XU).
    + exact (pbeta_redC _ _ _ _ _ _ HpE HIsr TTr (cst_ren_st _ _ _ _ _ _ _ w HIs Cs) Ta).
    + exact (pbeta_redC _ _ _ _ _ _ HpE HI'sr TTr' (cst_ren_st _ _ _ _ _ _ _ w HI'r Cs'0) Ta').
    + exact (Hmix E r w a a haa).
Qed.

Lemma f_plamC G I T kI k : typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (cctx G I kI) (wk T) (ren (upr S) T) k ->
  VTmC (evar I kI :: G) T (tsort k) (usort k) -> VCstC G I T kI k ->
  VTmC G (tplam kI k I T) (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros TT C VT VC. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HI.
  exact (f_cong_plamC _ _ _ _ _ _ _ (tyeq_refl _ _ _ HI) (eq_refl' _ _ _ _ TT) C C VT VC).
Qed.

(** ** Application *)

(** The family and the argument at a world. *)
Lemma papp_at G I F F' a a' kI k D s s' : isty G I kI ->
  VTmEqC G F F' (tparam kI k I) (kpi kI (usort k)) -> VTmEqC G a a' I kI -> wf D -> haspred D -> VSubC D s s' G ->
  exists PI (w0 : wren D (fun n => n) D),
    (forall E r (w : wren E r D), LRC E (ren r (subst s I)) kI (PI E r w)) /\
    famTmEqC D (tparam kI k (subst s I)) (kpi kI (usort k)) PI kI k (subst s F) (subst s' F') /\
    pTmEq (PI D (fun n => n) w0) (subst s a) (subst s' a').
Proof.
  intros HI VF Va Hw Hp V. destruct (VF D s s' Hw Hp V) as [P (X & _ & HF)]. cbn [subst] in X.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HI V)) as HIs.
  destruct (inv_paramC _ _ _ _ X _ _ _ (param_notP kI k) (redTy_refl _ _ _ (param_isty _ _ _ k HIs))) as (PI & XI & PE).
  pose proof (wren_id _ Hw) as w0.
  destruct (Va D s s' Hw Hp V) as [PA (XA & _ & Ha)].
  assert (XI0 : LRC D (subst s I) kI (PI D (fun n => n) w0)) by (rewrite <- (ren_id (subst s I)); exact (XI D _ w0)).
  exists PI, w0. split; [exact XI|]. split; [exact (PE_tmeq1 _ _ _ _ PE HF)|].
  exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ XA _ XI0) Ha).
Qed.

Lemma f_cong_pappC G I F F' a a' kI k : isty G I kI ->
  VTmEqC G F F' (tparam kI k I) (kpi kI (usort k)) -> VTmEqC G a a' I kI ->
  VTmEqC G (tpapp kI k F a) (tpapp kI k F' a') (tsort k) (usort k).
Proof.
  intros HI VF Va. vstartC.
  destruct (papp_at _ _ _ _ _ _ _ _ _ _ _ HI VF Va Hw Hp V) as (PI & w0 & XI & (F1 & _ & _ & _ & Hpt) & Ha).
  destruct F1 as (_ & _ & _ & Hd & _).
  pose proof (LRC_univ _ k Hw Hp) as XU.
  pose proof (Hd D _ w0 _ _ Ha) as H1.
  pose proof (Hpt D _ w0 _ (proj2 (LRC_pTmEq_pTm _ _ _ _ (XI D _ w0) _ _ Ha))) as H2.
  rewrite !ren_id in H1. rewrite !ren_id in H2.
  exists (uPackC D (tsort k) (usort k) k). cbn [subst]. split; [exact XU|]. split; [exact (LRC_tyrefl _ _ _ _ XU)|].
  exact (LRC_tmtrans _ _ _ _ _ _ _ XU H1 H2).
Qed.

Lemma f_pappC G I F a kI k : isty G I kI -> VTmC G F (tparam kI k I) (kpi kI (usort k)) -> VTmC G a I kI ->
  VTmC G (tpapp kI k F a) (tsort k) (usort k).
Proof. exact (f_cong_pappC G I F F a a kI k). Qed.

Lemma f_param_betaC G I T a kI k : tmeq G (tpapp kI k (tplam kI k I T) a) (inst1 T a) (tsort k) (usort k) ->
  VTmC (evar I kI :: G) T (tsort k) (usort k) -> VTmC G a I kI ->
  VTmEqC G (tpapp kI k (tplam kI k I T) a) (inst1 T a) (tsort k) (usort k).
Proof.
  intros E VT Va. apply (VTmEqC_red_l _ _ (inst1 T a)); [| exact (f_ty_substC _ _ _ _ _ _ _ VT Va)].
  apply RedAtC_of_eq; [intros s; cbn [subst]; rewrite subst_inst1; apply r_pbeta | exact E].
Qed.

(** The decodings of a family at any two arguments have one shape. *)
Lemma f_tyeq_param_irrC G I F a b kI k : isty G I kI -> VTmC G F (tparam kI k I) (kpi kI (usort k)) ->
  VTmC G a I kI -> VTmC G b I kI -> VTyEqC G (tpapp kI k F a) (tpapp kI k F b) k.
Proof.
  intros HI VF Va Vb. pose proof (f_tyeq_decodeC _ _ _ _ (f_cong_pappC _ _ _ _ _ _ _ _ HI VF Vb)) as VFb.
  vstartC.
  destruct (papp_at _ _ _ _ _ _ _ _ _ _ _ HI VF Va Hw Hp V) as (PI & w0 & XI & ((_ & _ & _ & _ & He) & _) & Ha).
  destruct (papp_at _ _ _ _ _ _ _ _ _ _ _ HI VF Vb Hw Hp V) as (PI' & w0' & XI' & _ & Hb).
  pose proof (proj1 (LRC_pTmEq_pTm _ _ _ _ (XI D _ w0) _ _ Ha)) as ha.
  assert (XI0 : LRC D (subst s I) kI (PI' D (fun n => n) w0')) by (rewrite <- (ren_id (subst s I)); exact (XI' D _ w0')).
  assert (XI1 : LRC D (subst s I) kI (PI D (fun n => n) w0)) by (rewrite <- (ren_id (subst s I)); exact (XI D _ w0)).
  pose proof (PE_tm1 _ _ _ (LRC_irrel _ _ _ _ XI0 _ XI1) (proj1 (LRC_pTmEq_pTm _ _ _ _ XI0 _ _ Hb))) as hb.
  destruct (He D _ w0 _ _ ha hb D _ (wren_id _ Hw)) as (v & N1 & N2). rewrite !ren_id in N1. rewrite !ren_id in N2.
  destruct (VFb D s s' Hw Hp V) as (v' & N3 & N4). cbn [subst] in N3, N4.
  rewrite <- (nfT_det _ _ _ _ _ _ N2 N3 (samecls_refl k)) in N4.
  exists v. cbn [subst]. split; [exact N1 | exact N4].
Qed.
