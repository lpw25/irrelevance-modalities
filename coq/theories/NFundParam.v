(** * Fundamental lemma, layer S: parameterised types.

    [Param(I)] is reducible at every [¶]-world ([NLRe.paramPack]): its
    elements are families of codes over [I] whose decodings have one pack at
    every argument. A [λ]-family has this property by the constancy of its
    body ([param_beta] computes the application); so the decodings of a
    family at any two arguments are equal types ([tyeq_param_irr]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift ShapeTransparency NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4
  NFund5 NFund6 NFund7 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe NFundST.

Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Levels *)

Definition parL (kI k : kind) : nat := max (lvl kI) (lvl (usort k)).

Lemma parK kI k : kpi kI (usort k) = kT (parL kI k).
Proof. destruct k; reflexivity. Qed.

Lemma rank_parK kI k : rank (kpi kI (usort k)) = S (parL kI k).
Proof. rewrite parK. reflexivity. Qed.

Lemma rank_parI kI k : rank kI <= S (parL kI k).
Proof. unfold parL. destruct kI; cbn; lia. Qed.

Lemma rank_parT kI k : rank k <= parL kI k.
Proof. unfold parL. destruct k; cbn; lia. Qed.

(** ** The pack of [Param(I)] *)

Definition parPI (D : ctx) (I : tm) (kI : kind) (l : nat) : forall E r, wren E r D -> Pack :=
  fun E r _ => canonl l E (ren r I) kI.

Definition parPack (D : ctx) (kI k : kind) (I : tm) : Pack :=
  paramPack D (tparam kI k I) (kpi kI (usort k)) (LRl (parL kI k)) (parPI D I kI (S (parL kI k))) kI k.

Lemma param_isty D I kI k : isty D I kI -> isty D (tparam kI k I) (kpi kI (usort k)).
Proof. intros H. apply decode, ty_paramform, isty_code, H. Qed.

Lemma parPI_LR D I kI k E r (w : wren E r D) P : LRl (rank kI) E (ren r I) kI P ->
  LRl (S (parL kI k)) E (ren r I) kI (parPI D I kI (S (parL kI k)) E r w) /\
  PackEq P (parPI D I kI (S (parL kI k)) E r w).
Proof. intros X. exact (to_canonl _ _ _ _ _ _ (rank_parI kI k) X). Qed.

Lemma parPI_tm D I kI k E r (w : wren E r D) P a : LRl (rank kI) E (ren r I) kI P ->
  pTm (parPI D I kI (S (parL kI k)) E r w) a -> pTm P a.
Proof. intros X h. exact (PE_tm2 _ _ _ (proj2 (parPI_LR D I kI k E r w P X)) h). Qed.

Lemma parPI_id D I kI k (Hw : wf D) P a : LRl (rank kI) D I kI P -> pTm P a ->
  pTm (parPI D I kI (S (parL kI k)) D (fun n => n) (wren_id D Hw)) a.
Proof.
  intros X h. assert (X' : LRl (rank kI) D (ren (fun n => n) I) kI P) by (rewrite ren_id; exact X).
  exact (PE_tm1 _ _ _ (proj2 (parPI_LR D I kI k D _ (wren_id D Hw) P X')) h).
Qed.

Lemma Param_LR D kI k I : wf D -> haspred D -> isty D I kI ->
  (forall E r (w : wren E r D), exists P, LRl (rank kI) E (ren r I) kI P) ->
  LRl (rank (kpi kI (usort k))) D (tparam kI k I) (kpi kI (usort k)) (parPack D kI k I).
Proof.
  intros Hw Hp HI HF. pose proof (param_isty _ _ _ k HI) as HX.
  unfold parPack. rewrite rank_parK. cbn [LRl]. apply LRparam with (I := I); try assumption.
  - rewrite parK. exact Logic.I.
  - apply redTy_refl. exact HX.
  - apply kle_refl.
  - destruct k; unfold parL; cbn; lia.
  - intros E r w. destruct (HF E r w) as [P X]. exact (proj1 (parPI_LR D I kI k E r w P X)).
Qed.

(** ** Types *)

Lemma param_ty_at D kI k I I' : wf D -> haspred D -> isty D I kI -> isty D I' kI -> tyeq D I I' kI ->
  (forall E r (w : wren E r D), exists P, LRl (rank kI) E (ren r I) kI P /\ pEq P (ren r I')) ->
  TyAt D (tparam kI k I) (tparam kI k I') (kpi kI (usort k)).
Proof.
  intros Hw Hp HI HI' EI HF.
  assert (HF0 : forall E r (w : wren E r D), exists P, LRl (rank kI) E (ren r I) kI P)
    by (intros E r w; destruct (HF E r w) as [P (X & _)]; exists P; exact X).
  assert (Ep : tyeq D (tparam kI k I) (tparam kI k I') (kpi kI (usort k)))
    by (apply tyeq_param; [exact EI | apply param_isty; exact HI | apply param_isty; exact HI']).
  unfold TyAt. splits; [apply param_isty; exact HI | apply param_isty; exact HI' | exact Ep |].
  exists (parPack D kI k I). split; [exact (Param_LR _ _ _ _ Hw Hp HI HF0) |].
  unfold parPack, paramPack. cbn [pEq]. split; [exact Ep |].
  exists I'. split; [apply redTy_refl, param_isty; exact HI' |].
  intros E r w. destruct (HF E r w) as [P (X & EP)].
  exact (PE_eq1 _ _ _ (proj2 (parPI_LR D I kI k E r w P X)) EP).
Qed.

Lemma f_tyeq_param G I I' kI k : VTyEq G I I' kI ->
  VTyEq G (tparam kI k I) (tparam kI k I') (kpi kI (usort k)).
Proof.
  intros VE. pose proof (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VE) VE) as VE'.
  assert (H : forall J J', VTyEq G J J' kI -> forall D s s', wf D -> haspred D -> VSubEq D s s' G ->
            TyAt D (tparam kI k (subst s J)) (tparam kI k (subst s' J')) (kpi kI (usort k))).
  { intros J J' VJ D s s' Hw Hp V. destruct (VTy_at _ _ _ _ VJ D s s' Hw Hp V) as (HI & HI' & EJ & _).
    apply param_ty_at; try assumption. intros E r w.
    destruct (VTy_ren _ _ _ _ _ _ E r (VTyEq_VTy _ _ _ _ VJ) Hw Hp V w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren _ _ _ _ _ _ _ E r VJ Hw Hp V w P X)]. }
  apply ty_intro; intros D s s' Hw Hp V; cbn [subst]; apply H; assumption.
Qed.

Lemma VTy_param G I kI k : VTy G I kI -> VTy G (tparam kI k I) (kpi kI (usort k)).
Proof. intros VI. exact (VTyEq_VTy _ _ _ _ (f_tyeq_param _ _ _ _ k (f_tyeq_refl _ _ _ VI))). Qed.

Lemma f_cong_param G I I' kI k : VTmEq G I I' (tsort kI) (usort kI) ->
  VTmEq G (tparam kI k I) (tparam kI k I') (tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof.
  intros VI. apply code_of_ty; [exact (f_tyeq_param _ _ _ _ k (f_tyeq_decode _ _ _ _ VI)) |].
  vstart. destruct (VTm_esc _ _ _ _ _ _ _ _ VI Hw Hp V) as (T1 & T2 & T3). cbn [subst] in *.
  splits; [apply ty_paramform, T1 | apply ty_paramform, T2 | apply cong_param, T3].
Qed.

Lemma f_paramform G I kI k : VTm G I (tsort kI) (usort kI) ->
  VTm G (tparam kI k I) (tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof. apply f_cong_param. Qed.

(** The pack of [Param(I)] at a substitution. *)
Lemma par_at G I kI k D s s' : VTy G I kI -> wf D -> haspred D -> VSubEq D s s' G ->
  LRl (rank (kpi kI (usort k))) D (tparam kI k (subst s I)) (kpi kI (usort k)) (parPack D kI k (subst s I)).
Proof.
  intros VI Hw Hp V. apply Param_LR; try assumption.
  - exact (VTy_isty _ _ _ _ _ _ VI Hw Hp V).
  - intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VI Hw Hp V w) as [P (X & _)]. exists P. exact X.
Qed.

(** ** Application of a [λ]-family *)

Lemma pbeta_redTy E X Y a kI k : isty E X kI -> typ (evar X kI :: E) Y (tsort k) (usort k) ->
  tyeq (erestr :: evar (wk X) kI :: evar X kI :: E) (wk Y) (ren (upr S) Y) k -> typ E a X kI ->
  redTy E (tpapp kI k (tplam kI k X Y) a) (inst1 Y a) k.
Proof.
  intros HX TY Cs Ta. pose proof (tyeq_phase_sharp _ _ _ _ Cs) as Cs'.
  unfold redTy. splits.
  - apply reds_one, r_pbeta.
  - apply decode, (ty_papp _ X); [exact HX | apply ty_plam; assumption | exact Ta].
  - apply decode. exact (ty_subst _ _ _ _ _ _ _ TY Ta).
  - apply tyeq_decode, param_beta; assumption.
Qed.

Section Family.
  Variables (D : ctx) (kI k : kind) (I0 : tm).
  Hypothesis Hw : wf D.
  Hypothesis HF : forall E r (w : wren E r D), exists P, LRl (rank kI) E (ren r I0) kI P.

  Let PI := parPI D I0 kI (S (parL kI k)).

  Lemma pbeta_at X Y E r (w : wren E r D) a : isty D X kI -> tyeq D I0 X kI ->
    typ (evar X kI :: D) Y (tsort k) (usort k) ->
    tyeq (erestr :: evar (wk X) kI :: evar X kI :: D) (wk Y) (ren (upr S) Y) k -> typ E a (ren r I0) kI ->
    redTy E (tpapp kI k (ren r (tplam kI k X Y)) a) (inst1 (ren (upr r) Y) a) k.
  Proof using.
    intros HX EX TY Cs Ta. cbn [ren]. pose proof (ren_isty _ _ _ _ _ HX w) as HXr.
    apply pbeta_redTy; [exact HXr | exact (ren_typ _ _ _ _ _ _ TY (wren_up_isty _ _ _ _ _ HXr w)) |
      exact (cst_ren _ _ _ _ _ _ _ HX Cs w) | exact (ty_conv _ _ _ _ _ Ta (ren_tyeq _ _ _ _ _ _ EX w))].
  Qed.

  (** A [λ]-family whose body has equal packs at any two arguments. *)
  Lemma plam_famTm X Y :
    typ D (tplam kI k X Y) (tparam kI k I0) (kpi kI (usort k)) ->
    isty D X kI -> tyeq D I0 X kI -> typ (evar X kI :: D) Y (tsort k) (usort k) ->
    tyeq (erestr :: evar (wk X) kI :: evar X kI :: D) (wk Y) (ren (upr S) Y) k ->
    (forall E r (w : wren E r D) a b P, LRl (rank kI) E (ren r I0) kI P -> pTm P a -> pTm P b ->
       exists Q, LRl (rank k) E (inst1 (ren (upr r) Y) a) k Q /\ pEq Q (inst1 (ren (upr r) Y) b)) ->
    famTm D (tparam kI k I0) (kpi kI (usort k)) (LRl (parL kI k)) PI kI k (tplam kI k X Y).
  Proof.
    intros TF HX EX TY Cs Hsem. split; [exact TF|]. intros E r w a ha.
    destruct (HF E r w) as [P XP]. pose proof (parPI_tm _ _ _ k _ _ w _ _ XP ha) as ha0.
    pose proof (fun b hb => pbeta_at X Y E r w b HX EX TY Cs (LRl_escTm _ _ _ _ _ _ XP hb)) as R.
    destruct (Hsem E r w a a P XP ha0 ha0) as [Q (XQ & _)].
    destruct (LRl_antired_ty _ _ _ _ _ XQ _ (R a ha0)) as [Q1 (XQ1 & EQ1)].
    destruct (LRl_mono _ _ _ _ _ _ (rank_parT kI k) XQ1) as [Q2 (XQ2 & EQ2)].
    exists Q2. split; [constructor; exact XQ2 |].
    intros b hb. pose proof (parPI_tm _ _ _ k _ _ w _ _ XP hb) as hb0.
    destruct (Hsem E r w a b P XP ha0 hb0) as [Q' (XQ' & EQ')].
    pose proof (LRl_pEq_anti _ _ _ _ _ _ _ XQ (pEq_irr _ _ _ _ _ _ _ XQ' XQ EQ') (R b hb0)) as Eb.
    apply (PE_eq1 _ _ _ EQ2). exact (PE_eq1 _ _ _ (LRl_conv _ _ _ _ _ _ _ XQ XQ1 EQ1) Eb).
  Qed.

  (** Two [λ]-families whose bodies have equal packs at each argument. *)
  Lemma plam_cross X Y X' Y' :
    isty D X kI -> tyeq D I0 X kI -> typ (evar X kI :: D) Y (tsort k) (usort k) ->
    tyeq (erestr :: evar (wk X) kI :: evar X kI :: D) (wk Y) (ren (upr S) Y) k ->
    isty D X' kI -> tyeq D I0 X' kI -> typ (evar X' kI :: D) Y' (tsort k) (usort k) ->
    tyeq (erestr :: evar (wk X') kI :: evar X' kI :: D) (wk Y') (ren (upr S) Y') k ->
    (forall E r (w : wren E r D) a P, LRl (rank kI) E (ren r I0) kI P -> pTm P a ->
       exists Q, LRl (rank k) E (inst1 (ren (upr r) Y) a) k Q /\ pEq Q (inst1 (ren (upr r) Y') a)) ->
    forall E r (w : wren E r D) a, pTm (PI E r w) a ->
      exists P, inhabited (LRl (parL kI k) E (tpapp kI k (ren r (tplam kI k X Y)) a) k P) /\
        pEq P (tpapp kI k (ren r (tplam kI k X' Y')) a).
  Proof.
    intros HX EX TY Cs HX' EX' TY' Cs' Hsem E r w a ha.
    destruct (HF E r w) as [P XP]. pose proof (parPI_tm _ _ _ k _ _ w _ _ XP ha) as ha0.
    pose proof (LRl_escTm _ _ _ _ _ _ XP ha0) as Ta.
    destruct (Hsem E r w a P XP ha0) as [Q (XQ & EQ)].
    destruct (LRl_antired_ty _ _ _ _ _ XQ _ (pbeta_at X Y E r w a HX EX TY Cs Ta)) as [Q1 (XQ1 & EQ1)].
    destruct (LRl_mono _ _ _ _ _ _ (rank_parT kI k) XQ1) as [Q2 (XQ2 & EQ2)].
    exists Q2. split; [constructor; exact XQ2 |].
    pose proof (LRl_pEq_anti _ _ _ _ _ _ _ XQ EQ (pbeta_at X' Y' E r w a HX' EX' TY' Cs' Ta)) as Eb.
    apply (PE_eq1 _ _ _ EQ2). exact (PE_eq1 _ _ _ (LRl_conv _ _ _ _ _ _ _ XQ XQ1 EQ1) Eb).
  Qed.

  (** The decodings of two equal families at two arguments. *)
  Lemma papp_at F F' a a' : pTmEq (parPack D kI k I0) F F' ->
    pTm (PI D (fun n => n) (wren_id D Hw)) a -> pTm (PI D (fun n => n) (wren_id D Hw)) a' ->
    exists P0 P1, LRl (rank k) D (tpapp kI k F a) k P0 /\ LRl (rank k) D (tpapp kI k F' a') k P1 /\
      pEq P0 (tpapp kI k F' a').
  Proof.
    unfold parPack, paramPack. cbn [pTmEq]. intros ((_ & HFa) & (_ & HFa') & _ & Hx) ha ha'.
    destruct (HFa D _ (wren_id D Hw) a ha) as [P [[XP] EP]].
    destruct (HFa D _ (wren_id D Hw) a' ha') as [R [[XR] _]].
    destruct (HFa' D _ (wren_id D Hw) a' ha') as [P1 [[XP1] _]].
    destruct (Hx D _ (wren_id D Hw) a' ha') as [R' [[XR'] ER']].
    rewrite ren_id in XP, EP, XR, XP1, XR', ER'.
    pose proof (PE_eq1 _ _ _ (LRl_conv _ _ _ _ _ _ _ XR' XR (LRl_tyrefl _ _ _ _ _ XR')) ER') as ER.
    pose proof (PE_eq1 _ _ _ (PackEq_sym _ _ (LRl_conv _ _ _ _ _ _ _ XP XR (EP a' ha'))) ER) as E0.
    destruct (LRl_level (rank k) _ (rank k) _ _ _ _ (le_n _) (rank_parT kI k) (le_n _) XP) as [P0 (X0 & C0)].
    destruct (LRl_level (rank k) _ (rank k) _ _ _ _ (le_n _) (rank_parT kI k) (le_n _) XP1) as [Q0 (Y0 & _)].
    exists P0, Q0. splits; [exact X0 | exact Y0 | exact (PE_eq1 _ _ _ C0 E0)].
  Qed.
End Family.

(** ** Elements *)

Lemma f_cong_plam G I I' T T' kI k : VTyEq G I I' kI -> VTmEq (evar I kI :: G) T T' (tsort k) (usort k) ->
  VCst G I T kI k -> VCst G I T' kI k ->
  VTmEq G (tplam kI k I T) (tplam kI k I' T') (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros VE VT VC VC'. pose proof (VTyEq_VTy _ _ _ _ VE) as VI.
  pose proof (VTy_param _ _ _ k VI) as VP.
  vstart. cbn [subst]. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  destruct (VP D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  pose proof (par_at _ _ _ k _ _ _ VI Hw Hp Vl) as XP.
  exists (parPack D kI k (subst s I)). splits; [exact XP | exact (pEq_irr _ _ _ _ _ _ _ X0 XP E0) |].
  (* the syntax at the substitution *)
  destruct (VTyEq_at _ _ _ _ _ _ _ VE Hw Hp V) as [PA (_ & _ & _ & HiA & HiA' & HAA')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VE Hw Hp Vr) as [PAr (_ & _ & _ & _ & _ & HAs')].
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VI) Hw Hp V) as [PAl (_ & _ & _ & _ & _ & HAss')].
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA') as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VI Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VI Hw Hp Vr HiA' HAs') as W2.
  destruct (VTm_esc _ _ _ _ _ _ _ _ VT Hw1 Hp1 W1) as (TT & TT0 & TTT'). cbn [subst] in TT, TT0, TTT'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ VT) Hw2 Hp2 W2) as (TT' & _). cbn [subst] in TT'.
  pose proof (VCst_esc _ _ _ _ _ _ _ VI VC Hw Hp Vl) as Cs.
  pose proof (VCst_esc' _ _ _ _ _ _ _ _ VI VC' Hw Hp Vr HiA' HAs') as Cs'.
  pose proof (VCst_esc' _ _ _ _ _ _ _ _ VI VC' Hw Hp Vr HiA (tyeq_sym _ _ _ _ HAss')) as Cs0.
  pose proof (ty_plam _ _ _ _ _ HiA TT (tyeq_phase_sharp _ _ _ _ Cs)) as TF.
  pose proof (ty_conv _ _ _ _ _ (ty_plam _ _ _ _ _ HiA' TT' (tyeq_phase_sharp _ _ _ _ Cs'))
                (tyeq_sym _ _ _ _ (tyeq_param _ _ _ _ k HAA' (param_isty _ _ _ k HiA) (param_isty _ _ _ k HiA'))))
    as TF'.
  pose proof (cong_plam _ _ _ _ _ _ _ HAA' TTT' (tyeq_phase_sharp _ _ _ _ Cs) (tyeq_phase_sharp _ _ _ _ Cs0)) as TFF.
  (* the semantic families *)
  assert (HF : forall E r (w : wren E r D), exists P, LRl (rank kI) E (ren r (subst s I)) kI P)
    by (intros E r w; destruct (VTy_ren _ _ _ _ _ _ E r VI Hw Hp Vl w) as [P (X & _)]; exists P; exact X).
  assert (Hmove : forall E r (w : wren E r D) P a, LRl (rank kI) E (ren r (subst s I)) kI P -> pTm P a ->
            exists P', LRl (rank kI) E (ren r (subst s' I)) kI P' /\ pTm P' a).
  { intros E r w P a X h. destruct (VTy_ren _ _ _ _ _ _ E r VI Hw Hp Vr w) as [P' (X' & _)].
    exists P'. split; [exact X'|].
    exact (PE_tm1 _ _ _ (LRl_conv _ _ _ _ _ _ _ X X' (VTyEq_ren _ _ _ _ _ _ _ E r (f_tyeq_refl _ _ _ VI) Hw Hp V w P X)) h). }
  unfold parPack, paramPack. cbn [pTmEq]. unfold famTmEq. splits.
  - apply plam_famTm; try assumption; [apply tyeq_refl; exact HiA |].
    exact (Cst_fam _ _ _ _ _ _ _ VI VC Hw Hp Vl).
  - apply plam_famTm; try assumption.
    intros E r w a b P X ha hb. destruct (Hmove E r w P a X ha) as [P' (X' & ha')].
    destruct (Hmove E r w P b X hb) as [P'' (X'' & hb')].
    exact (Cst_fam _ _ _ _ _ _ _ VI VC' Hw Hp Vr E r w a b P' X' ha' (pTm_irr _ _ _ _ _ _ _ X'' X' hb')).
  - exact TFF.
  - apply plam_cross; try assumption; [apply tyeq_refl; exact HiA |].
    intros E r w a P X ha.
    destruct (V_body _ _ _ _ _ _ _ _ _ _ _ VI VT Hw Hp V (HAF_refl _ _ _ _ _ _ VI Hw Hp V) E r w a a P X
                (LRl_tmrefl _ _ _ _ _ _ X ha)) as [Q (XQ & _ & HQ)].
    cbn [subst ren] in XQ. unfold inst1 in XQ. cbn [subst] in XQ.
    destruct (univ_elem _ _ _ _ _ (rel_usort k) XQ HQ) as [Q0 (XQ0 & EQ0 & _)].
    exists Q0. split; assumption.
Qed.

Lemma f_plam G I T kI k : VTy G I kI -> VTm (evar I kI :: G) T (tsort k) (usort k) -> VCst G I T kI k ->
  VTm G (tplam kI k I T) (tparam kI k I) (kpi kI (usort k)).
Proof. intros VI VT VC. exact (f_cong_plam _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VI) VT VC VC). Qed.

(** ** Application *)

(** The family and the argument at a substitution. *)
Lemma papp_parts G I F F' a a' kI k D s s' : VTy G I kI -> VTmEq G F F' (tparam kI k I) (kpi kI (usort k)) ->
  VTmEq G a a' I kI -> wf D -> haspred D -> VSubEq D s s' G ->
  pTmEq (parPack D kI k (subst s I)) (subst s F) (subst s' F') /\
  (forall (Hw : wf D), pTm (parPI D (subst s I) kI (S (parL kI k)) D (fun n => n) (wren_id D Hw)) (subst s a) /\
     pTm (parPI D (subst s I) kI (S (parL kI k)) D (fun n => n) (wren_id D Hw)) (subst s' a')).
Proof.
  intros VI VF Va Hw Hp V. pose proof (par_at _ _ _ k _ _ _ VI Hw Hp V) as XP.
  destruct (VF D s s' Hw Hp V) as [P (X & _ & H)]. cbn [subst] in X.
  split; [exact (pTmEq_irr _ _ _ _ _ _ _ _ X XP H) |]. intros Hw'.
  destruct (VI D s s' Hw Hp V) as [PA (XA & _)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Haa) as [ha ha'].
  split; apply (parPI_id _ _ _ k Hw' PA); assumption.
Qed.

Lemma f_cong_papp G I F F' a a' kI k : VTy G I kI -> VTmEq G F F' (tparam kI k I) (kpi kI (usort k)) ->
  VTmEq G a a' I kI -> VTmEq G (tpapp kI k F a) (tpapp kI k F' a') (tsort k) (usort k).
Proof.
  intros VI VF Va. vstart. cbn [subst].
  destruct (papp_parts _ _ _ _ _ _ _ _ _ _ _ VI VF Va Hw Hp V) as [HFF Ha].
  destruct (Ha Hw) as [ha ha'].
  destruct (papp_at D kI k (subst s I) Hw _ _ _ _ HFF ha ha') as [P0 [P1 (X0 & X1 & E0)]].
  pose proof (VTy_isty _ _ _ _ _ _ VI Hw Hp (VSubEq_refl_l _ _ _ _ V)) as HiI.
  destruct (VTm_esc _ _ _ _ _ _ _ _ VF Hw Hp V) as (TF & TF' & TFF). cbn [subst] in TF, TF', TFF.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa).
  apply (univ_intro D k _ _ P0 P1 Hw Hp X0 X1 E0).
  - exact (ty_papp _ _ _ _ _ _ HiI TF Ta).
  - exact (ty_papp _ _ _ _ _ _ HiI TF' Ta').
  - exact (cong_papp _ _ _ _ _ _ _ _ HiI TFF Taa).
Qed.

Lemma f_papp G I F a kI k : VTy G I kI -> VTm G F (tparam kI k I) (kpi kI (usort k)) -> VTm G a I kI ->
  VTm G (tpapp kI k F a) (tsort k) (usort k).
Proof. apply f_cong_papp. Qed.

Lemma f_param_beta G I T a kI k : VTy G I kI -> VTm (evar I kI :: G) T (tsort k) (usort k) -> VCst G I T kI k ->
  VTm G a I kI -> VTmEq G (tpapp kI k (tplam kI k I T) a) (inst1 T a) (tsort k) (usort k).
Proof.
  intros VI VT VC Va. apply f_red; [| exact (f_ty_subst _ _ _ _ _ _ _ VT Va)].
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  pose proof (VTy_isty _ _ _ _ _ _ VI Hw Hp Vl) as HiI.
  destruct (ext_ok D _ _ Hw Hp HiI) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VI Hw Hp Vl HiI (tyeq_refl _ _ _ HiI)) as W1.
  destruct (VTm_esc _ _ _ _ _ _ _ _ VT Hw1 Hp1 W1) as (TT & _). cbn [subst] in TT.
  pose proof (tyeq_phase_sharp _ _ _ _ (VCst_esc _ _ _ _ _ _ _ VI VC Hw Hp Vl)) as Cs.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  rewrite subst_inst1. cbn [subst].
  apply red1; [apply r_pbeta | apply (ty_papp _ (subst s I)); [exact HiI | apply ty_plam; assumption | exact Ta] |
    exact (ty_subst _ _ _ _ _ _ _ TT Ta) | apply param_beta; assumption].
Qed.

(** The decodings of a family at two arguments are equal types. *)
Lemma f_tyeq_param_irr G I F a b kI k : VTy G I kI -> VTm G F (tparam kI k I) (kpi kI (usort k)) ->
  VTm G a I kI -> VTm G b I kI -> VTyEq G (tpapp kI k F a) (tpapp kI k F b) k.
Proof.
  intros VI VF Va Vb. vstart. cbn [subst].
  destruct (papp_parts _ _ _ _ _ _ _ _ _ _ _ VI VF Va Hw Hp V) as [HFF Ha].
  destruct (papp_parts _ _ _ _ _ _ _ _ _ _ _ VI VF Vb Hw Hp V) as [_ Hb].
  destruct (Ha Hw) as [ha _]. destruct (Hb Hw) as [hb hb'].
  destruct (papp_at D kI k (subst s I) Hw _ _ _ _ HFF ha hb') as [P0 [_ (X0 & _ & E0)]].
  destruct (papp_at D kI k (subst s I) Hw _ _ _ _ HFF hb hb') as [Q0 [_ (Y0 & _ & _)]].
  exists P0, Q0. splits; assumption.
Qed.
