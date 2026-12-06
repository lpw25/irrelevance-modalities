(** * Phase c, fundamental lemma: shape transparency and [∀].

    At phase c the term formers that shape transparency makes the
    identity reduce away ([r_Lam_st], [r_inst_st], ...), and the type
    formers [♭], [♯], [∀], [∃] are erased by the phase-e reduction of
    types. A construct is therefore valid when its reduct is, at the type
    that shape transparency identifies with its own. This file has the
    generic tools (anti-reduction and conversion at every world, error
    points) and the [∀] rules; [♭], [♯], [∃] follow the same pattern. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NFund0 NFund4 CTy CNf CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundSort CFundFall CFundSig ShapeTransparency.

(** ** Typed reduction at every world *)

Definition RedAtC (G : ctx) (t t' A : tm) (k : kind) : Prop :=
  ~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G ->
    redTmC D (subst s t) (subst s t') (subst s A) k.

Lemma VTmEqC_red_l G t t' u A k : RedAtC G t t' A k -> VTmEqC G t' u A k -> VTmEqC G t u A k.
Proof.
  intros R Vt. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (proj2 (LRC_anti _ _ _ _ X _ _ (R Hn D s s' Hw Hp V) h)) H).
Qed.

Lemma VTmEqC_red_r G t u u' A k : RedAtC G u u' A k -> VTmEqC G t u' A k -> VTmEqC G t u A k.
Proof.
  intros R Vt. apply VTmEqC_sym. apply (VTmEqC_red_l _ _ u'); [exact R | apply VTmEqC_sym; exact Vt].
Qed.

Lemma VTmEqC_red2 G t t' u u' A k : RedAtC G t t' A k -> RedAtC G u u' A k -> VTmEqC G t' u' A k ->
  VTmEqC G t u A k.
Proof. intros R1 R2 V. exact (VTmEqC_red_l _ _ _ _ _ _ R1 (VTmEqC_red_r _ _ _ _ _ _ R2 V)). Qed.

(** Types at every world. *)
Definition TyW (G : ctx) (B : tm) (k : kind) : Prop :=
  ~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G ->
    isty D (subst s B) k /\ tyeq D (subst s B) (subst s' B) k.

Lemma TyW_isty G B k : isty G B k -> TyW G B k.
Proof. intros HB _ D s s' Hw Hp V. exact (subst_isty_c _ _ _ Hw Hp _ _ _ HB V). Qed.

Lemma TyW_tm G t u B k : VTmEqC G t u B k -> TyW G B k.
Proof.
  intros Vt Hn D s s' Hw Hp V. destruct (Vt Hn D s s' Hw Hp V) as [P (X & E & _)].
  split; [exact (proj2 (proj2 (LRC_wf _ _ _ _ X))) | exact (LRC_pEq _ _ _ _ _ X E)].
Qed.

Lemma TyW_inst G A kA B k e : TyW (evar A kA :: G) B k -> VTmC G e A kA -> TyW G (inst1 B e) k.
Proof.
  intros HB Ve Hn D s s' Hw Hp V. rewrite !subst_inst1'.
  exact (HB (notPe_var' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Ve)).
Qed.

Lemma RedAtC_conv G t u A B k k' : RedAtC G t u A k' -> kleq k k' -> TyW G B k ->
  (~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G -> tyeq D (subst s A) (subst s B) k') ->
  RedAtC G t u B k.
Proof.
  intros R L HB E Hn D s s' Hw Hp V.
  exact (redTmC_lowerk _ _ _ _ _ _ L (proj1 (HB Hn D s s' Hw Hp V)) (redTmC_conv _ _ _ _ _ _ (R Hn D s s' Hw Hp V) (E Hn D s s' Hw Hp V))).
Qed.

(** ** Conversion at every world, with a change of sort *)

Lemma kleq_refl' k : kleq k k.
Proof. destruct k; cbn; auto. Qed.

Lemma lift_pack D A k kk P : LRC D A k P -> kleq k kk -> notP k \/ k = kk ->
  exists Q, LRC D A kk Q /\ forall t u, pTmEq P t u <-> pTmEq Q t u.
Proof.
  intros X L Hk. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & HA).
  destruct (packability _ _ _ Hp (isty_kleq _ _ _ _ L HA)) as [Q Y]. exists Q. split; [exact Y|].
  destruct Hk as [Hk | <-].
  - exact (proj2 (LRC_kind _ _ _ _ _ _ (KC_of _ _ _ _ L Hk Hw Hp HA) X Y)).
  - pose proof (LRC_irrel _ _ _ _ X _ Y) as PQ. intros t u. split; [apply PE_tmeq1 | apply PE_tmeq2]; exact PQ.
Qed.

Lemma VTmEqC_conv_w G t u A B k k' kk : VTmEqC G t u A k -> kleq k kk -> kleq k' kk ->
  notP k \/ k = kk -> notP k' \/ k' = kk ->
  (~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G ->
     tyeq D (subst s B) (subst s' B) k' /\ tyeq D (subst s B) (subst s A) kk) ->
  VTmEqC G t u B k'.
Proof.
  intros Vt L1 L2 H1 H2 EB. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (EB Hn D s s' Hw Hp V) as [EBB EBA].
  destruct (packability _ _ _ Hp (proj1 (c_tyeq_isty _ _ _ _ Hp EBB))) as [Q Y].
  exists Q. split; [exact Y|]. split; [exact (LRC_pEq_complete _ _ _ _ Y _ EBB)|].
  destruct (lift_pack _ _ _ _ _ X L1 H1) as [PA (XA & IA)].
  destruct (lift_pack _ _ _ _ _ Y L2 H2) as [QB (YB & IB)].
  pose proof (LRC_conv _ _ _ _ _ _ YB XA (LRC_pEq_complete _ _ _ _ YB _ EBA)) as PE.
  apply IB. apply (PE_tmeq2 _ _ _ _ PE). apply IA. exact H.
Qed.

Lemma kpi_ok kA k : notP k \/ k = kpi kA k.
Proof. destruct k; [left; exact I | left; exact I | right; reflexivity]. Qed.

(** ** Error points and substitution *)

Lemma st_star G : VTmC G tstar tempty kP.
Proof.
  vstartC. cbn [subst].
  assert (HE : isty D tempty kP) by exact (decode _ _ _ (ty_emptyform _ Hw)).
  destruct (packability _ _ _ Hp HE) as [P X]. exists P. split; [exact X|].
  split; [exact (LRC_pEq_complete _ _ _ _ X _ (tyeq_refl _ _ _ HE))|].
  pose proof (prop_star_c _ _ Hp HE) as T. exact (fall_prop _ _ _ _ _ X T T).
Qed.

Lemma ex_errtC G A A' kA : tyeq G A A' kA -> VTmEqC G (errt kA A) (errt kA A') A kA.
Proof. intros E. exact (sig_exfalso _ _ _ _ _ _ E (st_star G)). Qed.

Lemma f_errtC G A kA : isty G A kA -> VTmC G (errt kA A) A kA.
Proof. intros HA. exact (ex_errtC _ _ _ _ (tyeq_refl _ _ _ HA)). Qed.

Lemma subst_errtC s k A : subst s (errt k A) = errt k (subst s A).
Proof. reflexivity. Qed.

Lemma f_eq_subst2C G A k t u B k' a a' : VTmEqC (evar A k :: G) t u B k' -> VTmEqC G a a' A k ->
  VTmEqC G (inst1 t a) (inst1 u a') (inst1 B a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'.
  destruct (Va Hn D s s' Hw Hp V) as [PA (XA & EA & HA)].
  destruct (VB (notPe_var' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EA HA)) as [Q (Y & _ & H)].
  destruct (VB (notPe_var' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V (VTmEqC_refl_l _ _ _ _ _ Va)))
    as [Q' (Y' & E' & _)].
  exists Q'. split; [exact Y'|]. split; [exact E'|]. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Y _ Y') H).
Qed.

(** ** [∀] at a world *)

(** The body of a [Λ] at a world, with a convertible domain. *)
Lemma fall_body_at G A b1 b2 B kA k D s1 s2 F1 : isty G A kA -> ~ haspred G Pe ->
  VTmEqC (evar A kA :: G) b1 b2 B k -> VTmEqC (fall_irrctx G A kA) (wk b1) (ren (upr S) b1) (wk B) k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  wf D -> haspred D Pc -> VSubEqC D s1 s2 G -> isty D F1 kA -> tyeq D F1 (subst s1 A) kA ->
  typ (evar F1 kA :: D) (subst (ups s1) b1) (subst (ups s1) B) k /\
  isty (evar F1 kA :: D) (subst (ups s1) B) k /\
  tmeq (fall_irrctx D F1 kA) (wk (subst (ups s1) b1)) (ren (upr S) (subst (ups s1) b1)) (wk (subst (ups s1) B)) k /\
  tyeq (fall_irrctx D F1 kA) (wk (subst (ups s1) B)) (ren (upr S) (subst (ups s1) B)) k.
Proof.
  intros HA Hn Vb Vi Hc Hw Hp V HF EF. pose proof (VSubEqC_refl_l _ _ _ _ V) as V11.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V11 HF EF) as W.
  assert (Hw1 : wf (evar F1 kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ Vb) (notPe_var' _ _ _ Hn) Hw1 Hp1 W) as Tb.
  split; [exact Tb|]. split; [exact (c_typ_isty _ _ _ _ Hp1 Tb)|].
  split; [exact (fall_irr_at _ _ _ _ _ _ _ _ _ HA Hn Vi Hw Hp V11 HF EF)|].
  exact (fall_cst_at _ _ _ _ _ _ _ _ HA Hc Hw Hp V11 HF EF).
Qed.

(** The data of a [∀] type at a world. *)
Lemma fall_w G A B kA k D s s' : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  ~ haspred G Pe -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (fall_irrctx D (subst s A) kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k /\
  tyeq D (subst s (tfall kA k A B)) (subst s' (tfall kA k A B)) (kpi kA k).
Proof.
  intros HA HB Hc Hn Hw Hp V. destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA EA].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  destruct (HB (notPe_var' _ _ _ Hn) _ _ _ Hw1 (hp_var _ _ _ _ Hp) W) as [IB EB].
  pose proof (fall_cst_at _ _ _ _ _ _ _ _ HA Hc Hw Hp (VSubEqC_refl_l _ _ _ _ V) IA (tyeq_refl _ _ _ IA)) as C1.
  pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr. pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA Vr)) as IA'.
  pose proof (fall_cst_at _ _ _ _ _ _ _ _ HA Hc Hw Hp Vr IA' (tyeq_refl _ _ _ IA')) as C2.
  split; [exact IA|]. split; [exact IB|]. split; [exact C1|]. cbn [subst].
  exact (tyeq_fall_cong_c' _ _ _ _ _ _ _ Hp Hw EA EB C1 C2).
Qed.

Lemma cst_sharp D F B kA k : tyeq (fall_irrctx D F kA) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk F) kA :: evar F kA :: D) (wk B) (ren (upr S) B) k.
Proof. intros H. apply tyeq_phase_sharp. exact H. Qed.

(** [Λ] reduces to its body at the error point. *)
Lemma Lam_red D F b B kA k : haspred D Pc -> isty D F kA -> isty (evar F kA :: D) B k -> typ (evar F kA :: D) b B k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk F) kA :: evar F kA :: D) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk F) kA :: evar F kA :: D) (wk B) (ren (upr S) B) k ->
  redTmC D (tLam kA k F b) (inst1 b (errt kA F)) (tfall kA k F B) (kpi kA k).
Proof.
  intros Hp HF HB Hb Hbc Hc. pose proof (errt_typ_c _ _ _ Hp HF) as Te.
  split; [apply reds_one, r_Lam_st; reflexivity|].
  split; [exact (ty_Lam _ _ _ _ _ _ HF Hb Hbc Hc)|].
  split; [exact (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) (ty_subst _ _ _ _ _ _ _ Hb Te))
                   (tyeq_sym _ _ _ _ (tyeq_st_fall _ _ _ _ _ _ Hp HF HB Hc Te)))|].
  exact (Lam_st _ _ _ _ _ _ _ Hp HF HB Hb Hbc Hc Te).
Qed.

(** An instantiation reduces to the instantiated term. *)
Lemma inst_red D F B f a kA k : haspred D Pc -> isty D F kA -> isty (evar F kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk F) kA :: evar F kA :: D) (wk B) (ren (upr S) B) k ->
  typ D f (tfall kA k F B) (kpi kA k) -> typ D a F kA -> redTmC D (tinst k f a) f (inst1 B a) k.
Proof.
  intros Hp HF HB Hc Hf Ha.
  split; [apply reds_one, r_inst_st; reflexivity|].
  split; [exact (ty_inst _ _ _ _ _ _ _ Hf Ha HB Hc)|].
  split; [exact (typ_lower _ _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Ha)
                   (ty_conv _ _ _ _ _ Hf (tyeq_st_fall _ _ _ _ _ _ Hp HF HB Hc Ha)))|].
  exact (st_inst_gen _ _ _ _ _ _ _ Hp Hf Ha HB Hc).
Qed.

(** ** [∀] at every world *)

Lemma Lam_at G A A' b B kA k : isty G A kA -> tyeq G A A' kA -> VTmC (evar A kA :: G) b B k ->
  VTmEqC (fall_irrctx G A kA) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  RedAtC G (tLam kA k A' b) (inst1 b (errt kA A')) (tfall kA k A B) (kpi kA k).
Proof.
  intros HA EAA Vb Vi Hc Hn D s s' Hw Hp V. pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA _].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EAA Vl) as EA'.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA')) as IA'.
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn Vb Vi Hc Hw Hp Vl IA' (tyeq_sym _ _ _ _ EA'))
    as (Tb & HB & Ir & Cs).
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn Vb Vi Hc Hw Hp Vl IA (tyeq_refl _ _ _ IA))
    as (_ & _ & _ & Cs0).
  pose proof (Lam_red _ _ _ _ _ _ Hp IA' HB Tb (tmeq_phase_sharp _ _ _ _ _ _ Ir) (cst_sharp _ _ _ _ _ Cs)) as R.
  rewrite subst_inst1, subst_errtC. cbn [subst].
  apply (redTmC_conv _ _ _ _ _ _ R).
  exact (tyeq_fall_cong_c' _ _ _ _ _ _ _ Hp Hw (tyeq_sym _ _ _ _ EA') (tyeq_refl _ _ _ HB) Cs Cs0).
Qed.

Lemma inst_at G f a a0 A B kA k : VTmC G f (tfall kA k A B) (kpi kA k) -> VTmC G a A kA -> VTmC G a0 A kA ->
  isty G A kA -> TyW (evar A kA :: G) B k -> tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  RedAtC G (tinst k f a) f (inst1 B a0) k.
Proof.
  intros Vf Va Va0 HA HB Hc Hn D s s' Hw Hp V.
  destruct (fall_w _ _ _ _ _ _ _ _ HA HB Hc Hn Hw Hp V) as (IA & IB & Cs & _).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vf Hn Hw Hp V) as Tf. cbn [subst] in Tf.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va0 Hn Hw Hp V) as Ta0.
  rewrite subst_inst1. cbn [subst].
  apply (redTmC_conv _ _ _ _ _ _ (inst_red _ _ _ _ _ _ _ Hp IA IB (cst_sharp _ _ _ _ _ Cs) Tf Ta)).
  exact (cst_inst _ _ _ _ _ _ _ Hp Cs Ta Ta0).
Qed.

(** Moving between [∀A.B] and [B[e/x]]. *)
Lemma fall_conv_to G A B e t u kA k : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k -> VTmC G e A kA ->
  VTmEqC G t u (inst1 B e) k -> VTmEqC G t u (tfall kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Ve Vt.
  apply (VTmEqC_conv_w _ _ _ _ _ _ _ (kpi kA k) Vt (kleq_kpi kA k) (kleq_refl' _) (kpi_ok kA k) (or_intror eq_refl)).
  intros Hn D s s' Hw Hp V. destruct (fall_w _ _ _ _ _ _ _ _ HA HB Hc Hn Hw Hp V) as (IA & IB & Cs & ET).
  split; [exact ET|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hn Hw Hp V) as Te.
  rewrite subst_inst1. cbn [subst]. exact (tyeq_st_fall _ _ _ _ _ _ Hp IA IB (cst_sharp _ _ _ _ _ Cs) Te).
Qed.

Lemma fall_conv_from G A B e t u kA k : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k -> VTmC G e A kA ->
  VTmEqC G t u (tfall kA k A B) (kpi kA k) -> VTmEqC G t u (inst1 B e) k.
Proof.
  intros HA HB Hc Ve Vt.
  apply (VTmEqC_conv_w _ _ _ _ _ _ _ (kpi kA k) Vt (kleq_refl' _) (kleq_kpi kA k) (or_intror eq_refl) (kpi_ok kA k)).
  intros Hn D s s' Hw Hp V. destruct (fall_w _ _ _ _ _ _ _ _ HA HB Hc Hn Hw Hp V) as (IA & IB & Cs & _).
  split; [exact (proj2 (TyW_inst _ _ _ _ _ _ HB Ve Hn D s s' Hw Hp V))|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hn Hw Hp V) as Te.
  rewrite subst_inst1. cbn [subst].
  exact (tyeq_sym _ _ _ _ (tyeq_st_fall _ _ _ _ _ _ Hp IA IB (cst_sharp _ _ _ _ _ Cs) Te)).
Qed.

(** Constancy of a [Λ]-body, at two arguments. *)
Lemma f_cst_substC G A b B kA k e e' :
  VTmEqC (fall_irrctx G A kA) (wk b) (ren (upr S) b) (wk B) k ->
  VTmC G e A kA -> VTmC G e' A kA -> VTmEqC G (inst1 b e) (inst1 b e') (inst1 B e) k.
Proof.
  intros Vi Ve Ve'. vstartC. rewrite !subst_inst1'.
  pose proof (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Ve) as V1.
  destruct (Ve' Hn D s s' Hw Hp V) as [P (X & E & H)].
  assert (V2 : VSubEqC D (scons (subst s e') (scons (subst s e) s)) (scons (subst s' e') (scons (subst s' e) s'))
                 (evar (wk A) kA :: evar A kA :: G)).
  { split; [rewrite !shift_scons; exact V1|]. exists P. rewrite !subst_wk1, !shift_scons. repeat split; assumption. }
  assert (Hn2 : ~ haspred (fall_irrctx G A kA) Pe) by (unfold fall_irrctx; apply notPe_restrc, notPe_var', notPe_var', Hn).
  destruct (Vi Hn2 D _ _ Hw Hp (conj V2 Hp)) as [Q (Y & EY & HY)].
  rewrite !subst_wk1, !shift_scons in Y, EY. rewrite subst_wk1, shift_scons, subst_scons2_uprS in HY.
  exists Q. split; [exact Y|]. split; [exact EY | exact HY].
Qed.

(** ** [Λ] *)

Lemma fall_Lam_core G A A' b b' B kA k : isty G A kA -> tyeq G A A' kA ->
  VTmEqC (evar A kA :: G) b b' B k ->
  VTmEqC (fall_irrctx G A kA) (wk b) (ren (upr S) b) (wk B) k ->
  VTmEqC (fall_irrctx G A kA) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmEqC G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros HA EAA Vb Vi Vi' Hc.
  pose proof (f_eq_subst2C _ _ _ _ _ _ _ _ _ Vb (ex_errtC _ _ _ _ EAA)) as V1.
  pose proof (fall_conv_to _ _ _ _ _ _ _ _ HA (TyW_tm _ _ _ _ _ Vb) Hc (f_errtC _ _ _ HA) V1) as V2.
  exact (VTmEqC_red2 _ _ _ _ _ _ _
           (Lam_at _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) (VTmEqC_refl_l _ _ _ _ _ Vb) Vi Hc)
           (Lam_at _ _ _ _ _ _ _ HA EAA (VTmEqC_refl_r _ _ _ _ _ Vb) Vi' Hc) V2).
Qed.

Lemma f_LamC G A b B kA k : isty G A kA -> VTmC (evar A kA :: G) b B k ->
  VTmEqC (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof. intros HA Vb Vi Hc. exact (fall_Lam_core _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) Vb Vi Vi Hc). Qed.

Lemma f_cong_LamC G A A' b b' B kA k : tyeq G A A' kA -> VTmEqC (evar A kA :: G) b b' B k ->
  tmeq (evar A kA :: G) b b' B k ->
  VTmEqC (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  VTmEqC (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmEqC G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros EAA Vb Tb Vi Vi' Hc. pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Tb))) as HA.
  exact (fall_Lam_core _ _ _ _ _ _ _ _ HA EAA Vb Vi Vi' Hc).
Qed.

(** ** Instantiation *)

Lemma fall_inst_core G f f' a a' A B kA k : VTmEqC G f f' (tfall kA k A B) (kpi kA k) ->
  VTmC G a A kA -> VTmC G a' A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmEqC G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va Va' HB Hc. pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) as HA.
  pose proof (TyW_isty _ _ _ HB) as HBw.
  pose proof (fall_conv_from _ _ _ _ _ _ _ _ HA HBw Hc Va Vf) as V1.
  exact (VTmEqC_red2 _ _ _ _ _ _ _
           (inst_at _ _ _ _ _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ Vf) Va Va HA HBw Hc)
           (inst_at _ _ _ _ _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ Vf) Va' Va HA HBw Hc) V1).
Qed.

Lemma f_instC G f a A B kA k : VTmC G f (tfall kA k A B) (kpi kA k) -> VTmC G a A kA ->
  isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G (tinst k f a) (inst1 B a) k.
Proof. intros Vf Va HB Hc. exact (fall_inst_core _ _ _ _ _ _ _ _ _ Vf Va Va HB Hc). Qed.

Lemma f_cong_instC G f f' a a' A B kA k : VTmEqC G f f' (tfall kA k A B) (kpi kA k) ->
  VTmEqC G a a' A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmEqC G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va HB Hc.
  exact (fall_inst_core _ _ _ _ _ _ _ _ _ Vf (VTmEqC_refl_l _ _ _ _ _ Va) (VTmEqC_refl_r _ _ _ _ _ Va) HB Hc).
Qed.

Lemma f_fall_irrC G A B f a b kA k : haspred G Pc -> VTmC G f (tfall kA k A B) (kpi kA k) ->
  isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G b A kA ->
  VTmEqC G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof. intros _ Vf HB Hc Va Vb. exact (fall_inst_core _ _ _ _ _ _ _ _ _ Vf Va Vb HB Hc). Qed.

(** [ST-Tm] for instantiation. *)
Lemma f_st_instC G A B g a kA k : VTmC G g (tfall kA k A B) (kpi kA k) -> VTmC G a A kA ->
  isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G g (inst1 B a) k -> VTmEqC G (tinst k g a) g (inst1 B a) k.
Proof.
  intros Vg Va HB Hc Vg'. pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) as HA.
  exact (VTmEqC_red_l _ _ _ _ _ _ (inst_at _ _ _ _ _ _ _ _ Vg Va Va HA (TyW_isty _ _ _ HB) Hc) Vg').
Qed.

(** ** [β] and [η] *)

Lemma f_fall_betaC G A b B a kA k : isty G A kA -> VTmC (evar A kA :: G) b B k ->
  VTmEqC (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmEqC G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros HA Vb Vi Hc Va. pose proof (TyW_tm _ _ _ _ _ Vb) as HBw.
  pose proof (f_LamC _ _ _ _ _ _ HA Vb Vi Hc) as VL.
  pose proof (f_errtC _ _ _ HA) as Ve.
  pose proof (fall_conv_from _ _ _ _ _ _ _ _ HA HBw Hc Va VL) as VL'.
  pose proof (VTmEqC_red_l _ _ _ _ _ _ (inst_at _ _ _ _ _ _ _ _ VL Va Va HA HBw Hc) VL') as E1.
  pose proof (f_cst_substC _ _ _ _ _ _ _ _ Vi Va Ve) as E3.
  assert (R : RedAtC G (tLam kA k A b) (inst1 b (errt kA A)) (inst1 B a) k).
  { apply (RedAtC_conv _ _ _ _ _ _ _ (Lam_at _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) Vb Vi Hc) (kleq_kpi kA k)
             (TyW_inst _ _ _ _ _ _ HBw Va)).
    intros Hn D s s' Hw Hp V. destruct (fall_w _ _ _ _ _ _ _ _ HA HBw Hc Hn Hw Hp V) as (IA & IB & Cs & _).
    pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
    rewrite subst_inst1. cbn [subst]. exact (tyeq_st_fall _ _ _ _ _ _ Hp IA IB (cst_sharp _ _ _ _ _ Cs) Ta). }
  pose proof (VTmEqC_red_l _ _ _ _ _ _ R (VTmEqC_refl_r _ _ _ _ _ E3)) as E2.
  exact (VTmEqC_trans _ _ _ _ _ _ E1 (VTmEqC_trans _ _ _ _ _ _ E2 (VTmEqC_sym _ _ _ _ _ E3))).
Qed.

Lemma inst1_tinst0 k f e : inst1 (tinst k (wk f) (tvar 0)) e = tinst k f e.
Proof. unfold inst1. cbn [subst scons]. fold (inst1 (wk f) e). rewrite inst1_wk. reflexivity. Qed.

Lemma f_fall_etaC G A B f g kA k : isty G A kA ->
  VTmC G f (tfall kA k A B) (kpi kA k) -> VTmC G g (tfall kA k A B) (kpi kA k) ->
  VTmEqC (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmEqC G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros HA Vf Vg Vfg Hc. pose proof (TyW_tm _ _ _ _ _ Vfg) as HBw.
  pose proof (f_errtC _ _ _ HA) as Ve.
  pose proof (f_eq_substC _ _ _ _ _ _ _ _ Vfg Ve) as V1. rewrite !inst1_tinst0 in V1.
  apply (fall_conv_to _ _ _ _ _ _ _ _ HA HBw Hc Ve).
  pose proof (VTmEqC_red_l _ _ _ _ _ _ (inst_at _ _ _ _ _ _ _ _ Vf Ve Ve HA HBw Hc)
                (fall_conv_from _ _ _ _ _ _ _ _ HA HBw Hc Ve Vf)) as Ef.
  pose proof (VTmEqC_red_l _ _ _ _ _ _ (inst_at _ _ _ _ _ _ _ _ Vg Ve Ve HA HBw Hc)
                (fall_conv_from _ _ _ _ _ _ _ _ HA HBw Hc Ve Vg)) as Eg.
  exact (VTmEqC_trans _ _ _ _ _ _ (VTmEqC_sym _ _ _ _ _ Ef) (VTmEqC_trans _ _ _ _ _ _ V1 Eg)).
Qed.

(** ** Reductions whose reduct is typed by its relation *)

Definition RedAtW (G : ctx) (t t' A : tm) (k : kind) : Prop :=
  ~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G ->
    reds phc (subst s t) (subst s t') /\ typ D (subst s t) (subst s A) k /\
    tmeq D (subst s t) (subst s t') (subst s A) k.

Lemma VTmEqC_red_lw G t t' u A k : RedAtW G t t' A k -> VTmEqC G t' u A k -> VTmEqC G t u A k.
Proof.
  intros R Vt. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
  destruct (R Hn D s s' Hw Hp V) as (R1 & T1 & E1).
  pose proof (conj R1 (conj T1 (conj (LRC_pTm _ _ _ _ _ X h) E1))) as RR.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (proj2 (LRC_anti _ _ _ _ X _ _ RR h)) H).
Qed.

Lemma TyW_tyeq G C C' k : tyeq G C C' k -> TyW G C k.
Proof.
  intros E Hn D s s' Hw Hp V. pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ (tyeq_l _ _ _ _ E) V) as E'.
  split; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp E')) | exact E'].
Qed.
