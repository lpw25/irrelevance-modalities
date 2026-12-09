(** * Layer C, fundamental lemma: [∀].

    At a [¶]-world the type [∀(i:A).B] reduces to [B] at the error point
    of [A], its elements [Λi.b] to [b] there, and [f • a] to [f]. The
    constancy premise of [∀] makes the shape of [B] the same at every
    point of [A]: semantically, its validity relates [B[a]] and [B[e]]
    for any two valid points; syntactically, it is the premise of the
    shape-transparency rule.

    The type-level results are proved once for both binder types, [∀]
    and [∃], which reduce alike; [CFundEx] instantiates them at [∃]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST.

(** ** Constancy and irrelevance contexts *)

(** The context of the constancy and irrelevance premises of a binder over [A]. *)
Definition cctx (G : ctx) (A : tm) (kA : kind) : ctx := erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G.

Lemma cctx_sub G A kA D s s' : isty G A kA -> wf D -> haspred D -> VSubC D s s' G ->
  wf (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) /\
  VSubC (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s)) (ups (ups s')) (cctx G A kA).
Proof.
  intros HA Hw Hp V.
  pose proof (VSubC_up _ _ _ _ _ _ HA Hw Hp V) as V1. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (VSubC_up _ _ _ _ _ _ HA1 Hw1 Hp1 V1) as V2. pose proof (wf_extC _ _ _ _ _ _ HA1 Hw1 Hp1 V1) as Hw2.
  rewrite subst_wk in V2, Hw2.
  split; [exact Hw2 | split; [exact (VSubC_lock Msharp _ _ _ _ V2) | exact (hp_var _ _ _ Hp1)]].
Qed.

(** The constancy premise at a world. *)
Lemma cst_at G A B kA k D s s' : isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  wf D -> haspred D -> VSubC D s s' G ->
  tyeq (cctx D (subst s A) kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros HA C Hw Hp V. destruct (cctx_sub _ _ _ _ _ _ HA Hw Hp V) as [Hw2 V2].
  pose proof (subst_tyeq_c _ _ _ Hw2 (hp_var _ _ _ (hp_var _ _ _ Hp)) _ _ _ _ C (VSubC_refl_l _ _ _ _ V2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T. apply tyeq_phase_sharp, tyeq_wkr. exact T.
Qed.

(** The irrelevance premise at a world. *)
Lemma irr_at G A b B kA k D s s' : isty G A kA ->
  tmeq (cctx G A kA) (wk b) (ren (upr S) b) (wk B) k -> wf D -> haspred D -> VSubC D s s' G ->
  tmeq (cctx D (subst s A) kA) (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s) B)) k.
Proof.
  intros HA C Hw Hp V. destruct (cctx_sub _ _ _ _ _ _ HA Hw Hp V) as [Hw2 V2].
  pose proof (subst_tmeq_c _ _ _ Hw2 (hp_var _ _ _ (hp_var _ _ _ Hp)) _ _ _ _ _ C (VSubC_refl_l _ _ _ _ V2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T. apply tmeq_phase_sharp, eq_wkr. exact T.
Qed.

(** Constancy transported along equal domains and families, at a [¶]-world. *)
Lemma cst_cong D A A' B B' kA k : haspred D -> tyeq D A A' kA -> tyeq (evar A kA :: D) B B' k ->
  tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx D A' kA) (wk B') (ren (upr S) B') k.
Proof.
  intros Hp EA EB C. destruct (c_tyeq_isty _ _ _ _ Hp EA) as [HA HA'].
  pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1. pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  assert (wL : wren (cctx D A kA) (fun n => n) (evar (wk A) kA :: evar A kA :: D)).
  { exact (wren_comp _ _ _ _ _ (wren_wkr _ (wf_lock _ Msharp Hw2)) (wren_sharp_in _ Hw2)). }
  pose proof (wren_comp _ _ _ _ _ wL (wren_wk1 _ _ _ Hw2)) as w1.
  pose proof (wren_comp _ _ _ _ _ wL (wren_up_isty _ _ _ _ _ HA1 (wren_wk1 _ _ _ Hw1))) as w2.
  pose proof (ren_tyeq _ _ _ _ _ _ EB w1) as E1. pose proof (ren_tyeq _ _ _ _ _ _ EB w2) as E2.
  assert (H : tyeq (cctx D A kA) (wk B') (ren (upr S) B') k).
  { exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ E1) (tyeq_trans _ _ _ _ _ C E2)). }
  exact (cst_conv _ _ _ _ _ _ HA' (tyeq_sym _ _ _ _ EA) H).
Qed.

(** ** Substitution of related arguments *)

Lemma f_tyeq_subst2C G A kA B B' k a a' : VTyEqC (evar A kA :: G) B B' k -> VTmEqC G a a' A kA ->
  VTyEqC G (inst1 B a) (inst1 B' a') k.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  exact (VB D _ _ Hw Hp (VSubC_ext _ _ _ _ _ _ _ _ _ V X E H)).
Qed.

Lemma f_eq_subst2C G A kA t u B k a a' : VTmEqC (evar A kA :: G) t u B k -> VTmEqC G a a' A kA ->
  VTmEqC G (inst1 t a) (inst1 u a') (inst1 B a) k.
Proof.
  intros Vt Va. vstartC. rewrite !subst_inst1'. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (Vt D _ _ Hw Hp (VSubC_ext _ _ _ _ _ _ _ _ _ V X E H)) as [Q (Y & _ & HY)].
  destruct (Vt D _ _ Hw Hp (VSubC_inst _ _ _ _ _ _ _ Hw Hp V (VTmEqC_refl_l _ _ _ _ _ Va))) as [Q' (Y' & EY' & _)].
  exists Q'. split; [exact Y'|]. split; [exact EY'|]. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Y _ Y') HY).
Qed.

(** ** Semantic constancy and irrelevance *)

Definition VCstC (G : ctx) (A B : tm) (kA k : kind) : Prop := VTyEqC (cctx G A kA) (wk B) (ren (upr S) B) k.

Definition VIrrC (G : ctx) (A b B : tm) (kA k : kind) : Prop :=
  VTmEqC (cctx G A kA) (wk b) (ren (upr S) b) (wk B) k.

(** Two points of the domain, as a substitution into [cctx G A kA]. *)
Lemma cctx_two G A kA D s s' a c : wf D -> haspred D -> VSubC D s s' G -> VTmC G a A kA -> VTmC G c A kA ->
  VSubC D (scons (subst s c) (scons (subst s a) s)) (scons (subst s' c) (scons (subst s' a) s')) (cctx G A kA).
Proof.
  intros Hw Hp V Va Vc. destruct (Va D s s' Hw Hp V) as [PA (XA & EA & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vc Hw Hp V XA) as Hc.
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V XA EA Ha) as V1.
  assert (XA' : LRC D (subst (scons (subst s a) s) (wk A)) kA PA) by (rewrite subst_wk1; exact XA).
  assert (EA' : pEq PA (subst (scons (subst s' a) s') (wk A))) by (rewrite subst_wk1; exact EA).
  exact (conj (VSubC_lock Msharp _ _ _ _ (VSubC_ext _ _ _ _ _ _ _ _ _ V1 XA' EA' Hc)) Hp).
Qed.

Lemma VCstC_inst G A B kA k a c : VCstC G A B kA k -> VTmC G a A kA -> VTmC G c A kA ->
  VTyEqC G (inst1 B a) (inst1 B c) k.
Proof.
  intros VC Va Vc. vstartC. rewrite !subst_inst1'.
  destruct (VC D _ _ Hw Hp (cctx_two _ _ _ _ _ _ _ _ Hw Hp V Va Vc)) as (v & N1 & N2).
  rewrite subst_wk1 in N1. rewrite subst_scons2_uprS in N2. exists v. split; [exact N1 | exact N2].
Qed.

Lemma VIrrC_inst G A b B kA k a c : VIrrC G A b B kA k -> VTmC G a A kA -> VTmC G c A kA ->
  VTmEqC G (inst1 b a) (inst1 b c) (inst1 B a) k.
Proof.
  intros VI Va Vc. vstartC. rewrite !subst_inst1'.
  destruct (VI D _ _ Hw Hp (cctx_two _ _ _ _ _ _ _ _ Hw Hp V Va Vc)) as [P (X & E & H)].
  rewrite subst_wk1 in X, E, H. rewrite subst_scons2_uprS in H.
  exists P. split; [exact X|]. split; [exact E | exact H].
Qed.

(** Validity of the family, from that of the constancy premise. *)
Lemma VCstC_ty G A B kA k : VCstC G A B kA k -> VTyC (evar A kA :: G) B k.
Proof.
  intros VC. vstartC. destruct V as [V0 (P & X & E & H)].
  assert (X' : LRC D (subst s (wk A)) kA P) by (rewrite subst_wk1; exact X).
  assert (E' : pEq P (subst s' (wk A))) by (rewrite subst_wk1; exact E).
  assert (V1 : VSubC D (scons (s 0) s) (scons (s' 0) s') (cctx G A kA)).
  { assert (V' : VSubC D s s' (evar A kA :: G)) by exact (conj V0 (ex_intro _ P (conj X (conj E H)))).
    exact (conj (VSubC_lock Msharp _ _ _ _ (VSubC_ext _ _ _ _ _ _ _ _ _ V' X' E' H)) Hp). }
  destruct (VC D _ _ Hw Hp V1) as (v & N1 & N2).
  assert (Eq1 : subst (scons (s 0) s) (wk B) = subst s B) by (rewrite subst_wk1; reflexivity).
  assert (Eq2 : subst (scons (s' 0) s') (ren (upr S) B) = subst s' B)
    by (rewrite subst_ren; apply subst_ext; intros [|n]; reflexivity).
  rewrite Eq1 in N1. rewrite Eq2 in N2. exists v. split; [exact N1 | exact N2].
Qed.

Lemma cctx_isty G A kA : wf (cctx G A kA) -> isty G A kA.
Proof.
  unfold cctx. intros W. pose proof (wf_inv_lock _ _ (wf_inv_restr _ W)) as W1.
  destruct (wf_inv_var _ _ _ W1) as [W2 _]. exact (proj2 (wf_inv_var _ _ _ W2)).
Qed.

(** ** Sorts *)

Lemma VTyEqC_kle G A B k k' : kle k k' -> VTyEqC G A B k -> VTyEqC G A B k'.
Proof.
  intros L VA. vstartC. destruct (VA D s s' Hw Hp V) as (v & N1 & N2).
  exists v. split; [exact (nfT_kle _ _ _ _ _ L N1) | exact (nfT_kle _ _ _ _ _ L N2)].
Qed.

Lemma VTmEqC_kpi kA G t u A k : VTmEqC G t u A k -> VTmEqC G t u A (kpi kA k).
Proof. destruct k; [apply VTmEqC_kle; [exact (kle_kpi kA _) | exact Logic.I] | exact (fun V => V)]. Qed.

Lemma VTmEqC_unkpi kA G t u A k :
  (forall D s s', wf D -> haspred D -> VSubC D s s' G -> isty D (subst s A) k /\ tyeq D (subst s A) (subst s' A) k) ->
  VTmEqC G t u A (kpi kA k) -> VTmEqC G t u A k.
Proof.
  destruct k as [i|]; [| intros _ V; exact V].
  intros HA Vt. vstartC. destruct (Vt D s s' Hw Hp V) as [Q (Y & _ & H)].
  destruct (HA D s s' Hw Hp V) as [HAs EA].
  pose proof (packability_canon _ _ _ Hp HAs) as X.
  pose proof (KC_of _ _ _ _ (kle_kpi kA (kT i)) Logic.I Hw Hp HAs) as K.
  eexists. split; [exact X|]. split; [exact (LRC_pEq_complete _ _ _ _ X _ EA)|].
  apply (proj2 (LRC_kind _ _ _ _ _ _ K X Y)). exact H.
Qed.

(** ** Binder types: [∀] and [∃]

    Both formers reduce to their family at the error point under [¶], so
    their types and codes are treated once, for a former [mk]. *)

(** The family at a world. *)
Lemma fam_at G A B kA k D s s' : isty G A kA -> VTyC (evar A kA :: G) B k -> wf D -> haspred D -> VSubC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k.
Proof.
  intros HA VB Hw Hp V. split; [exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V))|].
  destruct (VB _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) (VSubC_up _ _ _ _ _ _ HA Hw Hp V)) as (v & N & _).
  exact (nfT_isty _ _ _ _ N).
Qed.

Section BinderC.
  Variable mk : kind -> kind -> tm -> tm -> tm.
  Hypothesis Hred : forall ph kA k A B, strips ph = true -> red ph (mk kA k A B) (inst1 B (errt kA A)).
  Hypothesis Hsubst : forall s kA k A B, subst s (mk kA k A B) = mk kA k (subst s A) (subst (ups s) B).
  Hypothesis Hren : forall r kA k A B, ren r (mk kA k A B) = mk kA k (ren r A) (ren (upr r) B).
  Hypothesis Hform : forall G A B kA k, typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> typ G (mk kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Hypothesis Hst : forall G A B a kA k, haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> typ G a A kA -> tyeq G (mk kA k A B) (inst1 B a) (kpi kA k).
  Hypothesis Hcong : forall G A A' B B' kA k, tmeq G A A' (tsort kA) (usort kA) ->
    tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx G A' kA) (wk B') (ren (upr S) B') k ->
    tmeq G (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Hypothesis Hnfc : forall G kA k F B k' vF vB, kle (kpi kA k) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort k) (usort k) vB -> tyeq (cctx G F kA) (wk B) (ren (upr S) B) k ->
    nfcC G (mk kA k F B) k' (mk kA k vF vB).

  Lemma binder_nfT D A B kA k v : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
    tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> nfT D (inst1 B (errt kA A)) k v ->
    nfT D (mk kA k A B) (kpi kA k) v.
  Proof using All.
    intros Hp HA HB C N. destruct (binder_redTy mk Hred Hsubst Hform Hst _ _ _ _ _ Hp HA HB C) as (R & HX & _ & E).
    exact (nfT_anti _ _ _ _ (nfT_kle _ _ _ _ _ (kle_kpi kA k) N) _ R HX E).
  Qed.

  Lemma f_tyeq_binderC G A A' B B' kA k : isty G A kA -> tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> VTyEqC G A A' kA -> VTyEqC (evar A kA :: G) B B' k ->
    VTyEqC G (mk kA k A B) (mk kA k A' B') (kpi kA k).
  Proof using All.
    intros HA EA EB C VA VB.
    pose proof (f_tyeq_subst2C _ _ _ _ _ _ _ _ VB (f_errtC _ _ _ _ VA EA)) as VE.
    vstartC. destruct (VE D s s' Hw Hp V) as (v & N1 & N2). rewrite subst_inst1 in N1, N2.
    pose proof (VSubC_refl_r _ _ _ _ V) as Vr.
    pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA Vr) as EAr.
    destruct (c_tyeq_isty _ _ _ _ Hp EAr) as [HAr HA'r].
    pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
    pose proof (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ EB
                  (VSubC_up _ _ _ _ _ _ HA Hw Hp V)) as EBs.
    pose proof (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp Vr) (hp_var _ _ _ Hp) _ _ _ _ EB
                  (VSubC_up _ _ _ _ _ _ HA Hw Hp Vr)) as EBr.
    pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    pose proof (cst_cong _ _ _ _ _ _ _ Hp EAr EBr (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp Vr)) as Cr.
    exists v. rewrite !Hsubst. split.
    - exact (binder_nfT _ _ _ _ _ _ Hp HAs (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) EBs)) Cs N1).
    - apply (binder_nfT _ _ _ _ _ _ Hp HA'r); [| exact Cr | exact N2].
      exact (isty_ctx_conv _ _ _ _ _ _ (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) EBr)) HA'r (tyeq_sym _ _ _ _ EAr)).
  Qed.

  (** The binder type has the shape of its family at the error point. *)
  Lemma binder_errC G A B kA k : isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTyC G A kA -> VTyC (evar A kA :: G) B k -> VTyEqC G (mk kA k A B) (inst1 B (errt kA A)) (kpi kA k).
  Proof using All.
    intros HA C VA VB. pose proof (f_tyeq_subst2C _ _ _ _ _ _ _ _ VB (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA))) as VE.
    vstartC. destruct (VE D s s' Hw Hp V) as (v & N1 & N2). rewrite subst_inst1 in N1.
    destruct (fam_at _ _ _ _ _ _ _ _ HA VB Hw Hp V) as [HAs HBs].
    exists v. rewrite Hsubst. split; [| exact (nfT_kle _ _ _ _ _ (kle_kpi kA k) N2)].
    exact (binder_nfT _ _ _ _ _ _ Hp HAs HBs (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) N1).
  Qed.

  Lemma f_tyeq_st_binderC G A B a kA k : isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTyC G A kA -> VCstC G A B kA k -> VTmC G a A kA -> VTyEqC G (mk kA k A B) (inst1 B a) (kpi kA k).
  Proof using All.
    intros HA C VA VC Va. eapply VTyEqC_trans; [exact (binder_errC _ _ _ _ _ HA C VA (VCstC_ty _ _ _ _ _ VC))|].
    exact (VTyEqC_kle _ _ _ _ _ (kle_kpi kA k) (VCstC_inst _ _ _ _ _ _ _ VC (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA)) Va)).
  Qed.

  Lemma f_cong_binderC G A A' B B' kA k : tmeq G A A' (tsort kA) (usort kA) ->
    tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx G A' kA) (wk B') (ren (upr S) B') k ->
    VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
    VTmEqC G (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof using All.
    intros EA0 EB0 C C' VA VB. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HA.
    pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C')) as HA'.
    pose proof (f_tyeq_binderC _ _ _ _ _ _ _ HA (tyeq_decode _ _ _ _ EA0) (tyeq_decode _ _ _ _ EB0) C
                  (f_tyeq_decodeC _ _ _ _ VA) (f_tyeq_decodeC _ _ _ _ VB)) as VT.
    apply codeVC. intros D s s' Hw Hp V. rewrite !Hsubst.
    destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp V) as (TA & TA' & EAs & NA & _).
    pose proof (VSubC_up _ _ _ _ _ _ HA Hw Hp V) as VU. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
    destruct (codeVC_out _ _ _ _ _ _ _ VB Hw1 (hp_var _ _ _ Hp) VU) as (TB & TB' & EBs & NB & _).
    pose proof (tyeq_decode _ _ _ _ EAs) as EAt.
    pose proof (typ_ctx_conv _ _ _ _ _ _ _ TB' (decode _ _ _ TA') (tyeq_sym _ _ _ _ EAt)) as TB''.
    pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    pose proof (cst_at _ _ _ _ _ _ _ _ HA' C' Hw Hp (VSubC_refl_r _ _ _ _ V)) as Cs'.
    pose proof (Hform _ _ _ _ _ TA TB Cs) as T1. pose proof (Hform _ _ _ _ _ TA' TB'' Cs') as T2.
    split; [exact T1|]. split; [exact T2|].
    split; [exact (Hcong _ _ _ _ _ _ _ EAs EBs Cs Cs')|]. split.
    - apply nfK2_whnf_code; [exact T1 | exact T2|]. intros E r w. rewrite !Hren.
      pose proof (wren_haspred _ _ _ w Hp) as HpE.
      destruct (NA E r w) as (vA & nA1 & nA2). cbn [ren] in nA1, nA2.
      pose proof (ren_isty _ _ _ _ _ (decode _ _ _ TA) w) as HAr. pose proof (ren_isty _ _ _ _ _ (decode _ _ _ TA') w) as HA'r.
      destruct (NB _ _ (wren_up_isty _ _ _ _ _ HAr w)) as (vB & nB1 & nB2). cbn [ren] in nB1, nB2.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ nB2 HpE HA'r (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EAt) w)) as nB2'.
      exists (mk kA k vA vB). split.
      + apply Hnfc; [apply kle_refl | exact nA1 | exact nB1 | exact (cst_ren_st _ _ _ _ _ _ _ w (decode _ _ _ TA) Cs)].
      + apply Hnfc; [apply kle_refl | exact nA2 | exact nB2' | exact (cst_ren_st _ _ _ _ _ _ _ w (decode _ _ _ TA') Cs')].
    - pose proof (VTyEqC_K _ _ _ _ _ _ _ VT Hw Hp V) as K. rewrite !Hsubst in K. exact K.
  Qed.

  Lemma f_binderformC G A B kA k : typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTmC G A (tsort kA) (usort kA) -> VTmC (evar A kA :: G) B (tsort k) (usort k) ->
    VTmC G (mk kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof using All.
    intros TA TB C VA VB. exact (f_cong_binderC _ _ _ _ _ _ _ (eq_refl' _ _ _ _ TA) (eq_refl' _ _ _ _ TB) C C VA VB).
  Qed.
End BinderC.

(** ** The type [∀] *)

Section Fall.
  Let Hs s kA k A B : subst s (tfall kA k A B) = tfall kA k (subst s A) (subst (ups s) B). Proof. reflexivity. Defined.
  Let Hr r kA k A B : ren r (tfall kA k A B) = tfall kA k (ren r A) (ren (upr r) B). Proof. reflexivity. Defined.

  Lemma f_tyeq_fallC G A A' B B' kA k : isty G A kA -> tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> VTyEqC G A A' kA -> VTyEqC (evar A kA :: G) B B' k ->
    VTyEqC G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).
  Proof. exact (f_tyeq_binderC tfall r_fall_st Hs Hr ty_fallform st_fall_ty cong_fall nfcC_fall G A A' B B' kA k). Qed.

  Lemma f_tyeq_st_fallC G A B a kA k : isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTyC G A kA -> VCstC G A B kA k -> VTmC G a A kA -> VTyEqC G (tfall kA k A B) (inst1 B a) (kpi kA k).
  Proof. exact (f_tyeq_st_binderC tfall r_fall_st Hs Hr ty_fallform st_fall_ty cong_fall nfcC_fall G A B a kA k). Qed.

  Lemma f_cong_fallC G A A' B B' kA k : tmeq G A A' (tsort kA) (usort kA) ->
    tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx G A' kA) (wk B') (ren (upr S) B') k ->
    VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
    VTmEqC G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof. exact (f_cong_binderC tfall r_fall_st Hs Hr ty_fallform st_fall_ty cong_fall nfcC_fall G A A' B B' kA k). Qed.

  Lemma f_fallformC G A B kA k : typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTmC G A (tsort kA) (usort kA) -> VTmC (evar A kA :: G) B (tsort k) (usort k) ->
    VTmC G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof. exact (f_binderformC tfall r_fall_st Hs Hr ty_fallform st_fall_ty cong_fall nfcC_fall G A B kA k). Qed.
End Fall.

(** ** Reduction at a [¶]-world *)

Lemma redTmC_of_eq D t t' A k : haspred D -> reds phc t t' -> tmeq D t t' A k -> redTmC D t t' A k.
Proof.
  intros Hp R E. destruct (c_tmeq_typ _ _ _ _ _ Hp E) as [T1 T2].
  split; [exact R|]. split; [exact T1|]. split; [exact T2 | exact E].
Qed.

Lemma redTmC_conv D t t' A B k : redTmC D t t' A k -> tyeq D A B k -> redTmC D t t' B k.
Proof.
  intros (R & T1 & T2 & E) EAB. split; [exact R|].
  split; [exact (ty_conv _ _ _ _ _ T1 EAB)|]. split; [exact (ty_conv _ _ _ _ _ T2 EAB) | exact (eq_conv _ _ _ _ _ _ E EAB)].
Qed.

(** A reduction step that is a judgemental equality in [G] holds at every world. *)
Lemma RedAtC_of_eq G t t' A k : (forall s, red phc (subst s t) (subst s t')) -> tmeq G t t' A k -> RedAtC G t t' A k.
Proof.
  intros R E D s s' Hw Hp V. apply (redTmC_of_eq _ _ _ _ _ Hp (reds_one _ _ _ (R s))).
  exact (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E (VSubC_refl_l _ _ _ _ V)).
Qed.

(** Reducts are related when the redexes are. *)
Lemma LRC_red_eq D T k P t t' u u' : LRC D T k P -> redTmC D t t' T k -> redTmC D u u' T k -> pTm P t' -> pTm P u' ->
  pTmEq P t u -> pTmEq P t' u'.
Proof.
  intros X Rt Ru h1 h2 H.
  pose proof (LRC_anti_eq _ _ _ _ _ _ X Rt h1) as E1. pose proof (LRC_anti_eq _ _ _ _ _ _ X Ru h2) as E2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (LRC_tmsym _ _ _ _ _ _ X E1) (LRC_tmtrans _ _ _ _ _ _ _ X H E2)).
Qed.

(** Constancy gives equal instances. *)
Lemma cst_inst_c D A B kA k a b : haspred D -> tyeq (cctx D A kA) (wk B) (ren (upr S) B) k ->
  typ D a A kA -> typ D b A kA -> tyeq D (inst1 B a) (inst1 B b) k.
Proof. intros Hp C Ha Hb. exact (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ C) Ha Hb). Qed.

Lemma fam_isty_at G A B kA k D s s' : isty (evar A kA :: G) B k -> wf D -> haspred D -> VSubC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k.
Proof.
  intros HB Hw Hp V. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  split; [exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V))|].
  exact (proj1 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ HB (VSubC_up _ _ _ _ _ _ HA Hw Hp V))).
Qed.

Lemma Lam_redC D A b B kA k : haspred D -> isty D A kA -> typ (evar A kA :: D) b B k ->
  tmeq (cctx D A kA) (wk b) (ren (upr S) b) (wk B) k -> tyeq (cctx D A kA) (wk B) (ren (upr S) B) k ->
  redTmC D (tLam kA k A b) (inst1 b (errt kA A)) (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp HA Hb I C. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_Lam_st; reflexivity|].
  exact (Lam_st _ _ _ _ _ _ _ Hp HA (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) Hb) Hb I C (errt_typ_c _ _ _ Hp HA)).
Qed.

Lemma inst_redC D f a A B kA k : haspred D -> typ D f (tfall kA k A B) (kpi kA k) -> typ D a A kA ->
  isty (evar A kA :: D) B k -> tyeq (cctx D A kA) (wk B) (ren (upr S) B) k ->
  redTmC D (tinst k f a) f (inst1 B a) k.
Proof.
  intros Hp Tf Ta HB C. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_inst_st; reflexivity|].
  exact (st_inst_gen _ _ _ _ _ _ _ Hp Tf Ta HB C).
Qed.

Lemma inst_red_fallC D f a A B kA k : haspred D -> typ D f (tfall kA k A B) (kpi kA k) -> typ D a A kA ->
  isty (evar A kA :: D) B k -> tyeq (cctx D A kA) (wk B) (ren (upr S) B) k ->
  redTmC D (tinst k f a) f (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp Tf Ta HB C. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  destruct (inst_redC _ _ _ _ _ _ _ Hp Tf Ta HB C) as (R & _ & _ & E).
  apply (redTmC_of_eq _ _ _ _ _ Hp R).
  exact (eq_conv _ _ _ _ _ _ (tmeq_kleq _ _ _ _ _ _ (kleq_kpi kA k) E)
           (tyeq_sym _ _ _ _ (st_fall_ty _ _ _ _ _ _ Hp HA HB C Ta))).
Qed.

(** ** Elements of binder types

    At a [¶]-world the elements of [∀(i:A).B] and of [∃(i:A).B] are those
    of [B[a]], for any [a : A]. *)

Section BinderEl.
  Variable mk : kind -> kind -> tm -> tm -> tm.
  Hypothesis Hsubst : forall s kA k A B, subst s (mk kA k A B) = mk kA k (subst s A) (subst (ups s) B).
  Hypothesis Hform : forall G A B kA k, typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> typ G (mk kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Hypothesis Hst : forall G A B a kA k, haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> typ G a A kA -> tyeq G (mk kA k A B) (inst1 B a) (kpi kA k).

  Lemma VTmEqC_binder_out G f f' a A B kA k : isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    (forall D s s', wf D -> haspred D -> VSubC D s s' G ->
       typ D (subst s a) (subst s A) kA /\ tyeq D (subst s (inst1 B a)) (subst s' (inst1 B a)) k) ->
    VTmEqC G f f' (mk kA k A B) (kpi kA k) -> VTmEqC G f f' (inst1 B a) k.
  Proof using Hsubst Hst.
    intros HB C Ha Vf. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
    apply (VTmEqC_unkpi kA).
    { intros D s s' Hw Hp V. destruct (Ha D s s' Hw Hp V) as [_ E].
      split; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp E)) | exact E]. }
    apply (VTmEqC_conv_at _ _ _ (mk kA k A B)); [exact Vf|].
    intros D s s' Hw Hp V _ _. destruct (Ha D s s' Hw Hp V) as [Tas E].
    split; [| exact (tyeq_kleq _ _ _ _ _ (kleq_kpi kA k) E)].
    destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs]. rewrite subst_inst1, Hsubst.
    exact (tyeq_sym _ _ _ _ (Hst _ _ _ _ _ _ Hp HAs HBs (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) Tas)).
  Qed.

  Lemma VTmEqC_binder_in G t t' a A B kA k : isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    (forall D s s', wf D -> haspred D -> VSubC D s s' G -> typ D (subst s a) (subst s A) kA) ->
    VTmEqC G t t' (inst1 B a) k -> VTmEqC G t t' (mk kA k A B) (kpi kA k).
  Proof using Hsubst Hform Hst.
    intros HB C Ha Vt. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
    pose proof (decode _ _ _ (Hform _ _ _ _ _ (isty_code _ _ _ HA) (isty_code _ _ _ HB) C)) as HM.
    apply (VTmEqC_conv_at _ _ _ (inst1 B a)); [exact (VTmEqC_kpi kA _ _ _ _ _ Vt)|].
    intros D s s' Hw Hp V _ _. split; [| exact (proj2 (subst_isty_c _ _ _ Hw Hp _ _ _ HM V))].
    destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs]. rewrite subst_inst1, Hsubst.
    exact (Hst _ _ _ _ _ _ Hp HAs HBs (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) (Ha D s s' Hw Hp V)).
  Qed.
End BinderEl.

(** ** Elements of [∀] *)
Lemma f_cong_LamC G A A' b b' B kA k :
  tmeq G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k) ->
  tmeq (evar A kA :: G) b b' B k ->
  tmeq (cctx G A kA) (wk b) (ren (upr S) b) (wk B) k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  tyeq G A A' kA -> VTyEqC G A A' kA -> VTmEqC (evar A kA :: G) b b' B k ->
  VTmEqC G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros E0 Eb I C EA VA Vb. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HA.
  pose proof (f_errtC _ _ _ _ VA EA) as Ve.
  pose proof (VTmEqC_kpi kA _ _ _ _ _ (f_eq_subst2C _ _ _ _ _ _ _ _ _ Vb Ve)) as Vm.
  vstartC.
  pose proof (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V) as EF.
  pose proof (packability_canon _ _ _ Hp (proj1 (c_tyeq_isty _ _ _ _ Hp EF))) as X.
  destruct (Vm D s s' Hw Hp V) as [Q (Y & _ & HQ)].
  destruct (Ve D s s' Hw Hp V) as [PA (XA & EPA & He)].
  pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Eb (VSubC_ext _ _ _ _ _ _ _ _ _ V XA EPA He)) as Ebs.
  pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E0 V) as E0s.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  pose proof (subst_tmeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ _ Eb
                (VSubC_up _ _ _ _ _ _ HA Hw Hp V)) as Ebu.
  pose proof (proj1 (c_tmeq_typ _ _ _ _ _ (hp_var _ _ _ Hp) Ebu)) as Tb.
  pose proof (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) Tb) as HBs.
  pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
  pose proof (Lam_redC _ _ _ _ _ _ Hp HAs Tb (irr_at _ _ _ _ _ _ _ _ _ HA I Hw Hp V) Cs) as R1.
  pose proof (st_fall_ty _ _ _ _ _ _ Hp HAs HBs Cs (errt_typ_c _ _ _ Hp HAs)) as Est.
  rewrite <- !subst_inst1' in Ebs. rewrite !subst_inst1 in Y. rewrite !subst_inst1 in HQ. rewrite !subst_inst1 in Ebs. cbn [subst] in E0s, EF, X |- *.
  pose proof (LRC_conv _ _ _ _ _ _ X Y (LRC_pEq_complete _ _ _ _ X _ Est)) as PE.
  eexists. split; [exact X|]. split; [exact (LRC_pEq_complete _ _ _ _ X _ EF)|].
  eapply (sig_anti_eq _ _ _ _ _ _ _ _ X R1); [| exact (PE_tmeq2 _ _ _ _ PE HQ)].
  apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_Lam_st; reflexivity|].
  refine (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ E0s) (Typing.eq_trans _ _ _ _ _ _ (proj2 (proj2 (proj2 R1))) _)).
  exact (eq_conv _ _ _ _ _ _ (tmeq_kleq _ _ _ _ _ _ (kleq_kpi kA k) Ebs) (tyeq_sym _ _ _ _ Est)).
Qed.

Lemma f_LamC G A b B kA k : typ G (tLam kA k A b) (tfall kA k A B) (kpi kA k) -> typ (evar A kA :: G) b B k ->
  tmeq (cctx G A kA) (wk b) (ren (upr S) b) (wk B) k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  VTyC G A kA -> VTmC (evar A kA :: G) b B k -> VTmC G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof.
  intros TL Tb I C VA Vb. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HA.
  exact (f_cong_LamC _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ TL) (eq_refl' _ _ _ _ Tb) I C (tyeq_refl _ _ _ HA) VA Vb).
Qed.

Lemma f_cong_instC G f f' a a' A B kA k : tmeq G (tinst k f a) (tinst k f' a') (inst1 B a) k ->
  tmeq G a a' A kA -> isty (evar A kA :: G) B k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmEqC G f f' (tfall kA k A B) (kpi kA k) -> VTmEqC G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros E0 Ea HB C Vf. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  assert (Hat : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            typ D (subst s a) (subst s A) kA /\ typ D (subst s a') (subst s A) kA).
  { intros D s s' Hw Hp V. exact (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ea (VSubC_refl_l _ _ _ _ V))). }
  assert (Hf : forall g, VTmC G g (tfall kA k A B) (kpi kA k) -> forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            typ D (subst s g) (subst s (tfall kA k A B)) (kpi kA k)).
  { intros g Vg D s s' Hw Hp V. destruct (Vg D s s' Hw Hp V) as [P (X & _ & H)]. exact (LRC_pTmEq_l _ _ _ _ _ _ X H). }
  apply (VTmEqC_red2 _ _ f _ f').
  - intros D s s' Hw Hp V. destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
    rewrite subst_inst1. cbn [subst].
    exact (inst_redC _ _ _ _ _ _ _ Hp (Hf _ (VTmEqC_refl_l _ _ _ _ _ Vf) D s s' Hw Hp V) (proj1 (Hat D s s' Hw Hp V)) HBs
             (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V)).
  - intros D s s' Hw Hp V. destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
    destruct (Hat D s s' Hw Hp V) as [Ta Ta']. pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    rewrite subst_inst1. cbn [subst].
    apply (redTmC_conv _ _ _ _ _ _ (inst_redC _ _ _ _ _ _ _ Hp (Hf _ (VTmEqC_refl_r _ _ _ _ _ Vf) D s s' Hw Hp V) Ta' HBs Cs)).
    exact (cst_inst_c _ _ _ _ _ _ _ Hp Cs Ta' Ta).
  - apply (VTmEqC_binder_out tfall (fun _ _ _ _ _ => eq_refl) st_fall_ty _ _ _ _ _ _ _ _ HB C); [| exact Vf].
    intros D s s' Hw Hp V. split; [exact (proj1 (Hat D s s' Hw Hp V)) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.

Lemma f_instC G f a A B kA k : typ G (tinst k f a) (inst1 B a) k -> typ G a A kA -> isty (evar A kA :: G) B k ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G f (tfall kA k A B) (kpi kA k) -> VTmC G (tinst k f a) (inst1 B a) k.
Proof. intros T Ta HB C Vf. exact (f_cong_instC _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ T) (eq_refl' _ _ _ _ Ta) HB C Vf). Qed.

Lemma f_st_instC G g a B k : tmeq G (tinst k g a) g (inst1 B a) k -> VTmC G g (inst1 B a) k ->
  VTmEqC G (tinst k g a) g (inst1 B a) k.
Proof.
  intros E Vg. apply (VTmEqC_red_l _ _ g); [| exact Vg].
  apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_inst_st; reflexivity | exact E].
Qed.

Lemma f_fall_irrC G A B f a b kA k : haspred G -> typ G f (tfall kA k A B) (kpi kA k) ->
  isty (evar A kA :: G) B k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G b A kA -> VTmC G f (tfall kA k A B) (kpi kA k) ->
  VTmEqC G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof.
  intros Hp Tf HB C Ta Tb Vf.
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp Tf Ta HB C) as E1.
  pose proof (eq_conv _ _ _ _ _ _ (st_inst_gen _ _ _ _ _ _ _ Hp Tf Tb HB C) (cst_inst_c _ _ _ _ _ _ _ Hp C Tb Ta)) as E2.
  apply (VTmEqC_red2 _ _ f _ f);
    [apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_inst_st; reflexivity | exact E1]
    |apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_inst_st; reflexivity | exact E2] |].
  apply (VTmEqC_binder_out tfall (fun _ _ _ _ _ => eq_refl) st_fall_ty _ _ _ _ _ _ _ _ HB C); [| exact Vf].
  intros D s s' Hw Hp' V. split; [exact (proj1 (subst_typ_c _ _ _ Hw Hp' _ _ _ _ Ta V))|].
  exact (subst_tyeq_c _ _ _ Hw Hp' _ _ _ _ (tyeq_refl _ _ _ (isty_subst _ _ _ _ _ _ HB Ta)) V).
Qed.

Lemma f_fall_betaC G A b B a kA k : tmeq G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k ->
  isty G A kA -> typ (evar A kA :: G) b B k ->
  tmeq (cctx G A kA) (wk b) (ren (upr S) b) (wk B) k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> VTyC G A kA -> VIrrC G A b B kA k -> VTmC G a A kA ->
  VTmEqC G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros E0 HA Tb I C Ta VA VI Va.
  pose proof (VIrrC_inst _ _ _ _ _ _ _ _ VI (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA)) Va) as Vm.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            isty D (subst s A) kA /\ typ (evar (subst s A) kA :: D) (subst (ups s) b) (subst (ups s) B) k /\
            typ D (subst s a) (subst s A) kA).
  { intros D s s' Hw Hp V. split; [exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V))|].
    split; [| exact (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta V))].
    exact (proj1 (subst_typ_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ Tb
                    (VSubC_up _ _ _ _ _ _ HA Hw Hp V))). }
  apply (VTmEqC_red_l _ _ (inst1 b (errt kA A))).
  - intros D s s' Hw Hp V. destruct (W D s s' Hw Hp V) as (HAs & Tbs & Tas).
    pose proof (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) Tbs) as HBs. pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    destruct (Lam_redC _ _ _ _ _ _ Hp HAs Tbs (irr_at _ _ _ _ _ _ _ _ _ HA I Hw Hp V) Cs) as (_ & TL & _ & L).
    pose proof (st_inst_gen _ _ _ _ _ _ _ Hp TL Tas HBs Cs) as E1.
    pose proof (tmeq_lower _ _ _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HBs Tas)
                  (eq_conv _ _ _ _ _ _ L (st_fall_ty _ _ _ _ _ _ Hp HAs HBs Cs Tas))) as E2.
    rewrite !subst_inst1. cbn [subst].
    apply (redTmC_of_eq _ _ _ _ _ Hp); [| exact (Typing.eq_trans _ _ _ _ _ _ E1 E2)].
    eapply reds_step; [apply r_inst_st; reflexivity | apply reds_one, r_Lam_st; reflexivity].
  - apply (VTmEqC_conv_at _ _ _ (inst1 B (errt kA A))); [exact Vm|].
    intros D s s' Hw Hp V _ _. split; [| exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
    destruct (W D s s' Hw Hp V) as (HAs & Tbs & Tas). rewrite !subst_inst1.
    exact (cst_inst_c _ _ _ _ _ _ _ Hp (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) Tas (errt_typ_c _ _ _ Hp HAs)).
Qed.

Lemma f_fall_etaC G A B f g kA k : isty G A kA ->
  tmeq (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  VTyC G A kA -> VTmC G f (tfall kA k A B) (kpi kA k) -> VTmC G g (tfall kA k A B) (kpi kA k) ->
  VTmEqC (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
  VTmEqC G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros HA Eeta C VA Vf Vg Veta. pose proof (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA)) as Ve.
  vstartC. destruct (Vf D s s' Hw Hp V) as [P (X & EP & Hf)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vg Hw Hp V X) as Hg.
  destruct (Ve D s s' Hw Hp V) as [PA (XA & EPA & He)].
  destruct (VTmEqC_kpi kA _ _ _ _ _ Veta D _ _ Hw Hp (VSubC_ext _ _ _ _ _ _ _ _ _ V XA EPA He)) as [Q (Y & _ & HQ)].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  pose proof (subst_tmeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ _ Eeta
                (VSubC_up _ _ _ _ _ _ HA Hw Hp V)) as Eu.
  pose proof (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (proj1 (c_tmeq_typ _ _ _ _ _ (hp_var _ _ _ Hp) Eu))) as HBs.
  pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
  pose proof (errt_typ_c _ _ _ Hp HAs) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA He) as Te'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X Hf) as Tf. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X Hg) as Tg.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hf) as [hf _]. destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hg) as [_ hg].
  cbn [subst scons] in HQ. rewrite !subst_wk1 in HQ.
  rewrite <- subst_inst1', subst_inst1 in Y.
  pose proof (LRC_conv _ _ _ _ _ _ X Y (LRC_pEq_complete _ _ _ _ X _ (st_fall_ty _ _ _ _ _ _ Hp HAs HBs Cs Te))) as PE.
  exists P. split; [exact X|]. split; [exact EP|].
  exact (LRC_red_eq _ _ _ _ _ _ _ _ X (inst_red_fallC _ _ _ _ _ _ _ Hp Tf Te HBs Cs)
           (inst_red_fallC _ _ _ _ _ _ _ Hp Tg Te' HBs Cs) hf hg (PE_tmeq2 _ _ _ _ PE HQ)).
Qed.
