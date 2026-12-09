(** * Layer C, fundamental lemma: shape transparency, [○], [♭] and [♯].

    At a [¶]-world the validity-only formers are transparent: the types
    [○A], [♭A] and [♯A] are equal to [A], their introductions and
    eliminations reduce to their argument under phase-c reduction, and
    the shape of each type is that of [A] ([nfT] reduces types by
    [redTy]). Rules about their terms are therefore valid by
    anti-reduction at a type equal to the type of the reduct
    ([VTmEqC_red_l], [VTmEqC_conv_at]). Their codes do not reduce: they are
    normalised structurally, the code [○A] through the shape of [A]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund10 NFundId NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig.

(** ** Anti-reduction and conversion at every world *)

Definition RedAtC (G : ctx) (t t' A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D -> VSubC D s s' G -> redTmC D (subst s t) (subst s t') (subst s A) k.

Lemma VTmEqC_red_l G t t' u A k : RedAtC G t t' A k -> VTmEqC G t' u A k -> VTmEqC G t u A k.
Proof.
  intros R Vt. vstartC. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (LRC_anti_eq _ _ _ _ _ _ X (R D s s' Hw Hp V) h) H).
Qed.

Lemma VTmEqC_red_r G t u u' A k : RedAtC G u u' A k -> VTmEqC G t u' A k -> VTmEqC G t u A k.
Proof.
  intros R Vt. apply VTmEqC_sym. apply (VTmEqC_red_l _ _ u'); [exact R | apply VTmEqC_sym; exact Vt].
Qed.

Lemma VTmEqC_red2 G t t' u u' A k : RedAtC G t t' A k -> RedAtC G u u' A k -> VTmEqC G t' u' A k ->
  VTmEqC G t u A k.
Proof. intros R1 R2 V. exact (VTmEqC_red_l _ _ _ _ _ _ R1 (VTmEqC_red_r _ _ _ _ _ _ R2 V)). Qed.

(** Conversion along type equalities that hold at every world. *)
Lemma VTmEqC_conv_at G t u A B k : VTmEqC G t u A k ->
  (forall D s s', wf D -> haspred D -> VSubC D s s' G -> isty D (subst s A) k ->
     tyeq D (subst s A) (subst s' A) k -> tyeq D (subst s B) (subst s A) k /\ tyeq D (subst s B) (subst s' B) k) ->
  VTmEqC G t u B k.
Proof.
  intros Vt EB. vstartC. destruct (Vt D s s' Hw Hp V) as [P (X & EP & H)].
  destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA).
  destruct (EB D s s' Hw Hp V HA (LRC_pEq _ _ _ _ _ X EP)) as [EBA EBB].
  destruct (packability _ _ _ Hp (proj1 (c_tyeq_isty _ _ _ _ Hp EBA))) as [Q Y].
  exists Q. split; [exact Y|]. split; [exact (LRC_pEq_complete _ _ _ _ Y _ EBB)|].
  apply (PE_tmeq2 _ _ _ _ (LRC_conv _ _ _ _ _ _ Y X (LRC_pEq_complete _ _ _ _ Y _ EBA))). exact H.
Qed.

(** Premises behind a restriction hold at every [¶]-world. *)
Lemma VTmEqC_unrestr G t u A k : VTmEqC (erestr :: G) t u A k -> VTmEqC G t u A k.
Proof. intros Vt. vstartC. exact (Vt D s s' Hw Hp (conj V Hp)). Qed.

Lemma VTyEqC_unrestr G A B k : VTyEqC (erestr :: G) A B k -> VTyEqC G A B k.
Proof. intros VA. vstartC. exact (VA D s s' Hw Hp (conj V Hp)). Qed.

(** Types of sort [ℙ] all have the shape [⋆]. *)
Lemma VTyEqC_prop G A B : isty G A kP -> isty G B kP -> VTyEqC G A B kP.
Proof.
  intros HA HB. vstartC. exists tstar.
  split; apply nfT_prop; [exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V))
                         | exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HB (VSubC_refl_r _ _ _ _ V)))].
Qed.

(** A type that reduces to [A] in one step of shape reduction has the shape of [A]. *)
Lemma VTyEqC_step G X A k : (forall s, red phs (subst s X) (subst s A)) ->
  (forall D s s', wf D -> haspred D -> VSubC D s s' G -> isty D (subst s A) k ->
     isty D (subst s X) k /\ tyeq D (subst s X) (subst s A) k) ->
  VTyC G A k -> VTyEqC G X A k.
Proof.
  intros R HX VA. vstartC. destruct (VA D s s' Hw Hp V) as (v & N1 & N2).
  destruct (HX D s s' Hw Hp V (nfT_isty _ _ _ _ N1)) as [HXs EXs].
  exists v. split; [| exact N2].
  exact (nfT_anti _ _ _ _ N1 _ (reds_one _ _ _ (R s)) HXs EXs).
Qed.

(** ** The error point *)

Lemma f_star_emptyC G : VTmC G tstar tempty kP.
Proof.
  apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  assert (HE : isty D tempty kP) by exact (decode _ _ _ (ty_emptyform _ Hw)).
  pose proof (prop_star _ _ Hp HE) as T.
  split; [exact T|]. split; [exact (tyeq_refl _ _ _ HE)|].
  intros P X. exact (sig_prop_in _ _ _ _ _ Hp X T T).
Qed.

Lemma f_errtC G A A' k : VTyEqC G A A' k -> tyeq G A A' k -> VTmEqC G (errt k A) (errt k A') A k.
Proof. intros VA EA. exact (sig_exfalso _ _ _ _ _ _ VA EA (f_star_emptyC G)). Qed.

(** ** Transparent type formers *)

(** A former [F] with [F X ≡ X] under [¶]. *)
Definition Transp (F : tm -> tm) (k : kind) : Prop :=
  (forall s X, subst s (F X) = F (subst s X)) /\ (forall X, red phs (F X) X) /\
  (forall D X, haspred D -> isty D X k -> isty D (F X) k /\ tyeq D (F X) X k).

Lemma transp_open k : Transp (topen k) k.
Proof.
  split; [reflexivity|]. split; [intros X; apply r_open_st; reflexivity|].
  intros D X Hp HX. split; [exact (idj_open_ty _ _ _ Hp HX) | exact (st_open_ty _ _ _ Hp HX)].
Qed.

Lemma transp_flat k : Transp (tflat k) k.
Proof.
  split; [reflexivity|]. split; [intros X; apply r_flat_st; reflexivity|].
  intros D X Hp HX. split; [exact (flat_isty _ _ _ Hp (isty_flat_in _ _ _ Hp HX)) | exact (st_flat_ty _ _ _ Hp HX)].
Qed.

Lemma transp_sharp k : Transp (tsharp k) k.
Proof.
  split; [reflexivity|]. split; [intros X; apply r_sharp_st; reflexivity|].
  intros D X Hp HX. split; [apply decode, ty_sharpform, isty_code; exact HX | exact (st_sharp_ty _ _ _ Hp HX)].
Qed.

Section Transparent.
  Variables (F : tm -> tm) (k : kind) (TF : Transp F k).

  (** [F A] has the shape of [A]. *)
  Lemma f_tyeq_stC G A : VTyC G A k -> VTyEqC G (F A) A k.
  Proof.
    destruct TF as (HS & HR & HT). intros VA. apply VTyEqC_step; [| | exact VA].
    - intros s. rewrite HS. apply HR.
    - intros D s s' Hw Hp V HA. rewrite HS. exact (HT _ _ Hp HA).
  Qed.

  Lemma f_tyeq_transpC G A A' : VTyEqC G A A' k -> VTyEqC G (F A) (F A') k.
  Proof.
    intros VA. eapply VTyEqC_trans; [exact (f_tyeq_stC _ _ (VTyEqC_refl_l _ _ _ _ VA))|].
    eapply VTyEqC_trans; [exact VA|]. apply VTyEqC_sym. exact (f_tyeq_stC _ _ (VTyEqC_refl_r _ _ _ _ VA)).
  Qed.

  (** Elements of [A] are elements of [F A], and conversely. *)
  Lemma transp_into G t u A : VTmEqC G t u A k -> VTmEqC G t u (F A) k.
  Proof.
    destruct TF as (HS & _ & HT). intros Vt. apply (VTmEqC_conv_at _ _ _ _ _ _ Vt).
    intros D s s' Hw Hp V HA EA. rewrite !HS. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as HA'.
    destruct (HT _ _ Hp HA) as [_ E1]. destruct (HT _ _ Hp HA') as [_ E2].
    split; [exact E1|]. eapply tyeq_trans; [exact E1|]. eapply tyeq_trans; [exact EA | exact (tyeq_sym _ _ _ _ E2)].
  Qed.

  Lemma transp_out G t u A : isty G A k -> VTmEqC G t u (F A) k -> VTmEqC G t u A k.
  Proof.
    destruct TF as (HS & _ & HT). intros HA0 Vt. apply (VTmEqC_conv_at _ _ _ _ _ _ Vt).
    intros D s s' Hw Hp V _ _. destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA0 V) as [HA EA].
    rewrite !HS. split; [exact (tyeq_sym _ _ _ _ (proj2 (HT _ _ Hp HA))) | exact EA].
  Qed.

  (** An introduction or elimination that reduces to its argument, typed in [F A]. *)
  Lemma transp_red_in G (I : tm -> tm) t A :
    (forall s x, subst s (I x) = I (subst s x)) -> (forall x, red phc (I x) x) ->
    (forall D x X, haspred D -> isty D X k -> typ D x X k -> typ D (I x) (F X) k /\ tmeq D (I x) x (F X) k) ->
    VTmC G t A k -> RedAtC G (I t) t (F A) k.
  Proof.
    destruct TF as (HS & _ & HT). intros HIs HIr HIt Vt D s s' Hw Hp V.
    destruct (Vt D s s' Hw Hp V) as [P (X & _ & H)].
    destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA). pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Tt.
    rewrite HS, HIs. destruct (HIt _ _ _ Hp HA Tt) as [T1 E1].
    split; [apply reds_one, HIr|]. split; [exact T1|].
    split; [exact (ty_conv _ _ _ _ _ Tt (tyeq_sym _ _ _ _ (proj2 (HT _ _ Hp HA))))|]. exact E1.
  Qed.

  (** An elimination that reduces to its argument, typed in [A]. *)
  Lemma transp_red_out G (I : tm -> tm) t A :
    (forall s x, subst s (I x) = I (subst s x)) -> (forall x, red phc (I x) x) ->
    (forall D x X, haspred D -> isty D X k -> typ D x X k -> typ D (I x) X k /\ tmeq D (I x) x X k) ->
    VTmC G t A k -> RedAtC G (I t) t A k.
  Proof.
    intros HIs HIr HIt Vt D s s' Hw Hp V.
    destruct (Vt D s s' Hw Hp V) as [P (X & _ & H)].
    destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA). pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Tt.
    rewrite HIs. destruct (HIt _ _ _ Hp HA Tt) as [T1 E1].
    split; [apply reds_one, HIr|]. split; [exact T1|]. split; [exact Tt | exact E1].
  Qed.
End Transparent.

(** ** [○] *)

(** The code [○A], through the shape of [A] under [¶]. *)
Lemma f_cong_openC G A A' k : tyeq (erestr :: G) A A' k ->
  VTmC (erestr :: G) A (tsort k) (usort k) -> VTmC (erestr :: G) A' (tsort k) (usort k) ->
  VTyEqC (erestr :: G) A A' k -> VTmEqC G (topen k A) (topen k A') (tsort k) (usort k).
Proof.
  intros EA VA VA' VE. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (conj V Hp : VSubC D s s' (erestr :: G)) as V1.
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp (VSubC_refl_l _ _ _ _ V1)) as (TA & _).
  destruct (codeVC_out _ _ _ _ _ _ _ VA' Hw Hp (VSubC_refl_r _ _ _ _ V1)) as (TA' & _).
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V1) as EAs.
  pose proof (VTyEqC_K _ _ _ _ _ _ _ VE Hw Hp V1) as K.
  pose proof (ty_wkr _ _ _ _ TA) as TA1. pose proof (ty_wkr _ _ _ _ TA') as TA1'.
  pose proof (ty_openform _ _ _ TA1) as TX. pose proof (ty_openform _ _ _ TA1') as TY.
  split; [exact TX|]. split; [exact TY|].
  split; [exact (cong_open _ _ _ _ TA1 TA1' (tyeq_wkr _ _ _ _ EAs))|]. split.
  - apply nfK2_whnf_code; [exact TX | exact TY|]. intros E r w. cbn [ren].
    pose proof (wren_restr _ _ _ w) as w1. pose proof (wren_wf _ _ _ w) as HwE.
    destruct (K _ _ (wren_comp _ _ _ _ _ (wren_wkr _ HwE) w)) as (v & N1 & N2).
    exists (topen k v). split; apply nfcC_open; first [apply kle_refl | eassumption | idtac].
    + exact (ren_typ _ _ _ _ _ _ TA1 w1).
    + exact (ren_typ _ _ _ _ _ _ TA1' w1).
  - intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE. destruct (K E r w) as (v & N1 & N2).
    pose proof (ren_typ _ _ _ _ _ _ TA w) as TAE. pose proof (ren_typ _ _ _ _ _ _ TA' w) as TAE'.
    cbn [ren]. exists v.
    destruct (transp_open k) as (_ & HR & HT).
    split; [apply (nfT_anti _ _ _ _ N1); [apply reds_one, HR | apply (HT _ _ HpE), decode, TAE | apply (HT _ _ HpE), decode, TAE]
          | apply (nfT_anti _ _ _ _ N2); [apply reds_one, HR | apply (HT _ _ HpE), decode, TAE' | apply (HT _ _ HpE), decode, TAE']].
Qed.

Lemma f_openformC G A k : typ (erestr :: G) A (tsort k) (usort k) -> VTmC (erestr :: G) A (tsort k) (usort k) ->
  VTmC G (topen k A) (tsort k) (usort k).
Proof.
  intros TA VA. exact (f_cong_openC _ _ _ _ (tyeq_refl _ _ _ (decode _ _ _ TA)) VA VA (f_decodeC _ _ _ VA)).
Qed.

Lemma f_tyeq_st_openC G A k : VTmC G A (tsort k) (usort k) -> VTyEqC G (topen k A) A k.
Proof. intros VA. exact (f_tyeq_stC _ _ (transp_open k) _ _ (f_decodeC _ _ _ VA)). Qed.

Lemma box_at G A a k : VTmC G a A k -> RedAtC G (tbox a) a (topen k A) k.
Proof.
  apply (transp_red_in _ _ (transp_open k)); [reflexivity | intros x; apply r_box_st; reflexivity |].
  intros D x X Hp HX Tx. split; [exact (idj_box_ty _ _ _ _ Tx) | exact (box_st _ _ _ _ Hp HX Tx)].
Qed.

Lemma unbox_at G A a k : VTmC G a A k -> RedAtC G (tunbox a) a A k.
Proof.
  apply transp_red_out; [reflexivity | intros x; apply r_unbox_st; reflexivity |].
  intros D x X Hp HX Tx. pose proof (ty_conv _ _ _ _ _ Tx (tyeq_sym _ _ _ _ (st_open_ty _ _ _ Hp HX))) as Tx'.
  split; [exact (ty_unbox _ _ _ _ Tx' Hp HX) | exact (st_unbox_gen _ _ _ _ Hp HX Tx')].
Qed.

Lemma f_cong_boxC G a a' A k : VTmEqC (erestr :: G) a a' A k -> VTmEqC G (tbox a) (tbox a') (topen k A) k.
Proof.
  intros Va. pose proof (VTmEqC_unrestr _ _ _ _ _ Va) as V0.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (box_at _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ V0))
           (box_at _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ V0)) (transp_into _ _ (transp_open k) _ _ _ _ V0)).
Qed.

Lemma f_cong_unboxC G a a' A k : VTmEqC G a a' (topen k A) k -> isty G A k -> VTmEqC G (tunbox a) (tunbox a') A k.
Proof.
  intros Va HA. pose proof (transp_out _ _ (transp_open k) _ _ _ _ HA Va) as V0.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (unbox_at _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ V0))
           (unbox_at _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ V0)) V0).
Qed.

Lemma f_st_unboxC G A r k : VTmC G r A k -> VTmEqC G (tunbox r) r A k.
Proof. intros Vr. exact (VTmEqC_red_l _ _ _ _ _ _ (unbox_at _ _ _ _ Vr) Vr). Qed.

Lemma f_open_betaC G a A k : VTmC G a A k -> VTmEqC G (tunbox (tbox a)) a A k.
Proof.
  intros Va. apply (VTmEqC_red_l _ _ a); [| exact Va].
  intros D s s' Hw Hp V. destruct (Va D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA). pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Ta. cbn [subst].
  pose proof (idj_box_ty _ _ _ _ Ta) as Tb.
  split; [eapply reds_step; [apply r_unbox_st; reflexivity | apply reds_one, r_box_st; reflexivity]|].
  split; [exact (ty_unbox _ _ _ _ Tb Hp HA)|]. split; [exact Ta | exact (open_beta _ _ _ _ Ta Hp)].
Qed.

Lemma f_open_etaC G a b A k : VTmC G a (topen k A) k -> VTmC G b (topen k A) k ->
  VTmEqC (erestr :: G) (tunbox a) (tunbox b) A k -> VTmEqC G a b (topen k A) k.
Proof.
  intros Va Vb Vu. vstartC.
  destruct (Va D s s' Hw Hp V) as [P (X & EP & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V X) as Hb.
  destruct (Vu D s s' Hw Hp (conj V Hp)) as [Q (Y & _ & Hu)]. cbn [subst] in X, EP, Ha, Hb, Hu |- *.
  destruct (LRC_wf _ _ _ _ Y) as (_ & _ & HA).
  pose proof (st_open_ty _ _ _ Hp HA) as EO.
  pose proof (LRC_conv _ _ _ _ _ _ Y X (LRC_pEq_complete _ _ _ _ Y _ (tyeq_sym _ _ _ _ EO))) as PE.
  pose proof (PE_tmeq1 _ _ _ _ PE Hu) as Hu'.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Ha) as [ha _]. destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hb) as [_ hb].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X Ha) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X Hb) as Tb.
  assert (R : forall x, typ D x (topen k (subst s A)) k -> redTmC D (tunbox x) x (topen k (subst s A)) k).
  { intros x Tx. split; [apply reds_one, r_unbox_st; reflexivity|].
    split; [exact (ty_conv _ _ _ _ _ (ty_unbox _ _ _ _ Tx Hp HA) (tyeq_sym _ _ _ _ EO)) | split; [exact Tx|]].
    exact (eq_conv _ _ _ _ _ _ (st_unbox_gen _ _ _ _ Hp HA Tx) (tyeq_sym _ _ _ _ EO)). }
  pose proof (LRC_anti_eq _ _ _ _ _ _ X (R _ Ta) ha) as E1. pose proof (LRC_anti_eq _ _ _ _ _ _ X (R _ Tb) hb) as E2.
  exists P. split; [exact X|]. split; [exact EP|].
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (LRC_tmsym _ _ _ _ _ _ X E1) (LRC_tmtrans _ _ _ _ _ _ _ X Hu' E2)).
Qed.

(** ** [♭] *)

Lemma f_cong_flatC G A A' k : VTmEqC (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEqC G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof.
  intros VA. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp (VSubC_lock Mflat _ _ _ _ V)) as (H1 & H2 & E & N & S).
  pose proof (typ_flat_in _ _ _ _ Hp H1) as H1'. pose proof (typ_flat_in _ _ _ _ Hp H2) as H2'.
  pose proof (ty_flatform _ _ _ H1') as TX. pose proof (ty_flatform _ _ _ H2') as TY.
  split; [exact TX|]. split; [exact TY|].
  split; [apply cong_flat; exact (tmeq_flat_in _ _ _ _ _ Hp E)|]. split.
  - apply nfK2_whnf_code; [exact TX | exact TY|].
    intros E0 r w. cbn [ren]. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    destruct (N _ _ (wren_comp _ _ _ _ _ (wren_flat_in_phase _ HwE HpE) w)) as (v & n1 & n2).
    exists (tflat k v). split; apply nfcC_flat; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
  - intros E0 r w. pose proof (wren_haspred _ _ _ w Hp) as HpE. destruct (S E0 r w) as (v & N1 & N2).
    pose proof (ren_typ _ _ _ _ _ _ H1 w) as T1. pose proof (ren_typ _ _ _ _ _ _ H2 w) as T2.
    cbn [ren]. exists v. destruct (transp_flat k) as (_ & HR & HT).
    split; [apply (nfT_anti _ _ _ _ N1); [apply reds_one, HR | apply (HT _ _ HpE), decode, T1 | apply (HT _ _ HpE), decode, T1]
          | apply (nfT_anti _ _ _ _ N2); [apply reds_one, HR | apply (HT _ _ HpE), decode, T2 | apply (HT _ _ HpE), decode, T2]].
Qed.

Lemma f_flatformC G A k : VTmC (elock Mflat :: G) A (tsort k) (usort k) -> VTmC G (tflat k A) (tsort k) (usort k).
Proof. exact (f_cong_flatC G A A k). Qed.

Lemma f_tyeq_flatC G A A' k : VTyEqC (elock Mflat :: G) A A' k -> VTyEqC G (tflat k A) (tflat k A') k.
Proof. intros VA. exact (f_tyeq_transpC _ _ (transp_flat k) _ _ _ (VTyEqC_unlock _ _ _ _ _ VA)). Qed.

Lemma f_tyeq_st_flatC G A k : VTmC G A (tsort k) (usort k) -> VTyEqC G (tflat k A) A k.
Proof. intros VA. exact (f_tyeq_stC _ _ (transp_flat k) _ _ (f_decodeC _ _ _ VA)). Qed.

Lemma fint_at G A a k : VTmC G a A k -> RedAtC G (tfint a) a (tflat k A) k.
Proof.
  apply (transp_red_in _ _ (transp_flat k)); [reflexivity | intros x; apply r_fint_st; reflexivity |].
  intros D x X Hp HX Tx. pose proof (isty_flat_in _ _ _ Hp HX) as HXf. pose proof (typ_flat_in _ _ _ _ Hp Tx) as Txf.
  split; [exact (ty_fint _ _ _ _ HXf Txf) | exact (st_fint_gen _ _ _ _ Hp HXf Txf)].
Qed.

Lemma f_cong_fintC G A a a' k : VTmEqC (elock Mflat :: G) a a' A k -> VTmEqC G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros Va. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as V0.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (fint_at _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ V0))
           (fint_at _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ V0)) (transp_into _ _ (transp_flat k) _ _ _ _ V0)).
Qed.

Lemma f_fintC G A a k : VTmC (elock Mflat :: G) a A k -> VTmC G (tfint a) (tflat k A) k.
Proof. exact (f_cong_fintC G A a a k). Qed.

Lemma f_st_fintC G A a k : VTmC G a A k -> VTmC G a (tflat k A) k -> VTmEqC G (tfint a) a (tflat k A) k.
Proof. intros Va Va'. exact (VTmEqC_red_l _ _ _ _ _ _ (fint_at _ _ _ _ Va) Va'). Qed.

(** ** [♯] *)

Lemma f_cong_sharpC G A A' k : VTmEqC G A A' (tsort k) (usort k) ->
  VTmEqC G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof.
  intros VA. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp V) as (H1 & H2 & E & N & S).
  pose proof (ty_sharpform _ _ _ H1) as TX. pose proof (ty_sharpform _ _ _ H2) as TY.
  split; [exact TX|]. split; [exact TY|]. split; [exact (cong_sharp _ _ _ _ E)|]. split.
  - apply nfK2_whnf_code; [exact TX | exact TY|].
    intros E0 r w. cbn [ren]. destruct (N _ _ w) as (v & n1 & n2).
    exists (tsharp k v). split; apply nfcC_sharp; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
  - intros E0 r w. pose proof (wren_haspred _ _ _ w Hp) as HpE. destruct (S E0 r w) as (v & N1 & N2).
    pose proof (ren_typ _ _ _ _ _ _ H1 w) as T1. pose proof (ren_typ _ _ _ _ _ _ H2 w) as T2.
    cbn [ren]. exists v. destruct (transp_sharp k) as (_ & HR & HT).
    split; [apply (nfT_anti _ _ _ _ N1); [apply reds_one, HR | apply (HT _ _ HpE), decode, T1 | apply (HT _ _ HpE), decode, T1]
          | apply (nfT_anti _ _ _ _ N2); [apply reds_one, HR | apply (HT _ _ HpE), decode, T2 | apply (HT _ _ HpE), decode, T2]].
Qed.

Lemma f_sharpformC G A k : VTmC G A (tsort k) (usort k) -> VTmC G (tsharp k A) (tsort k) (usort k).
Proof. exact (f_cong_sharpC G A A k). Qed.

Lemma f_tyeq_sharpC G A A' k : VTyEqC G A A' k -> VTyEqC G (tsharp k A) (tsharp k A') k.
Proof. exact (f_tyeq_transpC _ _ (transp_sharp k) G A A'). Qed.

Lemma f_tyeq_st_sharpC G A k : VTmC G A (tsort k) (usort k) -> VTyEqC G (tsharp k A) A k.
Proof. intros VA. exact (f_tyeq_stC _ _ (transp_sharp k) _ _ (f_decodeC _ _ _ VA)). Qed.

Lemma sint_at G A a k : VTmC G a A k -> RedAtC G (tsint a) a (tsharp k A) k.
Proof.
  apply (transp_red_in _ _ (transp_sharp k)); [reflexivity | intros x; apply r_sint_st; reflexivity |].
  intros D x X Hp HX Tx. pose proof (typ_sharp_in _ _ _ _ Tx) as Txs.
  split; [exact (ty_sint _ _ _ _ HX Txs) | exact (sint_st _ _ _ _ Hp HX Txs)].
Qed.

Lemma sel_at G A M k : VTmC G M A k -> RedAtC G (tsel M) M A k.
Proof.
  apply transp_red_out; [reflexivity | intros x; apply r_sel_st; reflexivity |].
  intros D x X Hp HX Tx. pose proof (isty_flat_in _ _ _ Hp HX) as HXf.
  pose proof (typ_flat_in _ _ _ _ Hp (ty_conv _ _ _ _ _ Tx (tyeq_sym _ _ _ _ (st_sharp_ty _ _ _ Hp HX)))) as Txf.
  split; [exact (ty_sel _ _ _ _ HXf Txf) | exact (st_sel_gen _ _ _ _ Hp HXf Txf)].
Qed.

Lemma f_cong_sintC G A a a' k : VTmEqC (elock Msharp :: G) a a' A k -> VTmEqC G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros Va. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as V0.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (sint_at _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ V0))
           (sint_at _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ V0)) (transp_into _ _ (transp_sharp k) _ _ _ _ V0)).
Qed.

Lemma f_sintC G A a k : VTmC (elock Msharp :: G) a A k -> VTmC G (tsint a) (tsharp k A) k.
Proof. exact (f_cong_sintC G A a a k). Qed.

Lemma f_cong_selC G A M M' k : isty (elock Mflat :: G) A k -> VTmEqC (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEqC G (tsel M) (tsel M') A k.
Proof.
  intros HA VM. pose proof (transp_out _ _ (transp_sharp k) _ _ _ _ (isty_flat_out _ _ _ HA)
                              (VTmEqC_unlock _ _ _ _ _ _ VM)) as V0.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (sel_at _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ V0))
           (sel_at _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ V0)) V0).
Qed.

Lemma f_selC G A M k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) M (tsharp k A) k -> VTmC G (tsel M) A k.
Proof. exact (f_cong_selC G A M M k). Qed.

Lemma f_st_selC G A M k : VTmC G M A k -> VTmEqC G (tsel M) M A k.
Proof. intros VM. exact (VTmEqC_red_l _ _ _ _ _ _ (sel_at _ _ _ _ VM) VM). Qed.

Lemma f_sharp_betaC G A a k : VTmC (elock Mflat :: G) a A k -> VTmEqC G (tsel (tsint a)) a A k.
Proof.
  intros Va. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as V0. apply (VTmEqC_red_l _ _ a); [| exact V0].
  intros D s s' Hw Hp V. destruct (V0 D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA). pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Ta. cbn [subst].
  pose proof (isty_flat_in _ _ _ Hp HA) as HAf. pose proof (typ_flat_in _ _ _ _ Hp Ta) as Taf.
  split; [eapply reds_step; [apply r_sel_st; reflexivity | apply reds_one, r_sint_st; reflexivity]|].
  split; [exact (ty_sel _ _ _ _ HAf (ty_sint _ _ _ _ HAf (typ_sharp_in _ _ _ _ Taf)))|].
  split; [exact Ta | exact (sharp_beta _ _ _ _ HAf Taf)].
Qed.

Lemma f_sharp_etaC G A M k : isty G A k -> VTmC G M (tsharp k A) k -> VTmEqC G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros HA0 VM. apply (VTmEqC_red_r _ _ _ M); [| exact VM].
  intros D s s' Hw Hp V. pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA0 V)) as HA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VM Hw Hp V) as TM. cbn [subst] in TM |- *.
  pose proof (hp_lock Msharp _ Hp) as Hps.
  pose proof (isty_flat_in _ _ _ Hps (isty_sharp_in _ _ _ HA)) as HAf.
  pose proof (typ_flat_in _ _ _ _ Hps (typ_sharp_in _ _ _ _ TM)) as TMf.
  split; [eapply reds_step; [apply r_sint_st; reflexivity | apply reds_one, r_sel_st; reflexivity]|].
  split; [exact (ty_sint _ _ _ _ HA (ty_sel _ _ _ _ HAf TMf))|]. split; [exact TM|].
  exact (eq_sym _ _ _ _ _ (sharp_eta _ _ _ _ HA TM)).
Qed.
