(** * Phase c, fundamental lemma: [♭] and [♯]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReReflect NValid NFund0 NFund1 NFund3 NFund10 NFundMain MLReProps MLReWk MComplete NNfE NNfERen NNfESound
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundSort CFundFall CFundSig ShapeTransparency CFundST.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

(** ** Moving between a world and its [♭]-lock *)

(** At a [¶]-world the [♭]-lock is transparent: packs and their elements
    move both ways along the identity renaming. *)
Lemma flat_pack_in D T k P : wf D -> haspred D Pc -> LRC D T k P ->
  exists Q, LRC (elock Mflat :: D) T k Q /\ (forall t u, pTmEq P t u -> pTmEq Q t u).
Proof.
  intros Hw Hp X. destruct (LRC_wk _ _ _ _ X _ _ (wren_flat_in_phase _ Hw Hp)) as [Q [Y (_ & _ & W3)]].
  rewrite ren_id in Y. exists Q. split; [exact Y|]. intros t u H. pose proof (W3 _ _ H) as H'. rewrite !ren_id in H'. exact H'.
Qed.

Lemma flat_pack_out D T k P : wf D -> LRC (elock Mflat :: D) T k P ->
  exists Q, LRC D T k Q /\ (forall t u, pTmEq P t u -> pTmEq Q t u).
Proof.
  intros Hw X. destruct (LRC_wk _ _ _ _ X _ _ (wren_flat_out _ Hw)) as [Q [Y (_ & _ & W3)]].
  rewrite ren_id in Y. exists Q. split; [exact Y|]. intros t u H. pose proof (W3 _ _ H) as H'. rewrite !ren_id in H'. exact H'.
Qed.

Lemma flat_elem_in D T k P Q t u : wf D -> haspred D Pc -> LRC D T k P -> LRC (elock Mflat :: D) T k Q ->
  pTmEq P t u -> pTmEq Q t u.
Proof.
  intros Hw Hp X Y H. destruct (flat_pack_in _ _ _ _ Hw Hp X) as [Q' (Y' & W)].
  apply (LRC_irrel _ _ _ _ Y' _ Y). exact (W _ _ H).
Qed.

Lemma flat_elem_out D T k P Q t u : wf D -> LRC (elock Mflat :: D) T k P -> LRC D T k Q ->
  pTmEq P t u -> pTmEq Q t u.
Proof.
  intros Hw X Y H. destruct (flat_pack_out _ _ _ _ Hw X) as [Q' (Y' & W)].
  apply (LRC_irrel _ _ _ _ Y' _ Y). exact (W _ _ H).
Qed.

Lemma flat_notP_dec k : {notP k} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

Lemma flat_fletirr_none k A : notP k -> fletirr phc k A = None.
Proof. destruct k; cbn; tauto. Qed.

(** Types at a world. *)
Lemma flat_isty_c D A k : haspred D Pc -> wf D -> isty (elock Mflat :: D) A k -> isty D (tflat k A) k.
Proof.
  intros Hp Hw HA. apply c_isty; [exact Hp | exact Hw |].
  apply flat_isty; [apply hp_here | exact (isty_flat_e _ _ _ HA)].
Qed.

Lemma sharp_isty_c D A k : haspred D Pc -> wf D -> isty D A k -> isty D (tsharp k A) k.
Proof.
  intros Hp Hw HA. apply c_isty; [exact Hp | exact Hw |].
  apply decode. apply ty_sharpform. exact (isty_code _ _ _ (e_isty _ _ _ HA) (hp_here _ _)).
Qed.

(** A crisp context extension of a renaming. *)
Lemma flat_wren_cup G A k D r : isty (elock Mflat :: D) (ren r A) k -> wren D r G ->
  wren (ecrisp (ren r A) k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros HA Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (ecrisp (ren r A) k :: D)) by (apply wf_crisp; assumption).
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' -> lookup (ecrisp (ren r A) k :: D) (upr r n) (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_chere.
    + cbn. rewrite <- wk_ren. apply look_cthere. apply Hl. assumption. }
  assert (Hp' : forall P, haspred (ecrisp A k :: G) P -> haspred (ecrisp (ren r A) k :: D) P).
  { intros P HP. constructor. apply Hp. eapply haspred_crisp_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & A' & -> & -> & Hn')]].
  - apply cl_phase; [apply Hl' | apply Hp']; assumption.
  - cbn. rewrite <- wk_ren. apply cl_here.
  - cbn. rewrite <- wk_ren. apply cl_cthere. apply Hc. assumption.
Qed.

(** ** Codes *)

Lemma flat_code G A A' k : VTmEqC (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEqC G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof.
  intros VA. apply sig_codeV. intros Hn D s s' Hw Hp V. cbn [subst].
  destruct (sig_codeV_out _ _ _ _ _ _ _ VA (notPe_lock' Mflat _ Hn) Hw Hp (VSubEqC_lock Mflat _ _ _ _ V))
    as (H1 & H2 & E & N).
  pose proof (typ_flat_c _ Hp _ _ _ H1) as H1'. pose proof (typ_flat_c _ Hp _ _ _ H2) as H2'.
  split; [apply ty_flatform; exact H1'|]. split; [apply ty_flatform; exact H2'|].
  split; [apply cong_flat; exact (tmeq_flat_c _ Hp _ _ _ _ E)|].
  apply sig_nfK2_code; [apply ty_flatform; exact H1' | apply ty_flatform; exact H2'|].
  intros E0 r w. cbn [ren]. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  pose proof (wren_comp _ _ _ _ _ (wren_flat_in_phase _ HwE HpE) w) as w'.
  destruct (N _ _ w') as (v & n1 & n2). cbn [ren] in n1, n2.
  exists (tflat k v). split; apply nfcC_flat; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
Qed.

Lemma f_cong_flatC G A A' k : VTmEqC (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEqC G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof. exact (flat_code G A A' k). Qed.

Lemma f_flatformC G A k : VTmC (elock Mflat :: G) A (tsort k) (usort k) -> VTmC G (tflat k A) (tsort k) (usort k).
Proof. exact (flat_code G A A k). Qed.

Lemma sharp_code G A A' k : VTmEqC G A A' (tsort k) (usort k) ->
  VTmEqC G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof.
  intros VA. apply sig_codeV. intros Hn D s s' Hw Hp V. cbn [subst].
  destruct (sig_codeV_out _ _ _ _ _ _ _ VA Hn Hw Hp V) as (H1 & H2 & E & N).
  split; [apply ty_sharpform; exact H1|]. split; [apply ty_sharpform; exact H2|].
  split; [apply cong_sharp; exact E|].
  apply sig_nfK2_code; [apply ty_sharpform; exact H1 | apply ty_sharpform; exact H2|].
  intros E0 r w. cbn [ren]. destruct (N _ _ w) as (v & n1 & n2). cbn [ren] in n1, n2.
  exists (tsharp k v). split; apply nfcC_sharp; [apply kle_refl | exact n1 | apply kle_refl | exact n2].
Qed.

Lemma f_cong_sharpC G A A' k : VTmEqC G A A' (tsort k) (usort k) ->
  VTmEqC G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof. exact (sharp_code G A A' k). Qed.

Lemma f_sharpformC G A k : VTmC G A (tsort k) (usort k) -> VTmC G (tsharp k A) (tsort k) (usort k).
Proof. exact (sharp_code G A A k). Qed.

(** ** [♭]-introduction: [a♭] reduces to [a] *)

(** At a [¶]-world, [♭]-introduction is the identity on terms. *)
Lemma fint_at G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k ->
  RedAtC G (tfint a) a (tflat k A) k.
Proof.
  intros HA Va Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va (notPe_lock' Mflat _ Hn) Hw Hp V1) as Ta.
  pose proof (isty_flat_c _ Hp _ _ IA) as IA1. pose proof (typ_flat_c _ Hp _ _ _ Ta) as Ta1.
  split; [apply reds_one, r_fint_st; reflexivity|].
  split; [exact (ty_fint _ _ _ _ IA1 Ta1)|].
  split; [exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (tyeq_st_flat _ _ _ Hp IA)))|].
  exact (st_fint_gen _ _ _ _ Hp IA1 Ta1).
Qed.

(** The same reduction, at the type [A] itself. *)
Lemma fint_at_A G A a k : isty G A k -> VTmC G a A k -> RedAtC G (tfint a) a A k.
Proof.
  intros HA Va Hn D s s' Hw Hp V. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (isty_flat_c _ Hp _ _ IA) as IA1. pose proof (typ_flat_c _ Hp _ _ _ Ta) as Ta1.
  pose proof (tyeq_st_flat _ _ _ Hp IA) as EF.
  split; [apply reds_one, r_fint_st; reflexivity|].
  split; [exact (ty_conv _ _ _ _ _ (ty_fint _ _ _ _ IA1 Ta1) EF)|].
  split; [exact Ta|].
  exact (eq_conv _ _ _ _ _ _ (st_fint_gen _ _ _ _ Hp IA1 Ta1) EF).
Qed.

Lemma f_cong_fintC G A a a' k : isty (elock Mflat :: G) A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros HA Va. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as V0.
  assert (V1 : VTmEqC G a a' (tflat k A) k).
  { apply (VTmEqC_conv_w _ _ _ _ _ _ _ k V0 (kleq_refl' _) (kleq_refl' _) (or_intror eq_refl) (or_intror eq_refl)).
    intros Hn D s s' Hw Hp V. cbn [subst].
    destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA (VSubEqC_lock Mflat _ _ _ _ V)) as [IA EA].
    split; [exact (tyeq_flat_cong_c _ Hp Hw _ _ _ (tyeq_flat_c _ Hp _ _ _ EA)) | exact (tyeq_st_flat _ _ _ Hp IA)]. }
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (fint_at _ _ _ _ HA (VTmEqC_refl_l _ _ _ _ _ Va))
           (fint_at _ _ _ _ HA (VTmEqC_refl_r _ _ _ _ _ Va)) V1).
Qed.

Lemma f_fintC G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k -> VTmC G (tfint a) (tflat k A) k.
Proof. exact (f_cong_fintC G A a a k). Qed.

(** [ST-Tm] for [♭]-introduction. *)
Lemma f_st_fintC G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k ->
  VTmC G a (tflat k A) k -> VTmEqC G (tfint a) a (tflat k A) k.
Proof. intros HA Va Va'. exact (VTmEqC_red_l _ _ _ _ _ _ (fint_at _ _ _ _ HA Va) Va'). Qed.

(** ** [♯]: [a♯] and [M♮] reduce to [a] and [M] *)

Lemma sharp_sel_typ D A M k : haspred D Pc -> isty D A k -> typ D M (tsharp k A) k -> typ D (tsel M) A k.
Proof. intros Hp IA HM. exact (ty_sel _ _ _ _ (isty_flat_c _ Hp _ _ IA) (typ_flat_c _ Hp _ _ _ HM)). Qed.

Lemma sint_at G A a k : isty G A k -> VTmC (elock Msharp :: G) a A k -> RedAtC G (tsint a) a (tsharp k A) k.
Proof.
  intros HA Va Hn D s s' Hw Hp V. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va (notPe_lock' Msharp _ Hn) Hw Hp (VSubEqC_lock Msharp _ _ _ _ V)) as Ta.
  split; [apply reds_one, r_sint_st; reflexivity|].
  split; [exact (ty_sint _ _ _ _ IA (typ_sharp_in _ _ _ _ Ta))|].
  split; [exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (tyeq_st_sharp _ _ _ Hp IA)))|].
  exact (sint_st _ _ _ _ Hp IA (typ_sharp_in _ _ _ _ Ta)).
Qed.

Lemma sel_at G A M k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) M (tsharp k A) k ->
  RedAtC G (tsel M) M A k.
Proof.
  intros HA VM Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VM (notPe_lock' Mflat _ Hn) Hw Hp V1) as TM. cbn [subst] in TM.
  split; [apply reds_one, r_sel_st; reflexivity|].
  split; [exact (sharp_sel_typ _ _ _ _ Hp IA TM)|].
  split; [exact (ty_conv _ _ _ _ _ TM (tyeq_st_sharp _ _ _ Hp IA))|].
  exact (st_sel_gen _ _ _ _ Hp (isty_flat_c _ Hp _ _ IA) (typ_flat_c _ Hp _ _ _ TM)).
Qed.

Lemma f_cong_sintC G A a a' k : isty G A k -> VTmEqC (elock Msharp :: G) a a' A k ->
  VTmEqC G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros HA Va. pose proof (VTmEqC_unlock _ _ _ _ _ _ Va) as V0.
  assert (V1 : VTmEqC G a a' (tsharp k A) k).
  { apply (VTmEqC_conv_w _ _ _ _ _ _ _ k V0 (kleq_refl' _) (kleq_refl' _) (or_intror eq_refl) (or_intror eq_refl)).
    intros Hn D s s' Hw Hp V. cbn [subst].
    destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA EA].
    split; [exact (tyeq_sharp_cong_c _ Hp Hw _ _ _ EA) | exact (tyeq_st_sharp _ _ _ Hp IA)]. }
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (sint_at _ _ _ _ HA (VTmEqC_refl_l _ _ _ _ _ Va))
           (sint_at _ _ _ _ HA (VTmEqC_refl_r _ _ _ _ _ Va)) V1).
Qed.

Lemma f_sintC G A a k : isty G A k -> VTmC (elock Msharp :: G) a A k -> VTmC G (tsint a) (tsharp k A) k.
Proof. exact (f_cong_sintC G A a a k). Qed.

Lemma f_cong_selC G A M M' k : isty (elock Mflat :: G) A k -> VTmEqC (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEqC G (tsel M) (tsel M') A k.
Proof.
  intros HA VM. pose proof (VTmEqC_unlock _ _ _ _ _ _ VM) as V0.
  assert (V1 : VTmEqC G M M' A k).
  { apply (VTmEqC_conv_w _ _ _ _ _ _ _ k V0 (kleq_refl' _) (kleq_refl' _) (or_intror eq_refl) (or_intror eq_refl)).
    intros Hn D s s' Hw Hp V. cbn [subst].
    destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA (VSubEqC_lock Mflat _ _ _ _ V)) as [IA EA].
    split; [exact EA | exact (tyeq_sym _ _ _ _ (tyeq_st_sharp _ _ _ Hp IA))]. }
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (sel_at _ _ _ _ HA (VTmEqC_refl_l _ _ _ _ _ VM))
           (sel_at _ _ _ _ HA (VTmEqC_refl_r _ _ _ _ _ VM)) V1).
Qed.

Lemma f_selC G A M k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) M (tsharp k A) k -> VTmC G (tsel M) A k.
Proof. exact (f_cong_selC G A M M k). Qed.

(** [ST-Tm] for [♮]. *)
Lemma f_st_selC G A M k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) M (tsharp k A) k ->
  VTmC G M A k -> VTmEqC G (tsel M) M A k.
Proof. intros HA VM VM'. exact (VTmEqC_red_l _ _ _ _ _ _ (sel_at _ _ _ _ HA VM) VM'). Qed.

Lemma f_sharp_betaC G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k ->
  VTmEqC G (tsel (tsint a)) a A k.
Proof.
  intros HA Va. apply (VTmEqC_red_l _ _ a); [| exact (VTmEqC_unlock _ _ _ _ _ _ Va)].
  intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va (notPe_lock' Mflat _ Hn) Hw Hp V1) as Ha.
  pose proof (isty_flat_c _ Hp _ _ IA) as IA1. pose proof (typ_flat_c _ Hp _ _ _ Ha) as Ha1.
  split; [eapply reds_step; [apply r_sel_st; reflexivity | apply reds_one, r_sint_st; reflexivity]|].
  split; [apply (ty_sel _ _ _ _ IA1); apply (ty_sint _ _ _ _ IA1); exact (typ_sharp_in _ _ _ _ Ha1)|].
  split; [exact Ha|]. exact (sharp_beta _ _ _ _ IA1 Ha1).
Qed.

Lemma f_sharp_etaC G A M k : isty G A k -> VTmC G M (tsharp k A) k -> VTmEqC G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros HA VM. apply (VTmEqC_red_r _ _ _ M); [| exact VM].
  intros Hn D s s' Hw Hp V. cbn [subst].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VM Hn Hw Hp V) as HM. cbn [subst] in HM.
  assert (Hp1 : haspred (elock Msharp :: D) Pc) by (apply hp_lock; exact Hp).
  pose proof (sharp_sel_typ _ _ _ _ Hp1 (isty_sharp_in _ _ _ IA) (typ_sharp_in _ _ _ _ HM)) as T0.
  split; [eapply reds_step; [apply r_sint_st; reflexivity | apply reds_one, r_sel_st; reflexivity]|].
  split; [exact (ty_sint _ _ _ _ IA T0)|]. split; [exact HM|].
  exact (eq_sym _ _ _ _ _ (sharp_eta _ _ _ _ IA HM)).
Qed.

(** ** [♭]-elimination: [let u♭ ≔ M in N] reduces to [N[M/u]] *)

Lemma flat_sub_flatinst a s C : subst (scons a s) (flatinst C) = inst1 (subst (ups s) C) (tfint a).
Proof. rewrite subst_scons, subst_flatinst, inst1_flatinst. reflexivity. Qed.

(** Context conversion at the head. *)
Lemma flat_ctx_w D F F' kF : wf D -> isty D F' kF -> tyeq D F' F kF ->
  wrenc (evar F' kF :: D) (upr (fun n => n)) (evar F kF :: D).
Proof. intros Hw HF E. apply wrenc_ext; [exact (wrenc_id _ Hw) | exact HF | rewrite ren_id; exact E]. Qed.

Lemma flat_ctx_isty D F F' kF X kX : wf D -> isty D F' kF -> tyeq D F' F kF -> isty (evar F kF :: D) X kX ->
  isty (evar F' kF :: D) X kX.
Proof. intros Hw HF E H. pose proof (renc_isty _ _ _ _ _ H (flat_ctx_w _ _ _ _ Hw HF E)) as H'. rewrite ren_upr_id' in H'. exact H'. Qed.

Lemma flat_cctx_w D F F' kF : wf D -> isty (elock Mflat :: D) F' kF -> tyeq (elock Mflat :: D) F' F kF ->
  wrenc (ecrisp F' kF :: D) (upr (fun n => n)) (ecrisp F kF :: D).
Proof. intros Hw HF E. apply wrenc_cext; [exact (wrenc_id _ Hw) | exact HF | rewrite ren_id; exact E]. Qed.

Lemma flat_cctx_typ D F F' kF t X kX : wf D -> isty (elock Mflat :: D) F' kF -> tyeq (elock Mflat :: D) F' F kF ->
  typ (ecrisp F kF :: D) t X kX -> typ (ecrisp F' kF :: D) t X kX.
Proof. intros Hw HF E H. pose proof (renc_typ _ _ _ _ _ _ H (flat_cctx_w _ _ _ _ Hw HF E)) as H'. rewrite !ren_upr_id' in H'. exact H'. Qed.


(** [let ♭] reduces at a world. *)
Lemma flet_red D A C M N k kC : haspred D Pc -> isty (elock Mflat :: D) A k ->
  isty (evar (tflat k A) k :: D) C kC -> typ D M (tflat k A) k -> typ (ecrisp A k :: D) N (flatinst C) kC ->
  redTmC D (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC HM HN. pose proof (isty_flat_out _ _ _ HA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (typ_flat_in_phase _ _ _ _ Hp (ty_conv _ _ _ _ _ HM (tyeq_st_flat _ _ _ Hp HA0))) as TMf.
  pose proof (ty_fint _ _ _ _ HA TMf) as TfM.
  split; [apply reds_one, r_flet_st; reflexivity|].
  split; [exact (ty_flet _ _ _ _ _ _ _ HA HC HM HN)|].
  split.
  - pose proof (ty_csubst _ _ _ _ _ _ _ HN TMf) as T. rewrite inst1_flatinst in T.
    apply (ty_conv _ _ _ _ _ T).
    exact (inst_cong_c _ _ _ _ _ _ _ Hp HF HC (st_fint_gen _ _ _ _ Hp HA TMf) TfM HM).
  - exact (flet_st _ _ _ _ _ _ _ Hp HA HC HM HN).
Qed.

(** The semantic core of [let ♭], at a single world. *)
Lemma flet_core D k kC Ah Ch Mh Nh A'h C'h M'h N'h P0 PM PD :
  wf D -> haspred D Pc ->
  isty (elock Mflat :: D) Ah k -> isty (evar (tflat k Ah) k :: D) Ch kC ->
  typ D Mh (tflat k Ah) k -> typ (ecrisp Ah k :: D) Nh (flatinst Ch) kC ->
  isty (elock Mflat :: D) A'h k -> isty (evar (tflat k A'h) k :: D) C'h kC ->
  typ D M'h (tflat k A'h) k -> typ (ecrisp A'h k :: D) N'h (flatinst C'h) kC ->
  tyeq D (inst1 Ch Mh) (inst1 C'h M'h) kC ->
  LRC D (inst1 Ch Mh) kC P0 -> LRC D (tflat k Ah) k PM -> pTmEq PM Mh M'h -> LRC D Ah k PD ->
  (forall a a', pTmEq PD a a' -> exists Q, LRC D (inst1 Ch (tfint a)) kC Q /\ pTmEq Q (inst1 Nh a) (inst1 N'h a')) ->
  pTmEq P0 (tflet kC k Ah Ch Mh Nh) (tflet kC k A'h C'h M'h N'h).
Proof.
  intros Hw Hp HiA HiC TM TN HiA' HiC' TM' TN' HT X0 XM HMM XD Hb.
  pose proof (isty_flat_out _ _ _ HiA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HiC)) as [_ HF].
  pose proof (LRC_conv _ _ _ _ _ _ XM XD (LRC_pEq_complete _ _ _ _ XM _ (tyeq_st_flat _ _ _ Hp HA0))) as PMD.
  destruct (Hb _ _ (PE_tmeq1 _ _ _ _ PMD HMM)) as [Q (YQ & HQ)].
  pose proof (typ_flat_in_phase _ _ _ _ Hp (ty_conv _ _ _ _ _ TM (tyeq_st_flat _ _ _ Hp HA0))) as TMf.
  pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HF HiC (st_fint_gen _ _ _ _ Hp HiA TMf) (ty_fint _ _ _ _ HiA TMf) TM) as SI.
  pose proof (LRC_conv _ _ _ _ _ _ X0 YQ (LRC_pEq_complete _ _ _ _ X0 _ (tyeq_sym _ _ _ _ SI))) as PQ.
  eapply sig_anti_eq; [exact X0 | exact (flet_red _ _ _ _ _ _ _ Hp HiA HiC TM TN) | | exact (PE_tmeq2 _ _ _ _ PQ HQ)].
  exact (redTmC_conv _ _ _ _ _ _ (flet_red _ _ _ _ _ _ _ Hp HiA' HiC' TM' TN') (tyeq_sym _ _ _ _ HT)).
Qed.

(** ** [let ♭] *)

Lemma f_cong_fletC G A A' C C' M M' N N' k kC : isty (elock Mflat :: G) A k -> tyeq (elock Mflat :: G) A A' k ->
  tyeq (evar (tflat k A) k :: G) C C' kC ->
  VTmEqC G M M' (tflat k A) k -> VTmEqC (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEqC G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros HA EA EC VM VN.
  pose proof (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EC))) as HXG.
  vstartC. rewrite !subst_inst1. cbn [subst].
  pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1) as [HiA0 EAs].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V1) as EA0.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA0)) as HiA0'.
  pose proof (isty_flat_c _ Hp _ _ HiA0) as HiA. pose proof (isty_flat_c _ Hp _ _ HiA0') as HiA'.
  pose proof (tyeq_flat_c _ Hp _ _ _ EA0) as EA'.
  pose proof (tyeq_flat_cong_c _ Hp Hw _ _ _ EA') as HX.
  pose proof (flat_isty_c _ _ _ Hp Hw HiA) as HiX. pose proof (flat_isty_c _ _ _ Hp Hw HiA') as HiX'.
  (* the motive *)
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as Hw0.
  pose proof (hp_var (subst s (tflat k A)) k _ _ Hp) as Hp0.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ EC W0) as HCC. cbn [subst] in HCC.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ (tyeq_l _ _ _ _ EC) W0) as HCC1. cbn [subst] in HCC1.
  destruct (c_tyeq_isty _ _ _ _ Hp0 HCC) as [HiC HiC'0].
  pose proof (flat_ctx_isty _ _ _ _ _ _ Hw HiX' (tyeq_sym _ _ _ _ HX) HiC'0) as HiC'.
  (* the body *)
  pose proof (VSubEqC_cup _ _ _ _ _ _ HA Hw Hp V) as W1. pose proof (wf_cextC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  destruct (VN (notPe_crisp' _ _ _ Hn) _ _ _ Hw1 (hp_crisp _ _ _ _ Hp) W1) as [PL (XL & _ & HL)].
  rewrite subst_flatinst in XL.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XL HL) as TN. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XL HL) as TN0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XL HL) as HNN.
  pose proof (flatinst_tyeq_c _ _ _ _ _ _ Hp HiA HCC) as EqN.
  pose proof (flat_cctx_typ _ _ _ _ _ _ _ Hw HiA' (tyeq_sym _ _ _ _ EA') (ty_conv _ _ _ _ _ TN0 EqN)) as TN'.
  (* the scrutinee *)
  destruct (VM Hn D s s' Hw Hp V) as [PM (XM & _ & HMM)]. cbn [subst] in XM.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XM HMM) as TM. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XM HMM) as TM0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XM HMM) as EMM.
  pose proof (ty_conv _ _ _ _ _ TM0 HX) as TM'.
  destruct (VTmEqC_refl_l _ _ _ _ _ VM Hn D s s' Hw Hp V) as [PM1 (XM1 & _ & HMM1)].
  pose proof (LRC_pTmEq _ _ _ _ _ _ XM1 HMM1) as EMM1.
  (* the pack of the result *)
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC (e_tmeq _ _ _ _ _ EMM)) as HT.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC1 (e_tmeq _ _ _ _ _ EMM1)) as HT1.
  destruct (packability _ _ _ Hp (isty_subst _ _ _ _ _ _ HiC TM)) as [P0 X0].
  exists P0. split; [exact X0|]. split; [exact (LRC_pEq_complete _ _ _ _ X0 _ HT1)|].
  destruct (packability _ _ _ Hp HiA0) as [PD XD].
  apply (flet_core D k kC _ _ _ _ _ _ _ _ P0 PM PD Hw Hp HiA HiC TM TN HiA' HiC' TM' TN' HT X0 XM HMM XD).
  intros a a' Haa.
  pose proof (VSubEqC_cext _ _ _ _ _ _ _ _ _ V XD (LRC_pEq_complete _ _ _ _ XD _ EAs) Haa) as V'.
  destruct (VN (notPe_crisp' _ _ _ Hn) D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
  rewrite flat_sub_flatinst in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
Qed.

Lemma f_fletC G A C M N k kC : isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  VTmC G M (tflat k A) k -> VTmC (ecrisp A k :: G) N (flatinst C) kC -> VTmC G (tflet kC k A C M N) (inst1 C M) kC.
Proof.
  intros HA HC VM VN.
  exact (f_cong_fletC _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HC) VM VN).
Qed.


(** ** β for [♭] *)

Lemma f_eq_csubst2C G A k t u B k' a a' : VTmEqC (ecrisp A k :: G) t u B k' -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G (inst1 t a) (inst1 u a') (inst1 B a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'.
  destruct (Va (notPe_lock' Mflat _ Hn) D s s' Hw Hp (VSubEqC_lock Mflat _ _ _ _ V)) as [PA (XA & EA & HA)].
  destruct (VB (notPe_crisp' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_cext _ _ _ _ _ _ _ _ _ V XA EA HA)) as [Q (Y & _ & H)].
  destruct (VB (notPe_crisp' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_cinst _ _ _ _ _ _ _ Hn Hw Hp V (VTmEqC_refl_l _ _ _ _ _ Va)))
    as [Q' (Y' & E' & _)].
  exists Q'. split; [exact Y'|]. split; [exact E'|]. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Y _ Y') H).
Qed.

Lemma f_flat_betaC G A C a N k kC : isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  VTmC (elock Mflat :: G) a A k -> VTmC (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEqC G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros HA HC Va VN.
  pose proof (VTmEqC_red_l _ _ _ _ _ _ (fint_at_A _ _ _ _ HA Va) Va) as Vfa.
  pose proof (f_eq_csubst2C _ _ _ _ _ _ _ _ _ VN (VTmEqC_sym _ _ _ _ _ Vfa)) as E1.
  rewrite inst1_flatinst in E1.
  apply (VTmEqC_red_l _ _ (inst1 N (tfint a))); [| exact (VTmEqC_sym _ _ _ _ _ E1)].
  intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1)) as IA0.
  pose proof (isty_flat_c _ Hp _ _ IA0) as IA.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as Hw0.
  pose proof (proj1 (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HC W0)) as HiC. cbn [subst] in HiC.
  pose proof (VSubEqC_cup _ _ _ _ _ _ HA Hw Hp V) as W1. pose proof (wf_cextC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VN (notPe_crisp' _ _ _ Hn) Hw1 (hp_crisp _ _ _ _ Hp) W1) as TN.
  rewrite subst_flatinst in TN.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va (notPe_lock' Mflat _ Hn) Hw Hp V1) as Ta.
  pose proof (ty_fint _ _ _ _ IA (typ_flat_c _ Hp _ _ _ Ta)) as Tfa.
  rewrite !subst_inst1. cbn [subst].
  exact (flet_red _ _ _ _ _ _ _ Hp IA HiC Tfa TN).
Qed.
