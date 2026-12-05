(** * Phase c, fundamental lemma: [♭] and [♯]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReReflect NValid NFund0 NFund1 NFund3 NFund10 NFundMain MLReProps MLReWk MComplete NNfE NNfERen NNfESound
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundSig.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

(** ** Moving between a world and its [♭]-lock *)

(** At a [¶c]-world the [♭]-lock is transparent: packs and their elements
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

(** ** [♭]-introduction *)

Lemma f_cong_fintC G A a a' k : isty (elock Mflat :: G) A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros HA Va. apply sig_mkV. intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1) as [IA EA].
  destruct (Va (notPe_lock' Mflat _ Hn) D s s' Hw Hp V1) as [P (X & _ & H)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Ha. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as Ha'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X H) as Eaa.
  pose proof (isty_flat_c _ Hp _ _ IA) as IA1.
  pose proof (ty_fint _ _ _ _ IA1 (typ_flat_c _ Hp _ _ _ Ha)) as T1.
  pose proof (ty_fint _ _ _ _ IA1 (typ_flat_c _ Hp _ _ _ Ha')) as T1'.
  split; [exact T1|]. split; [exact (tyeq_flat_cong_c _ Hp Hw _ _ _ (tyeq_flat_c _ Hp _ _ _ EA))|].
  intros Q XQ. destruct (flat_notP_dec k) as [Hk | ->].
  - pose proof (redTy_refl _ _ _ (flat_isty_c _ _ _ Hp Hw IA1)) as RQ.
    destruct (inv_flatC _ _ _ _ XQ _ _ Hk RQ) as [PA (XA & EQ)].
    apply (PE_tmeq2 _ _ _ _ EQ). cbn. split; [exact T1|]. split; [exact T1'|].
    split; [exact (cong_fint _ _ _ _ _ IA1 (tmeq_flat_c _ Hp _ _ _ _ Eaa))|].
    exists (tfint (subst s a)), (tfint (subst s' a')).
    split; [apply redTmC_refl; exact T1|]. split; [apply redTmC_refl; exact T1'|].
    left. exists (subst s a), (subst s' a'). split; [reflexivity|]. split; [reflexivity|].
    exact (flat_elem_in _ _ _ _ _ _ _ Hw Hp X XA H).
  - exact (sig_prop_in _ _ _ _ _ Hp XQ T1 T1').
Qed.

Lemma f_fintC G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k -> VTmC G (tfint a) (tflat k A) k.
Proof. exact (f_cong_fintC G A a a k). Qed.

(** ** [♯] *)

(** [♮] of [a♯] reduces to [a]. *)
Lemma sharp_sel_red D A a k : haspred D Pc -> isty D A k -> typ D a A k -> redTmC D (tsel (tsint a)) a A k.
Proof.
  intros Hp IA Ha. pose proof (isty_flat_c _ Hp _ _ IA) as IA1. pose proof (typ_flat_c _ Hp _ _ _ Ha) as Ha1.
  split; [eapply reds_step; [apply r_selbeta | apply reds_refl]|].
  split; [apply (ty_sel _ _ _ _ IA1); apply (ty_sint _ _ _ _ IA1); exact (typ_sharp_in _ _ _ _ Ha1)|].
  split; [exact Ha|]. exact (sharp_beta _ _ _ _ IA1 Ha1).
Qed.

Lemma sharp_sel_typ D A M k : haspred D Pc -> isty D A k -> typ D M (tsharp k A) k -> typ D (tsel M) A k.
Proof. intros Hp IA HM. exact (ty_sel _ _ _ _ (isty_flat_c _ Hp _ _ IA) (typ_flat_c _ Hp _ _ _ HM)). Qed.

Lemma f_cong_sintC G A a a' k : isty G A k -> VTmEqC (elock Msharp :: G) a a' A k ->
  VTmEqC G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros HA Va. apply sig_mkV. intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Msharp _ _ _ _ V) as V1. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA EA].
  destruct (Va (notPe_lock' Msharp _ Hn) D s s' Hw Hp V1) as [P (X & _ & H)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Ha. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as Ha'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X H) as Eaa.
  pose proof (ty_sint _ _ _ _ IA (typ_sharp_in _ _ _ _ Ha)) as T1.
  pose proof (ty_sint _ _ _ _ IA (typ_sharp_in _ _ _ _ Ha')) as T1'.
  split; [exact T1|]. split; [exact (tyeq_sharp_cong_c _ Hp Hw _ _ _ EA)|].
  intros Q XQ. destruct (flat_notP_dec k) as [Hk | ->].
  - pose proof (redTy_refl _ _ _ (sharp_isty_c _ _ _ Hp Hw IA)) as RQ.
    destruct (inv_sharpC _ _ _ _ XQ _ _ Hk RQ) as [PA (XA & EQ)].
    apply (PE_tmeq2 _ _ _ _ EQ). cbn. split; [exact T1|]. split; [exact T1'|].
    split; [exact (cong_sint _ _ _ _ _ IA (tmeq_sharp_in _ _ _ _ _ Eaa))|].
    eapply sig_anti_eq; [exact XA | exact (sharp_sel_red _ _ _ _ Hp IA Ha) | exact (sharp_sel_red _ _ _ _ Hp IA Ha')|].
    apply (LRC_irrel _ _ _ _ X _ XA). exact H.
  - exact (sig_prop_in _ _ _ _ _ Hp XQ T1 T1').
Qed.

Lemma f_sintC G A a k : isty G A k -> VTmC (elock Msharp :: G) a A k -> VTmC G (tsint a) (tsharp k A) k.
Proof. exact (f_cong_sintC G A a a k). Qed.

Lemma f_cong_selC G A M M' k : isty (elock Mflat :: G) A k -> VTmEqC (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEqC G (tsel M) (tsel M') A k.
Proof.
  intros HA VM. apply sig_mkV. intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1) as [IA EA].
  destruct (VM (notPe_lock' Mflat _ Hn) D s s' Hw Hp V1) as [P (X & _ & H)]. cbn [subst] in X, H.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as HM. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as HM'.
  pose proof (sharp_sel_typ _ _ _ _ Hp IA HM) as T1. pose proof (sharp_sel_typ _ _ _ _ Hp IA HM') as T1'.
  split; [exact T1|]. split; [exact EA|].
  intros Q XQ. destruct (flat_notP_dec k) as [Hk | ->].
  - pose proof (redTy_refl _ _ _ (sharp_isty_c _ _ _ Hp Hw IA)) as RQ.
    destruct (inv_sharpC _ _ _ _ X _ _ Hk RQ) as [PA (XA & EP)].
    pose proof (PE_tmeq1 _ _ _ _ EP H) as H'. cbn in H'. destruct H' as (_ & _ & _ & HPA).
    apply (LRC_irrel _ _ _ _ XA _ XQ); exact HPA.
  - exact (sig_prop_in _ _ _ _ _ Hp XQ T1 T1').
Qed.

Lemma f_selC G A M k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) M (tsharp k A) k -> VTmC G (tsel M) A k.
Proof. exact (f_cong_selC G A M M k). Qed.

Lemma f_sharp_betaC G A a k : isty (elock Mflat :: G) A k -> VTmC (elock Mflat :: G) a A k ->
  VTmEqC G (tsel (tsint a)) a A k.
Proof.
  intros HA Va. apply sig_mkV. intros Hn D s s' Hw Hp V. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1) as [IA EA].
  destruct (Va (notPe_lock' Mflat _ Hn) D s s' Hw Hp V1) as [P (X & _ & H)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Ha. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as Ha'.
  pose proof (sharp_sel_red _ _ _ _ Hp IA Ha) as R. pose proof R as (_ & T1 & _).
  split; [exact T1|]. split; [exact EA|].
  intros Q XQ. eapply sig_anti_eq; [exact XQ | exact R | exact (redTmC_refl _ _ _ _ Ha')|].
  apply (LRC_irrel _ _ _ _ X _ XQ); exact H.
Qed.

Lemma f_sharp_etaC G A M k : isty G A k -> VTmC G M (tsharp k A) k -> VTmEqC G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros HA VM. apply sig_mkV. intros Hn D s s' Hw Hp V. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA EA].
  destruct (VM Hn D s s' Hw Hp V) as [P (X & _ & H)]. cbn [subst] in X, H.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as HM. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as HM'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X H) as EM.
  assert (Hp1 : haspred (elock Msharp :: D) Pc) by (apply hp_lock; exact Hp).
  pose proof (sharp_sel_typ _ _ _ _ Hp1 (isty_sharp_in _ _ _ IA) (typ_sharp_in _ _ _ _ HM')) as T0.
  pose proof (ty_sint _ _ _ _ IA T0) as T2.
  split; [exact HM|]. split; [exact (tyeq_sharp_cong_c _ Hp Hw _ _ _ EA)|].
  intros Q XQ. assert (HQ : pTmEq Q (subst s M) (subst s' M)) by (apply (LRC_irrel _ _ _ _ X _ XQ); exact H). destruct (flat_notP_dec k) as [Hk | ->].
  - pose proof (redTy_refl _ _ _ (sharp_isty_c _ _ _ Hp Hw IA)) as RQ.
    destruct (inv_sharpC _ _ _ _ XQ _ _ Hk RQ) as [PA (XA & EQ)].
    pose proof (PE_tmeq1 _ _ _ _ EQ HQ) as H'. cbn in H'. destruct H' as (_ & _ & _ & HPA).
    apply (PE_tmeq2 _ _ _ _ EQ). cbn. split; [exact HM|]. split; [exact T2|].
    split; [exact (eq_trans _ _ _ _ _ _ EM (sharp_eta _ _ _ _ IA HM'))|].
    eapply sig_anti_eq; [exact XA | exact (redTmC_refl _ _ _ _ (sharp_sel_typ _ _ _ _ Hp IA HM))
                        | exact (sharp_sel_red _ _ _ _ Hp IA (sharp_sel_typ _ _ _ _ Hp IA HM')) | exact HPA].
  - exact (sig_prop_in _ _ _ _ _ Hp XQ HM T2).
Qed.

(** ** [♭]-elimination *)

Lemma flat_reds_fletC ph kC k A C M M' N : fletirr ph k A = None -> reds ph M M' ->
  reds ph (tflet kC k A C M N) (tflet kC k A C M' N).
Proof. intros Hi. induction 1; [constructor | econstructor; [apply r_flet; eassumption | assumption]]. Qed.

Lemma flat_neC_flet kC k A C w N : notP k -> neutral phc w -> neutral phc (tflet kC k A C w N).
Proof.
  intros Hk [Hw Hc]. split; [|cbn; tauto]. cbn. split; [exact (flat_fletirr_none _ _ Hk)|].
  split; [exact Hw | destruct w; cbn in *; tauto].
Qed.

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

(** Neutral [let ♭]. *)
Lemma flat_out_flet D n vn k kC A C N vC vN :
  notP k -> neOut D n vn (tflat k A) k -> typ D n (tflat k A) k -> isty (elock Mflat :: D) A k ->
  isty (evar (tflat k A) k :: D) C kC ->
  nfE (erestr Pe :: evar (tflat k A) k :: D) C (tsort kC) (usort kC) vC ->
  nfC (ecrisp A k :: D) N (flatinst C) kC vN ->
  neOut D (tflet kC k A C n N) (tflet kC k tstar vC vn vN) (inst1 C n) kC.
Proof.
  intros Hk H Tn HiA HC HnC HnN. destruct H as (T & kn & Hn & Hs & E).
  pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
  exists (inst1 C n), kC. split; [|split; [apply samecls_refl|]].
  - exact (nfneC_flet _ _ _ _ _ _ _ _ _ _ _ _ Hn Hkn Hk E Tn HiA HnC HnN).
  - apply (tyeqk_of _ _ _ kC kC (samecls_refl _)). apply tyeq_refl. exact (isty_subst _ _ _ _ _ _ HC Tn).
Qed.

Section NeFlet.
  Variables (D : ctx) (Hp : haspred D Pc) (Hw : wf D).

  Lemma flat_neK2_flet k kC Ah Ch Nh A'h C'h N'h n m Tg :
    notP k ->
    typ D n (tflat k Ah) k -> typ D m (tflat k Ah) k -> tyeq (elock Mflat :: D) Ah A'h k ->
    isty (elock Mflat :: D) Ah k -> isty (elock Mflat :: D) A'h k ->
    isty (evar (tflat k Ah) k :: D) Ch kC -> isty (evar (tflat k A'h) k :: D) C'h kC ->
    tyeq D (inst1 Ch n) Tg kC -> tyeq D (inst1 C'h m) Tg kC ->
    neNfC2 D n m (tflat k Ah) k ->
    (forall E r, wren E r D -> exists vC,
       nfE (erestr Pe :: evar (tflat k (ren r Ah)) k :: E) (ren (upr r) Ch) (tsort kC) (usort kC) vC /\
       nfE (erestr Pe :: evar (tflat k (ren r A'h)) k :: E) (ren (upr r) C'h) (tsort kC) (usort kC) vC) ->
    (forall E r, wren E r D -> exists vN,
       nfC (ecrisp (ren r Ah) k :: E) (ren (upr r) Nh) (flatinst (ren (upr r) Ch)) kC vN /\
       nfC (ecrisp (ren r A'h) k :: E) (ren (upr r) N'h) (flatinst (ren (upr r) C'h)) kC vN) ->
    neNfC2 D (tflet kC k Ah Ch n Nh) (tflet kC k A'h C'h m N'h) Tg kC.
  Proof.
    intros Hk Tn Tm EA HiA HiA' HiC HiC' ET ET' Hnm HnC HnN E r w.
    pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_lock Mflat _ _ _ w) as wl.
    destruct (neNfC20_out _ _ _ _ _ (Hnm E r w)) as (vn & Ho & Ho').
    destruct (HnC E r w) as (vC & nC & nC'). destruct (HnN E r w) as (vN & nN & nN').
    pose proof (tyeq_flat_cong_c _ Hp Hw _ _ _ EA) as HX.
    pose proof (ren_tyeq _ _ _ _ _ _ HX w) as HXE. cbn [ren] in HXE.
    cbn [ren] in Ho, Ho'. pose proof (neOut_conv _ _ _ _ _ _ Ho' HXE) as Ho''.
    pose proof (ren_typ _ _ _ _ _ _ Tn w) as TnE. pose proof (ren_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Tm HX) w) as TmE.
    cbn [ren] in TnE, TmE.
    pose proof (ren_isty _ _ _ _ _ HiA wl) as HiAE. pose proof (ren_isty _ _ _ _ _ HiA' wl) as HiAE'.
    pose proof (ren_isty _ _ _ _ _ (flat_isty_c _ _ _ Hp Hw HiA) w) as HiXE.
    pose proof (ren_isty _ _ _ _ _ (flat_isty_c _ _ _ Hp Hw HiA') w) as HiXE'.
    pose proof (ren_isty _ _ _ _ _ HiC (wren_up_isty _ _ _ _ _ HiXE w)) as HiCE.
    pose proof (ren_isty _ _ _ _ _ HiC' (wren_up_isty _ _ _ _ _ HiXE' w)) as HiCE'.
    pose proof (ren_tyeq _ _ _ _ _ _ ET w) as ETE. pose proof (ren_tyeq _ _ _ _ _ _ ET' w) as ETE'.
    rewrite ren_inst1 in ETE, ETE'.
    cbn [ren]. eapply neOut_20.
    - apply (neOut_conv _ _ _ _ _ _ (flat_out_flet E _ _ _ _ _ _ _ _ _ Hk Ho TnE HiAE HiCE nC nN) ETE).
    - apply (neOut_conv _ _ _ _ _ _ (flat_out_flet E _ _ _ _ _ _ _ _ _ Hk Ho'' TmE HiAE' HiCE' nC' nN') ETE').
  Qed.
End NeFlet.

(** ** The semantic core of [let ♭], at a single world *)

Lemma flet_core D k kC Ah Ch Mh Nh A'h C'h M'h N'h P0 PM PD :
  wf D -> haspred D Pc ->
  isty (elock Mflat :: D) Ah k -> isty (evar (tflat k Ah) k :: D) Ch kC ->
  typ D Mh (tflat k Ah) k -> typ (ecrisp Ah k :: D) Nh (flatinst Ch) kC ->
  isty (elock Mflat :: D) A'h k -> isty (evar (tflat k A'h) k :: D) C'h kC ->
  typ D M'h (tflat k A'h) k -> typ (ecrisp A'h k :: D) N'h (flatinst C'h) kC ->
  tyeq (elock Mflat :: D) Ah A'h k -> tyeq (evar (tflat k Ah) k :: D) Ch C'h kC ->
  tmeq D Mh M'h (tflat k Ah) k -> tmeq (ecrisp Ah k :: D) Nh N'h (flatinst Ch) kC ->
  tyeq D (inst1 Ch Mh) (inst1 C'h M'h) kC ->
  (forall E r, wren E r D -> exists vC,
     nfE (erestr Pe :: evar (tflat k (ren r Ah)) k :: E) (ren (upr r) Ch) (tsort kC) (usort kC) vC /\
     nfE (erestr Pe :: evar (tflat k (ren r A'h)) k :: E) (ren (upr r) C'h) (tsort kC) (usort kC) vC) ->
  (forall E r, wren E r D -> exists vN,
     nfC (ecrisp (ren r Ah) k :: E) (ren (upr r) Nh) (flatinst (ren (upr r) Ch)) kC vN /\
     nfC (ecrisp (ren r A'h) k :: E) (ren (upr r) N'h) (flatinst (ren (upr r) C'h)) kC vN) ->
  LRC D (inst1 Ch Mh) kC P0 -> LRC D (tflat k Ah) k PM -> pTmEq PM Mh M'h -> LRC D Ah k PD ->
  (forall a a', pTmEq PD a a' -> exists Q, LRC D (inst1 Ch (tfint a)) kC Q /\ pTmEq Q (inst1 Nh a) (inst1 N'h a')) ->
  pTmEq P0 (tflet kC k Ah Ch Mh Nh) (tflet kC k A'h C'h M'h N'h).
Proof.
  intros Hw Hp HiA HiC TM TN HiA' HiC' TM' TN' EA EC EM EN HT HnC HnN X0 XM HMM XD Hb.
  pose proof (tyeq_flat_cong_c _ Hp Hw _ _ _ EA) as HX.
  pose proof (flat_isty_c _ _ _ Hp Hw HiA) as HiF. pose proof (flat_isty_c _ _ _ Hp Hw HiA') as HiF'.
  pose proof (ty_flet _ _ _ _ _ _ _ HiA HiC TM TN) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA' HiC' TM' TN') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiC) as RC. pose proof (eq_refl' _ _ _ _ TN) as RN.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ TN') as RN'.
  destruct (flat_notP_dec k) as [Hk | ->].
  2: {
    pose proof (proj2 (proj2 (LRC_wf _ _ _ _ XD))) as HiAD.
    pose proof (prop_star_c _ _ Hp HiAD) as Ts.
    destruct (Hb _ _ (sig_prop_in _ _ _ _ _ Hp XD Ts Ts)) as [Q (YQ & HQ)].
    pose proof (ty_fint _ _ _ _ HiA (typ_flat_c _ Hp _ _ _ Ts)) as Tfs.
    pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HiF HiC (prop_irr _ _ _ _ Hp HiF TM Tfs) TM Tfs) as SI.
    pose proof (LRC_conv _ _ _ _ _ _ X0 YQ (LRC_pEq_complete _ _ _ _ X0 _ SI)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    assert (Hok : forall X, fletirr_ok D kP tstar X) by (intros; right; repeat split; exact Hp).
    eapply sig_anti_eq; [exact X0 | | | exact HQ0].
    - split; [eapply reds_step; [apply r_fletirr; reflexivity | apply reds_refl]|].
      split; [exact TL|]. split; [exact (LRC_pTmEq_l _ _ _ _ _ _ X0 HQ0)|].
      exact (flet_irr_eq _ _ _ _ _ _ _ _ (Hok _) HiF HiA HiC TM TN).
    - split; [eapply reds_step; [apply r_fletirr; reflexivity | apply reds_refl]|].
      split; [exact TR|]. split; [exact (LRC_pTmEq_r _ _ _ _ _ _ X0 HQ0)|].
      exact (eq_conv _ _ _ _ _ _ (flet_irr_eq _ _ _ _ _ _ _ _ (Hok _) HiF' HiA' HiC' TM' TN') (tyeq_sym _ _ _ _ HT)). }
  pose proof (redTy_refl _ _ _ HiF) as RF.
  destruct (inv_flatC _ _ _ _ XM _ _ Hk RF) as [PA (XA & EPM)].
  pose proof (PE_tmeq1 _ _ _ _ EPM HMM) as Hs. cbn in Hs. destruct Hs as (_ & _ & _ & wt & wu & red1 & red2 & Hc).
  pose proof red1 as (R1 & _ & Twt & Eew). pose proof red2 as (R2 & _ & Twu & Eew').
  pose proof (eq_conv _ _ _ _ _ _ Eew' HX) as Eew''.
  pose proof (ty_conv _ _ _ _ _ Twu HX) as Twu'.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ RC (e_tmeq _ _ _ _ _ Eew)) as SI1.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ RC' (e_tmeq _ _ _ _ _ Eew'')) as SI2.
  pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
  pose proof (flat_fletirr_none _ Ah Hk) as Hirr. pose proof (flat_fletirr_none _ A'h Hk) as Hirr'.
  destruct Hc as [[a [a' (-> & -> & Haa)]] | (Nt & Nu & Hnwt)].
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Haa) as ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Haa) as ta'.
    destruct (Hb a a' (flat_elem_out _ _ _ _ _ _ _ Hw XA XD Haa)) as [Q (YQ & HQ)].
    pose proof (LRC_conv _ _ _ _ _ _ X0 YQ (LRC_pEq_complete _ _ _ _ X0 _ SI1)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    eapply sig_anti_eq; [exact X0 | | | exact HQ0].
    + split; [eapply reds_trans; [exact (flat_reds_fletC _ _ _ _ _ _ _ _ Hirr R1)
                                 | eapply reds_step; [apply r_fletbeta; exact Hirr | apply reds_refl]]|].
      split; [exact TL|]. split; [exact (LRC_pTmEq_l _ _ _ _ _ _ X0 HQ0)|].
      eapply eq_trans; [exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA RA RC Eew RN)|].
      exact (eq_conv _ _ _ _ _ _ (flat_beta _ _ _ _ _ _ _ HiA HiC ta TN) (tyeq_sym _ _ _ _ SI1)).
    + split; [eapply reds_trans; [exact (flat_reds_fletC _ _ _ _ _ _ _ _ Hirr' R2)
                                 | eapply reds_step; [apply r_fletbeta; exact Hirr' | apply reds_refl]]|].
      split; [exact TR|]. split; [exact (LRC_pTmEq_r _ _ _ _ _ _ X0 HQ0)|].
      eapply eq_trans.
      * exact (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA' RA' RC' Eew'' RN') (tyeq_sym _ _ _ _ HT)).
      * exact (eq_conv _ _ _ _ _ _ (flat_beta _ _ _ _ _ _ _ HiA' HiC' (ty_conv _ _ _ _ _ ta' EA) TN')
                 (tyeq_sym _ _ _ _ HTw)).
  - pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA HiC Twt TN) (tyeq_sym _ _ _ _ SI1)) as Tcw.
    pose proof (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HiA' HiC' Twu' TN') (tyeq_sym _ _ _ _ HTw)) as Tcw'.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eew) (eq_trans _ _ _ _ _ _ EM Eew')) as Eww.
    pose proof (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA EA EC Eww EN) (tyeq_sym _ _ _ _ SI1)) as Ecc.
    assert (Hne : neNfC2 D (tflet kC k Ah Ch wt Nh) (tflet kC k A'h C'h wu N'h) (inst1 Ch Mh) kC).
    { eapply (flat_neK2_flet _ Hp Hw); try eassumption.
      - exact (tyeq_sym _ _ _ _ SI1).
      - exact (tyeq_sym _ _ _ _ HTw). }
    pose proof (LRC_reflect_eq _ _ _ _ X0 _ _ Tcw Tcw' (flat_neC_flet _ _ _ _ _ _ Hk Nt)
                  (flat_neC_flet _ _ _ _ _ _ Hk Nu) Ecc Hne) as Hn.
    eapply sig_anti_eq; [exact X0 | | | exact Hn].
    + split; [exact (flat_reds_fletC _ _ _ _ _ _ _ _ Hirr R1) | split; [exact TL | split; [exact Tcw|]]].
      exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA RA RC Eew RN).
    + split; [exact (flat_reds_fletC _ _ _ _ _ _ _ _ Hirr' R2) | split; [exact TR | split; [exact Tcw'|]]].
      exact (eq_conv _ _ _ _ _ _ (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA' RA' RC' Eew'' RN') (tyeq_sym _ _ _ _ HT)).
Qed.

(** ** Normal-form data for the motive and the body *)

Lemma flat_motive_nf D k kC X X' C C' : wf D -> haspred D Pc ->
  isty D (tflat k X) k -> isty D (tflat k X') k -> tyeq D (tflat k X) (tflat k X') k ->
  tyeq (evar (tflat k X) k :: D) C C' kC ->
  forall E r, wren E r D -> exists vC,
    nfE (erestr Pe :: evar (tflat k (ren r X)) k :: E) (ren (upr r) C) (tsort kC) (usort kC) vC /\
    nfE (erestr Pe :: evar (tflat k (ren r X')) k :: E) (ren (upr r) C') (tsort kC) (usort kC) vC.
Proof.
  intros Hw Hp HiX HiX' HX HC E r w. pose proof (wren_wf _ _ _ w) as HwE.
  pose proof (ren_isty _ _ _ _ _ HiX w) as HiXE. pose proof (ren_isty _ _ _ _ _ HiX' w) as HiXE'.
  pose proof (ren_tyeq _ _ _ _ _ _ HC (wren_up_isty _ _ _ _ _ HiXE w)) as HCE.
  destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ HCE)) as (vC & n1 & n2).
  exists vC. split; [exact n1|].
  pose proof (tyeq_sym _ _ _ _ (ren_tyeq _ _ _ _ _ _ HX w)) as HXE.
  pose proof (wrenc_restr Pe _ _ _ (flat_ctx_w _ _ _ _ HwE HiXE' HXE)) as wc.
  assert (Hw2 : wf (erestr Pe :: evar (ren r (tflat k X')) k :: E)) by (apply wf_restr; apply wf_var; assumption).
  pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) n2 (hp_here _ _) wc (tyeq_refl _ _ _ (isty_sort _ _ Hw2))) as n3.
  rewrite !ren_upr_id' in n3. exact n3.
Qed.

Lemma flat_body_nf D k kC F F' T T' t t' PL : wf D -> haspred D Pc ->
  isty (elock Mflat :: D) F k -> isty (elock Mflat :: D) F' k -> tyeq (elock Mflat :: D) F F' k ->
  tyeq (ecrisp F k :: D) T T' kC -> LRC (ecrisp F k :: D) T kC PL -> pTmEq PL t t' ->
  forall E r, wren E r D -> exists v,
    nfC (ecrisp (ren r F) k :: E) (ren (upr r) t) (ren (upr r) T) kC v /\
    nfC (ecrisp (ren r F') k :: E) (ren (upr r) t') (ren (upr r) T') kC v.
Proof.
  intros Hw Hp HiF HiF' EF ET XL HL E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  pose proof (wren_lock Mflat _ _ _ w) as wl.
  pose proof (ren_isty _ _ _ _ _ HiF wl) as HiFE. pose proof (ren_isty _ _ _ _ _ HiF' wl) as HiFE'.
  pose proof (flat_wren_cup _ _ _ _ _ HiFE w) as w1.
  destruct (LRC_wk _ _ _ _ XL _ _ w1) as [P1 [XL1 (_ & _ & W3)]].
  destruct (LRC_esc_eq _ _ _ _ XL1 _ _ (W3 _ _ HL)) as (v & n1 & n2).
  exists v. split; [exact n1|].
  pose proof (nfC_conv _ _ _ _ _ _ n2 (hp_crisp _ _ _ _ HpE) (ren_tyeq _ _ _ _ _ _ ET w1)) as n3.
  exact (nfC_cctx _ _ _ _ _ _ _ _ n3 HpE HiFE' (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EF) wl)).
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
  eapply (flet_core D k kC _ _ _ _ _ _ _ _ P0 PM PD Hw Hp HiA HiC TM TN HiA' HiC' TM' TN' EA' HCC EMM HNN HT);
    try eassumption.
  - exact (flat_motive_nf _ _ _ _ _ _ _ Hw Hp HiX HiX' HX HCC).
  - intros E0 r0 w0. destruct (flat_body_nf _ _ _ _ _ _ _ _ _ _ Hw Hp HiA HiA' EA' EqN XL HL E0 r0 w0) as (v & n1 & n2).
    rewrite !ren_flatinst in n1, n2. exists v. split; assumption.
  - intros a a' Haa.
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

Lemma f_flat_betaC G A C a N k kC : isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  VTmC (elock Mflat :: G) a A k -> VTmC (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEqC G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros HA HC Va VN.
  pose proof (f_ty_csubstC _ _ _ _ _ _ _ VN Va) as VNa. rewrite inst1_flatinst in VNa.
  pose proof (f_fletC _ _ _ _ _ _ _ HA HC (f_fintC _ _ _ _ HA Va) VN) as Vc.
  vstartC. destruct (VNa Hn D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vc Hn Hw Hp V) as Tc.
  pose proof (VSubEqC_lock Mflat _ _ _ _ V) as V1.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V1) as [HiA0 EAs].
  pose proof (isty_flat_c _ Hp _ _ HiA0) as HiA.
  pose proof (flat_isty_c _ _ _ Hp Hw HiA) as HiX.
  destruct (Va (notPe_lock' Mflat _ Hn) D s s' Hw Hp V1) as [PA (XA & _ & Ha)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Ha) as Ta0. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Ha) as Ta0'.
  pose proof (typ_flat_c _ Hp _ _ _ Ta0) as Ta.
  pose proof (ty_fint _ _ _ _ HiA Ta) as Tfa.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as Hw0.
  pose proof (proj1 (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HC W0)) as HiC. cbn [subst] in HiC.
  pose proof (VSubEqC_cup _ _ _ _ _ _ HA Hw Hp V) as W1. pose proof (wf_cextC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VN (notPe_crisp' _ _ _ Hn) Hw1 (hp_crisp _ _ _ _ Hp) W1) as TN.
  rewrite subst_flatinst in TN.
  destruct (flat_notP_dec k) as [Hk | ->].
  - destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
    assert (red : redTmC D (subst s (tflet kC k A C (tfint a) N)) (subst s (inst1 N a))
                    (subst s (inst1 C (tfint a))) kC).
    { split; [|split; [exact Tc | split; [exact (LRC_pTm _ _ _ _ _ X h)|]]].
      - rewrite subst_inst1. cbn [subst].
        eapply reds_step; [apply r_fletbeta; exact (flat_fletirr_none _ _ Hk) | apply reds_refl].
      - rewrite !subst_inst1. cbn [subst]. exact (flat_beta _ _ _ _ _ _ _ HiA HiC Ta TN). }
    exact (LRC_tmtrans _ _ _ _ _ _ _ X (proj2 (LRC_anti _ _ _ _ X _ _ red h)) H).
  - (* [k = kP]: the [let ♭] reduces to the body at [⋆] *)
    destruct (packability _ _ _ Hp HiA0) as [PD XD].
    pose proof (prop_star_c _ _ Hp HiA0) as Ts.
    pose proof (VSubEqC_cext _ _ _ _ _ _ _ _ _ V XD (LRC_pEq_complete _ _ _ _ XD _ EAs)
                  (sig_prop_in _ _ _ _ _ Hp XD Ts Ta0')) as V'.
    destruct (VN (notPe_crisp' _ _ _ Hn) D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite flat_sub_flatinst in YQ. rewrite !subst_scons in HQ.
    pose proof (ty_fint _ _ _ _ HiA (typ_flat_c _ Hp _ _ _ Ts)) as Tfs.
    assert (SI : tyeq D (subst s (inst1 C (tfint a))) (inst1 (subst (ups s) C) (tfint tstar)) kC).
    { rewrite subst_inst1. cbn [subst].
      exact (inst_cong_c _ _ _ _ _ _ _ Hp HiX HiC (prop_irr _ _ _ _ Hp HiX Tfa Tfs) Tfa Tfs). }
    pose proof (LRC_conv _ _ _ _ _ _ X YQ (LRC_pEq_complete _ _ _ _ X _ SI)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    rewrite (subst_inst1 s' N a).
    eapply sig_anti_eq; [exact X | | exact (redTmC_refl _ _ _ _ (LRC_pTmEq_r _ _ _ _ _ _ X HQ0)) | exact HQ0].
    split; [|split; [exact Tc | split; [exact (LRC_pTmEq_l _ _ _ _ _ _ X HQ0)|]]].
    + cbn [subst]. eapply reds_step; [apply r_fletirr; reflexivity | apply reds_refl].
    + assert (Hok : fletirr_ok D kP tstar (subst s A)) by (right; repeat split; exact Hp).
      rewrite subst_inst1. cbn [subst].
      exact (flet_irr_eq _ _ _ _ _ _ _ _ Hok HiX HiA HiC Tfa TN).
Qed.
