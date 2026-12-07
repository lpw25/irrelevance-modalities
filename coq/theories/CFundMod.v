(** * Phase c, fundamental lemma: modalities, closed and extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NNfE NNfEAux NNfERen NNfESound NValid NFund0 NFund1 NFund3 NFund4 NFund10 NFundMain MLReProps MLReWk MComplete
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack
  CLRAnti CInv CValid CFund0 CFundSort CFundFall CFundSig ShapeTransparency CFundST.

(** ** Helpers *)

Lemma mod_red1 t u : red phc t u -> reds phc t u.
Proof. intros H. eapply reds_step; [exact H | apply reds_refl]. Qed.

Lemma mod_typ_r G t u A k D s s' : VTmEqC G t u A k -> ~ haspred G Pe -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  typ D (subst s' u) (subst s' A) k.
Proof.
  intros Vt Hn Hw Hp V.
  exact (VTmEqC_typ_l _ _ _ _ _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ Vt) Hn Hw Hp (VSubEqC_refl_r _ _ _ _ Hp V)).
Qed.

(** A pack for the substituted type of a judgement, from layer e. *)
Lemma mod_concl G t T k D s s' : typ (erestr Pe :: G) t T k -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  exists P, LRC D (subst s T) k P /\ pEq P (subst s' T).
Proof.
  intros H Hw Hp V. pose proof (e_typ_isty _ _ _ _ (hp_here _ _) H) as HT.
  destruct (subst_e_isty _ _ _ Hw Hp _ _ _ HT V) as [Hi E].
  destruct (packability _ _ _ Hp (c_isty _ _ _ Hp Hw Hi)) as [P X].
  exists P. split; [exact X|]. apply (LRC_pEq_complete _ _ _ _ X). exact (c_tyeq _ _ _ _ Hp Hw E).
Qed.

Lemma mod_concl_ty G t T k D s s' : typ G t T k -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  exists P, LRC D (subst s T) k P /\ pEq P (subst s' T).
Proof. intros H. apply mod_concl with (t := t). exact (e_typ _ _ _ _ H). Qed.

Lemma mod_concl_eq G t u T k D s s' : tmeq G t u T k -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  exists P, LRC D (subst s T) k P /\ pEq P (subst s' T).
Proof.
  intros H. apply mod_concl with (t := t). exact (proj1 (e_tmeq_typ _ _ _ _ _ (hp_here _ _) (e_tmeq _ _ _ _ _ H))).
Qed.

(** The pack of a proposition. *)
Lemma mod_prop_pack D T P t u : LRC D T kP P -> typ D t T kP -> typ D u T kP -> tmeq D t u T kP -> pTmEq P t u.
Proof.
  intros X Ht Hu E. destruct (LRC_LRC0 _ _ _ _ X) as [P0 [X0 E0]]. apply (PE_tmeq1 _ _ _ _ E0).
  inversion X0; subst; killC. cbn. unfold irrTmEq. split; [exact Ht | split; assumption].
Qed.

(** Anti-reduction, on the left and on the right. *)
Lemma mod_anti D T k P t u v : LRC D T k P -> reds phc t u -> typ D t T k -> tmeq D t u T k -> pTmEq P u v ->
  pTmEq P t v.
Proof.
  intros X R Ht E H. destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [Hu _].
  assert (Rt : redTmC D t u T k).
  { unfold redTmC. split; [exact R | split; [exact Ht | split; [exact (LRC_pTm _ _ _ _ _ X Hu) | exact E]]]. }
  destruct (LRC_anti _ _ _ _ X t u Rt Hu) as [_ Htu]. exact (LRC_tmtrans _ _ _ _ _ _ _ X Htu H).
Qed.

Lemma mod_anti_r D T k P t u v : LRC D T k P -> reds phc t u -> typ D t T k -> tmeq D t u T k -> pTmEq P v u ->
  pTmEq P v t.
Proof.
  intros X R Ht E H. apply (LRC_tmsym _ _ _ _ _ _ X). apply (mod_anti _ _ _ _ _ _ _ X R Ht E).
  exact (LRC_tmsym _ _ _ _ _ _ X H).
Qed.

(** Moving an element relation between packs of the same type. *)
Lemma mod_irr D T k P Q t u : LRC D T k P -> LRC D T k Q -> pTmEq P t u -> pTmEq Q t u.
Proof. intros X Y H. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ X _ Y) H). Qed.

Lemma mod_wf D T k P : LRC D T k P -> isty D T k.
Proof. intros X. exact (proj2 (proj2 (LRC_wf _ _ _ _ X))). Qed.

Lemma mod_refl D T k P : LRC D T k P -> redTy D T T k.
Proof. intros X. exact (redTy_refl _ _ _ (mod_wf _ _ _ _ X)). Qed.

Lemma mod_restr_c G : wf G -> wf (erestr Pc :: G).
Proof. intros Hw. exact (wf_restr _ _ Hw). Qed.

Lemma mod_ren_upr_id t : ren (upr (fun n => n)) t = t.
Proof. apply ren_var_id. intros [|n]; reflexivity. Qed.

(** Families at equal arguments, at a [¶] world. *)
Lemma mod_fam_eq D F kF C C' k' a a' : haspred D Pc -> wf D -> isty D F kF -> tyeq (evar F kF :: D) C C' k' ->
  typ D a F kF -> tmeq D a a' F kF -> tyeq D (inst1 C a) (inst1 C' a') k'.
Proof.
  intros Hp Hw HF EC Ta Ea.
  assert (HC' : isty (evar F kF :: D) C' k').
  { exact (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EC)). }
  assert (Ea' : tmeq D a a' (ren (fun n => n) F) kF) by (rewrite ren_id; exact Ea).
  pose proof (codT_eq D Hp D (fun n => n) (wren_id _ Hw) kF k' F C' a a' HF HC' Ea') as E2.
  unfold codT in E2. rewrite mod_ren_upr_id in E2.
  eapply tyeq_trans; [| apply tyeq_sym; exact E2].
  exact (tyeq_subst _ _ _ _ _ _ _ EC Ta).
Qed.

(** ** Erased values *)

Lemma f_dummyC G B i : haspred G Pe -> isty G B (kG i) -> VTmC G (tdummy B) B (kG i).
Proof. intros HP _ Hn. exfalso. exact (Hn HP). Qed.

Lemma f_cong_dummyC G B B' i : haspred G Pe -> tyeq G B B' (kG i) -> VTmEqC G (tdummy B) (tdummy B') B (kG i).
Proof. intros HP _ Hn. exfalso. exact (Hn HP). Qed.

(** ** Open modalities *)

(** Elements of [○ₑ A], and of propositions: the declarative facts. *)
Lemma mod_opene D A0 k Q t u : LRC D (topen Pe k A0) k Q -> typ D t (topen Pe k A0) k -> typ D u (topen Pe k A0) k ->
  tmeq D t u (topen Pe k A0) k -> pTmEq Q t u.
Proof.
  intros Y Ht Hu E. destruct (notP_dec k) as [Hk | ->].
  - pose proof (inv_openeC _ _ _ _ Y _ _ Hk (mod_refl _ _ _ _ Y)) as EP.
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact Ht | split; assumption].
  - exact (mod_prop_pack _ _ _ _ _ Y Ht Hu E).
Qed.

(** Under [¶], [○_c A] and [A] have the same elements, and [box_c], [unbox_c] compute away. *)
Lemma mod_openc_eq D A0 k Q PA : LRC D (topen Pc k A0) k Q -> LRC D A0 k PA -> PackEq PA Q.
Proof.
  intros Y XA. destruct (LRC_wf _ _ _ _ XA) as (Hw & Hp & HA).
  apply (LRC_conv _ _ _ _ _ _ XA Y). apply (LRC_pEq_complete _ _ _ _ XA).
  exact (tyeq_sym _ _ _ _ (tyeq_st_open _ _ _ Hp HA)).
Qed.

Lemma mod_box_red D A x k : haspred D Pc -> isty D A k -> typ D x A k -> redTmC D (tbox Pc x) x (topen Pc k A) k.
Proof.
  intros Hp HA Tx. split; [apply reds_one, r_box_st; reflexivity|].
  split; [apply ty_box, ty_wkr, Tx|].
  split; [exact (ty_conv _ _ _ _ _ Tx (tyeq_sym _ _ _ _ (tyeq_st_open _ _ _ Hp HA)))|].
  exact (box_st _ _ _ _ Hp HA Tx).
Qed.

Lemma mod_unbox_red D A x k : haspred D Pc -> isty D A k -> typ D x (topen Pc k A) k -> redTmC D (tunbox Pc x) x A k.
Proof.
  intros Hp HA Tx. split; [apply reds_one, r_unbox_st; reflexivity|].
  split; [exact (ty_unbox _ _ _ _ _ Tx Hp HA)|].
  split; [exact (ty_conv _ _ _ _ _ Tx (tyeq_st_open _ _ _ Hp HA))|].
  exact (st_unbox_gen _ _ _ _ Hp HA Tx).
Qed.

(** Anti-reduction on both sides. *)
Lemma mod_anti2 D T k P t t' u u' : LRC D T k P -> redTmC D t t' T k -> redTmC D u u' T k -> pTmEq P t' u' ->
  pTmEq P t u.
Proof.
  intros X Rt Ru H. destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h1 h2].
  pose proof (proj2 (LRC_anti _ _ _ _ X _ _ Rt h1)) as E1. pose proof (proj2 (LRC_anti _ _ _ _ X _ _ Ru h2)) as E2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X E1 (LRC_tmtrans _ _ _ _ _ _ _ X H (LRC_tmsym _ _ _ _ _ _ X E2))).
Qed.

Lemma mod_red_rev D T k P t t' u u' : LRC D T k P -> redTmC D t t' T k -> redTmC D u u' T k -> pTm P t' -> pTm P u' ->
  pTmEq P t u -> pTmEq P t' u'.
Proof.
  intros X Rt Ru h1 h2 H.
  pose proof (proj2 (LRC_anti _ _ _ _ X _ _ Rt h1)) as E1. pose proof (proj2 (LRC_anti _ _ _ _ X _ _ Ru h2)) as E2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (LRC_tmsym _ _ _ _ _ _ X E1) (LRC_tmtrans _ _ _ _ _ _ _ X H E2)).
Qed.

Lemma f_cong_boxC G P a a' A k : tmeq (erestr P :: G) a a' A k -> VTmEqC (erestr P :: G) a a' A k ->
  VTmEqC G (tbox P a) (tbox P a') (topen P k A) k.
Proof.
  intros Ea Va. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_box _ _ _ _ _ _ Ea) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|]. cbn [subst] in Y |- *.
  destruct P.
  - destruct (Va (notPe_restrc _ Hn) D s s' Hw Hp (conj V Hp)) as [R (XR & _ & H)].
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12. pose proof (mod_wf _ _ _ _ XR) as HA.
    apply (mod_anti2 _ _ _ _ _ _ _ _ Y (mod_box_red _ _ _ _ Hp HA T1) (mod_box_red _ _ _ _ Hp HA T2)).
    exact (PE_tmeq1 _ _ _ _ (mod_openc_eq _ _ _ _ _ Y XR) H).
  - pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Ea V) as E12.
    destruct (e_tmeq_typ _ _ _ _ _ (hp_here _ _) E12) as [T1 T2].
    eapply mod_opene; [exact Y | apply ty_box; exact T1 | apply ty_box; exact T2 | apply cong_box; exact E12].
Qed.

Lemma f_boxC G P a A k : typ (erestr P :: G) a A k -> VTmC (erestr P :: G) a A k -> VTmC G (tbox P a) (topen P k A) k.
Proof. intros Ta Va. exact (f_cong_boxC _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) Va). Qed.

Lemma f_cong_unboxC G P a a' A k : tmeq G a a' (topen P k A) k -> VTmEqC G a a' (topen P k A) k -> haspred G P ->
  isty G A k -> VTmEqC G (tunbox P a) (tunbox P a') A k.
Proof.
  intros Ea Va HP HA. vstartC. destruct P; [| exfalso; exact (Hn HP)].
  destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HA V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|].
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. cbn [subst] in XR, H |- *.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
  pose proof (mod_wf _ _ _ _ Y) as HA'.
  apply (mod_anti2 _ _ _ _ _ _ _ _ Y (mod_unbox_red _ _ _ _ Hp HA' T1) (mod_unbox_red _ _ _ _ Hp HA' T2)).
  exact (PE_tmeq2 _ _ _ _ (mod_openc_eq _ _ _ _ _ XR Y) H).
Qed.

Lemma f_unboxC G P a A k : typ G a (topen P k A) k -> VTmC G a (topen P k A) k -> haspred G P -> isty G A k ->
  VTmC G (tunbox P a) A k.
Proof. intros Ta Va. exact (f_cong_unboxC _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) Va). Qed.

Lemma f_open_betaC G P a A k : typ G a A k -> VTmC G a A k -> haspred G P -> VTmEqC G (tunbox P (tbox P a)) a A k.
Proof.
  intros Ta Va HP. vstartC. destruct P; [| exfalso; exact (Hn HP)].
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (mod_wf _ _ _ _ XR) as HA. cbn [subst].
  apply (mod_anti _ _ _ _ _ _ _ XR (reds_step _ _ _ _ (r_unbox_st phc _ eq_refl) (mod_red1 _ _ (r_box_st phc _ eq_refl))));
    [| exact (open_beta _ _ _ _ _ T1 Hp) | exact H].
  apply ty_unbox; [apply ty_box; apply ty_wkr; exact T1 | exact Hp | exact HA].
Qed.

Lemma f_open_etaC G P a b A k : typ G a (topen P k A) k -> typ G b (topen P k A) k ->
  tmeq (erestr P :: G) (tunbox P a) (tunbox P b) A k -> VTmC G a (topen P k A) k -> VTmC G b (topen P k A) k ->
  VTmEqC (erestr P :: G) (tunbox P a) (tunbox P b) A k -> VTmEqC G a b (topen P k A) k.
Proof.
  intros Ta Tb Eu Va Vb Vu. vstartC.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1.
  pose proof (ty_conv _ _ _ _ _ (mod_typ_r _ _ _ _ _ _ _ _ Vb Hn Hw Hp V) (tyeq_sym _ _ _ _ (LRC_pEq _ _ _ _ _ XR ER))) as T2.
  cbn [subst] in *. destruct P.
  - destruct (Vu (notPe_restrc _ Hn) D s s' Hw Hp (conj V Hp)) as [R' (XR' & _ & H')]. cbn [subst] in H'.
    pose proof (mod_wf _ _ _ _ XR') as HA. pose proof (mod_openc_eq _ _ _ _ _ XR XR') as PE.
    destruct (LRC_pTmEq_pTm _ _ _ _ XR _ _ H) as [ha _].
    pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hn Hw Hp V XR) as Hb'. destruct (LRC_pTmEq_pTm _ _ _ _ XR _ _ Hb') as [_ hb].
    apply (PE_tmeq1 _ _ _ _ PE).
    exact (mod_red_rev _ _ _ _ _ _ _ _ XR' (mod_unbox_red _ _ _ _ Hp HA T1) (mod_unbox_red _ _ _ _ Hp HA T2)
             (PE_tm2 _ _ _ PE ha) (PE_tm2 _ _ _ PE hb) H').
  - pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Eu V) as E'. cbn [subst] in E'.
    apply (mod_opene _ _ _ _ _ _ XR T1 T2). apply open_eta; assumption.
Qed.

(** ** Closed modalities: boxes and β *)

Lemma f_cong_cboxC G P a a' A k : tmeq G a a' A k -> VTmEqC G a a' A k ->
  VTmEqC G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros Ea Va. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_cbox _ P _ _ _ _ Ea) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|].
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & H)]. cbn [subst] in Y |- *.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12.
  pose proof (ty_cbox _ P _ _ _ T1) as C1. pose proof (ty_cbox _ P _ _ _ T2) as C2.
  pose proof (cong_cbox _ P _ _ _ _ E12) as CE.
  destruct P.
  - exact (mod_prop_pack _ _ _ _ _ Y C1 C2 CE).
  - destruct (inv_closedC _ _ _ _ Y _ _ I (mod_refl _ _ _ _ Y)) as (PA & XA & EP).
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact C1 | split; [exact C2 | split; [exact CE|]]].
    exists (tcbox Pe (subst s a)), (tcbox Pe (subst s' a')).
    split; [exact (redTmC_refl _ _ _ _ C1)|]. split; [exact (redTmC_refl _ _ _ _ C2)|].
    left. exists (subst s a), (subst s' a'). split; [reflexivity|]. split; [reflexivity|].
    exact (mod_irr _ _ _ _ _ _ _ XR XA H).
Qed.

Lemma f_cboxC G P a A k : typ G a A k -> VTmC G a A k -> VTmC G (tcbox P a) (tclosed P k A) (kpred P (lvl k)).
Proof. intros Ta Va. exact (f_cong_cboxC _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) Va). Qed.


(** ** Codes *)

Lemma mod_U_in D k P X Y : LRC D (tsort k) (usort k) P -> typ D X (tsort k) (usort k) -> typ D Y (tsort k) (usort k) ->
  tmeq D X Y (tsort k) (usort k) -> nfK2 D X Y (tsort k) (usort k) -> pTmEq P X Y.
Proof.
  intros XP TX TY E N. pose proof (inv_UC _ _ _ _ XP k (notP_usort k) (mod_refl _ _ _ _ XP)) as EP.
  apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact TX | split; [exact TY | split; assumption]].
Qed.

Lemma mod_U_out D k P X Y : LRC D (tsort k) (usort k) P -> pTmEq P X Y -> nfK2 D X Y (tsort k) (usort k).
Proof.
  intros XP H. pose proof (inv_UC _ _ _ _ XP k (notP_usort k) (mod_refl _ _ _ _ XP)) as EP.
  pose proof (PE_tmeq1 _ _ _ _ EP H) as H'. cbn in H'. exact (proj2 (proj2 (proj2 H'))).
Qed.

Lemma mod_code_nf D X Y k : typ D X (tsort k) (usort k) -> typ D Y (tsort k) (usort k) ->
  (forall E r, wren E r D -> exists v, nfcC E (ren r X) k v /\ nfcC E (ren r Y) k v) -> nfK2 D X Y (tsort k) (usort k).
Proof.
  intros TX TY H E r w. destruct (H E r w) as (v & HX & HY). exists v.
  pose proof (redTy_refl _ _ _ (isty_sort _ k (wren_wf _ _ _ w))) as RS.
  split; eapply nfC_code; [exact (notP_usort k) | exact RS | apply redTmC_refl; exact (ren_typ _ _ _ _ _ _ TX w) | exact HX
                          | exact (notP_usort k) | exact RS | apply redTmC_refl; exact (ren_typ _ _ _ _ _ _ TY w) | exact HY].
Qed.

Lemma f_cong_openC G P A A' k : tmeq (erestr P :: G) A A' (tsort k) (usort k) ->
  VTmEqC (erestr P :: G) A A' (tsort k) (usort k) -> VTmEqC G (topen P k A) (topen P k A') (tsort k) (usort k).
Proof.
  intros EA VA. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_open _ _ _ _ _ EA) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|]. cbn [subst] in Y |- *.
  destruct P.
  - destruct (VA (notPe_restrc _ Hn) D s s' Hw Hp (conj V Hp)) as [R (XR & _ & H)]. cbn [subst] in XR.
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12. pose proof (mod_U_out _ _ _ _ _ XR H) as N.
    assert (C1 : typ D (topen Pc k (subst s A)) (tsort k) (usort k)) by (apply ty_openform; apply ty_wkr; exact T1).
    assert (C2 : typ D (topen Pc k (subst s' A')) (tsort k) (usort k)) by (apply ty_openform; apply ty_wkr; exact T2).
    eapply mod_U_in; [exact Y | exact C1 | exact C2 | apply cong_open; apply eq_wkr; exact E12 |].
    apply mod_code_nf; [exact C1 | exact C2 |].
    intros E r w. pose proof (wren_unrestr _ _ _ _ (wren_restr Pc _ _ _ w)) as w'.
    destruct (N _ _ w') as (v & N1 & N2). exists (topen Pc k v). cbn [ren].
    split; apply nfcC_openc; [apply kle_refl | exact N1 | apply kle_refl | exact N2].
  - pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ EA V) as E12. cbn [subst] in E12.
    destruct (e_tmeq_typ _ _ _ _ _ (hp_here _ _) E12) as [T1 T2].
    assert (C1 : typ D (topen Pe k (subst s A)) (tsort k) (usort k)) by (apply ty_openform; exact T1).
    assert (C2 : typ D (topen Pe k (subst s' A')) (tsort k) (usort k)) by (apply ty_openform; exact T2).
    eapply mod_U_in; [exact Y | exact C1 | exact C2 | apply cong_open; exact E12 |].
    apply mod_code_nf; [exact C1 | exact C2 |].
    intros E r w. pose proof (ren_tmeq _ _ _ _ _ _ _ E12 (wren_restr Pe _ _ _ w)) as Er.
    destruct (complete_e _ _ _ _ _ (hp_here _ _) Er) as (v & N1 & N2). exists (topen Pe k v). cbn [ren].
    split; apply nfcC_opene; [apply kle_refl | exact N1 | apply kle_refl | exact N2].
Qed.

Lemma f_openformC G P A k : typ (erestr P :: G) A (tsort k) (usort k) -> VTmC (erestr P :: G) A (tsort k) (usort k) ->
  VTmC G (topen P k A) (tsort k) (usort k).
Proof. intros TA VA. exact (f_cong_openC _ _ _ _ _ (eq_refl' _ _ _ _ TA) VA). Qed.

Lemma f_cong_closedC G P A A' k : tmeq G A A' (tsort k) (usort k) -> VTmEqC G A A' (tsort k) (usort k) ->
  VTmEqC G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros EA VA. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_closed _ P _ _ _ EA) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|]. cbn [subst] in Y |- *.
  destruct (VA Hn D s s' Hw Hp V) as [R (XR & _ & H)]. cbn [subst] in XR.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12. pose proof (mod_U_out _ _ _ _ _ XR H) as N.
  pose proof (ty_closedform _ P _ _ T1) as C1. pose proof (ty_closedform _ P _ _ T2) as C2.
  eapply mod_U_in; [exact Y | exact C1 | exact C2 | apply cong_closed; exact E12 |].
  apply mod_code_nf; [exact C1 | exact C2 |].
  intros E r w. destruct (N _ _ w) as (v & N1 & N2). exists (tclosed P k v). cbn [ren].
  split; apply nfcC_closed; [apply kle_refl | exact N1 | apply kle_refl | exact N2].
Qed.

Lemma f_closedformC G P A k : typ G A (tsort k) (usort k) -> VTmC G A (tsort k) (usort k) ->
  VTmC G (tclosed P k A) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. intros TA VA. exact (f_cong_closedC _ _ _ _ _ (eq_refl' _ _ _ _ TA) VA). Qed.

(** ** [letbox] *)

(** The constancy premise of [letbox_ₑ], substituted. *)
Lemma lb_cst_subst G A B b k kC D s s' : wf D -> haspred D Pc -> VSubEqC D s s' G -> isty G A k ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk (subst s A)) k :: evar (subst s A) k :: D)
    (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (boxinst Pe (subst (ups s) B))) kC.
Proof.
  intros Hw Hp V HA Hc.
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  pose proof (tmeq_phase_unsharp _ _ _ _ _ _ Hc) as H1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp Vl) as VA.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp Vl) as HwA.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA1 HwA (hp_var _ _ _ _ Hp) VA) as VA2.
  pose proof (wf_extC _ _ _ _ _ _ HA1 HwA (hp_var _ _ _ _ Hp) VA) as HwA2.
  pose proof (subst_e_tmeq _ _ _ HwA2 (hp_var _ _ _ _ (hp_var _ _ _ _ Hp)) _ _ _ _ _ H1 VA2) as H2.
  rewrite !subst_wk, <- ren_uprS_subst, subst_boxinst in H2.
  apply tmeq_phase_sharp. exact H2.
Qed.

(** Moving the motive and the body of a [letbox] to a convertible annotation. *)
Lemma letbox_conv D P A A' B B' b k kC : haspred D Pc -> isty D A' k -> tyeq D A A' k ->
  tyeq (evar (tclosed P k A) (kpred P (lvl k)) :: D) B B' kC ->
  typ (evar A k :: D) b (boxinst P B') kC ->
  tyeq (evar (tclosed P k A') (kpred P (lvl k)) :: D) B B' kC /\ typ (evar A' k :: D) b (boxinst P B') kC /\
  tyeq (evar A' k :: D) (boxinst P B) (boxinst P B') kC.
Proof.
  intros Hp HA' EA EB Tb. pose proof (isty_wf _ _ _ HA') as Hw.
  pose proof (tyeq_closed_cong_c D Hp Hw P _ _ _ (tyeq_sym _ _ _ _ EA)) as EC.
  pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp EC)) as HC'.
  pose proof (wrenc_head D (tclosed P k A) (tclosed P k A') (kpred P (lvl k)) Hw HC' EC) as w1.
  pose proof (renc_tyeq _ _ _ _ _ _ EB w1) as EB'. rewrite !ren_upr_id' in EB'.
  pose proof (wrenc_head D A A' k Hw HA' (tyeq_sym _ _ _ _ EA)) as w2.
  pose proof (renc_typ _ _ _ _ _ _ Tb w2) as Tb'. rewrite !ren_upr_id' in Tb'.
  pose proof (tyeq_boxinst _ _ _ P _ _ kC EB' HA') as EBB.
  split; [exact EB' | split; [exact Tb' | exact EBB]].
Qed.

(** ** [letbox] *)

Lemma mod_reds_letbox ph P kA kC A B a a' b : lbopen ph P = true -> reds ph a a' ->
  reds ph (tletbox P kA kC A B a b) (tletbox P kA kC A B a' b).
Proof.
  intros HL R. induction R; [apply reds_refl|].
  eapply reds_step; [apply r_letbox; [exact HL | eassumption] | exact IHR].
Qed.

Lemma neC_letbox kA kC A B n b : neutral phc n -> neutral phc (tletbox Pe kA kC A B n b).
Proof.
  intros [Hw Hc]. split; [cbn; split; [reflexivity | split; [exact Hw | destruct n; cbn in *; tauto]] | cbn; tauto].
Qed.

Lemma mod_ups_ren r s t : ren (upr r) (subst (ups s) t) = subst (ups (fun n => ren r (s n))) t.
Proof. rewrite ren_subst. apply subst_ext. intros n. apply upr_ups. Qed.

(** The declarative facts of a [letbox_ₑ] whose scrutinee reduces. *)
Lemma mod_letbox_stepE D A0 k kC C c t w T : haspred D Pc -> isty D A0 k ->
  isty (evar (tclosed Pe k A0) (kG (lvl k)) :: D) C kC -> typ (evar A0 k :: D) c (boxinst Pe C) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A0) k :: evar A0 k :: D) (wk c) (ren (upr S) c) (wk (boxinst Pe C)) kC ->
  redTmC D t w (tclosed Pe k A0) (kG (lvl k)) -> tyeq D (inst1 C t) T kC ->
  reds phc (tletbox Pe k kC A0 C t c) (tletbox Pe k kC A0 C w c) /\ typ D (tletbox Pe k kC A0 C t c) T kC /\
  typ D (tletbox Pe k kC A0 C w c) T kC /\ tmeq D (tletbox Pe k kC A0 C t c) (tletbox Pe k kC A0 C w c) T kC.
Proof.
  intros Hp HA HC Hc Hcst (R & Tt & Tw & E) ET.
  pose proof (isty_wf _ _ _ HA) as Hw.
  assert (ET' : tyeq D (inst1 C w) T kC).
  { eapply tyeq_trans; [| exact ET]. apply (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw (proj1 (c_tyeq_isty _ _ _ _ Hp (tyeq_refl _ _ _ (isty_closed_c _ Hp Pe _ _ HA)))) (tyeq_refl _ _ _ HC) Tw).
    exact (eq_sym _ _ _ _ _ E). }
  split; [exact (mod_reds_letbox phc Pe _ _ _ _ _ _ _ eq_refl R)|].
  split; [eapply ty_conv; [eapply ty_letbox; [exact HA | exact Tt | exact HC | exact Hc | exact Hcst] | exact ET]|].
  split; [eapply ty_conv; [eapply ty_letbox; [exact HA | exact Tw | exact HC | exact Hc | exact Hcst] | exact ET']|].
  eapply eq_conv; [| exact ET].
  eapply cong_letbox; [apply tyeq_refl; exact HA | apply tyeq_refl; exact HC | exact E | apply eq_refl'; exact Hc
                       | exact Hcst | exact Hcst].
Qed.

Lemma mod_letbox_betaE D A0 k kC C c x T : haspred D Pc ->
  isty (evar (tclosed Pe k A0) (kG (lvl k)) :: D) C kC -> typ (evar A0 k :: D) c (boxinst Pe C) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A0) k :: evar A0 k :: D) (wk c) (ren (upr S) c) (wk (boxinst Pe C)) kC ->
  typ D x A0 k -> tyeq D (inst1 C (tcbox Pe x)) T kC ->
  tmeq D (tletbox Pe k kC A0 C (tcbox Pe x) c) (inst1 c x) T kC.
Proof.
  intros Hp HC Hc Hcst Tx ET. eapply eq_conv; [| exact ET]. eapply closed_beta; [exact Tx | exact HC | exact Hc | exact Hcst].
Qed.

(** Normal forms of neutral [letbox_ₑ]es. *)
Lemma mod_out_letboxE E n vn k kC A C c vC vc T : haspred E Pc -> wf E ->
  neOut E n vn (tclosed Pe k A) (kG (lvl k)) -> isty E A k ->
  nfE (erestr Pe :: evar (tclosed Pe k A) (kG (lvl k)) :: E) C (tsort kC) (usort kC) vC ->
  nfC (evar A k :: E) c (boxinst Pe C) kC vc -> notP kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: E) (wk c) (ren (upr S) c) (wk (boxinst Pe C)) kC ->
  tyeq E (inst1 C n) T kC ->
  neOut E (tletbox Pe k kC A C n c) (tletbox Pe k kC tstar vC vn vc) T kC.
Proof.
  intros Hp Hw (T0 & kn & Hn & Hs & E0) HA NC Nc HkC Hc ET.
  pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) I) as Hkn.
  pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
  pose proof (isty_closed_c _ Hp Pe _ _ HA) as HC.
  destruct (inf_whnf _ Hp _ _ _ _ _ Hs Hkn HT E0 (redTy_refl _ _ _ HC) I) as (W & m & RW & HW & EW & HX).
  destruct (c_inv_closed _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ (redTy_refl _ _ _ HX)) as (A0' & R' & EA).
  apply redTy_whnf_eq in R'; [| exact HW]. subst W.
  destruct (inv_closed_c _ _ _ Hp Hw Hkn _ _ _ RW) as (Hkle & HA0').
  pose proof (isty_closed_c _ Hp Pe _ _ HA0') as HC0'.
  exists (inst1 C n), kC. split; [|split; [apply samecls_refl | exact (tyeqk_of _ _ _ kC kC (samecls_refl _) ET)]].
  eapply nfneC_letbox; [exact Hn | exact Hkn | exact RW | exact (tyeq_sym _ _ _ _ EA) | | exact HA | exact NC | exact Nc
                       | exact HkC | exact Hc].
  eapply ty_conv; [exact (tm_down _ _ _ _ _ _ RW Hkle HC0' Tn) | exact (tyeq_closed_cong_c E Hp Hw Pe _ _ _ (tyeq_sym _ _ _ _ EA))].
Qed.

(** [letbox_ₑ], into a motive of any sort. *)
Lemma f_cong_letboxCE G A A' B B' a a' b b' k kC : tyeq G A A' k ->
  tyeq (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
  tmeq G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
  tmeq (evar A k :: G) b b' (boxinst Pe B) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst Pe B)) kC ->
  VTmEqC G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
  VTmEqC (evar A k :: G) b b' (boxinst Pe B) kC ->
  VTmEqC G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros EA EB Ea Eb Hc Hc' Va Vb. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_letbox _ _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb Hc Hc') Hw Hp V)
    as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|].
  assert (HA : isty G A k) by exact (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Eb))).
  assert (HC : isty G (tclosed Pe k A) (kpred Pe (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as HwA. pose proof (wf_extC _ _ _ _ _ _ HC Hw Hp V) as HwC.
  pose proof (proj2 (wf_inv_var _ _ _ HwC)) as HCs. cbn [subst] in HCs.
  pose proof (subst_tyeq_c _ _ _ HwC (hp_var _ _ _ _ Hp) _ _ _ _ EB VC) as EBs. cbn [subst] in EBs.
  pose proof (subst_tyeq_c _ _ _ HwC (hp_var _ _ _ _ Hp) _ _ _ _ (tyeq_trans _ _ _ _ _ EB (tyeq_sym _ _ _ _ EB)) VC)
    as EBss. cbn [subst] in EBss.
  destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EBs) as [HB1 HB2].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HA' EAA].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EAs)) as HA2'.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & Ha)]. cbn [subst] in XR, Ha.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR Ha) as Ta1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR Ha) as Ta2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR Ha) as Ea12.
  destruct (Vb (notPe_var' _ _ _ Hn) _ _ _ HwA (hp_var _ _ _ _ Hp) VA) as [Rb (XRb & _ & Hb)].
  rewrite subst_boxinst in XRb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XRb Hb) as Tb1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XRb Hb) as Tb2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XRb Hb) as Eb12.
  pose proof (tyeq_boxinst _ _ _ _ _ _ _ EBs HA') as EBB.
  pose proof (tyeq_boxinst _ _ _ _ _ _ _ EBss HA') as EBBss.
  pose proof (ty_conv _ _ _ _ _ Tb2 EBB) as Tb2'.
  destruct (letbox_conv _ _ _ _ _ _ _ _ _ Hp HA2' EAs EBs Tb2') as (EBs2 & Tb2c & EBB2).
  pose proof (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EBs2)) as HB2c.
  pose proof (ty_conv _ _ _ _ _ Ta2 (tyeq_closed_cong_c _ Hp Hw Pe _ _ _ EAs)) as Ta2'.
  (* the constancy premises, substituted *)
  pose proof (lb_cst_subst _ _ _ _ _ _ _ _ _ Hw Hp V HA Hc) as Hcs.
  pose proof (lb_cst_subst _ _ _ _ _ _ _ _ _ Hw Hp (VSubEqC_refl_r _ _ _ _ Hp V) HA Hc') as Hcs'.
  pose proof (lb_cst_conv _ _ _ _ _ _ _ _ Hw HA' EAA EBBss Hcs') as Hcs''.
  pose proof (lb_cst_conv _ _ _ _ _ _ _ _ Hw HA2' (tyeq_sym _ _ _ _ EAs) (tyeq_sym _ _ _ _ EBB2) Hcs'') as Hc2c.
  rewrite subst_inst1 in Y. cbn [subst].
  assert (ET2 : tyeq D (inst1 (subst (ups s') B') (subst s' a')) (inst1 (subst (ups s) B) (subst s a)) kC)
    by (apply tyeq_sym; exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs EBs Ta1 Ea12)).
  pose proof (ty_letbox _ _ _ _ _ _ _ _ HA' Ta1 HB1 Tb1 Hcs) as L1.
  pose proof (ty_conv _ _ _ _ _ (ty_letbox _ _ _ _ _ _ _ _ HA2' Ta2' HB2c Tb2c Hc2c) ET2) as L2.
  pose proof (cong_letbox _ _ _ _ _ _ _ _ _ _ _ _ EAs EBs Ea12 Eb12 Hcs Hcs'') as LE.
  destruct (notP_dec kC) as [HkC | ->]; [| exact (mod_prop_pack _ _ _ _ _ Y L1 L2 LE)].
  destruct (inv_closedC _ _ _ _ XR _ _ I (mod_refl _ _ _ _ XR)) as (PA & XA & EP).
  pose proof (PE_tmeq1 _ _ _ _ EP Ha) as Hc0. cbn in Hc0. destruct Hc0 as (_ & _ & _ & wt & wu & Rt & Ru & Hc0).
  pose proof (tyeq_refl _ _ _ (c_typ_isty _ _ _ _ Hp L1)) as ET1.
  destruct (mod_letbox_stepE _ _ _ _ _ _ _ _ _ Hp HA' HB1 Tb1 Hcs Rt ET1) as (Rd1 & U1 & U1w & F1).
  pose proof (redTmC_conv _ _ _ _ _ _ Ru (tyeq_closed_cong_c _ Hp Hw Pe _ _ _ EAs)) as Ru'.
  destruct (mod_letbox_stepE _ _ _ _ _ _ _ _ _ Hp HA2' HB2c Tb2c Hc2c Ru' ET2) as (Rd2 & U2 & U2w & F2).
  apply (mod_anti _ _ _ _ _ _ _ Y Rd1 U1 F1). apply (mod_anti_r _ _ _ _ _ _ _ Y Rd2 U2 F2).
  destruct Rt as (_ & _ & Twt & Et). destruct Ru as (_ & _ & Twu & Eu).
  destruct Hc0 as [(x & x' & -> & -> & Hx) | (Nt & Nu & HN)].
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Hx) as Tx. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Hx) as Tx'.
    pose proof (ty_conv _ _ _ _ _ Tx' EAs) as Tx''.
    assert (EX1 : tyeq D (inst1 (subst (ups s) B) (tcbox Pe x)) (inst1 (subst (ups s) B) (subst s a)) kC).
    { exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs (tyeq_refl _ _ _ HB1) Twt (eq_sym _ _ _ _ _ Et)). }
    assert (EX2 : tyeq D (inst1 (subst (ups s') B') (tcbox Pe x')) (inst1 (subst (ups s) B) (subst s a)) kC).
    { eapply tyeq_trans; [| exact ET2].
      exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs (tyeq_refl _ _ _ HB2) Twu (eq_sym _ _ _ _ _ Eu)). }
    apply (mod_anti _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_letboxbeta phc Pe _ _ _ _ _ _ eq_refl)) U1w
             (mod_letbox_betaE _ _ _ _ _ _ _ _ Hp HB1 Tb1 Hcs Tx EX1)).
    apply (mod_anti_r _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_letboxbeta phc Pe _ _ _ _ _ _ eq_refl)) U2w
             (mod_letbox_betaE _ _ _ _ _ _ _ _ Hp HB2c Tb2c Hc2c Tx'' EX2)).
    assert (PAs : pEq PA (subst s' A)) by exact (LRC_pEq_complete _ _ _ _ XA _ EAA).
    destruct (Vb (notPe_var' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA PAs Hx)) as [Rb' (XRb' & _ & Hb')].
    rewrite !subst_scons in XRb'. rewrite !subst_scons in Hb'. rewrite subst_boxinst, inst1_boxinst in XRb'.
    apply (PE_tmeq1 _ _ _ _ (LRC_conv _ _ _ _ _ _ XRb' Y (LRC_pEq_complete _ _ _ _ XRb' _ EX1))). exact Hb'.
  - apply (LRC_reflect_eq _ _ _ _ Y); [exact U1w | exact U2w | apply neC_letbox; exact Nt | apply neC_letbox; exact Nu
                                       | exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ F1) (eq_trans _ _ _ _ _ _ LE F2)) |].
    intros E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
    destruct (neNfC20_out _ _ _ _ _ (HN E r w)) as (vn & O1 & O2). cbn [ren] in O1, O2.
    pose proof (ren_isty _ _ _ _ _ HA' w) as HAr. pose proof (ren_isty _ _ _ _ _ HA2' w) as HA2r.
    pose proof (ren_tyeq _ _ _ _ _ _ EAs w) as EAr.
    pose proof (ren_isty _ _ _ _ _ HCs w) as HCr. cbn [ren] in HCr.
    pose proof (ren_tyeq _ _ _ _ _ _ EBs (wren_up_isty _ (tclosed Pe k (subst s A)) _ _ r HCr w)) as EBr. cbn [ren] in EBr.
    destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ EBr)) as (vC & NC1 & NC2).
    pose proof (tyeq_closed_cong_c E HpE HwE Pe _ _ _ (tyeq_sym _ _ _ _ EAr)) as ECr. cbn [kpred] in ECr.
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpE ECr)) as HC2r.
    assert (NC2c : nfE (erestr Pe :: evar (tclosed Pe k (ren r (subst s' A'))) (kG (lvl k)) :: E)
                     (ren (upr r) (subst (ups s') B')) (tsort kC) (usort kC) vC).
    { pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) NC2 (hp_here _ _)
                   (wrenc_restr Pe _ _ _ (wrenc_head _ _ _ _ HwE HC2r ECr))) as H'.
      rewrite !ren_upr_id' in H'. apply H'. apply tyeq_refl_usort. apply wf_restr. apply wf_var; [exact HwE | exact HC2r]. }
    pose proof (VSubEqC_wk _ _ _ _ _ _ w V) as VE.
    pose proof (VSubEqC_up _ _ _ _ _ _ HA HwE HpE VE) as VAE.
    destruct (Vb (notPe_var' _ _ _ Hn) _ _ _ (wf_extC _ _ _ _ _ _ HA HwE HpE VE) (hp_var _ _ _ _ HpE) VAE)
      as [Rc (XRc & _ & Hc'')].
    destruct (LRC_esc_eq _ _ _ _ XRc _ _ Hc'') as (vc & Nc1 & Nc2).
    rewrite subst_boxinst in Nc1, Nc2. rewrite <- !mod_ups_ren in Nc1, Nc2. rewrite <- !ren_subst in Nc1, Nc2.
    pose proof (ren_tyeq _ _ _ _ _ _ EBB (wren_up_isty _ (subst s A) _ _ r HAr w)) as EBBr. rewrite !ren_boxinst in EBBr.
    pose proof (nfC_conv _ _ _ _ _ _ Nc2 (hp_var _ _ _ _ HpE) EBBr) as Nc2'.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ Nc2' HpE HA2r (tyeq_sym _ _ _ _ EAr)) as Nc2c.
    pose proof (renc_tmeq _ _ _ _ _ _ _ Hcs (wrenc_lctx _ _ _ _ _ (wren_wrenc _ _ _ w) HA')) as Hcr.
    rewrite <- !wk_ren, <- ren_uprS_ren, ren_boxinst in Hcr.
    pose proof (renc_tmeq _ _ _ _ _ _ _ Hc2c (wrenc_lctx _ _ _ _ _ (wren_wrenc _ _ _ w) HA2')) as Hc2r.
    rewrite <- !wk_ren, <- ren_uprS_ren, ren_boxinst in Hc2r.
    assert (Ty1 : tyeq E (inst1 (ren (upr r) (subst (ups s) B)) (ren r wt)) (ren r (inst1 (subst (ups s) B) (subst s a))) kC).
    { rewrite ren_inst1. apply (mod_fam_eq _ _ _ _ _ _ _ _ HpE HwE HCr (tyeq_refl _ _ _ (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ HpE) EBr)))).
      - exact (ren_typ _ _ _ _ _ _ Twt w).
      - exact (ren_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Et) w). }
    assert (Ty2 : tyeq E (inst1 (ren (upr r) (subst (ups s') B')) (ren r wu)) (ren r (inst1 (subst (ups s) B) (subst s a))) kC).
    { rewrite ren_inst1. apply (mod_fam_eq _ _ _ _ _ _ _ _ HpE HwE HCr (tyeq_sym _ _ _ _ EBr)).
      - exact (ren_typ _ _ _ _ _ _ Twu w).
      - exact (ren_tmeq _ _ _ _ _ _ _ (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eu) (eq_sym _ _ _ _ _ Ea12)) w). }
    pose proof (neOut_conv _ _ _ _ _ _ O2 (tyeq_sym _ _ _ _ ECr)) as O2'.
    cbn [ren].
    exact (neOut_20 _ _ _ _ _ _ (mod_out_letboxE _ _ _ _ _ _ _ _ _ _ _ HpE HwE O1 HAr NC1 Nc1 HkC Hcr Ty1)
                                (mod_out_letboxE _ _ _ _ _ _ _ _ _ _ _ HpE HwE O2' HA2r NC2c Nc2c HkC Hc2r Ty2)).
Qed.

Lemma f_letboxCE G A B a b k kC : isty G A k -> typ G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pe B) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
  VTmC G a (tclosed Pe k A) (kpred Pe (lvl k)) -> VTmC (evar A k :: G) b (boxinst Pe B) kC ->
  VTmC G (tletbox Pe k kC A B a b) (inst1 B a) kC.
Proof.
  intros HA Ta HB Tb Hc Va Vb.
  exact (f_cong_letboxCE _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Ta)
           (eq_refl' _ _ _ _ Tb) Hc Hc Va Vb).
Qed.

Lemma f_closed_betaCE G A B a b k kC : typ G a A k ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pe B) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
  VTmC G a A k -> VTmC (evar A k :: G) b (boxinst Pe B) kC ->
  VTmEqC G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC.
Proof.
  intros Ta HB Tb Hc Va Vb.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vb Va) as Vr. rewrite inst1_boxinst in Vr.
  vstartC. destruct (Vr Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta'.
  assert (HA : isty G A k) by exact (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))).
  assert (HC : isty G (tclosed Pe k A) (kpred Pe (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (proj1 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HC Hw Hp V) (hp_var _ _ _ _ Hp) _ _ _ HB VC)) as HB'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb (notPe_var' _ _ _ Hn) (wf_extC _ _ _ _ _ _ HA Hw Hp V)
                (hp_var _ _ _ _ Hp) VA) as Tb'.
  rewrite subst_boxinst in Tb'. cbn [subst] in HB'.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HA'.
  pose proof (lb_cst_subst _ _ _ _ _ _ _ _ _ Hw Hp V HA Hc) as Hcs.
  assert (ET : subst s (inst1 B (tcbox Pe a)) = inst1 (subst (ups s) B) (tcbox Pe (subst s a)))
    by (rewrite subst_inst1; reflexivity).
  rewrite ET in XR. rewrite subst_inst1 in H. cbn [subst].
  apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_letboxbeta phc Pe _ _ _ _ _ _ eq_refl))); [| | exact H].
  - eapply ty_letbox; [exact HA' | apply ty_cbox; exact Ta' | exact HB' | exact Tb' | exact Hcs].
  - eapply closed_beta; [exact Ta' | exact HB' | exact Tb' | exact Hcs].
Qed.

(** ** [letbox_c]: the body at the error point

    From phase c on, [●A] is a proposition whose elements are all equal
    (Prop-Irr), and [letbox_c] reduces to its body at the error point of
    [A] ([r_letbox_st]). Its rules are valid by anti-reduction; the
    constancy premise moves the body between the error point and any other
    point ([β]). *)

(** The constancy premise of [letbox_c] at a world. *)
Lemma lbc_prem_at G A B b k kC D s F : ~ haspred G Pe -> isty G A k ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  wf D -> haspred D Pc -> VSubEqC D s s G -> isty D F k -> tyeq D F (subst s A) k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk F) k :: evar F k :: D)
    (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (boxinst Pc (subst (ups s) B))) kC.
Proof.
  intros Hn HA Vb Hw Hp V HF EA.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HF EA) as W1.
  assert (Hw1 : wf (evar F k :: D)) by (constructor; assumption).
  assert (Hp1 : haspred (evar F k :: D) Pc) by (apply hp_var; exact Hp).
  pose proof (isty_wk _ _ _ _ _ HF HF) as HF1.
  assert (EA1 : tyeq (evar F k :: D) (wk F) (subst (ups s) (wk A)) k)
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EA HF)).
  pose proof (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HA HA) Hw1 Hp1 W1 HF1 EA1) as W2.
  assert (Hw2 : wf (evar (wk F) k :: evar F k :: D)) by (constructor; assumption).
  assert (Hp2 : haspred (evar (wk F) k :: evar F k :: D) Pc) by (repeat apply hp_var; exact Hp).
  assert (Hn2 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) Pe)
    by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', Hn).
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vb Hn2 Hw2 Hp2 (conj W2 Hp2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst, subst_boxinst in T.
  apply tmeq_phase_sharp, eq_wkr. exact T.
Qed.

(** [letbox_c] at a world reduces to its body at the error point. *)
Lemma lbc_red D A0 k kC C c t : haspred D Pc -> isty D A0 k ->
  typ D t (tclosed Pc k A0) (kpred Pc (lvl k)) ->
  isty (evar (tclosed Pc k A0) (kpred Pc (lvl k)) :: D) C kC -> typ (evar A0 k :: D) c (boxinst Pc C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A0) k :: evar A0 k :: D) (wk c) (ren (upr S) c) (wk (boxinst Pc C)) kC ->
  reds phc (tletbox Pc k kC A0 C t c) (inst1 c (errt k A0)) /\ typ D (tletbox Pc k kC A0 C t c) (inst1 C t) kC /\
  tmeq D (tletbox Pc k kC A0 C t c) (inst1 c (errt k A0)) (inst1 C t) kC.
Proof.
  intros Hp HA Tt HC Tc Hcst.
  split; [apply mod_red1, r_letbox_st; reflexivity |].
  split; [exact (ty_letbox _ _ _ _ _ _ _ _ HA Tt HC Tc Hcst) |].
  exact (letbox_st _ _ _ _ _ _ _ _ Hp HA Tt HC Tc Hcst).
Qed.

Lemma lbc_atW G A B a b k kC : isty G A k -> isty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kC ->
  VTmC G a (tclosed Pc k A) (kpred Pc (lvl k)) -> VTmC (evar A k :: G) b (boxinst Pc B) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  RedAtW G (tletbox Pc k kC A B a b) (inst1 b (errt k A)) (inst1 B a) kC.
Proof.
  intros HA HB Va Vb Vc Hn D s s' Hw Hp V.
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp Vl) as Ta. cbn [subst] in Ta.
  assert (HC : isty G (tclosed Pc k A) (kpred Pc (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp Vl) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp Vl) as VC.
  pose proof (proj1 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HC Hw Hp Vl) (hp_var _ _ _ _ Hp) _ _ _ HB VC)) as HB'.
  cbn [subst] in HB'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb (notPe_var' _ _ _ Hn) (wf_extC _ _ _ _ _ _ HA Hw Hp Vl)
                (hp_var _ _ _ _ Hp) VA) as Tb.
  rewrite subst_boxinst in Tb.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA Vl)) as HA'.
  pose proof (lbc_prem_at _ _ _ _ _ _ _ _ _ Hn HA Vc Hw Hp Vl HA' (tyeq_refl _ _ _ HA')) as Hcs.
  rewrite !subst_inst1, subst_errtC. cbn [subst].
  exact (lbc_red _ _ _ _ _ _ _ Hp HA' Ta HB' Tb Hcs).
Qed.

(** The body at the error points of two equal annotations, at the type of
    the result: the scrutinee is equal to the box of the error point. *)
Lemma lbc_core G A A' B b b' a k kC : isty G A k -> tyeq G A A' k ->
  isty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kC ->
  VTmEqC (evar A k :: G) b b' (boxinst Pc B) kC -> VTmC G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
  VTmEqC G (inst1 b (errt k A)) (inst1 b' (errt k A')) (inst1 B a) kC.
Proof.
  intros HA EAA HB Vb Va.
  pose proof (f_eq_subst2C _ _ _ _ _ _ _ _ _ Vb (ex_errtC _ _ _ _ EAA)) as E. rewrite inst1_boxinst in E.
  apply (VTmEqC_conv_w _ _ _ _ _ _ _ kC E (kleq_refl' _) (kleq_refl' _) (or_intror eq_refl) (or_intror eq_refl)).
  intros Hn D s s' Hw Hp V.
  destruct (TyW_inst _ _ _ _ _ _ (TyW_isty _ _ _ HB) Va Hn D s s' Hw Hp V) as [_ ET].
  split; [exact ET |].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta. cbn [subst] in Ta.
  assert (HC : isty G (tclosed Pc k A) (kpred Pc (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))).
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HA'.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HC V)) as HC'. cbn [subst] in HC'.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (proj1 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HC Hw Hp V) (hp_var _ _ _ _ Hp) _ _ _ HB VC)) as HB'.
  cbn [subst] in HB'.
  pose proof (errt_typ_c _ _ _ Hp HA') as Te.
  pose proof (ty_cbox _ Pc _ _ _ Te) as Tbx.
  rewrite !subst_inst1. cbn [subst]. rewrite subst_errtC.
  apply (inst_cong_c _ _ _ _ _ _ _ Hp HC' HB'); [| exact Ta | exact Tbx].
  apply prop_irr; [exact Hp | exact HC' | exact Ta | exact Tbx].
Qed.

(** The constancy premise moves the body between two points. *)
Lemma lbc_cst_body G A B b k kC x y : isty G A k ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  VTmC G y A k -> VTmC G x A k ->
  VTmEqC G (inst1 b y) (inst1 b x) (inst1 B (tcbox Pc y)) kC.
Proof.
  intros HA Vb Vy Vx. vstartC.
  pose proof (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Vy) as V1.
  destruct (Vx Hn D s s' Hw Hp V) as [PA (XA & EA & HA')].
  assert (V2 : VSubEqC D (scons (subst s x) (scons (subst s y) s)) (scons (subst s' x) (scons (subst s' y) s'))
                 (evar (wk A) k :: evar A k :: G)).
  { split; [rewrite !shift_scons; exact V1|]. exists PA. rewrite !subst_wk1, !shift_scons. repeat split; assumption. }
  assert (Hn2 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) Pe)
    by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', Hn).
  destruct (Vb Hn2 D _ _ Hw Hp (conj V2 Hp)) as [Q (Y & EY & HY)].
  rewrite !subst_wk1, !shift_scons in Y, EY. rewrite subst_wk1, shift_scons, subst_scons2_uprS in HY.
  rewrite <- inst1_boxinst, !subst_inst1'. exists Q. split; [exact Y|]. split; [exact EY | exact HY].
Qed.

(** [letbox_c]: congruence. Both sides reduce to their bodies at the
    error points, which the congruence of the bodies relates. *)
Lemma f_cong_letboxCc G A A' B B' a a' b b' k kC : tyeq G A A' k ->
  tyeq (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B B' kC ->
  tmeq G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
  tmeq (evar A k :: G) b b' (boxinst Pc B) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst Pc B)) kC ->
  VTmEqC G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
  VTmEqC (evar A k :: G) b b' (boxinst Pc B) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst Pc B)) kC ->
  VTmEqC G (tletbox Pc k kC A B a b) (tletbox Pc k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros EA EB Ea Eb Hc Hc' Va Vb Vc Vc'. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_letbox _ _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb Hc Hc') Hw Hp V)
    as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|].
  assert (HA : isty G A k) by exact (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Eb))).
  assert (HC : isty G (tclosed Pc k A) (kpred Pc (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as HwA. pose proof (wf_extC _ _ _ _ _ _ HC Hw Hp V) as HwC.
  pose proof (proj2 (wf_inv_var _ _ _ HwC)) as HCs. cbn [subst] in HCs.
  pose proof (subst_tyeq_c _ _ _ HwC (hp_var _ _ _ _ Hp) _ _ _ _ EB VC) as EBs. cbn [subst] in EBs.
  pose proof (subst_tyeq_c _ _ _ HwC (hp_var _ _ _ _ Hp) _ _ _ _ (tyeq_trans _ _ _ _ _ EB (tyeq_sym _ _ _ _ EB)) VC)
    as EBss. cbn [subst] in EBss.
  destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EBs) as [HB1 HB2].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HA' EAA].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EAs)) as HA2'.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & Ha)]. cbn [subst] in XR, Ha.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR Ha) as Ta1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR Ha) as Ta2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR Ha) as Ea12.
  destruct (Vb (notPe_var' _ _ _ Hn) _ _ _ HwA (hp_var _ _ _ _ Hp) VA) as [Rb (XRb & _ & Hb)].
  rewrite subst_boxinst in XRb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XRb Hb) as Tb1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XRb Hb) as Tb2.
  pose proof (tyeq_boxinst _ _ _ _ _ _ _ EBs HA') as EBB.
  pose proof (tyeq_boxinst _ _ _ _ _ _ _ EBss HA') as EBBss.
  pose proof (ty_conv _ _ _ _ _ Tb2 EBB) as Tb2'.
  destruct (letbox_conv _ _ _ _ _ _ _ _ _ Hp HA2' EAs EBs Tb2') as (EBs2 & Tb2c & EBB2).
  pose proof (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EBs2)) as HB2c.
  pose proof (ty_conv _ _ _ _ _ Ta2 (tyeq_closed_cong_c _ Hp Hw Pc _ _ _ EAs)) as Ta2'.
  (* the constancy premises, at the world *)
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  pose proof (lbc_prem_at _ _ _ _ _ _ _ _ _ Hn HA Vc Hw Hp Vl HA' (tyeq_refl _ _ _ HA')) as Hcs.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA Vr)) as HAr.
  pose proof (lbc_prem_at _ _ _ _ _ _ _ _ _ Hn HA Vc' Hw Hp Vr HAr (tyeq_refl _ _ _ HAr)) as Hcs'.
  pose proof (lb_cst_conv _ _ _ _ _ _ _ _ Hw HA' EAA EBBss Hcs') as Hcs''.
  pose proof (lb_cst_conv _ _ _ _ _ _ _ _ Hw HA2' (tyeq_sym _ _ _ _ EAs) (tyeq_sym _ _ _ _ EBB2) Hcs'') as Hc2c.
  rewrite subst_inst1 in Y. cbn [subst].
  assert (ET2 : tyeq D (inst1 (subst (ups s') B') (subst s' a')) (inst1 (subst (ups s) B) (subst s a)) kC)
    by (apply tyeq_sym; exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs EBs Ta1 Ea12)).
  pose proof (ty_letbox _ _ _ _ _ _ _ _ HA' Ta1 HB1 Tb1 Hcs) as L1.
  pose proof (ty_conv _ _ _ _ _ (ty_letbox _ _ _ _ _ _ _ _ HA2' Ta2' HB2c Tb2c Hc2c) ET2) as L2.
  destruct (lbc_red _ _ _ _ _ _ _ Hp HA' Ta1 HB1 Tb1 Hcs) as (RL & _ & EL).
  destruct (lbc_red _ _ _ _ _ _ _ Hp HA2' Ta2' HB2c Tb2c Hc2c) as (RR & _ & ER).
  apply (mod_anti _ _ _ _ _ _ _ Y RL L1 EL).
  apply (mod_anti_r _ _ _ _ _ _ _ Y RR L2 (eq_conv _ _ _ _ _ _ ER ET2)).
  (* the bodies at the two error points *)
  destruct (ex_errtC _ _ _ _ EA Hn D s s' Hw Hp V) as [PA (XA & EPA & Hea)].
  rewrite !subst_errtC in Hea.
  pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EPA Hea) as V1.
  destruct (Vb (notPe_var' _ _ _ Hn) D _ _ Hw Hp V1) as [Rb' (XRb' & _ & Hb')].
  rewrite !subst_scons in XRb'. rewrite !subst_scons in Hb'. rewrite subst_boxinst, inst1_boxinst in XRb'.
  pose proof (errt_typ_c _ _ _ Hp HA') as Te.
  assert (EX1 : tyeq D (inst1 (subst (ups s) B) (tcbox Pc (errt k (subst s A)))) (inst1 (subst (ups s) B) (subst s a)) kC).
  { apply (inst_cong_c _ _ _ _ _ _ _ Hp HCs HB1); [| exact (ty_cbox _ Pc _ _ _ Te) | exact Ta1].
    apply prop_irr; [exact Hp | exact HCs | exact (ty_cbox _ Pc _ _ _ Te) | exact Ta1]. }
  apply (PE_tmeq1 _ _ _ _ (LRC_conv _ _ _ _ _ _ XRb' Y (LRC_pEq_complete _ _ _ _ XRb' _ EX1))).
  exact Hb'.
Qed.

Lemma f_closed_betaCc G A B a b k kC : typ G a A k ->
  isty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pc B) kC ->
  VTmC G a A k -> VTmC (evar A k :: G) b (boxinst Pc B) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pc B)) kC ->
  VTmEqC G (tletbox Pc k kC A B (tcbox Pc a) b) (inst1 b a) (inst1 B (tcbox Pc a)) kC.
Proof.
  intros Ta HB Tb Va Vb Vc.
  assert (HA : isty G A k) by exact (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))).
  pose proof (f_cboxC _ Pc _ _ _ Ta Va) as Vbx.
  pose proof (lbc_core _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) HB Vb Vbx) as V0.
  pose proof (VTmEqC_red_lw _ _ _ _ _ _ (lbc_atW _ _ _ _ _ _ _ HA HB Vbx Vb Vc) V0) as E1.
  pose proof (lbc_cst_body _ _ _ _ _ _ _ _ HA Vc Va (f_errtC _ _ _ HA)) as E3.
  exact (VTmEqC_trans _ _ _ _ _ _ E1 (VTmEqC_sym _ _ _ _ _ E3)).
Qed.

(** ** [letbox]: both modalities *)

Lemma f_cong_letboxC G P A A' B B' a a' b b' k kC : tyeq G A A' k ->
  tyeq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' kC ->
  tmeq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  tmeq (evar A k :: G) b b' (boxinst P B) kC ->
  tmeq (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  tmeq (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst P B)) kC ->
  VTmEqC G a a' (tclosed P k A) (kpred P (lvl k)) ->
  VTmEqC (evar A k :: G) b b' (boxinst P B) kC ->
  VTmEqC (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  VTmEqC (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst P B)) kC ->
  VTmEqC G (tletbox P k kC A B a b) (tletbox P k kC A' B' a' b') (inst1 B a) kC.
Proof.
  destruct P; intros EA EB Ea Eb Hc Hc' Va Vb Vc Vc'.
  - exact (f_cong_letboxCc _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb Hc Hc' Va Vb Vc Vc').
  - exact (f_cong_letboxCE _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb Hc Hc' Va Vb).
Qed.

Lemma f_letboxC G P A B a b k kC : isty G A k -> typ G a (tclosed P k A) (kpred P (lvl k)) ->
  isty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst P B) kC ->
  tmeq (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  VTmC G a (tclosed P k A) (kpred P (lvl k)) -> VTmC (evar A k :: G) b (boxinst P B) kC ->
  VTmEqC (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  VTmC G (tletbox P k kC A B a b) (inst1 B a) kC.
Proof.
  intros HA Ta HB Tb Hc Va Vb Vc.
  exact (f_cong_letboxC _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Ta)
           (eq_refl' _ _ _ _ Tb) Hc Hc Va Vb Vc Vc).
Qed.

Lemma f_closed_betaC G P A B a b k kC : typ G a A k ->
  isty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst P B) kC ->
  tmeq (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  VTmC G a A k -> VTmC (evar A k :: G) b (boxinst P B) kC ->
  VTmEqC (erestr P :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst P B)) kC ->
  VTmEqC G (tletbox P k kC A B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) kC.
Proof.
  destruct P; intros Ta HB Tb Hc Va Vb Vc.
  - exact (f_closed_betaCc _ _ _ _ _ _ _ Ta HB Tb Va Vb Vc).
  - exact (f_closed_betaCE _ _ _ _ _ _ _ Ta HB Tb Hc Va Vb).
Qed.
