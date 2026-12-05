(** * Phase c, fundamental lemma: modalities, closed and extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NNfE NNfEAux NNfERen NNfESound NValid NFund0 NFund1 NFund3 NFund10 NFundMain MLReProps MLReWk MComplete
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack
  CLRAnti CInv CValid CFund0.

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

(** Families at equal arguments, at a [¶c] world. *)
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

(** Elements of [○_e A], and of propositions: the declarative facts. *)
Lemma mod_opene D A0 k Q t u : LRC D (topen Pe k A0) k Q -> typ D t (topen Pe k A0) k -> typ D u (topen Pe k A0) k ->
  tmeq D t u (topen Pe k A0) k -> pTmEq Q t u.
Proof.
  intros Y Ht Hu E. destruct (notP_dec k) as [Hk | ->].
  - pose proof (inv_openeC _ _ _ _ Y _ _ Hk (mod_refl _ _ _ _ Y)) as EP.
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact Ht | split; assumption].
  - exact (mod_prop_pack _ _ _ _ _ Y Ht Hu E).
Qed.

Lemma mod_openc D A0 k Q PA t u : LRC D (topen Pc k A0) k Q -> LRC D A0 k PA -> typ D t (topen Pc k A0) k ->
  typ D u (topen Pc k A0) k -> tmeq D t u (topen Pc k A0) k -> pTmEq PA (tunbox Pc t) (tunbox Pc u) -> pTmEq Q t u.
Proof.
  intros Y XA Ht Hu E H. destruct (notP_dec k) as [Hk | ->].
  - destruct (inv_opencC _ _ _ _ Y _ _ Hk (mod_refl _ _ _ _ Y)) as (PA' & XA' & EP).
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact Ht | split; [exact Hu | split; [exact E|]]].
    exact (mod_irr _ _ _ _ _ _ _ XA XA' H).
  - exact (mod_prop_pack _ _ _ _ _ Y Ht Hu E).
Qed.

Lemma mod_openc_out D A0 k Q t u : notP k -> LRC D (topen Pc k A0) k Q -> pTmEq Q t u ->
  forall PA, LRC D A0 k PA -> pTmEq PA (tunbox Pc t) (tunbox Pc u).
Proof.
  intros Hk Y H PA XA. destruct (inv_opencC _ _ _ _ Y _ _ Hk (mod_refl _ _ _ _ Y)) as (PA' & XA' & EP).
  pose proof (PE_tmeq1 _ _ _ _ EP H) as H'. cbn in H'. destruct H' as (_ & _ & _ & H').
  exact (mod_irr _ _ _ _ _ _ _ XA' XA H').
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
    assert (Tb : forall x, typ D x (subst s A) k -> typ D (tbox Pc x) (topen Pc k (subst s A)) k)
      by (intros x Hx; apply ty_box; apply ty_wkr; exact Hx).
    apply (mod_openc _ _ _ _ R _ _ Y XR (Tb _ T1) (Tb _ T2)); [apply cong_box; apply eq_wkr; exact E12|].
    assert (Tu : forall x, typ D x (subst s A) k -> typ D (tunbox Pc (tbox Pc x)) (subst s A) k)
      by (intros x Hx; apply ty_unbox; [exact (Tb _ Hx) | exact Hp | exact HA]).
    apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_unboxbeta _ _ _)) (Tu _ T1) (open_beta _ _ _ _ _ T1 Hp)).
    apply (mod_anti_r _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_unboxbeta _ _ _)) (Tu _ T2) (open_beta _ _ _ _ _ T2 Hp)).
    exact H.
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
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & H)]. cbn [subst] in XR, H |- *.
  destruct (notP_dec k) as [Hk | ->].
  - exact (mod_openc_out _ _ _ _ _ _ Hk XR H _ Y).
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12. pose proof (mod_wf _ _ _ _ Y) as HA'.
    apply (mod_prop_pack _ _ _ _ _ Y).
    + apply ty_unbox; assumption.
    + apply ty_unbox; assumption.
    + apply cong_unbox; assumption.
Qed.

Lemma f_unboxC G P a A k : typ G a (topen P k A) k -> VTmC G a (topen P k A) k -> haspred G P -> isty G A k ->
  VTmC G (tunbox P a) A k.
Proof. intros Ta Va. exact (f_cong_unboxC _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) Va). Qed.

Lemma f_open_betaC G P a A k : typ G a A k -> VTmC G a A k -> haspred G P -> VTmEqC G (tunbox P (tbox P a)) a A k.
Proof.
  intros Ta Va HP. vstartC. destruct P; [| exfalso; exact (Hn HP)].
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (mod_wf _ _ _ _ XR) as HA. cbn [subst].
  apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_unboxbeta _ _ _))); [| exact (open_beta _ _ _ _ _ T1 Hp) | exact H].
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
    pose proof (LRC_pTmEq _ _ _ _ _ _ XR' H') as E'.
    apply (mod_openc _ _ _ _ R' _ _ XR XR' T1 T2); [| exact H'].
    apply open_eta; [exact T1 | exact T2 | apply eq_wkr; exact E'].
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

Lemma f_closed_betaC G P A B a b k i : typ G a A k ->
  isty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  typ (evar A k :: G) b (boxinst P B) (kpred P i) -> VTmC G a A k -> VTmC (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VTmEqC G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) (kpred P i).
Proof.
  intros Ta HB Tb Va Vb.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vb Va) as Vr. rewrite inst1_boxinst in Vr.
  vstartC. destruct (Vr Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta'.
  assert (HA : isty G A k) by exact (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))).
  assert (HC : isty G (tclosed P k A) (kpred P (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (proj1 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HC Hw Hp V) (hp_var _ _ _ _ Hp) _ _ _ HB VC)) as HB'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb (notPe_var' _ _ _ Hn) (wf_extC _ _ _ _ _ _ HA Hw Hp V)
                (hp_var _ _ _ _ Hp) VA) as Tb'.
  rewrite subst_boxinst in Tb'. cbn [subst] in HB'.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HA'.
  assert (ET : subst s (inst1 B (tcbox P a)) = inst1 (subst (ups s) B) (tcbox P (subst s a)))
    by (rewrite subst_inst1; reflexivity).
  rewrite ET in XR. rewrite subst_inst1 in H. cbn [subst].
  apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_letboxbeta _ _ _ _ _))); [| | exact H].
  - eapply ty_letbox; [exact HA' | apply ty_cbox; exact Ta' | exact HB' | exact Tb'].
  - eapply closed_beta; [exact Ta' | exact HB' | exact Tb'].
Qed.

(** ** Extension types *)

(** A crisp boundary at a world. *)
Lemma mod_bnd_c G P b A k D s s' : typ (erestr P :: elock Mflat :: G) b A k ->
  VTmC (erestr P :: elock Mflat :: G) b A k -> ~ haspred G Pe -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  typ (erestr P :: elock Mflat :: D) (subst s b) (subst s A) k.
Proof.
  intros Tb Vb Hn Hw Hp V. apply (typ_restr_flat_c _ _ _ _ _ Hp). destruct P.
  - apply ty_wkr.
    exact (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb (notPe_restrc _ (notPe_lock' Mflat _ Hn)) Hw Hp
             (conj (VSubEqC_lock Mflat _ _ _ _ V) Hp)).
  - exact (proj1 (subst_e_typ _ _ _ Hw Hp _ _ _ _ Tb (VSubEqC_lock Mflat _ _ _ _ V))).
Qed.

Lemma mod_outS_inS E A0 k x b0 b1 : haspred E Pc -> typ E x A0 k -> tmeq (erestr Pe :: E) x b0 A0 k ->
  tmeq (erestr Pe :: E) b0 b1 A0 k ->
  typ E (toutS Pe b1 (tinS Pe x)) A0 k /\ tmeq E (toutS Pe b1 (tinS Pe x)) x A0 k.
Proof.
  intros Hp Tx Ex Eb. pose proof (eq_trans _ _ _ _ _ _ Ex Eb) as Ex1.
  pose proof (proj2 (e_tmeq_typ _ _ _ _ _ (hp_here _ _) Ex1)) as Tb1.
  pose proof (ty_inS_adm _ _ _ _ _ _ Tx Ex1 (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp Tx))
                (typ_restr_flat_c _ _ _ _ _ Hp Tb1)) as Tin.
  split.
  - apply ty_outS; [exact Tin | exact Tb1 | exact (c_typ_isty _ _ _ _ Hp Tx)].
  - apply ext_beta_adm; [exact Tx | exact Ex1 | exact Tin].
Qed.

Lemma f_cong_inSC G P A a a' b k : tmeq G a a' A k -> tmeq (erestr P :: G) a b A k ->
  isty (elock Mflat :: G) A k -> typ (erestr P :: elock Mflat :: G) b A k -> VTmEqC G a a' A k ->
  VTmEqC (erestr P :: G) a b A k -> VTmC (erestr P :: elock Mflat :: G) b A k ->
  VTmEqC G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Proof.
  intros Ea Eab HAf Tbf Va Vab Vb. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_inS_adm _ _ _ _ _ _ _ Ea Eab HAf Tbf) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|]. cbn [subst] in Y |- *.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & H)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12.
  assert (Eb : tmeq (erestr P :: D) (subst s a) (subst s b) (subst s A) k).
  { destruct P.
    - apply eq_wkr. exact (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vab (notPe_restrc _ Hn) Hw Hp (conj (VSubEqC_refl_l _ _ _ _ V) Hp)).
    - exact (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Eab (VSubEqC_refl_l _ _ _ _ V)). }
  assert (Eb' : tmeq (erestr P :: D) (subst s' a') (subst s b) (subst s A) k).
  { eapply eq_trans; [apply eq_wkr; apply eq_sym; exact E12 | exact Eb]. }
  pose proof (mod_bnd_c _ _ _ _ _ _ _ _ Tbf Vb Hn Hw Hp V) as Tbw.
  pose proof (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp T1)) as HAw.
  pose proof (ty_inS_adm _ _ _ _ _ _ T1 Eb HAw Tbw) as C1. pose proof (ty_inS_adm _ _ _ _ _ _ T2 Eb' HAw Tbw) as C2.
  pose proof (cong_inS_adm _ _ _ _ _ _ _ E12 Eb HAw Tbw) as CE.
  destruct P.
  - exact (mod_prop_pack _ _ _ _ _ Y C1 C2 CE).
  - destruct (inv_extC _ _ _ _ Y _ _ _ I (mod_refl _ _ _ _ Y)) as (PF & XF & EP).
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact C1 | split; [exact C2 | split; [exact CE|]]].
    intros E r w b1 b2 E1 E2.
    pose proof (wren_hpc _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
    pose proof (wren_restr Pe _ _ _ w) as we.
    pose proof (XF E r w) as XE. pose proof (XF E r w) as XE'. rewrite ren_subst in XE'.
    pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va Hn HwE HpE (VSubEqC_wk _ _ _ _ _ _ w V) XE') as HE.
    rewrite <- !ren_subst in HE.
    destruct (mod_outS_inS _ _ _ _ _ _ HpE (ren_typ _ _ _ _ _ _ T1 w) (ren_tmeq _ _ _ _ _ _ _ Eb we) E1) as [U1 F1].
    destruct (mod_outS_inS _ _ _ _ _ _ HpE (ren_typ _ _ _ _ _ _ T2 w) (ren_tmeq _ _ _ _ _ _ _ Eb' we) E2) as [U2 F2].
    apply (mod_anti _ _ _ _ _ _ _ XE (mod_red1 _ _ (r_outSbeta phc Pe _ _ eq_refl)) U1 F1).
    apply (mod_anti_r _ _ _ _ _ _ _ XE (mod_red1 _ _ (r_outSbeta phc Pe _ _ eq_refl)) U2 F2).
    exact HE.
Qed.

Lemma f_inSC G P A a b k : typ G a A k -> tmeq (erestr P :: G) a b A k ->
  isty (elock Mflat :: G) A k -> typ (erestr P :: elock Mflat :: G) b A k -> VTmC G a A k ->
  VTmEqC (erestr P :: G) a b A k -> VTmC (erestr P :: elock Mflat :: G) b A k ->
  VTmC G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof. intros Ta Eab HAf Tbf Va Vab Vb. exact (f_cong_inSC _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) Eab HAf Tbf Va Vab Vb). Qed.

Lemma f_cong_outSC G P A a a' b b' k : tmeq G a a' (text P k A b) (kpred P (lvl k)) -> tmeq (erestr P :: G) b b' A k ->
  isty G A k -> VTmEqC G a a' (text P k A b) (kpred P (lvl k)) -> VTmEqC (erestr P :: G) b b' A k ->
  VTmEqC G (toutS P b a) (toutS P b' a') A k.
Proof.
  intros Ea Eb HA Va Vb. vstartC.
  destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HA V) as [Q (Y & EY)]. exists Q. split; [exact Y|]. split; [exact EY|].
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & H)]. cbn [subst] in XR, H |- *.
  pose proof (mod_wf _ _ _ _ Y) as HA'.
  destruct P.
  - destruct (Vb (notPe_restrc _ Hn) D s s' Hw Hp (conj V Hp)) as [R' (XR' & _ & H')].
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR' H') as Tb1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR' H') as Tb2.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XR' H') as Eb12.
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as Ta1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as Ta2.
    assert (Ta2' : typ D (subst s' a') (text Pc k (subst s A) (subst s' b')) (kpred Pc (lvl k))).
    { eapply ty_conv; [exact Ta2|]. apply (tyeq_ext_cong_c D Hp Hw); [apply tyeq_refl; exact HA' | apply e_tmeq; exact Eb12]. }
    apply (mod_anti _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_outSirr phc Pc _ _ eq_refl))).
    + apply ty_outS; [exact Ta1 | apply ty_wkr; exact Tb1 | exact HA'].
    + apply ext_irr; [exact Hp | exact Ta1 | apply ty_wkr; exact Tb1].
    + apply (mod_anti_r _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_outSirr phc Pc _ _ eq_refl))).
      * apply ty_outS; [exact Ta2' | apply ty_wkr; exact Tb2 | exact HA'].
      * apply ext_irr; [exact Hp | exact Ta2' | apply ty_wkr; exact Tb2].
      * exact (mod_irr _ _ _ _ _ _ _ XR' Y H').
  - destruct (inv_extC _ _ _ _ XR _ _ _ I (mod_refl _ _ _ _ XR)) as (PF & XF & EP).
    pose proof (PE_tmeq1 _ _ _ _ EP H) as H2. cbn in H2. destruct H2 as (_ & _ & _ & H2).
    pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Eb V) as Eb12.
    pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ (eq_trans _ _ _ _ _ _ Eb (eq_sym _ _ _ _ _ Eb))
                  (VSubEqC_refl_l _ _ _ _ V)) as Eb11.
    specialize (H2 D (fun n => n) (wren_id _ Hw) (subst s b) (subst s' b')). rewrite !ren_id in H2.
    specialize (H2 Eb11 Eb12).
    pose proof (XF D (fun n => n) (wren_id _ Hw)) as XD. rewrite ren_id in XD.
    exact (mod_irr _ _ _ _ _ _ _ XD Y H2).
Qed.

Lemma f_outSC G P A a b k : typ G a (text P k A b) (kpred P (lvl k)) -> typ (erestr P :: G) b A k -> isty G A k ->
  VTmC G a (text P k A b) (kpred P (lvl k)) -> VTmC (erestr P :: G) b A k -> VTmC G (toutS P b a) A k.
Proof. intros Ta Tb HA Va Vb. exact (f_cong_outSC _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) HA Va Vb). Qed.

Lemma f_ext_betaC G P A a b k : typ G a A k -> tmeq (erestr P :: G) a b A k ->
  typ G (tinS P a) (text P k A b) (kpred P (lvl k)) -> VTmC G a A k -> VTmEqC (erestr P :: G) a b A k ->
  VTmEqC G (toutS P b (tinS P a)) a A k.
Proof.
  intros Ta Eab Tin Va Vab. vstartC.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (mod_wf _ _ _ _ XR) as HA. cbn [subst].
  destruct P.
  - pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ (VTmEqC_sym _ _ _ _ _ Vab) (notPe_restrc _ Hn) Hw Hp (conj V Hp) XR) as Hba.
    pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vab (notPe_restrc _ Hn) Hw Hp (conj (VSubEqC_refl_l _ _ _ _ V) Hp)) as Eab'.
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR Hba) as Tb1.
    assert (Tin' : typ D (tinS Pc (subst s a)) (text Pc k (subst s A) (subst s b)) (kpred Pc (lvl k)))
      by (apply ty_inS_adm; [exact T1 | apply eq_wkr; exact Eab' | exact (isty_flat_c _ Hp _ _ HA)
                        | apply (typ_restr_flat_c _ _ _ _ _ Hp); apply ty_wkr; exact Tb1]).
    apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_outSirr phc Pc _ _ eq_refl))); [| | exact Hba].
    + apply ty_outS; [exact Tin' | apply ty_wkr; exact Tb1 | exact HA].
    + apply ext_irr; [exact Hp | exact Tin' | apply ty_wkr; exact Tb1].
  - pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Eab (VSubEqC_refl_l _ _ _ _ V)) as Eab'.
    destruct (mod_outS_inS _ _ _ _ _ _ Hp T1 Eab' (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eab') Eab')) as [U F].
    exact (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_outSbeta phc Pe _ _ eq_refl)) U F H).
Qed.

Lemma f_ext_irrC G P A a b k : haspred G P -> typ G a (text P k A b) (kpred P (lvl k)) -> typ (erestr P :: G) b A k ->
  VTmC G a (text P k A b) (kpred P (lvl k)) -> VTmC (erestr P :: G) b A k -> VTmEqC G (toutS P b a) b A k.
Proof.
  intros HP Ta Tb Va Vb. vstartC. destruct P; [| exfalso; exact (Hn HP)].
  destruct (Vb (notPe_restrc _ Hn) D s s' Hw Hp (conj V Hp)) as [R (XR & ER & H)].
  exists R. split; [exact XR|]. split; [exact ER|].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as Tb1. pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta1.
  cbn [subst] in Ta1 |- *.
  apply (mod_anti _ _ _ _ _ _ _ XR (mod_red1 _ _ (r_outSirr phc Pc _ _ eq_refl))); [| | exact H].
  + apply ty_outS; [exact Ta1 | apply ty_wkr; exact Tb1 | exact (mod_wf _ _ _ _ XR)].
  + apply ext_irr; [exact Hp | exact Ta1 | apply ty_wkr; exact Tb1].
Qed.

Lemma f_ext_etaC G P A a b c k : typ G a (text P k A c) (kpred P (lvl k)) -> typ G b (text P k A c) (kpred P (lvl k)) ->
  tmeq G (toutS P c a) (toutS P c b) A k -> VTmC G a (text P k A c) (kpred P (lvl k)) ->
  VTmC G b (text P k A c) (kpred P (lvl k)) -> VTmEqC G (toutS P c a) (toutS P c b) A k ->
  VTmEqC G a b (text P k A c) (kpred P (lvl k)).
Proof.
  intros Ta Tb Eo Va Vb Vo. vstartC.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & ER & H)]. exists R. split; [exact XR|]. split; [exact ER|].
  destruct (Vb Hn D s' s' Hw Hp (VSubEqC_refl_r _ _ _ _ Hp V)) as [R' (XR' & _ & H')].
  pose proof (PE_tmeq2 _ _ _ _ (LRC_conv _ _ _ _ _ _ XR XR' ER) H') as Hb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR Hb) as T2.
  pose proof (proj1 (LRC_pTmEq_pTm _ _ _ _ XR _ _ H)) as pa. pose proof (proj1 (LRC_pTmEq_pTm _ _ _ _ XR _ _ Hb)) as pb.
  cbn [subst] in *. destruct P.
  - apply (mod_prop_pack _ _ _ _ _ XR T1 T2). apply prop_irr; [exact Hp | exact (mod_wf _ _ _ _ XR) | exact T1 | exact T2].
  - destruct (inv_extC _ _ _ _ XR _ _ _ I (mod_refl _ _ _ _ XR)) as (PF & XF & EP).
    pose proof (PE_eq1 _ _ _ EP ER) as ER'. cbn in ER'. destruct ER' as (_ & A0' & b' & RT & _ & Ec).
    apply redTy_whnf_eq in RT; [| exact I]. injection RT; intros; subst.
    pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vo Hn Hw Hp V) as Eo'. cbn [subst] in Eo'.
    assert (Eo2 : tmeq D (toutS Pe (subst s' c) (subst s' b)) (toutS Pe (subst s c) (subst s' b)) (subst s A) k).
    { apply (tmeq_outS_c D Hp Hw _ _ _ (kpred Pe (lvl k)) _ _ _ _ _ I (eq_refl' _ _ _ _ T2) (mod_refl _ _ _ _ XR) Ec).
      exact (eq_trans _ _ _ _ _ _ Ec (eq_sym _ _ _ _ _ Ec)). }
    apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact T1 | split; [exact T2 | split]].
    + apply ext_eta; [exact T1 | exact T2 | exact (eq_trans _ _ _ _ _ _ Eo' Eo2)].
    + intros E r w b1 b2 E1 E2.
      pose proof (wren_hpc _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
      pose proof (XF E r w) as XE. pose proof (XF E r w) as XE'. rewrite ren_subst in XE'.
      pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vo Hn HwE HpE (VSubEqC_wk _ _ _ _ _ _ w V) XE') as Mo.
      cbn [subst] in Mo. rewrite <- !ren_subst in Mo.
      pose proof (PE_tm1 _ _ _ EP pa) as Ma. cbn in Ma. destruct Ma as [_ Ma].
      pose proof (PE_tm1 _ _ _ EP pb) as Mb. cbn in Mb. destruct Mb as [_ Mb].
      pose proof (eq_trans _ _ _ _ _ _ E1 (eq_sym _ _ _ _ _ E1)) as Er.
      pose proof (ren_tmeq _ _ _ _ _ _ _ Ec (wren_restr Pe _ _ _ w)) as Ecr.
      specialize (Ma E r w b1 _ E1 Er). specialize (Mb E r w _ b2 Ecr E2).
      exact (LRC_tmtrans _ _ _ _ _ _ _ XE Ma (LRC_tmtrans _ _ _ _ _ _ _ XE Mo Mb)).
Qed.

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

Lemma f_cong_extC G P A A' a a' k : tmeq (elock Mflat :: G) A A' (tsort k) (usort k) ->
  tmeq (erestr P :: elock Mflat :: G) a a' A k ->
  VTmEqC (elock Mflat :: G) A A' (tsort k) (usort k) -> VTmEqC (erestr P :: elock Mflat :: G) a a' A k ->
  VTmEqC G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros EA Ea VA Va. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_ext _ _ _ _ _ _ _ EA Ea) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|]. cbn [subst] in Y |- *.
  pose proof (VSubEqC_lock Mflat _ _ _ _ V) as Vf. pose proof (notPe_lock' Mflat _ Hn) as Hnf.
  destruct (VA Hnf D s s' Hw Hp Vf) as [R (XR & _ & H)]. cbn [subst] in XR.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR H) as T1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR H) as T2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR H) as E12. pose proof (mod_U_out _ _ _ _ _ XR H) as N.
  pose proof (tyeq_decode _ _ _ _ E12) as EAt.
  assert (Ea12 : tmeq (erestr P :: D) (subst s a) (subst s' a') (subst s A) k /\
                 typ (erestr P :: D) (subst s a) (subst s A) k /\ typ (erestr P :: D) (subst s' a') (subst s A) k).
  { destruct P.
    - destruct (Va (notPe_restrc _ Hnf) D s s' Hw Hp (conj Vf Hp)) as [Ra (XRa & _ & Ha)].
      split; [apply eq_wkr; exact (LRC_pTmEq _ _ _ _ _ _ XRa Ha) |].
      split; apply ty_wkr; [exact (LRC_pTmEq_l _ _ _ _ _ _ XRa Ha) | exact (LRC_pTmEq_r _ _ _ _ _ _ XRa Ha)].
    - pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Ea Vf) as Ee. split; [exact Ee|].
      exact (e_tmeq_typ _ _ _ _ _ (hp_here _ _) Ee). }
  destruct Ea12 as (Ea12 & Ta1 & Ta2).
  pose proof (ty_extform _ _ _ _ _ (typ_flat_c _ Hp _ _ _ T1) (typ_restr_flat_c _ _ _ _ _ Hp Ta1)) as C1.
  pose proof (ty_extform _ _ _ _ _ (typ_flat_c _ Hp _ _ _ T2)
                (typ_restr_flat_c _ _ _ _ _ Hp (ty_conv _ _ _ _ _ Ta2 (tyeq_wkr _ _ _ _ _ EAt)))) as C2.
  eapply mod_U_in; [exact Y | exact C1 | exact C2
                   | apply cong_ext; [exact (tmeq_flat_c _ Hp _ _ _ _ E12) | exact (tmeq_restr_flat_c _ _ _ _ _ _ Hp Ea12)] |].
  apply mod_code_nf; [exact C1 | exact C2 |].
  intros E r w. destruct (N _ _ w) as (vA & N1 & N2). cbn [ren].
  destruct P.
  - pose proof (wren_unrestr _ _ _ _ (wren_restr Pc _ _ _ w)) as w'.
    destruct (Va (notPe_restrc _ Hnf) (erestr Pc :: E) _ _ (wren_wf _ _ _ w') (hp_here _ _)
                (conj (VSubEqC_lock Mflat _ _ _ _ (VSubEqC_wk _ _ _ _ _ _ w' V)) (hp_here _ _))) as [Ra (XRa & _ & Ha)].
    destruct (LRC_esc_eq _ _ _ _ XRa _ _ Ha) as (v & Na1 & Na2). rewrite <- !ren_subst in Na1, Na2.
    exists (text Pc k vA v).
    split; apply nfcC_extc; [apply kle_refl | exact N1 | exact Na1 | apply kle_refl | exact N2 |].
    exact (nfC_conv _ _ _ _ _ _ Na2 (hp_here _ _) (ren_tyeq _ _ _ _ _ _ EAt w')).
  - pose proof (ren_tmeq _ _ _ _ _ _ _ Ea12 (wren_restr Pe _ _ _ w)) as Er.
    destruct (complete_e _ _ _ _ _ (hp_here _ _) Er) as (v & Na1 & Na2).
    exists (text Pe k vA v).
    split; apply nfcC_exte; [apply kle_refl | exact N1 | exact Na1 | apply kle_refl | exact N2 |].
    exact (nfE_conv _ _ _ _ _ _ Na2 (hp_here _ _) (ren_tyeq _ _ _ _ _ _ (tyeq_wkr _ Pe _ _ _ EAt) (wren_restr Pe _ _ _ w))).
Qed.

Lemma f_extformC G P A a k : typ (elock Mflat :: G) A (tsort k) (usort k) -> typ (erestr P :: elock Mflat :: G) a A k ->
  VTmC (elock Mflat :: G) A (tsort k) (usort k) -> VTmC (erestr P :: elock Mflat :: G) a A k ->
  VTmC G (text P k A a) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. intros TA Ta VA Va. exact (f_cong_extC _ _ _ _ _ _ _ (eq_refl' _ _ _ _ TA) (eq_refl' _ _ _ _ Ta) VA Va). Qed.

(** ** [letbox] *)

Lemma mod_reds_letbox ph P B a a' b : reds ph a a' -> reds ph (tletbox P B a b) (tletbox P B a' b).
Proof.
  induction 1; [apply reds_refl|]. eapply reds_step; [apply r_letbox; eassumption | exact IHreds].
Qed.

Lemma neC_letbox B n b : neutral phc n -> neutral phc (tletbox Pe B n b).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct n; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma mod_ups_ren r s t : ren (upr r) (subst (ups s) t) = subst (ups (fun n => ren r (s n))) t.
Proof. rewrite ren_subst. apply subst_ext. intros n. apply upr_ups. Qed.

(** The declarative facts of a [letbox] whose scrutinee reduces. *)
Lemma mod_letbox_step D A0 k C c t w T i : haspred D Pc -> isty D A0 k ->
  isty (evar (tclosed Pe k A0) (kG (lvl k)) :: D) C (kG i) -> typ (evar A0 k :: D) c (boxinst Pe C) (kG i) ->
  redTmC D t w (tclosed Pe k A0) (kG (lvl k)) -> tyeq D (inst1 C t) T (kG i) ->
  reds phc (tletbox Pe C t c) (tletbox Pe C w c) /\ typ D (tletbox Pe C t c) T (kG i) /\
  typ D (tletbox Pe C w c) T (kG i) /\ tmeq D (tletbox Pe C t c) (tletbox Pe C w c) T (kG i).
Proof.
  intros Hp HA HC Hc (R & Tt & Tw & E) ET.
  pose proof (isty_wf _ _ _ HA) as Hw.
  assert (ET' : tyeq D (inst1 C w) T (kG i)).
  { eapply tyeq_trans; [| exact ET]. apply (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw (proj1 (c_tyeq_isty _ _ _ _ Hp (tyeq_refl _ _ _ (isty_closed_c _ Hp Pe _ _ HA)))) (tyeq_refl _ _ _ HC) Tw).
    exact (eq_sym _ _ _ _ _ E). }
  split; [exact (mod_reds_letbox _ _ _ _ _ _ R)|].
  split; [eapply ty_conv; [eapply ty_letbox; [exact HA | exact Tt | exact HC | exact Hc] | exact ET]|].
  split; [eapply ty_conv; [eapply ty_letbox; [exact HA | exact Tw | exact HC | exact Hc] | exact ET']|].
  eapply eq_conv; [| exact ET]. eapply cong_letbox; [exact HA | apply tyeq_refl; exact HC | exact E | apply eq_refl'; exact Hc].
Qed.

Lemma mod_letbox_beta D A0 k C c x T i : haspred D Pc -> isty D A0 k ->
  isty (evar (tclosed Pe k A0) (kG (lvl k)) :: D) C (kG i) -> typ (evar A0 k :: D) c (boxinst Pe C) (kG i) ->
  typ D x A0 k -> tyeq D (inst1 C (tcbox Pe x)) T (kG i) ->
  tmeq D (tletbox Pe C (tcbox Pe x) c) (inst1 c x) T (kG i).
Proof.
  intros Hp HA HC Hc Tx ET. eapply eq_conv; [| exact ET]. eapply closed_beta; [exact Tx | exact HC | exact Hc].
Qed.

(** Normal forms of neutral [letbox]es. *)
Lemma mod_out_letbox E n vn k A0 C c vC vc i T : haspred E Pc -> wf E ->
  neOut E n vn (tclosed Pe k A0) (kG (lvl k)) -> isty E A0 k ->
  nfE (erestr Pe :: evar (tclosed Pe k A0) (kG (lvl k)) :: E) C (tsort (kG i)) (usort (kG i)) vC ->
  nfC (evar A0 k :: E) c (boxinst Pe C) (kG i) vc -> tyeq E (inst1 C n) T (kG i) ->
  neOut E (tletbox Pe C n c) (tletbox Pe vC vn vc) T (kG i).
Proof.
  intros Hp Hw (T0 & kn & Hn & Hs & E0) HA0 NC Nc ET.
  pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) I) as Hkn.
  pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
  pose proof (isty_closed_c _ Hp Pe _ _ HA0) as HC0.
  destruct (inf_whnf _ Hp _ _ _ _ _ Hs Hkn HT E0 (redTy_refl _ _ _ HC0) I) as (W & m & RW & HW & EW & HX).
  destruct (c_inv_closed _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ (redTy_refl _ _ _ HX)) as (A0' & R' & EA).
  apply redTy_whnf_eq in R'; [| exact HW]. subst W.
  destruct (inv_closed_c _ _ _ Hp Hw Hkn _ _ _ RW) as (Hkle & HA0').
  pose proof (isty_closed_c _ Hp Pe _ _ HA0') as HC0'.
  assert (Ccv : convc (erestr Pe :: evar (tclosed Pe k A0') (kG (lvl k)) :: E) (upr (fun n => n))
                      (erestr Pe :: evar (tclosed Pe k A0) (kG (lvl k)) :: E)).
  { apply convc_restr. apply convc_ext; [exact Hp | exact (convc_id _ Hw) | exact HC0' |].
    rewrite ren_id. apply tyeq_sym. exact (tyeq_closed_cong_c E Hp Hw Pe _ _ _ EA). }
  pose proof (nfE_renc _ _ _ _ _ _ _ (tsort (kG i)) NC (hp_here _ _) (proj1 Ccv)
                (tyeq_refl_usort _ _ (proj1 (proj1 Ccv)))) as NC'.
  rewrite !mod_ren_upr_id in NC'.
  exists (inst1 C n), (kG i). split; [|split; [exact I | exact (tyeqk_of _ _ _ (kG i) (kG i) I ET)]].
  eapply nfneC_letbox; [exact Hn | exact Hkn | exact RW | exact (tm_down _ _ _ _ _ _ RW Hkle HC0' Tn) | exact HA0' | exact NC' |].
  exact (nfC_ctx _ _ _ _ _ _ _ _ Nc Hp HA0' (tyeq_sym _ _ _ _ EA)).
Qed.

Lemma f_cong_letboxC G P A B B' a a' b b' k i : isty G A k ->
  tyeq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' (kpred P i) ->
  tmeq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  tmeq (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  VTmEqC G a a' (tclosed P k A) (kpred P (lvl k)) ->
  VTmEqC (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  VTmEqC G (tletbox P B a b) (tletbox P B' a' b') (inst1 B a) (kpred P i).
Proof.
  intros HA EB Ea Eb Va Vb. vstartC.
  destruct (mod_concl_eq _ _ _ _ _ _ _ _ (cong_letbox _ _ _ _ _ _ _ _ _ _ _ HA EB Ea Eb) Hw Hp V) as [Q (Y & EY)].
  exists Q. split; [exact Y|]. split; [exact EY|].
  assert (HC : isty G (tclosed P k A) (kpred P (lvl k))) by exact (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EB))).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as VA.
  pose proof (VSubEqC_up _ _ _ _ _ _ HC Hw Hp V) as VC.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as HwA. pose proof (wf_extC _ _ _ _ _ _ HC Hw Hp V) as HwC.
  pose proof (proj2 (wf_inv_var _ _ _ HwC)) as HCs. cbn [subst] in HCs.
  pose proof (subst_tyeq_c _ _ _ HwC (hp_var _ _ _ _ Hp) _ _ _ _ EB VC) as EBs. cbn [subst] in EBs.
  destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) EBs) as [HB1 HB2].
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HA'.
  destruct (Va Hn D s s' Hw Hp V) as [R (XR & _ & Ha)]. cbn [subst] in XR, Ha.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR Ha) as Ta1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR Ha) as Ta2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR Ha) as Ea12.
  destruct (Vb (notPe_var' _ _ _ Hn) _ _ _ HwA (hp_var _ _ _ _ Hp) VA) as [Rb (XRb & _ & Hb)].
  rewrite subst_boxinst in XRb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XRb Hb) as Tb1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XRb Hb) as Tb2.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XRb Hb) as Eb12.
  pose proof (tyeq_boxinst _ _ _ _ _ _ _ EBs HA') as EBB.
  pose proof (ty_conv _ _ _ _ _ Tb2 EBB) as Tb2'.
  rewrite subst_inst1 in Y. cbn [subst].
  assert (ET2 : tyeq D (inst1 (subst (ups s') B') (subst s' a')) (inst1 (subst (ups s) B) (subst s a)) (kpred P i))
    by (apply tyeq_sym; exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs EBs Ta1 Ea12)).
  pose proof (ty_letbox _ _ _ _ _ _ _ _ HA' Ta1 HB1 Tb1) as L1.
  pose proof (ty_conv _ _ _ _ _ (ty_letbox _ _ _ _ _ _ _ _ HA' Ta2 HB2 Tb2') ET2) as L2.
  pose proof (cong_letbox _ _ _ _ _ _ _ _ _ _ _ HA' EBs Ea12 Eb12) as LE.
  destruct P.
  - exact (mod_prop_pack _ _ _ _ _ Y L1 L2 LE).
  - destruct (inv_closedC _ _ _ _ XR _ _ I (mod_refl _ _ _ _ XR)) as (PA & XA & EP).
    pose proof (PE_tmeq1 _ _ _ _ EP Ha) as Hc. cbn in Hc. destruct Hc as (_ & _ & _ & wt & wu & Rt & Ru & Hc).
    pose proof (tyeq_refl _ _ _ (c_typ_isty _ _ _ _ Hp L1)) as ET1.
    destruct (mod_letbox_step _ _ _ _ _ _ _ _ _ Hp HA' HB1 Tb1 Rt ET1) as (Rd1 & U1 & U1w & F1).
    destruct (mod_letbox_step _ _ _ _ _ _ _ _ _ Hp HA' HB2 Tb2' Ru ET2) as (Rd2 & U2 & U2w & F2).
    apply (mod_anti _ _ _ _ _ _ _ Y Rd1 U1 F1). apply (mod_anti_r _ _ _ _ _ _ _ Y Rd2 U2 F2).
    destruct Rt as (_ & _ & Twt & Et). destruct Ru as (_ & _ & Twu & Eu).
    destruct Hc as [(x & x' & -> & -> & Hx) | (Nt & Nu & HN)].
    + pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Hx) as Tx. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Hx) as Tx'.
      assert (EX1 : tyeq D (inst1 (subst (ups s) B) (tcbox Pe x)) (inst1 (subst (ups s) B) (subst s a)) (kG i)).
      { exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs (tyeq_refl _ _ _ HB1) Twt (eq_sym _ _ _ _ _ Et)). }
      assert (EX2 : tyeq D (inst1 (subst (ups s') B') (tcbox Pe x')) (inst1 (subst (ups s) B) (subst s a)) (kG i)).
      { eapply tyeq_trans; [| exact ET2].
        exact (mod_fam_eq _ _ _ _ _ _ _ _ Hp Hw HCs (tyeq_refl _ _ _ HB2) Twu (eq_sym _ _ _ _ _ Eu)). }
      apply (mod_anti _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_letboxbeta _ _ _ _ _)) U1w
               (mod_letbox_beta _ _ _ _ _ _ _ _ Hp HA' HB1 Tb1 Tx EX1)).
      apply (mod_anti_r _ _ _ _ _ _ _ Y (mod_red1 _ _ (r_letboxbeta _ _ _ _ _)) U2w
               (mod_letbox_beta _ _ _ _ _ _ _ _ Hp HA' HB2 Tb2' Tx' EX2)).
      assert (EAs : pEq PA (subst s' A)) by exact (LRC_pEq_complete _ _ _ _ XA _ (proj2 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V))).
      destruct (Vb (notPe_var' _ _ _ Hn) D _ _ Hw Hp (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EAs Hx)) as [Rb' (XRb' & _ & Hb')].
      rewrite !subst_scons in XRb'. rewrite !subst_scons in Hb'. rewrite subst_boxinst, inst1_boxinst in XRb'.
      apply (PE_tmeq1 _ _ _ _ (LRC_conv _ _ _ _ _ _ XRb' Y (LRC_pEq_complete _ _ _ _ XRb' _ EX1))). exact Hb'.
    + apply (LRC_reflect_eq _ _ _ _ Y); [exact U1w | exact U2w | apply neC_letbox; exact Nt | apply neC_letbox; exact Nu
                                         | exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ F1) (eq_trans _ _ _ _ _ _ LE F2)) |].
      intros E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
      destruct (neNfC20_out _ _ _ _ _ (HN E r w)) as (vn & O1 & O2). cbn [ren] in O1, O2.
      pose proof (ren_isty _ _ _ _ _ HA' w) as HAr.
      pose proof (ren_isty _ _ _ _ _ HCs w) as HCr. cbn [ren] in HCr.
      pose proof (ren_tyeq _ _ _ _ _ _ EBs (wren_up_isty _ (tclosed Pe k (subst s A)) _ _ r HCr w)) as EBr. cbn [ren] in EBr.
      destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ EBr)) as (vC & NC1 & NC2).
      pose proof (VSubEqC_wk _ _ _ _ _ _ w V) as VE.
      pose proof (VSubEqC_up _ _ _ _ _ _ HA HwE HpE VE) as VAE.
      destruct (Vb (notPe_var' _ _ _ Hn) _ _ _ (wf_extC _ _ _ _ _ _ HA HwE HpE VE) (hp_var _ _ _ _ HpE) VAE)
        as [Rc (XRc & _ & Hc')].
      destruct (LRC_esc_eq _ _ _ _ XRc _ _ Hc') as (vc & Nc1 & Nc2).
      rewrite subst_boxinst in Nc1, Nc2. rewrite <- !mod_ups_ren in Nc1, Nc2. rewrite <- !ren_subst in Nc1, Nc2.
      pose proof (ren_tyeq _ _ _ _ _ _ EBB (wren_up_isty _ (subst s A) _ _ r HAr w)) as EBBr. rewrite !ren_boxinst in EBBr.
      pose proof (nfC_conv _ _ _ _ _ _ Nc2 (hp_var _ _ _ _ HpE) EBBr) as Nc2'.
      assert (Ty1 : tyeq E (inst1 (ren (upr r) (subst (ups s) B)) (ren r wt)) (ren r (inst1 (subst (ups s) B) (subst s a))) (kG i)).
      { rewrite ren_inst1. apply (mod_fam_eq _ _ _ _ _ _ _ _ HpE HwE HCr (tyeq_refl _ _ _ (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ HpE) EBr)))).
        - exact (ren_typ _ _ _ _ _ _ Twt w).
        - exact (ren_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Et) w). }
      assert (Ty2 : tyeq E (inst1 (ren (upr r) (subst (ups s') B')) (ren r wu)) (ren r (inst1 (subst (ups s) B) (subst s a))) (kG i)).
      { rewrite ren_inst1. apply (mod_fam_eq _ _ _ _ _ _ _ _ HpE HwE HCr (tyeq_sym _ _ _ _ EBr)).
        - exact (ren_typ _ _ _ _ _ _ Twu w).
        - exact (ren_tmeq _ _ _ _ _ _ _ (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eu) (eq_sym _ _ _ _ _ Ea12)) w). }
      cbn [ren].
      exact (neOut_20 _ _ _ _ _ _ (mod_out_letbox _ _ _ _ _ _ _ _ _ _ _ HpE HwE O1 HAr NC1 Nc1 Ty1)
                                  (mod_out_letbox _ _ _ _ _ _ _ _ _ _ _ HpE HwE O2 HAr NC2 Nc2' Ty2)).
Qed.

Lemma f_letboxC G P A B a b k i : isty G A k -> typ G a (tclosed P k A) (kpred P (lvl k)) ->
  isty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  typ (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VTmC G a (tclosed P k A) (kpred P (lvl k)) -> VTmC (evar A k :: G) b (boxinst P B) (kpred P i) ->
  VTmC G (tletbox P B a b) (inst1 B a) (kpred P i).
Proof.
  intros HA Ta HB Tb Va Vb.
  exact (f_cong_letboxC _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Va Vb).
Qed.
