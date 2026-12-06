(** * Phase c, fundamental lemma: identity types, [J] and [H]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFund3 NFundMain NFundId NNfE NNfEAux NNfERen NNfESound MLReProps MLReWk MComplete
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack
  CLRAnti CInv CValid CFund0 ShapeTransparency.

Ltac id_destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac id_splits := repeat match goal with |- _ /\ _ => split end.

(** ** Neutrals and reductions *)

Lemma id_neC_J kA kB A B d a b w : neutral phc w -> neutral phc (tJ kA kB A B d a b w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

Lemma id_neC_H P k a w : neutral phc w -> neutral phc (tH P k a w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

Lemma id_samecls_T kn j : samecls kn (kT j) -> notP kn /\ rel kn.
Proof. destruct kn; cbn; tauto. Qed.

Lemma id_notP_T j : notP (kT j).
Proof. cbn. exact I. Qed.

(** ** Identity contexts *)

Lemma id_Jctx_subst D s A kA :
  evar (subst (ups (ups s)) (tid kA (wk (wk A)) (tvar 1) (tvar 0))) (kT (lvl kA)) ::
  evar (subst (ups s) (wk A)) kA :: evar (subst s A) kA :: D = Jctx D (subst s A) kA.
Proof. unfold Jctx. cbn [subst]. rewrite !subst_wk. reflexivity. Qed.

Lemma id_up3 G A kA D s s' : wf (Jctx G A kA) -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  VSubEqC (Jctx D (subst s A) kA) (ups_n 3 s) (ups_n 3 s') (Jctx G A kA).
Proof.
  intros HJ Hw Hp V. unfold Jctx in HJ.
  destruct (wf_inv_var _ _ _ HJ) as [HJ2 HI]. destruct (wf_inv_var _ _ _ HJ2) as [HJ1 HwA].
  destruct (wf_inv_var _ _ _ HJ1) as [HG HA].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as V1.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1. pose proof (hp_var (subst s A) kA _ _ Hp) as Hp1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HwA Hw1 Hp1 V1) as V2.
  pose proof (wf_extC _ _ _ _ _ _ HwA Hw1 Hp1 V1) as Hw2. pose proof (hp_var (subst (ups s) (wk A)) kA _ _ Hp1) as Hp2.
  pose proof (VSubEqC_up _ _ _ _ _ _ HI Hw2 Hp2 V2) as V3.
  rewrite id_Jctx_subst in V3. exact V3.
Qed.

Lemma id_wf_Jctx D s s' G A kA : wf (Jctx G A kA) -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  wf (Jctx D (subst s A) kA).
Proof.
  intros HJ Hw Hp V. unfold Jctx in HJ.
  destruct (wf_inv_var _ _ _ HJ) as [HJ2 HI]. destruct (wf_inv_var _ _ _ HJ2) as [HJ1 HwA].
  destruct (wf_inv_var _ _ _ HJ1) as [HG HA].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as V1.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1. pose proof (hp_var (subst s A) kA _ _ Hp) as Hp1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HwA Hw1 Hp1 V1) as V2.
  pose proof (wf_extC _ _ _ _ _ _ HwA Hw1 Hp1 V1) as Hw2. pose proof (hp_var (subst (ups s) (wk A)) kA _ _ Hp1) as Hp2.
  pose proof (wf_extC _ _ _ _ _ _ HI Hw2 Hp2 V2) as Hw3.
  rewrite id_Jctx_subst in Hw3. exact Hw3.
Qed.

Lemma id_hp_Jctx G A kA P : haspred G P -> haspred (Jctx G A kA) P.
Proof. intros H. unfold Jctx. repeat apply hp_var. exact H. Qed.

(** Conversion of the domain of an identity context, at [¶]. *)
Lemma id_wrenc_Jctx G A A2 kA : haspred G Pc -> wf (Jctx G A kA) -> tyeq G A A2 kA ->
  wrenc (Jctx G A kA) (upr_n 3 (fun n => n)) (Jctx G A2 kA).
Proof.
  intros Hp HJ E. unfold Jctx in HJ.
  destruct (wf_inv_var _ _ _ HJ) as [Hw2 HI]. destruct (wf_inv_var _ _ _ Hw2) as [Hw1 HA1].
  destruct (wf_inv_var _ _ _ Hw1) as [Hw HA].
  unfold Jctx. cbn [upr_n].
  pose proof (wrenc_head G A2 A kA Hw HA E) as w1.
  assert (w2 : wrenc (evar (wk A) kA :: evar A kA :: G) (upr (upr (fun n => n))) (evar (wk A2) kA :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HA1 |]. rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ E HA). }
  assert (Hv1 : typ (erestr Pe :: evar (wk A) kA :: evar A kA :: G) (tvar 1) (wk (wk A)) kA).
  { apply e_typ. apply ty_var; [exact Hw2 | apply look_there; apply look_here]. }
  assert (Hv0 : typ (erestr Pe :: evar (wk A) kA :: evar A kA :: G) (tvar 0) (wk (wk A)) kA).
  { apply e_typ. apply ty_var; [exact Hw2 | apply look_here]. }
  apply wrenc_ext; [exact w2 | exact HI |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  apply c_tyeq; [repeat apply hp_var; exact Hp | exact Hw2 |].
  apply tyeq_decode. apply cong_id.
  - apply tyeq_code_e; [apply hp_here|]. apply e_tyeq. exact (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ E HA) HA1).
  - apply eq_refl'. exact Hv1.
  - apply eq_refl'. exact Hv0.
Qed.

Lemma id_nfE_Jctx G A A2 kA t B kB v : haspred G Pc -> wf (Jctx G A kA) -> tyeq G A A2 kA ->
  nfE (erestr Pe :: Jctx G A2 kA) t B kB v -> isty (erestr Pe :: Jctx G A kA) B kB ->
  nfE (erestr Pe :: Jctx G A kA) t B kB v.
Proof.
  intros Hp HJ E H HB. pose proof (wrenc_restr Pe _ _ _ (id_wrenc_Jctx _ _ _ _ Hp HJ E)) as w.
  pose proof (nfE_renc _ _ _ _ _ _ _ B H (hp_here _ _) w) as H'.
  rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id.
  exact (H' (tyeq_refl _ _ _ HB)).
Qed.

Lemma id_isty_Jctx G A A2 kA B kB : haspred G Pc -> wf (Jctx G A kA) -> tyeq G A A2 kA ->
  isty (Jctx G A2 kA) B kB -> isty (Jctx G A kA) B kB.
Proof.
  intros Hp HJ E H. pose proof (renc_isty _ _ _ _ _ H (id_wrenc_Jctx _ _ _ _ Hp HJ E)) as H'.
  rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id. exact H'.
Qed.

(** ** Generic helpers *)

Lemma id_esc_wk D A k P t u E r : LRC D A k P -> pTmEq P t u -> wren E r D ->
  exists v, nfC E (ren r t) (ren r A) k v /\ nfC E (ren r u) (ren r A) k v.
Proof.
  intros X H w. destruct (LRC_wk _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
  exact (LRC_esc_eq _ _ _ _ X1 _ _ (W3 _ _ H)).
Qed.

Lemma id_tyeq_tid D k A A' a a' b b' : haspred D Pc -> wf D -> tyeq D A A' k ->
  tmeq (erestr Pe :: D) a a' A k -> tmeq (erestr Pe :: D) b b' A k ->
  tyeq D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros Hp Hw EA Ea Eb. apply c_tyeq; [exact Hp | exact Hw |].
  apply tyeq_decode. apply cong_id; [exact (c_tyeq_code _ _ _ _ EA) | exact Ea | exact Eb].
Qed.

(** The type pack at a world, from its typing there. *)
Lemma id_pack D T T' k : haspred D Pc -> isty D T k -> tyeq D T T' k ->
  exists Q, LRC D T k Q /\ pEq Q T'.
Proof.
  intros Hp HT E. destruct (packability _ _ _ Hp HT) as [Q X]. exists Q. split; [exact X|].
  exact (LRC_pEq_complete _ _ _ _ X _ E).
Qed.

Lemma id_haspred_e D P : haspred (erestr Pe :: D) P.
Proof. apply haspred_any. apply hp_here. Qed.

(** Injectivity of [box] under [¶ₑ]. *)
Lemma id_box_inj D P A k a b : isty (erestr Pe :: D) A k -> typ (erestr Pe :: D) a A k -> typ (erestr Pe :: D) b A k ->
  tmeq (erestr Pe :: D) (tbox P a) (tbox P b) (topen P k A) k -> tmeq (erestr Pe :: D) a b A k.
Proof.
  intros HA Ta Tb E. pose proof (cong_unbox _ _ _ _ _ _ E (id_haspred_e _ _) HA) as E1.
  eapply Typing.eq_trans; [apply Typing.eq_sym; exact (open_beta _ P _ _ _ Ta (id_haspred_e _ _))|].
  eapply Typing.eq_trans; [exact E1 | exact (open_beta _ P _ _ _ Tb (id_haspred_e _ _))].
Qed.

(** Typing of [H] at a [¶]-context, from typings of the endpoints at that
    context (the [♭]-lock is transparent there). *)
Lemma id_ty_H D P A a b e k : haspred D Pc -> typ D a A k -> typ D b A k ->
  typ D e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  typ D (tH P k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Ta Tb Te. pose proof (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp Ta)) as HA.
  pose proof (typ_flat_c _ Hp _ _ _ Ta) as Ta'. pose proof (typ_flat_c _ Hp _ _ _ Tb) as Tb'.
  destruct P; [apply ty_Hc | apply ty_He; [exact Hp|..]]; assumption.
Qed.

Lemma id_cong_H D P A a a' b e e' k : haspred D Pc -> typ D a A k -> typ D b A k -> tmeq D a a' A k ->
  tmeq D e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  tmeq D (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Ta Tb Ea Ee. apply cong_H_c; [exact Hp | exact (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp Ta)) |
    exact (typ_flat_c _ Hp _ _ _ Ta) | exact (typ_flat_c _ Hp _ _ _ Tb) | exact (tmeq_flat_c _ Hp _ _ _ _ Ea) | exact Ee].
Qed.

(** [a ↦ a♭] at a [¶]-context. *)
Lemma id_fint_ty D A a k : haspred D Pc -> typ D a A k -> typ D (tfint a) (tflat k A) k.
Proof.
  intros Hp Ta. apply ty_fint; [exact (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp Ta)) | exact (typ_flat_c _ Hp _ _ _ Ta)].
Qed.

Lemma id_fint_eq D A a a' k : haspred D Pc -> typ D a A k -> tmeq D a a' A k ->
  tmeq D (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros Hp Ta E. apply cong_fint; [exact (isty_flat_c _ Hp _ _ (c_typ_isty _ _ _ _ Hp Ta)) | exact (tmeq_flat_c _ Hp _ _ _ _ E)].
Qed.

(** Reducibly equal elements give reducibly equal [♭]-introductions. *)
Lemma id_fint_pTmEq D A k Q P0 a a' : LRC D (tflat k A) k Q -> LRC D A k P0 -> pTmEq P0 a a' ->
  pTmEq Q (tfint a) (tfint a').
Proof.
  intros XQ X0 H. destruct (LRC_wf _ _ _ _ X0) as (Hw & Hp & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 H) as Ta'.
  pose proof (tyeq_st_flat _ _ _ Hp HA) as EF.
  pose proof (LRC_conv _ _ _ _ _ _ XQ X0 (LRC_pEq_complete _ _ _ _ XQ _ EF)) as PQ.
  pose proof (PE_tmeq2 _ _ _ _ PQ H) as HQ.
  destruct (LRC_pTmEq_pTm _ _ _ _ XQ _ _ HQ) as [h h'].
  pose proof (isty_flat_c _ Hp _ _ HA) as HAf.
  assert (R : forall x, typ D x A k -> redTmC D (tfint x) x (tflat k A) k).
  { intros x Tx. split; [apply reds_one, r_fint_st; reflexivity|].
    split; [exact (id_fint_ty _ _ _ _ Hp Tx)|]. split; [exact (ty_conv _ _ _ _ _ Tx (tyeq_sym _ _ _ _ EF))|].
    exact (st_fint_gen _ _ _ _ Hp HAf (typ_flat_c _ Hp _ _ _ Tx)). }
  pose proof (proj2 (LRC_anti _ _ _ _ XQ _ _ (R _ Ta) h)) as E1.
  pose proof (proj2 (LRC_anti _ _ _ _ XQ _ _ (R _ Ta') h')) as E2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ XQ E1 (LRC_tmtrans _ _ _ _ _ _ _ XQ HQ (LRC_tmsym _ _ _ _ _ _ XQ E2))).
Qed.

(** The endpoints of a path between [♭]-boxed endpoints agree under [¶ₑ]. *)
Lemma id_fint_endpoints D P A a b x k : haspred D Pc -> typ D a A k -> typ D b A k ->
  tmeq (erestr Pe :: D) (tfint (tbox P a)) x (tflat k (topen P k A)) k ->
  tmeq (erestr Pe :: D) (tfint (tbox P b)) x (tflat k (topen P k A)) k ->
  tmeq (erestr Pe :: D) (tfint a) (tfint b) (tflat k A) k.
Proof.
  intros Hp Ta Tb Ea Eb.
  assert (Hpe : haspred (erestr Pe :: D) Pe) by apply hp_here.
  pose proof (hp_erase _ Hpe) as Hpc'.
  pose proof (typ_flat_e _ _ _ _ (typ_flat_c _ Hp _ _ _ Ta)) as Taf.
  pose proof (typ_flat_e _ _ _ _ (typ_flat_c _ Hp _ _ _ Tb)) as Tbf.
  pose proof (e_typ _ _ _ _ Ta) as Ta0. pose proof (e_typ _ _ _ _ Tb) as Tb0.
  pose proof (e_isty _ _ _ (c_typ_isty _ _ _ _ Hp Ta)) as HA.
  pose proof (isty_open_e _ P _ _ Hpe HA) as HO.
  assert (Ebx : forall c, typ (erestr Pe :: D) c A k ->
            tmeq (erestr Pe :: D) (tfint (tbox P c)) (tbox P c) (tflat k (topen P k A)) k).
  { intros c Tc. exact (st_fint_gen _ _ _ _ Hpc' (isty_flat_in_e _ _ _ Hpe HO)
                          (typ_flat_in_e _ _ _ _ Hpe (ty_box _ _ _ _ _ (ty_wkr _ _ _ _ _ Tc)))). }
  pose proof (tyeq_st_flat _ _ _ Hpc' HO) as EFO.
  assert (Ebb : tmeq (erestr Pe :: D) (tbox P a) (tbox P b) (topen P k A) k).
  { eapply eq_conv; [| exact EFO].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact (Ebx _ Ta0)|].
    eapply Typing.eq_trans; [exact Ea|]. eapply Typing.eq_trans; [apply Typing.eq_sym; exact Eb|]. exact (Ebx _ Tb0). }
  assert (Eab : tmeq (erestr Pe :: D) a b A k).
  { destruct P.
    - pose proof (tyeq_st_open _ _ _ Hpc' HA) as EO.
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact (eq_conv _ _ _ _ _ _ (box_st _ _ _ _ Hpc' HA Ta0) EO)|].
      eapply Typing.eq_trans; [| exact (eq_conv _ _ _ _ _ _ (box_st _ _ _ _ Hpc' HA Tb0) EO)].
      eapply eq_conv; [exact Ebb | exact EO].
    - eapply Typing.eq_trans; [apply Typing.eq_sym; exact (open_beta _ _ _ _ _ Ta0 (haspred_any _ Pe Hpe))|].
      eapply Typing.eq_trans; [| exact (open_beta _ _ _ _ _ Tb0 (haspred_any _ Pe Hpe))].
      exact (cong_unbox _ _ _ _ _ _ Ebb (haspred_any _ Pe Hpe) HA). }
  pose proof (isty_flat_in_e _ _ _ Hpe HA) as HAf.
  pose proof (tyeq_st_flat _ _ _ Hpc' HA) as EF.
  eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc' HAf Taf)|].
  eapply Typing.eq_trans; [| apply Typing.eq_sym; exact (st_fint_gen _ _ _ _ Hpc' HAf Tbf)].
  eapply eq_conv; [exact Eab | apply tyeq_sym; exact EF].
Qed.

(** [♭]-introduction is valid. *)
Lemma id_fint_core G A a a' k : VTmEqC (elock Mflat :: G) a a' A k -> VTmEqC G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros Va. vstartC. cbn [subst].
  destruct (Va (notPe_lock' Mflat _ Hn) D s s' Hw Hp (VSubEqC_lock Mflat _ _ _ _ V)) as [P0 (X0 & E0 & H)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H) as Ta.
  pose proof (c_typ_isty _ _ _ _ Hp (id_fint_ty _ _ _ _ Hp Ta)) as HiF.
  pose proof (LRC_pEq _ _ _ _ _ X0 E0) as EA.
  destruct (id_pack D (tflat k (subst s A)) (tflat k (subst s' A)) k Hp HiF
              (tyeq_flat_cong_c D Hp Hw k _ _ (tyeq_flat_c _ Hp _ _ _ EA))) as [Q (XQ & EQ)].
  exists Q. split; [exact XQ|]. split; [exact EQ|]. exact (id_fint_pTmEq _ _ _ _ _ _ _ XQ X0 H).
Qed.

(** ** [refl] *)

Lemma id_refl_core G A a a' k : VTmEqC G a a' A k -> VTmEqC G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Proof.
  intros Va. pose proof (VTmEqC_refl_l _ _ _ _ _ Va) as Va0. vstartC. cbn [subst].
  destruct (Va Hn D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va0 Hn Hw Hp V X0) as H1.
  destruct (LRC_wf _ _ _ _ X0) as (_ & _ & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H0) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 H0) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 H0) as Eaa'. pose proof (LRC_pTmEq _ _ _ _ _ _ X0 H1) as Eas.
  pose proof (LRC_pEq _ _ _ _ _ X0 E0) as EA.
  pose proof (ty_refl _ _ _ _ HA Ta) as TR.
  pose proof (c_typ_isty _ _ _ _ Hp TR) as HT.
  destruct (id_pack D _ (tid k (subst s' A) (subst s' a) (subst s' a)) _ Hp HT
              (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw EA (e_tmeq _ _ _ _ _ Eas) (e_tmeq _ _ _ _ _ Eas))) as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (inv_idC _ _ _ _ X _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HT)) as [PA (XA & PQ)].
  apply (PE_tmeq2 _ _ _ _ PQ). cbn [pTmEq idPackC].
  assert (TR' : typ D (trefl k (subst s' a')) (tid k (subst s A) (subst s a) (subst s a)) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ HA Ta')|].
    apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HA)); apply e_tmeq; apply Typing.eq_sym; exact Eaa'. }
  id_splits; [exact TR | exact TR' | exact (cong_refl _ _ _ _ _ HA Eaa') |].
  exists (trefl k (subst s a)), (trefl k (subst s' a')).
  id_splits; [exact (redTmC_refl _ _ _ _ TR) | exact (redTmC_refl _ _ _ _ TR') |].
  left. exists (subst s a), (subst s' a'). id_splits; try reflexivity.
  apply (LRC_irrel _ _ _ _ X0 _ XA). exact H0.
Qed.

Lemma f_cong_reflC G A a a' k : VTmEqC G a a' A k -> VTmEqC G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Proof. exact (id_refl_core G A a a' k). Qed.

Lemma f_reflC G A a k : VTmC G a A k -> VTmC G (trefl k a) (tid k A a a) (kT (lvl k)).
Proof. exact (id_refl_core G A a a k). Qed.

(** ** The identity type as a code *)

Lemma id_notP_usort k : notP (usort k).
Proof. exact (notP_usort k). Qed.

Lemma id_cong_id_core G A A' a a' b b' k : VTmEqC G A A' (tsort k) (usort k) -> VTmEqC G a a' A k -> VTmEqC G b b' A k ->
  VTmEqC G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros VA Va Vb. vstartC. cbn [subst].
  destruct (VA Hn D s s' Hw Hp V) as [PU (XU & _ & HU)]. cbn [subst] in XU, HU.
  destruct (Va Hn D s s' Hw Hp V) as [P0 (X0 & _ & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hn Hw Hp V X0) as Hb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XU HU) as TA. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XU HU) as TA'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XU HU) as EAA.
  pose proof (tyeq_decode _ _ _ _ EAA) as EA.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Ha) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Ha) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Ha) as Eaa.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hb) as Tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Hb) as Tb'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hb) as Ebb.
  pose proof (isty_usort _ (kT (lvl k)) Hw) as HU0.
  destruct (packability _ _ _ Hp HU0) as [Q X].
  exists Q. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
  apply (PE_tmeq2 _ _ _ _ (inv_UC _ _ _ _ X _ (id_notP_usort _) (redTy_refl _ _ _ HU0))).
  cbn [pTmEq uPackC].
  pose proof (ty_idform _ _ _ _ _ TA Ta Tb) as T1.
  pose proof (ty_idform _ _ _ _ _ TA' (ty_conv _ _ _ _ _ Ta' EA) (ty_conv _ _ _ _ _ Tb' EA)) as T2.
  id_splits; [exact T1 | exact T2 | exact (cong_id _ _ _ _ _ _ _ _ EAA Eaa Ebb) |].
  intros E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  destruct (id_esc_wk _ _ _ _ _ _ _ _ XU HU w) as (vA & HA1 & HA2).
  destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Ha w) as (va & Ha1 & Ha2).
  destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Hb w) as (vb & Hb1 & Hb2).
  cbn [ren] in *. pose proof (ren_tyeq _ _ _ _ _ _ EA w) as EAr.
  exists (tid k vA va vb). split.
  - eapply nfC_code; [exact (id_notP_usort _) | exact (redTy_refl _ _ _ (isty_usort _ _ (wren_wf _ _ _ w))) |
      exact (redTmC_refl _ _ _ _ (ren_typ _ _ _ _ _ _ T1 w)) |].
    apply nfcC_id; [exact (kle_refl _) | exact HA1 | exact Ha1 | exact Hb1].
  - eapply nfC_code; [exact (id_notP_usort _) | exact (redTy_refl _ _ _ (isty_usort _ _ (wren_wf _ _ _ w))) |
      exact (redTmC_refl _ _ _ _ (ren_typ _ _ _ _ _ _ T2 w)) |].
    apply nfcC_id; [exact (kle_refl _) | exact HA2 | exact (nfC_conv _ _ _ _ _ _ Ha2 HpE EAr) |
      exact (nfC_conv _ _ _ _ _ _ Hb2 HpE EAr)].
Qed.

Lemma f_cong_idC G A A' a a' b b' k : VTmEqC G A A' (tsort k) (usort k) -> VTmEqC G a a' A k -> VTmEqC G b b' A k ->
  VTmEqC G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof. exact (id_cong_id_core G A A' a a' b b' k). Qed.

Lemma f_idformC G A a b k : VTmC G A (tsort k) (usort k) -> VTmC G a A k -> VTmC G b A k ->
  VTmC G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof. exact (id_cong_id_core G A A a a b b k). Qed.

(** ** Neutral [H] *)

Lemma id_out_H E P k A a b n vn va : haspred E Pc -> wf E ->
  neOut E n vn (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  typ E n (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  typ E a A k -> typ E b A k ->
  (notP k -> nfC (elock Mflat :: E) a A k va) -> (k = kP -> va = tstar) ->
  neOut E (tH P k a n) (tH P k va vn) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Hw Ho Tn Ta Tb Hva Hst. destruct Ho as (T & kn & Hn & Hs & Hc).
  destruct (id_samecls_T _ _ Hs) as [Hkn Hr].
  pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as TnT. pose proof (c_typ_isty _ _ _ _ Hp TnT) as HT.
  pose proof (c_typ_isty _ _ _ _ Hp Tn) as HId.
  destruct (inf_whnf E Hp T kn _ _ _ Hs Hkn HT Hc (redTy_refl _ _ _ HId) I) as (W & m & RW & HW & EW & HX).
  destruct (c_inv_id E _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ _ (redTy_refl _ _ _ HX)) as (X & x & y & RW' & EX & Ex & Ey).
  apply redTy_whnf_eq in RW'; [| exact HW]. subst W.
  pose proof (hp_lock Mflat _ _ Hp) as Hpf. pose proof (wf_lock _ Mflat Hw) as Hwf.
  pose proof (typ_flat_c _ Hp _ _ _ Ta) as Taf. pose proof (typ_flat_c _ Hp _ _ _ Tb) as Tbf.
  destruct (notP_dec k) as [Hk | ->].
  - pose proof (c_typ_isty _ _ _ _ Hp Ta) as HA.
    pose proof (isty_open_c _ Hp P _ _ Hw (e_isty _ _ _ HA)) as HO.
    pose proof (tyeq_st_flat _ _ _ Hp HO) as EFO.
    destruct P.
    + pose proof (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ EX) (tyeq_trans _ _ _ _ _ EFO (tyeq_st_open _ _ _ Hp HA))) as EXA.
      pose proof (nfC_conv _ _ _ _ _ _ (Hva Hk) Hpf (tyeq_flat_c _ Hp _ _ _ (tyeq_sym _ _ _ _ EXA))) as Ha'.
      exists (tid k X x y), (kT (lvl k)). split; [|split; [apply samecls_refl|]].
      * eapply nfneC_Hc; [exact Hn | exact Hr | exact Hk | exact Hp | exact RW | exact Hc | exact Tn | exact Tbf | exact Ha'].
      * apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym.
        exact (proj2 (Hc_tyeq_c _ _ _ _ _ _ _ _ _ _ Hp Hr Hk RW Hc Tbf (nfC_typ _ _ _ _ _ Ha'))).
    + pose proof (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ EFO) EX) as EOX.
      destruct (c_inv_open E _ _ _ Hp Hw Hk EOX _ _ (redTy_refl _ _ _ HO)) as (A1 & RX & EA1e).
      pose proof (c_tyeq _ _ _ _ Hp Hw EA1e) as EA1.
      pose proof (nfC_conv _ _ _ _ _ _ (Hva Hk) Hpf (tyeq_flat_c _ Hp _ _ _ EA1)) as Ha'.
      exists (tid k A1 a (tunbox Pe y)), (kT (lvl k)). split; [|split; [apply samecls_refl|]].
      * eapply nfneC_He; [exact Hn | exact Hr | exact Hk | exact Hp | exact RW | exact RX | exact Hc | exact Tn | exact Tbf
                         | exact Ha'].
      * apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym.
        exact (proj2 (He_tyeq_c _ _ _ _ _ _ _ _ _ _ Hp Hr Hk RW _ RX Hc Tbf (nfC_typ _ _ _ _ _ Ha'))).
  - rewrite (Hst eq_refl). cbn [lvl] in *.
    exists (tid kP X (tfint a) y), (kT 0). split; [|split; [apply samecls_refl|]].
    + eapply nfneC_HP; [exact Hn | exact Hr | exact Hp | exact RW | exact Hc | exact Tn | exact Tbf | exact Taf].
    + apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym.
      exact (HP_tyeq_c _ _ _ _ _ _ _ _ _ Hp Hw Hr RW Tbf Taf).
Qed.

(** ** [H] *)

Lemma id_va_choice E k X t t' v1 : (notP k -> nfC E t X k v1 /\ nfC E t' X k v1) ->
  exists va, (notP k -> nfC E t X k va /\ nfC E t' X k va) /\ (k = kP -> va = tstar).
Proof.
  intros H. destruct (notP_dec k) as [Hk | ->].
  - exists v1. split; [exact H | intros ->; destruct Hk].
  - exists tstar. split; [intros Hk; destruct Hk | reflexivity].
Qed.

Lemma id_cong_H_core G P A a a' b e e' k :
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  VTmEqC G (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va Vb Vaa Ve. vstartC. cbn [subst].
  pose proof (notPe_lock' Mflat _ Hn) as Hnl. pose proof (VSubEqC_lock Mflat _ _ _ _ V) as Vf.
  destruct (Va Hnl D s s' Hw Hp Vf) as [P0 (X0 & E0 & Hsa)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hnl Hw Hp Vf X0) as Hsb.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vaa Hnl Hw Hp Vf X0) as Haa.
  destruct (Ve Hn D s s' Hw Hp V) as [PE (XE & _ & Hee)]. cbn [subst] in XE, Hee.
  destruct (LRC_wf _ _ _ _ X0) as (_ & _ & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hsa) as Ta. pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hsb) as Tb.
  pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Haa) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Haa) as Eaa.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hsa) as Esa. pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hsb) as Esb.
  pose proof (LRC_pEq _ _ _ _ _ X0 E0) as EA.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE Hee) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE Hee) as Te'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hee) as Eee.
  destruct (LRC_wf _ _ _ _ XE) as (_ & _ & HTE).
  pose proof (id_ty_H _ _ _ _ _ _ _ Hp Ta Tb Te) as TH.
  pose proof (c_typ_isty _ _ _ _ Hp TH) as HT.
  pose proof (id_fint_ty _ _ _ _ Hp Ta) as Tfa. pose proof (id_fint_ty _ _ _ _ Hp Tb) as Tfb.
  pose proof (id_fint_ty _ _ _ _ Hp Ta') as Tfa'.
  pose proof (c_typ_isty _ _ _ _ Hp Tfa) as HiF.
  destruct (id_pack D _ (tid k (tflat k (subst s' A)) (tfint (subst s' a)) (tfint (subst s' b))) _ Hp HT
              (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_flat_cong_c D Hp Hw k _ _ (tyeq_flat_c _ Hp _ _ _ EA))
                 (e_tmeq _ _ _ _ _ (id_fint_eq _ _ _ _ _ Hp Ta Esa)) (e_tmeq _ _ _ _ _ (id_fint_eq _ _ _ _ _ Hp Tb Esb))))
    as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (inv_idC _ _ _ _ X _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HT)) as [PA (XA & PQ)].
  apply (PE_tmeq2 _ _ _ _ PQ).
  pose proof (LRCconv _ _ _ _ _ X PQ) as XI. pose proof (LRC_anti _ _ _ _ XI) as AR.
  (* the right-hand side *)
  pose proof (e_isty _ _ _ HA) as HAe.
  pose proof (isty_open_c _ Hp P _ _ Hw HAe) as HO.
  pose proof (isty_flat_c _ Hp _ _ HO) as HOf.
  assert (Fbox : forall x, typ D x (subst s A) k -> typ D (tfint (tbox P x)) (tflat k (topen P k (subst s A))) k).
  { intros x0 Tx. apply ty_fint; [exact HOf|]. apply ty_box. apply ty_wkr. exact (typ_flat_c _ Hp _ _ _ Tx). }
  pose proof (c_typ_isty _ _ _ _ Hp (Fbox _ Ta)) as HFO.
  assert (Ebox : tmeq (erestr Pe :: D) (tfint (tbox P (subst s a))) (tfint (tbox P (subst s' a')))
                   (tflat k (topen P k (subst s A))) k).
  { apply e_tmeq. apply cong_fint; [exact HOf|]. apply cong_box. apply eq_wkr. exact (tmeq_flat_c _ Hp _ _ _ _ Eaa). }
  assert (ETE : tyeq D (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a))) (tfint (tbox P (subst s b))))
                  (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s' a'))) (tfint (tbox P (subst s b)))) (kT (lvl k))).
  { apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HFO) Ebox). apply eq_refl'. exact (e_typ _ _ _ _ (Fbox _ Tb)). }
  pose proof (id_ty_H _ _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Te' ETE)) as TH'.
  assert (ET' : tyeq D (tid k (tflat k (subst s A)) (tfint (subst s' a')) (tfint (subst s b)))
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HiF)).
    - apply e_tmeq. apply Typing.eq_sym. exact (id_fint_eq _ _ _ _ _ Hp Ta Eaa).
    - apply eq_refl'. exact (e_typ _ _ _ _ Tfb). }
  pose proof (ty_conv _ _ _ _ _ TH' ET') as TH'T.
  destruct (inv_idC _ _ _ _ XE _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE)) as [PO (XO & PEO)].
  pose proof (PE_tmeq1 _ _ _ _ PEO Hee) as Hee2. cbn [pTmEq idPackC] in Hee2.
  destruct Hee2 as (_ & _ & _ & wp & wq & Rp & Rq & [(x & y & -> & -> & Hxy) | (Np & Nq & Hnn)]).
  - (* canonical *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    destruct (canon_refl_c D Hp _ _ _ _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE) Twp) as (Ebx & Ebx').
    pose proof (id_fint_endpoints _ _ _ _ _ _ _ Hp Ta Tb Ebx Ebx') as Esab.
    assert (Es'ab : tmeq (erestr Pe :: D) (tfint (subst s' a')) (tfint (subst s b)) (tflat k (subst s A)) k).
    { eapply Typing.eq_trans; [apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ (id_fint_eq _ _ _ _ _ Hp Ta Eaa)) | exact Esab]. }
    assert (TRa : typ D (trefl k (tfint (subst s a))) (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiF Tfa)|].
      apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact (e_typ _ _ _ _ Tfa) | exact Esab]. }
    assert (TRa'' : typ D (trefl k (tfint (subst s' a'))) (tid k (tflat k (subst s A)) (tfint (subst s' a')) (tfint (subst s b))) (kT (lvl k))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiF Tfa')|].
      apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact (e_typ _ _ _ _ Tfa') | exact Es'ab]. }
    pose proof (ty_conv _ _ _ _ _ TRa'' ET') as TRa'.
    assert (Hmid : pTmEq (idPackC D (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)) PA k
                            (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b)))
                     (trefl k (tfint (subst s a))) (trefl k (tfint (subst s' a')))).
    { cbn [pTmEq idPackC]. id_splits; [exact TRa | exact TRa' | |].
      - eapply eq_conv; [exact (cong_refl _ _ _ _ _ HiF (id_fint_eq _ _ _ _ _ Hp Ta Eaa))|].
        apply (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact (e_typ _ _ _ _ Tfa) | exact Esab].
      - exists (trefl k (tfint (subst s a))), (trefl k (tfint (subst s' a'))).
        id_splits; [exact (redTmC_refl _ _ _ _ TRa) | exact (redTmC_refl _ _ _ _ TRa') |].
        left. exists (tfint (subst s a)), (tfint (subst s' a')). id_splits; try reflexivity.
        exact (id_fint_pTmEq _ _ _ _ _ _ _ XA X0 Haa). }
    destruct (LRC_pTmEq_pTm _ _ _ _ XI _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tH P k (subst s a) (subst s e)) (trefl k (tfint (subst s a)))
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_H; exact Sp | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TH.
      - exact TRa.
      - eapply Typing.eq_trans; [exact (id_cong_H _ _ _ _ _ _ _ _ _ Hp Ta Tb (eq_refl' _ _ _ _ Ta) Ewp)|].
        apply H_beta_refl; [exact (typ_flat_c _ Hp _ _ _ Ta) | exact (id_ty_H _ _ _ _ _ _ _ Hp Ta Tb Twp) | exact TRa]. }
    assert (redR : redTmC D (tH P k (subst s' a') (subst s' e')) (trefl k (tfint (subst s' a')))
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_H; exact Sq | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TH'T.
      - exact TRa'.
      - eapply eq_conv; [| exact ET'].
        eapply Typing.eq_trans; [exact (id_cong_H _ _ _ _ _ _ _ _ _ Hp Ta' Tb (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ewq ETE))|].
        apply H_beta_refl; [exact (typ_flat_c _ Hp _ _ _ Ta') | exact (id_ty_H _ _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Twq ETE)) | exact TRa'']. }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ XI H1 (LRC_tmtrans _ _ _ _ _ _ _ XI Hmid (LRC_tmsym _ _ _ _ _ _ XI H2))).
  - (* neutral *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    pose proof (id_ty_H _ _ _ _ _ _ _ Hp Ta Tb Twp) as Hn1.
    pose proof (ty_conv _ _ _ _ _ (id_ty_H _ _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Twq ETE)) ET') as Hn2.
    assert (Enn : tmeq D (tH P k (subst s a) wp) (tH P k (subst s' a') wq)
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { apply (id_cong_H _ _ _ _ _ _ _ _ _ Hp Ta Tb Eaa).
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ewp | eapply Typing.eq_trans; [exact Eee | exact Ewq]]. }
    assert (Hnf : neNfC2 D (tH P k (subst s a) wp) (tH P k (subst s' a') wq)
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { intros E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
      pose proof (wren_comp _ _ _ _ _ (wren_flat_in_phase _ HwE HpE) w) as wf'.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      assert (Hv1 : notP k -> exists v1, nfC (elock Mflat :: E) (ren r (subst s a)) (ren r (subst s A)) k v1 /\
                                        nfC (elock Mflat :: E) (ren r (subst s' a')) (ren r (subst s A)) k v1).
      { intros _. exact (id_esc_wk _ _ _ _ _ _ _ _ X0 Haa wf'). }
      assert (Hv : exists va, (notP k -> nfC (elock Mflat :: E) (ren r (subst s a)) (ren r (subst s A)) k va /\
                                        nfC (elock Mflat :: E) (ren r (subst s' a')) (ren r (subst s A)) k va) /\
                              (k = kP -> va = tstar)).
      { destruct (notP_dec k) as [Hk | ->].
        - destruct (Hv1 Hk) as [v1 Hv1']. apply (id_va_choice _ _ _ _ _ v1). intros _. exact Hv1'.
        - exists tstar. split; [intros Hk; destruct Hk | reflexivity]. }
      destruct Hv as (va & Hva & Hst).
      pose proof (ren_tyeq _ _ _ _ _ _ ETE w) as ETEr. cbn [ren] in ETEr.
      pose proof (ren_tyeq _ _ _ _ _ _ ET' w) as ET'r. cbn [ren] in ET'r.
      pose proof (ren_typ _ _ _ _ _ _ Twp w) as Twpr. pose proof (ren_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Twq ETE) w) as Twqr.
      cbn [ren] in Twpr, Twqr.
      pose proof (ren_typ _ _ _ _ _ _ Ta w) as Tar. pose proof (ren_typ _ _ _ _ _ _ Ta' w) as Tar'.
      pose proof (ren_typ _ _ _ _ _ _ Tb w) as Tbr.
      cbn [ren]. apply (neOut_20 _ _ _ (tH P k va vn)).
      + exact (id_out_H _ _ _ _ _ _ _ _ _ HpE HwE Ho Twpr Tar Tbr (fun Hk => proj1 (Hva Hk)) Hst).
      + eapply neOut_conv; [| exact ET'r].
        exact (id_out_H _ _ _ _ _ _ _ _ _ HpE HwE (neOut_conv _ _ _ _ _ _ Ho' ETEr) Twqr Tar' Tbr (fun Hk => proj2 (Hva Hk)) Hst). }
    pose proof (LRC_reflect_eq _ _ _ _ XI _ _ Hn1 Hn2 (id_neC_H _ _ _ _ Np) (id_neC_H _ _ _ _ Nq) Enn Hnf) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ XI _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tH P k (subst s a) (subst s e)) (tH P k (subst s a) wp)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits; [apply idj_reds_H; exact Sp | exact TH | exact Hn1 |].
      exact (id_cong_H _ _ _ _ _ _ _ _ _ Hp Ta Tb (eq_refl' _ _ _ _ Ta) Ewp). }
    assert (redR : redTmC D (tH P k (subst s' a') (subst s' e')) (tH P k (subst s' a') wq)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits; [apply idj_reds_H; exact Sq | exact TH'T | exact Hn2 |].
      eapply eq_conv; [| exact ET'].
      exact (id_cong_H _ _ _ _ _ _ _ _ _ Hp Ta' Tb (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ewq ETE)). }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ XI H1 (LRC_tmtrans _ _ _ _ _ _ _ XI Hmid (LRC_tmsym _ _ _ _ _ _ XI H2))).
Qed.

Lemma f_cong_HcC G A a a' b e e' k :
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G e e' (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  VTmEqC G (tH Pc k a e) (tH Pc k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. exact (id_cong_H_core G Pc A a a' b e e' k). Qed.

Lemma f_cong_HeC G A a a' b e e' k :
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G e e' (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  VTmEqC G (tH Pe k a e) (tH Pe k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. exact (id_cong_H_core G Pe A a a' b e e' k). Qed.

Lemma f_HcC G A a b e k : VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k ->
  VTmC G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  VTmC G (tH Pc k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Va Vb Ve. exact (id_cong_H_core G Pc A a a b e e k Va Vb Va Ve). Qed.

Lemma f_HeC G A a b e k : VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k ->
  VTmC G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  VTmC G (tH Pe k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Va Vb Ve. exact (id_cong_H_core G Pe A a a b e e k Va Vb Va Ve). Qed.

Lemma f_H_beta_reflC G P A a b x k : VTmC (elock Mflat :: G) a A k ->
  VTmC G (tH P k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTmC G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTmEqC G (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va VH VR. vstartC.
  destruct (VR Hn D s s' Hw Hp V) as [P1 (X1 & E1 & H1)]. cbn [subst] in X1, E1, H1 |- *.
  exists P1. split; [exact X1|]. split; [exact E1|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va (notPe_lock' Mflat _ Hn) Hw Hp (VSubEqC_lock Mflat _ _ _ _ V)) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VH Hn Hw Hp V) as TH. cbn [subst] in TH.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VR Hn Hw Hp V) as TR. cbn [subst] in TR.
  assert (red : redTmC D (tH P k (subst s a) (trefl k (subst s x))) (trefl k (tfint (subst s a)))
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { unfold redTmC. id_splits; [eapply reds_step; [apply r_Hbeta | apply reds_refl] | exact TH | exact TR |].
    apply H_beta_refl; [exact (typ_flat_c _ Hp _ _ _ Ta) | exact TH | exact TR]. }
  destruct (LRC_anti _ _ _ _ X1 _ _ red (proj1 (LRC_pTmEq_pTm _ _ _ _ X1 _ _ H1))) as [_ H2].
  exact (LRC_tmtrans _ _ _ _ _ _ _ X1 H2 H1).
Qed.

Lemma f_H_betaC G P A a k : VTmC (elock Mflat :: G) a A k ->
  VTmC G (tH P k a (trefl k (tfint (tbox P a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
  VTmEqC G (tH P k a (trefl k (tfint (tbox P a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)).
Proof.
  intros Va VH.
  exact (f_H_beta_reflC _ _ _ _ _ _ _ Va VH (id_refl_core _ _ _ _ _ (id_fint_core _ _ _ _ _ Va))).
Qed.
(** ** Neutral [J] *)

Lemma id_out_J E kA kB A B d a b n vn vB vd va vb : haspred E Pc ->
  neOut E n vn (tid kA A a b) (kT (lvl kA)) -> typ E n (tid kA A a b) (kT (lvl kA)) ->
  nfE (erestr Pe :: Jctx E A kA) B (tsort kB) (usort kB) vB -> nfC (evar A kA :: E) d (reflinst kA B) kB vd ->
  nfC E a A kA va -> nfC E b A kA vb ->
  neOut E (tJ kA kB A B d a b n) (tJ kA kB tstar vB vd va vb vn) (inst3 B a b n) kB.
Proof.
  intros Hp Ho Tn HB Hd Ha Hb. destruct Ho as (T & kn & Hn & Hs & Hc).
  destruct (id_samecls_T _ _ Hs) as [Hkn _].
  pose proof (nfC_typ _ _ _ _ _ Ha) as Ta. pose proof (nfC_typ _ _ _ _ _ Hb) as Tb.
  pose proof (nfC_typ _ _ _ _ _ Hd) as Td.
  pose proof (c_typ_isty _ _ _ _ Hp Ta) as HA.
  pose proof (c_isty_nfE _ _ _ _ (id_hp_Jctx _ _ _ _ Hp) HB) as HBi.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA HBi Td Ta Tb Tn) as TJ.
  exists (inst3 B a b n), kB. split; [|split; [apply samecls_refl|]].
  - eapply nfneC_J; eassumption.
  - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_refl. exact (c_typ_isty _ _ _ _ Hp TJ).
Qed.

Lemma id_wf_Jctx_c D X kA : haspred D Pc -> isty D X kA -> wf (Jctx D X kA).
Proof.
  intros Hp HX. pose proof (isty_wf _ _ _ HX) as Hw.
  pose proof (wf_var _ _ _ Hw HX) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HX (wren_wk1 _ _ _ Hw1)) as HX1.
  pose proof (wf_var _ _ _ Hw1 HX1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HX1 (wren_wk1 _ _ _ Hw2)) as HX2.
  unfold Jctx. apply wf_var; [exact Hw2|].
  apply c_isty; [repeat apply hp_var; exact Hp | exact Hw2 |].
  apply isty_id_e; [apply hp_here | exact (e_isty _ _ _ HX2) | |]; apply e_typ; apply ty_var; try exact Hw2.
  - apply look_there; apply look_here.
  - apply look_here.
Qed.

(** ** [J] *)

Lemma id_tyeq_tid_e D k A a a' b b' : isty (erestr Pe :: D) A k -> tmeq (erestr Pe :: D) a a' A k ->
  tmeq (erestr Pe :: D) b b' A k -> tyeq (erestr Pe :: D) (tid k A a b) (tid k A a' b') (kT (lvl k)).
Proof.
  intros HA Ea Eb. apply tyeq_decode. apply cong_id; [apply eq_refl'; exact (isty_code_e _ _ _ (hp_here _ _) HA) | exact Ea | exact Eb].
Qed.

Lemma id_cong_J_core G A A' B B' d d' a a' b b' e e' kA kB :
  tyeq G A A' kA -> tyeq (Jctx G A kA) B B' kB -> VTmEqC (evar A kA :: G) d d' (reflinst kA B) kB ->
  VTmEqC G a a' A kA -> VTmEqC G b b' A kA -> VTmEqC G e e' (tid kA A a b) (kT (lvl kA)) ->
  VTmEqC G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros EA0 EB0 Vd Va Vb Ve.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Va) as Va0. pose proof (VTmEqC_refl_l _ _ _ _ _ Vb) as Vb0.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Ve) as Ve0.
  pose proof (tyeq_wf _ _ _ _ EB0) as HJ0.
  assert (HA0 : isty G A kA).
  { unfold Jctx in HJ0. destruct (wf_inv_var _ _ _ HJ0) as [H1 _]. destruct (wf_inv_var _ _ _ H1) as [H2 _].
    exact (proj2 (wf_inv_var _ _ _ H2)). }
  vstartC. rewrite !subst_inst3. cbn [subst].
  set (B3 := subst (ups_n 3 s) B). set (B3' := subst (ups_n 3 s') B'). set (B3s := subst (ups_n 3 s') B).
  set (d1 := subst (ups s) d). set (d1' := subst (ups s') d').
  (* the domain and the endpoints *)
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA0 V) as EAA.
  destruct (c_tyeq_isty _ _ _ _ Hp EAA) as [HA HA'].
  destruct (Va Hn D s s' Hw Hp V) as [Pa (Xa & Ea0 & Haa)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hn Hw Hp V Xa) as Hbb.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va0 Hn Hw Hp V Xa) as Hsa.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb0 Hn Hw Hp V Xa) as Hsb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Haa) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Haa) as Ta'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Hbb) as Tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Hbb) as Tb'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Haa) as Eaa. pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hbb) as Ebb.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hsa) as Esa. pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hsb) as Esb.
  destruct (Ve Hn D s s' Hw Hp V) as [PE (XE & _ & Hee)]. cbn [subst] in XE, Hee.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Ve0 Hn Hw Hp V XE) as Hse. cbn [subst] in Hse.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE Hee) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE Hee) as Te'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hee) as Eee. pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hse) as Ese.
  destruct (LRC_wf _ _ _ _ XE) as (_ & _ & HTE).
  pose proof (e_isty _ _ _ HA) as HAe.
  (* the motive *)
  pose proof (id_up3 _ _ _ _ _ _ HJ0 Hw Hp V) as W3.
  pose proof (id_wf_Jctx _ _ _ _ _ _ HJ0 Hw Hp V) as HJ.
  pose proof (id_hp_Jctx _ (subst s A) kA _ Hp) as HpJ.
  pose proof (subst_tyeq_c _ _ _ HJ HpJ _ _ _ _ EB0 W3) as EBB. fold B3 B3' in EBB.
  pose proof (subst_tyeq_c _ _ _ HJ HpJ _ _ _ _ (tyeq_l _ _ _ _ EB0) W3) as EBs. fold B3 B3s in EBs.
  destruct (c_tyeq_isty _ _ _ _ HpJ EBB) as [HB HB'0].
  pose proof (id_wf_Jctx_c _ _ _ Hp HA') as HJ'.
  pose proof (id_isty_Jctx _ _ _ _ _ _ Hp HJ' (tyeq_sym _ _ _ _ EAA) HB'0) as HB'.
  (* the branch *)
  pose proof (VSubEqC_up _ _ _ _ _ _ HA0 Hw Hp V) as W1.
  pose proof (wf_extC _ _ _ _ _ _ HA0 Hw Hp V) as Hw1. pose proof (hp_var (subst s A) kA _ _ Hp) as Hp1.
  destruct (Vd (notPe_var' _ _ _ Hn) _ _ _ Hw1 Hp1 W1) as [Pd (Xd & _ & Hdd)].
  rewrite subst_reflinst in Xd. fold B3 d1 d1' in Xd, Hdd.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xd Hdd) as Td. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xd Hdd) as Td'0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xd Hdd) as Edd.
  pose proof (reflinst_tyeq_c _ Hp _ _ _ _ _ HA EBB) as ERB.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Td'0 ERB) HA' (tyeq_sym _ _ _ _ EAA)) as Td'.
  (* typing of both sides *)
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Te) as TL.
  pose proof (ty_conv _ _ _ _ _ Ta' EAA) as Ta2. pose proof (ty_conv _ _ _ _ _ Tb' EAA) as Tb2.
  pose proof (id_tyeq_tid _ _ _ _ _ _ _ _ Hp Hw EAA (e_tmeq _ _ _ _ _ Eaa) (e_tmeq _ _ _ _ _ Ebb)) as EId.
  pose proof (ty_conv _ _ _ _ _ Te' EId) as Te2.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA' HB' Td' Ta2 Tb2 Te2) as TR0.
  pose proof (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA EBB (e_tmeq _ _ _ _ _ Eaa) (e_tmeq _ _ _ _ _ Ebb)
                (e_tmeq _ _ _ _ _ Eee)) as ET.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ ET)) as TR.
  pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EAA EBB Edd Eaa Ebb Eee) as ELR.
  (* the target pack *)
  pose proof (c_typ_isty _ _ _ _ Hp TL) as HT.
  destruct (id_pack D _ (inst3 B3s (subst s' a) (subst s' b) (subst s' e)) _ Hp HT
              (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA EBs (e_tmeq _ _ _ _ _ Esa) (e_tmeq _ _ _ _ _ Esb)
                 (e_tmeq _ _ _ _ _ Ese))) as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  pose proof (LRC_anti _ _ _ _ X) as AR.
  destruct (inv_idC _ _ _ _ XE _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE)) as [PO (XO & PEO)].
  pose proof (PE_tmeq1 _ _ _ _ PEO Hee) as Hee2. cbn [pTmEq idPackC] in Hee2.
  destruct Hee2 as (_ & _ & _ & wp & wq & Rp & Rq & [(x & y & -> & -> & Hxy) | (Np & Nq & Hnn)]).
  - (* canonical *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    destruct (canon_refl_c D Hp _ _ _ _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE) Twp) as (Ex1 & Ex2).
    pose proof (Typing.eq_trans _ _ _ _ _ _ Ex1 (Typing.eq_sym _ _ _ _ _ Ex2)) as Esab.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V Xa Ea0 Haa) as Vx.
    destruct (Vd (notPe_var' _ _ _ Hn) D _ _ Hw Hp Vx) as [Qd (XQd & _ & HQd)].
    rewrite idj_reflinst, <- idj_inst3g in XQd. rewrite !subst_scons in HQd. fold B3 in XQd. fold d1 d1' in HQd.
    assert (Erse : tmeq (erestr Pe :: D) (trefl kA (subst s a)) (subst s e)
                     (tid kA (subst s A) (subst s a) (subst s a)) (kT (lvl kA))).
    { eapply Typing.eq_trans; [exact (cong_refl _ _ _ _ _ HAe Ex1)|].
      eapply eq_conv; [apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ Ewp)|].
      apply id_tyeq_tid_e; [exact HAe | apply eq_refl'; exact (e_typ _ _ _ _ Ta) | apply Typing.eq_sym; exact Esab]. }
    pose proof (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB)
                  (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Ta)) Esab Erse) as ETd.
    pose proof (LRC_conv _ _ _ _ _ _ XQd X (LRC_pEq_complete _ _ _ _ XQd _ ETd)) as PQd.
    pose proof (PE_tmeq1 _ _ _ _ PQd HQd) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hmid) as [hm1 hm2].
    assert (ETx : tyeq D (inst3 B3 (subst s a) (subst s b) (trefl kA x)) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { apply (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB));
        [apply e_tmeq; apply eq_refl'; exact Ta | apply e_tmeq; apply eq_refl'; exact Tb |
         apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ Ewp)]. }
    assert (redL : redTmC D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) (subst s e)) (inst1 d1 (subst s a))
                     (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_J; exact Sp | eapply reds_step; [apply r_Jbeta | apply reds_refl]].
      - exact TL.
      - exact (LRC_pTm _ _ _ _ _ X hm1).
      - eapply Typing.eq_trans.
        + exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Td)
                   (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Ewp).
        + eapply eq_conv; [exact (J_beta_refl _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Twp Esab) | exact ETx]. }
    pose proof (ty_conv _ _ _ _ _ Twq EId) as Twq2. pose proof (eq_conv _ _ _ _ _ _ Ewq EId) as Ewq2.
    destruct (canon_refl_c D Hp _ _ _ _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ (proj2 (c_tyeq_isty _ _ _ _ Hp EId))) Twq2)
      as (Ey1 & Ey2).
    pose proof (Typing.eq_trans _ _ _ _ _ _ Ey1 (Typing.eq_sym _ _ _ _ _ Ey2)) as Es'ab.
    assert (ETy : tyeq D (inst3 B3' (subst s' a') (subst s' b') (trefl kA y)) (inst3 B3' (subst s' a') (subst s' b') (subst s' e')) kB).
    { apply (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA' (tyeq_refl _ _ _ HB'));
        [apply e_tmeq; apply eq_refl'; exact Ta2 | apply e_tmeq; apply eq_refl'; exact Tb2 |
         apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ Ewq2)]. }
    assert (redR : redTmC D (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') (subst s' e')) (inst1 d1' (subst s' a'))
                     (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_J; exact Sq | eapply reds_step; [apply r_Jbeta | apply reds_refl]].
      - exact TR.
      - exact (LRC_pTm _ _ _ _ _ X hm2).
      - eapply eq_conv; [| exact (tyeq_sym _ _ _ _ ET)]. eapply Typing.eq_trans.
        + exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA') (tyeq_refl _ _ _ HB') (eq_refl' _ _ _ _ Td')
                   (eq_refl' _ _ _ _ Ta2) (eq_refl' _ _ _ _ Tb2) Ewq2).
        + eapply eq_conv; [exact (J_beta_refl _ _ _ _ _ _ _ _ _ HA' HB' Td' Ta2 Tb2 Twq2 Es'ab) | exact ETy]. }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ X H1 (LRC_tmtrans _ _ _ _ _ _ _ X Hmid (LRC_tmsym _ _ _ _ _ _ X H2))).
  - (* neutral *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    pose proof (ty_conv _ _ _ _ _ Twq EId) as Twq2. pose proof (eq_conv _ _ _ _ _ _ Ewq EId) as Ewq2.
    assert (ETp : tyeq D (inst3 B3 (subst s a) (subst s b) wp) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { apply (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB));
        [apply e_tmeq; apply eq_refl'; exact Ta | apply e_tmeq; apply eq_refl'; exact Tb |
         apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ Ewp)]. }
    assert (ETq : tyeq D (inst3 B3' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { eapply tyeq_trans; [| exact (tyeq_sym _ _ _ _ ET)].
      apply (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA' (tyeq_refl _ _ _ HB'));
        [apply e_tmeq; apply eq_refl'; exact Ta2 | apply e_tmeq; apply eq_refl'; exact Tb2 |
         apply Typing.eq_sym; exact (e_tmeq _ _ _ _ _ Ewq2)]. }
    pose proof (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Twp) ETp) as Hn1.
    pose proof (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HA' HB' Td' Ta2 Tb2 Twq2) ETq) as Hn2.
    assert (Enn : tmeq D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) wp)
                    (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { eapply eq_conv; [| exact ETp]. apply cong_J; try assumption.
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ewp | eapply Typing.eq_trans; [exact Eee | exact Ewq]]. }
    destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ EBB)) as (vB & HB1 & HB2).
    pose proof (id_nfE_Jctx _ _ _ _ _ _ _ _ Hp HJ' (tyeq_sym _ _ _ _ EAA) HB2 (isty_usort _ _ (wf_restr _ _ HJ'))) as HB2'.
    assert (Hnf : neNfC2 D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) wp)
                    (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { intros E r w. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Haa w) as (va & Hva1 & Hva2).
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Hbb w) as (vb & Hvb1 & Hvb2).
      pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HA w) w) as w1.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xd Hdd w1) as (vd & Hvd1 & Hvd2). rewrite ren_reflinst in Hvd1, Hvd2.
      pose proof (proj1 renaming _ HJ) as RJ. pose proof (proj1 renaming _ HJ') as RJ'.
      pose proof (wren_restr Pe _ _ _ (wren_Jctx _ _ _ _ _ RJ w)) as wJ.
      pose proof (wren_restr Pe _ _ _ (wren_Jctx _ _ _ _ _ RJ' w)) as wJ'.
      pose proof (nfE_ren _ _ _ _ _ _ _ HB1 (hp_here _ _) wJ) as HB1E.
      pose proof (nfE_ren _ _ _ _ _ _ _ HB2' (hp_here _ _) wJ') as HB2E. cbn [ren] in HB1E, HB2E.
      pose proof (ren_tyeq _ _ _ _ _ _ EAA w) as EAAr.
      pose proof (ren_tyeq _ _ _ _ _ _ ERB w1) as ERBr. rewrite !ren_reflinst in ERBr.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ (nfC_conv _ _ _ _ _ _ Hvd2 (hp_var _ _ _ _ HpE) ERBr) HpE
                    (ren_isty _ _ _ _ _ HA' w) (tyeq_sym _ _ _ _ EAAr)) as Hvd2'.
      pose proof (ren_tyeq _ _ _ _ _ _ ETp w) as ETpr. pose proof (ren_tyeq _ _ _ _ _ _ ETq w) as ETqr.
      rewrite !ren_inst3 in ETpr, ETqr.
      rewrite ren_inst3. cbn [ren].
      apply (neOut_20 _ _ _ (tJ kA kB tstar (ren (upr_n 3 r) vB) vd va vb vn)).
      - eapply neOut_conv; [| exact ETpr].
        apply id_out_J; [exact HpE | exact Ho | | exact HB1E | exact Hvd1 | exact Hva1 | exact Hvb1].
        pose proof (ren_typ _ _ _ _ _ _ Twp w) as H. cbn [ren] in H. exact H.
      - eapply neOut_conv; [| exact ETqr].
        apply id_out_J; [exact HpE | | | exact HB2E | exact Hvd2' | exact (nfC_conv _ _ _ _ _ _ Hva2 HpE EAAr) |
                         exact (nfC_conv _ _ _ _ _ _ Hvb2 HpE EAAr)].
        + pose proof (ren_tyeq _ _ _ _ _ _ EId w) as H. cbn [ren] in H. exact (neOut_conv _ _ _ _ _ _ Ho' H).
        + pose proof (ren_typ _ _ _ _ _ _ Twq2 w) as H. cbn [ren] in H. exact H. }
    pose proof (LRC_reflect_eq _ _ _ _ X _ _ Hn1 Hn2 (id_neC_J _ _ _ _ _ _ _ _ Np) (id_neC_J _ _ _ _ _ _ _ _ Nq) Enn Hnf) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) (subst s e))
                     (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) wp) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { unfold redTmC. id_splits; [apply idj_reds_J; exact Sp | exact TL | exact Hn1 |].
      exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Td)
               (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Ewp). }
    assert (redR : redTmC D (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') (subst s' e'))
                     (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { unfold redTmC. id_splits; [apply idj_reds_J; exact Sq | exact TR | exact Hn2 |].
      eapply eq_conv; [| exact (tyeq_sym _ _ _ _ ET)].
      exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA') (tyeq_refl _ _ _ HB') (eq_refl' _ _ _ _ Td')
               (eq_refl' _ _ _ _ Ta2) (eq_refl' _ _ _ _ Tb2) Ewq2). }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ X H1 (LRC_tmtrans _ _ _ _ _ _ _ X Hmid (LRC_tmsym _ _ _ _ _ _ X H2))).
Qed.

Lemma f_cong_JC G A A' B B' d d' a a' b b' e e' kA kB :
  tyeq G A A' kA -> tyeq (Jctx G A kA) B B' kB -> VTmEqC (evar A kA :: G) d d' (reflinst kA B) kB ->
  VTmEqC G a a' A kA -> VTmEqC G b b' A kA -> VTmEqC G e e' (tid kA A a b) (kT (lvl kA)) ->
  VTmEqC G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof. exact (id_cong_J_core G A A' B B' d d' a a' b b' e e' kA kB). Qed.

Lemma f_JC G A B d a b e kA kB : isty G A kA -> isty (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> VTmC G a A kA -> VTmC G b A kA ->
  VTmC G e (tid kA A a b) (kT (lvl kA)) -> VTmC G (tJ kA kB A B d a b e) (inst3 B a b e) kB.
Proof. intros HA HB. apply id_cong_J_core; apply tyeq_refl; assumption. Qed.

Lemma f_J_beta_reflC G A B d a b x kA kB : isty G A kA -> isty (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> VTmC G a A kA -> VTmC G b A kA ->
  VTmC G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeq (erestr Pe :: G) a b A kA ->
  VTmEqC G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB.
Proof.
  intros HA0 HB0 Vd Va Vb Vx Eab.
  pose proof (f_JC _ _ _ _ _ _ _ _ _ HA0 HB0 Vd Va Vb Vx) as VJ.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vd Va) as Vred. rewrite idj_inst1_reflinst in Vred.
  vstartC.
  destruct (VJ Hn D s s' Hw Hp V) as [Q (X & EQ & _)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (Vred Hn D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA0 V)) as HA.
  pose proof (id_up3 _ _ _ _ _ _ (isty_wf _ _ _ HB0) Hw Hp V) as W3.
  pose proof (id_wf_Jctx _ _ _ _ _ _ (isty_wf _ _ _ HB0) Hw Hp V) as HJ.
  pose proof (proj1 (subst_isty_c _ _ _ HJ (id_hp_Jctx _ _ _ _ Hp) _ _ _ HB0 W3)) as HB.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA0 Hw Hp V) as W1.
  pose proof (wf_extC _ _ _ _ _ _ HA0 Hw Hp V) as Hw1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vd (notPe_var' _ _ _ Hn) Hw1 (hp_var _ _ _ _ Hp) W1) as Td.
  rewrite subst_reflinst in Td.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hn Hw Hp V) as Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx Hn Hw Hp V) as Tx. cbn [subst] in Tx.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VJ Hn Hw Hp V) as TJ.
  pose proof (subst_e_tmeq _ _ _ Hw Hp _ _ _ _ _ Eab Vl) as Esab.
  destruct (canon_refl_c D Hp _ _ _ _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Tx)) Tx) as (Ex1 & _).
  rewrite !subst_inst3 in X, TJ. rewrite subst_inst3 in X1. cbn [subst] in X, X1, TJ |- *.
  rewrite !subst_inst1 in H1 |- *.
  pose proof (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HB) (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Ta)) Esab
                (cong_refl _ _ _ _ _ (e_isty _ _ _ HA) Ex1)) as ET1.
  pose proof (LRC_conv _ _ _ _ _ _ X1 X (LRC_pEq_complete _ _ _ _ X1 _ ET1)) as PQ.
  pose proof (PE_tmeq1 _ _ _ _ PQ H1) as H1'.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H1') as [h1 _].
  assert (red : redTmC D (tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (trefl kA (subst s x)))
                  (inst1 (subst (ups s) d) (subst s a))
                  (inst3 (subst (ups_n 3 s) B) (subst s a) (subst s b) (trefl kA (subst s x))) kB).
  { unfold redTmC. id_splits; [eapply reds_step; [apply r_Jbeta | apply reds_refl] | exact TJ | exact (LRC_pTm _ _ _ _ _ X h1) |].
    exact (J_beta_refl _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Tx Esab). }
  destruct (LRC_anti _ _ _ _ X _ _ red h1) as [_ H2].
  rewrite (subst_inst1 s' d a) in H1'.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X H2 H1').
Qed.

Lemma f_J_betaC G A B d a kA kB : isty G A kA -> isty (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> VTmC G a A kA ->
  VTmEqC G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Proof.
  intros HA HB Vd Ta Va.
  exact (f_J_beta_reflC _ _ _ _ _ _ _ _ _ HA HB Vd Va Va (f_reflC _ _ _ _ Va) (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Ta))).
Qed.
