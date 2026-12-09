(** * Layer C, fundamental lemma: identity types, [J] and [H]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund10 NFundId NFundMain NEInv ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST.

Ltac id_splits := repeat match goal with |- _ /\ _ => split end.

(** ** Generic helpers *)

Lemma id_notP_T j : notP (kT j).
Proof. exact Logic.I. Qed.

(** Normal forms of related elements at every weakening. *)
Lemma id_esc_wk D A k P t u E r : LRC D A k P -> pTmEq P t u -> wren E r D ->
  exists v, nfC E (ren r t) (ren r A) k v /\ nfC E (ren r u) (ren r A) k v.
Proof.
  intros X H w. destruct (LRC_wk _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
  exact (LRC_esc_eq _ _ _ _ X1 _ _ (W3 _ _ H)).
Qed.

(** The pack of a type at a world, from its typing there. *)
Lemma id_pack D T T' k : haspred D -> isty D T k -> tyeq D T T' k -> exists Q, LRC D T k Q /\ pEq Q T'.
Proof.
  intros Hp HT E. pose proof (packability_canon _ _ _ Hp HT) as X. eexists. split; [exact X|].
  exact (LRC_pEq_complete _ _ _ _ X _ E).
Qed.

(** The inferred type of a neutral identification reduces to an identity type. *)
Lemma id_whnf_inferred G T kn k Y y1 y2 : haspred G -> notP kn -> isty G T kn ->
  tyeqk G T (tid k Y y1 y2) kn -> exists X x y, redTy G T (tid k X x y) kn.
Proof.
  intros Hp Hkn HT [j E]. assert (Hj : notP (kcls kn j)) by (destruct kn; cbn in *; tauto).
  destruct (e_inv_id _ _ _ _ _ _ _ _ Hp Hj (tyeq_sym _ _ _ _ E) (redTy_refl _ _ _ (proj2 (c_tyeq_isty _ _ _ _ Hp E))))
    as (X & x & y & R & _).
  exists X, x, y. exact (redTy_sort _ _ _ _ _ Hp Hkn R Logic.I HT).
Qed.

(** ** Identity contexts *)

Lemma id_Jctx_subst D s A kA :
  evar (subst (ups (ups s)) (tid kA (wk (wk A)) (tvar 1) (tvar 0))) (kT (lvl kA)) ::
  evar (subst (ups s) (wk A)) kA :: evar (subst s A) kA :: D = Jctx D (subst s A) kA.
Proof. unfold Jctx. cbn [subst]. rewrite !subst_wk. reflexivity. Qed.

Lemma id_up3 G A kA D s s' : wf (Jctx G A kA) -> wf D -> haspred D -> VSubC D s s' G ->
  wf (Jctx D (subst s A) kA) /\ VSubC (Jctx D (subst s A) kA) (ups_n 3 s) (ups_n 3 s') (Jctx G A kA).
Proof.
  intros HJ Hw Hp V. unfold Jctx in HJ.
  destruct (wf_inv_var _ _ _ HJ) as [HJ2 HI]. destruct (wf_inv_var _ _ _ HJ2) as [HJ1 HwA].
  destruct (wf_inv_var _ _ _ HJ1) as [HG HA].
  pose proof (VSubC_up _ _ _ _ _ _ HA Hw Hp V) as V1.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1. pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (VSubC_up _ _ _ _ _ _ HwA Hw1 Hp1 V1) as V2.
  pose proof (wf_extC _ _ _ _ _ _ HwA Hw1 Hp1 V1) as Hw2. pose proof (hp_var (subst (ups s) (wk A)) kA _ Hp1) as Hp2.
  pose proof (VSubC_up _ _ _ _ _ _ HI Hw2 Hp2 V2) as V3.
  pose proof (wf_extC _ _ _ _ _ _ HI Hw2 Hp2 V2) as Hw3.
  rewrite id_Jctx_subst in V3, Hw3. split; assumption.
Qed.

Lemma id_hp_Jctx G A kA : haspred G -> haspred (Jctx G A kA).
Proof. intros H. unfold Jctx. repeat apply hp_var. exact H. Qed.

Lemma id_wf_Jctx_c D X kA : isty D X kA -> wf (Jctx D X kA).
Proof.
  intros HX. pose proof (isty_wf _ _ _ HX) as Hw.
  pose proof (wf_var _ _ _ Hw HX) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HX (wren_wk1 _ _ _ Hw1)) as HX1.
  pose proof (wf_var _ _ _ Hw1 HX1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HX1 (wren_wk1 _ _ _ Hw2)) as HX2.
  unfold Jctx. apply wf_var; [exact Hw2|].
  apply isty_id_c; [exact HX2 | apply ty_var; [exact Hw2 | apply look_there; apply look_here]
                   | apply ty_var; [exact Hw2 | apply look_here]].
Qed.

Lemma id_isty_Jctx G A A2 kA B kB : haspred G -> isty G A kA -> tyeq G A A2 kA ->
  isty (Jctx G A2 kA) B kB -> isty (Jctx G A kA) B kB.
Proof.
  intros Hp HA E H. pose proof (renc_isty _ _ _ _ _ H (wrenc_Jctx_conv _ _ _ _ Hp HA E)) as H'.
  rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id. exact H'.
Qed.

(** ** [refl] *)

Lemma f_cong_reflC G A a a' k : VTmEqC G a a' A k -> VTmEqC G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Proof.
  intros Va. pose proof (VTmEqC_refl_l _ _ _ _ _ Va) as Va0. vstartC. cbn [subst].
  destruct (Va D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va0 Hw Hp V X0) as H1.
  destruct (LRC_wf _ _ _ _ X0) as (_ & _ & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H0) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 H0) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 H0) as Eaa'. pose proof (LRC_pTmEq _ _ _ _ _ _ X0 H1) as Eas.
  pose proof (LRC_pEq _ _ _ _ _ X0 E0) as EA.
  pose proof (ty_refl _ _ _ _ HA Ta) as TR.
  pose proof (c_typ_isty _ _ _ _ Hp TR) as HT.
  destruct (id_pack D _ (tid k (subst s' A) (subst s' a) (subst s' a)) _ Hp HT
              (tyeq_id_c _ Hp _ _ _ _ _ _ _ EA Eas Eas)) as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (inv_idC _ _ _ _ X _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HT)) as [PA (XA & PQ)].
  apply (PE_tmeq2 _ _ _ _ PQ). cbn [pTmEq idPackC].
  assert (TR' : typ D (trefl k (subst s' a')) (tid k (subst s A) (subst s a) (subst s a)) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ HA Ta')|].
    apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA)); apply eq_sym; exact Eaa'. }
  id_splits; [exact TR | exact TR' | exact (cong_refl _ _ _ _ _ HA Eaa') |].
  exists (trefl k (subst s a)), (trefl k (subst s' a')).
  id_splits; [exact (redTmC_refl _ _ _ _ TR) | exact (redTmC_refl _ _ _ _ TR') |].
  left. exists (subst s a), (subst s' a'). id_splits; try reflexivity.
  apply (LRC_irrel _ _ _ _ X0 _ XA). exact H0.
Qed.

Lemma f_reflC G A a k : VTmC G a A k -> VTmC G (trefl k a) (tid k A a a) (kT (lvl k)).
Proof. exact (f_cong_reflC G A a a k). Qed.

(** ** The identity type *)

Lemma f_cong_idC G A A' a a' b b' k : VTmEqC G A A' (tsort k) (usort k) -> VTmEqC G a a' A k -> VTmEqC G b b' A k ->
  VTmEqC G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros VA Va Vb. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp V) as (TA & TA' & EAA & NA & SA).
  destruct (Va D s s' Hw Hp V) as [P0 (X0 & _ & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V X0) as Hb.
  pose proof (tyeq_decode _ _ _ _ EAA) as EA.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Ha) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Ha) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Ha) as Eaa.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hb) as Tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Hb) as Tb'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hb) as Ebb.
  pose proof (ty_idform _ _ _ _ _ TA Ta Tb) as T1.
  pose proof (ty_idform _ _ _ _ _ TA' (ty_conv _ _ _ _ _ Ta' EA) (ty_conv _ _ _ _ _ Tb' EA)) as T2.
  split; [exact T1|]. split; [exact T2|]. split; [exact (cong_id _ _ _ _ _ _ _ _ EAA Eaa Ebb)|].
  split.
  - apply nfK2_whnf_code; [exact T1 | exact T2 |]. intros E0 r0 w0.
    destruct (NA E0 r0 w0) as (vA & HA1 & HA2).
    destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Ha w0) as (va0 & Ha01 & Ha02).
    destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Hb w0) as (vb0 & Hb01 & Hb02).
    pose proof (wren_haspred _ _ _ w0 Hp) as HpE0. pose proof (ren_tyeq _ _ _ _ _ _ EA w0) as EAr0.
    cbn [ren] in *. exists (tid k vA va0 vb0). split.
    + apply nfcC_id; [apply kle_refl | exact HA1 | exact Ha01 | exact Hb01].
    + apply nfcC_id; [apply kle_refl | exact HA2 | exact (nfC_conv _ _ _ _ _ _ Ha02 HpE0 EAr0)
                     | exact (nfC_conv _ _ _ _ _ _ Hb02 HpE0 EAr0)].
  - intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Ha w) as (va & Ha1 & Ha2).
    destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Hb w) as (vb & Hb1 & Hb2).
    pose proof (ren_tyeq _ _ _ _ _ _ EA w) as EAr. cbn [ren] in *.
    destruct (SA E r w) as (uA & SA1 & SA2).
    pose proof (ren_typ _ _ _ _ _ _ T1 w) as T1E. pose proof (ren_typ _ _ _ _ _ _ T2 w) as T2E. cbn [ren] in T1E, T2E.
    exists (tid k uA va vb). split.
    + eapply nfT_id; [exact (id_notP_T _) | exact (redTy_refl _ _ _ (decode _ _ _ T1E)) | exact SA1 | exact Ha1 | exact Hb1].
    + eapply nfT_id; [exact (id_notP_T _) | exact (redTy_refl _ _ _ (decode _ _ _ T2E)) | exact SA2
                     | exact (nfC_conv _ _ _ _ _ _ Ha2 HpE EAr) | exact (nfC_conv _ _ _ _ _ _ Hb2 HpE EAr)].
Qed.

Lemma f_idformC G A a b k : VTmC G A (tsort k) (usort k) -> VTmC G a A k -> VTmC G b A k ->
  VTmC G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof. exact (f_cong_idC G A A a a b b k). Qed.

Lemma f_tyeq_idC G A A' a a' b b' k : VTyEqC G A A' k -> VTmEqC G a a' A k -> VTmEqC G b b' A k ->
  tyeq G A A' k -> VTyEqC G (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros VA Va Vb EA. vstartC. cbn [subst].
  destruct (VA D s s' Hw Hp V) as (uA & SA1 & SA2).
  destruct (Va D s s' Hw Hp V) as [P0 (X0 & _ & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V X0) as Hb.
  destruct (LRC_esc_eq _ _ _ _ X0 _ _ Ha) as (va & Ha1 & Ha2).
  destruct (LRC_esc_eq _ _ _ _ X0 _ _ Hb) as (vb & Hb1 & Hb2).
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  pose proof (tyeq_id_c _ Hp _ _ _ _ _ _ _ EAs (LRC_pTmEq _ _ _ _ _ _ X0 Ha) (LRC_pTmEq _ _ _ _ _ _ X0 Hb)) as EI.
  destruct (c_tyeq_isty _ _ _ _ Hp EI) as [HI HI'].
  exists (tid k uA va vb). split.
  - eapply nfT_id; [exact (id_notP_T _) | exact (redTy_refl _ _ _ HI) | exact SA1 | exact Ha1 | exact Hb1].
  - eapply nfT_id; [exact (id_notP_T _) | exact (redTy_refl _ _ _ HI') | exact SA2
                   | exact (nfC_conv _ _ _ _ _ _ Ha2 Hp EAs) | exact (nfC_conv _ _ _ _ _ _ Hb2 Hp EAs)].
Qed.

(** ** [H] *)

(** Typing at a [¶]-world, where the [♭]-lock is transparent. *)
Lemma id_ty_H D A a b e k : haspred D -> typ D a A k -> typ D b A k ->
  typ D e (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  typ D (tH k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Ta Tb Te. apply ty_H; [exact (isty_flat_in _ _ _ Hp (c_typ_isty _ _ _ _ Hp Ta))
    | exact (typ_flat_in _ _ _ _ Hp Ta) | exact (typ_flat_in _ _ _ _ Hp Tb) | exact Te].
Qed.

Lemma id_cong_H D A a a' b e e' k : haspred D -> typ D a A k -> typ D b A k -> tmeq D a a' A k ->
  tmeq D e e' (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  tmeq D (tH k a e) (tH k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Ta Tb Ea Ee. apply cong_H; [exact (isty_flat_in _ _ _ Hp (c_typ_isty _ _ _ _ Hp Ta))
    | exact (typ_flat_in _ _ _ _ Hp Ta) | exact (typ_flat_in _ _ _ _ Hp Tb) | exact (tmeq_flat_in _ _ _ _ _ Hp Ea)
    | exact Ee].
Qed.

Lemma id_fint_ty D A a k : haspred D -> typ D a A k -> typ D (tfint a) (tflat k A) k.
Proof.
  intros Hp Ta. apply ty_fint; [exact (isty_flat_in _ _ _ Hp (c_typ_isty _ _ _ _ Hp Ta)) | exact (typ_flat_in _ _ _ _ Hp Ta)].
Qed.

Lemma id_fint_eq D A a a' k : haspred D -> typ D a A k -> tmeq D a a' A k -> tmeq D (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros Hp Ta E. apply cong_fint; [exact (isty_flat_in _ _ _ Hp (c_typ_isty _ _ _ _ Hp Ta))
                                  | exact (tmeq_flat_in _ _ _ _ _ Hp E)].
Qed.

(** Reducibly equal elements give reducibly equal [♭]-introductions. *)
Lemma id_fint_pTmEq D A k Q P0 a a' : LRC D (tflat k A) k Q -> LRC D A k P0 -> pTmEq P0 a a' ->
  pTmEq Q (tfint a) (tfint a').
Proof.
  intros XQ X0 H. destruct (LRC_wf _ _ _ _ X0) as (Hw & Hp & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 H) as Ta'.
  pose proof (st_flat_ty _ _ _ Hp HA) as EF.
  pose proof (LRC_conv _ _ _ _ _ _ XQ X0 (LRC_pEq_complete _ _ _ _ XQ _ EF)) as PQ.
  pose proof (PE_tmeq2 _ _ _ _ PQ H) as HQ.
  destruct (LRC_pTmEq_pTm _ _ _ _ XQ _ _ HQ) as [h h'].
  pose proof (isty_flat_in _ _ _ Hp HA) as HAf.
  assert (R : forall x, typ D x A k -> redTmC D (tfint x) x (tflat k A) k).
  { intros x Tx. split; [apply reds_one, r_fint_st; reflexivity|].
    split; [exact (id_fint_ty _ _ _ _ Hp Tx)|]. split; [exact (ty_conv _ _ _ _ _ Tx (tyeq_sym _ _ _ _ EF))|].
    exact (st_fint_gen _ _ _ _ Hp HAf (typ_flat_in _ _ _ _ Hp Tx)). }
  pose proof (LRC_anti_eq _ _ _ _ _ _ XQ (R _ Ta) h) as E1.
  pose proof (LRC_anti_eq _ _ _ _ _ _ XQ (R _ Ta') h') as E2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ XQ E1 (LRC_tmtrans _ _ _ _ _ _ _ XQ HQ (LRC_tmsym _ _ _ _ _ _ XQ E2))).
Qed.

(** The endpoints of a path between [♭]-boxed endpoints are equal. *)
Lemma id_fint_endpoints D A a b x k : haspred D -> typ D a A k -> typ D b A k ->
  tmeq D (tfint (tbox a)) x (tflat k (topen k A)) k -> tmeq D (tfint (tbox b)) x (tflat k (topen k A)) k ->
  tmeq D (tfint a) (tfint b) (tflat k A) k.
Proof.
  intros Hp Ta Tb Ea Eb. pose proof (c_typ_isty _ _ _ _ Hp Ta) as HA.
  pose proof (idj_open_ty _ _ _ Hp HA) as HO.
  assert (EFO : tyeq D (tflat k (topen k A)) A k)
    by (eapply tyeq_trans; [exact (st_flat_ty _ _ _ Hp HO) | exact (st_open_ty _ _ _ Hp HA)]).
  assert (Ec : forall c, typ D c A k -> tmeq D (tfint (tbox c)) c A k).
  { intros c Tc. eapply Typing.eq_trans.
    - eapply eq_conv; [| exact EFO].
      exact (st_fint_gen _ _ _ _ Hp (isty_flat_in _ _ _ Hp HO) (typ_flat_in _ _ _ _ Hp (idj_box_ty _ _ _ _ Tc))).
    - eapply eq_conv; [exact (box_st _ _ _ _ Hp HA Tc) | exact (st_open_ty _ _ _ Hp HA)]. }
  assert (Eab : tmeq D a b A k).
  { eapply Typing.eq_trans; [apply Typing.eq_sym; exact (Ec _ Ta)|].
    eapply Typing.eq_trans; [exact (eq_conv _ _ _ _ _ _ Ea EFO)|].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact (eq_conv _ _ _ _ _ _ Eb EFO) | exact (Ec _ Tb)]. }
  exact (id_fint_eq _ _ _ _ _ Hp Ta Eab).
Qed.

(** The normal form of a neutral [H]. *)
Lemma id_out_H E k A a b n vn va : haspred E ->
  neOut E n vn (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  typ E n (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  typ E a A k -> typ E b A k -> nfC (elock Mflat :: E) a A k va ->
  neOut E (tH k a n) (tH k va vn) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp Ho Tn Ta Tb Ha. destruct Ho as (T & kn & Hn & Hs & Hc).
  assert (Hkn : notP kn) by (destruct kn; cbn in Hs |- *; tauto).
  pose proof (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ Hn Hp)) as HT.
  destruct (id_whnf_inferred _ _ _ _ _ _ _ Hp Hkn HT Hc) as (X & x & y & RT).
  pose proof (c_typ_isty _ _ _ _ Hp Ta) as HA. pose proof (isty_flat_in _ _ _ Hp HA) as HAf.
  pose proof (typ_flat_in _ _ _ _ Hp Ta) as Taf. pose proof (typ_flat_in _ _ _ _ Hp Tb) as Tbf.
  pose proof (H_shape _ _ _ _ _ _ _ _ _ _ Hp Hkn RT Hc HAf) as EX.
  pose proof (nfC_conv _ _ _ _ _ _ Ha (hp_lock Mflat _ Hp) (tyeq_flat_in _ _ _ _ Hp (tyeq_sym _ _ _ _ EX))) as Ha'.
  exists T, kn. split; [|split; [exact Hs|]].
  - eapply nfneC_H; [exact Hn | exact Hkn | exact RT | exact Hc | exact Tn | exact HAf | exact Tbf | exact Ha'].
  - eapply tyeqk_trans; [exact Hc|]. apply (tyeqk_of _ _ _ (kT (lvl k))); [exact Hs|].
    apply tyeq_sym. exact (H_type_eq _ _ _ _ _ Hp HAf Taf Tbf).
Qed.

Lemma f_cong_HC G A a a' b e e' k :
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k -> VTmEqC (elock Mflat :: G) a a' A k ->
  VTmEqC G e e' (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  VTmEqC G (tH k a e) (tH k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va Vb Vaa Ve. vstartC. cbn [subst].
  pose proof (VSubC_lock Mflat _ _ _ _ V) as Vf.
  destruct (Va D s s' Hw Hp Vf) as [P0 (X0 & E0 & Hsa)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp Vf X0) as Hsb.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vaa Hw Hp Vf X0) as Haa.
  destruct (Ve D s s' Hw Hp V) as [PE (XE & _ & Hee)]. cbn [subst] in XE, Hee.
  destruct (LRC_wf _ _ _ _ X0) as (_ & _ & HA).
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hsa) as Ta. pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 Hsb) as Tb.
  pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 Haa) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Haa) as Eaa.
  pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hsa) as Esa. pose proof (LRC_pTmEq _ _ _ _ _ _ X0 Hsb) as Esb.
  pose proof (LRC_pEq _ _ _ _ _ X0 E0) as EA.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE Hee) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE Hee) as Te'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hee) as Eee.
  destruct (LRC_wf _ _ _ _ XE) as (_ & _ & HTE).
  pose proof (id_ty_H _ _ _ _ _ _ Hp Ta Tb Te) as TH.
  pose proof (c_typ_isty _ _ _ _ Hp TH) as HT.
  pose proof (id_fint_ty _ _ _ _ Hp Ta) as Tfa. pose proof (id_fint_ty _ _ _ _ Hp Tb) as Tfb.
  pose proof (id_fint_ty _ _ _ _ Hp Ta') as Tfa'.
  pose proof (c_typ_isty _ _ _ _ Hp Tfa) as HiF.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as HA'.
  assert (EF : tyeq D (tflat k (subst s A)) (tflat k (subst s' A)) k).
  { eapply tyeq_trans; [exact (st_flat_ty _ _ _ Hp HA)|].
    eapply tyeq_trans; [exact EA | exact (tyeq_sym _ _ _ _ (st_flat_ty _ _ _ Hp HA'))]. }
  destruct (id_pack D _ (tid k (tflat k (subst s' A)) (tfint (subst s' a)) (tfint (subst s' b))) _ Hp HT
              (tyeq_id_c _ Hp _ _ _ _ _ _ _ EF (id_fint_eq _ _ _ _ _ Hp Ta Esa) (id_fint_eq _ _ _ _ _ Hp Tb Esb)))
    as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (inv_idC _ _ _ _ X _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HT)) as [PA (XA & PQ)].
  apply (PE_tmeq2 _ _ _ _ PQ).
  pose proof (LRCconv _ _ _ _ _ X PQ) as XI. pose proof (LRC_anti _ _ _ _ XI) as AR.
  (* the right-hand side *)
  pose proof (idj_open_ty _ _ _ Hp HA) as HO.
  pose proof (isty_flat_in _ _ _ Hp HO) as HOf.
  assert (Fbox : forall x, typ D x (subst s A) k -> typ D (tfint (tbox x)) (tflat k (topen k (subst s A))) k).
  { intros x0 Tx. apply ty_fint; [exact HOf|]. exact (typ_flat_in _ _ _ _ Hp (idj_box_ty _ _ _ _ Tx)). }
  pose proof (c_typ_isty _ _ _ _ Hp (Fbox _ Ta)) as HFO.
  assert (Ebox : tmeq D (tfint (tbox (subst s a))) (tfint (tbox (subst s' a'))) (tflat k (topen k (subst s A))) k).
  { apply cong_fint; [exact HOf|]. apply (tmeq_flat_in _ _ _ _ _ Hp). apply cong_box. apply eq_wkr. exact Eaa. }
  assert (ETE : tyeq D (tid k (tflat k (topen k (subst s A))) (tfint (tbox (subst s a))) (tfint (tbox (subst s b))))
                  (tid k (tflat k (topen k (subst s A))) (tfint (tbox (subst s' a'))) (tfint (tbox (subst s b)))) (kT (lvl k))).
  { apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HFO) Ebox). apply eq_refl'. exact (Fbox _ Tb). }
  pose proof (id_ty_H _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Te' ETE)) as TH'.
  assert (ET' : tyeq D (tid k (tflat k (subst s A)) (tfint (subst s' a')) (tfint (subst s b)))
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiF)).
    - apply Typing.eq_sym. exact (id_fint_eq _ _ _ _ _ Hp Ta Eaa).
    - apply eq_refl'. exact Tfb. }
  pose proof (ty_conv _ _ _ _ _ TH' ET') as TH'T.
  destruct (inv_idC _ _ _ _ XE _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE)) as [PO (XO & PEO)].
  pose proof (PE_tmeq1 _ _ _ _ PEO Hee) as Hee2. cbn [pTmEq idPackC] in Hee2.
  destruct Hee2 as (_ & _ & _ & wp & wq & Rp & Rq & [(x & y & -> & -> & Hxy) | (Np & Nq & Hnn)]).
  - (* canonical *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ HTE) Twp) as (Ebx & Ebx').
    pose proof (id_fint_endpoints _ _ _ _ _ _ Hp Ta Tb Ebx Ebx') as Esab.
    assert (Es'ab : tmeq D (tfint (subst s' a')) (tfint (subst s b)) (tflat k (subst s A)) k).
    { eapply Typing.eq_trans; [apply Typing.eq_sym; exact (id_fint_eq _ _ _ _ _ Hp Ta Eaa) | exact Esab]. }
    assert (TRa : typ D (trefl k (tfint (subst s a))) (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiF Tfa)|].
      apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact Tfa | exact Esab]. }
    assert (TRa'' : typ D (trefl k (tfint (subst s' a'))) (tid k (tflat k (subst s A)) (tfint (subst s' a')) (tfint (subst s b))) (kT (lvl k))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiF Tfa')|].
      apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact Tfa' | exact Es'ab]. }
    pose proof (ty_conv _ _ _ _ _ TRa'' ET') as TRa'.
    assert (Hmid : pTmEq (idPackC D (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)) PA k
                            (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b)))
                     (trefl k (tfint (subst s a))) (trefl k (tfint (subst s' a')))).
    { cbn [pTmEq idPackC]. id_splits; [exact TRa | exact TRa' | |].
      - eapply eq_conv; [exact (cong_refl _ _ _ _ _ HiF (id_fint_eq _ _ _ _ _ Hp Ta Eaa))|].
        apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiF)); [apply eq_refl'; exact Tfa | exact Esab].
      - exists (trefl k (tfint (subst s a))), (trefl k (tfint (subst s' a'))).
        id_splits; [exact (redTmC_refl _ _ _ _ TRa) | exact (redTmC_refl _ _ _ _ TRa') |].
        left. exists (tfint (subst s a)), (tfint (subst s' a')). id_splits; try reflexivity.
        exact (id_fint_pTmEq _ _ _ _ _ _ _ XA X0 Haa). }
    destruct (LRC_pTmEq_pTm _ _ _ _ XI _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tH k (subst s a) (subst s e)) (trefl k (tfint (subst s a)))
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_H; exact Sp | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TH.
      - exact TRa.
      - eapply Typing.eq_trans; [exact (id_cong_H _ _ _ _ _ _ _ _ Hp Ta Tb (eq_refl' _ _ _ _ Ta) Ewp)|].
        apply H_beta_refl; [exact (typ_flat_in _ _ _ _ Hp Ta) | exact (id_ty_H _ _ _ _ _ _ Hp Ta Tb Twp) | exact TRa]. }
    assert (redR : redTmC D (tH k (subst s' a') (subst s' e')) (trefl k (tfint (subst s' a')))
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idj_reds_H; exact Sq | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TH'T.
      - exact TRa'.
      - eapply eq_conv; [| exact ET'].
        eapply Typing.eq_trans; [exact (id_cong_H _ _ _ _ _ _ _ _ Hp Ta' Tb (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ewq ETE))|].
        apply H_beta_refl; [exact (typ_flat_in _ _ _ _ Hp Ta') | exact (id_ty_H _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Twq ETE))
                           | exact TRa'']. }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ XI H1 (LRC_tmtrans _ _ _ _ _ _ _ XI Hmid (LRC_tmsym _ _ _ _ _ _ XI H2))).
  - (* neutral *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    pose proof (id_ty_H _ _ _ _ _ _ Hp Ta Tb Twp) as Hn1.
    pose proof (ty_conv _ _ _ _ _ (id_ty_H _ _ _ _ _ _ Hp Ta' Tb (ty_conv _ _ _ _ _ Twq ETE)) ET') as Hn2.
    assert (Enn : tmeq D (tH k (subst s a) wp) (tH k (subst s' a') wq)
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { apply (id_cong_H _ _ _ _ _ _ _ _ Hp Ta Tb Eaa).
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ewp | eapply Typing.eq_trans; [exact Eee | exact Ewq]]. }
    assert (Hnf : neNfC2 D (tH k (subst s a) wp) (tH k (subst s' a') wq)
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
      pose proof (wren_comp _ _ _ _ _ (wren_flat_in_phase _ HwE HpE) w) as wf'.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ X0 Haa wf') as (va & Hva1 & Hva2).
      pose proof (ren_tyeq _ _ _ _ _ _ ETE w) as ETEr. cbn [ren] in ETEr.
      pose proof (ren_tyeq _ _ _ _ _ _ ET' w) as ET'r. cbn [ren] in ET'r.
      pose proof (ren_typ _ _ _ _ _ _ Twp w) as Twpr. pose proof (ren_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Twq ETE) w) as Twqr.
      cbn [ren] in Twpr, Twqr.
      pose proof (ren_typ _ _ _ _ _ _ Ta w) as Tar. pose proof (ren_typ _ _ _ _ _ _ Ta' w) as Tar'.
      pose proof (ren_typ _ _ _ _ _ _ Tb w) as Tbr.
      cbn [ren]. apply (neOut_20 _ _ _ (tH k va vn)).
      + exact (id_out_H _ _ _ _ _ _ _ _ HpE Ho Twpr Tar Tbr Hva1).
      + eapply neOut_conv; [| exact ET'r].
        exact (id_out_H _ _ _ _ _ _ _ _ HpE (neOut_conv _ _ _ _ _ _ Ho' ETEr) Twqr Tar' Tbr Hva2). }
    pose proof (LRC_reflect_eq _ _ _ _ XI _ _ Hn1 Hn2 (idj_ne_H _ _ _ Np) (idj_ne_H _ _ _ Nq) Enn Hnf) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ XI _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tH k (subst s a) (subst s e)) (tH k (subst s a) wp)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits; [apply idj_reds_H; exact Sp | exact TH | exact Hn1 |].
      exact (id_cong_H _ _ _ _ _ _ _ _ Hp Ta Tb (eq_refl' _ _ _ _ Ta) Ewp). }
    assert (redR : redTmC D (tH k (subst s' a') (subst s' e')) (tH k (subst s' a') wq)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTmC. id_splits; [apply idj_reds_H; exact Sq | exact TH'T | exact Hn2 |].
      eapply eq_conv; [| exact ET'].
      exact (id_cong_H _ _ _ _ _ _ _ _ Hp Ta' Tb (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ewq ETE)). }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ XI H1 (LRC_tmtrans _ _ _ _ _ _ _ XI Hmid (LRC_tmsym _ _ _ _ _ _ XI H2))).
Qed.

Lemma f_HC G A a b e k : VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k ->
  VTmC G e (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  VTmC G (tH k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Va Vb Ve. exact (f_cong_HC G A a a b e e k Va Vb Va Ve). Qed.

Lemma f_H_beta_reflC G A a b x k : VTmC (elock Mflat :: G) a A k ->
  VTmC G (tH k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTmC G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTmEqC G (tH k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va VH VR. apply (VTmEqC_red_l _ _ (trefl k (tfint a))); [| exact VR].
  intros D s s' Hw Hp V. cbn [subst].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp (VSubC_lock Mflat _ _ _ _ V)) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VH Hw Hp V) as TH. cbn [subst] in TH.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VR Hw Hp V) as TR. cbn [subst] in TR.
  unfold redTmC. id_splits; [eapply reds_step; [apply r_Hbeta | apply reds_refl] | exact TH | exact TR |].
  apply H_beta_refl; [exact (typ_flat_in _ _ _ _ Hp Ta) | exact TH | exact TR].
Qed.

Lemma f_H_betaC G A a k : VTmC (elock Mflat :: G) a A k ->
  VTmC G (tH k a (trefl k (tfint (tbox a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
  VTmEqC G (tH k a (trefl k (tfint (tbox a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)).
Proof. intros Va VH. exact (f_H_beta_reflC _ _ _ _ _ _ Va VH (f_reflC _ _ _ _ (f_fintC _ _ _ _ Va))). Qed.
(** ** Neutral [J] *)

Lemma id_out_J E kA kB A B d a b n vn vB vd va vb : haspred E ->
  neOut E n vn (tid kA A a b) (kT (lvl kA)) -> typ E n (tid kA A a b) (kT (lvl kA)) ->
  nfT (Jctx E A kA) B kB vB -> nfC (evar A kA :: E) d (reflinst kA B) kB vd ->
  nfC E a A kA va -> nfC E b A kA vb ->
  neOut E (tJ kA kB A B d a b n) (tJ kA kB tstar vB vd va vb vn) (inst3 B a b n) kB.
Proof.
  intros Hp Ho Tn HB Hd Ha Hb. destruct Ho as (T & kn & Hn & Hs & Hc).
  pose proof (nfC_typ _ _ _ _ _ Ha) as Ta. pose proof (nfC_typ _ _ _ _ _ Hb) as Tb.
  pose proof (nfC_typ _ _ _ _ _ Hd) as Td.
  pose proof (c_typ_isty _ _ _ _ Hp Ta) as HA.
  pose proof (nfT_isty _ _ _ _ HB) as HBi.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA HBi Td Ta Tb Tn) as TJ.
  exists (inst3 B a b n), kB. split; [|split; [apply samecls_refl|]].
  - eapply nfneC_J; eassumption.
  - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_refl. exact (c_typ_isty _ _ _ _ Hp TJ).
Qed.

(** ** [J] *)

Lemma f_cong_JC G A A' B B' d d' a a' b b' e e' kA kB :
  tyeq G A A' kA -> tyeq (Jctx G A kA) B B' kB -> VTyEqC (Jctx G A kA) B B' kB -> VTmEqC (evar A kA :: G) d d' (reflinst kA B) kB ->
  VTmEqC G a a' A kA -> VTmEqC G b b' A kA -> VTmEqC G e e' (tid kA A a b) (kT (lvl kA)) ->
  VTmEqC G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros EA0 EB0 VB Vd Va Vb Ve.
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
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & Ea0 & Haa)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V Xa) as Hbb.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va0 Hw Hp V Xa) as Hsa.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb0 Hw Hp V Xa) as Hsb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Haa) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Haa) as Ta'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Hbb) as Tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Hbb) as Tb'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Haa) as Eaa. pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hbb) as Ebb.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hsa) as Esa. pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hsb) as Esb.
  destruct (Ve D s s' Hw Hp V) as [PE (XE & _ & Hee)]. cbn [subst] in XE, Hee.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Ve0 Hw Hp V XE) as Hse. cbn [subst] in Hse.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE Hee) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE Hee) as Te'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hee) as Eee. pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hse) as Ese.
  destruct (LRC_wf _ _ _ _ XE) as (_ & _ & HTE).
  (* the motive *)
  destruct (id_up3 _ _ _ _ _ _ HJ0 Hw Hp V) as [HJ W3].
  pose proof (id_hp_Jctx _ (subst s A) kA Hp) as HpJ.
  pose proof (subst_tyeq_c _ _ _ HJ HpJ _ _ _ _ EB0 W3) as EBB. fold B3 B3' in EBB.
  pose proof (subst_tyeq_c _ _ _ HJ HpJ _ _ _ _ (tyeq_l _ _ _ _ EB0) W3) as EBs. fold B3 B3s in EBs.
  destruct (c_tyeq_isty _ _ _ _ HpJ EBB) as [HB HB'0].
  pose proof (id_wf_Jctx_c _ _ _ HA') as HJ'.
  pose proof (id_isty_Jctx _ _ _ _ _ _ Hp HA' (tyeq_sym _ _ _ _ EAA) HB'0) as HB'.
  (* the branch *)
  pose proof (VSubC_up _ _ _ _ _ _ HA0 Hw Hp V) as W1.
  pose proof (wf_extC _ _ _ _ _ _ HA0 Hw Hp V) as Hw1. pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  destruct (Vd _ _ _ Hw1 Hp1 W1) as [Pd (Xd & _ & Hdd)].
  rewrite subst_reflinst in Xd. fold B3 d1 d1' in Xd, Hdd.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xd Hdd) as Td. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xd Hdd) as Td'0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xd Hdd) as Edd.
  pose proof (reflinst_tyeq _ _ _ _ _ _ Hp HA EBB) as ERB.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Td'0 ERB) HA' (tyeq_sym _ _ _ _ EAA)) as Td'.
  (* typing of both sides *)
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Te) as TL.
  pose proof (ty_conv _ _ _ _ _ Ta' EAA) as Ta2. pose proof (ty_conv _ _ _ _ _ Tb' EAA) as Tb2.
  pose proof (tyeq_id_c _ Hp _ _ _ _ _ _ _ EAA Eaa Ebb) as EId.
  pose proof (ty_conv _ _ _ _ _ Te' EId) as Te2.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HA' HB' Td' Ta2 Tb2 Te2) as TR0.
  pose proof (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA EBB Eaa Ebb
                Eee) as ET.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ ET)) as TR.
  pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EAA EBB Edd Eaa Ebb Eee) as ELR.
  (* the target pack *)
  pose proof (c_typ_isty _ _ _ _ Hp TL) as HT.
  destruct (id_pack D _ (inst3 B3s (subst s' a) (subst s' b) (subst s' e)) _ Hp HT
              (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA EBs Esa Esb
                 Ese)) as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  pose proof (LRC_anti _ _ _ _ X) as AR.
  destruct (inv_idC _ _ _ _ XE _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE)) as [PO (XO & PEO)].
  pose proof (PE_tmeq1 _ _ _ _ PEO Hee) as Hee2. cbn [pTmEq idPackC] in Hee2.
  destruct Hee2 as (_ & _ & _ & wp & wq & Rp & Rq & [(x & y & -> & -> & Hxy) | (Np & Nq & Hnn)]).
  - (* canonical *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ HTE) Twp) as (Ex1 & Ex2).
    pose proof (Typing.eq_trans _ _ _ _ _ _ Ex1 (Typing.eq_sym _ _ _ _ _ Ex2)) as Esab.
    pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V Xa Ea0 Haa) as Vx.
    destruct (Vd D _ _ Hw Hp Vx) as [Qd (XQd & _ & HQd)].
    rewrite idj_reflinst, <- idj_inst3g in XQd. rewrite !subst_scons in HQd. fold B3 in XQd. fold d1 d1' in HQd.
    assert (Erse : tmeq D (trefl kA (subst s a)) (subst s e)
                     (tid kA (subst s A) (subst s a) (subst s a)) (kT (lvl kA))).
    { eapply Typing.eq_trans; [exact (cong_refl _ _ _ _ _ HA Ex1)|].
      eapply eq_conv; [apply Typing.eq_sym; exact Ewp|].
      apply (tyeq_id_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA)); [apply eq_refl'; exact Ta | apply Typing.eq_sym; exact Esab]. }
    pose proof (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA (tyeq_refl _ _ _ HB)
                  (eq_refl' _ _ _ _ Ta) Esab Erse) as ETd.
    pose proof (LRC_conv _ _ _ _ _ _ XQd X (LRC_pEq_complete _ _ _ _ XQd _ ETd)) as PQd.
    pose proof (PE_tmeq1 _ _ _ _ PQd HQd) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hmid) as [hm1 hm2].
    assert (ETx : tyeq D (inst3 B3 (subst s a) (subst s b) (trefl kA x)) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { apply (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA (tyeq_refl _ _ _ HB));
        [apply eq_refl'; exact Ta | apply eq_refl'; exact Tb |
         apply Typing.eq_sym; exact Ewp]. }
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
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ (proj2 (c_tyeq_isty _ _ _ _ Hp EId))) Twq2)
      as (Ey1 & Ey2).
    pose proof (Typing.eq_trans _ _ _ _ _ _ Ey1 (Typing.eq_sym _ _ _ _ _ Ey2)) as Es'ab.
    assert (ETy : tyeq D (inst3 B3' (subst s' a') (subst s' b') (trefl kA y)) (inst3 B3' (subst s' a') (subst s' b') (subst s' e')) kB).
    { apply (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA' (tyeq_refl _ _ _ HB'));
        [apply eq_refl'; exact Ta2 | apply eq_refl'; exact Tb2 |
         apply Typing.eq_sym; exact Ewq2]. }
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
    { apply (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA (tyeq_refl _ _ _ HB));
        [apply eq_refl'; exact Ta | apply eq_refl'; exact Tb |
         apply Typing.eq_sym; exact Ewp]. }
    assert (ETq : tyeq D (inst3 B3' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { eapply tyeq_trans; [| exact (tyeq_sym _ _ _ _ ET)].
      apply (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA' (tyeq_refl _ _ _ HB'));
        [apply eq_refl'; exact Ta2 | apply eq_refl'; exact Tb2 |
         apply Typing.eq_sym; exact Ewq2]. }
    pose proof (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HA HB Td Ta Tb Twp) ETp) as Hn1.
    pose proof (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HA' HB' Td' Ta2 Tb2 Twq2) ETq) as Hn2.
    assert (Enn : tmeq D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) wp)
                    (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { eapply eq_conv; [| exact ETp]. apply cong_J; try assumption.
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ewp | eapply Typing.eq_trans; [exact Eee | exact Ewq]]. }
    pose proof (VTyEqC_K _ _ _ _ _ _ _ VB HJ HpJ W3) as KB.
    assert (Hnf : neNfC2 D (tJ kA kB (subst s A) B3 d1 (subst s a) (subst s b) wp)
                    (tJ kA kB (subst s' A') B3' d1' (subst s' a') (subst s' b') wq) (inst3 B3 (subst s a) (subst s b) (subst s e)) kB).
    { intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Haa w) as (va & Hva1 & Hva2).
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Hbb w) as (vb & Hvb1 & Hvb2).
      pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HA w) w) as w1.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xd Hdd w1) as (vd & Hvd1 & Hvd2). rewrite ren_reflinst in Hvd1, Hvd2.
      destruct (KB _ _ (wren_Jctx _ _ _ _ _ (proj1 renaming _ HJ) w)) as (vB & HB1E & HB2E0).
      pose proof (ren_tyeq _ _ _ _ _ _ EAA w) as EAAr.
      pose proof (nfT_Jctx _ _ _ _ _ _ _ HpE HB2E0 (ren_isty _ _ _ _ _ HA' w) (tyeq_sym _ _ _ _ EAAr)) as HB2E.
      pose proof (ren_tyeq _ _ _ _ _ _ ERB w1) as ERBr. rewrite !ren_reflinst in ERBr.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ (nfC_conv _ _ _ _ _ _ Hvd2 (hp_var _ _ _ HpE) ERBr) HpE
                    (ren_isty _ _ _ _ _ HA' w) (tyeq_sym _ _ _ _ EAAr)) as Hvd2'.
      pose proof (ren_tyeq _ _ _ _ _ _ ETp w) as ETpr. pose proof (ren_tyeq _ _ _ _ _ _ ETq w) as ETqr.
      rewrite !ren_inst3 in ETpr, ETqr.
      rewrite ren_inst3. cbn [ren].
      apply (neOut_20 _ _ _ (tJ kA kB tstar vB vd va vb vn)).
      - eapply neOut_conv; [| exact ETpr].
        apply id_out_J; [exact HpE | exact Ho | | exact HB1E | exact Hvd1 | exact Hva1 | exact Hvb1].
        pose proof (ren_typ _ _ _ _ _ _ Twp w) as H. cbn [ren] in H. exact H.
      - eapply neOut_conv; [| exact ETqr].
        apply id_out_J; [exact HpE | | | exact HB2E | exact Hvd2' | exact (nfC_conv _ _ _ _ _ _ Hva2 HpE EAAr) |
                         exact (nfC_conv _ _ _ _ _ _ Hvb2 HpE EAAr)].
        + pose proof (ren_tyeq _ _ _ _ _ _ EId w) as H. cbn [ren] in H. exact (neOut_conv _ _ _ _ _ _ Ho' H).
        + pose proof (ren_typ _ _ _ _ _ _ Twq2 w) as H. cbn [ren] in H. exact H. }
    pose proof (LRC_reflect_eq _ _ _ _ X _ _ Hn1 Hn2 (idj_ne_J _ _ _ _ _ _ _ _ Np) (idj_ne_J _ _ _ _ _ _ _ _ Nq) Enn Hnf) as Hmid.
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

Lemma f_JC G A B d a b e kA kB : isty G A kA -> isty (Jctx G A kA) B kB -> VTyC (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> VTmC G a A kA -> VTmC G b A kA ->
  VTmC G e (tid kA A a b) (kT (lvl kA)) -> VTmC G (tJ kA kB A B d a b e) (inst3 B a b e) kB.
Proof. intros HA HB VB. apply f_cong_JC; [apply tyeq_refl; exact HA | apply tyeq_refl; exact HB | exact VB]. Qed.

Lemma f_J_beta_reflC G A B d a b x kA kB : isty G A kA -> isty (Jctx G A kA) B kB -> VTyC (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> VTmC G a A kA -> VTmC G b A kA ->
  VTmC G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeq G a b A kA ->
  VTmEqC G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB.
Proof.
  intros HA0 HB0 VB Vd Va Vb Vx Eab.
  pose proof (f_JC _ _ _ _ _ _ _ _ _ HA0 HB0 VB Vd Va Vb Vx) as VJ.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vd Va) as Vred. rewrite idj_inst1_reflinst in Vred.
  vstartC.
  destruct (VJ D s s' Hw Hp V) as [Q (X & EQ & _)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (Vred D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  pose proof (VSubC_refl_l _ _ _ _ V) as Vl.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA0 V)) as HA.
  destruct (id_up3 _ _ _ _ _ _ (isty_wf _ _ _ HB0) Hw Hp V) as [HJ W3].
  pose proof (proj1 (subst_isty_c _ _ _ HJ (id_hp_Jctx _ _ _ Hp) _ _ _ HB0 W3)) as HB.
  pose proof (VSubC_up _ _ _ _ _ _ HA0 Hw Hp V) as W1.
  pose proof (wf_extC _ _ _ _ _ _ HA0 Hw Hp V) as Hw1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vd Hw1 (hp_var _ _ _ Hp) W1) as Td.
  rewrite subst_reflinst in Td.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp V) as Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx Hw Hp V) as Tx. cbn [subst] in Tx.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VJ Hw Hp V) as TJ.
  pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Eab Vl) as Esab.
  destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Tx)) Tx) as (Ex1 & _).
  rewrite !subst_inst3 in X, TJ. rewrite subst_inst3 in X1. cbn [subst] in X, X1, TJ |- *.
  rewrite !subst_inst1 in H1 |- *.
  pose proof (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA (tyeq_refl _ _ _ HB) (eq_refl' _ _ _ _ Ta) Esab
                (cong_refl _ _ _ _ _ HA Ex1)) as ET1.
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

Lemma f_J_betaC G A B d a kA kB : isty G A kA -> isty (Jctx G A kA) B kB -> VTyC (Jctx G A kA) B kB ->
  VTmC (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> VTmC G a A kA ->
  VTmEqC G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Proof.
  intros HA HB VB Vd Ta Va.
  exact (f_J_beta_reflC _ _ _ _ _ _ _ _ _ HA HB VB Vd Va Va (f_reflC _ _ _ _ Va) (eq_refl' _ _ _ _ Ta)).
Qed.
