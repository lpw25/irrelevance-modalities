(** * Layer C, fundamental lemma: identity types, [J] and [H]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund10 NFundId NFundH NFundMain NEInv ShapeTransparency Presup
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

(** ** [H]: helpers *)

Lemma id_Hctx_subst D s A k a :
  evar (subst (ups s) (HidE k A a)) (kT (lvl k)) :: ecrisp (subst s A) k :: D = Hctx D (subst s A) k (subst s a).
Proof. rewrite Hctx_HidE, subst_HidE_ups. reflexivity. Qed.

Lemma id_up2 G A k a D s s' : wf (Hctx G A k a) -> wf D -> haspred D -> VSubC D s s' G ->
  wf (Hctx D (subst s A) k (subst s a)) /\
  VSubC (Hctx D (subst s A) k (subst s a)) (ups_n 2 s) (ups_n 2 s') (Hctx G A k a).
Proof.
  intros HH Hw Hp V. rewrite (Hctx_HidE G) in HH |- *.
  destruct (wf_inv_var _ _ _ HH) as [HH1 HI]. destruct (wf_inv_crisp _ _ _ HH1) as [HG HA].
  pose proof (VSubC_cup _ _ _ _ _ _ HA Hw Hp V) as V1.
  pose proof (wf_cextC _ _ _ _ _ _ HA Hw Hp V) as Hw1. pose proof (hp_crisp (subst s A) k _ Hp) as Hp1.
  pose proof (VSubC_up _ _ _ _ _ _ HI Hw1 Hp1 V1) as V2.
  pose proof (wf_extC _ _ _ _ _ _ HI Hw1 Hp1 V1) as Hw2.
  rewrite id_Hctx_subst in V2, Hw2. split; [exact Hw2 | exact V2].
Qed.

Lemma id_hp_Hctx G A k a : haspred G -> haspred (Hctx G A k a).
Proof. intros H. unfold Hctx. apply hp_var, hp_crisp, H. Qed.

(** At a [¶]-world, the endpoints of a path between boxed endpoints are equal. *)
Lemma id_box_endpoints D A a b x k : haspred D -> typ D a A k -> typ D b A k ->
  tmeq D (tfint (tbox a)) x (tflat k (topen k A)) k -> tmeq D (tfint (tbox b)) x (tflat k (topen k A)) k ->
  tmeq D a b A k.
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
  eapply Typing.eq_trans; [apply Typing.eq_sym; exact (Ec _ Ta)|].
  eapply Typing.eq_trans; [exact (eq_conv _ _ _ _ _ _ Ea EFO)|].
  eapply Typing.eq_trans; [apply Typing.eq_sym; exact (eq_conv _ _ _ _ _ _ Eb EFO) | exact (Ec _ Tb)].
Qed.

(** The normal form of a neutral [H]. *)
Lemma id_out_H E k kC A C d a b n vn vC vd va vb : haspred E ->
  neOut E n vn (Hid k A a b) (kT (lvl k)) -> typ E n (Hid k A a b) (kT (lvl k)) ->
  nfT (Hctx E A k a) C kC vC -> nfC E d (inst2 C a (trefl k (tfint (tbox a)))) kC vd ->
  nfC (elock Mflat :: E) a A k va -> nfC (elock Mflat :: E) b A k vb ->
  neOut E (tH k kC A C d a b n) (tH k kC tstar vC vd va vb vn) (inst2 C b n) kC.
Proof.
  intros Hp Ho Tn HC Hd Ha Hb. destruct Ho as (T & kn & Hn & Hs & Hc).
  pose proof (nfC_typ _ _ _ _ _ Ha) as Ta. pose proof (nfC_typ _ _ _ _ _ Hb) as Tb.
  pose proof (nfC_typ _ _ _ _ _ Hd) as Td.
  pose proof (c_typ_isty _ _ _ _ (hp_lock Mflat _ Hp) Ta) as HA.
  pose proof (nfT_isty _ _ _ _ HC) as HCi.
  pose proof (ty_H _ _ _ _ _ _ _ _ _ HA Ta Tb HCi Td Tn) as TH.
  exists (inst2 C b n), kC. split; [|split; [apply samecls_refl|]].
  - eapply nfneC_H; eassumption.
  - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_refl. exact (c_typ_isty _ _ _ _ Hp TH).
Qed.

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

(** ** [H] *)

Lemma f_cong_HC G A A' C C' d d' a a' b b' e e' k kC :
  tyeq (elock Mflat :: G) A A' k -> tmeq (elock Mflat :: G) a a' A k ->
  tyeq (Hctx G A k a) C C' kC -> VTyEqC (Hctx G A k a) C C' kC ->
  VTmEqC G d d' (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTmEqC (elock Mflat :: G) a a' A k -> VTmEqC (elock Mflat :: G) b b' A k ->
  VTmEqC G e e' (Hid k A a b) (kT (lvl k)) ->
  VTmEqC G (tH k kC A C d a b e) (tH k kC A' C' d' a' b' e') (inst2 C b e) kC.
Proof.
  intros EA0 _ EC0 VC Vd Va Vb Ve.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Va) as Va0. pose proof (VTmEqC_refl_l _ _ _ _ _ Vb) as Vb0.
  pose proof (VTmEqC_refl_l _ _ _ _ _ Ve) as Ve0.
  pose proof (tyeq_wf _ _ _ _ EC0) as HH0.
  vstartC. rewrite !idh_inst2, <- !idh_inst2g. cbn [subst].
  set (C2 := subst (ups_n 2 s) C). set (C2' := subst (ups_n 2 s') C'). set (C2s := subst (ups_n 2 s') C).
  pose proof (VSubC_lock Mflat _ _ _ _ V) as Vf.
  (* the domain and the endpoints *)
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA0 Vf) as EAA.
  destruct (c_tyeq_isty _ _ _ _ Hp EAA) as [HA HA'].
  destruct (Va D s s' Hw Hp Vf) as [Pa (Xa & Ea0 & Haa)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp Vf Xa) as Hbb.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va0 Hw Hp Vf Xa) as Hsa.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb0 Hw Hp Vf Xa) as Hsb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Haa) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Haa) as Ta'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Hbb) as Tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Hbb) as Tb'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Haa) as Eaa. pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hbb) as Ebb.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Hsb) as Esb.
  pose proof (isty_flat_in _ _ _ Hp HA) as HAf. pose proof (isty_flat_in _ _ _ Hp HA') as HAf'.
  pose proof (tyeq_flat_in _ _ _ _ Hp EAA) as EAAf.
  pose proof (typ_flat_in _ _ _ _ Hp Ta) as Taf. pose proof (typ_flat_in _ _ _ _ Hp Ta') as Taf'.
  pose proof (typ_flat_in _ _ _ _ Hp Tb) as Tbf. pose proof (typ_flat_in _ _ _ _ Hp Tb') as Tbf'.
  pose proof (tmeq_flat_in _ _ _ _ _ Hp Eaa) as Eaaf. pose proof (tmeq_flat_in _ _ _ _ _ Hp Ebb) as Ebbf.
  pose proof (tmeq_flat_in _ _ _ _ _ Hp Esb) as Esbf.
  pose proof (ty_conv _ _ _ _ _ Ta' EAA) as Ta2. pose proof (ty_conv _ _ _ _ _ Tb' EAA) as Tb2.
  pose proof (typ_flat_in _ _ _ _ Hp Ta2) as Taf2. pose proof (typ_flat_in _ _ _ _ Hp Tb2) as Tbf2.
  (* the path *)
  destruct (Ve D s s' Hw Hp V) as [PE (XE & _ & Hee)]. unfold Hid in XE, Hee. cbn [subst] in XE, Hee.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Ve0 Hw Hp V XE) as Hse.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE Hee) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE Hee) as Te'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hee) as Eee. pose proof (LRC_pTmEq _ _ _ _ _ _ XE Hse) as Ese.
  destruct (LRC_wf _ _ _ _ XE) as (_ & _ & HTE).
  pose proof (Hid_tyeq _ _ _ _ _ _ _ _ HAf HAf' EAAf Eaaf Ebbf) as EIdH.
  (* the motive *)
  destruct (id_up2 _ _ _ _ _ _ _ HH0 Hw Hp V) as [HH W2].
  pose proof (id_hp_Hctx D (subst s A) k (subst s a) Hp) as HpH.
  pose proof (subst_tyeq_c _ _ _ HH HpH _ _ _ _ EC0 W2) as ECC. fold C2 C2' in ECC.
  pose proof (subst_tyeq_c _ _ _ HH HpH _ _ _ _ (tyeq_l _ _ _ _ EC0) W2) as ECs. fold C2 C2s in ECs.
  destruct (c_tyeq_isty _ _ _ _ HpH ECC) as [HC HC'].
  pose proof (proj2 (c_tyeq_isty _ _ _ _ HpH ECs)) as HCs.
  pose proof (renc_isty _ _ _ _ _ HC' (Hctx_conv_wrenc _ _ _ _ _ _ HAf HAf' (tyeq_sym _ _ _ _ EAAf) Taf Taf'
                (Typing.eq_sym _ _ _ _ _ Eaaf))) as HC''.
  rewrite ren_upr2_id in HC''.
  (* the base case *)
  destruct (Vd D s s' Hw Hp V) as [Pd (Xd & _ & Hdd)].
  rewrite idh_inst2, <- idh_inst2g in Xd. cbn [subst] in Xd. fold C2 in Xd.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xd Hdd) as Td. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xd Hdd) as Td'0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xd Hdd) as Edd.
  pose proof (instH_base_cong _ _ _ _ _ _ _ _ HAf Taf Eaaf HC' ECC) as ERB.
  pose proof (ty_conv _ _ _ _ _ Td'0 ERB) as Td'.
  (* typing of both sides *)
  pose proof (ty_H _ _ _ _ _ _ _ _ _ HAf Taf Tbf HC Td Te) as TL.
  pose proof (rhs_cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ EAAf HAf HAf' ECC HC HC' Td'0 Taf Taf' Eaaf Tbf Tbf' Ebbf
                Te Te' Eee) as TR.
  pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HC' ECC Ebbf Eee) as ET.
  pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EAAf ECC Edd Eaaf Ebbf Eee) as ELR.
  (* the target pack *)
  pose proof (c_typ_isty _ _ _ _ Hp TL) as HT.
  destruct (id_pack D _ (inst2 C2s (subst s' b) (subst s' e)) _ Hp HT
              (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HCs ECs Esbf Ese)) as [Q (X & EQ)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  pose proof (LRC_anti _ _ _ _ X) as AR.
  assert (HO : isty (elock Mflat :: D) (topen k (subst s A)) k) by exact (isty_flat_in _ _ _ Hp (idj_open_ty _ _ _ Hp HA)).
  assert (HFO : isty D (tflat k (topen k (subst s A))) k) by (apply decode, ty_flatform, isty_code, HO).
  destruct (inv_idC _ _ _ _ XE _ _ _ _ (id_notP_T _) (redTy_refl _ _ _ HTE)) as [PO (XO & PEO)].
  pose proof (PE_tmeq1 _ _ _ _ PEO Hee) as Hee2. cbn [pTmEq idPackC] in Hee2.
  destruct Hee2 as (_ & _ & _ & wp & wq & Rp & Rq & [(x & y & -> & -> & Hxy) | (Np & Nq & Hnn)]).
  - (* canonical *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ HTE) Twp) as (Ex1 & Ex2).
    pose proof (id_box_endpoints _ _ _ _ _ _ Hp Ta Tb Ex1 Ex2) as Esab.
    pose proof (tmeq_flat_in _ _ _ _ _ Hp Esab) as Esabf.
    assert (Erse : tmeq D (trefl k (tfint (tbox (subst s a)))) (subst s e) (Hid k (subst s A) (subst s a) (subst s a))
                     (kT (lvl k))).
    { eapply Typing.eq_trans; [exact (cong_refl _ _ _ _ _ HFO Ex1)|].
      eapply eq_conv; [apply Typing.eq_sym; exact Ewp|].
      exact (proj2 (Hid_ok _ _ _ HAf) _ _ _ _ (eq_refl' _ _ _ _ Taf) (Typing.eq_sym _ _ _ _ _ Esabf)). }
    pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HC (tyeq_refl _ _ _ HC) Esabf Erse) as ETd.
    pose proof (LRC_conv _ _ _ _ _ _ Xd X (LRC_pEq_complete _ _ _ _ Xd _ ETd)) as PQd.
    pose proof (PE_tmeq1 _ _ _ _ PQd Hdd) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hmid) as [hm1 hm2].
    pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HC (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tbf)
                  (Typing.eq_sym _ _ _ _ _ Ewp)) as ETx.
    assert (redL : redTmC D (tH k kC (subst s A) C2 (subst s d) (subst s a) (subst s b) (subst s e)) (subst s d)
                     (inst2 C2 (subst s b) (subst s e)) kC).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idh_reds_H; exact Sp | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TL.
      - exact (LRC_pTm _ _ _ _ _ X hm1).
      - eapply Typing.eq_trans.
        + exact (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HAf) (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Td)
                   (eq_refl' _ _ _ _ Taf) (eq_refl' _ _ _ _ Tbf) Ewp).
        + eapply eq_conv; [exact (H_beta _ _ _ _ _ _ _ _ _ HAf Taf Tbf HC Td Twp Esabf) | exact ETx]. }
    pose proof (ty_conv _ _ _ _ _ Twq EIdH) as Twq2. pose proof (eq_conv _ _ _ _ _ _ Ewq EIdH) as Ewq2.
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ (proj2 (c_tyeq_isty _ _ _ _ Hp EIdH))) Twq2)
      as (Ey1 & Ey2).
    pose proof (tmeq_flat_in _ _ _ _ _ Hp (id_box_endpoints _ _ _ _ _ _ Hp Ta2 Tb2 Ey1 Ey2)) as Es'abf.
    pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf' Taf2 HC'' (tyeq_refl _ _ _ HC'') (eq_refl' _ _ _ _ Tbf2)
                  (Typing.eq_sym _ _ _ _ _ Ewq2)) as ETy.
    assert (redR : redTmC D (tH k kC (subst s' A') C2' (subst s' d') (subst s' a') (subst s' b') (subst s' e'))
                     (subst s' d') (inst2 C2 (subst s b) (subst s e)) kC).
    { unfold redTmC. id_splits.
      - eapply reds_trans; [apply idh_reds_H; exact Sq | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
      - exact TR.
      - exact (LRC_pTm _ _ _ _ _ X hm2).
      - eapply eq_conv; [| exact (tyeq_sym _ _ _ _ ET)]. eapply Typing.eq_trans.
        + exact (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HAf') (tyeq_refl _ _ _ HC'') (eq_refl' _ _ _ _ Td')
                   (eq_refl' _ _ _ _ Taf2) (eq_refl' _ _ _ _ Tbf2) Ewq2).
        + eapply eq_conv; [exact (H_beta _ _ _ _ _ _ _ _ _ HAf' Taf2 Tbf2 HC'' Td' Twq2 Es'abf) | exact ETy]. }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ X H1 (LRC_tmtrans _ _ _ _ _ _ _ X Hmid (LRC_tmsym _ _ _ _ _ _ X H2))).
  - (* neutral *)
    destruct Rp as (Sp & _ & Twp & Ewp). destruct Rq as (Sq & _ & Twq & Ewq).
    pose proof (ty_conv _ _ _ _ _ Twq EIdH) as Twq2. pose proof (eq_conv _ _ _ _ _ _ Ewq EIdH) as Ewq2.
    pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HC (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tbf)
                  (Typing.eq_sym _ _ _ _ _ Ewp)) as ETp.
    assert (ETq : tyeq D (inst2 C2' (subst s' b') wq) (inst2 C2 (subst s b) (subst s e)) kC).
    { eapply tyeq_trans; [| exact (tyeq_sym _ _ _ _ ET)].
      exact (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf' Taf2 HC'' (tyeq_refl _ _ _ HC'') (eq_refl' _ _ _ _ Tbf2)
               (Typing.eq_sym _ _ _ _ _ Ewq2)). }
    pose proof (ty_conv _ _ _ _ _ (ty_H _ _ _ _ _ _ _ _ _ HAf Taf Tbf HC Td Twp) ETp) as Hn1.
    pose proof (ty_conv _ _ _ _ _ (ty_H _ _ _ _ _ _ _ _ _ HAf' Taf2 Tbf2 HC'' Td' Twq2) ETq) as Hn2.
    assert (Enn : tmeq D (tH k kC (subst s A) C2 (subst s d) (subst s a) (subst s b) wp)
                    (tH k kC (subst s' A') C2' (subst s' d') (subst s' a') (subst s' b') wq)
                    (inst2 C2 (subst s b) (subst s e)) kC).
    { eapply eq_conv; [| exact ETp]. apply cong_H; try assumption.
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ewp | eapply Typing.eq_trans; [exact Eee | exact Ewq]]. }
    pose proof (VTyEqC_K _ _ _ _ _ _ _ VC HH HpH W2) as KC.
    assert (Hnf : neNfC2 D (tH k kC (subst s A) C2 (subst s d) (subst s a) (subst s b) wp)
                    (tH k kC (subst s' A') C2' (subst s' d') (subst s' a') (subst s' b') wq)
                    (inst2 C2 (subst s b) (subst s e)) kC).
    { intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
      pose proof (wren_comp _ _ _ _ _ (wren_flat_in_phase _ HwE HpE) w) as wf'.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Haa wf') as (va & Hva1 & Hva2).
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xa Hbb wf') as (vb & Hvb1 & Hvb2).
      destruct (id_esc_wk _ _ _ _ _ _ _ _ Xd Hdd w) as (vd & Hvd1 & Hvd2). rewrite ren_inst2 in Hvd1, Hvd2.
      cbn [ren] in Hvd1, Hvd2.
      destruct (KC _ _ (wren_Hctx _ _ _ _ _ _ (proj1 renaming _ HH) w)) as (vC & HC1E & HC2E0).
      pose proof (nfT_Hctx _ _ _ _ _ _ _ _ _ HpE HC2E0 (ren_isty _ _ _ _ _ HA' wf')
                    (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EAA) wf') (ren_typ _ _ _ _ _ _ Ta2 wf')
                    (ren_tmeq _ _ _ _ _ _ _ (eq_conv _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Eaa) EAA) wf')) as HC2E.
      pose proof (ren_tyeq _ _ _ _ _ _ ERB w) as ERBr. rewrite !ren_inst2 in ERBr. cbn [ren] in ERBr.
      pose proof (nfC_conv _ _ _ _ _ _ Hvd2 HpE ERBr) as Hvd2'.
      pose proof (ren_tyeq _ _ _ _ _ _ ETp w) as ETpr. pose proof (ren_tyeq _ _ _ _ _ _ ETq w) as ETqr.
      rewrite !ren_inst2 in ETpr, ETqr.
      pose proof (ren_tyeq _ _ _ _ _ _ EAA wf') as EAAr.
      rewrite ren_inst2. cbn [ren].
      apply (neOut_20 _ _ _ (tH k kC tstar vC vd va vb vn)).
      - eapply neOut_conv; [| exact ETpr].
        apply id_out_H; [exact HpE | exact Ho | | exact HC1E | exact Hvd1 | exact Hva1 | exact Hvb1].
        pose proof (ren_typ _ _ _ _ _ _ Twp w) as H. cbn [ren] in H. exact H.
      - eapply neOut_conv; [| exact ETqr].
        apply id_out_H; [exact HpE | | | exact HC2E | exact Hvd2' | exact (nfC_conv _ _ _ _ _ _ Hva2 (hp_lock _ _ HpE) EAAr) |
                         exact (nfC_conv _ _ _ _ _ _ Hvb2 (hp_lock _ _ HpE) EAAr)].
        + pose proof (ren_tyeq _ _ _ _ _ _ EIdH w) as H. unfold Hid in H. cbn [ren] in H. exact (neOut_conv _ _ _ _ _ _ Ho' H).
        + pose proof (ren_typ _ _ _ _ _ _ Twq2 w) as H. unfold Hid in H. cbn [ren] in H. exact H. }
    pose proof (LRC_reflect_eq _ _ _ _ X _ _ Hn1 Hn2 (idh_ne_H _ _ _ _ _ _ _ _ Np) (idh_ne_H _ _ _ _ _ _ _ _ Nq) Enn Hnf) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ Hmid) as [hm1 hm2].
    assert (redL : redTmC D (tH k kC (subst s A) C2 (subst s d) (subst s a) (subst s b) (subst s e))
                     (tH k kC (subst s A) C2 (subst s d) (subst s a) (subst s b) wp) (inst2 C2 (subst s b) (subst s e)) kC).
    { unfold redTmC. id_splits; [apply idh_reds_H; exact Sp | exact TL | exact Hn1 |].
      exact (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HAf) (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Td)
               (eq_refl' _ _ _ _ Taf) (eq_refl' _ _ _ _ Tbf) Ewp). }
    assert (redR : redTmC D (tH k kC (subst s' A') C2' (subst s' d') (subst s' a') (subst s' b') (subst s' e'))
                     (tH k kC (subst s' A') C2' (subst s' d') (subst s' a') (subst s' b') wq) (inst2 C2 (subst s b) (subst s e)) kC).
    { unfold redTmC. id_splits; [apply idh_reds_H; exact Sq | exact TR | exact Hn2 |].
      eapply eq_conv; [| exact (tyeq_sym _ _ _ _ ET)].
      exact (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HAf') (tyeq_refl _ _ _ HC'') (eq_refl' _ _ _ _ Td')
               (eq_refl' _ _ _ _ Taf2) (eq_refl' _ _ _ _ Tbf2) Ewq2). }
    destruct (AR _ _ redL hm1) as [_ H1]. destruct (AR _ _ redR hm2) as [_ H2].
    exact (LRC_tmtrans _ _ _ _ _ _ _ X H1 (LRC_tmtrans _ _ _ _ _ _ _ X Hmid (LRC_tmsym _ _ _ _ _ _ X H2))).
Qed.

Lemma f_HC G A C d a b e k kC : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k ->
  isty (Hctx G A k a) C kC -> VTyC (Hctx G A k a) C kC ->
  VTmC G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k ->
  VTmC G e (Hid k A a b) (kT (lvl k)) -> VTmC G (tH k kC A C d a b e) (inst2 C b e) kC.
Proof.
  intros HA Ta HC VC. apply f_cong_HC; [apply tyeq_refl; exact HA | apply eq_refl'; exact Ta
                                      | apply tyeq_refl; exact HC | exact VC].
Qed.

Lemma f_H_betaC G A C d a b x k kC : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k ->
  isty (Hctx G A k a) C kC -> VTyC (Hctx G A k a) C kC ->
  VTmC G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTmC (elock Mflat :: G) a A k -> VTmC (elock Mflat :: G) b A k ->
  VTmC G (trefl k x) (Hid k A a b) (kT (lvl k)) -> tmeq (elock Mflat :: G) a b A k ->
  VTmEqC G (tH k kC A C d a b (trefl k x)) d (inst2 C b (trefl k x)) kC.
Proof.
  intros HA0 Ta0 HC0 VC Vd Va Vb Vx Eab.
  pose proof (f_HC _ _ _ _ _ _ _ _ _ HA0 Ta0 HC0 VC Vd Va Vb Vx) as VH.
  vstartC.
  destruct (VH D s s' Hw Hp V) as [Q (X & EQ & _)].
  exists Q. split; [exact X|]. split; [exact EQ|].
  destruct (Vd D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  pose proof (VSubC_lock Mflat _ _ _ _ V) as Vf.
  pose proof (VSubC_lock Mflat _ _ _ _ (VSubC_refl_l _ _ _ _ V)) as Vl.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA0 Vf)) as HA. pose proof (isty_flat_in _ _ _ Hp HA) as HAf.
  destruct (id_up2 _ _ _ _ _ _ _ (isty_wf _ _ _ HC0) Hw Hp V) as [HH W2].
  pose proof (proj1 (subst_isty_c _ _ _ HH (id_hp_Hctx _ _ _ _ Hp) _ _ _ HC0 W2)) as HC.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vd Hw Hp V) as Td.
  rewrite idh_inst2, <- idh_inst2g in Td. cbn [subst] in Td.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp Vf) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp Vf) as Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vx Hw Hp V) as Tx. unfold Hid in Tx. cbn [subst] in Tx.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ VH Hw Hp V) as TH.
  pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Eab Vl) as Esab.
  pose proof (tmeq_flat_in _ _ _ _ _ Hp Esab) as Esabf.
  pose proof (typ_flat_in _ _ _ _ Hp Ta) as Taf. pose proof (typ_flat_in _ _ _ _ Hp Tb) as Tbf.
  destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp (id_notP_T _) (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Tx)) Tx) as (Ex1 & _).
  assert (HO : isty (elock Mflat :: D) (topen k (subst s A)) k) by exact (isty_flat_in _ _ _ Hp (idj_open_ty _ _ _ Hp HA)).
  assert (HFO : isty D (tflat k (topen k (subst s A))) k) by (apply decode, ty_flatform, isty_code, HO).
  rewrite idh_inst2, <- idh_inst2g in X, X1, TH. cbn [subst] in X, X1, TH |- *.
  pose proof (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HAf Taf HC (tyeq_refl _ _ _ HC) Esabf
                (cong_refl _ _ _ _ _ HFO Ex1)) as ET1.
  pose proof (LRC_conv _ _ _ _ _ _ X1 X (LRC_pEq_complete _ _ _ _ X1 _ ET1)) as PQ.
  pose proof (PE_tmeq1 _ _ _ _ PQ H1) as H1'.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H1') as [h1 _].
  assert (red : redTmC D (tH k kC (subst s A) (subst (ups_n 2 s) C) (subst s d) (subst s a) (subst s b) (trefl k (subst s x)))
                  (subst s d) (inst2 (subst (ups_n 2 s) C) (subst s b) (trefl k (subst s x))) kC).
  { unfold redTmC. id_splits; [eapply reds_step; [apply r_Hbeta | apply reds_refl] | exact TH | exact (LRC_pTm _ _ _ _ _ X h1) |].
    exact (H_beta _ _ _ _ _ _ _ _ _ HAf Taf Tbf HC Td Tx Esabf). }
  destruct (LRC_anti _ _ _ _ X _ _ red h1) as [_ H2].
  exact (LRC_tmtrans _ _ _ _ _ _ _ X H2 H1').
Qed.
