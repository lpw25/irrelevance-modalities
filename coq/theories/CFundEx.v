(** * Phase c, fundamental lemma: the indexed join [∃].

    The type is a binder like [∀], erased at phase e to its family at the
    error point. At phase c a pack [pack a t] reduces to [t] and [unpack]
    to its body at the error point; the body premise moves the body
    between witnesses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFundMain MLReProps MLReWk MComplete NNfE NNfERen NNfESound
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundSort CFundFall CFundSig ShapeTransparency CFundST CFundSum CFundId CFundCoe.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Generic helpers *)

Lemma ex_notP kA k : {notP (kpi kA k)} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

Lemma ex_exirr kA k : notP (kpi kA k) -> exirr phc k = false.
Proof. destruct k; cbn; intros H; [reflexivity | reflexivity | destruct H]. Qed.

Lemma ex_isty D kA k A B : haspred D Pc -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) k -> isty D (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc. unfold cst_ctx in Hc.
  exact (isty_exists_c _ Hp _ _ _ _ HA HB (tyeq_phase_unsharp _ _ _ _ _ Hc)).
Qed.

Lemma ex_tyeq D kA k A A' B B' : haspred D Pc -> wf D -> tyeq D A A' kA -> tyeq (evar A kA :: D) B B' k ->
  tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) k -> tyeq (cst_ctx D A' kA) (wk B') (ren (upr S) B') k ->
  tyeq D (texists kA k A B) (texists kA k A' B') (kpi kA k).
Proof.
  intros Hp Hw EA EB C1 C2. unfold cst_ctx in C1, C2.
  exact (tyeq_exists_cong_c _ Hp Hw _ _ _ _ _ _ EA EB
           (tyeq_bind_e [erestr Pc; evar (wk A) kA; evar A kA] D _ _ _ (tyeq_phase_unsharp _ _ _ _ _ C1))
           (tyeq_bind_e [erestr Pc; evar (wk A') kA; evar A' kA] D _ _ _ (tyeq_phase_unsharp _ _ _ _ _ C2))).
Qed.

Lemma ex_move D T T' k P Q t u : LRC D T k P -> LRC D T' k Q -> tyeq D T T' k -> pTmEq Q t u -> pTmEq P t u.
Proof. intros XP XQ E H. exact (PE_tmeq2 _ _ _ _ (LRC_conv _ _ _ _ _ _ XP XQ (LRC_pEq_complete _ _ _ _ XP _ E)) H). Qed.

(** ** The code of [∃] *)

Lemma ex_code_core G A A' B B' kA k : isty G A kA ->
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  tyeq (cst_ctx G A' kA) (wk B') (ren (upr S) B') k ->
  VTmEqC G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros HA VA VB Hc Hc'. vstartC. cbn [subst].
  pose proof (isty_sort _ kA Hw) as HUA.
  destruct (VA Hn D s s' Hw Hp V) as [PU (XU & _ & HAA)]. cbn [subst] in XU.
  pose proof (inv_UC _ _ _ _ XU _ (usort_notP _) (redTy_refl _ _ _ HUA)) as EU.
  destruct (PE_tmeq1 _ _ _ _ EU HAA) as (TA1 & TA2 & EAA & NA).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as Vup.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  destruct (VB (notPe_var' _ A kA Hn) _ _ _ Hw1 Hp1 Vup) as [PUB (XUB & _ & HBB)]. cbn [subst] in XUB.
  pose proof (inv_UC _ _ _ _ XUB _ (usort_notP _) (redTy_refl _ _ _ (isty_sort _ k Hw1))) as EUB.
  destruct (PE_tmeq1 _ _ _ _ EUB HBB) as (TB1 & TB2 & EBB & NB).
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  pose proof (tyeq_decode _ _ _ _ EAA) as EA.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as HA's.
  pose proof (cst_ctx_isty _ _ _ _ _ _ Hc') as HA'.
  assert (Vr : VSubEqC D s' s' G) by exact (VSubEqC_refl_r _ _ _ _ Hp V).
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp (VSubEqC_refl_l _ _ _ _ V)) as C1.
  pose proof (cst_at _ _ _ _ _ _ _ HA' Hc' Hw Hp Vr) as C2.
  unfold cst_ctx in C1, C2.
  set (K := kpi kA k).
  pose proof (isty_sort _ K Hw) as HUK.
  exists (uPackC D (tsort K) (usort K) K). split.
  { apply LRCU; [exact Hw | exact Hp | apply usort_notP | apply redTy_refl; exact HUK | apply kle_refl]. }
  split; [cbn; split; [apply tyeq_refl; exact HUK | apply redTy_refl; exact HUK]|].
  pose proof (ty_existsform _ _ _ _ _ TA1 TB1 C1) as T1.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ TB2 HA's (tyeq_sym _ _ _ _ EA)) as TB2'.
  pose proof (ty_existsform _ _ _ _ _ TA2 TB2' C2) as T2.
  cbn. split; [exact T1|]. split; [exact T2|].
  split; [exact (cong_exists _ _ _ _ _ _ _ EAA EBB C1 C2)|].
  intros D' r w'. pose proof (wren_hpc _ _ _ _ w' Hp) as HpD'. pose proof (wren_wf _ _ _ w') as HwD'.
  destruct (NA D' r w') as (vA & nA1 & nA2). cbn [ren] in nA1, nA2.
  pose proof (ren_isty _ _ _ _ _ HAs w') as HAr. pose proof (ren_isty _ _ _ _ _ HA's w') as HA'r.
  pose proof (wren_up_isty _ _ _ _ _ HAr w') as w1.
  destruct (NB _ _ w1) as (vB & nB1 & nB2). cbn [ren] in nB1, nB2.
  pose proof (nfC_ctx _ _ _ _ _ _ _ _ nB2 HpD' HA'r (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EA) w')) as nB2'.
  pose proof (isty_sort _ K HwD') as HUK'.
  exists (texists kA k vA vB). cbn [ren]. split.
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T1 w').
    + apply nfcC_exists; [apply kle_refl | exact nA1 | exact nB1 | exact (cst_ren _ _ _ _ _ _ _ w' HAs (tyeq_phase_unsharp _ _ _ _ _ C1))].
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T2 w').
    + apply nfcC_exists; [apply kle_refl | exact nA2 | exact nB2' | exact (cst_ren _ _ _ _ _ _ _ w' HA's (tyeq_phase_unsharp _ _ _ _ _ C2))].
Qed.

Lemma f_cong_existsC G A A' B B' kA k :
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
  tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  tyeq (cst_ctx G A' kA) (wk B') (ren (upr S) B') k ->
  VTmEqC G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB TB Hc Hc'. pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ TB))) as HA.
  exact (ex_code_core _ _ _ _ _ _ _ HA VA VB Hc Hc').
Qed.

Lemma f_existsformC G A B kA k :
  typ G A (tsort kA) (usort kA) -> VTmC G A (tsort kA) (usort kA) ->
  VTmC (evar A kA :: G) B (tsort k) (usort k) ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros TA VA VB Hc. exact (ex_code_core _ _ _ _ _ _ _ (decode _ _ _ TA) VA VB Hc Hc). Qed.

(** ** [∃] at a world *)

Lemma ex_w G A B kA k D s s' : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  ~ haspred G Pe -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (cst_ctx D (subst s A) kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k /\
  tyeq D (subst s (texists kA k A B)) (subst s' (texists kA k A B)) (kpi kA k).
Proof.
  intros HA HB Hc Hn Hw Hp V. destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [IA EA].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  destruct (HB (notPe_var' _ _ _ Hn) _ _ _ Hw1 (hp_var _ _ _ _ Hp) W) as [IB EB].
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp (VSubEqC_refl_l _ _ _ _ V)) as C1.
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp (VSubEqC_refl_r _ _ _ _ Hp V)) as C2.
  split; [exact IA|]. split; [exact IB|]. split; [exact C1|]. cbn [subst].
  exact (ex_tyeq _ _ _ _ _ _ _ Hp Hw EA EB C1 C2).
Qed.

(** A pack reduces to its second component. *)
Lemma pack_red D A B a t kA k : haspred D Pc -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) k -> typ D a A kA -> typ D t (inst1 B a) k ->
  redTmC D (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha Ht. unfold cst_ctx in Hc.
  split; [apply reds_one, r_pack_st; reflexivity|].
  split; [exact (ty_pack _ _ _ _ _ _ _ HA HB Hc Ha Ht)|].
  split; [exact (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) Ht)
                   (tyeq_sym _ _ _ _ (tyeq_st_exists _ _ _ _ _ _ Hp HA HB Hc Ha)))|].
  exact (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Ha Ht).
Qed.

Lemma pack_at G A B a a0 t kA k : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G a0 A kA -> VTmC G t (inst1 B a0) k ->
  RedAtC G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Va Va0 Vt Hn D s s' Hw Hp V.
  destruct (ex_w _ _ _ _ _ _ _ _ HA HB Hc Hn Hw Hp V) as (IA & IB & Cs & _).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va0 Hn Hw Hp V) as Ta0.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vt Hn Hw Hp V) as Tt. rewrite subst_inst1 in Tt.
  pose proof Cs as Csu. unfold cst_ctx in Csu.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Csu) Ta0 Ta) as E.
  cbn [subst]. exact (pack_red _ _ _ _ _ _ _ Hp IA IB Cs Ta (ty_conv _ _ _ _ _ Tt E)).
Qed.

(** Moving between [∃A.B] and [B[e/x]]. *)
Lemma ex_conv_to G A B e t u kA k : isty G A kA -> TyW (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k -> VTmC G e A kA ->
  VTmEqC G t u (inst1 B e) k -> VTmEqC G t u (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Ve Vt.
  apply (VTmEqC_conv_w _ _ _ _ _ _ _ (kpi kA k) Vt (kleq_kpi kA k) (kleq_refl' _) (kpi_ok kA k) (or_intror eq_refl)).
  intros Hn D s s' Hw Hp V. destruct (ex_w _ _ _ _ _ _ _ _ HA HB Hc Hn Hw Hp V) as (IA & IB & Cs & ET).
  split; [exact ET|]. unfold cst_ctx in Cs.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hn Hw Hp V) as Te.
  rewrite subst_inst1. cbn [subst]. exact (tyeq_st_exists _ _ _ _ _ _ Hp IA IB Cs Te).
Qed.

(** ** Packs *)

Lemma ex_pack_core G A B a a' t t' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G a' A kA -> VTmEqC G t t' (inst1 B a) k ->
  VTmEqC G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Va Va' Vt. pose proof (TyW_isty _ _ _ HB) as HBw.
  exact (VTmEqC_red2 _ _ _ _ _ _ _ (pack_at _ _ _ _ _ _ _ _ HA HBw Hc Va Va (VTmEqC_refl_l _ _ _ _ _ Vt))
           (pack_at _ _ _ _ _ _ _ _ HA HBw Hc Va' Va (VTmEqC_refl_r _ _ _ _ _ Vt))
           (ex_conv_to _ _ _ _ _ _ _ _ HA HBw Hc Va Vt)).
Qed.

Lemma f_cong_packC G A B a a' t t' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmEqC G a a' A kA -> VTmEqC G t t' (inst1 B a) k ->
  VTmEqC G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Va Vt.
  exact (ex_pack_core _ _ _ _ _ _ _ _ _ HA HB Hc (VTmEqC_refl_l _ _ _ _ _ Va) (VTmEqC_refl_r _ _ _ _ _ Va) Vt).
Qed.

Lemma f_packC G A B a t kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G t (inst1 B a) k -> VTmC G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof. intros HA HB Hc Va Vt. exact (f_cong_packC _ _ _ _ _ _ _ _ _ HA HB Hc Va Vt). Qed.

Lemma f_exists_irrC G A B a b t kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G b A kA -> VTmC G t (inst1 B a) k ->
  VTmEqC G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof. intros HA HB Hc Va Vb Vt. exact (ex_pack_core _ _ _ _ _ _ _ _ _ HA HB Hc Va Vb Vt). Qed.

(** [ST-Tm] for packs. *)
Lemma f_st_packC G A B a t kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G t (inst1 B a) k -> VTmC G t (texists kA k A B) (kpi kA k) ->
  VTmEqC G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Va Vt Vt'.
  exact (VTmEqC_red_l _ _ _ _ _ _ (pack_at _ _ _ _ _ _ _ _ HA (TyW_isty _ _ _ HB) Hc Va Va Vt) Vt').
Qed.


(** ** Substitution algebra for [unpack] *)

Lemma ex_sub_uprS t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr S) X) = subst (scons t (scons a1 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma ex_sub_uprS2 t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr (upr S)) X) = subst (scons t (scons a2 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma ex_sub_packI t a s kA k C : subst (scons t (scons a s)) (subst (packI kA k) C) = inst1 (subst (ups s) C) (tpack kA k a t).
Proof. rewrite <- subst_scons, subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma ex_sub_two s c a t : subst (scons t (scons a s)) c = inst2 (subst (ups (ups s)) c) a t.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; var_case. Qed.

Lemma ex_ren_uprS2_subst s t : ren (upr (upr S)) (subst (ups (ups s)) t) = subst (ups (ups (ups s))) (ren (upr (upr S)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

(** ** Substitutions under the binders of [unpack] *)

Lemma ex_up2 G A B kA k D s s' FA FB : isty G A kA -> isty (evar A kA :: G) B k ->
  wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D FA kA -> tyeq D FA (subst s A) kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) FB (subst (ups s) B) k ->
  VSubEqC (evar FB k :: evar FA kA :: D) (ups (ups s)) (ups (ups s')) (evar B k :: evar A kA :: G).
Proof.
  intros HA HB Hw Hp V HFA EA HFB EB.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HFA EA) as W1.
  assert (Hw1 : wf (evar FA kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  exact (fall_up' _ _ _ _ _ _ _ HB Hw1 Hp1 W1 HFB EB).
Qed.

Lemma ex_up3 G A B kA k D s s' FA FB : isty G A kA -> isty (evar A kA :: G) B k ->
  wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D FA kA -> tyeq D FA (subst s A) kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) FB (subst (ups s) B) k ->
  VSubEqC (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) (ups (ups (ups s))) (ups (ups (ups s')))
    (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros HA HB Hw Hp V HFA EA HFB EB.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HFA EA) as W1.
  assert (Hw1 : wf (evar FA kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HFA1.
  assert (EA1 : tyeq (evar FA kA :: D) (wk FA) (subst (ups s) (wk A)) kA)
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EA HFA)).
  pose proof (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HA HA) Hw1 Hp1 W1 HFA1 EA1) as W2.
  assert (Hw2 : wf (evar (wk FA) kA :: evar FA kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw2) Hp1) as Hp2.
  pose proof (isty_wk _ _ _ _ _ HFB HFA1) as HFB1.
  assert (EB1 : tyeq (evar (wk FA) kA :: evar FA kA :: D) (wk FB) (subst (ups (ups s)) (wk B)) k)
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EB HFA1)).
  exact (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HB (isty_wk _ _ _ _ _ HA HA)) Hw2 Hp2 W2 HFB1 EB1).
Qed.

(** The body premise at a world, over domains convertible to the substituted ones. *)
Lemma ex_body_at G A B C c kA k kC D s FA FB : ~ haspred G Pe -> isty G A kA -> isty (evar A kA :: G) B k ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  wf D -> haspred D Pc -> VSubEqC D s s G ->
  isty D FA kA -> tyeq D FA (subst s A) kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) FB (subst (ups s) B) k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (ups (ups s)) c)) (ren (upr (upr S)) (subst (ups (ups s)) c))
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros Hn HA HB Vb Hw Hp V HFA EA HFB EB.
  pose proof (ex_up3 _ _ _ _ _ _ _ _ _ _ HA HB Hw Hp V HFA EA HFB EB) as W3.
  assert (Hw1 : wf (evar FA kA :: D)) by (constructor; assumption).
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HFA1.
  assert (Hw2 : wf (evar (wk FA) kA :: evar FA kA :: D)) by (constructor; assumption).
  assert (Hw3 : wf (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D))
    by (constructor; [exact Hw2 | exact (isty_wk _ _ _ _ _ HFB HFA1)]).
  assert (Hp3 : haspred (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) Pc) by (repeat apply hp_var; exact Hp).
  assert (Hn3 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) Pe)
    by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', notPe_var', Hn).
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vb Hn3 Hw3 Hp3 (conj W3 Hp3)) as T.
  rewrite <- !ren_uprS_subst, <- ex_ren_uprS2_subst, subst_packI in T.
  apply tmeq_phase_sharp, eq_wkr. exact T.
Qed.

Lemma ex_errt_typ D X k : haspred D Pc -> wf D -> isty D X k -> typ D (texfalso k X tstar) X k.
Proof.
  intros Hp Hw HX. apply ty_exfalso; [| exact HX].
  apply prop_star_c; [exact Hp | apply decode, ty_emptyform; exact Hw].
Qed.

Lemma packI_tyeq_c D A B C C' kA k kC : haspred D Pc -> wf D -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: D) C C' kC ->
  tyeq (evar B k :: evar A kA :: D) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros Hp Hw HA HB Hc E. unfold cst_ctx in Hc.
  pose proof (packI_tyeq _ _ _ _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HA) (isty_bind_e [evar A kA] D _ _ HB)
     (tyeq_bind_e [erestr Pc; evar (wk A) kA; evar A kA] D _ _ _ (tyeq_phase_unsharp _ _ _ _ _ Hc))
     (tyeq_bind_e [evar (texists kA k A B) (kpi kA k)] D _ _ _ E)) as H.
  exact (c_tyeq_mid [evar B k; evar A kA] D _ _ _ I Hp (wf_var _ _ _ (wf_var _ _ _ Hw HA) HB) H).
Qed.

(** ** [unpack] reduces to its body at the error point *)

Lemma unpack_red D A B C c e kA k kC : haspred D Pc -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ (evar B k :: evar A kA :: D) c (subst (packI kA k) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ D e (texists kA k A B) (kpi kA k) ->
  reds phc (tunpack kA k kC A B C c e) (inst2 c (errt kA A) e) /\
  typ D (tunpack kA k kC A B C c e) (inst1 C e) kC /\
  tmeq D (tunpack kA k kC A B C c e) (inst2 c (errt kA A) e) (inst1 C e) kC.
Proof.
  intros Hp HA HB Hc HC Tc Bd Te. unfold cst_ctx in Hc.
  split; [apply reds_one, r_unpack_st; reflexivity|].
  split; [exact (ty_unpack _ _ _ _ _ _ _ _ _ HA HB Hc HC Tc Bd Te)|].
  exact (unpack_st _ _ _ _ _ _ _ _ _ Hp HA HB Hc HC Tc Bd Te).
Qed.

(** The body at the error point and a related scrutinee. *)
Lemma unpack_core G A A' B C c c' e e' kA k kC : isty G A kA -> tyeq G A A' kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  isty G (texists kA k A B) (kpi kA k) -> TyW (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTmEqC (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VTmEqC G e e' (texists kA k A B) (kpi kA k) ->
  VTmEqC G (inst2 c (errt kA A) e) (inst2 c' (errt kA A') e') (inst1 C e) kC.
Proof.
  intros HA EAA HB Hc HXG HCw Vc Ve. pose proof (TyW_isty _ _ _ HB) as HBw.
  vstartC.
  destruct (ex_w _ _ _ _ _ _ _ _ HA HBw Hc Hn Hw Hp V) as (IA & IB & Cs & _).
  pose proof Cs as Csu. unfold cst_ctx in Csu.
  (* the error point *)
  destruct (ex_errtC _ _ _ _ EAA Hn D s s' Hw Hp V) as [PA (XA & EA & Hea)].
  rewrite !subst_errtC in Hea.
  pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EA Hea) as V1.
  (* the scrutinee, at [B] of the error point *)
  destruct (HBw (notPe_var' _ _ _ Hn) D _ _ Hw Hp V1) as [IBe EBe].
  destruct (packability _ _ _ Hp IBe) as [PB XB].
  destruct (Ve Hn D s s' Hw Hp V) as [PE (XE & _ & HE)]. cbn [subst] in XE, HE.
  pose proof (errt_typ_c _ _ _ Hp IA) as Tea.
  pose proof (tyeq_st_exists _ _ _ _ _ _ Hp IA IB Csu Tea) as EX.
  rewrite <- subst_scons in EX.
  destruct (lift_pack _ _ _ _ _ XB (kleq_kpi kA k) (kpi_ok kA k)) as [PB' (XB' & IB')].
  pose proof (LRC_conv _ _ _ _ _ _ XE XB' (LRC_pEq_complete _ _ _ _ XE _ EX)) as PEB.
  assert (Hee : pTmEq PB (subst s e) (subst s' e')) by (apply IB'; exact (PE_tmeq1 _ _ _ _ PEB HE)).
  pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V1 XB (LRC_pEq_complete _ _ _ _ XB _ EBe) Hee) as V2.
  destruct (Vc (notPe_var' _ _ _ (notPe_var' _ _ _ Hn)) D _ _ Hw Hp V2) as [Q (Y & _ & HQ)].
  rewrite ex_sub_packI in Y. rewrite !ex_sub_two in HQ.
  (* the target *)
  destruct (TyW_inst _ _ _ _ _ _ HCw (VTmEqC_refl_l _ _ _ _ _ Ve) Hn D s s' Hw Hp V) as [IT ET].
  destruct (packability _ _ _ Hp IT) as [P0 X0].
  exists P0. split; [exact X0|]. split; [exact (LRC_pEq_complete _ _ _ _ X0 _ ET)|].
  rewrite !subst_inst2, !subst_errtC.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as WE. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as HwE.
  pose proof (proj1 (HCw (notPe_var' _ _ _ Hn) _ _ _ HwE (hp_var _ _ _ _ Hp) WE)) as HiC. cbn [subst] in HiC.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE HE) as Te.
  pose proof (typ_lower _ _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ IB Tea)
                (ty_conv _ _ _ _ _ Te (tyeq_st_exists _ _ _ _ _ _ Hp IA IB Csu Tea))) as Te'.
  pose proof (ex_isty _ _ _ _ _ Hp IA IB Cs) as HiE.
  pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HiE HiC (eq_sym _ _ _ _ _ (st_pack_gen _ _ _ _ _ _ _ Hp IA IB Csu Tea Te'))
                Te (ty_pack _ _ _ _ _ _ _ IA IB Csu Tea Te')) as SI.
  rewrite subst_inst1 in X0.
  exact (PE_tmeq2 _ _ _ _ (LRC_conv _ _ _ _ _ _ X0 Y (LRC_pEq_complete _ _ _ _ X0 _ SI)) HQ).
Qed.

Lemma unpack_atW G A B C c e kA k kC : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTmC (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G e (texists kA k A B) (kpi kA k) ->
  RedAtW G (tunpack kA k kC A B C c e) (inst2 c (errt kA A) e) (inst1 C e) kC.
Proof.
  intros HA HB Hc HC Vc Vb Ve Hn D s s' Hw Hp V. pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  destruct (ex_w _ _ _ _ _ _ _ _ HA (TyW_isty _ _ _ HB) Hc Hn Hw Hp V) as (HiA & HiB & Cs & _).
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as WE. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as HwE.
  pose proof (proj1 (subst_isty_c _ _ _ HwE (hp_var _ _ _ _ Hp) _ _ _ HC WE)) as HiC. cbn [subst] in HiC.
  pose proof (ex_up2 _ _ _ _ _ _ _ _ _ _ HA HB Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB)) as W2.
  assert (Hw2 : wf (evar (subst (ups s) B) k :: evar (subst s A) kA :: D))
    by (constructor; [constructor; [exact Hw | exact HiA] | exact HiB]).
  assert (Hp2 : haspred (evar (subst (ups s) B) k :: evar (subst s A) kA :: D) Pc) by (repeat apply hp_var; exact Hp).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vc (notPe_var' _ _ _ (notPe_var' _ _ _ Hn)) Hw2 Hp2 W2) as Tc.
  rewrite subst_packI in Tc.
  pose proof (ex_body_at _ _ _ _ _ _ _ _ _ _ _ _ Hn HA HB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB
                (tyeq_refl _ _ _ HiB)) as Bd.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hn Hw Hp V) as Te. cbn [subst] in Te.
  rewrite subst_inst1, subst_inst2, subst_errtC. cbn [subst].
  exact (unpack_red _ _ _ _ _ _ _ _ _ Hp HiA HiB Cs HiC Tc Bd Te).
Qed.

(** The body premise of [unpack], at a world: the body does not depend on the witness. *)
Lemma ex_cst_body G A B C c kA k kC a a' t : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G a A kA -> VTmC G a' A kA -> VTmC G t (inst1 B a) k ->
  VTmEqC G (inst2 c a t) (inst2 c a' t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros HA HB Hc Vb Va Va' Vt. vstartC.
  pose proof (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Va) as V1.
  destruct (Va' Hn D s s' Hw Hp V) as [PA (XA & EA & HA')].
  assert (V2 : VSubEqC D (scons (subst s a') (scons (subst s a) s)) (scons (subst s' a') (scons (subst s' a) s'))
                 (evar (wk A) kA :: evar A kA :: G)).
  { split; [rewrite !shift_scons; exact V1|]. exists PA. rewrite !subst_wk1, !shift_scons. repeat split; assumption. }
  destruct (Vt Hn D s s' Hw Hp V) as [Pt (Xt & Et & Ht)]. rewrite subst_inst1' in Xt, Et.
  assert (V3 : VSubEqC D (scons (subst s t) (scons (subst s a') (scons (subst s a) s)))
                 (scons (subst s' t) (scons (subst s' a') (scons (subst s' a) s')))
                 (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)).
  { split; [rewrite !shift_scons; exact V2|]. exists Pt. rewrite !subst_wk1, !shift_scons. repeat split; assumption. }
  assert (Hn3 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) Pe)
    by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', notPe_var', Hn).
  destruct (Vb Hn3 D _ _ Hw Hp (conj V3 Hp)) as [Q (Y & EY & HY)].
  rewrite ex_sub_uprS, ex_sub_packI in Y, EY. rewrite ex_sub_uprS, ex_sub_uprS2, !ex_sub_two in HY.
  rewrite !subst_inst1, !subst_inst2. cbn [subst].
  exists Q. split; [exact Y|]. split; [exact EY | exact HY].
Qed.

(** ** [unpack]: congruence *)


(** ** [unpack]: congruence *)

Lemma f_cong_unpackC G A A' B B' C C' c c' e e' kA k kC :
  tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (cst_ctx G A' kA) (wk B') (ren (upr S) B') k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  tmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VTmEqC (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c') (ren (upr (upr S)) c') (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmEqC G e e' (texists kA k A B) (kpi kA k) ->
  VTmEqC G (tunpack kA k kC A B C c e) (tunpack kA k kC A' B' C' c' e') (inst1 C e) kC.
Proof.
  intros EA EB Hc Hc' EC Tcc Vc Vb Vb' Ve.
  pose proof (cst_ctx_isty _ _ _ _ _ _ Hc) as HA. pose proof (cst_ctx_isty _ _ _ _ _ _ Hc') as HA'.
  pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Tcc))) as HB.
  pose proof (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EC))) as HXG.
  vstartC. rewrite !subst_inst1. cbn [subst].
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  assert (Hn2 : ~ haspred (evar B k :: evar A kA :: G) Pe) by (apply notPe_var', notPe_var', Hn).
  (* the domains *)
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EAs].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EA'.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA')) as HiA'.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA Vr) as EAr.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw0.
  pose proof (hp_var (subst s A) kA _ _ Hp) as Hp0.
  destruct (subst_isty_c _ _ _ Hw0 Hp0 _ _ _ HB W0) as [HiB EBs].
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ EB W0) as EB'.
  pose proof (sum_ctx_isty _ _ _ _ _ _ Hw HiA' (tyeq_sym _ _ _ _ EA') (proj2 (c_tyeq_isty _ _ _ _ Hp0 EB'))) as HiB'.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp Vr HiA' (tyeq_sym _ _ _ _ EAr)) as W0r.
  assert (Hw0r : wf (evar (subst s' A') kA :: D)) by (constructor; assumption).
  pose proof (hp_var (subst s' A') kA _ _ Hp) as Hp0r.
  pose proof (subst_tyeq_c _ _ _ Hw0r Hp0r _ _ _ _ EB W0r) as EBr.
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vl) as Cs1.
  pose proof (cst_at _ _ _ _ _ _ _ HA' Hc' Hw Hp Vr) as Cs2.
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vr) as Csr.
  pose proof (ex_isty _ _ _ _ _ Hp HiA HiB Cs1) as HiE.
  pose proof (ex_isty _ _ _ _ _ Hp HiA' HiB' Cs2) as HiE'.
  pose proof (ex_tyeq _ _ _ _ _ _ _ Hp Hw EA' EB' Cs1 Cs2) as EE.
  pose proof (ex_tyeq _ _ _ _ _ _ _ Hp Hw (tyeq_sym _ _ _ _ EAr) (tyeq_sym _ _ _ _ EBr) Cs2 Csr) as EEr.
  (* the motives *)
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as WE. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as HwE.
  pose proof (hp_var (subst s (texists kA k A B)) (kpi kA k) _ _ Hp) as HpE.
  pose proof (subst_tyeq_c _ _ _ HwE HpE _ _ _ _ EC WE) as HCC. cbn [subst] in HCC.
  pose proof (subst_tyeq_c _ _ _ HwE HpE _ _ _ _ (tyeq_l _ _ _ _ EC) WE) as HCC1. cbn [subst] in HCC1.
  destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ _ Hp) HCC) as [HiC HiC'0].
  pose proof (sum_ctx_isty _ _ _ _ _ _ Hw HiE' (tyeq_sym _ _ _ _ EE) HiC'0) as HiC'.
  pose proof (fall_up' _ _ _ _ _ _ _ HXG Hw Hp Vr HiE' EEr) as WEr.
  assert (HwEr : wf (evar (texists kA k (subst s' A') (subst (ups s') B')) (kpi kA k) :: D)) by (constructor; assumption).
  pose proof (subst_tyeq_c _ _ _ HwEr (hp_var _ _ _ _ Hp) _ _ _ _ EC WEr) as HCr.
  (* the bodies *)
  pose proof (ex_up2 _ _ _ _ _ _ _ _ _ _ HA HB Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB)) as W2.
  assert (Hw2 : wf (evar (subst (ups s) B) k :: evar (subst s A) kA :: D)) by (constructor; [exact Hw0 | exact HiB]).
  assert (Hp2 : haspred (evar (subst (ups s) B) k :: evar (subst s A) kA :: D) Pc) by (repeat apply hp_var; exact Hp).
  destruct (Vc Hn2 _ _ _ Hw2 Hp2 W2) as [Q (YQ & _ & HQ)]. rewrite subst_packI in YQ.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ YQ HQ) as Tc.
  pose proof (LRC_pTmEq _ _ _ _ _ _ YQ HQ) as Hcc.
  pose proof (ex_up2 _ _ _ _ _ _ _ _ _ _ HA HB Hw Hp Vr HiA' (tyeq_sym _ _ _ _ EAr) HiB' (tyeq_sym _ _ _ _ EBr)) as W2'.
  assert (Hw2' : wf (evar (subst (ups s') B') k :: evar (subst s' A') kA :: D)) by (constructor; [exact Hw0r | exact HiB']).
  assert (Hp2' : haspred (evar (subst (ups s') B') k :: evar (subst s' A') kA :: D) Pc) by (repeat apply hp_var; exact Hp).
  destruct (VTmEqC_refl_r _ _ _ _ _ Vc Hn2 _ _ _ Hw2' Hp2' W2') as [Q' (YQ' & _ & HQ')]. rewrite subst_packI in YQ'.
  pose proof (packI_tyeq_c _ _ _ _ _ _ _ _ Hp Hw HiA' HiB' Cs2 HCr) as EPr.
  pose proof (ty_conv _ _ _ _ _ (LRC_pTmEq_l _ _ _ _ _ _ YQ' HQ') EPr) as Tc'.
  pose proof (ex_body_at _ _ _ _ _ _ _ _ _ _ _ _ Hn HA HB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  pose proof (ex_body_at _ _ _ _ _ _ _ _ _ _ _ _ Hn HA HB Vb' Hw Hp Vr HiA' (tyeq_sym _ _ _ _ EAr) HiB'
                (tyeq_sym _ _ _ _ EBr)) as Bd0'.
  pose proof (eq_conv _ _ _ _ _ _ Bd0' (tyeq_uprS_c _ _ _ _ _ _ _ _ Hw HiA' HiB' EPr)) as Bd'.
  pose proof (ex_body_at _ _ _ _ _ _ _ _ _ _ _ _ Hn HA HB Vb' Hw Hp Vr HiA EAs HiB EBs) as Bdm0.
  pose proof (packI_tyeq_c _ _ _ _ _ _ _ _ Hp Hw HiA HiB Cs1 (tyeq_sym _ _ _ _ HCC1)) as EPm.
  pose proof (eq_conv _ _ _ _ _ _ Bdm0 (tyeq_uprS_c _ _ _ _ _ _ _ _ Hw HiA HiB EPm)) as Bdm.
  (* the scrutinees *)
  destruct (Ve Hn D s s' Hw Hp V) as [PE (XE & _ & HeeP)]. cbn [subst] in XE.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XE HeeP) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XE HeeP) as Te0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XE HeeP) as Hee.
  pose proof (ty_conv _ _ _ _ _ Te0 EE) as Te'.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ Ve) Hn Hw Hp V) as Hee1. cbn [subst] in Hee1.
  (* the pack of the result *)
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC (e_tmeq _ _ _ _ _ Hee)) as HT.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC1 (e_tmeq _ _ _ _ _ Hee1)) as HT1.
  destruct (packability _ _ _ Hp (isty_subst _ _ _ _ _ _ HiC Te)) as [P0 X0].
  exists P0. split; [exact X0|]. split; [exact (LRC_pEq_complete _ _ _ _ X0 _ HT1)|].
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Te') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (LRC_anti _ _ _ _ X0) as AR.
  (* both sides reduce to their bodies at the error point *)
  destruct (unpack_core _ _ _ _ _ _ _ _ _ _ _ _ HA EA HB Hc HXG (TyW_tyeq _ _ _ _ EC) Vc Ve Hn D s s' Hw Hp V)
    as [P1 (X1 & _ & H1)].
  rewrite subst_inst1 in X1. rewrite !subst_inst2, !subst_errtC in H1.
  pose proof (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ X1 _ X0) H1) as Hmid.
  destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hmid) as [h1 h2].
  destruct (unpack_red _ _ _ _ _ _ _ _ _ Hp HiA HiB Cs1 HiC Tc Bd Te) as (RL & _ & EL).
  destruct (unpack_red _ _ _ _ _ _ _ _ _ Hp HiA' HiB' Cs2 HiC' Tc' Bd' Te') as (RR & _ & ER).
  pose proof (conj RL (conj TL (conj (LRC_pTm _ _ _ _ _ X0 h1) EL))) as redL.
  pose proof (conj RR (conj TR (conj (LRC_pTm _ _ _ _ _ X0 h2) (eq_conv _ _ _ _ _ _ ER (tyeq_sym _ _ _ _ HT)))))
    as redR.
  pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
  exact (LRC_tmtrans _ _ _ _ _ _ _ X0 G1 (LRC_tmtrans _ _ _ _ _ _ _ X0 Hmid (LRC_tmsym _ _ _ _ _ _ X0 G2))).
Qed.


Lemma f_unpackC G A B C c e kA k kC : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmC (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G e (texists kA k A B) (kpi kA k) ->
  VTmC G (tunpack kA k kC A B C c e) (inst1 C e) kC.
Proof.
  intros HA HB Hc HC Tc Vc Vb Ve.
  exact (f_cong_unpackC _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) Hc Hc (tyeq_refl _ _ _ HC)
           (eq_refl' _ _ _ _ Tc) Vc Vb Vb Ve).
Qed.

(** ** [unpack]: β *)

Lemma f_exists_betaC G A B C c a t kA k kC : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmC (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmEqC (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G a A kA -> VTmC G t (inst1 B a) k ->
  VTmEqC G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros HA HB Hc HC _ Vc Vb Va Vt. pose proof (TyW_isty _ _ _ HB) as HBw.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (TyW_isty _ _ _ HC) as HCw.
  pose proof (f_packC _ _ _ _ _ _ _ HA HB Hc Va Vt) as Vp.
  pose proof (unpack_core _ _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) HB Hc HXG HCw Vc Vp) as V0.
  pose proof (VTmEqC_red_lw _ _ _ _ _ _ (unpack_atW _ _ _ _ _ _ _ _ _ HA HB Hc HC Vc Vb Vp) V0) as E1.
  pose proof (VTmEqC_red_l _ _ _ _ _ _ (pack_at _ _ _ _ _ _ _ _ HA HBw Hc Va Va Vt)
                (ex_conv_to _ _ _ _ _ _ _ _ HA HBw Hc Va Vt)) as Ept.
  pose proof (unpack_core _ _ _ _ _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) HB Hc HXG HCw Vc Ept) as E2.
  pose proof (ex_cst_body _ _ _ _ _ _ _ _ _ _ _ HA HB Hc Vb Va (f_errtC _ _ _ HA) Vt) as E3.
  exact (VTmEqC_trans _ _ _ _ _ _ E1 (VTmEqC_trans _ _ _ _ _ _ E2 (VTmEqC_sym _ _ _ _ _ E3))).
Qed.
