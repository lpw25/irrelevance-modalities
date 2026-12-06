(** * Phase c, fundamental lemma: the indexed join [∃].

    The type is a binder like [∀]; its elements are packs [pack a t] (with
    unrelated witnesses: at [¶] the witness is irrelevant) or neutrals.
    [unpack] computes on packs ([β]) when the family is relevant, and
    otherwise ([ℙ]) reduces to its body at error points. The body premise
    moves the body between witnesses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFundMain MLReProps MLReWk MComplete NNfE NNfERen NNfESound
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0 CFundFall CFundSig CFundSum CFundId CFundCoe.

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
    + apply nfcC_exists; [apply kle_refl | exact nA1 | exact nB1].
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T2 w').
    + apply nfcC_exists; [apply kle_refl | exact nA2 | exact nB2'].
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

(** ** Packs *)

Lemma ex_pack_core G A B a a' t t' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cst_ctx G A kA) (wk B) (ren (upr S) B) k ->
  VTmC G a A kA -> VTmC G a' A kA -> VTmEqC G t t' (inst1 B a) k ->
  VTmEqC G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Va Va' Vt. vstartC. cbn [subst].
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EAs].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw0.
  destruct (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HB W0) as [HiB EBs].
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vl) as Cs1.
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vr) as Cs2.
  pose proof (ex_isty _ _ _ _ _ Hp HiA HiB Cs1) as HT.
  pose proof (ex_tyeq _ _ _ _ _ _ _ Hp Hw EAs EBs Cs1 Cs2) as ET.
  destruct (packability _ _ _ Hp HT) as [P X].
  exists P. split; [exact X|]. split; [exact (LRC_pEq_complete _ _ _ _ X _ ET)|].
  (* the components *)
  destruct (Va Hn D s s Hw Hp Vl) as [PA (XA & _ & Haa)].
  destruct (Va' Hn D s' s' Hw Hp Vr) as [PA2 (XA2 & _ & Haa2)].
  destruct (Vt Hn D s s' Hw Hp V) as [Pt (Xt & _ & Ht)].
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Haa) as Ta.
  pose proof (ty_conv _ _ _ _ _ (LRC_pTmEq_l _ _ _ _ _ _ XA2 Haa2) (tyeq_sym _ _ _ _ EAs)) as Ta'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xt Ht) as Tt. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xt Ht) as Tt'0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xt Ht) as Ett.
  rewrite subst_inst1 in Tt, Tt'0, Ett, Xt.
  pose proof Cs1 as Cs1u. unfold cst_ctx in Cs1u.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Cs1u) Ta Ta') as Eaa.
  pose proof (ty_conv _ _ _ _ _ Tt'0 Eaa) as Tt'.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Ta Tt) as T1.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Ta' Tt') as T2.
  pose proof (eq_trans _ _ _ _ _ _ (exists_irr_adm _ _ _ _ _ _ _ _ Hp HiA HiB Cs1 Ta Ta' Tt)
               (cong_pack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ett Eaa))) as T12.
  destruct (ex_notP kA k) as [Hk | ->].
  2: { exact (fall_prop _ _ _ _ _ X T1 T2). }
  destruct (inv_existsC _ _ _ _ X _ _ _ _ Hk (redTy_refl _ _ _ HT)) as (PF & PG & XF & XG & Hcst & EP).
  apply (PE_tmeq2 _ _ _ _ EP). cbn. split; [exact T1|]. split; [exact T2|]. split; [exact T12|].
  exists (tpack kA k (subst s a) (subst s t)), (tpack kA k (subst s' a') (subst s' t')).
  split; [apply redTmC_refl; exact T1|]. split; [apply redTmC_refl; exact T2|].
  left. do 4 eexists. split; [reflexivity|]. split; [reflexivity|].
  intros E r w.
  destruct (LRC_wk _ _ _ _ XA _ _ w) as [PA' [XA' (_ & _ & WA)]].
  destruct (LRC_wk _ _ _ _ XA2 _ _ w) as [PA2' [XA2' (_ & _ & WA2)]].
  destruct (LRC_wk _ _ _ _ Xt _ _ w) as [Pt' [Xt' (_ & _ & Wt)]].
  pose proof (WA _ _ Haa) as Ha. pose proof (WA2 _ _ Haa2) as Ha2. pose proof (Wt _ _ Ht) as Ht'.
  pose proof (LRC_irrel _ _ _ _ XA' _ (XF E r w)) as EF.
  assert (h : pTm (PF E r w) (ren r (subst s a)))
    by exact (PE_tm1 _ _ _ EF (proj1 (LRC_pTmEq_pTm _ _ _ _ XA' _ _ Ha))).
  pose proof (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EAs) w) as EAr.
  pose proof (LRC_conv _ _ _ _ _ _ XA2' (XF E r w) (LRC_pEq_complete _ _ _ _ XA2' _ EAr)) as EF2.
  assert (h' : pTm (PF E r w) (ren r (subst s' a')))
    by exact (PE_tm1 _ _ _ EF2 (proj1 (LRC_pTmEq_pTm _ _ _ _ XA2' _ _ Ha2))).
  exists h, h'.
  rewrite ren_inst1 in Xt'.
  pose proof (LRC_irrel _ _ _ _ Xt' _ (XG E r w _ h)) as EG.
  pose proof (PE_tmeq1 _ _ _ _ EG Ht') as HtG.
  pose proof (LRC_conv _ _ _ _ _ _ (XG E r w _ h) (XG E r w _ h') (Hcst E r w _ _ h h')) as EGG.
  destruct (LRC_pTmEq_pTm _ _ _ _ (XG E r w _ h) _ _ HtG) as [g1 g2].
  split; [exact g1|]. split; [exact (PE_tm1 _ _ _ EGG g2) | exact HtG].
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

Lemma ex_unpack_reds ph kA k kC A B C c e e' : exirr ph k = false -> reds ph e e' ->
  reds ph (tunpack kA k kC A B C c e) (tunpack kA k kC A B C c e').
Proof. intros Hk. induction 1; [constructor | econstructor; [apply r_unpack; eassumption | assumption]]. Qed.

Lemma ex_ne_unpack kA k kC A B C c e : exirr phc k = false -> neutral phc e -> neutral phc (tunpack kA k kC A B C c e).
Proof.
  intros Hk [Hw Hc]. split; [cbn; split; [exact Hk | split; [exact Hw | destruct e; cbn in *; tauto]] | cbn; tauto].
Qed.

Lemma ex_exirr_notP kA k : exirr phc k = false -> notP (kpi kA k).
Proof. destruct k; cbn; intros H; [exact I | exact I | discriminate]. Qed.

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

(** ** Renamings of the contexts of [unpack] *)

Lemma ex_wren2 E r D FA kA : wren E r D -> isty D FA kA ->
  wren (cst_ctx E (ren r FA) kA) (upr (upr r)) (cst_ctx D FA kA).
Proof.
  intros w HA. unfold cst_ctx.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA1.
  pose proof (wren_up_isty _ _ _ _ _ HA1 w) as w1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (ren_isty _ _ _ _ _ HA2 w1) as HA2'.
  pose proof (wren_up_isty _ _ _ _ _ HA2' w1) as w2.
  pose proof (wren_restr Pc _ _ _ (wren_lock Msharp _ _ _ w2)) as w4.
  rewrite !ren_wk in w4. exact w4.
Qed.

Lemma ex_wren3 E r D FA FB kA k : wren E r D -> isty D FA kA -> isty (evar FA kA :: D) FB k ->
  wren (erestr Pc :: elock Msharp :: evar (wk (ren (upr r) FB)) k :: evar (wk (ren r FA)) kA :: evar (ren r FA) kA :: E)
    (upr (upr (upr r))) (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D).
Proof.
  intros w HA HB.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA1.
  pose proof (wren_up_isty _ _ _ _ _ HA1 w) as w1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (ren_isty _ _ _ _ _ HA2 w1) as HA2'.
  pose proof (wren_up_isty _ _ _ _ _ HA2' w1) as w2.
  pose proof (isty_wk _ _ _ _ _ HB HA2) as HB2.
  pose proof (ren_isty _ _ _ _ _ HB2 w2) as HB2'.
  pose proof (wren_up_isty _ _ _ _ _ HB2' w2) as w3.
  pose proof (wren_restr Pc _ _ _ (wren_lock Msharp _ _ _ w3)) as w4.
  rewrite !ren_wk in w4. exact w4.
Qed.

(** ** Normal-form data of neutral [unpack]s *)

Lemma ex_motive_nf D T T' C C' kT kC : wf D -> haspred D Pc ->
  isty D T kT -> isty D T' kT -> tyeq D T T' kT -> tyeq (evar T kT :: D) C C' kC ->
  forall E r, wren E r D -> exists vC,
    nfE (erestr Pe :: evar (ren r T) kT :: E) (ren (upr r) C) (tsort kC) (usort kC) vC /\
    nfE (erestr Pe :: evar (ren r T') kT :: E) (ren (upr r) C') (tsort kC) (usort kC) vC.
Proof.
  intros Hw Hp HiX HiX' HX HC E r w. pose proof (wren_wf _ _ _ w) as HwE.
  pose proof (ren_isty _ _ _ _ _ HiX w) as HiXE. pose proof (ren_isty _ _ _ _ _ HiX' w) as HiXE'.
  pose proof (ren_tyeq _ _ _ _ _ _ HC (wren_up_isty _ _ _ _ _ HiXE w)) as HCE.
  destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ HCE)) as (vC & n1 & n2).
  exists vC. split; [exact n1|].
  pose proof (tyeq_sym _ _ _ _ (ren_tyeq _ _ _ _ _ _ HX w)) as HXE.
  pose proof (wrenc_restr Pe _ _ _ (sum_ctx_w _ _ _ _ HwE HiXE' HXE)) as wc.
  assert (Hw2 : wf (erestr Pe :: evar (ren r T') kT :: E)) by (apply wf_restr; apply wf_var; assumption).
  pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) n2 (hp_here _ _) wc (tyeq_refl _ _ _ (isty_sort _ _ Hw2))) as n3.
  rewrite !ren_upr_id' in n3. exact n3.
Qed.

Lemma ex_body_nf D FA FA' FB FB' kA k T T' kC t t' PL : wf D -> haspred D Pc ->
  isty D FA kA -> isty (evar FA kA :: D) FB k -> isty D FA' kA -> isty (evar FA' kA :: D) FB' k ->
  tyeq D FA' FA kA -> tyeq (evar FA' kA :: D) FB' FB k -> tyeq (evar FB' k :: evar FA' kA :: D) T' T kC ->
  LRC (evar FB k :: evar FA kA :: D) T kC PL -> pTmEq PL t t' ->
  forall E r, wren E r D -> exists v,
    nfC (evar (ren (upr r) FB) k :: evar (ren r FA) kA :: E) (ren (upr (upr r)) t) (ren (upr (upr r)) T) kC v /\
    nfC (evar (ren (upr r) FB') k :: evar (ren r FA') kA :: E) (ren (upr (upr r)) t') (ren (upr (upr r)) T') kC v.
Proof.
  intros Hw Hp HFA HFB HFA' HFB' EA EB ET XL HL E r w.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  pose proof (ren_isty _ _ _ _ _ HFA w) as HFAE.
  pose proof (wren_up_isty _ _ _ _ _ HFAE w) as w1.
  pose proof (ren_isty _ _ _ _ _ HFB w1) as HFBE.
  pose proof (wren_up_isty _ _ _ _ _ HFBE w1) as w2.
  destruct (LRC_wk _ _ _ _ XL _ _ w2) as [P1 [XL1 (_ & _ & W3)]].
  destruct (LRC_esc_eq _ _ _ _ XL1 _ _ (W3 _ _ HL)) as (v & n1 & n2).
  exists v. split; [exact n1|].
  pose proof (ren_isty _ _ _ _ _ HFA' w) as HFAE'.
  pose proof (wren_up_isty _ _ _ _ _ HFAE' w) as w1'.
  pose proof (ren_isty _ _ _ _ _ HFB' w1') as HFBE'.
  pose proof (wren_up_isty _ _ _ _ _ HFBE' w1') as w2'.
  exact (nfC_ctx2 _ _ _ _ _ _ _ _ _ _ _ _ n2 HpE HFAE' HFBE' (ren_tyeq _ _ _ _ _ _ EA w) (ren_tyeq _ _ _ _ _ _ EB w1')
           (ren_tyeq _ _ _ _ _ _ ET w2')).
Qed.

Lemma ex_out_unpack E n vn kA k kC X Y Z c vC vc : exirr phc k = false ->
  neOut E n vn (texists kA k X Y) (kpi kA k) -> typ E n (texists kA k X Y) (kpi kA k) ->
  isty E X kA -> isty (evar X kA :: E) Y k -> tyeq (cst_ctx E X kA) (wk Y) (ren (upr S) Y) k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk Y) k :: evar (wk X) kA :: evar X kA :: E)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) Z)) kC ->
  isty (evar (texists kA k X Y) (kpi kA k) :: E) Z kC ->
  nfE (erestr Pe :: evar (texists kA k X Y) (kpi kA k) :: E) Z (tsort kC) (usort kC) vC ->
  nfC (evar Y k :: evar X kA :: E) c (subst (packI kA k) Z) kC vc ->
  neOut E (tunpack kA k kC X Y Z c n) (tunpack kA k kC tstar tstar vC vc vn) (inst1 Z n) kC.
Proof.
  intros Hk H Tn HX HY Cs Bd HZ HnC Hc. destruct H as (T & kn & Hn & Hs & Et).
  pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) (ex_exirr_notP kA _ Hk)) as Hkn.
  unfold cst_ctx in Cs.
  exists (inst1 Z n), kC. split; [|split; [apply samecls_refl|]].
  - eapply nfneC_unpack; [exact Hn | exact Hkn | exact Hk | exact Et | exact Tn | exact HX | exact HY | exact Cs
                         | exact Bd | exact HnC | exact Hc].
  - apply (tyeqk_of _ _ _ kC kC (samecls_refl _)). apply tyeq_refl. exact (isty_subst _ _ _ _ _ _ HZ Tn).
Qed.

(** ** Error points *)

Lemma ex_star G : VTmC G tstar tempty kP.
Proof.
  vstartC. cbn [subst].
  assert (HE : isty D tempty kP) by exact (decode _ _ _ (ty_emptyform _ Hw)).
  destruct (packability _ _ _ Hp HE) as [P X]. exists P. split; [exact X|].
  split; [exact (LRC_pEq_complete _ _ _ _ X _ (tyeq_refl _ _ _ HE))|].
  pose proof (prop_star_c _ _ Hp HE) as T. exact (fall_prop _ _ _ _ _ X T T).
Qed.

Lemma ex_errt G A A' kA : tyeq G A A' kA -> VTmEqC G (texfalso kA A tstar) (texfalso kA A' tstar) A kA.
Proof. intros E. exact (sig_exfalso _ _ _ _ _ _ E (ex_star G)). Qed.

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

(** The irrelevant reduction of [unpack] is an equality. *)
Lemma ex_unpack_irr_eq D A B C c e kA kC : haspred D Pc -> wf D ->
  isty D A kA -> isty (evar A kA :: D) B kP -> tyeq (cst_ctx D A kA) (wk B) (ren (upr S) B) kP ->
  isty (evar (texists kA kP A B) (kpi kA kP) :: D) C kC ->
  typ (evar B kP :: evar A kA :: D) c (subst (packI kA kP) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk B) kP :: evar (wk A) kA :: evar A kA :: D)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA kP) C)) kC ->
  typ D e (texists kA kP A B) (kpi kA kP) ->
  tmeq D (tunpack kA kP kC A B C c e) (unpackirr kA kP A B c) (inst1 C e) kC.
Proof.
  intros Hp Hw HA HB Cs HC Tc Bd Te. unfold unpackirr, errt.
  pose proof (ex_errt_typ _ _ _ Hp Hw HA) as Ta0.
  pose proof (isty_subst _ _ _ _ _ _ HB Ta0) as HBa.
  pose proof (ex_errt_typ _ _ _ Hp Hw HBa) as Tt0.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Cs Ta0 Tt0) as TP.
  pose proof (ex_isty _ _ _ _ _ Hp HA HB Cs) as HE.
  pose proof (prop_irr _ _ _ _ Hp HE Te TP) as Ep.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HC) (e_tmeq _ _ _ _ _ Ep)) as SI.
  eapply eq_trans.
  - exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) Cs Cs (tyeq_refl _ _ _ HC)
             (eq_refl' _ _ _ _ Tc) Bd Bd Ep).
  - eapply eq_conv; [exact (exists_beta _ _ _ _ _ _ _ _ _ _ HA HB Cs HC Tc Bd Ta0 Tt0) | apply tyeq_sym; exact SI].
Qed.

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
  destruct (ex_notP kA k) as [Hke | ->].
  2: {
    (* ℙ: both sides reduce to the body at error points *)
    pose proof (ex_errt_typ _ _ _ Hp Hw HiA) as Tx0.
    pose proof (ex_errt_typ _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB Tx0)) as Ty0.
    pose proof (ex_errt_typ _ _ _ Hp Hw HiA') as Tx1.
    pose proof (ex_errt_typ _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB' Tx1)) as Ty1.
    destruct (ex_errt _ _ _ _ EA Hn D s s' Hw Hp V) as [PA (XA & EPA & Hx)]. cbn [subst] in Hx.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EPA Hx) as V1.
    destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HB V1) as [PB (XB & EPB)].
    pose proof XB as XBi. rewrite subst_scons in XBi.
    pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EB' (e_tmeq _ _ _ _ _ (LRC_pTmEq _ _ _ _ _ _ XA Hx))) as EBx.
    pose proof (ty_conv _ _ _ _ _ Ty1 (tyeq_sym _ _ _ _ EBx)) as Ty1'.
    assert (Hy : pTmEq PB (texfalso kP (inst1 (subst (ups s) B) (texfalso kA (subst s A) tstar)) tstar)
                          (texfalso kP (inst1 (subst (ups s') B') (texfalso kA (subst s' A') tstar)) tstar)).
    { apply (fall_prop _ _ _ _ _ XB); rewrite subst_scons; assumption. }
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V1 XB EPB Hy) as V2.
    destruct (Vc Hn2 D _ _ Hw Hp V2) as [Q1 (Y1 & _ & H1)].
    rewrite ex_sub_packI in Y1. rewrite !ex_sub_two in H1.
    pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Tx0 Ty0) as TP0.
    pose proof (prop_irr _ _ _ _ Hp HiE Te TP0) as Ep.
    pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiC) (e_tmeq _ _ _ _ _ Ep)) as SIx.
    pose proof (ex_move _ _ _ _ _ _ _ _ X0 Y1 SIx H1) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hmid) as [h1 h2].
    assert (redL : redTmC D (tunpack kA kP kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (subst s e))
                     (unpackirr kA kP (subst s A) (subst (ups s) B) (subst (ups (ups s)) c))
                     (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [exact (reds_one _ _ _ (r_unpackirr phc kA kP _ _ _ _ _ _ eq_refl))|].
      split; [exact TL|]. split; [exact (LRC_pTm _ _ _ _ _ X0 h1)|].
      exact (ex_unpack_irr_eq _ _ _ _ _ _ _ _ Hp Hw HiA HiB Cs1 HiC Tc Bd Te). }
    assert (redR : redTmC D (tunpack kA kP kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') (subst s' e'))
                     (unpackirr kA kP (subst s' A') (subst (ups s') B') (subst (ups (ups s')) c'))
                     (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [exact (reds_one _ _ _ (r_unpackirr phc kA kP _ _ _ _ _ _ eq_refl))|].
      split; [exact TR|]. split; [exact (LRC_pTm _ _ _ _ _ X0 h2)|].
      exact (eq_conv _ _ _ _ _ _ (ex_unpack_irr_eq _ _ _ _ _ _ _ _ Hp Hw HiA' HiB' Cs2 HiC' Tc' Bd' Te')
               (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 G1 (LRC_tmtrans _ _ _ _ _ _ _ X0 Hmid (LRC_tmsym _ _ _ _ _ _ X0 G2))). }
  (* relevant scrutinees: by their weak-head normal forms *)
  pose proof (ex_exirr _ _ Hke) as Ek.
  destruct (inv_existsC _ _ _ _ XE _ _ _ _ Hke (redTy_refl _ _ _ HiE)) as (PF & PG & XF & XG & Hcst & EPE).
  pose proof (PE_tmeq1 _ _ _ _ EPE HeeP) as Hs. cbn in Hs.
  destruct Hs as (_ & _ & _ & vp & vq & red1 & red2 & Hcase).
  pose proof red1 as (R1 & _ & Tvp & Eev). pose proof red2 as (R2 & _ & Tvq & Eeq).
  pose proof (eq_conv _ _ _ _ _ _ Eeq EE) as Eeq'. pose proof (ty_conv _ _ _ _ _ Tvq EE) as Tvq'.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiC) (e_tmeq _ _ _ _ _ Eev)) as SI1.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiC') (e_tmeq _ _ _ _ _ Eeq')) as SI2.
  pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tc) as Rc. pose proof (eq_refl' _ _ _ _ Tc') as Rc'.
  destruct Hcase as [(a1 & t1 & a2 & t2 & -> & -> & W) | (Nt & Nu & Hnn)].
  - (* packs *)
    pose proof (wren_id _ Hw) as wid.
    destruct (W D _ wid) as [h [h' (g1 & g2 & Htt)]]. clear g2.
    pose proof (XG D _ wid _ h) as XB0. set (PB := PG D _ wid _ h) in *. clearbody PB.
    pose proof (XF D _ wid) as XA0. set (PA := PF D _ wid) in *. clearbody PA.
    rewrite ren_id in XA0, h, h', g1, Htt. rewrite ren_id in Htt. rewrite ren_upr_id', ren_id in XB0.
    pose proof (LRC_pTm _ _ _ _ _ XA0 h) as Ta1. pose proof (LRC_pTm _ _ _ _ _ XA0 h') as Ta2.
    pose proof (LRC_pTm _ _ _ _ _ XB0 g1) as Tt1.
    pose proof (LRC_pTmEq_r _ _ _ _ _ _ XB0 Htt) as Tt2a.
    pose proof Cs1 as Cs1u. unfold cst_ctx in Cs1u.
    pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Cs1u) Ta1 Ta2) as E12.
    pose proof (ty_conv _ _ _ _ _ Ta2 EA') as Ta2'.
    pose proof (ty_conv _ _ _ _ _ (ty_conv _ _ _ _ _ Tt2a E12)
                  (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EB' (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Ta2)))) as Tt2'.
    (* the body at (a1, t1), both sides *)
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA0 (LRC_pEq_complete _ _ _ _ XA0 _ EAs)
                  (LRC_tmrefl _ _ _ _ XA0 _ h)) as V1.
    destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HB V1) as [PB1 (XB1 & EB1)].
    pose proof XB1 as XB1i. rewrite subst_scons in XB1i.
    pose proof (LRC_irrel _ _ _ _ XB0 _ XB1i) as EPB.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V1 XB1 EB1 (PE_tmeq1 _ _ _ _ EPB (LRC_tmrefl _ _ _ _ XB0 _ g1))) as V2.
    destruct (Vc Hn2 D _ _ Hw Hp V2) as [Q1 (Y1 & _ & H1)].
    rewrite ex_sub_packI in Y1. rewrite !ex_sub_two in H1.
    (* the body of the right-hand side from (a1, t1) to (a2, t2) *)
    destruct (packability _ _ _ Hp (proj2 (c_tyeq_isty _ _ _ _ Hp EAs))) as [PAr XAr].
    pose proof (LRC_conv _ _ _ _ _ _ XA0 XAr (LRC_pEq_complete _ _ _ _ XA0 _ EAs)) as EAA.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ Vr XAr (LRC_tyrefl _ _ _ _ XAr)
                  (PE_tmeq1 _ _ _ _ EAA (LRC_tmrefl _ _ _ _ XA0 _ h))) as U1.
    assert (XAr' : LRC D (subst (scons a1 s') (wk A)) kA PAr) by (rewrite subst_wk1, shift_scons; exact XAr).
    assert (EAr' : pEq PAr (subst (scons a1 s') (wk A)))
      by (rewrite subst_wk1, shift_scons; exact (LRC_tyrefl _ _ _ _ XAr)).
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ U1 XAr' EAr' (PE_tmeq1 _ _ _ _ EAA (LRC_tmrefl _ _ _ _ XA0 _ h'))) as U2.
    destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HB U1) as [PBr (XBr & _)].
    pose proof XBr as XBri. rewrite subst_scons in XBri.
    pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EBs (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Ta1))) as EBa1.
    pose proof (LRC_conv _ _ _ _ _ _ XB0 XBri (LRC_pEq_complete _ _ _ _ XB0 _ EBa1)) as EBB.
    assert (XBr' : LRC D (subst (scons a2 (scons a1 s')) (wk B)) k PBr) by (rewrite subst_wk1, shift_scons; exact XBr).
    assert (EBr' : pEq PBr (subst (scons a2 (scons a1 s')) (wk B)))
      by (rewrite subst_wk1, shift_scons; exact (LRC_tyrefl _ _ _ _ XBr)).
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ U2 XBr' EBr' (PE_tmeq1 _ _ _ _ EBB Htt)) as U3.
    assert (Hn5 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) Pe)
      by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', notPe_var', Hn).
    destruct (Vb' Hn5 D _ _ Hw Hp (conj U3 Hp)) as [Q2 (Y2 & _ & H2)].
    rewrite ex_sub_uprS, ex_sub_packI in Y2. rewrite ex_sub_uprS, ex_sub_uprS2, !ex_sub_two in H2.
    pose proof (ex_move _ _ _ _ _ _ _ _ X0 Y1 SI1 H1) as Hm1.
    pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC1 (e_tmeq _ _ _ _ _ (eq_refl' _ _ _ _ Tvp))) as EC2.
    pose proof (ex_move _ _ _ _ _ _ _ _ X0 Y2 (tyeq_trans _ _ _ _ _ SI1 EC2) H2) as Hm2.
    pose proof (LRC_tmtrans _ _ _ _ _ _ _ X0 Hm1 Hm2) as Hmid.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hmid) as [h1 h2].
    assert (redL : redTmC D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (subst s e))
                     (inst2 (subst (ups (ups s)) c) a1 t1) (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [|split; [exact TL | split; [exact (LRC_pTm _ _ _ _ _ X0 h1)|]]].
      - eapply reds_trans; [exact (ex_unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R1)|].
        apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
      - eapply eq_trans; [exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev)|].
        exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Ta1 Tt1)
                 (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTmC D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') (subst s' e'))
                     (inst2 (subst (ups (ups s')) c') a2 t2) (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [|split; [exact TR | split; [exact (LRC_pTm _ _ _ _ _ X0 h2)|]]].
      - eapply reds_trans; [exact (ex_unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R2)|].
        apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Ta2' Tt2')
                   (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 G1 (LRC_tmtrans _ _ _ _ _ _ _ X0 Hmid (LRC_tmsym _ _ _ _ _ _ X0 G2))).
  - (* neutrals *)
    pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Tvp) (tyeq_sym _ _ _ _ SI1)) as Tcw.
    pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Tvq') (tyeq_sym _ _ _ _ HTw))
      as Tcw'.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eev) (eq_trans _ _ _ _ _ _ Hee Eeq)) as Eww.
    pose proof (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ EA' EB' Cs1 Cs2 HCC Hcc Bd Bdm Eww)
                  (tyeq_sym _ _ _ _ SI1)) as Ecw.
    pose proof (sum_ctx_tyeq _ _ _ _ _ _ _ Hw HiE' (tyeq_sym _ _ _ _ EE) HCC) as HCC'.
    pose proof (packI_tyeq_c _ _ _ _ _ _ _ _ Hp Hw HiA' HiB' Cs2 HCC') as EPx.
    pose proof (tyeq_sym _ _ _ _ (sum_ctx_tyeq _ _ _ _ _ _ _ Hw HiA' (tyeq_sym _ _ _ _ EA') EB')) as EBx.
    assert (Hnf : neNfC2 D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c) vp)
                    (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C') (subst (ups (ups s')) c') vq)
                    (inst1 (subst (ups s) C) (subst s e)) kC).
    { intros E r w.
      destruct (neNfC20_out _ _ _ _ _ (Hnn E r w)) as (vn & Ho & Ho'). cbn [ren] in Ho, Ho'.
      destruct (ex_motive_nf _ _ _ _ _ _ _ Hw Hp HiE HiE' EE HCC E r w) as (vC & nC & nC'). cbn [ren] in nC, nC'.
      destruct (ex_body_nf _ _ _ _ _ _ _ _ _ _ _ _ _ Hw Hp HiA HiB HiA' HiB' (tyeq_sym _ _ _ _ EA') EBx
                  (tyeq_sym _ _ _ _ EPx) YQ HQ E r w) as (vc & nc & nc').
      rewrite !ren_packI in nc, nc'.
      pose proof (ren_isty _ _ _ _ _ HiA w) as HiAE.
      pose proof (ren_isty _ _ _ _ _ HiB (wren_up_isty _ _ _ _ _ HiAE w)) as HiBE.
      pose proof (ren_isty _ _ _ _ _ HiA' w) as HiAE'.
      pose proof (ren_isty _ _ _ _ _ HiB' (wren_up_isty _ _ _ _ _ HiAE' w)) as HiBE'.
      pose proof (ren_tyeq _ _ _ _ _ _ Cs1 (ex_wren2 _ _ _ _ _ w HiA)) as CsE. rewrite ren_wk, ren_uprS_wk_ren in CsE.
      pose proof (ren_tyeq _ _ _ _ _ _ Cs2 (ex_wren2 _ _ _ _ _ w HiA')) as CsE'. rewrite ren_wk, ren_uprS_wk_ren in CsE'.
      pose proof (ren_tmeq _ _ _ _ _ _ _ Bd (ex_wren3 _ _ _ _ _ _ _ w HiA HiB)) as BdE.
      rewrite !ren_uprS_wk_ren, ren_uprS2_ren, ren_packI in BdE.
      pose proof (ren_tmeq _ _ _ _ _ _ _ Bd' (ex_wren3 _ _ _ _ _ _ _ w HiA' HiB')) as BdE'.
      rewrite !ren_uprS_wk_ren, ren_uprS2_ren, ren_packI in BdE'.
      pose proof (ren_typ _ _ _ _ _ _ Tvp w) as TvpE. pose proof (ren_typ _ _ _ _ _ _ Tvq' w) as TvqE.
      cbn [ren] in TvpE, TvqE.
      pose proof (ren_isty _ _ _ _ _ HiC (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HiE w) w)) as HiCE.
      pose proof (ren_isty _ _ _ _ _ HiC' (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HiE' w) w)) as HiCE'.
      cbn [ren] in HiCE, HiCE'.
      pose proof (ren_tyeq _ _ _ _ _ _ EE w) as EEE. cbn [ren] in EEE.
      pose proof (neOut_conv _ _ _ _ _ _ Ho' EEE) as Ho''.
      pose proof (ren_tyeq _ _ _ _ _ _ SI1 w) as ETE. pose proof (ren_tyeq _ _ _ _ _ _ HTw w) as ETE'.
      rewrite !ren_inst1 in ETE, ETE'.
      cbn [ren]. rewrite ren_inst1. eapply neOut_20.
      - apply (neOut_conv _ _ _ _ _ _ (ex_out_unpack _ _ _ _ _ _ _ _ _ _ _ _ Ek Ho TvpE HiAE HiBE CsE BdE HiCE nC nc)).
        apply tyeq_sym. exact ETE.
      - apply (neOut_conv _ _ _ _ _ _ (ex_out_unpack _ _ _ _ _ _ _ _ _ _ _ _ Ek Ho'' TvqE HiAE' HiBE' CsE' BdE' HiCE' nC' nc')).
        apply tyeq_sym. exact ETE'. }
    pose proof (LRC_reflect_eq _ _ _ _ X0 _ _ Tcw Tcw' (ex_ne_unpack _ _ _ _ _ _ _ _ Ek Nt) (ex_ne_unpack _ _ _ _ _ _ _ _ Ek Nu)
                  Ecw Hnf) as Hn0.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hn0) as [h1 h2].
    assert (redL : redTmC D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (subst s e))
                     (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c) vp)
                     (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [exact (ex_unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R1) | split; [exact TL | split; [exact Tcw|]]].
      exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev). }
    assert (redR : redTmC D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') (subst s' e'))
                     (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') vq)
                     (inst1 (subst (ups s) C) (subst s e)) kC).
    { split; [exact (ex_unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R2) | split; [exact TR | split; [exact Tcw'|]]].
      exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
               (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 G1 (LRC_tmtrans _ _ _ _ _ _ _ X0 Hn0 (LRC_tmsym _ _ _ _ _ _ X0 G2))).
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
  intros HA HB Hc HC Tc0 Vc Vb Va Vt.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (f_unpackC _ _ _ _ _ _ _ _ _ HA HB Hc HC Tc0 Vc Vb (f_packC _ _ _ _ _ _ _ HA HB Hc Va Vt)) as Vu.
  vstartC. pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  assert (Hn2 : ~ haspred (evar B k :: evar A kA :: G) Pe) by (apply notPe_var', notPe_var', Hn).
  (* the right-hand side: the body at the substituted arguments *)
  destruct (Va Hn D s s' Hw Hp V) as [PA (XA & EPA & Haa)].
  destruct (Vt Hn D s s' Hw Hp V) as [Pt (Xt & EPt & Htt)].
  pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA EPA Haa) as V1.
  rewrite !subst_inst1' in Xt, EPt.
  pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V1 Xt EPt Htt) as V2.
  destruct (Vc Hn2 D _ _ Hw Hp V2) as [Q (YQ & EQ & HQ)].
  rewrite ex_sub_packI in YQ, EQ. rewrite !ex_sub_two in HQ.
  rewrite !subst_inst1, subst_inst2. cbn [subst].
  exists Q. split; [exact YQ|]. split; [exact EQ|].
  (* the left-hand side reduces *)
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EAs].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw0.
  destruct (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HB W0) as [HiB EBs].
  pose proof (cst_at _ _ _ _ _ _ _ HA Hc Hw Hp Vl) as Cs1.
  pose proof (ex_isty _ _ _ _ _ Hp HiA HiB Cs1) as HiE.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as WE. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as HwE.
  destruct (subst_isty_c _ _ _ HwE (hp_var _ _ _ _ Hp) _ _ _ HC WE) as [HiC _]. cbn [subst] in HiC.
  pose proof (ex_up2 _ _ _ _ _ _ _ _ _ _ HA HB Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB)) as W2.
  assert (Hw2 : wf (evar (subst (ups s) B) k :: evar (subst s A) kA :: D)) by (constructor; [exact Hw0 | exact HiB]).
  assert (Hp2 : haspred (evar (subst (ups s) B) k :: evar (subst s A) kA :: D) Pc) by (repeat apply hp_var; exact Hp).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vc Hn2 Hw2 Hp2 W2) as Tc. rewrite subst_packI in Tc.
  pose proof (ex_body_at _ _ _ _ _ _ _ _ _ _ _ _ Hn HA HB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Haa) as Ta.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xt Htt) as Tt. rewrite subst_scons in Tt.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Ta Tt) as TP.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd TP) as TL.
  pose proof (LRC_anti _ _ _ _ YQ) as AR.
  destruct (LRC_pTmEq_pTm _ _ _ _ YQ _ _ HQ) as [h1 _].
  destruct (ex_notP kA k) as [Hke | ->].
  - pose proof (ex_exirr _ _ Hke) as Ek.
    assert (red : redTmC D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (tpack kA k (subst s a) (subst s t)))
                     (inst2 (subst (ups (ups s)) c) (subst s a) (subst s t))
                     (inst1 (subst (ups s) C) (tpack kA k (subst s a) (subst s t))) kC).
    { split; [apply reds_one; exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek)|].
      split; [exact TL|]. split; [exact (LRC_pTm _ _ _ _ _ YQ h1)|].
      exact (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Ta Tt). }
    exact (LRC_tmtrans _ _ _ _ _ _ _ YQ (proj2 (AR _ _ red h1)) HQ).
  - (* ℙ: the body at error points, moved to the witness by the body premise *)
    pose proof (ex_errt_typ _ _ _ Hp Hw HiA) as Tx0.
    pose proof (ex_errt_typ _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB Tx0)) as Ty0.
    destruct (ex_errt _ _ _ _ (tyeq_refl _ _ _ HA) Hn D s s Hw Hp Vl) as [PX (XX & EPX & Hx)]. cbn [subst] in Hx.
    pose proof (LRC_irrel _ _ _ _ XA _ XX) as EAX.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ Vl XX EPX Hx) as U1.
    assert (XX' : LRC D (subst (scons (texfalso kA (subst s A) tstar) s) (wk A)) kA PX)
      by (rewrite subst_wk1, shift_scons; exact XX).
    assert (EX' : pEq PX (subst (scons (texfalso kA (subst s A) tstar) s) (wk A)))
      by (rewrite subst_wk1, shift_scons; exact EPX).
    pose proof (LRC_tmrefl _ _ _ _ XA _ (proj1 (LRC_pTmEq_pTm _ _ _ _ XA _ _ Haa))) as Ha0.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ U1 XX' EX' (PE_tmeq1 _ _ _ _ EAX Ha0)) as U2.
    destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HB U1) as [PY (XY & EPY)].
    assert (XY' : LRC D (subst (scons (subst s a) (scons (texfalso kA (subst s A) tstar) s)) (wk B)) kP PY)
      by (rewrite subst_wk1, shift_scons; exact XY).
    assert (EY' : pEq PY (subst (scons (subst s a) (scons (texfalso kA (subst s A) tstar) s)) (wk B)))
      by (rewrite subst_wk1, shift_scons; exact EPY).
    pose proof Cs1 as Cs1u. unfold cst_ctx in Cs1u.
    pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Cs1u) Ta Tx0) as Eax.
    assert (Hy : pTmEq PY (texfalso kP (inst1 (subst (ups s) B) (texfalso kA (subst s A) tstar)) tstar) (subst s t)).
    { apply (fall_prop _ _ _ _ _ XY); rewrite subst_scons; [exact Ty0 | exact (ty_conv _ _ _ _ _ Tt Eax)]. }
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ U2 XY' EY' Hy) as U3.
    assert (Hn5 : ~ haspred (erestr Pc :: elock Msharp :: evar (wk B) kP :: evar (wk A) kA :: evar A kA :: G) Pe)
      by (apply notPe_restrc, notPe_lock', notPe_var', notPe_var', notPe_var', Hn).
    destruct (Vb Hn5 D _ _ Hw Hp (conj U3 Hp)) as [Q2 (Y2 & _ & H2)].
    rewrite ex_sub_uprS, ex_sub_packI in Y2. rewrite ex_sub_uprS, ex_sub_uprS2, !ex_sub_two in H2.
    pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Tx0 Ty0) as TP0.
    pose proof (prop_irr _ _ _ _ Hp HiE TP TP0) as Ep.
    pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiC) (e_tmeq _ _ _ _ _ Ep)) as SIx.
    pose proof (ex_move _ _ _ _ _ _ _ _ YQ Y2 SIx H2) as Hm.
    destruct (LRC_pTmEq_pTm _ _ _ _ YQ _ _ Hm) as [h0 _].
    assert (red : redTmC D (tunpack kA kP kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (tpack kA kP (subst s a) (subst s t)))
                     (unpackirr kA kP (subst s A) (subst (ups s) B) (subst (ups (ups s)) c))
                     (inst1 (subst (ups s) C) (tpack kA kP (subst s a) (subst s t))) kC).
    { split; [exact (reds_one _ _ _ (r_unpackirr phc kA kP _ _ _ _ _ _ eq_refl))|].
      split; [exact TL|]. split; [exact (LRC_pTm _ _ _ _ _ YQ h0)|].
      exact (ex_unpack_irr_eq _ _ _ _ _ _ _ _ Hp Hw HiA HiB Cs1 HiC Tc Bd TP). }
    exact (LRC_tmtrans _ _ _ _ _ _ _ YQ (proj2 (AR _ _ red h0)) (LRC_tmtrans _ _ _ _ _ _ _ YQ Hm HQ)).
Qed.
