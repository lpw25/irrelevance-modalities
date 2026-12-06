(** * Phase c, fundamental lemma: [∀]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NLReWk NValid NFund0 NFund1 NFund3 NFund4 NFund9 NFundMain NNfESound MLReProps MLReWk
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid CFund0.

(** ** Generic helpers *)

(** Relations at sort [ℙ] are typing and [Prop-Irr]. *)
Lemma fall_prop D T P t u : LRC D T kP P -> typ D t T kP -> typ D u T kP -> pTmEq P t u.
Proof.
  intros X Ht Hu. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & HT).
  apply (PE_tmeq2 _ _ _ _ (inv_propC _ _ _ _ X eq_refl)). cbn. unfold irrTmEq.
  split; [exact Ht|]. split; [exact Hu|]. apply prop_irr; assumption.
Qed.


(** ** Substitutions under binders, with a convertible domain *)

Lemma fall_up' G A kA D s s' F' : isty G A kA -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D F' kA -> tyeq D F' (subst s A) kA -> VSubEqC (evar F' kA :: D) (ups s) (ups s') (evar A kA :: G).
Proof.
  intros HA Hw Hp V HF EF. assert (Hw1 : wf (evar F' kA :: D)) by (constructor; assumption).
  pose proof (wren_wk1 _ _ _ Hw1) as w. pose proof (wren_hpc _ _ _ _ w Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HF1.
  destruct (packability _ _ _ Hp1 HF1) as [P0 X0].
  assert (H0 : pTm P0 (tvar 0)) by (apply (LRC_var _ _ _ _ X0); constructor).
  pose proof (proj1 (subst_isty_c _ _ _ Hw1 Hp1 _ _ _ HA (VSubEqC_wk _ _ _ _ _ _ w V))) as HAs.
  destruct (packability _ _ _ Hp1 HAs) as [P X]. rewrite <- ren_subst in X.
  assert (E0 : pEq P0 (ren S (subst s A))) by (apply (LRC_pEq_complete _ _ _ _ X0); exact (tyeq_wk _ _ _ _ _ _ EF HF)).
  pose proof (LRC_conv _ _ _ _ _ _ X0 X E0) as PE.
  exact (VSubEqC_kripke1 _ _ _ _ _ _ _ _ _ _ HA Hw Hp V w X (PE_tm1 _ _ _ PE H0)).
Qed.

Definition fall_irrctx (G : ctx) (A : tm) (kA : kind) : ctx := erestr Pc :: evar (wk A) kA :: evar A kA :: G.

(** The irrelevance premise of [Λ] at a world. *)
Lemma fall_irr_at G A b B kA k D s X : isty G A kA -> ~ haspred G Pe ->
  VTmEqC (fall_irrctx G A kA) (wk b) (ren (upr S) b) (wk B) k ->
  wf D -> haspred D Pc -> VSubEqC D s s G -> isty D X kA -> tyeq D X (subst s A) kA ->
  tmeq (fall_irrctx D X kA) (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s) B)) k.
Proof.
  intros HA Hn Vi Hw Hp V HX EX.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HX EX) as W1.
  assert (Hw1 : wf (evar X kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HX HX) as HX1.
  assert (EX1 : tyeq (evar X kA :: D) (wk X) (subst (ups s) (wk A)) kA)
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EX HX)).
  pose proof (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HA HA) Hw1 Hp1 W1 HX1 EX1) as W2.
  assert (Hw2 : wf (evar (wk X) kA :: evar X kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw2) Hp1) as Hp2.
  assert (Hn2 : ~ haspred (fall_irrctx G A kA) Pe) by (unfold fall_irrctx; apply notPe_restrc, notPe_var', notPe_var', Hn).
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vi Hn2 Hw2 Hp2 (conj W2 Hp2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T. apply eq_wkr. exact T.
Qed.

(** The constancy premise of [∀] at a world. *)
Lemma fall_cst_at G A B kA k D s X : isty G A kA ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  wf D -> haspred D Pc -> VSubEqC D s s G -> isty D X kA -> tyeq D X (subst s A) kA ->
  tyeq (fall_irrctx D X kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros HA Hc Hw Hp V HX EX.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HX EX) as W1.
  assert (Hw1 : wf (evar X kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HX HX) as HX1.
  assert (EX1 : tyeq (evar X kA :: D) (wk X) (subst (ups s) (wk A)) kA)
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EX HX)).
  pose proof (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HA HA) Hw1 Hp1 W1 HX1 EX1) as W2.
  assert (Hw2 : wf (evar (wk X) kA :: evar X kA :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw2) Hp1) as Hp2.
  pose proof (subst_tyeq_c _ _ _ Hw2 Hp2 _ _ _ _ Hc (conj W2 Hp2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T. apply tyeq_wkr. exact T.
Qed.

(** [Π]-like congruence of [∀] types at [¶], from constancy premises at [D]. *)
Lemma tyeq_fall_cong_c' D kA kB F F' B B' : haspred D Pc -> wf D -> tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
  tyeq (fall_irrctx D F kA) (wk B) (ren (upr S) B) kB -> tyeq (fall_irrctx D F' kA) (wk B') (ren (upr S) B') kB ->
  tyeq D (tfall kA kB F B) (tfall kA kB F' B') (kpi kA kB).
Proof.
  intros Hp Hw EF EB C1 C2. unfold fall_irrctx in C1, C2.
  exact (tyeq_fall_cong_c _ Hp Hw _ _ _ _ _ _ EF EB
           (tyeq_bind_e [erestr Pc; evar (wk F) kA; evar F kA] D _ _ _ C1)
           (tyeq_bind_e [erestr Pc; evar (wk F') kA; evar F' kA] D _ _ _ C2)).
Qed.

(** [Λ]-redexes reduce at phase c. *)
Lemma fall_notP kA k : {notP (kpi kA k)} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

(** ** [Λ] *)


(** The constancy premise renamed to a weakening, under the [♯]-lock. *)
Lemma cst_ren D X B k kA D' r : wren D' r D -> isty D X kA ->
  tyeq (fall_irrctx D X kA) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk (ren r X)) kA :: evar (ren r X) kA :: D')
    (wk (ren (upr r) B)) (ren (upr S) (ren (upr r) B)) k.
Proof.
  intros w HX C. unfold fall_irrctx in C. apply tyeq_phase_sharp.
  pose proof (ren_isty _ _ _ _ _ HX w) as HXr.
  pose proof (wren_up_isty _ _ _ _ _ HXr w) as w1.
  assert (HXr1 : isty (evar (ren r X) kA :: D') (ren (upr r) (wk X)) kA)
    by (rewrite ren_wk; exact (isty_wk _ _ _ _ _ HXr HXr)).
  pose proof (wren_up_isty _ _ _ _ _ HXr1 w1) as w2.
  pose proof (ren_tyeq _ _ _ _ _ _ C (wren_restr Pc _ _ _ w2)) as C'.
  rewrite !ren_wk, ren_uprS_wk_ren in C'. exact C'.
Qed.

Lemma usort_notP k : notP (usort k).
Proof. destruct k; cbn; auto. Qed.

Lemma fall_code_core G A A' B B' kA k : isty G A kA ->
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
  tyeq (fall_irrctx G A kA) (wk B) (ren (upr S) B) k ->
  tyeq (fall_irrctx G A' kA) (wk B') (ren (upr S) B') k ->
  VTmEqC G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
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
  assert (HA' : isty G A' kA).
  { unfold fall_irrctx in Hc'. pose proof (wf_inv_restr _ _ (tyeq_wf _ _ _ _ Hc')) as W2.
    exact (proj2 (wf_inv_var _ _ _ (proj1 (wf_inv_var _ _ _ W2)))). }
  pose proof (fall_cst_at _ _ _ _ _ _ _ _ HA Hc Hw Hp (VSubEqC_refl_l _ _ _ _ V) HAs (tyeq_refl _ _ _ HAs)) as C1.
  assert (EA'' : tyeq D (subst s' A') (subst s' A') kA) by (apply tyeq_refl; exact HA's).
  assert (Vr : VSubEqC D s' s' G) by exact (VSubEqC_refl_r _ _ _ _ Hp V).
  pose proof (fall_cst_at _ _ _ _ _ _ _ _ HA' Hc' Hw Hp Vr HA's EA'') as C2.
  unfold fall_irrctx in C1, C2.
  set (K := kpi kA k).
  pose proof (isty_sort _ K Hw) as HUK.
  exists (uPackC D (tsort K) (usort K) K). split.
  { apply LRCU; [exact Hw | exact Hp | apply usort_notP | apply redTy_refl; exact HUK | apply kle_refl]. }
  split; [cbn; split; [apply tyeq_refl; exact HUK | apply redTy_refl; exact HUK]|].
  pose proof (ty_fallform_adm _ _ _ _ _ TA1 TB1 C1) as T1.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ TB2 HA's (tyeq_sym _ _ _ _ EA)) as TB2'.
  pose proof (ty_fallform_adm _ _ _ _ _ TA2 TB2' C2) as T2.
  cbn. split; [exact T1|]. split; [exact T2|].
  split; [exact (cong_fall _ _ _ _ _ _ _ EAA EBB (tyeq_phase_sharp _ _ _ _ _ C1) (tyeq_phase_sharp _ _ _ _ _ C2))|].
  intros D' r w'. pose proof (wren_hpc _ _ _ _ w' Hp) as HpD'. pose proof (wren_wf _ _ _ w') as HwD'.
  destruct (NA D' r w') as (vA & nA1 & nA2). cbn [ren] in nA1, nA2.
  pose proof (ren_isty _ _ _ _ _ HAs w') as HAr. pose proof (ren_isty _ _ _ _ _ HA's w') as HA'r.
  pose proof (wren_up_isty _ _ _ _ _ HAr w') as w1.
  destruct (NB _ _ w1) as (vB & nB1 & nB2). cbn [ren] in nB1, nB2.
  pose proof (nfC_ctx _ _ _ _ _ _ _ _ nB2 HpD' HA'r (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EA) w')) as nB2'.
  pose proof (isty_sort _ K HwD') as HUK'.
  exists (tfall kA k vA vB). cbn [ren]. split.
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T1 w').
    + apply nfcC_fall; [apply kle_refl | exact nA1 | exact nB1 | exact (cst_ren _ _ _ _ _ _ _ w' HAs C1)].
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T2 w').
    + apply nfcC_fall; [apply kle_refl | exact nA2 | exact nB2' | exact (cst_ren _ _ _ _ _ _ _ w' HA's C2)].
Qed.

Lemma f_cong_fallC G A A' B B' kA k :
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
  tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  VTmEqC G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB TB Hc Hc'. pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ TB))) as HA.
  exact (fall_code_core _ _ _ _ _ _ _ HA VA VB Hc Hc').
Qed.

Lemma f_fallformC G A B kA k :
  typ G A (tsort kA) (usort kA) -> VTmC G A (tsort kA) (usort kA) ->
  VTmC (evar A kA :: G) B (tsort k) (usort k) ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  VTmC G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros TA VA VB Hc. exact (fall_code_core _ _ _ _ _ _ _ (decode _ _ _ TA) VA VB Hc Hc). Qed.
