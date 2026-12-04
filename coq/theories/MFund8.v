(** * Fundamental lemma, layer e: [Π] application, β, η. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund5
  MFund6 MFund7.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma ren_upr_id2 t : ren (upr (fun n => n)) t = t.
Proof. apply ren_var_id. intros [|n]; reflexivity. Qed.

Lemma rel_kpi2 kA kB : rel kB -> rel (kpi kA kB).
Proof. destruct kB; cbn; auto. Qed.

(** ** Application *)

Lemma f_cong_app2 G f f' a a' A B kA kB : VTmEq2 G f f' (tpi kA kB A B) (kpi kA kB) -> VTmEq2 G a a' A kA ->
  VTy2 (evar A kA :: G) B kB -> VTmEq2 G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB.
Proof.
  intros Vf Va VB. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VB (VTmEq_refl_l2 _ _ _ _ _ Va)) as VBa.
  vstart2. rewrite !subst_inst1. cbn [subst].
  destruct (VBa D s s' Hw Hp V) as [P0 (X0 & E0)]. rewrite !subst_inst1 in X0, E0.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp V) as (Tf & Tf' & Tff'). cbn [subst] in Tf, Tf', Tff'.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) Haa) as Vaa.
  destruct (VB _ _ _ Hw Hp Vaa) as [Pb (Xb & Eb)]. rewrite !subst_scons2 in Xb, Eb.
  pose proof (LRl_escEq2 _ _ _ _ _ _ Xb Eb) as Ebb.
  pose proof (ty_app _ _ _ _ _ _ _ Tf Ta HiB) as TF.
  pose proof (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ Tf' Ta' HiB) (tyeq_sym _ _ _ _ Ebb)) as TG.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ Tff' Taa' HiB) as TFG.
  destruct (rel_dec2 kB) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_kpi2 kA _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (pi_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & _ & Hff)]. cbn [subst] in Xf, Hff.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf PI Hff) as H. unfold piPack2 in H. cbn [pTmEq] in H.
  unfold funTmEq, funTm in H.
  destruct H as (_ & (_ & Hg) & _ & Hfg).
  destruct (Hg Hrk) as (_ & _ & Hg3). specialize (Hfg Hrk).
  pose proof (wren_id _ Hw) as wid.
  destruct (HPF D (fun n => n) wid) as [P1 (X1 & EP1)]. rewrite ren_id in X1.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XA X1 Haa) as Haa1.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X1 Haa1) as [ha hb].
  pose proof (PE_tm12 _ _ _ EP1 ha) as h. pose proof (PE_tm12 _ _ _ EP1 hb) as h'.
  pose proof (PE_tmeq12 _ _ _ _ EP1 Haa1) as Hab.
  assert (Hok : elimOk (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) (tapp kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a)).
  { unfold elimOk, codT. rewrite ren_id, ren_upr_id2. split.
    - intros f0 Hf0. exact (ty_app _ _ _ _ _ _ _ Hf0 Ta HiB).
    - intros f0 g0 Hfg0. exact (cong_app _ _ _ _ _ _ _ _ _ Hfg0 (eq_refl' _ _ _ _ Ta) HiB). }
  assert (Hok2 : elimOk2 (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) (tapp kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a) (subst s' a')).
  { unfold elimOk2, codT. rewrite ren_id, ren_upr_id2. intros f0 Hf0. split.
    - exact (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ Hf0 Ta' HiB) (tyeq_sym _ _ _ _ Ebb)).
    - exact (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf0) Taa' HiB). }
  pose proof (Hfg D (fun n => n) wid _ h Hok) as H1.
  pose proof (Hg3 D (fun n => n) wid _ _ h h' (or_intror Hab) Hok Hok2) as H2.
  destruct (HPG D (fun n => n) wid _ h) as [R (XR & ER)].
  pose proof (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H1) (PE_tmeq22 _ _ _ _ ER H2)) as H12.
  rewrite !ren_id in H12. rewrite ren_upr_id2 in XR.
  exists P0. splits2; [exact X0 | exact E0 | exact (pTmEq_irr2 _ _ _ _ _ _ _ _ XR X0 H12)].
Qed.

Lemma f_app2 G f a A B kA kB : VTm2 G f (tpi kA kB A B) (kpi kA kB) -> VTm2 G a A kA ->
  VTy2 (evar A kA :: G) B kB -> VTm2 G (tapp kB f a) (inst1 B a) kB.
Proof. apply f_cong_app2. Qed.

(** ** β *)

Lemma f_pi_beta2 G A b B a kA kB : VTm2 (evar A kA :: G) b B kB -> VTm2 G a A kA ->
  VTmEq2 G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB.
Proof.
  intros Vb Va. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vb Va) as Vba.
  vstart2. destruct (Vba D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 W) as (Tb & _).
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  assert (red : redTm D (subst s (tapp kB (tlam kB A b) a)) (subst s (inst1 b a)) (subst s (inst1 B a)) kB).
  { pose proof X0 as X0'. rewrite subst_inst1 in X0'.
    rewrite !subst_inst1. cbn [subst].
    apply (beta_redTm2 D (subst s A) (subst (ups s) b) (subst (ups s) B) kA kB (subst s a)); try assumption.
    apply tyeq_refl. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0'))). }
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** ** η *)

Lemma f_pi_eta2 G A B f g kA kB : VTy2 G A kA -> VTm2 G f (tpi kA kB A B) (kpi kA kB) ->
  VTm2 G g (tpi kA kB A B) (kpi kA kB) ->
  VTmEq2 (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
  VTmEq2 G f g (tpi kA kB A B) (kpi kA kB).
Proof.
  intros VA Vf Vg Ve. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VB.
  vstart2. destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Ef & _)]. cbn [subst] in Xf, Ef |- *.
  exists Pf. splits2; [exact Xf | exact Ef |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp Vl) as (Tf & _). cbn [subst] in Tf.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vg Hw Hp V) as (_ & Tg & _). cbn [subst] in Tg.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw1 Hp1 W) as (_ & _ & Tfg). cbn [subst] in Tfg.
  rewrite !subst_wk in Tfg.
  pose proof (pi_eta _ _ _ _ _ _ _ HiA Tf Tg Tfg) as TFG.
  destruct (rel_dec2 kB) as [Hr|Hr].
  2: { apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H => Hr (match kB as k return rel (kpi kA k) -> rel k with
          | kT _ => fun _ => I | kG _ => fun H => H | kP => fun H => H end H)) Xf Tf Tg TFG). }
  pose proof (rel_kpi2 kA _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (pi_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ PI Xf).
  destruct (Vf D s s Hw Hp Vl) as [Pf' (Xf' & _ & Hff)]. cbn [subst] in Xf', Hff.
  destruct (Vg D s s' Hw Hp V) as [Pg (Xg & _ & Hgg)]. cbn [subst] in Xg, Hgg.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf' PI Hff) as Hf. pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xg PI Hgg) as Hg.
  unfold piPack2 in Hf, Hg |- *. cbn [pTmEq] in Hf, Hg |- *. unfold funTmEq in Hf, Hg |- *.
  destruct Hf as (Hf1 & _). destruct Hg as (_ & Hg2 & _).
  splits2; [exact Hf1 | exact Hg2 | exact TFG |].
  intros _ E r w a h _.
  destruct (HPF E r w) as [P (X & EP)]. destruct (HPG E r w a h) as [R (XR & ER)].
  apply (PE_tmeq12 _ _ _ _ ER).
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r2 _ _ _ _ VE)) as [P2 (X2 & _)].
  pose proof (PE_tm22 _ _ _ EP h) as h0. rewrite ren_subst in X.
  pose proof (LRl_tmrefl2 _ _ _ _ _ _ X1 (pTm_irr2 _ _ _ _ _ _ _ X X1 h0)) as Ha.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 Ha) as V'.
  destruct (Ve E _ _ HwE HpE V') as [Q (Y & _ & HQ)].
  cbn [subst] in HQ. rewrite !subst_wk12, !shift_scons2 in HQ.
  rewrite <- !ren_subst in HQ. rewrite subst_kripke2 in Y.
  exact (pTmEq_irr2 _ _ _ _ _ _ _ _ Y XR HQ).
Qed.
