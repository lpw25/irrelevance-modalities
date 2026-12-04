(** * Fundamental lemma, layer e: equality structure, irrelevance, universes, cumulativity. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Type equality *)

Lemma f_tyeq_refl2 G A k : VTy2 G A k -> VTyEq2 G A A k.
Proof. intros VA. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)]. exists P, P. splits2; assumption. Qed.

Lemma f_tyeq_sym2 G A B k : VTyEq2 G A B k -> VTyEq2 G B A k.
Proof.
  intros VAB. vstart2.
  destruct (VAB D s s' Hw Hp V) as [P1 [Q1 (X1 & Y1 & E1)]].
  destruct (VAB D s' s Hw Hp (VSubEq_sym2 _ _ _ _ V)) as [P2 [Q2 (X2 & Y2 & E2)]].
  exists Q1, P1. splits2; [exact Y1 | exact X1 | exact (LRl_tysym2 _ _ _ _ _ _ _ X2 Y1 E2)].
Qed.

Lemma f_tyeq_trans2 G A B C k : VTyEq2 G A B k -> VTyEq2 G B C k -> VTyEq2 G A C k.
Proof.
  intros VAB VBC. vstart2.
  destruct (VAB D s s Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [P1 [Q1 (X1 & Y1 & E1)]].
  destruct (VBC D s s' Hw Hp V) as [P2 [Q2 (X2 & Y2 & E2)]].
  exists P1, Q2. splits2; [exact X1 | exact Y2|].
  pose proof (LRl_conv2 _ _ _ _ _ _ _ X1 X2 E1) as PE.
  exact (PE_eq12 _ _ _ (PackEq_sym2 _ _ PE) E2).
Qed.

(** ** Term equality *)

Lemma f_eq_refl2 G a A k : VTm2 G a A k -> VTmEq2 G a a A k.
Proof. intros H; exact H. Qed.

Lemma f_eq_sym2 G a b A k : VTmEq2 G a b A k -> VTmEq2 G b a A k.
Proof.
  intros Vab. vstart2.
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & E1 & _)].
  destruct (Vab D s' s Hw Hp (VSubEq_sym2 _ _ _ _ V)) as [P2 (X2 & E2 & H2)].
  exists P1. splits2; [exact X1 | exact E1|].
  apply (pTmEq_conv2 _ _ _ _ _ _ _ _ _ X2 X1 E2). eapply LRl_tmsym2; eassumption.
Qed.

Lemma f_eq_trans2 G a b c A k : VTmEq2 G a b A k -> VTmEq2 G b c A k -> VTmEq2 G a c A k.
Proof.
  intros Vab Vbc. vstart2.
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & E1 & H1)].
  destruct (Vbc D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [P2 (X2 & _ & H2)].
  exists P1. splits2; [exact X1 | exact E1|].
  pose proof (LRl_tysym2 _ _ _ _ _ _ _ X1 X2 E1) as E2.
  pose proof (pTmEq_conv2 _ _ _ _ _ _ _ _ _ X2 X1 E2 H2) as H2'.
  eapply LRl_tmtrans2; eassumption.
Qed.

(** ** Irrelevance *)

Lemma VTm_typ_r2 G t A k D s s' : VTm2 G t A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  forall P, LRl2 (rank k) D (subst s A) k P -> typ D (subst s' t) (subst s A) k.
Proof.
  intros Vt Hw Hp V P X. destruct (Vt D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X1 H1) as [_ H]. eapply LRl_escTm2; eassumption.
Qed.

Lemma VTm_typ_l2 G t A k D s s' : VTm2 G t A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  forall P, LRl2 (rank k) D (subst s A) k P -> typ D (subst s t) (subst s A) k.
Proof.
  intros Vt Hw Hp V P X. destruct (Vt D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X1 H1) as [H _]. eapply LRl_escTm2; eassumption.
Qed.

Lemma f_prop_irr2 G a b A : haspred G Pc -> VTy2 G A kP -> VTm2 G a A kP -> VTm2 G b A kP -> VTmEq2 G a b A kP.
Proof.
  intros Hc VA Va Vb. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits2; [exact X | exact E|].
  pose proof (VTm_typ_l2 _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r2 _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel kP => H) X Ha Hb).
  apply prop_irr; try assumption.
  - exact (VSubEq_haspred2 _ _ _ _ _ V Hc).
  - exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))).
Qed.

Lemma f_ghost_irr2 G a b A i : haspred G Pe -> VTy2 G A (kG i) -> VTm2 G a A (kG i) -> VTm2 G b A (kG i) ->
  VTmEq2 G a b A (kG i).
Proof.
  intros _ VA Va Vb. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits2; [exact X | exact E|].
  pose proof (VTm_typ_l2 _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r2 _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel (kG i) => H) X Ha Hb).
  apply ghost_irr; try assumption. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))).
Qed.

(** ** Sorts *)

Lemma f_sort2 G k : VTm2 G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof.
  vstart2. cbn. pose proof (univ_LR02 D k Hw Hp) as U.
  apply (univ_intro2 D (usort k) (tsort k) (tsort k) _ _ Hw Hp U U (LRl_tyrefl2 _ _ _ _ _ U));
    [exact (typ_sort2 D k Hw) | exact (typ_sort2 D k Hw) | apply eq_refl'; exact (typ_sort2 D k Hw)].
Qed.

Lemma f_typeform2 G i : VTm2 G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. exact (f_sort2 G (kT i)). Qed.
Lemma f_ghostform2 G i : VTm2 G (tsort (kG i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. exact (f_sort2 G (kG i)). Qed.
Lemma f_propform2 G : VTm2 G (tsort kP) (tsort (kG 0)) (usort (kG 0)).
Proof. exact (f_sort2 G kP). Qed.

(** ** Cumulativity of packs at a larger sort *)

Lemma LRl_lift2 k k' D A P : kle k k' -> LRl2 (rank k) D A k P ->
  exists P', LRl2 (rank k') D A k' P' /\ PackSub2 P P'.
Proof.
  intros Hkk X. destruct (LRl_cumul2 _ _ _ _ _ _ X Hkk) as [Q (Y & S)].
  destruct (LRl_mono2 (rank k) (rank k') _ _ _ _ (rank_kle2 _ _ Hkk) Y) as [Q' (Y' & E)].
  exists Q'. split; [exact Y'|]. destruct S as (S1 & S2 & S3). destruct E as (E1 & E2 & E3).
  split; [|split]; intros; [apply E1, S1 | apply E2, S2 | apply E3, S3]; assumption.
Qed.

Lemma f_eq_lift2 G a b A k k' : kle k k' -> VTmEq2 G a b A k -> VTmEq2 G a b A k'.
Proof.
  intros Hkk Vab. vstart2. destruct (Vab D s s' Hw Hp V) as [P (X & E & H)].
  destruct (LRl_lift2 _ _ _ _ _ Hkk X) as [P' (X' & S1 & _ & S3)].
  exists P'. splits2; [exact X' | apply S1; exact E | apply S3; exact H].
Qed.

Lemma kle_S_T2 i : kle (kT i) (kT (S i)). Proof. cbn; lia. Qed.
Lemma kle_S_G2 i : kle (kG i) (kG (S i)). Proof. cbn; lia. Qed.

Lemma f_liftT2 G t A i : VTm2 G t A (kT i) -> VTm2 G t A (kT (S i)).
Proof. apply f_eq_lift2, kle_S_T2. Qed.
Lemma f_liftG2 G t A i : VTm2 G t A (kG i) -> VTm2 G t A (kG (S i)).
Proof. apply f_eq_lift2, kle_S_G2. Qed.
Lemma f_eq_liftT2 G a b A i : VTmEq2 G a b A (kT i) -> VTmEq2 G a b A (kT (S i)).
Proof. apply f_eq_lift2, kle_S_T2. Qed.
Lemma f_eq_liftG2 G a b A i : VTmEq2 G a b A (kG i) -> VTmEq2 G a b A (kG (S i)).
Proof. apply f_eq_lift2, kle_S_G2. Qed.

(** ** Cumulativity of universes *)

Lemma univ_cumul2 D k k' X Y P : notP k -> kle k k' ->
  LRl2 (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  typ D X (tsort k') (usort k') -> typ D Y (tsort k') (usort k') -> tmeq D X Y (tsort k') (usort k') ->
  exists P', LRl2 (rank (usort k')) D (tsort k') (usort k') P' /\ pEq P' (tsort k') /\ pTmEq P' X Y.
Proof.
  intros Hk Hkk XP H HX HY HXY. destruct (LRl_wf2 _ _ _ _ _ XP) as (Hw & Hp & _).
  assert (Hr : rel (usort k)) by (destruct k; cbn in *; auto).
  destruct (univ_elem2 _ _ _ _ _ Hr XP H) as [P0 (X0 & E0 & [P1 X1])].
  destruct (LRl_lift2 _ _ _ _ _ Hkk X0) as [Q0 (Y0 & S0 & _)].
  destruct (LRl_lift2 _ _ _ _ _ Hkk X1) as [Q1 (Y1 & _)].
  apply (univ_intro2 D k' X Y Q0 Q1 Hw Hp Y0 Y1 (S0 _ E0) HX HY HXY).
Qed.

Lemma f_eq_cumul2 G A B k k' : notP k -> kle k k' ->
  (forall D a, typ D a (tsort k) (usort k) -> typ D a (tsort k') (usort k')) ->
  (forall D a b, tmeq D a b (tsort k) (usort k) -> tmeq D a b (tsort k') (usort k')) ->
  VTmEq2 G A B (tsort k) (usort k) -> VTmEq2 G A B (tsort k') (usort k').
Proof.
  intros Hk Hkk Ht Hq2 VAB. vstart2. destruct (VAB D s s' Hw Hp V) as [P (X & _ & H)]. cbn in X |- *.
  destruct (univ_esc2 _ _ _ _ _ X H) as (H1 & H2 & H3).
  exact (univ_cumul2 D k k' _ _ P Hk Hkk X H (Ht _ _ H1) (Ht _ _ H2) (Hq2 _ _ _ H3)).
Qed.

Lemma f_eq_cumulT2 G A B i : VTmEq2 G A B (tsort (kT i)) (usort (kT i)) ->
  VTmEq2 G A B (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply f_eq_cumul2; [exact I | apply kle_S_T2 | intros; apply ty_cumulT; assumption | intros; apply eq_cumulT; assumption]. Qed.
Lemma f_eq_cumulG2 G A B i : VTmEq2 G A B (tsort (kG i)) (usort (kG i)) ->
  VTmEq2 G A B (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply f_eq_cumul2; [exact I | apply kle_S_G2 | intros; apply ty_cumulG; assumption | intros; apply eq_cumulG; assumption]. Qed.
Lemma f_cumulT2 G A i : VTm2 G A (tsort (kT i)) (usort (kT i)) -> VTm2 G A (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply f_eq_cumulT2. Qed.
Lemma f_cumulG2 G A i : VTm2 G A (tsort (kG i)) (usort (kG i)) -> VTm2 G A (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply f_eq_cumulG2. Qed.
