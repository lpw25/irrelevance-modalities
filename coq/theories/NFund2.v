(** * Fundamental lemma, layer e: equality structure, irrelevance, universes, cumulativity. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Type equality *)

Lemma f_tyeq_refl G A k : VTy G A k -> VTyEq G A A k.
Proof. intros VA. vstart. destruct (VA D s s' Hw Hp V) as [P (X & E)]. exists P, P. splits; assumption. Qed.

Lemma f_tyeq_sym G A B k : VTyEq G A B k -> VTyEq G B A k.
Proof.
  intros VAB. vstart.
  destruct (VAB D s s' Hw Hp V) as [P1 [Q1 (X1 & Y1 & E1)]].
  destruct (VAB D s' s Hw Hp (VSubEq_sym _ _ _ _ V)) as [P2 [Q2 (X2 & Y2 & E2)]].
  exists Q1, P1. splits; [exact Y1 | exact X1 | exact (LRl_tysym _ _ _ _ _ _ _ X2 Y1 E2)].
Qed.

Lemma f_tyeq_trans G A B C k : VTyEq G A B k -> VTyEq G B C k -> VTyEq G A C k.
Proof.
  intros VAB VBC. vstart.
  destruct (VAB D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [P1 [Q1 (X1 & Y1 & E1)]].
  destruct (VBC D s s' Hw Hp V) as [P2 [Q2 (X2 & Y2 & E2)]].
  exists P1, Q2. splits; [exact X1 | exact Y2|].
  pose proof (LRl_conv _ _ _ _ _ _ _ X1 X2 E1) as PE.
  exact (PE_eq1 _ _ _ (PackEq_sym _ _ PE) E2).
Qed.

(** ** Term equality *)

Lemma f_eq_refl G a A k : VTm G a A k -> VTmEq G a a A k.
Proof. intros H; exact H. Qed.

Lemma f_eq_sym G a b A k : VTmEq G a b A k -> VTmEq G b a A k.
Proof.
  intros Vab. vstart.
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & E1 & _)].
  destruct (Vab D s' s Hw Hp (VSubEq_sym _ _ _ _ V)) as [P2 (X2 & E2 & H2)].
  exists P1. splits; [exact X1 | exact E1|].
  apply (pTmEq_conv _ _ _ _ _ _ _ _ _ X2 X1 E2). eapply LRl_tmsym; eassumption.
Qed.

Lemma f_eq_trans G a b c A k : VTmEq G a b A k -> VTmEq G b c A k -> VTmEq G a c A k.
Proof.
  intros Vab Vbc. vstart.
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & E1 & H1)].
  destruct (Vbc D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P2 (X2 & _ & H2)].
  exists P1. splits; [exact X1 | exact E1|].
  pose proof (LRl_tysym _ _ _ _ _ _ _ X1 X2 E1) as E2.
  pose proof (pTmEq_conv _ _ _ _ _ _ _ _ _ X2 X1 E2 H2) as H2'.
  eapply LRl_tmtrans; eassumption.
Qed.

(** ** Irrelevance *)

Lemma VTm_typ_r G t A k D s s' : VTm G t A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  forall P, LRl (rank k) D (subst s A) k P -> typ D (subst s' t) (subst s A) k.
Proof.
  intros Vt Hw Hp V P X. destruct (Vt D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 H1) as [_ H]. eapply LRl_escTm; eassumption.
Qed.

Lemma VTm_typ_l G t A k D s s' : VTm G t A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  forall P, LRl (rank k) D (subst s A) k P -> typ D (subst s t) (subst s A) k.
Proof.
  intros Vt Hw Hp V P X. destruct (Vt D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 H1) as [H _]. eapply LRl_escTm; eassumption.
Qed.

Lemma f_prop_irr G a b A : haspred G Pc -> VTy G A kP -> VTm G a A kP -> VTm G b A kP -> VTmEq G a b A kP.
Proof.
  intros Hc VA Va Vb. vstart. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits; [exact X | exact E|].
  pose proof (VTm_typ_l _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ (fun H : rel kP => H) X Ha Hb).
  apply prop_irr; try assumption.
  - exact (VSubEq_haspred _ _ _ _ _ V Hc).
  - exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

Lemma f_ghost_irr G a b A i : haspred G Pe -> VTy G A (kG i) -> VTm G a A (kG i) -> VTm G b A (kG i) ->
  VTmEq G a b A (kG i).
Proof.
  intros _ VA Va Vb. vstart. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits; [exact X | exact E|].
  pose proof (VTm_typ_l _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ (fun H : rel (kG i) => H) X Ha Hb).
  apply ghost_irr; try assumption. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

(** ** Sorts *)

Lemma f_sort G k : VTm G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof.
  vstart. cbn. pose proof (univ_LR0 D k Hw Hp) as U.
  apply (univ_intro D (usort k) (tsort k) (tsort k) _ _ Hw Hp U U (LRl_tyrefl _ _ _ _ _ U));
    [exact (typ_sort D k Hw) | exact (typ_sort D k Hw) | apply eq_refl'; exact (typ_sort D k Hw)].
Qed.

Lemma f_typeform G i : VTm G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. exact (f_sort G (kT i)). Qed.
Lemma f_ghostform G i : VTm G (tsort (kG i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. exact (f_sort G (kG i)). Qed.
Lemma f_propform G : VTm G (tsort kP) (tsort (kG 0)) (usort (kG 0)).
Proof. exact (f_sort G kP). Qed.

(** ** Cumulativity of packs at a larger sort *)

Lemma LRl_lift k k' D A P : kle k k' -> LRl (rank k) D A k P ->
  exists P', LRl (rank k') D A k' P' /\ PackSub P P'.
Proof.
  intros Hkk X. destruct (LRl_cumul _ _ _ _ _ _ X Hkk) as [Q (Y & S)].
  destruct (LRl_mono (rank k) (rank k') _ _ _ _ (rank_kle _ _ Hkk) Y) as [Q' (Y' & E)].
  exists Q'. split; [exact Y'|]. destruct S as (S1 & S2 & S3). destruct E as (E1 & E2 & E3).
  split; [|split]; intros; [apply E1, S1 | apply E2, S2 | apply E3, S3]; assumption.
Qed.

Lemma f_eq_lift G a b A k k' : kle k k' -> VTmEq G a b A k -> VTmEq G a b A k'.
Proof.
  intros Hkk Vab. vstart. destruct (Vab D s s' Hw Hp V) as [P (X & E & H)].
  destruct (LRl_lift _ _ _ _ _ Hkk X) as [P' (X' & S1 & _ & S3)].
  exists P'. splits; [exact X' | apply S1; exact E | apply S3; exact H].
Qed.

Lemma kle_S_T i : kle (kT i) (kT (S i)). Proof. cbn; lia. Qed.
Lemma kle_S_G i : kle (kG i) (kG (S i)). Proof. cbn; lia. Qed.

Lemma f_liftT G t A i : VTm G t A (kT i) -> VTm G t A (kT (S i)).
Proof. apply f_eq_lift, kle_S_T. Qed.
Lemma f_liftG G t A i : VTm G t A (kG i) -> VTm G t A (kG (S i)).
Proof. apply f_eq_lift, kle_S_G. Qed.
Lemma f_eq_liftT G a b A i : VTmEq G a b A (kT i) -> VTmEq G a b A (kT (S i)).
Proof. apply f_eq_lift, kle_S_T. Qed.
Lemma f_eq_liftG G a b A i : VTmEq G a b A (kG i) -> VTmEq G a b A (kG (S i)).
Proof. apply f_eq_lift, kle_S_G. Qed.

(** ** Cumulativity of universes *)

Lemma univ_cumul D k k' X Y P : notP k -> kle k k' ->
  LRl (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  typ D X (tsort k') (usort k') -> typ D Y (tsort k') (usort k') -> tmeq D X Y (tsort k') (usort k') ->
  exists P', LRl (rank (usort k')) D (tsort k') (usort k') P' /\ pEq P' (tsort k') /\ pTmEq P' X Y.
Proof.
  intros Hk Hkk XP H HX HY HXY. destruct (LRl_wf _ _ _ _ _ XP) as (Hw & Hp & _).
  assert (Hr : rel (usort k)) by (destruct k; cbn in *; auto).
  destruct (univ_elem _ _ _ _ _ Hr XP H) as [P0 (X0 & E0 & [P1 X1])].
  destruct (LRl_lift _ _ _ _ _ Hkk X0) as [Q0 (Y0 & S0 & _)].
  destruct (LRl_lift _ _ _ _ _ Hkk X1) as [Q1 (Y1 & _)].
  apply (univ_intro D k' X Y Q0 Q1 Hw Hp Y0 Y1 (S0 _ E0) HX HY HXY).
Qed.

Lemma f_eq_cumul G A B k k' : notP k -> kle k k' ->
  (forall D a, typ D a (tsort k) (usort k) -> typ D a (tsort k') (usort k')) ->
  (forall D a b, tmeq D a b (tsort k) (usort k) -> tmeq D a b (tsort k') (usort k')) ->
  VTmEq G A B (tsort k) (usort k) -> VTmEq G A B (tsort k') (usort k').
Proof.
  intros Hk Hkk Ht Hq VAB. vstart. destruct (VAB D s s' Hw Hp V) as [P (X & _ & H)]. cbn in X |- *.
  destruct (univ_esc _ _ _ _ _ X H) as (H1 & H2 & H3).
  exact (univ_cumul D k k' _ _ P Hk Hkk X H (Ht _ _ H1) (Ht _ _ H2) (Hq _ _ _ H3)).
Qed.

Lemma f_eq_cumulT G A B i : VTmEq G A B (tsort (kT i)) (usort (kT i)) ->
  VTmEq G A B (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply f_eq_cumul; [exact I | apply kle_S_T | intros; apply ty_cumulT; assumption | intros; apply eq_cumulT; assumption]. Qed.
Lemma f_eq_cumulG G A B i : VTmEq G A B (tsort (kG i)) (usort (kG i)) ->
  VTmEq G A B (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply f_eq_cumul; [exact I | apply kle_S_G | intros; apply ty_cumulG; assumption | intros; apply eq_cumulG; assumption]. Qed.
Lemma f_cumulT G A i : VTm G A (tsort (kT i)) (usort (kT i)) -> VTm G A (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply f_eq_cumulT. Qed.
Lemma f_cumulG G A i : VTm G A (tsort (kG i)) (usort (kG i)) -> VTm G A (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply f_eq_cumulG. Qed.
