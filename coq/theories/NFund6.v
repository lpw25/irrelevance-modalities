(** * Fundamental lemma, layer S: sums, identity types, [○], [●]; types at a substitution. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund5.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Codes at a substitution *)

Definition CodeAt D X Y k : Prop :=
  typ D X (tsort k) (usort k) /\ typ D Y (tsort k) (usort k) /\ tmeq D X Y (tsort k) (usort k) /\
  exists P, LRl (rank k) D X k P /\ pEq P Y.

Ltac splits ::= repeat match goal with |- _ /\ _ => split | |- CodeAt _ _ _ _ => unfold CodeAt end.

Lemma code_intro G X Y k :
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G -> CodeAt D (subst s X) (subst s' Y) k) ->
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G -> CodeAt D (subst s Y) (subst s' Y) k) ->
  VTmEq G X Y (tsort k) (usort k).
Proof.
  intros H H'. vstart. cbn [subst].
  destruct (H D s s' Hw Hp V) as (TX & TY & TXY & P0 & X0 & E0).
  destruct (H' D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as (_ & _ & _ & P1 & X1 & _).
  exact (univ_intro D k _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma VCode_at G A A' k : VTmEq G A A' (tsort k) (usort k) ->
  forall D s s', wf D -> haspred D -> VSubEq D s s' G -> CodeAt D (subst s A) (subst s' A') k.
Proof.
  intros VA D s s' Hw Hp V.
  destruct (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp V) as (H1 & H2 & H3). cbn [subst] in H1, H2, H3.
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_decode _ _ _ _ VA) Hw Hp V) as [P (X & E & _)].
  splits; try assumption. exists P. split; assumption.
Qed.

Lemma VTm_in G a a' A k D s s' L PA : VTmEq G a a' A k -> wf D -> haspred D -> VSubEq D s s' G ->
  rank k <= L -> LRl L D (subst s A) k PA -> pTmEq PA (subst s a) (subst s' a').
Proof.
  intros Va Hw Hp V HL X. destruct (Va D s s' Hw Hp V) as [P (XP & _ & H)].
  destruct (LRl_mono _ _ _ _ _ _ HL XP) as [Q (Y & E)].
  apply (PE_tmeq1 _ _ _ _ (LRl_irrel _ _ _ _ _ _ Y X)). apply (PE_tmeq1 _ _ _ _ E). exact H.
Qed.

Lemma VTm_conv_r G a a' A A' k : VTmEq G a a' A k -> VTmEq G A A' (tsort k) (usort k) -> VTm G a' A' k.
Proof. intros Va VA. exact (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Va) (f_tyeq_decode _ _ _ _ VA)). Qed.

Lemma elem_at L D A k PA a a' : LRl L D A k PA -> pTmEq PA a a' ->
  typ D a A k /\ typ D a' A k /\ tmeq D a a' A k /\ pTm PA a /\ pTm PA a'.
Proof.
  intros X H. destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [h h'].
  splits; [eapply LRl_escTm | eapply LRl_escTm | eapply LRl_escTmEq | |]; eassumption.
Qed.

(** ** Types at a substitution *)

Definition TyAt D X Y k : Prop :=
  isty D X k /\ isty D Y k /\ tyeq D X Y k /\ exists P, LRl (rank k) D X k P /\ pEq P Y.

Ltac splits ::= repeat match goal with
  | |- _ /\ _ => split | |- CodeAt _ _ _ _ => unfold CodeAt | |- TyAt _ _ _ _ => unfold TyAt end.

Lemma ty_intro G X Y k :
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G -> TyAt D (subst s X) (subst s' Y) k) ->
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G -> TyAt D (subst s Y) (subst s' Y) k) ->
  VTyEq G X Y k.
Proof.
  intros H H'. vstart.
  destruct (H D s s' Hw Hp V) as (_ & _ & _ & P0 & X0 & E0).
  destruct (H' D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as (_ & _ & _ & P1 & X1 & _).
  exists P0, P1. splits; assumption.
Qed.

Lemma VTy_at G A A' k : VTyEq G A A' k ->
  forall D s s', wf D -> haspred D -> VSubEq D s s' G -> TyAt D (subst s A) (subst s' A') k.
Proof.
  intros VA D s s' Hw Hp V. destruct (VTyEq_at _ _ _ _ _ _ _ VA Hw Hp V) as [P (X & E & _ & H1 & H2 & H3)].
  splits; try assumption. exists P. split; assumption.
Qed.

Lemma CodeAt_TyAt D X Y k : CodeAt D X Y k -> TyAt D X Y k.
Proof.
  intros (HX & HY & HXY & P & XP & EP). splits; [apply decode; exact HX | apply decode; exact HY | apply tyeq_decode; exact HXY |].
  exists P. split; assumption.
Qed.

Lemma TyAt_code D X Y k : typ D X (tsort k) (usort k) -> typ D Y (tsort k) (usort k) ->
  tmeq D X Y (tsort k) (usort k) -> TyAt D X Y k -> CodeAt D X Y k.
Proof. intros HX HY HXY (_ & _ & _ & P & XP & EP). splits; try assumption. exists P. split; assumption. Qed.

(** Expanding both sides by shape reduction. *)
Lemma TyAt_red D X X' Y Y' k : TyAt D X Y k -> redTy D X' X k -> redTy D Y' Y k -> TyAt D X' Y' k.
Proof.
  intros (HX & HY & HXY & P & XP & EP) RX RY.
  destruct (LRl_antired_ty _ _ _ _ _ XP _ RX) as [P' (XP' & E')].
  pose proof (LRl_conv _ _ _ _ _ _ _ XP XP' E') as C.
  splits; [exact (proj1 (proj2 RX)) | exact (proj1 (proj2 RY)) |
           eapply tyeq_trans; [exact (proj2 (proj2 (proj2 RX))) | eapply tyeq_trans; [exact HXY | apply tyeq_sym; exact (proj2 (proj2 (proj2 RY)))]] |].
  exists P'. split; [exact XP'|]. apply (PE_eq1 _ _ _ C). exact (LRl_pEq_anti _ _ _ _ _ _ _ XP EP RY).
Qed.

(** Under [¶] all propositions are equal types. *)
Lemma prop_TyAt D X Y : wf D -> haspred D -> isty D X kP -> isty D Y kP -> TyAt D X Y kP.
Proof.
  intros Hw Hp HX HY. assert (E : tyeq D X Y kP) by (apply tyeq_prop_collapse; assumption).
  splits; try assumption. apply prop_LR; assumption.
Qed.

Lemma VTy_isty G A k D s s' : VTy G A k -> wf D -> haspred D -> VSubEq D s s' G -> isty D (subst s A) k.
Proof. intros VA Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))). Qed.

(** ** Valid types from valid terms and equalities *)

Lemma VTm_VTy G t u A k : VTmEq G t u A k -> VTy G A k.
Proof. intros Vt. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & E & _)]. exists P. split; assumption. Qed.

Lemma VTyEq_VTy G A B k : VTyEq G A B k -> VTy G A k.
Proof.
  intros VAB. vstart. destruct (VTyEq_at _ _ _ _ _ _ _ VAB Hw Hp V) as [P (X & _ & E & _)].
  exists P. split; assumption.
Qed.

Lemma VTyEq_VTy_r G A B k : VTyEq G A B k -> VTy G B k.
Proof. intros VAB. exact (VTyEq_VTy _ _ _ _ (f_tyeq_sym _ _ _ _ VAB)). Qed.

(** Types that reduce to a valid type are equal to it. *)
Definition RedTyAt G X X' k : Prop := forall D s s', wf D -> haspred D -> VSubEq D s s' G ->
  redTy D (subst s X) (subst s X') k.

Lemma f_tyeq_red G X X' k : RedTyAt G X X' k -> VTy G X' k -> VTyEq G X X' k.
Proof.
  intros R VX. pose proof (f_tyeq_refl _ _ _ VX) as VXX.
  apply ty_intro; intros D s s' Hw Hp V.
  - apply (TyAt_red _ _ _ _ _ _ (VTy_at _ _ _ _ VXX D s s' Hw Hp V)); [exact (R D s s' Hw Hp V)|].
    apply redTy_refl. exact (VTy_isty _ _ _ _ _ _ VX Hw Hp (VSubEq_refl_r _ _ _ _ V)).
  - exact (VTy_at _ _ _ _ VXX D s s' Hw Hp V).
Qed.

(** A type equality between codes that are equal as codes at every
    substitution is a code equality. *)
Lemma code_of_ty G X Y k : VTyEq G X Y k ->
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G ->
     typ D (subst s X) (tsort k) (usort k) /\ typ D (subst s' Y) (tsort k) (usort k) /\
     tmeq D (subst s X) (subst s' Y) (tsort k) (usort k)) ->
  VTmEq G X Y (tsort k) (usort k).
Proof.
  intros VE H. pose proof (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VE) VE) as VYY.
  apply code_intro; intros D s s' Hw Hp V.
  - destruct (H D s s' Hw Hp V) as (T1 & T2 & T3). apply TyAt_code; try assumption.
    exact (VTy_at _ _ _ _ VE D s s' Hw Hp V).
  - destruct (H D s s' Hw Hp V) as (_ & T2 & T3).
    destruct (H D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as (_ & T1 & T4).
    apply TyAt_code; [exact T1 | exact T2 | eapply eq_trans; [apply eq_sym; exact T4 | exact T3] |].
    exact (VTy_at _ _ _ _ VYY D s s' Hw Hp V).
Qed.

(** Cumulativity of type equality. *)
Lemma f_tyeq_lift G A B k k' : kle k k' -> VTyEq G A B k -> VTyEq G A B k'.
Proof.
  intros Hkk VAB. vstart. destruct (VAB D s s' Hw Hp V) as [P [Q (X & Y & E)]].
  destruct (LRl_lift _ _ _ _ _ Hkk X) as [P' (X' & S1 & _)].
  destruct (LRl_lift _ _ _ _ _ Hkk Y) as [Q' (Y' & _)].
  exists P', Q'. splits; [exact X' | exact Y' | apply S1; exact E].
Qed.

Lemma f_isty_lift G A k k' : kle k k' -> VTy G A k -> VTy G A k'.
Proof.
  intros Hkk VA. exact (VTyEq_VTy _ _ _ _ (f_tyeq_lift _ _ _ _ _ Hkk (f_tyeq_refl _ _ _ VA))).
Qed.

Lemma f_tyeq_prop G A B : VTy G A kP -> VTy G B kP -> VTyEq G A B kP.
Proof.
  intros VA VB. apply ty_intro; intros D s s' Hw Hp V; apply prop_TyAt; try assumption;
    eapply VTy_isty; try eassumption; first [exact (VSubEq_refl_l _ _ _ _ V) | exact (VSubEq_refl_r _ _ _ _ V)].
Qed.

(** ** Sums *)

Lemma LRl_sum l G A k k0 A1 A2 P1 P2 : wf G -> haspred G -> notP k -> redTy G A (tsum k0 A1 A2) k ->
  kle k0 k -> LRl l G A1 k0 P1 -> LRl l G A2 k0 P2 -> LRl l G A k (sumPack G A k P1 k0 P2 A1 A2).
Proof. intros. destruct l; cbn in *; apply LRsum; assumption. Qed.

Lemma sum_at D k A A' B B' : wf D -> haspred D -> sumsort k -> CodeAt D A A' k -> CodeAt D B B' k ->
  CodeAt D (tsum k A B) (tsum k A' B') k.
Proof.
  intros Hw Hp Hk (HA & HA' & HAA & PA & XA & EA) (HB & HB' & HBB & PB & XB & EB).
  pose proof (ty_sumform _ _ _ _ Hk HA HB) as TX. pose proof (ty_sumform _ _ _ _ Hk HA' HB') as TY.
  pose proof (cong_sum _ _ _ _ _ _ Hk HAA HBB) as TXY.
  splits; [exact TX | exact TY | exact TXY |].
  exists (sumPack D (tsum k A B) k PA k PB A B). split.
  - apply LRl_sum; try assumption.
    + apply redTy_refl, decode, TX.
    + apply kle_refl.
  - cbn. split; [apply tyeq_decode; exact TXY|]. exists A', B'.
    splits; [apply redTy_refl, decode, TY | exact EA | exact EB].
Qed.

Lemma sum_ty_at D k A A' B B' : wf D -> haspred D -> notP k ->
  isty D (tsum k A B) k -> isty D (tsum k A' B') k -> TyAt D A A' k -> TyAt D B B' k ->
  TyAt D (tsum k A B) (tsum k A' B') k.
Proof.
  intros Hw Hp Hk HX HY (HA & HA' & HAA & PA & XA & EA) (HB & HB' & HBB & PB & XB & EB).
  assert (E : tyeq D (tsum k A B) (tsum k A' B') k) by (apply tyeq_sum; assumption).
  splits; try assumption.
  exists (sumPack D (tsum k A B) k PA k PB A B). split.
  - apply LRl_sum; try assumption; [apply redTy_refl; exact HX | apply kle_refl].
  - cbn. split; [exact E|]. exists A', B'. splits; [apply redTy_refl; exact HY | exact EA | exact EB].
Qed.

Lemma f_tyeq_sum G A A' B B' k : VTyEq G A A' k -> VTyEq G B B' k ->
  VTy G (tsum k A B) k -> VTy G (tsum k A' B') k -> VTyEq G (tsum k A B) (tsum k A' B') k.
Proof.
  intros VA VB VX VY. destruct (notP_dec k) as [Hk| ->]; [|apply f_tyeq_prop; assumption].
  apply ty_intro; intros D s s' Hw Hp V; cbn [subst]; apply sum_ty_at; try assumption.
  - exact (VTy_isty _ _ _ _ _ _ VX Hw Hp V).
  - exact (VTy_isty _ _ _ _ _ _ VY Hw Hp (VSubEq_refl_r _ _ _ _ V)).
  - exact (VTy_at _ _ _ _ VA D s s' Hw Hp V).
  - exact (VTy_at _ _ _ _ VB D s s' Hw Hp V).
  - exact (VTy_isty _ _ _ _ _ _ VY Hw Hp (VSubEq_refl_l _ _ _ _ V)).
  - exact (VTy_isty _ _ _ _ _ _ VY Hw Hp (VSubEq_refl_r _ _ _ _ V)).
  - exact (VTy_at _ _ _ _ (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VA) VA) D s s' Hw Hp V).
  - exact (VTy_at _ _ _ _ (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VB) VB) D s s' Hw Hp V).
Qed.

Lemma f_cong_sum G A A' B B' k : sumsort k ->
  VTmEq G A A' (tsort k) (usort k) -> VTmEq G B B' (tsort k) (usort k) ->
  VTmEq G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Proof.
  intros Hk VA VB. apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply sum_at; try assumption.
  - exact (VCode_at _ _ _ _ VA D s s' Hw Hp V).
  - exact (VCode_at _ _ _ _ VB D s s' Hw Hp V).
  - exact (VCode_at G A' A' k (VTmEq_refl_r _ _ _ _ _ VA) D s s' Hw Hp V).
  - exact (VCode_at G B' B' k (VTmEq_refl_r _ _ _ _ _ VB) D s s' Hw Hp V).
Qed.

Lemma f_sumform G A B k : sumsort k -> VTm G A (tsort k) (usort k) -> VTm G B (tsort k) (usort k) ->
  VTm G (tsum k A B) (tsort k) (usort k).
Proof. apply f_cong_sum. Qed.

(** ** Identity types *)

Lemma LRl_id l G A k kA A0 a b PA : wf G -> haspred G -> notP k -> redTy G A (tid kA A0 a b) k ->
  kle (kT (lvl kA)) k -> LRl l G A0 kA PA -> pTm PA a -> pTm PA b -> LRl l G A k (idPack G A k PA kA A0 a b).
Proof. intros. destruct l; cbn in *; apply LRid; assumption. Qed.

Lemma rank_lvl k : rank k <= rank (kT (lvl k)).
Proof. destruct k; cbn; lia. Qed.

Lemma id_at D k A A' a a' b b' : wf D -> haspred D -> CodeAt D A A' k ->
  (forall L PA, rank k <= L -> LRl L D A k PA -> pTmEq PA a a') ->
  (forall L PA, rank k <= L -> LRl L D A k PA -> pTmEq PA b b') ->
  CodeAt D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA) Ha Hb.
  destruct (LRl_mono _ _ _ _ _ _ (rank_lvl k) XA) as [QA (YA & EQ)].
  pose proof (Ha _ _ (rank_lvl k) YA) as Haa. pose proof (Hb _ _ (rank_lvl k) YA) as Hbb.
  destruct (elem_at _ _ _ _ _ _ _ YA Haa) as (ta & ta' & taa & ha & _).
  destruct (elem_at _ _ _ _ _ _ _ YA Hbb) as (tb & tb' & tbb & hb & _).
  pose proof (tyeq_decode _ _ _ _ HAA) as EAA.
  pose proof (ty_idform _ _ _ _ _ HA ta tb) as TX.
  pose proof (ty_idform _ _ _ _ _ HA' (ty_conv _ _ _ _ _ ta' EAA) (ty_conv _ _ _ _ _ tb' EAA)) as TY.
  pose proof (cong_id _ _ _ _ _ _ _ _ HAA taa tbb) as TXY.
  splits; [exact TX | exact TY | exact TXY |].
  exists (idPack D (tid k A a b) (kT (lvl k)) QA k A a b). split.
  - apply LRl_id; try assumption; [exact I | apply redTy_refl, decode, TX | apply kle_refl].
  - cbn. split; [apply tyeq_decode; exact TXY|]. exists A', a', b'.
    splits; [apply redTy_refl, decode, TY | exact (PE_eq1 _ _ _ EQ EA) | exact Haa | exact Hbb].
Qed.

Lemma id_ty_at D k A A' a a' b b' : wf D -> haspred D -> TyAt D A A' k ->
  (forall L PA, rank k <= L -> LRl L D A k PA -> pTmEq PA a a') ->
  (forall L PA, rank k <= L -> LRl L D A k PA -> pTmEq PA b b') ->
  TyAt D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA) Ha Hb.
  destruct (LRl_mono _ _ _ _ _ _ (rank_lvl k) XA) as [QA (YA & EQ)].
  pose proof (Ha _ _ (rank_lvl k) YA) as Haa. pose proof (Hb _ _ (rank_lvl k) YA) as Hbb.
  destruct (elem_at _ _ _ _ _ _ _ YA Haa) as (ta & ta' & taa & ha & _).
  destruct (elem_at _ _ _ _ _ _ _ YA Hbb) as (tb & tb' & tbb & hb & _).
  assert (HX : isty D (tid k A a b) (kT (lvl k))) by (apply decode, ty_idform; [apply isty_code | |]; assumption).
  assert (HY : isty D (tid k A' a' b') (kT (lvl k)))
    by (apply decode, ty_idform; [apply isty_code; exact HA' | eapply ty_conv; eassumption ..]).
  assert (E : tyeq D (tid k A a b) (tid k A' a' b') (kT (lvl k))) by (apply tyeq_id; assumption).
  splits; try assumption.
  exists (idPack D (tid k A a b) (kT (lvl k)) QA k A a b). split.
  - apply LRl_id; try assumption; [exact Logic.I | apply redTy_refl; exact HX | apply kle_refl].
  - cbn. split; [exact E|]. exists A', a', b'.
    splits; [apply redTy_refl; exact HY | exact (PE_eq1 _ _ _ EQ EA) | exact Haa | exact Hbb].
Qed.

Lemma f_tyeq_id G A A' a a' b b' k : VTyEq G A A' k -> VTmEq G a a' A k -> VTmEq G b b' A k ->
  VTyEq G (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros VA Va Vb. pose proof (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VA) VA) as VA'.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Va) VA) as Va'.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vb) VA) as Vb'.
  apply ty_intro; intros D s s' Hw Hp V; cbn [subst]; apply id_ty_at; try assumption.
  - exact (VTy_at _ _ _ _ VA D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V HL X).
  - exact (VTy_at _ _ _ _ VA' D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Vb' Hw Hp V HL X).
Qed.

Lemma f_cong_id G A A' a a' b b' k :
  VTmEq G A A' (tsort k) (usort k) -> VTmEq G a a' A k -> VTmEq G b b' A k ->
  VTmEq G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros VA Va Vb. pose proof (VTm_conv_r _ _ _ _ _ _ Va VA) as Va'. pose proof (VTm_conv_r _ _ _ _ _ _ Vb VA) as Vb'.
  apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply id_at; try assumption.
  - exact (VCode_at _ _ _ _ VA D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V HL X).
  - exact (VCode_at G A' A' k (VTmEq_refl_r _ _ _ _ _ VA) D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Vb' Hw Hp V HL X).
Qed.

Lemma f_idform G A a b k : VTm G A (tsort k) (usort k) -> VTm G a A k -> VTm G b A k ->
  VTm G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof. apply f_cong_id. Qed.

(** ** Open modalities

    Under [¶], [○A] is [A] as a type (it reduces to its shape), and its
    code is congruent in [A] as a type under [¶] (code-level [○]-Cong). *)

Lemma open_red D k A : haspred D -> typ D A (tsort k) (usort k) -> redTy D (topen k A) A k.
Proof.
  intros Hp HA. repeat split.
  - apply reds_one. apply r_open_st. reflexivity.
  - apply decode, ty_openform, ty_wkr, HA.
  - apply decode, HA.
  - apply tyeq_st_open; assumption.
Qed.

Lemma open_at D k A A' : wf D -> haspred D -> typ D A (tsort k) (usort k) -> typ D A' (tsort k) (usort k) ->
  TyAt D A A' k -> CodeAt D (topen k A) (topen k A') k.
Proof.
  intros Hw Hp HA HA' TA. pose proof TA as (_ & _ & HAA & _).
  apply TyAt_code.
  - apply ty_openform, ty_wkr, HA.
  - apply ty_openform, ty_wkr, HA'.
  - apply cong_open; [apply ty_wkr, HA | apply ty_wkr, HA' | apply tyeq_wkr, HAA].
  - apply (TyAt_red _ _ _ _ _ _ TA); apply open_red; assumption.
Qed.

Lemma f_cong_open G A A' k : VTm (erestr :: G) A (tsort k) (usort k) -> VTm (erestr :: G) A' (tsort k) (usort k) ->
  VTyEq (erestr :: G) A A' k -> VTmEq G (topen k A) (topen k A') (tsort k) (usort k).
Proof.
  intros VA VA' VAA. pose proof (f_tyeq_trans _ _ _ _ _ (f_tyeq_sym _ _ _ _ VAA) VAA) as VA'A'.
  apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply open_at; try assumption.
  - exact (proj1 (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp (conj V Hp))).
  - exact (proj1 (proj2 (VTm_esc _ _ _ _ _ _ _ _ VA' Hw Hp (conj V Hp)))).
  - exact (VTy_at _ _ _ _ VAA D s s' Hw Hp (conj V Hp)).
  - exact (proj1 (VTm_esc _ _ _ _ _ _ _ _ VA' Hw Hp (conj (VSubEq_refl_l _ _ _ _ V) Hp))).
  - exact (proj1 (proj2 (VTm_esc _ _ _ _ _ _ _ _ VA' Hw Hp (conj V Hp)))).
  - exact (VTy_at _ _ _ _ VA'A' D s s' Hw Hp (conj V Hp)).
Qed.

Lemma f_openform G A k : VTm (erestr :: G) A (tsort k) (usort k) -> VTm G (topen k A) (tsort k) (usort k).
Proof. intros VA. exact (f_cong_open _ _ _ _ VA VA (f_tyeq_refl _ _ _ (f_decode _ _ _ VA))). Qed.

Lemma f_tyeq_st_open G A k : haspred G -> VTm G A (tsort k) (usort k) -> VTyEq G (topen k A) A k.
Proof.
  intros _ VA. pose proof (f_decode _ _ _ VA) as VA'. pose proof (f_tyeq_refl _ _ _ VA') as VAA.
  apply ty_intro; intros D s s' Hw Hp V; cbn [subst].
  - apply (TyAt_red _ _ _ _ _ _ (VTy_at _ _ _ _ VAA D s s' Hw Hp V)); [|apply redTy_refl].
    + apply open_red; [exact Hp | exact (proj1 (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp V))].
    + exact (VTy_isty _ _ _ _ _ _ VA' Hw Hp (VSubEq_refl_r _ _ _ _ V)).
  - exact (VTy_at _ _ _ _ VAA D s s' Hw Hp V).
Qed.

(** ** Closed modalities: propositions *)

Lemma f_cong_closed G A A' k : VTmEq G A A' (tsort k) (usort k) ->
  VTmEq G (tclosed k A) (tclosed k A') (tsort kP) (usort kP).
Proof.
  intros VA. vstart. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp V) as (H1 & H2 & H3). cbn [subst] in *.
  destruct (prop_code D (tclosed k (subst s A)) (tclosed k (subst s' A')) Hw Hp) as [P (X & E & H)].
  - apply ty_closedform; exact H1.
  - apply ty_closedform; exact H2.
  - apply cong_closed; exact H3.
  - exists P. splits; assumption.
Qed.

Lemma f_closedform G A k : VTm G A (tsort k) (usort k) -> VTm G (tclosed k A) (tsort kP) (usort kP).
Proof. apply f_cong_closed. Qed.
