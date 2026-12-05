(** * Fundamental lemma, layer e: codes of sums, identity types, modalities; dummy. *)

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
  (forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G -> CodeAt D (subst s X) (subst s' Y) k) ->
  (forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G -> CodeAt D (subst s Y) (subst s' Y) k) ->
  VTmEq G X Y (tsort k) (usort k).
Proof.
  intros H H'. vstart. cbn [subst].
  destruct (H D s s' Hw Hp V) as (TX & TY & TXY & P0 & X0 & E0).
  destruct (H' D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as (_ & _ & _ & P1 & X1 & _).
  exact (univ_intro D k _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma VCode_at G A A' k : VTmEq G A A' (tsort k) (usort k) ->
  forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G -> CodeAt D (subst s A) (subst s' A') k.
Proof.
  intros VA D s s' Hw Hp V.
  destruct (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp V) as (H1 & H2 & H3). cbn [subst] in H1, H2, H3.
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_decode _ _ _ _ VA) Hw Hp V) as [P (X & E & _)].
  splits; try assumption. exists P. split; assumption.
Qed.

Lemma VTm_in G a a' A k D s s' L PA : VTmEq G a a' A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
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

(** ** Sums *)

Lemma LRl_sum l G A k k0 A1 A2 P1 P2 : wf G -> haspred G Pe -> notP k -> redTy G A (tsum k0 A1 A2) k ->
  kle k0 k -> LRl l G A1 k0 P1 -> LRl l G A2 k0 P2 -> LRl l G A k (sumPack G A k P1 k0 P2 A1 A2).
Proof. intros. destruct l; cbn in *; apply LRsum; assumption. Qed.

Lemma sum_at D k A A' B B' : wf D -> haspred D Pe -> sumsort k -> CodeAt D A A' k -> CodeAt D B B' k ->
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

Lemma LRl_id l G A k kA A0 a b PA : wf G -> haspred G Pe -> notP k -> redTy G A (tid kA A0 a b) k ->
  kle (kT (lvl kA)) k -> LRl l G A0 kA PA -> pTm PA a -> pTm PA b -> LRl l G A k (idPack G A k PA kA A0 a b).
Proof. intros. destruct l; cbn in *; apply LRid; assumption. Qed.

Lemma rank_lvl k : rank k <= rank (kT (lvl k)).
Proof. destruct k; cbn; lia. Qed.

Lemma id_at D k A A' a a' b b' : wf D -> haspred D Pe -> CodeAt D A A' k ->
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

(** ** Open modalities *)

Lemma LRl_open l G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (topen P k0 A0) k ->
  kle k0 k -> LRl l G A0 k0 PA -> LRl l G A k (openPack G A k PA k0 P A0).
Proof. intros. destruct l; cbn in *; apply LRopen; assumption. Qed.

Lemma open_at D P k A A' : wf D -> haspred D Pe -> CodeAt D A A' k -> CodeAt D (topen P k A) (topen P k A') k.
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_openform _ _ _ _ (ty_wkr _ P _ _ _ HA)) as TX.
  pose proof (ty_openform _ _ _ _ (ty_wkr _ P _ _ _ HA')) as TY.
  pose proof (cong_open _ _ _ _ _ (eq_wkr _ P _ _ _ _ HAA)) as TXY.
  splits; [exact TX | exact TY | exact TXY |].
  destruct (notP_dec k) as [Hk|Hk].
  - exists (openPack D (topen P k A) k PA k P A). split.
    + apply LRl_open; try assumption; [apply redTy_refl, decode, TX | apply kle_refl].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'. splits; [apply redTy_refl, decode, TY | exact EA].
  - subst k. apply prop_LR; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
Qed.

Lemma f_cong_open G P A A' k : VTmEq (erestr P :: G) A A' (tsort k) (usort k) ->
  VTmEq G (topen P k A) (topen P k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply open_at; try assumption.
  - exact (VCode_at _ _ _ _ VA D s s' Hw Hp (conj V (haspred_any _ P Hp))).
  - exact (VCode_at _ A' A' k (VTmEq_refl_r _ _ _ _ _ VA) D s s' Hw Hp (conj V (haspred_any _ P Hp))).
Qed.

Lemma f_openform G P A k : VTm (erestr P :: G) A (tsort k) (usort k) -> VTm G (topen P k A) (tsort k) (usort k).
Proof. apply f_cong_open. Qed.

(** ** Closed modalities *)

Lemma LRl_closed l G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
  kle (kpred P (lvl k0)) k -> LRl l G A0 k0 PA -> LRl l G A k (closedPack G A k PA k0 P A0).
Proof. intros. destruct l; cbn in *; apply LRclosed; assumption. Qed.

Lemma rank_pred_le P k : P = Pe -> rank k <= rank (kpred P (lvl k)).
Proof. intros ->. destruct k; cbn; lia. Qed.

Lemma closed_at D P k A A' : wf D -> haspred D Pe -> CodeAt D A A' k ->
  CodeAt D (tclosed P k A) (tclosed P k A') (kpred P (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_closedform _ P _ _ HA) as TX. pose proof (ty_closedform _ P _ _ HA') as TY.
  pose proof (cong_closed _ P _ _ _ HAA) as TXY.
  splits; [exact TX | exact TY | exact TXY |].
  destruct P.
  - apply prop_LR; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
  - destruct (LRl_mono _ _ _ _ _ _ (rank_pred_le Pe k eq_refl) XA) as [QA (YA & EQ)].
    exists (closedPack D (tclosed Pe k A) (kpred Pe (lvl k)) QA k Pe A). split.
    + apply LRl_closed; try assumption; [exact I | apply redTy_refl, decode, TX | apply kle_refl].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'.
      splits; [apply redTy_refl, decode, TY | exact (PE_eq1 _ _ _ EQ EA)].
Qed.

Lemma f_cong_closed G P A A' k : VTmEq G A A' (tsort k) (usort k) ->
  VTmEq G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros VA. apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply closed_at; try assumption.
  - exact (VCode_at _ _ _ _ VA D s s' Hw Hp V).
  - exact (VCode_at _ A' A' k (VTmEq_refl_r _ _ _ _ _ VA) D s s' Hw Hp V).
Qed.

Lemma f_closedform G P A k : VTm G A (tsort k) (usort k) ->
  VTm G (tclosed P k A) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. apply f_cong_closed. Qed.

(** ** Extension types *)

Lemma LRl_ext l G A k P k0 A0 b PA : wf G -> haspred G Pe -> notP k -> redTy G A (text P k0 A0 b) k ->
  kle (kpred P (lvl k0)) k -> LRl l G A0 k0 PA -> pTm PA b -> LRl l G A k (extPack G A k PA k0 P A0 b).
Proof. intros. destruct l; cbn in *; apply LRext; assumption. Qed.

Lemma ext_at D P k A A' a a' : wf D -> haspred D Pe -> CodeAt D A A' k ->
  (forall L PA, rank k <= L -> LRl L D A k PA -> pTmEq PA a a') ->
  CodeAt D (text P k A a) (text P k A' a') (kpred P (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA) Ha.
  pose proof (Ha _ _ (le_n _) XA) as Haa.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & ta' & taa & _ & _).
  pose proof (tyeq_decode _ _ _ _ HAA) as EAA.
  pose proof (ty_extform _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp HA) (ty_wkr _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp ta))) as TX.
  pose proof (ty_extform _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp HA')
                (ty_wkr _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp (ty_conv _ _ _ _ _ ta' EAA)))) as TY.
  pose proof (cong_ext _ P _ _ _ _ _ (tmeq_flat_in_e _ _ _ _ _ Hp HAA)
                (eq_wkr _ P _ _ _ _ (tmeq_flat_in_e _ _ _ _ _ Hp taa))) as TXY.
  splits; [exact TX | exact TY | exact TXY |].
  destruct P.
  - apply prop_LR; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
  - destruct (LRl_mono _ _ _ _ _ _ (rank_pred_le Pe k eq_refl) XA) as [QA (YA & EQ)].
    pose proof (Ha _ _ (rank_pred_le Pe k eq_refl) YA) as Haa'.
    destruct (elem_at _ _ _ _ _ _ _ YA Haa') as (_ & _ & _ & ha & _).
    exists (extPack D (text Pe k A a) (kpred Pe (lvl k)) QA k Pe A a). split.
    + apply LRl_ext; try assumption; [exact I | apply redTy_refl, decode, TX | apply kle_refl].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A', a'.
      splits; [apply redTy_refl, decode, TY | exact (PE_eq1 _ _ _ EQ EA) | exact Haa'].
Qed.

Lemma f_cong_ext G P A A' a a' k : VTmEq G A A' (tsort k) (usort k) -> VTmEq (erestr P :: G) a a' A k ->
  VTmEq G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros VA Va.
  assert (VAr : VTmEq (erestr P :: G) A A' (tsort k) (usort k)) by exact (f_eq_wkr _ _ _ _ _ _ VA).
  pose proof (VTm_conv_r _ _ _ _ _ _ Va VAr) as Va'.
  apply code_intro; intros D s s' Hw Hp V; cbn [subst]; apply ext_at; try assumption.
  - exact (VCode_at _ _ _ _ VA D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp (conj V (haspred_any _ P Hp)) HL X).
  - exact (VCode_at _ A' A' k (VTmEq_refl_r _ _ _ _ _ VA) D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va' Hw Hp (conj V (haspred_any _ P Hp)) HL X).
Qed.

Lemma f_extform G P A a k : VTm G A (tsort k) (usort k) -> VTm (erestr P :: G) a A k ->
  VTm G (text P k A a) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. apply f_cong_ext. Qed.

(** ** Erased values *)

Lemma f_cong_dummy G B B' i : haspred G Pe -> VTyEq G B B' (kG i) -> VTmEq G (tdummy B) (tdummy B') B (kG i).
Proof.
  intros _ VB. vstart. cbn [subst].
  destruct (VTyEq_at _ _ _ _ _ _ _ VB Hw Hp V) as [P (X & _ & E & HiB & HiB' & HBB')].
  exists P. splits; [exact X | exact E|].
  apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ (fun H : rel (kG i) => H) X).
  - apply ty_dummy; assumption.
  - eapply ty_conv; [apply ty_dummy; eassumption | apply tyeq_sym; exact HBB'].
  - apply cong_dummy; assumption.
Qed.

Lemma f_dummy G B i : haspred G Pe -> VTy G B (kG i) -> VTm G (tdummy B) B (kG i).
Proof. intros Hp VB. exact (f_cong_dummy _ _ _ _ Hp (f_tyeq_refl _ _ _ VB)). Qed.
