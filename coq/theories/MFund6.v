(** * Fundamental lemma, layer e: codes of sums, identity types, modalities; dummy. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReReflect MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund5.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Codes at a substitution *)

Definition CodeAt2 D X Y k : Prop :=
  typ D X (tsort k) (usort k) /\ typ D Y (tsort k) (usort k) /\ tmeq D X Y (tsort k) (usort k) /\
  exists P, LRl2 (rank k) D X k P /\ pEq P Y.

Ltac splits2 ::= repeat match goal with |- _ /\ _ => split | |- CodeAt2 _ _ _ _ => unfold CodeAt2 end.

Lemma code_intro2 G X Y k :
  (forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G -> CodeAt2 D (subst s X) (subst s' Y) k) ->
  (forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G -> CodeAt2 D (subst s Y) (subst s' Y) k) ->
  VTmEq2 G X Y (tsort k) (usort k).
Proof.
  intros H H'. vstart2. cbn [subst].
  destruct (H D s s' Hw Hp V) as (TX & TY & TXY & P0 & X0 & E0).
  destruct (H' D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as (_ & _ & _ & P1 & X1 & _).
  exact (univ_intro2 D k _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma VCode_at2 G A A' k : VTmEq2 G A A' (tsort k) (usort k) ->
  forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G -> CodeAt2 D (subst s A) (subst s' A') k.
Proof.
  intros VA D s s' Hw Hp V.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ VA Hw Hp V) as (H1 & H2 & H3). cbn [subst] in H1, H2, H3.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ (f_tyeq_decode2 _ _ _ _ VA) Hw Hp V) as [P (X & E & _)].
  splits2; try assumption. exists P. split; assumption.
Qed.

Lemma VTm_in2 G a a' A k D s s' L PA : VTmEq2 G a a' A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  rank k <= L -> LRl2 L D (subst s A) k PA -> pTmEq PA (subst s a) (subst s' a').
Proof.
  intros Va Hw Hp V HL X. destruct (Va D s s' Hw Hp V) as [P (XP & _ & H)].
  destruct (LRl_mono2 _ _ _ _ _ _ HL XP) as [Q (Y & E)].
  apply (PE_tmeq12 _ _ _ _ (LRl_irrel2 _ _ _ _ _ _ Y X)). apply (PE_tmeq12 _ _ _ _ E). exact H.
Qed.

Lemma VTm_conv_r2 G a a' A A' k : VTmEq2 G a a' A k -> VTmEq2 G A A' (tsort k) (usort k) -> VTm2 G a' A' k.
Proof. intros Va VA. exact (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Va) (f_tyeq_decode2 _ _ _ _ VA)). Qed.

Lemma elem_at2 L D A k PA a a' : LRl2 L D A k PA -> pTmEq PA a a' ->
  typ D a A k /\ typ D a' A k /\ tmeq D a a' A k /\ pTm PA a /\ pTm PA a'.
Proof.
  intros X H. destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H) as [h h'].
  splits2; [eapply LRl_escTm2 | eapply LRl_escTm2 | eapply LRl_escTmEq2 | |]; eassumption.
Qed.

(** ** Sums *)

Lemma LRl_sum2 l G A k k0 A1 A2 P1 P2 : wf G -> haspred G Pe -> notP k -> redTy G A (tsum k0 A1 A2) k ->
  kle k0 k -> LRl2 l G A1 k0 P1 -> LRl2 l G A2 k0 P2 -> LRl2 l G A k (sumPack2 G A k P1 k0 P2 A1 A2).
Proof. intros. destruct l; cbn in *; apply LRsum2; assumption. Qed.

Lemma sum_at2 D k A A' B B' : wf D -> haspred D Pe -> sumsort k -> CodeAt2 D A A' k -> CodeAt2 D B B' k ->
  CodeAt2 D (tsum k A B) (tsum k A' B') k.
Proof.
  intros Hw Hp Hk (HA & HA' & HAA & PA & XA & EA) (HB & HB' & HBB & PB & XB & EB).
  pose proof (ty_sumform _ _ _ _ Hk HA HB) as TX. pose proof (ty_sumform _ _ _ _ Hk HA' HB') as TY.
  pose proof (cong_sum _ _ _ _ _ _ Hk HAA HBB) as TXY.
  splits2; [exact TX | exact TY | exact TXY |].
  exists (sumPack2 D (tsum k A B) k PA k PB A B). split.
  - apply LRl_sum2; try assumption.
    + apply redTy_refl2, decode, TX.
    + apply kle_refl2.
  - cbn. split; [apply tyeq_decode; exact TXY|]. exists A', B'.
    splits2; [apply redTy_refl2, decode, TY | exact EA | exact EB].
Qed.

Lemma f_cong_sum2 G A A' B B' k : sumsort k ->
  VTmEq2 G A A' (tsort k) (usort k) -> VTmEq2 G B B' (tsort k) (usort k) ->
  VTmEq2 G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Proof.
  intros Hk VA VB. apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply sum_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp V).
  - exact (VCode_at2 _ _ _ _ VB D s s' Hw Hp V).
  - exact (VCode_at2 G A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp V).
  - exact (VCode_at2 G B' B' k (VTmEq_refl_r2 _ _ _ _ _ VB) D s s' Hw Hp V).
Qed.

Lemma f_sumform2 G A B k : sumsort k -> VTm2 G A (tsort k) (usort k) -> VTm2 G B (tsort k) (usort k) ->
  VTm2 G (tsum k A B) (tsort k) (usort k).
Proof. apply f_cong_sum2. Qed.

(** ** Identity types *)

Lemma LRl_id2 l G A k kA A0 a b PA : wf G -> haspred G Pe -> notP k -> redTy G A (tid kA A0 a b) k ->
  kle (kT (lvl kA)) k -> LRl2 l G A0 kA PA -> pTm PA a -> pTm PA b -> LRl2 l G A k (idPack2 G A k PA kA A0 a b).
Proof. intros. destruct l; cbn in *; apply LRid2; assumption. Qed.

Lemma rank_lvl2 k : rank k <= rank (kT (lvl k)).
Proof. destruct k; cbn; lia. Qed.

Lemma id_at2 D k A A' a a' b b' : wf D -> haspred D Pe -> CodeAt2 D A A' k ->
  (forall L PA, rank k <= L -> LRl2 L D A k PA -> pTmEq PA a a') ->
  (forall L PA, rank k <= L -> LRl2 L D A k PA -> pTmEq PA b b') ->
  CodeAt2 D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA) Ha Hb.
  destruct (LRl_mono2 _ _ _ _ _ _ (rank_lvl2 k) XA) as [QA (YA & EQ)].
  pose proof (Ha _ _ (rank_lvl2 k) YA) as Haa. pose proof (Hb _ _ (rank_lvl2 k) YA) as Hbb.
  destruct (elem_at2 _ _ _ _ _ _ _ YA Haa) as (ta & ta' & taa & ha & _).
  destruct (elem_at2 _ _ _ _ _ _ _ YA Hbb) as (tb & tb' & tbb & hb & _).
  pose proof (tyeq_decode _ _ _ _ HAA) as EAA.
  pose proof (ty_idform _ _ _ _ _ HA ta tb) as TX.
  pose proof (ty_idform _ _ _ _ _ HA' (ty_conv _ _ _ _ _ ta' EAA) (ty_conv _ _ _ _ _ tb' EAA)) as TY.
  pose proof (cong_id _ _ _ _ _ _ _ _ HAA taa tbb) as TXY.
  splits2; [exact TX | exact TY | exact TXY |].
  exists (idPack2 D (tid k A a b) (kT (lvl k)) QA k A a b). split.
  - apply LRl_id2; try assumption; [exact I | apply redTy_refl2, decode, TX | apply kle_refl2].
  - cbn. split; [apply tyeq_decode; exact TXY|]. exists A', a', b'.
    splits2; [apply redTy_refl2, decode, TY | exact (PE_eq12 _ _ _ EQ EA) | exact Haa | exact Hbb].
Qed.

Lemma f_cong_id2 G A A' a a' b b' k :
  VTmEq2 G A A' (tsort k) (usort k) -> VTmEq2 G a a' A k -> VTmEq2 G b b' A k ->
  VTmEq2 G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros VA Va Vb. pose proof (VTm_conv_r2 _ _ _ _ _ _ Va VA) as Va'. pose proof (VTm_conv_r2 _ _ _ _ _ _ Vb VA) as Vb'.
  apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply id_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V HL X).
  - exact (VCode_at2 G A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V HL X).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vb' Hw Hp V HL X).
Qed.

Lemma f_idform2 G A a b k : VTm2 G A (tsort k) (usort k) -> VTm2 G a A k -> VTm2 G b A k ->
  VTm2 G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof. apply f_cong_id2. Qed.

(** ** Open modalities *)

Lemma LRl_open2 l G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (topen P k0 A0) k ->
  kle k0 k -> LRl2 l G A0 k0 PA -> LRl2 l G A k (openPack G A k PA k0 P A0).
Proof. intros. destruct l; cbn in *; apply LRopen2; assumption. Qed.

Lemma open_at2 D P k A A' : wf D -> haspred D Pe -> CodeAt2 D A A' k -> CodeAt2 D (topen P k A) (topen P k A') k.
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_openform _ _ _ _ (ty_wkr _ P _ _ _ HA)) as TX.
  pose proof (ty_openform _ _ _ _ (ty_wkr _ P _ _ _ HA')) as TY.
  pose proof (cong_open _ _ _ _ _ (eq_wkr _ P _ _ _ _ HAA)) as TXY.
  splits2; [exact TX | exact TY | exact TXY |].
  destruct (notP_dec2 k) as [Hk|Hk].
  - exists (openPack D (topen P k A) k PA k P A). split.
    + apply LRl_open2; try assumption; [apply redTy_refl2, decode, TX | apply kle_refl2].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'. splits2; [apply redTy_refl2, decode, TY | exact EA].
  - subst k. apply prop_LR2; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
Qed.

Lemma f_cong_open2 G P A A' k : VTmEq2 (erestr P :: G) A A' (tsort k) (usort k) ->
  VTmEq2 G (topen P k A) (topen P k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply open_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp (conj V (haspred_any2 _ P Hp))).
  - exact (VCode_at2 _ A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp (conj V (haspred_any2 _ P Hp))).
Qed.

Lemma f_openform2 G P A k : VTm2 (erestr P :: G) A (tsort k) (usort k) -> VTm2 G (topen P k A) (tsort k) (usort k).
Proof. apply f_cong_open2. Qed.

(** ** Closed modalities *)

Lemma LRl_closed2 l G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
  kle (kpred P (lvl k0)) k -> LRl2 l G A0 k0 PA -> LRl2 l G A k (closedPack G A k PA k0 P A0).
Proof. intros. destruct l; cbn in *; apply LRclosed2; assumption. Qed.

Lemma rank_pred_le2 P k : P = Pe -> rank k <= rank (kpred P (lvl k)).
Proof. intros ->. destruct k; cbn; lia. Qed.

Lemma closed_at2 D P k A A' : wf D -> haspred D Pe -> CodeAt2 D A A' k ->
  CodeAt2 D (tclosed P k A) (tclosed P k A') (kpred P (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA).
  pose proof (ty_closedform _ P _ _ HA) as TX. pose proof (ty_closedform _ P _ _ HA') as TY.
  pose proof (cong_closed _ P _ _ _ HAA) as TXY.
  splits2; [exact TX | exact TY | exact TXY |].
  destruct P.
  - apply prop_LR2; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
  - destruct (LRl_mono2 _ _ _ _ _ _ (rank_pred_le2 Pe k eq_refl) XA) as [QA (YA & EQ)].
    exists (closedPack D (tclosed Pe k A) (kpred Pe (lvl k)) QA k Pe A). split.
    + apply LRl_closed2; try assumption; [exact I | apply redTy_refl2, decode, TX | apply kle_refl2].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A'.
      splits2; [apply redTy_refl2, decode, TY | exact (PE_eq12 _ _ _ EQ EA)].
Qed.

Lemma f_cong_closed2 G P A A' k : VTmEq2 G A A' (tsort k) (usort k) ->
  VTmEq2 G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros VA. apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply closed_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp V).
  - exact (VCode_at2 _ A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp V).
Qed.

Lemma f_closedform2 G P A k : VTm2 G A (tsort k) (usort k) ->
  VTm2 G (tclosed P k A) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. apply f_cong_closed2. Qed.

(** ** Extension types *)

Lemma LRl_ext2 l G A k P k0 A0 b PA : wf G -> haspred G Pe -> notP k -> redTy G A (text P k0 A0 b) k ->
  kle (kpred P (lvl k0)) k -> LRl2 l G A0 k0 PA -> pTm PA b -> LRl2 l G A k (extPack G A k PA k0 P A0 b).
Proof. intros. destruct l; cbn in *; apply LRext2; assumption. Qed.

Lemma ext_at2 D P k A A' a a' : wf D -> haspred D Pe -> CodeAt2 D A A' k ->
  (forall L PA, rank k <= L -> LRl2 L D A k PA -> pTmEq PA a a') ->
  CodeAt2 D (text P k A a) (text P k A' a') (kpred P (lvl k)).
Proof.
  intros Hw Hp (HA & HA' & HAA & PA & XA & EA) Ha.
  pose proof (Ha _ _ (le_n _) XA) as Haa.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (ta & ta' & taa & _ & _).
  pose proof (tyeq_decode _ _ _ _ HAA) as EAA.
  pose proof (ty_extform _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp HA) (ty_wkr _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp ta))) as TX.
  pose proof (ty_extform _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp HA')
                (ty_wkr _ P _ _ _ (typ_flat_in_e _ _ _ _ Hp (ty_conv _ _ _ _ _ ta' EAA)))) as TY.
  pose proof (cong_ext _ P _ _ _ _ _ (tmeq_flat_in_e _ _ _ _ _ Hp HAA)
                (eq_wkr _ P _ _ _ _ (tmeq_flat_in_e _ _ _ _ _ Hp taa))) as TXY.
  splits2; [exact TX | exact TY | exact TXY |].
  destruct P.
  - apply prop_LR2; try assumption; [apply decode; exact TX | apply decode; exact TY | apply tyeq_decode; exact TXY].
  - destruct (LRl_mono2 _ _ _ _ _ _ (rank_pred_le2 Pe k eq_refl) XA) as [QA (YA & EQ)].
    pose proof (Ha _ _ (rank_pred_le2 Pe k eq_refl) YA) as Haa'.
    destruct (elem_at2 _ _ _ _ _ _ _ YA Haa') as (_ & _ & _ & ha & _).
    exists (extPack D (text Pe k A a) (kpred Pe (lvl k)) QA k Pe A a). split.
    + apply LRl_ext2; try assumption; [exact I | apply redTy_refl2, decode, TX | apply kle_refl2].
    + cbn. split; [apply tyeq_decode; exact TXY|]. exists A', a'.
      splits2; [apply redTy_refl2, decode, TY | exact (PE_eq12 _ _ _ EQ EA) | exact Haa'].
Qed.

Lemma f_cong_ext2 G P A A' a a' k : VTmEq2 G A A' (tsort k) (usort k) -> VTmEq2 (erestr P :: G) a a' A k ->
  VTmEq2 G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros VA Va.
  assert (VAr : VTmEq2 (erestr P :: G) A A' (tsort k) (usort k)) by exact (f_eq_wkr2 _ _ _ _ _ _ VA).
  pose proof (VTm_conv_r2 _ _ _ _ _ _ Va VAr) as Va'.
  apply code_intro2; intros D s s' Hw Hp V; cbn [subst]; apply ext_at2; try assumption.
  - exact (VCode_at2 _ _ _ _ VA D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp (conj V (haspred_any2 _ P Hp)) HL X).
  - exact (VCode_at2 _ A' A' k (VTmEq_refl_r2 _ _ _ _ _ VA) D s s' Hw Hp V).
  - intros L PA HL X. exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va' Hw Hp (conj V (haspred_any2 _ P Hp)) HL X).
Qed.

Lemma f_extform2 G P A a k : VTm2 G A (tsort k) (usort k) -> VTm2 (erestr P :: G) a A k ->
  VTm2 G (text P k A a) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. apply f_cong_ext2. Qed.

(** ** Erased values *)

Lemma f_cong_dummy2 G B B' i : haspred G Pe -> VTyEq2 G B B' (kG i) -> VTmEq2 G (tdummy B) (tdummy B') B (kG i).
Proof.
  intros _ VB. vstart2. cbn [subst].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VB Hw Hp V) as [P (X & _ & E & HiB & HiB' & HBB')].
  exists P. splits2; [exact X | exact E|].
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel (kG i) => H) X).
  - apply ty_dummy; assumption.
  - eapply ty_conv; [apply ty_dummy; eassumption | apply tyeq_sym; exact HBB'].
  - apply cong_dummy; assumption.
Qed.

Lemma f_dummy2 G B i : haspred G Pe -> VTy2 G B (kG i) -> VTm2 G (tdummy B) B (kG i).
Proof. intros Hp VB. exact (f_cong_dummy2 _ _ _ _ Hp (f_tyeq_refl2 _ _ _ VB)). Qed.
