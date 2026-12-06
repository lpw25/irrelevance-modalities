(** * Fundamental lemma, layer e: universes and structural rules. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Universes *)

Lemma rank_usort_S2 k : rank (usort k) = S (rank k).
Proof. destruct k; reflexivity. Qed.

Lemma notP_usort2 k : notP (usort k).
Proof. destruct k; exact I. Qed.

Lemma isty_sort2 D k : wf D -> isty D (tsort k) (usort k).
Proof. intros Hw. destruct k; apply decode; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma typ_sort2 D k : wf D -> typ D (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros Hw. destruct k; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma univ_LR2 l D k k0 : wf D -> haspred D Pe -> notP k0 -> kle (usort k) k0 -> rank k < S l -> isty D (tsort k) k0 ->
  LRl2 (S l) D (tsort k) k0 (uPack D (tsort k) k0 (LRl2 l) k).
Proof. intros. cbn. apply LRU2; try assumption. apply redTy_refl2. assumption. Qed.

Lemma kle_refl2 k : kle k k.
Proof. destruct k; cbn; auto. Qed.

(** The universe at its own sort, at the canonical level. *)
Lemma univ_LR02 D k : wf D -> haspred D Pe ->
  LRl2 (rank (usort k)) D (tsort k) (usort k) (uPack D (tsort k) (usort k) (LRl2 (rank k)) k).
Proof.
  intros Hw Hp. rewrite rank_usort_S2. apply univ_LR2; try assumption.
  - apply notP_usort2.
  - apply kle_refl2.
  - lia.
  - apply isty_sort2; assumption.
Qed.

Lemma univ_elem2 D k P X Y : rel (usort k) -> LRl2 (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  exists P0, LRl2 (rank k) D X k P0 /\ pEq P0 Y /\ exists P1, LRl2 (rank k) D Y k P1.
Proof.
  intros Hr XP H. destruct (LRl_wf2 _ _ _ _ _ XP) as (Hw & Hp & _).
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XP (univ_LR02 D k Hw Hp) H) as H'. cbn in H'.
  destruct H' as (_ & _ & _ & H'). destruct (H' Hr) as (_ & _ & Hc).
  destruct Hc as [P0 [[X0] [[P1 [X1]] E]]]. exists P0. split; [exact X0|]. split; [exact E|].
  exists P1; exact X1.
Qed.

Lemma LR_hasnf2 l rec G X k P : notP k -> LR2 l rec G X k P -> hasnf X.
Proof.
  intros Hk X0. revert Hk. induction X0; intros Hk; try (cbn in Hk; contradiction); try (apply IHX0; exact Hk);
    match goal with H : redTy _ _ ?W _ |- _ => exists W; split; [apply H | ] end.
  all: try (match goal with E : ?Q = Pe |- _ => subst Q end).
  all: first [ apply canonical_whnf2; cbn; exact I | match goal with Hn : neutral _ _ |- _ => exact (proj1 Hn) end ].
Qed.

Lemma LRl_hasnf2 l G X k P : notP k -> LRl2 l G X k P -> hasnf X.
Proof. intros Hk X0. destruct l; cbn in X0; eapply LR_hasnf2; eassumption. Qed.

Lemma univ_intro2 D k X Y P0 P1 : wf D -> haspred D Pe ->
  LRl2 (rank k) D X k P0 -> LRl2 (rank k) D Y k P1 -> pEq P0 Y ->
  typ D X (tsort k) (usort k) -> typ D Y (tsort k) (usort k) -> tmeq D X Y (tsort k) (usort k) ->
  exists P, LRl2 (rank (usort k)) D (tsort k) (usort k) P /\ pEq P (tsort k) /\ pTmEq P X Y.
Proof.
  intros Hw Hp X0 X1 E HX HY HXY. pose proof (univ_LR02 D k Hw Hp) as U.
  exists (uPack D (tsort k) (usort k) (LRl2 (rank k)) k). split; [exact U|]. split.
  - exact (LRl_tyrefl2 _ _ _ _ _ U).
  - cbn. splits2; try assumption. intros Hr.
    assert (Hk : notP k) by (destruct k; cbn in Hr |- *; auto).
    split; [eapply LRl_hasnf2; eassumption|]. split; [eapply LRl_hasnf2; eassumption|].
    exists P0. split; [constructor; exact X0|]. split; [exists P1; constructor; exact X1 | exact E].
Qed.

(** Universe elements at a non-relevant sort: only typing. *)
Lemma univ_esc2 D k P X Y : LRl2 (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  typ D X (tsort k) (usort k) /\ typ D Y (tsort k) (usort k) /\ tmeq D X Y (tsort k) (usort k).
Proof.
  intros XP H. destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP H) as [H1 H2].
  splits2; [eapply LRl_escTm2 | eapply LRl_escTm2 | eapply LRl_escTmEq2]; eassumption.
Qed.

(** ** Packs at a non-relevant sort: equality is typing *)

Lemma LR_nonrel_tmeq2 l rec G A k P t u : ~ rel k -> LR2 l rec G A k P ->
  typ G t A k -> typ G u A k -> tmeq G t u A k -> pTmEq P t u.
Proof.
  intros Hk X Ht Hu Htu. destruct (LR_LR02 _ _ _ _ _ _ X) as [P0 [X0 E0]]. apply (PE_tmeq12 _ _ _ _ E0).
  destruct X0; cbn; unfold irrTmEq, funTmEq, funTm, sigTmEq, sigTm;
    repeat split; try assumption; try (intros Hr; contradiction);
    try (exfalso; apply Hk; assumption).
Qed.

Lemma LRl_nonrel_tmeq2 l G A k P t u : ~ rel k -> LRl2 l G A k P ->
  typ G t A k -> typ G u A k -> tmeq G t u A k -> pTmEq P t u.
Proof. intros Hk X. destruct l; cbn in X; eapply LR_nonrel_tmeq2; eassumption. Qed.

Lemma rel_dec2 k : {rel k} + {~ rel k}.
Proof. destruct k; cbn; auto. Qed.

(** ** Validity: generic shapes *)

Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma VTm_VTmEq2 G t A k : VTm2 G t A k -> VTmEq2 G t t A k.
Proof. intros H; exact H. Qed.

(** ** decode *)

Lemma decode_core2 G A k :
  (forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
     exists P, LRl2 (rank (usort k)) D (tsort k) (usort k) P /\ pTmEq P (subst s A) (subst s' A)) ->
  VTy2 G A k.
Proof.
  intros VA. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & H)].
  destruct (rel_dec2 (usort k)) as [Hr|Hr].
  - destruct (univ_elem2 _ _ _ _ _ Hr X H) as [P0 (X0 & E0 & _)]. exists P0. split; assumption.
  - destruct k; cbn in Hr; try (exfalso; apply Hr; exact I).
    destruct (univ_esc2 _ _ _ _ _ X H) as (H1 & H2 & H3).
    exists (propPack D (subst s A) kP). split; [cbn; apply LRprop2; [exact Hw | exact Hp | apply decode; exact H1]|].
    cbn. split; [apply decode; exact H2 | apply tyeq_decode; exact H3].
Qed.

Lemma f_decode2 G A k : VTm2 G A (tsort k) (usort k) -> VTy2 G A k.
Proof.
  intros VA. apply decode_core2. intros D s s' Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _ & H)].
  exists P. split; assumption.
Qed.

Lemma f_decode_erased2 G A k : haspred G Pc -> VTm2 (erestr Pe :: G) A (tsort k) (usort k) -> VTy2 G A k.
Proof.
  intros _ VA. apply decode_core2. intros D s s' Hw Hp V.
  destruct (VA D s s' Hw Hp (conj V Hp)) as [P (X & _ & H)]. exists P. split; assumption.
Qed.

Lemma tyeq_decode_core2 G A B k :
  (forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
     exists P, LRl2 (rank (usort k)) D (tsort k) (usort k) P /\ pTmEq P (subst s A) (subst s' B)) ->
  VTyEq2 G A B k.
Proof.
  intros VA. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & H)].
  destruct (VA D s s Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [P' (X' & H')].
  destruct (rel_dec2 (usort k)) as [Hr|Hr].
  - destruct (univ_elem2 _ _ _ _ _ Hr X H) as [P0 (X0 & E0 & _)].
    destruct (univ_elem2 _ _ _ _ _ Hr X' H') as [P0' (_ & _ & [P1 X1])].
    exists P0, P1. splits2; assumption.
  - destruct k; cbn in Hr; try (exfalso; apply Hr; exact I).
    destruct (univ_esc2 _ _ _ _ _ X H) as (H1 & H2 & H3).
    destruct (univ_esc2 _ _ _ _ _ X' H') as (_ & H2' & _).
    exists (propPack D (subst s A) kP), (propPack D (subst s B) kP).
    split; [cbn; apply LRprop2; [exact Hw | exact Hp | apply decode; exact H1]|].
    split; [cbn; apply LRprop2; [exact Hw | exact Hp | apply decode; exact H2']|].
    cbn. split; [apply decode; exact H2 | apply tyeq_decode; exact H3].
Qed.

Lemma f_tyeq_decode2 G A B k : VTmEq2 G A B (tsort k) (usort k) -> VTyEq2 G A B k.
Proof.
  intros VA. apply tyeq_decode_core2. intros D s s' Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _ & H)].
  exists P. split; assumption.
Qed.

Lemma f_tyeq_decode_erased2 G A B k : haspred G Pc -> VTmEq2 (erestr Pe :: G) A B (tsort k) (usort k) -> VTyEq2 G A B k.
Proof.
  intros _ VA. apply tyeq_decode_core2. intros D s s' Hw Hp V.
  destruct (VA D s s' Hw Hp (conj V Hp)) as [P (X & _ & H)]. exists P. split; assumption.
Qed.

(** ** Variables and conversion *)

Lemma f_var2 G n A k : lookup G n A k -> VTm2 G (tvar n) A k.
Proof.
  intros Hl. vstart2. destruct (VSubEq_var2 _ _ _ _ _ _ _ V Hl) as [P (X & E & H)].
  exists P. cbn. split; [exact X | split; assumption].
Qed.

(** From an equality at [s, s'], the facts at [s, s] and the pack at [B[s]]. *)
Lemma VTyEq_conv2 G A B k D s s' : VTyEq2 G A B k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  forall P, LRl2 (rank k) D (subst s A) k P ->
  exists Q, LRl2 (rank k) D (subst s B) k Q /\ PackEq P Q /\ pEq Q (subst s' B).
Proof.
  intros VAB Hw Hp V P X.
  destruct (VAB D s s' Hw Hp V) as [P2 [Q (X2 & Y & E2)]].
  destruct (VAB D s s Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [P3 [Q3 (X3 & Y3 & E3)]].
  assert (Eb : pEq P (subst s B)) by exact (pEq_irr2 _ _ _ _ _ _ _ X3 X E3).
  pose proof (LRl_conv2 _ _ _ _ _ _ _ X Y Eb) as PQ.
  exists Q. split; [exact Y|]. split; [exact PQ|].
  apply (PE_eq12 _ _ _ PQ). exact (pEq_irr2 _ _ _ _ _ _ _ X2 X E2).
Qed.

Lemma f_ty_conv2 G t A B k : VTm2 G t A k -> VTyEq2 G A B k -> VTm2 G t B k.
Proof.
  intros Vt VAB. vstart2. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTyEq_conv2 _ _ _ _ _ _ _ VAB Hw Hp V P X) as [Q (Y & PQ & EQ)].
  exists Q. split; [exact Y|]. split; [exact EQ | exact (PE_tmeq12 _ _ _ _ PQ H)].
Qed.

Lemma f_eq_conv2 G a b A B k : VTmEq2 G a b A k -> VTyEq2 G A B k -> VTmEq2 G a b B k.
Proof.
  intros Vt VAB. vstart2. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTyEq_conv2 _ _ _ _ _ _ _ VAB Hw Hp V P X) as [Q (Y & PQ & EQ)].
  exists Q. split; [exact Y|]. split; [exact EQ | exact (PE_tmeq12 _ _ _ _ PQ H)].
Qed.

(** ** Weakening, restriction, discharge *)

Lemma f_isty_wk2 G A k B k' : VTy2 G A k -> VTy2 (evar B k' :: G) (wk A) k.
Proof. intros VA. vstart2. destruct V as [V _]. rewrite !subst_wk12. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_ty_wk2 G t A k B k' : VTm2 G t A k -> VTm2 (evar B k' :: G) (wk t) (wk A) k.
Proof. intros VA. vstart2. destruct V as [V _]. rewrite !subst_wk12. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_tyeq_wk2 G A B k C k' : VTyEq2 G A B k -> VTyEq2 (evar C k' :: G) (wk A) (wk B) k.
Proof. intros VA. vstart2. destruct V as [V _]. rewrite !subst_wk12. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_eq_wk2 G a b A k B k' : VTmEq2 G a b A k -> VTmEq2 (evar B k' :: G) (wk a) (wk b) (wk A) k.
Proof. intros VA. vstart2. destruct V as [V _]. rewrite !subst_wk12. exact (VA D _ _ Hw Hp V). Qed.

Lemma f_isty_wkr2 G P A k : VTy2 G A k -> VTy2 (erestr P :: G) A k.
Proof. intros VA. vstart2. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_ty_wkr2 G P t A k : VTm2 G t A k -> VTm2 (erestr P :: G) t A k.
Proof. intros VA. vstart2. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_tyeq_wkr2 G P A B k : VTyEq2 G A B k -> VTyEq2 (erestr P :: G) A B k.
Proof. intros VA. vstart2. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_eq_wkr2 G P a b A k : VTmEq2 G a b A k -> VTmEq2 (erestr P :: G) a b A k.
Proof. intros VA. vstart2. exact (VA D _ _ Hw Hp (proj1 V)). Qed.

Lemma f_isty_discharge2 G P A k : haspred G P -> VTy2 (erestr P :: G) A k -> VTy2 G A k.
Proof. intros HP VA. vstart2. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred2 _ _ _ _ _ V HP))). Qed.
Lemma f_ty_discharge2 G P t A k : haspred G P -> VTm2 (erestr P :: G) t A k -> VTm2 G t A k.
Proof. intros HP VA. vstart2. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred2 _ _ _ _ _ V HP))). Qed.
Lemma f_tyeq_discharge2 G P A B k : haspred G P -> VTyEq2 (erestr P :: G) A B k -> VTyEq2 G A B k.
Proof. intros HP VA. vstart2. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred2 _ _ _ _ _ V HP))). Qed.
Lemma f_eq_discharge2 G P a b A k : haspred G P -> VTmEq2 (erestr P :: G) a b A k -> VTmEq2 G a b A k.
Proof. intros HP VA. vstart2. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred2 _ _ _ _ _ V HP))). Qed.

Lemma f_eq_contracted2 G a b A k : VTmEq2 (erestr Pc :: G) a b A k -> VTmEq2 G a b A k.
Proof. intros VA. vstart2. exact (VA D _ _ Hw Hp (conj V (hp_erase _ Hp))). Qed.

(** ** Substitution *)

Lemma VSubEq_inst2 D s s' G A k a : wf D -> haspred D Pe -> VSubEq2 D s s' G -> VTm2 G a A k ->
  VSubEq2 D (scons (subst s a) s) (scons (subst s' a) s') (evar A k :: G).
Proof.
  intros Hw Hp V Va. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (Va D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [P' (X' & _ & _)].
  eapply VSubEq_ext2; eassumption.
Qed.

Lemma f_isty_subst2 G A k B k' a : VTy2 (evar A k :: G) B k' -> VTm2 G a A k -> VTy2 G (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_subst2 G A k t B k' a : VTm2 (evar A k :: G) t B k' -> VTm2 G a A k -> VTm2 G (inst1 t a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_tyeq_subst2 G A k B B' k' a : VTyEq2 (evar A k :: G) B B' k' -> VTm2 G a A k -> VTyEq2 G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_eq_subst2 G A k t u B k' a : VTmEq2 (evar A k :: G) t u B k' -> VTm2 G a A k ->
  VTmEq2 G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart2. rewrite !subst_inst1'2. exact (VB D _ _ Hw Hp (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
