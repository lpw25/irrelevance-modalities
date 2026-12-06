(** * Fundamental lemma, layer e: universes and structural rules. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Universes *)

Lemma rank_usort_S k : rank (usort k) = S (rank k).
Proof. destruct k; reflexivity. Qed.

Lemma notP_usort k : notP (usort k).
Proof. destruct k; exact I. Qed.

Lemma isty_sort D k : wf D -> isty D (tsort k) (usort k).
Proof. intros Hw. destruct k; apply decode; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma typ_sort D k : wf D -> typ D (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros Hw. destruct k; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma univ_LR l D k k0 : wf D -> haspred D Pe -> notP k0 -> kle (usort k) k0 -> rank k < S l -> isty D (tsort k) k0 ->
  LRl (S l) D (tsort k) k0 (uPack D (tsort k) k0 (LRl l) k).
Proof. intros. cbn. apply LRU; try assumption. apply redTy_refl. assumption. Qed.

Lemma kle_refl k : kle k k.
Proof. destruct k; cbn; auto. Qed.

(** The universe at its own sort, at the canonical level. *)
Lemma univ_LR0 D k : wf D -> haspred D Pe ->
  LRl (rank (usort k)) D (tsort k) (usort k) (uPack D (tsort k) (usort k) (LRl (rank k)) k).
Proof.
  intros Hw Hp. rewrite rank_usort_S. apply univ_LR; try assumption.
  - apply notP_usort.
  - apply kle_refl.
  - lia.
  - apply isty_sort; assumption.
Qed.

Lemma univ_elem D k P X Y : rel (usort k) -> LRl (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  exists P0, LRl (rank k) D X k P0 /\ pEq P0 Y /\ exists P1, LRl (rank k) D Y k P1.
Proof.
  intros Hr XP H. destruct (LRl_wf _ _ _ _ _ XP) as (Hw & Hp & _).
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XP (univ_LR0 D k Hw Hp) H) as H'. cbn in H'.
  destruct H' as (_ & _ & _ & H'). destruct (H' Hr) as (_ & _ & Hc).
  destruct Hc as [P0 [[X0] [[P1 [X1]] E]]]. exists P0. split; [exact X0|]. split; [exact E|].
  exists P1; exact X1.
Qed.

Lemma LR_hasnf l rec G X k P : notP k -> LR l rec G X k P -> hasnf X.
Proof.
  intros Hk X0. revert Hk. induction X0; intros Hk; try (cbn in Hk; contradiction); try (apply IHX0; exact Hk);
    match goal with H : redTy _ _ ?W _ |- _ => exists W; split; [apply H | ] end.
  all: try (match goal with E : ?Q = Pe |- _ => subst Q end).
  all: first [ apply canonical_whnf; cbn; exact I | match goal with Hn : neutral _ _ |- _ => exact (proj1 Hn) end ].
Qed.

Lemma LRl_hasnf l G X k P : notP k -> LRl l G X k P -> hasnf X.
Proof. intros Hk X0. destruct l; cbn in X0; eapply LR_hasnf; eassumption. Qed.

Lemma univ_intro D k X Y P0 P1 : wf D -> haspred D Pe ->
  LRl (rank k) D X k P0 -> LRl (rank k) D Y k P1 -> pEq P0 Y ->
  typ D X (tsort k) (usort k) -> typ D Y (tsort k) (usort k) -> tmeq D X Y (tsort k) (usort k) ->
  exists P, LRl (rank (usort k)) D (tsort k) (usort k) P /\ pEq P (tsort k) /\ pTmEq P X Y.
Proof.
  intros Hw Hp X0 X1 E HX HY HXY. pose proof (univ_LR0 D k Hw Hp) as U.
  exists (uPack D (tsort k) (usort k) (LRl (rank k)) k). split; [exact U|]. split.
  - exact (LRl_tyrefl _ _ _ _ _ U).
  - cbn. splits; try assumption. intros Hr.
    assert (Hk : notP k) by (destruct k; cbn in Hr |- *; auto).
    split; [eapply LRl_hasnf; eassumption|]. split; [eapply LRl_hasnf; eassumption|].
    exists P0. split; [constructor; exact X0|]. split; [exists P1; constructor; exact X1 | exact E].
Qed.

(** Universe elements at a non-relevant sort: only typing. *)
Lemma univ_esc D k P X Y : LRl (rank (usort k)) D (tsort k) (usort k) P -> pTmEq P X Y ->
  typ D X (tsort k) (usort k) /\ typ D Y (tsort k) (usort k) /\ tmeq D X Y (tsort k) (usort k).
Proof.
  intros XP H. destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XP H) as [H1 H2].
  splits; [eapply LRl_escTm | eapply LRl_escTm | eapply LRl_escTmEq]; eassumption.
Qed.

(** ** Packs at a non-relevant sort: equality is typing *)

Lemma LR_nonrel_tmeq l rec G A k P t u : ~ rel k -> LR l rec G A k P ->
  typ G t A k -> typ G u A k -> tmeq G t u A k -> pTmEq P t u.
Proof.
  intros Hk X Ht Hu Htu. destruct (LR_LR0 _ _ _ _ _ _ X) as [P0 [X0 E0]]. apply (PE_tmeq1 _ _ _ _ E0).
  destruct X0; cbn; unfold irrTmEq, funTmEq, funTm, sigTmEq, sigTm;
    repeat split; try assumption; try (intros Hr; contradiction);
    try (exfalso; apply Hk; assumption).
Qed.

Lemma LRl_nonrel_tmeq l G A k P t u : ~ rel k -> LRl l G A k P ->
  typ G t A k -> typ G u A k -> tmeq G t u A k -> pTmEq P t u.
Proof. intros Hk X. destruct l; cbn in X; eapply LR_nonrel_tmeq; eassumption. Qed.

Lemma rel_dec k : {rel k} + {~ rel k}.
Proof. destruct k; cbn; auto. Qed.

(** ** Validity: generic shapes *)

Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma VTm_VTmEq G t A k : VTm G t A k -> VTmEq G t t A k.
Proof. intros H; exact H. Qed.

(** ** decode *)

Lemma decode_core G A k :
  (forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
     exists P, LRl (rank (usort k)) D (tsort k) (usort k) P /\ pTmEq P (subst s A) (subst s' A)) ->
  VTy G A k.
Proof.
  intros VA. vstart. destruct (VA D s s' Hw Hp V) as [P (X & H)].
  destruct (rel_dec (usort k)) as [Hr|Hr].
  - destruct (univ_elem _ _ _ _ _ Hr X H) as [P0 (X0 & E0 & _)]. exists P0. split; assumption.
  - destruct k; cbn in Hr; try (exfalso; apply Hr; exact I).
    destruct (univ_esc _ _ _ _ _ X H) as (H1 & H2 & H3).
    exists (propPack D (subst s A) kP). split; [cbn; apply LRprop; [exact Hw | exact Hp | apply decode; exact H1]|].
    cbn. split; [apply decode; exact H2 | apply tyeq_decode; exact H3].
Qed.

Lemma f_decode G A k : VTm G A (tsort k) (usort k) -> VTy G A k.
Proof.
  intros VA. apply decode_core. intros D s s' Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _ & H)].
  exists P. split; assumption.
Qed.

Lemma f_decode_erased G A k : haspred G Pc -> VTm (erestr Pe :: G) A (tsort k) (usort k) -> VTy G A k.
Proof.
  intros _ VA. apply decode_core. intros D s s' Hw Hp V.
  destruct (VA D s s' Hw Hp (conj V Hp)) as [P (X & _ & H)]. exists P. split; assumption.
Qed.

Lemma tyeq_decode_core G A B k :
  (forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
     exists P, LRl (rank (usort k)) D (tsort k) (usort k) P /\ pTmEq P (subst s A) (subst s' B)) ->
  VTyEq G A B k.
Proof.
  intros VA. vstart. destruct (VA D s s' Hw Hp V) as [P (X & H)].
  destruct (VA D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [P' (X' & H')].
  destruct (rel_dec (usort k)) as [Hr|Hr].
  - destruct (univ_elem _ _ _ _ _ Hr X H) as [P0 (X0 & E0 & _)].
    destruct (univ_elem _ _ _ _ _ Hr X' H') as [P0' (_ & _ & [P1 X1])].
    exists P0, P1. splits; assumption.
  - destruct k; cbn in Hr; try (exfalso; apply Hr; exact I).
    destruct (univ_esc _ _ _ _ _ X H) as (H1 & H2 & H3).
    destruct (univ_esc _ _ _ _ _ X' H') as (_ & H2' & _).
    exists (propPack D (subst s A) kP), (propPack D (subst s B) kP).
    split; [cbn; apply LRprop; [exact Hw | exact Hp | apply decode; exact H1]|].
    split; [cbn; apply LRprop; [exact Hw | exact Hp | apply decode; exact H2']|].
    cbn. split; [apply decode; exact H2 | apply tyeq_decode; exact H3].
Qed.

Lemma f_tyeq_decode G A B k : VTmEq G A B (tsort k) (usort k) -> VTyEq G A B k.
Proof.
  intros VA. apply tyeq_decode_core. intros D s s' Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _ & H)].
  exists P. split; assumption.
Qed.

Lemma f_tyeq_decode_erased G A B k : haspred G Pc -> VTmEq (erestr Pe :: G) A B (tsort k) (usort k) -> VTyEq G A B k.
Proof.
  intros _ VA. apply tyeq_decode_core. intros D s s' Hw Hp V.
  destruct (VA D s s' Hw Hp (conj V Hp)) as [P (X & _ & H)]. exists P. split; assumption.
Qed.

(** ** Variables and conversion *)

Lemma f_var G n A k : lookup G n A k -> VTm G (tvar n) A k.
Proof.
  intros Hl. vstart. destruct (VSubEq_var _ _ _ _ _ _ _ V Hl) as [P (X & E & H)].
  exists P. cbn. split; [exact X | split; assumption].
Qed.

(** From an equality at [s, s'], the facts at [s, s] and the pack at [B[s]]. *)
Lemma VTyEq_conv G A B k D s s' : VTyEq G A B k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  forall P, LRl (rank k) D (subst s A) k P ->
  exists Q, LRl (rank k) D (subst s B) k Q /\ PackEq P Q /\ pEq Q (subst s' B).
Proof.
  intros VAB Hw Hp V P X.
  destruct (VAB D s s' Hw Hp V) as [P2 [Q (X2 & Y & E2)]].
  destruct (VAB D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [P3 [Q3 (X3 & Y3 & E3)]].
  assert (Eb : pEq P (subst s B)) by exact (pEq_irr _ _ _ _ _ _ _ X3 X E3).
  pose proof (LRl_conv _ _ _ _ _ _ _ X Y Eb) as PQ.
  exists Q. split; [exact Y|]. split; [exact PQ|].
  apply (PE_eq1 _ _ _ PQ). exact (pEq_irr _ _ _ _ _ _ _ X2 X E2).
Qed.

Lemma f_ty_conv G t A B k : VTm G t A k -> VTyEq G A B k -> VTm G t B k.
Proof.
  intros Vt VAB. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTyEq_conv _ _ _ _ _ _ _ VAB Hw Hp V P X) as [Q (Y & PQ & EQ)].
  exists Q. split; [exact Y|]. split; [exact EQ | exact (PE_tmeq1 _ _ _ _ PQ H)].
Qed.

Lemma f_eq_conv G a b A B k : VTmEq G a b A k -> VTyEq G A B k -> VTmEq G a b B k.
Proof.
  intros Vt VAB. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTyEq_conv _ _ _ _ _ _ _ VAB Hw Hp V P X) as [Q (Y & PQ & EQ)].
  exists Q. split; [exact Y|]. split; [exact EQ | exact (PE_tmeq1 _ _ _ _ PQ H)].
Qed.

(** ** Weakening, restriction, discharge *)

Lemma f_isty_wk G A k B k' : VTy G A k -> VTy (evar B k' :: G) (wk A) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_ty_wk G t A k B k' : VTm G t A k -> VTm (evar B k' :: G) (wk t) (wk A) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_tyeq_wk G A B k C k' : VTyEq G A B k -> VTyEq (evar C k' :: G) (wk A) (wk B) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_eq_wk G a b A k B k' : VTmEq G a b A k -> VTmEq (evar B k' :: G) (wk a) (wk b) (wk A) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.

Lemma f_isty_wkr G P A k : VTy G A k -> VTy (erestr P :: G) A k.
Proof. intros VA. vstart. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_ty_wkr G P t A k : VTm G t A k -> VTm (erestr P :: G) t A k.
Proof. intros VA. vstart. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_tyeq_wkr G P A B k : VTyEq G A B k -> VTyEq (erestr P :: G) A B k.
Proof. intros VA. vstart. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_eq_wkr G P a b A k : VTmEq G a b A k -> VTmEq (erestr P :: G) a b A k.
Proof. intros VA. vstart. exact (VA D _ _ Hw Hp (proj1 V)). Qed.

Lemma f_isty_discharge G P A k : haspred G P -> VTy (erestr P :: G) A k -> VTy G A k.
Proof. intros HP VA. vstart. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred _ _ _ _ _ V HP))). Qed.
Lemma f_ty_discharge G P t A k : haspred G P -> VTm (erestr P :: G) t A k -> VTm G t A k.
Proof. intros HP VA. vstart. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred _ _ _ _ _ V HP))). Qed.
Lemma f_tyeq_discharge G P A B k : haspred G P -> VTyEq (erestr P :: G) A B k -> VTyEq G A B k.
Proof. intros HP VA. vstart. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred _ _ _ _ _ V HP))). Qed.
Lemma f_eq_discharge G P a b A k : haspred G P -> VTmEq (erestr P :: G) a b A k -> VTmEq G a b A k.
Proof. intros HP VA. vstart. exact (VA D _ _ Hw Hp (conj V (VSubEq_haspred _ _ _ _ _ V HP))). Qed.

Lemma f_eq_contracted G a b A k : VTmEq (erestr Pc :: G) a b A k -> VTmEq G a b A k.
Proof. intros VA. vstart. exact (VA D _ _ Hw Hp (conj V (hp_erase _ Hp))). Qed.

(** ** Substitution *)

Lemma VSubEq_inst D s s' G A k a : wf D -> haspred D Pe -> VSubEq D s s' G -> VTm G a A k ->
  VSubEq D (scons (subst s a) s) (scons (subst s' a) s') (evar A k :: G).
Proof.
  intros Hw Hp V Va. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (Va D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P' (X' & _ & _)].
  eapply VSubEq_ext; eassumption.
Qed.

Lemma f_isty_subst G A k B k' a : VTy (evar A k :: G) B k' -> VTm G a A k -> VTy G (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_subst G A k t B k' a : VTm (evar A k :: G) t B k' -> VTm G a A k -> VTm G (inst1 t a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_tyeq_subst G A k B B' k' a : VTyEq (evar A k :: G) B B' k' -> VTm G a A k -> VTyEq G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_eq_subst G A k t u B k' a : VTmEq (evar A k :: G) t u B k' -> VTm G a A k ->
  VTmEq G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
