(** * Fundamental lemma, layer S: the closed modality; locks and crisp substitution. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8 NFundSum.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma VSubEq_restr D s s' G : haspred D -> VSubEq D s s' G -> VSubEq D s s' (erestr :: G).
Proof. intros Hp V. split; [exact V | exact Hp]. Qed.

Lemma nonrel_kP : ~ rel kP.
Proof. cbn. intros []. Qed.

(** A non-relevant judgement at a substitution: typing suffices. *)
Lemma nonrel_V G t u A k : ~ rel k -> VTy G A k ->
  (forall D s s', wf D -> haspred D -> VSubEq D s s' G ->
     typ D (subst s t) (subst s A) k /\ typ D (subst s' u) (subst s A) k /\
     tmeq D (subst s t) (subst s' u) (subst s A) k) ->
  VTmEq G t u A k.
Proof.
  intros Hr VA H. vstart. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  destruct (H D s s' Hw Hp V) as (H1 & H2 & H3).
  exists P. splits; [exact X | exact E | exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X H1 H2 H3)].
Qed.

(** ** Closed modalities *)

Lemma VTy_closed G A k : VTy G A k -> VTy G (tclosed k A) kP.
Proof.
  intros VA. vstart. cbn [subst]. pose proof (VTy_isty _ _ _ _ _ _ VA Hw Hp V) as HA.
  pose proof (VTy_isty _ _ _ _ _ _ VA Hw Hp (VSubEq_refl_r _ _ _ _ V)) as HA'.
  destruct (prop_TyAt D (tclosed k (subst s A)) (tclosed k (subst s' A)) Hw Hp) as (_ & _ & _ & P & X & E);
    try (apply decode, ty_closedform, isty_code; assumption).
  exists P. split; assumption.
Qed.

Lemma inst1_boxinst B a : inst1 (boxinst B) a = inst1 B (tcbox a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma boxinst_ren C : inst1 (ren (upr S) C) (tcbox (tvar 0)) = boxinst C.
Proof. unfold inst1, boxinst. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma tyeq_boxinst D X k C C' kC : tyeq (evar (tclosed k X) kP :: D) C C' kC ->
  isty D X k -> tyeq (evar X k :: D) (boxinst C) (boxinst C') kC.
Proof.
  intros H HX. destruct (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ H)) as [HwD HC].
  assert (Hw1 : wf (evar X k :: D)) by (constructor; assumption).
  pose proof (wren_wk1 _ _ _ Hw1) as w1.
  pose proof (ren_isty _ _ _ _ _ HC w1) as HC'.
  pose proof (wren_up_isty _ _ _ _ _ HC' w1) as W.
  pose proof (ren_tyeq _ _ _ _ _ _ H W) as R.
  assert (Hc : typ (evar X k :: D) (tcbox (tvar 0)) (ren S (tclosed k X)) kP).
  { cbn [ren]. apply ty_cbox. apply ty_var; [exact Hw1 | exact (look_here X k D)]. }
  pose proof (tyeq_subst _ _ _ _ _ _ _ R Hc) as T. rewrite !boxinst_ren in T. exact T.
Qed.

Lemma f_cong_cbox G a a' A k : VTmEq G a a' A k ->
  VTmEq G (tcbox a) (tcbox a') (tclosed k A) kP.
Proof.
  intros Va. apply nonrel_V; [apply nonrel_kP | exact (VTy_closed _ _ _ (VTm_VTy _ _ _ _ _ Va)) |].
  intros D s s' Hw Hp V. cbn [subst].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  splits; [apply ty_cbox; exact Ta | apply ty_cbox; exact Ta' | apply cong_cbox; exact Taa'].
Qed.

Lemma f_cbox G a A k : VTm G a A k -> VTm G (tcbox a) (tclosed k A) kP.
Proof. apply f_cong_cbox. Qed.

Lemma typ_restr_flat_in D t A k : haspred D -> typ (erestr :: D) t A k -> typ (erestr :: elock Mflat :: D) t A k.
Proof.
  intros Hp H. pose proof (typ_wf _ _ _ _ H) as Hw. pose proof (wf_inv_restr _ Hw) as HwD.
  pose proof (ren_typ _ _ _ _ _ _ H (wren_restr _ _ _ (wren_flat_in_phase _ HwD Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma tmeq_restr_flat_in D t u A k : haspred D -> tmeq (erestr :: D) t u A k ->
  tmeq (erestr :: elock Mflat :: D) t u A k.
Proof.
  intros Hp H. pose proof (tmeq_wf _ _ _ _ _ H) as Hw. pose proof (wf_inv_restr _ Hw) as HwD.
  pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_restr _ _ _ (wren_flat_in_phase _ HwD Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.

(** ** The flat modality *)

(** Worlds under a [♭]-lock: under [¶] every variable is crisp, so a valid
    substitution into [Γ] is also one at [♭, Δ]. *)

Lemma VEnt_pw D s1 s1' s2 s2' A k : (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  VEnt D s1 s1' A k -> VEnt D s2 s2' A k.
Proof.
  intros E E' [P [P' (X & X' & Eq & H)]].
  rewrite (subst_ext A (shift s1) (shift s2) (fun n => E (S n))) in X.
  rewrite (subst_ext A (shift s1') (shift s2') (fun n => E' (S n))) in X', Eq.
  rewrite E, E' in H. exists P, P'. splits; assumption.
Qed.

Lemma VSubEq_pw_both D G : forall s1 s1' s2 s2', (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  (VSubEq D s1 s1' G -> VSubEq D s2 s2' G) /\ (VSubEqC D s1 s1' G -> VSubEqC D s2 s2' G).
Proof.
  induction G as [|[A k| |A k|[|]] G IH]; intros s1 s1' s2 s2' E E'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw _ _ _ _ _ _ _ E E' Ee)].
  - exact (proj2 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _ _ _ E E') V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _ _ _ E E') V) | exact H].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw _ _ _ _ _ _ _ E E' Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n))) V)
                                  | exact (VEnt_pw _ _ _ _ _ _ _ E E' Ee)].
  - destruct (hasp G); [exact (proj1 (IH _ _ _ _ E E') V) | exact (proj2 (IH _ _ _ _ E E') V)].
  - exact (proj2 (IH _ _ _ _ E E') V).
  - exact (proj1 (IH _ _ _ _ E E') V).
  - exact (proj1 (IH _ _ _ _ E E') V).
Qed.

Lemma VSubEq_pw D s1 s1' s2 s2' G : (forall n, s1 n = s2 n) -> (forall n, s1' n = s2' n) ->
  VSubEq D s1 s1' G -> VSubEq D s2 s2' G.
Proof. intros E E'. exact (proj1 (VSubEq_pw_both D G s1 s1' s2 s2' E E')). Qed.

Lemma wf_flat D : wf D -> wf (elock Mflat :: D).
Proof. intros H. exact (wf_lock _ _ H). Qed.

Lemma hp_flat D : haspred D -> haspred (elock Mflat :: D).
Proof. intros H. exact (hp_lock _ _ H). Qed.

Lemma VSubEq_flat0 D s s' G : wf D -> haspred D -> VSubEq D s s' G -> VSubEq (elock Mflat :: D) s s' G.
Proof.
  intros Hw Hp V. pose proof (VSubEq_wk _ _ _ _ _ _ (wren_flat_in_phase _ Hw Hp) V) as V'.
  exact (VSubEq_pw _ _ _ _ _ _ (fun n => ren_id (s n)) (fun n => ren_id (s' n)) V').
Qed.

(** A valid substitution at [Δ] is one into [♭Γ] at [♭Δ]. *)
Lemma VSubEq_flat D s s' G : wf D -> haspred D -> VSubEq D s s' G ->
  VSubEq (elock Mflat :: D) s s' (elock Mflat :: G).
Proof. intros Hw Hp V. exact (VSubEq_lock Mflat _ _ _ _ (VSubEq_flat0 _ _ _ _ Hw Hp V)). Qed.

Lemma VSubEq_lockF D s s' G : VSubEq D s s' G -> VSubEq D s s' (elock Mflat :: G).
Proof. exact (VSubEq_lock Mflat D s s' G). Qed.

Lemma VTy_unlock m G A k : VTy (elock m :: G) A k -> VTy G A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_lock m _ _ _ _ V)). Qed.
Lemma VTm_unlock m G t A k : VTm (elock m :: G) t A k -> VTm G t A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_lock m _ _ _ _ V)). Qed.
Lemma VTyEq_unlock m G A B k : VTyEq (elock m :: G) A B k -> VTyEq G A B k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_lock m _ _ _ _ V)). Qed.
Lemma VTmEq_unlock m G t u A k : VTmEq (elock m :: G) t u A k -> VTmEq G t u A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_lock m _ _ _ _ V)). Qed.

Lemma VSubEq_unflat D s s' G : wf D -> VSubEq (elock Mflat :: D) s s' G -> VSubEq D s s' G.
Proof.
  intros Hw V. pose proof (VSubEq_wk _ _ _ _ _ _ (wren_flat_out _ Hw) V) as V'.
  exact (VSubEq_pw _ _ _ _ _ _ (fun n => ren_id (s n)) (fun n => ren_id (s' n)) V').
Qed.

(** Packs move between [Δ] and [♭, Δ] (under [¶]). *)
Lemma LRl_flat_in L D A k P : wf D -> haspred D -> LRl L D A k P ->
  exists P', LRl L (elock Mflat :: D) A k P' /\ PackWk (fun n => n) P P'.
Proof.
  intros Hw Hp X. destruct (LRl_wk _ _ _ _ _ X _ _ (wren_flat_in_phase _ Hw Hp)) as [P' (X' & W)].
  rewrite ren_id in X'. exists P'. split; assumption.
Qed.

Lemma LRl_flat_out L D A k P : wf D -> LRl L (elock Mflat :: D) A k P ->
  exists P', LRl L D A k P' /\ PackWk (fun n => n) P P'.
Proof.
  intros Hw X. destruct (LRl_wk _ _ _ _ _ X _ _ (wren_flat_out _ Hw)) as [P' (X' & W)].
  rewrite ren_id in X'. exists P'. split; assumption.
Qed.

Lemma PackWk_id_tmeq P P' t u : PackWk (fun n => n) P P' -> pTmEq P t u -> pTmEq P' t u.
Proof. intros (_ & _ & W) H. pose proof (W _ _ H) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma PackWk_id_eq P P' B : PackWk (fun n => n) P P' -> pEq P B -> pEq P' B.
Proof. intros (W & _ & _) H. pose proof (W _ H) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma flat_isty D A k : haspred D -> isty (elock Mflat :: D) A k -> isty D (tflat k A) k.
Proof. intros Hp Hi. apply decode, ty_flatform, isty_code; exact Hi. Qed.

Lemma nonrel_irr D a b A k : ~ rel k -> haspred D -> isty D A k -> typ D a A k -> typ D b A k -> tmeq D a b A k.
Proof.
  intros Hr Hp HA Ha Hb. destruct k as [i|]; [contradiction Hr; exact Logic.I |].
  exact (prop_irr _ _ _ _ Hp HA Ha Hb).
Qed.

(** Introduction and inversion for the flat pack. *)
Lemma reds_whnf_refl ph t w : reds ph t w -> whnf ph t -> whnf ph w -> w = t.
Proof. intros R Ht Hw. exact (reds_whnf_det _ _ _ _ R Hw (reds_refl _ _) Ht). Qed.

(** ** Crisp substitution *)

Lemma VSubEq_cinst D s s' G A k a : wf D -> haspred D -> VSubEq D s s' G -> VTm (elock Mflat :: G) a A k ->
  VSubEq D (scons (subst s a) s) (scons (subst s' a) s') (ecrisp A k :: G).
Proof. intros Hw Hp V Va. exact (VSubEq_inst D s s' G A k a Hw Hp V (VTm_unlock _ _ _ _ _ Va)). Qed.

Lemma f_isty_csubst G A k B k' a : VTy (ecrisp A k :: G) B k' -> VTm (elock Mflat :: G) a A k -> VTy G (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_csubst G A k t B k' a : VTm (ecrisp A k :: G) t B k' -> VTm (elock Mflat :: G) a A k ->
  VTm G (inst1 t a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_tyeq_csubst G A k B B' k' a : VTyEq (ecrisp A k :: G) B B' k' -> VTm (elock Mflat :: G) a A k ->
  VTyEq G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_eq_csubst G A k t u B k' a : VTmEq (ecrisp A k :: G) t u B k' -> VTm (elock Mflat :: G) a A k ->
  VTmEq G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstart. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubEq_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.

(** ** The sharp modality *)

Lemma sharp_isty D A k : haspred D -> isty D A k -> isty D (tsharp k A) k.
Proof. intros Hp Hi. apply decode, ty_sharpform, isty_code; assumption. Qed.

Lemma sel_ty D A M k : haspred D -> isty D A k -> typ D M (tsharp k A) k -> typ D (tsel M) A k.
Proof. intros Hp Hi HM. apply ty_sel; [apply isty_flat_in | apply typ_flat_in]; assumption. Qed.

Lemma sint_ty D A a k : isty D A k -> typ D a A k -> typ D (tsint a) (tsharp k A) k.
Proof. intros Hi Ha. exact (ty_sint _ _ _ _ Hi (typ_sharp_in _ _ _ _ Ha)). Qed.

(** ** Elimination of the flat modality *)

Lemma subst_flatinst_any s C : subst s (flatinst C) = subst (scons (tfint (s 0)) (shift s)) C.
Proof. unfold flatinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma subst_scons_flatinst m s C : subst (scons m s) (flatinst C) = inst1 (subst (ups s) C) (tfint m).
Proof. rewrite subst_flatinst_any. exact (subst_scons (tfint m) s C). Qed.

(** Extending a valid substitution under a crisp binder. *)
Lemma VSubEq_cup G A k D s s' F : VTy (elock Mflat :: G) A k -> wf D -> haspred D -> VSubEq D s s' G ->
  isty (elock Mflat :: D) F k -> tyeq D (subst s A) F k ->
  VSubEq (ecrisp F k :: D) (ups s) (ups s') (ecrisp A k :: G).
Proof.
  intros VA Hw Hp V HF HAF.
  assert (Hw1 : wf (ecrisp F k :: D)) by (apply wf_crisp; assumption).
  pose proof (wren_wkc _ _ _ Hw1) as w.
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as V1.
  pose proof (wren_haspred _ _ _ w Hp) as Hp1.
  destruct (VA (ecrisp F k :: D) (fun n => ren S (s n)) (fun n => ren S (s' n)) Hw1 Hp1 (VSubEq_lock Mflat _ _ _ _ (V1))) as [P (X & E)].
  destruct (VA (ecrisp F k :: D) (fun n => ren S (s' n)) (fun n => ren S (s' n)) Hw1 Hp1 ((VSubEq_lock Mflat _ _ _ _ (VSubEq_refl_r _ _ _ _ V1))))
    as [P' (X' & _)].
  assert (Ht : typ (ecrisp F k :: D) (tvar 0) (subst (fun n => ren S (s n)) A) k).
  { rewrite <- ren_subst. apply ty_conv with (A := wk F).
    - apply ty_var; [exact Hw1 | apply look_chere].
    - unfold wk. apply tyeq_sym. exact (ren_tyeq _ _ _ _ _ _ HAF w). }
  destruct (LRl_reflect _ _ _ _ _ X) as [_ R].
  assert (H0 : pTmEq P (tvar 0) (tvar 0)) by (apply R; try assumption; try apply ne_var; apply eq_refl'; exact Ht).
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 X X' E H0).
Qed.

(** The motive at the introduction of the crisp variable. *)
Lemma flet_body G A k C N N' kC D s s' m m' PA : VTy (elock Mflat :: G) A k ->
  VTmEq (ecrisp A k :: G) N N' (flatinst C) kC -> wf D -> haspred D -> VSubEq D s s' G ->
  LRl (rank k) D (subst s A) k PA -> pTmEq PA m m' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) (tfint m)) kC Q /\
    pTmEq Q (inst1 (subst (ups s) N) m) (inst1 (subst (ups s') N') m').
Proof.
  intros VA VN Hw Hp V XA H.
  destruct (VA D s s' Hw Hp (VSubEq_lockF _ _ _ _ V)) as [PAD (XAD & EAD)].
  destruct (VA D s' s' Hw Hp (VSubEq_lockF _ _ _ _ (VSubEq_refl_r _ _ _ _ V))) as [PAD' (XAD' & _)].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XAD XAD' EAD (pTmEq_irr _ _ _ _ _ _ _ _ XA XAD H)) as V'.
  destruct (VN D (scons m s) (scons m' s') Hw Hp V') as [Q (YQ & _ & HQ)].
  rewrite subst_scons_flatinst in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
Qed.

(** The motive at reducibly equal scrutinees. *)
Lemma flet_motive G A k C kC D s m m' PF : VTy (evar (tflat k A) k :: G) C kC ->
  wf D -> haspred D -> VSubEq D s s G -> LRl (rank k) D (tflat k (subst s A)) k PF -> pTmEq PF m m' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) m) kC Q /\ pEq Q (inst1 (subst (ups s) C) m').
Proof.
  intros VC Hw Hp V XF H.
  pose proof (VSubEq_ext D s s G (tflat k A) k _ _ _ _ V XF XF (LRl_tyrefl _ _ _ _ _ XF) H) as Vw.
  destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons in XP, EP. exists P. split; assumption.
Qed.

Lemma VTm_unlock_restr m G t A k : VTm (erestr :: elock m :: G) t A k -> VTm (erestr :: G) t A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (conj (VSubEq_lock m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTmEq_unlock_restr m G t u A k : VTmEq (erestr :: elock m :: G) t u A k -> VTmEq (erestr :: G) t u A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (conj (VSubEq_lock m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTyEq_unlock_restr m G A B k : VTyEq (erestr :: elock m :: G) A B k -> VTyEq (erestr :: G) A B k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (conj (VSubEq_lock m _ _ _ _ (proj1 V)) (proj2 V))). Qed.

