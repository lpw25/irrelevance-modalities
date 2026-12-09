(** * Types at [¶]-worlds, from layer S.

    At a context that proves [¶], layer S gives every type a shape normal
    form ([redTy]) whose structure it inverts, and the substitution of
    equal terms into equal types. This file collects these facts for the
    second pass (layer C): presuppositions, inversion of shape normal
    forms, canonical forms, substitution into the motives of eliminators,
    and context conversion. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReCumul NValid NFund0 NFund4 NFundSum NFundId NFundEx NFundST NFundMain NEInv
  ShapeTransparency.

(** ** Generalities *)

Lemma lookup_det G n A k : lookup G n A k -> forall A2 k2, lookup G n A2 k2 -> A = A2 /\ k = k2.
Proof.
  intros H1 A2 k2 H2.
  pose proof (lookup_nth _ _ _ _ H1) as E1. rewrite (lookup_nth _ _ _ _ H2) in E1. injection E1; auto.
Qed.

Lemma neutral_whnf ph t : neutral ph t -> whnf ph t.
Proof. intros [H _]; exact H. Qed.

(** A weak-head normal form only reduces to itself. *)
Lemma reds_whnf_eq ph W W' : reds ph W W' -> whnf ph W -> W = W'.
Proof. destruct 1 as [|t u v Ht]; [reflexivity | intros Hw; destruct (whnf_no_red _ _ _ Ht Hw)]. Qed.

Lemma redTy_whnf_eq G W W' k : redTy G W W' k -> whnf phs W -> W = W'.
Proof. intros [R _]. exact (reds_whnf_eq _ _ _ R). Qed.

(** Reduction to a weak-head normal form goes through every reduct. *)
Lemma reds_whnf_through ph t u w : reds ph t u -> reds ph t w -> whnf ph w -> reds ph u w.
Proof.
  intros R1. revert w. induction R1 as [t|t t1 u S1 _ IH]; intros w R2 Hw; [exact R2|].
  destruct R2 as [|t t2 w S2 R2].
  - destruct (whnf_no_red _ _ _ S1 Hw).
  - pose proof (red_det _ _ _ _ S1 S2) as <-. exact (IH _ R2 Hw).
Qed.

Lemma rel_notP k : rel k -> notP k.
Proof. destruct k; cbn; tauto. Qed.

Lemma sumsort_notP k : sumsort k -> notP k.
Proof. destruct k; cbn; tauto. Qed.

Lemma kle_notP_l k0 k : kle k0 k -> notP k -> notP k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma notP_kle_sumsort k0 k : notP k -> kle k0 k -> sumsort k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma usort_notP k k' : notP k -> kle (usort k') k -> notP (usort k').
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma flatinst_wk t : flatinst (wk t) = wk t.
Proof. unfold flatinst, wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n. reflexivity. Qed.

Lemma upr_n_id k n : upr_n k (fun n => n) n = n.
Proof. revert n. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. f_equal. apply IH. Qed.

Lemma inst1_upS_var0 X : inst1 (ren (upr S) X) (tvar 0) = X.
Proof.
  unfold inst1. rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity.
Qed.

(** ** Presuppositions *)

Lemma c_typ_isty G t A k : haspred G -> typ G t A k -> isty G A k.
Proof.
  intros Hp Ht. destruct (reducible _ _ _ _ Hp Ht) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

Lemma c_tmeq_typ G t u A k : haspred G -> tmeq G t u A k -> typ G t A k /\ typ G u A k.
Proof.
  intros Hp E. pose proof (tmeq_wf _ _ _ _ _ E) as Hw.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P (X & _ & H)]. rewrite !subst_id in X. rewrite !subst_id in H.
  apply LRl_recl in X. split; [eapply LR_pTmEq_l | eapply LR_pTmEq_r]; eassumption.
Qed.

Lemma c_tyeq_isty G A B k : haspred G -> tyeq G A B k -> isty G A k /\ isty G B k.
Proof.
  intros Hp E. pose proof (tyeq_wf _ _ _ _ E) as Hw.
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P [Q (X & _ & _)]]. rewrite !subst_id in X.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ X))) as HA. split; [exact HA | exact (e_isty_r _ _ _ _ Hp HA E)].
Qed.

(** ** Inversion of shape normal forms *)

Ltac winv R :=
  match goal with r : redTy _ _ _ _ |- _ =>
    tryif constr_eq r R then fail else
    let E := fresh "E" in
    pose proof (redTy_det _ _ _ _ _ _ R ltac:(apply canonical_whnf; exact Logic.I) r) as E;
    first [ specialize (E ltac:(apply canonical_whnf; exact Logic.I))
          | match goal with n0 : neutral phs _ |- _ => specialize (E (proj1 n0)) end ];
    first [ discriminate E
          | subst; exfalso; match goal with n0 : neutral phs _ |- _ => apply (proj2 n0); exact Logic.I end
          | injection E; intros; subst
          | clear E ]
  end.

Ltac winv_start :=
  let Hp := fresh "Hp" in let Hk := fresh "Hk" in let R := fresh "R" in
  intros Hp Hk R;
  let l := fresh "l" in let P0 := fresh "P0" in let X0 := fresh "X0" in
  destruct (e_LR0 _ _ _ Hp (redTy_isty_l _ _ _ _ R)) as (l & P0 & _ & X0 & _);
  revert Hp Hk R; destruct X0; intros Hp Hk R; [cbn in Hk; contradiction | ..];
  winv R;
  repeat split;
  first [ assumption
        | eapply (fun H => proj2 (proj2 (LR_wf _ _ _ _ _ _ H))); eassumption
        | eapply LR_pTm; eassumption ].

Lemma inv_pi G A k kA kB F B : haspred G -> notP k -> redTy G A (tpi kA kB F B) k ->
  kle (kpi kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
Proof. winv_start. Qed.

Lemma inv_sig G A k kA kB F B : haspred G -> notP k -> redTy G A (tsig kA kB F B) k ->
  kle (ksig kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
Proof. winv_start. Qed.

Lemma inv_sum G A k k0 A1 A2 : haspred G -> notP k -> redTy G A (tsum k0 A1 A2) k ->
  kle k0 k /\ isty G A1 k0 /\ isty G A2 k0.
Proof. winv_start. Qed.

Lemma inv_id G A k kA A0 a b : haspred G -> notP k -> redTy G A (tid kA A0 a b) k ->
  kle (kT (lvl kA)) k /\ isty G A0 kA /\ typ G a A0 kA /\ typ G b A0 kA.
Proof. winv_start. Qed.

Lemma inv_param G A k kI k' I : haspred G -> notP k -> redTy G A (tparam kI k' I) k ->
  kle (kpi kI (usort k')) k /\ isty G I kI.
Proof. winv_start. Qed.

Lemma inv_U G A k k' : haspred G -> notP k -> redTy G A (tsort k') k -> kle (usort k') k.
Proof. winv_start. Qed.

Lemma inv_unitT G A k : haspred G -> notP k -> redTy G A tunitT k -> kle (kT 0) k.
Proof. winv_start. Qed.

(** Sums are of relevant types. *)
Lemma inv_sum_sort G A k k0 A1 A2 : haspred G -> notP k -> redTy G A (tsum k0 A1 A2) k -> sumsort k0.
Proof. intros Hp Hk R. destruct (inv_sum _ _ _ _ _ _ Hp Hk R) as [K _]. exact (notP_kle_sumsort _ _ Hk K). Qed.

(** Every type of relevant sort has a shape normal form. *)
Lemma c_whnf G A k : haspred G -> notP k -> isty G A k -> exists W, redTy G A W k /\ whnf phs W.
Proof.
  intros Hp Hk Hi. destruct (e_LR0 _ _ _ Hp Hi) as (l & P0 & _ & X0 & _).
  revert Hk. destruct X0; intros Hk; [cbn in Hk; contradiction | ..];
    eexists; (split; [eassumption |]);
    first [ apply canonical_whnf; exact Logic.I | match goal with H : neutral _ _ |- _ => exact (proj1 H) end ].
Qed.

(** ** Sorts *)

Lemma redTy_liftT_le G A B i j : i <= j -> redTy G A B (kT i) -> redTy G A B (kT j).
Proof.
  intros Hij (R & H1 & H2 & E). split; [exact R|].
  split; [|split]; [eapply isty_liftT_le | eapply isty_liftT_le | eapply tyeq_liftT_le]; eassumption.
Qed.

(** A shape normal form at a sort is one at every relevant sort of the type. *)
Lemma redTy_sort G A W k k' : haspred G -> notP k' -> redTy G A W k -> whnf phs W -> isty G A k' -> redTy G A W k'.
Proof.
  intros Hp Hk' R HW HA. destruct (c_whnf _ _ _ Hp Hk' HA) as (W' & R' & HW').
  rewrite (redTy_det _ _ _ _ _ _ R HW R' HW'). exact R'.
Qed.

Lemma code_up G X Y k1 k2 : kle k1 k2 -> tmeq G X Y (tsort k1) (usort k1) -> tmeq G X Y (tsort k2) (usort k2).
Proof.
  destruct k1 as [i|], k2 as [j|]; cbn; try contradiction; intros H; [| exact (fun E => E)].
  induction H; intros E; [exact E | apply eq_cumulT; auto].
Qed.

Lemma code_typ_up G X k1 k2 : kle k1 k2 -> typ G X (tsort k1) (usort k1) -> typ G X (tsort k2) (usort k2).
Proof.
  destruct k1 as [i|], k2 as [j|]; cbn; try contradiction; intros H; [| exact (fun E => E)].
  induction H; intros E; [exact E | apply ty_cumulT; auto].
Qed.

Lemma tm_down G t A W k k0 : redTy G A W k -> kle k0 k -> isty G W k0 -> typ G t A k -> typ G t W k0.
Proof.
  intros R Hk HW Ht. eapply typ_lower; [exact (kle_kleq0 _ _ Hk) | exact HW |].
  eapply ty_conv; [exact Ht | exact (proj2 (proj2 (proj2 R)))].
Qed.

Lemma tmeq_down G t u A W k k0 : redTy G A W k -> kle k0 k -> isty G W k0 -> tmeq G t u A k -> tmeq G t u W k0.
Proof.
  intros R Hk HW H. eapply tmeq_lower; [exact (kle_kleq0 _ _ Hk) | exact HW |].
  eapply eq_conv; [exact H | exact (proj2 (proj2 (proj2 R)))].
Qed.

Lemma tm_up G t A W k k0 : redTy G A W k -> kle k0 k -> typ G t W k0 -> typ G t A k.
Proof.
  intros R Hk H. eapply ty_conv; [exact (typ_kleq _ _ _ _ _ (kle_kleq0 _ _ Hk) H)|].
  apply tyeq_sym. exact (proj2 (proj2 (proj2 R))).
Qed.

Lemma tmeq_up G t u A W k k0 : redTy G A W k -> kle k0 k -> tmeq G t u W k0 -> tmeq G t u A k.
Proof.
  intros R Hk H. eapply eq_conv; [exact (tmeq_kleq _ _ _ _ _ _ (kle_kleq0 _ _ Hk) H)|].
  apply tyeq_sym. exact (proj2 (proj2 (proj2 R))).
Qed.

(** ** Types of formers *)

Lemma isty_pi_c G kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tpi kA kB F B) (kpi kA kB).
Proof. intros HF HB. apply decode, ty_piform; apply isty_code; assumption. Qed.

Lemma isty_sig_c G kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tsig kA kB F B) (ksig kA kB).
Proof. intros HF HB. apply decode, ty_sigform; apply isty_code; assumption. Qed.

Lemma isty_sum_c G k A B : sumsort k -> isty G A k -> isty G B k -> isty G (tsum k A B) k.
Proof. intros Hk HA HB. apply decode, ty_sumform; [exact Hk | apply isty_code; assumption ..]. Qed.

Lemma isty_id_c G kA A a b : isty G A kA -> typ G a A kA -> typ G b A kA -> isty G (tid kA A a b) (kT (lvl kA)).
Proof. intros HA Ha Hb. apply decode, ty_idform; [apply isty_code|..]; assumption. Qed.

Lemma isty_param_c G kI k I : isty G I kI -> isty G (tparam kI k I) (kpi kI (usort k)).
Proof. intros HI. apply decode, ty_paramform, isty_code. exact HI. Qed.

Lemma isty_unitT G : wf G -> isty G tunitT (kT 0).
Proof. intros Hw. apply decode, ty_unitTform. exact Hw. Qed.

Lemma isty_flat_c G A k : isty (elock Mflat :: G) A k -> isty G (tflat k A) k.
Proof. intros Hi. apply decode, ty_flatform, isty_code. exact Hi. Qed.

(** ** Substitution of equal terms, by the fundamental lemma of layer S *)

Lemma tyeq_of_V G A B k : VTyEq G A B k -> wf G -> haspred G -> tyeq G A B k.
Proof.
  intros V Hw Hp. destruct (V G tvar tvar Hw Hp (VSubEq_id _ Hw Hp)) as [P [Q (X & _ & E)]].
  rewrite !subst_id in X, E. exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Definition fVTy := proj1 (proj2 fundamental).
Definition fVTyEq := proj1 (proj2 (proj2 (proj2 fundamental))).

Lemma VSubEq_cons D s s' G A k a a' : wf D -> haspred D -> VSubEq D s s' G -> isty G A k ->
  tmeq D a a' (subst s A) k -> VSubEq D (scons a s) (scons a' s') (evar A k :: G).
Proof.
  intros Hw Hp V HA Hab. pose proof (fVTy _ _ _ HA) as VA.
  destruct (VA D s s' Hw Hp V) as [P (X & E)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P' (X' & _)].
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X X' E (e_tmeq _ _ _ _ _ _ _ X (le_n _) Hab)).
Qed.

Lemma inst_tyeq_c G A kA B B' kB a a' : haspred G -> tyeq (evar A kA :: G) B B' kB -> tmeq G a a' A kA ->
  tyeq G (inst1 B a) (inst1 B' a') kB.
Proof.
  intros Hp EB Ha. pose proof (tmeq_wf _ _ _ _ _ Ha) as Hw.
  destruct (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EB)) as [_ HA].
  assert (V : VSubEq G (scons a tvar) (scons a' tvar) (evar A kA :: G)).
  { apply VSubEq_cons; [exact Hw | exact Hp | exact (VSubEq_id _ Hw Hp) | exact HA | rewrite subst_id; exact Ha]. }
  destruct (fVTyEq _ _ _ _ EB G _ _ Hw Hp V) as [P [Q (X & _ & E)]].
  exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma sinl_tyeq G A B k C C' kC : haspred G -> sumsort k -> isty G A k -> isty G B k ->
  tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar A k :: G) (subst (sinlI k) C) (subst (sinlI k) C') kC.
Proof.
  intros Hp Hk HA HB E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) | apply hp_var; exact Hp].
  apply (sum_sinl_eq _ A B); [exact Hk | exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma sinr_tyeq G A B k C C' kC : haspred G -> sumsort k -> isty G A k -> isty G B k ->
  tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar B k :: G) (subst (sinrI k) C) (subst (sinrI k) C') kC.
Proof.
  intros Hp Hk HA HB E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB) | apply hp_var; exact Hp].
  apply (sum_sinr_eq _ A B); [exact Hk | exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma reflinst_tyeq G A kA B B' kB : haspred G -> isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
  tyeq (evar A kA :: G) (reflinst kA B) (reflinst kA B') kB.
Proof.
  intros Hp HA E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) | apply hp_var; exact Hp].
  apply idj_reflinst_eq; [exact (fVTy _ _ _ HA) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma inst3_tyeq G A kA B B' kB a a' b b' e e' : haspred G -> isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
  tmeq G a a' A kA -> tmeq G b b' A kA -> tmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  tyeq G (inst3 B a b e) (inst3 B' a' b' e') kB.
Proof.
  intros Hp HA E Ha Hb He. pose proof (isty_wf _ _ _ HA) as Hw.
  assert (V : VSubEq G (scons e (scons b (scons a tvar))) (scons e' (scons b' (scons a' tvar))) (Jctx G A kA)).
  { apply idj_sub3; [exact (fVTy _ _ _ HA) | exact Hw | exact Hp | exact (VSubEq_id _ Hw Hp) | ..];
      intros P X; rewrite ?subst_id in X; eapply e_tmeq; try eassumption; lia. }
  destruct (fVTyEq _ _ _ _ E G _ _ Hw Hp V) as [P [Q (X & _ & E')]].
  exact (LRl_escEq _ _ _ _ _ _ X E').
Qed.

Lemma packI_tyeq G A B C C' kA k kC : haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  tyeq (evar B k :: evar A kA :: G) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros Hp HA HB HC E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB) | repeat apply hp_var; exact Hp].
  apply packI_eq; [exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | | exact (fVTyEq _ _ _ _ E)].
  unfold VCst. exact (fVTyEq _ _ _ _ HC).
Qed.

Lemma flatinst_tyeq G A k C C' kC : haspred G -> isty (elock Mflat :: G) A k ->
  tyeq (evar (tflat k A) k :: G) C C' kC -> tyeq (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros Hp HA E. pose proof (isty_wf _ _ _ (isty_flat_out _ _ _ HA)) as Hw.
  apply tyeq_of_V; [| apply wf_crisp; assumption | apply hp_crisp; exact Hp].
  apply flat_inst_eq. exact (fVTyEq _ _ _ _ E).
Qed.

(** ** Canonical forms *)

Lemma e_LR0_tm G t A k : haspred G -> typ G t A k -> exists l P0, LR0 l (recl l) G A k P0 /\ pTm P0 t.
Proof.
  intros Hp Ht. destruct (e_ty _ _ _ Hp (c_typ_isty _ _ _ _ Hp Ht)) as [P X].
  destruct (LR_LR0 _ _ _ _ _ _ (proj1 (LRl_recl _ _ _ _ _) X)) as [P0 [X0 E]].
  exists (rank k), P0. split; [exact X0|]. apply (PE_tm2 _ _ _ E). exact (e_tm _ _ _ _ _ _ X (le_n _) Ht).
Qed.

Ltac canon_tac :=
  match goal with
  | Hp : haspred _, Ht : typ _ _ _ _, R : redTy _ _ _ _, Hk : rel _ |- _ =>
      let l := fresh "l" in let P0 := fresh "P0" in let X0 := fresh "X0" in let H := fresh "H" in
      destruct (e_LR0_tm _ _ _ _ Hp Ht) as (l & P0 & X0 & H);
      revert Hp Hk R H; destruct X0; intros Hp Hk R H; [cbn in Hk; contradiction | ..];
      winv R; cbn in H; destruct H as [_ H]; specialize (H Hk)
  end.

Lemma canon_inl G A k k0 A1 A2 k1 a : haspred G -> rel k -> redTy G A (tsum k0 A1 A2) k ->
  typ G (tinl k1 a) A k -> k1 = k0.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(a' & Ew & _) | [(b' & Ew & _) | N]]; [injection Ew; auto | discriminate | destruct (proj2 N I)].
Qed.

Lemma canon_inr G A k k0 A1 A2 k1 b : haspred G -> rel k -> redTy G A (tsum k0 A1 A2) k ->
  typ G (tinr k1 b) A k -> k1 = k0.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(a' & Ew & _) | [(b' & Ew & _) | N]]; [discriminate | injection Ew; auto | destruct (proj2 N I)].
Qed.

Lemma canon_refl G A k kA A0 a b k1 x : haspred G -> rel k -> redTy G A (tid kA A0 a b) k ->
  typ G (trefl k1 x) A k -> k1 = kA /\ tmeq G a x A0 kA /\ tmeq G b x A0 kA.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(x' & Ew & _ & ha & hb) | N]; [| destruct (proj2 N I)].
  injection Ew as -> <-. split; [reflexivity|]. split; eapply LR_pTmEq; eassumption.
Qed.

(** ** Context conversion *)

Lemma wrenc_Jctx_conv G A A2 kA : haspred G -> isty G A kA -> tyeq G A A2 kA ->
  wrenc (Jctx G A kA) (upr_n 3 (fun n => n)) (Jctx G A2 kA).
Proof.
  intros Hp HA E. pose proof (isty_wf _ _ _ HA) as Hw. unfold Jctx. cbn [upr_n].
  pose proof (wrenc_head G A2 A kA Hw HA E) as w1.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (w2 : wrenc (evar (wk A) kA :: evar A kA :: G) (upr (upr (fun n => n))) (evar (wk A2) kA :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HA1 |]. rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ E HA). }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HA1 (wren_wk1 _ _ _ Hw2)) as HA2.
  assert (Hv1 : typ (evar (wk A) kA :: evar A kA :: G) (tvar 1) (wk (wk A)) kA).
  { apply ty_var; [exact Hw2 | apply look_there; apply look_here]. }
  assert (Hv0 : typ (evar (wk A) kA :: evar A kA :: G) (tvar 0) (wk (wk A)) kA).
  { apply ty_var; [exact Hw2 | apply look_here]. }
  pose proof (isty_id_c _ _ _ _ _ HA2 Hv1 Hv0) as HI.
  apply wrenc_ext; [exact w2 | exact HI |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  pose proof (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ E HA) HA1) as E2.
  apply tyeq_id; [exact E2 | apply eq_refl'; exact Hv1 | apply eq_refl'; exact Hv0 | exact HI |].
  apply isty_id_c; [exact (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ (hp_var _ _ _ Hp)) E2)) | |];
    eapply ty_conv; [exact Hv1 | exact E2 | exact Hv0 | exact E2].
Qed.

Lemma wrenc_ex_conv G A A2 B B2 kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  wrenc (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) (upr_n 3 (fun n => n))
        (evar (wk B2) k :: evar (wk A2) kA :: evar A2 kA :: G).
Proof.
  intros HA HB EA EB. pose proof (isty_wf _ _ _ HA) as Hw. cbn [upr_n].
  pose proof (wrenc_head G A2 A kA Hw HA EA) as w1.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (w2 : wrenc (evar (wk A) kA :: evar A kA :: G) (upr (upr (fun n => n))) (evar (wk A2) kA :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HA1 |]. rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ EA HA). }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HB (wren_wk1 _ _ _ Hw2)) as HB1.
  apply wrenc_ext; [exact w2 | exact HB1 |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  exact (tyeq_wk _ _ _ _ _ _ EB HA1).
Qed.

(** ** Conversion renamings *)

Lemma redTy_renc G A B k D r : redTy G A B k -> wrenc D r G -> redTy D (ren r A) (ren r B) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply renc_isty | eapply renc_isty | eapply renc_tyeq]; eassumption.
Qed.

Lemma wrenc_hpc D r G : wrenc D r G -> haspred G -> haspred D.
Proof. intros w Hp. exact (proj1 (proj2 (proj2 w)) Hp). Qed.

Lemma wrenc_wf D r G : wrenc D r G -> wf D.
Proof. intros w. exact (proj1 w). Qed.

Lemma tyeq_refl_usort D k : wf D -> tyeq D (tsort k) (tsort k) (usort k).
Proof. intros Hw. apply tyeq_refl. apply isty_usort. exact Hw. Qed.

(** ** Codomains *)

(** The pointwise equality of codomains that [e_inv_pi] and friends give. *)
Definition Pointwise (D : ctx) (F B B' : tm) (kA kB : kind) : Prop :=
  forall D' r (w : wren D' r D) a, typ D' a (ren r F) kA ->
    tyeq D' (inst1 (ren (upr r) B) a) (inst1 (ren (upr r) B') a) kB.

Lemma body_eq D F B B' kA kB F0 : Pointwise D F B B' kA kB -> isty D F0 kA -> tyeq D F0 F kA ->
  tyeq (evar F0 kA :: D) B B' kB.
Proof.
  intros Hpw HF0 E. pose proof (wf_var _ _ _ (isty_wf _ _ _ HF0) HF0) as Hw.
  specialize (Hpw _ S (wren_wk1 _ _ _ Hw) (tvar 0)). rewrite !inst1_upS_var0 in Hpw. apply Hpw.
  eapply ty_conv; [apply ty_var; [exact Hw | apply look_here] |]. exact (tyeq_wk _ _ _ _ _ _ E HF0).
Qed.

Lemma body_at D F B B' kA kB a : Pointwise D F B B' kA kB -> typ D a F kA -> tyeq D (inst1 B a) (inst1 B' a) kB.
Proof.
  intros Hpw Ta. specialize (Hpw D (fun n => n) (wren_id _ (typ_wf _ _ _ _ Ta)) a).
  rewrite !ren_upr_id', ren_id in Hpw. exact (Hpw Ta).
Qed.

(** ** Type-level congruences, with formation from the premises *)

Section Cong.
  Variable D : ctx.
  Hypothesis Hp : haspred D.

  Lemma tyeq_pi_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq D (tpi kA kB F B) (tpi kA kB F' B') (kpi kA kB).
  Proof.
    intros EF EB. destruct (c_tyeq_isty _ _ _ _ Hp EF) as [HF HF'].
    destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) EB) as [HB HB'].
    apply tyeq_pi; [exact EF | exact EB | apply isty_pi_c; assumption |].
    apply isty_pi_c; [exact HF' | exact (isty_ctx_conv _ _ _ _ _ _ HB' HF' (tyeq_sym _ _ _ _ EF))].
  Qed.

  Lemma tyeq_sig_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq D (tsig kA kB F B) (tsig kA kB F' B') (ksig kA kB).
  Proof.
    intros EF EB. destruct (c_tyeq_isty _ _ _ _ Hp EF) as [HF HF'].
    destruct (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) EB) as [HB HB'].
    apply tyeq_sig; [exact EF | exact EB | apply isty_sig_c; assumption |].
    apply isty_sig_c; [exact HF' | exact (isty_ctx_conv _ _ _ _ _ _ HB' HF' (tyeq_sym _ _ _ _ EF))].
  Qed.

  Lemma tyeq_sum_c k A A' B B' : sumsort k -> tyeq D A A' k -> tyeq D B B' k ->
    tyeq D (tsum k A B) (tsum k A' B') k.
  Proof.
    intros Hk EA EB. destruct (c_tyeq_isty _ _ _ _ Hp EA) as [HA HA'].
    destruct (c_tyeq_isty _ _ _ _ Hp EB) as [HB HB'].
    apply tyeq_sum; [exact EA | exact EB | apply isty_sum_c; assumption ..].
  Qed.

  Lemma tyeq_id_c k A A' a a' b b' : tyeq D A A' k -> tmeq D a a' A k -> tmeq D b b' A k ->
    tyeq D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
  Proof.
    intros EA Ea Eb. destruct (c_tyeq_isty _ _ _ _ Hp EA) as [HA HA'].
    destruct (c_tmeq_typ _ _ _ _ _ Hp Ea) as [Ta Ta']. destruct (c_tmeq_typ _ _ _ _ _ Hp Eb) as [Tb Tb'].
    apply tyeq_id; [exact EA | exact Ea | exact Eb | apply isty_id_c; assumption |].
    apply isty_id_c; [exact HA' | eapply ty_conv; eassumption ..].
  Qed.

  Lemma tyeq_param_c kI k I I' : tyeq D I I' kI -> tyeq D (tparam kI k I) (tparam kI k I') (kpi kI (usort k)).
  Proof.
    intros E. destruct (c_tyeq_isty _ _ _ _ Hp E) as [HI HI'].
    apply tyeq_param; [exact E | apply isty_param_c; assumption ..].
  Qed.
End Cong.
