(** * Normal forms at [¶e] are sound: equal normal forms give equal terms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFund0 NFundSum NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen.

(** ** Substitution at [¶e], through the fundamental lemma of layer e *)

Definition fVTy := proj1 (proj2 fundamental).
Definition fVTyEq := proj1 (proj2 (proj2 (proj2 fundamental))).

Lemma VSubEq_cons D s s' G A k a a' : wf D -> haspred D Pe -> VSubEq D s s' G -> isty G A k ->
  tmeq D a a' (subst s A) k -> VSubEq D (scons a s) (scons a' s') (evar A k :: G).
Proof.
  intros Hw Hp V HA Hab. pose proof (proj1 (proj2 fundamental) _ _ _ HA) as VA.
  destruct (VA D s s' Hw Hp V) as [P (X & E)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P' (X' & _)].
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X X' E (e_tmeq _ _ _ _ _ _ _ X (le_n _) Hab)).
Qed.

Lemma tyeq_of_V G A B k : VTyEq G A B k -> wf G -> haspred G Pe -> tyeq G A B k.
Proof.
  intros V Hw Hp. destruct (V G tvar tvar Hw Hp (VSubEq_id _ Hw Hp)) as [P [Q (X & _ & E)]].
  rewrite !subst_id in X, E. exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma inst_tyeq G A kA B B' kB a a' : haspred G Pe -> tyeq (evar A kA :: G) B B' kB -> tmeq G a a' A kA ->
  tyeq G (inst1 B a) (inst1 B' a') kB.
Proof.
  intros Hp EB Ha. pose proof (tmeq_wf _ _ _ _ _ Ha) as Hw.
  destruct (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EB)) as [_ HA].
  assert (V : VSubEq G (scons a tvar) (scons a' tvar) (evar A kA :: G)).
  { apply VSubEq_cons; [exact Hw | exact Hp | exact (VSubEq_id _ Hw Hp) | exact HA | rewrite subst_id; exact Ha]. }
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ EB G _ _ Hw Hp V) as [P [Q (X & _ & E)]].
  exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma sinl_tyeq G A B k C C' kC : haspred G Pe -> sumsort k -> isty G A k -> isty G B k ->
  tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar A k :: G) (subst (sinlI k) C) (subst (sinlI k) C') kC.
Proof.
  intros Hp Hk HA HB E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) | apply hp_var; exact Hp].
  apply (sum_sinl_eq _ A B); [exact Hk | exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma sinr_tyeq G A B k C C' kC : haspred G Pe -> sumsort k -> isty G A k -> isty G B k ->
  tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar B k :: G) (subst (sinrI k) C) (subst (sinrI k) C') kC.
Proof.
  intros Hp Hk HA HB E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB) | apply hp_var; exact Hp].
  apply (sum_sinr_eq _ A B); [exact Hk | exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma reflinst_tyeq G A kA B B' kB : haspred G Pe -> isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
  tyeq (evar A kA :: G) (reflinst kA B) (reflinst kA B') kB.
Proof.
  intros Hp HA E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) | apply hp_var; exact Hp].
  apply idj_reflinst_eq; [exact (fVTy _ _ _ HA) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma inst3_tyeq G A kA B B' kB a a' b b' e e' : haspred G Pe -> isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
  tmeq G a a' A kA -> tmeq G b b' A kA -> tmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  tyeq G (inst3 B a b e) (inst3 B' a' b' e') kB.
Proof.
  intros Hp HA E Ha Hb He. pose proof (isty_wf _ _ _ HA) as Hw.
  assert (V : VSubEq G (scons e (scons b (scons a tvar))) (scons e' (scons b' (scons a' tvar))) (Jctx G A kA)).
  { apply idj_sub3; [exact (fVTy _ _ _ HA) | exact Hw | exact Hp | exact (VSubEq_id _ Hw Hp) | ..];
      intros P X; rewrite ?subst_id in X; eapply e_tmeq; try eassumption; lia. }
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ E G _ _ Hw Hp V) as [P [Q (X & _ & E')]].
  exact (LRl_escEq _ _ _ _ _ _ X E').
Qed.

(** ** Sorts *)

Lemma code_upT G X Y i j : i <= j -> tmeq G X Y (tsort (kT i)) (usort (kT i)) -> tmeq G X Y (tsort (kT j)) (usort (kT j)).
Proof. induction 1; intros E; [exact E | apply eq_cumulT; auto]. Qed.

Lemma code_upG G X Y i j : i <= j -> tmeq G X Y (tsort (kG i)) (usort (kG i)) -> tmeq G X Y (tsort (kG j)) (usort (kG j)).
Proof. induction 1; intros E; [exact E | apply eq_cumulG; auto]. Qed.

Lemma code_up G X Y k1 k2 : kle k1 k2 -> tmeq G X Y (tsort k1) (usort k1) -> tmeq G X Y (tsort k2) (usort k2).
Proof.
  destruct k1, k2; cbn; try contradiction; intros H; try (exact (fun E => E));
    [apply code_upT | apply code_upG]; exact H.
Qed.

Lemma tm_down G t A W k k0 : redTy G A W k -> kle k0 k -> isty G W k0 -> typ G t A k -> typ G t W k0.
Proof.
  intros R Hk HW Ht. eapply typ_lower; [exact (kle_kleq0 _ _ Hk) | exact HW |].
  eapply ty_conv; [exact Ht | exact (proj2 (proj2 (proj2 R)))].
Qed.

Lemma tmeq_up G t u A W k k0 : redTy G A W k -> kle k0 k -> tmeq G t u W k0 -> tmeq G t u A k.
Proof.
  intros R Hk H. eapply eq_conv; [exact (tmeq_kleq _ _ _ _ _ _ (kle_kleq0 _ _ Hk) H)|].
  apply tyeq_sym. exact (proj2 (proj2 (proj2 R))).
Qed.

Lemma tmeq_tyeqc2 G t u T A kn k : rel kn -> rel k -> tmeq G t u T kn -> tyeqc G T A -> isty G A k ->
  tmeq G t u A k.
Proof.
  intros Hkn Hk H [i E] HA. destruct kn as [j|j|], k as [m|m|]; cbn in Hkn, Hk; try contradiction.
  eapply tmeq_lower; [| exact HA |].
  - instantiate (1 := kT (max i (max j m))). cbn. lia.
  - eapply eq_conv; [eapply tmeq_kleq; [| exact H]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
Qed.

Lemma rel_kle_sumsort k0 k : rel k -> kle k0 k -> sumsort k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma rel_kle_notP k0 k : rel k -> kle k0 k -> notP k0.
Proof. destruct k0, k; cbn; tauto. Qed.

(** ** Types of formers at their own sorts *)

Lemma isty_pi_e G kA kB F B : haspred G Pe -> isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tpi kA kB F B) (kpi kA kB).
Proof. intros Hp HF HB. apply decode, ty_piform; apply isty_code_e; try assumption. apply hp_var; exact Hp. Qed.

Lemma isty_fall_e G i kB F B : haspred G Pe -> isty G F (kG i) -> isty (evar F (kG i) :: G) B kB ->
  isty G (tfall i kB F B) (kpi (kG i) kB).
Proof. intros Hp HF HB. apply decode, ty_fallform; apply isty_code_e; try assumption. apply hp_var; exact Hp. Qed.

Lemma isty_sig_e G kA kB F B : haspred G Pe -> isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tsig kA kB F B) (ksig kA kB).
Proof. intros Hp HF HB. apply decode, ty_sigform; apply isty_code_e; try assumption. apply hp_var; exact Hp. Qed.

Lemma isty_open_e G P k A : haspred G Pe -> isty G A k -> isty G (topen P k A) k.
Proof. intros Hp HA. apply decode, ty_openform. apply ty_wkr. apply isty_code_e; assumption. Qed.

Lemma isty_id_e G kA A a b : haspred G Pe -> isty G A kA -> typ G a A kA -> typ G b A kA ->
  isty G (tid kA A a b) (kT (lvl kA)).
Proof. intros Hp HA Ha Hb. apply decode, ty_idform; [apply isty_code_e|..]; assumption. Qed.

Lemma isty_unitT G : wf G -> isty G tunitT (kT 0).
Proof. intros Hw. apply decode, ty_unitTform. exact Hw. Qed.

(** ** Canonical forms at [¶e] *)

Lemma e_LR0_tm G t A k : haspred G Pe -> typ G t A k -> exists l P0, LR0 l (recl l) G A k P0 /\ pTm P0 t.
Proof.
  intros Hp Ht. destruct (e_ty _ _ _ Hp (e_typ_isty _ _ _ _ Hp Ht)) as [P X].
  destruct (LR_LR0 _ _ _ _ _ _ (proj1 (LRl_recl _ _ _ _ _) X)) as [P0 [X0 E]].
  exists (rank k), P0. split; [exact X0|]. apply (PE_tm2 _ _ _ E). exact (e_tm _ _ _ _ _ _ X (le_n _) Ht).
Qed.

Ltac canon_tac :=
  match goal with
  | Hp : haspred _ Pe, Ht : typ _ _ _ _, R : redTy _ _ _ _, Hk : rel _ |- _ =>
      let l := fresh "l" in let P0 := fresh "P0" in let X0 := fresh "X0" in let H := fresh "H" in
      destruct (e_LR0_tm _ _ _ _ Hp Ht) as (l & P0 & X0 & H);
      revert Hp Hk R H; destruct X0; intros Hp Hk R H; [cbn in Hk; contradiction | ..]; winv R;
      cbn in H; destruct H as [_ H]; specialize (H Hk)
  end.

Lemma canon_inl G A k k0 A1 A2 k1 a : haspred G Pe -> rel k -> redTy G A (tsum k0 A1 A2) k ->
  typ G (tinl k1 a) A k -> k1 = k0.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(a' & Ew & _) | [(b' & Ew & _) | N]]; [injection Ew; auto | discriminate | destruct (proj2 N I)].
Qed.

Lemma canon_inr G A k k0 A1 A2 k1 b : haspred G Pe -> rel k -> redTy G A (tsum k0 A1 A2) k ->
  typ G (tinr k1 b) A k -> k1 = k0.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(a' & Ew & _) | [(b' & Ew & _) | N]]; [discriminate | injection Ew; auto | destruct (proj2 N I)].
Qed.

Lemma canon_refl G A k kA A0 a b k1 x : haspred G Pe -> rel k -> redTy G A (tid kA A0 a b) k ->
  typ G (trefl k1 x) A k -> k1 = kA /\ tmeq G a x A0 kA /\ tmeq G b x A0 kA.
Proof.
  intros Hp Hk R Ht. canon_tac. destruct H as (w0 & Rw & Hw).
  rewrite <- (reds_whnf_eq _ _ _ (proj1 Rw) I) in Hw.
  destruct Hw as [(x' & Ew & _ & ha & hb) | N]; [| destruct (proj2 N I)].
  injection Ew as -> <-. split; [reflexivity|]. split; eapply LR_pTmEq; eassumption.
Qed.

Lemma inv_unitT G A k : haspred G Pe -> notP k -> redTy G A tunitT k -> kle (kT 0) k.
Proof. winv_start. Qed.

Lemma inv_closed G A k P k0 A0 : haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
  kle (kpred P (lvl k0)) k /\ isty G A0 k0.
Proof. winv_start. Qed.

Lemma inv_ext G A k P k0 A0 b : haspred G Pe -> notP k -> redTy G A (text P k0 A0 b) k ->
  kle (kpred P (lvl k0)) k /\ isty G A0 k0.
Proof. winv_start. Qed.

Lemma tmeq_down G t u A W k k0 : redTy G A W k -> kle k0 k -> isty G W k0 -> tmeq G t u A k -> tmeq G t u W k0.
Proof.
  intros R Hk HW H. eapply tmeq_lower; [exact (kle_kleq0 _ _ Hk) | exact HW |].
  eapply eq_conv; [exact H | exact (proj2 (proj2 (proj2 R)))].
Qed.

Lemma usort_notP k k' : rel k -> kle (usort k') k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma usort_rel k' : notP k' -> rel (usort k').
Proof. destruct k'; cbn; tauto. Qed.

Lemma notP_kle_sumsort k0 k : notP k -> kle k0 k -> sumsort k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma tyeqc_sum_rel G T k A B : haspred G Pe -> tyeqc G T (tsum k A B) -> rel k.
Proof.
  intros Hp [m E]. pose proof (proj2 (e_tyeq_isty _ _ _ _ Hp E)) as HS.
  destruct (inv_sum _ _ (kT m) _ _ _ Hp I (redTy_refl _ _ _ HS)) as (Hk & _). destruct k; cbn in Hk |- *; tauto.
Qed.

Lemma isty_code G A k : isty G A k -> haspred G Pe -> typ G A (tsort k) (usort k).
Proof. intros HA Hp. exact (isty_code_e _ _ _ Hp HA). Qed.

(** ** Context conversion of normal forms *)

Lemma nfE_ctx G A A' k t B kB v : haspred G Pe -> nfE (evar A' k :: G) t B kB v -> isty G A k ->
  tyeq G A A' k -> nfE (evar A k :: G) t B kB v.
Proof.
  intros Hp H HA E. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wrenc_head G A' A k Hw HA E) as w.
  pose proof (e_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_typ _ _ _ _ _ H)) as HB.
  pose proof (renc_isty _ _ _ _ _ HB w) as HB'. rewrite ren_upr_id' in HB'.
  pose proof (nfE_renc _ _ _ _ _ _ _ B H (hp_var _ _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'.
  exact (H' (tyeq_refl _ _ _ HB')).
Qed.

Lemma upr_n_id k n : upr_n k (fun n => n) n = n.
Proof. revert n. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. f_equal. apply IH. Qed.

Lemma wrenc_Jctx_conv G A A2 kA : haspred G Pe -> isty G A kA -> tyeq G A A2 kA ->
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
  assert (Hp2 : haspred (evar (wk A) kA :: evar A kA :: G) Pe) by (repeat apply hp_var; exact Hp).
  pose proof (isty_id_e _ _ _ _ _ Hp2 HA2 Hv1 Hv0) as HI.
  apply wrenc_ext; [exact w2 | exact HI |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  apply tyeq_decode. apply cong_id.
  - apply tyeq_code_e; [exact Hp2|]. exact (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ E HA) HA1).
  - apply eq_refl'. exact Hv1.
  - apply eq_refl'. exact Hv0.
Qed.

Lemma nfE_Jctx G A A2 kA t B kB v : haspred G Pe -> nfE (Jctx G A2 kA) t B kB v -> isty G A kA ->
  tyeq G A A2 kA -> isty (Jctx G A kA) B kB -> nfE (Jctx G A kA) t B kB v.
Proof.
  intros Hp H HA E HB. pose proof (wrenc_Jctx_conv _ _ _ _ Hp HA E) as w.
  assert (HpJ : haspred (Jctx G A2 kA) Pe) by (unfold Jctx; repeat apply hp_var; exact Hp).
  pose proof (nfE_renc _ _ _ _ _ _ _ B H HpJ w) as H'.
  rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id.
  exact (H' (tyeq_refl _ _ _ HB)).
Qed.
