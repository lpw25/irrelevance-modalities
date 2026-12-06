(** * Normal forms at [¶ₑ] are sound: equal normal forms give equal terms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFund0 NFundSum NFund10 NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen NFundEx.

(** ** Substitution at [¶ₑ], through the fundamental lemma of layer e *)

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

Lemma tmeq_tyeqcT G t u T A kn i : isty G A (kT i) -> rel kn -> tmeq G t u T kn -> tyeqc G T A ->
  tmeq G t u A (kT i).
Proof. intros HA Hkn H Hc. exact (tmeq_tyeqc2 G t u T A kn (kT i) Hkn I H Hc HA). Qed.

Lemma kle_notP k0 k : kle k0 k -> notP k -> notP k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma rel_kle_sumsort k0 k : rel k -> kle k0 k -> sumsort k0.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma rel_kle_notP k0 k : rel k -> kle k0 k -> notP k0.
Proof. destruct k0, k; cbn; tauto. Qed.

(** ** Types of formers at their own sorts *)

Lemma isty_pi_e G kA kB F B : haspred G Pe -> isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tpi kA kB F B) (kpi kA kB).
Proof. intros Hp HF HB. apply decode, ty_piform; apply isty_code_e; try assumption. apply hp_var; exact Hp. Qed.

Lemma isty_fall_e G kA kB F B : haspred G Pe -> isty G F kA -> isty (evar F kA :: G) B kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
  isty G (tfall kA kB F B) (kpi kA kB).
Proof.
  intros Hp HF HB HC. apply decode, ty_fallform_adm; [apply isty_code_e; assumption | | exact HC].
  apply isty_code_e; [apply hp_var; exact Hp | exact HB].
Qed.

Lemma isty_sig_e G kA kB F B : haspred G Pe -> isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tsig kA kB F B) (ksig kA kB).
Proof. intros Hp HF HB. apply decode, ty_sigform; apply isty_code_e; try assumption. apply hp_var; exact Hp. Qed.

Lemma isty_open_e G P k A : haspred G Pe -> isty G A k -> isty G (topen P k A) k.
Proof. intros Hp HA. apply decode, ty_openform. apply ty_wkr. apply isty_code_e; assumption. Qed.

Lemma isty_id_e G kA A a b : haspred G Pe -> isty G A kA -> typ G a A kA -> typ G b A kA ->
  isty G (tid kA A a b) (kT (lvl kA)).
Proof. intros Hp HA Ha Hb. apply decode, ty_idform; [apply isty_code_e|..]; assumption. Qed.

Lemma isty_unitT G : wf G -> isty G tunitT (kT 0).
Proof. intros Hw. apply decode, ty_unitTform. exact Hw. Qed.

(** ** Canonical forms at [¶ₑ] *)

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

(** ** Context conversion for the branch of [unpack] *)

Lemma packI_tyeq G A B C C' kA k kC : haspred G Pe -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  tyeq (evar B k :: evar A kA :: G) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros Hp HA HB HC E. apply tyeq_of_V; [| exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB) | repeat apply hp_var; exact Hp].
  apply packI_eq; [exact (fVTy _ _ _ HA) | exact (fVTy _ _ _ HB) | exact (fVTyEq _ _ _ _ HC) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma wrenc_ex_conv G A A2 B B2 kA k : haspred G Pe -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  wrenc (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) (upr_n 3 (fun n => n))
        (evar (wk B2) k :: evar (wk A2) kA :: evar A2 kA :: G).
Proof.
  intros Hp HA HB EA EB. pose proof (isty_wf _ _ _ HA) as Hw. cbn [upr_n].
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

Lemma nfE_ctx2 G A A2 B B2 kA k t T T' kT v : haspred G Pe -> nfE (evar B2 k :: evar A2 kA :: G) t T kT v ->
  isty G A kA -> isty (evar A kA :: G) B k -> tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  tyeq (evar B k :: evar A kA :: G) T' T kT -> nfE (evar B k :: evar A kA :: G) t T' kT v.
Proof.
  intros Hp H HA HB EA EB ET. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wrenc_head G A2 A kA Hw HA EA) as w1.
  assert (w2 : wrenc (evar B k :: evar A kA :: G) (upr (upr (fun n => n))) (evar B2 k :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HB | rewrite ren_upr_id'; exact EB]. }
  assert (Hp2 : haspred (evar B2 k :: evar A2 kA :: G) Pe) by (repeat apply hp_var; exact Hp).
  pose proof (nfE_renc _ _ _ _ _ _ _ T' H Hp2 w2) as H'.
  rewrite !(ren_var_id _ (upr (upr (fun n => n)))) in H' by (intros [|[|n]]; reflexivity).
  exact (H' ET).
Qed.

(** ** ♭: crisp context conversion and the [H] endpoint *)

Lemma flatinst_tyeq G A k C C' kC : haspred G Pe -> isty (elock Mflat :: G) A k ->
  tyeq (evar (tflat k A) k :: G) C C' kC -> tyeq (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros Hp HA E. pose proof (isty_wf _ _ _ (isty_flat_out _ _ _ HA)) as Hw.
  apply tyeq_of_V; [| apply wf_crisp; assumption | apply hp_crisp; exact Hp].
  apply flat_inst_eq; [exact (fVTy _ _ _ HA) | exact (fVTyEq _ _ _ _ E)].
Qed.

Lemma nfE_cctx G A A' k t B B' kB v : haspred G Pe -> nfE (ecrisp A' k :: G) t B kB v ->
  isty (elock Mflat :: G) A k -> tyeq (elock Mflat :: G) A A' k -> tyeq (ecrisp A k :: G) B' B kB ->
  nfE (ecrisp A k :: G) t B' kB v.
Proof.
  intros Hp H HA E EB. pose proof (isty_wf _ _ _ (isty_flat_out _ _ _ HA)) as Hw.
  assert (w : wrenc (ecrisp A k :: G) (upr (fun n => n)) (ecrisp A' k :: G)).
  { apply wrenc_cext; [exact (wrenc_id _ Hw) | exact HA | rewrite ren_id; exact E]. }
  pose proof (nfE_renc _ _ _ _ _ _ _ B' H (hp_crisp _ _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'.
  exact (H' EB).
Qed.

Lemma Hend_cong G P k X1 A1 X1' A1' y y' : haspred G Pe -> isty (elock Mflat :: G) X1 k ->
  tyeq (elock Mflat :: G) X1 (topen P k A1) k -> isty (elock Mflat :: G) A1 k ->
  tyeq (elock Mflat :: G) X1 X1' k -> tyeq (elock Mflat :: G) A1 A1' k -> tmeq G y y' (tflat k X1) k ->
  tmeq G (Hend P k X1 A1 y) (Hend P k X1' A1' y') (tflat k A1) k.
Proof.
  intros Hp HiX1 EX HiA1 EX' EA Ey.
  pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  pose proof (tmeq_wf _ _ _ _ _ Ey) as Hw.
  pose proof (flat_isty_e _ _ _ Hp HiA1) as HiF. pose proof (flat_isty_e _ _ _ Hp HiX1) as HiFX.
  assert (Hw1 : wf (evar (tflat k X1) k :: G)) by (constructor; assumption).
  assert (EF : tyeq G (tflat k A1) (tflat k A1') k)
    by (apply tyeq_decode, cong_flat, tyeq_code_e; [exact Hpf | exact EA]).
  pose proof (ren_tyeq _ _ _ _ _ _ EF (wren_wk1 _ _ _ Hw1)) as EC.
  assert (Hw2 : wf (ecrisp X1 k :: G)) by (apply wf_crisp; assumption).
  pose proof (wren_lock Mflat _ _ _ (wren_wkc _ _ _ Hw2)) as wc.
  assert (Hw3 : wf (elock Mflat :: ecrisp X1 k :: G)) by (apply wf_lock; exact Hw2).
  assert (Tv : typ (elock Mflat :: ecrisp X1 k :: G) (tvar 0) (wk X1) k)
    by (apply ty_var; [exact Hw3 | apply look_flat, cl_here]).
  pose proof (ren_tyeq _ _ _ _ _ _ EX wc) as EXw. cbn [ren] in EXw.
  pose proof (ty_conv _ _ _ _ _ Tv EXw) as Tv'.
  pose proof (ren_isty _ _ _ _ _ HiA1 wc) as HiA1w.
  assert (Hpc : haspred (elock Mflat :: ecrisp X1 k :: G) P) by (apply haspred_any, hp_lock, hp_crisp; exact Hp).
  pose proof (ty_unbox _ _ _ _ _ Tv' Hpc HiA1w) as Tu.
  pose proof (ty_fint _ _ _ _ HiA1w Tu) as TN.
  assert (TN' : typ (ecrisp X1 k :: G) (tfint (tunbox P (tvar 0))) (flatinst (wk (tflat k A1))) k)
    by (rewrite flatinst_wk; exact TN).
  pose proof (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiX1 EX' EC Ey (eq_refl' _ _ _ _ TN')) as E1.
  rewrite inst1_wk in E1. unfold Hend. exact E1.
Qed.


(** ** Soundness of neutral eliminations *)

Section NeSound.
  Variables (G : ctx) (Hp : haspred G Pe).

  Lemma L_app kB n a va T kn kA F B n2 a2 T2 kA2 F2 B2 :
    rel kn -> redTy G T (tpi kA kB F B) kn -> redTy G T2 (tpi kA2 kB F2 B2) kn ->
    tyeq G T T2 kn -> tmeq G n n2 T kn -> (forall u, nfE G u F kA va -> tmeq G a u F kA) -> nfE G a2 F2 kA2 va ->
    tyeq G (inst1 B a) (inst1 B2 a2) kB /\ tmeq G (tapp kB n a) (tapp kB n2 a2) (inst1 B a) kB.
  Proof.
    intros Hkn R R2 ET En IHa Ha2.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET R) as (F' & B' & R' & EF & Hpw).
    pose proof (redTy_det _ _ _ _ _ _ R' I R2 I) as E. injection E as E1 E2 E3. subst kA2 F' B'.
    pose proof (nfE_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EF)) as Ha2'.
    pose proof (IHa _ Ha2') as Ea.
    destruct (inv_pi _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) R) as (Hkle & HF & HB).
    split.
    - eapply tyeq_trans; [exact (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) Ea)|].
      exact (body_at _ _ _ _ _ _ _ Hpw (nfE_typ _ _ _ _ _ Ha2')).
    - eapply cong_app; [exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_pi_e _ _ _ _ _ Hp HF HB) En) | exact Ea | exact HB].
  Qed.

  Lemma L_inst kB n a T kn kA F B n2 a2 T2 kA2 F2 B2 :
    rel kn -> redTy G T (tfall kA kB F B) kn -> redTy G T2 (tfall kA2 kB F2 B2) kn ->
    tyeq G T T2 kn -> tmeq G n n2 T kn -> typ G n (tfall kA kB F B) (kpi kA kB) ->
    typ G a F kA -> typ G a2 F2 kA2 ->
    tyeq G (inst1 B a) (inst1 B2 a2) kB /\ tmeq G (tinst kB n a) (tinst kB n2 a2) (inst1 B a) kB.
  Proof.
    intros Hkn R R2 ET En Tn Ta Ta2.
    destruct (e_inv_fall _ _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET R) as (F' & B' & R' & EF & Hpw).
    pose proof (redTy_det _ _ _ _ _ _ R' I R2 I) as E. injection E as E1 E2 E3. subst kA2 F' B'.
    pose proof (ty_conv _ _ _ _ _ Ta2 (tyeq_sym _ _ _ _ EF)) as Ta2'.
    destruct (inv_fall _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) R) as (Hkle & HF & HB & HC).
    pose proof (e_fall_cst _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) R _ _ Ta Ta2') as EBa.
    assert (Hpc : haspred G Pc) by (apply hp_erase; exact Hp).
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_fall_e _ _ _ _ _ Hp HF HB HC) En) as En'.
    split.
    - eapply tyeq_trans; [exact EBa|]. exact (body_at _ _ _ _ _ _ _ Hpw Ta2').
    - eapply Typing.eq_trans; [exact (fall_irr_adm _ _ _ _ _ _ _ _ Hpc Tn HB (tyeq_phase_sharp _ _ _ _ _ HC) Ta Ta2')|].
      eapply eq_conv; [|apply tyeq_sym; exact EBa].
      exact (cong_inst _ _ _ _ _ _ _ _ _ En' (eq_refl' _ _ _ _ Ta2') HB (tyeq_phase_sharp _ _ _ _ _ HC)).
  Qed.

  Lemma L_sig kA kB n T kn F B n2 T2 F2 B2 :
    rel kn -> redTy G T (tsig kA kB F B) kn -> redTy G T2 (tsig kA kB F2 B2) kn ->
    tyeq G T T2 kn -> tmeq G n n2 T kn ->
    tyeq G F F2 kA /\ tmeq G (tfst kA kB n) (tfst kA kB n2) F kA /\
    tyeq G (inst1 B (tfst kA kB n)) (inst1 B2 (tfst kA kB n2)) kB /\
    tmeq G (tsnd kA kB n) (tsnd kA kB n2) (inst1 B (tfst kA kB n)) kB.
  Proof.
    intros Hkn R R2 ET En.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET R) as (F' & B' & R' & EF & Hpw).
    pose proof (redTy_det _ _ _ _ _ _ R' I R2 I) as E. injection E as E2 E3. subst F' B'.
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) R) as (Hkle & HF & HB).
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_sig_e _ _ _ _ _ Hp HF HB) En) as Es.
    pose proof (cong_fst _ _ _ _ _ _ _ Es HF HB) as Ef.
    pose proof (proj2 (e_tmeq_typ _ _ _ _ _ Hp Ef)) as Tf2.
    split; [exact EF|]. split; [exact Ef|]. split.
    - eapply tyeq_trans; [exact (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) Ef)|].
      exact (body_at _ _ _ _ _ _ _ Hpw Tf2).
    - exact (cong_snd _ _ _ _ _ _ _ Es HF HB).
  Qed.

  Lemma L_unbox P n T kn k0 A0 n2 T2 k02 A02 :
    rel kn -> redTy G T (topen P k0 A0) kn -> redTy G T2 (topen P k02 A02) kn ->
    tyeq G T T2 kn -> tmeq G n n2 T kn ->
    k0 = k02 /\ tyeq G A0 A02 k0 /\ tmeq G (tunbox P n) (tunbox P n2) A0 k0.
  Proof.
    intros Hkn R R2 ET En.
    destruct (e_inv_open _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET R) as (A0' & R' & E0).
    pose proof (redTy_det _ _ _ _ _ _ R' I R2 I) as E. injection E as E1 E2. subst k02 A0'.
    destruct (inv_open _ _ _ _ _ _ Hp (rel_notP _ Hkn) R) as (Hkle & HA0).
    split; [reflexivity|]. split; [exact E0|].
    apply cong_unbox; [| apply haspred_any; exact Hp | exact HA0].
    exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_open_e _ _ _ _ Hp HA0) En).
  Qed.

  Lemma L_case k kC A B C l r n T kn vC vl vr A2 B2 C2 l2 r2 n2 T2 :
    rel kn -> tyeqc G T (tsum k A B) -> typ G n (tsum k A B) k -> sumsort k -> elimok k kC ->
    tyeqc G T2 (tsum k A2 B2) -> tyeq G T T2 kn -> tmeq G n n2 T kn ->
    (forall u, nfE (evar (tsum k A B) k :: G) u (tsort kC) (usort kC) vC -> tmeq (evar (tsum k A B) k :: G) C u (tsort kC) (usort kC)) ->
    nfE (evar (tsum k A2 B2) k :: G) C2 (tsort kC) (usort kC) vC ->
    (forall u, nfE (evar A k :: G) u (subst (sinlI k) C) kC vl -> tmeq (evar A k :: G) l u (subst (sinlI k) C) kC) ->
    nfE (evar A2 k :: G) l2 (subst (sinlI k) C2) kC vl ->
    (forall u, nfE (evar B k :: G) u (subst (sinrI k) C) kC vr -> tmeq (evar B k :: G) r u (subst (sinrI k) C) kC) ->
    nfE (evar B2 k :: G) r2 (subst (sinrI k) C2) kC vr ->
    tyeq G (inst1 C n) (inst1 C2 n2) kC /\
    tmeq G (tcase k kC A B C l r n) (tcase k kC A2 B2 C2 l2 r2 n2) (inst1 C n) kC.
  Proof.
    intros Hkn Hc Tn Hs He Hc2 ET En IHC HC2 IHl Hl2 IHr Hr2.
    pose proof (tyeqc_sum_rel _ _ _ _ _ Hp Hc) as Hrk.
    destruct (tyeqc_trans _ _ _ _ (tyeqc_sym _ _ _ Hc) (tyeqc_trans _ _ _ _ (tyeqc_rel _ _ _ _ Hkn ET) Hc2)) as [m Em].
    pose proof (proj1 (e_tyeq_isty _ _ _ _ Hp Em)) as HiS.
    destruct (e_inv_sum _ _ _ (kT m) _ _ _ Hp I Em (redTy_refl _ _ _ HiS)) as (A1' & A2' & R' & EA & EB).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <-.
    pose proof (e_typ_isty _ _ _ _ Hp Tn) as HS.
    destruct (inv_sum _ _ _ _ _ _ Hp (sumsort_notP _ Hs) (redTy_refl _ _ _ HS)) as (_ & HA & HB).
    pose proof (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn Hrk En Hc HS) as Es.
    assert (ESum : tyeq G (tsum k A B) (tsum k A2 B2) k).
    { apply tyeq_decode, cong_sum; [exact Hs | apply tyeq_code_e; assumption ..]. }
    pose proof (tyeq_decode _ _ _ _ (IHC _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HS ESum))) as EC.
    pose proof (IHl _ (nfE_conv _ _ _ _ _ _ (nfE_ctx _ _ _ _ _ _ _ _ Hp Hl2 HA EA) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinl_tyeq _ _ _ _ _ _ _ Hp Hs HA HB EC)))) as El.
    pose proof (IHr _ (nfE_conv _ _ _ _ _ _ (nfE_ctx _ _ _ _ _ _ _ _ Hp Hr2 HB EB) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinr_tyeq _ _ _ _ _ _ _ Hp Hs HA HB EC)))) as Er.
    split; [exact (inst_tyeq _ _ _ _ _ _ _ _ Hp EC Es) | exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs He EA EB EC El Er Es)].
  Qed.

  Lemma L_J kA kB A B d a b e T kn vB vd A2 B2 d2 a2 b2 e2 T2 :
    rel kn -> tyeqc G T (tid kA A a b) -> typ G e (tid kA A a b) (kT (lvl kA)) ->
    nfE (Jctx G A kA) B (tsort kB) (usort kB) vB ->
    tyeqc G T2 (tid kA A2 a2 b2) -> tyeq G T T2 kn -> tmeq G e e2 T kn ->
    (forall u, nfE (Jctx G A kA) u (tsort kB) (usort kB) vB -> tmeq (Jctx G A kA) B u (tsort kB) (usort kB)) ->
    nfE (Jctx G A2 kA) B2 (tsort kB) (usort kB) vB ->
    (forall u, nfE (evar A kA :: G) u (reflinst kA B) kB vd -> tmeq (evar A kA :: G) d u (reflinst kA B) kB) ->
    nfE (evar A2 kA :: G) d2 (reflinst kA B2) kB vd ->
    tyeq G (inst3 B a b e) (inst3 B2 a2 b2 e2) kB /\
    tmeq G (tJ kA kB A B d a b e) (tJ kA kB A2 B2 d2 a2 b2 e2) (inst3 B a b e) kB.
  Proof.
    intros Hkn Hc Te HB Hc2 ET En IHB HB2 IHd Hd2.
    destruct (tyeqc_trans _ _ _ _ (tyeqc_sym _ _ _ Hc) (tyeqc_trans _ _ _ _ (tyeqc_rel _ _ _ _ Hkn ET) Hc2)) as [m Em].
    pose proof (proj1 (e_tyeq_isty _ _ _ _ Hp Em)) as HiI.
    destruct (e_inv_id _ _ _ (kT m) _ _ _ _ Hp I Em (redTy_refl _ _ _ HiI)) as (A0' & a' & b' & R' & EA & Ea & Eb).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <- <-.
    pose proof (e_typ_isty _ _ _ _ Hp Te) as HI.
    destruct ((fun Hn => inv_id _ _ _ _ _ _ _ Hp Hn (redTy_refl _ _ _ HI)) I) as (_ & HA & _).
    pose proof ((fun HA => tmeq_tyeqcT _ _ _ _ _ _ _ HA Hkn En Hc) HI) as Ee.
    pose proof (isty_usort _ kB (typ_wf _ _ _ _ (nfE_typ _ _ _ _ _ HB))) as HU.
    pose proof (tyeq_decode _ _ _ _ (IHB _ (nfE_Jctx _ _ _ _ _ _ _ _ Hp HB2 HA EA HU))) as EB.
    pose proof (IHd _ (nfE_conv _ _ _ _ _ _ (nfE_ctx _ _ _ _ _ _ _ _ Hp Hd2 HA EA) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (reflinst_tyeq _ _ _ _ _ _ Hp HA EB)))) as Ed.
    split; [exact (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA EB Ea Eb Ee)
           | exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EA EB Ed Ea Eb Ee)].
  Qed.

  Lemma L_H P k A a b e T kn X x y X1 A1 va a2 e2 T2 X2 x2 y2 X12 A12 :
    rel kn -> notP k -> redTy G T (tid k X x y) kn -> redTy G X (tflat k X1) k ->
    redTy (elock Mflat :: G) X1 (topen P k A1) k ->
    tyeqc G T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ G e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k -> nfE (elock Mflat :: G) a A1 k va ->
    redTy G T2 (tid k X2 x2 y2) kn -> redTy G X2 (tflat k X12) k ->
    redTy (elock Mflat :: G) X12 (topen P k A12) k -> nfE (elock Mflat :: G) a2 A12 k va ->
    tyeq G T T2 kn -> tmeq G e e2 T kn ->
    (forall u, nfE (elock Mflat :: G) u A1 k va -> tmeq (elock Mflat :: G) a u A1 k) ->
    tyeq G (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (tid k (tflat k A12) (tfint a2) (Hend P k X12 A12 y2)) (kT (lvl k)) /\
    tmeq G (tH P k a e) (tH P k a2 e2) (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (kT (lvl k)).
  Proof.
    intros Hkn Hk RT RX RX1 Hc Te Tb Ha RT2 RX2 RX12 Ha2 ET En IHa.
    pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    destruct (e_inv_id _ _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET RT) as (X' & x' & y' & R' & EX & _ & Ey).
    pose proof (redTy_det _ _ _ _ _ _ R' I RT2 I) as E. injection E as E1 E2 E3. subst X' x' y'.
    destruct (e_inv_flat _ _ _ _ _ _ Hp Hk EX RX) as (X1' & R1 & EX1).
    pose proof (redTy_det _ _ _ _ _ _ R1 I RX2 I) as E. injection E as E1. subst X1'.
    destruct (e_inv_open _ _ _ _ _ _ _ Hpf Hk EX1 RX1) as (A1'' & R'' & EA1).
    pose proof (redTy_det _ _ _ _ _ _ R'' I RX12 I) as E. injection E as E1. subst A1''.
    pose proof (IHa _ (nfE_conv _ _ _ _ _ _ Ha2 Hpf (tyeq_sym _ _ _ _ EA1))) as Ea.
    pose proof (nfE_typ _ _ _ _ _ Ha) as Ta0. pose proof (e_typ_isty _ _ _ _ Hpf Ta0) as HA1.
    destruct (H_facts _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX RX1 Hc Tb HA1) as (EA1A & EH).
    pose proof RX1 as (_ & HiX1 & _ & EX1o).
    pose proof (proj2 (proj2 (proj2 RX))) as RXt.
    pose proof (Hend_cong _ _ _ _ _ _ _ _ _ Hp HiX1 EX1o HA1 EX1 EA1 (eq_conv _ _ _ _ _ _ Ey RXt)) as EHH.
    split.
    - apply tyeq_decode, cong_id.
      + apply cong_flat, tyeq_code_e; [exact Hpf | exact EA1].
      + apply cong_fint; [exact HA1 | exact Ea].
      + exact EHH.
    - pose proof (ty_conv _ _ _ _ _ Ta0 EA1A) as Ta.
      pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA.
      pose proof (idj_cong_H _ _ _ _ _ _ _ _ _ Hp HA Ta Tb (eq_conv _ _ _ _ _ _ Ea EA1A)
                    (tmeq_tyeqcT _ _ _ _ _ _ _ (e_typ_isty _ _ _ _ Hp Te) Hkn En Hc)) as E1.
      eapply eq_conv; [exact E1|]. apply tyeq_decode, cong_id.
      + apply cong_flat, tyeq_code_e; [exact Hpf | apply tyeq_sym; exact EA1A].
      + apply eq_refl'. exact (ty_fint _ _ _ _ HA Ta).
      + apply Typing.eq_sym. eapply eq_conv; [exact EH|].
        apply tyeq_decode, cong_flat, tyeq_code_e; [exact Hpf | exact EA1A].
  Qed.

  Lemma L_HP P A a b e T kn X x y A2 a2 b2 e2 T2 X2 x2 y2 :
    rel kn -> redTy G T (tid kP X x y) kn ->
    tyeqc G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
    redTy G T2 (tid kP X2 x2 y2) kn ->
    tyeqc G T2 (tid kP (tflat kP (topen P kP A2)) (tfint (tbox P a2)) (tfint (tbox P b2))) ->
    typ (elock Mflat :: G) b2 A2 kP -> typ (elock Mflat :: G) a2 A2 kP ->
    tmeq G e e2 T kn ->
    tyeq G (tid kP X (tfint a) y) (tid kP X2 (tfint a2) y2) (kT 0) /\
    tmeq G (tH P kP a e) (tH P kP a2 e2) (tid kP X (tfint a) y) (kT 0).
  Proof.
    intros Hkn RT Hc Te Tb Ta RT2 Hc2 Tb2 Ta2 En.
    pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    pose proof (haspred_any _ Pc Hp) as Hc'. pose proof (haspred_any _ Pc Hpf) as Hcf.
    pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA. pose proof (e_typ_isty _ _ _ _ Hpf Tb2) as HA2.
    pose proof (flat_isty_e _ _ _ Hp HA) as HiF. pose proof (flat_isty_e _ _ _ Hp HA2) as HiF2.
    destruct (inv_id _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT) as (_ & HX & _ & Ty).
    destruct (inv_id _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT2) as (_ & HX2 & _ & Ty2).
    pose proof (tyeq_prop _ _ _ Hp HiF HX) as EFX.
    pose proof (tyeq_prop _ _ _ Hp HX2 HX) as EXX.
    pose proof (tyeq_prop _ _ _ Hpf HA2 HA) as EAA.
    pose proof (ty_fint _ _ _ _ HA Ta) as Tfa. pose proof (ty_fint _ _ _ _ HA2 Ta2) as Tfa2.
    split.
    - apply tyeq_decode, cong_id.
      + apply tyeq_code_e; [exact Hp | apply tyeq_sym; exact EXX].
      + apply prop_irr; [exact Hc' | exact HX | eapply ty_conv; [exact Tfa | exact EFX] |].
        eapply ty_conv; [exact Tfa2 | exact (tyeq_prop _ _ _ Hp HiF2 HX)].
      + apply prop_irr; [exact Hc' | exact HX | exact Ty | eapply ty_conv; [exact Ty2 | exact EXX]].
    - pose proof (idj_cong_H _ _ _ _ _ _ _ _ _ Hp HA Ta Tb
                    (prop_irr _ _ _ _ Hcf HA Ta (ty_conv _ _ _ _ _ Ta2 EAA))
                    (tmeq_tyeqcT _ _ _ _ _ _ _ (e_typ_isty _ _ _ _ Hp Te) Hkn En Hc)) as E1.
      eapply eq_conv; [exact E1|]. apply tyeq_decode, cong_id.
      + apply tyeq_code_e; [exact Hp | exact EFX].
      + apply eq_refl'. exact Tfa.
      + apply prop_irr; [exact Hc' | exact HiF | exact (ty_fint _ _ _ _ HA Tb) |].
        eapply ty_conv; [exact Ty | apply tyeq_sym; exact EFX].
  Qed.

  Lemma L_flet kC k A C M N T kn vC vN A2 C2 M2 N2 T2 :
    rel kn -> rel k -> tyeqc G T (tflat k A) -> isty (elock Mflat :: G) A k ->
    tyeqc G T2 (tflat k A2) -> tyeq G T T2 kn -> tmeq G M M2 T kn ->
    (forall u, nfE (evar (tflat k A) k :: G) u (tsort kC) (usort kC) vC ->
       tmeq (evar (tflat k A) k :: G) C u (tsort kC) (usort kC)) ->
    nfE (evar (tflat k A2) k :: G) C2 (tsort kC) (usort kC) vC ->
    (forall u, nfE (ecrisp A k :: G) u (flatinst C) kC vN -> tmeq (ecrisp A k :: G) N u (flatinst C) kC) ->
    nfE (ecrisp A2 k :: G) N2 (flatinst C2) kC vN ->
    tyeq G (inst1 C M) (inst1 C2 M2) kC /\
    tmeq G (tflet kC k A C M N) (tflet kC k A2 C2 M2 N2) (inst1 C M) kC.
  Proof.
    intros Hkn Hk Hc HA Hc2 ET En IHC HC2 IHN HN2.
    pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    destruct (tyeqc_trans _ _ _ _ (tyeqc_sym _ _ _ Hc) (tyeqc_trans _ _ _ _ (tyeqc_rel _ _ _ _ Hkn ET) Hc2)) as [m Em].
    pose proof (proj1 (e_tyeq_isty _ _ _ _ Hp Em)) as HiF.
    destruct (e_inv_flat _ _ _ (kT m) _ _ Hp I Em (redTy_refl _ _ _ HiF)) as (A0' & R' & EA).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <-.
    pose proof (flat_isty_e _ _ _ Hp HA) as HS.
    pose proof (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn Hk En Hc HS) as EM.
    assert (EF : tyeq G (tflat k A) (tflat k A2) k)
      by (apply tyeq_decode, cong_flat, tyeq_code_e; [exact Hpf | exact EA]).
    pose proof (tyeq_decode _ _ _ _ (IHC _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HS EF))) as EC.
    pose proof (IHN _ (nfE_cctx _ _ _ _ _ _ _ _ _ Hp HN2 HA EA (flatinst_tyeq _ _ _ _ _ _ Hp HA EC))) as EN.
    split; [exact (inst_tyeq _ _ _ _ _ _ _ _ Hp EC EM) | exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HA EA EC EM EN)].
  Qed.

  Lemma L_unpack kA k kC A B C c e T kn vC vc A2 B2 C2 c2 e2 T2 :
    rel kn -> exirr phe k = false -> tyeqc G T (texists kA k A B) -> typ G e (texists kA k A B) (kpi kA k) ->
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    tyeqc G T2 (texists kA k A2 B2) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A2) kA :: evar A2 kA :: G) (wk B2) (ren (upr S) B2) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B2) k :: evar (wk A2) kA :: evar A2 kA :: G)
      (ren (upr S) c2) (ren (upr (upr S)) c2) (ren (upr S) (subst (packI kA k) C2)) kC ->
    tyeq G T T2 kn -> tmeq G e e2 T kn ->
    (forall u, nfE (evar (texists kA k A B) (kpi kA k) :: G) u (tsort kC) (usort kC) vC ->
       tmeq (evar (texists kA k A B) (kpi kA k) :: G) C u (tsort kC) (usort kC)) ->
    nfE (evar (texists kA k A2 B2) (kpi kA k) :: G) C2 (tsort kC) (usort kC) vC ->
    (forall u, nfE (evar B k :: evar A kA :: G) u (subst (packI kA k) C) kC vc ->
       tmeq (evar B k :: evar A kA :: G) c u (subst (packI kA k) C) kC) ->
    nfE (evar B2 k :: evar A2 kA :: G) c2 (subst (packI kA k) C2) kC vc ->
    tyeq G (inst1 C e) (inst1 C2 e2) kC /\
    tmeq G (tunpack kA k kC A B C c e) (tunpack kA k kC A2 B2 C2 c2 e2) (inst1 C e) kC.
  Proof.
    intros Hkn Hk Hc Te HA HB Cs Bc Hc2 Cs2 Bc2 ET En IHC HC2 IHc Hcc2.
    assert (Hrk : rel (kpi kA k)) by (destruct k; cbn in Hk |- *; [exact I | discriminate | discriminate]).
    pose proof (isty_wf _ _ _ HA) as Hw.
    destruct (tyeqc_trans _ _ _ _ (tyeqc_sym _ _ _ Hc) (tyeqc_trans _ _ _ _ (tyeqc_rel _ _ _ _ Hkn ET) Hc2)) as [m Em].
    pose proof (proj1 (e_tyeq_isty _ _ _ _ Hp Em)) as HiS.
    destruct (e_inv_exists _ _ _ (kT m) _ _ _ _ Hp I Em (redTy_refl _ _ _ HiS)) as (A' & B' & R' & EA & Hpw).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <-.
    pose proof (wf_var _ _ _ Hw HA) as Hw1.
    assert (EB : tyeq (evar A kA :: G) B B2 k).
    { assert (Tv : typ (evar A kA :: G) (tvar 0) (ren S A) kA) by (apply ty_var; [exact Hw1 | apply look_here]).
      pose proof (Hpw _ _ (wren_wk1 _ _ _ Hw1) (tvar 0) Tv) as E.
      rewrite !inst1_upS_var0 in E. exact E. }
    pose proof (e_typ_isty _ _ _ _ Hp Te) as HS.
    destruct (inv_exists _ _ _ _ _ _ _ Hp (rel_notP _ Hrk) (redTy_refl _ _ _ HS)) as (_ & _ & _ & HCu).
    pose proof (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn Hrk En Hc HS) as Ee.
    assert (ESum : tyeq G (texists kA k A B) (texists kA k A2 B2) (kpi kA k)).
    { apply tyeq_decode, cong_exists;
        [apply tyeq_code_e; [exact Hp | exact EA] | apply tyeq_code_e; [apply hp_var; exact Hp | exact EB]
        | exact Cs | exact Cs2]. }
    pose proof (tyeq_decode _ _ _ _ (IHC _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HS ESum))) as EC.
    pose proof (packI_tyeq _ _ _ _ _ _ _ _ Hp HA HB HCu EC) as EPC.
    pose proof (wrenc_head G A2 A kA Hw HA EA) as w1.
    assert (w2 : wrenc (evar B k :: evar A kA :: G) (upr (upr (fun n => n))) (evar B2 k :: evar A2 kA :: G)).
    { apply wrenc_ext; [exact w1 | exact HB | rewrite ren_upr_id'; exact EB]. }
    assert (Hp2 : haspred (evar B2 k :: evar A2 kA :: G) Pe) by (repeat apply hp_var; exact Hp).
    pose proof (nfE_renc _ _ _ _ _ _ _ (subst (packI kA k) C) Hcc2 Hp2 w2) as H'.
    rewrite !(ren_var_id _ (upr (upr (fun n => n)))) in H' by (intros [|[|n]]; reflexivity).
    pose proof (IHc _ (H' EPC)) as Ec.
    pose proof (wrenc_ex_conv _ _ _ _ _ _ _ Hp HA HB EA EB) as W3.
    pose proof (wrenc_restr Pc _ _ _ (wrenc_lock Msharp _ _ _ W3)) as W5.
    pose proof (renc_tmeq _ _ _ _ _ _ _ Bc2 W5) as Bc2'.
    rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in Bc2' by apply upr_n_id.
    pose proof (tyeq_uprS _ _ _ _ _ _ _ _ Hw Hp HA HB (tyeq_sym _ _ _ _ EPC)) as EU.
    split.
    - exact (inst_tyeq _ _ _ _ _ _ _ _ Hp EC Ee).
    - apply cong_unpack; [exact EA | exact EB | exact Cs | exact Cs2 | exact EC | exact Ec | exact Bc
                         | eapply eq_conv; [exact Bc2' | exact EU] | exact Ee].
  Qed.
End NeSound.

(** ** Soundness *)

Ltac inv2 H := inversion H; subst; repeat det_step;
  try (match goal with N : nfneE _ _ _ _ _ |- _ => solve [inversion N] end);
  try (match goal with N : nfcE _ _ _ _ |- _ => solve [inversion N] end).

Ltac getIH Hn IHn Hp :=
  match goal with H2 : nfneE _ _ _ _ _ |- _ =>
    tryif constr_eq H2 Hn then fail else
    let r := fresh in pose proof (IHn Hp _ _ _ H2) as r;
    let Ek := fresh "Ek" in destruct r as (Ek & ET & En); subst
  end.

Ltac redTm_eq R := exact (proj2 (proj2 (proj2 R))).

Theorem nf_sound :
  (forall G t A k v, nfE G t A k v -> haspred G Pe -> forall u, nfE G u A k v -> tmeq G t u A k) /\
  (forall G w k' v, nfcE G w k' v -> haspred G Pe -> notP k' -> forall w', nfcE G w' k' v ->
     typ G w (tsort k') (usort k') -> typ G w' (tsort k') (usort k') -> tmeq G w w' (tsort k') (usort k')) /\
  (forall G n v T kn, nfneE G n v T kn -> haspred G Pe -> forall n' T' kn', nfneE G n' v T' kn' ->
     kn = kn' /\ tyeq G T T' kn /\ tmeq G n n' T kn).
Proof.
  apply nfE_ind3.
  - (* irr *) intros G t A k Ht Hk Hp u Hu. inv2 Hu.
    pose proof (e_typ_isty _ _ _ _ Hp Ht) as HA.
    destruct k as [i|i|]; [destruct (Hk I) | apply ghost_irr | apply prop_irr]; try assumption.
    apply haspred_any; exact Hp.
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp u Hu. inv2 Hu.
    pose proof (inv_U _ _ _ _ Hp (rel_notP _ Hk) R) as Hku.
    pose proof (redTy_isty_r _ _ _ _ R) as HU0.
    match type of R with redTy _ _ (tsort ?kk) _ => pose proof (isty_usort _ kk (isty_wf _ _ _ HU0)) as HU end.
    pose proof (tm_down _ _ _ _ _ _ R Hku HU (proj1 (proj2 (proj2 RT)))) as Tw.
    match goal with RT' : redTm G u ?w' A k, Hc' : nfcE G ?w' _ v |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hku HU (proj1 (proj2 (proj2 RT')))) as Tw';
      pose proof (IHc Hp (usort_notP _ _ Hk Hku) _ Hc' Tw Tw') as E;
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [exact (tmeq_up _ _ _ _ _ _ _ R Hku E) | apply Typing.eq_sym; redTm_eq RT'] end.
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp u Hu. inv2 Hu.
    destruct (inv_pi _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HF & HB).
    pose proof (isty_pi_e _ _ _ _ _ Hp HF HB) as HP.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply pi_eta; [exact HF | exact (tm_down _ _ _ _ _ _ R Hkle HP Tt)
                                                       | eapply tm_down; eassumption |].
    apply IHb; [apply hp_var; exact Hp | assumption].
  - (* fall *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp u Hu. inv2 Hu.
    destruct (inv_fall _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HF & HB & HC).
    pose proof (isty_fall_e _ _ _ _ _ Hp HF HB HC) as HP.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply fall_eta; [exact HF | exact (tm_down _ _ _ _ _ _ R Hkle HP Tt)
                                                         | eapply tm_down; eassumption |
                                                         | apply tyeq_phase_sharp; exact HC].
    apply IHb; [apply hp_var; exact Hp | assumption].
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp u Hu. inv2 Hu.
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HF & HB).
    pose proof (isty_sig_e _ _ _ _ _ Hp HF HB) as HP.
    match goal with Tu : typ G u _ _, H1' : nfE G (tfst _ _ u) _ _ _,
                    H2' : nfE G (tsnd _ _ u) _ _ _ |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hkle HP Tu) as Tu';
      pose proof (IH1 Hp _ H1') as E1;
      pose proof (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) E1) as EI;
      pose proof (IH2 Hp _ (nfE_conv _ _ _ _ _ _ H2' Hp (tyeq_sym _ _ _ _ EI))) as E2 end.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HP Tt) as Tt'.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply sig_eta; [exact Tt' | exact HF | exact HB]|].
    eapply Typing.eq_trans; [| apply Typing.eq_sym, sig_eta; [exact Tu' | exact HF | exact HB]].
    apply cong_pair; assumption.
  - (* unit *) intros G t A k Hk Tt R Hp u Hu. inv2 Hu.
    pose proof (inv_unitT _ _ _ Hp (rel_notP _ Hk) R) as Hkle.
    pose proof (isty_unitT _ (typ_wf _ _ _ _ Tt)) as HU.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply unitT_eta; exact (tm_down _ _ _ _ _ _ R Hkle HU Tt)|].
    apply Typing.eq_sym, unitT_eta. eapply tm_down; eassumption.
  - (* inl *) intros G t A k k0 A1 A2 k1 a va Hk R RT Ha IHa Hp u Hu. inv2 Hu.
    destruct (inv_sum _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA1 & HA2).
    pose proof (canon_inl _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT)))) as ->.
    match goal with RT' : redTm G u (tinl ?k1' ?a') _ _, Ha' : nfE G ?a' _ _ _ |- _ =>
      pose proof (canon_inl _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT')))) as ->;
      pose proof (IHa Hp _ Ha') as E;
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'] end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply cong_inl; [exact (rel_kle_sumsort _ _ Hk Hkle) | exact HA2 | exact E].
  - (* inr *) intros G t A k k0 A1 A2 k1 b vb Hk R RT Hb IHb Hp u Hu. inv2 Hu.
    destruct (inv_sum _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA1 & HA2).
    pose proof (canon_inr _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT)))) as ->.
    match goal with RT' : redTm G u (tinr ?k1' ?b') _ _, Hb' : nfE G ?b' _ _ _ |- _ =>
      pose proof (canon_inr _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT')))) as ->;
      pose proof (IHb Hp _ Hb') as E;
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'] end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply cong_inr; [exact (rel_kle_sumsort _ _ Hk Hkle) | exact HA1 | exact E].
  - (* refl *) intros G t A k kA A0 a b k1 x Hk R RT Hp u Hu. inv2 Hu.
    destruct (inv_id _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA0 & Ta & Tb).
    destruct (canon_refl _ _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT)))) as (-> & Eax & Ebx).
    match goal with RT' : redTm G u (trefl ?k1' ?x') _ _ |- _ =>
      destruct (canon_refl _ _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT')))) as (-> & Eax' & _);
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'] end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply eq_conv; [apply cong_refl; [exact HA0 | eapply Typing.eq_trans; [apply Typing.eq_sym; exact Eax | exact Eax']]|].
    apply tyeq_decode. apply cong_id; [apply eq_refl', isty_code_e; assumption | apply Typing.eq_sym; exact Eax
                                       | apply Typing.eq_sym; exact Ebx].
  - (* open *) intros G t A k P k0 A0 vu Hk Tt R Hu0 IHu Hp u Hu. inv2 Hu.
    destruct (inv_open _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA0).
    pose proof (isty_open_e _ P _ _ Hp HA0) as HO.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply open_eta; [exact (tm_down _ _ _ _ _ _ R Hkle HO Tt)
                                                         | eapply tm_down; eassumption |].
    apply eq_wkr. apply IHu; [exact Hp | assumption].
  - (* fint *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp u Hu. inv2 Hu.
    pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    destruct (inv_flat _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA0).
    match goal with RT' : redTm G u (tfint ?a') _ _, Ha' : nfE _ ?a' _ _ _ |- _ =>
      pose proof (IHa Hpf _ Ha') as E;
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'] end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). apply cong_fint; [exact HA0 | exact E].
  - (* pack *) intros G t A k kA k0 F B a u vu Hk R RT Ta Hu IHu Hp u' Hu'. inv2 Hu'.
    destruct (inv_exists _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HF & HB & HC).
    pose proof (tyeq_phase_sharp _ _ _ _ _ HC) as HC'.
    assert (Hpc : haspred G Pc) by (apply hp_erase; exact Hp).
    pose proof (nfE_typ _ _ _ _ _ Hu) as Tu.
    match goal with RT' : redTm G u' (tpack _ _ ?a' ?u0) _ _, Ta' : typ G ?a' _ _, Hu0 : nfE G ?u0 _ _ _ |- _ =>
      pose proof (e_exists_cst _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R _ _ Ta' Ta) as Eaa;
      pose proof (IHu Hp _ (nfE_conv _ _ _ _ _ _ Hu0 Hp Eaa)) as E;
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'];
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ a' _ _ _ Hpc HF HB HC' Ta Ta' Tu)|];
      apply cong_pack; [exact HF | exact HB | exact HC' | apply eq_refl'; exact Ta'
                       | eapply eq_conv; [exact E | apply tyeq_sym; exact Eaa]] end.
  - (* sharp *) intros G t A k k0 A0 vs Hk Tt R Hs IHs Hp u Hu. inv2 Hu.
    destruct (inv_sharp _ _ _ _ _ Hp (rel_notP _ Hk) R) as (Hkle & HA0).
    match type of R with redTy _ _ (tsharp ?kk ?AA) _ =>
      assert (HS : isty G (tsharp kk AA) kk) by (apply decode, ty_sharpform, isty_code_e; assumption) end.
    match goal with Tu : typ G u _ _, Hs' : nfE G (tsel u) _ _ _ |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tu) as Tu';
      pose proof (IHs Hp _ Hs') as E end.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt) as Tt'.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply sharp_eta; [exact HA0 | exact Tt']|].
    eapply Typing.eq_trans; [| apply Typing.eq_sym, sharp_eta; [exact HA0 | exact Tu']].
    apply cong_sint; [exact HA0 | apply tmeq_sharp_in; exact E].
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp u Hu. inv2 Hu.
    match goal with RT' : redTm G u ?n' _ _, Hnn' : nfneE G ?n' _ _ _ |- _ =>
      destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E);
      eapply Typing.eq_trans; [redTm_eq RT|];
      eapply Typing.eq_trans; [| apply Typing.eq_sym; redTm_eq RT'] end.
    exact (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn Hk E Hc (redTy_isty_l _ _ _ _ R)).
  (* codes *)
  - (* sort *) intros G k0 k' Hp Hk' w' Hw' T1 T2. inv2 Hw'. apply eq_refl'. exact T1.
  - (* pi *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & HF0 & HB0).
    match type of T2 with typ _ (tpi _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfE G F2 _ _ _, HB2 : nfE _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ HF2) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HB2 HF0 (tyeq_decode _ _ _ _ EF))) as EB
      end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_pi; assumption.
  - (* fall *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_fall _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & HF0 & HB0 & HC0).
    destruct (inv_fall _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T2))) as (_ & _ & _ & HC2).
    match type of T2 with typ _ (tfall _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfE G F2 _ _ _, HB2 : nfE _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ HF2) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HB2 HF0 (tyeq_decode _ _ _ _ EF))) as EB
      end end.
    apply (code_up _ _ _ _ _ Hkle).
    apply cong_fall; [assumption | assumption | apply tyeq_phase_sharp; exact HC0 | apply tyeq_phase_sharp; exact HC2].
  - (* sig *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & HF0 & HB0).
    match type of T2 with typ _ (tsig _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfE G F2 _ _ _, HB2 : nfE _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ HF2) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HB2 HF0 (tyeq_decode _ _ _ _ EF))) as EB
      end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_sig; assumption.
  - (* sum *) intros G k0 A1 A2 k' v1 v2 H1 IH1 H2 IH2 Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_sum _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _ & _).
    match type of T2 with typ _ (tsum _ ?B1 ?B2) _ _ =>
      match goal with H1' : nfE G B1 _ _ _, H2' : nfE G B2 _ _ _ |- _ =>
        pose proof (IH1 Hp _ H1') as E1; pose proof (IH2 Hp _ H2') as E2 end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_sum; [exact (notP_kle_sumsort _ _ Hk' Hkle) | assumption ..].
  - (* id *) intros G kA A0 a b k' vA va vb HA IHA Ha IHa Hb IHb Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_id _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _ & _ & _).
    match type of T2 with typ _ (tid _ ?A0' ?a' ?b') _ _ =>
      match goal with HA' : nfE G A0' _ _ _, Ha' : nfE G a' _ _ _, Hb' : nfE G b' _ _ _ |- _ =>
        pose proof (IHA Hp _ HA') as EA;
        pose proof (IHa Hp _ (nfE_conv _ _ _ _ _ _ Ha' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA)))) as Ea;
        pose proof (IHb Hp _ (nfE_conv _ _ _ _ _ _ Hb' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA)))) as Eb
      end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_id; assumption.
  - (* open *) intros G P k0 A0 k' vA HA IHA Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_open _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _).
    match type of T2 with typ _ (topen _ _ ?A0') _ _ =>
      match goal with HA' : nfE G A0' _ _ _ |- _ => pose proof (IHA Hp _ HA') as EA end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_open. apply eq_wkr. exact EA.
  - (* closed *) intros G P k0 A0 k' vA HA IHA Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_closed _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _).
    match type of T2 with typ _ (tclosed _ _ ?A0') _ _ =>
      match goal with HA' : nfE G A0' _ _ _ |- _ => pose proof (IHA Hp _ HA') as EA end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_closed. exact EA.
  - (* flat *) intros G k0 A0 k' vA HA IHA Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_flat _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _).
    match type of T2 with typ _ (tflat _ ?A0') _ _ =>
      match goal with HA' : nfE _ A0' _ _ _ |- _ => pose proof (IHA (hp_lock Mflat _ _ Hp) _ HA') as EA end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_flat. exact EA.
  - (* sharp *) intros G k0 A0 k' vA HA IHA Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_sharp _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & _).
    match type of T2 with typ _ (tsharp _ ?A0') _ _ =>
      match goal with HA' : nfE G A0' _ _ _ |- _ => pose proof (IHA Hp _ HA') as EA end end.
    apply (code_up _ _ _ _ _ Hkle). apply cong_sharp. exact EA.
  - (* exists *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    destruct (inv_exists _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T1))) as (Hkle & HF0 & HB0 & HC0).
    destruct (inv_exists _ _ _ _ _ _ _ Hp Hk' (redTy_refl _ _ _ (decode _ _ _ T2))) as (_ & _ & _ & HC2).
    match type of T2 with typ _ (texists _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfE G F2 _ _ _, HB2 : nfE _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ HF2) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ (nfE_ctx _ _ _ _ _ _ _ _ Hp HB2 HF0 (tyeq_decode _ _ _ _ EF))) as EB
      end end.
    apply (code_up _ _ _ _ _ Hkle).
    apply cong_exists; [assumption | assumption | apply tyeq_phase_sharp; exact HC0 | apply tyeq_phase_sharp; exact HC2].
  - intros G k' Hp Hk' w' Hw' T1 T2. inv2 Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp Hk' w' Hw' T1 T2. inv2 Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp Hk' w' Hw' T1 T2. inv2 Hw'. apply eq_refl'. exact T1.
  - (* ne *) intros G n k' v T kn k0 Hn Hnn IHn Hkn Hk0 Hc Hp Hk' w' Hw' T1 T2. inv2 Hw'.
    match goal with Hnn' : nfneE G w' _ _ _ |- _ => destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E) end.
    apply (code_up _ _ _ _ _ Hk0).
    exact (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn (usort_rel _ (kle_notP _ _ Hk0 Hk')) E Hc (isty_usort _ _ (typ_wf _ _ _ _ T1))).
  (* neutrals *)
  - (* var *) intros G x T k Hw Hl Hp n' T' kn' Hn'. inv2 Hn'.
    split; [reflexivity|]. split; [apply tyeq_refl; exact (lookup_isty _ _ _ _ Hw Hl) | apply eq_refl', ty_var; assumption].
  - (* app *) intros G kB n a vn va T kn kA F B Hn IHn Hkn R Tn Ha IHa Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    split; [reflexivity|].
    match goal with R2 : redTy G _ (tpi _ _ _ _) _, Ha2 : nfE G _ _ _ _ |- _ =>
      exact (L_app _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 ET En (IHa Hp) Ha2) end.
  - (* inst *) intros G kB n a vn T kn kA F B Hn IHn Hkn R Tn Ta Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    split; [reflexivity|].
    match goal with R2 : redTy G _ (tfall _ _ ?F2 _) _, Ta2 : typ G _ ?F2 _ |- _ =>
      exact (L_inst _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 ET En Tn Ta Ta2) end.
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    split; [reflexivity|].
    match goal with R2 : redTy G _ (tsig _ _ _ _) _ |- _ =>
      destruct (L_sig _ Hp _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 ET En) as (E1 & E2 & _) end.
    split; assumption.
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    split; [reflexivity|].
    match goal with R2 : redTy G _ (tsig _ _ _ _) _ |- _ =>
      destruct (L_sig _ Hp _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 ET En) as (_ & _ & E1 & E2) end.
    split; assumption.
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs He HC IHC Hl IHl Hr IHr Hp n' T' kn' Hn'.
    inv2 Hn'. getIH Hn IHn Hp. split; [reflexivity|].
    match goal with Hc2 : tyeqc G _ (tsum _ _ _), HC2 : nfE (evar (tsum _ _ _) _ :: G) _ _ _ _,
                    Hl2 : nfE (evar _ _ :: G) _ (subst (sinlI _) _) _ _, Hr2 : nfE (evar _ _ :: G) _ (subst (sinrI _) _) _ _ |- _ =>
      exact (L_case _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Tn Hs He Hc2 ET En
               (IHC (hp_var _ _ _ _ Hp)) HC2 (IHl (hp_var _ _ _ _ Hp)) Hl2 (IHr (hp_var _ _ _ _ Hp)) Hr2) end.
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB IHB Hd IHd Ha IHa Hb IHb Hp n' T' kn' Hn'.
    inv2 Hn'. getIH He IHe Hp. split; [reflexivity|].
    assert (HpJ : haspred (Jctx G A kA) Pe) by (unfold Jctx; repeat apply hp_var; exact Hp).
    match goal with Hc2 : tyeqc G _ (tid _ _ _ _), HB2 : nfE (Jctx _ _ _) _ _ _ _,
                    Hd2 : nfE (evar _ _ :: G) _ (reflinst _ _) _ _ |- _ =>
      exact (L_J _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Te HB Hc2 ET En (IHB HpJ) HB2
               (IHd (hp_var _ _ _ _ Hp)) Hd2) end.
  - (* H *) intros G P k A a b e ve T kn X x y X1 A1 va He IHe Hkn Hk RT RX RX1 Hc Te Tb Ha IHa Hp n' T' kn' Hn'.
    inv2 Hn'. getIH He IHe Hp. split; [reflexivity|].
    match goal with RT2 : redTy G _ (tid _ _ _ _) _, RX2 : redTy G _ (tflat _ _) _,
                    RX12 : redTy (elock Mflat :: G) _ (topen _ _ _) _, Ha2 : nfE (elock Mflat :: G) _ _ _ _ |- _ =>
      exact (L_H _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk RT RX RX1 Hc Te Tb Ha RT2 RX2 RX12 Ha2 ET En
               (IHa (hp_lock Mflat _ _ Hp))) end.
  - (* HP *) intros G P A a b e ve T kn X x y He IHe Hkn RT Hc Te Tb Ta Hp n' T' kn' Hn'.
    inv2 Hn'. getIH He IHe Hp. split; [reflexivity|].
    match goal with RT2 : redTy G _ (tid _ _ _ _) _, Hc2 : tyeqc G _ (tid _ _ _ _), Tb2 : typ (elock Mflat :: G) _ _ kP, Ta2 : typ (elock Mflat :: G) _ _ kP |- _ =>
      exact (L_HP _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn RT Hc Te Tb Ta RT2 Hc2 Tb2 Ta2 En) end.
  - (* unbox *) intros G P n vn T kn k0 A0 Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    match goal with R2 : redTy G _ (topen _ _ _) _ |- _ =>
      exact (L_unbox _ Hp _ _ _ _ _ _ _ _ _ _ Hkn R R2 ET En) end.
  - (* sel *) intros G n vn T kn k0 A0 Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2 Hn'. getIH Hn IHn Hp.
    match goal with R2 : redTy G _ (tsharp _ _) _ |- _ =>
      destruct (e_inv_sharp _ _ _ _ _ _ Hp (rel_notP _ Hkn) ET R) as (A0' & R' & EA);
      pose proof (redTy_det _ _ _ _ _ _ R' I R2 I) as E; injection E as E1 E2; subst end.
    destruct (inv_sharp _ _ _ _ _ Hp (rel_notP _ Hkn) R) as (Hkle & HA0).
    match type of R with redTy _ _ (tsharp ?kk ?AA) _ =>
      assert (HS : isty G (tsharp kk AA) kk) by (apply decode, ty_sharpform, isty_code_e; assumption) end.
    split; [reflexivity|]. split; [exact EA|].
    apply cong_sel; [apply isty_flat_in_e; assumption | apply tmeq_flat_in_e; [exact Hp|]].
    exact (tmeq_down _ _ _ _ _ _ _ R Hkle HS En).
  - (* flet *) intros G kC k A C M N vM T kn vC vN HM IHM Hkn Hk Hc TM HA HC IHC HN IHN Hp n' T' kn' Hn'.
    inv2 Hn'. getIH HM IHM Hp. split; [reflexivity|].
    match goal with Hc2 : tyeqc G _ (tflat _ _), HC2 : nfE (evar (tflat _ _) _ :: G) _ _ _ _,
                    HN2 : nfE (ecrisp _ _ :: G) _ _ _ _ |- _ =>
      exact (L_flet _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk Hc HA Hc2 ET En
               (IHC (hp_var _ _ _ _ Hp)) HC2 (IHN (hp_crisp _ _ _ _ Hp)) HN2) end.
  - (* unpack *) intros G kA k kC A B C c e ve T kn vC vc He IHe Hkn Hk Hc Te HiA HiB Cs Bc HC IHC Hcc IHc Hp n' T' kn' Hn'.
    inv2 Hn'. getIH He IHe Hp. split; [reflexivity|].
    match goal with Hc2 : tyeqc G _ (texists _ _ _ _), HC2 : nfE (evar (texists _ _ _ _) _ :: G) _ _ _ _,
                    Hcc2 : nfE (evar _ _ :: evar _ _ :: G) _ _ _ _,
                    Cs2 : tyeq (erestr Pc :: elock Msharp :: _) _ _ _,
                    Bc2 : tmeq (erestr Pc :: elock Msharp :: _) _ _ _ _ |- _ =>
      exact (L_unpack _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk Hc Te HiA HiB Cs Bc Hc2 Cs2 Bc2 ET En
               (IHC (hp_var _ _ _ _ Hp)) HC2 (IHc ltac:(repeat apply hp_var; exact Hp)) Hcc2) end.
  - (* exfalso *) intros G k B a vB Ta HB IHB Hp n' T' kn' Hn'. inv2 Hn'.
    match goal with HB2 : nfE G _ (tsort _) _ _, Ta2 : typ G _ tempty kP |- _ =>
      pose proof (tyeq_decode _ _ _ _ (IHB Hp _ HB2)) as EB;
      split; [reflexivity|]; split; [exact EB|];
      apply cong_exfalso; [exact EB | apply prop_irr; [apply haspred_any; exact Hp | | exact Ta | exact Ta2]] end.
    apply decode, ty_emptyform. exact (typ_wf _ _ _ _ Ta).
Qed.

Corollary nfE_sound G t u A k v : haspred G Pe -> nfE G t A k v -> nfE G u A k v -> tmeq G t u A k.
Proof. intros Hp Ht Hu. exact (proj1 nf_sound _ _ _ _ _ Ht Hp _ Hu). Qed.
