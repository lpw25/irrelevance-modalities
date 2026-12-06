(** * Fundamental lemma, layer e: sums. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux NNfERen
  NNfESound MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund5
  MFund6 MFund7.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** The sum type at a substitution *)

Lemma sum_VTy2 G A B k : sumsort k -> VTy2 G A k -> VTy2 G B k -> VTy2 G (tsum k A B) k.
Proof.
  intros Hk VA VB. exact (f_decode2 _ _ _ (f_sumform2 _ _ _ _ Hk (VTy_code2 _ _ _ VA) (VTy_code2 _ _ _ VB))).
Qed.

Lemma sum_pack_at2 G A B k D s : sumsort k -> VTy2 G A k -> VTy2 G B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  exists PA PB, LRl2 (rank k) D (subst s A) k PA /\ LRl2 (rank k) D (subst s B) k PB /\
    LRl2 (rank k) D (tsum k (subst s A) (subst s B)) k
        (sumPack2 D (tsum k (subst s A) (subst s B)) k PA k PB (subst s A) (subst s B)).
Proof.
  intros Hk VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. destruct (VB D s s Hw Hp V) as [PB (XB & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (ty_sumform _ _ _ _ Hk (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp HiB)) as TX.
  exists PA, PB. splits2; try assumption.
  apply LRl_sum2; try assumption; [apply redTy_refl2, decode, TX | apply kle_refl2].
Qed.

Lemma sum_inst_inl2 k C a : inst1 (subst (sinlI k) C) a = inst1 C (tinl k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_inst_inr2 k C a : inst1 (subst (sinrI k) C) a = inst1 C (tinr k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** ** Injections *)

Lemma f_cong_inl2 G A B a a' k : sumsort k -> VTy2 G B k -> VTmEq2 G a a' A k ->
  VTmEq2 G (tinl k a) (tinl k a') (tsum k A B) k.
Proof.
  intros Hk VB Va. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  vstart2. cbn [subst].
  destruct (VX D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (sum_pack_at2 _ _ _ _ _ _ Hk VA VB Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [PA [PB (XA & XB & XS)]].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (ta & ta' & taa & _ & _).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  exists P0. splits2; [exact X0 | exact E0 |]. apply (pTmEq_irr2 _ _ _ _ _ _ _ _ XS X0). cbn.
  splits2.
  - exact (ty_inl _ _ _ _ _ Hk HiB ta).
  - exact (ty_inl _ _ _ _ _ Hk HiB ta').
  - exact (cong_inl _ _ _ _ _ _ Hk HiB taa).
  - intros _. exists (tinl k (subst s a)), (tinl k (subst s' a')). splits2.
    + apply redTm_refl2. exact (ty_inl _ _ _ _ _ Hk HiB ta).
    + apply redTm_refl2. exact (ty_inl _ _ _ _ _ Hk HiB ta').
    + left. exists (subst s a), (subst s' a'). splits2; [reflexivity | reflexivity | exact Haa].
Qed.

Lemma f_inl2 G A B a k : sumsort k -> VTy2 G B k -> VTm2 G a A k -> VTm2 G (tinl k a) (tsum k A B) k.
Proof. apply f_cong_inl2. Qed.

Lemma f_cong_inr2 G A B b b' k : sumsort k -> VTy2 G A k -> VTmEq2 G b b' B k ->
  VTmEq2 G (tinr k b) (tinr k b') (tsum k A B) k.
Proof.
  intros Hk VA Vb. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB. pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  vstart2. cbn [subst].
  destruct (VX D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (sum_pack_at2 _ _ _ _ _ _ Hk VA VB Hw Hp (VSubEq_refl_l2 _ _ _ _ V)) as [PA [PB (XA & XB & XS)]].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) XB) as Hbb.
  destruct (elem_at2 _ _ _ _ _ _ _ XB Hbb) as (tb & tb' & tbb & _ & _).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  exists P0. splits2; [exact X0 | exact E0 |]. apply (pTmEq_irr2 _ _ _ _ _ _ _ _ XS X0). cbn.
  splits2.
  - exact (ty_inr _ _ _ _ _ Hk HiA tb).
  - exact (ty_inr _ _ _ _ _ Hk HiA tb').
  - exact (cong_inr _ _ _ _ _ _ Hk HiA tbb).
  - intros _. exists (tinr k (subst s b)), (tinr k (subst s' b')). splits2.
    + apply redTm_refl2. exact (ty_inr _ _ _ _ _ Hk HiA tb).
    + apply redTm_refl2. exact (ty_inr _ _ _ _ _ Hk HiA tb').
    + right; left. exists (subst s b), (subst s' b'). splits2; [reflexivity | reflexivity | exact Hbb].
Qed.

Lemma f_inr2 G A B b k : sumsort k -> VTy2 G A k -> VTm2 G b B k -> VTm2 G (tinr k b) (tsum k A B) k.
Proof. apply f_cong_inr2. Qed.

(** ** Typing of the premises of [case] at a substitution *)

Lemma sum_case_typing2 G A B C l r k kC D s : sumsort k -> VTy2 G A k -> VTy2 G B k ->
  VTy2 (evar (tsum k A B) k :: G) C kC ->
  VTm2 (evar A k :: G) l (subst (sinlI k) C) kC -> VTm2 (evar B k :: G) r (subst (sinrI k) C) kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  isty D (subst s A) k /\ isty D (subst s B) k /\
  isty (evar (tsum k (subst s A) (subst s B)) k :: D) (subst (ups s) C) kC /\
  typ (evar (subst s A) k :: D) (subst (ups s) l) (subst (sinlI k) (subst (ups s) C)) kC /\
  typ (evar (subst s B) k :: D) (subst (ups s) r) (subst (sinrI k) (subst (ups s) C)) kC.
Proof.
  intros Hk VA VB VC Vl Vr Hw Hp V. pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (VB D s s Hw Hp V) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  destruct (VX D s s Hw Hp V) as [PX (XX & _)]. cbn [subst] in XX.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XX))) as HiX.
  destruct (ext_ok2 D _ _ Hw Hp HiX) as [Hw0 Hp0]. destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  destruct (ext_ok2 D _ _ Hw Hp HiB) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp V HiX (tyeq_refl _ _ _ HiX)) as W0.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VB Hw Hp V HiB (tyeq_refl _ _ _ HiB)) as W2.
  destruct (VC _ _ _ Hw0 Hp0 W0) as [PC (XC & _)].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vl Hw1 Hp1 W1) as (Tl & _). rewrite subst_sinl in Tl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vr Hw2 Hp2 W2) as (Tr & _). rewrite subst_sinr in Tr.
  splits2; try assumption. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC))).
Qed.

(** ** β *)

Lemma f_sum_beta_inl2 G A B C l r a k kC : sumsort k -> elimok k kC -> VTy2 G A k -> VTy2 G B k ->
  VTy2 (evar (tsum k A B) k :: G) C kC ->
  VTm2 (evar A k :: G) l (subst (sinlI k) C) kC -> VTm2 (evar B k :: G) r (subst (sinrI k) C) kC -> VTm2 G a A k ->
  VTmEq2 G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC.
Proof.
  intros Hk Hok VA VB VC Vl Vr Va.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vl Va) as Vla. rewrite sum_inst_inl2 in Vla.
  vstart2. destruct (Vla D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl0.
  destruct (sum_case_typing2 _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl Vr Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl0) as (Ta & _).
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  pose proof (LRl_escTm2 _ _ _ _ _ _ X0 h0) as Tc.
  assert (red : redTm D (subst s (tcase k kC A B C l r (tinl k a))) (subst s (inst1 l a))
                  (subst s (inst1 C (tinl k a))) kC).
  { rewrite !subst_inst1 in Tc |- *. cbn [subst] in Tc |- *. unfold redTm. splits2.
    - eapply reds_step; [apply r_casel | apply reds_refl].
    - exact (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr (ty_inl _ _ _ _ _ Hk HiB Ta)).
    - exact Tc.
    - exact (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Ta). }
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_sum_beta_inr2 G A B C l r b k kC : sumsort k -> elimok k kC -> VTy2 G A k -> VTy2 G B k ->
  VTy2 (evar (tsum k A B) k :: G) C kC ->
  VTm2 (evar A k :: G) l (subst (sinlI k) C) kC -> VTm2 (evar B k :: G) r (subst (sinrI k) C) kC -> VTm2 G b B k ->
  VTmEq2 G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC.
Proof.
  intros Hk Hok VA VB VC Vl Vr Vb.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vr Vb) as Vrb. rewrite sum_inst_inr2 in Vrb.
  vstart2. destruct (Vrb D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl0.
  destruct (sum_case_typing2 _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl Vr Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vl0) as (Tb & _).
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  pose proof (LRl_escTm2 _ _ _ _ _ _ X0 h0) as Tc.
  assert (red : redTm D (subst s (tcase k kC A B C l r (tinr k b))) (subst s (inst1 r b))
                  (subst s (inst1 C (tinr k b))) kC).
  { rewrite !subst_inst1 in Tc |- *. cbn [subst] in Tc |- *. unfold redTm. splits2.
    - eapply reds_step; [apply r_caser | apply reds_refl].
    - exact (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr (ty_inr _ _ _ _ _ Hk HiA Tb)).
    - exact Tc.
    - exact (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Tb). }
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** ** Helpers for [case] *)

Lemma sum_reds_case2 ph k kC A B C l r e e' : reds ph e e' ->
  reds ph (tcase k kC A B C l r e) (tcase k kC A B C l r e').
Proof. induction 1; [constructor | econstructor; [apply r_case; eassumption | assumption]]. Qed.

Lemma sum_ne_case2 k kC A B C l r w : neutral phe w -> neutral phe (tcase k kC A B C l r w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; auto.
Qed.

(** Substituting equal terms into a type gives equal types (through a [λ] in
    the universe). *)
Lemma sum_inst_cong2 D X k Ch kC e e' : haspred D Pe -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k -> tyeq D (inst1 Ch e) (inst1 Ch e') kC.
Proof.
  intros Hp HiX HiC Hee He He'.
  pose proof (isty_wf _ _ _ HiC) as Hw1.
  pose proof (isty_code_e _ _ _ (hp_var _ _ _ _ Hp) HiC) as TC.
  pose proof (ty_lam _ _ _ _ _ _ HiX TC) as Tlam.
  pose proof (isty_sort2 _ kC Hw1) as HS.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Tlam) Hee HS) as E1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He') as B2.
  apply tyeq_decode. exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ E1 B2)).
Qed.

Lemma sum_sub_inl2 s k C : subst s (subst (sinlI k) C) = subst (scons (tinl k (s 0)) (shift2 s)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_sub_inr2 s k C : subst s (subst (sinrI k) C) = subst (scons (tinr k (s 0)) (shift2 s)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_sub_inl'2 a s k C : subst (scons a s) (subst (sinlI k) C) = inst1 (subst (ups s) C) (tinl k a).
Proof. rewrite sum_sub_inl2. rewrite subst_scons2. reflexivity. Qed.

Lemma sum_sub_inr'2 a s k C : subst (scons a s) (subst (sinrI k) C) = inst1 (subst (ups s) C) (tinr k a).
Proof. rewrite sum_sub_inr2. rewrite subst_scons2. reflexivity. Qed.

(** ** The semantic core of [case], at a single context *)

Lemma sum_case_core2 D k kC Ah Bh Ch lh rh eh A'h B'h C'h l'h r'h e'h P0 PA PB :
  sumsort k -> elimok k kC -> wf D -> haspred D Pe -> rel k ->
  isty D Ah k -> isty D Bh k -> isty (evar (tsum k Ah Bh) k :: D) Ch kC ->
  typ (evar Ah k :: D) lh (subst (sinlI k) Ch) kC -> typ (evar Bh k :: D) rh (subst (sinrI k) Ch) kC ->
  typ D eh (tsum k Ah Bh) k ->
  isty D A'h k -> isty D B'h k -> isty (evar (tsum k A'h B'h) k :: D) C'h kC ->
  typ (evar A'h k :: D) l'h (subst (sinlI k) C'h) kC -> typ (evar B'h k :: D) r'h (subst (sinrI k) C'h) kC ->
  typ D e'h (tsum k A'h B'h) k ->
  tyeq D Ah A'h k -> tyeq D Bh B'h k -> tyeq (evar (tsum k Ah Bh) k :: D) Ch C'h kC ->
  tmeq (evar Ah k :: D) lh l'h (subst (sinlI k) Ch) kC -> tmeq (evar Bh k :: D) rh r'h (subst (sinrI k) Ch) kC ->
  tmeq D eh e'h (tsum k Ah Bh) k ->
  tyeq D (tsum k Ah Bh) (tsum k A'h B'h) k -> tyeq D (inst1 Ch eh) (inst1 C'h e'h) kC ->
  LRl2 (rank kC) D (inst1 Ch eh) kC P0 ->
  LRl2 (rank k) D Ah k PA -> LRl2 (rank k) D Bh k PB ->
  LRl2 (rank k) D (tsum k Ah Bh) k (sumPack2 D (tsum k Ah Bh) k PA k PB Ah Bh) ->
  pTmEq (sumPack2 D (tsum k Ah Bh) k PA k PB Ah Bh) eh e'h ->
  (forall w, pTmEq (sumPack2 D (tsum k Ah Bh) k PA k PB Ah Bh) eh w -> pEq P0 (inst1 Ch w)) ->
  (forall a a', pTmEq PA a a' -> exists Q, LRl2 (rank kC) D (inst1 Ch (tinl k a)) kC Q /\
     pTmEq Q (inst1 lh a) (inst1 l'h a')) ->
  (forall b b', pTmEq PB b b' -> exists Q, LRl2 (rank kC) D (inst1 Ch (tinr k b)) kC Q /\
     pTmEq Q (inst1 rh b) (inst1 r'h b')) ->
  codeNf2 (evar (tsum k Ah Bh) k :: D) Ch C'h kC ->
  (exists vl, nfE (evar Ah k :: D) lh (subst (sinlI k) Ch) kC vl /\ nfE (evar Ah k :: D) l'h (subst (sinlI k) Ch) kC vl) ->
  (exists vr, nfE (evar Bh k :: D) rh (subst (sinrI k) Ch) kC vr /\ nfE (evar Bh k :: D) r'h (subst (sinrI k) Ch) kC vr) ->
  pTmEq P0 (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC A'h B'h C'h l'h r'h e'h).
Proof.
  intros Hk Hok Hw Hp Hrk HiA HiB HiC Tl Tr Te HiA' HiB' HiC' Tl' Tr' Te' HAA HBB HCC Hll Hrr Hee HX HT
    X0 XA XB XS Hs HCf Hl Hr HnC Hnl Hnr.
  set (SP := sumPack2 D (tsum k Ah Bh) k PA k PB Ah Bh) in *.
  pose proof (LRl_antired2 _ _ _ _ _ X0) as AR. pose proof (LRl_antired2 _ _ _ _ _ XS) as ARS.
  pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr' Te') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (eq_refl' _ _ _ _ Tl) as Rl. pose proof (eq_refl' _ _ _ _ Tr) as Rr.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tl') as Rl'. pose proof (eq_refl' _ _ _ _ Tr') as Rr'.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XS))) as HiX.
  pose proof (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code_e _ _ _ Hp HiA') (isty_code_e _ _ _ Hp HiB'))) as HiX'.
  pose proof Hs as Hs'. unfold SP in Hs'. cbn in Hs'. destruct Hs' as (_ & _ & _ & Hrel).
  destruct (Hrel Hrk) as [wt [wu (red12 & red2 & Hc)]].
  pose proof red12 as (R1 & _ & Twt & Eew). pose proof red2 as (R2 & _ & Twu & Eew').
  pose proof (eq_conv _ _ _ _ _ _ Eew' HX) as Eew''.
  pose proof (ty_conv _ _ _ _ _ Twu HX) as Twu'.
  pose proof (sum_inst_cong2 _ _ _ _ _ _ _ Hp HiX HiC Eew Te Twt) as SI1.
  pose proof (sum_inst_cong2 _ _ _ _ _ _ _ Hp HiX' HiC' Eew'' Te' Twu') as SI2.
  pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
  destruct Hc as [[a [a' (-> & -> & Haa)]] | [[b [b' (-> & -> & Hbb)]] | [Nt Nu]]].
  - destruct (elem_at2 _ _ _ _ _ _ _ XA Haa) as (ta & ta' & _ & ha & _).
    assert (hS : pTm SP (tinl k a)).
    { unfold SP. cbn. split; [exact Twt|]. intros _. exists (tinl k a).
      split; [apply redTm_refl2; exact Twt | left; exists a; split; [reflexivity | exact ha]]. }
    pose proof (proj2 (ARS _ _ red12 hS)) as Hew.
    destruct (Hl a a' Haa) as [Q (YQ & HQ)].
    pose proof (LRl_conv2 _ _ _ _ _ _ _ X0 YQ (HCf _ Hew)) as PQ.
    pose proof (PE_tmeq22 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (inst1 lh a) (inst1 Ch eh) kC).
    { unfold redTm. splits2.
      - eapply reds_trans; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr ta) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 l'h a') (inst1 Ch eh) kC).
    { unfold redTm. splits2.
      - eapply reds_trans; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - exact TR.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ ta' HAA)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
  - destruct (elem_at2 _ _ _ _ _ _ _ XB Hbb) as (tb & tb' & _ & hb & _).
    assert (hS : pTm SP (tinr k b)).
    { unfold SP. cbn. split; [exact Twt|]. intros _. exists (tinr k b).
      split; [apply redTm_refl2; exact Twt | right; left; exists b; split; [reflexivity | exact hb]]. }
    pose proof (proj2 (ARS _ _ red12 hS)) as Hew.
    destruct (Hr b b' Hbb) as [Q (YQ & HQ)].
    pose proof (LRl_conv2 _ _ _ _ _ _ _ X0 YQ (HCf _ Hew)) as PQ.
    pose proof (PE_tmeq22 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (inst1 rh b) (inst1 Ch eh) kC).
    { unfold redTm. splits2.
      - eapply reds_trans; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr tb) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 r'h b') (inst1 Ch eh) kC).
    { unfold redTm. splits2.
      - eapply reds_trans; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - exact TR.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ tb' HBB)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
  - destruct Nu as [Nu Hnn].
    pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Twt) (tyeq_sym _ _ _ _ SI1)) as Tcw.
    pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr' Twu')
                  (tyeq_sym _ _ _ _ HTw)) as Tcw'.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eew) (eq_trans _ _ _ _ _ _ Hee Eew')) as Eww.
    pose proof (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok HAA HBB HCC Hll Hrr Eww)
                  (tyeq_sym _ _ _ _ SI1)) as Ecc.
    assert (Hnf : rel kC -> neNf2 D (tcase k kC Ah Bh Ch lh rh wt) (tcase k kC A'h B'h C'h l'h r'h wu) (inst1 Ch eh)).
    { intros HkC. destruct Hnn as (vn & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2).
      destruct HnC as (vC & HC1 & HC2). destruct Hnl as (vl & Hl1 & Hl2). destruct Hnr as (vr & Hr1 & Hr2).
      pose proof (wf_var _ _ _ Hw HiA') as HwA'. pose proof (wf_var _ _ _ Hw HiB') as HwB'.
      pose proof (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HiX' (tyeq_sym _ _ _ _ HX)) as HC2'.
      pose proof (nfE_ctx _ _ _ _ _ _ _ _ Hp Hl2 HiA' (tyeq_sym _ _ _ _ HAA)) as Hl2'.
      pose proof (nfE_ctx _ _ _ _ _ _ _ _ Hp Hr2 HiB' (tyeq_sym _ _ _ _ HBB)) as Hr2'.
      pose proof (tyeq_ctx_conv _ _ _ _ _ _ _ (sinl_tyeq _ _ _ _ _ _ _ Hp Hk HiA HiB HCC) HiA' (tyeq_sym _ _ _ _ HAA)) as EL.
      pose proof (tyeq_ctx_conv _ _ _ _ _ _ _ (sinr_tyeq _ _ _ _ _ _ _ Hp Hk HiA HiB HCC) HiB' (tyeq_sym _ _ _ _ HBB)) as ER.
      pose proof (nfE_conv _ _ _ _ _ _ Hl2' (hp_var _ _ _ _ Hp) EL) as Hl2''.
      pose proof (nfE_conv _ _ _ _ _ _ Hr2' (hp_var _ _ _ _ Hp) ER) as Hr2''.
      exists (tcase k kC tstar tstar vC vl vr vn), (inst1 Ch wt), kC, (inst1 C'h wu), kC. splits2.
      - eapply nfneE_case; eassumption.
      - exact HkC.
      - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact SI1.
      - eapply nfneE_case; [exact Hv2 | exact Hkn2 | exact (tyeqc_trans _ _ _ _ Hc2 (tyeqc_rel _ _ _ _ Hrk HX)) | exact Twu'
                            | exact Hk | exact Hok | exact HC2' | exact Hl2'' | exact Hr2''].
      - exact HkC.
      - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact HTw. }
    pose proof (refl_ne2 _ _ _ _ _ _ _ X0 Tcw Tcw' (sum_ne_case2 _ _ _ _ _ _ _ _ Nt) (sum_ne_case2 _ _ _ _ _ _ _ _ Nu) Ecc Hnf) as Hn.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 Hn) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC Ah Bh Ch lh rh wt) (inst1 Ch eh) kC).
    { unfold redTm. splits2; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R1) | exact TL | exact Tcw |].
      exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (tcase k kC A'h B'h C'h l'h r'h wu) (inst1 Ch eh) kC).
    { unfold redTm. splits2; [exact (sum_reds_case2 _ _ _ _ _ _ _ _ _ _ R2) | exact TR | exact Tcw' |].
      exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
               (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym2 _ _ _ _ _ _ _ X0 H2))).
Qed.

(** ** The motive at the injected variable *)

Lemma sum_sinl_eq2 G A B k C C' kC : sumsort k -> VTy2 G A k -> VTy2 G B k ->
  VTyEq2 (evar (tsum k A B) k :: G) C C' kC ->
  VTyEq2 (evar A k :: G) (subst (sinlI k) C) (subst (sinlI k) C') kC.
Proof.
  intros Hk VA VB VC.
  pose proof (f_inl2 (evar A k :: G) (wk A) (wk B) (tvar 0) k Hk (f_isty_wk2 _ _ _ _ _ VB)
                (f_var2 _ _ _ _ (look_here _ _ _))) as Vi.
  pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  vstart2. repeat rewrite sum_sub_inl2.
  assert (V0 : VSubEq2 D (shift2 s) (shift2 s') G) by (destruct V as [V0 _]; exact V0).
  destruct (Vi D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E, H. rewrite !subst_wk12 in X, E.
  destruct (VX D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V0)) as [P' (X' & _)].
  pose proof (VSubEq_ext2 D (shift2 s) (shift2 s') G (tsum k A B) k _ _ P P' V0 X X' E H) as V'.
  exact (VC D _ _ Hw Hp V').
Qed.

Lemma sum_sinr_eq2 G A B k C C' kC : sumsort k -> VTy2 G A k -> VTy2 G B k ->
  VTyEq2 (evar (tsum k A B) k :: G) C C' kC ->
  VTyEq2 (evar B k :: G) (subst (sinrI k) C) (subst (sinrI k) C') kC.
Proof.
  intros Hk VA VB VC.
  pose proof (f_inr2 (evar B k :: G) (wk A) (wk B) (tvar 0) k Hk (f_isty_wk2 _ _ _ _ _ VA)
                (f_var2 _ _ _ _ (look_here _ _ _))) as Vi.
  pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  vstart2. repeat rewrite sum_sub_inr2.
  assert (V0 : VSubEq2 D (shift2 s) (shift2 s') G) by (destruct V as [V0 _]; exact V0).
  destruct (Vi D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E, H. rewrite !subst_wk12 in X, E.
  destruct (VX D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V0)) as [P' (X' & _)].
  pose proof (VSubEq_ext2 D (shift2 s) (shift2 s') G (tsum k A B) k _ _ P P' V0 X X' E H) as V'.
  exact (VC D _ _ Hw Hp V').
Qed.

(** ** case *)

Lemma f_cong_case2 G A A' B B' C C' l l' r r' e e' k kC : sumsort k -> elimok k kC ->
  VTyEq2 G A A' k -> VTyEq2 G B B' k -> VTyEq2 (evar (tsum k A B) k :: G) C C' kC ->
  VTmEq2 (evar A k :: G) l l' (subst (sinlI k) C) kC -> VTmEq2 (evar B k :: G) r r' (subst (sinrI k) C) kC ->
  VTmEq2 G e e' (tsum k A B) k ->
  VTmEq2 G (tcase k kC A B C l r e) (tcase k kC A' B' C' l' r' e') (inst1 C e) kC.
Proof.
  intros Hk Hok VAe VBe VCe Vl Vr Ve.
  pose proof (VTyEq_VTy2 _ _ _ _ VAe) as VA. pose proof (VTyEq_VTy2 _ _ _ _ VBe) as VB.
  pose proof (VTyEq_VTy2 _ _ _ _ VCe) as VC. pose proof (sum_VTy2 _ _ _ _ Hk VA VB) as VX.
  pose proof (VTmEq_refl_l2 _ _ _ _ _ Vl) as Vl1. pose proof (VTmEq_refl_l2 _ _ _ _ _ Vr) as Vr1.
  pose proof (VTmEq_refl_r2 _ _ _ _ _ Vl) as Vl2. pose proof (VTmEq_refl_r2 _ _ _ _ _ Vr) as Vr2.
  pose proof (sum_sinl_eq2 _ _ _ _ _ _ _ Hk VA VB VCe) as VCl.
  pose proof (sum_sinr_eq2 _ _ _ _ _ _ _ Hk VA VB VCe) as VCr.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VC (VTmEq_refl_l2 _ _ _ _ _ Ve)) as VCt.
  vstart2.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl0. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr0.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  destruct (sum_case_typing2 _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl1 Vr1 Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw Hp V) as (Te & Te' & Hee). cbn [subst] in Te, Te', Hee.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp V) as [PA1 (_ & _ & _ & _ & HiA' & HAA)].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VBe Hw Hp V) as [PB1 (_ & _ & _ & _ & HiB' & HBB)].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp Vr0) as [PA2 (_ & _ & _ & _ & _ & HA's)].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VBe Hw Hp Vr0) as [PB2 (_ & _ & _ & _ & _ & HB's)].
  pose proof (tyeq_decode _ _ _ _ (cong_sum _ _ _ _ _ _ Hk (tyeq_code_e _ _ _ _ Hp HAA) (tyeq_code_e _ _ _ _ Hp HBB))) as HX.
  pose proof (tyeq_decode _ _ _ _ (cong_sum _ _ _ _ _ _ Hk (tyeq_code_e _ _ _ _ Hp HA's) (tyeq_code_e _ _ _ _ Hp HB's))) as HXs.
  pose proof (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code_e _ _ _ Hp HiA') (isty_code_e _ _ _ Hp HiB'))) as HiX'.
  destruct (VX D s s' Hw Hp V) as [PX (XX & EX)].
  destruct (VX D s' s' Hw Hp Vr0) as [PX' (XX' & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XX))) as HiX. cbn [subst] in HiX.
  (* typing of the right-hand side *)
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp Vr0 HiX' HXs) as Wc'.
  destruct (ext_ok2 D _ _ Hw Hp HiX') as [Hw4 Hp4].
  destruct ((VTyEq_VTy_r2 _ _ _ _ VCe) _ _ _ Hw4 Hp4 Wc') as [PC' (XC' & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XC'))) as HiC'.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr0 HiA' HA's) as W1'.
  destruct (ext_ok2 D _ _ Hw Hp HiA') as [Hw5 Hp5].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vl2 Hw5 Hp5 W1') as (Tl0 & _).
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCl Hw5 Hp5 W1') as [_ (_ & _ & _ & _ & _ & EqL)].
  pose proof (ty_conv _ _ _ _ _ Tl0 EqL) as Tl'. rewrite subst_sinl in Tl'.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VB Hw Hp Vr0 HiB' HB's) as W2'.
  destruct (ext_ok2 D _ _ Hw Hp HiB') as [Hw6 Hp6].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vr2 Hw6 Hp6 W2') as (Tr0 & _).
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCr Hw6 Hp6 W2') as [_ (_ & _ & _ & _ & _ & EqR)].
  pose proof (ty_conv _ _ _ _ _ Tr0 EqR) as Tr'. rewrite subst_sinr in Tr'.
  pose proof (ty_conv _ _ _ _ _ Te' HX) as Te''.
  (* the congruence premises at the substitution *)
  destruct (ext_ok2 D _ _ Hw Hp HiX) as [Hw0 Hp0].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VX Hw Hp V HiX (tyeq_refl _ _ _ HiX)) as W0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCe Hw0 Hp0 W0) as [_ (_ & _ & _ & _ & _ & HCC)].
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vl Hw1 Hp1 W1) as (_ & _ & Hll). rewrite subst_sinl in Hll.
  destruct (ext_ok2 D _ _ Hw Hp HiB) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VB Hw Hp V HiB (tyeq_refl _ _ _ HiB)) as W2.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vr Hw2 Hp2 W2) as (_ & _ & Hrr). rewrite subst_sinr in Hrr.
  (* the motive at the two scrutinees *)
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) XX) as HeX.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XX XX' EX HeX) as Ve'.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCe Hw Hp Ve') as [_ (_ & _ & _ & _ & _ & HT)].
  rewrite !subst_scons2 in HT.
  pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr' Te'')
                (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok HAA HBB HCC Hll Hrr Hee) as Ecc.
  destruct (rel_dec2 kC) as [HrC|HrC].
  2: { exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ HrC X0 TL TR Ecc). }
  assert (Hrk : rel k) by (destruct k; [exact I | destruct kC; cbn in Hok, HrC; contradiction | contradiction]).
  destruct (sum_pack_at2 _ _ _ _ _ _ Hk VA VB Hw Hp Vl0) as [PA [PB (XA & XB & XS)]].
  destruct (Ve D s s' Hw Hp V) as [Pe0 (Xe & _ & He)]. cbn [subst] in Xe.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xe XS He) as Hs.
  apply (sum_case_core2 D k kC _ _ _ _ _ _ _ _ _ _ _ _ P0 PA PB Hk Hok Hw Hp Hrk HiA HiB HiC Tl Tr Te
           HiA' HiB' HiC' Tl' Tr' Te'' HAA HBB HCC Hll Hrr Hee HX HT X0 XA XB XS Hs).
  - intros w Hw'.
    pose proof (VSubEq_ext2 D s s G (tsum k A B) k _ _ _ _ Vl0 XS XS (LRl_tyrefl2 _ _ _ _ _ XS) Hw') as Vw.
    destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons2 in XP, EP.
    exact (pEq_irr2 _ _ _ _ _ _ _ XP X0 EP).
  - intros a a' Haa.
    destruct (VA D s s' Hw Hp V) as [PA2' (XA2 & EA2)]. destruct (VA D s' s' Hw Hp Vr0) as [PA3 (XA3 & _)].
    pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XA XA2 Haa) as Haa2.
    pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA2 XA3 EA2 Haa2) as V'.
    destruct (Vl D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inl'2 in YQ. rewrite !subst_scons2 in HQ. exists Q. split; assumption.
  - intros b b' Hbb.
    destruct (VB D s s' Hw Hp V) as [PB2' (XB2 & EB2)]. destruct (VB D s' s' Hw Hp Vr0) as [PB3 (XB3 & _)].
    pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XB XB2 Hbb) as Hbb2.
    pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XB2 XB3 EB2 Hbb2) as V'.
    destruct (Vr D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inr'2 in YQ. rewrite !subst_scons2 in HQ. exists Q. split; assumption.
  - destruct (VCe _ _ _ Hw0 Hp0 W0) as [PC [QC (XC & _ & EC)]]. exact (LRl_code_eq2 _ _ _ _ _ XC _ EC).
  - destruct (Vl _ _ _ Hw1 Hp1 W1) as [Q (YQ & _ & HQ)]. destruct (LRl_esc_eq2 _ _ _ _ _ YQ _ _ HQ) as (v & H1 & H2).
    rewrite subst_sinl in H1, H2. exists v. split; assumption.
  - destruct (Vr _ _ _ Hw2 Hp2 W2) as [Q (YQ & _ & HQ)]. destruct (LRl_esc_eq2 _ _ _ _ _ YQ _ _ HQ) as (v & H1 & H2).
    rewrite subst_sinr in H1, H2. exists v. split; assumption.
Qed.

Lemma f_case2 G A B C l r e k kC : sumsort k -> elimok k kC -> VTy2 G A k -> VTy2 G B k ->
  VTy2 (evar (tsum k A B) k :: G) C kC ->
  VTm2 (evar A k :: G) l (subst (sinlI k) C) kC -> VTm2 (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTm2 G e (tsum k A B) k -> VTm2 G (tcase k kC A B C l r e) (inst1 C e) kC.
Proof.
  intros Hk Hok VA VB VC Vl Vr Ve.
  exact (f_cong_case2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB)
           (f_tyeq_refl2 _ _ _ VC) Vl Vr Ve).
Qed.
