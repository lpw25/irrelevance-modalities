(** * Fundamental lemma, layer e: sums. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund5
  NFund6 NFund7.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** The sum type at a substitution *)

Lemma sum_VTy G A B k : sumsort k -> VTy G A k -> VTy G B k -> VTy G (tsum k A B) k.
Proof.
  intros Hk VA VB. apply (VTyEq_VTy _ _ (tsum k A B)).
  assert (Hn : notP k) by (destruct k; cbn in *; tauto).
  assert (HI : forall D s, wf D -> haspred D -> VSubEq D s s G -> isty D (tsum k (subst s A) (subst s B)) k)
    by (intros D s0 Hw Hp V; apply decode, ty_sumform; [exact Hk | apply isty_code; eapply VTy_isty; eassumption ..]).
  apply ty_intro; intros D s s' Hw Hp V; cbn [subst]; apply sum_ty_at; try assumption;
    try (apply HI; [exact Hw | exact Hp | first [exact (VSubEq_refl_l _ _ _ _ V) | exact (VSubEq_refl_r _ _ _ _ V)]]);
    idtac.
  all: eapply (VTy_at G); [apply f_tyeq_refl; eassumption | eassumption ..].
Qed.

Lemma sum_pack_at G A B k D s : sumsort k -> VTy G A k -> VTy G B k ->
  wf D -> haspred D -> VSubEq D s s G ->
  exists PA PB, LRl (rank k) D (subst s A) k PA /\ LRl (rank k) D (subst s B) k PB /\
    LRl (rank k) D (tsum k (subst s A) (subst s B)) k
        (sumPack D (tsum k (subst s A) (subst s B)) k PA k PB (subst s A) (subst s B)).
Proof.
  intros Hk VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. destruct (VB D s s Hw Hp V) as [PB (XB & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  pose proof (ty_sumform _ _ _ _ Hk (isty_code _ _ _ HiA) (isty_code _ _ _ HiB)) as TX.
  exists PA, PB. splits; try assumption.
  apply LRl_sum; try assumption; [apply redTy_refl, decode, TX | apply kle_refl].
Qed.

Lemma sum_inst_inl k C a : inst1 (subst (sinlI k) C) a = inst1 C (tinl k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_inst_inr k C a : inst1 (subst (sinrI k) C) a = inst1 C (tinr k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** ** Injections *)

Lemma f_cong_inl G A B a a' k : sumsort k -> VTy G B k -> VTmEq G a a' A k ->
  VTmEq G (tinl k a) (tinl k a') (tsum k A B) k.
Proof.
  intros Hk VB Va. pose proof (VTm_VTy _ _ _ _ _ Va) as VA. pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  vstart. cbn [subst].
  destruct (VX D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (sum_pack_at _ _ _ _ _ _ Hk VA VB Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [PA [PB (XA & XB & XS)]].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & ta' & taa & _ & _).
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  exists P0. splits; [exact X0 | exact E0 |]. apply (pTmEq_irr _ _ _ _ _ _ _ _ XS X0). cbn.
  splits.
  - exact (ty_inl _ _ _ _ _ Hk HiB ta).
  - exact (ty_inl _ _ _ _ _ Hk HiB ta').
  - exact (cong_inl _ _ _ _ _ _ Hk HiB taa).
  - intros _. exists (tinl k (subst s a)), (tinl k (subst s' a')). splits.
    + apply redTm_refl. exact (ty_inl _ _ _ _ _ Hk HiB ta).
    + apply redTm_refl. exact (ty_inl _ _ _ _ _ Hk HiB ta').
    + left. exists (subst s a), (subst s' a'). splits; [reflexivity | reflexivity | exact Haa].
Qed.

Lemma f_inl G A B a k : sumsort k -> VTy G B k -> VTm G a A k -> VTm G (tinl k a) (tsum k A B) k.
Proof. apply f_cong_inl. Qed.

Lemma f_cong_inr G A B b b' k : sumsort k -> VTy G A k -> VTmEq G b b' B k ->
  VTmEq G (tinr k b) (tinr k b') (tsum k A B) k.
Proof.
  intros Hk VA Vb. pose proof (VTm_VTy _ _ _ _ _ Vb) as VB. pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  vstart. cbn [subst].
  destruct (VX D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (sum_pack_at _ _ _ _ _ _ Hk VA VB Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [PA [PB (XA & XB & XS)]].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) XB) as Hbb.
  destruct (elem_at _ _ _ _ _ _ _ XB Hbb) as (tb & tb' & tbb & _ & _).
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  exists P0. splits; [exact X0 | exact E0 |]. apply (pTmEq_irr _ _ _ _ _ _ _ _ XS X0). cbn.
  splits.
  - exact (ty_inr _ _ _ _ _ Hk HiA tb).
  - exact (ty_inr _ _ _ _ _ Hk HiA tb').
  - exact (cong_inr _ _ _ _ _ _ Hk HiA tbb).
  - intros _. exists (tinr k (subst s b)), (tinr k (subst s' b')). splits.
    + apply redTm_refl. exact (ty_inr _ _ _ _ _ Hk HiA tb).
    + apply redTm_refl. exact (ty_inr _ _ _ _ _ Hk HiA tb').
    + right; left. exists (subst s b), (subst s' b'). splits; [reflexivity | reflexivity | exact Hbb].
Qed.

Lemma f_inr G A B b k : sumsort k -> VTy G A k -> VTm G b B k -> VTm G (tinr k b) (tsum k A B) k.
Proof. apply f_cong_inr. Qed.

(** ** Typing of the premises of [case] at a substitution *)

Lemma sum_case_typing G A B C l r k kC D s : sumsort k -> VTy G A k -> VTy G B k ->
  VTy (evar (tsum k A B) k :: G) C kC ->
  VTm (evar A k :: G) l (subst (sinlI k) C) kC -> VTm (evar B k :: G) r (subst (sinrI k) C) kC ->
  wf D -> haspred D -> VSubEq D s s G ->
  isty D (subst s A) k /\ isty D (subst s B) k /\
  isty (evar (tsum k (subst s A) (subst s B)) k :: D) (subst (ups s) C) kC /\
  typ (evar (subst s A) k :: D) (subst (ups s) l) (subst (sinlI k) (subst (ups s) C)) kC /\
  typ (evar (subst s B) k :: D) (subst (ups s) r) (subst (sinrI k) (subst (ups s) C)) kC.
Proof.
  intros Hk VA VB VC Vl Vr Hw Hp V. pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (VB D s s Hw Hp V) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  destruct (VX D s s Hw Hp V) as [PX (XX & _)]. cbn [subst] in XX.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XX))) as HiX.
  destruct (ext_ok D _ _ Hw Hp HiX) as [Hw0 Hp0]. destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  destruct (ext_ok D _ _ Hw Hp HiB) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VX Hw Hp V HiX (tyeq_refl _ _ _ HiX)) as W0.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VB Hw Hp V HiB (tyeq_refl _ _ _ HiB)) as W2.
  destruct (VC _ _ _ Hw0 Hp0 W0) as [PC (XC & _)].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vl Hw1 Hp1 W1) as (Tl & _). rewrite subst_sinl in Tl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vr Hw2 Hp2 W2) as (Tr & _). rewrite subst_sinr in Tr.
  splits; try assumption. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ XC))).
Qed.

(** ** β *)

Lemma f_sum_beta_inl G A B C l r a k kC : sumsort k -> VTy G A k -> VTy G B k ->
  VTy (evar (tsum k A B) k :: G) C kC ->
  VTm (evar A k :: G) l (subst (sinlI k) C) kC -> VTm (evar B k :: G) r (subst (sinrI k) C) kC -> VTm G a A k ->
  VTmEq G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC.
Proof.
  intros Hk VA VB VC Vl Vr Va.
  pose proof (f_ty_subst _ _ _ _ _ _ _ Vl Va) as Vla. rewrite sum_inst_inl in Vla.
  vstart. destruct (Vla D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl0.
  destruct (sum_case_typing _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl Vr Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl0) as (Ta & _).
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 H0) as [h0 _].
  pose proof (LRl_escTm _ _ _ _ _ _ X0 h0) as Tc.
  assert (red : redTm D (subst s (tcase k kC A B C l r (tinl k a))) (subst s (inst1 l a))
                  (subst s (inst1 C (tinl k a))) kC).
  { rewrite !subst_inst1 in Tc |- *. cbn [subst] in Tc |- *. unfold redTm. splits.
    - eapply reds_step; [apply r_casel | apply reds_refl].
    - exact (ty_case _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr (ty_inl _ _ _ _ _ Hk HiB Ta)).
    - exact Tc.
    - exact (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr Ta). }
  destruct (LRl_antired _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

Lemma f_sum_beta_inr G A B C l r b k kC : sumsort k -> VTy G A k -> VTy G B k ->
  VTy (evar (tsum k A B) k :: G) C kC ->
  VTm (evar A k :: G) l (subst (sinlI k) C) kC -> VTm (evar B k :: G) r (subst (sinrI k) C) kC -> VTm G b B k ->
  VTmEq G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC.
Proof.
  intros Hk VA VB VC Vl Vr Vb.
  pose proof (f_ty_subst _ _ _ _ _ _ _ Vr Vb) as Vrb. rewrite sum_inst_inr in Vrb.
  vstart. destruct (Vrb D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl0.
  destruct (sum_case_typing _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl Vr Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw Hp Vl0) as (Tb & _).
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 H0) as [h0 _].
  pose proof (LRl_escTm _ _ _ _ _ _ X0 h0) as Tc.
  assert (red : redTm D (subst s (tcase k kC A B C l r (tinr k b))) (subst s (inst1 r b))
                  (subst s (inst1 C (tinr k b))) kC).
  { rewrite !subst_inst1 in Tc |- *. cbn [subst] in Tc |- *. unfold redTm. splits.
    - eapply reds_step; [apply r_caser | apply reds_refl].
    - exact (ty_case _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr (ty_inr _ _ _ _ _ Hk HiA Tb)).
    - exact Tc.
    - exact (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr Tb). }
  destruct (LRl_antired _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** ** Helpers for [case] *)

Lemma sum_reds_case k kC A B C l r e e' : reds phc e e' ->
  reds phc (tcase k kC A B C l r e) (tcase k kC A B C l r e').
Proof. induction 1; [constructor | econstructor; [apply r_case; eassumption | assumption]]. Qed.

Lemma sum_ne_case k kC A B C l r w : neutral phc w -> neutral phc (tcase k kC A B C l r w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; auto.
Qed.

(** Substituting equal terms into a type gives equal types (through a [λ] in
    the universe). *)
Lemma sum_inst_cong D X k Ch kC e e' : haspred D -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k -> tyeq D (inst1 Ch e) (inst1 Ch e') kC.
Proof.
  intros Hp HiX HiC Hee He He'.
  pose proof (isty_wf _ _ _ HiC) as Hw1.
  pose proof (isty_code _ _ _ HiC) as TC.
  pose proof (ty_lam _ _ _ _ _ _ HiX TC) as Tlam.
  pose proof (isty_sort _ kC Hw1) as HS.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Tlam) Hee HS) as E1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He') as B2.
  apply tyeq_decode. exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ E1 B2)).
Qed.

Lemma sum_sub_inl s k C : subst s (subst (sinlI k) C) = subst (scons (tinl k (s 0)) (shift s)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_sub_inr s k C : subst s (subst (sinrI k) C) = subst (scons (tinr k (s 0)) (shift s)) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_sub_inl' a s k C : subst (scons a s) (subst (sinlI k) C) = inst1 (subst (ups s) C) (tinl k a).
Proof. rewrite sum_sub_inl. rewrite subst_scons. reflexivity. Qed.

Lemma sum_sub_inr' a s k C : subst (scons a s) (subst (sinrI k) C) = inst1 (subst (ups s) C) (tinr k a).
Proof. rewrite sum_sub_inr. rewrite subst_scons. reflexivity. Qed.

(** ** The semantic core of [case], at a single context *)

Lemma sum_case_core D k kC Ah Bh Ch lh rh eh A'h B'h C'h l'h r'h e'h P0 PA PB :
  sumsort k -> wf D -> haspred D -> rel k ->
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
  LRl (rank kC) D (inst1 Ch eh) kC P0 ->
  LRl (rank k) D Ah k PA -> LRl (rank k) D Bh k PB ->
  LRl (rank k) D (tsum k Ah Bh) k (sumPack D (tsum k Ah Bh) k PA k PB Ah Bh) ->
  pTmEq (sumPack D (tsum k Ah Bh) k PA k PB Ah Bh) eh e'h ->
  (forall w, pTmEq (sumPack D (tsum k Ah Bh) k PA k PB Ah Bh) eh w -> pEq P0 (inst1 Ch w)) ->
  (forall a a', pTmEq PA a a' -> exists Q, LRl (rank kC) D (inst1 Ch (tinl k a)) kC Q /\
     pTmEq Q (inst1 lh a) (inst1 l'h a')) ->
  (forall b b', pTmEq PB b b' -> exists Q, LRl (rank kC) D (inst1 Ch (tinr k b)) kC Q /\
     pTmEq Q (inst1 rh b) (inst1 r'h b')) ->
  pTmEq P0 (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC A'h B'h C'h l'h r'h e'h).
Proof.
  intros Hk Hw Hp Hrk HiA HiB HiC Tl Tr Te HiA' HiB' HiC' Tl' Tr' Te' HAA HBB HCC Hll Hrr Hee HX HT
    X0 XA XB XS Hs HCf Hl Hr.
  set (SP := sumPack D (tsum k Ah Bh) k PA k PB Ah Bh) in *.
  pose proof (LRl_antired _ _ _ _ _ X0) as AR. pose proof (LRl_antired _ _ _ _ _ XS) as ARS.
  pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk HiA' HiB' HiC' Tl' Tr' Te') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (eq_refl' _ _ _ _ Tl) as Rl. pose proof (eq_refl' _ _ _ _ Tr) as Rr.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tl') as Rl'. pose proof (eq_refl' _ _ _ _ Tr') as Rr'.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XS))) as HiX.
  pose proof (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code _ _ _ HiA') (isty_code _ _ _ HiB'))) as HiX'.
  pose proof Hs as Hs'. unfold SP in Hs'. cbn in Hs'. destruct Hs' as (_ & _ & _ & Hrel).
  destruct (Hrel Hrk) as [wt [wu (red1 & red2 & Hc)]].
  pose proof red1 as (R1 & _ & Twt & Eew). pose proof red2 as (R2 & _ & Twu & Eew').
  pose proof (eq_conv _ _ _ _ _ _ Eew' HX) as Eew''.
  pose proof (ty_conv _ _ _ _ _ Twu HX) as Twu'.
  pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX HiC Eew Te Twt) as SI1.
  pose proof (sum_inst_cong _ _ _ _ _ _ _ Hp HiX' HiC' Eew'' Te' Twu') as SI2.
  pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
  destruct Hc as [[a [a' (-> & -> & Haa)]] | [[b [b' (-> & -> & Hbb)]] | [Nt Nu]]].
  - destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & ta' & _ & ha & _).
    assert (hS : pTm SP (tinl k a)).
    { unfold SP. cbn. split; [exact Twt|]. intros _. exists (tinl k a).
      split; [apply redTm_refl; exact Twt | left; exists a; split; [reflexivity | exact ha]]. }
    pose proof (proj2 (ARS _ _ red1 hS)) as Hew.
    destruct (Hl a a' Haa) as [Q (YQ & HQ)].
    pose proof (LRl_conv _ _ _ _ _ _ _ X0 YQ (HCf _ Hew)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (inst1 lh a) (inst1 Ch eh) kC).
    { unfold redTm. splits.
      - eapply reds_trans; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - exact TL.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h1).
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr ta) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 l'h a') (inst1 Ch eh) kC).
    { unfold redTm. splits.
      - eapply reds_trans; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - exact TR.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h2).
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ ta' HAA)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
  - destruct (elem_at _ _ _ _ _ _ _ XB Hbb) as (tb & tb' & _ & hb & _).
    assert (hS : pTm SP (tinr k b)).
    { unfold SP. cbn. split; [exact Twt|]. intros _. exists (tinr k b).
      split; [apply redTm_refl; exact Twt | right; left; exists b; split; [reflexivity | exact hb]]. }
    pose proof (proj2 (ARS _ _ red1 hS)) as Hew.
    destruct (Hr b b' Hbb) as [Q (YQ & HQ)].
    pose proof (LRl_conv _ _ _ _ _ _ _ X0 YQ (HCf _ Hew)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ0) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (inst1 rh b) (inst1 Ch eh) kC).
    { unfold redTm. splits.
      - eapply reds_trans; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - exact TL.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h1).
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr tb) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 r'h b') (inst1 Ch eh) kC).
    { unfold redTm. splits.
      - eapply reds_trans; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - exact TR.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h2).
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ tb' HBB)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 HQ0 (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
  - pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr Twt) (tyeq_sym _ _ _ _ SI1)) as Tcw.
    pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk HiA' HiB' HiC' Tl' Tr' Twu')
                  (tyeq_sym _ _ _ _ HTw)) as Tcw'.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eew) (eq_trans _ _ _ _ _ _ Hee Eew')) as Eww.
    pose proof (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk HAA HBB HCC Hll Hrr Eww)
                  (tyeq_sym _ _ _ _ SI1)) as Ecc.
    pose proof (refl_ne _ _ _ _ _ _ _ X0 Tcw Tcw' (sum_ne_case _ _ _ _ _ _ _ _ Nt) (sum_ne_case _ _ _ _ _ _ _ _ Nu) Ecc) as Hn.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hn) as [h1 h2].
    assert (redL : redTm D (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC Ah Bh Ch lh rh wt) (inst1 Ch eh) kC).
    { unfold redTm. splits; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R1) | exact TL | exact Tcw |].
      exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA RB RC Rl Rr Eew). }
    assert (redR : redTm D (tcase k kC A'h B'h C'h l'h r'h e'h) (tcase k kC A'h B'h C'h l'h r'h wu) (inst1 Ch eh) kC).
    { unfold redTm. splits; [exact (sum_reds_case _ _ _ _ _ _ _ _ _ R2) | exact TR | exact Tcw' |].
      exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk RA' RB' RC' Rl' Rr' Eew'')
               (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
Qed.

(** ** The motive at the injected variable *)

Lemma sum_sinl_eq G A B k C C' kC : sumsort k -> VTy G A k -> VTy G B k ->
  VTyEq (evar (tsum k A B) k :: G) C C' kC ->
  VTyEq (evar A k :: G) (subst (sinlI k) C) (subst (sinlI k) C') kC.
Proof.
  intros Hk VA VB VC.
  pose proof (f_inl (evar A k :: G) (wk A) (wk B) (tvar 0) k Hk (f_isty_wk _ _ _ _ _ VB)
                (f_var _ _ _ _ (look_here _ _ _))) as Vi.
  pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  vstart. repeat rewrite sum_sub_inl.
  assert (V0 : VSubEq D (shift s) (shift s') G) by (destruct V as [V0 _]; exact V0).
  destruct (Vi D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E, H. rewrite !subst_wk1 in X, E.
  destruct (VX D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V0)) as [P' (X' & _)].
  pose proof (VSubEq_ext D (shift s) (shift s') G (tsum k A B) k _ _ P P' V0 X X' E H) as V'.
  exact (VC D _ _ Hw Hp V').
Qed.

Lemma sum_sinr_eq G A B k C C' kC : sumsort k -> VTy G A k -> VTy G B k ->
  VTyEq (evar (tsum k A B) k :: G) C C' kC ->
  VTyEq (evar B k :: G) (subst (sinrI k) C) (subst (sinrI k) C') kC.
Proof.
  intros Hk VA VB VC.
  pose proof (f_inr (evar B k :: G) (wk A) (wk B) (tvar 0) k Hk (f_isty_wk _ _ _ _ _ VA)
                (f_var _ _ _ _ (look_here _ _ _))) as Vi.
  pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  vstart. repeat rewrite sum_sub_inr.
  assert (V0 : VSubEq D (shift s) (shift s') G) by (destruct V as [V0 _]; exact V0).
  destruct (Vi D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E, H. rewrite !subst_wk1 in X, E.
  destruct (VX D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V0)) as [P' (X' & _)].
  pose proof (VSubEq_ext D (shift s) (shift s') G (tsum k A B) k _ _ P P' V0 X X' E H) as V'.
  exact (VC D _ _ Hw Hp V').
Qed.

(** ** case *)

Lemma f_cong_case G A A' B B' C C' l l' r r' e e' k kC : sumsort k ->
  VTyEq G A A' k -> VTyEq G B B' k -> VTyEq (evar (tsum k A B) k :: G) C C' kC ->
  VTmEq (evar A k :: G) l l' (subst (sinlI k) C) kC -> VTmEq (evar B k :: G) r r' (subst (sinrI k) C) kC ->
  VTmEq G e e' (tsum k A B) k ->
  VTmEq G (tcase k kC A B C l r e) (tcase k kC A' B' C' l' r' e') (inst1 C e) kC.
Proof.
  intros Hk VAe VBe VCe Vl Vr Ve.
  pose proof (VTyEq_VTy _ _ _ _ VAe) as VA. pose proof (VTyEq_VTy _ _ _ _ VBe) as VB.
  pose proof (VTyEq_VTy _ _ _ _ VCe) as VC. pose proof (sum_VTy _ _ _ _ Hk VA VB) as VX.
  pose proof (VTmEq_refl_l _ _ _ _ _ Vl) as Vl1. pose proof (VTmEq_refl_l _ _ _ _ _ Vr) as Vr1.
  pose proof (VTmEq_refl_r _ _ _ _ _ Vl) as Vl2. pose proof (VTmEq_refl_r _ _ _ _ _ Vr) as Vr2.
  pose proof (sum_sinl_eq _ _ _ _ _ _ _ Hk VA VB VCe) as VCl.
  pose proof (sum_sinr_eq _ _ _ _ _ _ _ Hk VA VB VCe) as VCr.
  pose proof (f_isty_subst _ _ _ _ _ _ VC (VTmEq_refl_l _ _ _ _ _ Ve)) as VCt.
  vstart.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl0. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr0.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  destruct (sum_case_typing _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Vl1 Vr1 Hw Hp Vl0) as (HiA & HiB & HiC & Tl & Tr).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp V) as (Te & Te' & Hee). cbn [subst] in Te, Te', Hee.
  destruct (VTyEq_at _ _ _ _ _ _ _ VAe Hw Hp V) as [PA1 (_ & _ & _ & _ & HiA' & HAA)].
  destruct (VTyEq_at _ _ _ _ _ _ _ VBe Hw Hp V) as [PB1 (_ & _ & _ & _ & HiB' & HBB)].
  destruct (VTyEq_at _ _ _ _ _ _ _ VAe Hw Hp Vr0) as [PA2 (_ & _ & _ & HiAs & _ & HA's)].
  destruct (VTyEq_at _ _ _ _ _ _ _ VBe Hw Hp Vr0) as [PB2 (_ & _ & _ & HiBs & _ & HB's)].
  pose proof (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code _ _ _ HiA') (isty_code _ _ _ HiB'))) as HiX'.
  pose proof (tyeq_sum _ _ _ _ _ _ HAA HBB (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code _ _ _ HiA) (isty_code _ _ _ HiB))) HiX') as HX.
  pose proof (tyeq_sum _ _ _ _ _ _ HA's HB's (decode _ _ _ (ty_sumform _ _ _ _ Hk (isty_code _ _ _ HiAs) (isty_code _ _ _ HiBs))) HiX') as HXs.
  destruct (VX D s s' Hw Hp V) as [PX (XX & EX)].
  destruct (VX D s' s' Hw Hp Vr0) as [PX' (XX' & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XX))) as HiX. cbn [subst] in HiX.
  (* typing of the right-hand side *)
  pose proof (VSubEq_up _ _ _ _ _ _ _ VX Hw Hp Vr0 HiX' HXs) as Wc'.
  destruct (ext_ok D _ _ Hw Hp HiX') as [Hw4 Hp4].
  destruct ((VTyEq_VTy_r _ _ _ _ VCe) _ _ _ Hw4 Hp4 Wc') as [PC' (XC' & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XC'))) as HiC'.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vr0 HiA' HA's) as W1'.
  destruct (ext_ok D _ _ Hw Hp HiA') as [Hw5 Hp5].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vl2 Hw5 Hp5 W1') as (Tl0 & _).
  destruct (VTyEq_at _ _ _ _ _ _ _ VCl Hw5 Hp5 W1') as [_ (_ & _ & _ & _ & _ & EqL)].
  pose proof (ty_conv _ _ _ _ _ Tl0 EqL) as Tl'. rewrite subst_sinl in Tl'.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VB Hw Hp Vr0 HiB' HB's) as W2'.
  destruct (ext_ok D _ _ Hw Hp HiB') as [Hw6 Hp6].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vr2 Hw6 Hp6 W2') as (Tr0 & _).
  destruct (VTyEq_at _ _ _ _ _ _ _ VCr Hw6 Hp6 W2') as [_ (_ & _ & _ & _ & _ & EqR)].
  pose proof (ty_conv _ _ _ _ _ Tr0 EqR) as Tr'. rewrite subst_sinr in Tr'.
  pose proof (ty_conv _ _ _ _ _ Te' HX) as Te''.
  (* the congruence premises at the substitution *)
  destruct (ext_ok D _ _ Hw Hp HiX) as [Hw0 Hp0].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VX Hw Hp V HiX (tyeq_refl _ _ _ HiX)) as W0.
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw0 Hp0 W0) as [_ (_ & _ & _ & _ & _ & HCC)].
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vl Hw1 Hp1 W1) as (_ & _ & Hll). rewrite subst_sinl in Hll.
  destruct (ext_ok D _ _ Hw Hp HiB) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VB Hw Hp V HiB (tyeq_refl _ _ _ HiB)) as W2.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vr Hw2 Hp2 W2) as (_ & _ & Hrr). rewrite subst_sinr in Hrr.
  (* the motive at the two scrutinees *)
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) XX) as HeX.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XX XX' EX HeX) as Ve'.
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw Hp Ve') as [_ (_ & _ & _ & _ & _ & HT)].
  rewrite !subst_scons in HT.
  pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk HiA HiB HiC Tl Tr Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk HiA' HiB' HiC' Tl' Tr' Te'')
                (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk HAA HBB HCC Hll Hrr Hee) as Ecc.
  destruct (rel_dec kC) as [HrC|HrC].
  2: { exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ HrC X0 TL TR Ecc). }
  assert (Hrk : rel k) by (destruct k; cbn in Hk |- *; tauto).
  destruct (sum_pack_at _ _ _ _ _ _ Hk VA VB Hw Hp Vl0) as [PA [PB (XA & XB & XS)]].
  destruct (Ve D s s' Hw Hp V) as [Pe0 (Xe & _ & He)]. cbn [subst] in Xe.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Xe XS He) as Hs.
  apply (sum_case_core D k kC _ _ _ _ _ _ _ _ _ _ _ _ P0 PA PB Hk Hw Hp Hrk HiA HiB HiC Tl Tr Te
           HiA' HiB' HiC' Tl' Tr' Te'' HAA HBB HCC Hll Hrr Hee HX HT X0 XA XB XS Hs).
  - intros w Hw'.
    pose proof (VSubEq_ext D s s G (tsum k A B) k _ _ _ _ Vl0 XS XS (LRl_tyrefl _ _ _ _ _ XS) Hw') as Vw.
    destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons in XP, EP.
    exact (pEq_irr _ _ _ _ _ _ _ XP X0 EP).
  - intros a a' Haa.
    destruct (VA D s s' Hw Hp V) as [PA2' (XA2 & EA2)]. destruct (VA D s' s' Hw Hp Vr0) as [PA3 (XA3 & _)].
    pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XA XA2 Haa) as Haa2.
    pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA2 XA3 EA2 Haa2) as V'.
    destruct (Vl D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inl' in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
  - intros b b' Hbb.
    destruct (VB D s s' Hw Hp V) as [PB2' (XB2 & EB2)]. destruct (VB D s' s' Hw Hp Vr0) as [PB3 (XB3 & _)].
    pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XB XB2 Hbb) as Hbb2.
    pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XB2 XB3 EB2 Hbb2) as V'.
    destruct (Vr D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inr' in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
Qed.

Lemma f_case G A B C l r e k kC : sumsort k -> VTy G A k -> VTy G B k ->
  VTy (evar (tsum k A B) k :: G) C kC ->
  VTm (evar A k :: G) l (subst (sinlI k) C) kC -> VTm (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTm G e (tsum k A B) k -> VTm G (tcase k kC A B C l r e) (inst1 C e) kC.
Proof.
  intros Hk VA VB VC Vl Vr Ve.
  exact (f_cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VB)
           (f_tyeq_refl _ _ _ VC) Vl Vr Ve).
Qed.

(* degho-done *)
