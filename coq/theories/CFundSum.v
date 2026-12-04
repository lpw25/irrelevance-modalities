(** * Phase c, fundamental lemma: sums. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFundMain MLReProps MLReWk MComplete NNfE NNfERen
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti
  CInv CValid CFund0.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Generic helpers *)

Lemma sum_notP k : sumsort k -> notP k.
Proof. destruct k; cbn; auto. Qed.

Lemma sum_notP_usort k : notP (usort k).
Proof. destruct k; cbn; auto. Qed.

Lemma sum_isty_c D k A B : sumsort k -> haspred D Pc -> wf D -> isty D A k -> isty D B k -> isty D (tsum k A B) k.
Proof.
  intros Hk Hp Hw HA HB. apply (c_isty _ _ _ Hp Hw). apply decode.
  exact (ty_sumform _ _ _ _ Hk (c_code _ _ _ HA) (c_code _ _ _ HB)).
Qed.

Lemma sum_tyeq_c D k A A' B B' : sumsort k -> haspred D Pc -> wf D -> tyeq D A A' k -> tyeq D B B' k ->
  tyeq D (tsum k A B) (tsum k A' B') k.
Proof.
  intros Hk Hp Hw EA EB. apply (c_tyeq _ _ _ _ Hp Hw). apply tyeq_decode.
  exact (cong_sum _ _ _ _ _ _ Hk (c_tyeq_code _ _ _ _ EA) (c_tyeq_code _ _ _ _ EB)).
Qed.

(** Context conversion at the head. *)
Lemma sum_ctx_w D F F' kF : wf D -> isty D F' kF -> tyeq D F' F kF -> wrenc (evar F' kF :: D) (upr (fun n => n)) (evar F kF :: D).
Proof. intros Hw HF E. apply wrenc_ext; [exact (wrenc_id _ Hw) | exact HF | rewrite ren_id; exact E]. Qed.

Lemma sum_ctx_isty D F F' kF X kX : wf D -> isty D F' kF -> tyeq D F' F kF -> isty (evar F kF :: D) X kX ->
  isty (evar F' kF :: D) X kX.
Proof. intros Hw HF E H. pose proof (renc_isty _ _ _ _ _ H (sum_ctx_w _ _ _ _ Hw HF E)) as H'. rewrite ren_upr_id' in H'. exact H'. Qed.

Lemma sum_ctx_typ D F F' kF t X kX : wf D -> isty D F' kF -> tyeq D F' F kF -> typ (evar F kF :: D) t X kX ->
  typ (evar F' kF :: D) t X kX.
Proof. intros Hw HF E H. pose proof (renc_typ _ _ _ _ _ _ H (sum_ctx_w _ _ _ _ Hw HF E)) as H'. rewrite !ren_upr_id' in H'. exact H'. Qed.

Lemma sum_ctx_tyeq D F F' kF X Y kX : wf D -> isty D F' kF -> tyeq D F' F kF -> tyeq (evar F kF :: D) X Y kX ->
  tyeq (evar F' kF :: D) X Y kX.
Proof. intros Hw HF E H. pose proof (renc_tyeq _ _ _ _ _ _ H (sum_ctx_w _ _ _ _ Hw HF E)) as H'. rewrite !ren_upr_id' in H'. exact H'. Qed.

Lemma sum_ctx_tmeq D F F' kF t u X kX : wf D -> isty D F' kF -> tyeq D F' F kF -> tmeq (evar F kF :: D) t u X kX ->
  tmeq (evar F' kF :: D) t u X kX.
Proof. intros Hw HF E H. pose proof (renc_tmeq _ _ _ _ _ _ _ H (sum_ctx_w _ _ _ _ Hw HF E)) as H'. rewrite !ren_upr_id' in H'. exact H'. Qed.

Lemma sum_inst_inlC k C a : inst1 (subst (sinlI k) C) a = inst1 C (tinl k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_inst_inrC k C a : inst1 (subst (sinrI k) C) a = inst1 C (tinr k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sum_sub_inlC a s k C : subst (scons a s) (subst (sinlI k) C) = inst1 (subst (ups s) C) (tinl k a).
Proof.
  unfold inst1. rewrite !subst_subst. apply subst_ext. intros [|n]; cbn; [reflexivity|].
  unfold wk. rewrite subst_ren. symmetry. apply subst_var_id. reflexivity.
Qed.

Lemma sum_sub_inrC a s k C : subst (scons a s) (subst (sinrI k) C) = inst1 (subst (ups s) C) (tinr k a).
Proof.
  unfold inst1. rewrite !subst_subst. apply subst_ext. intros [|n]; cbn; [reflexivity|].
  unfold wk. rewrite subst_ren. symmetry. apply subst_var_id. reflexivity.
Qed.

Lemma sum_reds_caseC ph k kC A B C l r e e' : reds ph e e' ->
  reds ph (tcase k kC A B C l r e) (tcase k kC A B C l r e').
Proof. induction 1; [constructor | econstructor; [apply r_case; eassumption | assumption]]. Qed.

Lemma sum_neC_case k kC A B C l r w : neutral phc w -> neutral phc (tcase k kC A B C l r w).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct w; cbn in *; tauto] | cbn; tauto]. Qed.

(** The sum pack at a world. *)
Lemma sum_LRC D k A B PA PB : sumsort k -> LRC D A k PA -> LRC D B k PB ->
  LRC D (tsum k A B) k (sumPackC D (tsum k A B) k PA k PB A B).
Proof.
  intros Hk XA XB. destruct (LRC_wf _ _ _ _ XA) as (Hw & Hp & HA). destruct (LRC_wf _ _ _ _ XB) as (_ & _ & HB).
  apply LRCsum; try assumption;
    first [exact (sum_notP _ Hk) | apply redTy_refl; exact (sum_isty_c _ _ _ _ Hk Hp Hw HA HB) | apply kle_refl].
Qed.

(** ** Injections *)

Lemma f_cong_inlC G A B a a' k : sumsort k -> isty G B k -> VTmEqC G a a' A k ->
  VTmEqC G (tinl k a) (tinl k a') (tsum k A B) k.
Proof.
  intros Hk HB Va. vstartC. cbn [subst].
  destruct (Va Hn D s s' Hw Hp V) as [PA (XA & EA & Haa)].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HB V) as [HiB EB].
  destruct (packability _ _ _ Hp HiB) as [PB XB].
  pose proof (LRC_pEq _ _ _ _ _ XA EA) as EA'.
  pose proof (sum_LRC _ _ _ _ _ _ Hk XA XB) as XS.
  exists (sumPackC D (tsum k (subst s A) (subst s B)) k PA k PB (subst s A) (subst s B)).
  split; [exact XS|]. split.
  - apply (LRC_pEq_complete _ _ _ _ XS). exact (sum_tyeq_c _ _ _ _ _ _ Hk Hp Hw EA' EB).
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Haa) as ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Haa) as ta'.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XA Haa) as taa.
    cbn. splits.
    + exact (ty_inl _ _ _ _ _ Hk HiB ta).
    + exact (ty_inl _ _ _ _ _ Hk HiB ta').
    + exact (cong_inl _ _ _ _ _ _ Hk HiB taa).
    + exists (tinl k (subst s a)), (tinl k (subst s' a')). splits.
      * apply redTmC_refl. exact (ty_inl _ _ _ _ _ Hk HiB ta).
      * apply redTmC_refl. exact (ty_inl _ _ _ _ _ Hk HiB ta').
      * left. exists (subst s a), (subst s' a'). splits; [reflexivity | reflexivity | exact Haa].
Qed.

Lemma f_inlC G A B a k : sumsort k -> isty G B k -> VTmC G a A k -> VTmC G (tinl k a) (tsum k A B) k.
Proof. apply f_cong_inlC. Qed.

Lemma f_cong_inrC G A B b b' k : sumsort k -> isty G A k -> VTmEqC G b b' B k ->
  VTmEqC G (tinr k b) (tinr k b') (tsum k A B) k.
Proof.
  intros Hk HA Vb. vstartC. cbn [subst].
  destruct (Vb Hn D s s' Hw Hp V) as [PB (XB & EB & Hbb)].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EA].
  destruct (packability _ _ _ Hp HiA) as [PA XA].
  pose proof (LRC_pEq _ _ _ _ _ XB EB) as EB'.
  pose proof (sum_LRC _ _ _ _ _ _ Hk XA XB) as XS.
  exists (sumPackC D (tsum k (subst s A) (subst s B)) k PA k PB (subst s A) (subst s B)).
  split; [exact XS|]. split.
  - apply (LRC_pEq_complete _ _ _ _ XS). exact (sum_tyeq_c _ _ _ _ _ _ Hk Hp Hw EA EB').
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XB Hbb) as tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XB Hbb) as tb'.
    pose proof (LRC_pTmEq _ _ _ _ _ _ XB Hbb) as tbb.
    cbn. splits.
    + exact (ty_inr _ _ _ _ _ Hk HiA tb).
    + exact (ty_inr _ _ _ _ _ Hk HiA tb').
    + exact (cong_inr _ _ _ _ _ _ Hk HiA tbb).
    + exists (tinr k (subst s b)), (tinr k (subst s' b')). splits.
      * apply redTmC_refl. exact (ty_inr _ _ _ _ _ Hk HiA tb).
      * apply redTmC_refl. exact (ty_inr _ _ _ _ _ Hk HiA tb').
      * right; left. exists (subst s b), (subst s' b'). splits; [reflexivity | reflexivity | exact Hbb].
Qed.

Lemma f_inrC G A B b k : sumsort k -> isty G A k -> VTmC G b B k -> VTmC G (tinr k b) (tsum k A B) k.
Proof. apply f_cong_inrC. Qed.

(** ** The sum code *)

Lemma sum_U_inv D k P : wf D -> haspred D Pc -> LRC D (tsort k) (usort k) P -> PackEq P (uPackC D (tsort k) (usort k) k).
Proof.
  intros Hw Hp X. apply (inv_UC _ _ _ _ X); [apply sum_notP_usort|]. apply redTy_refl. apply isty_sort. exact Hw.
Qed.

Lemma f_cong_sumC G A A' B B' k : sumsort k -> VTmEqC G A A' (tsort k) (usort k) -> VTmEqC G B B' (tsort k) (usort k) ->
  VTmEqC G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Proof.
  intros Hk VA VB. vstartC. cbn [subst].
  destruct (VA Hn D s s' Hw Hp V) as [P (X & E & HA)]. cbn [subst] in X, E, HA.
  destruct (VB Hn D s s' Hw Hp V) as [Q (Y & _ & HB)]. cbn [subst] in Y, HB.
  exists P. split; [exact X|]. split; [exact E|].
  pose proof (sum_U_inv _ _ _ Hw Hp X) as PU. pose proof (sum_U_inv _ _ _ Hw Hp Y) as QU.
  apply (PE_tmeq2 _ _ _ _ PU). apply (PE_tmeq1 _ _ _ _ PU) in HA. apply (PE_tmeq1 _ _ _ _ QU) in HB.
  cbn in HA, HB |- *. destruct HA as (tA & tA' & eA & nA). destruct HB as (tB & tB' & eB & nB).
  pose proof (ty_sumform _ _ _ _ Hk tA tB) as T1. pose proof (ty_sumform _ _ _ _ Hk tA' tB') as T2.
  splits; [exact T1 | exact T2 | exact (cong_sum _ _ _ _ _ _ Hk eA eB) |].
  intros E0 r w. destruct (nA E0 r w) as (vA & nA1 & nA2). destruct (nB E0 r w) as (vB & nB1 & nB2).
  cbn [ren] in *. pose proof (wren_wf _ _ _ w) as HwE.
  pose proof (ren_typ _ _ _ _ _ _ T1 w) as T1E. pose proof (ren_typ _ _ _ _ _ _ T2 w) as T2E. cbn [ren] in T1E, T2E.
  assert (RU : redTy E0 (tsort k) (tsort k) (usort k)) by (apply redTy_refl; apply isty_sort; exact HwE).
  exists (tsum k vA vB). split.
  - eapply nfC_code; [apply sum_notP_usort | exact RU | apply redTmC_refl; exact T1E |].
    apply nfcC_sum; [exact Hk | apply kle_refl | exact nA1 | exact nB1].
  - eapply nfC_code; [apply sum_notP_usort | exact RU | apply redTmC_refl; exact T2E |].
    apply nfcC_sum; [exact Hk | apply kle_refl | exact nA2 | exact nB2].
Qed.

Lemma f_sumformC G A B k : sumsort k -> VTmC G A (tsort k) (usort k) -> VTmC G B (tsort k) (usort k) ->
  VTmC G (tsum k A B) (tsort k) (usort k).
Proof. apply f_cong_sumC. Qed.

(** ** Neutral [case] *)

Lemma sum_out_case D n vn k kC A B C l r vC vl vr :
    sumsort k -> elimok k kC -> neOut D n vn (tsum k A B) k -> typ D n (tsum k A B) k ->
    isty (evar (tsum k A B) k :: D) C kC ->
    nfE (erestr Pe :: evar (tsum k A B) k :: D) C (tsort kC) (usort kC) vC ->
    nfC (evar A k :: D) l (subst (sinlI k) C) kC vl -> nfC (evar B k :: D) r (subst (sinrI k) C) kC vr ->
    neOut D (tcase k kC A B C l r n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC.
  Proof.
    intros Hk Hok H Tn HC HnC Hl Hr. destruct H as (T & kn & Hn & Hs & E).
    pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) (sum_notP _ Hk)) as Hkn.
    exists (inst1 C n), kC. split; [|split; [apply samecls_refl|]].
    - exact (nfneC_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Hkn E Tn Hk Hok HnC Hl Hr).
    - apply (tyeqk_of _ _ _ kC kC (samecls_refl _)). apply tyeq_refl. exact (isty_subst _ _ _ _ _ _ HC Tn).
  Qed.

Section NeCase.
  Variables (D : ctx) (Hp : haspred D Pc) (Hw : wf D).

  Lemma sum_neK2_case k kC Ah Bh Ch lh rh A'h B'h C'h l'h r'h n m Tg :
    sumsort k -> elimok k kC ->
    typ D n (tsum k Ah Bh) k -> typ D m (tsum k Ah Bh) k -> tyeq D (tsum k Ah Bh) (tsum k A'h B'h) k ->
    isty D (tsum k A'h B'h) k ->
    isty (evar (tsum k Ah Bh) k :: D) Ch kC -> isty (evar (tsum k A'h B'h) k :: D) C'h kC ->
    tyeq D (inst1 Ch n) Tg kC -> tyeq D (inst1 C'h m) Tg kC ->
    neNfC2 D n m (tsum k Ah Bh) k ->
    (forall E r, wren E r D -> exists vC,
       nfE (erestr Pe :: evar (tsum k (ren r Ah) (ren r Bh)) k :: E) (ren (upr r) Ch) (tsort kC) (usort kC) vC /\
       nfE (erestr Pe :: evar (tsum k (ren r A'h) (ren r B'h)) k :: E) (ren (upr r) C'h) (tsort kC) (usort kC) vC) ->
    (forall E r, wren E r D -> exists vl,
       nfC (evar (ren r Ah) k :: E) (ren (upr r) lh) (subst (sinlI k) (ren (upr r) Ch)) kC vl /\
       nfC (evar (ren r A'h) k :: E) (ren (upr r) l'h) (subst (sinlI k) (ren (upr r) C'h)) kC vl) ->
    (forall E r, wren E r D -> exists vr,
       nfC (evar (ren r Bh) k :: E) (ren (upr r) rh) (subst (sinrI k) (ren (upr r) Ch)) kC vr /\
       nfC (evar (ren r B'h) k :: E) (ren (upr r) r'h) (subst (sinrI k) (ren (upr r) C'h)) kC vr) ->
    neNfC2 D (tcase k kC Ah Bh Ch lh rh n) (tcase k kC A'h B'h C'h l'h r'h m) Tg kC.
  Proof.
    intros Hk Hok Tn Tm HX HiX' HiC HiC' ET ET' Hnm HnC Hnl Hnr E r w.
    pose proof (wren_haspred _ _ _ _ w Hp) as HpE. pose proof (wren_wf _ _ _ w) as HwE.
    destruct (neNfC20_out _ _ _ _ _ (Hnm E r w)) as (vn & Ho & Ho').
    destruct (HnC E r w) as (vC & nC & nC'). destruct (Hnl E r w) as (vl & nl & nl').
    destruct (Hnr E r w) as (vr & nr & nr').
    pose proof (ren_tyeq _ _ _ _ _ _ HX w) as HXE. cbn [ren] in HXE.
    cbn [ren] in Ho, Ho'. pose proof (neOut_conv _ _ _ _ _ _ Ho' HXE) as Ho''.
    pose proof (ren_typ _ _ _ _ _ _ Tn w) as TnE. pose proof (ren_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Tm HX) w) as TmE.
    cbn [ren] in TnE, TmE.
    pose proof (ren_isty _ _ _ _ _ (proj1 (c_tyeq_isty _ _ _ _ Hp HX)) w) as HiXE.
    pose proof (ren_isty _ _ _ _ _ HiX' w) as HiXE'.
    pose proof (ren_isty _ _ _ _ _ HiC (wren_up_isty _ _ _ _ _ HiXE w)) as HiCE.
    pose proof (ren_isty _ _ _ _ _ HiC' (wren_up_isty _ _ _ _ _ HiXE' w)) as HiCE'.
    pose proof (ren_tyeq _ _ _ _ _ _ ET w) as ETE. pose proof (ren_tyeq _ _ _ _ _ _ ET' w) as ETE'.
    rewrite ren_inst1 in ETE, ETE'.
    cbn [ren]. eapply neOut_20.
    - apply (neOut_conv _ _ _ _ _ _ (sum_out_case E _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok Ho TnE HiCE nC nl nr) ETE).
    - apply (neOut_conv _ _ _ _ _ _ (sum_out_case E _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok Ho'' TmE HiCE' nC' nl' nr') ETE').
  Qed.
End NeCase.

(** ** The semantic core of [case], at a single world *)

Lemma sum_case_core D k kC Ah Bh Ch lh rh eh A'h B'h C'h l'h r'h e'h P0 PA PB :
  sumsort k -> elimok k kC -> wf D -> haspred D Pc ->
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
  (forall E r, wren E r D -> exists vC,
     nfE (erestr Pe :: evar (tsum k (ren r Ah) (ren r Bh)) k :: E) (ren (upr r) Ch) (tsort kC) (usort kC) vC /\
     nfE (erestr Pe :: evar (tsum k (ren r A'h) (ren r B'h)) k :: E) (ren (upr r) C'h) (tsort kC) (usort kC) vC) ->
  (forall E r, wren E r D -> exists vl,
     nfC (evar (ren r Ah) k :: E) (ren (upr r) lh) (subst (sinlI k) (ren (upr r) Ch)) kC vl /\
     nfC (evar (ren r A'h) k :: E) (ren (upr r) l'h) (subst (sinlI k) (ren (upr r) C'h)) kC vl) ->
  (forall E r, wren E r D -> exists vr,
     nfC (evar (ren r Bh) k :: E) (ren (upr r) rh) (subst (sinrI k) (ren (upr r) Ch)) kC vr /\
     nfC (evar (ren r B'h) k :: E) (ren (upr r) r'h) (subst (sinrI k) (ren (upr r) C'h)) kC vr) ->
  LRC D (inst1 Ch eh) kC P0 -> LRC D Ah k PA -> LRC D Bh k PB ->
  pTmEq (sumPackC D (tsum k Ah Bh) k PA k PB Ah Bh) eh e'h ->
  (forall a a', pTmEq PA a a' -> exists Q, LRC D (inst1 Ch (tinl k a)) kC Q /\
     pTmEq Q (inst1 lh a) (inst1 l'h a')) ->
  (forall b b', pTmEq PB b b' -> exists Q, LRC D (inst1 Ch (tinr k b)) kC Q /\
     pTmEq Q (inst1 rh b) (inst1 r'h b')) ->
  pTmEq P0 (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC A'h B'h C'h l'h r'h e'h).
Proof.
  intros Hk Hok Hw Hp HiA HiB HiC Tl Tr Te HiA' HiB' HiC' Tl' Tr' Te' HAA HBB HCC Hll Hrr Hee HX HT
    HnC Hnl Hnr X0 XA XB Hs Hl Hr.
  pose proof (LRC_anti _ _ _ _ X0) as AR.
  pose proof (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Te) as TL.
  pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr' Te') (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (eq_refl' _ _ _ _ Tl) as Rl. pose proof (eq_refl' _ _ _ _ Tr) as Rr.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tl') as Rl'. pose proof (eq_refl' _ _ _ _ Tr') as Rr'.
  pose proof (sum_isty_c _ _ _ _ Hk Hp Hw HiA' HiB') as HiX'.
  cbn in Hs. destruct Hs as (_ & _ & _ & wt & wu & red1 & red2 & Hc).
  pose proof red1 as (R1 & _ & Twt & Eew). pose proof red2 as (R2 & _ & Twu & Eew').
  pose proof (eq_conv _ _ _ _ _ _ Eew' HX) as Eew''.
  pose proof (ty_conv _ _ _ _ _ Twu HX) as Twu'.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ RC (e_tmeq _ _ _ _ _ Eew)) as SI1.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ RC' (e_tmeq _ _ _ _ _ Eew'')) as SI2.
  pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
  destruct Hc as [[a [a' (-> & -> & Haa)]] | [[b [b' (-> & -> & Hbb)]] | (Nt & Nu & Hnwt)]].
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XA Haa) as ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XA Haa) as ta'.
    destruct (Hl a a' Haa) as [Q (YQ & HQ)].
    pose proof (LRC_conv _ _ _ _ _ _ X0 YQ (LRC_pEq_complete _ _ _ _ X0 _ SI1)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ HQ0) as [h1 h2].
    assert (redL : redTmC D (tcase k kC Ah Bh Ch lh rh eh) (inst1 lh a) (inst1 Ch eh) kC).
    { split; [|split; [exact TL | split; [exact (LRC_pTm _ _ _ _ _ X0 h1)|]]].
      - eapply reds_trans; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr ta) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTmC D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 l'h a') (inst1 Ch eh) kC).
    { split; [|split; [exact TR | split; [exact (LRC_pTm _ _ _ _ _ X0 h2)|]]].
      - eapply reds_trans; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_casel | apply reds_refl]].
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ ta' HAA)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 H1 (LRC_tmtrans _ _ _ _ _ _ _ X0 HQ0 (LRC_tmsym _ _ _ _ _ _ X0 H2))).
  - pose proof (LRC_pTmEq_l _ _ _ _ _ _ XB Hbb) as tb. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XB Hbb) as tb'.
    destruct (Hr b b' Hbb) as [Q (YQ & HQ)].
    pose proof (LRC_conv _ _ _ _ _ _ X0 YQ (LRC_pEq_complete _ _ _ _ X0 _ SI1)) as PQ.
    pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ0.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ HQ0) as [h1 h2].
    assert (redL : redTmC D (tcase k kC Ah Bh Ch lh rh eh) (inst1 rh b) (inst1 Ch eh) kC).
    { split; [|split; [exact TL | split; [exact (LRC_pTm _ _ _ _ _ X0 h1)|]]].
      - eapply reds_trans; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R1) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - eapply eq_trans; [exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew)|].
        exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr tb) (tyeq_sym _ _ _ _ SI1)). }
    assert (redR : redTmC D (tcase k kC A'h B'h C'h l'h r'h e'h) (inst1 r'h b') (inst1 Ch eh) kC).
    { split; [|split; [exact TR | split; [exact (LRC_pTm _ _ _ _ _ X0 h2)|]]].
      - eapply reds_trans; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R2) | eapply reds_step; [apply r_caser | apply reds_refl]].
      - eapply eq_trans.
        + exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
                   (tyeq_sym _ _ _ _ HT)).
        + exact (eq_conv _ _ _ _ _ _ (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr'
                   (ty_conv _ _ _ _ _ tb' HBB)) (tyeq_sym _ _ _ _ HTw)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 H1 (LRC_tmtrans _ _ _ _ _ _ _ X0 HQ0 (LRC_tmsym _ _ _ _ _ _ X0 H2))).
  - pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Twt) (tyeq_sym _ _ _ _ SI1)) as Tcw.
    pose proof (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk Hok HiA' HiB' HiC' Tl' Tr' Twu')
                  (tyeq_sym _ _ _ _ HTw)) as Tcw'.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eew) (eq_trans _ _ _ _ _ _ Hee Eew')) as Eww.
    pose proof (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok HAA HBB HCC Hll Hrr Eww)
                  (tyeq_sym _ _ _ _ SI1)) as Ecc.
    assert (Hne : neNfC2 D (tcase k kC Ah Bh Ch lh rh wt) (tcase k kC A'h B'h C'h l'h r'h wu) (inst1 Ch eh) kC).
    { eapply (sum_neK2_case _ Hp); try eassumption.
      - exact (tyeq_sym _ _ _ _ SI1).
      - exact (tyeq_sym _ _ _ _ HTw). }
    pose proof (LRC_reflect_eq _ _ _ _ X0 _ _ Tcw Tcw' (sum_neC_case _ _ _ _ _ _ _ _ Nt) (sum_neC_case _ _ _ _ _ _ _ _ Nu) Ecc Hne) as Hn.
    destruct (LRC_pTmEq_pTm _ _ _ _ X0 _ _ Hn) as [h1 h2].
    assert (redL : redTmC D (tcase k kC Ah Bh Ch lh rh eh) (tcase k kC Ah Bh Ch lh rh wt) (inst1 Ch eh) kC).
    { split; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R1) | split; [exact TL | split; [exact Tcw|]]].
      exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA RB RC Rl Rr Eew). }
    assert (redR : redTmC D (tcase k kC A'h B'h C'h l'h r'h e'h) (tcase k kC A'h B'h C'h l'h r'h wu) (inst1 Ch eh) kC).
    { split; [exact (sum_reds_caseC _ _ _ _ _ _ _ _ _ _ R2) | split; [exact TR | split; [exact Tcw'|]]].
      exact (eq_conv _ _ _ _ _ _ (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok RA' RB' RC' Rl' Rr' Eew'')
               (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as H1. pose proof (proj2 (AR _ _ redR h2)) as H2.
    exact (LRC_tmtrans _ _ _ _ _ _ _ X0 H1 (LRC_tmtrans _ _ _ _ _ _ _ X0 Hn (LRC_tmsym _ _ _ _ _ _ X0 H2))).
Qed.

(** ** Normal-form data for the motive and the branches *)

Lemma sum_motive_nf D k kC X Y X' Y' C C' : wf D -> haspred D Pc -> sumsort k ->
  isty D (tsum k X Y) k -> isty D (tsum k X' Y') k -> tyeq D (tsum k X Y) (tsum k X' Y') k ->
  tyeq (evar (tsum k X Y) k :: D) C C' kC ->
  forall E r, wren E r D -> exists vC,
    nfE (erestr Pe :: evar (tsum k (ren r X) (ren r Y)) k :: E) (ren (upr r) C) (tsort kC) (usort kC) vC /\
    nfE (erestr Pe :: evar (tsum k (ren r X') (ren r Y')) k :: E) (ren (upr r) C') (tsort kC) (usort kC) vC.
Proof.
  intros Hw Hp Hk HiX HiX' HX HC E r w. pose proof (wren_wf _ _ _ w) as HwE.
  pose proof (ren_isty _ _ _ _ _ HiX w) as HiXE. pose proof (ren_isty _ _ _ _ _ HiX' w) as HiXE'.
  pose proof (ren_tyeq _ _ _ _ _ _ HC (wren_up_isty _ _ _ _ _ HiXE w)) as HCE.
  destruct (complete_e _ _ _ _ _ (hp_here _ _) (c_tyeq_code _ _ _ _ HCE)) as (vC & n1 & n2).
  exists vC. split; [exact n1|].
  pose proof (tyeq_sym _ _ _ _ (ren_tyeq _ _ _ _ _ _ HX w)) as HXE.
  pose proof (wrenc_restr Pe _ _ _ (sum_ctx_w _ _ _ _ HwE HiXE' HXE)) as wc.
  assert (Hw2 : wf (erestr Pe :: evar (ren r (tsum k X' Y')) k :: E)) by (apply wf_restr; apply wf_var; assumption).
  pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) n2 (hp_here _ _) wc (tyeq_refl _ _ _ (isty_sort _ _ Hw2))) as n3.
  rewrite !ren_upr_id' in n3. exact n3.
Qed.

Lemma sum_branch_nf D k kC F F' T T' t t' PL : wf D -> haspred D Pc ->
  isty D F k -> isty D F' k -> tyeq D F F' k -> tyeq (evar F k :: D) T T' kC ->
  LRC (evar F k :: D) T kC PL -> pTmEq PL t t' ->
  forall E r, wren E r D -> exists v,
    nfC (evar (ren r F) k :: E) (ren (upr r) t) (ren (upr r) T) kC v /\
    nfC (evar (ren r F') k :: E) (ren (upr r) t') (ren (upr r) T') kC v.
Proof.
  intros Hw Hp HiF HiF' EF ET XL HL E r w. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  pose proof (ren_isty _ _ _ _ _ HiF w) as HiFE. pose proof (ren_isty _ _ _ _ _ HiF' w) as HiFE'.
  pose proof (wren_up_isty _ _ _ _ _ HiFE w) as w1.
  destruct (LRC_wk _ _ _ _ XL _ _ w1) as [P1 [XL1 (_ & _ & W3)]].
  destruct (LRC_esc_eq _ _ _ _ XL1 _ _ (W3 _ _ HL)) as (v & n1 & n2).
  exists v. split; [exact n1|].
  pose proof (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EF) w) as EFE.
  pose proof (nfC_ctx _ _ _ _ _ _ _ _ n2 HpE HiFE' EFE) as n3.
  apply (nfC_conv _ _ _ _ _ _ n3 (hp_var _ _ _ _ HpE)).
  exact (sum_ctx_tyeq _ _ _ _ _ _ _ HwE HiFE' EFE (ren_tyeq _ _ _ _ _ _ ET w1)).
Qed.

(** ** [case] *)

Lemma f_cong_caseC G A A' B B' C C' l l' r r' e e' k kC : sumsort k -> elimok k kC ->
  tyeq G A A' k -> tyeq G B B' k -> tyeq (evar (tsum k A B) k :: G) C C' kC ->
  tmeq (evar A k :: G) l l' (subst (sinlI k) C) kC -> tmeq (evar B k :: G) r r' (subst (sinrI k) C) kC ->
  VTmEqC (evar A k :: G) l l' (subst (sinlI k) C) kC -> VTmEqC (evar B k :: G) r r' (subst (sinrI k) C) kC ->
  VTmEqC G e e' (tsum k A B) k ->
  VTmEqC G (tcase k kC A B C l r e) (tcase k kC A' B' C' l' r' e') (inst1 C e) kC.
Proof.
  intros Hk Hok EA EB EC Hl0 Hr0 Vl Vr Ve.
  pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Hl0))) as HA.
  pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Hr0))) as HB.
  pose proof (proj2 (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ EC))) as HXG.
  vstartC. rewrite !subst_inst1. cbn [subst].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HiA EAs].
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HB V) as [HiB EBs].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EA'. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA')) as HiA'.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EB V) as EB'. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EB')) as HiB'.
  pose proof (sum_tyeq_c _ _ _ _ _ _ Hk Hp Hw EA' EB') as HX.
  pose proof (sum_isty_c _ _ _ _ Hk Hp Hw HiA HiB) as HiX.
  pose proof (sum_isty_c _ _ _ _ Hk Hp Hw HiA' HiB') as HiX'.
  (* the motive *)
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as Hw0.
  pose proof (hp_var (subst s (tsum k A B)) k _ _ Hp) as Hp0.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ EC W0) as HCC. cbn [subst] in HCC.
  pose proof (subst_tyeq_c _ _ _ Hw0 Hp0 _ _ _ _ (tyeq_l _ _ _ _ EC) W0) as HCC1. cbn [subst] in HCC1.
  destruct (c_tyeq_isty _ _ _ _ Hp0 HCC) as [HiC HiC'0].
  pose proof (sum_ctx_isty _ _ _ _ _ _ Hw HiX' (tyeq_sym _ _ _ _ HX) HiC'0) as HiC'.
  (* the branches *)
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W1. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  destruct (Vl (notPe_var' _ _ _ Hn) _ _ _ Hw1 (hp_var _ _ _ _ Hp) W1) as [PL (XL & _ & HL)].
  rewrite subst_sinl in XL.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XL HL) as Tl. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XL HL) as Tl0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XL HL) as Hll.
  pose proof (sinl_tyeq_c _ Hp _ _ _ _ _ _ Hk HiA HiB HCC) as EqL.
  pose proof (sum_ctx_typ _ _ _ _ _ _ _ Hw HiA' (tyeq_sym _ _ _ _ EA') (ty_conv _ _ _ _ _ Tl0 EqL)) as Tl'.
  pose proof (VSubEqC_up _ _ _ _ _ _ HB Hw Hp V) as W2. pose proof (wf_extC _ _ _ _ _ _ HB Hw Hp V) as Hw2.
  destruct (Vr (notPe_var' _ _ _ Hn) _ _ _ Hw2 (hp_var _ _ _ _ Hp) W2) as [PR (XR & _ & HR)].
  rewrite subst_sinr in XR.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XR HR) as Tr. pose proof (LRC_pTmEq_r _ _ _ _ _ _ XR HR) as Tr0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ XR HR) as Hrr.
  pose proof (sinr_tyeq_c _ Hp _ _ _ _ _ _ Hk HiA HiB HCC) as EqR.
  pose proof (sum_ctx_typ _ _ _ _ _ _ _ Hw HiB' (tyeq_sym _ _ _ _ EB') (ty_conv _ _ _ _ _ Tr0 EqR)) as Tr'.
  (* the scrutinee *)
  destruct (Ve Hn D s s' Hw Hp V) as [Pe0 (Xe & _ & He)]. cbn [subst] in Xe.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xe He) as Te. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xe He) as Te0.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xe He) as Hee.
  pose proof (ty_conv _ _ _ _ _ Te0 HX) as Te'.
  destruct (VTmEqC_refl_l _ _ _ _ _ Ve Hn D s s' Hw Hp V) as [Pe1 (Xe1 & _ & He1)].
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xe1 He1) as Hee1.
  (* the pack of the result *)
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC (e_tmeq _ _ _ _ _ Hee)) as HT.
  pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ HCC1 (e_tmeq _ _ _ _ _ Hee1)) as HT1.
  destruct (packability _ _ _ Hp (isty_subst _ _ _ _ _ _ HiC Te)) as [P0 X0].
  exists P0. split; [exact X0|]. split; [exact (LRC_pEq_complete _ _ _ _ X0 _ HT1)|].
  destruct (inv_sumC _ _ _ _ Xe _ _ _ (sum_notP _ Hk) (redTy_refl _ _ _ HiX)) as [P1 [P2 (XA & XB & EPS)]].
  pose proof (PE_tmeq1 _ _ _ _ EPS He) as Hs.
  eapply (sum_case_core D k kC _ _ _ _ _ _ _ _ _ _ _ _ P0 P1 P2 Hk Hok Hw Hp HiA HiB HiC Tl Tr Te
            HiA' HiB' HiC' Tl' Tr' Te' EA' EB' HCC Hll Hrr Hee HX HT); try eassumption.
  - exact (sum_motive_nf _ _ _ _ _ _ _ _ _ Hw Hp Hk HiX HiX' HX HCC).
  - intros E0 r0 w0. destruct (sum_branch_nf _ _ _ _ _ _ _ _ _ _ Hw Hp HiA HiA' EA' EqL XL HL E0 r0 w0) as (v & n1 & n2).
    rewrite !ren_sinl in n1, n2. exists v. split; assumption.
  - intros E0 r0 w0. destruct (sum_branch_nf _ _ _ _ _ _ _ _ _ _ Hw Hp HiB HiB' EB' EqR XR HR E0 r0 w0) as (v & n1 & n2).
    rewrite !ren_sinr in n1, n2. exists v. split; assumption.
  - intros a a' Haa.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XA (LRC_pEq_complete _ _ _ _ XA _ EAs) Haa) as V'.
    destruct (Vl (notPe_var' _ _ _ Hn) D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inlC in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
  - intros b b' Hbb.
    pose proof (VSubEqC_ext _ _ _ _ _ _ _ _ _ V XB (LRC_pEq_complete _ _ _ _ XB _ EBs) Hbb) as V'.
    destruct (Vr (notPe_var' _ _ _ Hn) D _ _ Hw Hp V') as [Q (YQ & _ & HQ)].
    rewrite sum_sub_inrC in YQ. rewrite !subst_scons in HQ. exists Q. split; assumption.
Qed.

Lemma f_caseC G A B C l r e k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTmC (evar A k :: G) l (subst (sinlI k) C) kC -> VTmC (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTmC G e (tsum k A B) k -> VTmC G (tcase k kC A B C l r e) (inst1 C e) kC.
Proof.
  intros Hk Hok HA HB HC Tl Tr Vl Vr Ve.
  exact (f_cong_caseC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hk Hok (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB)
           (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tl) (eq_refl' _ _ _ _ Tr) Vl Vr Ve).
Qed.

(** ** β *)

(** The premises of [case] at a substitution. *)
Lemma sum_case_typing_c G A B C l r k kC D s s' : ~ haspred G Pe -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  VTmC (evar A k :: G) l (subst (sinlI k) C) kC -> VTmC (evar B k :: G) r (subst (sinrI k) C) kC ->
  wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D (subst s A) k /\ isty D (subst s B) k /\
  isty (evar (tsum k (subst s A) (subst s B)) k :: D) (subst (ups s) C) kC /\
  typ (evar (subst s A) k :: D) (subst (ups s) l) (subst (sinlI k) (subst (ups s) C)) kC /\
  typ (evar (subst s B) k :: D) (subst (ups s) r) (subst (sinrI k) (subst (ups s) C)) kC.
Proof.
  intros Hn HA HB HC Vl Vr Hw Hp V.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HXG.
  pose proof (VSubEqC_up _ _ _ _ _ _ HXG Hw Hp V) as W0. pose proof (wf_extC _ _ _ _ _ _ HXG Hw Hp V) as Hw0.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as W1. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (VSubEqC_up _ _ _ _ _ _ HB Hw Hp V) as W2. pose proof (wf_extC _ _ _ _ _ _ HB Hw Hp V) as Hw2.
  splits.
  - exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)).
  - exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HB V)).
  - exact (proj1 (subst_isty_c _ _ _ Hw0 (hp_var _ _ _ _ Hp) _ _ _ HC W0)).
  - pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vl (notPe_var' _ _ _ Hn) Hw1 (hp_var _ _ _ _ Hp) W1) as T.
    rewrite subst_sinl in T. exact T.
  - pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vr (notPe_var' _ _ _ Hn) Hw2 (hp_var _ _ _ _ Hp) W2) as T.
    rewrite subst_sinr in T. exact T.
Qed.

Lemma f_sum_beta_inlC G A B C l r a k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTmC (evar A k :: G) l (subst (sinlI k) C) kC -> VTmC (evar B k :: G) r (subst (sinrI k) C) kC -> VTmC G a A k ->
  VTmEqC G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC.
Proof.
  intros Hk Hok HA HB HC Tl0 Tr0 Vl Vr Va.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vl Va) as Vla. rewrite sum_inst_inlC in Vla.
  pose proof (f_caseC _ _ _ _ _ _ _ _ _ Hk Hok HA HB HC Tl0 Tr0 Vl Vr (f_inlC _ _ _ _ _ Hk HB Va)) as Vc.
  vstartC. destruct (Vla Hn D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  destruct (sum_case_typing_c _ _ _ _ _ _ _ _ _ _ _ Hn HA HB HC Vl Vr Hw Hp V) as (HiA & HiB & HiC & Tl & Tr).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vc Hn Hw Hp V) as Tc.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
  assert (red : redTmC D (subst s (tcase k kC A B C l r (tinl k a))) (subst s (inst1 l a))
                  (subst s (inst1 C (tinl k a))) kC).
  { split; [|split; [exact Tc | split; [exact (LRC_pTm _ _ _ _ _ X h)|]]].
    - rewrite subst_inst1. cbn [subst]. eapply reds_step; [apply r_casel | apply reds_refl].
    - rewrite !subst_inst1. cbn [subst].
      exact (sum_beta_inl _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Ta). }
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (proj2 (LRC_anti _ _ _ _ X _ _ red h)) H).
Qed.

Lemma f_sum_beta_inrC G A B C l r b k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  VTmC (evar A k :: G) l (subst (sinlI k) C) kC -> VTmC (evar B k :: G) r (subst (sinrI k) C) kC -> VTmC G b B k ->
  VTmEqC G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC.
Proof.
  intros Hk Hok HA HB HC Tl0 Tr0 Vl Vr Vb.
  pose proof (f_ty_substC _ _ _ _ _ _ _ Vr Vb) as Vrb. rewrite sum_inst_inrC in Vrb.
  pose proof (f_caseC _ _ _ _ _ _ _ _ _ Hk Hok HA HB HC Tl0 Tr0 Vl Vr (f_inrC _ _ _ _ _ Hk HA Vb)) as Vc.
  vstartC. destruct (Vrb Hn D s s' Hw Hp V) as [P (X & E & H)].
  exists P. split; [exact X|]. split; [exact E|].
  destruct (sum_case_typing_c _ _ _ _ _ _ _ _ _ _ _ Hn HA HB HC Vl Vr Hw Hp V) as (HiA & HiB & HiC & Tl & Tr).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hn Hw Hp V) as Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vc Hn Hw Hp V) as Tc.
  destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [h _].
  assert (red : redTmC D (subst s (tcase k kC A B C l r (tinr k b))) (subst s (inst1 r b))
                  (subst s (inst1 C (tinr k b))) kC).
  { split; [|split; [exact Tc | split; [exact (LRC_pTm _ _ _ _ _ X h)|]]].
    - rewrite subst_inst1. cbn [subst]. eapply reds_step; [apply r_caser | apply reds_refl].
    - rewrite !subst_inst1. cbn [subst].
      exact (sum_beta_inr _ _ _ _ _ _ _ _ _ Hk Hok HiA HiB HiC Tl Tr Tb). }
  exact (LRC_tmtrans _ _ _ _ _ _ _ X (proj2 (LRC_anti _ _ _ _ X _ _ red h)) H).
Qed.
