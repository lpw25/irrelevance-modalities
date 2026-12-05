(** * Fundamental lemma, layer e: [∀] introduction and elimination. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5
  MFund6 MFund7 MFund8.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** The [∀] pack, explicitly *)

Definition fallPF2 (D : ctx) (F : tm) (i : nat) (l : nat) : forall E r, wren E r D -> Pack :=
  fun E r _ => canonl2 l E (ren r F) (kG i).
Definition fallPG2 (D : ctx) (F Gc : tm) (i : nat) (kB : kind) (l : nat) :
  forall E r (w : wren E r D) a, pTm (ghostDom2 D F i (fallPF2 D F i l) E r w) a -> Pack :=
  fun E r w a _ => canonl2 l E (inst1 (ren (upr r) Gc) a) kB.
Definition fallPack2 (D : ctx) (i : nat) (kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i (fallPF2 D F i (rank (kpi (kG i) kB))))
                     (fallPG2 D F Gc i kB (rank (kpi (kG i) kB))) B (tfall i kB))
         (funTm D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i (fallPF2 D F i (rank (kpi (kG i) kB))))
                (fallPG2 D F Gc i kB (rank (kpi (kG i) kB))) (tinst kB) Gc kB True)
         (funTmEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i (fallPF2 D F i (rank (kpi (kG i) kB))))
                  (fallPG2 D F Gc i kB (rank (kpi (kG i) kB))) (tinst kB) Gc kB True).

Lemma Fall_LR_pack2 D i kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi (kG i) kB) ->
  isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB) -> isty D (tfall i kB F' Gc') (kpi (kG i) kB) ->
  tyeq D (tfall i kB F Gc) (tfall i kB F' Gc') (kpi (kG i) kB) ->
  (forall E r (w : wren E r D) P, LRl2 (rank (kG i)) E (ren r F) (kG i) P -> pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r F) (kG i) P) ->
  LRl2 (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) (fallPack2 D i kB F Gc) /\
  pEq (fallPack2 D i kB F Gc) (tfall i kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2 HFd.
  destruct (rank_pi2 (kG i) kB (kpi (kG i) kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (kpi (kG i) kB)) in *.
  pose (PF := fallPF2 D F i l).
  pose (PG := fallPG2 D F Gc i kB l).
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  unfold fallPack2. fold l. fold PF. fold PG.
  split.
  - apply (LRl_fall2 l D (tfall i kB F Gc) (kpi (kG i) kB) i kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w a h. cbn in h. destruct (HG E r w a a h h) as [Q (Y & _)]. exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb. cbn in ha, hb. destruct (HG E r w a b ha hb) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
    + intros E r w. destruct (HFd E r w) as [P X]. exact (proj1 (to_canonl2 l _ _ _ _ _ HrA X)).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. cbn. destruct (HFd E r w) as [P X].
      exact (PE_eq12 _ _ _ (proj2 (to_canonl2 l _ _ _ _ _ HrA X)) (HF E r w P X)).
    + intros E r w a h. cbn in h. destruct (HG'2 E r w a h) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.
Lemma f_tycong_fall2 G A A' B B' i k : VTyEq2 G A A' (kG i) -> VTyEq2 (evar A (kG i) :: G) B B' k ->
  VTyEq2 G (tfall i k A B) (tfall i k A' B') (kpi (kG i) k).
Proof. intros VA VB. apply f_tyeq_decode2, f_cong_fall2; apply VTyEq_code2; assumption. Qed.

Lemma VTy_fall2 G A B i k : VTy2 G A (kG i) -> VTy2 (evar A (kG i) :: G) B k -> VTy2 G (tfall i k A B) (kpi (kG i) k).
Proof. intros VA VB. exact (VTyEq_VTy2 _ _ _ _ (f_tycong_fall2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB))). Qed.

Lemma fall_pack_at2 G A i B k D s : notP (kpi (kG i) k) -> VTy2 G A (kG i) -> VTy2 (evar A (kG i) :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank (kpi (kG i) k)) D (tfall i k (subst s A) (subst (ups s) B)) (kpi (kG i) k)
      (fallPack2 D i k (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (decode _ _ _ (ty_fallform _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB))) as Hi.
  assert (HFs : forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r (subst s A)) (kG i) P).
  { intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P (X & _)]. exists P; exact X. }
  refine (proj1 (Fall_LR_pack2 D i k _ _ _ _ Hw Hp Hk HiA HiB Hi Hi (tyeq_refl _ _ _ Hi) _ _ _ _)).
  - intros E r w P X. exact (LRl_tyrefl2 _ _ _ _ _ X).
  - intros E r w a b Ha Hb.
    destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V) HFs
                E r w a b Ha Hb) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a Ha.
    destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V) HFs
                E r w a a Ha Ha) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
  - exact HFs.
Qed.

Lemma fall_comps2 G A i B k D s : notP (kpi (kG i) k) -> VTy2 G A (kG i) -> VTy2 (evar A (kG i) :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  forall E r (w : wren E r D) a (h : pTm (ghostDom2 D (subst s A) i (fallPF2 D (subst s A) i (rank (kpi (kG i) k))) E r w) a),
    exists R, LRl2 (rank k) E (inst1 (ren (upr r) (subst (ups s) B)) a) k R /\
    PackEq R (fallPG2 D (subst s A) (subst (ups s) B) i k (rank (kpi (kG i) k)) E r w a h).
Proof.
  intros Hk VA VB Hw Hp V E r w a h. destruct (rank_pi2 (kG i) k (kpi (kG i) k) Hk (kle_refl2 _)) as [_ HrB].
  assert (HFs : forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r (subst s A)) (kG i) P).
  { intros E' r' w'. destruct (VTy_ren2 _ _ _ _ _ _ E' r' VA Hw Hp V w') as [P (X & _)]. exists P; exact X. }
  cbn in h.
  destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V) HFs
              E r w a a h h) as [Q [_ (Y & _ & _)]].
  exists Q. split; [exact Y | exact (proj2 (to_canonl2 _ _ _ _ _ _ HrB Y))].
Qed.

(** ** Instantiation redexes *)

Lemma Lbeta_redTm2 E F t Cod i k c T : isty E F (kG i) -> typ (evar F (kG i) :: E) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) (kG i) :: evar F (kG i) :: E) (wk t) (ren (upr S) t) (wk Cod) k ->
  isty (evar F (kG i) :: E) Cod k -> typ E c F (kG i) -> tyeq E (inst1 Cod c) T k ->
  redTm E (tinst k (tLam k F t) c) (inst1 t c) T k.
Proof.
  intros HF Ht Hirr HC Hc HT. unfold redTm. splits2.
  - eapply reds_step; [apply r_ibeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ (ty_Lam_adm _ _ _ _ _ _ HF Ht Hirr) Hc HC) HT).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Ht Hc) HT).
  - exact (eq_conv _ _ _ _ _ _ (fall_beta_adm _ _ _ _ _ _ _ HF Ht Hirr Hc) HT).
Qed.

(** The syntactic premises of [Λ], renamed into a later world. *)
Lemma Lam_ren2 D F t Cod i k E r : isty D F (kG i) -> typ (evar F (kG i) :: D) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) (kG i) :: evar F (kG i) :: D) (wk t) (ren (upr S) t) (wk Cod) k ->
  isty (evar F (kG i) :: D) Cod k -> wren E r D ->
  isty E (ren r F) (kG i) /\ typ (evar (ren r F) (kG i) :: E) (ren (upr r) t) (ren (upr r) Cod) k /\
  tmeq (erestr Pc :: evar (wk (ren r F)) (kG i) :: evar (ren r F) (kG i) :: E)
       (wk (ren (upr r) t)) (ren (upr S) (ren (upr r) t)) (wk (ren (upr r) Cod)) k /\
  isty (evar (ren r F) (kG i) :: E) (ren (upr r) Cod) k.
Proof.
  intros HF Ht Hirr HC w. pose proof (ren_isty _ _ _ _ _ HF w) as HF'2.
  pose proof (wren_up_isty _ _ _ _ _ HF'2 w) as W1.
  assert (HF2 : isty (evar (ren r F) (kG i) :: E) (ren (upr r) (wk F)) (kG i)).
  { rewrite ren_wk. apply isty_wk; exact HF'2. }
  pose proof (wren_restr Pc _ _ _ (wren_up_isty _ _ _ _ _ HF2 W1)) as W3.
  pose proof (ren_tmeq _ _ _ _ _ _ _ Hirr W3) as R.
  rewrite !ren_wk, ren_uprS_wk_ren in R.
  splits2; [exact HF'2 | exact (ren_typ _ _ _ _ _ _ Ht W1) | exact R | exact (ren_isty _ _ _ _ _ HC W1)].
Qed.

(** ** Validity of the irrelevance premise of [Λ] *)

Definition VIrr2 G A b B i k : Prop :=
  VTmEq2 (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k.

Lemma subst_scons2_uprS2 c a s t : subst (scons c (scons a s)) (ren (upr S) t) = subst (scons c s) t.
Proof. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

(** The syntactic premises of [Λ] at a substitution, the codomain taken at [s0]. *)
Lemma Lam_syn2 G A b B i k D s0 s F : VTy2 G A (kG i) -> VTy2 (evar A (kG i) :: G) B k ->
  VTm2 (evar A (kG i) :: G) b B k -> VIrr2 G A b B i k ->
  wf D -> haspred D Pe -> VSubEq2 D s0 s G -> isty D F (kG i) -> tyeq D (subst s0 A) F (kG i) ->
  typ (evar F (kG i) :: D) (subst (ups s) b) (subst (ups s0) B) k /\
  isty (evar F (kG i) :: D) (subst (ups s0) B) k /\
  tmeq (erestr Pc :: evar (wk F) (kG i) :: evar F (kG i) :: D)
       (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s0) B)) k.
Proof.
  intros VA VB Vb Vi Hw Hp V HF HAF.
  pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vs.
  destruct (VA D s s0 Hw Hp (VSubEq_sym2 _ _ _ _ V)) as [PA (XA & EA)].
  assert (HAFs : tyeq D (subst s A) F (kG i))
    by (eapply tyeq_trans; [exact (LRl_escEq2 _ _ _ _ _ _ XA EA) | exact HAF]).
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W0.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vs HF HAFs) as Ws.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Ws) as (Tb & _).
  destruct (VB _ _ _ Hw1 Hp1 W0) as [PB (XB & EB)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ XB EB) as TBB.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F (kG i) :: D) (subst (ups s) (wk A)) (wk F) (kG i))
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A (kG i) VA) Hw1 Hp1 Ws HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk F) (kG i) :: evar F (kG i) :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vi Hw2 Hp2 W3) as (_ & _ & Tirr).
  rewrite !subst_wk, <- ren_uprS_subst in Tirr.
  splits2.
  - exact (ty_conv _ _ _ _ _ Tb (tyeq_sym _ _ _ _ TBB)).
  - exact HiB.
  - apply eq_wkr. eapply eq_conv; [exact Tirr|]. apply tyeq_wk; [apply tyeq_sym; exact TBB | exact HwF].
Qed.

(** Moving a ghost argument, through the irrelevance premise. *)
Lemma Lam_move2 G A b B i k E t a c : VTy2 G A (kG i) -> VIrr2 G A b B i k ->
  wf E -> haspred E Pe -> VSubEq2 E t t G ->
  typ E a (subst t A) (kG i) -> typ E c (subst t A) (kG i) ->
  exists Q, LRl2 (rank k) E (subst (scons a t) B) k Q /\
    pTmEq Q (subst (scons a t) b) (subst (scons c t) b).
Proof.
  intros VA Vi Hw Hp V Ha Hc.
  destruct (VA E t t Hw Hp V) as [PA (XA & _)].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA XA (LRl_tyrefl2 _ _ _ _ _ XA) (ghost_pTmEq2 _ _ _ _ _ _ _ XA Ha Ha)) as V1.
  assert (XA' : LRl2 (rank (kG i)) E (subst (scons a t) (wk A)) (kG i) PA) by (rewrite subst_wk12, shift_scons2; exact XA).
  assert (Hc' : typ E c (subst (scons a t) (wk A)) (kG i)) by (rewrite subst_wk12, shift_scons2; exact Hc).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XA' XA' (LRl_tyrefl2 _ _ _ _ _ XA')
                (ghost_pTmEq2 _ _ _ _ _ _ _ XA' Hc' Hc')) as V2.
  destruct (Vi E _ _ Hw Hp (conj V2 (hp_erase _ Hp))) as [Q (Y & _ & HQ)].
  rewrite !subst_wk12, !shift_scons2, subst_scons2_uprS2 in HQ. rewrite subst_wk12, shift_scons2 in Y.
  exists Q. split; assumption.
Qed.

Lemma Lam_pair2 G A i B k b1 b2 D s s1 s2 F1 F2 :
  VTy2 G A (kG i) -> VTy2 (evar A (kG i) :: G) B k -> VTmEq2 (evar A (kG i) :: G) b1 b2 B k ->
  VIrr2 G A b1 B i k -> VIrr2 G A b2 B i k ->
  wf D -> haspred D Pe -> VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G ->
  isty D F1 (kG i) -> isty D F2 (kG i) -> tyeq D (subst s A) F1 (kG i) -> tyeq D (subst s A) F2 (kG i) ->
  forall E r (w : wren E r D) a c R, typ E a (ren r (subst s A)) (kG i) -> typ E c (ren r (subst s A)) (kG i) ->
  LRl2 (rank k) E (inst1 (ren (upr r) (subst (ups s) B)) a) k R ->
  pTmEq R (tinst k (ren r (tLam k F1 (subst (ups s1) b1))) a) (tinst k (ren r (tLam k F2 (subst (ups s2) b2))) c).
Proof.
  intros VA VB Vb Vi1 Vi2 Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c R Ha Hc XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_refl_l2 _ _ _ _ V1) as V00.
  pose proof (VSubEq_refl_r2 _ _ _ _ V1) as V11. pose proof (VSubEq_refl_r2 _ _ _ _ V12) as V22.
  (* the domains *)
  destruct (VA D s s1 Hw Hp V1) as [PA1 (XA1 & EA1)]. destruct (VA D s1 s2 Hw Hp V12) as [PA2 (XA2 & EA2)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ XA1 EA1) as T01. pose proof (LRl_escEq2 _ _ _ _ _ _ XA2 EA2) as T12.
  pose proof (tyeq_trans _ _ _ _ _ T01 T12) as T02.
  assert (Hs1 : tyeq D (subst s1 A) F1 (kG i)) by (eapply tyeq_trans; [apply tyeq_sym; exact T01 | exact HAF1]).
  assert (Hs2 : tyeq D (subst s2 A) F2 (kG i)) by (eapply tyeq_trans; [apply tyeq_sym; exact T02 | exact HAF2]).
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V00 w) as [P (X & _)].
  (* the bodies at [a] *)
  destruct (V_body2 _ _ _ _ _ _ _ _ _ _ _ VA Vb Hw Hp V12
              (HAF_sub2 _ _ _ _ _ _ VA Hw Hp (VSubEq_sym2 _ _ _ _ V1)) E r w a a P X
              (ghost_pTmEq2 _ _ _ _ _ _ _ X Ha Ha)) as [Q (YQ & EQ & HQ)].
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V1
              (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V1) E r w a a P X (ghost_pTmEq2 _ _ _ _ _ _ _ X Ha Ha))
    as [Q1 [_ (Y1 & _ & E1)]].
  pose proof (pEq_irr2 _ _ _ _ _ _ _ Y1 XR E1) as ER1.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR YQ ER1) as RQ.
  pose proof (PE_tmeq22 _ _ _ _ RQ HQ) as HQ'. pose proof (PE_eq22 _ _ _ RQ EQ) as ER2.
  (* moving [a] to [c] in the second body *)
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V22) as V2E.
  pose proof (ren_tyeq _ _ _ _ _ _ T02 w) as T02r0. pose proof T02r0 as T02r. rewrite !ren_subst in T02r.
  pose proof Ha as Ha0. pose proof Hc as Hc0. rewrite ren_subst in Ha0, Hc0.
  destruct (Lam_move2 _ _ _ _ _ _ _ _ a c VA Vi2 HwE HpE V2E (ty_conv _ _ _ _ _ Ha0 T02r) (ty_conv _ _ _ _ _ Hc0 T02r))
    as [Q2 (Y2 & H2)].
  rewrite !subst_kripke2 in Y2, H2. rewrite subst_kripke2 in H2.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR Y2 ER2) as RQ2.
  pose proof (PE_tmeq22 _ _ _ _ RQ2 H2) as H2'.
  (* the codomain at [c] *)
  assert (HFs2 : forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r (subst s2 A)) (kG i) P).
  { intros E' r' w'. destruct (VTy_ren2 _ _ _ _ _ _ E' r' VA Hw Hp V22 w') as [P' (X' & _)]. exists P'; exact X'. }
  destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V22 (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V22) HFs2
              E r w a c (ty_conv _ _ _ _ _ Ha T02r0) (ty_conv _ _ _ _ _ Hc T02r0)) as [Q3 [_ (Y3 & _ & E3)]].
  pose proof (LRl_conv2 _ _ _ _ _ _ _ XR Y3 ER2) as RQ3.
  pose proof (PE_eq22 _ _ _ RQ3 E3) as ER3.
  (* the two reductions *)
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Vi1 Hw Hp V11 HF1 Hs1) as (Tb1 & HC12 & Hi1).
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi2 Hw Hp V22 HF2 Hs2) as (Tb2 & HC22 & Hi2).
  destruct (Lam_ren2 _ _ _ _ _ _ E r HF1 Tb1 Hi1 HC12 w) as (HF1' & Tb1' & Hi1' & HC1').
  destruct (Lam_ren2 _ _ _ _ _ _ E r HF2 Tb2 Hi2 HC22 w) as (HF2' & Tb2' & Hi2' & HC2').
  pose proof (LRl_antired2 _ _ _ _ _ XR) as AR.
  pose proof (Lbeta_redTm2 _ _ _ _ _ _ a _ HF1' Tb1' Hi1' HC1'
                (ty_conv _ _ _ _ _ Ha (ren_tyeq _ _ _ _ _ _ HAF1 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER1))) as red1.
  pose proof (Lbeta_redTm2 _ _ _ _ _ _ c _ HF2' Tb2' Hi2' HC2'
                (ty_conv _ _ _ _ _ Hc (ren_tyeq _ _ _ _ _ _ HAF2 w))
                (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ XR ER3))) as red2.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR HQ') as [h1 _].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR H2') as [_ h2].
  destruct (AR _ _ red1 h1) as [_ K1]. destruct (AR _ _ red2 h2) as [_ K2].
  cbn [ren].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR K1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR HQ'
          (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR H2' (LRl_tmsym2 _ _ _ _ _ _ _ XR K2)))).
Qed.

(** ** Λ *)

Lemma f_cong_Lam2 G A A' b b' B i k : VTyEq2 G A A' (kG i) -> VTmEq2 (evar A (kG i) :: G) b b' B k ->
  VIrr2 G A b B i k -> VIrr2 G A b' B i k ->
  VTmEq2 G (tLam k A b) (tLam k A' b') (tfall i k A B) (kpi (kG i) k).
Proof.
  intros VAe Vb Vi Vi'. pose proof (VTyEq_VTy2 _ _ _ _ VAe) as VA. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (VTy_fall2 _ _ _ _ _ VA VB) as VP.
  vstart2. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (VP D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp V) as [PA (XA & _ & _ & HiA & HiA' & HAA')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAe Hw Hp Vr) as [PAr (XAr & _ & _ & HiAr & _ & HA's)].
  pose proof (tyeq_refl _ _ _ HiA) as RA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiAr) as [Hw3 Hp3].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA RA) as W1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr HiAr (tyeq_refl _ _ _ HiAr)) as W3.
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_l2 _ _ _ _ _ Vb) Vi Hw Hp Vl HiA RA) as (Tb & _ & Irb).
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi' Hw Hp Vr HiA' HA's) as (Tb' & _ & Irb').
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB (VTmEq_refl_r2 _ _ _ _ _ Vb) Vi' Hw Hp V HiA RA) as (_ & _ & Irbs).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw1 Hp1 W1) as (_ & _ & Tbb').
  destruct (VB _ _ _ Hw3 Hp3 W3) as [PB3 (XB3 & _)].
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB3))) as HiB3.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HiA Tb Irb) as TF.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HiA' Tb' Irb') as TG0.
  assert (EG : tyeq D (tfall i k (subst s' A') (subst (ups s') B)) (tfall i k (subst s A) (subst (ups s) B))
                 (kpi (kG i) k)).
  { apply tyeq_sym. eapply tyeq_trans; [exact (LRl_escEq2 _ _ _ _ _ _ X0 E0)|].
    apply tyeq_decode. apply cong_fall; [exact (tyeq_code_e _ _ _ _ Hp HA's) | apply eq_refl'; exact (isty_code_e _ _ _ Hp3 HiB3)]. }
  pose proof (ty_conv _ _ _ _ _ TG0 EG) as TG.
  pose proof (cong_Lam_adm _ _ _ _ _ _ _ _ HAA' Tbb' Irb Irbs) as TFG.
  destruct (rel_dec2 (kpi (kG i) k)) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as FI.
  pose proof (fall_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as HPG.
  exists (fallPack2 D i k (subst s A) (subst (ups s) B)). splits2; [exact FI | exact (pEq_irr2 _ _ _ _ _ _ _ X0 FI E0) |].
  assert (LP : forall s1 s2 F1 F2 b1 b2, VSubEq2 D s s1 G -> VSubEq2 D s1 s2 G -> isty D F1 (kG i) -> isty D F2 (kG i) ->
     tyeq D (subst s A) F1 (kG i) -> tyeq D (subst s A) F2 (kG i) -> VTmEq2 (evar A (kG i) :: G) b1 b2 B k ->
     VIrr2 G A b1 B i k -> VIrr2 G A b2 B i k ->
     forall E r w a c (h : pTm (ghostDom2 D (subst s A) i (fallPF2 D (subst s A) i (rank (kpi (kG i) k))) E r w) a), pTm (ghostDom2 D (subst s A) i (fallPF2 D (subst s A) i (rank (kpi (kG i) k))) E r w) c ->
       pTmEq (fallPG2 D (subst s A) (subst (ups s) B) i k (rank (kpi (kG i) k)) E r w a h)
         (tinst k (ren r (tLam k F1 (subst (ups s1) b1))) a) (tinst k (ren r (tLam k F2 (subst (ups s2) b2))) c)).
  { intros s1 s2 F1 F2 b1 b2 V1 V12 HF1 HF2 HAF1 HAF2 Vb12 Vi1 Vi2 E r w a c h hc.
    destruct (HPG E r w a h) as [R (XR & ER)]. apply (PE_tmeq12 _ _ _ _ ER).
    exact (Lam_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb12 Vi1 Vi2 Hw Hp V1 V12 HF1 HF2 HAF1 HAF2 E r w a c R h hc XR). }
  assert (PGt : forall E r w a h x y,
     pTmEq (fallPG2 D (subst s A) (subst (ups s) B) i k (rank (kpi (kG i) k)) E r w a h) x y ->
     pTm (fallPG2 D (subst s A) (subst (ups s) B) i k (rank (kpi (kG i) k)) E r w a h) x).
  { intros E r w a h x y H. destruct (HPG E r w a h) as [R (XR & ER)].
    apply (PE_tm12 _ _ _ ER). exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H))). }
  pose proof (VTmEq_refl_l2 _ _ _ _ _ Vb) as Vbb. pose proof (VTmEq_refl_r2 _ _ _ _ _ Vb) as Vbb'.
  unfold fallPack2. cbn [pTmEq]. unfold funTmEq, funTm. splits2.
  - exact TF.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TF) I).
    + intros E r w a h _. eapply PGt. exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA Vbb Vi Vi E r w a a h h).
    + intros E r w a c h hc _ _ _. exact (LP s s _ _ _ _ Vl Vl HiA HiA RA RA Vbb Vi Vi E r w a c h hc).
  - exact TG.
  - intros _. splits2.
    + exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TG) I).
    + intros E r w a h _. eapply PGt. exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' Vbb' Vi' Vi' E r w a a h h).
    + intros E r w a c h hc _ _ _. exact (LP s' s' _ _ _ _ V Vr HiA' HiA' HAA' HAA' Vbb' Vi' Vi' E r w a c h hc).
  - exact TFG.
  - intros _ E r w a h _. exact (LP s s' _ _ _ _ Vl V HiA HiA' RA HAA' Vb Vi Vi' E r w a a h h).
Qed.

Lemma f_Lam2 G A b B i k : VTy2 G A (kG i) -> VTm2 (evar A (kG i) :: G) b B k -> VIrr2 G A b B i k ->
  VTm2 G (tLam k A b) (tfall i k A B) (kpi (kG i) k).
Proof. intros VA Vb Vi. exact (f_cong_Lam2 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) Vb Vi Vi). Qed.

(** ** Instantiation *)

Lemma ghost_VTmEq2 G a b A i : VTy2 G A (kG i) -> VTm2 G a A (kG i) -> VTm2 G b A (kG i) -> VTmEq2 G a b A (kG i).
Proof.
  intros VA Va Vb. vstart2. destruct (VA D s s' Hw Hp V) as [P (X & E)].
  exists P. splits2; [exact X | exact E|].
  pose proof (VTm_typ_l2 _ _ _ _ _ _ _ Va Hw Hp V _ X) as Ha.
  pose proof (VTm_typ_r2 _ _ _ _ _ _ _ Vb Hw Hp V _ X) as Hb.
  exact (ghost_pTmEq2 _ _ _ _ _ _ _ X Ha Hb).
Qed.

Lemma f_cong_inst2 G f f' a a' A B i k : VTmEq2 G f f' (tfall i k A B) (kpi (kG i) k) -> VTmEq2 G a a' A (kG i) ->
  VTy2 (evar A (kG i) :: G) B k -> VTmEq2 G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va VB. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VB (VTmEq_refl_l2 _ _ _ _ _ Va)) as VBa.
  vstart2. rewrite !subst_inst1. cbn [subst].
  destruct (VBa D s s' Hw Hp V) as [P0 (X0 & E0)]. rewrite !subst_inst1 in X0, E0.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp V) as (Tf & Tf' & Tff'). cbn [subst] in Tf, Tf', Tff'.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) Haa) as Vaa.
  destruct (VB _ _ _ Hw Hp Vaa) as [Pb (Xb & Eb)]. rewrite !subst_scons2 in Xb, Eb.
  pose proof (LRl_escEq2 _ _ _ _ _ _ Xb Eb) as Ebb.
  pose proof (ty_inst _ _ _ _ _ _ _ Tf Ta HiB) as TF.
  pose proof (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Tf' Ta' HiB) (tyeq_sym _ _ _ _ Ebb)) as TG.
  pose proof (cong_inst _ _ _ _ _ _ _ _ _ Tff' Taa' HiB) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_kpi2 (kG i) _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as FI.
  pose proof (fall_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as HPG.
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & _ & Hff)]. cbn [subst] in Xf, Hff.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf FI Hff) as H. unfold fallPack2 in H. cbn [pTmEq] in H.
  unfold funTmEq, funTm in H.
  destruct H as (_ & (_ & Hg) & _ & Hfg).
  destruct (Hg Hrk) as (_ & _ & Hg3). specialize (Hfg Hrk).
  pose proof (wren_id _ Hw) as wid.
  assert (h : pTm (ghostDom2 D (subst s A) i (fallPF2 D (subst s A) i (rank (kpi (kG i) k))) D (fun n => n) wid) (subst s a)) by (cbn; rewrite ren_id; exact Ta).
  assert (h' : pTm (ghostDom2 D (subst s A) i (fallPF2 D (subst s A) i (rank (kpi (kG i) k))) D (fun n => n) wid) (subst s' a')) by (cbn; rewrite ren_id; exact Ta').
  assert (Hok : elimOk (tfall i k (subst s A) (subst (ups s) B)) (kpi (kG i) k) (tinst k) (subst (ups s) B) k
                  D (fun n => n) (subst s a)).
  { unfold elimOk, codT. rewrite ren_id, ren_upr_id2. split.
    - intros f0 Hf0. exact (ty_inst _ _ _ _ _ _ _ Hf0 Ta HiB).
    - intros f0 g0 Hfg0. exact (cong_inst _ _ _ _ _ _ _ _ _ Hfg0 (eq_refl' _ _ _ _ Ta) HiB). }
  assert (Hok2 : elimOk2 (tfall i k (subst s A) (subst (ups s) B)) (kpi (kG i) k) (tinst k) (subst (ups s) B) k
                  D (fun n => n) (subst s a) (subst s' a')).
  { unfold elimOk2, codT. rewrite ren_id, ren_upr_id2. intros f0 Hf0. split.
    - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf0 Ta' HiB) (tyeq_sym _ _ _ _ Ebb)).
    - exact (cong_inst _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf0) Taa' HiB). }
  pose proof (Hfg D (fun n => n) wid _ h Hok) as H1.
  pose proof (Hg3 D (fun n => n) wid _ _ h h' (or_introl I) Hok Hok2) as H2.
  destruct (HPG D (fun n => n) wid _ h) as [R (XR & ER)].
  pose proof (LRl_tmtrans2 _ _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER H1) (PE_tmeq22 _ _ _ _ ER H2)) as H12.
  rewrite !ren_id in H12. rewrite ren_upr_id2 in XR.
  exists P0. splits2; [exact X0 | exact E0 | exact (pTmEq_irr2 _ _ _ _ _ _ _ _ XR X0 H12)].
Qed.

Lemma f_inst2 G f a A B i k : VTm2 G f (tfall i k A B) (kpi (kG i) k) -> VTm2 G a A (kG i) ->
  VTy2 (evar A (kG i) :: G) B k -> VTm2 G (tinst k f a) (inst1 B a) k.
Proof. apply f_cong_inst2. Qed.

Lemma f_fall_irr2 G A B f a b i k : haspred G Pc -> VTm2 G f (tfall i k A B) (kpi (kG i) k) ->
  VTy2 (evar A (kG i) :: G) B k -> VTm2 G a A (kG i) -> VTm2 G b A (kG i) ->
  VTmEq2 G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof.
  intros _ Vf VB Va Vb. apply (f_cong_inst2 G f f a b A B i k Vf); [| exact VB].
  exact (ghost_VTmEq2 _ _ _ _ _ (VTm_VTy2 _ _ _ _ _ Va) Va Vb).
Qed.

(** ** β *)

Lemma f_fall_beta2 G A b B a i k : VTy2 G A (kG i) -> VTm2 (evar A (kG i) :: G) b B k -> VIrr2 G A b B i k ->
  VTm2 G a A (kG i) -> VTmEq2 G (tinst k (tLam k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros VA Vb Vi Va. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ Vb Va) as Vba.
  vstart2. destruct (Vba D s s' Hw Hp V) as [P0 (X0 & E0 & H0)].
  exists P0. splits2; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (Lam_syn2 _ _ _ _ _ _ _ _ _ _ VA VB Vb Vi Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Tb & HC & Ir).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  assert (red : redTm D (subst s (tinst k (tLam k A b) a)) (subst s (inst1 b a)) (subst s (inst1 B a)) k).
  { pose proof X0 as X0'. rewrite subst_inst1 in X0'.
    rewrite !subst_inst1. cbn [subst].
    apply (Lbeta_redTm2 D (subst s A) (subst (ups s) b) (subst (ups s) B) i k (subst s a)); try assumption.
    apply tyeq_refl. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0'))). }
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 H0) as [h0 _].
  destruct (LRl_antired2 _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 H1 H0).
Qed.

(** ** η *)

Lemma f_fall_eta2 G A B f g i k : VTy2 G A (kG i) -> VTm2 G f (tfall i k A B) (kpi (kG i) k) ->
  VTm2 G g (tfall i k A B) (kpi (kG i) k) ->
  VTmEq2 (evar A (kG i) :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
  VTmEq2 G f g (tfall i k A B) (kpi (kG i) k).
Proof.
  intros VA Vf Vg Ve. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VB.
  vstart2. destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Ef & _)]. cbn [subst] in Xf, Ef |- *.
  exists Pf. splits2; [exact Xf | exact Ef |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vf Hw Hp Vl) as (Tf & _). cbn [subst] in Tf.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vg Hw Hp V) as (_ & Tg & _). cbn [subst] in Tg.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw1 Hp1 W) as (_ & _ & Tfg). cbn [subst] in Tfg.
  rewrite !subst_wk in Tfg.
  pose proof (fall_eta _ _ _ _ _ _ _ HiA Tf Tg Tfg) as TFG.
  destruct (rel_dec2 k) as [Hr|Hr].
  2: { apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H => Hr (match k as k0 return rel (kpi (kG i) k0) -> rel k0 with
          | kT _ => fun _ => I | kG _ => fun H => H | kP => fun H => H end H)) Xf Tf Tg TFG). }
  pose proof (rel_kpi2 (kG i) _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (fall_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as FI.
  pose proof (fall_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as HPG.
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ FI Xf).
  destruct (Vf D s s Hw Hp Vl) as [Pf' (Xf' & _ & Hff)]. cbn [subst] in Xf', Hff.
  destruct (Vg D s s' Hw Hp V) as [Pg (Xg & _ & Hgg)]. cbn [subst] in Xg, Hgg.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xf' FI Hff) as Hf. pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xg FI Hgg) as Hg.
  unfold fallPack2 in Hf, Hg |- *. cbn [pTmEq] in Hf, Hg |- *. unfold funTmEq in Hf, Hg |- *.
  destruct Hf as (Hf1 & _). destruct Hg as (_ & Hg2 & _).
  splits2; [exact Hf1 | exact Hg2 | exact TFG |].
  intros _ E r w a h _.
  destruct (HPG E r w a h) as [R (XR & ER)].
  apply (PE_tmeq12 _ _ _ _ ER).
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r2 _ _ _ _ VE)) as [P2 (X2 & _)].
  pose proof h as h0. cbn in h0. rewrite ren_subst in h0.
  pose proof (ghost_pTmEq2 _ _ _ _ _ _ _ X1 h0 h0) as Ha.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 Ha) as V'.
  destruct (Ve E _ _ HwE HpE V') as [Q (Y & _ & HQ)].
  cbn [subst] in HQ. rewrite !subst_wk12, !shift_scons2 in HQ.
  rewrite <- !ren_subst in HQ. rewrite subst_kripke2 in Y.
  exact (pTmEq_irr2 _ _ _ _ _ _ _ _ Y XR HQ).
Qed.
