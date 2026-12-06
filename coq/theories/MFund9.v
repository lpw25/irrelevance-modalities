(** * Fundamental lemma, layer e: the premises of [Λ] at a substitution. *)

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

(** The syntactic premises of [Λ], renamed into a later world. *)
Lemma Lam_ren2 D F t Cod kA k E r : isty D F kA -> typ (evar F kA :: D) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk t) (ren (upr S) t) (wk Cod) k ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Cod) (ren (upr S) Cod) k ->
  isty (evar F kA :: D) Cod k -> wren E r D ->
  isty E (ren r F) kA /\ typ (evar (ren r F) kA :: E) (ren (upr r) t) (ren (upr r) Cod) k /\
  tmeq (erestr Pc :: evar (wk (ren r F)) kA :: evar (ren r F) kA :: E)
       (wk (ren (upr r) t)) (ren (upr S) (ren (upr r) t)) (wk (ren (upr r) Cod)) k /\
  tyeq (erestr Pc :: evar (wk (ren r F)) kA :: evar (ren r F) kA :: E)
       (wk (ren (upr r) Cod)) (ren (upr S) (ren (upr r) Cod)) k /\
  isty (evar (ren r F) kA :: E) (ren (upr r) Cod) k.
Proof.
  intros HF Ht Hirr Hcs HC w. pose proof (ren_isty _ _ _ _ _ HF w) as HF'.
  pose proof (wren_up_isty _ _ _ _ _ HF' w) as W1.
  assert (HF2 : isty (evar (ren r F) kA :: E) (ren (upr r) (wk F)) kA).
  { rewrite ren_wk. apply isty_wk; exact HF'. }
  pose proof (wren_restr Pc _ _ _ (wren_up_isty _ _ _ _ _ HF2 W1)) as W3.
  pose proof (ren_tmeq _ _ _ _ _ _ _ Hirr W3) as R.
  rewrite !ren_wk, ren_uprS_wk_ren in R.
  splits2; [exact HF' | exact (ren_typ _ _ _ _ _ _ Ht W1) | exact R | exact (cst_ren2 _ _ _ _ _ _ _ HF Hcs w)
          | exact (ren_isty _ _ _ _ _ HC W1)].
Qed.

(** ** Validity of the irrelevance premise of [Λ] *)

Definition VIrr2 G A b B kA k : Prop :=
  VTmEq2 (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k.

(** The syntactic premises of [Λ] at a substitution, the codomain taken at [s0]. *)
Lemma Lam_syn2 G A b B kA k D s0 s F : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s0 s G -> isty D F kA -> tyeq D (subst s0 A) F kA ->
  typ (evar F kA :: D) (subst (ups s) b) (subst (ups s0) B) k /\
  isty (evar F kA :: D) (subst (ups s0) B) k /\
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s0) B)) k /\
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s0) B)) (ren (upr S) (subst (ups s0) B)) k.
Proof.
  intros VA VB Vb Vi VC Hw Hp V HF HAF.
  pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vs. pose proof (VSubEq_refl_l2 _ _ _ _ V) as V0.
  destruct (VA D s s0 Hw Hp (VSubEq_sym2 _ _ _ _ V)) as [PA (XA & EA)].
  assert (HAFs : tyeq D (subst s A) F kA)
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
  assert (HAw : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A kA VA) Hw1 Hp1 Ws HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk F) kA :: evar F kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vi Hw2 Hp2 W3) as (_ & _ & Tirr).
  rewrite !subst_wk, <- ren_uprS_subst in Tirr.
  splits2.
  - exact (ty_conv _ _ _ _ _ Tb (tyeq_sym _ _ _ _ TBB)).
  - exact HiB.
  - apply eq_wkr. eapply eq_conv; [exact Tirr|]. apply tyeq_wk; [apply tyeq_sym; exact TBB | exact HwF].
  - exact (VCst_esc'2 _ _ _ _ _ _ _ _ VA VC Hw Hp V0 HF HAF).
Qed.

(** Moving an argument, through the irrelevance premise. *)
Lemma Lam_move2 G A b B kA k E t a c P : VTy2 G A kA -> VIrr2 G A b B kA k ->
  wf E -> haspred E Pe -> VSubEq2 E t t G ->
  LRl2 (rank kA) E (subst t A) kA P -> pTm P a -> pTm P c ->
  exists Q, LRl2 (rank k) E (subst (scons a t) B) k Q /\
    pTmEq Q (subst (scons a t) b) (subst (scons c t) b).
Proof.
  intros VA Vi Hw Hp V XA Ha Hc.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA XA (LRl_tyrefl2 _ _ _ _ _ XA) (LRl_tmrefl2 _ _ _ _ _ _ XA Ha)) as V1.
  assert (XA' : LRl2 (rank kA) E (subst (scons a t) (wk A)) kA P) by (rewrite subst_wk12, shift_scons2; exact XA).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XA' XA' (LRl_tyrefl2 _ _ _ _ _ XA')
                (LRl_tmrefl2 _ _ _ _ _ _ XA Hc)) as V2.
  destruct (Vi E _ _ Hw Hp (conj V2 (hp_erase _ Hp))) as [Q (Y & _ & HQ)].
  rewrite !subst_wk12, !shift_scons2, subst_scons2_uprS2 in HQ. rewrite subst_wk12, shift_scons2 in Y.
  exists Q. split; assumption.
Qed.

(** Reducible elements of the domain at one substitution are reducible2 at another. *)
Lemma dom_move2 G A kA D s s' E r (w : wren E r D) P P' a : VTy2 G A kA -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) E (ren r (subst s A)) kA P -> LRl2 (rank kA) E (ren r (subst s' A)) kA P' -> pTm P a -> pTm P' a.
Proof.
  intros VA Hw Hp V X X' h.
  destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P1 (X1 & E1)].
  pose proof (pEq_irr2 _ _ _ _ _ _ _ X1 X E1) as E1'.
  exact (PE_tm12 _ _ _ (LRl_conv2 _ _ _ _ _ _ _ X X' E1') h).
Qed.

