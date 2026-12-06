(** * Fundamental lemma, layer e: the premises of [Λ] at a substitution. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** The syntactic premises of [Λ], renamed into a later world. *)
Lemma Lam_ren D F t Cod kA k E r : isty D F kA -> typ (evar F kA :: D) t Cod k ->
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
  splits; [exact HF' | exact (ren_typ _ _ _ _ _ _ Ht W1) | exact R | exact (cst_ren _ _ _ _ _ _ _ HF Hcs w)
          | exact (ren_isty _ _ _ _ _ HC W1)].
Qed.

(** ** Validity of the irrelevance premise of [Λ] *)

Definition VIrr G A b B kA k : Prop :=
  VTmEq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k.

(** The syntactic premises of [Λ] at a substitution, the codomain taken at [s0]. *)
Lemma Lam_syn G A b B kA k D s0 s F : VTy G A kA -> VTy (evar A kA :: G) B k ->
  VTm (evar A kA :: G) b B k -> VIrr G A b B kA k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s0 s G -> isty D F kA -> tyeq D (subst s0 A) F kA ->
  typ (evar F kA :: D) (subst (ups s) b) (subst (ups s0) B) k /\
  isty (evar F kA :: D) (subst (ups s0) B) k /\
  tmeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s0) B)) k /\
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D)
       (wk (subst (ups s0) B)) (ren (upr S) (subst (ups s0) B)) k.
Proof.
  intros VA VB Vb Vi VC Hw Hp V HF HAF.
  pose proof (VSubEq_refl_r _ _ _ _ V) as Vs. pose proof (VSubEq_refl_l _ _ _ _ V) as V0.
  destruct (VA D s s0 Hw Hp (VSubEq_sym _ _ _ _ V)) as [PA (XA & EA)].
  assert (HAFs : tyeq D (subst s A) F kA)
    by (eapply tyeq_trans; [exact (LRl_escEq _ _ _ _ _ _ XA EA) | exact HAF]).
  destruct (ext_ok D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W0.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vs HF HAFs) as Ws.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Ws) as (Tb & _).
  destruct (VB _ _ _ Hw1 Hp1 W0) as [PB (XB & EB)].
  pose proof (LRl_escEq _ _ _ _ _ _ XB EB) as TBB.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ A kA VA) Hw1 Hp1 Ws HwF HAw) as W2.
  assert (W3 : VSubEq (evar (wk F) kA :: evar F kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vi Hw2 Hp2 W3) as (_ & _ & Tirr).
  rewrite !subst_wk, <- ren_uprS_subst in Tirr.
  splits.
  - exact (ty_conv _ _ _ _ _ Tb (tyeq_sym _ _ _ _ TBB)).
  - exact HiB.
  - apply eq_wkr. eapply eq_conv; [exact Tirr|]. apply tyeq_wk; [apply tyeq_sym; exact TBB | exact HwF].
  - exact (VCst_esc' _ _ _ _ _ _ _ _ VA VC Hw Hp V0 HF HAF).
Qed.

(** Moving an argument, through the irrelevance premise. *)
Lemma Lam_move G A b B kA k E t a c P : VTy G A kA -> VIrr G A b B kA k ->
  wf E -> haspred E Pe -> VSubEq E t t G ->
  LRl (rank kA) E (subst t A) kA P -> pTm P a -> pTm P c ->
  exists Q, LRl (rank k) E (subst (scons a t) B) k Q /\
    pTmEq Q (subst (scons a t) b) (subst (scons c t) b).
Proof.
  intros VA Vi Hw Hp V XA Ha Hc.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA XA (LRl_tyrefl _ _ _ _ _ XA) (LRl_tmrefl _ _ _ _ _ _ XA Ha)) as V1.
  assert (XA' : LRl (rank kA) E (subst (scons a t) (wk A)) kA P) by (rewrite subst_wk1, shift_scons; exact XA).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 XA' XA' (LRl_tyrefl _ _ _ _ _ XA')
                (LRl_tmrefl _ _ _ _ _ _ XA Hc)) as V2.
  destruct (Vi E _ _ Hw Hp (conj V2 (hp_erase _ Hp))) as [Q (Y & _ & HQ)].
  rewrite !subst_wk1, !shift_scons, subst_scons2_uprS in HQ. rewrite subst_wk1, shift_scons in Y.
  exists Q. split; assumption.
Qed.

(** Reducible elements of the domain at one substitution are reducible at another. *)
Lemma dom_move G A kA D s s' E r (w : wren E r D) P P' a : VTy G A kA -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) E (ren r (subst s A)) kA P -> LRl (rank kA) E (ren r (subst s' A)) kA P' -> pTm P a -> pTm P' a.
Proof.
  intros VA Hw Hp V X X' h.
  destruct (VTy_ren _ _ _ _ _ _ E r VA Hw Hp V w) as [P1 (X1 & E1)].
  pose proof (pEq_irr _ _ _ _ _ _ _ X1 X E1) as E1'.
  exact (PE_tm1 _ _ _ (LRl_conv _ _ _ _ _ _ _ X X' E1') h).
Qed.

