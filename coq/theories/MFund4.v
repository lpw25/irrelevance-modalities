(** * Fundamental lemma, layer e: [∀] formation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma LRl_fall2 l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tfall kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
     LRl2 l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl2 l D (ren r F) kA (PF D r w)) ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB ->
  LRl2 l G A k (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True)).
Proof. intros. destruct l; cbn in *; apply (LRfall2 _ _ G A k kA kB F Gc PF PG); assumption. Qed.

Lemma ghost_pTmEq2 l E X i P a b : LRl2 l E X (kG i) P -> typ E a X (kG i) -> typ E b X (kG i) -> pTmEq P a b.
Proof.
  intros XP Ha Hb. destruct (LRl_wf2 _ _ _ _ _ XP) as (_ & Hp & Hi).
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel (kG i) => H) XP Ha Hb). apply ghost_irr; assumption.
Qed.

(** The [∀] pack, explicitly: the domain and codomain families of [Π]. *)
Definition fallPack2 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tfall kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                     (piPG2 D F Gc kA kB (rank (kpi kA kB))) B (tfall kA kB))
         (funTm D (tfall kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                (piPG2 D F Gc kA kB (rank (kpi kA kB))) (tinst kB) Gc kB True)
         (funTmEq D (tfall kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                  (piPG2 D F Gc kA kB (rank (kpi kA kB))) (tinst kB) Gc kB True).

Lemma Fall_LR_pack2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (tfall kA kB F Gc) (kpi kA kB) -> isty D (tfall kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tfall kA kB F Gc) (tfall kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl2 (rank (kpi kA kB)) D (tfall kA kB F Gc) (kpi kA kB) (fallPack2 D kA kB F Gc) /\
  pEq (fallPack2 D kA kB F Gc) (tfall kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG'.
  destruct (rank_pi2 kA kB (kpi kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := piPF2 D F kA l).
  pose (PG := piPG2 D F Gc kA kB l).
  assert (XF : forall E r (w : wren E r D), LRl2 l E (ren r F) kA (PF E r w) /\
     forall P, LRl2 (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl2 l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans2; [exact (LRl_irrel2 _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  unfold fallPack2. fold l. fold PF. fold PG.
  split.
  - apply (LRl_fall2 l D (tfall kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 h0 h0) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) ha) as ha0.
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) hb) as hb0.
      destruct (HG E r w a b P0 X0 ha0 hb0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
    + intros E r w. exact (proj1 (XF E r w)).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq12 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Fall_LR'2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (tfall kA kB F Gc) (kpi kA kB) -> isty D (tfall kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tfall kA kB F Gc) (tfall kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (kpi kA kB)) D (tfall kA kB F Gc) (kpi kA kB) P /\ pEq P (tfall kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hc Hi Hi' Heq HF HG HG'. destruct (notP_dec2 (kpi kA kB)) as [Hk|Hk].
  - destruct (Fall_LR_pack2 D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG') as [X E].
    exists (fallPack2 D kA kB F Gc). split; assumption.
  - rewrite Hk in *. apply prop_LR2; assumption.
Qed.

(** ** Validity of the constancy premise *)

Definition VCst2 G A B kA k : Prop :=
  VTyEq2 (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k.

Lemma subst_scons2_uprS2 c a s t : subst (scons c (scons a s)) (ren (upr S) t) = subst (scons c s) t.
Proof. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

(** Two reducible2 arguments, equal or not, give equal codomains. *)
Lemma Cst_fam2 G A B kA k D s : VTy2 G A kA -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r (subst s A)) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl2 (rank k) E (inst1 (ren (upr r) (subst (ups s) B)) a) k Q /\
      pEq Q (inst1 (ren (upr r) (subst (ups s) B)) b).
Proof.
  intros VA VC Hw Hp V E r w a b P X Ha Hb.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  rewrite ren_subst in X.
  pose proof (LRl_tyrefl2 _ _ _ _ _ X) as EP.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X X EP (LRl_tmrefl2 _ _ _ _ _ _ X Ha)) as V1.
  assert (X1 : LRl2 (rank kA) E (subst (scons a (fun n => ren r (s n))) (wk A)) kA P)
    by (rewrite subst_wk12, shift_scons2; exact X).
  assert (EP1 : pEq P (subst (scons a (fun n => ren r (s n))) (wk A)))
    by (rewrite subst_wk12, shift_scons2; exact EP).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 X1 X1 EP1 (LRl_tmrefl2 _ _ _ _ _ _ X Hb)) as V2.
  assert (V3 : VSubEq2 E (scons b (scons a (fun n => ren r (s n)))) (scons b (scons a (fun n => ren r (s n))))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact V2 | apply hp_erase; exact HpE]).
  destruct (VC E _ _ HwE HpE V3) as [Q [Q' (Y & _ & EQ)]].
  rewrite subst_wk12, shift_scons2, subst_kripke2 in Y.
  rewrite subst_scons2_uprS2, subst_kripke2 in EQ.
  exists Q. split; assumption.
Qed.

(** The constancy premise at a substitution. *)
Lemma VCst_esc2 G A B kA k D s : VTy2 G A kA -> VCst2 G A B kA k -> wf D -> haspred D Pe -> VSubEq2 D s s G ->
  tyeq (erestr Pc :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
       (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HF.
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HF (tyeq_refl _ _ _ HF)) as W1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar (subst s A) kA :: D) (subst (ups s) (wk A)) (wk (subst s A)) kA)
    by (rewrite subst_wk; apply tyeq_refl; exact HwF).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A kA VA) Hw1 Hp1 W1 HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VC _ _ _ Hw2 Hp2 W3) as [P [Q (X & _ & E)]].
  pose proof (LRl_escEq2 _ _ _ _ _ _ X E) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T.
  apply tyeq_wkr. exact T.
Qed.

(** The same, over a domain [F] equal to the substituted one. *)
Lemma VCst_esc'2 G A B kA k D s F : VTy2 G A kA -> VCst2 G A B kA k -> wf D -> haspred D Pe -> VSubEq2 D s s G ->
  isty D F kA -> tyeq D (subst s A) F kA ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VC Hw Hp V HF HAF.
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A kA VA) Hw1 Hp1 W1 HwF HAw) as W2.
  assert (W3 : VSubEq2 (evar (wk F) kA :: evar F kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VC _ _ _ Hw2 Hp2 W3) as [P [Q (X & _ & E)]].
  pose proof (LRl_escEq2 _ _ _ _ _ _ X E) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T.
  apply tyeq_wkr. exact T.
Qed.

Lemma f_cong_fall2 G A A' B B' kA k :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k ->
  VTmEq2 G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC VC'. pose proof (mkBinderV2 _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart2. cbn [subst].
  destruct (binder_typing2 _ _ _ _ _ _ _ _ _ _ (mkBinderV2 _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA1 VC Hw Hp Vl) as C1.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr) as C2.
  pose proof (ty_fallform_adm _ _ _ _ _ HA1 HB1 C1) as TX.
  pose proof (ty_fallform_adm _ _ _ _ _ HA2 HB2 C2) as TY.
  pose proof (cong_fall _ _ _ _ _ _ _ HA12 HB12 (tyeq_phase_sharp _ _ _ _ _ C1) (tyeq_phase_sharp _ _ _ _ _ C2)) as TXY.
  destruct (Fall_LR'2 D kA k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) C1 (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X Ha Hb. exact (Cst_fam2 _ _ _ _ _ _ _ VA1 VC Hw Hp Vl E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Fall_LR'2 D kA k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) C2 (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X Ha Hb. exact (Cst_fam2 _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr E r w a b P X Ha Hb).
    + intros E r w a P X h.
      destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro2 D (kpi kA k) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_fallform2 G A B kA k :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) -> VCst2 G A B kA k ->
  VTm2 G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. apply f_cong_fall2; assumption. Qed.

(** ** [Σ] types *)

Lemma LRl_sig2 l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tsig kA kB F Gc) k ->
  kle (ksig kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G), LRl2 l D (ren r F) kA (PF D r w)) ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRl2 l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  LRl2 l G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F)).
Proof. intros. destruct l; cbn in *; apply (LRsig2 _ _ G A k kA kB F Gc PF PG); assumption. Qed.

Lemma Sig_LR2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (ksig kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB) -> isty D (tsig kA kB F' Gc') (ksig kA kB) ->
  tyeq D (tsig kA kB F Gc) (tsig kA kB F' Gc') (ksig kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) P /\ pEq P (tsig kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'.
  destruct (rank_sig2 kA kB (ksig kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (ksig kA kB)) in *.
  pose (PF := fun E r (w : wren E r D) => canonl2 l E (ren r F) kA).
  pose (PG := fun E r (w : wren E r D) a (h : pTm (PF E r w) a) => canonl2 l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XF : forall E r (w : wren E r D), LRl2 l E (ren r F) kA (PF E r w) /\
     forall P, LRl2 (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl2 l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans2; [exact (LRl_irrel2 _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tsig kA kB F Gc) (ksig kA kB) PF PG B (tsig kA kB))
              (sigTm D (tsig kA kB F Gc) (ksig kA kB) PF PG Gc kB kA F)
              (sigTmEq D (tsig kA kB F Gc) (ksig kA kB) PF PG Gc kB kA F)).
  split.
  - apply (LRl_sig2 l D (tsig kA kB F Gc) (ksig kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl2 _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq22 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq12 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Sig_LR'2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB) -> isty D (tsig kA kB F' Gc') (ksig kA kB) ->
  tyeq D (tsig kA kB F Gc) (tsig kA kB F' Gc') (ksig kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) P /\ pEq P (tsig kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'. destruct (notP_dec2 (ksig kA kB)) as [Hk|Hk].
  - exact (Sig_LR2 D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG').
  - rewrite Hk in *. apply prop_LR2; assumption.
Qed.

Lemma f_cong_sig2 G A A' B B' kA kB :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEq2 G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros VA VB. pose proof (mkBinderV2 _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart2. cbn [subst].
  destruct (binder_typing2 _ _ _ _ _ _ _ _ _ _ (mkBinderV2 _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_sigform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_sigform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_sig _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (Sig_LR'2 D kA kB (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X H.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp Vl) E r w a b P X H)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Sig_LR'2 D kA kB (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X H.
      destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a b P X H)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a P X h.
      destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro2 D (ksig kA kB) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_sigform2 G A B kA kB :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTm2 G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof. apply f_cong_sig2. Qed.
