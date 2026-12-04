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

Lemma LRl_fall2 l G A k i kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tfall i kB F Gc) k ->
  kle (kpi (kG i) kB) k -> isty G F (kG i) -> isty (evar F (kG i) :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (ghostDom2 G F i PF D r w) a),
     LRl2 l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (ghostDom2 G F i PF D r w) a), pTm (ghostDom2 G F i PF D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl2 l D (ren r F) (kG i) (PF D r w)) ->
  LRl2 l G A k (mkPack (fun B => binderEq G A k (ghostDom2 G F i PF) PG B (tfall i kB))
              (funTm G A k (ghostDom2 G F i PF) PG (tinst kB) Gc kB True)
              (funTmEq G A k (ghostDom2 G F i PF) PG (tinst kB) Gc kB True)).
Proof. intros. destruct l; cbn in *; apply (LRfall2 _ _ G A k i kB F Gc PF PG); assumption. Qed.

Lemma ghost_pTmEq2 l E X i P a b : LRl2 l E X (kG i) P -> typ E a X (kG i) -> typ E b X (kG i) -> pTmEq P a b.
Proof.
  intros XP Ha Hb. destruct (LRl_wf2 _ _ _ _ _ XP) as (_ & Hp & Hi).
  apply (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ (fun H : rel (kG i) => H) XP Ha Hb). apply ghost_irr; assumption.
Qed.

Lemma Fall_LR2 D i kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi (kG i) kB) ->
  isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB) -> isty D (tfall i kB F' Gc') (kpi (kG i) kB) ->
  tyeq D (tfall i kB F Gc) (tfall i kB F' Gc') (kpi (kG i) kB) ->
  (forall E r (w : wren E r D) P, LRl2 (rank (kG i)) E (ren r F) (kG i) P -> pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r F) (kG i) P) ->
  exists P, LRl2 (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) P /\ pEq P (tfall i kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2 HFd.
  destruct (rank_pi2 (kG i) kB (kpi (kG i) kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (kpi (kG i) kB)) in *.
  pose (PF := fun E r (w : wren E r D) => canonl2 l E (ren r F) (kG i)).
  pose (PG := fun E r (w : wren E r D) a (h : pTm (ghostDom2 D F i PF E r w) a) =>
                canonl2 l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i PF) PG B (tfall i kB))
              (funTm D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i PF) PG (tinst kB) Gc kB True)
              (funTmEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom2 D F i PF) PG (tinst kB) Gc kB True)).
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

Lemma Fall_LR'2 D i kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB) -> isty D (tfall i kB F' Gc') (kpi (kG i) kB) ->
  tyeq D (tfall i kB F Gc) (tfall i kB F' Gc') (kpi (kG i) kB) ->
  (forall E r (w : wren E r D) P, LRl2 (rank (kG i)) E (ren r F) (kG i) P -> pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r F) (kG i) P) ->
  exists P, LRl2 (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) P /\ pEq P (tfall i kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'2 HFd. destruct (notP_dec2 (kpi (kG i) kB)) as [Hk|Hk].
  - exact (Fall_LR2 D i kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2 HFd).
  - rewrite Hk in *. apply prop_LR2; assumption.
Qed.

(** The codomain family over ghost arguments, from validity. *)
Lemma V_gfam2 G A i B B' kB D s s' F : VTy2 G A (kG i) -> VTyEq2 (evar A (kG i) :: G) B B' kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  (forall E r (w : wren E r D) P1, LRl2 (rank (kG i)) E (ren r (subst s A)) (kG i) P1 -> pEq P1 (ren r F)) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r F) (kG i) P) ->
  forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q Q', LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B')) a) kB Q' /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B')) b).
Proof.
  intros VA VB Hw Hp V HAF HF E r w a b Ha Hb. destruct (HF E r w) as [P X].
  exact (V_fam2 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HAF E r w a b P X (ghost_pTmEq2 _ _ _ _ _ _ _ X Ha Hb)).
Qed.

Lemma f_cong_fall2 G A A' B B' i k :
  VTmEq2 G A A' (tsort (kG i)) (usort (kG i)) -> VTmEq2 (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  VTmEq2 G (tfall i k A B) (tfall i k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros VA VB. pose proof (mkBinderV2 _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart2. cbn [subst].
  destruct (binder_typing2 _ _ _ _ _ _ _ _ _ _ (mkBinderV2 _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_fallform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_fallform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_fall _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  assert (HFs : forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r (subst s A)) (kG i) P).
  { intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)]. exists P; exact X. }
  assert (HFs' : forall E r (w : wren E r D), exists P, LRl2 (rank (kG i)) E (ren r (subst s' A')) (kG i) P).
  { intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA2 Hw Hp Vr w) as [P (X & _)]. exists P; exact X. }
  destruct (Fall_LR'2 D i k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w P X. exact (VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp V w P X).
  - intros E r w a b Ha Hb.
    destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp Vl) HFs E r w a b Ha Hb)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a Ha.
    destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp V) HFs E r w a a Ha Ha)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - exact HFs.
  - destruct (Fall_LR'2 D i k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w P X. exact (LRl_tyrefl2 _ _ _ _ _ X).
    + intros E r w a b Ha Hb.
      destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) HFs' E r w a b Ha Hb)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a Ha.
      destruct (V_gfam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) HFs' E r w a a Ha Ha)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact HFs'.
    + exact (univ_intro2 D (kpi (kG i) k) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_fallform2 G A B i k :
  VTm2 G A (tsort (kG i)) (usort (kG i)) -> VTm2 (evar A (kG i) :: G) B (tsort k) (usort k) ->
  VTm2 G (tfall i k A B) (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof. apply f_cong_fall2. Qed.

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
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2.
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
      destruct (HG'2 E r w a P0 X0 h0) as [Q (Y & EQ)].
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
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'2. destruct (notP_dec2 (ksig kA kB)) as [Hk|Hk].
  - exact (Sig_LR2 D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2).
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
