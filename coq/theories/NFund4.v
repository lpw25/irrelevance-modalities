(** * Fundamental lemma, layer e: [∀] formation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma LRl_fall l G A k i kB F Gc PG PF : wf G -> haspred G Pe -> notP k -> redTy G A (tfall i kB F Gc) k ->
  kle (kpi (kG i) kB) k -> isty G F (kG i) -> isty (evar F (kG i) :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (ghostDom G F i D r w) a),
     LRl l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (ghostDom G F i D r w) a), pTm (ghostDom G F i D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl l D (ren r F) (kG i) (PF D r w)) ->
  LRl l G A k (mkPack (fun B => binderEq G A k (ghostDom G F i) PG B (tfall i kB))
              (funTm G A k (ghostDom G F i) PG (tinst kB) Gc kB True)
              (funTmEq G A k (ghostDom G F i) PG (tinst kB) Gc kB True)).
Proof. intros. destruct l; cbn in *; apply (LRfall _ _ G A k i kB F Gc PG PF); assumption. Qed.

Lemma ghost_pTmEq l E X i P a b : LRl l E X (kG i) P -> typ E a X (kG i) -> typ E b X (kG i) -> pTmEq P a b.
Proof.
  intros XP Ha Hb. destruct (LRl_wf _ _ _ _ _ XP) as (_ & Hp & Hi).
  apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ (fun H : rel (kG i) => H) XP Ha Hb). apply ghost_irr; assumption.
Qed.

Lemma Fall_LR D i kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi (kG i) kB) ->
  isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB) -> isty D (tfall i kB F' Gc') (kpi (kG i) kB) ->
  tyeq D (tfall i kB F Gc) (tfall i kB F' Gc') (kpi (kG i) kB) ->
  (forall E r (w : wren E r D), tyeq E (ren r F) (ren r F') (kG i)) ->
  (forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  (forall E r (w : wren E r D), exists P, LRl (rank (kG i)) E (ren r F) (kG i) P) ->
  exists P, LRl (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) P /\ pEq P (tfall i kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG' HFd.
  destruct (rank_pi (kG i) kB (kpi (kG i) kB) Hk (kle_refl _)) as [HrA HrB].
  set (l := rank (kpi (kG i) kB)) in *.
  pose (PG := fun E r (w : wren E r D) a (h : pTm (ghostDom D F i E r w) a) =>
                canonl l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XG : forall E r a Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl l E (inst1 (ren (upr r) Gc) a) kB (canonl l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom D F i) PG B (tfall i kB))
              (funTm D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom D F i) PG (tinst kB) Gc kB True)
              (funTmEq D (tfall i kB F Gc) (kpi (kG i) kB) (ghostDom D F i) PG (tinst kB) Gc kB True)).
  split.
  - apply (LRl_fall l D (tfall i kB F Gc) (kpi (kG i) kB) i kB F Gc PG
             (fun E r (w : wren E r D) => canonl l E (ren r F) (kG i))); try assumption.
    + apply redTy_refl; assumption.
    + apply kle_refl.
    + intros E r w a h. cbn in h. destruct (HG E r w a a h h) as [Q (Y & _)]. exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb. cbn in ha, hb. destruct (HG E r w a b ha hb) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
    + intros E r w. destruct (HFd E r w) as [P X]. exact (proj1 (to_canonl l _ _ _ _ _ HrA X)).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits.
    + apply redTy_refl; exact Hi'.
    + intros E r w. cbn. exact (HF E r w).
    + intros E r w a h. cbn in h. destruct (HG' E r w a h) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Fall_LR' D i kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB) -> isty D (tfall i kB F' Gc') (kpi (kG i) kB) ->
  tyeq D (tfall i kB F Gc) (tfall i kB F' Gc') (kpi (kG i) kB) ->
  (forall E r (w : wren E r D), tyeq E (ren r F) (ren r F') (kG i)) ->
  (forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  (forall E r (w : wren E r D), exists P, LRl (rank (kG i)) E (ren r F) (kG i) P) ->
  exists P, LRl (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) P /\ pEq P (tfall i kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG' HFd. destruct (notP_dec (kpi (kG i) kB)) as [Hk|Hk].
  - exact (Fall_LR D i kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG' HFd).
  - rewrite Hk in *. apply prop_LR; assumption.
Qed.

(** The codomain family over ghost arguments, from validity. *)
Lemma V_gfam G A i B B' kB D s s' F : VTy G A (kG i) -> VTyEq (evar A (kG i) :: G) B B' kB ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  (forall E r (w : wren E r D) P1, LRl (rank (kG i)) E (ren r (subst s A)) (kG i) P1 -> pEq P1 (ren r F)) ->
  (forall E r (w : wren E r D), exists P, LRl (rank (kG i)) E (ren r F) (kG i) P) ->
  forall E r (w : wren E r D) a b, typ E a (ren r F) (kG i) -> typ E b (ren r F) (kG i) ->
    exists Q Q', LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B')) a) kB Q' /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B')) b).
Proof.
  intros VA VB Hw Hp V HAF HF E r w a b Ha Hb. destruct (HF E r w) as [P X].
  exact (V_fam _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HAF E r w a b P X (ghost_pTmEq _ _ _ _ _ _ _ X Ha Hb)).
Qed.

Lemma f_cong_fall G A A' B B' i k :
  VTmEq G A A' (tsort (kG i)) (usort (kG i)) -> VTmEq (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  VTmEq G (tfall i k A B) (tfall i k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros VA VB. pose proof (mkBinderV _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart. cbn [subst].
  destruct (binder_typing _ _ _ _ _ _ _ _ _ _ (mkBinderV _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_fallform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_fallform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_fall _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  assert (HFs : forall E r (w : wren E r D), exists P, LRl (rank (kG i)) E (ren r (subst s A)) (kG i) P).
  { intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)]. exists P; exact X. }
  assert (HFs' : forall E r (w : wren E r D), exists P, LRl (rank (kG i)) E (ren r (subst s' A')) (kG i) P).
  { intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA2 Hw Hp Vr w) as [P (X & _)]. exists P; exact X. }
  destruct (Fall_LR' D i k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (HFs E r w) as [P X].
    exact (LRl_escEq _ _ _ _ _ _ X (VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)).
  - intros E r w a b Ha Hb.
    destruct (V_gfam _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl _ _ _ _ _ _ VA1 Hw Hp Vl) HFs E r w a b Ha Hb)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a Ha.
    destruct (V_gfam _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl _ _ _ _ _ _ VA1 Hw Hp V) HFs E r w a a Ha Ha)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - exact HFs.
  - destruct (Fall_LR' D i k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. apply tyeq_refl. eapply ren_isty; [exact (decode _ _ _ HA2) | exact w].
    + intros E r w a b Ha Hb.
      destruct (V_gfam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) HFs' E r w a b Ha Hb)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a Ha.
      destruct (V_gfam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) HFs' E r w a a Ha Ha)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact HFs'.
    + exact (univ_intro D (kpi (kG i) k) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_fallform G A B i k :
  VTm G A (tsort (kG i)) (usort (kG i)) -> VTm (evar A (kG i) :: G) B (tsort k) (usort k) ->
  VTm G (tfall i k A B) (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof. apply f_cong_fall. Qed.

(** ** [Σ] types *)

Lemma LRl_sig l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tsig kA kB F Gc) k ->
  kle (ksig kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G), LRl l D (ren r F) kA (PF D r w)) ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRl l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  LRl l G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F)).
Proof. intros. destruct l; cbn in *; apply (LRsig _ _ G A k kA kB F Gc PF PG); assumption. Qed.

Lemma Sig_LR D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (ksig kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB) -> isty D (tsig kA kB F' Gc') (ksig kA kB) ->
  tyeq D (tsig kA kB F Gc) (tsig kA kB F' Gc') (ksig kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) P /\ pEq P (tsig kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'.
  destruct (rank_sig kA kB (ksig kA kB) Hk (kle_refl _)) as [HrA HrB].
  set (l := rank (ksig kA kB)) in *.
  pose (PF := fun E r (w : wren E r D) => canonl l E (ren r F) kA).
  pose (PG := fun E r (w : wren E r D) a (h : pTm (PF E r w) a) => canonl l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XF : forall E r (w : wren E r D), LRl l E (ren r F) kA (PF E r w) /\
     forall P, LRl (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans; [exact (LRl_irrel _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl l E (inst1 (ren (upr r) Gc) a) kB (canonl l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tsig kA kB F Gc) (ksig kA kB) PF PG B (tsig kA kB))
              (sigTm D (tsig kA kB F Gc) (ksig kA kB) PF PG Gc kB kA F)
              (sigTmEq D (tsig kA kB F Gc) (ksig kA kB) PF PG Gc kB kA F)).
  split.
  - apply (LRl_sig l D (tsig kA kB F Gc) (ksig kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl; assumption.
    + apply kle_refl.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq2 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits.
    + apply redTy_refl; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq1 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Sig_LR' D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB) -> isty D (tsig kA kB F' Gc') (ksig kA kB) ->
  tyeq D (tsig kA kB F Gc) (tsig kA kB F' Gc') (ksig kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) P /\ pEq P (tsig kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'. destruct (notP_dec (ksig kA kB)) as [Hk|Hk].
  - exact (Sig_LR D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG').
  - rewrite Hk in *. apply prop_LR; assumption.
Qed.

Lemma f_cong_sig G A A' B B' kA kB :
  VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEq G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros VA VB. pose proof (mkBinderV _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart. cbn [subst].
  destruct (binder_typing _ _ _ _ _ _ _ _ _ _ (mkBinderV _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_sigform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_sigform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_sig _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  destruct (Sig_LR' D kA kB (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X H.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl _ _ _ _ _ _ VA1 Hw Hp Vl) E r w a b P X H)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Sig_LR' D kA kB (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X H.
      destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a b P X H)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a P X h.
      destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro D (ksig kA kB) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_sigform G A B kA kB :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTm G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof. apply f_cong_sig. Qed.
