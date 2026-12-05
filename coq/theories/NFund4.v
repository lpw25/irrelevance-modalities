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

Lemma LRl_fall l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tfall kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
     LRl l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl l D (ren r F) kA (PF D r w)) ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB ->
  LRl l G A k (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True)).
Proof. intros. destruct l; cbn in *; apply (LRfall _ _ G A k kA kB F Gc PF PG); assumption. Qed.

Lemma ghost_pTmEq l E X i P a b : LRl l E X (kG i) P -> typ E a X (kG i) -> typ E b X (kG i) -> pTmEq P a b.
Proof.
  intros XP Ha Hb. destruct (LRl_wf _ _ _ _ _ XP) as (_ & Hp & Hi).
  apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ (fun H : rel (kG i) => H) XP Ha Hb). apply ghost_irr; assumption.
Qed.

(** The [∀] pack, explicitly: the domain and codomain families of [Π]. *)
Definition fallPack (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tfall kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                     (piPG D F Gc kA kB (rank (kpi kA kB))) B (tfall kA kB))
         (funTm D (tfall kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                (piPG D F Gc kA kB (rank (kpi kA kB))) (tinst kB) Gc kB True)
         (funTmEq D (tfall kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                  (piPG D F Gc kA kB (rank (kpi kA kB))) (tinst kB) Gc kB True).

Lemma Fall_LR_pack D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (tfall kA kB F Gc) (kpi kA kB) -> isty D (tfall kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tfall kA kB F Gc) (tfall kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl (rank (kpi kA kB)) D (tfall kA kB F Gc) (kpi kA kB) (fallPack D kA kB F Gc) /\
  pEq (fallPack D kA kB F Gc) (tfall kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG'.
  destruct (rank_pi kA kB (kpi kA kB) Hk (kle_refl _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := piPF D F kA l).
  pose (PG := piPG D F Gc kA kB l).
  assert (XF : forall E r (w : wren E r D), LRl l E (ren r F) kA (PF E r w) /\
     forall P, LRl (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans; [exact (LRl_irrel _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl l E (inst1 (ren (upr r) Gc) a) kB (canonl l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl l _ _ _ _ _ HrB Y). }
  unfold fallPack. fold l. fold PF. fold PG.
  split.
  - apply (LRl_fall l D (tfall kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl; assumption.
    + apply kle_refl.
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 h0 h0) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) ha) as ha0.
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) hb) as hb0.
      destruct (HG E r w a b P0 X0 ha0 hb0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
    + intros E r w. exact (proj1 (XF E r w)).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits.
    + apply redTy_refl; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq1 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Fall_LR' D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (tfall kA kB F Gc) (kpi kA kB) -> isty D (tfall kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tfall kA kB F Gc) (tfall kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (kpi kA kB)) D (tfall kA kB F Gc) (kpi kA kB) P /\ pEq P (tfall kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hc Hi Hi' Heq HF HG HG'. destruct (notP_dec (kpi kA kB)) as [Hk|Hk].
  - destruct (Fall_LR_pack D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG') as [X E].
    exists (fallPack D kA kB F Gc). split; assumption.
  - rewrite Hk in *. apply prop_LR; assumption.
Qed.

(** ** Validity of the constancy premise *)

Definition VCst G A B kA k : Prop :=
  VTyEq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k.

Lemma subst_scons2_uprS c a s t : subst (scons c (scons a s)) (ren (upr S) t) = subst (scons c s) t.
Proof. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

(** Two reducible arguments, equal or not, give equal codomains. *)
Lemma Cst_fam G A B kA k D s : VTy G A kA -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s G ->
  forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r (subst s A)) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl (rank k) E (inst1 (ren (upr r) (subst (ups s) B)) a) k Q /\
      pEq Q (inst1 (ren (upr r) (subst (ups s) B)) b).
Proof.
  intros VA VC Hw Hp V E r w a b P X Ha Hb.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as VE.
  rewrite ren_subst in X.
  pose proof (LRl_tyrefl _ _ _ _ _ X) as EP.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ VE X X EP (LRl_tmrefl _ _ _ _ _ _ X Ha)) as V1.
  assert (X1 : LRl (rank kA) E (subst (scons a (fun n => ren r (s n))) (wk A)) kA P)
    by (rewrite subst_wk1, shift_scons; exact X).
  assert (EP1 : pEq P (subst (scons a (fun n => ren r (s n))) (wk A)))
    by (rewrite subst_wk1, shift_scons; exact EP).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 X1 X1 EP1 (LRl_tmrefl _ _ _ _ _ _ X Hb)) as V2.
  assert (V3 : VSubEq E (scons b (scons a (fun n => ren r (s n)))) (scons b (scons a (fun n => ren r (s n))))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact V2 | apply hp_erase; exact HpE]).
  destruct (VC E _ _ HwE HpE V3) as [Q [Q' (Y & _ & EQ)]].
  rewrite subst_wk1, shift_scons, subst_kripke in Y.
  rewrite subst_scons2_uprS, subst_kripke in EQ.
  exists Q. split; assumption.
Qed.

(** The constancy premise at a substitution. *)
Lemma VCst_esc G A B kA k D s : VTy G A kA -> VCst G A B kA k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  tyeq (erestr Pc :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
       (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HF.
  destruct (ext_ok D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HF (tyeq_refl _ _ _ HF)) as W1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar (subst s A) kA :: D) (subst (ups s) (wk A)) (wk (subst s A)) kA)
    by (rewrite subst_wk; apply tyeq_refl; exact HwF).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ A kA VA) Hw1 Hp1 W1 HwF HAw) as W2.
  assert (W3 : VSubEq (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VC _ _ _ Hw2 Hp2 W3) as [P [Q (X & _ & E)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X E) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T.
  apply tyeq_wkr. exact T.
Qed.

(** The same, over a domain [F] equal to the substituted one. *)
Lemma VCst_esc' G A B kA k D s F : VTy G A kA -> VCst G A B kA k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  isty D F kA -> tyeq D (subst s A) F kA ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VC Hw Hp V HF HAF.
  destruct (ext_ok D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as W1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwF) as [Hw2 Hp2].
  assert (HAw : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ A kA VA) Hw1 Hp1 W1 HwF HAw) as W2.
  assert (W3 : VSubEq (evar (wk F) kA :: evar F kA :: D) (ups (ups s)) (ups (ups s))
                 (erestr Pc :: evar (wk A) kA :: evar A kA :: G)) by (split; [exact W2 | apply hp_erase; exact Hp2]).
  destruct (VC _ _ _ Hw2 Hp2 W3) as [P [Q (X & _ & E)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X E) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T.
  apply tyeq_wkr. exact T.
Qed.

Lemma f_cong_fall G A A' B B' kA k :
  VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst G A B kA k -> VCst G A' B' kA k ->
  VTmEq G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC VC'. pose proof (mkBinderV _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart. cbn [subst].
  destruct (binder_typing _ _ _ _ _ _ _ _ _ _ (mkBinderV _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  pose proof (VCst_esc _ _ _ _ _ _ _ VA1 VC Hw Hp Vl) as C1.
  pose proof (VCst_esc _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr) as C2.
  pose proof (ty_fallform_adm _ _ _ _ _ HA1 HB1 C1) as TX.
  pose proof (ty_fallform_adm _ _ _ _ _ HA2 HB2 C2) as TY.
  pose proof (cong_fall _ _ _ _ _ _ _ HA12 HB12 (tyeq_phase_sharp _ _ _ _ _ C1) (tyeq_phase_sharp _ _ _ _ _ C2)) as TXY.
  destruct (Fall_LR' D kA k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) C1 (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X Ha Hb. exact (Cst_fam _ _ _ _ _ _ _ VA1 VC Hw Hp Vl E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Fall_LR' D kA k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) C2 (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X Ha Hb. exact (Cst_fam _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr E r w a b P X Ha Hb).
    + intros E r w a P X h.
      destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro D (kpi kA k) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_fallform G A B kA k :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort k) (usort k) -> VCst G A B kA k ->
  VTm G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. apply f_cong_fall; assumption. Qed.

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
