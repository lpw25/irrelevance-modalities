(** * Fundamental lemma, layer e: the indexed join [∃].

    The type is a binder like [∀] (a constant family over a reducible2
    domain); its elements are [pack a t] or neutrals. At [¶ₑ] the witness
    of a pack is irrelevant ([∃-Irr]): two packs are reducibly equal when
    their second components are. [unpack] computes on packs ([β]) when
    the family is relevant, and otherwise reduces to its body at error
    points; either way the body premise moves the body between witnesses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReReflect MLRe NNfE
  NNfEAux NNfERen NNfESound MNf MNfHead MLReProps MLReWk MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul
  MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5 MFund6 MFund7 MFund8 MFund9 MFund10 MFundCoe.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Formation *)

Lemma LRl_exists2 l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (texists kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
     LRl2 l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl2 l D (ren r F) kA (PF D r w)) ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB ->
  LRl2 l G A k (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm2 G A k PF PG kA kB)
              (exTmEq2 G A k PF PG kA kB)).
Proof. intros. destruct l; cbn in *; apply (LRexists2 _ _ G A k kA kB F Gc PF PG); assumption. Qed.

(** The [∃] pack, explicitly: the domain and codomain families of [Π]. *)
Definition exPack2 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (texists kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                     (piPG2 D F Gc kA kB (rank (kpi kA kB))) B (texists kA kB))
         (exTm2 D (texists kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                (piPG2 D F Gc kA kB (rank (kpi kA kB))) kA kB)
         (exTmEq2 D (texists kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                  (piPG2 D F Gc kA kB (rank (kpi kA kB))) kA kB).

Lemma Ex_LR_pack2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (texists kA kB F Gc) (kpi kA kB) -> isty D (texists kA kB F' Gc') (kpi kA kB) ->
  tyeq D (texists kA kB F Gc) (texists kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl2 (rank (kpi kA kB)) D (texists kA kB F Gc) (kpi kA kB) (exPack2 D kA kB F Gc) /\
  pEq (exPack2 D kA kB F Gc) (texists kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG'2.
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
  unfold exPack2. fold l. fold PF. fold PG.
  split.
  - apply (LRl_exists2 l D (texists kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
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
      destruct (HG'2 E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma Ex_LR'2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (texists kA kB F Gc) (kpi kA kB) -> isty D (texists kA kB F' Gc') (kpi kA kB) ->
  tyeq D (texists kA kB F Gc) (texists kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (kpi kA kB)) D (texists kA kB F Gc) (kpi kA kB) P /\ pEq P (texists kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hc Hi Hi' Heq HF HG HG'2. destruct (notP_dec2 (kpi kA kB)) as [Hk|Hk].
  - destruct (Ex_LR_pack2 D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG'2) as [X E].
    exists (exPack2 D kA kB F Gc). split; assumption.
  - rewrite Hk in *. apply prop_LR2; assumption.
Qed.

Lemma f_cong_exists2 G A A' B B' kA k :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k ->
  VTmEq2 G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC VC'. pose proof (mkBinderV2 _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart2. cbn [subst].
  destruct (binder_typing2 _ _ _ _ _ _ _ _ _ _ (mkBinderV2 _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA1 VC Hw Hp Vl) as C1.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr) as C2.
  pose proof (ty_existsform _ _ _ _ _ HA1 HB1 (tyeq_phase_sharp _ _ _ _ _ C1)) as TX.
  pose proof (ty_existsform _ _ _ _ _ HA2 HB2 (tyeq_phase_sharp _ _ _ _ _ C2)) as TY.
  pose proof (cong_exists _ _ _ _ _ _ _ HA12 HB12 (tyeq_phase_sharp _ _ _ _ _ C1) (tyeq_phase_sharp _ _ _ _ _ C2)) as TXY.
  destruct (Ex_LR'2 D kA k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) C1 (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X Ha Hb. exact (Cst_fam2 _ _ _ _ _ _ _ VA1 VC Hw Hp Vl E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Ex_LR'2 D kA k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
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

Lemma f_existsform2 G A B kA k :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) -> VCst2 G A B kA k ->
  VTm2 G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. apply f_cong_exists2; assumption. Qed.

Lemma f_tycong_exists2 G A A' B B' kA k : VTyEq2 G A A' kA -> VTyEq2 (evar A kA :: G) B B' k ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k -> VTyEq2 G (texists kA k A B) (texists kA k A' B') (kpi kA k).
Proof. intros VA VB VC VC'. apply f_tyeq_decode2, f_cong_exists2; try apply VTyEq_code2; assumption. Qed.

Lemma VTy_exists2 G A B kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTy2 G (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC.
  exact (VTyEq_VTy2 _ _ _ _ (f_tycong_exists2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB) VC VC)).
Qed.

(** The syntactic premises at a substitution. *)
Lemma ex_syn2 G A B kA k D s : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (erestr Pc :: elock Msharp :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
       (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  splits2; [exact HiA | exact HiB | exact (tyeq_phase_sharp _ _ _ _ _ (VCst_esc2 _ _ _ _ _ _ _ VA VC Hw Hp V))].
Qed.

Lemma ex_pack_at2 G A kA B k D s : notP (kpi kA k) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank (kpi kA k)) D (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)
      (exPack2 D kA k (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (VCst_esc2 _ _ _ _ _ _ _ VA VC Hw Hp V) as Cs.
  pose proof (decode _ _ _ (ty_existsform _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB)
                              (tyeq_phase_sharp _ _ _ _ _ Cs))) as Hi.
  refine (proj1 (Ex_LR_pack2 D kA k _ _ _ _ Hw Hp Hk HiA HiB Cs Hi Hi (tyeq_refl _ _ _ Hi) _ _ _)).
  - intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w).
  - intros E r w a b P X Ha Hb. exact (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp V E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
Qed.

(** ** Packs *)

Lemma VTm_ren_in2 G a a' A k D s s' E r L P : VTmEq2 G a a' A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  wren E r D -> rank k <= L -> LRl2 L E (ren r (subst s A)) k P -> pTmEq P (ren r (subst s a)) (ren r (subst s' a')).
Proof.
  intros Va Hw Hp V w HL X. rewrite !ren_subst in *.
  exact (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk2 _ _ _ _ _ _ w V) HL X).
Qed.

Lemma ren_subst_inst12 r s B a : ren r (subst s (inst1 B a)) = inst1 (ren (upr r) (subst (ups s) B)) (ren r (subst s a)).
Proof. rewrite subst_inst1, ren_inst1. reflexivity. Qed.

(** The witnesses of two valid packs (equal second components), at every world. *)
Lemma pack_wit2 G A B a a' t t' kA k D s s' :
  notP (kpi kA k) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTm2 G a A kA -> VTm2 G a' A kA -> VTmEq2 G t t' (inst1 B a) k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  exWitEq D (piPF2 D (subst s A) kA (rank (kpi kA k))) (piPG2 D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)))
    (subst s a) (subst s t) (subst s' a') (subst s' t').
Proof.
  intros Hk VA VB VC Va Va' Vt Hw Hp V E r w.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (HPF E r w) as [PA (XA & EA)].
  pose proof (VTm_ren_in2 _ _ _ _ _ _ _ _ _ _ _ _ Va Hw Hp V w (le_n _) XA) as Ha.
  pose proof (VTm_ren_in2 _ _ _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V w (le_n _) XA) as Ha'.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Ha) as [ha0 _].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Ha') as [_ ha0'].
  pose proof (PE_tm12 _ _ _ EA ha0) as ha. pose proof (PE_tm12 _ _ _ EA ha0') as ha'.
  exists ha, ha'.
  destruct (HPG E r w _ ha) as [R (XR & ER)]. destruct (HPG E r w _ ha') as [R' (XR' & ER')].
  assert (XR0 : LRl2 (rank k) E (ren r (subst s (inst1 B a))) k R) by (rewrite ren_subst_inst12; exact XR).
  pose proof (VTm_ren_in2 _ _ _ _ _ _ _ _ _ _ _ _ Vt Hw Hp V w (le_n _) XR0) as Ht.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR Ht) as [ht ht'].
  destruct (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp Vl E r w _ _ PA XA ha0 ha0') as [Q (YQ & EQ)].
  pose proof (LRl_irrel2 _ _ _ _ _ _ XR YQ) as RQ.
  pose proof (LRl_conv2 _ _ _ _ _ _ _ YQ XR' EQ) as QR'.
  splits2.
  - exact (PE_tm12 _ _ _ ER ht).
  - apply (PE_tm12 _ _ _ ER'). apply (PE_tm12 _ _ _ QR'). apply (PE_tm12 _ _ _ RQ). exact ht'.
  - exact (PE_tmeq12 _ _ _ _ ER Ht).
Qed.

(** The constancy premise at the identity world. *)
Lemma cst_at2 G A B kA k D s PA a b : VTy2 G A kA -> VCst2 G A B kA k -> wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA b ->
  exists Q, LRl2 (rank k) D (inst1 (subst (ups s) B) a) k Q /\ pEq Q (inst1 (subst (ups s) B) b).
Proof.
  intros VA VC Hw Hp V XA ha hb. pose proof (wren_id _ Hw) as wid.
  assert (XA0 : LRl2 (rank kA) D (ren (fun n => n) (subst s A)) kA PA) by (rewrite ren_id; exact XA).
  destruct (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp V D _ wid _ _ PA XA0 ha hb) as [Q (Y & E)].
  rewrite ren_upr_id2 in Y, E. exists Q. split; assumption.
Qed.

Lemma pack_typ2 G A B a t kA k D s : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTm2 G a A kA -> VTm2 G t (inst1 B a) k -> wf D -> haspred D Pe -> VSubEq2 D s s G ->
  typ D (tpack kA k (subst s a) (subst s t)) (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k).
Proof.
  intros VA VB VC Va Vt Hw Hp V.
  destruct (ex_syn2 _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vt Hw Hp V) as (Tt & _). rewrite subst_inst1 in Tt.
  exact (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt).
Qed.

(** Two packs with equal second components are equal, whatever their witnesses. *)
Lemma f_pack_irr2 G A B a a' t t' kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTm2 G a A kA -> VTm2 G a' A kA -> VTmEq2 G t t' (inst1 B a) k ->
  VTmEq2 G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Va' Vt.
  pose proof (VTy_exists2 _ _ _ _ _ VA VB VC) as VE.
  pose proof (f_cst_inst2 _ _ _ _ _ _ _ VA VC Va Va' VB) as Vaa'.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vt) Vaa') as Vt'.
  vstart2. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (VE D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0 |- *.
  pose proof (pack_typ2 _ _ _ _ _ _ _ _ _ VA VB VC Va (VTmEq_refl_l2 _ _ _ _ _ Vt) Hw Hp Vl) as TP.
  pose proof (pack_typ2 _ _ _ _ _ _ _ _ _ VA VB VC Va' Vt' Hw Hp Vr) as TP'.
  pose proof (ty_conv _ _ _ _ _ TP' (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ X0 E0))) as TP''.
  destruct (ex_syn2 _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va' Hw Hp V) as (_ & Ta' & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vt Hw Hp V) as (Tt & _ & Ett). rewrite subst_inst1 in Tt, Ett.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA)) as [ha _].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V (le_n _) XA)) as [_ ha'].
  destruct (cst_at2 _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha ha') as [Q0 (Y0 & EQ0)].
  pose proof (eq_conv _ _ _ _ _ _ Ett (LRl_escEq2 _ _ _ _ _ _ Y0 EQ0)) as Ett'.
  assert (TPP : tmeq D (tpack kA k (subst s a) (subst s t)) (tpack kA k (subst s' a') (subst s' t'))
                  (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)).
  { eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs Ta Ta' Tt)|].
    exact (cong_pack _ _ _ _ _ _ _ _ _ HiA HiB Cs (eq_refl' _ _ _ _ Ta') Ett'). }
  destruct (rel_dec2 (kpi kA k)) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TP TP'' TPP)]. }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (ex_pack_at2 _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as EI.
  exists (exPack2 D kA k (subst s A) (subst (ups s) B)). splits2; [exact EI | exact (pEq_irr2 _ _ _ _ _ _ _ X0 EI E0) |].
  unfold exPack2. cbn [pTmEq]. unfold exTmEq2. splits2; [exact TP | exact TP'' | exact TPP |].
  intros _. exists (tpack kA k (subst s a) (subst s t)), (tpack kA k (subst s' a') (subst s' t')).
  splits2; [apply redTm_refl2; exact TP | apply redTm_refl2; exact TP'' |].
  left. do 4 eexists. splits2; [reflexivity | reflexivity |].
  exact (pack_wit2 _ _ _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Va Va' Vt Hw Hp V).
Qed.

Lemma f_cong_pack2 G A B a a' t t' kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTmEq2 G a a' A kA -> VTmEq2 G t t' (inst1 B a) k ->
  VTmEq2 G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Vt.
  exact (f_pack_irr2 _ _ _ _ _ _ _ _ _ VA VB VC (VTmEq_refl_l2 _ _ _ _ _ Va) (VTmEq_refl_r2 _ _ _ _ _ Va) Vt).
Qed.

Lemma f_pack2 G A B a t kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTm2 G a A kA -> VTm2 G t (inst1 B a) k -> VTm2 G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vt. exact (f_cong_pack2 _ _ _ _ _ _ _ _ _ VA VB VC Va Vt). Qed.

Lemma f_exists_irr2 G A B a b t kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTm2 G a A kA -> VTm2 G b A kA -> VTm2 G t (inst1 B a) k ->
  VTmEq2 G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vb Vt. exact (f_pack_irr2 _ _ _ _ _ _ _ _ _ VA VB VC Va Vb Vt). Qed.

(** ** [unpack] *)

(** Validity of the body premise [Γ, i, j, x : B(i), ¶ ⊢ c(i, x) ≡ c(j, x)]
    (under a phase the [♯]-lock is invisible). *)
Definition VBody2 G A B C c kA k kC : Prop :=
  VTmEq2 (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC.

Lemma sub_uprS2 t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr S) X) = subst (scons t (scons a1 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_uprS22 t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr (upr S)) X) = subst (scons t (scons a2 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_packI2 t a s kA k C : subst (scons t (scons a s)) (subst (packI kA k) C) = inst1 (subst (ups s) C) (tpack kA k a t).
Proof. rewrite <- subst_scons2, subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sub_two2 s c a t : subst (scons t (scons a s)) c = inst2 (subst (ups (ups s)) c) a t.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; var_case. Qed.

Lemma VSubEq_two2 G A B kA k D s s' a a' t t' PA PB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl2 (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  VSubEq2 D (scons t (scons a s)) (scons t' (scons a' s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA Ha XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr2 _ _ _ _ _ _ _ _ XA XA1 Ha)) as V1.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl2 (rank k) D (subst (scons a s) B) k PB) by (rewrite subst_scons2; exact XB).
  exact (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XB1 XB2 EB1 (pTmEq_irr2 _ _ _ _ _ _ _ _ XB' XB1 Ht)).
Qed.

Lemma VSubEq_body2 G A B kA k D s s' a1 a1' a2 a2' t t' PA PB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl2 (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  VSubEq2 D (scons t (scons a2 (scons a1 s))) (scons t' (scons a2' (scons a1' s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA H1 H2 XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr2 _ _ _ _ _ _ _ _ XA XA1 H1)) as V1.
  assert (XA1' : LRl2 (rank kA) D (subst (scons a1 s) (wk A)) kA PA1) by (rewrite subst_wk12, shift_scons2; exact XA1).
  assert (XA2' : LRl2 (rank kA) D (subst (scons a1' s') (wk A)) kA PA2) by (rewrite subst_wk12, shift_scons2; exact XA2).
  assert (EA1' : pEq PA1 (subst (scons a1' s') (wk A))) by (rewrite subst_wk12, shift_scons2; exact EA1).
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 XA1' XA2' EA1' (pTmEq_irr2 _ _ _ _ _ _ _ _ XA XA1 H2)) as V2.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl2 (rank k) D (subst (scons a1 s) B) k PB) by (rewrite subst_scons2; exact XB).
  assert (XB1' : LRl2 (rank k) D (subst (scons a2 (scons a1 s)) (wk B)) k PB1)
    by (rewrite subst_wk12, shift_scons2; exact XB1).
  assert (XB2' : LRl2 (rank k) D (subst (scons a2' (scons a1' s')) (wk B)) k PB2)
    by (rewrite subst_wk12, shift_scons2; exact XB2).
  assert (EB1' : pEq PB1 (subst (scons a2' (scons a1' s')) (wk B))) by (rewrite subst_wk12, shift_scons2; exact EB1).
  split; [exact (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V2 XB1' XB2' EB1' (pTmEq_irr2 _ _ _ _ _ _ _ _ XB' XB1 Ht))
         | apply hp_erase; exact Hp].
Qed.

(** The body at two witnesses: [c(a₁, t) ≡ c(a₂', t')]. *)
Lemma body_move2 G A B C c kA k kC D s s' a1 a1' a2 a2' t t' PA PB :
  VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VBody2 G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl2 (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  exists Q, LRl2 (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a1 t)) kC Q /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a1 t) (inst2 (subst (ups (ups s')) c) a2' t').
Proof.
  intros VA VB Vb Hw Hp V XA H1 H2 XB Ht.
  destruct (Vb D _ _ Hw Hp (VSubEq_body2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA H1 H2 XB Ht))
    as [Q (Y & _ & HQ)].
  rewrite sub_uprS2, sub_packI2 in Y. rewrite sub_uprS2, sub_uprS22, !sub_two2 in HQ.
  exists Q. split; assumption.
Qed.

(** The body against another body at the same arguments. *)
Lemma body_pair2 G A B C c c' kA k kC D s s' a a' t t' PA PB :
  VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VTmEq2 (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl2 (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists Q, LRl2 (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a t)) kC Q /\
    pEq Q (inst1 (subst (ups s') C) (tpack kA k a' t')) /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a t) (inst2 (subst (ups (ups s')) c') a' t').
Proof.
  intros VA VB Vc Hw Hp V XA Ha XB Ht.
  destruct (Vc D _ _ Hw Hp (VSubEq_two2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA Ha XB Ht)) as [Q (Y & E & HQ)].
  rewrite sub_packI2 in Y, E. rewrite !sub_two2 in HQ.
  exists Q. splits2; assumption.
Qed.

(** ** Escapes of the premises of [unpack] at a substitution *)

Lemma ren_uprS2_subst2 s t : ren (upr (upr S)) (subst (ups (ups s)) t) = subst (ups (ups (ups s))) (ren (upr (upr S)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

Lemma VSubEq_up22 G A B kA k D s s' FA FB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar FB k :: evar FA kA :: D) /\ haspred (evar FB k :: evar FA kA :: D) Pe /\
  VSubEq2 (evar FB k :: evar FA kA :: D) (ups (ups s)) (ups (ups s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok2 D _ _ Hw Hp HFA) as [Hw1 Hp1]. destruct (ext_ok2 _ _ _ Hw1 Hp1 HFB) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  splits2; [exact Hw2 | exact Hp2 | exact (VSubEq_up2 _ _ _ _ _ _ _ VB Hw1 Hp1 W1 HFB HB)].
Qed.

Lemma VSubEq_up32 G A B kA k D s s' FA FB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) /\ haspred (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) Pe /\
  VSubEq2 (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) (ups (ups (ups s))) (ups (ups (ups s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok2 D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  assert (HAw : tyeq (evar FA kA :: D) (subst (ups s) (wk A)) (wk FA) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ A kA VA) Hw1 Hp1 W1 HwA HAw) as W2.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  destruct (ext_ok2 _ _ _ Hw2 Hp2 HwB) as [Hw3 Hp3].
  assert (HBw : tyeq (evar (wk FA) kA :: evar FA kA :: D) (subst (ups (ups s)) (wk B)) (wk FB) k)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (f_isty_wk2 _ _ _ (wk A) kA VB) Hw2 Hp2 W2 HwB HBw) as W3.
  splits2; [exact Hw3 | exact Hp3 | split; [exact W3 | apply hp_erase; exact Hp3]].
Qed.

(** The body premise at a substitution, over domains equal to the substituted ones. *)
Lemma body_esc2 G A B C c kA k kC D s s' FA FB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VBody2 G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (ups (ups s)) c)) (ren (upr (upr S)) (subst (ups (ups s')) c))
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up32 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw3 Hp3 W3) as (_ & _ & T).
  rewrite <- ren_uprS_subst, <- ren_uprS2_subst2, <- ren_uprS_subst, subst_packI in T.
  apply tmeq_phase_sharp. apply eq_wkr. exact T.
Qed.

(** The type of the body premise, at two substitutions. *)
Lemma body_ty_esc2 G A B C c kA k kC D s s' FA FB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VBody2 G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) (ren (upr S) (subst (packI kA k) (subst (ups s') C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up32 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTyEq_at2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ (VTm_VTy2 _ _ _ _ _ Vb)) Hw3 Hp3 W3) as [_ (_ & _ & _ & _ & _ & T)].
  rewrite <- !ren_uprS_subst, !subst_packI in T.
  apply tyeq_phase_sharp. apply tyeq_wkr. exact T.
Qed.

Lemma c_esc2 G A B C c c' kA k kC D s s' FA FB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  VTmEq2 (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (packI kA k) (subst (ups s) C)) kC /\
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC /\
  tmeq (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC.
Proof.
  intros VA VB Vc Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up22 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw2 & Hp2 & W2).
  pose proof (VTm_esc2 _ _ _ _ _ _ _ _ Vc Hw2 Hp2 W2) as T. rewrite subst_packI in T. exact T.
Qed.

(** The motive at a substitution. *)
Lemma C_esc2 G E C C' kE kC D s s' F : VTy2 G E kE -> VTyEq2 (evar E kE :: G) C C' kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G -> isty D F kE -> tyeq D (subst s E) F kE ->
  isty (evar F kE :: D) (subst (ups s) C) kC /\ isty (evar F kE :: D) (subst (ups s') C') kC /\
  tyeq (evar F kE :: D) (subst (ups s) C) (subst (ups s') C') kC.
Proof.
  intros VE VC Hw Hp V HF HEF.
  destruct (ext_ok2 D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VE Hw Hp V HF HEF) as W.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VC Hw1 Hp1 W) as [_ (_ & _ & _ & H1 & H2 & H3)]. splits2; assumption.
Qed.

(** ** Semantic packs *)

(** Packs whose second components are reducibly equal are reducibly equal. *)
Lemma pack_rel2 G A B kA k D s s' a a' t t' PA PB : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  LRl2 (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA a' ->
  LRl2 (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists P, LRl2 (rank (kpi kA k)) D (subst s (texists kA k A B)) (kpi kA k) P /\
    pEq P (subst s' (texists kA k A B)) /\ pTmEq P (tpack kA k a t) (tpack kA k a' t').
Proof.
  intros VA VB VC Hw Hp V XA ha ha' XB Ht.
  pose proof (VTy_exists2 _ _ _ _ _ VA VB VC) as VE. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VE D s s' Hw Hp V) as [P0 (X0 & E0)]. exists P0. split; [exact X0|]. split; [exact E0|].
  cbn [subst] in X0.
  destruct (ex_syn2 _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha') as Ta'.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XB Ht) as [ht ht'].
  pose proof (LRl_escTm2 _ _ _ _ _ _ XB ht) as Tt. pose proof (LRl_escTm2 _ _ _ _ _ _ XB ht') as Tt0.
  pose proof (LRl_escTmEq2 _ _ _ _ _ _ _ XB Ht) as Ett.
  destruct (cst_at2 _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha ha') as [Q (YQ & EQ)].
  pose proof (LRl_escEq2 _ _ _ _ _ _ YQ EQ) as Eaa.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt) as TP.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta' (ty_conv _ _ _ _ _ Tt0 Eaa)) as TP'.
  assert (TPP : tmeq D (tpack kA k a t) (tpack kA k a' t') (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)).
  { eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs Ta Ta' Tt)|].
    exact (cong_pack _ _ _ _ _ _ _ _ _ HiA HiB Cs (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ett Eaa)). }
  destruct (rel_dec2 (kpi kA k)) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TP TP' TPP)].
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (ex_pack_at2 _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as EI.
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ EI X0).
  unfold exPack2. cbn [pTmEq]. unfold exTmEq2. splits2; [exact TP | exact TP' | exact TPP |].
  intros _. exists (tpack kA k a t), (tpack kA k a' t').
  splits2; [apply redTm_refl2; exact TP | apply redTm_refl2; exact TP' |].
  left. do 4 eexists. splits2; [reflexivity | reflexivity |].
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  intros E r w.
  destruct (LRl_wk2 _ _ _ _ _ XA _ _ w) as [PA1 (XA1 & _ & WA & _)].
  destruct (LRl_wk2 _ _ _ _ _ XB _ _ w) as [PB1 (XB1 & _ & WB & WBe)].
  rewrite ren_inst1 in XB1.
  destruct (HPF E r w) as [PF (XF & EF)].
  pose proof (LRl_irrel2 _ _ _ _ _ _ XF XA1) as EFA.
  assert (h : pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) E r w) (ren r a))
    by (apply (PE_tm12 _ _ _ EF), (PE_tm22 _ _ _ EFA), WA; exact ha).
  assert (h' : pTm (piPF2 D (subst s A) kA (rank (kpi kA k)) E r w) (ren r a'))
    by (apply (PE_tm12 _ _ _ EF), (PE_tm22 _ _ _ EFA), WA; exact ha').
  exists h, h'.
  destruct (HPG E r w _ h) as [R (XR & ER)]. destruct (HPG E r w _ h') as [R' (XR' & ER')].
  pose proof (WBe _ _ Ht) as Ht1.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XB1 XR Ht1) as Ht2.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR Ht2) as [h1 h2].
  destruct (Cst_fam2 _ _ _ _ _ _ _ VA VC Hw Hp Vl E r w _ _ PF XF (PE_tm22 _ _ _ EF h) (PE_tm22 _ _ _ EF h'))
    as [Q1 (Y1 & E1)].
  pose proof (LRl_conv2 _ _ _ _ _ _ _ Y1 XR' E1) as C1.
  pose proof (LRl_irrel2 _ _ _ _ _ _ XR Y1) as C0.
  splits2.
  - exact (PE_tm12 _ _ _ ER h1).
  - apply (PE_tm12 _ _ _ ER'), (PE_tm12 _ _ _ C1), (PE_tm12 _ _ _ C0). exact h2.
  - exact (PE_tmeq12 _ _ _ _ ER Ht2).
Qed.

(** [C(pack i x)] at reducibly equal arguments. *)
Lemma packI_VSubEq2 G A B kA k D s s' : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' (evar B k :: evar A kA :: G) ->
  VSubEq2 D (scons (tpack kA k (s 1) (s 0)) (shift2 (shift2 s))) (scons (tpack kA k (s' 1) (s' 0)) (shift2 (shift2 s')))
    (evar (texists kA k A B) (kpi kA k) :: G).
Proof.
  intros VA VB VC Hw Hp V. destruct V as [[V0 EA] EB].
  destruct EA as [PA [PA' (XA & XA' & EA & Ha)]]. destruct EB as [PB [PB' (XB & XB' & EB & Ht)]].
  pose proof (VTy_exists2 _ _ _ _ _ VA VB VC) as VE.
  assert (XB0 : LRl2 (rank k) D (inst1 (subst (ups (shift2 (shift2 s))) B) (s 1)) k PB).
  { rewrite <- subst_scons2. replace (subst (scons (s 1) (shift2 (shift2 s))) B) with (subst (shift2 s) B)
      by (apply subst_ext; intros [|n]; reflexivity). exact XB. }
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Ha) as [ha ha'].
  (* the right element is reducible2 in the left domain *)
  destruct (pack_rel2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB VC Hw Hp V0 XA ha ha' XB0 Ht) as [P (X & E & H)].
  destruct (VE D _ _ Hw Hp (VSubEq_refl_r2 _ _ _ _ V0)) as [P' (X' & _)].
  exact (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V0 X X' E H).
Qed.

Lemma subst_packI_any2 s kA k C :
  subst s (subst (packI kA k) C) = subst (scons (tpack kA k (s 1) (s 0)) (shift2 (shift2 s))) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_eq2 G A B C C' kA k kC : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTyEq2 (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTyEq2 (evar B k :: evar A kA :: G) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros VA VB VC VCC. vstart2. rewrite !subst_packI_any2.
  exact (VCC D _ _ Hw Hp (packI_VSubEq2 _ _ _ _ _ _ _ _ VA VB VC Hw Hp V)).
Qed.

(** ** Reduction of [unpack] *)

Lemma errt_typ2 D X k : haspred D Pe -> wf D -> isty D X k -> typ D (errt k X) X k.
Proof.
  intros Hp Hw HX. unfold errt. apply ty_exfalso; [| exact HX].
  apply prop_star_c; [apply hp_erase; exact Hp | apply decode, ty_emptyform; exact Hw].
Qed.

Lemma exirr_nonrel2 k : exirr phe k = true -> ~ rel k.
Proof. destruct k; cbn; intros H; [discriminate | intros [] | intros []]. Qed.

Lemma exirr_rel2 k : exirr phe k = false -> rel k.
Proof. destruct k; cbn; intros H; [exact I | discriminate | discriminate]. Qed.

Lemma nonrel_kpi2 kA k : ~ rel k -> ~ rel (kpi kA k).
Proof. destruct k; cbn; tauto. Qed.

Lemma unpack_reds2 ph kA k kC A B C c e e' : exirr ph k = false -> reds ph e e' ->
  reds ph (tunpack kA k kC A B C c e) (tunpack kA k kC A B C c e').
Proof. intros Hk. induction 1; [constructor | econstructor; [apply r_unpack; eassumption | assumption]]. Qed.

Lemma ne_unpack2 kA k kC A B C c e : exirr phe k = false -> neutral phe e -> neutral phe (tunpack kA k kC A B C c e).
Proof.
  intros Hk [Hw Hc]. split; [| intros []]. cbn. split; [exact Hk|]. split; [exact Hw|].
  destruct e; try exact I. apply Hc. exact I.
Qed.

(** [C(m)] at equal elements of [∃]. *)
Lemma ex_motive2 G E C kE kC D s m m' PE : VTy2 (evar E kE :: G) C kC ->
  wf D -> haspred D Pe -> VSubEq2 D s s G -> LRl2 (rank kE) D (subst s E) kE PE -> pTmEq PE m m' ->
  exists Pc, LRl2 (rank kC) D (inst1 (subst (ups s) C) m) kC Pc /\ pEq Pc (inst1 (subst (ups s) C) m').
Proof.
  intros VC Hw Hp V XE H.
  pose proof (VSubEq_ext2 D s s G E kE _ _ _ _ V XE XE (LRl_tyrefl2 _ _ _ _ _ XE) H) as Vw.
  destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons2 in XP, EP. exists P. split; assumption.
Qed.

Lemma inst_tyeq2 D X k Ch kC e e' : haspred D Pe -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k -> tyeq D (inst1 Ch e) (inst1 Ch e') kC.
Proof. intros. apply tyeq_decode. eapply inst_cong_code; eassumption. Qed.

(** The irrelevant reduction of [unpack] is an equality. *)
Lemma unpack_irr_eq2 D A B C c e kA k kC : haspred D Pe -> wf D -> exirr phe k = true ->
  isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ (evar B k :: evar A kA :: D) c (subst (packI kA k) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ D e (texists kA k A B) (kpi kA k) ->
  tmeq D (tunpack kA k kC A B C c e) (unpackirr kA k A B c) (inst1 C e) kC.
Proof.
  intros Hp Hw Hk HA HB Cs HC Tc Bc Te. unfold unpackirr.
  pose proof (errt_typ2 _ _ _ Hp Hw HA) as Ta0.
  pose proof (isty_subst _ _ _ _ _ _ HB Ta0) as HBa.
  pose proof (errt_typ2 _ _ _ Hp Hw HBa) as Tt0.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Cs Ta0 Tt0) as TP.
  pose proof (decode _ _ _ (ty_existsform _ _ _ _ _ (isty_code_e _ _ _ Hp HA)
                              (isty_code_e _ _ _ (proj2 (ext_ok2 _ _ _ Hw Hp HA)) HB) Cs)) as HE.
  pose proof (nonrel_irr2 _ _ _ _ _ (nonrel_kpi2 _ _ (exirr_nonrel2 _ Hk)) Hp HE Te TP) as Ep.
  pose proof (inst_tyeq2 _ _ _ _ _ _ _ Hp HE HC Ep Te TP) as SI.
  eapply Typing.eq_trans.
  - exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) Cs Cs (tyeq_refl _ _ _ HC)
             (eq_refl' _ _ _ _ Tc) Bc Bc Ep).
  - eapply eq_conv; [exact (exists_beta _ _ _ _ _ _ _ _ _ _ HA HB Cs HC Tc Bc Ta0 Tt0) | apply tyeq_sym; exact SI].
Qed.

Lemma tyeq_uprS2 D FA FB kA k X Y kC : wf D -> haspred D Pe -> isty D FA kA -> isty (evar FA kA :: D) FB k ->
  tyeq (evar FB k :: evar FA kA :: D) X Y kC ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) X) (ren (upr S) Y) kC.
Proof.
  intros Hw Hp HFA HFB H.
  destruct (ext_ok2 D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok2 _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  pose proof (wren_wk1 _ _ _ Hw2) as w1.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  pose proof (wren_up_isty _ _ _ _ _ HwB w1) as w2.
  apply tyeq_phase_sharp, tyeq_wkr. exact (ren_tyeq _ _ _ _ _ _ H w2).
Qed.

(** The witness of a reducible2 pack, at the identity world. *)
Lemma exWitEq_at2 G A B kA k D s a t b u : notP (kpi kA k) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  exWitEq D (piPF2 D (subst s A) kA (rank (kpi kA k))) (piPG2 D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)))
    a t b u ->
  exists PA PB, LRl2 (rank kA) D (subst s A) kA PA /\ pTm PA a /\ pTm PA b /\
    LRl2 (rank k) D (inst1 (subst (ups s) B) a) k PB /\ pTmEq PB t u.
Proof.
  intros Hk VA VB Hw Hp V W. pose proof (wren_id _ Hw) as wid.
  destruct (W D _ wid) as [h [h' (_ & _ & E)]].
  destruct (pi_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as [HPF HPG].
  destruct (HPF D _ wid) as [PA (XA & EA)].
  destruct (HPG D _ wid _ h) as [R (XR & ER)].
  pose proof (PE_tm22 _ _ _ EA h) as ha. pose proof (PE_tm22 _ _ _ EA h') as hb.
  pose proof (PE_tmeq22 _ _ _ _ ER E) as Et.
  rewrite ren_id in XA, ha, hb. rewrite ren_upr_id2, ren_id in XR. rewrite !ren_id in Et.
  exists PA, R. splits2; assumption.
Qed.

(** The error points are reflected neutrals. *)
Lemma errt_neNf22 l D X Y k P : haspred D Pe -> wf D -> LRl2 l D X k P -> tyeq D X Y k -> rel k ->
  neNf2 D (errt k X) (errt k X) Y.
Proof.
  intros Hp Hw XP E Hk. destruct (LRl_code_eq2 _ _ _ _ _ XP _ (LRl_tyrefl2 _ _ _ _ _ XP)) as (v & Hv & _).
  assert (Ts : typ D tstar tempty kP)
    by (apply prop_star_c; [apply hp_erase; exact Hp | apply decode, ty_emptyform; exact Hw]).
  exists (texfalso k v tstar), X, k, X, k. unfold errt.
  splits2; try exact Hk; try (apply nfneE_exfalso; assumption); exact (tyeqc_rel _ _ _ _ Hk E).
Qed.

(** ** [unpack]: congruence *)

Lemma f_cong_unpack2 G A A' B B' C C' c c' e e' kA k kC :
  VTyEq2 G A A' kA -> VTyEq2 (evar A kA :: G) B B' k -> VCst2 G A B kA k -> VCst2 G A' B' kA k ->
  VTyEq2 (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTmEq2 (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VBody2 G A B C c kA k kC -> VBody2 G A B C c' kA k kC ->
  VTmEq2 G e e' (texists kA k A B) (kpi kA k) ->
  VTmEq2 G (tunpack kA k kC A B C c e) (tunpack kA k kC A' B' C' c' e') (inst1 C e) kC.
Proof.
  intros VAA VBB VC1 VC2 VCC Vc Vb Vb' Ve.
  pose proof (VTyEq_VTy2 _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r2 _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_VTy2 _ _ _ _ VBB) as VB.
  pose proof (f_ctxconv_ty2 _ _ _ _ _ _ (VTyEq_VTy_r2 _ _ _ _ VBB) VAA) as VB'.
  pose proof (VTy_exists2 _ _ _ _ _ VA VB VC1) as VE.
  pose proof (VTy_exists2 _ _ _ _ _ VA' VB' VC2) as VE'.
  pose proof (f_tycong_exists2 _ _ _ _ _ _ _ VAA VBB VC1 VC2) as VEE.
  pose proof (VTyEq_VTy2 _ _ _ _ VCC) as VC.
  pose proof (packI_eq2 _ _ _ _ _ _ _ _ VA VB VC1 VCC) as VCp.
  pose proof (f_ctxconv_tyeq2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ (VTyEq_VTy_r2 _ _ _ _ VCC)) VEE) as VCC'.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VC (VTmEq_refl_l2 _ _ _ _ _ Ve)) as VCt.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ VCC Ve) as VCe.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Ve) VEE) as Ve2.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vc) VCp) as Vc2.
  vstart2. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  pose proof (VSubEq_sym2 _ _ _ _ V) as Vs.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  (* the annotations *)
  destruct (ex_syn2 _ _ _ _ _ _ _ VA VB VC1 Hw Hp Vl) as (HiA & HiB & Cs1).
  destruct (ex_syn2 _ _ _ _ _ _ _ VA' VB' VC2 Hw Hp Vr) as (HiA' & HiB' & Cs2).
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAA Hw Hp V) as [_ (_ & _ & _ & _ & _ & HAA')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VAA Hw Hp Vr) as [_ (_ & _ & _ & _ & _ & HAs')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) Hw Hp Vs) as [_ (_ & _ & _ & _ & _ & HAsr)].
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok2 D _ _ Hw Hp HiA') as [Hw1' Hp1'].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as WA.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HAs') as WA'.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp Vs HiA HAsr) as WAs.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VBB Hw1 Hp1 WA) as [_ (_ & _ & _ & _ & _ & HBB')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VBB Hw1' Hp1' WA') as [_ (_ & _ & _ & _ & _ & HBs')].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VB) Hw1 Hp1 WAs) as [_ (_ & _ & _ & _ & _ & HBsr)].
  (* the ∃ types *)
  destruct (VE D s s Hw Hp Vl) as [PE (XE & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XE))) as HiE.
  destruct (VE' D s' s' Hw Hp Vr) as [PE' (XE' & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XE'))) as HiE'.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VEE Hw Hp V) as [_ (_ & _ & _ & _ & _ & HEE')].
  (* the motives *)
  destruct (C_esc2 _ _ _ _ _ _ _ _ _ _ VE VCC Hw Hp V HiE (tyeq_refl _ _ _ HiE)) as (HiC & _ & HCC').
  destruct (C_esc2 _ _ _ _ _ _ _ _ _ _ VE' VCC' Hw Hp Vr HiE' (tyeq_refl _ _ _ HiE')) as (HiC' & _ & _).
  cbn [subst] in HiE, HiE', HEE', XE, HiC, HiC', HCC'.
  (* the bodies *)
  destruct (c_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _ & Hcc').
  destruct (c_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc2 Hw Hp Vr HiA' HAs' HiB' HBs') as (Tc' & _ & _).
  pose proof (body_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  pose proof (body_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA' HAs' HiB' HBs') as Bd0'.
  destruct (VSubEq_up22 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp Vr HiA' HAs' HiB' HBs') as (Hw2' & Hp2' & W2').
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCp Hw2' Hp2' W2') as [_ (_ & _ & _ & _ & _ & HCp')].
  rewrite !subst_packI in HCp'.
  pose proof (eq_conv _ _ _ _ _ _ Bd0' (tyeq_uprS2 _ _ _ _ _ _ _ _ Hw Hp HiA' HiB' HCp')) as Bd'.
  pose proof (body_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA HAsr HiB HBsr) as Bdm0.
  pose proof (body_ty_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vs HiA HAsr HiB HBsr) as Bdt.
  pose proof (eq_conv _ _ _ _ _ _ Bdm0 Bdt) as Bdm.
  (* the scrutinees *)
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve Hw Hp V) as (Te & _ & Hee'). cbn [subst] in Te, Hee'.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Ve2 Hw Hp Vr) as (Te' & _). cbn [subst] in Te'.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Te) as TL.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Te') as TR0.
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VCe Hw Hp V) as [_ (_ & _ & _ & _ & _ & HT)]. rewrite !subst_inst1 in HT.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Cs1 Cs2 HCC' Hcc' Bd Bdm Hee') as Ecc.
  destruct (rel_dec2 kC) as [HrC|HrC]; [| exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ HrC X0 TL TR Ecc)].
  pose proof (LRl_antired2 _ _ _ _ _ X0) as AR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tc) as Rc. pose proof (eq_refl' _ _ _ _ Tc') as Rc'.
  assert (HCf : forall m, pTmEq PE m (subst s e) ->
            forall Q, LRl2 (rank kC) D (inst1 (subst (ups s) C) m) kC Q -> PackEq Q P0).
  { intros m Hm Q YQ. destruct (ex_motive2 _ _ _ _ _ _ _ _ _ _ VC Hw Hp Vl XE Hm) as [Pc (XP & EP)].
    exact (LRl_conv2 _ _ _ _ _ _ _ YQ X0 (pEq_irr2 _ _ _ _ _ _ _ XP YQ EP)). }
  destruct (exirr phe k) eqn:Ek.
  - (* irrelevant scrutinees: both sides reduce to the body at error points *)
    pose proof (exirr_nonrel2 _ Ek) as Hnk. pose proof (nonrel_kpi2 kA _ Hnk) as Hnke.
    set (x0 := errt kA (subst s A)). set (y0 := errt k (inst1 (subst (ups s) B) x0)).
    set (x1 := errt kA (subst s' A')). set (y1 := errt k (inst1 (subst (ups s') B') x1)).
    pose proof (errt_typ2 _ _ _ Hp Hw HiA) as Tx0.
    pose proof (isty_subst _ _ _ _ _ _ HiB Tx0) as HiBx0.
    pose proof (errt_typ2 _ _ _ Hp Hw HiBx0) as Ty0.
    pose proof (errt_typ2 _ _ _ Hp Hw HiA') as Tx1.
    pose proof (errt_typ2 _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB' Tx1)) as Ty1.
    pose proof (ty_conv _ _ _ _ _ Tx1 (tyeq_sym _ _ _ _ HAA')) as Tx1'.
    destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
    pose proof (refl_ne2 _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso2 _ _ _) (ne_exfalso2 _ _ _) (eq_refl' _ _ _ _ Tx0)
                  (fun Hr => errt_neNf22 _ _ _ _ _ _ Hp Hw XA (tyeq_refl _ _ _ HiA) Hr)) as hx0.
    destruct (VA' D s' s' Hw Hp Vr) as [PA1 (XA1 & _)].
    pose proof (refl_ne2 _ _ _ _ _ _ _ XA Tx1' Tx1' (ne_exfalso2 _ _ _) (ne_exfalso2 _ _ _) (eq_refl' _ _ _ _ Tx1')
                  (fun Hr => errt_neNf22 _ _ _ _ _ _ Hp Hw XA1 (tyeq_sym _ _ _ _ HAA') Hr)) as hx1.
    pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) hx0) as Vx0.
    destruct (VB D _ _ Hw Hp Vx0) as [PB (XB & _)]. rewrite subst_scons2 in XB.
    destruct (cst_at2 _ _ _ _ _ _ _ _ _ _ VA VC1 Hw Hp Vl XA (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA hx0))
                (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA hx1))) as [Q0 (YQ0 & EQ0)].
    pose proof (LRl_escEq2 _ _ _ _ _ _ YQ0 EQ0) as E01.
    pose proof (tyeq_subst _ _ _ _ _ _ _ HBB' Tx1') as E11.
    pose proof (ty_conv _ _ _ _ _ Ty1 (tyeq_sym _ _ _ _ (tyeq_trans _ _ _ _ _ E01 E11))) as Ty1'.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XB Ty0 Ty1' (nonrel_irr2 _ _ _ _ _ Hnk Hp HiBx0 Ty0 Ty1')) as Hy01.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XB Hy01) as [hy0 _].
    destruct (body_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl XA hx0 XB
                (LRl_tmrefl2 _ _ _ _ _ _ XB hy0)) as [Q1 (Y1 & _ & H1)].
    destruct (body_move2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp V XA hx0 hx1 XB Hy01)
      as [Q2 (Y2 & H2)].
    pose proof (LRl_tmtrans2 _ _ _ _ _ _ _ _ Y1 H1 (pTmEq_irr2 _ _ _ _ _ _ _ _ Y2 Y1 H2)) as H12.
    pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Tx0 Ty0) as TP0.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnke XE TP0 Te (nonrel_irr2 _ _ _ _ _ Hnke Hp HiE TP0 Te)) as Hm.
    pose proof (PE_tmeq12 _ _ _ _ (HCf _ Hm _ Y1) H12) as Hmid.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 Hmid) as [h1 h2].
    assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (subst s e))
                     (inst2 (subst (ups (ups s)) c) x0 y0) (inst1 (subst (ups s) C) (subst s e)) kC).
    { unfold redTm. splits2.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - exact (unpack_irr_eq2 _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA HiB Cs1 HiC Tc Bd Te). }
    assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') (subst s' e'))
                     (inst2 (subst (ups (ups s')) c') x1 y1) (inst1 (subst (ups s) C) (subst s e)) kC).
    { unfold redTm. splits2.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TR.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
      - exact (eq_conv _ _ _ _ _ _ (unpack_irr_eq2 _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA' HiB' Cs2 HiC' Tc' Bd' Te')
                 (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 Hmid (LRl_tmsym2 _ _ _ _ _ _ _ X0 G2))).
  - (* relevant scrutinees: by their weak-head normal forms *)
    pose proof (exirr_rel2 _ Ek) as Hrk. pose proof (rel_kpi2 kA _ Hrk) as Hrke. pose proof (rel_notP2 _ Hrke) as Hke.
    pose proof (ex_pack_at2 _ _ _ _ _ _ _ Hke VA VB VC1 Hw Hp Vl) as EI.
    set (EP := exPack2 D kA k (subst s A) (subst (ups s) B)) in *.
    pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) EI) as Hs.
    pose proof Hs as Hs'. unfold EP, exPack2 in Hs'. cbn [pTmEq] in Hs'. unfold exTmEq2 in Hs'.
    destruct Hs' as (_ & _ & _ & Hrel).
    destruct (Hrel Hrke) as (vp & vq & red1 & red2 & Hc).
    pose proof red1 as (R1 & _ & Tvp & Eev). pose proof red2 as (R2 & _ & Tvq & Eeq).
    pose proof (eq_conv _ _ _ _ _ _ Eeq HEE') as Eeq'. pose proof (ty_conv _ _ _ _ _ Tvq HEE') as Tvq'.
    pose proof (inst_tyeq2 _ _ _ _ _ _ _ Hp HiE HiC Eev Te Tvp) as SI1.
    pose proof (inst_tyeq2 _ _ _ _ _ _ _ Hp HiE' HiC' Eeq' Te' Tvq') as SI2.
    pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
    destruct Hc as [(a1 & t1 & a2 & t2 & -> & -> & W) | (Nt & Nu & Hnn)].
    + (* packs *)
      destruct (exWitEq_at2 _ _ _ _ _ _ _ _ _ _ _ Hke VA VB Hw Hp Vl W) as (PA & PB & XA & ha1 & ha2 & XB & Ht12).
      pose proof (LRl_tmrefl2 _ _ _ _ _ _ XA ha1) as Ha1. pose proof (LRl_tmrefl2 _ _ _ _ _ _ XA ha2) as Ha2.
      destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XB Ht12) as [ht1 ht2].
      destruct (body_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl XA Ha1 XB
                  (LRl_tmrefl2 _ _ _ _ _ _ XB ht1)) as [Q1 (Y1 & _ & H1)].
      destruct (body_move2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp V XA Ha1 Ha2 XB Ht12)
        as [Q2 (Y2 & H2)].
      pose proof (LRl_tmtrans2 _ _ _ _ _ _ _ _ Y1 H1 (pTmEq_irr2 _ _ _ _ _ _ _ _ Y2 Y1 H2)) as H12.
      assert (hS : pTm EP (tpack kA k a1 t1)).
      { unfold EP, exPack2. cbn [pTm]. unfold exTm2. split; [exact Tvp|]. intros _. exists (tpack kA k a1 t1).
        split; [apply redTm_refl2; exact Tvp | left; exists a1, t1; split; [reflexivity|]].
        intros E r w. destruct (W E r w) as [h [h' (Hx & _ & _)]]. exists h. exact Hx. }
      pose proof (proj2 (LRl_antired2 _ _ _ _ _ EI _ _ red1 hS)) as Hew.
      pose proof (LRl_tmsym2 _ _ _ _ _ _ _ EI Hew) as Hwe.
      pose proof (PE_tmeq12 _ _ _ _ (HCf _ (pTmEq_irr2 _ _ _ _ _ _ _ _ EI XE Hwe) _ Y1) H12) as Hmid.
      destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 Hmid) as [h1 h2].
      pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha1) as Ta1. pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha2) as Ta2.
      pose proof (LRl_escTm2 _ _ _ _ _ _ XB ht1) as Tt1. pose proof (LRl_escTm2 _ _ _ _ _ _ XB ht2) as Tt2.
      destruct (cst_at2 _ _ _ _ _ _ _ _ _ _ VA VC1 Hw Hp Vl XA ha1 ha2) as [Qc (Yc & Ec)].
      pose proof (LRl_escEq2 _ _ _ _ _ _ Yc Ec) as E12.
      pose proof (tyeq_subst _ _ _ _ _ _ _ HBB' Ta2) as E22.
      pose proof (ty_conv _ _ _ _ _ Tt2 (tyeq_trans _ _ _ _ _ E12 E22)) as Tt2'.
      pose proof (ty_conv _ _ _ _ _ Ta2 HAA') as Ta2'.
      assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                                (subst s e))
                       (inst2 (subst (ups (ups s)) c) a1 t1) (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits2.
        - eapply reds_trans; [exact (unpack_reds2 _ _ _ _ _ _ _ _ _ _ Ek R1)|].
          apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
        - exact TL.
        - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
        - eapply Typing.eq_trans; [exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev)|].
          exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Ta1 Tt1)
                   (tyeq_sym _ _ _ _ SI1)). }
      assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') (subst s' e'))
                       (inst2 (subst (ups (ups s')) c') a2 t2) (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits2.
        - eapply reds_trans; [exact (unpack_reds2 _ _ _ _ _ _ _ _ _ _ Ek R2)|].
          apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
        - exact TR.
        - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
        - eapply Typing.eq_trans.
          + exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
                     (tyeq_sym _ _ _ _ HT)).
          + exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Ta2' Tt2')
                     (tyeq_sym _ _ _ _ HTw)). }
      pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
      exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 Hmid (LRl_tmsym2 _ _ _ _ _ _ _ X0 G2))).
    + (* neutrals *)
      pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Tvp) (tyeq_sym _ _ _ _ SI1)) as Tcw.
      pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Tvq') (tyeq_sym _ _ _ _ HTw))
        as Tcw'.
      pose proof (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Eev) (Typing.eq_trans _ _ _ _ _ _ Hee' Eeq)) as Eww.
      pose proof (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Cs1 Cs2 HCC' Hcc' Bd Bdm Eww)
                    (tyeq_sym _ _ _ _ SI1)) as Ecw.
      assert (Hnf : rel kC -> neNf2 D
                (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c) vp)
                (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C') (subst (ups (ups s')) c') vq)
                (inst1 (subst (ups s) C) (subst s e))).
      { intros HkC. destruct Hnn as (vn & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2).
        destruct (ext_ok2 D _ _ Hw Hp HiE) as [HwE HpE].
        pose proof (VSubEq_up2 _ _ _ _ _ _ _ VE Hw Hp V HiE (tyeq_refl _ _ _ HiE)) as WE.
        destruct (VCC _ _ _ HwE HpE WE) as [PC [QC (XC & _ & EC)]].
        destruct (LRl_code_eq2 _ _ _ _ _ XC _ EC) as (vC & HC1 & HC2).
        pose proof (nfE_ctx _ _ _ _ _ _ _ _ Hp HC2 HiE' (tyeq_sym _ _ _ _ HEE')) as HC2'.
        destruct (VSubEq_up22 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
          as (Hw2 & Hp2 & W2).
        destruct (Vc _ _ _ Hw2 Hp2 W2) as [Q (YQ & _ & HQ)]. rewrite subst_packI in YQ.
        destruct (LRl_esc_eq2 _ _ _ _ _ YQ _ _ HQ) as (vc & Hc1 & Hc2').
        pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA' HAA') as WAx.
        destruct (VTyEq_at2 _ _ _ _ _ _ _ VBB Hw1' Hp1' WAx) as [_ (_ & _ & _ & _ & _ & HBx)].
        destruct (VSubEq_up22 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HiA' HAA' HiB' HBx) as (Hw2x & Hp2x & W2x).
        destruct (VTyEq_at2 _ _ _ _ _ _ _ VCp Hw2x Hp2x W2x) as [_ (_ & _ & _ & _ & _ & HCx)].
        rewrite !subst_packI in HCx.
        pose proof (nfE_ctx2 _ _ _ _ _ _ _ _ _ _ _ _ Hp Hc2' HiA' HiB' (tyeq_sym _ _ _ _ HAA') (tyeq_sym _ _ _ _ HBx)
                      (tyeq_sym _ _ _ _ HCx)) as Hc2''.
        exists (tunpack kA k kC tstar tstar vC vc vn), (inst1 (subst (ups s) C) vp), kC,
          (inst1 (subst (ups s') C') vq), kC. splits2.
        - eapply nfneE_unpack; [exact Hv | exact Hkn | exact Ek | exact Hc | exact Tvp | exact HiA | exact HiB
                               | exact Cs1 | exact Bd | exact HC1 | exact Hc1].
        - exact HkC.
        - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact SI1.
        - eapply nfneE_unpack; [exact Hv2 | exact Hkn2 | exact Ek | exact (tyeqc_trans _ _ _ _ Hc2 (tyeqc_rel _ _ _ _ Hrke HEE'))
                               | exact Tvq' | exact HiA' | exact HiB' | exact Cs2 | exact Bd' | exact HC2' | exact Hc2''].
        - exact HkC.
        - apply (tyeqc_rel _ _ _ _ HkC). apply tyeq_sym. exact HTw. }
      pose proof (refl_ne2 _ _ _ _ _ _ _ X0 Tcw Tcw' (ne_unpack2 _ _ _ _ _ _ _ _ Ek Nt) (ne_unpack2 _ _ _ _ _ _ _ _ Ek Nu) Ecw Hnf)
        as Hn.
      destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 Hn) as [h1 h2].
      assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                                (subst s e))
                       (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c) vp)
                       (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits2; [exact (unpack_reds2 _ _ _ _ _ _ _ _ _ _ Ek R1) | exact TL | exact Tcw |].
        exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev). }
      assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') (subst s' e'))
                       (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') vq)
                       (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits2; [exact (unpack_reds2 _ _ _ _ _ _ _ _ _ _ Ek R2) | exact TR | exact Tcw' |].
        exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
                 (tyeq_sym _ _ _ _ HT)). }
      pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
      exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym2 _ _ _ _ _ _ _ X0 G2))).
Qed.

Lemma f_unpack2 G A B C c e kA k kC : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTy2 (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm2 (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody2 G A B C c kA k kC ->
  VTm2 G e (texists kA k A B) (kpi kA k) ->
  VTm2 G (tunpack kA k kC A B C c e) (inst1 C e) kC.
Proof.
  intros VA VB VC VCt Vc Vb Ve.
  exact (f_cong_unpack2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB) VC VC
           (f_tyeq_refl2 _ _ _ VCt) Vc Vb Vb Ve).
Qed.

(** ** [unpack]: β *)

Lemma f_exists_beta2 G A B C c a t kA k kC : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTy2 (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm2 (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody2 G A B C c kA k kC ->
  VTm2 G a A kA -> VTm2 G t (inst1 B a) k ->
  VTmEq2 G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros VA VB VC VCt Vc Vb Va Vt.
  pose proof (f_pack2 _ _ _ _ _ _ _ VA VB VC Va Vt) as Vp.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VCt Vp) as VCp.
  pose proof (VTy_exists2 _ _ _ _ _ VA VB VC) as VE.
  vstart2. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VCp D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. rewrite subst_inst2. cbn [subst] in X0 |- *.
  destruct (ex_syn2 _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  destruct (VE D s s Hw Hp Vl) as [PE (XE & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XE))) as HiE.
  destruct (C_esc2 _ _ _ _ _ _ _ _ _ _ VE (f_tyeq_refl2 _ _ _ VCt) Hw Hp Vl HiE (tyeq_refl _ _ _ HiE)) as (HiC & _).
  cbn [subst] in HiC, HiE.
  destruct (c_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _).
  pose proof (body_esc2 _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Ha.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA) as Haa.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Haa) as [ha _].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) Haa) as Va0.
  destruct (VB D _ _ Hw Hp Va0) as [PB (XB & _)]. rewrite subst_scons2 in XB.
  assert (XBt : LRl2 (rank k) D (subst s (inst1 B a)) k PB) by (rewrite subst_inst1; exact XB).
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Vt Hw Hp V (le_n _) XBt) as Ht.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XB Ht) as [ht _].
  destruct (body_pair2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V XA Ha XB Ht) as [Q (Y & _ & HQ)].
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Y X0 HQ) as HQ0.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ0) as [h1 _].
  pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm2 _ _ _ _ _ _ XB ht) as Tt.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt) as TP.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs HiC Tc Bd TP) as TL.
  pose proof (LRl_antired2 _ _ _ _ _ X0) as AR.
  destruct (exirr phe k) eqn:Ek.
  - pose proof (exirr_nonrel2 _ Ek) as Hnk.
    set (x0 := errt kA (subst s A)). set (y0 := errt k (inst1 (subst (ups s) B) x0)).
    pose proof (errt_typ2 _ _ _ Hp Hw HiA) as Tx0.
    pose proof (errt_typ2 _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB Tx0)) as Ty0.
    pose proof (refl_ne2 _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso2 _ _ _) (ne_exfalso2 _ _ _) (eq_refl' _ _ _ _ Tx0)
                  (fun Hr => errt_neNf22 _ _ _ _ _ _ Hp Hw XA (tyeq_refl _ _ _ HiA) Hr)) as hx0.
    destruct (cst_at2 _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA hx0)))
      as [Q0 (YQ0 & EQ0)].
    pose proof (ty_conv _ _ _ _ _ Ty0 (tyeq_sym _ _ _ _ (LRl_escEq2 _ _ _ _ _ _ YQ0 EQ0))) as Ty0'.
    pose proof (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hnk XB Tt Ty0'
                  (nonrel_irr2 _ _ _ _ _ Hnk Hp (isty_subst _ _ _ _ _ _ HiB Ta) Tt Ty0')) as Hty.
    destruct (body_move2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl XA
                (LRl_tmrefl2 _ _ _ _ _ _ XA ha) hx0 XB Hty) as [Q' (Y' & HQ')].
    pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Y' X0 HQ') as HQ'0.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X0 HQ'0) as [_ h2].
    assert (red : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                             (tpack kA k (subst s a) (subst s t)))
                    (inst2 (subst (ups (ups s)) c) x0 y0)
                    (inst1 (subst (ups s) C) (tpack kA k (subst s a) (subst s t))) kC).
    { unfold redTm. splits2.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h2).
      - exact (unpack_irr_eq2 _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA HiB Cs HiC Tc Bd TP). }
    pose proof (proj2 (AR _ _ red h2)) as G1.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 (LRl_tmsym2 _ _ _ _ _ _ _ X0 HQ'0) HQ0)).
  - assert (red : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                             (tpack kA k (subst s a) (subst s t)))
                    (inst2 (subst (ups (ups s)) c) (subst s a) (subst s t))
                    (inst1 (subst (ups s) C) (tpack kA k (subst s a) (subst s t))) kC).
    { unfold redTm. splits2.
      - apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm2 _ _ _ _ _ _ X0 h1).
      - exact (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs HiC Tc Bd Ta Tt). }
    pose proof (proj2 (AR _ _ red h1)) as G1.
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X0 G1 HQ0).
Qed.
