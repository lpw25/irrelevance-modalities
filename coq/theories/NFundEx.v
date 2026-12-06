(** * Fundamental lemma, layer e: the indexed join [∃].

    The type is a binder like [∀] (a constant family over a reducible
    domain); its elements are [pack a t] or neutrals. At [¶ₑ] the witness
    of a pack is irrelevant ([∃-Irr]): two packs are reducibly equal when
    their second components are. [unpack] computes on packs ([β]) when
    the family is relevant, and otherwise reduces to its body at error
    points; either way the body premise moves the body between witnesses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8 NFund9 NFund10 NFundCoe.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Formation *)

Lemma LRl_exists l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (texists kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
     LRl l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  (forall D r (w : wren D r G), LRl l D (ren r F) kA (PF D r w)) ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB ->
  LRl l G A k (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm G A k PF PG kA kB)
              (exTmEq G A k PF PG kA kB)).
Proof. intros. destruct l; cbn in *; apply (LRexists _ _ G A k kA kB F Gc PF PG); assumption. Qed.

(** The [∃] pack, explicitly: the domain and codomain families of [Π]. *)
Definition exPack (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (texists kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                     (piPG D F Gc kA kB (rank (kpi kA kB))) B (texists kA kB))
         (exTm D (texists kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                (piPG D F Gc kA kB (rank (kpi kA kB))) kA kB)
         (exTmEq D (texists kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                  (piPG D F Gc kA kB (rank (kpi kA kB))) kA kB).

Lemma Ex_LR_pack D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (texists kA kB F Gc) (kpi kA kB) -> isty D (texists kA kB F' Gc') (kpi kA kB) ->
  tyeq D (texists kA kB F Gc) (texists kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl (rank (kpi kA kB)) D (texists kA kB F Gc) (kpi kA kB) (exPack D kA kB F Gc) /\
  pEq (exPack D kA kB F Gc) (texists kA kB F' Gc').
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
  unfold exPack. fold l. fold PF. fold PG.
  split.
  - apply (LRl_exists l D (texists kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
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

Lemma Ex_LR' D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB ->
  isty D (texists kA kB F Gc) (kpi kA kB) -> isty D (texists kA kB F' Gc') (kpi kA kB) ->
  tyeq D (texists kA kB F Gc) (texists kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTm P a -> pTm P b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (kpi kA kB)) D (texists kA kB F Gc) (kpi kA kB) P /\ pEq P (texists kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hc Hi Hi' Heq HF HG HG'. destruct (notP_dec (kpi kA kB)) as [Hk|Hk].
  - destruct (Ex_LR_pack D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hc Hi Hi' Heq HF HG HG') as [X E].
    exists (exPack D kA kB F Gc). split; assumption.
  - rewrite Hk in *. apply prop_LR; assumption.
Qed.

Lemma f_cong_exists G A A' B B' kA k :
  VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst G A B kA k -> VCst G A' B' kA k ->
  VTmEq G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC VC'. pose proof (mkBinderV _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart. cbn [subst].
  destruct (binder_typing _ _ _ _ _ _ _ _ _ _ (mkBinderV _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  pose proof (VCst_esc _ _ _ _ _ _ _ VA1 VC Hw Hp Vl) as C1.
  pose proof (VCst_esc _ _ _ _ _ _ _ VA2 VC' Hw Hp Vr) as C2.
  pose proof (ty_existsform _ _ _ _ _ HA1 HB1 (tyeq_phase_sharp _ _ _ _ _ C1)) as TX.
  pose proof (ty_existsform _ _ _ _ _ HA2 HB2 (tyeq_phase_sharp _ _ _ _ _ C2)) as TY.
  pose proof (cong_exists _ _ _ _ _ _ _ HA12 HB12 (tyeq_phase_sharp _ _ _ _ _ C1) (tyeq_phase_sharp _ _ _ _ _ C2)) as TXY.
  destruct (Ex_LR' D kA k (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) C1 (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X Ha Hb. exact (Cst_fam _ _ _ _ _ _ _ VA1 VC Hw Hp Vl E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Ex_LR' D kA k (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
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

Lemma f_existsform G A B kA k :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort k) (usort k) -> VCst G A B kA k ->
  VTm G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. apply f_cong_exists; assumption. Qed.

Lemma f_tycong_exists G A A' B B' kA k : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k ->
  VCst G A B kA k -> VCst G A' B' kA k -> VTyEq G (texists kA k A B) (texists kA k A' B') (kpi kA k).
Proof. intros VA VB VC VC'. apply f_tyeq_decode, f_cong_exists; try apply VTyEq_code; assumption. Qed.

Lemma VTy_exists G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy G (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC.
  exact (VTyEq_VTy _ _ _ _ (f_tycong_exists _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VB) VC VC)).
Qed.

(** The syntactic premises at a substitution. *)
Lemma ex_syn G A B kA k D s : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (erestr Pc :: elock Msharp :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
       (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  splits; [exact HiA | exact HiB | exact (tyeq_phase_sharp _ _ _ _ _ (VCst_esc _ _ _ _ _ _ _ VA VC Hw Hp V))].
Qed.

Lemma ex_pack_at G A kA B k D s : notP (kpi kA k) -> VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s G ->
  LRl (rank (kpi kA k)) D (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)
      (exPack D kA k (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  pose proof (VCst_esc _ _ _ _ _ _ _ VA VC Hw Hp V) as Cs.
  pose proof (decode _ _ _ (ty_existsform _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB)
                              (tyeq_phase_sharp _ _ _ _ _ Cs))) as Hi.
  refine (proj1 (Ex_LR_pack D kA k _ _ _ _ Hw Hp Hk HiA HiB Cs Hi Hi (tyeq_refl _ _ _ Hi) _ _ _)).
  - intros E r w. exact (VTy_ren _ _ _ _ _ _ E r VA Hw Hp V w).
  - intros E r w a b P X Ha Hb. exact (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp V E r w a b P X Ha Hb).
  - intros E r w a P X h.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl _ _ _ VB) Hw Hp V (HAF_refl _ _ _ _ _ _ VA Hw Hp V)
                E r w a a P X (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
Qed.

(** ** Packs *)

Lemma VTm_ren_in G a a' A k D s s' E r L P : VTmEq G a a' A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  wren E r D -> rank k <= L -> LRl L E (ren r (subst s A)) k P -> pTmEq P (ren r (subst s a)) (ren r (subst s' a')).
Proof.
  intros Va Hw Hp V w HL X. rewrite !ren_subst in *.
  exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk _ _ _ _ _ _ w V) HL X).
Qed.

Lemma ren_subst_inst1 r s B a : ren r (subst s (inst1 B a)) = inst1 (ren (upr r) (subst (ups s) B)) (ren r (subst s a)).
Proof. rewrite subst_inst1, ren_inst1. reflexivity. Qed.

(** The witnesses of two valid packs (equal second components), at every world. *)
Lemma pack_wit G A B a a' t t' kA k D s s' :
  notP (kpi kA k) -> VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G a' A kA -> VTmEq G t t' (inst1 B a) k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  exWitEq D (piPF D (subst s A) kA (rank (kpi kA k))) (piPG D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)))
    (subst s a) (subst s t) (subst s' a') (subst s' t').
Proof.
  intros Hk VA VB VC Va Va' Vt Hw Hp V E r w.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (pi_comps _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (HPF E r w) as [PA (XA & EA)].
  pose proof (VTm_ren_in _ _ _ _ _ _ _ _ _ _ _ _ Va Hw Hp V w (le_n _) XA) as Ha.
  pose proof (VTm_ren_in _ _ _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V w (le_n _) XA) as Ha'.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Ha) as [ha0 _].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Ha') as [_ ha0'].
  pose proof (PE_tm1 _ _ _ EA ha0) as ha. pose proof (PE_tm1 _ _ _ EA ha0') as ha'.
  exists ha, ha'.
  destruct (HPG E r w _ ha) as [R (XR & ER)]. destruct (HPG E r w _ ha') as [R' (XR' & ER')].
  assert (XR0 : LRl (rank k) E (ren r (subst s (inst1 B a))) k R) by (rewrite ren_subst_inst1; exact XR).
  pose proof (VTm_ren_in _ _ _ _ _ _ _ _ _ _ _ _ Vt Hw Hp V w (le_n _) XR0) as Ht.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XR Ht) as [ht ht'].
  destruct (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp Vl E r w _ _ PA XA ha0 ha0') as [Q (YQ & EQ)].
  pose proof (LRl_irrel _ _ _ _ _ _ XR YQ) as RQ.
  pose proof (LRl_conv _ _ _ _ _ _ _ YQ XR' EQ) as QR'.
  splits.
  - exact (PE_tm1 _ _ _ ER ht).
  - apply (PE_tm1 _ _ _ ER'). apply (PE_tm1 _ _ _ QR'). apply (PE_tm1 _ _ _ RQ). exact ht'.
  - exact (PE_tmeq1 _ _ _ _ ER Ht).
Qed.

(** The constancy premise at the identity world. *)
Lemma cst_at G A B kA k D s PA a b : VTy G A kA -> VCst G A B kA k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  LRl (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA b ->
  exists Q, LRl (rank k) D (inst1 (subst (ups s) B) a) k Q /\ pEq Q (inst1 (subst (ups s) B) b).
Proof.
  intros VA VC Hw Hp V XA ha hb. pose proof (wren_id _ Hw) as wid.
  assert (XA0 : LRl (rank kA) D (ren (fun n => n) (subst s A)) kA PA) by (rewrite ren_id; exact XA).
  destruct (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp V D _ wid _ _ PA XA0 ha hb) as [Q (Y & E)].
  rewrite ren_upr_id in Y, E. exists Q. split; assumption.
Qed.

Lemma pack_typ G A B a t kA k D s : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G t (inst1 B a) k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  typ D (tpack kA k (subst s a) (subst s t)) (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k).
Proof.
  intros VA VB VC Va Vt Hw Hp V.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vt Hw Hp V) as (Tt & _). rewrite subst_inst1 in Tt.
  exact (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt).
Qed.

(** Two packs with equal second components are equal, whatever their witnesses. *)
Lemma f_pack_irr G A B a a' t t' kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G a' A kA -> VTmEq G t t' (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Va' Vt.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE.
  pose proof (f_cst_inst _ _ _ _ _ _ _ VA VC Va Va' VB) as Vaa'.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vt) Vaa') as Vt'.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  destruct (VE D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0 |- *.
  pose proof (pack_typ _ _ _ _ _ _ _ _ _ VA VB VC Va (VTmEq_refl_l _ _ _ _ _ Vt) Hw Hp Vl) as TP.
  pose proof (pack_typ _ _ _ _ _ _ _ _ _ VA VB VC Va' Vt' Hw Hp Vr) as TP'.
  pose proof (ty_conv _ _ _ _ _ TP' (tyeq_sym _ _ _ _ (LRl_escEq _ _ _ _ _ _ X0 E0))) as TP''.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va' Hw Hp V) as (_ & Ta' & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vt Hw Hp V) as (Tt & _ & Ett). rewrite subst_inst1 in Tt, Ett.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA)) as [ha _].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA (VTm_in _ _ _ _ _ _ _ _ _ _ Va' Hw Hp V (le_n _) XA)) as [_ ha'].
  destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha ha') as [Q0 (Y0 & EQ0)].
  pose proof (eq_conv _ _ _ _ _ _ Ett (LRl_escEq _ _ _ _ _ _ Y0 EQ0)) as Ett'.
  assert (TPP : tmeq D (tpack kA k (subst s a) (subst s t)) (tpack kA k (subst s' a') (subst s' t'))
                  (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)).
  { eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs Ta Ta' Tt)|].
    exact (cong_pack _ _ _ _ _ _ _ _ _ HiA HiB Cs (eq_refl' _ _ _ _ Ta') Ett'). }
  destruct (rel_dec (kpi kA k)) as [Hr|Hr].
  2: { exists P0. splits; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 TP TP'' TPP)]. }
  pose proof (rel_notP _ Hr) as Hk.
  pose proof (ex_pack_at _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as EI.
  exists (exPack D kA k (subst s A) (subst (ups s) B)). splits; [exact EI | exact (pEq_irr _ _ _ _ _ _ _ X0 EI E0) |].
  unfold exPack. cbn [pTmEq]. unfold exTmEq. splits; [exact TP | exact TP'' | exact TPP |].
  intros _. exists (tpack kA k (subst s a) (subst s t)), (tpack kA k (subst s' a') (subst s' t')).
  splits; [apply redTm_refl; exact TP | apply redTm_refl; exact TP'' |].
  left. do 4 eexists. splits; [reflexivity | reflexivity |].
  exact (pack_wit _ _ _ _ _ _ _ _ _ _ _ _ Hk VA VB VC Va Va' Vt Hw Hp V).
Qed.

Lemma f_cong_pack G A B a a' t t' kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTmEq G a a' A kA -> VTmEq G t t' (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Vt.
  exact (f_pack_irr _ _ _ _ _ _ _ _ _ VA VB VC (VTmEq_refl_l _ _ _ _ _ Va) (VTmEq_refl_r _ _ _ _ _ Va) Vt).
Qed.

Lemma f_pack G A B a t kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G t (inst1 B a) k -> VTm G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vt. exact (f_cong_pack _ _ _ _ _ _ _ _ _ VA VB VC Va Vt). Qed.

Lemma f_exists_irr G A B a b t kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G b A kA -> VTm G t (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vb Vt. exact (f_pack_irr _ _ _ _ _ _ _ _ _ VA VB VC Va Vb Vt). Qed.

(** ** [unpack] *)

(** Validity of the body premise [Γ, i, j, x : B(i), ¶ ⊢ c(i, x) ≡ c(j, x)]
    (under a phase the [♯]-lock is invisible). *)
Definition VBody G A B C c kA k kC : Prop :=
  VTmEq (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC.

Lemma sub_uprS t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr S) X) = subst (scons t (scons a1 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_uprS2 t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr (upr S)) X) = subst (scons t (scons a2 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_packI t a s kA k C : subst (scons t (scons a s)) (subst (packI kA k) C) = inst1 (subst (ups s) C) (tpack kA k a t).
Proof. rewrite <- subst_scons, subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sub_two s c a t : subst (scons t (scons a s)) c = inst2 (subst (ups (ups s)) c) a t.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; var_case. Qed.

Lemma VSubEq_two G A B kA k D s s' a a' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  VSubEq D (scons t (scons a s)) (scons t' (scons a' s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA Ha XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 Ha)) as V1.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl (rank k) D (subst (scons a s) B) k PB) by (rewrite subst_scons; exact XB).
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 XB1 XB2 EB1 (pTmEq_irr _ _ _ _ _ _ _ _ XB' XB1 Ht)).
Qed.

Lemma VSubEq_body G A B kA k D s s' a1 a1' a2 a2' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  VSubEq D (scons t (scons a2 (scons a1 s))) (scons t' (scons a2' (scons a1' s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA H1 H2 XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 H1)) as V1.
  assert (XA1' : LRl (rank kA) D (subst (scons a1 s) (wk A)) kA PA1) by (rewrite subst_wk1, shift_scons; exact XA1).
  assert (XA2' : LRl (rank kA) D (subst (scons a1' s') (wk A)) kA PA2) by (rewrite subst_wk1, shift_scons; exact XA2).
  assert (EA1' : pEq PA1 (subst (scons a1' s') (wk A))) by (rewrite subst_wk1, shift_scons; exact EA1).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 XA1' XA2' EA1' (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 H2)) as V2.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl (rank k) D (subst (scons a1 s) B) k PB) by (rewrite subst_scons; exact XB).
  assert (XB1' : LRl (rank k) D (subst (scons a2 (scons a1 s)) (wk B)) k PB1)
    by (rewrite subst_wk1, shift_scons; exact XB1).
  assert (XB2' : LRl (rank k) D (subst (scons a2' (scons a1' s')) (wk B)) k PB2)
    by (rewrite subst_wk1, shift_scons; exact XB2).
  assert (EB1' : pEq PB1 (subst (scons a2' (scons a1' s')) (wk B))) by (rewrite subst_wk1, shift_scons; exact EB1).
  split; [exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V2 XB1' XB2' EB1' (pTmEq_irr _ _ _ _ _ _ _ _ XB' XB1 Ht))
         | apply hp_erase; exact Hp].
Qed.

(** The body at two witnesses: [c(a₁, t) ≡ c(a₂', t')]. *)
Lemma body_move G A B C c kA k kC D s s' a1 a1' a2 a2' t t' PA PB :
  VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a1 t)) kC Q /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a1 t) (inst2 (subst (ups (ups s')) c) a2' t').
Proof.
  intros VA VB Vb Hw Hp V XA H1 H2 XB Ht.
  destruct (Vb D _ _ Hw Hp (VSubEq_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA H1 H2 XB Ht))
    as [Q (Y & _ & HQ)].
  rewrite sub_uprS, sub_packI in Y. rewrite sub_uprS, sub_uprS2, !sub_two in HQ.
  exists Q. split; assumption.
Qed.

(** The body against another body at the same arguments. *)
Lemma body_pair G A B C c c' kA k kC D s s' a a' t t' PA PB :
  VTy G A kA -> VTy (evar A kA :: G) B k -> VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a t)) kC Q /\
    pEq Q (inst1 (subst (ups s') C) (tpack kA k a' t')) /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a t) (inst2 (subst (ups (ups s')) c') a' t').
Proof.
  intros VA VB Vc Hw Hp V XA Ha XB Ht.
  destruct (Vc D _ _ Hw Hp (VSubEq_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA Ha XB Ht)) as [Q (Y & E & HQ)].
  rewrite sub_packI in Y, E. rewrite !sub_two in HQ.
  exists Q. splits; assumption.
Qed.

(** ** Escapes of the premises of [unpack] at a substitution *)

Lemma ren_uprS2_subst s t : ren (upr (upr S)) (subst (ups (ups s)) t) = subst (ups (ups (ups s))) (ren (upr (upr S)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

Lemma VSubEq_up2 G A B kA k D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar FB k :: evar FA kA :: D) /\ haspred (evar FB k :: evar FA kA :: D) Pe /\
  VSubEq (evar FB k :: evar FA kA :: D) (ups (ups s)) (ups (ups s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1]. destruct (ext_ok _ _ _ Hw1 Hp1 HFB) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  splits; [exact Hw2 | exact Hp2 | exact (VSubEq_up _ _ _ _ _ _ _ VB Hw1 Hp1 W1 HFB HB)].
Qed.

Lemma VSubEq_up3 G A B kA k D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) /\ haspred (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) Pe /\
  VSubEq (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) (ups (ups (ups s))) (ups (ups (ups s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  assert (HAw : tyeq (evar FA kA :: D) (subst (ups s) (wk A)) (wk FA) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ A kA VA) Hw1 Hp1 W1 HwA HAw) as W2.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  destruct (ext_ok _ _ _ Hw2 Hp2 HwB) as [Hw3 Hp3].
  assert (HBw : tyeq (evar (wk FA) kA :: evar FA kA :: D) (subst (ups (ups s)) (wk B)) (wk FB) k)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ (wk A) kA VB) Hw2 Hp2 W2 HwB HBw) as W3.
  splits; [exact Hw3 | exact Hp3 | split; [exact W3 | apply hp_erase; exact Hp3]].
Qed.

(** The body premise at a substitution, over domains equal to the substituted ones. *)
Lemma body_esc G A B C c kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (ups (ups s)) c)) (ren (upr (upr S)) (subst (ups (ups s')) c))
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up3 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw3 Hp3 W3) as (_ & _ & T).
  rewrite <- ren_uprS_subst, <- ren_uprS2_subst, <- ren_uprS_subst, subst_packI in T.
  apply tmeq_phase_sharp. apply eq_wkr. exact T.
Qed.

(** The type of the body premise, at two substitutions. *)
Lemma body_ty_esc G A B C c kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) (ren (upr S) (subst (packI kA k) (subst (ups s') C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up3 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ (VTm_VTy _ _ _ _ _ Vb)) Hw3 Hp3 W3) as [_ (_ & _ & _ & _ & _ & T)].
  rewrite <- !ren_uprS_subst, !subst_packI in T.
  apply tyeq_phase_sharp. apply tyeq_wkr. exact T.
Qed.

Lemma c_esc G A B C c c' kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (packI kA k) (subst (ups s) C)) kC /\
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC /\
  tmeq (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC.
Proof.
  intros VA VB Vc Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up2 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw2 & Hp2 & W2).
  pose proof (VTm_esc _ _ _ _ _ _ _ _ Vc Hw2 Hp2 W2) as T. rewrite subst_packI in T. exact T.
Qed.

(** The motive at a substitution. *)
Lemma C_esc G E C C' kE kC D s s' F : VTy G E kE -> VTyEq (evar E kE :: G) C C' kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G -> isty D F kE -> tyeq D (subst s E) F kE ->
  isty (evar F kE :: D) (subst (ups s) C) kC /\ isty (evar F kE :: D) (subst (ups s') C') kC /\
  tyeq (evar F kE :: D) (subst (ups s) C) (subst (ups s') C') kC.
Proof.
  intros VE VC Hw Hp V HF HEF.
  destruct (ext_ok D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VE Hw Hp V HF HEF) as W.
  destruct (VTyEq_at _ _ _ _ _ _ _ VC Hw1 Hp1 W) as [_ (_ & _ & _ & H1 & H2 & H3)]. splits; assumption.
Qed.

(** ** Semantic packs *)

(** Packs whose second components are reducibly equal are reducibly equal. *)
Lemma pack_rel G A B kA k D s s' a a' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists P, LRl (rank (kpi kA k)) D (subst s (texists kA k A B)) (kpi kA k) P /\
    pEq P (subst s' (texists kA k A B)) /\ pTmEq P (tpack kA k a t) (tpack kA k a' t').
Proof.
  intros VA VB VC Hw Hp V XA ha ha' XB Ht.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VE D s s' Hw Hp V) as [P0 (X0 & E0)]. exists P0. split; [exact X0|]. split; [exact E0|].
  cbn [subst] in X0.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  pose proof (LRl_escTm _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm _ _ _ _ _ _ XA ha') as Ta'.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB Ht) as [ht ht'].
  pose proof (LRl_escTm _ _ _ _ _ _ XB ht) as Tt. pose proof (LRl_escTm _ _ _ _ _ _ XB ht') as Tt0.
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ XB Ht) as Ett.
  destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha ha') as [Q (YQ & EQ)].
  pose proof (LRl_escEq _ _ _ _ _ _ YQ EQ) as Eaa.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt) as TP.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta' (ty_conv _ _ _ _ _ Tt0 Eaa)) as TP'.
  assert (TPP : tmeq D (tpack kA k a t) (tpack kA k a' t') (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k)).
  { eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs Ta Ta' Tt)|].
    exact (cong_pack _ _ _ _ _ _ _ _ _ HiA HiB Cs (eq_refl' _ _ _ _ Ta') (eq_conv _ _ _ _ _ _ Ett Eaa)). }
  destruct (rel_dec (kpi kA k)) as [Hr|Hr]; [| exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 TP TP' TPP)].
  pose proof (rel_notP _ Hr) as Hk.
  pose proof (ex_pack_at _ _ _ _ _ _ _ Hk VA VB VC Hw Hp Vl) as EI.
  apply (pTmEq_irr _ _ _ _ _ _ _ _ EI X0).
  unfold exPack. cbn [pTmEq]. unfold exTmEq. splits; [exact TP | exact TP' | exact TPP |].
  intros _. exists (tpack kA k a t), (tpack kA k a' t').
  splits; [apply redTm_refl; exact TP | apply redTm_refl; exact TP' |].
  left. do 4 eexists. splits; [reflexivity | reflexivity |].
  destruct (pi_comps _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  intros E r w.
  destruct (LRl_wk _ _ _ _ _ XA _ _ w) as [PA1 (XA1 & _ & WA & _)].
  destruct (LRl_wk _ _ _ _ _ XB _ _ w) as [PB1 (XB1 & _ & WB & WBe)].
  rewrite ren_inst1 in XB1.
  destruct (HPF E r w) as [PF (XF & EF)].
  pose proof (LRl_irrel _ _ _ _ _ _ XF XA1) as EFA.
  assert (h : pTm (piPF D (subst s A) kA (rank (kpi kA k)) E r w) (ren r a))
    by (apply (PE_tm1 _ _ _ EF), (PE_tm2 _ _ _ EFA), WA; exact ha).
  assert (h' : pTm (piPF D (subst s A) kA (rank (kpi kA k)) E r w) (ren r a'))
    by (apply (PE_tm1 _ _ _ EF), (PE_tm2 _ _ _ EFA), WA; exact ha').
  exists h, h'.
  destruct (HPG E r w _ h) as [R (XR & ER)]. destruct (HPG E r w _ h') as [R' (XR' & ER')].
  pose proof (WBe _ _ Ht) as Ht1.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XB1 XR Ht1) as Ht2.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XR Ht2) as [h1 h2].
  destruct (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp Vl E r w _ _ PF XF (PE_tm2 _ _ _ EF h) (PE_tm2 _ _ _ EF h'))
    as [Q1 (Y1 & E1)].
  pose proof (LRl_conv _ _ _ _ _ _ _ Y1 XR' E1) as C1.
  pose proof (LRl_irrel _ _ _ _ _ _ XR Y1) as C0.
  splits.
  - exact (PE_tm1 _ _ _ ER h1).
  - apply (PE_tm1 _ _ _ ER'), (PE_tm1 _ _ _ C1), (PE_tm1 _ _ _ C0). exact h2.
  - exact (PE_tmeq1 _ _ _ _ ER Ht2).
Qed.

(** [C(pack i x)] at reducibly equal arguments. *)
Lemma packI_VSubEq G A B kA k D s s' : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s' (evar B k :: evar A kA :: G) ->
  VSubEq D (scons (tpack kA k (s 1) (s 0)) (shift (shift s))) (scons (tpack kA k (s' 1) (s' 0)) (shift (shift s')))
    (evar (texists kA k A B) (kpi kA k) :: G).
Proof.
  intros VA VB VC Hw Hp V. destruct V as [[V0 EA] EB].
  destruct EA as [PA [PA' (XA & XA' & EA & Ha)]]. destruct EB as [PB [PB' (XB & XB' & EB & Ht)]].
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE.
  assert (XB0 : LRl (rank k) D (inst1 (subst (ups (shift (shift s))) B) (s 1)) k PB).
  { rewrite <- subst_scons. replace (subst (scons (s 1) (shift (shift s))) B) with (subst (shift s) B)
      by (apply subst_ext; intros [|n]; reflexivity). exact XB. }
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Ha) as [ha ha'].
  (* the right element is reducible in the left domain *)
  destruct (pack_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB VC Hw Hp V0 XA ha ha' XB0 Ht) as [P (X & E & H)].
  destruct (VE D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V0)) as [P' (X' & _)].
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V0 X X' E H).
Qed.

Lemma subst_packI_any s kA k C :
  subst s (subst (packI kA k) C) = subst (scons (tpack kA k (s 1) (s 0)) (shift (shift s))) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_eq G A B C C' kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTyEq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTyEq (evar B k :: evar A kA :: G) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros VA VB VC VCC. vstart. rewrite !subst_packI_any.
  exact (VCC D _ _ Hw Hp (packI_VSubEq _ _ _ _ _ _ _ _ VA VB VC Hw Hp V)).
Qed.

(** ** Reduction of [unpack] *)

Lemma errt_typ D X k : haspred D Pe -> wf D -> isty D X k -> typ D (errt k X) X k.
Proof.
  intros Hp Hw HX. unfold errt. apply ty_exfalso; [| exact HX].
  apply prop_star_c; [apply hp_erase; exact Hp | apply decode, ty_emptyform; exact Hw].
Qed.

Lemma exirr_nonrel k : exirr phe k = true -> ~ rel k.
Proof. destruct k; cbn; intros H; [discriminate | intros [] | intros []]. Qed.

Lemma exirr_rel k : exirr phe k = false -> rel k.
Proof. destruct k; cbn; intros H; [exact I | discriminate | discriminate]. Qed.

Lemma nonrel_kpi kA k : ~ rel k -> ~ rel (kpi kA k).
Proof. destruct k; cbn; tauto. Qed.

Lemma unpack_reds ph kA k kC A B C c e e' : exirr ph k = false -> reds ph e e' ->
  reds ph (tunpack kA k kC A B C c e) (tunpack kA k kC A B C c e').
Proof. intros Hk. induction 1; [constructor | econstructor; [apply r_unpack; eassumption | assumption]]. Qed.

Lemma ne_unpack kA k kC A B C c e : exirr phe k = false -> neutral phe e -> neutral phe (tunpack kA k kC A B C c e).
Proof.
  intros Hk [Hw Hc]. split; [| intros []]. cbn. split; [exact Hk|]. split; [exact Hw|].
  destruct e; try exact I. apply Hc. exact I.
Qed.

(** [C(m)] at equal elements of [∃]. *)
Lemma ex_motive G E C kE kC D s m m' PE : VTy (evar E kE :: G) C kC ->
  wf D -> haspred D Pe -> VSubEq D s s G -> LRl (rank kE) D (subst s E) kE PE -> pTmEq PE m m' ->
  exists Pc, LRl (rank kC) D (inst1 (subst (ups s) C) m) kC Pc /\ pEq Pc (inst1 (subst (ups s) C) m').
Proof.
  intros VC Hw Hp V XE H.
  pose proof (VSubEq_ext D s s G E kE _ _ _ _ V XE XE (LRl_tyrefl _ _ _ _ _ XE) H) as Vw.
  destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons in XP, EP. exists P. split; assumption.
Qed.

Lemma inst_tyeq D X k Ch kC e e' : haspred D Pe -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k -> tyeq D (inst1 Ch e) (inst1 Ch e') kC.
Proof. intros. apply tyeq_decode. eapply inst_cong_code; eassumption. Qed.

(** The irrelevant reduction of [unpack] is an equality. *)
Lemma unpack_irr_eq D A B C c e kA k kC : haspred D Pe -> wf D -> exirr phe k = true ->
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
  pose proof (errt_typ _ _ _ Hp Hw HA) as Ta0.
  pose proof (isty_subst _ _ _ _ _ _ HB Ta0) as HBa.
  pose proof (errt_typ _ _ _ Hp Hw HBa) as Tt0.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Cs Ta0 Tt0) as TP.
  pose proof (decode _ _ _ (ty_existsform _ _ _ _ _ (isty_code_e _ _ _ Hp HA)
                              (isty_code_e _ _ _ (proj2 (ext_ok _ _ _ Hw Hp HA)) HB) Cs)) as HE.
  pose proof (nonrel_irr _ _ _ _ _ (nonrel_kpi _ _ (exirr_nonrel _ Hk)) Hp HE Te TP) as Ep.
  pose proof (inst_tyeq _ _ _ _ _ _ _ Hp HE HC Ep Te TP) as SI.
  eapply Typing.eq_trans.
  - exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) Cs Cs (tyeq_refl _ _ _ HC)
             (eq_refl' _ _ _ _ Tc) Bc Bc Ep).
  - eapply eq_conv; [exact (exists_beta _ _ _ _ _ _ _ _ _ _ HA HB Cs HC Tc Bc Ta0 Tt0) | apply tyeq_sym; exact SI].
Qed.

Lemma tyeq_uprS D FA FB kA k X Y kC : wf D -> haspred D Pe -> isty D FA kA -> isty (evar FA kA :: D) FB k ->
  tyeq (evar FB k :: evar FA kA :: D) X Y kC ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) X) (ren (upr S) Y) kC.
Proof.
  intros Hw Hp HFA HFB H.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  pose proof (wren_wk1 _ _ _ Hw2) as w1.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  pose proof (wren_up_isty _ _ _ _ _ HwB w1) as w2.
  apply tyeq_phase_sharp, tyeq_wkr. exact (ren_tyeq _ _ _ _ _ _ H w2).
Qed.

(** The witness of a reducible pack, at the identity world. *)
Lemma exWitEq_at G A B kA k D s a t b u : notP (kpi kA k) -> VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s G ->
  exWitEq D (piPF D (subst s A) kA (rank (kpi kA k))) (piPG D (subst s A) (subst (ups s) B) kA k (rank (kpi kA k)))
    a t b u ->
  exists PA PB, LRl (rank kA) D (subst s A) kA PA /\ pTm PA a /\ pTm PA b /\
    LRl (rank k) D (inst1 (subst (ups s) B) a) k PB /\ pTmEq PB t u.
Proof.
  intros Hk VA VB Hw Hp V W. pose proof (wren_id _ Hw) as wid.
  destruct (W D _ wid) as [h [h' (_ & _ & E)]].
  destruct (pi_comps _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as [HPF HPG].
  destruct (HPF D _ wid) as [PA (XA & EA)].
  destruct (HPG D _ wid _ h) as [R (XR & ER)].
  pose proof (PE_tm2 _ _ _ EA h) as ha. pose proof (PE_tm2 _ _ _ EA h') as hb.
  pose proof (PE_tmeq2 _ _ _ _ ER E) as Et.
  rewrite ren_id in XA, ha, hb. rewrite ren_upr_id, ren_id in XR. rewrite !ren_id in Et.
  exists PA, R. splits; assumption.
Qed.

(** ** [unpack]: congruence *)

Lemma f_cong_unpack G A A' B B' C C' c c' e e' kA k kC :
  VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k -> VCst G A B kA k -> VCst G A' B' kA k ->
  VTyEq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VBody G A B C c kA k kC -> VBody G A B C c' kA k kC ->
  VTmEq G e e' (texists kA k A B) (kpi kA k) ->
  VTmEq G (tunpack kA k kC A B C c e) (tunpack kA k kC A' B' C' c' e') (inst1 C e) kC.
Proof.
  intros VAA VBB VC1 VC2 VCC Vc Vb Vb' Ve.
  pose proof (VTyEq_VTy _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_VTy _ _ _ _ VBB) as VB.
  pose proof (f_ctxconv_ty _ _ _ _ _ _ (VTyEq_VTy_r _ _ _ _ VBB) VAA) as VB'.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC1) as VE.
  pose proof (VTy_exists _ _ _ _ _ VA' VB' VC2) as VE'.
  pose proof (f_tycong_exists _ _ _ _ _ _ _ VAA VBB VC1 VC2) as VEE.
  pose proof (VTyEq_VTy _ _ _ _ VCC) as VC.
  pose proof (packI_eq _ _ _ _ _ _ _ _ VA VB VC1 VCC) as VCp.
  pose proof (f_ctxconv_tyeq _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ (VTyEq_VTy_r _ _ _ _ VCC)) VEE) as VCC'.
  pose proof (f_isty_subst _ _ _ _ _ _ VC (VTmEq_refl_l _ _ _ _ _ Ve)) as VCt.
  pose proof (f_tyeq_subst2 _ _ _ _ _ _ _ _ VCC Ve) as VCe.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Ve) VEE) as Ve2.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vc) VCp) as Vc2.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  pose proof (VSubEq_sym _ _ _ _ V) as Vs.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  (* the annotations *)
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC1 Hw Hp Vl) as (HiA & HiB & Cs1).
  destruct (ex_syn _ _ _ _ _ _ _ VA' VB' VC2 Hw Hp Vr) as (HiA' & HiB' & Cs2).
  destruct (VTyEq_at _ _ _ _ _ _ _ VAA Hw Hp V) as [_ (_ & _ & _ & _ & _ & HAA')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VAA Hw Hp Vr) as [_ (_ & _ & _ & _ & _ & HAs')].
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) Hw Hp Vs) as [_ (_ & _ & _ & _ & _ & HAsr)].
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA') as [Hw1' Hp1'].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as WA.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HAs') as WA'.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vs HiA HAsr) as WAs.
  destruct (VTyEq_at _ _ _ _ _ _ _ VBB Hw1 Hp1 WA) as [_ (_ & _ & _ & _ & _ & HBB')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VBB Hw1' Hp1' WA') as [_ (_ & _ & _ & _ & _ & HBs')].
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VB) Hw1 Hp1 WAs) as [_ (_ & _ & _ & _ & _ & HBsr)].
  (* the ∃ types *)
  destruct (VE D s s Hw Hp Vl) as [PE (XE & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XE))) as HiE.
  destruct (VE' D s' s' Hw Hp Vr) as [PE' (XE' & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XE'))) as HiE'.
  destruct (VTyEq_at _ _ _ _ _ _ _ VEE Hw Hp V) as [_ (_ & _ & _ & _ & _ & HEE')].
  (* the motives *)
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE VCC Hw Hp V HiE (tyeq_refl _ _ _ HiE)) as (HiC & _ & HCC').
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE' VCC' Hw Hp Vr HiE' (tyeq_refl _ _ _ HiE')) as (HiC' & _ & _).
  cbn [subst] in HiE, HiE', HEE', XE, HiC, HiC', HCC'.
  (* the bodies *)
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _ & Hcc').
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc2 Hw Hp Vr HiA' HAs' HiB' HBs') as (Tc' & _ & _).
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA' HAs' HiB' HBs') as Bd0'.
  destruct (VSubEq_up2 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp Vr HiA' HAs' HiB' HBs') as (Hw2' & Hp2' & W2').
  destruct (VTyEq_at _ _ _ _ _ _ _ VCp Hw2' Hp2' W2') as [_ (_ & _ & _ & _ & _ & HCp')].
  rewrite !subst_packI in HCp'.
  pose proof (eq_conv _ _ _ _ _ _ Bd0' (tyeq_uprS _ _ _ _ _ _ _ _ Hw Hp HiA' HiB' HCp')) as Bd'.
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA HAsr HiB HBsr) as Bdm0.
  pose proof (body_ty_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vs HiA HAsr HiB HBsr) as Bdt.
  pose proof (eq_conv _ _ _ _ _ _ Bdm0 Bdt) as Bdm.
  (* the scrutinees *)
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp V) as (Te & _ & Hee'). cbn [subst] in Te, Hee'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve2 Hw Hp Vr) as (Te' & _). cbn [subst] in Te'.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Te) as TL.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Te') as TR0.
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw Hp V) as [_ (_ & _ & _ & _ & _ & HT)]. rewrite !subst_inst1 in HT.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Cs1 Cs2 HCC' Hcc' Bd Bdm Hee') as Ecc.
  destruct (rel_dec kC) as [HrC|HrC]; [| exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ HrC X0 TL TR Ecc)].
  pose proof (LRl_antired _ _ _ _ _ X0) as AR.
  pose proof (tyeq_refl _ _ _ HiA) as RA. pose proof (tyeq_refl _ _ _ HiB) as RB. pose proof (tyeq_refl _ _ _ HiC) as RC.
  pose proof (tyeq_refl _ _ _ HiA') as RA'. pose proof (tyeq_refl _ _ _ HiB') as RB'.
  pose proof (tyeq_refl _ _ _ HiC') as RC'.
  pose proof (eq_refl' _ _ _ _ Tc) as Rc. pose proof (eq_refl' _ _ _ _ Tc') as Rc'.
  assert (HCf : forall m, pTmEq PE m (subst s e) ->
            forall Q, LRl (rank kC) D (inst1 (subst (ups s) C) m) kC Q -> PackEq Q P0).
  { intros m Hm Q YQ. destruct (ex_motive _ _ _ _ _ _ _ _ _ _ VC Hw Hp Vl XE Hm) as [Pc (XP & EP)].
    exact (LRl_conv _ _ _ _ _ _ _ YQ X0 (pEq_irr _ _ _ _ _ _ _ XP YQ EP)). }
  destruct (exirr phe k) eqn:Ek.
  - (* irrelevant scrutinees: both sides reduce to the body at error points *)
    pose proof (exirr_nonrel _ Ek) as Hnk. pose proof (nonrel_kpi kA _ Hnk) as Hnke.
    set (x0 := errt kA (subst s A)). set (y0 := errt k (inst1 (subst (ups s) B) x0)).
    set (x1 := errt kA (subst s' A')). set (y1 := errt k (inst1 (subst (ups s') B') x1)).
    pose proof (errt_typ _ _ _ Hp Hw HiA) as Tx0.
    pose proof (isty_subst _ _ _ _ _ _ HiB Tx0) as HiBx0.
    pose proof (errt_typ _ _ _ Hp Hw HiBx0) as Ty0.
    pose proof (errt_typ _ _ _ Hp Hw HiA') as Tx1.
    pose proof (errt_typ _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB' Tx1)) as Ty1.
    pose proof (ty_conv _ _ _ _ _ Tx1 (tyeq_sym _ _ _ _ HAA')) as Tx1'.
    destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
    pose proof (refl_ne _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx0)) as hx0.
    pose proof (refl_ne _ _ _ _ _ _ _ XA Tx1' Tx1' (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx1')) as hx1.
    pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl _ _ _ _ _ XA) hx0) as Vx0.
    destruct (VB D _ _ Hw Hp Vx0) as [PB (XB & _)]. rewrite subst_scons in XB.
    destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC1 Hw Hp Vl XA (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA hx0))
                (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA hx1))) as [Q0 (YQ0 & EQ0)].
    pose proof (LRl_escEq _ _ _ _ _ _ YQ0 EQ0) as E01.
    pose proof (tyeq_subst _ _ _ _ _ _ _ HBB' Tx1') as E11.
    pose proof (ty_conv _ _ _ _ _ Ty1 (tyeq_sym _ _ _ _ (tyeq_trans _ _ _ _ _ E01 E11))) as Ty1'.
    pose proof (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hnk XB Ty0 Ty1' (nonrel_irr _ _ _ _ _ Hnk Hp HiBx0 Ty0 Ty1')) as Hy01.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB Hy01) as [hy0 _].
    destruct (body_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl XA hx0 XB
                (LRl_tmrefl _ _ _ _ _ _ XB hy0)) as [Q1 (Y1 & _ & H1)].
    destruct (body_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp V XA hx0 hx1 XB Hy01)
      as [Q2 (Y2 & H2)].
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ Y1 H1 (pTmEq_irr _ _ _ _ _ _ _ _ Y2 Y1 H2)) as H12.
    pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs1 Tx0 Ty0) as TP0.
    pose proof (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hnke XE TP0 Te (nonrel_irr _ _ _ _ _ Hnke Hp HiE TP0 Te)) as Hm.
    pose proof (PE_tmeq1 _ _ _ _ (HCf _ Hm _ Y1) H12) as Hmid.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hmid) as [h1 h2].
    assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                              (subst s e))
                     (inst2 (subst (ups (ups s)) c) x0 y0) (inst1 (subst (ups s) C) (subst s e)) kC).
    { unfold redTm. splits.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h1).
      - exact (unpack_irr_eq _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA HiB Cs1 HiC Tc Bd Te). }
    assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                              (subst (ups (ups s')) c') (subst s' e'))
                     (inst2 (subst (ups (ups s')) c') x1 y1) (inst1 (subst (ups s) C) (subst s e)) kC).
    { unfold redTm. splits.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TR.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h2).
      - exact (eq_conv _ _ _ _ _ _ (unpack_irr_eq _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA' HiB' Cs2 HiC' Tc' Bd' Te')
                 (tyeq_sym _ _ _ _ HT)). }
    pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hmid (LRl_tmsym _ _ _ _ _ _ _ X0 G2))).
  - (* relevant scrutinees: by their weak-head normal forms *)
    pose proof (exirr_rel _ Ek) as Hrk. pose proof (rel_kpi kA _ Hrk) as Hrke. pose proof (rel_notP _ Hrke) as Hke.
    pose proof (ex_pack_at _ _ _ _ _ _ _ Hke VA VB VC1 Hw Hp Vl) as EI.
    set (EP := exPack D kA k (subst s A) (subst (ups s) B)) in *.
    pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) EI) as Hs.
    pose proof Hs as Hs'. unfold EP, exPack in Hs'. cbn [pTmEq] in Hs'. unfold exTmEq in Hs'.
    destruct Hs' as (_ & _ & _ & Hrel).
    destruct (Hrel Hrke) as (vp & vq & red1 & red2 & Hc).
    pose proof red1 as (R1 & _ & Tvp & Eev). pose proof red2 as (R2 & _ & Tvq & Eeq).
    pose proof (eq_conv _ _ _ _ _ _ Eeq HEE') as Eeq'. pose proof (ty_conv _ _ _ _ _ Tvq HEE') as Tvq'.
    pose proof (inst_tyeq _ _ _ _ _ _ _ Hp HiE HiC Eev Te Tvp) as SI1.
    pose proof (inst_tyeq _ _ _ _ _ _ _ Hp HiE' HiC' Eeq' Te' Tvq') as SI2.
    pose proof (tyeq_trans _ _ _ _ _ HT SI2) as HTw.
    destruct Hc as [(a1 & t1 & a2 & t2 & -> & -> & W) | [Nt Nu]].
    + (* packs *)
      destruct (exWitEq_at _ _ _ _ _ _ _ _ _ _ _ Hke VA VB Hw Hp Vl W) as (PA & PB & XA & ha1 & ha2 & XB & Ht12).
      pose proof (LRl_tmrefl _ _ _ _ _ _ XA ha1) as Ha1. pose proof (LRl_tmrefl _ _ _ _ _ _ XA ha2) as Ha2.
      destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB Ht12) as [ht1 ht2].
      destruct (body_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl XA Ha1 XB
                  (LRl_tmrefl _ _ _ _ _ _ XB ht1)) as [Q1 (Y1 & _ & H1)].
      destruct (body_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp V XA Ha1 Ha2 XB Ht12)
        as [Q2 (Y2 & H2)].
      pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ Y1 H1 (pTmEq_irr _ _ _ _ _ _ _ _ Y2 Y1 H2)) as H12.
      assert (hS : pTm EP (tpack kA k a1 t1)).
      { unfold EP, exPack. cbn [pTm]. unfold exTm. split; [exact Tvp|]. intros _. exists (tpack kA k a1 t1).
        split; [apply redTm_refl; exact Tvp | left; exists a1, t1; split; [reflexivity|]].
        intros E r w. destruct (W E r w) as [h [h' (Hx & _ & _)]]. exists h. exact Hx. }
      pose proof (proj2 (LRl_antired _ _ _ _ _ EI _ _ red1 hS)) as Hew.
      pose proof (LRl_tmsym _ _ _ _ _ _ _ EI Hew) as Hwe.
      pose proof (PE_tmeq1 _ _ _ _ (HCf _ (pTmEq_irr _ _ _ _ _ _ _ _ EI XE Hwe) _ Y1) H12) as Hmid.
      destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hmid) as [h1 h2].
      pose proof (LRl_escTm _ _ _ _ _ _ XA ha1) as Ta1. pose proof (LRl_escTm _ _ _ _ _ _ XA ha2) as Ta2.
      pose proof (LRl_escTm _ _ _ _ _ _ XB ht1) as Tt1. pose proof (LRl_escTm _ _ _ _ _ _ XB ht2) as Tt2.
      destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC1 Hw Hp Vl XA ha1 ha2) as [Qc (Yc & Ec)].
      pose proof (LRl_escEq _ _ _ _ _ _ Yc Ec) as E12.
      pose proof (tyeq_subst _ _ _ _ _ _ _ HBB' Ta2) as E22.
      pose proof (ty_conv _ _ _ _ _ Tt2 (tyeq_trans _ _ _ _ _ E12 E22)) as Tt2'.
      pose proof (ty_conv _ _ _ _ _ Ta2 HAA') as Ta2'.
      assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                                (subst s e))
                       (inst2 (subst (ups (ups s)) c) a1 t1) (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits.
        - eapply reds_trans; [exact (unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R1)|].
          apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
        - exact TL.
        - exact (LRl_escTm _ _ _ _ _ _ X0 h1).
        - eapply Typing.eq_trans; [exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev)|].
          exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Ta1 Tt1)
                   (tyeq_sym _ _ _ _ SI1)). }
      assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') (subst s' e'))
                       (inst2 (subst (ups (ups s')) c') a2 t2) (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits.
        - eapply reds_trans; [exact (unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R2)|].
          apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
        - exact TR.
        - exact (LRl_escTm _ _ _ _ _ _ X0 h2).
        - eapply Typing.eq_trans.
          + exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
                     (tyeq_sym _ _ _ _ HT)).
          + exact (eq_conv _ _ _ _ _ _ (exists_beta _ _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Ta2' Tt2')
                     (tyeq_sym _ _ _ _ HTw)). }
      pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
      exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hmid (LRl_tmsym _ _ _ _ _ _ _ X0 G2))).
    + (* neutrals *)
      pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Tvp) (tyeq_sym _ _ _ _ SI1)) as Tcw.
      pose proof (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Tvq') (tyeq_sym _ _ _ _ HTw))
        as Tcw'.
      pose proof (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Eev) (Typing.eq_trans _ _ _ _ _ _ Hee' Eeq)) as Eww.
      pose proof (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Cs1 Cs2 HCC' Hcc' Bd Bdm Eww)
                    (tyeq_sym _ _ _ _ SI1)) as Ecw.
      pose proof (refl_ne _ _ _ _ _ _ _ X0 Tcw Tcw' (ne_unpack _ _ _ _ _ _ _ _ Ek Nt) (ne_unpack _ _ _ _ _ _ _ _ Ek Nu) Ecw)
        as Hn.
      destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hn) as [h1 h2].
      assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                                (subst s e))
                       (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c) vp)
                       (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits; [exact (unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R1) | exact TL | exact Tcw |].
        exact (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA RB Cs1 Cs1 RC Rc Bd Bd Eev). }
      assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') (subst s' e'))
                       (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                                (subst (ups (ups s')) c') vq)
                       (inst1 (subst (ups s) C) (subst s e)) kC).
      { unfold redTm. splits; [exact (unpack_reds _ _ _ _ _ _ _ _ _ _ Ek R2) | exact TR | exact Tcw' |].
        exact (eq_conv _ _ _ _ _ _ (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA' RB' Cs2 Cs2 RC' Rc' Bd' Bd' Eeq')
                 (tyeq_sym _ _ _ _ HT)). }
      pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
      exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym _ _ _ _ _ _ _ X0 G2))).
Qed.

Lemma f_unpack G A B C c e kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody G A B C c kA k kC ->
  VTm G e (texists kA k A B) (kpi kA k) ->
  VTm G (tunpack kA k kC A B C c e) (inst1 C e) kC.
Proof.
  intros VA VB VC VCt Vc Vb Ve.
  exact (f_cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VB) VC VC
           (f_tyeq_refl _ _ _ VCt) Vc Vb Vb Ve).
Qed.

(** ** [unpack]: β *)

Lemma f_exists_beta G A B C c a t kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody G A B C c kA k kC ->
  VTm G a A kA -> VTm G t (inst1 B a) k ->
  VTmEq G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros VA VB VC VCt Vc Vb Va Vt.
  pose proof (f_pack _ _ _ _ _ _ _ VA VB VC Va Vt) as Vp.
  pose proof (f_isty_subst _ _ _ _ _ _ VCt Vp) as VCp.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VCp D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. rewrite subst_inst2. cbn [subst] in X0 |- *.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  destruct (VE D s s Hw Hp Vl) as [PE (XE & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XE))) as HiE.
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE (f_tyeq_refl _ _ _ VCt) Hw Hp Vl HiE (tyeq_refl _ _ _ HiE)) as (HiC & _).
  cbn [subst] in HiC, HiE.
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _).
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Ha.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA) as Haa.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Haa) as [ha _].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl _ _ _ _ _ XA) Haa) as Va0.
  destruct (VB D _ _ Hw Hp Va0) as [PB (XB & _)]. rewrite subst_scons in XB.
  assert (XBt : LRl (rank k) D (subst s (inst1 B a)) k PB) by (rewrite subst_inst1; exact XB).
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vt Hw Hp V (le_n _) XBt) as Ht.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB Ht) as [ht _].
  destruct (body_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V XA Ha XB Ht) as [Q (Y & _ & HQ)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Y X0 HQ) as HQ0.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ0) as [h1 _].
  pose proof (LRl_escTm _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm _ _ _ _ _ _ XB ht) as Tt.
  pose proof (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt) as TP.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs HiC Tc Bd TP) as TL.
  pose proof (LRl_antired _ _ _ _ _ X0) as AR.
  destruct (exirr phe k) eqn:Ek.
  - pose proof (exirr_nonrel _ Ek) as Hnk.
    set (x0 := errt kA (subst s A)). set (y0 := errt k (inst1 (subst (ups s) B) x0)).
    pose proof (errt_typ _ _ _ Hp Hw HiA) as Tx0.
    pose proof (errt_typ _ _ _ Hp Hw (isty_subst _ _ _ _ _ _ HiB Tx0)) as Ty0.
    pose proof (refl_ne _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx0)) as hx0.
    destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA hx0)))
      as [Q0 (YQ0 & EQ0)].
    pose proof (ty_conv _ _ _ _ _ Ty0 (tyeq_sym _ _ _ _ (LRl_escEq _ _ _ _ _ _ YQ0 EQ0))) as Ty0'.
    pose proof (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hnk XB Tt Ty0'
                  (nonrel_irr _ _ _ _ _ Hnk Hp (isty_subst _ _ _ _ _ _ HiB Ta) Tt Ty0')) as Hty.
    destruct (body_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl XA
                (LRl_tmrefl _ _ _ _ _ _ XA ha) hx0 XB Hty) as [Q' (Y' & HQ')].
    pose proof (pTmEq_irr _ _ _ _ _ _ _ _ Y' X0 HQ') as HQ'0.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ'0) as [_ h2].
    assert (red : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                             (tpack kA k (subst s a) (subst s t)))
                    (inst2 (subst (ups (ups s)) c) x0 y0)
                    (inst1 (subst (ups s) C) (tpack kA k (subst s a) (subst s t))) kC).
    { unfold redTm. splits.
      - apply reds_one. exact (r_unpackirr _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h2).
      - exact (unpack_irr_eq _ _ _ _ _ _ _ _ _ Hp Hw Ek HiA HiB Cs HiC Tc Bd TP). }
    pose proof (proj2 (AR _ _ red h2)) as G1.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 (LRl_tmsym _ _ _ _ _ _ _ X0 HQ'0) HQ0)).
  - assert (red : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                             (tpack kA k (subst s a) (subst s t)))
                    (inst2 (subst (ups (ups s)) c) (subst s a) (subst s t))
                    (inst1 (subst (ups s) C) (tpack kA k (subst s a) (subst s t))) kC).
    { unfold redTm. splits.
      - apply reds_one. exact (r_unpackbeta _ _ _ _ _ _ _ _ _ _ _ _ Ek).
      - exact TL.
      - exact (LRl_escTm _ _ _ _ _ _ X0 h1).
      - exact (exists_beta _ _ _ _ _ _ _ _ _ _ HiA HiB Cs HiC Tc Bd Ta Tt). }
    pose proof (proj2 (AR _ _ red h1)) as G1.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 HQ0).
Qed.
