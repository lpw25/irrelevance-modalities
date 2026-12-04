(** * Fundamental lemma, layer 0: [Π]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFund8 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux.

(** ** The [Π] pack *)

Definition piPF0 (D : ctx) (F : tm) (kA kB : kind) : forall E r, wren E r D -> Pack :=
  fun E r _ => C0 (rank (kpi kA kB)) E (ren r F) kA.

Definition piPG0 (D : ctx) (F Gc : tm) (kA kB : kind) :
    forall E r (w : wren E r D) a, pTm (piPF0 D F kA kB E r w) a -> Pack :=
  fun E r _ a _ => C0 (rank (kpi kA kB)) E (inst1 (ren (upr r) Gc) a) kB.

Definition piPack0 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tpi kA kB F Gc) (kpi kA kB) (piPF0 D F kA kB) (piPG0 D F Gc kA kB) B (tpi kA kB))
         (funTmg phc D (tpi kA kB F Gc) (kpi kA kB) (piPF0 D F kA kB) (piPG0 D F Gc kA kB) (tapp kB) Gc kB False)
         (funTmEqg phc D (tpi kA kB F Gc) (kpi kA kB) (piPF0 D F kA kB) (piPG0 D F Gc kA kB) (tapp kB) Gc kB False).

Lemma pi_isty D kA kB F Gc : haspred D Pe -> isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB).
Proof.
  intros Hp HF HG. destruct (ext_ok D _ _ (isty_wf _ _ _ HF) Hp HF) as [_ Hp1].
  exact (decode _ _ _ (ty_piform _ _ _ _ _ (isty_code_e _ _ _ Hp HF) (isty_code_e _ _ _ Hp1 HG))).
Qed.

Lemma pi_comps0 D kA kB F Gc : wf D -> haspred D Pe -> notP (kpi kA kB) -> isty D F kA ->
  isty (evar F kA :: D) Gc kB ->
  (forall E r (w : wren E r D), L (rank (kpi kA kB)) E (ren r F) kA (piPF0 D F kA kB E r w)) /\
  (forall E r (w : wren E r D) a, typ E a (ren r F) kA ->
     L (rank (kpi kA kB)) E (inst1 (ren (upr r) Gc) a) kB (C0 (rank (kpi kA kB)) E (inst1 (ren (upr r) Gc) a) kB)).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB]. split.
  - intros E r w. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption
                                   | eapply ren_isty; eassumption].
  - intros E r w a Ha. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption |].
    eapply isty_subst; [| exact Ha]. eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.

Lemma pi_pack0 D kA kB F Gc : wf D -> haspred D Pe -> notP (kpi kA kB) -> isty D F kA ->
  isty (evar F kA :: D) Gc kB -> L (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) (piPack0 D kA kB F Gc).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (pi_comps0 _ _ _ _ _ Hw Hp Hk HF HG) as [XF XG].
  apply LRgl_recg.
  apply (LRgpi phc False _ _ D (tpi kA kB F Gc) (kpi kA kB) kA kB F Gc (piPF0 D F kA kB) (piPG0 D F Gc kA kB));
    try assumption.
  - apply redTy_refl_g, pi_isty; assumption.
  - apply kle_refl.
  - intros E r w. apply LRgl_recg. exact (XF E r w).
  - intros E r w a h. apply LRgl_recg. exact (XG E r w a (LRgl_escTm _ _ _ _ _ _ (XF E r w) h)).
  - intros E r w a b ha hb hab.
    pose proof (LRgl_escTm _ _ _ _ _ _ (XF E r w) ha) as Ha.
    pose proof (LRgl_escTm _ _ _ _ _ _ (XF E r w) hb) as Hb.
    pose proof (LRgl_escTmEq _ _ _ _ _ _ _ (XF E r w) hab) as Hab.
    pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
    eapply LRgl_pEq; [exact (XG E r w a Ha) | lia |].
    apply (e_inst_tyeq E (ren r F) kA (ren (upr r) Gc) kB a b HpE); [| exact Hab].
    eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.

(** ** β *)

Lemma beta_redTm0 E F t Cod kA kB c T : typ (evar F kA :: E) t Cod kB -> isty (evar F kA :: E) Cod kB ->
  typ E c F kA -> tyeq E (inst1 Cod c) T kB -> redTmg phc E (tapp kB (tlam kB F t) c) (inst1 t c) T kB.
Proof.
  intros Ht HC Hc HT. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Ht)) as [_ HF].
  unfold redTmg. splits.
  - eapply reds_step; [apply r_beta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ (ty_lam _ _ _ _ _ _ HF Ht) Hc HC) HT).
  - eapply ty_conv; [exact (ty_subst _ _ _ _ _ _ _ Ht Hc) | exact HT].
  - exact (eq_conv _ _ _ _ _ _ (pi_beta _ _ _ _ _ _ _ Ht Hc) HT).
Qed.

(** Two λs applied to related arguments. *)
Lemma lam_app0 G A kA b B kB D s1 s2 : VT (evar A kA :: G) b B kB -> typ (evar A kA :: G) b B kB ->
  wf D -> haspred D Pe -> VS D s1 s2 G ->
  forall E r (w : wren E r D) a c P R, L (rank kA) E (ren r (subst s1 A)) kA P -> pTmEq P a c ->
  L (rank kB) E (inst1 (ren (upr r) (subst (ups s1) B)) a) kB R ->
  pTmEq R (tapp kB (ren r (tlam kB (subst s1 A) (subst (ups s1) b))) a)
          (tapp kB (ren r (tlam kB (subst s2 A) (subst (ups s2) b))) c).
Proof.
  intros Vb Tb Hw Hp V E r w a c P R XP Hac XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VS_wk _ _ _ _ _ _ w V) as VE.
  assert (XP' : L (rank kA) E (subst (fun n => ren r (s1 n)) A) kA P) by (rewrite <- ren_subst; exact XP).
  pose proof (VS_ext _ _ _ _ _ _ _ _ _ VE XP' Hac) as V'.
  destruct (Vb E _ _ HwE HpE V') as [Q (YQ & HQ)].
  rewrite !subst_kripke in YQ. rewrite !subst_kripke in HQ.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ YQ XR) HQ) as HR.
  destruct (VS_typ _ _ _ _ _ _ _ Tb HwE HpE V') as (_ & _ & _ & EB).
  rewrite !subst_kripke in EB.
  destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb)) as [HG HA].
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp V) as (HiA1 & Tb1 & IB1).
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp (VS_refl_r _ _ _ _ HG Hw Hp V)) as (HiA2 & Tb2 & IB2).
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (_ & _ & EA).
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HiA1 w) w) as R1.
  pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HiA2 w) w) as R2.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XP Hac) as [ha hc].
  pose proof (LRgl_escTm _ _ _ _ _ _ XP ha) as ta. pose proof (LRgl_escTm _ _ _ _ _ _ XP hc) as tc.
  pose proof (ty_conv _ _ _ _ _ tc (ren_tyeq _ _ _ _ _ _ EA w)) as tc'.
  pose proof (proj2 (proj2 (LRgl_wf _ _ _ _ _ XR))) as HiR.
  pose proof (beta_redTm0 _ _ _ _ _ _ a _ (ren_typ _ _ _ _ _ _ Tb1 R1) (ren_isty _ _ _ _ _ IB1 R1) ta
                (tyeq_refl _ _ _ HiR)) as red1.
  pose proof (beta_redTm0 _ _ _ _ _ _ c _ (ren_typ _ _ _ _ _ _ Tb2 R2) (ren_isty _ _ _ _ _ IB2 R2) tc'
                (tyeq_sym _ _ _ _ EB)) as red2.
  cbn [ren]. exact (L_anti2 _ _ _ _ _ _ _ _ _ XR red1 red2 HR).
Qed.

(** ** λ *)

Lemma v_lam G A b B kA kB : isty G A kA -> typ (evar A kA :: G) b B kB -> VT (evar A kA :: G) b B kB ->
  VT G (tlam kB A b) (tpi kA kB A B) (kpi kA kB).
Proof.
  intros HA Tb Vb. vstart. cbn [subst].
  pose proof (ty_lam _ _ _ _ _ _ HA Tb) as Tl.
  destruct (VS_typ _ _ _ _ _ _ _ Tl Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp V) as (HiA & _ & IB).
  pose proof (VS_refl_l _ _ _ _ V) as Vl.
  destruct (notP_dec (kpi kA kB)) as [Hk|Hk].
  2: { rewrite Hk in *. destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kP) D (tpi kA kB (subst s A) (subst (ups s) B)) kP
                                    (le_n _) Hw Hp ltac:(rewrite <- Hk; apply pi_isty; assumption)) as [P X].
       exists P. split; [exact X | exact (prop_tmeq0 _ _ _ _ _ _ X T1 T2 T12)]. }
  destruct (pi_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  exists (piPack0 D kA kB (subst s A) (subst (ups s) B)). split; [apply pi_pack0; assumption|].
  assert (LP : forall s2, VS D s s2 G -> forall E r (w : wren E r D) a c (h : pTm (piPF0 D (subst s A) kA kB E r w) a),
     pTmEq (piPF0 D (subst s A) kA kB E r w) a c ->
     pTmEq (piPG0 D (subst s A) (subst (ups s) B) kA kB E r w a h)
       (tapp kB (ren r (tlam kB (subst s A) (subst (ups s) b))) a)
       (tapp kB (ren r (tlam kB (subst s2 A) (subst (ups s2) b))) c)).
  { intros s2 V2 E r w a c h Hac. cbn.
    pose proof (XF E r w) as XP. pose proof (XG E r w a (LRgl_escTm _ _ _ _ _ _ XP h)) as XR.
    destruct (LRl_up_g (rank (kpi kA kB)) (rank kA) _ _ _ _ HrA (le_n _) XP) as [P' [XP' EP]].
    destruct (LRl_up_g (rank (kpi kA kB)) (rank kB) _ _ _ _ HrB (le_n _) XR) as [R' [XR' ER]].
    apply (PE_tmeq2 _ _ _ _ ER).
    exact (lam_app0 _ _ _ _ _ _ _ _ _ Vb Tb Hw Hp V2 E r w a c P' R' XP' (PE_tmeq1 _ _ _ _ EP Hac) XR'). }
  assert (PFr : forall E r w a, pTm (piPF0 D (subst s A) kA kB E r w) a -> pTmEq (piPF0 D (subst s A) kA kB E r w) a a)
    by (intros E r w a h; exact (LRgl_tmrefl _ _ _ _ _ _ (XF E r w) h)).
  assert (PGL : forall E r w a h, L (rank (kpi kA kB)) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB
                                   (piPG0 D (subst s A) (subst (ups s) B) kA kB E r w a h))
    by (intros E r w a h; exact (XG E r w a (LRgl_escTm _ _ _ _ _ _ (XF E r w) h))).
  cbn [pTmEq piPack0]. unfold funTmEqg, funTmg. splits.
  - exact T1.
  - intros _. splits.
    + exists (tlam kB (subst s A) (subst (ups s) b)). split; [apply redTm0_refl; exact T1 | exact I].
    + intros E r w a h _. exact (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (PGL E r w a h) (LP s Vl E r w a a h (PFr E r w a h)))).
    + intros E r w a c h hc [[]|Hac] _ _. exact (LP s Vl E r w a c h Hac).
  - exact T2.
  - intros _. splits.
    + exists (tlam kB (subst s' A) (subst (ups s') b)). split; [apply redTm0_refl; exact T2 | exact I].
    + intros E r w a h _. exact (proj2 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (PGL E r w a h) (LP s' V E r w a a h (PFr E r w a h)))).
    + intros E r w a c h hc [[]|Hac] _ _.
      pose proof (PGL E r w a h) as XR.
      exact (L_trans _ _ _ _ _ _ _ _ XR (L_sym _ _ _ _ _ _ _ XR (LP s' V E r w a a h (PFr E r w a h)))
               (LP s' V E r w a c h Hac)).
  - exact T12.
  - intros _ E r w a h _. exact (LP s' V E r w a a h (PFr E r w a h)).
Qed.

(** ** Application *)

Lemma v_app G f a A B kA kB : typ G f (tpi kA kB A B) (kpi kA kB) -> typ G a A kA -> isty (evar A kA :: G) B kB ->
  VT G f (tpi kA kB A B) (kpi kA kB) -> VT G a A kA -> VT G (tapp kB f a) (inst1 B a) kB.
Proof.
  intros Tf Ta HB Vf Va. vstart. rewrite subst_inst1', subst_scons. cbn [subst].
  pose proof (ty_app _ _ _ _ _ _ _ Tf Ta HB) as Tapp.
  destruct (VS_typ _ _ _ _ _ _ _ Tapp Hw Hp V) as (T1 & T2 & T12 & _).
  rewrite subst_inst1', subst_scons in T1, T2, T12. cbn [subst] in T1, T2, T12.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & Ta12 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tf Hw Hp V) as (Tf1 & Tf2 & Tf12 & _). cbn [subst] in Tf1, Tf2, Tf12.
  pose proof (isty_subst _ _ _ _ _ _ IB Ta1) as HiBa.
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kB) _ _ _ (le_n _) Hw Hp HiBa) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kB) as [HkB|HkB].
  2: { subst kB. exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12). }
  assert (Hk : notP (kpi kA kB)) by (destruct kA, kB; cbn in *; auto).
  destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (pi_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Hff)]. cbn [subst] in Xf, Hff.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xf (pi_pack0 _ _ _ _ _ Hw Hp Hk HiA IB)) Hff) as H.
  cbn [pTmEq piPack0] in H. unfold funTmEqg, funTmg in H.
  destruct H as (_ & (_ & Hg) & _ & Hfg).
  destruct (Hg Hk) as (_ & _ & Hg3). specialize (Hfg Hk).
  pose proof (wren_id _ Hw) as wid.
  pose proof (XF D (fun n => n) wid) as X1. pose proof X1 as X1'. rewrite ren_id in X1'.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & Haa)].
  pose proof (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ Xa (le_n _) HrA X1') Haa) as Haa1.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X1 Haa1) as [h h'].
  assert (Hok : elimOk (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) (tapp kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a)).
  { unfold elimOk, codT. rewrite ren_id, ren_upr_id. split.
    - intros f0 Hf0. exact (ty_app _ _ _ _ _ _ _ Hf0 Ta1 IB).
    - intros f0 g0 Hfg0. exact (cong_app _ _ _ _ _ _ _ _ _ Hfg0 (eq_refl' _ _ _ _ Ta1) IB). }
  pose proof (e_inst_tyeq _ _ _ _ _ _ _ Hp IB Ta12) as Ebb.
  assert (Hok2 : elimOk2 (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) (tapp kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a) (subst s' a)).
  { unfold elimOk2, codT. rewrite ren_id, ren_upr_id. intros f0 Hf0. split.
    - exact (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ Hf0 Ta2 IB) (tyeq_sym _ _ _ _ Ebb)).
    - exact (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf0) Ta12 IB). }
  pose proof (Hfg D (fun n => n) wid _ h Hok) as H1.
  pose proof (Hg3 D (fun n => n) wid _ _ h h' (or_intror Haa1) Hok Hok2) as H2.
  pose proof (XG D (fun n => n) wid _ (LRgl_escTm _ _ _ _ _ _ X1 h)) as XR.
  pose proof (L_trans _ _ _ _ _ _ _ _ XR H1 H2) as H12.
  rewrite !ren_id in H12. rewrite ren_upr_id in XR. rewrite ren_upr_id in H12.
  exact (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XR HrB (le_n _) X0) H12).
Qed.
