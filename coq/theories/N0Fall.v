(** * Fundamental lemma, layer 0: [∀]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFund8 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  N0Valid N0Fund1 N0Aux N0Pi NFund7 NFund9.

(** ** The [∀] pack *)

Definition fallPF0 (D : ctx) (F : tm) (i : nat) (kB : kind) : forall E r, wren E r D -> Pack :=
  fun E r _ => C0 (rank (kpi (kG i) kB)) E (ren r F) (kG i).

Definition fallPG0 (D : ctx) (F Gc : tm) (i : nat) (kB : kind) :
    forall E r (w : wren E r D) a, pTm (fallPF0 D F i kB E r w) a -> Pack :=
  fun E r _ a _ => C0 (rank (kpi (kG i) kB)) E (inst1 (ren (upr r) Gc) a) kB.

Definition fallPack0 (D : ctx) (i : nat) (kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tfall i kB F Gc) (kpi (kG i) kB) (fallPF0 D F i kB) (fallPG0 D F Gc i kB) B (tfall i kB))
         (funTmg ph0 D (tfall i kB F Gc) (kpi (kG i) kB) (fallPF0 D F i kB) (fallPG0 D F Gc i kB) (tinst kB) Gc kB False)
         (funTmEqg ph0 D (tfall i kB F Gc) (kpi (kG i) kB) (fallPF0 D F i kB) (fallPG0 D F Gc i kB) (tinst kB) Gc kB False).

Lemma fall_isty D i kB F Gc : haspred D Pe -> isty D F (kG i) -> isty (evar F (kG i) :: D) Gc kB ->
  isty D (tfall i kB F Gc) (kpi (kG i) kB).
Proof.
  intros Hp HF HG. destruct (ext_ok D _ _ (isty_wf _ _ _ HF) Hp HF) as [_ Hp1].
  exact (decode _ _ _ (ty_fallform _ _ _ _ _ (isty_code_e _ _ _ Hp HF) (isty_code_e _ _ _ Hp1 HG))).
Qed.

Lemma fall_comps0 D i kB F Gc : wf D -> haspred D Pe -> notP (kpi (kG i) kB) -> isty D F (kG i) ->
  isty (evar F (kG i) :: D) Gc kB ->
  (forall E r (w : wren E r D), L (rank (kpi (kG i) kB)) E (ren r F) (kG i) (fallPF0 D F i kB E r w)) /\
  (forall E r (w : wren E r D) a, typ E a (ren r F) (kG i) ->
     L (rank (kpi (kG i) kB)) E (inst1 (ren (upr r) Gc) a) kB (C0 (rank (kpi (kG i) kB)) E (inst1 (ren (upr r) Gc) a) kB)).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB]. split.
  - intros E r w. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption
                                   | eapply ren_isty; eassumption].
  - intros E r w a Ha. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption |].
    eapply isty_subst; [| exact Ha]. eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.

Lemma fall_pack0 D i kB F Gc : wf D -> haspred D Pe -> notP (kpi (kG i) kB) -> isty D F (kG i) ->
  isty (evar F (kG i) :: D) Gc kB -> L (rank (kpi (kG i) kB)) D (tfall i kB F Gc) (kpi (kG i) kB) (fallPack0 D i kB F Gc).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (fall_comps0 _ _ _ _ _ Hw Hp Hk HF HG) as [XF XG].
  apply LRgl_recg.
  apply (LRgfall ph0 False _ _ D (tfall i kB F Gc) (kpi (kG i) kB) i kB F Gc (fallPF0 D F i kB) (fallPG0 D F Gc i kB));
    try assumption.
  - apply redTy_refl_g, fall_isty; assumption.
  - apply kle_refl.
  - intros E r w. apply LRgl_recg. exact (XF E r w).
  - intros E r w a h. apply LRgl_recg. exact (XG E r w a (LRgl_escTm _ _ _ _ _ _ (XF E r w) h)).
  - intros E r w a b ha hb.
    pose proof (LRgl_escTm _ _ _ _ _ _ (XF E r w) ha) as Ha.
    pose proof (LRgl_escTm _ _ _ _ _ _ (XF E r w) hb) as Hb.
    pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
    pose proof (ghost_irr _ _ _ _ _ HpE (ren_isty _ _ _ _ _ HF w) Ha Hb) as Hab.
    eapply LRgl_pEq; [exact (XG E r w a Ha) | lia |].
    apply (e_inst_tyeq E (ren r F) (kG i) (ren (upr r) Gc) kB a b HpE); [| exact Hab].
    eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.


(** ** Instantiation redexes *)

Lemma Lbeta_redTm0 E F t Cod i k c T : isty E F (kG i) -> typ (evar F (kG i) :: E) t Cod k ->
  tmeq (erestr Pc :: evar (wk F) (kG i) :: evar F (kG i) :: E) (wk t) (ren (upr S) t) (wk Cod) k ->
  isty (evar F (kG i) :: E) Cod k -> typ E c F (kG i) -> tyeq E (inst1 Cod c) T k ->
  redTmg ph0 E (tinst k (tLam k F t) c) (inst1 t c) T k.
Proof.
  intros HF Ht Hirr HC Hc HT. unfold redTmg. splits.
  - eapply reds_step; [apply r_ibeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ (ty_Lam _ _ _ _ _ _ HF Ht Hirr) Hc HC) HT).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Ht Hc) HT).
  - exact (eq_conv _ _ _ _ _ _ (fall_beta _ _ _ _ _ _ _ HF Ht Hirr Hc) HT).
Qed.

(** The syntactic premises of [Λ] at a substitution, renamed into a world. *)
Lemma Lam_syn0 G A b B i k D s s' E r : isty G A (kG i) -> typ (evar A (kG i) :: G) b B k ->
  tmeq (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  wf D -> haspred D Pe -> VS D s s' G -> wren E r D ->
  isty E (ren r (subst s A)) (kG i) /\
  typ (evar (ren r (subst s A)) (kG i) :: E) (ren (upr r) (subst (ups s) b)) (ren (upr r) (subst (ups s) B)) k /\
  tmeq (erestr Pc :: evar (wk (ren r (subst s A))) (kG i) :: evar (ren r (subst s A)) (kG i) :: E)
       (wk (ren (upr r) (subst (ups s) b))) (ren (upr S) (ren (upr r) (subst (ups s) b)))
       (wk (ren (upr r) (subst (ups s) B))) k /\
  isty (evar (ren r (subst s A)) (kG i) :: E) (ren (upr r) (subst (ups s) B)) k.
Proof.
  intros HA Tb Hirr Hw Hp V w.
  pose proof (proj1 (proj2 fundamental) _ _ _ HA) as VA.
  pose proof (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Tb) as Vb.
  pose proof (VTm_VTy _ _ _ _ _ Vb) as VB.
  pose proof (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ Hirr) as Vi.
  pose proof (VSubEq_refl_l _ _ _ _ (VS_e _ _ _ _ (isty_wf _ _ _ HA) Hw Hp V)) as Ve.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (Lam_syn _ _ _ _ _ _ _ _ _ _ VA VB Vb Vi Hw Hp Ve HiA (tyeq_refl _ _ _ HiA)) as (T1 & I1 & H1).
  exact (Lam_ren _ _ _ _ _ _ _ _ HiA T1 H1 I1 w).
Qed.

(** Two [Λ]s instantiated at related arguments. *)
Lemma Lam_inst0 G A i b B k D s1 s2 : isty G A (kG i) -> VT (evar A (kG i) :: G) b B k ->
  typ (evar A (kG i) :: G) b B k ->
  tmeq (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  wf D -> haspred D Pe -> VS D s1 s2 G ->
  forall E r (w : wren E r D) a c P R, L (rank (kG i)) E (ren r (subst s1 A)) (kG i) P -> pTmEq P a c ->
  L (rank k) E (inst1 (ren (upr r) (subst (ups s1) B)) a) k R ->
  pTmEq R (tinst k (ren r (tLam k (subst s1 A) (subst (ups s1) b))) a)
          (tinst k (ren r (tLam k (subst s2 A) (subst (ups s2) b))) c).
Proof.
  intros HA Vb Tb Hirr Hw Hp V E r w a c P R XP Hac XR.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VS_wk _ _ _ _ _ _ w V) as VE.
  assert (XP' : L (rank (kG i)) E (subst (fun n => ren r (s1 n)) A) (kG i) P) by (rewrite <- ren_subst; exact XP).
  pose proof (VS_ext _ _ _ _ _ _ _ _ _ VE XP' Hac) as V'.
  destruct (Vb E _ _ HwE HpE V') as [Q (YQ & HQ)].
  rewrite !subst_kripke in YQ. rewrite !subst_kripke in HQ.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ YQ XR) HQ) as HR.
  destruct (VS_typ _ _ _ _ _ _ _ Tb HwE HpE V') as (_ & _ & _ & EB).
  rewrite !subst_kripke in EB.
  pose proof (isty_wf _ _ _ HA) as HG.
  destruct (Lam_syn0 _ _ _ _ _ _ _ _ _ _ _ HA Tb Hirr Hw Hp V w) as (HF1 & Tb1 & Ti1 & IB1).
  destruct (Lam_syn0 _ _ _ _ _ _ _ _ _ _ _ HA Tb Hirr Hw Hp (VS_refl_r _ _ _ _ HG Hw Hp V) w) as (HF2 & Tb2 & Ti2 & IB2).
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (_ & _ & EA).
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XP Hac) as [ha hc].
  pose proof (LRgl_escTm _ _ _ _ _ _ XP ha) as ta. pose proof (LRgl_escTm _ _ _ _ _ _ XP hc) as tc.
  pose proof (ty_conv _ _ _ _ _ tc (ren_tyeq _ _ _ _ _ _ EA w)) as tc'.
  pose proof (proj2 (proj2 (LRgl_wf _ _ _ _ _ XR))) as HiR.
  pose proof (Lbeta_redTm0 _ _ _ _ _ _ a _ HF1 Tb1 Ti1 IB1 ta (tyeq_refl _ _ _ HiR)) as red1.
  pose proof (Lbeta_redTm0 _ _ _ _ _ _ c _ HF2 Tb2 Ti2 IB2 tc' (tyeq_sym _ _ _ _ EB)) as red2.
  cbn [ren]. exact (L_anti2 _ _ _ _ _ _ _ _ _ XR red1 red2 HR).
Qed.

(** ** Λ *)

Lemma v_Lam G A b B i k : isty G A (kG i) -> typ (evar A (kG i) :: G) b B k ->
  tmeq (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  VT (evar A (kG i) :: G) b B k -> VT G (tLam k A b) (tfall i k A B) (kpi (kG i) k).
Proof.
  intros HA Tb Hirr Vb. vstart. cbn [subst].
  pose proof (ty_Lam _ _ _ _ _ _ HA Tb Hirr) as Tl.
  destruct (VS_typ _ _ _ _ _ _ _ Tl Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_body_typ _ _ _ _ _ _ _ _ _ Tb Hw Hp V) as (HiA & _ & IB).
  pose proof (VS_refl_l _ _ _ _ V) as Vl.
  destruct (notP_dec (kpi (kG i) k)) as [Hk|Hk].
  2: { rewrite Hk in *. destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kP) D (tfall i k (subst s A) (subst (ups s) B)) kP
                                    (le_n _) Hw Hp ltac:(rewrite <- Hk; apply fall_isty; assumption)) as [P X].
       exists P. split; [exact X | exact (prop_tmeq0 _ _ _ _ _ _ X T1 T2 T12)]. }
  destruct (fall_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  exists (fallPack0 D i k (subst s A) (subst (ups s) B)). split; [apply fall_pack0; assumption|].
  assert (LP : forall s2, VS D s s2 G -> forall E r (w : wren E r D) a c (h : pTm (fallPF0 D (subst s A) i k E r w) a),
     pTmEq (fallPF0 D (subst s A) i k E r w) a c ->
     pTmEq (fallPG0 D (subst s A) (subst (ups s) B) i k E r w a h)
       (tinst k (ren r (tLam k (subst s A) (subst (ups s) b))) a)
       (tinst k (ren r (tLam k (subst s2 A) (subst (ups s2) b))) c)).
  { intros s2 V2 E r w a c h Hac. cbn.
    pose proof (XF E r w) as XP. pose proof (XG E r w a (LRgl_escTm _ _ _ _ _ _ XP h)) as XR.
    destruct (LRl_up_g (rank (kpi (kG i) k)) (rank (kG i)) _ _ _ _ HrA (le_n _) XP) as [P' [XP' EP]].
    destruct (LRl_up_g (rank (kpi (kG i) k)) (rank k) _ _ _ _ HrB (le_n _) XR) as [R' [XR' ER]].
    apply (PE_tmeq2 _ _ _ _ ER).
    exact (Lam_inst0 _ _ _ _ _ _ _ _ _ HA Vb Tb Hirr Hw Hp V2 E r w a c P' R' XP' (PE_tmeq1 _ _ _ _ EP Hac) XR'). }
  assert (PFr : forall E r w a, pTm (fallPF0 D (subst s A) i k E r w) a -> pTmEq (fallPF0 D (subst s A) i k E r w) a a)
    by (intros E r w a h; exact (LRgl_tmrefl _ _ _ _ _ _ (XF E r w) h)).
  assert (PGL : forall E r w a h, L (rank (kpi (kG i) k)) E (inst1 (ren (upr r) (subst (ups s) B)) a) k
                                   (fallPG0 D (subst s A) (subst (ups s) B) i k E r w a h))
    by (intros E r w a h; exact (XG E r w a (LRgl_escTm _ _ _ _ _ _ (XF E r w) h))).
  cbn [pTmEq fallPack0]. unfold funTmEqg, funTmg. splits.
  - exact T1.
  - intros _. splits.
    + exists (tLam k (subst s A) (subst (ups s) b)). split; [apply redTm0_refl; exact T1 | exact I].
    + intros E r w a h _. exact (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (PGL E r w a h) (LP s Vl E r w a a h (PFr E r w a h)))).
    + intros E r w a c h hc [[]|Hac] _ _. exact (LP s Vl E r w a c h Hac).
  - exact T2.
  - intros _. splits.
    + exists (tLam k (subst s' A) (subst (ups s') b)). split; [apply redTm0_refl; exact T2 | exact I].
    + intros E r w a h _. exact (proj2 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (PGL E r w a h) (LP s' V E r w a a h (PFr E r w a h)))).
    + intros E r w a c h hc [[]|Hac] _ _.
      pose proof (PGL E r w a h) as XR.
      exact (L_trans _ _ _ _ _ _ _ _ XR (L_sym _ _ _ _ _ _ _ XR (LP s' V E r w a a h (PFr E r w a h)))
               (LP s' V E r w a c h Hac)).
  - exact T12.
  - intros _ E r w a h _. exact (LP s' V E r w a a h (PFr E r w a h)).
Qed.

(** ** Instantiation *)

Lemma v_inst G f a A B i kB : typ G f (tfall i kB A B) (kpi (kG i) kB) -> typ G a A (kG i) -> isty (evar A (kG i) :: G) B kB ->
  VT G f (tfall i kB A B) (kpi (kG i) kB) -> VT G a A (kG i) -> VT G (tinst kB f a) (inst1 B a) kB.
Proof.
  intros Tf Ta HB Vf Va. vstart. rewrite subst_inst1', subst_scons. cbn [subst].
  pose proof (ty_inst _ _ _ _ _ _ _ Tf Ta HB) as Tapp.
  destruct (VS_typ _ _ _ _ _ _ _ Tapp Hw Hp V) as (T1 & T2 & T12 & _).
  rewrite subst_inst1', subst_scons in T1, T2, T12. cbn [subst] in T1, T2, T12.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & Ta12 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Tf Hw Hp V) as (Tf1 & Tf2 & Tf12 & _). cbn [subst] in Tf1, Tf2, Tf12.
  pose proof (isty_subst _ _ _ _ _ _ IB Ta1) as HiBa.
  destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kB) _ _ _ (le_n _) Hw Hp HiBa) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kB) as [HkB|HkB].
  2: { subst kB. exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12). }
  assert (Hk : notP (kpi (kG i) kB)) by (destruct kB; cbn in *; auto).
  destruct (rank_pi _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (fall_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Hff)]. cbn [subst] in Xf, Hff.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xf (fall_pack0 _ _ _ _ _ Hw Hp Hk HiA IB)) Hff) as H.
  cbn [pTmEq fallPack0] in H. unfold funTmEqg, funTmg in H.
  destruct H as (_ & (_ & Hg) & _ & Hfg).
  destruct (Hg Hk) as (_ & _ & Hg3). specialize (Hfg Hk).
  pose proof (wren_id _ Hw) as wid.
  pose proof (XF D (fun n => n) wid) as X1. pose proof X1 as X1'. rewrite ren_id in X1'.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & Haa)].
  pose proof (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ Xa (le_n _) HrA X1') Haa) as Haa1.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X1 Haa1) as [h h'].
  assert (Hok : elimOk (tfall i kB (subst s A) (subst (ups s) B)) (kpi (kG i) kB) (tinst kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a)).
  { unfold elimOk, codT. rewrite ren_id, ren_upr_id. split.
    - intros f0 Hf0. exact (ty_inst _ _ _ _ _ _ _ Hf0 Ta1 IB).
    - intros f0 g0 Hfg0. exact (cong_inst _ _ _ _ _ _ _ _ _ Hfg0 (eq_refl' _ _ _ _ Ta1) IB). }
  pose proof (e_inst_tyeq _ _ _ _ _ _ _ Hp IB Ta12) as Ebb.
  assert (Hok2 : elimOk2 (tfall i kB (subst s A) (subst (ups s) B)) (kpi (kG i) kB) (tinst kB) (subst (ups s) B) kB
                  D (fun n => n) (subst s a) (subst s' a)).
  { unfold elimOk2, codT. rewrite ren_id, ren_upr_id. intros f0 Hf0. split.
    - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf0 Ta2 IB) (tyeq_sym _ _ _ _ Ebb)).
    - exact (cong_inst _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf0) Ta12 IB). }
  pose proof (Hfg D (fun n => n) wid _ h Hok) as H1.
  pose proof (Hg3 D (fun n => n) wid _ _ h h' (or_intror Haa1) Hok Hok2) as H2.
  pose proof (XG D (fun n => n) wid _ (LRgl_escTm _ _ _ _ _ _ X1 h)) as XR.
  pose proof (L_trans _ _ _ _ _ _ _ _ XR H1 H2) as H12.
  rewrite !ren_id in H12. rewrite ren_upr_id in XR. rewrite ren_upr_id in H12.
  exact (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XR HrB (le_n _) X0) H12).
Qed.
