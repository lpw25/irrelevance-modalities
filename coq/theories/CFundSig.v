(** * Layer C, fundamental lemma: [Σ], the units and the empty type. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFundMain
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort.

(** ** Generic helpers *)

(** Elements of a pack at sort [ℙ]. *)
Lemma sig_prop_in D T P t u : haspred D -> LRC D T kP P -> typ D t T kP -> typ D u T kP -> pTmEq P t u.
Proof.
  intros Hp X Ht Hu. apply (PE_tmeq2 _ _ _ _ (inv_propC _ _ _ _ X eq_refl)).
  cbn. unfold irrTmEq. split; [exact Ht|]. split; [exact Hu|].
  apply prop_irr; [exact Hp | exact (proj2 (proj2 (LRC_wf _ _ _ _ X))) | exact Ht | exact Hu].
Qed.

(** ** Units and the empty type *)

Lemma f_ty_unitformC G : wf G -> VTmC G tunit (tsort kP) (usort kP).
Proof.
  intros Hw. apply (closed_codeC _ _ _ tstar); [intros D HD; apply ty_unitform; exact HD
  | reflexivity | reflexivity | intros; apply nfcC_unit | intros D HD; apply nfT_prop, decode, ty_unitform, HD].
Qed.

Lemma f_ty_emptyformC G : wf G -> VTmC G tempty (tsort kP) (usort kP).
Proof.
  intros Hw. apply (closed_codeC _ _ _ tstar); [intros D HD; apply ty_emptyform; exact HD
  | reflexivity | reflexivity | intros; apply nfcC_empty | intros D HD; apply nfT_prop, decode, ty_emptyform, HD].
Qed.

Lemma f_ty_unitTformC G : wf G -> VTmC G tunitT (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros Hw. apply (closed_codeC _ _ _ tunitT); [intros D HD; apply ty_unitTform; exact HD
  | reflexivity | reflexivity | intros; apply nfcC_unitT
  | intros D HD; apply nfT_unit; [exact Logic.I | apply redTy_refl, decode, ty_unitTform, HD]].
Qed.

Lemma f_ty_starC G : wf G -> VTmC G tstar tunit kP.
Proof.
  intros _. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (ty_star _ Hw) as H. split; [exact H|]. split; [apply tyeq_refl; exact (c_typ_isty _ _ _ _ Hp H)|].
  intros P X. cbn [subst] in X. eapply sig_prop_in; [exact Hp | exact X | exact H | exact H].
Qed.

(** The relevant unit. *)
Lemma sig_unit_in D P t u : LRC D tunitT (kT 0) P -> typ D t tunitT (kT 0) -> typ D u tunitT (kT 0) ->
  tmeq D t u tunitT (kT 0) -> pTmEq P t u.
Proof.
  intros X Ht Hu E. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & Hi).
  apply (PE_tmeq2 _ _ _ _ (inv_unitC _ _ _ _ X I (redTy_refl _ _ _ Hi))).
  cbn. split; [exact Ht|]. split; [exact Hu | exact E].
Qed.

Lemma f_ty_starTC G : wf G -> VTmC G tstarT tunitT (kT 0).
Proof.
  intros _. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (ty_starT _ Hw) as H. split; [exact H|]. split; [apply tyeq_refl; exact (c_typ_isty _ _ _ _ Hp H)|].
  intros P X. cbn [subst] in X. eapply sig_unit_in; [exact X | exact H | exact H | apply eq_refl'; exact H].
Qed.

Lemma f_unitT_etaC G a : typ G a tunitT (kT 0) -> VTmC G a tunitT (kT 0) -> VTmEqC G a tstarT tunitT (kT 0).
Proof.
  intros _ Va. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ha. cbn [subst] in Ha.
  pose proof (ty_starT _ Hw) as H. split; [exact Ha|]. split; [apply tyeq_refl; exact (c_typ_isty _ _ _ _ Hp H)|].
  intros P X. cbn [subst] in X. eapply sig_unit_in; [exact X | exact Ha | exact H | apply unitT_eta; exact Ha].
Qed.

(** [exfalso] is neutral. *)
Lemma sig_ne_exfalso k B a : neutral phc (texfalso k B a).
Proof. split; cbn; tauto. Qed.

Lemma sig_exfalso G B B' a a' k : VTyEqC G B B' k -> tyeq G B B' k -> VTmEqC G a a' tempty kP ->
  VTmEqC G (texfalso k B a) (texfalso k B' a') B k.
Proof.
  intros VB EB Va. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EB V) as E12.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ (tyeq_l _ _ _ _ EB) V) as E11.
  destruct (c_tyeq_isty _ _ _ _ Hp E12) as [HB1 HB2].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ha. cbn [subst] in Ha.
  pose proof (VTmEqC_typ_r _ _ _ _ _ _ _ _ Va Hw Hp V) as Ha'. cbn [subst] in Ha'.
  pose proof (ty_exfalso _ _ _ _ Ha HB1) as Hn1.
  pose proof (ty_conv _ _ _ _ _ (ty_exfalso _ _ _ _ Ha' HB2) (tyeq_sym _ _ _ _ E12)) as Hn2.
  pose proof (VTyEqC_K _ _ _ _ _ _ _ VB Hw Hp V) as KB.
  split; [exact Hn1|]. split; [exact E11|].
  intros P X. eapply LRC_reflect_eq; [exact X | exact Hn1 | exact Hn2 | apply sig_ne_exfalso | apply sig_ne_exfalso | |].
  - apply cong_exfalso; [exact E12 | apply prop_irr; [exact Hp | exact (c_typ_isty _ _ _ _ Hp Ha) | exact Ha | exact Ha']].
  - intros E r w. cbn [ren].
    destruct (KB E r w) as (v & N1 & N2).
    pose proof (ren_typ _ _ _ _ _ _ Ha w) as Ha1. pose proof (ren_typ _ _ _ _ _ _ Ha' w) as Ha2. cbn [ren] in Ha1, Ha2.
    exists (texfalso k v tstar), (ren r (subst s B)), k, (ren r (subst s' B')), k.
    split; [apply nfneC_exfalso; assumption|]. split; [apply samecls_refl|].
    split; [apply tyeqk_refl; exact (ren_isty _ _ _ _ _ HB1 w)|].
    split; [apply nfneC_exfalso; assumption|]. split; [apply samecls_refl|].
    apply (tyeqk_of _ _ _ k); [apply samecls_refl | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ E12 w)].
Qed.

Lemma f_ty_exfalsoC G a B k : VTmC G a tempty kP -> VTyC G B k -> isty G B k -> VTmC G (texfalso k B a) B k.
Proof. intros Va VB HB. apply sig_exfalso; [exact VB | apply tyeq_refl; exact HB | exact Va]. Qed.

Lemma f_cong_exfalsoC G B B' a a' k : VTyEqC G B B' k -> tyeq G B B' k -> VTmEqC G a a' tempty kP ->
  VTmEqC G (texfalso k B a) (texfalso k B' a') B k.
Proof. exact (sig_exfalso G B B' a a' k). Qed.

(** ** The [Σ] code *)

Lemma f_cong_sigC G A A' B B' kA kB : tmeq G A A' (tsort kA) (usort kA) ->
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEqC G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros EA0 VA VB. apply codeVC. intros D s s' Hw Hp V. cbn [subst].
  pose proof (VSubC_up_eq _ _ _ _ _ _ (tyeq_l _ _ _ _ (tyeq_decode _ _ _ _ EA0)) Hw Hp V) as [Hw1 VU].
  destruct (codeVC_out _ _ _ _ _ _ _ VA Hw Hp V) as (HA1 & HA2 & EA & NA & SA).
  destruct (codeVC_out _ _ _ _ _ _ _ VB Hw1 (hp_var _ _ _ Hp) VU) as (HB1 & HB2 & EB & NB & SB).
  pose proof (decode _ _ _ HA1) as IA1. pose proof (decode _ _ _ HA2) as IA2.
  pose proof (tyeq_decode _ _ _ _ EA) as TA.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ HB2 IA2 (tyeq_sym _ _ _ _ TA)) as HB2'.
  split; [apply ty_sigform; assumption|]. split; [apply ty_sigform; assumption|].
  split; [apply cong_sig; assumption|].
  pose proof (ty_sigform _ _ _ _ _ HA1 HB1) as TX. pose proof (ty_sigform _ _ _ _ _ HA2 HB2') as TY.
  split.
  - apply nfK2_whnf_code; [exact TX | exact TY|].
    intros E r w. cbn [ren]. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    destruct (NA E r w) as (vA & NA1 & NA2). cbn [ren] in NA1, NA2.
    pose proof (ren_isty _ _ _ _ _ IA1 w) as IA1'. pose proof (ren_isty _ _ _ _ _ IA2 w) as IA2'.
    pose proof (ren_tyeq _ _ _ _ _ _ TA w) as TA'.
    destruct (NB _ _ (wren_up_isty _ _ _ _ _ IA1' w)) as (vB & NB1 & NB2). cbn [ren] in NB1, NB2.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ NB2 HpE IA2' (tyeq_sym _ _ _ _ TA')) as NB2'.
    exists (tsig kA kB vA vB). split; apply nfcC_sig; try apply kle_refl; assumption.
  - intros E r w. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_typ _ _ _ _ _ _ TX w) as TXE. pose proof (ren_typ _ _ _ _ _ _ TY w) as TYE.
    cbn [ren] in TXE, TYE |- *.
    destruct (notP_dec (ksig kA kB)) as [Hk | Hk].
    + pose proof (ren_isty _ _ _ _ _ IA1 w) as IA1'. pose proof (ren_isty _ _ _ _ _ IA2 w) as IA2'.
      pose proof (ren_tyeq _ _ _ _ _ _ TA w) as TA'.
      destruct (SA E r w) as (uA & SA1 & SA2).
      destruct (SB _ _ (wren_up_isty _ _ _ _ _ IA1' w)) as (uB & SB1 & SB2).
      pose proof (nfT_ctx _ _ _ _ _ _ _ SB2 HpE IA2' (tyeq_sym _ _ _ _ TA')) as SB2'.
      exists (tsig kA kB uA uB). split.
      * eapply nfT_sig; [exact Hk | exact (redTy_refl _ _ _ (decode _ _ _ TXE)) | exact SA1 | exact SB1].
      * eapply nfT_sig; [exact Hk | exact (redTy_refl _ _ _ (decode _ _ _ TYE)) | exact SA2 | exact SB2'].
    + rewrite Hk in TXE, TYE |- *. exists tstar. split; apply nfT_prop; apply decode; assumption.
Qed.

Lemma f_ty_sigformC G A B kA kB : typ G A (tsort kA) (usort kA) ->
  VTmC G A (tsort kA) (usort kA) -> VTmC (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTmC G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof. intros HA VA VB. exact (f_cong_sigC _ _ _ _ _ _ _ (eq_refl' _ _ _ _ HA) VA VB). Qed.

(** ** The [Σ] type *)

Lemma f_tyeq_sigC G A A' B B' kA kB : VTyEqC G A A' kA -> VTyEqC (evar A kA :: G) B B' kB -> tyeq G A A' kA ->
  isty G (tsig kA kB A B) (ksig kA kB) -> isty G (tsig kA kB A' B') (ksig kA kB) ->
  VTyEqC G (tsig kA kB A B) (tsig kA kB A' B') (ksig kA kB).
Proof.
  intros VA VB EA HX HY. vstartC.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HX V)) as HXs.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HY (VSubC_refl_r _ _ _ _ V))) as HYs.
  cbn [subst] in HXs, HYs |- *.
  destruct (notP_dec (ksig kA kB)) as [Hk | Hk]; [| rewrite Hk in HXs, HYs |- *; exists tstar; split; apply nfT_prop; assumption].
  destruct (VSubC_up_eq _ _ _ _ _ _ (tyeq_l _ _ _ _ EA) Hw Hp V) as [Hw1 Vu].
  destruct (VA D s s' Hw Hp V) as (uA & SA1 & SA2).
  destruct (VB _ _ _ Hw1 (hp_var _ _ _ Hp) Vu)
    as (uB & SB1 & SB2).
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  exists (tsig kA kB uA uB). split.
  - eapply nfT_sig; [exact Hk | exact (redTy_refl _ _ _ HXs) | exact SA1 | exact SB1].
  - eapply nfT_sig; [exact Hk | exact (redTy_refl _ _ _ HYs) | exact SA2 |].
    exact (nfT_ctx _ _ _ _ _ _ _ SB2 Hp (proj2 (c_tyeq_isty _ _ _ _ Hp EAs)) (tyeq_sym _ _ _ _ EAs)).
Qed.

(** ** Reduction of projections of pairs *)

Lemma sig_anti_eq E A k P t t' u u' : LRC E A k P -> redTmC E t t' A k -> redTmC E u u' A k ->
  pTmEq P t' u' -> pTmEq P t u.
Proof.
  intros X R1 R2 H. destruct (LRC_pTmEq_pTm _ _ _ _ X _ _ H) as [H1 H2].
  pose proof (proj2 (LRC_anti _ _ _ _ X _ _ R1 H1)) as E1.
  pose proof (proj2 (LRC_anti _ _ _ _ X _ _ R2 H2)) as E2.
  apply (LRC_tmtrans _ _ _ _ _ _ _ X E1). apply (LRC_tmtrans _ _ _ _ _ _ _ X H). exact (LRC_tmsym _ _ _ _ _ _ X E2).
Qed.

Section SigWorld.
  Variables (E : ctx) (Hw : wf E) (Hp : haspred E) (kA kB : kind) (A1 B1 a1 b1 a2 b2 : tm).
  Hypotheses (IA : isty E A1 kA) (IB : isty (evar A1 kA :: E) B1 kB)
    (Ta1 : typ E a1 A1 kA) (Ta2 : typ E a2 A1 kA) (Eab : tmeq E a1 a2 A1 kA)
    (Tb1 : typ E b1 (inst1 B1 a1) kB) (Tb2 : typ E b2 (inst1 B1 a1) kB).

  Lemma sw_inst a a' : tmeq E a a' A1 kA -> tyeq E (inst1 B1 a) (inst1 B1 a') kB.
  Proof. intros H. apply (inst_tyeq_c E A1 kA _ _ _ _ _ Hp); [apply tyeq_refl; exact IB | exact H]. Qed.

  Lemma sw_Tb2 : typ E b2 (inst1 B1 a2) kB.
  Proof. exact (ty_conv _ _ _ _ _ Tb2 (sw_inst _ _ Eab)). Qed.

  Lemma sw_pair1 : typ E (tpair kA kB a1 b1) (tsig kA kB A1 B1) (ksig kA kB).
  Proof. exact (ty_pair _ _ _ _ _ _ _ IA IB Ta1 Tb1). Qed.

  Lemma sw_pair2 : typ E (tpair kA kB a2 b2) (tsig kA kB A1 B1) (ksig kA kB).
  Proof. exact (ty_pair _ _ _ _ _ _ _ IA IB Ta2 sw_Tb2). Qed.

  Lemma sw_F1 : redTmC E (tfst kA kB (tpair kA kB a1 b1)) a1 A1 kA.
  Proof.
    split; [eapply reds_step; [apply r_fstbeta | apply reds_refl]|].
    split; [exact (ty_fst _ _ _ _ _ _ sw_pair1 IA IB)|]. split; [exact Ta1|].
    exact (sig_beta1 _ _ _ _ _ _ _ IA IB Ta1 Tb1).
  Qed.

  Lemma sw_F2 : redTmC E (tfst kA kB (tpair kA kB a2 b2)) a2 A1 kA.
  Proof.
    split; [eapply reds_step; [apply r_fstbeta | apply reds_refl]|].
    split; [exact (ty_fst _ _ _ _ _ _ sw_pair2 IA IB)|]. split; [exact Ta2|].
    exact (sig_beta1 _ _ _ _ _ _ _ IA IB Ta2 sw_Tb2).
  Qed.

  Lemma sw_S1 : redTmC E (tsnd kA kB (tpair kA kB a1 b1)) b1 (inst1 B1 a1) kB.
  Proof.
    split; [eapply reds_step; [apply r_sndbeta | apply reds_refl]|].
    split; [|split; [exact Tb1 | exact (sig_beta2 _ _ _ _ _ _ _ IA IB Ta1 Tb1)]].
    eapply ty_conv; [exact (ty_snd _ _ _ _ _ _ sw_pair1 IA IB)|].
    apply sw_inst. exact (proj2 (proj2 (proj2 sw_F1))).
  Qed.

  Lemma sw_S2 : redTmC E (tsnd kA kB (tpair kA kB a2 b2)) b2 (inst1 B1 a1) kB.
  Proof.
    pose proof (tyeq_sym _ _ _ _ (sw_inst _ _ Eab)) as EB.
    split; [eapply reds_step; [apply r_sndbeta | apply reds_refl]|].
    split; [|split; [exact Tb2 | exact (eq_conv _ _ _ _ _ _ (sig_beta2 _ _ _ _ _ _ _ IA IB Ta2 sw_Tb2) EB)]].
    eapply ty_conv; [exact (ty_snd _ _ _ _ _ _ sw_pair2 IA IB)|].
    eapply tyeq_trans; [apply sw_inst; exact (proj2 (proj2 (proj2 sw_F2))) | exact EB].
  Qed.
End SigWorld.

(** ** Pairs are reducible *)

Lemma sig_inv D kA kB A1 B1 P : notP (ksig kA kB) -> LRC D (tsig kA kB A1 B1) (ksig kA kB) P ->
  exists PF PG,
      (forall E r (w : wren E r D), LRC E (ren r A1) kA (PF E r w)) /\
      (forall E r (w : wren E r D) a (h : pTm (PF E r w) a), LRC E (inst1 (ren (upr r) B1) a) kB (PG E r w a h)) /\
      (forall E r (w : wren E r D) a b (ha : pTm (PF E r w) a), pTm (PF E r w) b ->
         pTmEq (PF E r w) a b -> pEq (PG E r w a ha) (inst1 (ren (upr r) B1) b)) /\
      PackEq P (mkPack (fun C => binderEqC D (tsig kA kB A1 B1) (ksig kA kB) PF PG C (tsig kA kB))
                       (sigTmC D (tsig kA kB A1 B1) (ksig kA kB) PF PG B1 kB kA A1)
                       (sigTmEqC D (tsig kA kB A1 B1) (ksig kA kB) PF PG B1 kB kA A1)).
Proof.
  intros Hk X. destruct (LRC_wf _ _ _ _ X) as (_ & _ & Hi).
  exact (inv_sigC _ _ _ _ X _ _ _ _ Hk (redTy_refl _ _ _ Hi)).
Qed.

Lemma sig_pair_in D kA kB A1 B1 P a1 b1 a2 b2 : wf D -> haspred D -> notP (ksig kA kB) ->
  LRC D (tsig kA kB A1 B1) (ksig kA kB) P -> isty D A1 kA -> isty (evar A1 kA :: D) B1 kB ->
  (forall E r (w : wren E r D) Q, LRC E (ren r A1) kA Q -> pTmEq Q (ren r a1) (ren r a2)) ->
  (forall E r (w : wren E r D) Q, LRC E (inst1 (ren (upr r) B1) (ren r a1)) kB Q -> pTmEq Q (ren r b1) (ren r b2)) ->
  pTmEq P (tpair kA kB a1 b1) (tpair kA kB a2 b2).
Proof.
  intros Hw Hp Hk X IA IB Ha Hb.
  destruct (sig_inv _ _ _ _ _ _ Hk X) as (PF & PG & XF & XG & PP & EP).
  (* Facts at every world. *)
  assert (W : forall E r (w : wren E r D),
    let a1' := ren r a1 in let a2' := ren r a2 in let b1' := ren r b1 in let b2' := ren r b2 in
    let A1' := ren r A1 in let B1' := ren (upr r) B1 in
    exists Q, LRC E (inst1 B1' a1') kB Q /\
      isty E A1' kA /\ isty (evar A1' kA :: E) B1' kB /\
      typ E a1' A1' kA /\ typ E a2' A1' kA /\ tmeq E a1' a2' A1' kA /\
      typ E b1' (inst1 B1' a1') kB /\ typ E b2' (inst1 B1' a1') kB /\
      pTmEq (PF E r w) a1' a2' /\ pTmEq Q b1' b2').
  { intros E r w. cbv zeta. pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_isty _ _ _ _ _ IA w) as IA'. pose proof (ren_isty _ _ _ _ _ IB (wren_up_isty _ _ _ _ _ IA' w)) as IB'.
    pose proof (Ha E r w _ (XF E r w)) as HaE.
    pose proof (LRC_pTmEq_l _ _ _ _ _ _ (XF E r w) HaE) as Ta1.
    destruct (packability _ _ _ HpE (isty_subst _ _ _ _ _ _ IB' Ta1)) as [Q XQ].
    pose proof (Hb E r w _ XQ) as HbE.
    exists Q. split; [exact XQ|]. split; [exact IA'|]. split; [exact IB'|]. split; [exact Ta1|].
    split; [exact (LRC_pTmEq_r _ _ _ _ _ _ (XF E r w) HaE)|]. split; [exact (LRC_pTmEq _ _ _ _ _ _ (XF E r w) HaE)|].
    split; [exact (LRC_pTmEq_l _ _ _ _ _ _ XQ HbE)|]. split; [exact (LRC_pTmEq_r _ _ _ _ _ _ XQ HbE)|].
    split; assumption. }
  (* Projections at every world. *)
  assert (PR : forall E r (w : wren E r D),
    pTmEq (PF E r w) (tfst kA kB (ren r (tpair kA kB a1 b1))) (tfst kA kB (ren r (tpair kA kB a2 b2))) /\
    (forall x, pTmEq (PF E r w) x (tfst kA kB (ren r (tpair kA kB a1 b1))) ->
      forall h : pTm (PF E r w) x,
        pTm (PG E r w x h) (tsnd kA kB (ren r (tpair kA kB a1 b1))) /\
        pTm (PG E r w x h) (tsnd kA kB (ren r (tpair kA kB a2 b2))) /\
        pTmEq (PG E r w x h) (tsnd kA kB (ren r (tpair kA kB a1 b1))) (tsnd kA kB (ren r (tpair kA kB a2 b2))))).
  { intros E r w. destruct (W E r w) as (Q & XQ & IA' & IB' & Ta1 & Ta2 & Eab & Tb1 & Tb2 & HaE & HbE).
    pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE. cbn [ren].
    assert (F1 : redTmC E (tfst kA kB (tpair kA kB (ren r a1) (ren r b1))) (ren r a1) (ren r A1) kA)
      by (eapply sw_F1; eassumption).
    assert (F2 : redTmC E (tfst kA kB (tpair kA kB (ren r a2) (ren r b2))) (ren r a2) (ren r A1) kA)
      by (eapply sw_F2; eassumption).
    assert (S1 : redTmC E (tsnd kA kB (tpair kA kB (ren r a1) (ren r b1))) (ren r b1) (inst1 (ren (upr r) B1) (ren r a1)) kB)
      by (eapply sw_S1; eassumption).
    assert (S2 : redTmC E (tsnd kA kB (tpair kA kB (ren r a2) (ren r b2))) (ren r b2) (inst1 (ren (upr r) B1) (ren r a1)) kB)
      by (eapply sw_S2; eassumption).
    pose proof (sig_anti_eq _ _ _ _ _ _ _ _ (XF E r w) F1 F2 HaE) as HF.
    split; [exact HF|]. intros x Hx h.
    pose proof (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ HaE) as [Ha1 _].
    pose proof (proj2 (LRC_anti _ _ _ _ (XF E r w) _ _ F1 Ha1)) as Hfa.
    pose proof (PP E r w x _ h Ha1 (LRC_tmtrans _ _ _ _ _ _ _ (XF E r w) Hx Hfa)) as EG.
    pose proof (LRC_conv _ _ _ _ _ _ (XG E r w x h) XQ EG) as PQ.
    pose proof (sig_anti_eq _ _ _ _ _ _ _ _ XQ S1 S2 HbE) as HS.
    pose proof (LRC_pTmEq_pTm _ _ _ _ XQ _ _ HS) as [HS1 HS2].
    split; [exact (PE_tm2 _ _ _ PQ HS1)|]. split; [exact (PE_tm2 _ _ _ PQ HS2)|]. exact (PE_tmeq2 _ _ _ _ PQ HS). }
  (* Typing at [D]. *)
  pose proof (wren_id _ Hw) as wid.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ (XF D _ wid) (Ha D _ wid _ (XF D _ wid))) as Ta1. rewrite !ren_id in Ta1.
  pose proof (LRC_pTmEq _ _ _ _ _ _ (XF D _ wid) (Ha D _ wid _ (XF D _ wid))) as Eab'.
  rewrite !ren_id in Eab'.
  pose proof (LRC_pTmEq_r _ _ _ _ _ _ (XF D _ wid) (Ha D _ wid _ (XF D _ wid))) as Ta2. rewrite !ren_id in Ta2.
  destruct (packability _ _ _ Hp (isty_subst _ _ _ _ _ _ IB Ta1)) as [Q1 XQ1].
  pose proof (Hb D _ wid Q1) as H1. rewrite !ren_id, ren_upr_id' in H1. specialize (H1 XQ1).
  pose proof (LRC_pTmEq _ _ _ _ _ _ XQ1 H1) as Ebb.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XQ1 H1) as Tb1.
  pose proof (LRC_pTmEq_r _ _ _ _ _ _ XQ1 H1) as Tb2.
  pose proof (sw_pair1 D kA kB _ _ _ _ IA IB Ta1 Tb1) as P1.
  assert (P2 : typ D (tpair kA kB a2 b2) (tsig kA kB A1 B1) (ksig kA kB)).
  { apply ty_pair; try assumption. eapply ty_conv; [exact Tb2|]. exact (sw_inst D Hp kA kB A1 B1 IB _ _ Eab'). }
  apply (PE_tmeq2 _ _ _ _ EP). cbn. unfold sigTmEqC, sigTmC.
  split; [split; [exact P1|]|]; [| split; [split; [exact P2|]|]; [| split]].
  - intros E r w _. destruct (PR E r w) as [HF HS].
    destruct (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ HF) as [h1 _]. exists h1.
    exact (proj1 (HS _ (LRC_tmrefl _ _ _ _ (XF E r w) _ h1) h1)).
  - intros E r w _. destruct (PR E r w) as [HF HS].
    destruct (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ HF) as [_ h2]. exists h2.
    exact (proj1 (proj2 (HS _ (LRC_tmsym _ _ _ _ _ _ (XF E r w) HF) h2))).
  - exact (cong_pair _ _ _ _ _ _ _ _ _ IA IB Eab' Ebb).
  - intros E r w _. destruct (PR E r w) as [HF HS]. split; [exact HF|].
    intros h. destruct (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ HF) as [h1 _].
    exact (proj2 (proj2 (HS _ (LRC_tmrefl _ _ _ _ (XF E r w) _ h) h))).
Qed.

(** ** Substitution identities *)

Lemma sig_inst_ren r s B a : inst1 (ren (upr r) (subst (ups s) B)) (ren r (subst s a)) =
  subst (fun n => ren r (s n)) (inst1 B a).
Proof. rewrite subst_inst1', <- subst_kripke, ren_subst. reflexivity. Qed.

(** The [Σ] type at a substitution. *)
Lemma sig_at G A B kA kB D s s' : isty G A kA -> isty (evar A kA :: G) B kB -> wf D -> haspred D ->
  VSubC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) kB /\
  isty D (subst s' A) kA /\ isty (evar (subst s' A) kA :: D) (subst (ups s') B) kB /\
  tyeq D (subst s A) (subst s' A) kA /\
  tyeq (evar (subst s A) kA :: D) (subst (ups s) B) (subst (ups s') B) kB /\
  tyeq D (tsig kA kB (subst s A) (subst (ups s) B)) (tsig kA kB (subst s' A) (subst (ups s') B)) (ksig kA kB).
Proof.
  intros IA IB Hw Hp V.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ IA V) as [IA1 EA].
  pose proof (VSubC_up _ _ _ _ _ _ IA Hw Hp V) as VU.
  pose proof (VSubC_up _ _ _ _ _ _ IA Hw Hp (VSubC_refl_r _ _ _ _ V)) as VU'.
  destruct (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ IA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ IB VU) as [IB1 EB].
  pose proof (VSubC_refl_r _ _ _ _ V) as V'.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ IA V') as [IA2 _].
  destruct (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ IA Hw Hp V') (hp_var _ _ _ Hp) _ _ _ IB VU') as [IB2 _].
  split; [exact IA1|]. split; [exact IB1|]. split; [exact IA2|]. split; [exact IB2|]. split; [exact EA|]. split; [exact EB|].
  exact (tyeq_sig_c _ Hp _ _ _ _ _ _ EA EB).
Qed.

(** ** Pairs *)

Lemma sig_pair G A B a a' b b' kA kB : isty G A kA -> isty (evar A kA :: G) B kB ->
  VTmEqC G a a' A kA -> VTmEqC G b b' (inst1 B a) kB ->
  VTmEqC G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Proof.
  intros IA IB Va Vb. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  pose proof (VSubC_refl_r _ _ _ _ V) as V'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp V) as Tb. rewrite subst_inst1 in Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ Va) Hw Hp V') as Ta'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ (VTmEqC_refl_r _ _ _ _ _ Vb) Hw Hp V') as Tb'.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp V') as Tb''.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Va Hw Hp V') as Eaa. rewrite !subst_inst1 in Tb', Tb''.
  pose proof (ty_pair _ _ _ _ _ _ _ IA1 IB1 Ta Tb) as P1.
  assert (P2 : typ D (tpair kA kB (subst s' a') (subst s' b')) (tsig kA kB (subst s A) (subst (ups s) B)) (ksig kA kB)).
  { eapply ty_conv; [|apply tyeq_sym; exact ES]. apply ty_pair; try assumption.
    eapply ty_conv; [exact Tb'|]. exact (sw_inst D Hp kA kB _ _ IB2 _ _ Eaa). }
  split; [exact P1|]. split; [exact ES|].
  intros P X. destruct (notP_dec (ksig kA kB)) as [Hk | Hk].
  - eapply sig_pair_in; try eassumption.
    + intros E r w Q XQ. rewrite ren_subst in XQ. rewrite !ren_subst.
      exact (VTmEqC_at _ _ _ _ _ _ _ _ _ Va (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) (VSubC_wk _ _ _ _ _ _ w V) XQ).
    + intros E r w Q XQ. rewrite sig_inst_ren in XQ. rewrite !ren_subst.
      exact (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) (VSubC_wk _ _ _ _ _ _ w V) XQ).
  - rewrite Hk in X, P1, P2. eapply sig_prop_in; [exact Hp | exact X | exact P1 | exact P2].
Qed.

Lemma f_ty_pairC G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> VTmC G a A kA -> VTmC G b (inst1 B a) kB ->
  VTmC G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Proof. exact (sig_pair G A B a a b b kA kB). Qed.

Lemma f_cong_pairC G A B a a' b b' kA kB : isty G A kA -> isty (evar A kA :: G) B kB ->
  VTmEqC G a a' A kA -> VTmEqC G b b' (inst1 B a) kB ->
  VTmEqC G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Proof. exact (sig_pair G A B a a' b b' kA kB). Qed.

(** ** Projections *)

Lemma sig_ksig_P kA kB : ksig kA kB = kP -> kA = kP /\ kB = kP.
Proof. destruct kA, kB; cbn; try discriminate; auto. Qed.

Lemma sig_proj G A B p p' kA kB D s s' : isty G A kA -> isty (evar A kA :: G) B kB ->
  VTmEqC G p p' (tsig kA kB A B) (ksig kA kB) -> wf D -> haspred D -> VSubC D s s' G ->
  (forall Q, LRC D (subst s A) kA Q -> pTmEq Q (tfst kA kB (subst s p)) (tfst kA kB (subst s' p'))) /\
  (forall Q, LRC D (inst1 (subst (ups s) B) (tfst kA kB (subst s p))) kB Q ->
     pTmEq Q (tsnd kA kB (subst s p)) (tsnd kA kB (subst s' p'))).
Proof.
  intros IA IB Vp Hw Hp V.
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  destruct (Vp D s s' Hw Hp V) as (P & X & _ & H). cbn [subst] in X.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X H) as Tp1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X H) as Tp2.
  destruct (notP_dec (ksig kA kB)) as [Hk | Hk].
  - destruct (sig_inv _ _ _ _ _ _ Hk X) as (PF & PG & XF & XG & PP & EP).
    pose proof (PE_tmeq1 _ _ _ _ EP H) as H'. cbn in H'.
    destruct H' as ((_ & C1) & _ & _ & C).
    pose proof (wren_id _ Hw) as wid.
    pose proof (projOkC_sig_c _ _ _ Hp Hk _ _ _ _ PF _ _ wid (redTy_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ X))))) as Hok.
    destruct (C _ _ wid Hok) as [Cf Cs]. destruct (C1 _ _ wid Hok) as [h _].
    pose proof (XG _ _ wid _ h) as XG0. pose proof (Cs h) as Cs0.
    set (Pk := PG D _ wid _ h) in *. clearbody Pk. clear Cs.
    rewrite !ren_id in Cf. rewrite !ren_id in Cs0. rewrite !ren_id in XG0. rewrite ren_upr_id' in XG0.
    split.
    + intros Q XQ. pose proof (XF _ _ wid) as XF0. rewrite ren_id in XF0.
      apply (LRC_irrel _ _ _ _ XF0 _ XQ). exact Cf.
    + intros Q XQ. apply (LRC_irrel _ _ _ _ XG0 _ XQ). exact Cs0.
  - destruct (sig_ksig_P _ _ Hk) as [-> ->]. rewrite Hk in Tp1, Tp2. split.
    + intros Q XQ. eapply sig_prop_in; [exact Hp | exact XQ | |]; eapply ty_fst; eassumption.
    + intros Q XQ. eapply sig_prop_in; [exact Hp | exact XQ | eapply ty_snd; eassumption |].
      eapply ty_conv; [eapply ty_snd; eassumption|]. apply (sw_inst D Hp kP kP _ _ IB1).
      apply eq_sym. eapply cong_fst; [exact (LRC_pTmEq _ _ _ _ _ _ X H) | exact IA1 | exact IB1].
Qed.

Lemma f_cong_fstC G A B p p' kA kB : VTmEqC G p p' (tsig kA kB A B) (ksig kA kB) -> isty G A kA ->
  isty (evar A kA :: G) B kB -> VTmEqC G (tfst kA kB p) (tfst kA kB p') A kA.
Proof.
  intros Vp IA IB. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vp Hw Hp V) as Tp. cbn [subst] in Tp.
  split; [exact (ty_fst _ _ _ _ _ _ Tp IA1 IB1)|]. split; [exact EA|].
  exact (proj1 (sig_proj _ _ _ _ _ _ _ _ _ _ IA IB Vp Hw Hp V)).
Qed.

Lemma f_ty_fstC G A B p kA kB : VTmC G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA ->
  isty (evar A kA :: G) B kB -> VTmC G (tfst kA kB p) A kA.
Proof. exact (f_cong_fstC G A B p p kA kB). Qed.

Lemma f_cong_sndC G A B p p' kA kB : VTmEqC G p p' (tsig kA kB A B) (ksig kA kB) -> isty G A kA ->
  isty (evar A kA :: G) B kB -> VTmEqC G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB.
Proof.
  intros Vp IA IB. apply mkVC. intros D s s' Hw Hp V. rewrite !subst_inst1. cbn [subst].
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vp Hw Hp V) as Tp. cbn [subst] in Tp.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ Vp) Hw Hp V) as Epp. cbn [subst] in Epp.
  split; [exact (ty_snd _ _ _ _ _ _ Tp IA1 IB1)|]. split.
  - apply (inst_tyeq_c D (subst s A) kA _ _ _ _ _ Hp); [exact EB|]. exact (cong_fst _ _ _ _ _ _ _ Epp IA1 IB1).
  - exact (proj2 (sig_proj _ _ _ _ _ _ _ _ _ _ IA IB Vp Hw Hp V)).
Qed.

Lemma f_ty_sndC G A B p kA kB : VTmC G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA ->
  isty (evar A kA :: G) B kB -> VTmC G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Proof. exact (f_cong_sndC G A B p p kA kB). Qed.

(** ** Computation rules *)

Lemma f_sig_beta1C G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> VTmC G a A kA ->
  VTmC G b (inst1 B a) kB -> VTmEqC G (tfst kA kB (tpair kA kB a b)) a A kA.
Proof.
  intros IA IB Va Vb. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp V) as Tb. rewrite subst_inst1 in Tb.
  assert (R : redTmC D (tfst kA kB (tpair kA kB (subst s a) (subst s b))) (subst s a) (subst s A) kA)
    by (eapply sw_F1; eassumption).
  split; [exact (proj1 (proj2 R))|]. split; [exact EA|].
  intros P X. pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Va Hw Hp V X) as H.
  eapply sig_anti_eq; [exact X | exact R | apply redTmC_refl; exact (LRC_pTmEq_r _ _ _ _ _ _ X H) | exact H].
Qed.

Lemma f_sig_beta2C G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> VTmC G a A kA ->
  VTmC G b (inst1 B a) kB -> VTmEqC G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB.
Proof.
  intros IA IB Va Vb. apply mkVC. intros D s s' Hw Hp V. cbn [subst]. rewrite !subst_inst1.
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Va Hw Hp V) as Eaa.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw Hp V) as Tb. rewrite subst_inst1 in Tb.
  assert (R : redTmC D (tsnd kA kB (tpair kA kB (subst s a) (subst s b))) (subst s b)
                (inst1 (subst (ups s) B) (subst s a)) kB)
    by exact (sw_S1 D Hp kA kB _ _ _ _ IA1 IB1 Ta Tb).
  split; [exact (proj1 (proj2 R))|]. split.
  - apply (inst_tyeq_c D (subst s A) kA _ _ _ _ _ Hp); [exact EB | exact Eaa].
  - intros P X. rewrite <- subst_inst1 in X. pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V X) as H.
    rewrite subst_inst1 in X.
    eapply sig_anti_eq; [exact X | exact R | apply redTmC_refl; exact (LRC_pTmEq_r _ _ _ _ _ _ X H) | exact H].
Qed.

(** η for [Σ]: an element is related to the pair of its projections. *)
Lemma sig_eta_in D kA kB A1 B1 P q : wf D -> haspred D -> notP (ksig kA kB) ->
  LRC D (tsig kA kB A1 B1) (ksig kA kB) P -> isty D A1 kA -> isty (evar A1 kA :: D) B1 kB -> pTm P q ->
  pTmEq P q (tpair kA kB (tfst kA kB q) (tsnd kA kB q)).
Proof.
  intros Hw Hp Hk X IA IB Hq.
  destruct (sig_inv _ _ _ _ _ _ Hk X) as (PF & PG & XF & XG & PP & EP).
  pose proof (PE_tm1 _ _ _ EP Hq) as Hq'. cbn in Hq'. destruct Hq' as [Tq Cq].
  pose proof (redTy_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ X)))) as RT.
  assert (Ok : forall E r (w : wren E r D), projOkC D (tsig kA kB A1 B1) (ksig kA kB) PF B1 kB kA A1 E r w)
    by (intros; exact (projOkC_sig_c _ _ _ Hp Hk _ _ _ _ PF _ _ _ RT)).
  (* The pair is reducible. *)
  assert (Hpair : pTmEq P (tpair kA kB (tfst kA kB q) (tsnd kA kB q)) (tpair kA kB (tfst kA kB q) (tsnd kA kB q))).
  { eapply sig_pair_in; [exact Hw | exact Hp | exact Hk | exact X | exact IA | exact IB | |].
    - intros E r w Q XQ. destruct (Cq E r w (Ok E r w)) as [h _].
      apply (LRC_irrel _ _ _ _ (XF E r w) _ XQ). exact (LRC_tmrefl _ _ _ _ (XF E r w) _ h).
    - intros E r w Q XQ. destruct (Cq E r w (Ok E r w)) as [h Hs].
      apply (LRC_irrel _ _ _ _ (XG E r w _ h) _ XQ). exact (LRC_tmrefl _ _ _ _ (XG E r w _ h) _ Hs). }
  pose proof (PE_tmeq1 _ _ _ _ EP Hpair) as Hp'. cbn in Hp'. destruct Hp' as (Cpair & _).
  apply (PE_tmeq2 _ _ _ _ EP). cbn. unfold sigTmEqC.
  split; [split; assumption|]. split; [exact Cpair|]. split.
  - exact (sig_eta _ _ _ _ _ _ Tq IA IB).
  - intros E r w _. cbn [ren].
    pose proof (wren_haspred _ _ _ w Hp) as HpE.
    pose proof (ren_isty _ _ _ _ _ IA w) as IA'. pose proof (ren_isty _ _ _ _ _ IB (wren_up_isty _ _ _ _ _ IA' w)) as IB'.
    pose proof (ren_typ _ _ _ _ _ _ Tq w) as Tq'. cbn [ren] in Tq'.
    pose proof (ty_fst _ _ _ _ _ _ Tq' IA' IB') as T1. pose proof (ty_snd _ _ _ _ _ _ Tq' IA' IB') as T2.
    assert (F : redTmC E (tfst kA kB (tpair kA kB (tfst kA kB (ren r q)) (tsnd kA kB (ren r q)))) (tfst kA kB (ren r q)) (ren r A1) kA)
      by (eapply sw_F1; eassumption).
    assert (S : redTmC E (tsnd kA kB (tpair kA kB (tfst kA kB (ren r q)) (tsnd kA kB (ren r q)))) (tsnd kA kB (ren r q))
                  (inst1 (ren (upr r) B1) (tfst kA kB (ren r q))) kB)
      by (eapply sw_S1; eassumption).
    destruct (Cq E r w (Ok E r w)) as [h Hs].
    split.
    + apply (LRC_tmsym _ _ _ _ _ _ (XF E r w)).
      eapply sig_anti_eq; [exact (XF E r w) | exact F | apply redTmC_refl; exact T1 | exact (LRC_tmrefl _ _ _ _ (XF E r w) _ h)].
    + intros h'. apply (LRC_tmsym _ _ _ _ _ _ (XG E r w _ h')).
      pose proof (LRC_irrel _ _ _ _ (XG E r w _ h) _ (XG E r w _ h')) as PQ.
      eapply sig_anti_eq; [exact (XG E r w _ h') | exact S | apply redTmC_refl; exact T2 |].
      apply (PE_tmeq1 _ _ _ _ PQ). exact (LRC_tmrefl _ _ _ _ (XG E r w _ h) _ Hs).
Qed.

Lemma f_sig_etaC G A B p kA kB : VTmC G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA ->
  isty (evar A kA :: G) B kB -> VTmEqC G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros Vp IA IB. apply mkVC. intros D s s' Hw Hp V. cbn [subst].
  destruct (sig_at _ _ _ _ _ _ _ _ IA IB Hw Hp V) as (IA1 & IB1 & IA2 & IB2 & EA & EB & ES).
  destruct (Vp D s s' Hw Hp V) as (P0 & X0 & _ & H0). cbn [subst] in X0.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X0 H0) as Tp1. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X0 H0) as Tp2.
  split; [exact Tp1|]. split; [exact ES|].
  intros P X. pose proof (LRC_irrel _ _ _ _ X0 _ X) as PE. pose proof (PE_tmeq1 _ _ _ _ PE H0) as H.
  destruct (notP_dec (ksig kA kB)) as [Hk | Hk].
  - apply (LRC_tmtrans _ _ _ _ _ _ _ X H).
    eapply sig_eta_in; [exact Hw | exact Hp | exact Hk | exact X | exact IA1 | exact IB1 |]. exact (proj2 (LRC_pTmEq_pTm _ _ _ _ X _ _ H)).
  - pose proof (ty_pair _ _ _ _ _ _ _ IA1 IB1 (ty_fst _ _ _ _ _ _ Tp2 IA1 IB1) (ty_snd _ _ _ _ _ _ Tp2 IA1 IB1)) as TP.
    rewrite Hk in X, Tp1, TP. eapply sig_prop_in; [exact Hp | exact X | exact Tp1 | exact TP].
Qed.
