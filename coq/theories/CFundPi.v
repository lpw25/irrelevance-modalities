(** * Layer C, fundamental lemma: [Π] types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReReflect NLReWk NLReAnti NValid NFund0 NFund1 NFund3 NFundMain
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort.

(** ** Generic helpers *)

Lemma pi_notP kA kB : notP kB -> notP (kpi kA kB).
Proof. destruct kB; cbn; auto. Qed.

(** Proof-irrelevant packs. *)
Lemma pi_prop_tmeq D T P t u : LRC D T kP P -> typ D t T kP -> typ D u T kP -> tmeq D t u T kP -> pTmEq P t u.
Proof.
  intros X Ht Hu E. pose proof (inv_propC _ _ _ _ X eq_refl) as PE. apply (PE_tmeq2 _ _ _ _ PE).
  cbn. unfold irrTmEq. split; [exact Ht | split; assumption].
Qed.

(** Extending substitutions, from a reflexive type equality. *)
Lemma pi_kripke G F kA D s s' E r P a b : tyeq G F F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wren E r D -> LRC E (ren r (subst s F)) kA P -> pTmEq P a b ->
  VSubC E (scons a (fun n => ren r (s n))) (scons b (fun n => ren r (s' n))) (evar F kA :: G).
Proof.
  intros HF Hw Hp V w X H. pose proof (VSubC_wk _ _ _ _ _ _ w V) as VE.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
  rewrite ren_subst in X.
  pose proof (subst_tyeq_c _ _ _ HwE HpE _ _ _ _ HF VE) as EF.
  apply (VSubC_ext _ _ _ _ _ _ _ _ P VE X); [exact (LRC_pEq_complete _ _ _ _ X _ EF) | exact H].
Qed.

Lemma pi_up G F kA D s s' : tyeq G F F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wf (evar (subst s F) kA :: D) /\ VSubC (evar (subst s F) kA :: D) (ups s) (ups s') (evar F kA :: G).
Proof.
  intros HF Hw Hp V.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ HF (VSubC_refl_l _ _ _ _ V)) as EF.
  pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) as HFs.
  assert (Hw1 : wf (evar (subst s F) kA :: D)) by (constructor; assumption).
  split; [exact Hw1|].
  pose proof (wren_wk1 _ _ _ Hw1) as w.
  pose proof (wren_haspred _ _ _ w Hp) as Hp1.
  destruct (packability _ _ _ Hp1 (ren_isty _ _ _ _ _ HFs w)) as [P X].
  assert (H0 : pTm P (tvar 0)) by (apply (LRC_var _ _ _ _ X); constructor).
  exact (pi_kripke _ _ _ _ _ _ _ _ _ _ _ HF Hw Hp V w X (LRC_tmrefl _ _ _ _ X _ H0)).
Qed.

(** Typed elimination at two equal arguments. *)
Lemma pi_elimOk2 D T k kA kB F Gc E r a x : haspred D -> wf D -> notP k -> redTy D T (tpi kA kB F Gc) k ->
  wren E r D -> typ E a (ren r F) kA -> typ E x (ren r F) kA -> tmeq E a x (ren r F) kA ->
  elimOk2 T k (tapp kB) Gc kB E r a x.
Proof.
  intros Hp Hw Hk R w Ha Hx Eax. destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
  pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ w Hp) as HpD.
  pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
  pose proof (isty_pi_c _ _ _ _ _ HFD HBD) as HS.
  pose proof (codT_eq _ Hp _ _ w _ _ _ _ _ _ HF HB Eax) as EC. unfold codT in EC.
  unfold elimOk2, codT. intros f Hf. pose proof (tm_down _ _ _ _ _ _ RD Hkle HS Hf) as Hf'. split.
  - eapply ty_conv; [exact (ty_app _ _ _ _ _ _ _ Hf' Hx HBD) | exact EC].
  - exact (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf') Eax HBD).
Qed.

(** One [β] step, backwards. *)
Lemma pi_beta_at D A1 kA kB b1 B1 E r x C Q :
  typ (evar A1 kA :: D) b1 B1 kB -> wren E r D -> typ E x (ren r A1) kA ->
  LRC E C kB Q -> typ E (tapp kB (tlam kB (ren r A1) (ren (upr r) b1)) x) C kB ->
  tyeq E (inst1 (ren (upr r) B1) x) C kB -> pTm Q (inst1 (ren (upr r) b1) x) ->
  pTm Q (tapp kB (tlam kB (ren r A1) (ren (upr r) b1)) x) /\
  pTmEq Q (tapp kB (tlam kB (ren r A1) (ren (upr r) b1)) x) (inst1 (ren (upr r) b1) x).
Proof.
  intros Hb w Hx X Ht EC Hq.
  pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Hb))) as HA1.
  pose proof (ren_isty _ _ _ _ _ HA1 w) as HA1E.
  pose proof (ren_typ _ _ _ _ _ _ Hb (wren_up_isty _ _ _ _ _ HA1E w)) as HbE.
  apply (LRC_anti _ _ _ _ X); [|exact Hq].
  split; [apply reds_one, r_beta|]. split; [exact Ht|]. split; [exact (LRC_pTm _ _ _ _ _ X Hq)|].
  eapply eq_conv; [eapply pi_beta; eassumption | exact EC].
Qed.

(** ** Application *)

Lemma f_cong_appC G f f' a a' A B kA kB :
  VTmEqC G f f' (tpi kA kB A B) (kpi kA kB) -> VTmEqC G a a' A kA -> isty (evar A kA :: G) B kB ->
  VTmEqC G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB.
Proof.
  intros Vf Va HB. vstartC.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) as HA.
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & Ea & Ha)].
  destruct (VTmEqC_refl_l _ _ _ _ _ Va D s s' Hw Hp V) as [Pa0 (Xa0 & Ea0 & Ha0)].
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V Xa0 Ea0 Ha0) as V0.
  destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HB V0) as [Q (XQ & EQ)].
  rewrite !subst_inst1'. exists Q. split; [exact XQ|]. split; [exact EQ|].
  cbn [subst]. rewrite subst_scons in XQ.
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & _ & Hf)]. cbn [subst] in Xf.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xf Hf) as Tf. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xf Hf) as Tf'.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xa Ha) as Ta. pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xa Ha) as Ta'.
  pose proof (LRC_pTmEq _ _ _ _ _ _ Xa Ha) as Eaa.
  destruct (pi_up _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) Hw Hp V) as [Hw1 Vu].
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (proj1 (subst_isty_c _ _ _ Hw1 Hp1 _ _ _ HB Vu)) as HBs.
  destruct (notP_dec kB) as [Hk | ->].
  - pose proof (proj2 (proj2 (LRC_wf _ _ _ _ Xf))) as HT.
    pose proof (redTy_refl _ _ _ HT) as R.
    destruct (inv_piC _ _ _ _ Xf _ _ _ _ (pi_notP _ _ Hk) R) as (PF & PG & XF & XG & Hpe & PE).
    pose proof (PE_tmeq1 _ _ _ _ PE Hf) as Hfe. cbn [pTmEq] in Hfe.
    destruct Hfe as (Ff & Ff' & Eff & Hap).
    pose proof (wren_id _ Hw) as w.
    pose proof (XF D (fun n => n) w) as XF0. rewrite ren_id in XF0.
    pose proof (LRC_irrel _ _ _ _ Xa _ XF0) as PEa.
    pose proof (PE_tm1 _ _ _ PEa (proj1 (LRC_pTmEq_pTm _ _ _ _ Xa _ _ Ha))) as ha.
    pose proof (PE_tm1 _ _ _ PEa (proj2 (LRC_pTmEq_pTm _ _ _ _ Xa _ _ Ha))) as ha'.
    pose proof (PE_tmeq1 _ _ _ _ PEa Ha) as hEa.
    assert (Ta0 : typ D (subst s a) (ren (fun n => n) (subst s A)) kA) by (rewrite ren_id; exact Ta).
    assert (Ta0' : typ D (subst s' a') (ren (fun n => n) (subst s A)) kA) by (rewrite ren_id; exact Ta').
    assert (Eaa0 : tmeq D (subst s a) (subst s' a') (ren (fun n => n) (subst s A)) kA) by (rewrite ren_id; exact Eaa).
    pose proof (elimOk_pi_c _ _ _ Hp (pi_notP _ _ Hk) _ _ _ _ _ _ _ R w Ta0) as O.
    pose proof (pi_elimOk2 _ _ _ _ _ _ _ _ _ _ _ Hp Hw (pi_notP _ _ Hk) R w Ta0 Ta0' Eaa0) as O2.
    pose proof (Hap D (fun n => n) w _ ha O) as E1.
    pose proof (proj2 (proj2 Ff') D (fun n => n) w _ _ ha ha' hEa O O2) as E2.
    rewrite !ren_id in E1. rewrite ?ren_id in E1. rewrite !ren_id in E2.
    pose proof (XG D (fun n => n) w _ ha) as XG0. rewrite ren_upr_id' in XG0.
    pose proof (LRC_irrel _ _ _ _ XG0 _ XQ) as PQ.
    apply (PE_tmeq1 _ _ _ _ PQ). exact (LRC_tmtrans _ _ _ _ _ _ _ XG0 E1 E2).
  - apply (pi_prop_tmeq _ _ _ _ _ XQ).
    + exact (ty_app _ _ _ _ _ _ _ Tf Ta HBs).
    + eapply ty_conv; [exact (ty_app _ _ _ _ _ _ _ Tf' Ta' HBs)|].
      exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl' _ _ _ HBs) (Typing.eq_sym _ _ _ _ _ Eaa)).
    + exact (cong_app _ _ _ _ _ _ _ _ _ (LRC_pTmEq _ _ _ _ _ _ Xf Hf) Eaa HBs).
Qed.

Lemma f_appC G f a A B kA kB :
  VTmC G f (tpi kA kB A B) (kpi kA kB) -> VTmC G a A kA -> isty (evar A kA :: G) B kB ->
  VTmC G (tapp kB f a) (inst1 B a) kB.
Proof. exact (f_cong_appC G f f a a A B kA kB). Qed.

(** ** Abstraction *)

Lemma f_cong_lamC G A A' b b' B kA kB : tyeq G A A' kA -> VTmEqC (evar A kA :: G) b b' B kB ->
  VTmEqC G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Proof.
  intros EA Vb. vstartC.
  pose proof (tyeq_l _ _ _ _ EA) as HAA.
  destruct (pi_up _ _ _ _ _ _ HAA Hw Hp V) as [Hw1 Vu].
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as Tb.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as Eb.
  pose proof (VTmEqC_typ_r _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as Tb'.
  destruct (Vb _ _ _ Hw1 Hp1 Vu) as [Qb (XQb & EQb & _)].
  pose proof (LRC_pEq _ _ _ _ _ XQb EQb) as EBB.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ HAA V) as EAA.
  destruct (c_tyeq_isty _ _ _ _ Hp EAs) as [HsA HsA'].
  pose proof (c_typ_isty _ _ _ _ Hp1 Tb) as HBs.
  pose proof (isty_pi_c _ _ _ _ _ HsA HBs) as HT.
  pose proof (ty_lam _ _ _ _ _ _ HsA Tb) as Tl.
  pose proof (isty_ctx_conv _ _ _ _ _ _ HBs HsA' (tyeq_sym _ _ _ _ EAs)) as HBs'.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ Tb' HsA' (tyeq_sym _ _ _ _ EAs)) as Tb''.
  pose proof (ty_conv _ _ _ _ _ (ty_lam _ _ _ _ _ _ HsA' Tb'')
                (tyeq_pi_c _ Hp _ _ _ _ _ _ (tyeq_sym _ _ _ _ EAs) (tyeq_refl' _ _ _ HBs'))) as Tr.
  pose proof (cong_lam _ _ _ _ _ _ _ _ EAs Eb) as El.
  destruct (packability _ _ _ Hp HT) as [P X].
  exists P. split; [exact X|]. split; [exact (LRC_pEq_complete _ _ _ _ X _ (tyeq_pi_c _ Hp _ _ _ _ _ _ EAA EBB))|].
  cbn [subst].
  destruct (notP_dec kB) as [Hk | ->]; [| exact (pi_prop_tmeq _ _ _ _ _ X Tl Tr El)].
  pose proof (redTy_refl _ _ _ HT) as R.
  destruct (inv_piC _ _ _ _ X _ _ _ _ (pi_notP _ _ Hk) R) as (PF & PG & XF & XG & Hpe & PE).
  apply (PE_tmeq2 _ _ _ _ PE). cbn [pTmEq].
  set (L := tlam kB (subst s A) (subst (ups s) b)) in *.
  set (L' := tlam kB (subst s' A') (subst (ups s') b')) in *.
  (* The bodies at reducibly equal arguments. *)
  assert (K : forall s2 c, VSubC D s s2 G -> VTmEqC (evar A kA :: G) b c B kB ->
            forall E r (w : wren E r D) a x (h : pTm (PF E r w) a), pTmEq (PF E r w) a x ->
            pTmEq (PG E r w a h) (inst1 (ren (upr r) (subst (ups s) b)) a) (inst1 (ren (upr r) (subst (ups s2) c)) x)).
  { intros s2 c V2 Vc E r w a x h Hax.
    pose proof (pi_kripke _ _ _ _ _ _ _ _ _ _ _ HAA Hw Hp V2 w (XF E r w) Hax) as Vk.
    pose proof (XG E r w a h) as XGa. rewrite <- subst_kripke in XGa.
    pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vc (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) Vk XGa) as H.
    rewrite !subst_kripke in H. exact H. }
  pose proof (K s' b' V Vb) as K1.
  pose proof (K s b (VSubC_refl_l _ _ _ _ V) (VTmEqC_refl_l _ _ _ _ _ Vb)) as K0.
  (* [β] at an argument [x] equal to [a]. *)
  assert (BB : forall A1 b1, typ (evar A1 kA :: D) b1 (subst (ups s) B) kB ->
            forall E r (w : wren E r D) a x (h : pTm (PF E r w) a), pTmEq (PF E r w) a x ->
            typ E x (ren r A1) kA ->
            typ E (tapp kB (ren r (tlam kB A1 b1)) x) (codT (subst (ups s) B) r a) kB ->
            pTm (PG E r w a h) (inst1 (ren (upr r) b1) x) ->
            pTmEq (PG E r w a h) (tapp kB (ren r (tlam kB A1 b1)) x) (inst1 (ren (upr r) b1) x)).
  { intros A1 b1 Tb1 E r w a x h Hax Hx Ht Hq.
    pose proof (XG E r w a h) as XGa.
    pose proof (codT_eq _ Hp _ _ w _ _ _ _ _ _ HsA HBs (LRC_pTmEq _ _ _ _ _ _ (XF E r w) Hax)) as EC.
    unfold codT in EC, Ht.
    exact (proj2 (pi_beta_at _ _ _ _ _ _ _ _ _ _ _ Tb1 w Hx XGa Ht EC Hq)). }
  assert (TxL : forall E r (w : wren E r D) x, pTm (PF E r w) x -> typ E x (ren r (subst s A)) kA)
    by (intros E r w x hx; exact (LRC_pTm _ _ _ _ _ (XF E r w) hx)).
  assert (TxL' : forall E r (w : wren E r D) x, pTm (PF E r w) x -> typ E x (ren r (subst s' A')) kA).
  { intros E r w x hx. eapply ty_conv; [exact (TxL E r w x hx) | exact (ren_tyeq _ _ _ _ _ _ EAs w)]. }
  assert (SL : forall E r (w : wren E r D) a x (h : pTm (PF E r w) a), pTmEq (PF E r w) a x ->
            typ E (tapp kB (ren r L) x) (codT (subst (ups s) B) r a) kB ->
            pTmEq (PG E r w a h) (tapp kB (ren r L) x) (inst1 (ren (upr r) (subst (ups s) b)) x)).
  { intros E r w a x h Hax Ht. apply (BB _ _ Tb E r w a x h Hax); [| exact Ht |].
    - exact (TxL E r w x (proj2 (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ Hax))).
    - exact (proj2 (LRC_pTmEq_pTm _ _ _ _ (XG E r w a h) _ _ (K0 E r w a x h Hax))). }
  assert (SL' : forall E r (w : wren E r D) a x (h : pTm (PF E r w) a), pTmEq (PF E r w) a x ->
            typ E (tapp kB (ren r L') x) (codT (subst (ups s) B) r a) kB ->
            pTmEq (PG E r w a h) (tapp kB (ren r L') x) (inst1 (ren (upr r) (subst (ups s') b')) x)).
  { intros E r w a x h Hax Ht. apply (BB _ _ Tb'' E r w a x h Hax); [| exact Ht |].
    - exact (TxL' E r w x (proj2 (LRC_pTmEq_pTm _ _ _ _ (XF E r w) _ _ Hax))).
    - exact (proj2 (LRC_pTmEq_pTm _ _ _ _ (XG E r w a h) _ _ (K1 E r w a x h Hax))). }
  assert (Fun : forall f, typ D f (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) ->
            (forall E r (w : wren E r D) a x (h : pTm (PF E r w) a), pTmEq (PF E r w) a x ->
               typ E (tapp kB (ren r f) x) (codT (subst (ups s) B) r a) kB ->
               pTmEq (PG E r w a h) (tapp kB (ren r f) a) (tapp kB (ren r f) x)) ->
            funTmC D (tpi kA kB (subst s A) (subst (ups s) B)) (kpi kA kB) PF PG (tapp kB) (subst (ups s) B) kB f).
  { intros f Tf Hf. split; [exact Tf|]. split.
    - intros E r w a h O.
      pose proof (LRC_tmrefl _ _ _ _ (XF E r w) _ h) as Haa.
      exact (proj1 (LRC_pTmEq_pTm _ _ _ _ (XG E r w a h) _ _
               (Hf E r w a a h Haa (proj1 O _ (ren_typ _ _ _ _ _ _ Tf w))))).
    - intros E r w a x h hx Hax O O2.
      exact (Hf E r w a x h Hax (proj1 (O2 _ (ren_typ _ _ _ _ _ _ Tf w)))). }
  split; [|split; [|split]].
  - apply Fun; [exact Tl|]. intros E r w a x h Hax Ht.
    pose proof (LRC_tmrefl _ _ _ _ (XF E r w) _ h) as Haa.
    assert (Ta : typ E (tapp kB (ren r L) a) (codT (subst (ups s) B) r a) kB).
    { destruct (elimOk_pi_c _ _ _ Hp (pi_notP _ _ Hk) _ _ _ _ _ _ _ R w (TxL E r w a h)) as [O _].
      exact (O _ (ren_typ _ _ _ _ _ _ Tl w)). }
    pose proof (XG E r w a h) as XGa.
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (SL E r w a a h Haa Ta)|].
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (K0 E r w a x h Hax)|].
    apply (LRC_tmsym _ _ _ _ _ _ XGa). exact (SL E r w a x h Hax Ht).
  - apply Fun; [exact Tr|]. intros E r w a x h Hax Ht.
    pose proof (LRC_tmrefl _ _ _ _ (XF E r w) _ h) as Haa.
    assert (Ta : typ E (tapp kB (ren r L') a) (codT (subst (ups s) B) r a) kB).
    { destruct (elimOk_pi_c _ _ _ Hp (pi_notP _ _ Hk) _ _ _ _ _ _ _ R w (TxL E r w a h)) as [O _].
      exact (O _ (ren_typ _ _ _ _ _ _ Tr w)). }
    pose proof (XG E r w a h) as XGa.
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (SL' E r w a a h Haa Ta)|].
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [apply (LRC_tmsym _ _ _ _ _ _ XGa); exact (K1 E r w a a h Haa)|].
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (K1 E r w a x h Hax)|].
    apply (LRC_tmsym _ _ _ _ _ _ XGa). exact (SL' E r w a x h Hax Ht).
  - exact El.
  - intros E r w a h O.
    pose proof (LRC_tmrefl _ _ _ _ (XF E r w) _ h) as Haa.
    pose proof (XG E r w a h) as XGa.
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (SL E r w a a h Haa (proj1 O _ (ren_typ _ _ _ _ _ _ Tl w)))|].
    eapply (LRC_tmtrans _ _ _ _ _ _ _ XGa); [exact (K1 E r w a a h Haa)|].
    apply (LRC_tmsym _ _ _ _ _ _ XGa). exact (SL' E r w a a h Haa (proj1 O _ (ren_typ _ _ _ _ _ _ Tr w))).
Qed.

Lemma f_lamC G A b B kA kB : isty G A kA -> VTmC (evar A kA :: G) b B kB ->
  VTmC G (tlam kB A b) (tpi kA kB A B) (kpi kA kB).
Proof. intros HA Vb. exact (f_cong_lamC _ _ _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) Vb). Qed.

(** ** [β] and [η] *)

Lemma f_pi_betaC G A b B a kA kB : typ (evar A kA :: G) b B kB ->
  VTmC (evar A kA :: G) b B kB -> VTmC G a A kA ->
  VTmEqC G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB.
Proof.
  intros Hb Vb Va. vstartC.
  pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Hb))) as HA.
  destruct (pi_up _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) Hw Hp V) as [Hw1 Vu].
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as Tb.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (c_typ_isty _ _ _ _ Hp Ta) as HsA.
  pose proof (c_typ_isty _ _ _ _ Hp1 Tb) as HBs.
  pose proof (VSubC_inst _ _ _ _ _ _ _ Hw Hp V Va) as V0.
  destruct (Vb D _ _ Hw Hp V0) as [Q (XQ & EQ & HQ)].
  rewrite !subst_inst1'. exists Q. split; [exact XQ|]. split; [exact EQ|].
  cbn [subst]. rewrite !subst_scons in XQ, HQ |- *. rewrite ?subst_scons in HQ.
  eapply (LRC_tmtrans _ _ _ _ _ _ _ XQ); [|exact HQ].
  apply (LRC_anti _ _ _ _ XQ); [|exact (proj1 (LRC_pTmEq_pTm _ _ _ _ XQ _ _ HQ))].
  split; [apply reds_one, r_beta|]. split; [exact (ty_app _ _ _ _ _ _ _ (ty_lam _ _ _ _ _ _ HsA Tb) Ta HBs)|].
  split; [exact (LRC_pTmEq_l _ _ _ _ _ _ XQ HQ)|].
  exact (pi_beta _ _ _ _ _ _ _ Tb Ta).
Qed.

Lemma pi_subst_ups_wk s t : subst (ups s) (wk t) = wk (subst s t).
Proof. rewrite subst_wk1. unfold wk. rewrite ren_subst. apply subst_ext. intros n. reflexivity. Qed.

Lemma pi_subst_scons_wk a s t : subst (scons a s) (wk t) = subst s t.
Proof. rewrite subst_wk1. reflexivity. Qed.

Lemma f_pi_etaC G A B f g kA kB : isty G A kA ->
  VTmC G f (tpi kA kB A B) (kpi kA kB) -> VTmC G g (tpi kA kB A B) (kpi kA kB) ->
  VTmEqC (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
  VTmEqC G f g (tpi kA kB A B) (kpi kA kB).
Proof.
  intros HA Vf Vg Ve. vstartC.
  destruct (Vf D s s' Hw Hp V) as [Pf (Xf & Ef & Hf)].
  destruct (Vg D s s' Hw Hp V) as [Pg (Xg & _ & Hg)].
  pose proof (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Xg _ Xf) Hg) as Hg'.
  exists Pf. split; [exact Xf|]. split; [exact Ef|].
  cbn [subst] in Xf.
  destruct (pi_up _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) Hw Hp V) as [Hw1 Vu].
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Ve Hw1 Hp1 Vu) as Ee.
  cbn [subst] in Ee. rewrite !pi_subst_ups_wk in Ee.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HsA.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ Xf Hf) as Tf.
  pose proof (LRC_pTmEq_r _ _ _ _ _ _ Xf Hg') as Tg'.
  pose proof (pi_eta _ _ _ _ _ _ _ HsA Tf Tg' Ee) as Efg.
  destruct (notP_dec kB) as [Hk | ->]; [| exact (pi_prop_tmeq _ _ _ _ _ Xf Tf Tg' Efg)].
  pose proof (proj2 (proj2 (LRC_wf _ _ _ _ Xf))) as HT.
  pose proof (redTy_refl _ _ _ HT) as R.
  destruct (inv_piC _ _ _ _ Xf _ _ _ _ (pi_notP _ _ Hk) R) as (PF & PG & XF & XG & Hpe & PE).
  pose proof (PE_tmeq1 _ _ _ _ PE Hf) as Hf'. pose proof (PE_tmeq1 _ _ _ _ PE Hg') as Hg''.
  cbn [pTmEq] in Hf', Hg''.
  apply (PE_tmeq2 _ _ _ _ PE). cbn [pTmEq].
  split; [exact (proj1 Hf')|]. split; [exact (proj1 (proj2 Hg''))|]. split; [exact Efg|].
  intros E r w a h O.
  pose proof (pi_kripke _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) Hw Hp V w (XF E r w)
                (LRC_tmrefl _ _ _ _ (XF E r w) _ h)) as Vk.
  pose proof (XG E r w a h) as XGa. rewrite <- subst_kripke in XGa.
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Ve (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) Vk XGa) as H.
  cbn [subst scons] in H. rewrite !pi_subst_scons_wk, <- !ren_subst in H. exact H.
Qed.

(** ** Codes *)

Lemma pi_ren_ups r s t : ren (upr r) (subst (ups s) t) = subst (ups (fun n => ren r (s n))) t.
Proof. rewrite ren_subst. apply subst_ext. intros n. apply upr_ups. Qed.

Lemma f_cong_piC G A A' B B' kA kB :
  tmeq G A A' (tsort kA) (usort kA) ->
  VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEqC G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof.
  intros EA0 Va Vb. vstartC.
  pose proof (tyeq_l _ _ _ _ (tyeq_decode _ _ _ _ EA0)) as HAA.
  pose proof (LRC_univ _ (kpi kA kB) Hw Hp) as XU.
  exists (uPackC D (tsort (kpi kA kB)) (usort (kpi kA kB)) (kpi kA kB)). cbn [subst].
  split; [exact XU|]. split; [exact (LRC_tyrefl _ _ _ _ XU)|].
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hw Hp V) as TA.
  pose proof (VTmEqC_typ_r _ _ _ _ _ _ _ _ Va Hw Hp V) as TA'.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Va Hw Hp V) as EAc.
  cbn [subst] in TA, TA', EAc.
  destruct (pi_up _ _ _ _ _ _ HAA Hw Hp V) as [Hw1 Vu].
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as TB.
  pose proof (VTmEqC_typ_r _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as TB'.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vb Hw1 Hp1 Vu) as EBc.
  cbn [subst] in TB, TB', EBc.
  pose proof (decode _ _ _ TA') as HsA'.
  pose proof (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EAc)) as EA'.
  pose proof (ty_piform _ _ _ _ _ TA TB) as TX.
  pose proof (ty_piform _ _ _ _ _ TA' (typ_ctx_conv _ _ _ _ _ _ _ TB' HsA' EA')) as TY.
  cbn [pTmEq uPackC]. split; [exact TX|]. split; [exact TY|]. split; [exact (cong_pi _ _ _ _ _ _ _ EAc EBc)|].
  split; intros E r w;
    pose proof (wren_wf _ _ _ w) as HwE; pose proof (wren_haspred _ _ _ w Hp) as HpE;
    pose proof (VSubC_wk _ _ _ _ _ _ w V) as VE;
    destruct (Va E _ _ HwE HpE VE) as [PA (XA & _ & HA)]; cbn [subst] in XA;
    destruct (pi_up _ _ _ _ _ _ HAA HwE HpE VE) as [HwE1 VuE];
    destruct (Vb _ _ _ HwE1 (hp_var _ kA _ HpE) VuE) as [PB (XB & _ & HB)]; cbn [subst] in XB.
  2: { apply (PE_tmeq1 _ _ _ _ (univC_pack _ _ _ HwE HpE XA)) in HA. destruct HA as (_ & _ & _ & _ & SA).
       destruct (nfTK2_id _ _ _ _ HwE SA) as (uA & SA1 & SA2).
       apply (PE_tmeq1 _ _ _ _ (univC_pack _ _ _ HwE1 (hp_var _ _ _ HpE) XB)) in HB.
       destruct HB as (_ & _ & _ & _ & SB). destruct (nfTK2_id _ _ _ _ HwE1 SB) as (uB & SB1 & SB2).
       rewrite <- !ren_subst in SA1, SA2, SB1, SB2. rewrite <- !pi_ren_ups in SB1, SB2.
       pose proof (ren_typ _ _ _ _ _ _ TX w) as TXE. pose proof (ren_typ _ _ _ _ _ _ TY w) as TYE.
       cbn [ren] in TXE, TYE |- *.
       destruct (notP_dec kB) as [Hk | ->].
       - exists (tpi kA kB uA uB). split.
         + eapply nfT_pi; [exact (pi_notP _ _ Hk) | exact (redTy_refl _ _ _ (decode _ _ _ TXE)) | exact SA1 | exact SB1].
         + eapply nfT_pi; [exact (pi_notP _ _ Hk) | exact (redTy_refl _ _ _ (decode _ _ _ TYE)) | exact SA2 |].
           exact (nfT_ctx _ _ _ _ _ _ _ SB2 HpE (ren_isty _ _ _ _ _ HsA' w) (ren_tyeq _ _ _ _ _ _ EA' w)).
       - exists tstar. split; apply nfT_prop; apply decode; [exact TXE | exact TYE]. }
  destruct (LRC_esc_eq _ _ _ _ XA _ _ HA) as [vA [NA NA']].
  destruct (LRC_esc_eq _ _ _ _ XB _ _ HB) as [vB [NB NB']].
  rewrite <- !ren_subst in NA, NA', NB, NB'. rewrite <- !pi_ren_ups in NB, NB'.
  exists (tpi kA kB vA vB). cbn [ren]. split.
  - eapply nfC_code; [apply notP_usort | apply redTy_refl, isty_sort, HwE | |].
    + split; [constructor|]. pose proof (ren_typ _ _ _ _ _ _ TX w) as T. cbn [ren] in T.
      split; [exact T | split; [exact T | apply eq_refl'; exact T]].
    + apply nfcC_pi; [apply kle_refl | exact NA | exact NB].
  - eapply nfC_code; [apply notP_usort | apply redTy_refl, isty_sort, HwE | |].
    + split; [constructor|]. pose proof (ren_typ _ _ _ _ _ _ TY w) as T. cbn [ren] in T.
      split; [exact T | split; [exact T | apply eq_refl'; exact T]].
    + apply nfcC_pi; [apply kle_refl | exact NA' |].
      apply (nfC_ctx _ _ _ _ _ _ _ _ NB' HpE (ren_isty _ _ _ _ _ HsA' w) (ren_tyeq _ _ _ _ _ _ EA' w)).
Qed.

Lemma f_piformC G A B kA kB : typ G A (tsort kA) (usort kA) ->
  VTmC G A (tsort kA) (usort kA) -> VTmC (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTmC G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof. intros HA Va Vb. exact (f_cong_piC _ _ _ _ _ _ _ (eq_refl' _ _ _ _ HA) Va Vb). Qed.

(** ** Type equality *)

Lemma f_tyeq_piC G A A' B B' kA kB : VTyEqC G A A' kA -> VTyEqC (evar A kA :: G) B B' kB -> tyeq G A A' kA ->
  isty G (tpi kA kB A B) (kpi kA kB) -> isty G (tpi kA kB A' B') (kpi kA kB) ->
  VTyEqC G (tpi kA kB A B) (tpi kA kB A' B') (kpi kA kB).
Proof.
  intros VA VB EA HX HY. vstartC.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HX V)) as HXs.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HY (VSubC_refl_r _ _ _ _ V))) as HYs.
  cbn [subst] in HXs, HYs |- *.
  destruct (notP_dec kB) as [Hk | ->]; [| exists tstar; split; apply nfT_prop; assumption].
  destruct (VA D s s' Hw Hp V) as (uA & SA1 & SA2).
  destruct (pi_up _ _ _ _ _ _ (tyeq_l _ _ _ _ EA) Hw Hp V) as [Hw1 Vu].
  destruct (VB _ _ _ Hw1 (hp_var _ _ _ Hp) Vu) as (uB & SB1 & SB2).
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EA V) as EAs.
  exists (tpi kA kB uA uB). split.
  - eapply nfT_pi; [exact (pi_notP _ _ Hk) | exact (redTy_refl _ _ _ HXs) | exact SA1 | exact SB1].
  - eapply nfT_pi; [exact (pi_notP _ _ Hk) | exact (redTy_refl _ _ _ HYs) | exact SA2 |].
    exact (nfT_ctx _ _ _ _ _ _ _ SB2 Hp (proj2 (c_tyeq_isty _ _ _ _ Hp EAs)) (tyeq_sym _ _ _ _ EAs)).
Qed.
