(** * Layer C: anti-reduction.

    Normal forms, shapes and packs are closed under typed weak-head
    expansion. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReAnti CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect.

(** ** Typed reduction *)

Lemma redTmC_trans G t u v A k : redTmC G t u A k -> redTmC G u v A k -> redTmC G t v A k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply Typing.eq_trans; eassumption].
Qed.

Section RedElim.
  Variables (G : ctx) (Hp : haspred G) (Hw : wf G).

  Lemma redC_app0 t t' A k kA kB F B : notP k -> redTy G A (tpi kA kB F B) k -> redTmC G t t' A k ->
    redTmC (evar F kA :: G) (tapp kB (wk t) (tvar 0)) (tapp kB (wk t') (tvar 0)) B kB.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (_ & HF & _).
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose proof (wren_wk1 _ _ _ Hw1) as w1.
    pose proof (elimOk_pi_c _ _ _ Hp Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF)) as [O1 O2].
    unfold codT in O1, O2. rewrite inst1_upS_var0 in O1, O2.
    repeat split.
    - apply reds_app, ren_reds, Rd.
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt w1)).
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt' w1)).
    - exact (O2 _ _ (ren_tmeq _ _ _ _ _ _ _ E w1)).
  Qed.

  Lemma redC_fst t t' A k kA kB F B : notP k -> redTy G A (tsig kA kB F B) k -> redTmC G t t' A k ->
    redTmC G (tfst kA kB t) (tfst kA kB t') F kA.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). pose proof (wren_id _ Hw) as wid.
    destruct (projOkC_sig_c _ _ _ Hp Hk _ _ _ _ (fun _ _ _ => propPack G A k) _ _ wid R) as (O1 & O2 & _).
    rewrite !ren_id in O1, O2. repeat split.
    - apply reds_fst, Rd.
    - exact (O1 _ Tt).
    - exact (O1 _ Tt').
    - exact (O2 _ _ E).
  Qed.

  Lemma redC_snd t t' A k kA kB F B : notP k -> redTy G A (tsig kA kB F B) k -> redTmC G t t' A k ->
    redTmC G (tsnd kA kB t) (tsnd kA kB t') (inst1 B (tfst kA kB t')) kB.
  Proof.
    intros Hk R Rt. pose proof Rt as (Rd & Tt & Tt' & E).
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (isty_sig_c _ _ _ _ _ HF HB) as HS.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt) as Tt1. pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt') as Tt1'.
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle HS E) as E1.
    pose proof (cong_fst _ _ _ _ _ _ _ E1 HF HB) as Ef.
    assert (EB : tyeq G (inst1 B (tfst kA kB t)) (inst1 B (tfst kA kB t')) kB)
      by (exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) Ef)).
    repeat split.
    - apply reds_snd, Rd.
    - exact (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ Tt1 HF HB) EB).
    - exact (ty_snd _ _ _ _ _ _ Tt1' HF HB).
    - exact (eq_conv _ _ _ _ _ _ (cong_snd _ _ _ _ _ _ _ E1 HF HB) EB).
  Qed.
End RedElim.

(** ** Normal forms and shapes *)

Theorem nfC_anti G t' A k v : nfC G t' A k v -> haspred G -> forall t, redTmC G t t' A k -> nfC G t A k v.
Proof.
  intros H. induction H; intros Hp t0 Rt; pose proof (proj1 (proj2 Rt)) as T0.
  - apply nfC_irr. exact T0.
  - eapply nfC_code; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_pi; [eassumption | exact T0 | eassumption |].
    apply IHnfC; [exact (hp_var _ _ _ Hp)|]. eapply redC_app0; eassumption.
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_sig; [eassumption | exact T0 | eassumption | |].
    + apply IHnfC1; [exact Hp|]. eapply redC_fst; eassumption.
    + match goal with R : redTy _ _ (tsig _ _ ?F ?B) _, Hk : notP _ |- _ =>
        destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (_ & HF & HB);
        pose proof (redC_fst _ Hp Hw _ _ _ _ _ _ _ _ Hk R Rt) as Rf;
        pose proof (redC_snd _ Hp _ _ _ _ _ _ _ _ Hk R Rt) as Rs end.
      eapply nfC_conv; [apply IHnfC2; [exact Hp | exact Rs] | exact Hp |].
      exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) (Typing.eq_sym _ _ _ _ _ (proj2 (proj2 (proj2 Rf))))).
  - apply nfC_unit; assumption.
  - eapply nfC_inl; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_inr; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_refl; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_plam; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption ..].
  - eapply nfC_ne; [eassumption | eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption ..].
Qed.

Lemma redTy_anti G A A' X k : reds phs A A' -> isty G A k -> tyeq G A A' k -> redTy G A' X k -> redTy G A X k.
Proof.
  intros R HA E (R' & _ & HX & E'). repeat split; [eapply reds_trans; eassumption | exact HA | exact HX |].
  eapply tyeq_trans; eassumption.
Qed.

Lemma nfT_anti G A' k v : nfT G A' k v -> forall A, reds phs A A' -> isty G A k -> tyeq G A A' k -> nfT G A k v.
Proof.
  destruct 1; intros Az Rz HAz Ez;
    econstructor; solve [ eassumption | eapply redTy_anti; eassumption ].
Qed.

(** Codes. *)
Lemma nfTK_anti G X Y k' : redTmC G X Y (tsort k') (usort k') -> nfTK G Y k' -> nfTK G X k'.
Proof.
  intros R H D r w. destruct (H D r w) as [v Hv]. exists v. pose proof (redTmC_ren _ _ _ _ _ _ _ R w) as (Rd & TX & _ & E).
  eapply nfT_anti; [exact Hv | exact (reds_phc_phs _ _ Rd) | exact (decode _ _ _ TX) | exact (tyeq_decode _ _ _ _ E)].
Qed.

Lemma nfK_anti G t u A k : redTmC G t u A k -> haspred G -> nfK G u A k -> nfK G t A k.
Proof.
  intros R Hp H D r w. destruct (H D r w) as [v Hv]. exists v.
  exact (nfC_anti _ _ _ _ _ Hv (wren_haspred _ _ _ w Hp) _ (redTmC_ren _ _ _ _ _ _ _ R w)).
Qed.

Lemma nfK2_anti G t u A k : redTmC G t u A k -> haspred G -> nfK G u A k -> nfK2 G t u A k.
Proof.
  intros R Hp H D r w. destruct (H D r w) as [v Hv]. exists v. split; [|exact Hv].
  exact (nfC_anti _ _ _ _ _ Hv (wren_haspred _ _ _ w Hp) _ (redTmC_ren _ _ _ _ _ _ _ R w)).
Qed.

Lemma nfTK2_anti G X Y k' : redTmC G X Y (tsort k') (usort k') -> nfTK G Y k' -> nfTK2 G X Y k'.
Proof.
  intros R H D r w. destruct (H D r w) as [v Hv]. exists v. split; [|exact Hv].
  pose proof (redTmC_ren _ _ _ _ _ _ _ R w) as (Rd & TX & _ & E).
  eapply nfT_anti; [exact Hv | exact (reds_phc_phs _ _ Rd) | exact (decode _ _ _ TX) | exact (tyeq_decode _ _ _ _ E)].
Qed.

Lemma uPackC_anti G A k k' X Y : haspred G -> redTmC G X Y A k -> redTmC G X Y (tsort k') (usort k') ->
  pTm (uPackC G A k k') Y -> pTm (uPackC G A k k') X /\ pTmEq (uPackC G A k k') X Y.
Proof.
  intros Hp R RU (TY & HK & HS). pose proof R as (_ & TX & _ & E).
  split; [split; [exact TX|]; split; [exact (nfK_anti _ _ _ _ _ R Hp HK) | exact (nfTK_anti _ _ _ _ RU HS)]|].
  split; [exact TX|]. split; [exact TY|]. split; [exact E|].
  split; [exact (nfK2_anti _ _ _ _ _ R Hp HK) | exact (nfTK2_anti _ _ _ _ RU HS)].
Qed.

(** ** Reducibly equal terms are reducible *)

Theorem LRC_pTmEq_pTm G A k P : LRC G A k P -> forall t u, pTmEq P t u -> pTm P t /\ pTm P u.
Proof.
  induction 1; intros t u Htu; cbn in *; unfold irrTm, irrTmEq, funTmEqC, sigTmEqC, famTmEqC in *.
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (Ht & Hu & _ & HK & HS).
    split; (split; [assumption|]); split;
      [exact (nfK2_l _ _ _ _ _ HK) | exact (nfTK2_l _ _ _ _ HS) | exact (nfK2_r _ _ _ _ _ HK) | exact (nfTK2_r _ _ _ _ HS)].
  - destruct Htu as (Ht & Hu & _ & n1 & m1 & Rn & Rm & Nn & Nm & Hnf).
    split; split; [exact Ht | exists n1; split; [exact Rn | split; [exact Nn | exact (neNfC2_l _ _ _ _ _ Hnf)]]
                  | exact Hu | exists m1; split; [exact Rm | split; [exact Nm | exact (neNfC2_r _ _ _ _ _ Hnf)]]].
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (Ht & Hu & _ & wt & wu & Rt & Ru & Hc).
    destruct Hc as [(a & a' & -> & -> & Ha) | [(b & b' & -> & -> & Hb) | (Nt & Nu & Hnf)]].
    + destruct (IHLRC1 _ _ Ha) as [H1 H2]. split; split; try assumption; eexists; (split; [eassumption|]); left; eexists; eauto.
    + destruct (IHLRC2 _ _ Hb) as [H1 H2]. split; split; try assumption; eexists; (split; [eassumption|]); right; left; eexists; eauto.
    + split; split; try assumption; eexists; (split; [eassumption|]); right; right; split; try assumption;
        [exact (neNfC2_l _ _ _ _ _ Hnf) | exact (neNfC2_r _ _ _ _ _ Hnf)].
  - destruct Htu as (Ht & Hu & _ & wt & wu & Rt & Ru & Hc).
    destruct Hc as [(x & y & -> & -> & Hxy) | (Nt & Nu & Hnf)].
    + destruct (IHLRC _ _ Hxy) as [H1 H2]. split; split; try assumption; eexists; (split; [eassumption|]); left; eexists; eauto.
    + split; split; try assumption; eexists; (split; [eassumption|]); right; split; try assumption;
        [exact (neNfC2_l _ _ _ _ _ Hnf) | exact (neNfC2_r _ _ _ _ _ Hnf)].
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct (IHLRC _ _ (PE_tmeq2 _ _ _ _ E Htu)) as [H1 H2]. split; apply (PE_tm1 _ _ _ E); assumption.
Qed.

(** ** Anti-reduction for packs *)

Definition AntiC G A k P : Prop :=
  forall t u, redTmC G t u A k -> pTm P u -> pTm P t /\ pTmEq P t u.

Section FunAntiC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f f' a, reds phc f f' -> reds phc (elim f a) (elim f' a).
  Hypothesis XG : forall D r w a h, LRC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis IG : forall D r w a h, AntiC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTmC_anti t u : redTmC G t u A k -> funTmC G A k PF PG elim Cod kC u ->
    funTmC G A k PF PG elim Cod kC t /\
    (forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
       pTmEq (PG D r w a h) (elim (ren r t) a) (elim (ren r u) a)).
  Proof.
    intros Htu (Hu & H1 & H2). pose proof Htu as (R & Ht & _ & Ee).
    assert (Hstep : forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
              pTm (PG D r w a h) (elim (ren r t) a) /\
              pTmEq (PG D r w a h) (elim (ren r t) a) (elim (ren r u) a)).
    { intros D r w a h [O1 O2].
      apply (IG D r w a h); [|apply H1; split; assumption].
      repeat split.
      - apply Helim, ren_reds, R.
      - apply O1. eapply ren_typ; eassumption.
      - apply O1. eapply ren_typ; [exact Hu | exact w].
      - apply O2. eapply ren_tmeq; eassumption. }
    split; [|intros D r w a h Ho; apply (Hstep D r w a h Ho)].
    split; [exact Ht|]. split.
    - intros D r w a h Ho. apply (Hstep D r w a h Ho).
    - intros D r w a b h hb Hab Ho Ho2.
      pose proof (LRC_props _ _ _ _ (XG D r w a h)) as (S & T & _).
      destruct (Hstep D r w a h Ho) as [_ E1].
      pose proof (H2 D r w a b h hb Hab Ho Ho2) as E2.
      destruct (Ho2 (ren r t)) as [Htb Etab]; [eapply ren_typ; eassumption|].
      destruct (Ho2 (ren r u)) as [Hub Euab]; [eapply ren_typ; [exact Hu | exact w]|].
      assert (E3 : pTmEq (PG D r w a h) (elim (ren r t) b) (elim (ren r u) b)).
      { apply (IG D r w a h).
        - repeat split; [apply Helim, ren_reds, R | exact Htb | exact Hub |].
          eapply Typing.eq_trans; [apply Typing.eq_sym; exact Etab|].
          eapply Typing.eq_trans; [apply (proj2 Ho); eapply ren_tmeq; eassumption | exact Euab].
        - exact (proj2 (LRC_pTmEq_pTm _ _ _ _ (XG D r w a h) _ _ E2)). }
      eapply T; [exact E1|]. eapply T; [exact E2|]. apply S; exact E3.
  Qed.
End FunAntiC.

Section AntiCases.
  Ltac startC := intros ?t ?u ?Htu ?Hu; pose proof Htu as (?R & ?Ht & ?Hu' & ?Ee); cbn in *.

  Lemma antiC_fun G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC peq :
    (forall f f' a, reds phc f f' -> reds phc (elim f a) (elim f' a)) ->
    (forall D r w a h, LRC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, AntiC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    AntiC G A k (mkPack peq (funTmC G A k PF PG elim Cod kC) (funTmEqC G A k PF PG elim Cod kC)).
  Proof.
    intros He XG IG. startC.
    destruct (funTmC_anti G A k PF PG elim Cod kC He XG IG t u Htu Hu) as [Ft Fe].
    split; [exact Ft|]. split; [exact Ft|]. split; [exact Hu|]. split; [exact Ee | exact Fe].
  Qed.

  Lemma antiC_sig G A k kA kB F Gc PF PG peq :
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), AntiC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), AntiC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    AntiC G A k (mkPack peq (sigTmC G A k PF PG Gc kB kA F) (sigTmEqC G A k PF PG Gc kB kA F)).
  Proof.
    intros XF IF XG IG HGeq. startC. destruct Hu as [_ Hc].
    assert (Hs : forall D r w, projOkC G A k PF Gc kB kA F D r w ->
              exists ht : pTm (PF D r w) (tfst kA kB (ren r t)),
                pTm (PG D r w _ ht) (tsnd kA kB (ren r t)) /\
                pTmEq (PF D r w) (tfst kA kB (ren r t)) (tfst kA kB (ren r u)) /\
                forall h : pTm (PF D r w) (tfst kA kB (ren r t)),
                  pTmEq (PG D r w _ h) (tsnd kA kB (ren r t)) (tsnd kA kB (ren r u))).
    { intros D0 r0 w0 Ho. pose proof Ho as (O1 & O2 & O3 & O4).
      destruct (Hc D0 r0 w0 Ho) as [hu Hsu].
      assert (Rf : redTmC D0 (tfst kA kB (ren r0 t)) (tfst kA kB (ren r0 u)) (ren r0 F) kA).
      { repeat split; [apply reds_fst, ren_reds, R | apply O1; eapply ren_typ; [exact Ht | exact w0]
                      | apply O1; eapply ren_typ; [exact Hu' | exact w0] | apply O2; eapply ren_tmeq; [exact Ee | exact w0]]. }
      destruct (IF D0 r0 w0 _ _ Rf hu) as [ht Eft].
      pose proof (LRC_props _ _ _ _ (XF D0 r0 w0)) as (SF & TF & _).
      pose proof (HGeq D0 r0 w0 _ _ hu ht (SF _ _ Eft)) as Eq.
      pose proof (LRC_conv _ _ _ _ _ _ (XG D0 r0 w0 _ hu) (XG D0 r0 w0 _ ht) Eq) as CG.
      assert (Rs : redTmC D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
      { repeat split.
        - apply reds_snd, ren_reds, R.
        - apply O3; [eapply ren_typ; [exact Ht | exact w0] | exact ht].
        - eapply ty_conv; [apply O3; [eapply ren_typ; [exact Hu' | exact w0] | exact hu]|].
          eapply LRC_pEq; [exact (XG D0 r0 w0 _ hu) | exact Eq].
        - apply O4; [eapply ren_tmeq; [exact Ee | exact w0] | exact ht]. }
      destruct (IG D0 r0 w0 _ ht _ _ Rs (proj1 (proj1 (proj2 CG) _) Hsu)) as [Hst Est].
      exists ht. split; [exact Hst|]. split; [exact Eft|]. intros h.
      destruct (LRC_irrel _ _ _ _ (XG D0 r0 w0 _ ht) _ (XG D0 r0 w0 _ h)) as (_ & _ & E3).
      apply E3. exact Est. }
    assert (St : sigTmC G A k PF PG Gc kB kA F t).
    { split; [exact Ht|]. intros D0 r0 w0 Ho. destruct (Hs D0 r0 w0 Ho) as [ht [H1 _]]. exists ht; exact H1. }
    split; [exact St|]. split; [exact St|]. split; [split; assumption|]. split; [exact Ee|].
    intros D0 r0 w0 Ho. destruct (Hs D0 r0 w0 Ho) as [ht [_ [E1 E2]]]. split; [exact E1 | exact E2].
  Qed.

  Lemma antiC_param G A k kI k' I PI : haspred G -> notP k -> redTy G A (tparam kI k' I) k ->
    (forall D r (w : wren D r G), LRC D (ren r I) kI (PI D r w)) ->
    AntiC G A k (paramPackC G A k PI kI k').
  Proof.
    intros Hp Hk R0 XI. startC. destruct (inv_param _ _ _ _ _ _ Hp Hk R0) as (Hkle & HI).
    destruct Hu as (_ & HK & Ha & Hab & Hirr).
    assert (Rapp : forall D r (w : wren D r G) a, pTm (PI D r w) a ->
              redTmC D (tpapp kI k' (ren r t) a) (tpapp kI k' (ren r u) a) (tsort k') (usort k')).
    { intros D r w a ha. pose proof (LRC_pTm _ _ _ _ _ (XI D r w) ha) as Ta.
      pose proof (redTmC_ren _ _ _ _ _ _ _ Htu w) as (Rd & Tt & Tu & E).
      pose proof (redTy_ren _ _ _ _ _ _ R0 w) as RD. pose proof (ren_isty _ _ _ _ _ HI w) as HID.
      pose proof (isty_param_c _ _ k' _ HID) as HPD.
      repeat split.
      - apply reds_papp, Rd.
      - exact (ty_papp _ _ _ _ _ _ HID (tm_down _ _ _ _ _ _ RD Hkle HPD Tt) Ta).
      - exact (ty_papp _ _ _ _ _ _ HID (tm_down _ _ _ _ _ _ RD Hkle HPD Tu) Ta).
      - exact (cong_papp _ _ _ _ _ _ _ _ HID (tmeq_down _ _ _ _ _ _ _ RD Hkle HPD E) (eq_refl' _ _ _ _ Ta)). }
    assert (Happ : forall D r (w : wren D r G) a (ha : pTm (PI D r w) a),
              pTm (uPackC D (tsort k') (usort k') k') (tpapp kI k' (ren r t) a) /\
              pTmEq (uPackC D (tsort k') (usort k') k') (tpapp kI k' (ren r t) a) (tpapp kI k' (ren r u) a))
      by (intros D r w a ha; exact (uPackC_anti _ _ _ _ _ _ (wren_haspred _ _ _ w Hp) (Rapp D r w a ha)
                                      (Rapp D r w a ha) (Ha D r w a ha))).
    assert (Ft : famTmC G A k PI kI k' t).
    { split; [exact Ht|]. split; [exact (nfK_anti _ _ _ _ _ Htu Hp HK)|]. split; [|split].
      - intros D r w a ha. exact (proj1 (Happ D r w a ha)).
      - intros D r w a b hab. pose proof (LRC_pTmEq_pTm _ _ _ _ (XI D r w) _ _ hab) as [ha hb].
        eapply uPackC_trans; [exact (proj2 (Happ D r w a ha))|].
        eapply uPackC_trans; [exact (Hab D r w a b hab)|]. apply uPackC_sym. exact (proj2 (Happ D r w b hb)).
      - intros D r w a b ha hb E s ws. destruct (Hirr D r w a b ha hb E s ws) as (v & Hva & Hvb). exists v.
        pose proof (redTmC_ren _ _ _ _ _ _ _ (Rapp D r w a ha) ws) as (Rd & TX & _ & Ex).
        pose proof (redTmC_ren _ _ _ _ _ _ _ (Rapp D r w b hb) ws) as (Rd' & TX' & _ & Ex').
        split; [eapply nfT_anti; [exact Hva | exact (reds_phc_phs _ _ Rd) | exact (decode _ _ _ TX)
                                 | exact (tyeq_decode _ _ _ _ Ex)]|].
        eapply nfT_anti; [exact Hvb | exact (reds_phc_phs _ _ Rd') | exact (decode _ _ _ TX')
                         | exact (tyeq_decode _ _ _ _ Ex')]. }
    split; [exact Ft|]. split; [exact Ft|]. split; [split; [exact Hu'|]; split; [exact HK|]; split; [exact Ha | split; assumption]|].
    split; [exact Ee|]. split; [exact (nfK2_anti _ _ _ _ _ Htu Hp HK)|].
    intros D r w a ha. exact (proj2 (Happ D r w a ha)).
  Qed.
End AntiCases.

Theorem LRC_anti G A k P : LRC G A k P -> AntiC G A k P.
Proof.
  induction 1; try (eapply antiC_param; eassumption);
    intros t u Htu Hu; pose proof Htu as (R0 & Ht & Hu' & Ee); cbn in *.
  (* prop *)
  - unfold irrTm, irrTmEq in *. split; [exact Ht | repeat split; assumption].
  (* U *)
  - pose proof (proj2 (proj2 (proj2 r))) as EU.
    pose proof (inv_U _ _ _ _ h n r) as Hkle.
    exact (uPackC_anti _ _ _ _ _ _ h Htu
             (conj R0 (conj (tm_down _ _ _ _ _ _ r Hkle (isty_usort _ _ w) Ht)
                        (conj (tm_down _ _ _ _ _ _ r Hkle (isty_usort _ _ w) Hu')
                              (tmeq_down _ _ _ _ _ _ _ r Hkle (isty_usort _ _ w) Ee)))) Hu).
  (* ne *)
  - destruct Hu as [_ (m & Rm & Nm & Hnf)]. split.
    + split; [exact Ht|]. exists m. split; [eapply redTmC_trans; eassumption | split; assumption].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists m, m.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rm|]. split; [exact Nm|]. split; [exact Nm|].
      apply neNfC_refl; exact Hnf.
  (* unit *)
  - split; [exact Ht | repeat split; assumption].
  (* pi *)
  - eapply antiC_fun; [intros; apply reds_app; assumption | eassumption | eassumption | exact Htu | exact Hu].
  (* sig *)
  - eapply antiC_sig; [eassumption .. | exact Htu | exact Hu].
  (* sum *)
  - destruct Hu as [_ (wu & Rw & Hc)]. split.
    + split; [exact Ht|]. exists wu. split; [eapply redTmC_trans; eassumption | exact Hc].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists wu, wu.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rw|].
      destruct Hc as [(a & -> & Ha) | [(b & -> & Hb) | (Nw & Hnf)]].
      * left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. eapply LRC_tmrefl; [eassumption | exact Ha].
      * right; left. exists b, b. split; [reflexivity|]. split; [reflexivity|]. eapply LRC_tmrefl; [eassumption | exact Hb].
      * right; right. split; [exact Nw|]. split; [exact Nw|]. apply neNfC_refl; exact Hnf.
  (* id *)
  - destruct Hu as [_ (wu & Rw & Hc)]. split.
    + split; [exact Ht|]. exists wu. split; [eapply redTmC_trans; eassumption | exact Hc].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists wu, wu.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rw|].
      destruct Hc as [(x & -> & Hx) | (Nw & Hnf)].
      * left. exists x, x. split; [reflexivity|]. split; [reflexivity|]. eapply LRC_tmrefl; [eassumption | exact Hx].
      * right. split; [exact Nw|]. split; [exact Nw|]. apply neNfC_refl; exact Hnf.
  (* conv *)
  - destruct (IHLRC t u Htu (PE_tm2 _ _ _ E Hu)) as [H1 H2].
    split; [exact (PE_tm1 _ _ _ E H1) | exact (PE_tmeq1 _ _ _ _ E H2)].
  Unshelve. all: exact (fun _ => True).
Qed.

Corollary LRC_anti_tm G A k P t u : LRC G A k P -> redTmC G t u A k -> pTm P u -> pTm P t.
Proof. intros X R H. exact (proj1 (LRC_anti _ _ _ _ X t u R H)). Qed.

Corollary LRC_anti_eq G A k P t u : LRC G A k P -> redTmC G t u A k -> pTm P u -> pTmEq P t u.
Proof. intros X R H. exact (proj2 (LRC_anti _ _ _ _ X t u R H)). Qed.
