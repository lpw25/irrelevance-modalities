(** * Phase c: anti-reduction.

    Normal forms and packs are closed under typed weak-head expansion at
    phase c. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReWk
  NNfE NNfEAux NNfERen NNfESound MLReProps MLReWk MLReRefl MLReAnti MComplete
  CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect.

(** ** Typed reduction *)

Lemma redTmC_trans G t u v A k : redTmC G t u A k -> redTmC G u v A k -> redTmC G t v A k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply Typing.eq_trans; eassumption].
Qed.

Lemma reds_outSC b x x' : reds phc x x' -> reds phc (toutS Pe b x) (toutS Pe b x').
Proof. induction 1; [constructor | econstructor; [apply r_outS; [reflexivity | eassumption] | assumption]]. Qed.

Lemma reds_selC ph a a' : reds ph a a' -> reds ph (tsel a) (tsel a').
Proof. induction 1; [constructor | econstructor; [apply r_sel; eassumption | assumption]]. Qed.

Section RedElim.
  Variables (G : ctx) (Hp : haspred G Pc) (Hw : wf G).

  Lemma redC_app0 t t' A k kA kB F B : notP k -> redTy G A (tpi kA kB F B) k -> redTmC G t t' A k ->
    redTmC (evar F kA :: G) (tapp kB (wk t) (tvar 0)) (tapp kB (wk t') (tvar 0)) B kB.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). destruct (inv_pi_c _ _ _ Hp Hw Hk _ _ _ _ R) as (_ & HF & _).
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose proof (wren_wk1 _ _ _ Hw1) as w1.
    pose proof (elimOk_pi_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF)) as [O1 O2].
    unfold codT in O1, O2. rewrite inst1_upS_var0 in O1, O2.
    repeat split.
    - apply reds_app2, ren_reds, Rd.
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt w1)).
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt' w1)).
    - exact (O2 _ _ (ren_tmeq _ _ _ _ _ _ _ E w1)).
  Qed.

  Lemma redC_inst0 t t' A k kA kB F B : notP k -> redTy G A (tfall kA kB F B) k -> redTmC G t t' A k ->
    redTmC (evar F kA :: G) (tinst kB (wk t) (tvar 0)) (tinst kB (wk t') (tvar 0)) B kB.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). destruct (inv_fall_c _ _ _ Hp Hw Hk _ _ _ _ R) as (_ & HF & _ & _).
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose proof (wren_wk1 _ _ _ Hw1) as w1.
    pose proof (elimOk_fall_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF)) as [O1 O2].
    unfold codT in O1, O2. rewrite inst1_upS_var0 in O1, O2.
    repeat split.
    - apply reds_inst2, ren_reds, Rd.
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt w1)).
    - exact (O1 _ (ren_typ _ _ _ _ _ _ Tt' w1)).
    - exact (O2 _ _ (ren_tmeq _ _ _ _ _ _ _ E w1)).
  Qed.

  Lemma redC_fst t t' A k kA kB F B : notP k -> redTy G A (tsig kA kB F B) k -> redTmC G t t' A k ->
    redTmC G (tfst kA kB t) (tfst kA kB t') F kA.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). pose proof (wren_id _ Hw) as wid.
    destruct (projOkC_sig_c _ _ _ Hp Hw Hk _ _ _ _ (fun _ _ _ => propPack G A k) _ _ wid R) as (O1 & O2 & _).
    rewrite !ren_id in O1, O2. repeat split.
    - apply reds_fst2, Rd.
    - exact (O1 _ Tt).
    - exact (O1 _ Tt').
    - exact (O2 _ _ E).
  Qed.

  Lemma redC_snd t t' A k kA kB F B : notP k -> redTy G A (tsig kA kB F B) k -> redTmC G t t' A k ->
    redTmC G (tsnd kA kB t) (tsnd kA kB t') (inst1 B (tfst kA kB t')) kB.
  Proof.
    intros Hk R Rt. pose proof Rt as (Rd & Tt & Tt' & E). pose proof (wren_id _ Hw) as wid.
    destruct (inv_sig_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (isty_sig_c _ Hp _ _ _ _ HF HB) as HS.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt) as Tt1. pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt') as Tt1'.
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle HS E) as E1.
    pose proof (cong_fst _ _ _ _ _ _ _ E1 HF HB) as Ef.
    assert (EB : tyeq G (inst1 B (tfst kA kB t)) (inst1 B (tfst kA kB t')) kB)
      by (exact (inst_tyeq_c _ Hp F kA _ _ _ _ _ (tyeq_refl _ _ _ HB) (e_tmeq _ _ _ _ _ Ef))).
    repeat split.
    - apply reds_snd2, Rd.
    - exact (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ Tt1 HF HB) EB).
    - exact (ty_snd _ _ _ _ _ _ Tt1' HF HB).
    - exact (eq_conv _ _ _ _ _ _ (cong_snd _ _ _ _ _ _ _ E1 HF HB) EB).
  Qed.

  Lemma redC_unbox t t' A k k0 A0 : notP k -> redTy G A (topen Pc k0 A0) k -> redTmC G t t' A k ->
    redTmC G (tunbox Pc t) (tunbox Pc t') A0 k0.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). repeat split.
    - apply reds_unbox2, Rd.
    - exact (typ_unbox_c _ Hp Hw _ _ _ _ _ Hk Tt R).
    - exact (typ_unbox_c _ Hp Hw _ _ _ _ _ Hk Tt' R).
    - exact (tmeq_unbox_c _ Hp Hw _ _ _ _ _ _ Hk E R).
  Qed.

  Lemma redC_outS t t' A k k0 A0 b b' : notP k -> redTy G A (text Pe k0 A0 b) k -> redTmC G t t' A k ->
    tmeq (erestr Pe :: G) b b' A0 k0 -> redTmC G (toutS Pe b' t) (toutS Pe b' t') A0 k0.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E) Eb. repeat split.
    - apply reds_outSC, Rd.
    - exact (typ_outS_c _ Hp Hw _ _ _ _ _ _ _ Hk Tt R Eb).
    - exact (typ_outS_c _ Hp Hw _ _ _ _ _ _ _ Hk Tt' R Eb).
    - exact (tmeq_outS_c _ Hp Hw _ _ _ _ _ _ _ _ _ Hk E R Eb Eb).
  Qed.

  Lemma redC_sel t t' A k k0 A0 : notP k -> redTy G A (tsharp k0 A0) k -> redTmC G t t' A k ->
    redTmC G (tsel t) (tsel t') A0 k0.
  Proof.
    intros Hk R (Rd & Tt & Tt' & E). repeat split.
    - apply reds_selC, Rd.
    - exact (typ_sel_c _ Hp Hw _ _ _ _ _ Hk Tt R).
    - exact (typ_sel_c _ Hp Hw _ _ _ _ _ Hk Tt' R).
    - exact (tmeq_sel_c _ Hp Hw _ _ _ _ _ _ Hk E R).
  Qed.
End RedElim.

(** ** Normal forms *)

Theorem nfC_anti G t' A k v : nfC G t' A k v -> haspred G Pc -> forall t, redTmC G t t' A k -> nfC G t A k v.
Proof.
  intros H. induction H; intros Hp t0 Rt; pose proof (proj1 (proj2 Rt)) as T0.
  - apply nfC_irr. exact T0.
  - eapply nfC_code; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_pi; [eassumption | exact T0 | eassumption |].
    apply IHnfC; [exact (hp_var _ _ _ _ Hp)|]. eapply redC_app0; eassumption.
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_fall; [eassumption | exact T0 | eassumption |].
    apply IHnfC; [exact (hp_var _ _ _ _ Hp)|]. eapply redC_inst0; eassumption.
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_sig; [eassumption | exact T0 | eassumption | |].
    + apply IHnfC1; [exact Hp|]. eapply redC_fst; eassumption.
    + match goal with R : redTy _ _ (tsig _ _ ?F ?B) _, Hk : notP _ |- _ =>
        destruct (inv_sig_c _ _ _ Hp Hw Hk _ _ _ _ R) as (_ & HF & HB);
        pose proof (redC_fst _ Hp Hw _ _ _ _ _ _ _ _ Hk R Rt) as Rf;
        pose proof (redC_snd _ Hp Hw _ _ _ _ _ _ _ _ Hk R Rt) as Rs end.
      eapply nfC_conv; [apply IHnfC2; [exact Hp | exact Rs] | exact Hp |].
      apply (inst_tyeq_c _ Hp F kA); [apply tyeq_refl; exact HB | apply e_tmeq; apply Typing.eq_sym; exact (proj2 (proj2 (proj2 Rf)))].
  - apply nfC_unit; assumption.
  - eapply nfC_inl; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_inr; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_refl; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - eapply nfC_cbox; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_openc; [eassumption | eassumption | exact T0 | eassumption |].
    apply IHnfC; [exact Hp|]. eapply redC_unbox; eassumption.
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_opene; [eassumption | exact T0 | eassumption |].
    match goal with Hu : nfE _ _ _ _ _, R : redTy _ _ (topen Pe ?k0 ?A0) _, Hk : notP _ |- _ =>
      destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0);
      pose proof (isty_open_c _ Hp Pe _ _ Hw HA0) as HO;
      apply (proj1 (conv_iff_nf_e _ _ _ _ _ _ (hp_here _ _) Hu));
      apply cong_unbox; [| apply hp_here | exact HA0];
      apply e_tmeq; apply Typing.eq_sym; exact (tmeq_down _ _ _ _ _ _ _ R Hkle HO (proj2 (proj2 (proj2 Rt)))) end.
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_ext; [eassumption | eassumption | exact T0 | eassumption | eassumption | eassumption |].
    intros b' Eb'. match goal with IH : forall b', tmeq _ _ b' _ _ -> haspred _ _ -> forall t, _ -> nfC _ _ _ _ _ |- _ =>
      eapply IH; [exact Eb' | exact Hp |] end. eapply redC_outS; eassumption.
  - eapply nfC_fint; [eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption].
  - pose proof (typ_wf _ _ _ _ T0) as Hw. eapply nfC_sharp; [eassumption | exact T0 | eassumption |].
    apply IHnfC; [exact Hp|]. eapply redC_sel; eassumption.
  - eapply nfC_ne; [eassumption | eassumption | eassumption | eapply redTmC_trans; eassumption | eassumption ..].
Qed.

(** ** Reducibly equal terms are reducible *)

Lemma nfK2_l G t u A k : nfK2 G t u A k -> nfK G t A k.
Proof. intros H D r w. destruct (H D r w) as [v [Hv _]]. exists v. exact Hv. Qed.

Lemma nfK2_r G t u A k : nfK2 G t u A k -> nfK G u A k.
Proof. intros H D r w. destruct (H D r w) as [v [_ Hv]]. exists v. exact Hv. Qed.

Theorem LRC_pTmEq_pTm G A k P : LRC G A k P -> forall t u, pTmEq P t u -> pTm P t /\ pTm P u.
Proof.
  induction 1; intros t u Htu; cbn in *; unfold irrTm, irrTmEq, funTmEqC, sigTmEqC in *.
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (Ht & Hu & _ & HK). split; split; [exact Ht | exact (nfK2_l _ _ _ _ _ HK) | exact Hu | exact (nfK2_r _ _ _ _ _ HK)].
  - destruct Htu as (Ht & Hu & _ & n1 & m1 & Rn & Rm & Nn & Nm & Hnf).
    split; split; [exact Ht | exists n1; split; [exact Rn | split; [exact Nn | exact (neNfC2_l _ _ _ _ _ Hnf)]]
                  | exact Hu | exists m1; split; [exact Rm | split; [exact Nm | exact (neNfC2_r _ _ _ _ _ Hnf)]]].
  - destruct Htu as (? & ? & _). split; assumption.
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
  - destruct Htu as (Ht & Hu & _ & Hun). destruct (IHLRC _ _ Hun) as [H1 H2]. split; split; assumption.
  - destruct Htu as (? & ? & _). split; assumption.
  - destruct Htu as (Ht & Hu & _ & wt & wu & Rt & Ru & Hc).
    destruct Hc as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf)].
    + destruct (IHLRC _ _ Ha) as [H1 H2]. split; split; try assumption; eexists; (split; [eassumption|]); left; eexists; eauto.
    + split; split; try assumption; eexists; (split; [eassumption|]); right; split; try assumption;
        [exact (neNfC2_l _ _ _ _ _ Hnf) | exact (neNfC2_r _ _ _ _ _ Hnf)].
  - destruct Htu as (Ht & Hu & _ & Ho). split; split; try assumption; intros D r0 w0 b1 b2 E1 E2;
      pose proof (LRC_props _ _ _ _ (X D r0 w0)) as (S & T & _).
    + eapply T; [exact (Ho D r0 w0 b1 b2 E1 E2)|]. apply S. exact (Ho D r0 w0 b2 b2 E2 E2).
    + eapply T; [apply S; exact (Ho D r0 w0 b1 b1 E1 E1)|]. exact (Ho D r0 w0 b1 b2 E1 E2).
  - destruct Htu as (Ht & Hu & _ & wt & wu & Rt & Ru & Hc).
    destruct Hc as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf)].
    + destruct (IHLRC _ _ Ha) as [H1 H2]. split; split; try assumption; eexists; (split; [eassumption|]); left; eexists; eauto.
    + split; split; try assumption; eexists; (split; [eassumption|]); right; split; try assumption;
        [exact (neNfC2_l _ _ _ _ _ Hnf) | exact (neNfC2_r _ _ _ _ _ Hnf)].
  - destruct Htu as (Ht & Hu & _ & Hun). destruct (IHLRC _ _ Hun) as [H1 H2]. split; split; assumption.
  - destruct (IHLRC _ _ (PE_tmeq22 _ _ _ _ E Htu)) as [H1 H2]. split; apply (PE_tm12 _ _ _ E); assumption.
Qed.

(** ** Anti-reduction for packs *)

Definition AntiC G A k P : Prop :=
  forall t u, redTmC G t u A k -> pTm P u -> pTm P t /\ pTmEq P t u.

Lemma nfK_anti G t u A k : redTmC G t u A k -> haspred G Pc -> nfK G u A k -> nfK G t A k.
Proof.
  intros R Hp H D r w. destruct (H D r w) as [v Hv]. exists v.
  exact (nfC_anti _ _ _ _ _ Hv (wren_haspred _ _ _ _ w Hp) _ (redTmC_ren _ _ _ _ _ _ _ R w)).
Qed.

Section FunAntiC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f f' a, reds phc f f' -> reds phc (elim f a) (elim f' a).
  Hypothesis XG : forall D r w a h, LRC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis IG : forall D r w a h, AntiC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTmC_anti irr t u : redTmC G t u A k -> funTmC G A k PF PG elim Cod kC irr u ->
    funTmC G A k PF PG elim Cod kC irr t /\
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
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC irr peq :
    (forall f f' a, reds phc f f' -> reds phc (elim f a) (elim f' a)) ->
    (forall D r w a h, LRC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, AntiC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    AntiC G A k (mkPack peq (funTmC G A k PF PG elim Cod kC irr) (funTmEqC G A k PF PG elim Cod kC irr)).
  Proof.
    intros He XG IG. startC.
    destruct (funTmC_anti G A k PF PG elim Cod kC He XG IG irr t u Htu Hu) as [Ft Fe].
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
      { repeat split; [apply reds_fst2, ren_reds, R | apply O1; eapply ren_typ; [exact Ht | exact w0]
                      | apply O1; eapply ren_typ; [exact Hu' | exact w0] | apply O2; eapply ren_tmeq; [exact Ee | exact w0]]. }
      destruct (IF D0 r0 w0 _ _ Rf hu) as [ht Eft].
      pose proof (LRC_props _ _ _ _ (XF D0 r0 w0)) as (SF & TF & _).
      pose proof (HGeq D0 r0 w0 _ _ hu ht (SF _ _ Eft)) as Eq.
      pose proof (LRC_conv _ _ _ _ _ _ (XG D0 r0 w0 _ hu) (XG D0 r0 w0 _ ht) Eq) as CG.
      assert (Rs : redTmC D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
      { repeat split.
        - apply reds_snd2, ren_reds, R.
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
End AntiCases.

Theorem LRC_anti G A k P : LRC G A k P -> AntiC G A k P.
Proof.
  induction 1; intros t u Htu Hu; pose proof Htu as (R0 & Ht & Hu' & Ee); cbn in *.
  (* prop *)
  - unfold irrTm, irrTmEq in *. split; [exact Ht | repeat split; assumption].
  (* U *)
  - destruct Hu as [_ HK]. pose proof (nfK_anti _ _ _ _ _ Htu h HK) as HKt.
    split; [split; assumption|]. split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|].
    intros D r0 w0. destruct (HK D r0 w0) as [v Hv]. exists v. split; [|exact Hv].
    exact (nfC_anti _ _ _ _ _ Hv (wren_haspred _ _ _ _ w0 h) _ (redTmC_ren _ _ _ _ _ _ _ Htu w0)).
  (* ne *)
  - destruct Hu as [_ (m & Rm & Nm & Hnf)]. split.
    + split; [exact Ht|]. exists m. split; [eapply redTmC_trans; eassumption | split; assumption].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists m, m.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rm|]. split; [exact Nm|]. split; [exact Nm|].
      apply neNfC_refl; exact Hnf.
  (* unit *)
  - split; [exact Ht | repeat split; assumption].
  (* pi *)
  - eapply antiC_fun; [intros; apply reds_app2; assumption | eassumption | eassumption | exact Htu | exact Hu].
  (* fall *)
  - eapply antiC_fun; [intros; apply reds_inst2; assumption | eassumption | eassumption | exact Htu | exact Hu].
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
  (* openc *)
  - destruct Hu as [_ Hun]. pose proof (redC_unbox _ h w _ _ _ _ _ _ n r Htu) as Rn.
    destruct (IHLRC _ _ Rn Hun) as [H1 H2]. split; [split; assumption|]. repeat split; assumption.
  (* opene *)
  - split; [exact Ht | repeat split; assumption].
  (* closed *)
  - destruct Hu as [_ (wu & Rw & Hc)]. split.
    + split; [exact Ht|]. exists wu. split; [eapply redTmC_trans; eassumption | exact Hc].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists wu, wu.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rw|].
      destruct Hc as [(a & -> & Ha) | (Nw & Hnf)].
      * left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. eapply LRC_tmrefl; [eassumption | exact Ha].
      * right. split; [exact Nw|]. split; [exact Nw|]. apply neNfC_refl; exact Hnf.
  (* ext *)
  - destruct Hu as [_ Ho].
    assert (Hst : forall D r0 (w0 : wren D r0 G) b1, tmeq (erestr Pe :: D) (ren r0 b) b1 (ren r0 A0) k0 ->
              pTm (PF D r0 w0) (toutS Pe b1 (ren r0 t)) /\
              pTmEq (PF D r0 w0) (toutS Pe b1 (ren r0 t)) (toutS Pe b1 (ren r0 u))).
    { intros D r0 w0 b1 E1. apply (H D r0 w0).
      - apply (redC_outS _ (wren_haspred _ _ _ _ w0 h) (wren_wf _ _ _ w0) (ren r0 t) (ren r0 u) (ren r0 A) k k0 (ren r0 A0) (ren r0 b) b1 n); [| exact (redTmC_ren _ _ _ _ _ _ _ Htu w0) | exact E1].
        pose proof (redTy_ren _ _ _ _ _ _ r w0) as RD. cbn [ren] in RD. exact RD.
      - exact (proj2 (LRC_pTmEq_pTm _ _ _ _ (X D r0 w0) _ _ (Ho D r0 w0 b1 b1 E1 E1))). }
    split.
    + split; [exact Ht|]. intros D r0 w0 b1 b2 E1 E2. pose proof (LRC_props _ _ _ _ (X D r0 w0)) as (S & T & _).
      eapply T; [exact (proj2 (Hst D r0 w0 b1 E1))|]. eapply T; [exact (Ho D r0 w0 b1 b2 E1 E2)|].
      apply S. exact (proj2 (Hst D r0 w0 b2 E2)).
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|].
      intros D r0 w0 b1 b2 E1 E2. pose proof (LRC_props _ _ _ _ (X D r0 w0)) as (S & T & _).
      eapply T; [exact (proj2 (Hst D r0 w0 b1 E1))|]. exact (Ho D r0 w0 b1 b2 E1 E2).
  (* flat *)
  - destruct Hu as [_ (wu & Rw & Hc)]. split.
    + split; [exact Ht|]. exists wu. split; [eapply redTmC_trans; eassumption | exact Hc].
    + split; [exact Ht|]. split; [exact Hu'|]. split; [exact Ee|]. exists wu, wu.
      split; [eapply redTmC_trans; eassumption|]. split; [exact Rw|].
      destruct Hc as [(a & -> & Ha) | (Nw & Hnf)].
      * left. exists a, a. split; [reflexivity|]. split; [reflexivity|]. eapply LRC_tmrefl; [eassumption | exact Ha].
      * right. split; [exact Nw|]. split; [exact Nw|]. apply neNfC_refl; exact Hnf.
  (* sharp *)
  - destruct Hu as [_ Hun]. pose proof (redC_sel _ h w _ _ _ _ _ _ n r Htu) as Rn.
    destruct (IHLRC _ _ Rn Hun) as [H1 H2]. split; [split; assumption|]. repeat split; assumption.
  (* conv *)
  - destruct (IHLRC t u Htu (PE_tm22 _ _ _ E Hu)) as [H1 H2].
    split; [exact (PE_tm12 _ _ _ E H1) | exact (PE_tmeq12 _ _ _ _ E H2)].
  Unshelve. all: exact (fun _ => True).
Qed.
