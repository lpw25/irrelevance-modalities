(** * Forward closure of the generic relation.

    Reducibility is closed under typed weak-head reduction: a reduct of a
    reducible term is reducible (and related to it, by anti-reduction).
    Reduction is deterministic, so a reduct of a term with a weak-head
    normal form reaches the same normal form. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReAnti
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti.

Lemma reds_prefix ph t u w : reds ph t u -> reds ph t w -> whnf ph w -> reds ph u w.
Proof.
  intros R. revert w. induction R as [t|t t1 u S R IH]; intros w Rw Hw; [exact Rw|].
  inversion Rw as [|t' t2 w' S2 R2]; subst.
  - exfalso. eapply whnf_no_red; eassumption.
  - pose proof (red_det _ _ _ _ S S2) as ->. apply IH; assumption.
Qed.

Section Generic.
Context {ph : phase} {fi : Prop}.
Local Notation LR := (LRg ph fi).
Local Notation redTm := (redTmg ph).
Local Notation wnf := (wnfg ph).
Local Notation hasnf := (hasnfg ph).
Local Notation funTm := (funTmg ph).
Local Notation funTmEq := (funTmEqg ph).
Local Notation sigTm := (sigTmg ph).
Local Notation sigTmEq := (sigTmEqg ph).
Local Notation rel := notP.

Ltac destr_g := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits_g := repeat match goal with |- _ /\ _ => split end.

Lemma redTm_prefix G t u w A k : redTm G t u A k -> redTm G t w A k -> whnf ph w -> redTm G u w A k.
Proof.
  intros (R1 & T1 & U1 & E1) (R2 & T2 & W2 & E2) Hw. repeat split; try assumption.
  - eapply reds_prefix; eassumption.
  - eapply Typing.eq_trans; [apply Typing.eq_sym; exact E1 | exact E2].
Qed.

Lemma wnf_fwd G t u A k : redTm G t u A k -> wnf G t A k -> wnf G u A k.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply redTm_prefix; eassumption | exact Hn]. Qed.

Lemma hasnf_fwd t u : reds ph t u -> hasnf t -> hasnf u.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply reds_prefix; eassumption | exact Hn]. Qed.

Definition FwdProp G A k P : Prop := forall t u, redTm G t u A k -> pTm P t -> pTm P u.

Section Fwd.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
  Hypothesis Hrec_pack : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k ->
    exists P, rec G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

  Let anti := LR_antired_g (ph:=ph) (fi:=fi) l rec Hrec_refl Hrec_conv Hrec_pack.
  Let props := LR_props_g (ph:=ph) (fi:=fi) l rec Hrec_refl Hrec_conv.

  Ltac start := intros ?t ?u ?Htu ?Ht; pose proof Htu as (?R & ?Ht' & ?Hu & ?Ee); cbn in *.

  Lemma fwd_fun G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC irr peq :
    (forall f f' a, reds ph f f' -> reds ph (elim f a) (elim f' a)) ->
    (forall D r w a h, LR l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, FwdProp D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    FwdProp G A k (mkPack peq (funTm G A k PF PG elim Cod kC irr) (funTmEq G A k PF PG elim Cod kC irr)).
  Proof.
    intros He XG IG. start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk.
    destruct (Hr Hk) as (Hw & H1 & H2). split; [eapply wnf_fwd; eassumption|].
    assert (Hstep : forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
              redTm D (elim (ren r t) a) (elim (ren r u) a) (codT Cod r a) kC).
    { intros D r w a h [O1 O2]. repeat split; [apply He, ren_reds, R | apply O1; eapply ren_typ; eassumption
        | apply O1; eapply ren_typ; [exact Hu | exact w] | apply O2; eapply ren_tmeq; eassumption]. }
    assert (Hu1 : forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
              pTm (PG D r w a h) (elim (ren r u) a)).
    { intros D r w a h Ho. exact (IG D r w a h _ _ (Hstep D r w a h Ho) (H1 D r w a h Ho)). }
    split; [exact Hu1|].
    intros D r w a b h hb Hab Ho Ho2.
    pose proof (props _ _ _ _ (XG D r w a h)) as (S & T & _).
    pose proof (H2 D r w a b h hb Hab Ho Ho2) as E2.
    destruct (anti _ _ _ _ (XG D r w a h) _ _ (Hstep D r w a h Ho) (Hu1 D r w a h Ho)) as [_ E1].
    destruct (Ho2 (ren r t)) as [Htb Etab]; [eapply ren_typ; eassumption|].
    destruct (Ho2 (ren r u)) as [Hub Euab]; [eapply ren_typ; [exact Hu | exact w]|].
    assert (Rb : redTm D (elim (ren r t) b) (elim (ren r u) b) (codT Cod r a) kC).
    { repeat split; [apply He, ren_reds, R | exact Htb | exact Hub |].
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Etab|].
      eapply Typing.eq_trans; [apply (proj2 Ho); eapply ren_tmeq; eassumption | exact Euab]. }
    pose proof (IG D r w a h _ _ Rb (proj2 (LR_pTmEq_pTm_g _ _ _ _ _ _ (XG D r w a h) _ _ E2))) as hub.
    destruct (anti _ _ _ _ (XG D r w a h) _ _ Rb hub) as [_ E3].
    eapply T; [apply S; exact E1|]. eapply T; [exact E2 | exact E3].
  Qed.

  Lemma fwd_sig G A k kA kB F Gc PF PG peq :
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), FwdProp D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), FwdProp D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    FwdProp G A k (mkPack peq (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
  Proof.
    intros XF IF XG IG HGeq. start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk.
    destruct (Hr Hk) as [Hw Hc]. split; [eapply wnf_fwd; eassumption|].
    intros D0 r0 w0 Ho. pose proof Ho as (O1 & O2 & O3 & O4).
    destruct (Hc D0 r0 w0 Ho) as [ht Hst].
    assert (Rf : redTm D0 (tfst kA kB (ren r0 t)) (tfst kA kB (ren r0 u)) (ren r0 F) kA).
    { repeat split; [apply reds_fst, ren_reds, R | apply O1; eapply ren_typ; [exact Ht' | exact w0]
                    | apply O1; eapply ren_typ; [exact Hu | exact w0] | apply O2; eapply ren_tmeq; [exact Ee | exact w0]]. }
    pose proof (IF D0 r0 w0 _ _ Rf ht) as hu. exists hu.
    destruct (anti _ _ _ _ (XF D0 r0 w0) _ _ Rf hu) as [_ Eft].
    assert (Rs : redTm D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
    { repeat split; [apply reds_snd, ren_reds, R | apply O3; [eapply ren_typ; [exact Ht' | exact w0] | exact ht] | |].
      - eapply ty_conv; [apply O3; [eapply ren_typ; [exact Hu | exact w0] | exact hu]|].
        apply tyeq_sym. eapply LR_pEq_g; [exact (XG D0 r0 w0 _ ht)|]. apply HGeq; [exact hu | exact Eft].
      - apply O4; [eapply ren_tmeq; [exact Ee | exact w0] | exact ht]. }
    pose proof (IG D0 r0 w0 _ ht _ _ Rs Hst) as Hsu.
    pose proof (HGeq D0 r0 w0 _ _ ht hu Eft) as Eq.
    pose proof (proj2 ((proj2 (proj2 (props _ _ _ _ (XG D0 r0 w0 _ ht)))) _ _ (XG D0 r0 w0 _ hu) Eq)) as CG.
    exact (PE_tm1 _ _ _ CG Hsu).
  Qed.

  Theorem LR_fwd_g G A k P : LR l rec G A k P -> FwdProp G A k P.
  Proof.
    induction 1.
    (* prop *)
    - start. unfold irrTm in *. exact Hu.
    (* universe *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [Hn _].
      split; [eapply hasnf_fwd; eassumption|].
      destruct (Hrec_pack _ _ _ l0 w h (decode _ _ _ (typ_lower _ _ _ _ _ (kle_kleq0 _ _ k0) (isty_usort _ k' w)
                  (ty_conv _ _ _ _ _ Hu (proj2 (proj2 (proj2 r))))))) as [P0 [X0 _]].
      exists P0. constructor. exact X0.
    (* neutral *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [n1 [Rn Nn]].
      exists n1. split; [eapply redTm_prefix; [exact Htu | exact Rn | exact (proj1 Nn)] | exact Nn].
    (* unit *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. eapply wnf_fwd; [exact Htu | exact (Hr Hk)].
    (* pi *)
    - eapply fwd_fun; [intros; apply reds_app; assumption | eassumption | eassumption].
    (* fall *)
    - eapply fwd_fun; [intros; apply reds_inst; assumption | eassumption | eassumption].
    (* sig *)
    - eapply fwd_sig; eassumption.
    (* sum *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [w0 [Rw Hc]].
      exists w0. split; [|exact Hc]. eapply redTm_prefix; [exact Htu | exact Rw |].
      destruct Hc as [(a & -> & _) | [(b & -> & _) | Hn]]; [exact I | exact I | exact (proj1 Hn)].
    (* id *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [w0 [Rw Hc]].
      exists w0. split; [|exact Hc]. eapply redTm_prefix; [exact Htu | exact Rw |].
      destruct Hc as [(x & -> & _) | Hn]; [exact I | exact (proj1 Hn)].
    (* open *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_fwd; eassumption|]. intros Eh.
      assert (HA0 : isty G A0 k0) by (match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) end).
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      apply (IHLRg (tunbox P t) (tunbox P u)); [| exact (Hc Eh)].
      repeat split; [apply reds_unbox, R | | |].
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Ht' | apply r]] | destruct P; [apply hp_erase|]; exact h | exact HA0].
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hu | apply r]] | destruct P; [apply hp_erase|]; exact h | exact HA0].
      + apply cong_unbox; [eapply tmeq_lower; [exact Hq | exact HO | eapply eq_conv; [exact Ee | apply r]] | destruct P; [apply hp_erase|]; exact h | exact HA0].
    (* closed *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [w0 [Rw Hc]].
      exists w0. split; [|exact Hc]. eapply redTm_prefix; [exact Htu | exact Rw |].
      destruct Hc as [(a & -> & _) | Hn]; [exact I | exact (proj1 Hn)].
    (* ext *)
    - start. destruct Ht as [_ Hr]. split; [exact Hu|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_fwd; eassumption|]. intros HP D r0 w0 b' Hb' Hbb.
      pose proof (wren_haspred _ _ _ Pe w0 h) as hD. pose proof (ren_isty _ _ _ _ _ i w0) as iD.
      assert (EA : tyeq D (ren r0 A) (text P k0 (ren r0 A0) b') k).
      { eapply outS_ty_g; [exact hD | exact k1 | | exact iD | exact Hb' | exact Hbb].
        pose proof (ren_tyeq _ _ _ _ _ _ (proj2 (proj2 (proj2 r))) w0) as E. exact E. }
      pose proof (ext_isty_g _ P _ _ _ hD iD Hb') as iX. pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : forall D r w, FwdProp D (ren r A0) k0 (PF D r w) |- _ => apply (IH D r0 w0 (toutS P b' (ren r0 t))) end;
        [| exact (Hc HP D r0 w0 b' Hb' Hbb)].
      refine (conj _ (conj _ (conj _ _))).
      + apply reds_outS_g; [exact HP | apply ren_reds; exact R].
      + eapply ty_outS; [eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [eapply ren_typ; [exact Ht' | exact w0] | exact EA]] | apply ty_wkr; exact Hb' | exact iD].
      + eapply ty_outS; [eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [eapply ren_typ; [exact Hu | exact w0] | exact EA]] | apply ty_wkr; exact Hb' | exact iD].
      + eapply cong_outS; [eapply tmeq_lower; [exact Hq | exact iX | eapply eq_conv; [eapply ren_tmeq; [exact Ee | exact w0] | exact EA]] | apply eq_refl', ty_wkr; exact Hb' | exact iD].
    (* conv *)
    - intros t u Htu Ht. apply (PE_tm1 _ _ _ E). apply (IHLRg t u Htu). apply (PE_tm2 _ _ _ E). exact Ht.
  Qed.
End Fwd.
End Generic.
