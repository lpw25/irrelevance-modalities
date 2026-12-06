(** * Anti-reduction for the layer-e relation.

    Reducibility is closed under typed weak-head expansion, for types and
    for terms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import NLReReflect Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReRefl MLReConv.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Reduction under eliminations *)

Lemma reds_app2 ph kB f f' a : reds ph f f' -> reds ph (tapp kB f a) (tapp kB f' a).
Proof. induction 1; [constructor | econstructor; [apply r_app; eassumption | assumption]]. Qed.
Lemma reds_inst2 ph kB f f' a : reds ph f f' -> reds ph (tinst kB f a) (tinst kB f' a).
Proof. induction 1; [constructor | econstructor; [apply r_inst; eassumption | assumption]]. Qed.
Lemma reds_fst2 ph kA kB p p' : reds ph p p' -> reds ph (tfst kA kB p) (tfst kA kB p').
Proof. induction 1; [constructor | econstructor; [apply r_fst; eassumption | assumption]]. Qed.
Lemma reds_snd2 ph kA kB p p' : reds ph p p' -> reds ph (tsnd kA kB p) (tsnd kA kB p').
Proof. induction 1; [constructor | econstructor; [apply r_snd; eassumption | assumption]]. Qed.
Lemma reds_unbox2 ph P a a' : reds ph a a' -> reds ph (tunbox P a) (tunbox P a').
Proof. induction 1; [constructor | econstructor; [apply r_unbox; eassumption | assumption]]. Qed.

Lemma redTy_trans2 G A B C k : redTy G A B k -> redTy G B C k -> redTy G A C k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply tyeq_trans; eassumption].
Qed.

Lemma redTm_trans2 G t u v A k : redTm G t u A k -> redTm G u v A k -> redTm G t v A k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply Typing.eq_trans; eassumption].
Qed.

Lemma wnf_anti2 G t u A k : redTm G t u A k -> wnf G u A k -> wnf G t A k.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply redTm_trans2; eassumption | exact Hn]. Qed.

Lemma hasnf_anti2 t u : reds phe t u -> hasnf u -> hasnf t.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply reds_trans; eassumption | exact Hn]. Qed.

(** ** Reducibly equal terms are reducible2 *)

Section TmEqTm.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Theorem LR_pTmEq_pTm2 G A k P : LR2 l rec G A k P -> forall t u, pTmEq P t u -> pTm P t /\ pTm P u.
  Proof.
    induction 1; intros t u Htu; cbn in *; unfold irrTm, irrTmEq, funTmEq, sigTmEq, exTmEq2, exTm2 in *; destr2;
      try (split; assumption).
    (* universe *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hn1 & Hn2 & Hu) end;
        (split; [assumption|]); destruct Hu as [P0 [X0 [[P1 X1] _]]]; eauto.
    (* neutral *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (n1 & n2 & R1 & R2 & N1 & N2 & Hnf) end; eauto 6.
    (* unit *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) end; assumption.
    (* exists *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & t1 & a2 & t2 & -> & -> & W) | (N1 & N2 & Hnf)].
      + eexists; split; [exact R1|]. left. exists a1, t1. split; [reflexivity|].
        intros D0 r0 w0. destruct (W D0 r0 w0) as [h0 [h1 (Ht & _ & _)]]. exists h0; exact Ht.
      + eexists; split; [exact R1|]. right; split; [exact N1 | exact (neNf2_l _ _ _ _ Hnf)].
      + eexists; split; [exact R2|]. left. exists a2, t2. split; [reflexivity|].
        intros D0 r0 w0. destruct (W D0 r0 w0) as [h0 [h1 (_ & Hu & _)]]. exists h1; exact Hu.
      + eexists; split; [exact R2|]. right; split; [exact N2 | exact (neNf2_r _ _ _ _ Hnf)].
    (* sum *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & a2 & -> & -> & Ha) | [(a1 & a2 & -> & -> & Ha) | (N1 & N2 & Hnf)]].
      all: try (match goal with IH : forall t u, pTmEq ?Q t u -> _ /\ _, Ha : pTmEq ?Q _ _ |- _ =>
                  destruct (IH _ _ Ha) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1 | eauto 6] | eexists; split; [exact R2 | eauto 6] ].
    (* id *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(x & y & -> & -> & Hxy & Hax & Hbx & Hay & Hby) | (N1 & N2 & Hnf)].
      all: try (match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ Hxy) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1|]; left; exists x; splits2; [reflexivity | assumption ..]
                 | eexists; split; [exact R2|]; left; exists y; splits2; [reflexivity | assumption ..]
                 | eexists; split; [exact R1|]; right; split; [assumption | eauto]
                 | eexists; split; [exact R2|]; right; split; [assumption | eauto] ].
    (* open *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hw1 & Hw2 & Hu) end;
        (split; [assumption|]);
        match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ Hu); assumption end.
    (* flat *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & a2 & -> & -> & Ha) | (N1 & N2 & Hnf)].
      all: try (match goal with IH : forall t u, pTmEq ?Q t u -> _ /\ _, Ha : pTmEq ?Q _ _ |- _ =>
                  destruct (IH _ _ Ha) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1 | eauto 6] | eexists; split; [exact R2 | eauto 6] ].
    (* sharp *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hw1 & Hw2 & Hu) end;
        (split; [assumption|]);
        match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ Hu); assumption end.
    (* conv *)
    - match goal with IH : forall t u, pTmEq _ t u -> _ |- _ =>
        destruct (IH _ _ (PE_tmeq22 _ _ _ _ E Htu)) as [H1 H2] end.
      split; apply (PE_tm12 _ _ _ E); assumption.
  Qed.
End TmEqTm.

(** ** Types *)

Section AntiTy.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.

  Theorem LR_antired_ty2 G A k P : LR2 l rec G A k P -> forall A', redTy G A' A k ->
    exists P', LR2 l rec G A' k P' /\ pEq P A'.
  Proof.
    induction 1; intros A' HA'; pose proof HA' as (_ & HiA' & _ & HeA');
      pose proof (tyeq_sym _ _ _ _ HeA') as HeAA'.
    - exists (propPack G A' kP). split; [apply LRprop2; assumption | cbn; split; assumption].
    - exists (uPack G A' k rec k'). split; [apply LRU2; try assumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption | eapply redTy_trans2; eassumption].
    - exists (nePack2 G A' k N). split; [apply LRne2; try assumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. exists N. splits2; [eapply redTy_trans2; eassumption | assumption | |].
      + apply tyeq_refl. apply r.
      + destruct nf as [v Hv]. exists v. split; exact Hv.
    - exists (unitPack G A' k). split; [apply LRunit2; try assumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption | eapply redTy_trans2; eassumption].
    - eexists. split; [eapply LRpi2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits2; [eapply redTy_trans2; eassumption | |].
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l0].
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l1].
    - eexists. split; [eapply LRfall2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits2; [eapply redTy_trans2; eassumption | |].
      + intros D0 r1 w1. exact (LR_tyrefl2 _ _ Hrec_refl _ _ _ _ (l2 D0 r1 w1)).
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l0].
    - eexists. split; [eapply LRexists2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits2; [eapply redTy_trans2; eassumption | |].
      + intros D0 r1 w1. exact (LR_tyrefl2 _ _ Hrec_refl _ _ _ _ (l2 D0 r1 w1)).
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l0].
    - eexists. split; [eapply LRsig2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits2; [eapply redTy_trans2; eassumption | |].
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l0].
      + intros. eapply LR_tyrefl2; [exact Hrec_refl | apply l1].
    - eexists. split; [eapply (LRsum2 _ _ _ _ _ k0 A1 A2 P1 P2); try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. do 2 eexists. splits2; [eapply redTy_trans2; eassumption | |];
        eapply LR_tyrefl2; eassumption.
    - eexists. split; [eapply (LRid2 _ _ _ _ _ kA A0 a b PA); try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. do 3 eexists. splits2; [eapply redTy_trans2; eassumption | | |].
      + eapply LR_tyrefl2; eassumption.
      + eapply LR_tmrefl2; eassumption.
      + eapply LR_tmrefl2; eassumption.
    - eexists. split; [eapply LRopen2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. eexists. splits2; [eapply redTy_trans2; eassumption |]. eapply LR_tyrefl2; eassumption.
    - eexists. split; [eapply LRclosed2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. eexists. splits2; [eapply redTy_trans2; eassumption |]. eapply LR_tyrefl2; eassumption.
    - eexists. split; [eapply LRflat2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. eexists. splits2; [eapply redTy_trans2; eassumption |]. eapply LR_tyrefl2; eassumption.
    - eexists. split; [eapply LRsharp2; try eassumption; eapply redTy_trans2; eassumption|].
      cbn. split; [assumption|]. eexists. splits2; [eapply redTy_trans2; eassumption |]. eapply LR_tyrefl2; eassumption.
    - match goal with IH : forall A', redTy _ A' _ _ -> exists P', _ |- _ => destruct (IH A' HA') as [P' [X' E']] end.
      exists P'. split; [exact X' | exact (PE_eq12 _ _ _ E E')].
  Qed.
End AntiTy.

(** ** Terms *)

Definition AntiProp2 G A k P : Prop :=
  forall t u, redTm G t u A k -> pTm P u -> pTm P t /\ pTmEq P t u.

Section FunAnti.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).

  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f f' a, reds phe f f' -> reds phe (elim f a) (elim f' a).
  Hypothesis XG : forall D r w a h, LR2 l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis IG : forall D r w a h, AntiProp2 D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_anti2 irr t u : redTm G t u A k -> funTm G A k PF PG elim Cod kC irr u ->
    funTm G A k PF PG elim Cod kC irr t /\
    (rel k -> forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
       pTmEq (PG D r w a h) (elim (ren r t) a) (elim (ren r u) a)).
  Proof.
    intros Htu [Hu Hr]. pose proof Htu as (R & Ht & _ & Ee).
    assert (Hstep : rel k -> forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
              pTm (PG D r w a h) (elim (ren r t) a) /\
              pTmEq (PG D r w a h) (elim (ren r t) a) (elim (ren r u) a)).
    { intros Hk D r w a h [O1 O2]. destruct (Hr Hk) as (_ & H1 & _).
      apply (IG D r w a h); [|apply H1; split; assumption].
      repeat split.
      - apply Helim, ren_reds, R.
      - apply O1. eapply ren_typ; eassumption.
      - apply O1. eapply ren_typ; [exact Hu | exact w].
      - apply O2. eapply ren_tmeq; eassumption. }
    split; [|intros Hk D r w a h Ho; apply (Hstep Hk D r w a h Ho)].
    split; [exact Ht|]. intros Hk. destruct (Hr Hk) as (Hw & H1 & H2).
    split; [eapply wnf_anti2; eassumption|]. split.
    - intros D r w a h Ho. apply (Hstep Hk D r w a h Ho).
    - intros D r w a b h hb Hab Ho Ho2.
      pose proof (LR_props2 l rec Hrec_refl Hrec_conv _ _ _ _ (XG D r w a h)) as (S & T & _).
      destruct (Hstep Hk D r w a h Ho) as [_ E1].
      pose proof (H2 D r w a b h hb Hab Ho Ho2) as E2.
      destruct (Ho2 (ren r t)) as [Htb Etab]; [eapply ren_typ; eassumption|].
      destruct (Ho2 (ren r u)) as [Hub Euab]; [eapply ren_typ; [exact Hu | exact w]|].
      assert (E3 : pTmEq (PG D r w a h) (elim (ren r t) b) (elim (ren r u) b)).
      { apply (IG D r w a h).
        - repeat split; [apply Helim, ren_reds, R | exact Htb | exact Hub |].
          eapply Typing.eq_trans; [apply Typing.eq_sym; exact Etab|].
          eapply Typing.eq_trans; [apply (proj2 Ho); eapply ren_tmeq; eassumption | exact Euab].
        - exact (proj2 (LR_pTmEq_pTm2 _ _ _ _ _ _ (XG D r w a h) _ _ E2)). }
      eapply T; [exact E1|]. eapply T; [exact E2|]. apply S; exact E3.
  Qed.
End FunAnti.

Section Anti.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
  Hypothesis Hrec_anti : forall G X k P, rec G X k P -> forall X', redTy G X' X k ->
    exists P', rec G X' k P' /\ pEq P X'.

  Ltac start2 := intros ?t ?u ?Htu ?Hu; pose proof Htu as (?R & ?Ht & ?Hu' & ?Ee); cbn in *.

  Lemma anti_U2 G A k k' : kle (usort k') k -> redTy G A (tsort k') k -> AntiProp2 G A k (uPack G A k rec k').
  Proof.
    intros Hkk HA. start2. destruct Hu as [_ Hr].
    assert (Hty : redTy G t u k').
    { pose proof (isty_usort2 _ k' (isty_wf _ _ _ (proj1 (proj2 HA)))) as HU.
      pose proof (kle_kleq02 _ _ Hkk) as Hq2.
      repeat split; [exact R | apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Ht | apply HA]]
                    | apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hu' | apply HA]]
                    | apply tyeq_decode; eapply tmeq_lower; [exact Hq2 | exact HU | eapply eq_conv; [exact Ee | apply HA]]]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti2; [exact R | exact Hn]|]. destruct Hc as [P0 [X0]].
      destruct (Hrec_anti _ _ _ _ X0 _ Hty) as [P1 [X1 _]]. exists P1; constructor; exact X1.
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti2; [exact R | exact Hn]|]. split; [exact Hn|]. destruct Hc as [P0 [X0]].
      destruct (Hrec_anti _ _ _ _ X0 _ Hty) as [P1 [X1 E1]].
      exists P1. splits2; [constructor; exact X1 | exists P0; constructor; exact X0 |].
      exact (proj1 (Hrec_conv _ _ _ _ X0 _ _ X1 E1)).
  Qed.

  Lemma anti_ne2 G A k N : AntiProp2 G A k (nePack2 G A k N).
  Proof.
    start2. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [n [Rn Nn]].
      exists n. split; [eapply redTm_trans2; eassumption | exact Nn].
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [n [Rn [Nn Hnf]]].
      exists n, n. splits2; [eapply redTm_trans2; eassumption | exact Rn | exact Nn | exact Nn | apply neNf_refl; exact Hnf].
  Qed.

  Lemma anti_unit2 G A k : AntiProp2 G A k (unitPack G A k).
  Proof.
    start2. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. eapply wnf_anti2; [exact Htu | apply Hr, Hk].
    - splits2; try assumption. intros Hk. split; [eapply wnf_anti2; [exact Htu | apply Hr, Hk] | apply Hr, Hk].
  Qed.


  Lemma anti_fun2 G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC irr peq :
    (forall f f' a, reds phe f f' -> reds phe (elim f a) (elim f' a)) ->
    (forall D r w a h, LR2 l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, AntiProp2 D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    AntiProp2 G A k (mkPack peq (funTm G A k PF PG elim Cod kC irr) (funTmEq G A k PF PG elim Cod kC irr)).
  Proof.
    intros He XG IG. start2.
    destruct (funTm_anti2 l rec Hrec_refl Hrec_conv G A k PF PG elim Cod kC He XG IG irr t u Htu Hu) as [Ft Fe].
    split; [exact Ft|]. split; [exact Ft|]. split; [exact Hu|]. split; [exact Ee | exact Fe].
  Qed.

  Lemma anti_sig2 G A k kA kB F Gc PF PG peq :
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), AntiProp2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), AntiProp2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    AntiProp2 G A k (mkPack peq (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
  Proof.
    intros XF IF XG IG HGeq. start2. destruct Hu as [_ Hr].
    assert (Hs : rel k -> forall D r w, projOk G A k PF Gc kB kA F D r w ->
              exists ht : pTm (PF D r w) (tfst kA kB (ren r t)),
                pTm (PG D r w _ ht) (tsnd kA kB (ren r t)) /\
                pTmEq (PF D r w) (tfst kA kB (ren r t)) (tfst kA kB (ren r u)) /\
                forall h : pTm (PF D r w) (tfst kA kB (ren r t)),
                  pTmEq (PG D r w _ h) (tsnd kA kB (ren r t)) (tsnd kA kB (ren r u))).
    { intros Hk D0 r0 w0 Ho. pose proof Ho as (O1 & O2 & O3 & O4).
      destruct (Hr Hk) as [_ Hc]. destruct (Hc D0 r0 w0 Ho) as [hu Hsu].
      assert (Rf : redTm D0 (tfst kA kB (ren r0 t)) (tfst kA kB (ren r0 u)) (ren r0 F) kA).
      { repeat split; [apply reds_fst2, ren_reds, R | apply O1; eapply ren_typ; [exact Ht | exact w0]
                      | apply O1; eapply ren_typ; [exact Hu' | exact w0] | apply O2; eapply ren_tmeq; [exact Ee | exact w0]]. }
      destruct (IF D0 r0 w0 _ _ Rf hu) as [ht Eft].
      pose proof (LR_props2 l rec Hrec_refl Hrec_conv _ _ _ _ (XF D0 r0 w0)) as (SF & TF & _).
      pose proof (HGeq D0 r0 w0 _ _ hu ht (SF _ _ Eft)) as Eq.
      pose proof (proj2 ((proj2 (proj2 (LR_props2 l rec Hrec_refl Hrec_conv _ _ _ _ (XG D0 r0 w0 _ hu)))) _ _ (XG D0 r0 w0 _ ht) Eq)) as CG.
      assert (Rs : redTm D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
      { repeat split.
        - apply reds_snd2, ren_reds, R.
        - apply O3; [eapply ren_typ; [exact Ht | exact w0] | exact ht].
        - eapply ty_conv; [apply O3; [eapply ren_typ; [exact Hu' | exact w0] | exact hu]|].
          eapply LR_pEq2; [exact (XG D0 r0 w0 _ hu) | exact Eq].
        - apply O4; [eapply ren_tmeq; [exact Ee | exact w0] | exact ht]. }
      destruct (IG D0 r0 w0 _ ht _ _ Rs (proj1 (proj1 (proj2 CG) _) Hsu)) as [Hst Est].
      exists ht. split; [exact Hst|]. split; [exact Eft|]. intros h.
      destruct (LR_irrel2 _ _ _ _ _ _ (XG D0 r0 w0 _ ht) _ (XG D0 r0 w0 _ h)) as (_ & _ & E3).
      apply E3. exact Est. }
    assert (St : sigTm G A k PF PG Gc kB kA F t).
    { split; [exact Ht|]. intros Hk. split; [eapply wnf_anti2; [exact Htu | apply (Hr Hk)]|].
      intros D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [H1 _]]. exists ht; exact H1. }
    split; [exact St|]. split; [exact St|]. split; [split; assumption|]. split; [exact Ee|].
    intros Hk D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [_ [E1 E2]]]. split; [exact E1 | exact E2].
  Qed.

  Lemma anti_ex2 G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) kA kB peq :
    (forall D r w a h t, pTm (PG D r w a h) t -> pTmEq (PG D r w a h) t t) ->
    AntiProp2 G A k (mkPack peq (exTm2 G A k PF PG kA kB) (exTmEq2 G A k PF PG kA kB)).
  Proof.
    intros RG. start2. unfold exTm2, exTmEq2 in *. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans2; eassumption | exact Hc].
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits2; [eapply redTm_trans2; eassumption | exact Rw |].
      destruct Hc as [(a & v & -> & W) | Hn].
      + left. exists a, v, a, v. splits2; [reflexivity | reflexivity |].
        intros D r w0. destruct (W D r w0) as [h Hs]. exists h, h. splits2; [exact Hs | exact Hs | apply RG; exact Hs].
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; exact Hnf.
  Qed.

  Lemma anti_sum2 G A k k0 A1 A2 P1 P2 :
    LR2 l rec G A1 k0 P1 -> AntiProp2 G A1 k0 P1 -> LR2 l rec G A2 k0 P2 -> AntiProp2 G A2 k0 P2 ->
    AntiProp2 G A k (sumPack2 G A k P1 k0 P2 A1 A2).
  Proof.
    intros X1 I1 X2 I2. start2. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans2; eassumption | exact Hc].
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits2; [eapply redTm_trans2; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | [(b & -> & Hb) | Hn]].
      + left. exists a, a. splits2; [reflexivity | reflexivity | eapply LR_tmrefl2; eassumption].
      + right; left. exists b, b. splits2; [reflexivity | reflexivity | eapply LR_tmrefl2; eassumption].
      + right; right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; exact Hnf.
  Qed.

  Lemma anti_id2 G A k kA A0 a b PA : LR2 l rec G A0 kA PA -> AntiProp2 G A k (idPack2 G A k PA kA A0 a b).
  Proof.
    intros X. start2. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans2; eassumption | exact Hc].
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits2; [eapply redTm_trans2; eassumption | exact Rw |].
      destruct Hc as [(x & -> & Hx & Hax & Hbx) | Hn].
      + left. exists x, x. splits2; try reflexivity; try assumption. eapply LR_tmrefl2; eassumption.
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; exact Hnf.
  Qed.

  Lemma anti_open2 G A k P k0 A0 PA : notP k -> kle k0 k -> redTy G A (topen P k0 A0) k -> haspred G Pe ->
    LR2 l rec G A0 k0 PA -> AntiProp2 G A0 k0 PA -> AntiProp2 G A k (openPack G A k PA k0 P A0).
  Proof.
    intros _ Hkk HA Hp X IA. start2. destruct Hu as [_ Hr].
    assert (Hun : redTm G (tunbox P t) (tunbox P u) A0 k0).
    { pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0.
      pose proof (kle_kleq02 _ _ Hkk) as Hq2.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      repeat split; [apply reds_unbox2, R | | |].
      - apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Ht | apply HA]]
                        | destruct P; [apply hp_erase|]; exact Hp | exact HA0].
      - apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Hu' | apply HA]]
                        | destruct P; [apply hp_erase|]; exact Hp | exact HA0].
      - apply cong_unbox; [eapply tmeq_lower; [exact Hq2 | exact HO | eapply eq_conv; [exact Ee | apply HA]]
                          | destruct P; [apply hp_erase|]; exact Hp | exact HA0]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti2; eassumption|]. exact (proj1 (IA _ _ Hun Hc)).
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti2; eassumption|]. split; [exact Hw|].
      exact (proj2 (IA _ _ Hun Hc)).
  Qed.

  Lemma anti_flat2 G A k k0 A0 PA : LR2 l rec (elock Mflat :: G) A0 k0 PA -> AntiProp2 G A k (flatPack2 G A k PA k0 A0).
  Proof.
    intros X. start2. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans2; eassumption | exact Hc].
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits2; [eapply redTm_trans2; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | Hn].
      + left. exists a, a. splits2; [reflexivity | reflexivity | eapply LR_tmrefl2; eassumption].
      + right. destruct Hn as [Hn Hnf]. splits2; try assumption. apply neNf_refl; exact Hnf.
  Qed.

  Lemma reds_sel2 ph a a' : reds ph a a' -> reds ph (tsel a) (tsel a').
  Proof. induction 1; [constructor | econstructor; [apply r_sel; eassumption | assumption]]. Qed.

  Lemma anti_sharp2 G A k k0 A0 PA : notP k -> kle k0 k -> redTy G A (tsharp k0 A0) k -> haspred G Pe ->
    LR2 l rec G A0 k0 PA -> AntiProp2 G A0 k0 PA -> AntiProp2 G A k (sharpPack G A k PA k0 A0).
  Proof.
    intros _ Hkk HA Hp X IA. start2. destruct Hu as [_ Hr].
    pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0.
    assert (Hun : redTm G (tsel t) (tsel u) A0 k0).
    { repeat split; [apply reds_sel2, R | eapply sel_typ_e; eassumption | eapply sel_typ_e; eassumption
                    | eapply sel_tmeq_e; eassumption]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti2; eassumption|]. exact (proj1 (IA _ _ Hun Hc)).
    - splits2; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti2; eassumption|]. split; [exact Hw|].
      exact (proj2 (IA _ _ Hun Hc)).
  Qed.

  Theorem LR_antired2 G A k P : LR2 l rec G A k P -> AntiProp2 G A k P.
  Proof.
    induction 1.
    - start2. unfold irrTm, irrTmEq. split; [exact Ht | splits2; assumption].
    - eapply anti_U2; eassumption.
    - apply anti_ne2.
    - apply anti_unit2.
    - eapply anti_fun2; [intros; apply reds_app2; assumption | eassumption | eassumption].
    - eapply anti_fun2; [intros; apply reds_inst2; assumption | eassumption | eassumption].
    - apply anti_ex2. intros.
      match goal with X : forall D r w a h, LR2 _ _ _ _ _ (?PG D r w a h) |- _ =>
        eapply LR_tmrefl2; [exact Hrec_refl | apply X | assumption] end.
    - eapply anti_sig2; eassumption.
    - eapply anti_sum2; eassumption.
    - eapply anti_id2; eassumption.
    - eapply anti_open2; eassumption.
    - start2. unfold irrTm, irrTmEq. split; [exact Ht | splits2; assumption].
    - eapply anti_flat2; eassumption.
    - eapply anti_sharp2; eassumption.
    - intros t u Htu Hu. match goal with IH : AntiProp2 _ _ _ _ |- _ => destruct (IH t u Htu (PE_tm22 _ _ _ E Hu)) as [H1 H2] end.
      split; [exact (PE_tm12 _ _ _ E H1) | exact (PE_tmeq12 _ _ _ _ E H2)].
  Qed.
End Anti.

(** ** At every level *)

Lemma LRl_antired_ty2 l G A k P : LRl2 l G A k P -> forall A', redTy G A' A k ->
  exists P', LRl2 l G A' k P' /\ pEq P A'.
Proof.
  destruct l; cbn; apply LR_antired_ty2; [intros; contradiction | apply LRl_tyrefl2].
Qed.

Lemma LRl_conv_hyp2 l : forall G X k P, LRl2 l G X k P -> forall Y P', LRl2 l G Y k P' -> pEq P Y ->
  pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
Proof.
  intros G X k P H Y P' H' E. destruct (LRl_props2 l _ _ _ _ H) as (_ & _ & C).
  destruct (C _ _ H' E) as [S [E1 _]]. split; [exact S | exact E1].
Qed.

Theorem LRl_antired2 l G A k P : LRl2 l G A k P -> AntiProp2 G A k P.
Proof.
  destruct l; cbn; apply LR_antired2.
  - intros; contradiction.
  - intros; contradiction.
  - intros; contradiction.
  - apply LRl_tyrefl2.
  - apply LRl_conv_hyp2.
  - apply LRl_antired_ty2.
Qed.
