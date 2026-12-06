(** * Anti-reduction for the layer-e relation.

    Reducibility is closed under typed weak-head expansion, for types and
    for terms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReRefl NLReConv NLReReflect.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Reduction under eliminations *)

Lemma reds_app ph kB f f' a : reds ph f f' -> reds ph (tapp kB f a) (tapp kB f' a).
Proof. induction 1; [constructor | econstructor; [apply r_app; eassumption | assumption]]. Qed.
Lemma reds_inst ph kB f f' a : reds ph f f' -> reds ph (tinst kB f a) (tinst kB f' a).
Proof. induction 1; [constructor | econstructor; [apply r_inst; eassumption | assumption]]. Qed.
Lemma reds_fst ph kA kB p p' : reds ph p p' -> reds ph (tfst kA kB p) (tfst kA kB p').
Proof. induction 1; [constructor | econstructor; [apply r_fst; eassumption | assumption]]. Qed.
Lemma reds_snd ph kA kB p p' : reds ph p p' -> reds ph (tsnd kA kB p) (tsnd kA kB p').
Proof. induction 1; [constructor | econstructor; [apply r_snd; eassumption | assumption]]. Qed.
Lemma reds_unbox ph P a a' : reds ph a a' -> reds ph (tunbox P a) (tunbox P a').
Proof. induction 1; [constructor | econstructor; [apply r_unbox; eassumption | assumption]]. Qed.

Lemma redTy_trans G A B C k : redTy G A B k -> redTy G B C k -> redTy G A C k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply tyeq_trans; eassumption].
Qed.

Lemma redTm_trans G t u v A k : redTm G t u A k -> redTm G u v A k -> redTm G t v A k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply Typing.eq_trans; eassumption].
Qed.

Lemma wnf_anti G t u A k : redTm G t u A k -> wnf G u A k -> wnf G t A k.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply redTm_trans; eassumption | exact Hn]. Qed.

Lemma hasnf_anti t u : reds phe t u -> hasnf u -> hasnf t.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply reds_trans; eassumption | exact Hn]. Qed.

(** ** Reducibly equal terms are reducible *)

Section TmEqTm.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Theorem LR_pTmEq_pTm G A k P : LR l rec G A k P -> forall t u, pTmEq P t u -> pTm P t /\ pTm P u.
  Proof.
    induction 1; intros t u Htu; cbn in *; unfold irrTm, irrTmEq, funTmEq, sigTmEq, exTmEq, exTm in *; destr;
      try (split; assumption).
    (* universe *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hn1 & Hn2 & Hu) end;
        (split; [assumption|]); destruct Hu as [P0 [X0 [[P1 X1] _]]]; eauto.
    (* neutral *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (n1 & n2 & R1 & R2 & N1 & N2) end; eauto.
    (* unit *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) end; assumption.
    (* exists *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & t1 & a2 & t2 & -> & -> & W) | (N1 & N2)].
      + eexists; split; [exact R1|]. left. exists a1, t1. split; [reflexivity|].
        intros D0 r0 w0. destruct (W D0 r0 w0) as [h0 [h1 (Ht & _ & _)]]. exists h0; exact Ht.
      + eexists; split; [exact R1|]. right; exact N1.
      + eexists; split; [exact R2|]. left. exists a2, t2. split; [reflexivity|].
        intros D0 r0 w0. destruct (W D0 r0 w0) as [h0 [h1 (_ & Hu & _)]]. exists h1; exact Hu.
      + eexists; split; [exact R2|]. right; exact N2.
    (* sum *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & a2 & -> & -> & Ha) | [(a1 & a2 & -> & -> & Ha) | (N1 & N2)]].
      all: try (match goal with IH : forall t u, pTmEq ?Q t u -> _ /\ _, Ha : pTmEq ?Q _ _ |- _ =>
                  destruct (IH _ _ Ha) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1 | eauto 6] | eexists; split; [exact R2 | eauto 6] ].
    (* id *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(x & y & -> & -> & Hxy & Hax & Hbx & Hay & Hby) | (N1 & N2)].
      all: try (match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ Hxy) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1|]; left; exists x; splits; [reflexivity | assumption ..]
                 | eexists; split; [exact R2|]; left; exists y; splits; [reflexivity | assumption ..]
                 | eexists; split; [exact R1|]; right; assumption
                 | eexists; split; [exact R2|]; right; assumption ].
    (* open *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hw1 & Hw2 & Hu) end;
        (split; [assumption|]);
        match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ Hu); assumption end.
    (* flat *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & a2 & -> & -> & Ha) | (N1 & N2)].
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
        destruct (IH _ _ (PE_tmeq2 _ _ _ _ E Htu)) as [H1 H2] end.
      split; apply (PE_tm1 _ _ _ E); assumption.
  Qed.
End TmEqTm.

(** ** Types *)

Section AntiTy.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.

  Theorem LR_antired_ty G A k P : LR l rec G A k P -> forall A', redTy G A' A k ->
    exists P', LR l rec G A' k P' /\ pEq P A'.
  Proof.
    induction 1; intros A' HA'; pose proof HA' as (_ & HiA' & _ & HeA');
      pose proof (tyeq_sym _ _ _ _ HeA') as HeAA'.
    - exists (propPack G A' kP). split; [apply LRprop; assumption | cbn; split; assumption].
    - exists (uPack G A' k rec k'). split; [apply LRU; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption | eapply redTy_trans; eassumption].
    - exists (nePack G A' k N). split; [apply LRne; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists N. splits; [eapply redTy_trans; eassumption | assumption |].
      apply tyeq_refl. apply r.
    - exists (unitPack G A' k). split; [apply LRunit; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption | eapply redTy_trans; eassumption].
    - eexists. split; [eapply LRpi; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l0].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l1].
    - eexists. split; [eapply LRfall; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l2].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l0].
    - eexists. split; [eapply LRexists; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l2].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l0].
    - eexists. split; [eapply LRsig; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l0].
      + intros. eapply LR_tyrefl; [exact Hrec_refl | apply l1].
    - eexists. split; [eapply (LRsum _ _ _ _ _ k0 A1 A2 P1 P2); try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. do 2 eexists. splits; [eapply redTy_trans; eassumption | |];
        eapply LR_tyrefl; eassumption.
    - eexists. split; [eapply (LRid _ _ _ _ _ kA A0 a b PA); try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. do 3 eexists. splits; [eapply redTy_trans; eassumption | | |].
      + eapply LR_tyrefl; eassumption.
      + eapply LR_tmrefl; eassumption.
      + eapply LR_tmrefl; eassumption.
    - eexists. split; [eapply LRopen; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl; eassumption.
    - eexists. split; [eapply LRclosed; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl; eassumption.
    - eexists. split; [eapply LRflat; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl; eassumption.
    - eexists. split; [eapply LRsharp; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl; eassumption.
    - match goal with IH : forall A', redTy _ A' _ _ -> exists P', _ |- _ => destruct (IH A' HA') as [P' [X' E']] end.
      exists P'. split; [exact X' | exact (PE_eq1 _ _ _ E E')].
  Qed.
End AntiTy.

(** ** Terms *)

Definition AntiProp G A k P : Prop :=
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
  Hypothesis XG : forall D r w a h, LR l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis IG : forall D r w a h, AntiProp D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_anti irr t u : redTm G t u A k -> funTm G A k PF PG elim Cod kC irr u ->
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
    split; [eapply wnf_anti; eassumption|]. split.
    - intros D r w a h Ho. apply (Hstep Hk D r w a h Ho).
    - intros D r w a b h hb Hab Ho Ho2.
      pose proof (LR_props l rec Hrec_refl Hrec_conv _ _ _ _ (XG D r w a h)) as (S & T & _).
      destruct (Hstep Hk D r w a h Ho) as [_ E1].
      pose proof (H2 D r w a b h hb Hab Ho Ho2) as E2.
      destruct (Ho2 (ren r t)) as [Htb Etab]; [eapply ren_typ; eassumption|].
      destruct (Ho2 (ren r u)) as [Hub Euab]; [eapply ren_typ; [exact Hu | exact w]|].
      assert (E3 : pTmEq (PG D r w a h) (elim (ren r t) b) (elim (ren r u) b)).
      { apply (IG D r w a h).
        - repeat split; [apply Helim, ren_reds, R | exact Htb | exact Hub |].
          eapply Typing.eq_trans; [apply Typing.eq_sym; exact Etab|].
          eapply Typing.eq_trans; [apply (proj2 Ho); eapply ren_tmeq; eassumption | exact Euab].
        - exact (proj2 (LR_pTmEq_pTm _ _ _ _ _ _ (XG D r w a h) _ _ E2)). }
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

  Ltac start := intros ?t ?u ?Htu ?Hu; pose proof Htu as (?R & ?Ht & ?Hu' & ?Ee); cbn in *.

  Lemma anti_U G A k k' : kle (usort k') k -> redTy G A (tsort k') k -> AntiProp G A k (uPack G A k rec k').
  Proof.
    intros Hkk HA. start. destruct Hu as [_ Hr].
    assert (Hty : redTy G t u k').
    { pose proof (isty_usort _ k' (isty_wf _ _ _ (proj1 (proj2 HA)))) as HU.
      pose proof (kle_kleq0 _ _ Hkk) as Hq.
      repeat split; [exact R | apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Ht | apply HA]]
                    | apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hu' | apply HA]]
                    | apply tyeq_decode; eapply tmeq_lower; [exact Hq | exact HU | eapply eq_conv; [exact Ee | apply HA]]]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti; [exact R | exact Hn]|]. destruct Hc as [P0 [X0]].
      destruct (Hrec_anti _ _ _ _ X0 _ Hty) as [P1 [X1 _]]. exists P1; constructor; exact X1.
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti; [exact R | exact Hn]|]. split; [exact Hn|]. destruct Hc as [P0 [X0]].
      destruct (Hrec_anti _ _ _ _ X0 _ Hty) as [P1 [X1 E1]].
      exists P1. splits; [constructor; exact X1 | exists P0; constructor; exact X0 |].
      exact (proj1 (Hrec_conv _ _ _ _ X0 _ _ X1 E1)).
  Qed.

  Lemma anti_ne G A k N : AntiProp G A k (nePack G A k N).
  Proof.
    start. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [n [Rn Nn]].
      exists n. split; [eapply redTm_trans; eassumption | exact Nn].
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [n [Rn Nn]].
      exists n, n. splits; [eapply redTm_trans; eassumption | exact Rn | exact Nn | exact Nn].
  Qed.

  Lemma anti_unit G A k : AntiProp G A k (unitPack G A k).
  Proof.
    start. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. eapply wnf_anti; [exact Htu | apply Hr, Hk].
    - splits; try assumption. intros Hk. split; [eapply wnf_anti; [exact Htu | apply Hr, Hk] | apply Hr, Hk].
  Qed.


  Lemma anti_fun G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC irr peq :
    (forall f f' a, reds phe f f' -> reds phe (elim f a) (elim f' a)) ->
    (forall D r w a h, LR l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, AntiProp D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    AntiProp G A k (mkPack peq (funTm G A k PF PG elim Cod kC irr) (funTmEq G A k PF PG elim Cod kC irr)).
  Proof.
    intros He XG IG. start.
    destruct (funTm_anti l rec Hrec_refl Hrec_conv G A k PF PG elim Cod kC He XG IG irr t u Htu Hu) as [Ft Fe].
    split; [exact Ft|]. split; [exact Ft|]. split; [exact Hu|]. split; [exact Ee | exact Fe].
  Qed.

  Lemma anti_sig G A k kA kB F Gc PF PG peq :
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), AntiProp D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), AntiProp D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    AntiProp G A k (mkPack peq (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
  Proof.
    intros XF IF XG IG HGeq. start. destruct Hu as [_ Hr].
    assert (Hs : rel k -> forall D r w, projOk G A k PF Gc kB kA F D r w ->
              exists ht : pTm (PF D r w) (tfst kA kB (ren r t)),
                pTm (PG D r w _ ht) (tsnd kA kB (ren r t)) /\
                pTmEq (PF D r w) (tfst kA kB (ren r t)) (tfst kA kB (ren r u)) /\
                forall h : pTm (PF D r w) (tfst kA kB (ren r t)),
                  pTmEq (PG D r w _ h) (tsnd kA kB (ren r t)) (tsnd kA kB (ren r u))).
    { intros Hk D0 r0 w0 Ho. pose proof Ho as (O1 & O2 & O3 & O4).
      destruct (Hr Hk) as [_ Hc]. destruct (Hc D0 r0 w0 Ho) as [hu Hsu].
      assert (Rf : redTm D0 (tfst kA kB (ren r0 t)) (tfst kA kB (ren r0 u)) (ren r0 F) kA).
      { repeat split; [apply reds_fst, ren_reds, R | apply O1; eapply ren_typ; [exact Ht | exact w0]
                      | apply O1; eapply ren_typ; [exact Hu' | exact w0] | apply O2; eapply ren_tmeq; [exact Ee | exact w0]]. }
      destruct (IF D0 r0 w0 _ _ Rf hu) as [ht Eft].
      pose proof (LR_props l rec Hrec_refl Hrec_conv _ _ _ _ (XF D0 r0 w0)) as (SF & TF & _).
      pose proof (HGeq D0 r0 w0 _ _ hu ht (SF _ _ Eft)) as Eq.
      pose proof (proj2 ((proj2 (proj2 (LR_props l rec Hrec_refl Hrec_conv _ _ _ _ (XG D0 r0 w0 _ hu)))) _ _ (XG D0 r0 w0 _ ht) Eq)) as CG.
      assert (Rs : redTm D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
      { repeat split.
        - apply reds_snd, ren_reds, R.
        - apply O3; [eapply ren_typ; [exact Ht | exact w0] | exact ht].
        - eapply ty_conv; [apply O3; [eapply ren_typ; [exact Hu' | exact w0] | exact hu]|].
          eapply LR_pEq; [exact (XG D0 r0 w0 _ hu) | exact Eq].
        - apply O4; [eapply ren_tmeq; [exact Ee | exact w0] | exact ht]. }
      destruct (IG D0 r0 w0 _ ht _ _ Rs (proj1 (proj1 (proj2 CG) _) Hsu)) as [Hst Est].
      exists ht. split; [exact Hst|]. split; [exact Eft|]. intros h.
      destruct (LR_irrel _ _ _ _ _ _ (XG D0 r0 w0 _ ht) _ (XG D0 r0 w0 _ h)) as (_ & _ & E3).
      apply E3. exact Est. }
    assert (St : sigTm G A k PF PG Gc kB kA F t).
    { split; [exact Ht|]. intros Hk. split; [eapply wnf_anti; [exact Htu | apply (Hr Hk)]|].
      intros D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [H1 _]]. exists ht; exact H1. }
    split; [exact St|]. split; [exact St|]. split; [split; assumption|]. split; [exact Ee|].
    intros Hk D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [_ [E1 E2]]]. split; [exact E1 | exact E2].
  Qed.

  Lemma anti_ex G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) kA kB peq :
    (forall D r w a h t, pTm (PG D r w a h) t -> pTmEq (PG D r w a h) t t) ->
    AntiProp G A k (mkPack peq (exTm G A k PF PG kA kB) (exTmEq G A k PF PG kA kB)).
  Proof.
    intros RG. start. unfold exTm, exTmEq in *. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans; eassumption | exact Hc].
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits; [eapply redTm_trans; eassumption | exact Rw |].
      destruct Hc as [(a & v & -> & W) | Hn].
      + left. exists a, v, a, v. splits; [reflexivity | reflexivity |].
        intros D r w0. destruct (W D r w0) as [h Hs]. exists h, h. splits; [exact Hs | exact Hs | apply RG; exact Hs].
      + right. split; assumption.
  Qed.

  Lemma anti_sum G A k k0 A1 A2 P1 P2 :
    LR l rec G A1 k0 P1 -> AntiProp G A1 k0 P1 -> LR l rec G A2 k0 P2 -> AntiProp G A2 k0 P2 ->
    AntiProp G A k (sumPack G A k P1 k0 P2 A1 A2).
  Proof.
    intros X1 I1 X2 I2. start. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans; eassumption | exact Hc].
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits; [eapply redTm_trans; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | [(b & -> & Hb) | Hn]].
      + left. exists a, a. splits; [reflexivity | reflexivity | eapply LR_tmrefl; eassumption].
      + right; left. exists b, b. splits; [reflexivity | reflexivity | eapply LR_tmrefl; eassumption].
      + right; right. split; assumption.
  Qed.

  Lemma anti_id G A k kA A0 a b PA : LR l rec G A0 kA PA -> AntiProp G A k (idPack G A k PA kA A0 a b).
  Proof.
    intros X. start. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans; eassumption | exact Hc].
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits; [eapply redTm_trans; eassumption | exact Rw |].
      destruct Hc as [(x & -> & Hx & Hax & Hbx) | Hn].
      + left. exists x, x. splits; try reflexivity; try assumption. eapply LR_tmrefl; eassumption.
      + right. split; assumption.
  Qed.

  Lemma anti_open G A k P k0 A0 PA : notP k -> kle k0 k -> redTy G A (topen P k0 A0) k -> haspred G Pe ->
    LR l rec G A0 k0 PA -> AntiProp G A0 k0 PA -> AntiProp G A k (openPack G A k PA k0 P A0).
  Proof.
    intros _ Hkk HA Hp X IA. start. destruct Hu as [_ Hr].
    assert (Hun : redTm G (tunbox P t) (tunbox P u) A0 k0).
    { pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) as HA0.
      pose proof (kle_kleq0 _ _ Hkk) as Hq.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      repeat split; [apply reds_unbox, R | | |].
      - apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Ht | apply HA]]
                        | destruct P; [apply hp_erase|]; exact Hp | exact HA0].
      - apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hu' | apply HA]]
                        | destruct P; [apply hp_erase|]; exact Hp | exact HA0].
      - apply cong_unbox; [eapply tmeq_lower; [exact Hq | exact HO | eapply eq_conv; [exact Ee | apply HA]]
                          | destruct P; [apply hp_erase|]; exact Hp | exact HA0]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti; eassumption|]. exact (proj1 (IA _ _ Hun Hc)).
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti; eassumption|]. split; [exact Hw|].
      exact (proj2 (IA _ _ Hun Hc)).
  Qed.

  Lemma anti_flat G A k k0 A0 PA : LR l rec (elock Mflat :: G) A0 k0 PA -> AntiProp G A k (flatPack G A k PA k0 A0).
  Proof.
    intros X. start. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans; eassumption | exact Hc].
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits; [eapply redTm_trans; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | Hn].
      + left. exists a, a. splits; [reflexivity | reflexivity | eapply LR_tmrefl; eassumption].
      + right. split; assumption.
  Qed.

  Lemma reds_sel ph a a' : reds ph a a' -> reds ph (tsel a) (tsel a').
  Proof. induction 1; [constructor | econstructor; [apply r_sel; eassumption | assumption]]. Qed.

  Lemma anti_sharp G A k k0 A0 PA : notP k -> kle k0 k -> redTy G A (tsharp k0 A0) k -> haspred G Pe ->
    LR l rec G A0 k0 PA -> AntiProp G A0 k0 PA -> AntiProp G A k (sharpPack G A k PA k0 A0).
  Proof.
    intros _ Hkk HA Hp X IA. start. destruct Hu as [_ Hr].
    pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) as HA0.
    assert (Hun : redTm G (tsel t) (tsel u) A0 k0).
    { repeat split; [apply reds_sel, R | eapply sel_typ_e; eassumption | eapply sel_typ_e; eassumption
                    | eapply sel_tmeq_e; eassumption]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti; eassumption|]. exact (proj1 (IA _ _ Hun Hc)).
    - splits; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti; eassumption|]. split; [exact Hw|].
      exact (proj2 (IA _ _ Hun Hc)).
  Qed.

  Theorem LR_antired G A k P : LR l rec G A k P -> AntiProp G A k P.
  Proof.
    induction 1.
    - start. unfold irrTm, irrTmEq. split; [exact Ht | splits; assumption].
    - eapply anti_U; eassumption.
    - apply anti_ne.
    - apply anti_unit.
    - eapply anti_fun; [intros; apply reds_app; assumption | eassumption | eassumption].
    - eapply anti_fun; [intros; apply reds_inst; assumption | eassumption | eassumption].
    - apply anti_ex. intros.
      match goal with X : forall D r w a h, LR _ _ _ _ _ (?PG D r w a h) |- _ =>
        eapply LR_tmrefl; [exact Hrec_refl | apply X | assumption] end.
    - eapply anti_sig; eassumption.
    - eapply anti_sum; eassumption.
    - eapply anti_id; eassumption.
    - eapply anti_open; eassumption.
    - start. unfold irrTm, irrTmEq. split; [exact Ht | splits; assumption].
    - eapply anti_flat; eassumption.
    - eapply anti_sharp; eassumption.
    - intros t u Htu Hu. match goal with IH : AntiProp _ _ _ _ |- _ => destruct (IH t u Htu (PE_tm2 _ _ _ E Hu)) as [H1 H2] end.
      split; [exact (PE_tm1 _ _ _ E H1) | exact (PE_tmeq1 _ _ _ _ E H2)].
  Qed.
End Anti.

(** ** At every level *)

Lemma LRl_antired_ty l G A k P : LRl l G A k P -> forall A', redTy G A' A k ->
  exists P', LRl l G A' k P' /\ pEq P A'.
Proof.
  destruct l; cbn; apply LR_antired_ty; [intros; contradiction | apply LRl_tyrefl].
Qed.

Lemma LRl_conv_hyp l : forall G X k P, LRl l G X k P -> forall Y P', LRl l G Y k P' -> pEq P Y ->
  pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
Proof.
  intros G X k P H Y P' H' E. destruct (LRl_props l _ _ _ _ H) as (_ & _ & C).
  destruct (C _ _ H' E) as [S [E1 _]]. split; [exact S | exact E1].
Qed.

Theorem LRl_antired l G A k P : LRl l G A k P -> AntiProp G A k P.
Proof.
  destruct l; cbn; apply LR_antired.
  - intros; contradiction.
  - intros; contradiction.
  - intros; contradiction.
  - apply LRl_tyrefl.
  - apply LRl_conv_hyp.
  - apply LRl_antired_ty.
Qed.
