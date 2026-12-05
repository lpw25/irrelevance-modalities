(** * Anti-reduction for the layer-e relation.

    Reducibility is closed under typed weak-head expansion, for types and
    for terms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReRefl NLReConv NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLReAnti.

Section Generic.
Context {ph : phase} {fi : Prop}.
Local Notation LR := (LRg ph fi).
Local Notation LR0 := (LRg0 ph fi).
Local Notation LRl := (LRgl ph fi).
Local Notation LRprop := (LRgprop ph fi).
Local Notation LRU := (LRgU ph fi).
Local Notation LRne := (LRgne ph fi).
Local Notation LRunit := (LRgunit ph fi).
Local Notation LRpi := (LRgpi ph fi).
Local Notation LRfall := (LRgfall ph fi).
Local Notation LRsig := (LRgsig ph fi).
Local Notation LRsum := (LRgsum ph fi).
Local Notation LRid := (LRgid ph fi).
Local Notation LRopen := (LRgopen ph fi).
Local Notation LRclosed := (LRgclosed ph fi).
Local Notation LRext := (LRgext ph fi).
Local Notation LRconv := (LRgconv ph fi).
Local Notation LR0prop := (LRg0prop ph fi).
Local Notation LR0U := (LRg0U ph fi).
Local Notation LR0ne := (LRg0ne ph fi).
Local Notation LR0unit := (LRg0unit ph fi).
Local Notation LR0pi := (LRg0pi ph fi).
Local Notation LR0fall := (LRg0fall ph fi).
Local Notation LR0sig := (LRg0sig ph fi).
Local Notation LR0sum := (LRg0sum ph fi).
Local Notation LR0id := (LRg0id ph fi).
Local Notation LR0open := (LRg0open ph fi).
Local Notation LR0closed := (LRg0closed ph fi).
Local Notation LR0ext := (LRg0ext ph fi).
Local Notation funTm := (funTmg ph).
Local Notation funTmEq := (funTmEqg ph).
Local Notation sigTm := (sigTmg ph).
Local Notation sigTmEq := (sigTmEqg ph).
Local Notation nePack := (nePackg ph).
Local Notation uPack := (uPackg ph).
Local Notation unitPack := (unitPackg ph).
Local Notation idPack := (idPackg ph).
Local Notation openPack := (openPackg ph).
Local Notation closedPack := (closedPackg ph).
Local Notation extPack := (extPackg ph).
Local Notation sumPack := (sumPackg ph).
Local Notation redTm := (redTmg ph).
Local Notation wnf := (wnfg ph).
Local Notation hasnf := (hasnfg ph).
Local Notation rel := notP.


Ltac destr_g := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits_g := repeat match goal with |- _ /\ _ => split end.

Lemma redTm_trans_g G t u v A k : redTm G t u A k -> redTm G u v A k -> redTm G t v A k.
Proof.
  intros (H1 & H2 & H3 & H4) (H1' & H2' & H3' & H4').
  repeat split; [eapply reds_trans; eassumption | assumption | assumption | eapply Typing.eq_trans; eassumption].
Qed.

Lemma reds_outS_g P b x x' : holds ph P = false -> reds ph x x' -> reds ph (toutS P b x) (toutS P b x').
Proof. intros Hp; induction 1; [constructor | econstructor; [apply r_outS; eassumption | assumption]]. Qed.

Lemma wnf_anti_g G t u A k : redTm G t u A k -> wnf G u A k -> wnf G t A k.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply redTm_trans_g; eassumption | exact Hn]. Qed.

Lemma hasnf_anti_g t u : reds ph t u -> hasnf u -> hasnf t.
Proof. intros H [w [Hw Hn]]. exists w. split; [eapply reds_trans; eassumption | exact Hn]. Qed.

(** ** Reducibly equal terms are reducible *)

Section TmEqTm.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Theorem LR_pTmEq_pTm_g G A k P : LR l rec G A k P -> forall t u, pTmEq P t u -> pTm P t /\ pTm P u.
  Proof.
    induction 1; intros t u Htu; cbn in *; unfold irrTm, irrTmEq, funTmEqg, sigTmEqg in *; destr_g;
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
      all: first [ eexists; split; [exact R1|]; left; exists x; splits_g; [reflexivity | assumption ..]
                 | eexists; split; [exact R2|]; left; exists y; splits_g; [reflexivity | assumption ..]
                 | eexists; split; [exact R1|]; right; assumption
                 | eexists; split; [exact R2|]; right; assumption ].
    (* open *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hw1 & Hw2 & Hu) end;
        (split; [assumption|]); intros Eh;
        match goal with IH : forall t u, pTmEq _ t u -> _ |- _ => destruct (IH _ _ (Hu Eh)); assumption end.
    (* closed *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (w1 & w2 & R1 & R2 & Hc) end;
        destruct Hc as [(a1 & a2 & -> & -> & Ha) | (N1 & N2)].
      all: try (match goal with IH : forall t u, pTmEq _ t u -> _ /\ _ |- _ => destruct (IH _ _ Ha) as [Hx Hy] end).
      all: first [ eexists; split; [exact R1 | left; eexists; split; [reflexivity | eassumption]]
                 | eexists; split; [exact R2 | left; eexists; split; [reflexivity | eassumption]]
                 | eexists; split; [exact R1 | right; assumption]
                 | eexists; split; [exact R2 | right; assumption] ].
    (* ext *)
    - split; split; try assumption; intros Hk;
        match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hw1 & Hw2 & Hu) end;
        (split; [assumption|]); intros Eh D0 r0 w0 b' Hb' Hbb;
        match goal with IH : forall D r w t u, pTmEq _ t u -> _ |- _ =>
          destruct (IH D0 r0 w0 _ _ (Hu Eh D0 r0 w0 b' Hb' Hbb)); assumption end.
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

  Theorem LR_antired_ty_g G A k P : LR l rec G A k P -> forall A', redTy G A' A k ->
    exists P', LR l rec G A' k P' /\ pEq P A'.
  Proof.
    induction 1; intros A' HA'; pose proof HA' as (_ & HiA' & _ & HeA');
      pose proof (tyeq_sym _ _ _ _ HeA') as HeAA'.
    - exists (propPack G A' kP). split; [apply LRprop; assumption | cbn; split; assumption].
    - exists (uPack G A' k rec k'). split; [apply LRU; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption | eapply redTy_trans; eassumption].
    - exists (nePack G A' k N). split; [apply LRne; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists N. splits_g; [eapply redTy_trans; eassumption | assumption |].
      apply tyeq_refl. apply r.
    - exists (unitPack G A' k). split; [apply LRunit; try assumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption | eapply redTy_trans; eassumption].
    - eexists. split; [eapply LRpi; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits_g; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl_g; apply l0.
      + intros. eapply LR_tyrefl_g; apply l1.
    - eexists. split; [eapply LRfall; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits_g; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl_g; apply l0.
      + intros. eapply LR_tyrefl_g; apply l1.
    - eexists. split; [eapply LRsig; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. exists F, Gc. splits_g; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl_g; apply l0.
      + intros. eapply LR_tyrefl_g; apply l1.
    - eexists. split; [eapply (LRsum _ _ _ _ _ k0 A1 A2 P1 P2); try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. do 2 eexists. splits_g; [eapply redTy_trans; eassumption | |];
        eapply LR_tyrefl_g; eassumption.
    - eexists. split; [eapply (LRid _ _ _ _ _ kA A0 a b PA); try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. do 3 eexists. splits_g; [eapply redTy_trans; eassumption | | |].
      + eapply LR_tyrefl_g; eassumption.
      + apply eq_refl'; assumption.
      + apply eq_refl'; assumption.
    - eexists. split; [eapply LRopen; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits_g; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl_g; eassumption.
    - eexists. split; [eapply LRclosed; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. eexists. splits_g; [eapply redTy_trans; eassumption |]. eapply LR_tyrefl_g; eassumption.
    - eexists. split; [eapply LRext; try eassumption; eapply redTy_trans; eassumption|].
      cbn. split; [assumption|]. do 2 eexists. splits_g; [eapply redTy_trans; eassumption | |].
      + intros. eapply LR_tyrefl_g; apply X.
      + apply eq_refl'; assumption.
    - match goal with IH : forall A', redTy _ A' _ _ -> exists P', _ |- _ => destruct (IH A' HA') as [P' [X' E']] end.
      exists P'. split; [exact X' | exact (PE_eq1 _ _ _ E E')].
  Qed.
End AntiTy.

(** ** Terms *)

Definition AntiProp_g G A k P : Prop :=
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
  Hypothesis Helim : forall f f' a, reds ph f f' -> reds ph (elim f a) (elim f' a).
  Hypothesis XG : forall D r w a h, LR l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis IG : forall D r w a h, AntiProp_g D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_anti_g irr t u : redTm G t u A k -> funTm G A k PF PG elim Cod kC irr u ->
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
    split; [eapply wnf_anti_g; eassumption|]. split.
    - intros D r w a h Ho. apply (Hstep Hk D r w a h Ho).
    - intros D r w a b h hb Hab Ho Ho2.
      pose proof (LR_props_g l rec Hrec_refl Hrec_conv _ _ _ _ (XG D r w a h)) as (S & T & _).
      destruct (Hstep Hk D r w a h Ho) as [_ E1].
      pose proof (H2 D r w a b h hb Hab Ho Ho2) as E2.
      destruct (Ho2 (ren r t)) as [Htb Etab]; [eapply ren_typ; eassumption|].
      destruct (Ho2 (ren r u)) as [Hub Euab]; [eapply ren_typ; [exact Hu | exact w]|].
      assert (E3 : pTmEq (PG D r w a h) (elim (ren r t) b) (elim (ren r u) b)).
      { apply (IG D r w a h).
        - repeat split; [apply Helim, ren_reds, R | exact Htb | exact Hub |].
          eapply Typing.eq_trans; [apply Typing.eq_sym; exact Etab|].
          eapply Typing.eq_trans; [apply (proj2 Ho); eapply ren_tmeq; eassumption | exact Euab].
        - exact (proj2 (LR_pTmEq_pTm_g _ _ _ _ _ _ (XG D r w a h) _ _ E2)). }
      eapply T; [exact E1|]. eapply T; [exact E2|]. apply S; exact E3.
  Qed.
End FunAnti.

Section Anti.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
  Hypothesis Hrec_pack : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k ->
    exists P, rec G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

  Ltac start_g := intros ?t ?u ?Htu ?Hu; pose proof Htu as (?R & ?Ht & ?Hu' & ?Ee); cbn in *.

  Lemma anti_U_g G A k k' : kle (usort k') k -> redTy G A (tsort k') k -> rank k' < l -> wf G -> haspred G Pe ->
    AntiProp_g G A k (uPack G A k rec k').
  Proof.
    intros Hkk HA Hl Hw Hp. start_g. destruct Hu as [_ Hr].
    pose proof (kle_kleq0 _ _ Hkk) as Hq. pose proof (isty_usort _ k' Hw) as HU.
    assert (Hty : isty G t k' /\ isty G u k' /\ tyeq G t u k').
    { splits_g; [apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Ht | apply HA]]
                | apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hu' | apply HA]]
                | apply tyeq_decode; eapply tmeq_lower; [exact Hq | exact HU | eapply eq_conv; [exact Ee | apply HA]]]. }
    destruct Hty as (It & Iu & Etu).
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti_g; [exact R | exact Hn]|].
      destruct (Hrec_pack _ _ _ Hl Hw Hp It) as [P1 [X1 _]]. exists P1; constructor; exact X1.
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [Hn Hc].
      split; [eapply hasnf_anti_g; [exact R | exact Hn]|]. split; [exact Hn|].
      destruct (Hrec_pack _ _ _ Hl Hw Hp It) as [P1 [X1 E1]]. destruct (Hrec_pack _ _ _ Hl Hw Hp Iu) as [P0 [X0 _]].
      exists P1. splits_g; [constructor; exact X1 | exists P0; constructor; exact X0 | apply E1; assumption].
  Qed.

  Lemma anti_ne_g G A k N : AntiProp_g G A k (nePack G A k N).
  Proof.
    start_g. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [n [Rn Nn]].
      exists n. split; [eapply redTm_trans_g; eassumption | exact Nn].
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [n [Rn Nn]].
      exists n, n. splits_g; [eapply redTm_trans_g; eassumption | exact Rn | exact Nn | exact Nn].
  Qed.

  Lemma anti_unit_g G A k : AntiProp_g G A k (unitPack G A k).
  Proof.
    start_g. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. eapply wnf_anti_g; [exact Htu | apply Hr, Hk].
    - splits_g; try assumption. intros Hk. split; [eapply wnf_anti_g; [exact Htu | apply Hr, Hk] | apply Hr, Hk].
  Qed.


  Lemma anti_fun_g G A k (PF : forall D r, wren D r G -> Pack)
      (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack) elim Cod kC irr peq :
    (forall f f' a, reds ph f f' -> reds ph (elim f a) (elim f' a)) ->
    (forall D r w a h, LR l rec D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    (forall D r w a h, AntiProp_g D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h)) ->
    AntiProp_g G A k (mkPack peq (funTm G A k PF PG elim Cod kC irr) (funTmEq G A k PF PG elim Cod kC irr)).
  Proof.
    intros He XG IG. start_g.
    destruct (funTm_anti_g l rec Hrec_refl Hrec_conv G A k PF PG elim Cod kC He XG IG irr t u Htu Hu) as [Ft Fe].
    split; [exact Ft|]. split; [exact Ft|]. split; [exact Hu|]. split; [exact Ee | exact Fe].
  Qed.

  Lemma anti_sig_g G A k kA kB F Gc PF PG peq :
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), AntiProp_g D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), AntiProp_g D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    AntiProp_g G A k (mkPack peq (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
  Proof.
    intros XF IF XG IG HGeq. start_g. destruct Hu as [_ Hr].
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
      pose proof (LR_props_g l rec Hrec_refl Hrec_conv _ _ _ _ (XF D0 r0 w0)) as (SF & TF & _).
      pose proof (HGeq D0 r0 w0 _ _ hu ht (SF _ _ Eft)) as Eq.
      pose proof (proj2 ((proj2 (proj2 (LR_props_g l rec Hrec_refl Hrec_conv _ _ _ _ (XG D0 r0 w0 _ hu)))) _ _ (XG D0 r0 w0 _ ht) Eq)) as CG.
      assert (Rs : redTm D0 (tsnd kA kB (ren r0 t)) (tsnd kA kB (ren r0 u)) (codT Gc r0 (tfst kA kB (ren r0 t))) kB).
      { repeat split.
        - apply reds_snd, ren_reds, R.
        - apply O3; [eapply ren_typ; [exact Ht | exact w0] | exact ht].
        - eapply ty_conv; [apply O3; [eapply ren_typ; [exact Hu' | exact w0] | exact hu]|].
          eapply LR_pEq_g; [exact (XG D0 r0 w0 _ hu) | exact Eq].
        - apply O4; [eapply ren_tmeq; [exact Ee | exact w0] | exact ht]. }
      destruct (IG D0 r0 w0 _ ht _ _ Rs (proj1 (proj1 (proj2 CG) _) Hsu)) as [Hst Est].
      exists ht. split; [exact Hst|]. split; [exact Eft|]. intros h.
      destruct (LR_irrel_g _ _ _ _ _ _ (XG D0 r0 w0 _ ht) _ (XG D0 r0 w0 _ h)) as (_ & _ & E3).
      apply E3. exact Est. }
    assert (St : sigTm G A k PF PG Gc kB kA F t).
    { split; [exact Ht|]. intros Hk. split; [eapply wnf_anti_g; [exact Htu | apply (Hr Hk)]|].
      intros D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [H1 _]]. exists ht; exact H1. }
    split; [exact St|]. split; [exact St|]. split; [split; assumption|]. split; [exact Ee|].
    intros Hk D0 r0 w0 Ho. destruct (Hs Hk D0 r0 w0 Ho) as [ht [_ [E1 E2]]]. split; [exact E1 | exact E2].
  Qed.

  Lemma anti_sum_g G A k k0 A1 A2 P1 P2 :
    LR l rec G A1 k0 P1 -> AntiProp_g G A1 k0 P1 -> LR l rec G A2 k0 P2 -> AntiProp_g G A2 k0 P2 ->
    AntiProp_g G A k (sumPack G A k P1 k0 P2 A1 A2).
  Proof.
    intros X1 I1 X2 I2. start_g. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans_g; eassumption | exact Hc].
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits_g; [eapply redTm_trans_g; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | [(b & -> & Hb) | Hn]].
      + left. exists a, a. splits_g; [reflexivity | reflexivity | eapply LR_tmrefl_g; eassumption].
      + right; left. exists b, b. splits_g; [reflexivity | reflexivity | eapply LR_tmrefl_g; eassumption].
      + right; right. split; assumption.
  Qed.

  Lemma anti_id_g G A k kA A0 a b PA : LR l rec G A0 kA PA -> AntiProp_g G A k (idPack G A k PA kA A0 a b).
  Proof.
    intros X. start_g. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans_g; eassumption | exact Hc].
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits_g; [eapply redTm_trans_g; eassumption | exact Rw |].
      destruct Hc as [(x & -> & Hx & Hax & Hbx) | Hn].
      + left. exists x, x. splits_g; try reflexivity; try assumption. eapply LR_tmrefl_g; eassumption.
      + right. split; assumption.
  Qed.

  Lemma anti_open_g G A k P k0 A0 PA : notP k -> kle k0 k -> redTy G A (topen P k0 A0) k -> haspred G Pe ->
    LR l rec G A0 k0 PA -> AntiProp_g G A0 k0 PA -> AntiProp_g G A k (openPack G A k PA k0 P A0).
  Proof.
    intros _ Hkk HA Hp X IA. start_g. destruct Hu as [_ Hr].
    assert (Hun : redTm G (tunbox P t) (tunbox P u) A0 k0).
    { pose proof (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) as HA0.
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
      split; [eapply wnf_anti_g; eassumption|]. intros Eh. exact (proj1 (IA _ _ Hun (Hc Eh))).
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti_g; eassumption|]. split; [exact Hw|].
      intros Eh. exact (proj2 (IA _ _ Hun (Hc Eh))).
  Qed.

  Lemma anti_closed_g G A k P k0 A0 PA : LR l rec G A0 k0 PA ->
    AntiProp_g G A k (closedPack G A k PA k0 P A0).
  Proof.
    intros X. start_g. destruct Hu as [_ Hr]. split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w. split; [eapply redTm_trans_g; eassumption | exact Hc].
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [w [Rw Hc]].
      exists w, w. splits_g; [eapply redTm_trans_g; eassumption | exact Rw |].
      destruct Hc as [(a & -> & Ha) | Hn].
      + left. exists a, a. splits_g; [reflexivity | reflexivity | eapply LR_tmrefl_g; eassumption].
      + right. split; assumption.
  Qed.

  Lemma anti_ext_g G A k P k0 A0 b PF : kle (kpred P (lvl k0)) k -> redTy G A (text P k0 A0 b) k -> haspred G Pe ->
    isty G A0 k0 -> (forall D r w, AntiProp_g D (ren r A0) k0 (PF D r w)) ->
    AntiProp_g G A k (extPack G A k PF k0 P A0 b).
  Proof.
    intros Hkk HA Hp Hi IA. start_g. destruct Hu as [_ Hr].
    assert (Hout : forall D r (w : wren D r G) b', holds ph P = false ->
      typ D b' (ren r A0) k0 -> tmeq D (ren r b) b' (ren r A0) k0 ->
      redTm D (toutS P b' (ren r t)) (toutS P b' (ren r u)) (ren r A0) k0).
    { intros D r w b' HP Hb' Hbb.
      pose proof (wren_haspred _ _ _ Pe w Hp) as hD. pose proof (ren_isty _ _ _ _ _ Hi w) as iD.
      assert (EA : tyeq D (ren r A) (text P k0 (ren r A0) b') k).
      { eapply outS_ty_g; [exact hD | exact Hkk | | exact iD | exact Hb' | exact Hbb].
        pose proof (ren_tyeq _ _ _ _ _ _ (proj2 (proj2 (proj2 HA))) w) as E. exact E. }
      pose proof (ext_isty_g _ P _ _ _ hD iD Hb') as iX. pose proof (kle_kleq0 _ _ Hkk) as Hq.
      refine (conj _ (conj _ (conj _ _))).
      - apply reds_outS_g; [exact HP | apply ren_reds; exact R].
      - eapply ty_outS; [eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [eapply ren_typ; [exact Ht | exact w] | exact EA]]
                        | apply ty_wkr; exact Hb' | exact iD].
      - eapply ty_outS; [eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [eapply ren_typ; [exact Hu' | exact w] | exact EA]]
                        | apply ty_wkr; exact Hb' | exact iD].
      - eapply cong_outS; [eapply tmeq_lower; [exact Hq | exact iX | eapply eq_conv; [eapply ren_tmeq; [exact Ee | exact w] | exact EA]]
                          | apply eq_refl', ty_wkr; exact Hb' | exact iD]. }
    split.
    - split; [exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti_g; eassumption|]. intros HP D r w b' Hb' Hbb.
      exact (proj1 (IA D r w _ _ (Hout D r w b' HP Hb' Hbb) (Hc HP D r w b' Hb' Hbb))).
    - splits_g; try assumption. intros Hk. destruct (Hr Hk) as [Hw Hc].
      split; [eapply wnf_anti_g; eassumption|]. split; [exact Hw|]. intros HP D r w b' Hb' Hbb.
      exact (proj2 (IA D r w _ _ (Hout D r w b' HP Hb' Hbb) (Hc HP D r w b' Hb' Hbb))).
  Qed.

  Theorem LR_antired_g G A k P : LR l rec G A k P -> AntiProp_g G A k P.
  Proof.
    induction 1.
    - start_g. unfold irrTm, irrTmEq. split; [exact Ht | splits_g; assumption].
    - eapply anti_U_g; eassumption.
    - apply anti_ne_g.
    - apply anti_unit_g.
    - eapply anti_fun_g; [intros; apply reds_app; assumption | eassumption | eassumption].
    - eapply anti_fun_g; [intros; apply reds_inst; assumption | eassumption | eassumption].
    - eapply anti_sig_g; eassumption.
    - eapply anti_sum_g; eassumption.
    - eapply anti_id_g; eassumption.
    - eapply anti_open_g; eassumption.
    - eapply anti_closed_g; eassumption.
    - eapply anti_ext_g; eassumption.
    - intros t u Htu Hu. match goal with IH : AntiProp_g _ _ _ _ |- _ => destruct (IH t u Htu (PE_tm2 _ _ _ E Hu)) as [H1 H2] end.
      split; [exact (PE_tm1 _ _ _ E H1) | exact (PE_tmeq1 _ _ _ _ E H2)].
  Qed.
End Anti.

(** ** At every level

    Packability: every well-typed type at a [¶ₑ]-context has a pack, which
    accepts every equal type. It is proved from layer e. *)

Definition Packable_g (l : nat) : Prop :=
  forall G X k, rank k <= l -> wf G -> haspred G Pe -> isty G X k ->
  exists P, LRl l G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

Section Levels.
Hypothesis Hpack : forall l, Packable_g l.

Lemma LRl_antired_ty_g l G A k P : LRl l G A k P -> forall A', redTy G A' A k ->
  exists P', LRl l G A' k P' /\ pEq P A'.
Proof.
  destruct l; cbn; apply LR_antired_ty_g; intros; first [contradiction | eapply LRl_tyrefl_g; eassumption].
Qed.

Lemma LRl_conv_hyp_g l : forall G X k P, LRl l G X k P -> forall Y P', LRl l G Y k P' -> pEq P Y ->
  pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
Proof.
  intros G X k P H Y P' H' E. destruct (LRl_props_g l _ _ _ _ H) as (_ & _ & C).
  destruct (C _ _ H' E) as [S [E1 _]]. split; [exact S | exact E1].
Qed.

Theorem LRl_antired_g l G A k P : LRl l G A k P -> AntiProp_g G A k P.
Proof.
  destruct l; cbn; apply LR_antired_g; intros;
    first [ contradiction | lia | eapply LRl_tyrefl_g; eassumption | eapply LRl_conv_hyp_g; eassumption
          | eapply LRl_antired_ty_g; eassumption | eapply Hpack; [lia | eassumption ..] ].
Qed.
End Levels.

End Generic.
