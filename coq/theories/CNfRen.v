(** * Normal forms at phase c are invariant under conversion renamings.

    As for phase e: a conversion renaming sends variables to variables at
    convertible types, so with a conversion of the type this covers
    weakening, context conversion and type conversion at once. Type facts
    at [¶]-contexts come from layer e under [¶ₑ] (CTy). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NValid NFundMain NEInv NNfE NNfEDet NNfEAux NNfERen CTy CNf CNfDet CNfAux.

(** ** Auxiliary facts *)

Lemma wrenc_hpc D r G P : wrenc D r G -> haspred G P -> haspred D P.
Proof. intros w Hp. exact (proj1 (proj2 (proj2 w)) _ Hp). Qed.

Lemma wrenc_compc E D G s r : wrenc E s D -> wrenc D r G -> wrenc E (fun n => s (r n)) G.
Proof.
  intros w1 w2. pose proof w1 as (Hw & Hl & Hp & Hc). pose proof w2 as (Hw' & Hl' & Hp' & Hc').
  repeat split; [exact Hw | | intros P HP; exact (Hp _ (Hp' _ HP)) |].
  - intros n A k Hn. destruct (Hl' _ _ _ Hn) as [A' [HL HE]]. destruct (Hl _ _ _ HL) as [A'' [HL' HE']].
    exists A''. split; [exact HL'|]. eapply tyeq_trans; [exact HE'|].
    pose proof (renc_tyeq _ _ _ _ _ _ HE w1) as H. rewrite ren_ren in H. exact H.
  - intros n A k Hn. destruct (Hc' _ _ _ Hn) as [A' [HL HE]]. destruct (Hc _ _ _ HL) as [A'' [HL' HE']].
    exists A''. split; [exact HL'|]. eapply tyeq_trans; [exact HE'|].
    pose proof (renc_tyeq _ _ _ _ _ _ HE (wrenc_lock Mflat _ _ _ w1)) as H. rewrite ren_ren in H. exact H.
Qed.

(** Conversions: conversion renamings that are the identity, in both
    directions. They give context conversion; with a conversion of the type,
    type conversion. *)
Definition convc (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wrenc D r G /\ wrenc G r D /\ forall n, r n = n.

Lemma convc_ren D r G t : convc D r G -> ren r t = t.
Proof. intros (_ & _ & Hr). rewrite (ren_ext t r (fun n => n) Hr). apply ren_id. Qed.

Lemma convc_id G : wf G -> convc G (fun n => n) G.
Proof. intros Hw. split; [|split]; [exact (wrenc_id _ Hw) | exact (wrenc_id _ Hw) | reflexivity]. Qed.

Lemma convc_restr P G D r : convc D r G -> convc (erestr P :: D) r (erestr P :: G).
Proof. intros (w1 & w2 & Hr). split; [|split]; [exact (wrenc_restr _ _ _ _ w1) | exact (wrenc_restr _ _ _ _ w2) | exact Hr]. Qed.

Lemma convc_ext A A' k G D r : haspred G Pc -> convc D r G -> isty D A' k -> tyeq D A' (ren r A) k ->
  convc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros Hp (w1 & w2 & Hr) HA E. split; [|split].
  - exact (wrenc_ext _ _ _ _ _ _ w1 HA E).
  - pose proof (renc_tyeq _ _ _ _ _ _ E w2) as E'.
    rewrite (convc_ren _ _ _ A' (conj w1 (conj w2 Hr))), !(convc_ren _ _ _ _ (conj w1 (conj w2 Hr))) in E'.
    pose proof (c_tyeq_isty _ _ _ _ Hp E') as [_ HA0].
    apply (wrenc_ext _ _ _ _ _ _ w2 HA0).
    rewrite (convc_ren _ _ _ A' (conj w1 (conj w2 Hr))). apply tyeq_sym. exact E'.
  - intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.

Lemma convc_lock m G D r : convc D r G -> convc (elock m :: D) r (elock m :: G).
Proof. intros (w1 & w2 & Hr). split; [|split]; [exact (wrenc_lock m _ _ _ w1) | exact (wrenc_lock m _ _ _ w2) | exact Hr]. Qed.

Lemma convc_cext A A' k G D r : haspred G Pc -> convc D r G -> isty (elock Mflat :: D) A' k ->
  tyeq (elock Mflat :: D) A' (ren r A) k -> convc (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros Hp (w1 & w2 & Hr) HA E. pose proof (conj w1 (conj w2 Hr)) as cv. split; [|split].
  - exact (wrenc_cext _ _ _ _ _ _ w1 HA E).
  - pose proof (renc_tyeq _ _ _ _ _ _ E (wrenc_lock Mflat _ _ _ w2)) as E'.
    rewrite (convc_ren _ _ _ A' cv), !(convc_ren _ _ _ _ cv) in E'.
    pose proof (c_tyeq_isty _ _ _ _ (hp_lock Mflat _ _ Hp) E') as [_ HA0].
    apply (wrenc_cext _ _ _ _ _ _ w2 HA0).
    rewrite (convc_ren _ _ _ A' cv). apply tyeq_sym. exact E'.
  - intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.

Lemma redTmC_renc G t u A k D r : redTmC G t u A k -> wrenc D r G -> redTmC D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply renc_typ | eapply renc_typ | eapply renc_tmeq]; eassumption.
Qed.

Lemma redTmC_conv G t u A B k : redTmC G t u A k -> tyeq G A B k -> redTmC G t u B k.
Proof.
  intros (R & H1 & H2 & E) EB. split; [exact R|].
  split; [|split]; [eapply ty_conv | eapply ty_conv | eapply eq_conv]; eassumption.
Qed.

Lemma neDataC_ren r X : neDataC X -> neDataC (ren r X).
Proof.
  destruct 1; cbn; [apply neDataC_ne, ren_neutral; assumption | apply neDataC_sum | apply neDataC_id | apply neDataC_closed
                   | apply neDataC_flat | apply neDataC_exists].
Qed.

Lemma neDataC_inv D A A' X k : haspred D Pc -> wf D -> notP k -> neDataC X -> redTy D A X k -> tyeq D A A' k ->
  exists X', redTy D A' X' k /\ neDataC X'.
Proof.
  intros Hp Hw Hk HX R E. destruct HX as [N HN | k0 A1 A2 | kA A0 a b | k0 A0 | k0 A0 | kA k0 F B].
  - destruct (c_inv_ne _ _ _ _ Hp Hw Hk E _ R HN) as (N' & R' & HN' & _). exists N'. split; [exact R' | constructor; exact HN'].
  - destruct (c_inv_sum _ _ _ _ Hp Hw Hk E _ _ _ R) as (A1' & A2' & R' & _). exists (tsum k0 A1' A2').
    split; [exact R' | apply neDataC_sum].
  - destruct (c_inv_id _ _ _ _ Hp Hw Hk E _ _ _ _ R) as (A0' & a' & b' & R' & _). exists (tid kA A0' a' b').
    split; [exact R' | apply neDataC_id].
  - destruct (c_inv_closed _ _ _ _ Hp Hw Hk E _ _ _ R) as (A0' & R' & _). exists (tclosed Pe k0 A0').
    split; [exact R' | apply neDataC_closed].
  - destruct (c_inv_flat _ _ _ _ Hp Hw Hk E _ _ R) as (A0' & R' & _). exists (tflat k0 A0').
    split; [exact R' | apply neDataC_flat].
  - destruct (c_inv_exists _ _ _ _ Hp Hw Hk E _ _ _ _ R) as (F' & B' & R' & _). exists (texists kA k0 F' B').
    split; [exact R' | apply neDataC_exists].
Qed.

(** Moving [¶ₑ] under one binder. *)
Lemma wren_swap1 D F kF : isty (erestr Pe :: D) F kF ->
  wren (evar F kF :: erestr Pe :: D) (fun n => n) (erestr Pe :: evar F kF :: D).
Proof. intros HF. apply wren_swap. apply wf_var; [exact (isty_wf _ _ _ HF) | exact HF]. Qed.

Lemma e_swap_tmeq D F kF a b A k : isty D F kF -> tmeq (erestr Pe :: evar F kF :: D) a b A k ->
  tmeq (evar F kF :: erestr Pe :: D) a b A k.
Proof.
  intros HF H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_swap1 _ _ _ (e_isty _ _ _ HF))) as H'.
  rewrite !ren_id in H'. exact H'.
Qed.

Section Cong.
  Variable D : ctx.
  Hypotheses (Hp : haspred D Pc) (Hw : wf D).

  Lemma tyeq_pi_cong_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq D (tpi kA kB F B) (tpi kA kB F' B') (kpi kA kB).
  Proof.
    intros EF EB. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode. apply cong_pi; [exact (c_tyeq_code _ _ _ _ EF) |].
    apply e_swap_tmeq; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) | exact (c_tyeq_code _ _ _ _ EB)].
  Qed.

  Lemma tyeq_fall_cong_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: erestr Pe :: D) (wk B) (ren (upr S) B) kB ->
    tyeq (erestr Pc :: evar (wk F') kA :: evar F' kA :: erestr Pe :: D) (wk B') (ren (upr S) B') kB ->
    tyeq D (tfall kA kB F B) (tfall kA kB F' B') (kpi kA kB).
  Proof.
    intros EF EB C1 C2. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode.
    apply cong_fall; [exact (c_tyeq_code _ _ _ _ EF) | | apply tyeq_phase_sharp; exact C1 | apply tyeq_phase_sharp; exact C2].
    apply e_swap_tmeq; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) | exact (c_tyeq_code _ _ _ _ EB)].
  Qed.

  Lemma tyeq_exists_cong_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: erestr Pe :: D) (wk B) (ren (upr S) B) kB ->
    tyeq (erestr Pc :: evar (wk F') kA :: evar F' kA :: erestr Pe :: D) (wk B') (ren (upr S) B') kB ->
    tyeq D (texists kA kB F B) (texists kA kB F' B') (kpi kA kB).
  Proof.
    intros EF EB C1 C2. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode.
    apply cong_exists; [exact (c_tyeq_code _ _ _ _ EF) | | apply tyeq_phase_sharp; exact C1 | apply tyeq_phase_sharp; exact C2].
    apply e_swap_tmeq; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) | exact (c_tyeq_code _ _ _ _ EB)].
  Qed.

  Lemma tyeq_sig_cong_c kA kB F F' B B' : tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
    tyeq D (tsig kA kB F B) (tsig kA kB F' B') (ksig kA kB).
  Proof.
    intros EF EB. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode. apply cong_sig; [exact (c_tyeq_code _ _ _ _ EF) |].
    apply e_swap_tmeq; [exact (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) | exact (c_tyeq_code _ _ _ _ EB)].
  Qed.

  (** The body of [○_P] is compared under [¶ₑ]. *)
  Lemma tyeq_open_cong_c P k A A' : tyeq (erestr Pe :: D) A A' k -> tyeq D (topen P k A) (topen P k A') k.
  Proof.
    intros E. apply c_tyeq; [exact Hp | exact Hw |].
    exact (tyeq_open_cong _ _ _ _ _ (hp_here _ _) E).
  Qed.

  Lemma tyeq_closed_cong_c P k A A' : tyeq D A A' k ->
    tyeq D (tclosed P k A) (tclosed P k A') (kpred P (lvl k)).
  Proof.
    intros E. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode. apply cong_closed. exact (c_tyeq_code _ _ _ _ E).
  Qed.

  Lemma tyeq_flat_cong_c k A A' : tyeq (elock Mflat :: D) A A' k -> tyeq D (tflat k A) (tflat k A') k.
  Proof.
    intros E. apply c_tyeq; [exact Hp | exact Hw |].
    exact (tyeq_flat_cong _ _ _ _ (hp_here _ _) (tyeq_flat_e _ _ _ _ E)).
  Qed.

  Lemma tyeq_sharp_cong_c k A A' : tyeq D A A' k -> tyeq D (tsharp k A) (tsharp k A') k.
  Proof.
    intros E. apply c_tyeq; [exact Hp | exact Hw |]. apply tyeq_decode. apply cong_sharp. exact (c_tyeq_code _ _ _ _ E).
  Qed.
End Cong.

Ltac hpv := match goal with |- haspred ?G _ => tryif is_evar G then fail else (repeat apply hp_var; assumption) end.

Lemma isty_nfC_code G A k v : nfC G A (tsort k) (usort k) v -> isty G A k.
Proof. intros H. apply decode. exact (nfC_typ _ _ _ _ _ H). Qed.

(** ** The invariance theorem *)

Theorem nfC_renc :
  (forall G t A k v, nfC G t A k v -> haspred G Pc -> forall D r A', convc D r G -> tyeq D A' (ren r A) k ->
     nfC D (ren r t) A' k (ren r v)) /\
  (forall G w k' v, nfcC G w k' v -> haspred G Pc -> forall D r, convc D r G -> nfcC D (ren r w) k' (ren r v)) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G Pc -> forall D r, convc D r G ->
     exists T', nfneC D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn).
Proof.
  apply nfC_ind3.
  - (* irr *) intros G t A Ht Hp D r A' cv E. pose proof (proj1 cv) as wr. cbn [ren]. apply nfC_irr.
    eapply ty_conv; [eapply renc_typ; eassumption | apply tyeq_sym; exact E].
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    eapply nfC_code; [exact Hk | exact (c_inv_U _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ R') | |].
    + exact (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + exact (IHc Hp D r cv).
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_pi _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ _ R') as (F' & B' & RA & EF & Hpw).
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpD EF)) as HF'.
    cbn [ren]. eapply nfC_pi; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (convc_ext _ _ _ _ _ _ Hp cv HF' (tyeq_sym _ _ _ _ EF))
                  (tyeq_sym _ _ _ _ (body_eq _ _ _ _ _ _ _ Hpw HF' (tyeq_sym _ _ _ _ EF)))).
    cbn [ren upr] in IHb. rewrite ren_wk in IHb. exact IHb.
  - (* fall *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_fall _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ _ R') as (F' & B' & RA & EF & Hpw).
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpD EF)) as HF'.
    cbn [ren]. eapply nfC_fall; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (convc_ext _ _ _ _ _ _ Hp cv HF' (tyeq_sym _ _ _ _ EF))
                  (tyeq_sym _ _ _ _ (body_eq _ _ _ _ _ _ _ Hpw HF' (tyeq_sym _ _ _ _ EF)))).
    cbn [ren upr] in IHb. rewrite ren_wk in IHb. exact IHb.
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sig _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ _ R') as (F' & B' & RA & EF & Hpw).
    cbn [ren]. eapply nfC_sig; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA | |].
    + specialize (IH1 Hp D r F' cv (tyeq_sym _ _ _ _ EF)). cbn [ren] in IH1. exact IH1.
    + pose proof (renc_typ _ _ _ _ _ _ (nfC_typ _ _ _ _ _ H1) wr) as T1. cbn [ren] in T1.
      specialize (IH2 Hp D r (inst1 B' (tfst kA kB (ren r t))) cv).
      rewrite ren_inst1 in IH2. cbn [ren] in IH2. apply IH2. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw T1).
  - (* unit *) intros G t A k Hk Tt R Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'. cbn [ren].
    apply nfC_unit; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) |].
    exact (c_inv_unit _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) R').
  - (* inl *) intros G t A k k0 A1 A2 a va Hk R RT Ha IHa Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sum _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_inl; [exact Hk | exact RA | exact RT' | exact (IHa Hp D r A1' cv (tyeq_sym _ _ _ _ E1))].
  - (* inr *) intros G t A k k0 A1 A2 b vb Hk R RT Hb IHb Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sum _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_inr; [exact Hk | exact RA | exact RT' | exact (IHb Hp D r A2' cv (tyeq_sym _ _ _ _ E2))].
  - (* refl *) intros G t A k kA A0 a b x vx Hk R RT Hx IHx Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_id _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ _ R') as (A0' & a' & b' & RA & E0 & _).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_refl; [exact Hk | exact RA | exact RT' | exact (IHx Hp D r A0' cv (tyeq_sym _ _ _ _ E0))].
  - (* cbox *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_closed _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ R') as (A0' & RA & E0).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_cbox; [exact Hk | exact RA | exact RT' | exact (IHa Hp D r A0' cv (tyeq_sym _ _ _ _ E0))].
  - (* openc *) intros G t A k k0 A0 vu Hk HpG Tt R Hu IHu Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_open _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ R') as (A0' & RA & E0).
    cbn [ren]. eapply nfC_openc; [exact Hk | exact HpD | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E))
                                 | exact RA |].
    specialize (IHu Hp D r A0' cv (c_tyeq _ _ _ _ HpD HwD (tyeq_sym _ _ _ _ E0))). cbn [ren] in IHu. exact IHu.
  - (* opene *) intros G t A k k0 A0 vu Hk Tt R Hu Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_open _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ R') as (A0' & RA & E0).
    cbn [ren]. eapply nfC_opene; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E))
                                 | exact RA |].
    pose proof (nfE_renc _ _ _ _ _ _ _ _ Hu (hp_here _ _) (wrenc_restr Pe _ _ _ wr) (tyeq_sym _ _ _ _ E0)) as H.
    cbn [ren] in H. exact H.
  - (* fint *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_flat _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ R') as (A0' & RA & E0).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_fint; [exact Hk | exact RA | exact RT' |].
    exact (IHa (hp_lock _ _ _ Hp) _ r A0' (convc_lock Mflat _ _ _ cv) (tyeq_sym _ _ _ _ E0)).
  - (* sharp *) intros G t A k k0 A0 vs Hk Tt R Hs IHs Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sharp _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ R') as (A0' & RA & E0).
    cbn [ren]. eapply nfC_sharp; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHs Hp D r A0' cv (tyeq_sym _ _ _ _ E0)). cbn [ren] in IHs. exact IHs.
  - (* pack *) intros G t A k kA k0 F B a u vu Hk R RT Ta Hu IHu Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_exists _ _ _ _ HpD HwD Hk (tyeq_sym _ _ _ _ E) _ _ _ _ R') as (F' & B' & RA & EF & Hpw).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    pose proof (renc_typ _ _ _ _ _ _ Ta wr) as Ta'.
    cbn [ren]. eapply nfC_pack; [exact Hk | exact RA | exact RT' | exact (ty_conv _ _ _ _ _ Ta' EF) |].
    specialize (IHu Hp D r (inst1 B' (ren r a)) cv). rewrite ren_inst1 in IHu. apply IHu.
    apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'.
    destruct (neDataC_inv _ _ _ _ _ HpD HwD Hk (neDataC_ren r _ HX) R' (tyeq_sym _ _ _ _ E)) as (X' & RA & HX').
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    eapply nfC_ne; [exact Hk | exact RA | exact HX' | | apply ren_neutral; exact Hn | exact Hn' | exact Hkn |].
    + exact (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET)|].
      eapply tyeqk_trans; [exact (tyeqk_renc _ _ _ _ _ _ Hc wr)|].
      exact (tyeqk_of _ _ _ _ _ Hkn (tyeq_sym _ _ _ _ E)).
  (* codes *)
  - intros G k0 k' Hp D r cv. pose proof (proj1 cv) as wr. constructor.
  - (* pi *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* fall *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* exists *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sig *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sum *) intros G k0 A1 A2 k' v1 v2 Hs Hle H1 IH1 H2 IH2 Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hs | exact Hle | exact (IH1 Hp D r _ cv (tyeq_refl_usort _ _ HwD)) | exact (IH2 Hp D r _ cv (tyeq_refl_usort _ _ HwD))].
  - (* id *) intros G kA A0 a b k' vA va vb Hle HA IHA Ha IHa Hb IHb Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HA) wr) as HiA.
    cbn [ren]. constructor; [exact Hle | exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)) | exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HiA))
                            | exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HiA))].
  - (* openc *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|].
    exact (IHA (hp_here _ _) _ r _ (convc_restr Pc _ _ _ cv) (tyeq_refl_usort _ _ (wf_restr _ _ HwD))).
  - (* opene *) intros G k0 A0 k' vA Hle HA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|].
    exact (nfE_renc _ _ _ _ _ _ _ _ HA (hp_here _ _) (wrenc_restr Pe _ _ _ wr) (tyeq_refl_usort _ _ (wf_restr _ _ HwD))).
  - (* closed *) intros G P k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
  - (* flat *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|].
    exact (IHA (hp_lock _ _ _ Hp) _ r _ (convc_lock Mflat _ _ _ cv) (tyeq_refl_usort _ _ (wf_lock _ _ HwD))).
  - (* sharp *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
  - intros. constructor.
  - intros. constructor.
  - intros. constructor.
  - (* ne *) intros G n k' v T kn k0 Hn Hnn IHn Hkn Hk0 Hc Hp D r cv. pose proof (proj1 cv) as wr.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    eapply nfcC_ne; [apply ren_neutral; exact Hn | exact Hn' | exact Hkn | exact Hk0 |].
    eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
  (* neutrals *)
  - (* var *) intros G x T k Hw Hl Hp D r cv. pose proof (proj1 cv) as wr.
    destruct (proj1 (proj2 wr) _ _ _ Hl) as (A' & HL & EA). exists A'. split; [|exact EA].
    cbn [ren]. apply nfneC_var; [exact (wrenc_wf _ _ _ wr) | exact HL].
  - (* app *) intros G kB n a vn va T kn kA F B Hn IHn Hkn R Tn Ha IHa Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_pi _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ _ R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    pose proof (renc_typ _ _ _ _ _ _ (nfC_typ _ _ _ _ _ Ha) wr) as Ta'.
    exists (inst1 B' (ren r a)). split.
    + cbn [ren]. eapply nfneC_app; [exact Hn' | exact Hkn | exact RT' | | exact (IHa Hp D r F' cv (tyeq_sym _ _ _ _ EF))].
      eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
      exact (tyeq_pi_cong_c _ HpD HwD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* inst *) intros G kB n a vn T kn kA F B Hn IHn Hkn R Tn Ta Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_fall _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ _ R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    pose proof (renc_typ _ _ _ _ _ _ Ta wr) as Ta'.
    exists (inst1 B' (ren r a)). split.
    + cbn [ren]. eapply nfneC_inst; [exact Hn' | exact Hkn | exact RT' | | exact (ty_conv _ _ _ _ _ Ta' EF)].
      eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
      destruct (inv_fall _ _ _ _ _ _ _ (hp_here _ _) Hkn (e_redTy _ _ _ _ R')) as (_ & _ & _ & C1).
      destruct (inv_fall _ _ _ _ _ _ _ (hp_here _ _) Hkn (e_redTy _ _ _ _ RT')) as (_ & _ & _ & C2).
      exact (tyeq_fall_cong_c _ HpD HwD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr)) C1 C2).
    + rewrite ren_inst1. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sig _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ _ R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    exists F'. split; [| apply tyeq_sym; exact EF].
    cbn [ren]. eapply nfneC_fst; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
    exact (tyeq_sig_cong_c _ HpD HwD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (inv_sig_c _ _ _ HpD HwD Hkn _ _ _ _ R') as (_ & HFr & HBr).
    destruct (c_inv_sig _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ _ R') as (F' & B' & RT' & EF & Hpw).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (ty_fst _ _ _ _ _ _ Tn' HFr HBr) as Tf.
    exists (inst1 B' (tfst kA kB (ren r n))). split.
    + cbn [ren]. eapply nfneC_snd; [exact Hn' | exact Hkn | exact RT' |].
      eapply ty_conv; [exact Tn'|].
      exact (tyeq_sig_cong_c _ HpD HwD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. cbn [ren]. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs He HC Hl IHl Hr IHr Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tcase k kC A B C l rr n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC)
      by (eapply nfneC_case; eassumption).
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (c_typ_isty _ _ _ _ HpD Tn') as HiS.
    destruct (inv_sum_c _ _ _ HpD HwD (sumsort_notP _ Hs) _ _ _ (redTy_refl _ _ _ HiS)) as (_ & HA' & HB').
    exists (ren r (inst1 C n)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneC_case; [exact Hn' | exact Hkn | | exact Tn' | exact Hs | exact He | | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + pose proof (wrenc_restr Pe _ _ _ (wrenc_ext (tsum k A B) _ _ _ _ _ wr HiS (tyeq_refl _ _ _ HiS))) as w1.
      exact (nfE_renc _ _ _ _ _ _ _ _ HC (hp_here _ _) w1 (tyeq_refl_usort _ _ (wrenc_wf _ _ _ w1))).
    + pose proof (convc_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfC_typ _ _ _ _ _ Hl)) (proj1 w1)) as Hi1.
      rewrite ren_sinl in Hi1. specialize (IHl ltac:(hpv) _ _ (subst (sinlI k) (ren (upr r) C)) w1).
      rewrite ren_sinl in IHl. exact (IHl (tyeq_refl _ _ _ Hi1)).
    + pose proof (convc_ext B _ _ _ _ _ Hp cv HB' (tyeq_refl _ _ _ HB')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfC_typ _ _ _ _ _ Hr)) (proj1 w1)) as Hi1.
      rewrite ren_sinr in Hi1. specialize (IHr ltac:(hpv) _ _ (subst (sinrI k) (ren (upr r) C)) w1).
      rewrite ren_sinr in IHr. exact (IHr (tyeq_refl _ _ _ Hi1)).
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB Hd IHd Ha IHa Hb IHb Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB)
      by (eapply nfneC_J; eassumption).
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    destruct (inv_id_c _ _ (kT (lvl kA)) HpD HwD I _ _ _ _ (redTy_refl _ _ _ (c_typ_isty _ _ _ _ HpD Te'))) as (_ & HA' & _).
    exists (ren r (inst3 B a b e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst3. eapply nfneC_J; [exact He' | exact Hkn | | exact Te' | | | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + pose proof (wf_inv_restr _ _ (typ_wf _ _ _ _ (nfE_typ _ _ _ _ _ HB))) as HwJ.
      pose proof (wrenc_restr Pe _ _ _ (wrenc_Jctx _ _ _ _ _ (RenCtxC_all _ HwJ) wr)) as wJ.
      exact (nfE_renc _ _ _ _ _ _ _ _ HB (hp_here _ _) wJ (tyeq_refl_usort _ _ (wrenc_wf _ _ _ wJ))).
    + pose proof (convc_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfC_typ _ _ _ _ _ Hd)) (proj1 w1)) as Hi1.
      rewrite ren_reflinst in Hi1. specialize (IHd ltac:(hpv) _ _ (reflinst kA (ren (upr_n 3 r) B)) w1).
      rewrite ren_reflinst in IHd. exact (IHd (tyeq_refl _ _ _ Hi1)).
    + exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HA')).
    + exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HA')).
  - (* H *) intros G P k A a b e ve T kn X x y X1 A1 va He IHe Hkn Hk HpG RT RX RX1 Hc Te Tb Ha IHa Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (hp_lock Mflat _ _ HpD) as HpDf. pose proof (wf_lock _ Mflat HwD) as HwDf.
    pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (c_inv_id _ _ _ _ HpD HwD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) _ _ _ _ RT') as (X' & x' & y' & RT'' & EX & _ & Ey).
    pose proof (redTy_renc _ _ _ _ _ _ RX wr) as RX'. cbn [ren] in RX'.
    destruct (c_inv_flat _ _ _ _ HpD HwD Hk EX _ _ RX') as (X1' & RX'' & EX1).
    pose proof (redTy_renc _ _ _ _ _ _ RX1 wrf) as RX1'. cbn [ren] in RX1'.
    destruct (c_inv_open _ _ _ _ HpDf HwDf Hk EX1 _ _ _ RX1') as (A1' & RX1'' & EA1).
    pose proof (c_tyeq _ _ _ _ HpDf HwDf EA1) as EA1c.
    pose proof (renc_typ _ _ _ _ _ _ Tb wrf) as Tb'.
    assert (Hc' : tyeqk D T' (tid k (tflat k (topen P k (ren r A))) (tfint (tbox P (ren r a))) (tfint (tbox P (ren r b)))) kn).
    { eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)]. }
    pose proof (IHa (hp_lock _ _ _ Hp) _ r A1' (convc_lock Mflat _ _ _ cv) (tyeq_sym _ _ _ _ EA1c)) as Ha'.
    assert (Hn2 : nfneC D (tH P k (ren r a) (ren r e)) (tH P k (ren r va) (ren r ve))
                    (tid k (tflat k A1') (tfint (ren r a)) (Hend P k X1' A1' y')) (kT (lvl k))).
    { eapply nfneC_H; [exact He' | exact Hkn | exact Hk | exact HpD | exact RT'' | exact RX'' | exact RX1'' | exact Hc'
                      | exact (renc_typ _ _ _ _ _ _ Te wr) | exact Tb' | exact Ha']. }
    exists (tid k (tflat k A1') (tfint (ren r a)) (Hend P k X1' A1' y')). split; [exact Hn2|]. cbn [ren].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpDf EA1c)) as HA1'.
    pose proof (c_typ_isty _ _ _ _ (hp_lock _ _ _ Hp) (nfC_typ _ _ _ _ _ Ha)) as HA1.
    destruct (H_facts_c _ _ _ _ _ _ _ _ _ _ _ _ _ HpD Hkn Hk RT'' RX'' RX1'' Hc' Tb' HA1') as (EA' & EH').
    destruct (H_facts_c _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX RX1 Hc Tb HA1) as (EA & EH).
    pose proof (renc_tmeq _ _ _ _ _ _ _ EH (wrenc_restr Pe _ _ _ wr)) as EHr. cbn [ren] in EHr.
    pose proof (tyeq_flat_cong _ _ _ _ (hp_here _ _) (tyeq_flat_e _ _ _ _ EA1c)) as EF.
    apply c_tyeq; [exact HpD | exact HwD |]. apply tyeq_decode. apply cong_id.
    + apply tyeq_code_e; [apply hp_here | apply tyeq_sym; exact EF].
    + apply eq_refl'. exact (e_typ _ _ _ _ (ty_fint _ _ _ _ HA1' (nfC_typ _ _ _ _ _ Ha'))).
    + eapply Typing.eq_trans; [exact EH'|]. apply Typing.eq_sym. eapply eq_conv; [exact EHr | exact EF].
  - (* HP *) intros G P A a b e ve T kn X x y He IHe Hkn HpG RT Hc Te Tb Ta Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tH P kP a e) (tH P kP tstar ve) (tid kP X (tfint a) y) (kT 0))
      by (eapply nfneC_HP; eassumption).
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (c_inv_id _ _ _ _ HpD HwD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) _ _ _ _ RT') as (X' & x' & y' & RT'' & EX & _ & Ey).
    assert (Hn2 : nfneC D (tH P kP (ren r a) (ren r e)) (tH P kP tstar (ren r ve))
                    (tid kP X' (tfint (ren r a)) y') (kT 0)).
    { eapply nfneC_HP; [exact He' | exact Hkn | exact HpD | exact RT'' | | exact (renc_typ _ _ _ _ _ _ Te wr)
                       | exact (renc_typ _ _ _ _ _ _ Tb wrf) | exact (renc_typ _ _ _ _ _ _ Ta wrf)].
      eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)]. }
    exists (tid kP X' (tfint (ren r a)) y'). split; [exact Hn2|]. cbn [ren].
    pose proof (c_typ_isty _ _ _ _ HpD (nfneC_typ _ _ _ _ _ Hn2 HpD)) as Hi2.
    destruct (inv_id_c _ _ (kT 0) HpD HwD I _ _ _ _ (redTy_refl _ _ _ Hi2)) as (_ & HX' & Ta2 & Tu2).
    pose proof (renc_typ _ _ _ _ _ _ (nfneC_typ _ _ _ _ _ H0 Hp) wr) as T1. cbn [ren] in T1.
    pose proof (c_typ_isty _ _ _ _ HpD T1) as Hi1.
    destruct (inv_id_c _ _ (kT 0) HpD HwD I _ _ _ _ (redTy_refl _ _ _ Hi1)) as (_ & HXr & _ & Tu1).
    apply c_tyeq; [exact HpD | exact HwD |]. apply tyeq_decode. apply cong_id.
    + apply tyeq_code_e; [apply hp_here | apply e_tyeq; apply tyeq_sym; exact EX].
    + apply eq_refl'. exact Ta2.
    + apply prop_irr; [apply haspred_any; apply hp_here | exact (e_isty _ _ _ HX') | exact Tu2 |].
      eapply ty_conv; [exact Tu1 | apply e_tyeq; exact EX].
  - (* unbox *) intros G n vn T kn k0 A0 Hn IHn Hkn HpG R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_open _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ R') as (A0' & RT' & E0).
    exists A0'. split; [| exact (c_tyeq _ _ _ _ HpD HwD (tyeq_sym _ _ _ _ E0))].
    cbn [ren]. eapply nfneC_unbox; [exact Hn' | exact Hkn | exact HpD | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr) | exact (tyeq_open_cong_c _ HpD HwD _ _ _ _ E0)].
  - (* sel *) intros G n vn T kn k0 A0 Hn IHn Hkn R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_sharp _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ R') as (A0' & RT' & E0).
    exists A0'. split; [| exact (tyeq_sym _ _ _ _ E0)].
    cbn [ren]. eapply nfneC_sel; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr) | exact (tyeq_sharp_cong_c _ HpD HwD _ _ _ E0)].
  - (* flet *) intros G kC k A C M N vM T kn vC vN HM IHM Hkn Hk Hc TM HA HC HN IHN Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tflet kC k A C M N) (tflet kC k tstar vC vM vN) (inst1 C M) kC)
      by (eapply nfneC_flet; eassumption).
    destruct (IHM Hp D r cv) as (T' & HM' & ET).
    pose proof (renc_isty _ _ _ _ _ HA (wrenc_lock Mflat _ _ _ wr)) as HA'.
    exists (ren r (inst1 C M)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneC_flet; [exact HM' | exact Hkn | exact Hk | | exact (renc_typ _ _ _ _ _ _ TM wr) | exact HA' | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ Hp TM) wr) as HF. cbn [ren] in HF.
      pose proof (wrenc_ext (tflat k A) _ _ _ _ _ wr HF (tyeq_refl _ _ _ HF)) as w1.
      exact (nfE_renc _ _ _ _ _ _ _ _ HC (hp_here _ _) (wrenc_restr Pe _ _ _ w1)
               (tyeq_refl_usort _ _ (wf_restr _ _ (wrenc_wf _ _ _ w1)))).
    + pose proof (convc_cext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as wb.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_crisp _ _ _ _ Hp) (nfC_typ _ _ _ _ _ HN)) (proj1 wb)) as Hi1.
      rewrite ren_flatinst in Hi1. specialize (IHN (hp_crisp _ _ _ _ Hp) _ _ (flatinst (ren (upr r) C)) wb).
      rewrite ren_flatinst in IHN. exact (IHN (tyeq_refl _ _ _ Hi1)).
  - (* unpack *) intros G kA k kC A B C c e ve T kn vC vc He IHe Hkn Hk Hc Te HiA HiB Cs Bc HC Hcc IHc Hp D r cv.
    pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tunpack kA k kC A B C c e) (tunpack kA k kC tstar tstar vC vc ve) (inst1 C e) kC)
      by (eapply nfneC_unpack; eassumption).
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    pose proof (c_typ_isty _ _ _ _ HpD Te') as HiS.
    pose proof (renc_isty _ _ _ _ _ HiA wr) as HiA'.
    pose proof (convc_ext A _ _ _ _ _ Hp cv HiA' (tyeq_refl _ _ _ HiA')) as c1.
    pose proof (renc_isty _ _ _ _ _ HiB (proj1 c1)) as HiB'.
    pose proof (convc_ext B _ _ _ _ _ (hp_var _ _ _ _ Hp) c1 HiB' (tyeq_refl _ _ _ HiB')) as c2.
    pose proof (proj1 c1) as w1.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ _ (tyeq_wf _ _ _ _ Cs))) as HwA.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ _ (tmeq_wf _ _ _ _ _ Bc))) as HwB.
    assert (eA : wk (ren r A) = ren (upr r) (wk A)) by (rewrite ren_wk; reflexivity).
    assert (eB : wk (ren (upr r) B) = ren (upr (upr r)) (wk B)) by (rewrite ren_wk; reflexivity).
    pose proof (wrenc_up (wk A) _ kA _ _ (upr r) (RenCtxC_all _ HwA) w1 eA) as w1'.
    pose proof (wrenc_restr Pc _ _ _ (wrenc_lock Msharp _ _ _ w1')) as W2.
    pose proof (wrenc_up (wk B) _ k _ _ (upr (upr r)) (RenCtxC_all _ HwB)
                  (wrenc_up (wk A) _ kA _ _ (upr r) (RenCtxC_all _ (proj1 (wf_inv_var _ _ _ HwB))) w1 eA) eB) as w2'.
    pose proof (wrenc_restr Pc _ _ _ (wrenc_lock Msharp _ _ _ w2')) as W3.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs W2) as Cs'. rewrite ren_wk, ren_uprS_wk_ren in Cs'.
    pose proof (renc_tmeq _ _ _ _ _ _ _ Bc W3) as Bc'.
    rewrite ren_uprS_wk_ren, ren_uprS2_ren, ren_uprS_wk_ren, ren_packI in Bc'.
    exists (ren r (inst1 C e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1.
    eapply nfneC_unpack; [exact He' | exact Hkn | exact Hk | | exact Te' | exact HiA' | exact HiB' | exact Cs' | exact Bc' | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + pose proof (wrenc_restr Pe _ _ _ (wrenc_ext (texists kA k A B) _ _ _ _ _ wr HiS (tyeq_refl _ _ _ HiS))) as w3.
      exact (nfE_renc _ _ _ _ _ _ _ _ HC (hp_here _ _) w3 (tyeq_refl_usort _ _ (wrenc_wf _ _ _ w3))).
    + pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ (hp_var _ _ _ _ Hp)) (nfC_typ _ _ _ _ _ Hcc))
                    (proj1 c2)) as Hi1.
      rewrite ren_packI in Hi1. specialize (IHc ltac:(hpv) _ _ (subst (packI kA k) (ren (upr r) C)) c2).
      rewrite ren_packI in IHc. exact (IHc (tyeq_refl _ _ _ Hi1)).
  - (* exfalso *) intros G k B a vB Ta HB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    exists (ren r B). split.
    + cbn [ren]. apply nfneC_exfalso; [exact (renc_typ _ _ _ _ _ _ Ta wr) |].
      exact (nfE_renc _ _ _ _ _ _ _ _ HB (hp_here _ _) (wrenc_restr Pe _ _ _ wr) (tyeq_refl_usort _ _ (wf_restr _ _ HwD))).
    + apply tyeq_refl. exact (renc_isty _ _ _ _ _ (c_isty_nfE _ _ _ _ Hp HB) wr).
  - (* letbox *) intros G B n b vn T kn k0 A0 i vB vb Hn IHn Hkn R Tn HA0 HB Hb IHb Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneC G (tletbox Pe B n b) (tletbox Pe vB vn vb) (inst1 B n) (kG i))
      by (eapply nfneC_letbox; eassumption).
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (c_inv_closed _ _ _ _ HpD HwD Hkn (tyeq_sym _ _ _ _ ET) _ _ _ R') as (A0' & RT' & E0).
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpD E0)) as HA0'.
    pose proof (tyeq_closed_cong_c _ HpD HwD Pe _ _ _ (tyeq_sym _ _ _ _ E0)) as ECl. cbn [kpred] in ECl.
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD ECl)) as HiCl.
    pose proof (wrenc_ext (tclosed Pe k0 A0) _ _ _ _ _ wr HiCl ECl) as w1.
    pose proof (convc_ext A0 _ _ _ _ _ Hp cv HA0' (tyeq_sym _ _ _ _ E0)) as wb.
    exists (ren r (inst1 B n)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneC_letbox; [exact Hn' | exact Hkn | exact RT' | | exact HA0' | |].
    + eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr) | apply tyeq_sym; exact ECl].
    + exact (nfE_renc _ _ _ _ _ _ _ _ HB (hp_here _ _) (wrenc_restr Pe _ _ _ w1)
               (tyeq_refl_usort _ _ (wf_restr _ _ (wrenc_wf _ _ _ w1)))).
    + pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfC_typ _ _ _ _ _ Hb)) (proj1 wb)) as Hi1.
      rewrite ren_boxinst in Hi1. specialize (IHb ltac:(hpv) _ _ (boxinst Pe (ren (upr r) B)) wb).
      rewrite ren_boxinst in IHb. exact (IHb (tyeq_refl _ _ _ Hi1)).
Qed.

(** ** Special cases *)

Corollary nfC_renc' G t A k v D r A' : nfC G t A k v -> haspred G Pc -> convc D r G -> tyeq D A' (ren r A) k ->
  nfC D (ren r t) A' k (ren r v).
Proof. intros H Hp w E. exact (proj1 nfC_renc _ _ _ _ _ H Hp _ _ _ w E). Qed.

Corollary nfneC_renc G n v T kn D r : nfneC G n v T kn -> haspred G Pc -> convc D r G ->
  exists T', nfneC D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn.
Proof. intros H Hp w. exact (proj2 (proj2 nfC_renc) _ _ _ _ _ H Hp _ _ w). Qed.

Corollary nfcC_renc G w k v D r : nfcC G w k v -> haspred G Pc -> convc D r G -> nfcC D (ren r w) k (ren r v).
Proof. intros H Hp wr. exact (proj1 (proj2 nfC_renc) _ _ _ _ H Hp _ _ wr). Qed.

(** Conversion of the type. *)
Corollary nfC_conv G t A A' k v : nfC G t A k v -> haspred G Pc -> tyeq G A A' k -> nfC G t A' k v.
Proof.
  intros H Hp E. pose proof (nfC_renc' _ _ _ _ _ G (fun n => n) A' H Hp (convc_id _ (tyeq_wf _ _ _ _ E))) as H'.
  rewrite !ren_id in H'. apply H'. apply tyeq_sym. exact E.
Qed.

(** Context conversion at the head. *)
Corollary nfC_ctx G F F' kF t A k v : nfC (evar F kF :: G) t A k v -> haspred G Pc -> isty G F' kF -> tyeq G F' F kF ->
  nfC (evar F' kF :: G) t A k v.
Proof.
  intros H Hp HF E.
  assert (w : convc (evar F' kF :: G) (upr (fun n => n)) (evar F kF :: G)).
  { apply convc_ext; [exact Hp | exact (convc_id _ (isty_wf _ _ _ HF)) | exact HF | rewrite ren_id; exact E]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ A H (hp_var _ _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'. apply H'.
  apply tyeq_refl. pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfC_typ _ _ _ _ _ H)) (proj1 w)) as Hi.
  rewrite ren_upr_id' in Hi. exact Hi.
Qed.

(** Context conversion at a crisp head. *)
Corollary nfC_cctx G F F' kF t A k v : nfC (ecrisp F kF :: G) t A k v -> haspred G Pc -> isty (elock Mflat :: G) F' kF ->
  tyeq (elock Mflat :: G) F' F kF -> nfC (ecrisp F' kF :: G) t A k v.
Proof.
  intros H Hp HF E.
  assert (w : convc (ecrisp F' kF :: G) (upr (fun n => n)) (ecrisp F kF :: G)).
  { apply convc_cext; [exact Hp | exact (convc_id _ (wf_inv_lock _ _ (isty_wf _ _ _ HF))) | exact HF | rewrite ren_id; exact E]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ A H (hp_crisp _ _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'. apply H'.
  apply tyeq_refl. pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_crisp _ _ _ _ Hp) (nfC_typ _ _ _ _ _ H)) (proj1 w)) as Hi.
  rewrite ren_upr_id' in Hi. exact Hi.
Qed.

(** Context conversion at two heads. *)
Corollary nfC_ctx2 G A A2 B B2 kA k t T T' kT v : nfC (evar B2 k :: evar A2 kA :: G) t T kT v -> haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k -> tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  tyeq (evar B k :: evar A kA :: G) T' T kT -> nfC (evar B k :: evar A kA :: G) t T' kT v.
Proof.
  intros H Hp HA HB EA EB ET. pose proof (isty_wf _ _ _ HA) as Hw.
  assert (c1 : convc (evar A kA :: G) (upr (fun n => n)) (evar A2 kA :: G)).
  { apply convc_ext; [exact Hp | exact (convc_id _ Hw) | exact HA | rewrite ren_id; exact EA]. }
  assert (c2 : convc (evar B k :: evar A kA :: G) (upr (upr (fun n => n))) (evar B2 k :: evar A2 kA :: G)).
  { apply convc_ext; [apply hp_var; exact Hp | exact c1 | exact HB | rewrite ren_upr_id'; exact EB]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ T' H (hp_var _ _ _ _ (hp_var _ _ _ _ Hp)) c2) as H'.
  rewrite !(ren_var_id _ (upr (upr (fun n => n)))) in H' by (intros [|[|n]]; reflexivity).
  exact (H' ET).
Qed.
