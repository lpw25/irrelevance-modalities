(** * Phase-0 normalisation, part 1: injectivity of type formers at phase 0.

    Phase-0 type equality is code equality ([tyeq_code_nopc]), and code
    equality at a world without [¶] is equality at [Γ, ¶] (Eq-Contracted),
    where layer C decides it by normal forms ([nfC], [complete_c]). Since
    [nfcC] keeps the code formers (also [♭], [♯], [○], [∀], [∃], [Param]),
    equal codes have equal heads and equal components at [Γ, ¶] (for [♭]
    at [Γ, ¶, 🔒♭]).

    To bring an equation of components back to phase 0 we need it in the
    world where the components live (for [♭]: [Γ, 🔒♭], whose phase
    extension [Γ, 🔒♭, ¶] sees only the crisp variables, while [Γ, ¶, 🔒♭]
    sees all of them). The transfer lemma [eq_transfer] does it: normal
    forms at [Γ, ¶] are invariant under the identity renaming into a larger
    [¶]-world ([nfC_renci], a one-directional variant of [CNfRen.nfC_renc]),
    and they are deterministic; so equality in the larger world gives a
    common normal form in the smaller one, hence equality there, and
    Eq-Contracted removes the [¶].

    Main results (all at a context [Γ] with [¬ Γ ⊢ ¶]):
    - [eq_transfer]: equality in a [¶]-world containing [Γ, ¶] of terms
      typed in [Γ] holds in [Γ];
    - injectivity of every code former (as types and as codes), including
      the annotations ([inj0_*]);
    - no-confusion: distinct code-former heads are never equal ([noconf0]);
    - injectivity of [a♭], [box a] and of [refl] up to the type, at the
      level of terms ([fint_inj0], [box_inj0]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NValid NFundMain NFundH NEInv Presup CTy CNf CNfDet CNfAux CNfRen
  CNfSoundMain CComplete Decide.

(** ** Normal forms along identity renamings into larger [¶]-worlds *)

Definition convi (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wrenc D r G /\ forall n, r n = n.

Lemma convi_ren D r G t : convi D r G -> ren r t = t.
Proof. intros (_ & Hr). rewrite (ren_ext t r (fun n => n) Hr). apply ren_id. Qed.

Lemma convi_restr G D r : convi D r G -> convi (erestr :: D) r (erestr :: G).
Proof. intros (w1 & Hr). split; [exact (wrenc_restr _ _ _ w1) | exact Hr]. Qed.

Lemma convi_ext A A' k G D r : haspred G -> convi D r G -> isty D A' k -> tyeq D A' (ren r A) k ->
  convi (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros _ (w1 & Hr) HA E. split; [exact (wrenc_ext _ _ _ _ _ _ w1 HA E)|].
  intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.

Lemma convi_lock m G D r : convi D r G -> convi (elock m :: D) r (elock m :: G).
Proof. intros (w1 & Hr). split; [exact (wrenc_lock m _ _ _ w1) | exact Hr]. Qed.

Lemma convi_cext A A' k G D r : haspred G -> convi D r G -> isty (elock Mflat :: D) A' k ->
  tyeq (elock Mflat :: D) A' (ren r A) k -> convi (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros _ (w1 & Hr) HA E. split; [exact (wrenc_cext _ _ _ _ _ _ w1 HA E)|].
  intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.
Lemma convi_Jctx G D r A kA : haspred G -> convi D r G -> isty G A kA ->
  convi (Jctx D (ren r A) kA) (upr_n 3 r) (Jctx G A kA).
Proof.
  intros Hp cv HA. pose proof (proj1 cv) as wr. unfold Jctx. cbn [upr_n].
  pose proof (renc_isty _ _ _ _ _ HA wr) as HA'.
  pose proof (convi_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as c1.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HA') HA') as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA' (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (c2 : convi (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r)) (evar (wk A) kA :: evar A kA :: G)).
  { apply convi_ext; [apply hp_var; exact Hp | exact c1 | exact HA1 | rewrite ren_wk; exact (tyeq_refl _ _ _ HA1)]. }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HA1 (wren_wk1 _ _ _ Hw2)) as HA2.
  assert (Hv1 : typ (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (tvar 1) (wk (wk (ren r A))) kA).
  { apply ty_var; [exact Hw2 | apply look_there; apply look_here]. }
  assert (Hv0 : typ (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (tvar 0) (wk (wk (ren r A))) kA).
  { apply ty_var; [exact Hw2 | apply look_here]. }
  pose proof (isty_id_c _ _ _ _ _ HA2 Hv1 Hv0) as HI.
  apply convi_ext; [repeat apply hp_var; exact Hp | exact c2 | exact HI |].
  cbn [ren upr]. rewrite ren_wk_wk. exact (tyeq_refl _ _ _ HI).
Qed.
Lemma convi_Hctx G D r A k a : haspred G -> convi D r G -> isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k ->
  convi (Hctx D (ren r A) k (ren r a)) (upr (upr r)) (Hctx G A k a).
Proof.
  intros Hp cv HA Ta. pose proof (proj1 cv) as wr. pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
  pose proof (renc_isty _ _ _ _ _ HA wrf) as HA'. pose proof (renc_typ _ _ _ _ _ _ Ta wrf) as Ta'.
  rewrite (convi_ren _ _ _ A cv), (convi_ren _ _ _ a cv) in *.
  destruct (HidE_conv _ _ _ _ _ _ HA' HA' (tyeq_refl _ _ _ HA') Ta' Ta' (eq_refl' _ _ _ _ Ta')) as [HI _].
  assert (c1 : convi (ecrisp A k :: D) (upr r) (ecrisp A k :: G)).
  { apply (convi_cext _ _ _ _ _ _ Hp cv HA'). rewrite (convi_ren _ _ _ _ cv). exact (tyeq_refl _ _ _ HA'). }
  rewrite !Hctx_HidE. apply (convi_ext _ _ _ _ _ _ (hp_crisp _ _ _ Hp) c1 HI).
  rewrite (convi_ren _ _ _ _ c1). exact (tyeq_refl _ _ _ HI).
Qed.

Ltac hpv := match goal with |- haspred ?G => tryif is_evar G then fail else (repeat apply hp_var; assumption) end.
Theorem nfC_renci :
  (forall G t A k v, nfC G t A k v -> haspred G -> forall D r A', convi D r G -> tyeq D A' (ren r A) k ->
     nfC D (ren r t) A' k (ren r v)) /\
  (forall G w k' v, nfcC G w k' v -> haspred G -> forall D r, convi D r G -> nfcC D (ren r w) k' (ren r v)) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G -> forall D r, convi D r G ->
     exists T', nfneC D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn) /\
  (forall G A k v, nfT G A k v -> haspred G -> forall D r, convi D r G -> nfT D (ren r A) k (ren r v)).
Proof.
  apply nfC_ind4.
  - (* irr *) intros G t A Ht Hp D r A' cv E. pose proof (proj1 cv) as wr. cbn [ren]. apply nfC_irr.
    eapply ty_conv; [eapply renc_typ; eassumption | apply tyeq_sym; exact E].
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    eapply nfC_code; [exact Hk | exact (e_inv_U _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') | |].
    + exact (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + exact (IHc Hp D r cv).
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpD EF)) as HF'.
    cbn [ren]. eapply nfC_pi; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (convi_ext _ _ _ _ _ _ Hp cv HF' (tyeq_sym _ _ _ _ EF))
                  (tyeq_sym _ _ _ _ (body_eq _ _ _ _ _ _ _ Hpw HF' (tyeq_sym _ _ _ _ EF)))).
    cbn [ren upr] in IHb. rewrite ren_wk in IHb. exact IHb.
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    cbn [ren]. eapply nfC_sig; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA | |].
    + specialize (IH1 Hp D r F' cv (tyeq_sym _ _ _ _ EF)). cbn [ren] in IH1. exact IH1.
    + pose proof (renc_typ _ _ _ _ _ _ (nfC_typ _ _ _ _ _ H1) wr) as T1. cbn [ren] in T1.
      specialize (IH2 Hp D r (inst1 B' (tfst kA kB (ren r t))) cv).
      rewrite ren_inst1 in IH2. cbn [ren] in IH2. apply IH2. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw T1).
  - (* unit *) intros G t A k Hk Tt R Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'. cbn [ren].
    apply nfC_unit; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) |].
    exact (e_inv_unit _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R').
  - (* inl *) intros G t A k k0 A1 A2 a va Hk R RT Ha IHa Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sum _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_inl; [exact Hk | exact RA | exact RT' | exact (IHa Hp D r A1' cv (tyeq_sym _ _ _ _ E1))].
  - (* inr *) intros G t A k k0 A1 A2 b vb Hk R RT Hb IHb Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sum _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_inr; [exact Hk | exact RA | exact RT' | exact (IHb Hp D r A2' cv (tyeq_sym _ _ _ _ E2))].
  - (* refl *) intros G t A k kA A0 a b x vx Hk R RT Hx IHx Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_id _ _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (A0' & a' & b' & RA & E0 & _).
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfC_refl; [exact Hk | exact RA | exact RT' | exact (IHx Hp D r A0' cv (tyeq_sym _ _ _ _ E0))].
  - (* plam *) intros G t A k kI k0 I0 X T vT Hk R RT EX Cs HT IHT Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_param _ _ _ _ _ _ _ HpD Hk (tyeq_sym _ _ _ _ E) R') as (I0' & RA & EI).
    pose proof (proj2 (c_tyeq_isty _ _ _ _ HpD EI)) as HI'.
    pose proof (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    pose proof (convi_ext _ _ _ _ _ _ Hp cv HI' (tyeq_sym _ _ _ _ EI)) as cv1.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs (wrenc_lctx _ _ _ _ _ wr (proj1 (c_tyeq_isty _ _ _ _ Hp EX)))) as Cs'.
    rewrite <- !wk_ren, <- ren_uprS_ren in Cs'.
    cbn [ren]. eapply nfC_plam; [exact Hk | exact RA | exact RT' | exact (tyeq_trans _ _ _ _ _ (renc_tyeq _ _ _ _ _ _ EX wr) EI)
                                | exact Cs' |].
    exact (IHT ltac:(hpv) _ _ _ cv1 (tyeq_refl_usort _ _ (wrenc_wf _ _ _ (proj1 cv1)))).
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp D r A' cv E. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'.
    destruct (neDataC_inv _ _ _ _ _ HpD Hk (neDataC_ren r _ HX) R' (tyeq_sym _ _ _ _ E)) as (X' & RA & HX').
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    eapply nfC_ne; [exact Hk | exact RA | exact HX' | | apply ren_neutral; exact Hn | exact Hn' | exact Hkn |].
    + exact (redTmC_conv _ _ _ _ _ _ (redTmC_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET)|].
      eapply tyeqk_trans; [exact (tyeqk_renc _ _ _ _ _ _ Hc wr)|].
      exact (tyeqk_of _ _ _ _ _ Hkn (tyeq_sym _ _ _ _ E)).
  (* codes *)
  - intros G k0 k' Hp D r cv. constructor.
  - (* pi *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* fall *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Cs Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ (tyeq_wf _ _ _ _ Cs))) as HwA.
    assert (eA : wk (ren r F) = ren (upr r) (wk F)) by (rewrite ren_wk; reflexivity).
    pose proof (wrenc_up (wk F) _ kA _ _ (upr r) (RenCtxC_all _ HwA)
                  (proj1 (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))) eA) as w1'.
    pose proof (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ w1')) as W2.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs W2) as Cs'. rewrite ren_wk, ren_uprS_wk_ren in Cs'.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) | | exact Cs'].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* exists *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Cs Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ (tyeq_wf _ _ _ _ Cs))) as HwA.
    assert (eA : wk (ren r F) = ren (upr r) (wk F)) by (rewrite ren_wk; reflexivity).
    pose proof (wrenc_up (wk F) _ kA _ _ (upr r) (RenCtxC_all _ HwA)
                  (proj1 (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))) eA) as w1'.
    pose proof (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ w1')) as W2.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs W2) as Cs'. rewrite ren_wk, ren_uprS_wk_ren in Cs'.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) | | exact Cs'].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sig *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sum *) intros G k0 A1 A2 k' v1 v2 Hs Hle H1 IH1 H2 IH2 Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hs | exact Hle | exact (IH1 Hp D r _ cv (tyeq_refl_usort _ _ HwD)) | exact (IH2 Hp D r _ cv (tyeq_refl_usort _ _ HwD))].
  - (* id *) intros G kA A0 a b k' vA va vb Hle HA IHA Ha IHa Hb IHb Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HA) wr) as HiA.
    cbn [ren]. constructor; [exact Hle | exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)) | exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HiA))
                            | exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HiA))].
  - (* open *) intros G k0 A0 k' vA Hle TA HA IHA Hp D r cv. pose proof (proj1 cv) as wr.
    cbn [ren]. constructor; [exact Hle | exact (renc_typ _ _ _ _ _ _ TA (wrenc_restr _ _ _ wr)) |].
    exact (IHA (hp_here _) _ r (convi_restr _ _ _ cv)).
  - (* closed *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
  - (* flat *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|].
    exact (IHA (hp_lock _ _ Hp) _ r _ (convi_lock Mflat _ _ _ cv) (tyeq_refl_usort _ _ (wf_lock _ _ HwD))).
  - (* sharp *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
  - (* param *) intros G kI k0 I k' vI Hle HI IHI Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHI Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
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
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    pose proof (renc_typ _ _ _ _ _ _ (nfC_typ _ _ _ _ _ Ha) wr) as Ta'.
    exists (inst1 B' (ren r a)). split.
    + cbn [ren]. eapply nfneC_app; [exact Hn' | exact Hkn | exact RT' | | exact (IHa Hp D r F' cv (tyeq_sym _ _ _ _ EF))].
      eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
      exact (tyeq_pi_c _ HpD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    exists F'. split; [| apply tyeq_sym; exact EF].
    cbn [ren]. eapply nfneC_fst; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
    exact (tyeq_sig_c _ HpD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (inv_sig _ _ _ _ _ _ _ HpD Hkn R') as (_ & HFr & HBr).
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (ty_fst _ _ _ _ _ _ Tn' HFr HBr) as Tf.
    exists (inst1 B' (tfst kA kB (ren r n))). split.
    + cbn [ren]. eapply nfneC_snd; [exact Hn' | exact Hkn | exact RT' |].
      eapply ty_conv; [exact Tn'|].
      exact (tyeq_sig_c _ HpD _ _ _ _ _ _ EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. cbn [ren]. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs HC IHC Hl IHl Hr IHr Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    assert (H0 : nfneC G (tcase k kC A B C l rr n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC)
      by (eapply nfneC_case; eassumption).
    destruct (IHn Hp D r cv) as (T' & Hn' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (c_typ_isty _ _ _ _ HpD Tn') as HiS.
    destruct (inv_sum _ _ _ _ _ _ HpD (sumsort_notP _ Hs) (redTy_refl _ _ _ HiS)) as (_ & HA' & HB').
    exists (ren r (inst1 C n)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneC_case; [exact Hn' | exact Hkn | | exact Tn' | exact Hs | | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + exact (IHC ltac:(hpv) _ _ (convi_ext (tsum k A B) _ _ _ _ _ Hp cv HiS (tyeq_refl _ _ _ HiS))).
    + pose proof (convi_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ Hl)) (proj1 w1)) as Hi1.
      rewrite ren_sinl in Hi1. specialize (IHl ltac:(hpv) _ _ (subst (sinlI k) (ren (upr r) C)) w1).
      rewrite ren_sinl in IHl. exact (IHl (tyeq_refl _ _ _ Hi1)).
    + pose proof (convi_ext B _ _ _ _ _ Hp cv HB' (tyeq_refl _ _ _ HB')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ Hr)) (proj1 w1)) as Hi1.
      rewrite ren_sinr in Hi1. specialize (IHr ltac:(hpv) _ _ (subst (sinrI k) (ren (upr r) C)) w1).
      rewrite ren_sinr in IHr. exact (IHr (tyeq_refl _ _ _ Hi1)).
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB IHB Hd IHd Ha IHa Hb IHb Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    assert (H0 : nfneC G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB)
      by (eapply nfneC_J; eassumption).
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    destruct (inv_id _ _ (kT (lvl kA)) _ _ _ _ HpD Logic.I (redTy_refl _ _ _ (c_typ_isty _ _ _ _ HpD Te'))) as (_ & HA' & _).
    exists (ren r (inst3 B a b e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst3. eapply nfneC_J; [exact He' | exact Hkn | | exact Te' | | | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + pose proof (convi_Jctx _ _ _ _ _ Hp cv (nfT_isty_Jctx _ _ _ _ _ _ HB)) as cvJ.
      exact (IHB ltac:(unfold Jctx; hpv) _ _ cvJ).
    + pose proof (convi_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ Hd)) (proj1 w1)) as Hi1.
      rewrite ren_reflinst in Hi1. specialize (IHd ltac:(hpv) _ _ (reflinst kA (ren (upr_n 3 r) B)) w1).
      rewrite ren_reflinst in IHd. exact (IHd (tyeq_refl _ _ _ Hi1)).
    + exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HA')).
    + exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HA')).
  - (* H *) intros G k kC A C d a b e ve T kn vC vd va vb He IHe Hkn Hc Te HC IHC Hd IHd Ha IHa Hb IHb Hp D r cv.
    pose proof (proj1 cv) as wr. pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    assert (H0 : nfneC G (tH k kC A C d a b e) (tH k kC tstar vC vd va vb ve) (inst2 C b e) kC)
      by (eapply nfneC_H; eassumption).
    unfold Hid in Hc, Te.
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    pose proof (nfC_typ _ _ _ _ _ Ha) as Ta. pose proof (c_typ_isty _ _ _ _ (hp_lock Mflat _ Hp) Ta) as HA.
    pose proof (renc_isty _ _ _ _ _ HA wrf) as HA'.
    exists (ren r (inst2 C b e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (c_typ_isty _ _ _ _ Hp (nfneC_typ _ _ _ _ _ H0 Hp)). }
    rewrite ren_inst2. cbn [ren]. eapply nfneC_H; [exact He' | exact Hkn | unfold Hid | exact Te' | | | |].
    + eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
    + exact (IHC (hp_var _ _ _ (hp_crisp _ _ _ Hp)) _ _ (convi_Hctx _ _ _ _ _ _ Hp cv HA Ta)).
    + pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ Hp (nfC_typ _ _ _ _ _ Hd)) wr) as Hi1.
      apply (IHd Hp D r _ cv). rewrite ren_inst2. cbn [ren]. rewrite ren_inst2 in Hi1. cbn [ren] in Hi1.
      exact (tyeq_refl _ _ _ Hi1).
    + exact (IHa (hp_lock _ _ Hp) _ r _ (convi_lock Mflat _ _ _ cv) (tyeq_refl _ _ _ HA')).
    + exact (IHb (hp_lock _ _ Hp) _ r _ (convi_lock Mflat _ _ _ cv) (tyeq_refl _ _ _ HA')).
  - (* papp *) intros G kI k F a vF va T kn I0 HF IHF Hkn R TF Ha IHa Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    destruct (IHF Hp D r cv) as (T' & HF' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_param _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) R') as (I0' & RT' & EI).
    exists (tsort k). split; [| exact (tyeq_refl_usort _ _ HwD)].
    cbn [ren]. eapply nfneC_papp; [exact HF' | exact Hkn | exact RT' | |].
    + exact (typ_param_conv _ _ _ _ _ _ HpD (renc_typ _ _ _ _ _ _ TF wr) EI).
    + exact (IHa Hp D r _ cv (tyeq_sym _ _ _ _ EI)).
  - (* exfalso *) intros G k B a vB Ta HB IHB Hp D r cv. pose proof (proj1 cv) as wr.
    exists (ren r B). split.
    + cbn [ren]. apply nfneC_exfalso; [exact (renc_typ _ _ _ _ _ _ Ta wr) | exact (IHB Hp D r cv)].
    + apply tyeq_refl. exact (renc_isty _ _ _ _ _ (nfT_isty _ _ _ _ HB) wr).
  (* types *)
  - (* prop *) intros G A HA Hp D r cv. cbn [ren]. apply nfT_prop. exact (renc_isty _ _ _ _ _ HA (proj1 cv)).
  - (* sort *) intros G A k k0 Hk R Hp D r cv. apply nfT_sort; [exact Hk | exact (redTy_renc _ _ _ _ _ _ R (proj1 cv))].
  - (* pi *) intros G A k kA kB F B vF vB Hk R HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    pose proof (renc_isty _ _ _ _ _ (nfT_isty _ _ _ _ HF) wr) as HiF.
    eapply nfT_pi; [exact Hk | exact R' | exact (IHF Hp D r cv) |].
    exact (IHB ltac:(hpv) _ (upr r) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))).
  - (* sig *) intros G A k kA kB F B vF vB Hk R HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    pose proof (renc_isty _ _ _ _ _ (nfT_isty _ _ _ _ HF) wr) as HiF.
    eapply nfT_sig; [exact Hk | exact R' | exact (IHF Hp D r cv) |].
    exact (IHB ltac:(hpv) _ (upr r) (convi_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))).
  - (* sum *) intros G A k k0 A1 A2 v1 v2 Hk R H1 IH1 H2 IH2 Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    eapply nfT_sum; [exact Hk | exact R' | exact (IH1 Hp D r cv) | exact (IH2 Hp D r cv)].
  - (* id *) intros G A k kA A0 a b vA va vb Hk R HA IHA Ha IHa Hb IHb Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    pose proof (renc_isty _ _ _ _ _ (nfT_isty _ _ _ _ HA) wr) as HiA.
    eapply nfT_id; [exact Hk | exact R' | exact (IHA Hp D r cv) | exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HiA))
                   | exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HiA))].
  - (* unit *) intros G A k Hk R Hp D r cv. apply nfT_unit; [exact Hk | exact (redTy_renc _ _ _ _ _ _ R (proj1 cv))].
  - (* param *) intros G A k kI k0 I vI Hk R HI IHI Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    eapply nfT_param; [exact Hk | exact R' | exact (IHI Hp D r cv)].
  - (* papp *) intros G A k kI k0 F a vF T kn I0 Hk R Hle HnF HF IHF Hkn RT TF Ta Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    destruct (IHF Hp D r cv) as (T' & HF' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (e_inv_param _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) RT') as (I0' & RT'' & EI).
    eapply nfT_papp; [exact Hk | exact R' | exact Hle | apply ren_neutral; exact HnF | exact HF' | exact Hkn | exact RT'' | |].
    + exact (typ_param_conv _ _ _ _ _ _ HpD (renc_typ _ _ _ _ _ _ TF wr) EI).
    + exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Ta wr) EI).
  - (* ne *) intros G A k N v T kn k0 Hk R HN HNp HN' IHN Hkn Hle Hc Hp D r cv. pose proof (proj1 cv) as wr.
    destruct (IHN Hp D r cv) as (T' & HN'' & ET).
    eapply nfT_ne; [exact Hk | exact (redTy_renc _ _ _ _ _ _ R wr) | apply ren_neutral; exact HN
                   | destruct N; cbn; auto | exact HN'' | exact Hkn | exact Hle |].
    eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)].
Qed.

Corollary nfC_wren_id G t A k v E : nfC G t A k v -> haspred G -> wren E (fun n => n) G -> nfC E t A k v.
Proof.
  intros H Hp w. assert (cv : convi E (fun n => n) G) by (split; [exact (wren_wrenc _ _ _ w) | reflexivity]).
  pose proof (proj1 nfC_renci _ _ _ _ _ H Hp E (fun n => n) A cv) as H'. rewrite !ren_id in H'. apply H'.
  apply tyeq_refl. pose proof (c_typ_isty _ _ _ _ Hp (nfC_typ _ _ _ _ _ H)) as HA.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA'. rewrite ren_id in HA'. exact HA'.
Qed.

(** ** Transfer of equations from [¶]-worlds to phase 0 *)

(** Equality in any [¶]-world [E] into which [Γ, ¶] embeds, of terms typed
    in [Γ], holds in [Γ]. *)
Theorem eq_transfer D E a b A k : wren E (fun n => n) (erestr :: D) ->
  typ D a A k -> typ D b A k -> tmeq E a b A k -> tmeq D a b A k.
Proof.
  intros w Ha Hb Eab.
  assert (Hp : haspred (erestr :: D)) by apply hp_here.
  pose proof (wren_haspred _ _ _ w Hp) as HpE.
  pose proof (ty_wkr _ _ _ _ Ha) as Ha'. pose proof (ty_wkr _ _ _ _ Hb) as Hb'.
  destruct (normalise_c _ _ _ _ Hp Ha') as [va Na].
  destruct (normalise_c _ _ _ _ Hp Hb') as [vb Nb].
  pose proof (nfC_wren_id _ _ _ _ _ _ Na Hp w) as NaE.
  pose proof (nfC_wren_id _ _ _ _ _ _ Nb Hp w) as NbE.
  pose proof (proj1 (conv_iff_nf_c _ _ _ _ _ _ HpE NaE (tmeq_typ_r _ _ _ _ _ Eab)) Eab) as NbE'.
  pose proof (proj1 nfC_det _ _ _ _ _ NbE _ _ NbE' (samecls_refl _)) as ->.
  apply eq_contracted_adm; [exact Ha | exact Hb |]. exact (nfC_sound' _ _ _ _ _ _ Hp Na Nb).
Qed.

(** The worlds used below. *)
Lemma wren_restr_flat G : wf G -> wren (elock Mflat :: erestr :: G) (fun n => n) (erestr :: elock Mflat :: G).
Proof.
  intros Hw. repeat split.
  - apply wf_lock, wf_restr, Hw.
  - intros n A k H. rewrite ren_id. apply lookup_restr_inv in H. inversion H; subst.
    apply look_flat. apply cl_restr. assumption.
  - intros _. apply hp_lock, hp_here.
  - intros n A k H. rewrite ren_id. apply cl_flat. apply cl_restr.
    destruct (clookup_cases _ _ _ _ H) as [[L _] | H'].
    + apply lookup_restr_inv in L. inversion L; subst. assumption.
    + cbn in H'. apply clookup_lookup in H'. inversion H'; subst. assumption.
Qed.

Lemma wren_restr_id G : wf G -> wren (erestr :: G) (fun n => n) (erestr :: G).
Proof. intros Hw. pose proof (wren_id _ (wf_restr _ Hw)) as W. exact W. Qed.

(** ** Phase-0 equality of codes passes to [Γ, ¶] and back *)

Lemma code_eq_pc G A B k : ~ haspred G -> tyeq G A B k -> tmeq (erestr :: G) A B (tsort k) (usort k).
Proof. intros Hn E. apply eq_wkr. exact (proj1 (tyeq_code_nopc _ _ _ _ Hn) E). Qed.

(** A code in weak-head normal form at phase c is its own reduct, so its
    normal form is given by [nfcC]. *)
Lemma nfC_code_inv G X k v : whnf phc X -> canonical X -> nfC G X (tsort k) (usort k) v ->
  nfcC G X k v.
Proof.
  intros Hw Hc H. inversion H; subst;
    try match goal with R : redTy _ (tsort _) _ _ |- _ =>
      let R0 := fresh in destruct R as (R0 & _); apply reds_whnf_eq in R0; [|exact Logic.I] end;
    try discriminate.
  - destruct k; discriminate.
  - match goal with R : redTmC _ X ?w _ _ |- _ =>
      let R0 := fresh in destruct R as (R0 & _); pose proof (reds_whnf_eq _ _ _ R0 Hw) as <- end.
    match goal with E : tsort _ = tsort _ |- _ => injection E as <- end. assumption.
  - match goal with R : redTmC _ X ?w _ _ |- _ =>
      let R0 := fresh in destruct R as (R0 & _); pose proof (reds_whnf_eq _ _ _ R0 Hw) as <- end.
    match goal with H : neutral phc X |- _ => destruct H as [_ Hn]; contradiction end.
Qed.

(** ** Equal canonical codes have a common code normal form at [Γ, ¶] *)

Lemma code_nf0 G X Y k : ~ haspred G -> tyeq G X Y k -> whnf phc X -> canonical X -> whnf phc Y -> canonical Y ->
  exists v, nfcC (erestr :: G) X k v /\ nfcC (erestr :: G) Y k v.
Proof.
  intros Hn E HwX HcX HwY HcY.
  destruct (complete_c _ _ _ _ _ (hp_here _) (code_eq_pc _ _ _ _ Hn E)) as (v & NX & NY).
  exists v. split; apply nfC_code_inv; assumption.
Qed.

(** More worlds. *)
Lemma wren_restr_var G F kF : wf G -> isty G F kF ->
  wren (evar F kF :: erestr :: G) (fun n => n) (erestr :: evar F kF :: G).
Proof.
  intros Hw HF. assert (HF' : isty (erestr :: G) F kF) by (apply isty_wkr; exact HF).
  assert (Hl : forall n A k, lookup (erestr :: evar F kF :: G) n A k -> lookup (evar F kF :: erestr :: G) n A k).
  { intros n A k H. apply lookup_restr_inv in H. inversion H; subst.
    - apply look_here.
    - apply look_there. apply look_restr. assumption. }
  repeat split.
  - apply wf_var; [apply wf_restr, Hw | exact HF'].
  - intros n A k H. rewrite ren_id. apply Hl, H.
  - intros _. apply hp_var, hp_here.
  - intros n A k H. rewrite ren_id. apply cl_phase; [apply Hl, clookup_lookup, H | apply hp_var, hp_here].
Qed.

Lemma wren_restr_restr G : wf G -> wren (erestr :: G) (fun n => n) (erestr :: erestr :: G).
Proof.
  intros Hw. repeat split.
  - apply wf_restr, Hw.
  - intros n A k H. rewrite ren_id. apply lookup_restr_inv in H. exact H.
  - intros _. apply hp_here.
  - intros n A k H. rewrite ren_id. apply cl_phase; [| apply hp_here].
    apply lookup_restr_inv. apply clookup_lookup. exact H.
Qed.

Lemma wren_restr_flat_out G : wf G -> wren (erestr :: G) (fun n => n) (erestr :: elock Mflat :: G).
Proof.
  intros Hw. pose proof (wren_restr _ _ _ (wren_flat_out _ Hw)) as W. exact W.
Qed.

(** Typing of a component, moved into [Γ, ¶]. *)
Ltac pc_ty H := exact (ty_wkr _ _ _ _ H).

Ltac noneu := try match goal with H : neutral _ _ |- _ =>
  let H' := fresh in destruct H as [_ H']; exfalso; apply H'; exact Logic.I end.

(** ** Inversion of code normal forms of canonical codes *)

Ltac nfc_inv := intros H; inversion H; subst; noneu; eauto 10.

Lemma nfcC_sort_inv D k0 k v : nfcC D (tsort k0) k v -> v = tsort k0.
Proof. nfc_inv. Qed.

Lemma nfcC_pi_inv D kA kB F B k v : nfcC D (tpi kA kB F B) k v -> exists vF vB, v = tpi kA kB vF vB /\
  nfC D F (tsort kA) (usort kA) vF /\ nfC (evar F kA :: D) B (tsort kB) (usort kB) vB.
Proof. nfc_inv. Qed.

Lemma nfcC_sig_inv D kA kB F B k v : nfcC D (tsig kA kB F B) k v -> exists vF vB, v = tsig kA kB vF vB /\
  nfC D F (tsort kA) (usort kA) vF /\ nfC (evar F kA :: D) B (tsort kB) (usort kB) vB.
Proof. nfc_inv. Qed.

Lemma nfcC_fall_inv D kA kB F B k v : nfcC D (tfall kA kB F B) k v -> exists vF vB, v = tfall kA kB vF vB /\
  nfC D F (tsort kA) (usort kA) vF /\ nfC (evar F kA :: D) B (tsort kB) (usort kB) vB.
Proof. nfc_inv. Qed.

Lemma nfcC_exists_inv D kA kB F B k v : nfcC D (texists kA kB F B) k v -> exists vF vB, v = texists kA kB vF vB /\
  nfC D F (tsort kA) (usort kA) vF /\ nfC (evar F kA :: D) B (tsort kB) (usort kB) vB.
Proof. nfc_inv. Qed.

Lemma nfcC_sum_inv D k0 A1 A2 k v : nfcC D (tsum k0 A1 A2) k v -> exists v1 v2, v = tsum k0 v1 v2 /\
  nfC D A1 (tsort k0) (usort k0) v1 /\ nfC D A2 (tsort k0) (usort k0) v2.
Proof. nfc_inv. Qed.

Lemma nfcC_id_inv D kA A0 a b k v : nfcC D (tid kA A0 a b) k v -> exists vA va vb, v = tid kA vA va vb /\
  nfC D A0 (tsort kA) (usort kA) vA /\ nfC D a A0 kA va /\ nfC D b A0 kA vb.
Proof. nfc_inv. Qed.

Lemma nfcC_closed_inv D k0 A k v : nfcC D (tclosed k0 A) k v -> exists vA, v = tclosed k0 vA /\
  nfC D A (tsort k0) (usort k0) vA.
Proof. nfc_inv. Qed.

Lemma nfcC_sharp_inv D k0 A k v : nfcC D (tsharp k0 A) k v -> exists vA, v = tsharp k0 vA /\
  nfC D A (tsort k0) (usort k0) vA.
Proof. nfc_inv. Qed.

Lemma nfcC_flat_inv D k0 A k v : nfcC D (tflat k0 A) k v -> exists vA, v = tflat k0 vA /\
  nfC (elock Mflat :: D) A (tsort k0) (usort k0) vA.
Proof. nfc_inv. Qed.

Lemma nfcC_open_inv D k0 A k v : nfcC D (topen k0 A) k v -> exists vA, v = topen k0 vA /\
  nfT (erestr :: D) A k0 vA.
Proof. nfc_inv. Qed.

Lemma nfcC_param_inv D kI k0 I k v : nfcC D (tparam kI k0 I) k v -> exists vI, v = tparam kI k0 vI /\
  nfC D I (tsort kI) (usort kI) vI.
Proof. nfc_inv. Qed.

Lemma nfcC_unit_inv D k v : nfcC D tunit k v -> v = tunit.
Proof. nfc_inv. Qed.

Lemma nfcC_empty_inv D k v : nfcC D tempty k v -> v = tempty.
Proof. nfc_inv. Qed.

Lemma nfcC_unitT_inv D k v : nfcC D tunitT k v -> v = tunitT.
Proof. nfc_inv. Qed.

(** ** Injectivity of the code formers at phase 0 *)

Section Inj.
  Variable G : ctx.
  Hypothesis Hn : ~ haspred G.

  Let Hp : haspred (erestr :: G) := hp_here G.

  Ltac start E := destruct (code_nf0 _ _ _ _ Hn E ltac:(cbn; first [exact Logic.I | reflexivity]) Logic.I
    ltac:(cbn; first [exact Logic.I | reflexivity]) Logic.I) as (v & N1 & N2).

  Lemma inj0_sort k0 k1 k : tyeq G (tsort k0) (tsort k1) k -> k0 = k1.
  Proof.
    intros E. start E. rewrite (nfcC_sort_inv _ _ _ _ N1) in N2. apply nfcC_sort_inv in N2.
    injection N2; auto.
  Qed.

  (** A binder former: [Π], [Σ], [∀], [∃]. *)
  Lemma binder_back kA kB F B F' B' vB :
    typ G F (tsort kA) (usort kA) -> typ (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G F' (tsort kA) (usort kA) -> typ (evar F' kA :: G) B' (tsort kB) (usort kB) ->
    tmeq G F F' (tsort kA) (usort kA) ->
    nfC (evar F kA :: erestr :: G) B (tsort kB) (usort kB) vB ->
    nfC (evar F' kA :: erestr :: G) B' (tsort kB) (usort kB) vB ->
    tmeq (evar F kA :: G) B B' (tsort kB) (usort kB).
  Proof.
    intros TF TB TF' TB' EF NB NB'.
    pose proof (decode _ _ _ TF) as HF. pose proof (decode _ _ _ TF') as HF'.
    pose proof (isty_wkr _ _ _ HF) as HFp.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ NB' Hp HFp (tyeq_wkr _ _ _ _ (tyeq_decode _ _ _ _ EF))) as NB''.
    pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) NB NB'') as E.
    eapply eq_transfer; [exact (wren_restr_var _ _ _ (typ_wf _ _ _ _ TF) HF) | exact TB | | exact E].
    exact (typ_ctx_conv _ _ _ _ _ _ _ TB' HF (tyeq_decode _ _ _ _ EF)).
  Qed.

  Lemma comp_back X X' A k v : typ G X A k -> typ G X' A k ->
    nfC (erestr :: G) X A k v -> nfC (erestr :: G) X' A k v -> tmeq G X X' A k.
  Proof.
    intros T T' N N'. apply eq_contracted_adm; [exact T | exact T' |].
    exact (nfC_sound' _ _ _ _ _ _ Hp N N').
  Qed.


  Lemma inj0_pi kA kB F B kA' kB' F' B' k :
    typ G F (tsort kA) (usort kA) -> typ (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G F' (tsort kA') (usort kA') -> typ (evar F' kA' :: G) B' (tsort kB') (usort kB') ->
    tyeq G (tpi kA kB F B) (tpi kA' kB' F' B') k ->
    kA = kA' /\ kB = kB' /\ tmeq G F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: G) B B' (tsort kB) (usort kB).
  Proof. intros TF TB TF' TB' E. start E. 
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ N1) as (vF & vB & -> & NF & NB).
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ N2) as (vF' & vB' & Ev & NF' & NB').
    injection Ev; intros; subst.
    assert (EF : tmeq G F F' (tsort kA') (usort kA')) by (eapply comp_back; eassumption).
    split; [reflexivity | split; [reflexivity | split; [exact EF|]]].
    eapply binder_back; eassumption.
  Qed.

  Lemma inj0_sig kA kB F B kA' kB' F' B' k :
    typ G F (tsort kA) (usort kA) -> typ (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G F' (tsort kA') (usort kA') -> typ (evar F' kA' :: G) B' (tsort kB') (usort kB') ->
    tyeq G (tsig kA kB F B) (tsig kA' kB' F' B') k ->
    kA = kA' /\ kB = kB' /\ tmeq G F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: G) B B' (tsort kB) (usort kB).
  Proof. intros TF TB TF' TB' E. start E. 
    destruct (nfcC_sig_inv _ _ _ _ _ _ _ N1) as (vF & vB & -> & NF & NB).
    destruct (nfcC_sig_inv _ _ _ _ _ _ _ N2) as (vF' & vB' & Ev & NF' & NB').
    injection Ev; intros; subst.
    assert (EF : tmeq G F F' (tsort kA') (usort kA')) by (eapply comp_back; eassumption).
    split; [reflexivity | split; [reflexivity | split; [exact EF|]]].
    eapply binder_back; eassumption.
  Qed.

  Lemma inj0_fall kA kB F B kA' kB' F' B' k :
    typ G F (tsort kA) (usort kA) -> typ (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G F' (tsort kA') (usort kA') -> typ (evar F' kA' :: G) B' (tsort kB') (usort kB') ->
    tyeq G (tfall kA kB F B) (tfall kA' kB' F' B') k ->
    kA = kA' /\ kB = kB' /\ tmeq G F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: G) B B' (tsort kB) (usort kB).
  Proof. intros TF TB TF' TB' E. start E. 
    destruct (nfcC_fall_inv _ _ _ _ _ _ _ N1) as (vF & vB & -> & NF & NB).
    destruct (nfcC_fall_inv _ _ _ _ _ _ _ N2) as (vF' & vB' & Ev & NF' & NB').
    injection Ev; intros; subst.
    assert (EF : tmeq G F F' (tsort kA') (usort kA')) by (eapply comp_back; eassumption).
    split; [reflexivity | split; [reflexivity | split; [exact EF|]]].
    eapply binder_back; eassumption.
  Qed.

  Lemma inj0_exists kA kB F B kA' kB' F' B' k :
    typ G F (tsort kA) (usort kA) -> typ (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G F' (tsort kA') (usort kA') -> typ (evar F' kA' :: G) B' (tsort kB') (usort kB') ->
    tyeq G (texists kA kB F B) (texists kA' kB' F' B') k ->
    kA = kA' /\ kB = kB' /\ tmeq G F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: G) B B' (tsort kB) (usort kB).
  Proof. intros TF TB TF' TB' E. start E. 
    destruct (nfcC_exists_inv _ _ _ _ _ _ _ N1) as (vF & vB & -> & NF & NB).
    destruct (nfcC_exists_inv _ _ _ _ _ _ _ N2) as (vF' & vB' & Ev & NF' & NB').
    injection Ev; intros; subst.
    assert (EF : tmeq G F F' (tsort kA') (usort kA')) by (eapply comp_back; eassumption).
    split; [reflexivity | split; [reflexivity | split; [exact EF|]]].
    eapply binder_back; eassumption.
  Qed.

  Lemma inj0_sum k0 A1 A2 k0' A1' A2' k :
    typ G A1 (tsort k0) (usort k0) -> typ G A2 (tsort k0) (usort k0) ->
    typ G A1' (tsort k0') (usort k0') -> typ G A2' (tsort k0') (usort k0') ->
    tyeq G (tsum k0 A1 A2) (tsum k0' A1' A2') k ->
    k0 = k0' /\ tmeq G A1 A1' (tsort k0) (usort k0) /\ tmeq G A2 A2' (tsort k0) (usort k0).
  Proof.
    intros T1 T2 T1' T2' E. start E.
    destruct (nfcC_sum_inv _ _ _ _ _ _ N1) as (v1 & v2 & -> & M1 & M2).
    destruct (nfcC_sum_inv _ _ _ _ _ _ N2) as (v1' & v2' & Ev & M1' & M2').
    injection Ev; intros; subst.
    split; [reflexivity | split; eapply comp_back; eassumption].
  Qed.

  Lemma inj0_id kA A0 a b kA' A0' a' b' k :
    typ G A0 (tsort kA) (usort kA) -> typ G a A0 kA -> typ G b A0 kA ->
    typ G A0' (tsort kA') (usort kA') -> typ G a' A0' kA' -> typ G b' A0' kA' ->
    tyeq G (tid kA A0 a b) (tid kA' A0' a' b') k ->
    kA = kA' /\ tmeq G A0 A0' (tsort kA) (usort kA) /\ tmeq G a a' A0 kA /\ tmeq G b b' A0 kA.
  Proof.
    intros TA Ta Tb TA' Ta' Tb' E. start E.
    destruct (nfcC_id_inv _ _ _ _ _ _ _ N1) as (vA & va & vb & -> & MA & Ma & Mb).
    destruct (nfcC_id_inv _ _ _ _ _ _ _ N2) as (vA' & va' & vb' & Ev & MA' & Ma' & Mb').
    injection Ev; intros; subst.
    assert (EA : tmeq G A0 A0' (tsort kA') (usort kA')) by (eapply comp_back; eassumption).
    pose proof (tyeq_decode _ _ _ _ EA) as EA'.
    split; [reflexivity | split; [exact EA|]].
    split; eapply comp_back; try eassumption.
    - eapply ty_conv; [eassumption | apply tyeq_sym; exact EA'].
    - eapply nfC_conv; [eassumption | exact Hp | apply tyeq_wkr, tyeq_sym, EA'].
    - eapply ty_conv; [eassumption | apply tyeq_sym; exact EA'].
    - eapply nfC_conv; [eassumption | exact Hp | apply tyeq_wkr, tyeq_sym, EA'].
  Qed.

  Lemma inj0_closed k0 A k0' A' k :
    typ G A (tsort k0) (usort k0) -> typ G A' (tsort k0') (usort k0') ->
    tyeq G (tclosed k0 A) (tclosed k0' A') k -> k0 = k0' /\ tmeq G A A' (tsort k0) (usort k0).
  Proof.
    intros T T' E. start E.
    destruct (nfcC_closed_inv _ _ _ _ _ N1) as (vA & -> & M).
    destruct (nfcC_closed_inv _ _ _ _ _ N2) as (vA' & Ev & M').
    injection Ev; intros; subst. split; [reflexivity | eapply comp_back; eassumption].
  Qed.

  Lemma inj0_sharp k0 A k0' A' k :
    typ G A (tsort k0) (usort k0) -> typ G A' (tsort k0') (usort k0') ->
    tyeq G (tsharp k0 A) (tsharp k0' A') k -> k0 = k0' /\ tmeq G A A' (tsort k0) (usort k0).
  Proof.
    intros T T' E. start E.
    destruct (nfcC_sharp_inv _ _ _ _ _ N1) as (vA & -> & M).
    destruct (nfcC_sharp_inv _ _ _ _ _ N2) as (vA' & Ev & M').
    injection Ev; intros; subst. split; [reflexivity | eapply comp_back; eassumption].
  Qed.

  Lemma inj0_param kI k0 I kI' k0' I' k :
    typ G I (tsort kI) (usort kI) -> typ G I' (tsort kI') (usort kI') ->
    tyeq G (tparam kI k0 I) (tparam kI' k0' I') k -> kI = kI' /\ k0 = k0' /\ tmeq G I I' (tsort kI) (usort kI).
  Proof.
    intros T T' E. start E.
    destruct (nfcC_param_inv _ _ _ _ _ _ N1) as (vI & -> & M).
    destruct (nfcC_param_inv _ _ _ _ _ _ N2) as (vI' & Ev & M').
    injection Ev; intros; subst. split; [reflexivity | split; [reflexivity | eapply comp_back; eassumption]].
  Qed.

  (** [♭]: the components are equal in the [♭]-locked world. *)
  Lemma inj0_flat k0 A k0' A' k :
    typ (elock Mflat :: G) A (tsort k0) (usort k0) -> typ (elock Mflat :: G) A' (tsort k0') (usort k0') ->
    tyeq G (tflat k0 A) (tflat k0' A') k -> k0 = k0' /\ tmeq (elock Mflat :: G) A A' (tsort k0) (usort k0).
  Proof.
    intros T T' E. start E.
    destruct (nfcC_flat_inv _ _ _ _ _ N1) as (vA & -> & M).
    destruct (nfcC_flat_inv _ _ _ _ _ N2) as (vA' & Ev & M').
    injection Ev; intros; subst. split; [reflexivity|].
    eapply eq_transfer; [exact (wren_restr_flat _ (wf_inv_lock _ _ (typ_wf _ _ _ _ T))) | exact T | exact T' |].
    eapply nfC_sound'; [apply hp_lock, Hp | eassumption | eassumption].
  Qed.

  (** [○]: the components are equal as types at [Γ, ¶] (the code [○A]
      depends only on the type [A] under [¶]). *)
  Lemma inj0_open k0 A k0' A' k :
    tyeq G (topen k0 A) (topen k0' A') k -> k0 = k0' /\ tyeq (erestr :: G) A A' k0.
  Proof.
    intros E. start E.
    destruct (nfcC_open_inv _ _ _ _ _ N1) as (vA & -> & M).
    destruct (nfcC_open_inv _ _ _ _ _ N2) as (vA' & Ev & M').
    injection Ev; intros; subst. split; [reflexivity|].
    pose proof (nfT_sound _ _ _ _ _ (hp_restr _ Hp) M M') as E'.
    pose proof (ren_tyeq _ _ _ _ _ _ E' (wren_restr_restr _ (tyeq_wf _ _ _ _ E))) as E''.
    rewrite !ren_id in E''. exact E''.
  Qed.
End Inj.

(** ** No-confusion of the code formers at phase 0 *)

Definition chead (t : tm) : nat :=
  match t with
  | tsort _ => 1 | tpi _ _ _ _ => 2 | tsig _ _ _ _ => 3 | tsum _ _ _ => 4 | tid _ _ _ _ => 5
  | tunit => 6 | tempty => 7 | tunitT => 8 | tflat _ _ => 9 | tsharp _ _ => 10 | topen _ _ => 11
  | tclosed _ _ => 12 | tfall _ _ _ _ => 13 | texists _ _ _ _ => 14 | tparam _ _ _ => 15
  | _ => 0
  end.

Lemma nfcC_head D X k v : nfcC D X k v -> canonical X -> chead v = chead X.
Proof.
  intros H Hc. destruct H; try reflexivity.
  match goal with H : neutral _ _ |- _ => destruct H as [_ H]; contradiction end.
Qed.

Theorem noconf0 G X Y k : ~ haspred G -> tyeq G X Y k -> whnf phc X -> canonical X -> whnf phc Y -> canonical Y ->
  chead X = chead Y.
Proof.
  intros Hn E HwX HcX HwY HcY. destruct (code_nf0 _ _ _ _ Hn E HwX HcX HwY HcY) as (v & N1 & N2).
  rewrite <- (nfcC_head _ _ _ _ N1 HcX). exact (nfcC_head _ _ _ _ N2 HcY).
Qed.

(** ** Injectivity of [box] and [a♭] at the level of terms *)

(** [box a ≡ box b : ○A] gives [a ≡ b : A] under [¶]. *)
Lemma box_inj0 G a b A k : typ (erestr :: G) a A k -> typ (erestr :: G) b A k ->
  tmeq G (tbox a) (tbox b) (topen k A) k -> tmeq (erestr :: G) a b A k.
Proof.
  intros Ta Tb E. pose proof (hp_here G) as Hp. pose proof (typ_isty _ _ _ _ Ta) as HA.
  eapply eq_trans; [apply eq_sym; exact (open_beta _ _ _ _ Ta Hp)|].
  eapply eq_trans; [exact (cong_unbox _ _ _ _ _ (eq_wkr _ _ _ _ _ E) Hp HA)|].
  exact (open_beta _ _ _ _ Tb Hp).
Qed.

Lemma wren_restr_flat_in G : wf G -> wren (elock Mflat :: erestr :: G) (fun n => n) (elock Mflat :: G).
Proof. intros Hw. exact (wren_lock Mflat _ _ _ (wren_wkr _ Hw)). Qed.

(** [a♭ ≡ b♭ : ♭A] gives [a ≡ b : A] in the [♭]-locked world. *)
Lemma fint_inj0 G a b A k : ~ haspred G -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
  tmeq G (tfint a) (tfint b) (tflat k A) k -> tmeq (elock Mflat :: G) a b A k.
Proof.
  intros Hn Ta Tb E. pose proof (hp_here G) as Hp.
  pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ Ta)) as Hw.
  eapply eq_transfer; [exact (wren_restr_flat_out _ Hw) | exact Ta | exact Tb |].
  pose proof (wren_restr_flat_in _ Hw) as W.
  pose proof (ren_typ _ _ _ _ _ _ Ta W) as Ta1. pose proof (ren_typ _ _ _ _ _ _ Tb W) as Tb1.
  rewrite !ren_id in Ta1, Tb1.
  pose proof (typ_isty _ _ _ _ Ta1) as HA1. pose proof (isty_code _ _ _ HA1) as TA1.
  pose proof (ty_wkr _ _ _ _ (typ_flat_out _ _ _ _ Ta)) as Ta0.
  pose proof (ty_wkr _ _ _ _ (typ_flat_out _ _ _ _ Tb)) as Tb0.
  pose proof (isty_code _ _ _ (isty_wkr _ _ _ (isty_flat_out _ _ _ (typ_isty _ _ _ _ Ta)))) as TA0.
  pose proof (tyeq_st_flat _ _ _ Hp TA1 TA0) as EF.
  pose proof (ty_conv _ _ _ _ _ Ta0 (tyeq_sym _ _ _ _ EF)) as Ta2.
  pose proof (ty_conv _ _ _ _ _ Tb0 (tyeq_sym _ _ _ _ EF)) as Tb2.
  eapply eq_conv; [| exact EF].
  eapply eq_trans; [apply eq_sym; exact (st_fint_adm _ _ _ _ Hp HA1 Ta1 Ta2)|].
  eapply eq_trans; [exact (eq_wkr _ _ _ _ _ E)|].
  exact (st_fint_adm _ _ _ _ Hp HA1 Tb1 Tb2).
Qed.

(** The path eliminated by [H]: equal boxes of crisp terms have equal
    contents in the [♭]-locked world. *)
Lemma Hpath_inj0 G a b A k : ~ haspred G -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
  tmeq G (tfint (tbox a)) (tfint (tbox b)) (tflat k (topen k A)) k -> tmeq (elock Mflat :: G) a b A k.
Proof.
  intros Hn Ta Tb E. pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ Ta)) as Hw.
  pose proof (ty_wkr _ _ _ _ Ta) as Ta'. pose proof (ty_wkr _ _ _ _ Tb) as Tb'.
  pose proof (ty_box _ _ _ _ Ta') as Ba. pose proof (ty_box _ _ _ _ Tb') as Bb.
  assert (Hn' : ~ haspred (elock Mflat :: G)) by (intros H; apply Hn; inversion H; assumption).
  pose proof (fint_inj0 _ _ _ _ _ Hn Ba Bb E) as E1.
  pose proof (box_inj0 _ _ _ _ _ Ta' Tb' E1) as E2.
  apply eq_contracted_adm; assumption.
Qed.

(** ** Phase-0 equality is decided by layer C

    At any context, two terms typed at the same type are equal iff their
    normal forms at [Γ, ¶] coincide; at a context without [¶] the same
    holds for types, through their codes. In particular the code normal
    form at [Γ, ¶] is a complete invariant of phase-0 types, and so is its
    head ([chead]): a type whose code normal form has a neutral head is
    equal to no canonical code. *)

Theorem tmeq0_iff_nf G a b A k v : typ G a A k -> typ G b A k -> nfC (erestr :: G) a A k v ->
  (tmeq G a b A k <-> nfC (erestr :: G) b A k v).
Proof.
  intros Ta Tb Na. split.
  - intros E. exact (proj1 (conv_iff_nf_c _ _ _ _ _ _ (hp_here _) Na (ty_wkr _ _ _ _ Tb)) (eq_wkr _ _ _ _ _ E)).
  - intros Nb. apply eq_contracted_adm; [exact Ta | exact Tb |]. exact (nfC_sound' _ _ _ _ _ _ (hp_here _) Na Nb).
Qed.

Theorem tyeq0_iff_nf G A B k v : ~ haspred G -> isty G A k -> isty G B k ->
  nfC (erestr :: G) A (tsort k) (usort k) v ->
  (tyeq G A B k <-> nfC (erestr :: G) B (tsort k) (usort k) v).
Proof.
  intros Hn HA HB NA. rewrite (tyeq_code_nopc _ _ _ _ Hn).
  exact (tmeq0_iff_nf _ _ _ _ _ _ (isty_code _ _ _ HA) (isty_code _ _ _ HB) NA).
Qed.

(** A type equal at phase 0 to a canonical code has a code normal form
    with that code's head. *)
Theorem chead_invariant G A X k v : ~ haspred G -> tyeq G A X k -> whnf phc X -> canonical X ->
  nfC (erestr :: G) A (tsort k) (usort k) v -> chead v = chead X.
Proof.
  intros Hn E HwX HcX NA.
  pose proof (proj1 (tyeq0_iff_nf _ _ _ _ _ Hn (tyeq_isty_l _ _ _ _ E) (tyeq_isty_r _ _ _ _ E) NA) E) as NX.
  exact (nfcC_head _ _ _ _ (nfC_code_inv _ _ _ _ HwX HcX NX) HcX).
Qed.
