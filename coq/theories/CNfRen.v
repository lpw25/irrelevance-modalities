(** * Normal forms at [¶]-worlds are invariant under conversion.

    A conversion is a conversion renaming ([wrenc]) that is the identity,
    in both directions: it sends each variable to itself at an equal type.
    With a conversion of the type, this covers context conversion and type
    conversion at once. The structure of the converted types comes from
    layer S ([NEInv]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NValid NFundMain NEInv CTy CNf CNfDet CNfAux.

(** ** Conversions *)

Definition convc (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wrenc D r G /\ wrenc G r D /\ forall n, r n = n.

Lemma convc_ren D r G t : convc D r G -> ren r t = t.
Proof. intros (_ & _ & Hr). rewrite (ren_ext t r (fun n => n) Hr). apply ren_id. Qed.

Lemma convc_id G : wf G -> convc G (fun n => n) G.
Proof. intros Hw. split; [|split]; [exact (wrenc_id _ Hw) | exact (wrenc_id _ Hw) | reflexivity]. Qed.

Lemma convc_restr G D r : convc D r G -> convc (erestr :: D) r (erestr :: G).
Proof. intros (w1 & w2 & Hr). split; [|split]; [exact (wrenc_restr _ _ _ w1) | exact (wrenc_restr _ _ _ w2) | exact Hr]. Qed.

Lemma convc_ext A A' k G D r : haspred G -> convc D r G -> isty D A' k -> tyeq D A' (ren r A) k ->
  convc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros Hp (w1 & w2 & Hr) HA E. pose proof (conj w1 (conj w2 Hr)) as cv. split; [|split].
  - exact (wrenc_ext _ _ _ _ _ _ w1 HA E).
  - pose proof (renc_tyeq _ _ _ _ _ _ E w2) as E'.
    rewrite (convc_ren _ _ _ A' cv), !(convc_ren _ _ _ _ cv) in E'.
    pose proof (c_tyeq_isty _ _ _ _ Hp E') as [_ HA0].
    apply (wrenc_ext _ _ _ _ _ _ w2 HA0).
    rewrite (convc_ren _ _ _ A' cv). apply tyeq_sym. exact E'.
  - intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.

Lemma convc_lock m G D r : convc D r G -> convc (elock m :: D) r (elock m :: G).
Proof. intros (w1 & w2 & Hr). split; [|split]; [exact (wrenc_lock m _ _ _ w1) | exact (wrenc_lock m _ _ _ w2) | exact Hr]. Qed.

Lemma convc_cext A A' k G D r : haspred G -> convc D r G -> isty (elock Mflat :: D) A' k ->
  tyeq (elock Mflat :: D) A' (ren r A) k -> convc (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros Hp (w1 & w2 & Hr) HA E. pose proof (conj w1 (conj w2 Hr)) as cv. split; [|split].
  - exact (wrenc_cext _ _ _ _ _ _ w1 HA E).
  - pose proof (renc_tyeq _ _ _ _ _ _ E (wrenc_lock Mflat _ _ _ w2)) as E'.
    rewrite (convc_ren _ _ _ A' cv), !(convc_ren _ _ _ _ cv) in E'.
    pose proof (c_tyeq_isty _ _ _ _ (hp_lock Mflat _ Hp) E') as [_ HA0].
    apply (wrenc_cext _ _ _ _ _ _ w2 HA0).
    rewrite (convc_ren _ _ _ A' cv). apply tyeq_sym. exact E'.
  - intros [|n]; cbn; [reflexivity | rewrite Hr; reflexivity].
Qed.

(** ** Auxiliary facts *)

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
  destruct 1; cbn; [apply neDataC_ne, ren_neutral; assumption | apply neDataC_sum | apply neDataC_id | apply neDataC_param].
Qed.

Lemma neDataC_inv D A A' X k : haspred D -> notP k -> neDataC X -> redTy D A X k -> tyeq D A A' k ->
  exists X', redTy D A' X' k /\ neDataC X'.
Proof.
  intros Hp Hk HX R E. destruct HX as [N HN | k0 A1 A2 | kA A0 a b | kI k0 I0].
  - destruct (e_inv_ne _ _ _ _ _ Hp Hk E R HN) as (N' & R' & HN' & _). exists N'. split; [exact R' | constructor; exact HN'].
  - destruct (e_inv_sum _ _ _ _ _ _ _ Hp Hk E R) as (A1' & A2' & R' & _). exists (tsum k0 A1' A2').
    split; [exact R' | apply neDataC_sum].
  - destruct (e_inv_id _ _ _ _ _ _ _ _ Hp Hk E R) as (A0' & a' & b' & R' & _). exists (tid kA A0' a' b').
    split; [exact R' | apply neDataC_id].
  - destruct (e_inv_param _ _ _ _ _ _ _ Hp Hk E R) as (I' & R' & _). exists (tparam kI k0 I').
    split; [exact R' | apply neDataC_param].
Qed.

Ltac hpv := match goal with |- haspred ?G => tryif is_evar G then fail else (repeat apply hp_var; assumption) end.

Lemma isty_nfC_code G A k v : nfC G A (tsort k) (usort k) v -> isty G A k.
Proof. intros H. apply decode. exact (nfC_typ _ _ _ _ _ H). Qed.

(** The type of a parameterised family, converted with its domain. *)
Lemma typ_param_conv D F kI k I I' : haspred D -> typ D F (tparam kI k I) (kpi kI (usort k)) -> tyeq D I I' kI ->
  typ D F (tparam kI k I') (kpi kI (usort k)).
Proof. intros Hp HF E. exact (ty_conv _ _ _ _ _ HF (tyeq_param_c _ Hp _ _ _ _ E)). Qed.

Lemma nfT_isty_Jctx G A kA B kB v : nfT (Jctx G A kA) B kB v -> isty G A kA.
Proof.
  intros H. pose proof (isty_wf _ _ _ (nfT_isty _ _ _ _ H)) as Hw. unfold Jctx in Hw.
  destruct (wf_inv_var _ _ _ Hw) as [Hw1 _]. destruct (wf_inv_var _ _ _ Hw1) as [Hw2 _].
  exact (proj2 (wf_inv_var _ _ _ Hw2)).
Qed.

Lemma convc_Jctx G D r A kA : haspred G -> convc D r G -> isty G A kA ->
  convc (Jctx D (ren r A) kA) (upr_n 3 r) (Jctx G A kA).
Proof.
  intros Hp cv HA. pose proof (proj1 cv) as wr. unfold Jctx. cbn [upr_n].
  pose proof (renc_isty _ _ _ _ _ HA wr) as HA'.
  pose proof (convc_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as c1.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HA') HA') as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA' (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (c2 : convc (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r)) (evar (wk A) kA :: evar A kA :: G)).
  { apply convc_ext; [apply hp_var; exact Hp | exact c1 | exact HA1 | rewrite ren_wk; exact (tyeq_refl _ _ _ HA1)]. }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HA1 (wren_wk1 _ _ _ Hw2)) as HA2.
  assert (Hv1 : typ (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (tvar 1) (wk (wk (ren r A))) kA).
  { apply ty_var; [exact Hw2 | apply look_there; apply look_here]. }
  assert (Hv0 : typ (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (tvar 0) (wk (wk (ren r A))) kA).
  { apply ty_var; [exact Hw2 | apply look_here]. }
  pose proof (isty_id_c _ _ _ _ _ HA2 Hv1 Hv0) as HI.
  apply convc_ext; [repeat apply hp_var; exact Hp | exact c2 | exact HI |].
  cbn [ren upr]. rewrite ren_wk_wk. exact (tyeq_refl _ _ _ HI).
Qed.

(** The context of a constancy premise, renamed. *)
Lemma wrenc_lctx_conv G D r A A' kA : wrenc D r G -> isty D A' kA -> tyeq D A' (ren r A) kA ->
  wrenc (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: D) (upr (upr r))
        (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros wr HA' E. pose proof (wrenc_ext A _ _ _ _ _ wr HA' E) as w1.
  pose proof (isty_wk _ _ _ _ _ HA' HA') as HA1.
  apply wrenc_restr, wrenc_lock. apply wrenc_ext; [exact w1 | exact HA1 |].
  rewrite <- wk_ren. exact (tyeq_wk _ _ _ _ _ _ E HA').
Qed.

Lemma wrenc_lctx G D r A kA : wrenc D r G -> isty G A kA ->
  wrenc (erestr :: elock Msharp :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r))
        (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros wr HA. pose proof (renc_isty _ _ _ _ _ HA wr) as HAr.
  exact (wrenc_lctx_conv _ _ _ _ _ _ wr HAr (tyeq_refl _ _ _ HAr)).
Qed.

(** ** The invariance theorem *)

Theorem nfC_renc :
  (forall G t A k v, nfC G t A k v -> haspred G -> forall D r A', convc D r G -> tyeq D A' (ren r A) k ->
     nfC D (ren r t) A' k (ren r v)) /\
  (forall G w k' v, nfcC G w k' v -> haspred G -> forall D r, convc D r G -> nfcC D (ren r w) k' (ren r v)) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G -> forall D r, convc D r G ->
     exists T', nfneC D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn) /\
  (forall G A k v, nfT G A k v -> haspred G -> forall D r, convc D r G -> nfT D (ren r A) k (ren r v)).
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
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (convc_ext _ _ _ _ _ _ Hp cv HF' (tyeq_sym _ _ _ _ EF))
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
    pose proof (convc_ext _ _ _ _ _ _ Hp cv HI' (tyeq_sym _ _ _ _ EI)) as cv1.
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
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* fall *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Cs Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ (tyeq_wf _ _ _ _ Cs))) as HwA.
    assert (eA : wk (ren r F) = ren (upr r) (wk F)) by (rewrite ren_wk; reflexivity).
    pose proof (wrenc_up (wk F) _ kA _ _ (upr r) (RenCtxC_all _ HwA)
                  (proj1 (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))) eA) as w1'.
    pose proof (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ w1')) as W2.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs W2) as Cs'. rewrite ren_wk, ren_uprS_wk_ren in Cs'.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) | | exact Cs'].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* exists *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Cs Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfC_code _ _ _ _ HF) wr) as HiF.
    pose proof (wf_inv_lock _ _ (wf_inv_restr _ (tyeq_wf _ _ _ _ Cs))) as HwA.
    assert (eA : wk (ren r F) = ren (upr r) (wk F)) by (rewrite ren_wk; reflexivity).
    pose proof (wrenc_up (wk F) _ kA _ _ (upr r) (RenCtxC_all _ HwA)
                  (proj1 (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))) eA) as w1'.
    pose proof (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ w1')) as W2.
    pose proof (renc_tyeq _ _ _ _ _ _ Cs W2) as Cs'. rewrite ren_wk, ren_uprS_wk_ren in Cs'.
    cbn [ren]. constructor; [exact Hle | exact (IHF Hp D r (tsort kA) cv (tyeq_refl_usort _ _ HwD)) | | exact Cs'].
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
  - (* open *) intros G k0 A0 k' vA Hle TA HA IHA Hp D r cv. pose proof (proj1 cv) as wr.
    cbn [ren]. constructor; [exact Hle | exact (renc_typ _ _ _ _ _ _ TA (wrenc_restr _ _ _ wr)) |].
    exact (IHA (hp_here _) _ r (convc_restr _ _ _ cv)).
  - (* closed *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|]. exact (IHA Hp D r _ cv (tyeq_refl_usort _ _ HwD)).
  - (* flat *) intros G k0 A0 k' vA Hle HA IHA Hp D r cv. pose proof (proj1 cv) as wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact Hle|].
    exact (IHA (hp_lock _ _ Hp) _ r _ (convc_lock Mflat _ _ _ cv) (tyeq_refl_usort _ _ (wf_lock _ _ HwD))).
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
    + exact (IHC ltac:(hpv) _ _ (convc_ext (tsum k A B) _ _ _ _ _ Hp cv HiS (tyeq_refl _ _ _ HiS))).
    + pose proof (convc_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ Hl)) (proj1 w1)) as Hi1.
      rewrite ren_sinl in Hi1. specialize (IHl ltac:(hpv) _ _ (subst (sinlI k) (ren (upr r) C)) w1).
      rewrite ren_sinl in IHl. exact (IHl (tyeq_refl _ _ _ Hi1)).
    + pose proof (convc_ext B _ _ _ _ _ Hp cv HB' (tyeq_refl _ _ _ HB')) as w1.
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
    + pose proof (convc_Jctx _ _ _ _ _ Hp cv (nfT_isty_Jctx _ _ _ _ _ _ HB)) as cvJ.
      exact (IHB ltac:(unfold Jctx; hpv) _ _ cvJ).
    + pose proof (convc_ext A _ _ _ _ _ Hp cv HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ Hd)) (proj1 w1)) as Hi1.
      rewrite ren_reflinst in Hi1. specialize (IHd ltac:(hpv) _ _ (reflinst kA (ren (upr_n 3 r) B)) w1).
      rewrite ren_reflinst in IHd. exact (IHd (tyeq_refl _ _ _ Hi1)).
    + exact (IHa Hp D r _ cv (tyeq_refl _ _ _ HA')).
    + exact (IHb Hp D r _ cv (tyeq_refl _ _ _ HA')).
  - (* H *) intros G k A a b e ve T kn X x y va He IHe Hkn RT Hc Te HA Tb Ha IHa Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (wrenc_hpc _ _ _ wr Hp) as HpD.
    pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    destruct (IHe Hp D r cv) as (T' & He' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (e_inv_id _ _ _ _ _ _ _ _ HpD Hkn (tyeq_sym _ _ _ _ ET) RT') as (X' & x' & y' & RT'' & EX & _ & _).
    assert (Hc' : tyeqk D T' (tid k (tflat k (topen k (ren r A))) (tfint (tbox (ren r a))) (tfint (tbox (ren r b)))) kn).
    { eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ Hc wr)]. }
    pose proof (IHa (hp_lock _ _ Hp) _ r X' (convc_lock Mflat _ _ _ cv) (tyeq_flat_in _ _ _ _ HpD (tyeq_sym _ _ _ _ EX))) as Ha'.
    exists T'. split; [| exact ET].
    eapply nfneC_H; [exact He' | exact Hkn | exact RT'' | exact Hc' | exact (renc_typ _ _ _ _ _ _ Te wr)
                    | exact (renc_isty _ _ _ _ _ HA wrf) | exact (renc_typ _ _ _ _ _ _ Tb wrf) | exact Ha'].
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
    exact (IHB ltac:(hpv) _ (upr r) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))).
  - (* sig *) intros G A k kA kB F B vF vB Hk R HF IHF HB IHB Hp D r cv. pose proof (proj1 cv) as wr.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R' |- *.
    pose proof (renc_isty _ _ _ _ _ (nfT_isty _ _ _ _ HF) wr) as HiF.
    eapply nfT_sig; [exact Hk | exact R' | exact (IHF Hp D r cv) |].
    exact (IHB ltac:(hpv) _ (upr r) (convc_ext _ _ _ _ _ _ Hp cv HiF (tyeq_refl _ _ _ HiF))).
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

(** ** Special cases *)

Corollary nfC_renc' G t A k v D r A' : nfC G t A k v -> haspred G -> convc D r G -> tyeq D A' (ren r A) k ->
  nfC D (ren r t) A' k (ren r v).
Proof. intros H Hp w E. exact (proj1 nfC_renc _ _ _ _ _ H Hp _ _ _ w E). Qed.

Corollary nfneC_renc G n v T kn D r : nfneC G n v T kn -> haspred G -> convc D r G ->
  exists T', nfneC D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn.
Proof. intros H Hp w. exact (proj1 (proj2 (proj2 nfC_renc)) _ _ _ _ _ H Hp _ _ w). Qed.

Corollary nfcC_renc G w k v D r : nfcC G w k v -> haspred G -> convc D r G -> nfcC D (ren r w) k (ren r v).
Proof. intros H Hp wr. exact (proj1 (proj2 nfC_renc) _ _ _ _ H Hp _ _ wr). Qed.

Corollary nfT_renc G A k v D r : nfT G A k v -> haspred G -> convc D r G -> nfT D (ren r A) k (ren r v).
Proof. intros H Hp wr. exact (proj2 (proj2 (proj2 nfC_renc)) _ _ _ _ H Hp _ _ wr). Qed.

(** Conversion of the type. *)
Corollary nfC_conv G t A A' k v : nfC G t A k v -> haspred G -> tyeq G A A' k -> nfC G t A' k v.
Proof.
  intros H Hp E. pose proof (nfC_renc' _ _ _ _ _ G (fun n => n) A' H Hp (convc_id _ (tyeq_wf _ _ _ _ E))) as H'.
  rewrite !ren_id in H'. apply H'. apply tyeq_sym. exact E.
Qed.

(** Context conversion at the head. *)
Corollary nfC_ctx G F F' kF t A k v : nfC (evar F kF :: G) t A k v -> haspred G -> isty G F' kF -> tyeq G F' F kF ->
  nfC (evar F' kF :: G) t A k v.
Proof.
  intros H Hp HF E.
  assert (w : convc (evar F' kF :: G) (upr (fun n => n)) (evar F kF :: G)).
  { apply convc_ext; [exact Hp | exact (convc_id _ (isty_wf _ _ _ HF)) | exact HF | rewrite ren_id; exact E]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ A H (hp_var _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'. apply H'.
  apply tyeq_refl. pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_var _ _ _ Hp) (nfC_typ _ _ _ _ _ H)) (proj1 w)) as Hi.
  rewrite ren_upr_id' in Hi. exact Hi.
Qed.

Corollary nfT_ctx G F F' kF A k v : nfT (evar F kF :: G) A k v -> haspred G -> isty G F' kF -> tyeq G F' F kF ->
  nfT (evar F' kF :: G) A k v.
Proof.
  intros H Hp HF E.
  assert (w : convc (evar F' kF :: G) (upr (fun n => n)) (evar F kF :: G)).
  { apply convc_ext; [exact Hp | exact (convc_id _ (isty_wf _ _ _ HF)) | exact HF | rewrite ren_id; exact E]. }
  pose proof (nfT_renc _ _ _ _ _ _ H (hp_var _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'. exact H'.
Qed.

(** Context conversion at a crisp head. *)
Corollary nfC_cctx G F F' kF t A k v : nfC (ecrisp F kF :: G) t A k v -> haspred G -> isty (elock Mflat :: G) F' kF ->
  tyeq (elock Mflat :: G) F' F kF -> nfC (ecrisp F' kF :: G) t A k v.
Proof.
  intros H Hp HF E.
  assert (w : convc (ecrisp F' kF :: G) (upr (fun n => n)) (ecrisp F kF :: G)).
  { apply convc_cext; [exact Hp | exact (convc_id _ (wf_inv_lock _ _ (isty_wf _ _ _ HF))) | exact HF | rewrite ren_id; exact E]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ A H (hp_crisp _ _ _ Hp) w) as H'. rewrite !ren_upr_id' in H'. apply H'.
  apply tyeq_refl. pose proof (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ (hp_crisp _ _ _ Hp) (nfC_typ _ _ _ _ _ H)) (proj1 w)) as Hi.
  rewrite ren_upr_id' in Hi. exact Hi.
Qed.

(** Context conversion at two heads. *)
Corollary nfC_ctx2 G A A2 B B2 kA k t T T' kT v : nfC (evar B2 k :: evar A2 kA :: G) t T kT v -> haspred G ->
  isty G A kA -> isty (evar A kA :: G) B k -> tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  tyeq (evar B k :: evar A kA :: G) T' T kT -> nfC (evar B k :: evar A kA :: G) t T' kT v.
Proof.
  intros H Hp HA HB EA EB ET. pose proof (isty_wf _ _ _ HA) as Hw.
  assert (c1 : convc (evar A kA :: G) (upr (fun n => n)) (evar A2 kA :: G)).
  { apply convc_ext; [exact Hp | exact (convc_id _ Hw) | exact HA | rewrite ren_id; exact EA]. }
  assert (c2 : convc (evar B k :: evar A kA :: G) (upr (upr (fun n => n))) (evar B2 k :: evar A2 kA :: G)).
  { apply convc_ext; [apply hp_var; exact Hp | exact c1 | exact HB | rewrite ren_upr_id'; exact EB]. }
  pose proof (nfC_renc' _ _ _ _ _ _ _ T' H (hp_var _ _ _ (hp_var _ _ _ Hp)) c2) as H'.
  rewrite !(ren_var_id _ (upr (upr (fun n => n)))) in H' by (intros [|[|n]]; reflexivity).
  exact (H' ET).
Qed.
