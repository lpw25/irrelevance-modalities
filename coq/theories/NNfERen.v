(** * Normal forms at [¶ₑ] are invariant under conversion renamings.

    A conversion renaming sends variables to variables at convertible
    types ([wrenc]); together with a conversion of the type, this covers
    weakening, context conversion and type conversion at once. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFundMain NEInv NNfE NNfEDet NNfEAux.

(** ** Auxiliary facts *)

Lemma redTy_renc G A B k D r : redTy G A B k -> wrenc D r G -> redTy D (ren r A) (ren r B) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply renc_isty | eapply renc_isty | eapply renc_tyeq]; eassumption.
Qed.

Lemma redTm_renc G t u A k D r : redTm G t u A k -> wrenc D r G -> redTm D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply renc_typ | eapply renc_typ | eapply renc_tmeq]; eassumption.
Qed.

Lemma redTm_conv G t u A B k : redTm G t u A k -> tyeq G A B k -> redTm G t u B k.
Proof.
  intros (R & H1 & H2 & E) EB. split; [exact R|].
  split; [|split]; [eapply ty_conv | eapply ty_conv | eapply eq_conv]; eassumption.
Qed.

Lemma wrenc_hp D r G : wrenc D r G -> haspred G Pe -> haspred D Pe.
Proof. intros w Hp. exact (proj1 (proj2 (proj2 w)) _ Hp). Qed.

Lemma wrenc_wf D r G : wrenc D r G -> wf D.
Proof. intros w. exact (proj1 w). Qed.

Lemma inst1_upS_var0 X : inst1 (ren (upr S) X) (tvar 0) = X.
Proof. unfold inst1. rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity. Qed.

(** The pointwise equality of codomains that [e_inv_pi] and friends give. *)
Definition Pointwise (D : ctx) (F B B' : tm) (kA kB : kind) : Prop :=
  forall D' r (w : wren D' r D) a, typ D' a (ren r F) kA ->
    tyeq D' (inst1 (ren (upr r) B) a) (inst1 (ren (upr r) B') a) kB.

Lemma body_eq D F B B' kA kB F0 : Pointwise D F B B' kA kB -> isty D F0 kA -> tyeq D F0 F kA ->
  tyeq (evar F0 kA :: D) B B' kB.
Proof.
  intros Hpw HF0 E. pose proof (wf_var _ _ _ (isty_wf _ _ _ HF0) HF0) as Hw.
  specialize (Hpw _ S (wren_wk1 _ _ _ Hw) (tvar 0)). rewrite !inst1_upS_var0 in Hpw. apply Hpw.
  eapply ty_conv; [apply ty_var; [exact Hw | apply look_here] |]. exact (tyeq_wk _ _ _ _ _ _ E HF0).
Qed.

Lemma body_at D F B B' kA kB a : Pointwise D F B B' kA kB -> typ D a F kA -> tyeq D (inst1 B a) (inst1 B' a) kB.
Proof.
  intros Hpw Ta. specialize (Hpw D (fun n => n) (wren_id _ (typ_wf _ _ _ _ Ta)) a).
  rewrite !ren_upr_id', ren_id in Hpw. exact (Hpw Ta).
Qed.

Lemma tyeq_pi_cong D kA kB F F' B B' : haspred D Pe -> tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
  tyeq D (tpi kA kB F B) (tpi kA kB F' B') (kpi kA kB).
Proof.
  intros Hp EF EB. apply tyeq_decode. apply cong_pi; apply tyeq_code_e; try assumption. apply hp_var. exact Hp.
Qed.

Lemma tyeq_fall_cong D kA kB F F' B B' : haspred D Pe -> tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk B) (ren (upr S) B) kB ->
  tyeq (erestr Pc :: evar (wk F') kA :: evar F' kA :: D) (wk B') (ren (upr S) B') kB ->
  tyeq D (tfall kA kB F B) (tfall kA kB F' B') (kpi kA kB).
Proof.
  intros Hp EF EB C1 C2. apply tyeq_decode.
  apply cong_fall; [apply tyeq_code_e; assumption | apply tyeq_code_e; [apply hp_var; exact Hp | exact EB]
                   | apply tyeq_phase_sharp; exact C1 | apply tyeq_phase_sharp; exact C2].
Qed.

Lemma tyeq_sig_cong D kA kB F F' B B' : haspred D Pe -> tyeq D F F' kA -> tyeq (evar F kA :: D) B B' kB ->
  tyeq D (tsig kA kB F B) (tsig kA kB F' B') (ksig kA kB).
Proof.
  intros Hp EF EB. apply tyeq_decode. apply cong_sig; apply tyeq_code_e; try assumption. apply hp_var. exact Hp.
Qed.

Lemma tyeq_open_cong D P k A A' : haspred D Pe -> tyeq D A A' k -> tyeq D (topen P k A) (topen P k A') k.
Proof.
  intros Hp E. apply tyeq_decode. apply cong_open. apply eq_wkr. apply tyeq_code_e; assumption.
Qed.

Lemma neData_inv D A A' X k : haspred D Pe -> notP k -> neData X -> redTy D A X k -> tyeq D A A' k ->
  exists X', redTy D A' X' k /\ neData X'.
Proof.
  intros Hp Hk HX R E. destruct HX as [N HN | k0 A1 A2 | kA A0 a b | k0 A0 | kA k0 F B].
  - destruct (e_inv_ne _ _ _ _ _ Hp Hk E R HN) as (N' & R' & HN' & _). exists N'. split; [exact R' | constructor; exact HN'].
  - destruct (e_inv_sum _ _ _ _ _ _ _ Hp Hk E R) as (A1' & A2' & R' & _). exists (tsum k0 A1' A2'). split; [exact R' | apply neData_sum].
  - destruct (e_inv_id _ _ _ _ _ _ _ _ Hp Hk E R) as (A0' & a' & b' & R' & _). exists (tid kA A0' a' b').
    split; [exact R' | apply neData_id].
  - destruct (e_inv_flat _ _ _ _ _ _ Hp Hk E R) as (A0' & R' & _). exists (tflat k0 A0'). split; [exact R' | apply neData_flat].
  - destruct (e_inv_exists _ _ _ _ _ _ _ _ Hp Hk E R) as (F' & B' & R' & _). exists (texists kA k0 F' B').
    split; [exact R' | apply neData_exists].
Qed.

Lemma neData_ren r X : neData X -> neData (ren r X).
Proof. destruct 1; cbn; [apply neData_ne, ren_neutral; assumption | apply neData_sum | apply neData_id | apply neData_flat | apply neData_exists]. Qed.

Lemma isty_nfE_code G A k v : nfE G A (tsort k) (usort k) v -> isty G A k.
Proof. intros H. apply decode. exact (nfE_typ _ _ _ _ _ H). Qed.

Lemma tyeq_refl_usort D k : wf D -> tyeq D (tsort k) (tsort k) (usort k).
Proof. intros Hw. apply tyeq_refl. apply isty_usort. exact Hw. Qed.

Lemma tyeq_flat_cong D k A A' : haspred D Pe -> tyeq (elock Mflat :: D) A A' k -> tyeq D (tflat k A) (tflat k A') k.
Proof. intros Hp E. apply tyeq_decode. apply cong_flat. apply tyeq_code_e; [apply hp_lock; exact Hp | exact E]. Qed.

Lemma tyeq_sharp_cong D k A A' : haspred D Pe -> tyeq D A A' k -> tyeq D (tsharp k A) (tsharp k A') k.
Proof. intros Hp E. apply tyeq_decode. apply cong_sharp. apply tyeq_code_e; assumption. Qed.

Lemma ren_Hend r P k X1 A1 y : ren r (Hend P k X1 A1 y) = Hend P k (ren r X1) (ren r A1) (ren r y).
Proof. unfold Hend. cbn [ren]. rewrite ren_wk. reflexivity. Qed.

Ltac hpv := match goal with |- haspred ?G _ => tryif is_evar G then fail else (repeat apply hp_var; assumption) end.

(** ** The invariance theorem *)

Theorem nf_renc :
  (forall G t A k v, nfE G t A k v -> haspred G Pe -> forall D r A', wrenc D r G -> tyeq D A' (ren r A) k ->
     nfE D (ren r t) A' k (ren r v)) /\
  (forall G w k' v, nfcE G w k' v -> haspred G Pe -> forall D r, wrenc D r G -> nfcE D (ren r w) k' (ren r v)) /\
  (forall G n v T kn, nfneE G n v T kn -> haspred G Pe -> forall D r, wrenc D r G ->
     exists T', nfneE D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn).
Proof.
  apply nfE_ind3.
  - (* irr *) intros G t A k Ht Hk Hp D r A' wr E. cbn [ren]. apply nfE_irr; [| exact Hk].
    eapply ty_conv; [eapply renc_typ; eassumption | apply tyeq_sym; exact E].
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    eapply nfE_code; [exact Hk | exact (e_inv_U _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') | |].
    + exact (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + exact (IHc Hp D r wr).
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    pose proof (proj2 (e_tyeq_isty _ _ _ _ HpD EF)) as HF'.
    cbn [ren]. eapply nfE_pi; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (wrenc_ext _ _ _ _ _ _ wr HF' (tyeq_sym _ _ _ _ EF))
                  (tyeq_sym _ _ _ _ (body_eq _ _ _ _ _ _ _ Hpw HF' (tyeq_sym _ _ _ _ EF)))).
    cbn [ren upr] in IHb. rewrite ren_wk in IHb. exact IHb.
  - (* fall *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_fall _ _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    pose proof (proj2 (e_tyeq_isty _ _ _ _ HpD EF)) as HF'.
    cbn [ren]. eapply nfE_fall; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHb ltac:(hpv) (evar F' kA :: D) (upr r) B' (wrenc_ext _ _ _ _ _ _ wr HF' (tyeq_sym _ _ _ _ EF))
                  (tyeq_sym _ _ _ _ (body_eq _ _ _ _ _ _ _ Hpw HF' (tyeq_sym _ _ _ _ EF)))).
    cbn [ren upr] in IHb. rewrite ren_wk in IHb. exact IHb.
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    cbn [ren]. eapply nfE_sig; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA | |].
    + specialize (IH1 Hp D r F' wr (tyeq_sym _ _ _ _ EF)). cbn [ren] in IH1. exact IH1.
    + pose proof (renc_typ _ _ _ _ _ _ (nfE_typ _ _ _ _ _ H1) wr) as T1. cbn [ren] in T1.
      specialize (IH2 Hp D r (inst1 B' (tfst kA kB (ren r t))) wr).
      rewrite ren_inst1 in IH2. cbn [ren] in IH2. apply IH2. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw T1).
  - (* unit *) intros G t A k Hk Tt R Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'. cbn [ren].
    apply nfE_unit; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) |].
    exact (e_inv_unit _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R').
  - (* inl *) intros G t A k k0 A1 A2 k1 a va Hk R RT Ha IHa Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sum _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfE_inl; [exact Hk | exact RA | exact RT' | exact (IHa Hp D r A1' wr (tyeq_sym _ _ _ _ E1))].
  - (* inr *) intros G t A k k0 A1 A2 k1 b vb Hk R RT Hb IHb Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sum _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A1' & A2' & RA & E1 & E2).
    pose proof (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfE_inr; [exact Hk | exact RA | exact RT' | exact (IHb Hp D r A2' wr (tyeq_sym _ _ _ _ E2))].
  - (* refl *) intros G t A k kA A0 a b k1 x Hk R RT Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_id _ _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A0' & a' & b' & RA & _).
    pose proof (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfE_refl; [exact Hk | exact RA | exact RT'].
  - (* open *) intros G t A k P k0 A0 vu Hk Tt R Hu IHu Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_open _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A0' & RA & E0).
    cbn [ren]. eapply nfE_open; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHu Hp D r A0' wr (tyeq_sym _ _ _ _ E0)). cbn [ren] in IHu. exact IHu.
  - (* fint *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_flat _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A0' & RA & E0).
    pose proof (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    cbn [ren]. eapply nfE_fint; [exact Hk | exact RA | exact RT' |].
    exact (IHa (hp_lock _ _ _ Hp) _ r A0' (wrenc_lock Mflat _ _ _ wr) (tyeq_sym _ _ _ _ E0)).
  - (* pack *) intros G t A k kA k0 F B a u vu Hk R RT Ta Hu IHu Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_exists _ _ _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (F' & B' & RA & EF & Hpw).
    pose proof (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)) as RT'. cbn [ren] in RT'.
    pose proof (renc_typ _ _ _ _ _ _ Ta wr) as Ta'.
    cbn [ren]. eapply nfE_pack; [exact Hk | exact RA | exact RT' | exact (ty_conv _ _ _ _ _ Ta' EF) |].
    specialize (IHu Hp D r (inst1 B' (ren r a)) wr). rewrite ren_inst1 in IHu. apply IHu.
    apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* sharp *) intros G t A k k0 A0 vs Hk Tt R Hs IHs Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sharp _ _ _ _ _ _ HpD (rel_notP _ Hk) (tyeq_sym _ _ _ _ E) R') as (A0' & RA & E0).
    cbn [ren]. eapply nfE_sharp; [exact Hk | exact (ty_conv _ _ _ _ _ (renc_typ _ _ _ _ _ _ Tt wr) (tyeq_sym _ _ _ _ E)) | exact RA |].
    specialize (IHs Hp D r A0' wr (tyeq_sym _ _ _ _ E0)). cbn [ren] in IHs. exact IHs.
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp D r A' wr E. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'.
    destruct (neData_inv _ _ _ _ _ HpD (rel_notP _ Hk) (neData_ren r _ HX) R' (tyeq_sym _ _ _ _ E)) as (X' & RA & HX').
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    eapply nfE_ne; [exact Hk | exact RA | exact HX' | | apply ren_neutral; exact Hn | exact Hn' | exact Hkn |].
    + exact (redTm_conv _ _ _ _ _ _ (redTm_renc _ _ _ _ _ _ _ RT wr) (tyeq_sym _ _ _ _ E)).
    + eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET)|]. eapply tyeqc_trans; [exact (tyeqc_renc _ _ _ _ _ Hc wr)|].
      exact (tyeqc_rel _ _ _ _ Hk (tyeq_sym _ _ _ _ E)).
  (* codes *)
  - intros G k0 k' Hp D r wr. constructor.
  - (* pi *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact (IHF Hp D r (tsort kA) wr (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (wrenc_ext _ _ _ _ _ _ wr HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* fall *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact (IHF Hp D r (tsort kA) wr (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (wrenc_ext _ _ _ _ _ _ wr HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sig *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact (IHF Hp D r (tsort kA) wr (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (wrenc_ext _ _ _ _ _ _ wr HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - (* sum *) intros G k0 A1 A2 k' v1 v2 H1 IH1 H2 IH2 Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor; [exact (IH1 Hp D r _ wr (tyeq_refl_usort _ _ HwD)) | exact (IH2 Hp D r _ wr (tyeq_refl_usort _ _ HwD))].
  - (* id *) intros G kA A0 a b k' vA va vb HA IHA Ha IHa Hb IHb Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HA) wr) as HiA.
    cbn [ren]. constructor; [exact (IHA Hp D r _ wr (tyeq_refl_usort _ _ HwD)) | exact (IHa Hp D r _ wr (tyeq_refl _ _ _ HiA))
                            | exact (IHb Hp D r _ wr (tyeq_refl _ _ _ HiA))].
  - (* open *) intros G P k0 A0 k' vA HA IHA Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor. exact (IHA Hp D r _ wr (tyeq_refl_usort _ _ HwD)).
  - (* closed *) intros G P k0 A0 k' vA HA IHA Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor. exact (IHA Hp D r _ wr (tyeq_refl_usort _ _ HwD)).
  - (* flat *) intros G k0 A0 k' vA HA IHA Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor.
    exact (IHA (hp_lock _ _ _ Hp) _ r _ (wrenc_lock Mflat _ _ _ wr) (tyeq_refl_usort _ _ (wf_lock _ _ HwD))).
  - (* sharp *) intros G k0 A0 k' vA HA IHA Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    cbn [ren]. constructor. exact (IHA Hp D r _ wr (tyeq_refl_usort _ _ HwD)).
  - (* exists *) intros G kA kB F B k' vF vB HF IHF HB IHB Hp D r wr. pose proof (wrenc_wf _ _ _ wr) as HwD.
    pose proof (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HF) wr) as HiF.
    cbn [ren]. constructor; [exact (IHF Hp D r (tsort kA) wr (tyeq_refl_usort _ _ HwD)) |].
    exact (IHB ltac:(hpv) _ (upr r) (tsort kB) (wrenc_ext _ _ _ _ _ _ wr HiF (tyeq_refl _ _ _ HiF))
             (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiF))).
  - intros. constructor.
  - intros. constructor.
  - intros. constructor.
  - (* ne *) intros G n k' v T kn k0 Hn Hnn IHn Hkn Hk0 Hc Hp D r wr.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    eapply nfcE_ne; [apply ren_neutral; exact Hn | exact Hn' | exact Hkn | exact Hk0 |].
    eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)].
  (* neutrals *)
  - (* var *) intros G x T k Hw Hl Hp D r wr.
    destruct (proj1 (proj2 wr) _ _ _ Hl) as (A' & HL & EA). exists A'. split; [|exact EA].
    cbn [ren]. apply nfneE_var; [exact (wrenc_wf _ _ _ wr) | exact HL].
  - (* app *) intros G kB n a vn va T kn kA F B Hn IHn Hkn R Tn Ha IHa Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (e_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    pose proof (renc_typ _ _ _ _ _ _ (nfE_typ _ _ _ _ _ Ha) wr) as Ta'.
    exists (inst1 B' (ren r a)). split.
    + cbn [ren]. eapply nfneE_app; [exact Hn' | exact Hkn | exact RT' | | exact (IHa Hp D r F' wr (tyeq_sym _ _ _ _ EF))].
      eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
      exact (tyeq_pi_cong _ _ _ _ _ _ _ HpD EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* inst *) intros G kB n a vn T kn kA F B Hn IHn Hkn R Tn Ta Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_fall _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (e_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    pose proof (renc_typ _ _ _ _ _ _ Ta wr) as Ta'.
    exists (inst1 B' (ren r a)). split.
    + cbn [ren]. eapply nfneE_inst; [exact Hn' | exact Hkn | exact RT' | | exact (ty_conv _ _ _ _ _ Ta' EF)].
      eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
      destruct (inv_fall _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) R') as (_ & _ & _ & C1).
      destruct (inv_fall _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) RT') as (_ & _ & _ & C2).
      exact (tyeq_fall_cong _ _ _ _ _ _ _ HpD EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr)) C1 C2).
    + rewrite ren_inst1. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta').
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (proj1 (e_tyeq_isty _ _ _ _ HpD EF)) as HFr.
    exists F'. split; [| apply tyeq_sym; exact EF].
    cbn [ren]. eapply nfneE_fst; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr)|].
    exact (tyeq_sig_cong _ _ _ _ _ _ _ HpD EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (inv_sig _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) R') as (_ & HFr & HBr).
    destruct (e_inv_sig _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (F' & B' & RT' & EF & Hpw).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (ty_fst _ _ _ _ _ _ Tn' HFr HBr) as Tf.
    exists (inst1 B' (tfst kA kB (ren r n))). split.
    + cbn [ren]. eapply nfneE_snd; [exact Hn' | exact Hkn | exact RT' |].
      eapply ty_conv; [exact Tn'|].
      exact (tyeq_sig_cong _ _ _ _ _ _ _ HpD EF (body_eq _ _ _ _ _ _ _ Hpw HFr (tyeq_refl _ _ _ HFr))).
    + rewrite ren_inst1. cbn [ren]. apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs He HC IHC Hl IHl Hr IHr Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneE G (tcase k kC A B C l rr n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC)
      by (eapply nfneE_case; eassumption).
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Tn wr) as Tn'. cbn [ren] in Tn'.
    pose proof (e_typ_isty _ _ _ _ HpD Tn') as HiS.
    destruct (inv_sum _ _ _ _ _ _ HpD (sumsort_notP _ Hs) (redTy_refl _ _ _ HiS)) as (_ & HA' & HB').
    exists (ren r (inst1 C n)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (e_typ_isty _ _ _ _ Hp (nfneE_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneE_case; [exact Hn' | exact Hkn | | exact Tn' | exact Hs | exact He | | |].
    + eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)].
    + exact (IHC ltac:(hpv) _ (upr r) (tsort kC) (wrenc_ext (tsum k A B) _ _ _ _ _ wr HiS (tyeq_refl _ _ _ HiS))
               (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiS))).
    + pose proof (wrenc_ext A _ _ _ _ _ wr HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (e_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_typ _ _ _ _ _ Hl)) w1) as Hi1.
      rewrite ren_sinl in Hi1. specialize (IHl ltac:(hpv) _ _ (subst (sinlI k) (ren (upr r) C)) w1).
      rewrite ren_sinl in IHl. exact (IHl (tyeq_refl _ _ _ Hi1)).
    + pose proof (wrenc_ext B _ _ _ _ _ wr HB' (tyeq_refl _ _ _ HB')) as w1.
      pose proof (renc_isty _ _ _ _ _ (e_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_typ _ _ _ _ _ Hr)) w1) as Hi1.
      rewrite ren_sinr in Hi1. specialize (IHr ltac:(hpv) _ _ (subst (sinrI k) (ren (upr r) C)) w1).
      rewrite ren_sinr in IHr. exact (IHr (tyeq_refl _ _ _ Hi1)).
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB IHB Hd IHd Ha IHa Hb IHb Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneE G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB)
      by (eapply nfneE_J; eassumption).
    destruct (IHe Hp D r wr) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    destruct ((fun Hn => inv_id _ _ _ _ _ _ _ HpD Hn (redTy_refl _ _ _ (e_typ_isty _ _ _ _ HpD Te'))) I) as (_ & HA' & _).
    exists (ren r (inst3 B a b e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (e_typ_isty _ _ _ _ Hp (nfneE_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst3. eapply nfneE_J; [exact He' | exact Hkn | | exact Te' | | | |].
    + eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)].
    + pose proof (wrenc_Jctx _ _ _ _ _ (RenCtxC_all _ (typ_wf _ _ _ _ (nfE_typ _ _ _ _ _ HB))) wr) as wJ.
      exact (IHB ltac:(unfold Jctx; hpv) _ _ (tsort kB) wJ (tyeq_refl_usort _ _ (wrenc_wf _ _ _ wJ))).
    + pose proof (wrenc_ext A _ _ _ _ _ wr HA' (tyeq_refl _ _ _ HA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (e_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_typ _ _ _ _ _ Hd)) w1) as Hi1.
      rewrite ren_reflinst in Hi1. specialize (IHd ltac:(hpv) _ _ (reflinst kA (ren (upr_n 3 r) B)) w1).
      rewrite ren_reflinst in IHd. exact (IHd (tyeq_refl _ _ _ Hi1)).
    + exact (IHa Hp D r _ wr (tyeq_refl _ _ _ HA')).
    + exact (IHb Hp D r _ wr (tyeq_refl _ _ _ HA')).
  - (* H *) intros G P k A a b e ve T kn X x y X1 A1 va He IHe Hkn Hk RT RX RX1 Hc Te Tb Ha IHa Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (hp_lock Mflat _ _ HpD) as HpDf.
    pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    destruct (IHe Hp D r wr) as (T' & He' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (e_inv_id _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) RT') as (X' & x' & y' & RT'' & EX & _ & Ey).
    pose proof (redTy_renc _ _ _ _ _ _ RX wr) as RX'. cbn [ren] in RX'.
    destruct (e_inv_flat _ _ _ _ _ _ HpD Hk EX RX') as (X1' & RX'' & EX1).
    pose proof (redTy_renc _ _ _ _ _ _ RX1 wrf) as RX1'. cbn [ren] in RX1'.
    destruct (e_inv_open _ _ _ _ _ _ _ HpDf Hk EX1 RX1') as (A1' & RX1'' & EA1).
    pose proof (renc_typ _ _ _ _ _ _ Tb wrf) as Tb'.
    assert (Hc' : tyeqc D T' (tid k (tflat k (topen P k (ren r A))) (tfint (tbox P (ren r a))) (tfint (tbox P (ren r b))))).
    { eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)]. }
    assert (Hn2 : nfneE D (tH P k (ren r a) (ren r e)) (tH P k (ren r va) (ren r ve))
                    (tid k (tflat k A1') (tfint (ren r a)) (Hend P k X1' A1' y')) (kT (lvl k))).
    { eapply nfneE_H; [exact He' | exact Hkn | exact Hk | exact RT'' | exact RX'' | exact RX1'' | exact Hc'
                      | exact (renc_typ _ _ _ _ _ _ Te wr) | exact Tb' | exact (IHa (hp_lock _ _ _ Hp) _ r A1' wrf (tyeq_sym _ _ _ _ EA1))]. }
    exists (tid k (tflat k A1') (tfint (ren r a)) (Hend P k X1' A1' y')). split; [exact Hn2|]. cbn [ren].
    pose proof (proj2 (e_tyeq_isty _ _ _ _ HpDf EA1)) as HA1'.
    pose proof (proj1 (e_tyeq_isty _ _ _ _ HpDf EA1)) as HA1r.
    destruct (H_facts _ _ _ _ _ _ _ _ _ _ _ _ _ HpD Hkn Hk RT'' RX'' RX1'' Hc' Tb' HA1') as (EA' & EH').
    pose proof (renc_typ _ _ _ _ _ _ (nfE_typ _ _ _ _ _ Ha) wrf) as Ta'.
    destruct (H_facts _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX RX1 Hc Tb (e_typ_isty _ _ _ _ (hp_lock _ _ _ Hp) (nfE_typ _ _ _ _ _ Ha)))
      as (EA & EH).
    pose proof (renc_tmeq _ _ _ _ _ _ _ EH wr) as EHr. cbn [ren] in EHr.
    pose proof (tyeq_flat_cong _ _ _ _ HpD EA1) as EF.
    apply tyeq_decode. apply cong_id.
    + apply tyeq_code_e; [exact HpD | apply tyeq_sym; exact EF].
    + apply eq_refl'. exact (ty_fint _ _ _ _ HA1' (ty_conv _ _ _ _ _ Ta' EA1)).
    + eapply Typing.eq_trans; [exact EH'|]. apply Typing.eq_sym. eapply eq_conv; [exact EHr | exact EF].
  - (* HP *) intros G P A a b e ve T kn X x y He IHe Hkn RT Hc Te Tb Ta Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (wrenc_lock Mflat _ _ _ wr) as wrf.
    assert (H0 : nfneE G (tH P kP a e) (tH P kP tstar ve) (tid kP X (tfint a) y) (kT 0))
      by (eapply nfneE_HP; eassumption).
    destruct (IHe Hp D r wr) as (T' & He' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ RT wr) as RT'. cbn [ren] in RT'.
    destruct (e_inv_id _ _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) RT') as (X' & x' & y' & RT'' & EX & _ & Ey).
    assert (Hn2 : nfneE D (tH P kP (ren r a) (ren r e)) (tH P kP tstar (ren r ve))
                    (tid kP X' (tfint (ren r a)) y') (kT 0)).
    { eapply nfneE_HP; [exact He' | exact Hkn | exact RT'' | | exact (renc_typ _ _ _ _ _ _ Te wr)
                       | exact (renc_typ _ _ _ _ _ _ Tb wrf) | exact (renc_typ _ _ _ _ _ _ Ta wrf)].
      eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)]. }
    exists (tid kP X' (tfint (ren r a)) y'). split; [exact Hn2|]. cbn [ren].
    pose proof (e_typ_isty _ _ _ _ HpD (nfneE_typ _ _ _ _ _ Hn2 HpD)) as Hi2.
    destruct ((fun Hn => inv_id _ _ _ _ _ _ _ HpD Hn (redTy_refl _ _ _ Hi2)) I) as (_ & HX' & Ta2 & Tu2).
    pose proof (renc_typ _ _ _ _ _ _ (nfneE_typ _ _ _ _ _ H0 Hp) wr) as T1. cbn [ren] in T1.
    pose proof (e_typ_isty _ _ _ _ HpD T1) as Hi1.
    destruct ((fun Hn => inv_id _ _ _ _ _ _ _ HpD Hn (redTy_refl _ _ _ Hi1)) I) as (_ & HXr & _ & Tu1).
    apply tyeq_decode. apply cong_id.
    + apply tyeq_code_e; [exact HpD | apply tyeq_prop; assumption].
    + apply eq_refl'. exact Ta2.
    + apply prop_irr; [apply haspred_any; exact HpD | exact HX' | exact Tu2 |].
      eapply ty_conv; [exact Tu1 | apply tyeq_prop; assumption].
  - (* unbox *) intros G P n vn T kn k0 A0 Hn IHn Hkn R Tn Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_open _ _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (A0' & RT' & E0).
    exists A0'. split; [| apply tyeq_sym; exact E0].
    cbn [ren]. eapply nfneE_unbox; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr) | exact (tyeq_open_cong _ _ _ _ _ HpD E0)].
  - (* sel *) intros G n vn T kn k0 A0 Hn IHn Hkn R Tn Hp D r wr. pose proof (wrenc_hp _ _ _ wr Hp) as HpD.
    destruct (IHn Hp D r wr) as (T' & Hn' & ET).
    pose proof (redTy_renc _ _ _ _ _ _ R wr) as R'. cbn [ren] in R'.
    destruct (e_inv_sharp _ _ _ _ _ _ HpD (rel_notP _ Hkn) (tyeq_sym _ _ _ _ ET) R') as (A0' & RT' & E0).
    exists A0'. split; [| apply tyeq_sym; exact E0].
    cbn [ren]. eapply nfneE_sel; [exact Hn' | exact Hkn | exact RT' |].
    eapply ty_conv; [exact (renc_typ _ _ _ _ _ _ Tn wr) | exact (tyeq_sharp_cong _ _ _ _ HpD E0)].
  - (* flet *) intros G kC k A C M N vM T kn vC vN HM IHM Hkn Hk Hc TM HiA HC IHC HN IHN Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneE G (tflet kC k A C M N) (tflet kC k tstar vC vM vN) (inst1 C M) kC)
      by (eapply nfneE_flet; eassumption).
    destruct (IHM Hp D r wr) as (T' & HM' & ET).
    pose proof (renc_typ _ _ _ _ _ _ TM wr) as TM'. cbn [ren] in TM'.
    pose proof (renc_isty _ _ _ _ _ HiA (wrenc_lock Mflat _ _ _ wr)) as HiA'.
    pose proof (e_typ_isty _ _ _ _ HpD TM') as HiS.
    exists (ren r (inst1 C M)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (e_typ_isty _ _ _ _ Hp (nfneE_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneE_flet; [exact HM' | exact Hkn | exact Hk | | exact TM' | exact HiA' | |].
    + eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)].
    + exact (IHC (hp_var _ _ _ _ Hp) _ (upr r) (tsort kC) (wrenc_ext (tflat k A) _ _ _ _ _ wr HiS (tyeq_refl _ _ _ HiS))
               (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiS))).
    + pose proof (wrenc_cext A _ _ _ _ _ wr HiA' (tyeq_refl _ _ _ HiA')) as w1.
      pose proof (renc_isty _ _ _ _ _ (e_typ_isty _ _ _ _ (hp_crisp _ _ _ _ Hp) (nfE_typ _ _ _ _ _ HN)) w1) as Hi1.
      rewrite ren_flatinst in Hi1. specialize (IHN (hp_crisp _ _ _ _ Hp) _ _ (flatinst (ren (upr r) C)) w1).
      rewrite ren_flatinst in IHN. exact (IHN (tyeq_refl _ _ _ Hi1)).
  - (* unpack *) intros G kA k kC A B C c e ve T kn vC vc He IHe Hkn Hk Hc Te HiA HiB Cs Bc HC IHC Hcc IHc Hp D r wr.
    pose proof (wrenc_hp _ _ _ wr Hp) as HpD. pose proof (wrenc_wf _ _ _ wr) as HwD.
    assert (H0 : nfneE G (tunpack kA k kC A B C c e) (tunpack kA k kC tstar tstar vC vc ve) (inst1 C e) kC)
      by (eapply nfneE_unpack; eassumption).
    destruct (IHe Hp D r wr) as (T' & He' & ET).
    pose proof (renc_typ _ _ _ _ _ _ Te wr) as Te'. cbn [ren] in Te'.
    pose proof (renc_isty _ _ _ _ _ HiA wr) as HiA'.
    pose proof (wrenc_ext A _ _ _ _ _ wr HiA' (tyeq_refl _ _ _ HiA')) as w1.
    pose proof (renc_isty _ _ _ _ _ HiB w1) as HiB'.
    pose proof (wrenc_ext B _ _ _ _ _ w1 HiB' (tyeq_refl _ _ _ HiB')) as w2.
    pose proof (e_typ_isty _ _ _ _ HpD Te') as HiS.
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
    pose proof (renc_tmeq _ _ _ _ _ _ _ Bc W3) as Bc'. rewrite ren_uprS_wk_ren, ren_uprS2_ren, ren_uprS_wk_ren, ren_packI in Bc'.
    exists (ren r (inst1 C e)). split.
    2: { apply tyeq_refl. eapply renc_isty; [| exact wr]. exact (e_typ_isty _ _ _ _ Hp (nfneE_typ _ _ _ _ _ H0 Hp)). }
    cbn [ren]. rewrite ren_inst1. eapply nfneE_unpack; [exact He' | exact Hkn | exact Hk | | exact Te' | exact HiA' | exact HiB'
                                                      | exact Cs' | exact Bc' | |].
    + eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hkn ET) | exact (tyeqc_renc _ _ _ _ _ Hc wr)].
    + exact (IHC ltac:(hpv) _ (upr r) (tsort kC) (wrenc_ext (texists kA k A B) _ _ _ _ _ wr HiS (tyeq_refl _ _ _ HiS))
               (tyeq_refl_usort _ _ (wf_var _ _ _ HwD HiS))).
    + pose proof (renc_isty _ _ _ _ _ (e_typ_isty _ _ _ _ (hp_var _ _ _ _ (hp_var _ _ _ _ Hp)) (nfE_typ _ _ _ _ _ Hcc)) w2) as Hi1.
      rewrite ren_packI in Hi1. specialize (IHc ltac:(hpv) _ _ (subst (packI kA k) (ren (upr r) C)) w2).
      rewrite ren_packI in IHc. exact (IHc (tyeq_refl _ _ _ Hi1)).
  - (* exfalso *) intros G k B a vB Ta HB IHB Hp D r wr.
    exists (ren r B). split.
    + cbn [ren]. apply nfneE_exfalso; [exact (renc_typ _ _ _ _ _ _ Ta wr) |].
      exact (IHB Hp D r (tsort k) wr (tyeq_refl_usort _ _ (wrenc_wf _ _ _ wr))).
    + apply tyeq_refl. exact (renc_isty _ _ _ _ _ (isty_nfE_code _ _ _ _ HB) wr).
Qed.

(** ** Special cases *)

Corollary nfE_renc G t A k v D r A' : nfE G t A k v -> haspred G Pe -> wrenc D r G -> tyeq D A' (ren r A) k ->
  nfE D (ren r t) A' k (ren r v).
Proof. intros H Hp w E. exact (proj1 nf_renc _ _ _ _ _ H Hp _ _ _ w E). Qed.

Corollary nfneE_renc G n v T kn D r : nfneE G n v T kn -> haspred G Pe -> wrenc D r G ->
  exists T', nfneE D (ren r n) (ren r v) T' kn /\ tyeq D T' (ren r T) kn.
Proof. intros H Hp w. exact (proj2 (proj2 nf_renc) _ _ _ _ _ H Hp _ _ w). Qed.

(** Conversion of the type. *)
Corollary nfE_conv G t A A' k v : nfE G t A k v -> haspred G Pe -> tyeq G A A' k -> nfE G t A' k v.
Proof.
  intros H Hp E. pose proof (nfE_renc _ _ _ _ _ G (fun n => n) A' H Hp (wrenc_id _ (tyeq_wf _ _ _ _ E))) as H'.
  rewrite !ren_id in H'. apply H'. apply tyeq_sym. exact E.
Qed.

(** Renaming along a well-typed renaming. *)
Corollary nfE_ren G t A k v D r : nfE G t A k v -> haspred G Pe -> wren D r G -> nfE D (ren r t) (ren r A) k (ren r v).
Proof.
  intros H Hp w. apply (nfE_renc _ _ _ _ _ _ _ _ H Hp (wren_wrenc _ _ _ w)).
  apply tyeq_refl. eapply ren_isty; [| exact w]. exact (e_typ_isty _ _ _ _ Hp (nfE_typ _ _ _ _ _ H)).
Qed.
