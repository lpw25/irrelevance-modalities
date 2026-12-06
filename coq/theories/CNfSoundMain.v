(** * Soundness of phase-c normal forms: terms with the same normal form
    are equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReCumul NValid NFund0 NFund10 NFundSum NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen NNfESound CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe.

Lemma typ_samecls G t A k k' : samecls k k' -> isty G A k -> typ G t A k' -> typ G t A k.
Proof.
  intros Hs HA E. destruct k as [i|i|], k' as [j|j|]; cbn in Hs; try contradiction; [| | exact E].
  - destruct (le_ge_dec j i) as [L|L]; [exact (typ_liftT_le _ _ _ _ _ L E) | exact (typ_lowerT_le _ _ _ _ _ L HA E)].
  - destruct (le_ge_dec j i) as [L|L]; [exact (typ_liftG_le _ _ _ _ _ L E) | exact (typ_lowerG_le _ _ _ _ _ L HA E)].
Qed.

Lemma samecls_kcls kn j : samecls kn (kcls kn j).
Proof. destruct kn; exact I. Qed.

Ltac inv2C H := inversion H; subst; repeat detC_step;
  try (match goal with N : nfneC _ _ _ _ _ |- _ => solve [inversion N] end);
  try (match goal with N : nfcC _ _ _ _ |- _ => solve [inversion N] end).

Ltac getIHC Hn IHn Hp :=
  match goal with H2 : nfneC _ _ _ _ _ |- _ =>
    tryif constr_eq H2 Hn then fail else
    let r := fresh in pose proof (IHn Hp _ _ _ H2) as r;
    let Hs := fresh "Hs" in let ET := fresh "ET" in let En := fresh "En" in destruct r as (Hs & ET & En)
  end.

Ltac ne_done E1 E2 := split; [apply samecls_refl|]; split; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) E1) | exact E2].

Theorem nfC_sound :
  (forall G t A k v, nfC G t A k v -> haspred G Pc -> forall k2 u, nfC G u A k2 v -> samecls k k2 -> tmeq G t u A k) /\
  (forall G w k' v, nfcC G w k' v -> haspred G Pc -> forall w', nfcC G w' k' v ->
     typ G w (tsort k') (usort k') -> typ G w' (tsort k') (usort k') -> tmeq G w w' (tsort k') (usort k')) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G Pc -> forall n' T' kn', nfneC G n' v T' kn' ->
     samecls kn kn' /\ tyeqk G T T' kn /\ tmeq G n n' T kn).
Proof.
  apply nfC_ind3.
  - (* irr *) intros G t A Ht Hp k2 u Hu Hs. inv2C Hu.
    apply prop_irr; [exact Hp | exact (c_typ_isty _ _ _ _ Hp Ht) | exact Ht | assumption].
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw.
    pose proof (inv_U_c _ _ _ Hk _ R) as Hku.
    match type of R with redTy _ _ (tsort ?kk) _ => pose proof (isty_usort _ kk Hw) as HU end.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    pose proof (tm_down _ _ _ _ _ _ R Hku HU (proj1 (proj2 (proj2 RT)))) as Tw.
    match goal with RT' : redTmC G u ?w' A k2, Hc' : nfcC G ?w' _ v |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hku HU (typ_samecls _ _ _ _ _ Hs HA (proj1 (proj2 (proj2 RT'))))) as Tw';
      exact (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT' (tmeq_up _ _ _ _ _ _ _ R Hku (IHc Hp _ Hc' Tw Tw'))) end.
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_pi_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (isty_pi_c _ Hp _ _ _ _ HF HB) as HP.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hb' : nfC _ (tapp _ (wk u) _) _ _ _ |- _ =>
      apply pi_eta; [exact HF | exact (tm_down _ _ _ _ _ _ R Hkle HP Tt)
                    | exact (tm_down _ _ _ _ _ _ R Hkle HP (typ_samecls _ _ _ _ _ Hs HA Tu))
                    | exact (IHb (hp_var _ _ _ _ Hp) _ _ Hb' (samecls_refl _))] end.
  - (* fall *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_fall_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB & HC).
    pose proof (isty_fall_c _ Hp _ _ _ _ HF HB HC) as HP.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hb' : nfC _ (tinst _ (wk u) _) _ _ _ |- _ =>
      apply fall_eta; [exact HF | exact (tm_down _ _ _ _ _ _ R Hkle HP Tt)
                      | exact (tm_down _ _ _ _ _ _ R Hkle HP (typ_samecls _ _ _ _ _ Hs HA Tu))
                      | exact (IHb (hp_var _ _ _ _ Hp) _ _ Hb' (samecls_refl _))
                      | exact (tyeq_phase_sharp _ _ _ _ _ HC)] end.
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sig_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (isty_sig_c _ Hp _ _ _ _ HF HB) as HP.
    match goal with Tu : typ G u A k2, H1' : nfC G (tfst _ _ u) _ _ _, H2' : nfC G (tsnd _ _ u) _ _ _ |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hkle HP (typ_samecls _ _ _ _ _ Hs HA Tu)) as Tu';
      pose proof (IH1 Hp _ _ H1' (samecls_refl _)) as E1;
      pose proof (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HB) (e_tmeq _ _ _ _ _ E1)) as EI;
      pose proof (IH2 Hp _ _ (nfC_conv _ _ _ _ _ _ H2' Hp (tyeq_sym _ _ _ _ EI)) (samecls_refl _)) as E2 end.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HP Tt) as Tt'.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply sig_eta; [exact Tt' | exact HF | exact HB]|].
    eapply Typing.eq_trans; [| apply Typing.eq_sym, sig_eta; [exact Tu' | exact HF | exact HB]].
    apply cong_pair; assumption.
  - (* unit *) intros G t A k Hk Tt R Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    pose proof (inv_unitT _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as Hkle.
    pose proof (isty_unitT _ Hw) as HU.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply unitT_eta; exact (tm_down _ _ _ _ _ _ R Hkle HU Tt)|].
    apply Typing.eq_sym, unitT_eta.
    match goal with Tu : typ G u A k2 |- _ => exact (tm_down _ _ _ _ _ _ R Hkle HU (typ_samecls _ _ _ _ _ Hs HA Tu)) end.
  - (* inl *) intros G t A k k0 A1 A2 a va Hk R RT Ha IHa Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sum_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA1 & HA2).
    match goal with RT' : redTmC G u (tinl _ ?a') A k2, Ha' : nfC G ?a' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      apply cong_inl; [exact (notP_kle_sumsort _ _ Hk Hkle) | exact HA2 | exact (IHa Hp _ _ Ha' (samecls_refl _))] end.
  - (* inr *) intros G t A k k0 A1 A2 b vb Hk R RT Hb IHb Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sum_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA1 & HA2).
    match goal with RT' : redTmC G u (tinr _ ?b') A k2, Hb' : nfC G ?b' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      apply cong_inr; [exact (notP_kle_sumsort _ _ Hk Hkle) | exact HA1 | exact (IHb Hp _ _ Hb' (samecls_refl _))] end.
  - (* refl *) intros G t A k kA A0 a b x vx Hk R RT Hx IHx Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_id_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HA0 & _ & _).
    destruct (canon_refl_c _ Hp _ _ _ _ _ _ _ Hk R (proj1 (proj2 (proj2 RT)))) as (Eax & Ebx).
    match goal with RT' : redTmC G u (trefl _ ?x') A k2, Hx' : nfC G ?x' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      pose proof (IHx Hp _ _ Hx' (samecls_refl _)) as E end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply eq_conv; [apply cong_refl; [exact HA0 | exact E]|].
    apply (c_tyeq _ _ _ _ Hp Hw). apply tyeq_decode. apply cong_id;
      [apply eq_refl'; exact (c_code _ _ _ HA0) | apply Typing.eq_sym; exact Eax | apply Typing.eq_sym; exact Ebx].
  - (* cbox *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_closed_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0).
    match goal with RT' : redTmC G u (tcbox Pe ?a') A k2, Ha' : nfC G ?a' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle); apply cong_cbox; exact (IHa Hp _ _ Ha' (samecls_refl _)) end.
  - (* openc *) intros G t A k k0 A0 vu Hk HpG Tt R Hu0 IHu Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0c).
    pose proof (isty_open_c _ Hp Pc _ _ Hw (e_isty _ _ _ (isty_discharge _ _ _ _ Hp HA0c))) as HO.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hu' : nfC G (tunbox Pc u) _ _ _ |- _ =>
      apply open_eta; [exact (tm_down _ _ _ _ _ _ R Hkle HO Tt)
                      | exact (tm_down _ _ _ _ _ _ R Hkle HO (typ_samecls _ _ _ _ _ Hs HA Tu)) |];
      apply eq_wkr; exact (IHu Hp _ _ Hu' (samecls_refl _)) end.
  - (* opene *) intros G t A k k0 A0 vu Hk Tt R Hu0 Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0e).
    pose proof (isty_open_c _ Hp Pe _ _ Hw HA0e) as HO.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hu' : nfE _ (tunbox Pe u) _ _ _ |- _ =>
      apply open_eta; [exact (tm_down _ _ _ _ _ _ R Hkle HO Tt)
                      | exact (tm_down _ _ _ _ _ _ R Hkle HO (typ_samecls _ _ _ _ _ Hs HA Tu)) |];
      exact (nfE_sound _ _ _ _ _ _ (hp_here _ _) Hu0 Hu') end.
  - (* fint *) intros G t A k k0 A0 a va Hk R RT Ha IHa Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_flat_c _ _ _ Hp Hw Hk _ _ R) as (Hkle & HA0).
    match goal with RT' : redTmC G u (tfint ?a') A k2, Ha' : nfC _ ?a' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      apply cong_fint; [exact HA0 | exact (IHa (hp_lock _ _ _ Hp) _ _ Ha' (samecls_refl _))] end.
  - (* sharp *) intros G t A k k0 A0 vs Hk Tt R Hs0 IHs Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sharp_c _ _ _ Hp Hw Hk _ _ R) as (Hkle & HA0).
    match type of R with redTy _ _ (tsharp ?kk ?AA) _ =>
      assert (HS : isty G (tsharp kk AA) kk)
        by (apply c_isty; [exact Hp | exact Hw | apply decode, ty_sharpform, c_code; exact HA0]) end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hs' : nfC G (tsel u) _ _ _ |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hkle HS (typ_samecls _ _ _ _ _ Hs HA Tu)) as Tu';
      pose proof (IHs Hp _ _ Hs' (samecls_refl _)) as E end.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HS Tt) as Tt'.
    eapply Typing.eq_trans; [apply sharp_eta; [exact HA0 | exact Tt']|].
    eapply Typing.eq_trans; [| apply Typing.eq_sym, sharp_eta; [exact HA0 | exact Tu']].
    apply cong_sint; [exact HA0 | apply tmeq_sharp_in; exact E].
  - (* pack *) intros G t A k kA k0 F B a u vu Hk R RT Ta Hu IHu Hp k2 u' Hu' Hs. inv2C Hu'.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_exists_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB & HC).
    pose proof (tyeq_phase_sharp _ _ _ _ _ HC) as HC'.
    pose proof (nfC_typ _ _ _ _ _ Hu) as Tu.
    match goal with RT' : redTmC G u' (tpack _ _ ?a' ?u0) A k2, Ta' : typ G ?a' _ _, Hu0 : nfC G ?u0 _ _ _ |- _ =>
      pose proof (c_exists_cst _ _ _ Hp Hw Hk _ _ _ _ _ _ R Ta' Ta) as Eaa;
      pose proof (IHu Hp _ _ (nfC_conv _ _ _ _ _ _ Hu0 Hp Eaa) (samecls_refl _)) as E;
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      eapply Typing.eq_trans; [exact (exists_irr_adm _ _ _ _ a' _ _ _ Hp HF HB HC' Ta Ta' Tu)|];
      apply cong_pack; [exact HF | exact HB | exact HC' | apply eq_refl'; exact Ta'
                       | eapply eq_conv; [exact E | apply tyeq_sym; exact Eaa]] end.
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    match goal with RT' : redTmC G u ?n' A k2, Hnn' : nfneC G ?n' v _ _ |- _ =>
      destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E);
      exact (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT' (tmeq_tyeqk _ _ _ _ _ _ _ Hkn E Hc HA)) end.
  (* codes *)
  - (* sort *) intros G k0 k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - (* pi *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tpi _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_pi; assumption.
  - (* fall *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tfall _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB;
        pose proof (c_fall_cst_code _ _ _ _ _ _ Hp Hle T1 (isty_nfC_code _ _ _ _ HB)) as C1;
        pose proof (c_fall_cst_code _ _ _ _ _ _ Hp Hle T2 (isty_nfC_code _ _ _ _ HB2)) as C2
      end end.
    apply (code_up _ _ _ _ _ Hle).
    apply cong_fall; [assumption | assumption | exact (tyeq_phase_sharp _ _ _ _ _ C1) | exact (tyeq_phase_sharp _ _ _ _ _ C2)].
  - (* exists *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (texists _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB;
        pose proof (c_exists_cst_code _ _ _ _ _ _ Hp Hle T1 (isty_nfC_code _ _ _ _ HB)) as C1;
        pose proof (c_exists_cst_code _ _ _ _ _ _ Hp Hle T2 (isty_nfC_code _ _ _ _ HB2)) as C2
      end end.
    apply (code_up _ _ _ _ _ Hle).
    apply cong_exists; [assumption | assumption | exact (tyeq_phase_sharp _ _ _ _ _ C1) | exact (tyeq_phase_sharp _ _ _ _ _ C2)].
  - (* sig *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsig _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sig; assumption.
  - (* sum *) intros G k0 A1 A2 k' v1 v2 Hs0 Hle H1 IH1 H2 IH2 Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsum _ ?B1 ?B2) _ _ =>
      match goal with H1' : nfC G B1 _ _ _, H2' : nfC G B2 _ _ _ |- _ =>
        pose proof (IH1 Hp _ _ H1' (samecls_refl _)) as E1; pose proof (IH2 Hp _ _ H2' (samecls_refl _)) as E2 end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sum; assumption.
  - (* id *) intros G kA A0 a b k' vA va vb Hle HA IHA Ha IHa Hb IHb Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tid _ ?A0' ?a' ?b') _ _ =>
      match goal with HA' : nfC G A0' _ _ _, Ha' : nfC G a' _ _ _, Hb' : nfC G b' _ _ _ |- _ =>
        pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA;
        pose proof (IHa Hp _ _ (nfC_conv _ _ _ _ _ _ Ha' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA))) (samecls_refl _)) as Ea;
        pose proof (IHb Hp _ _ (nfC_conv _ _ _ _ _ _ Hb' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA))) (samecls_refl _)) as Eb
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_id; assumption.
  - (* openc *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (topen _ _ ?A0') _ _ =>
      match goal with HA' : nfC _ A0' _ _ _ |- _ => pose proof (IHA (hp_here _ _) _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_open. exact EA.
  - (* opene *) intros G k0 A0 k' vA Hle HA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (topen _ _ ?A0') _ _ =>
      match goal with HA' : nfE _ A0' _ _ _ |- _ => pose proof (nfE_sound _ _ _ _ _ _ (hp_here _ _) HA HA') as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_open. exact EA.
  - (* closed *) intros G P k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tclosed _ _ ?A0') _ _ =>
      match goal with HA' : nfC G A0' _ _ _ |- _ => pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_closed. exact EA.
  - (* flat *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tflat _ ?A0') _ _ =>
      match goal with HA' : nfC _ A0' _ _ _ |- _ => pose proof (IHA (hp_lock Mflat _ _ Hp) _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_flat. exact EA.
  - (* sharp *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsharp _ ?A0') _ _ =>
      match goal with HA' : nfC G A0' _ _ _ |- _ => pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sharp. exact EA.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - (* ne *) intros G n k' v T kn k0 Hn Hnn IHn Hkn Hk0 Hc Hp w' Hw' T1 T2. inv2C Hw'.
    match goal with Hnn' : nfneC G w' _ _ _ |- _ => destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E) end.
    pose proof (typ_wf _ _ _ _ T1) as Hw.
    destruct (tyeqk_tyeq _ _ _ _ Hc) as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HUj.
    pose proof (inv_U_c _ _ _ (notP_kcls _ _ Hkn) _ (redTy_refl _ _ _ HUj)) as Hku.
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (samecls_kcls _ _) E Hc HUj) as E'.
    apply (code_up _ _ _ _ _ Hk0).
    exact (tmeq_lower _ _ _ _ _ _ (kle_kleq _ _ Hku) (isty_usort _ k0 Hw) E').
  (* neutrals *)
  - (* var *) intros G x T k Hw Hl Hp n' T' kn' Hn'. inv2C Hn'.
    split; [apply samecls_refl|].
    split; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) (tyeq_refl _ _ _ (lookup_isty _ _ _ _ Hw Hl)))
           | apply eq_refl', ty_var; assumption].
  - (* app *) intros G kB n a vn va T kn kA F B Hn IHn Hkn R Tn Ha IHa Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (tpi _ _ _ _) _, Ha2 : nfC G _ _ _ va |- _ =>
      tryif first [constr_eq R2 R | constr_eq Ha2 Ha] then fail else
      destruct (L_app_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En (IHa Hp) Ha2) as [E1 E2] end.
    ne_done E1 E2.
  - (* inst *) intros G kB n a vn T kn kA F B Hn IHn Hkn R Tn Ta Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (tfall _ _ ?F2 _) _, Ta2 : typ G _ ?F2 _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq Ta2 Ta] then fail else
      destruct (L_inst_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En Tn Ta Ta2) as [E1 E2] end.
    ne_done E1 E2.
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (tsig _ _ _ _) _, Tn2 : typ G _ (tsig _ _ _ _) _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq Tn2 Tn] then fail else
      destruct (L_sig_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En Tn2) as (E1 & E2 & _) end.
    ne_done E1 E2.
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (tsig _ _ _ _) _, Tn2 : typ G _ (tsig _ _ _ _) _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq Tn2 Tn] then fail else
      destruct (L_sig_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En Tn2) as (_ & _ & E1 & E2) end.
    ne_done E1 E2.
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs0 He HC Hl IHl Hr IHr Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with Hc2 : tyeqk G _ (tsum _ _ _) _, HC2 : nfE (erestr Pe :: evar (tsum _ _ _) _ :: G) _ _ _ _,
                    Hl2 : nfC (evar _ _ :: G) _ (subst (sinlI _) _) _ _, Hr2 : nfC (evar _ _ :: G) _ (subst (sinrI _) _) _ _ |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HC2 HC | constr_eq Hl2 Hl | constr_eq Hr2 Hr] then fail else
      destruct (L_case_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Tn Hs0 He HC Hs Hc2 ET En HC2
                  (IHl (hp_var _ _ _ _ Hp)) Hl2 (IHr (hp_var _ _ _ _ Hp)) Hr2) as [E1 E2] end.
    ne_done E1 E2.
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB Hd IHd Ha IHa Hb IHb Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    pose proof (typ_wf _ _ _ _ Te) as Hw.
    match goal with Hc2 : tyeqk G _ (tid _ _ _ _) _, HB2 : nfE (erestr Pe :: Jctx G _ _) _ _ _ _,
                    Hd2 : nfC (evar _ _ :: G) _ (reflinst _ _) _ _, Ha2 : nfC G _ _ _ va, Hb2 : nfC G _ _ _ vb |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HB2 HB | constr_eq Hd2 Hd | constr_eq Ha2 Ha | constr_eq Hb2 Hb]
      then fail else
      destruct (L_J_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Te HB Hs Hc2 ET En HB2
                  (IHd (hp_var _ _ _ _ Hp)) Hd2 (IHa Hp) Ha2 (IHb Hp) Hb2) as [E1 E2] end.
    ne_done E1 E2.
  - (* H *) intros G P k A a b e ve T kn X x y X1 A1 va He IHe Hkn Hk HpG RT RX RX1 Hc Te Tb Ha IHa Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    pose proof (typ_wf _ _ _ _ Te) as Hw.
    match goal with RT2 : redTy G _ (tid _ _ _ _) _, RX2 : redTy G _ (tflat _ _) _,
                    RX12 : redTy (elock Mflat :: G) _ (topen _ _ _) _, Ha2 : nfC (elock Mflat :: G) _ _ _ va |- _ =>
      tryif first [constr_eq RT2 RT | constr_eq RX2 RX | constr_eq RX12 RX1 | constr_eq Ha2 Ha] then fail else
      destruct (L_H_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk RT RX RX1 Hc Te Tb Ha Hs RT2 RX2 RX12 Ha2 ET En
                  (IHa (hp_lock _ _ _ Hp))) as [E1 E2] end.
    ne_done E1 E2.
  - (* HP *) intros G P A a b e ve T kn X x y He IHe Hkn HpG RT Hc Te Tb Ta Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    pose proof (typ_wf _ _ _ _ Te) as Hw.
    match goal with |- _ /\ _ /\ tmeq _ _ (tH _ _ ?a2 _) _ _ =>
      match goal with RT2 : redTy G _ (tid kP _ _ _) _,
                      Hc2 : tyeqk G _ (tid kP (tflat kP (topen _ kP ?A2)) (tfint (tbox _ a2)) (tfint (tbox _ ?b2))) _,
                      Tb2 : typ (elock Mflat :: G) ?b2 ?A2 kP, Ta2 : typ (elock Mflat :: G) a2 ?A2 kP |- _ =>
        tryif first [constr_eq RT2 RT | constr_eq Hc2 Hc] then fail else
        destruct (L_HP_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn RT Hc Te Tb Ta Hs RT2 Hc2 Tb2 Ta2 ET En)
          as [E1 E2] end end.
    ne_done E1 E2.
  - (* unbox *) intros G n vn T kn k0 A0 Hn IHn Hkn HpG R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (topen Pc _ _) _ |- _ =>
      tryif constr_eq R2 R then fail else
      destruct (L_unbox_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En) as (E0 & E1 & E2) end.
    subst. ne_done E1 E2.
  - (* sel *) intros G n vn T kn k0 A0 Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    match goal with R2 : redTy G _ (tsharp _ _) _ |- _ =>
      tryif constr_eq R2 R then fail else
      destruct (L_sel_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ Hkn R Tn R2 Hs ET En) as (E0 & E1 & E2) end.
    subst. ne_done E1 E2.
  - (* flet *) intros G kC k A C M N vM T kn vC vN HM IHM Hkn Hk Hc TM HA HC HN IHN Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC HM IHM Hp.
    pose proof (typ_wf _ _ _ _ TM) as Hw.
    match goal with Hc2 : tyeqk G _ (tflat _ _) _, HC2 : nfE (erestr Pe :: evar (tflat _ _) _ :: G) _ _ _ _,
                    HN2 : nfC (ecrisp _ _ :: G) _ _ _ _ |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HC2 HC | constr_eq HN2 HN] then fail else
      destruct (L_flet_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk Hc TM HA HC Hs Hc2 ET En HC2
                  (IHN (hp_crisp _ _ _ _ Hp)) HN2) as [E1 E2] end.
    ne_done E1 E2.
  - (* unpack *) intros G kA k kC A B C c e ve T kn vC vc He IHe Hkn Hk Hc Te HiA HiB Cs Bc HC Hcc IHc Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    pose proof (typ_wf _ _ _ _ Te) as Hw.
    match goal with Hc2 : tyeqk G _ (texists _ _ _ _) _, HC2 : nfE (erestr Pe :: evar (texists _ _ _ _) _ :: G) _ _ _ _,
                    Hcc2 : nfC (evar _ _ :: evar _ _ :: G) _ _ _ _,
                    Cs2 : tyeq (erestr Pc :: elock Msharp :: _) _ _ _,
                    Bc2 : tmeq (erestr Pc :: elock Msharp :: _) _ _ _ _ |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HC2 HC | constr_eq Hcc2 Hcc | constr_eq Cs2 Cs | constr_eq Bc2 Bc]
      then fail else
      destruct (L_unpack_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hk Hc Te HiA HiB Cs Bc HC Hs Hc2 Cs2 Bc2
                  ET En HC2 (IHc (hp_var _ _ _ _ (hp_var _ _ _ _ Hp))) Hcc2) as [E1 E2] end.
    ne_done E1 E2.
  - (* exfalso *) intros G k B a vB Ta HB Hp n' T' kn' Hn'. inv2C Hn'.
    pose proof (typ_wf _ _ _ _ Ta) as Hw.
    match goal with HB2 : nfE (erestr Pe :: G) _ (tsort _) _ _, Ta2 : typ G _ tempty kP |- _ =>
      tryif first [constr_eq HB2 HB | constr_eq Ta2 Ta] then fail else
      pose proof (tyeq_decode_erased _ _ _ _ Hp (nfE_sound _ _ _ _ _ _ (hp_here _ _) HB HB2)) as EB;
      assert (HE : isty G tempty kP) by (apply decode, ty_emptyform; exact Hw);
      ne_done EB (cong_exfalso _ _ _ _ _ _ EB (prop_irr _ _ _ _ Hp HE Ta Ta2)) end.
  - (* letbox *) intros G B n b vn T kn k0 A0 i vB vb Hn IHn Hkn R Tn HA0 HB Hb IHb Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC Hn IHn Hp.
    pose proof (typ_wf _ _ _ _ Tn) as Hw.
    pose proof (nfneC_typ _ _ _ _ _ (nfneC_letbox _ _ _ _ _ _ _ _ _ _ _ _ Hn Hkn R Tn HA0 HB Hb) Hp) as TL.
    match goal with R2 : redTy G _ (tclosed Pe _ _) _, HB2 : nfE (erestr Pe :: evar (tclosed Pe _ _) _ :: G) _ _ _ _,
                    Hb2 : nfC (evar _ _ :: G) _ (boxinst Pe _) _ _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq HB2 HB | constr_eq Hb2 Hb] then fail else
      destruct (L_letbox_c _ Hp Hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R HA0 HB TL Hs R2 HB2 Hb2 ET En
                  (IHb (hp_var _ _ _ _ Hp))) as [E1 E2] end.
    split; [exact I|]. split; assumption.
Qed.

Corollary nfC_sound' G t u A k v : haspred G Pc -> nfC G t A k v -> nfC G u A k v -> tmeq G t u A k.
Proof. intros Hp Ht Hu. exact (proj1 nfC_sound _ _ _ _ _ Ht Hp _ _ Hu (samecls_refl _)). Qed.
