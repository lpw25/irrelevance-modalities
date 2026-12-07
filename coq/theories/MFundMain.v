(** * The fundamental2 lemma for layer e

    Every judgement derivable in SepTT is valid. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen NRed NDecl NCode NLift ShapeTransparency NLRe
  MLRe NNfE NNfEAux MNf MLReProps MLReWk MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1
  MFund2 MFund3 MFund4 MFund5 MFund6 MFund7 MFund8 MFund9 MFundSig MFundSum MFund10 MFundCoe MFundST MFundId MFundEx MFundLb.

(** Premises under [Γ/♯, ¶P]: under a phase the [♯]-lock is invisible. *)
Ltac cvM := first [ eassumption
  | match goal with H : _ |- _ => exact (VTmEq_unlock_restr2 _ _ _ _ _ _ _ H) end
  | match goal with H : _ |- _ => exact (tmeq_phase_unsharp _ _ _ _ _ _ H) end
  | unfold VIrr2; match goal with H : _ |- _ => exact (VTmEq_unlock_restr2 _ _ _ _ _ _ _ H) end
  | unfold VCst2; match goal with H : _ |- _ => exact (VTyEq_unlock_restr2 _ _ _ _ _ _ H) end
  | unfold VBody2; match goal with H : _ |- _ => exact (VTmEq_unlock_restr2 _ _ _ _ _ _ _ H) end ].


Theorem fundamental2 :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> VTy2 G A k) /\
  (forall G t A k, typ G t A k -> VTm2 G t A k) /\
  (forall G A B k, tyeq G A B k -> VTyEq2 G A B k) /\
  (forall G t u A k, tmeq G t u A k -> VTmEq2 G t u A k).
Proof.
  apply igtt_mut; intros.
  - (* wf_nil *) exact I.
  - (* wf_var *) exact I.
  - (* wf_restr *) exact I.
  - (* wf_crisp *) exact I.
  - (* wf_lock *) exact I.
  - (* decode *) solve [eapply f_decode2; eauto | eapply f_decode2; unfold VIrr2; eauto].
  - (* decode_erased *) solve [eapply f_decode_erased2; eauto | eapply f_decode_erased2; unfold VIrr2; eauto].
  - (* isty_wk *) solve [eapply f_isty_wk2; eauto | eapply f_isty_wk2; unfold VIrr2; eauto].
  - (* isty_wkr *) solve [eapply f_isty_wkr2; eauto | eapply f_isty_wkr2; unfold VIrr2; eauto].
  - (* isty_discharge *) solve [eapply f_isty_discharge2; eauto | eapply f_isty_discharge2; unfold VIrr2; eauto].
  - (* isty_subst *) solve [eapply f_isty_subst2; eauto | eapply f_isty_subst2; unfold VIrr2; eauto].
  - (* isty_csubst *) solve [eapply f_isty_csubst2; eauto | eapply f_isty_csubst2; unfold VIrr2; eauto].
  - (* ty_var *) solve [eapply f_var2; eauto | eapply f_var2; unfold VIrr2; eauto].
  - (* ty_conv *) solve [eapply f_ty_conv2; eauto | eapply f_ty_conv2; unfold VIrr2; eauto].
  - (* ty_wk *) solve [eapply f_ty_wk2; eauto | eapply f_ty_wk2; unfold VIrr2; eauto].
  - (* ty_wkr *) solve [eapply f_ty_wkr2; eauto | eapply f_ty_wkr2; unfold VIrr2; eauto].
  - (* ty_discharge *) solve [eapply f_ty_discharge2; eauto | eapply f_ty_discharge2; unfold VIrr2; eauto].
  - (* ty_typeform *) solve [eapply f_typeform2; eauto | eapply f_typeform2; unfold VIrr2; eauto].
  - (* ty_ghostform *) solve [eapply f_ghostform2; eauto | eapply f_ghostform2; unfold VIrr2; eauto].
  - (* ty_propform *) solve [eapply f_propform2; eauto | eapply f_propform2; unfold VIrr2; eauto].
  - (* ty_cumulT *) solve [eapply f_cumulT2; eauto | eapply f_cumulT2; unfold VIrr2; eauto].
  - (* ty_cumulG *) solve [eapply f_cumulG2; eauto | eapply f_cumulG2; unfold VIrr2; eauto].
  - (* ty_liftT *) solve [eapply f_liftT2; eauto | eapply f_liftT2; unfold VIrr2; eauto].
  - (* ty_liftG *) solve [eapply f_liftG2; eauto | eapply f_liftG2; unfold VIrr2; eauto].
  - (* ty_lowerT *) eapply f_lowerT2; eassumption.
  - (* ty_lowerG *) eapply f_lowerG2; eassumption.
  - (* ty_piform *) solve [eapply f_piform2; eauto | eapply f_piform2; unfold VIrr2; eauto].
  - (* ty_lam *) solve [eapply f_lam2; eauto | eapply f_lam2; unfold VIrr2; eauto].
  - (* ty_app *) solve [eapply f_app2; eauto | eapply f_app2; unfold VIrr2; eauto].
  - (* ty_unitform *) solve [eapply f_unitform2; eauto | eapply f_unitform2; unfold VIrr2; eauto].
  - (* ty_star *) solve [eapply f_star2; eauto | eapply f_star2; unfold VIrr2; eauto].
  - (* ty_emptyform *) solve [eapply f_emptyform2; eauto | eapply f_emptyform2; unfold VIrr2; eauto].
  - (* ty_exfalso *) solve [eapply f_exfalso2; eauto | eapply f_exfalso2; unfold VIrr2; eauto].
  - (* ty_idform *) solve [eapply f_idform2; eauto | eapply f_idform2; unfold VIrr2; eauto].
  - (* ty_refl *) solve [eapply f_refl2; eauto | eapply f_refl2; unfold VIrr2; eauto].
  - (* ty_J *) solve [eapply f_J2; eauto | eapply f_J2; unfold VIrr2; eauto].
  - (* ty_Hc *) solve [eapply f_Hc2; eauto | eapply f_Hc2; unfold VIrr2; eauto].
  - (* ty_He *) solve [eapply f_He2; eauto | eapply f_He2; unfold VIrr2; eauto].
  - (* ty_openform *) solve [eapply f_openform2; eauto | eapply f_openform2; unfold VIrr2; eauto].
  - (* ty_box *) solve [eapply f_box2; eauto | eapply f_box2; unfold VIrr2; eauto].
  - (* ty_unbox *) solve [eapply f_unbox2; eauto | eapply f_unbox2; unfold VIrr2; eauto].
  - (* ty_closedform *) solve [eapply f_closedform2; eauto | eapply f_closedform2; unfold VIrr2; eauto].
  - (* ty_cbox *) solve [eapply f_cbox2; eauto | eapply f_cbox2; unfold VIrr2; eauto].
  - (* ty_letbox *) eapply f_letbox2; eassumption.
  - (* ty_letboxE *) eapply f_letboxE2; try eassumption; unfold VIrrE2; eapply VTmEq_unlock_restr2; eassumption.
  - (* ty_dummy *) solve [eapply f_dummy2; eauto | eapply f_dummy2; unfold VIrr2; eauto].
  - (* ty_fallform *) eapply f_fallform2; cvM.
  - (* ty_Lam *) eapply f_Lam2; cvM.
  - (* ty_inst *) eapply f_inst2; cvM.
  - (* ty_unitTform *) solve [eapply f_unitTform2; eauto | eapply f_unitTform2; unfold VIrr2; eauto].
  - (* ty_starT *) solve [eapply f_starT2; eauto | eapply f_starT2; unfold VIrr2; eauto].
  - (* ty_sigform *) solve [eapply f_sigform2; eauto | eapply f_sigform2; unfold VIrr2; eauto].
  - (* ty_pair *) solve [eapply f_pair2; eauto | eapply f_pair2; unfold VIrr2; eauto].
  - (* ty_fst *) solve [eapply f_fst2; eauto | eapply f_fst2; unfold VIrr2; eauto].
  - (* ty_snd *) solve [eapply f_snd2; eauto | eapply f_snd2; unfold VIrr2; eauto].
  - (* ty_sumform *) solve [eapply f_sumform2; eauto | eapply f_sumform2; unfold VIrr2; eauto].
  - (* ty_inl *) solve [eapply f_inl2; eauto | eapply f_inl2; unfold VIrr2; eauto].
  - (* ty_inr *) solve [eapply f_inr2; eauto | eapply f_inr2; unfold VIrr2; eauto].
  - (* ty_case *) solve [eapply f_case2; eauto | eapply f_case2; unfold VIrr2; eauto].
  - (* ty_flatform *) solve [eapply f_flatform2; eauto | eapply f_flatform2; unfold VIrr2; eauto].
  - (* ty_fint *) solve [eapply f_fint2; eauto | eapply f_fint2; unfold VIrr2; eauto].
  - (* ty_flet *) solve [eapply f_flet2; eauto | eapply f_flet2; unfold VIrr2; eauto].
  - (* ty_sharpform *) solve [eapply f_sharpform2; eauto | eapply f_sharpform2; unfold VIrr2; eauto].
  - (* ty_sint *) solve [eapply f_sint2; eauto | eapply f_sint2; unfold VIrr2; eauto].
  - (* ty_sel *) solve [eapply f_sel2; eauto | eapply f_sel2; unfold VIrr2; eauto].
  - (* ty_coe *) eapply f_coe2; cvM.
  - (* ty_existsform *) eapply f_existsform2; cvM.
  - (* ty_pack *) eapply f_pack2; cvM.
  - (* ty_unpack *) eapply f_unpack2; cvM.
  - (* ty_subst *) solve [eapply f_ty_subst2; eauto | eapply f_ty_subst2; unfold VIrr2; eauto].
  - (* ty_csubst *) solve [eapply f_ty_csubst2; eauto | eapply f_ty_csubst2; unfold VIrr2; eauto].
  - (* tyeq_decode *) solve [eapply f_tyeq_decode2; eauto | eapply f_tyeq_decode2; unfold VIrr2; eauto].
  - (* tyeq_decode_erased *) solve [eapply f_tyeq_decode_erased2; eauto | eapply f_tyeq_decode_erased2; unfold VIrr2; eauto].
  - (* tyeq_refl *) solve [eapply f_tyeq_refl2; eauto | eapply f_tyeq_refl2; unfold VIrr2; eauto].
  - (* tyeq_sym *) solve [eapply f_tyeq_sym2; eauto | eapply f_tyeq_sym2; unfold VIrr2; eauto].
  - (* tyeq_trans *) solve [eapply f_tyeq_trans2; eauto | eapply f_tyeq_trans2; unfold VIrr2; eauto].
  - (* tyeq_wkr *) solve [eapply f_tyeq_wkr2; eauto | eapply f_tyeq_wkr2; unfold VIrr2; eauto].
  - (* tyeq_discharge *) solve [eapply f_tyeq_discharge2; eauto | eapply f_tyeq_discharge2; unfold VIrr2; eauto].
  - (* tyeq_wk *) solve [eapply f_tyeq_wk2; eauto | eapply f_tyeq_wk2; unfold VIrr2; eauto].
  - (* tyeq_subst *) solve [eapply f_tyeq_subst2; eauto | eapply f_tyeq_subst2; unfold VIrr2; eauto].
  - (* tyeq_csubst *) solve [eapply f_tyeq_csubst2; eauto | eapply f_tyeq_csubst2; unfold VIrr2; eauto].
  - (* eq_refl *) solve [eapply f_eq_refl2; eauto | eapply f_eq_refl2; unfold VIrr2; eauto].
  - (* eq_sym *) solve [eapply f_eq_sym2; eauto | eapply f_eq_sym2; unfold VIrr2; eauto].
  - (* eq_trans *) solve [eapply f_eq_trans2; eauto | eapply f_eq_trans2; unfold VIrr2; eauto].
  - (* eq_conv *) solve [eapply f_eq_conv2; eauto | eapply f_eq_conv2; unfold VIrr2; eauto].
  - (* eq_wk *) solve [eapply f_eq_wk2; eauto | eapply f_eq_wk2; unfold VIrr2; eauto].
  - (* eq_wkr *) solve [eapply f_eq_wkr2; eauto | eapply f_eq_wkr2; unfold VIrr2; eauto].
  - (* eq_discharge *) solve [eapply f_eq_discharge2; eauto | eapply f_eq_discharge2; unfold VIrr2; eauto].
  - (* eq_cumulT *) solve [eapply f_eq_cumulT2; eauto | eapply f_eq_cumulT2; unfold VIrr2; eauto].
  - (* eq_cumulG *) solve [eapply f_eq_cumulG2; eauto | eapply f_eq_cumulG2; unfold VIrr2; eauto].
  - (* eq_liftT *) solve [eapply f_eq_liftT2; eauto | eapply f_eq_liftT2; unfold VIrr2; eauto].
  - (* eq_liftG *) solve [eapply f_eq_liftG2; eauto | eapply f_eq_liftG2; unfold VIrr2; eauto].
  - (* eq_lowerT *) eapply f_eq_lowerT2; eassumption.
  - (* eq_lowerG *) eapply f_eq_lowerG2; eassumption.
  - (* eq_structural *) eapply VTmEq_unlock2; eassumption.
  - (* eq_contracted_sharp *) eapply f_eq_contracted2; eassumption.
  - (* prop_irr *) solve [eapply f_prop_irr2; eauto | eapply f_prop_irr2; unfold VIrr2; eauto].
  - (* ghost_irr *) solve [eapply f_ghost_irr2; eauto | eapply f_ghost_irr2; unfold VIrr2; eauto].
  - (* pi_beta *) solve [eapply f_pi_beta2; eauto | eapply f_pi_beta2; unfold VIrr2; eauto].
  - (* pi_eta *) solve [eapply f_pi_eta2; eauto | eapply f_pi_eta2; unfold VIrr2; eauto].
  - (* J_beta *) solve [eapply f_J_beta2; eauto | eapply f_J_beta2; unfold VIrr2; eauto].
  - (* H_beta *) solve [eapply f_H_beta2; eauto | eapply f_H_beta2; unfold VIrr2; eauto].
  - (* J_beta_refl *) eapply f_J_beta_refl2; eassumption.
  - (* H_beta_refl *) eapply f_H_beta_refl2; eassumption.
  - (* open_beta *) solve [eapply f_open_beta2; eauto | eapply f_open_beta2; unfold VIrr2; eauto].
  - (* open_eta *) solve [eapply f_open_eta2; eauto | eapply f_open_eta2; unfold VIrr2; eauto].
  - (* closed_beta *) eapply f_closed_beta2; eassumption.
  - (* closed_betaE *) eapply f_closed_betaE2; try eassumption; unfold VIrrE2; eapply VTmEq_unlock_restr2; eassumption.
  - (* fall_beta *) eapply f_fall_beta2; cvM.
  - (* fall_eta *) eapply f_fall_eta2; cvM.
  - (* fall_irr *) eapply f_fall_irr2; [apply hp_here | cvM ..].
  - (* cong_pi *) solve [eapply f_cong_pi2; eauto | eapply f_cong_pi2; unfold VIrr2; eauto].
  - (* cong_app *) solve [eapply f_cong_app2; eauto | eapply f_cong_app2; unfold VIrr2; eauto].
  - (* cong_id *) solve [eapply f_cong_id2; eauto | eapply f_cong_id2; unfold VIrr2; eauto].
  - (* cong_lam *) solve [eapply f_cong_lam2; eauto | eapply f_cong_lam2; unfold VIrr2; eauto].
  - (* cong_exfalso *) solve [eapply f_cong_exfalso2; eauto | eapply f_cong_exfalso2; unfold VIrr2; eauto].
  - (* cong_refl *) solve [eapply f_cong_refl2; eauto | eapply f_cong_refl2; unfold VIrr2; eauto].
  - (* cong_J *) solve [eapply f_cong_J2; eauto | eapply f_cong_J2; unfold VIrr2; eauto].
  - (* cong_Hc *) solve [eapply f_cong_Hc2; eauto | eapply f_cong_Hc2; unfold VIrr2; eauto].
  - (* cong_He *) solve [eapply f_cong_He2; eauto | eapply f_cong_He2; unfold VIrr2; eauto].
  - (* cong_open *) solve [eapply f_cong_open2; eauto | eapply f_cong_open2; unfold VIrr2; eauto].
  - (* cong_box *) solve [eapply f_cong_box2; eauto | eapply f_cong_box2; unfold VIrr2; eauto].
  - (* cong_unbox *) solve [eapply f_cong_unbox2; eauto | eapply f_cong_unbox2; unfold VIrr2; eauto].
  - (* cong_closed *) solve [eapply f_cong_closed2; eauto | eapply f_cong_closed2; unfold VIrr2; eauto].
  - (* cong_cbox *) solve [eapply f_cong_cbox2; eauto | eapply f_cong_cbox2; unfold VIrr2; eauto].
  - (* cong_letbox *) eapply f_cong_letbox2; eassumption.
  - (* cong_letboxE *) eapply f_cong_letboxE2; try eassumption; unfold VIrrE2; eapply VTmEq_unlock_restr2; eassumption.
  - (* cong_dummy *) solve [eapply f_cong_dummy2; eauto | eapply f_cong_dummy2; unfold VIrr2; eauto].
  - (* cong_fall *) eapply f_cong_fall2; cvM.
  - (* cong_Lam *) eapply f_cong_Lam2; cvM.
  - (* cong_inst *) eapply f_cong_inst2; cvM.
  - (* unitT_eta *) solve [eapply f_unitT_eta2; eauto | eapply f_unitT_eta2; unfold VIrr2; eauto].
  - (* sig_beta1 *) solve [eapply f_sig_beta12; eauto | eapply f_sig_beta12; unfold VIrr2; eauto].
  - (* sig_beta2 *) solve [eapply f_sig_beta22; eauto | eapply f_sig_beta22; unfold VIrr2; eauto].
  - (* sig_eta *) solve [eapply f_sig_eta2; eauto | eapply f_sig_eta2; unfold VIrr2; eauto].
  - (* sum_beta_inl *) solve [eapply f_sum_beta_inl2; eauto | eapply f_sum_beta_inl2; unfold VIrr2; eauto].
  - (* sum_beta_inr *) solve [eapply f_sum_beta_inr2; eauto | eapply f_sum_beta_inr2; unfold VIrr2; eauto].
  - (* cong_sig *) solve [eapply f_cong_sig2; eauto | eapply f_cong_sig2; unfold VIrr2; eauto].
  - (* cong_pair *) solve [eapply f_cong_pair2; eauto | eapply f_cong_pair2; unfold VIrr2; eauto].
  - (* cong_fst *) solve [eapply f_cong_fst2; eauto | eapply f_cong_fst2; unfold VIrr2; eauto].
  - (* cong_snd *) solve [eapply f_cong_snd2; eauto | eapply f_cong_snd2; unfold VIrr2; eauto].
  - (* cong_sum *) solve [eapply f_cong_sum2; eauto | eapply f_cong_sum2; unfold VIrr2; eauto].
  - (* cong_inl *) solve [eapply f_cong_inl2; eauto | eapply f_cong_inl2; unfold VIrr2; eauto].
  - (* cong_inr *) solve [eapply f_cong_inr2; eauto | eapply f_cong_inr2; unfold VIrr2; eauto].
  - (* cong_case *) solve [eapply f_cong_case2; eauto | eapply f_cong_case2; unfold VIrr2; eauto].
  - (* flat_beta *) solve [eapply f_flat_beta2; eauto | eapply f_flat_beta2; unfold VIrr2; eauto].
  - (* sharp_beta *) solve [eapply f_sharp_beta2; eauto | eapply f_sharp_beta2; unfold VIrr2; eauto].
  - (* sharp_eta *) solve [eapply f_sharp_eta2; eauto | eapply f_sharp_eta2; unfold VIrr2; eauto].
  - (* cong_flat *) solve [eapply f_cong_flat2; eauto | eapply f_cong_flat2; unfold VIrr2; eauto].
  - (* cong_fint *) solve [eapply f_cong_fint2; eauto | eapply f_cong_fint2; unfold VIrr2; eauto].
  - (* cong_flet *) solve [eapply f_cong_flet2; eauto | eapply f_cong_flet2; unfold VIrr2; eauto].
  - (* cong_sharp *) solve [eapply f_cong_sharp2; eauto | eapply f_cong_sharp2; unfold VIrr2; eauto].
  - (* cong_sint *) solve [eapply f_cong_sint2; eauto | eapply f_cong_sint2; unfold VIrr2; eauto].
  - (* cong_sel *) solve [eapply f_cong_sel2; eauto | eapply f_cong_sel2; unfold VIrr2; eauto].
  - (* coe_irr *) eapply f_coe_irr2; cvM.
  - (* cong_coe *) eapply f_cong_coe2; cvM.
  - (* exists_beta *) eapply f_exists_beta2; cvM.
  - (* exists_irr *) eapply f_exists_irr2; cvM.
  - (* cong_exists *) eapply f_cong_exists2; cvM.
  - (* cong_pack *) eapply f_cong_pack2; cvM.
  - (* cong_unpack *) eapply f_cong_unpack2; cvM.
  - (* st_open *) eapply f_st_open2; eassumption.
  - (* st_flat *) eapply f_st_flat2; eassumption.
  - (* st_sharp *) eapply f_st_sharp2; eassumption.
  - (* st_fall *) eapply f_st_fall2; cvM.
  - (* st_exists *) eapply f_st_exists2; cvM.
  - (* st_unbox *) eapply f_unbox_st2; eassumption.
  - (* st_sel *) eapply f_sel_st2; [eapply VTy_unlock2 | eapply VTm_unlock2]; eassumption.
  - (* st_inst *) eapply f_inst_st2; cvM.
  - (* st_fint *) eapply f_fint_st2; [eapply VTy_unlock2 | eapply VTm_unlock2]; eassumption.
  - (* st_pack *) eapply f_pack_st2; cvM.
  - (* eq_subst *) solve [eapply f_eq_subst2; eauto | eapply f_eq_subst2; unfold VIrr2; eauto].
  - (* eq_csubst *) solve [eapply f_eq_csubst2; eauto | eapply f_eq_csubst2; unfold VIrr2; eauto].
Qed.

Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** The identity substitution is valid *)

Lemma wren_cshift2 B k G D r : wren D r (ecrisp B k :: G) -> wren D (fun n => r (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. specialize (Hl (S n) (wk A) k' (look_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hl. rewrite ren_ren in Hl. exact Hl.
  - intros Q HQ. apply Hp. apply hp_crisp. assumption.
  - intros n A k' Hn. specialize (Hc (S n) (wk A) k' (cl_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
Qed.

Lemma wren_unlock2 m G D r : (m = Mflat -> haspred G Pc) -> wren D r (elock m :: G) -> wren D r G.
Proof.
  intros Hm (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k Hn. apply Hl. destruct m.
    + apply look_flat. apply cl_phase; [exact Hn | exact (Hm eq_refl)].
    + apply look_sharp. exact Hn.
  - intros Q HQ. apply Hp. apply hp_lock. exact HQ.
  - intros n A k Hn. apply Hc. destruct m.
    + apply cl_flat. exact Hn.
    + apply cl_sharp. exact (clookup_lookup _ _ _ _ Hn).
Qed.

Lemma VEnt_ren2 D r A k P : wf D -> LRl2 (rank k) D (subst (fun n => tvar (r (S n))) A) k P ->
  lookup D (r 0) (ren r (wk A)) k -> VEnt2 D (fun n => tvar (r n)) (fun n => tvar (r n)) A k.
Proof.
  intros Hw X Hl. unfold wk in Hl. rewrite ren_ren, ren_as_subst in Hl. pose proof (ty_var _ _ _ _ Hw Hl) as T.
  exists P, P. splits2; [exact X | exact X | exact (LRl_tyrefl2 _ _ _ _ _ X) |].
  apply (refl_ne2 _ _ _ _ _ _ _ X T T (ne_var2 _) (ne_var2 _) (eq_refl' _ _ _ _ T)).
  intros Hk. apply neNf_refl. eapply var_nf; [exact Hw | exact Hl | exact Hk |].
  apply tyeq_refl'. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))).
Qed.

Lemma hasp_false_haspred2 G P : hasp G Pc = false -> ~ haspred G P.
Proof. intros E H. rewrite (haspred_hasPc2 _ _ H) in E. discriminate. Qed.

(** Behind a [♭]-lock outside [¶], only the crisp variables need to be
    accessible. *)
Lemma VSubEq_ren_both2 D : wf D -> haspred D Pe -> forall G, wf G ->
  (forall r, wren D r G -> VSubEq2 D (fun n => tvar (r n)) (fun n => tvar (r n)) G) /\
  (forall r, hasp G Pc = false -> (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) ->
     VSubEqC2 D (fun n => tvar (r n)) (fun n => tvar (r n)) G).
Proof.
  intros Hw Hp. induction G as [|[A k|Q|A k|[|]] G IH]; intros HG; split; intros r; cbn.
  - intros _. exact I.
  - intros _ _. exact I.
  - (* evar *) intros w. destruct (wf_inv_var _ _ _ HG) as [HG'2 HA].
    pose proof (proj1 (IH HG'2) _ (wren_shift _ _ _ _ _ w)) as V. split; [exact V|].
    destruct (proj1 (proj2 fundamental2) _ _ _ HA D _ _ Hw Hp V) as [P (X & _)].
    destruct w as (_ & Hl & _). exact (VEnt_ren2 _ _ _ _ _ Hw X (Hl 0 (wk A) k (look_here A k G))).
  - intros Hn Hc. destruct (wf_inv_var _ _ _ HG) as [HG'2 HA].
    apply (proj2 (IH HG'2)); [exact Hn|]. intros n B k' Hl.
    specialize (Hc (S n) (wk B) k' (cl_there _ _ _ _ _ _ Hl)). unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
  - (* restriction *) intros w. split; [exact (proj1 (IH (wf_inv_restr _ _ HG)) _ (wren_unrestr _ _ _ _ w)) |].
    destruct w as (_ & _ & Hq2 & _). apply Hq2. constructor.
  - intros Hn. exfalso. destruct Q; discriminate.
  - (* crisp *) intros w. destruct (wf_inv_crisp _ _ _ HG) as [HG'2 HA].
    pose proof (proj1 (IH HG'2) _ (wren_cshift2 _ _ _ _ _ w)) as V. split; [exact V|].
    destruct (proj1 (proj2 fundamental2) _ _ _ HA D _ _ Hw Hp (VSubEq_lock2 Mflat _ _ _ _ V)) as [P (X & _)].
    destruct w as (_ & Hl & _). exact (VEnt_ren2 _ _ _ _ _ Hw X (Hl 0 (wk A) k (look_chere A k G))).
  - intros Hn Hc. destruct (wf_inv_crisp _ _ _ HG) as [HG'2 HA].
    assert (Hc' : forall n B k', clookup G n B k' -> clookup D (r (S n)) (ren (fun n => r (S n)) B) k').
    { intros n B k' Hl. specialize (Hc (S n) (wk B) k' (cl_cthere _ _ _ _ _ _ Hl)).
      unfold wk in Hc. rewrite ren_ren in Hc. exact Hc. }
    pose proof (proj2 (IH HG'2) _ Hn Hc') as V. split; [exact V|].
    assert (V' : VSubEq2 D (fun n => tvar (r (S n))) (fun n => tvar (r (S n))) (elock Mflat :: G))
      by (cbn; rewrite Hn; exact V).
    destruct (proj1 (proj2 fundamental2) _ _ _ HA D _ _ Hw Hp V') as [P (X & _)].
    exact (VEnt_ren2 _ _ _ _ _ Hw X (clookup_lookup _ _ _ _ (Hc 0 (wk A) k (cl_here A k G)))).
  - (* ♭-lock *) intros w. pose proof (wf_inv_lock _ _ HG) as HG'2.
    destruct (hasp G Pc) eqn:E.
    + exact (proj1 (IH HG'2) _ (wren_unlock2 Mflat _ _ _ (fun _ => proj1 (hasp_haspred _ _) E) w)).
    + apply (proj2 (IH HG'2)); [reflexivity|]. intros n B k' Hl. destruct w as (_ & _ & _ & Hc).
      exact (Hc _ _ _ (cl_flat _ _ _ _ Hl)).
  - intros Hn Hc. exact (proj2 (IH (wf_inv_lock _ _ HG)) _ Hn (fun n B k' Hl => Hc _ _ _ (cl_flat _ _ _ _ Hl))).
  - (* ♯-lock *) intros w. exact (proj1 (IH (wf_inv_lock _ _ HG)) _ (wren_unlock2 Msharp _ _ _ (fun E => ltac:(discriminate)) w)).
  - intros Hn Hc. apply (proj1 (IH (wf_inv_lock _ _ HG))). repeat split; [exact Hw | | |].
    + intros n B k' Hl. exact (clookup_lookup _ _ _ _ (Hc _ _ _ (cl_sharp _ _ _ _ Hl))).
    + intros P HP. exfalso. exact (hasp_false_haspred2 _ _ Hn HP).
    + intros n B k' Hl. exact (Hc _ _ _ (cl_sharp _ _ _ _ (clookup_lookup _ _ _ _ Hl))).
Qed.

Lemma VSubEq_ren2 D r G : wf D -> haspred D Pe -> wf G -> wren D r G ->
  VSubEq2 D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof. intros Hw Hp HG w. exact (proj1 (VSubEq_ren_both2 D Hw Hp G HG) r w). Qed.

Lemma VSubEq_id2 G : wf G -> haspred G Pe -> VSubEq2 G tvar tvar G.
Proof. intros Hw Hp. exact (VSubEq_ren2 G (fun n => n) G Hw Hp Hw (wren_id _ Hw)). Qed.

(** ** Reducibility of well-typed terms under [¶ₑ] *)

Theorem reducible2 G t A k : haspred G Pe -> typ G t A k ->
  exists P, LRl2 (rank k) G A k P /\ pTm P t.
Proof.
  intros Hp Ht. pose proof (typ_wf _ _ _ _ Ht) as Hw.
  destruct (proj1 (proj2 (proj2 fundamental2)) _ _ _ _ Ht G tvar tvar Hw Hp (VSubEq_id2 _ Hw Hp)) as [P (X & _ & H)].
  rewrite !subst_id in X, H. exists P. split; [exact X | exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H))].
Qed.

(** ** Weak-head normalisation *)

Lemma kle_pred_nonrel2 P i k : kle (kpred P i) k -> ~ rel k.
Proof. destruct P, k; cbn; tauto. Qed.

Lemma wnf_hasnf2 G t A k : wnf G t A k -> hasnf t.
Proof. intros [w [(R & _) Hw]]. exists w. split; assumption. Qed.

Lemma LR_hasnf_tm2 l rec G A k P : LR2 l rec G A k P -> rel k -> forall t, pTm P t -> hasnf t.
Proof.
  induction 1; intros Hr t Ht; cbn in Ht; unfold funTm, sigTm, irrTm, exTm2 in Ht;
    try (exfalso; eapply kle_pred_nonrel2; eassumption); try (cbn in Hr; contradiction).
  - exact (proj1 (proj2 Ht Hr)).
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Nw]]. exists w0. split; [exact R | exact (proj1 (proj1 Nw))].
  - exact (wnf_hasnf2 _ _ _ _ (proj2 Ht Hr)).
  - exact (wnf_hasnf2 _ _ _ _ (proj1 (proj2 Ht Hr))).
  - exact (wnf_hasnf2 _ _ _ _ (proj1 (proj2 Ht Hr))).
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Hc]]. exists w0. split; [exact R|].
    destruct Hc as [[a [-> _]] | [[b [-> _]] | Nw]]; [exact I | exact I | exact (proj1 (proj1 Nw))].
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Hc]]. exists w0. split; [exact R|].
    destruct Hc as [[x [-> _]] | Nw]; [exact I | exact (proj1 (proj1 Nw))].
  - exact (wnf_hasnf2 _ _ _ _ (proj1 (proj2 Ht Hr))).
  - exact (IHLR2 Hr t (PE_tm22 _ _ _ E Ht)).
Qed.

(** Every well-typed term of relevant sort has a weak-head normal form
    under [¶ₑ]. *)
Corollary normalising_e2 G t A k : haspred G Pe -> rel k -> typ G t A k -> hasnf t.
Proof.
  intros Hp Hr Ht. destruct (reducible2 _ _ _ _ Hp Ht) as [P (X & H)].
  destruct (rank k); cbn in X; exact (LR_hasnf_tm2 _ _ _ _ _ _ X Hr t H).
Qed.
