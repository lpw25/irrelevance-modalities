(** * The fundamental lemma at phase c

    Every derivable term judgement in a context that does not prove [¶ₑ]
    is valid for the phase-c relation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen NRenC NRed NDecl NLRe NLReProps
  CTy CNf CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid CFund0
  CFundSort CFundPi CFundFall CFundSig CFundST CFundSum CFundId CFundMod CFundFlat CFundCoe CFundEx.

(** Premises under [Γ/♯, ¶P]: under a phase the [♯]-lock is invisible. *)
Ltac cvC := first [ eassumption
  | match goal with H : _ |- _ => exact (VTmEqC_unlock_restr _ _ _ _ _ _ H) end
  | match goal with H : _ |- _ => exact (tmeq_phase_unsharp _ _ _ _ _ _ H) end
  | match goal with H : _ |- _ => exact (tyeq_phase_unsharp _ _ _ _ _ H) end ].

(** [ST-Tm] for [○]-elimination. *)
Lemma f_st_unboxC G A r k : isty G A k -> VTmC G r (topen Pc k A) k -> VTmC G r A k ->
  VTmEqC G (tunbox Pc r) r A k.
Proof.
  intros HA Vr Vr'. apply (VTmEqC_red_l _ _ r); [| exact Vr'].
  intros Hn D s s' Hw Hp V. pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as IA.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vr Hn Hw Hp V) as Tr. cbn [subst] in *.
  exact (mod_unbox_red _ _ _ _ Hp IA Tr).
Qed.

(** [ST-Ty] needs [¶ₑ], which the contexts of the phase-c relation refute. *)
Ltac st_vacuous := intros Hn; exfalso; apply Hn; assumption.

Theorem fundamentalC :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> True) /\
  (forall G t A k, typ G t A k -> VTmC G t A k) /\
  (forall G A B k, tyeq G A B k -> True) /\
  (forall G t u A k, tmeq G t u A k -> VTmEqC G t u A k).
Proof.
  apply igtt_mut; intros.
  - (* wf_nil *) exact I.
  - (* wf_var *) exact I.
  - (* wf_restr *) exact I.
  - (* wf_crisp *) exact I.
  - (* wf_lock *) exact I.
  - (* decode *) exact I.
  - (* decode_erased *) exact I.
  - (* isty_wk *) exact I.
  - (* isty_wkr *) exact I.
  - (* isty_discharge *) exact I.
  - (* isty_subst *) exact I.
  - (* isty_csubst *) exact I.
  - (* ty_var *) eapply f_varC; eassumption.
  - (* ty_conv *) eapply f_ty_convC; eassumption.
  - (* ty_wk *) eapply f_ty_wkC; eassumption.
  - (* ty_wkr *) eapply f_ty_wkrC; eassumption.
  - (* ty_discharge *) eapply f_ty_dischargeC; eassumption.
  - (* ty_typeform *) eapply f_typeformC; eassumption.
  - (* ty_ghostform *) eapply f_ghostformC; eassumption.
  - (* ty_propform *) eapply f_propformC; eassumption.
  - (* ty_cumulT *) eapply f_cumulTC; eassumption.
  - (* ty_cumulG *) eapply f_cumulGC; eassumption.
  - (* ty_liftT *) eapply f_liftTC; eassumption.
  - (* ty_liftG *) eapply f_liftGC; eassumption.
  - (* ty_lowerT *) eapply f_lowerTC; eassumption.
  - (* ty_lowerG *) eapply f_lowerGC; eassumption.
  - (* ty_piform *) eapply f_piformC; eassumption.
  - (* ty_lam *) eapply f_lamC; eassumption.
  - (* ty_app *) eapply f_appC; eassumption.
  - (* ty_unitform *) eapply f_ty_unitformC; eassumption.
  - (* ty_star *) eapply f_ty_starC; eassumption.
  - (* ty_emptyform *) eapply f_ty_emptyformC; eassumption.
  - (* ty_exfalso *) eapply f_ty_exfalsoC; eassumption.
  - (* ty_idform *) eapply f_idformC; eassumption.
  - (* ty_refl *) eapply f_reflC; eassumption.
  - (* ty_J *) eapply f_JC; eassumption.
  - (* ty_Hc *) eapply f_HcC; eassumption.
  - (* ty_He *) eapply f_HeC; eassumption.
  - (* ty_openform *) eapply f_openformC; eassumption.
  - (* ty_box *) eapply f_boxC; eassumption.
  - (* ty_unbox *) eapply f_unboxC; eassumption.
  - (* ty_closedform *) eapply f_closedformC; eassumption.
  - (* ty_cbox *) eapply f_cboxC; eassumption.
  - (* ty_letbox *) eapply f_letboxC; eassumption.
  - (* ty_letboxE *) eapply f_letboxCE; eassumption.
  - (* ty_dummy *) eapply f_dummyC; eassumption.
  - (* ty_fallform *) eapply f_fallformC; cvC.
  - (* ty_Lam *) eapply f_LamC; cvC.
  - (* ty_inst *) eapply f_instC; cvC.
  - (* ty_unitTform *) eapply f_ty_unitTformC; eassumption.
  - (* ty_starT *) eapply f_ty_starTC; eassumption.
  - (* ty_sigform *) eapply f_ty_sigformC; eassumption.
  - (* ty_pair *) eapply f_ty_pairC; eassumption.
  - (* ty_fst *) eapply f_ty_fstC; eassumption.
  - (* ty_snd *) eapply f_ty_sndC; eassumption.
  - (* ty_sumform *) eapply f_sumformC; eassumption.
  - (* ty_inl *) eapply f_inlC; eassumption.
  - (* ty_inr *) eapply f_inrC; eassumption.
  - (* ty_case *) eapply f_caseC; eassumption.
  - (* ty_flatform *) eapply f_flatformC; eassumption.
  - (* ty_fint *) eapply f_fintC; eassumption.
  - (* ty_flet *) eapply f_fletC; eassumption.
  - (* ty_sharpform *) eapply f_sharpformC; eassumption.
  - (* ty_sint *) eapply f_sintC; eassumption.
  - (* ty_sel *) eapply f_selC; eassumption.
  - (* ty_coe *) eapply f_coeC; eassumption.
  - (* ty_existsform *) eapply f_existsformC; eassumption.
  - (* ty_pack *) eapply f_packC; eassumption.
  - (* ty_unpack *) eapply f_unpackC; eassumption.
  - (* ty_subst *) eapply f_ty_substC; eassumption.
  - (* ty_csubst *) eapply f_ty_csubstC; eassumption.
  - (* tyeq_decode *) exact I.
  - (* tyeq_decode_erased *) exact I.
  - (* tyeq_refl *) exact I.
  - (* tyeq_sym *) exact I.
  - (* tyeq_trans *) exact I.
  - (* tyeq_wkr *) exact I.
  - (* tyeq_discharge *) exact I.
  - (* tyeq_wk *) exact I.
  - (* tyeq_subst *) exact I.
  - (* tyeq_csubst *) exact I.
  - (* eq_refl' *) assumption.
  - (* eq_sym *) eapply VTmEqC_sym; eassumption.
  - (* eq_trans *) eapply VTmEqC_trans; eassumption.
  - (* eq_conv *) eapply f_eq_convC; eassumption.
  - (* eq_wk *) eapply f_eq_wkC; eassumption.
  - (* eq_wkr *) eapply f_eq_wkrC; eassumption.
  - (* eq_discharge *) eapply f_eq_dischargeC; eassumption.
  - (* eq_cumulT *) eapply f_eq_cumulTC; eassumption.
  - (* eq_cumulG *) eapply f_eq_cumulGC; eassumption.
  - (* eq_liftT *) eapply f_eq_liftTC; eassumption.
  - (* eq_liftG *) eapply f_eq_liftGC; eassumption.
  - (* eq_lowerT *) eapply f_eq_lowerTC; eassumption.
  - (* eq_lowerG *) eapply f_eq_lowerGC; eassumption.
  - (* eq_structural *) eapply VTmEqC_unlock; eassumption.
  - (* eq_contracted_sharp *) eapply f_eq_contractedC; eassumption.
  - (* prop_irr *) eapply f_prop_irrC; eassumption.
  - (* ghost_irr *) intros Hn; exfalso; apply Hn; assumption.
  - (* pi_beta *) eapply f_pi_betaC; eassumption.
  - (* pi_eta *) eapply f_pi_etaC; eassumption.
  - (* J_beta *) eapply f_J_betaC; eassumption.
  - (* H_beta *) eapply f_H_betaC; eassumption.
  - (* J_beta_refl *) eapply f_J_beta_reflC; eassumption.
  - (* H_beta_refl *) eapply f_H_beta_reflC; eassumption.
  - (* open_beta *) eapply f_open_betaC; eassumption.
  - (* open_eta *) eapply f_open_etaC; eassumption.
  - (* closed_beta *) eapply f_closed_betaC; eassumption.
  - (* closed_betaE *) eapply f_closed_betaCE; eassumption.
  - (* fall_beta *) eapply f_fall_betaC; cvC.
  - (* fall_eta *) eapply f_fall_etaC; cvC.
  - (* fall_irr *) eapply f_fall_irrC; [apply hp_here | cvC ..].
  - (* cong_pi *) eapply f_cong_piC; eassumption.
  - (* cong_app *) eapply f_cong_appC; eassumption.
  - (* cong_id *) eapply f_cong_idC; eassumption.
  - (* cong_lam *) eapply f_cong_lamC; eassumption.
  - (* cong_exfalso *) eapply f_cong_exfalsoC; eassumption.
  - (* cong_refl *) eapply f_cong_reflC; eassumption.
  - (* cong_J *) eapply f_cong_JC; eassumption.
  - (* cong_Hc *) eapply f_cong_HcC; eassumption.
  - (* cong_He *) eapply f_cong_HeC; eassumption.
  - (* cong_open *) eapply f_cong_openC; eassumption.
  - (* cong_box *) eapply f_cong_boxC; eassumption.
  - (* cong_unbox *) eapply f_cong_unboxC; eassumption.
  - (* cong_closed *) eapply f_cong_closedC; eassumption.
  - (* cong_cbox *) eapply f_cong_cboxC; eassumption.
  - (* cong_letbox *) eapply f_cong_letboxC; eassumption.
  - (* cong_letboxE *) eapply f_cong_letboxCE; eassumption.
  - (* cong_dummy *) eapply f_cong_dummyC; eassumption.
  - (* cong_fall *) eapply f_cong_fallC; cvC.
  - (* cong_Lam *) eapply f_cong_LamC; cvC.
  - (* cong_inst *) eapply f_cong_instC; cvC.
  - (* unitT_eta *) eapply f_unitT_etaC; eassumption.
  - (* sig_beta1 *) eapply f_sig_beta1C; eassumption.
  - (* sig_beta2 *) eapply f_sig_beta2C; eassumption.
  - (* sig_eta *) eapply f_sig_etaC; eassumption.
  - (* sum_beta_inl *) eapply f_sum_beta_inlC; eassumption.
  - (* sum_beta_inr *) eapply f_sum_beta_inrC; eassumption.
  - (* cong_sig *) eapply f_cong_sigC; eassumption.
  - (* cong_pair *) eapply f_cong_pairC; eassumption.
  - (* cong_fst *) eapply f_cong_fstC; eassumption.
  - (* cong_snd *) eapply f_cong_sndC; eassumption.
  - (* cong_sum *) eapply f_cong_sumC; eassumption.
  - (* cong_inl *) eapply f_cong_inlC; eassumption.
  - (* cong_inr *) eapply f_cong_inrC; eassumption.
  - (* cong_case *) eapply f_cong_caseC; eassumption.
  - (* flat_beta *) eapply f_flat_betaC; eassumption.
  - (* sharp_beta *) eapply f_sharp_betaC; eassumption.
  - (* sharp_eta *) eapply f_sharp_etaC; eassumption.
  - (* cong_flat *) eapply f_cong_flatC; eassumption.
  - (* cong_fint *) eapply f_cong_fintC; eassumption.
  - (* cong_flet *) eapply f_cong_fletC; eassumption.
  - (* cong_sharp *) eapply f_cong_sharpC; eassumption.
  - (* cong_sint *) eapply f_cong_sintC; eassumption.
  - (* cong_sel *) eapply f_cong_selC; eassumption.
  - (* coe_irr *) eapply f_coe_irrC; eassumption.
  - (* cong_coe *) eapply f_cong_coeC; eassumption.
  - (* exists_beta *) eapply f_exists_betaC; eassumption.
  - (* exists_irr *) eapply f_exists_irrC; eassumption.
  - (* cong_exists *) eapply f_cong_existsC; eassumption.
  - (* cong_pack *) eapply f_cong_packC; eassumption.
  - (* cong_unpack *) eapply f_cong_unpackC; eassumption.
  - (* st_open *) st_vacuous.
  - (* st_flat *) st_vacuous.
  - (* st_sharp *) st_vacuous.
  - (* st_fall *) st_vacuous.
  - (* st_exists *) st_vacuous.
  - (* st_unbox *) eapply f_st_unboxC; eassumption.
  - (* st_sel *) eapply f_st_selC; eassumption.
  - (* st_inst *) eapply f_st_instC; cvC.
  - (* st_fint *) eapply f_st_fintC; eassumption.
  - (* st_pack *) eapply f_st_packC; eassumption.
  - (* eq_subst *) eapply f_eq_substC; eassumption.
  - (* eq_csubst *) eapply f_eq_csubstC; eassumption.
Qed.
