(** * The fundamental lemma for layer e

    Every judgement derivable in SepTT is valid. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe NFundST NFundId NFundEx NFundLb.

(** Premises under [Γ/♯, ¶P]: under a phase the [♯]-lock is invisible. *)
Ltac cvN := first [ eassumption
  | match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ _ H) end
  | match goal with H : _ |- _ => exact (tmeq_phase_unsharp _ _ _ _ _ _ H) end
  | unfold VIrr; match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ _ H) end
  | unfold VCst; match goal with H : _ |- _ => exact (VTyEq_unlock_restr _ _ _ _ _ _ H) end
  | unfold VBody; match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ _ H) end ].


Theorem fundamental :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> VTy G A k) /\
  (forall G t A k, typ G t A k -> VTm G t A k) /\
  (forall G A B k, tyeq G A B k -> VTyEq G A B k) /\
  (forall G t u A k, tmeq G t u A k -> VTmEq G t u A k).
Proof.
  apply igtt_mut; intros.
  - (* wf_nil *) exact I.
  - (* wf_var *) exact I.
  - (* wf_restr *) exact I.
  - (* wf_crisp *) exact I.
  - (* wf_lock *) exact I.
  - (* decode *) solve [eapply f_decode; eauto | eapply f_decode; unfold VIrr; eauto].
  - (* decode_erased *) solve [eapply f_decode_erased; eauto | eapply f_decode_erased; unfold VIrr; eauto].
  - (* isty_wk *) solve [eapply f_isty_wk; eauto | eapply f_isty_wk; unfold VIrr; eauto].
  - (* isty_wkr *) solve [eapply f_isty_wkr; eauto | eapply f_isty_wkr; unfold VIrr; eauto].
  - (* isty_discharge *) solve [eapply f_isty_discharge; eauto | eapply f_isty_discharge; unfold VIrr; eauto].
  - (* isty_subst *) solve [eapply f_isty_subst; eauto | eapply f_isty_subst; unfold VIrr; eauto].
  - (* isty_csubst *) solve [eapply f_isty_csubst; eauto | eapply f_isty_csubst; unfold VIrr; eauto].
  - (* ty_var *) solve [eapply f_var; eauto | eapply f_var; unfold VIrr; eauto].
  - (* ty_conv *) solve [eapply f_ty_conv; eauto | eapply f_ty_conv; unfold VIrr; eauto].
  - (* ty_wk *) solve [eapply f_ty_wk; eauto | eapply f_ty_wk; unfold VIrr; eauto].
  - (* ty_wkr *) solve [eapply f_ty_wkr; eauto | eapply f_ty_wkr; unfold VIrr; eauto].
  - (* ty_discharge *) solve [eapply f_ty_discharge; eauto | eapply f_ty_discharge; unfold VIrr; eauto].
  - (* ty_typeform *) solve [eapply f_typeform; eauto | eapply f_typeform; unfold VIrr; eauto].
  - (* ty_ghostform *) solve [eapply f_ghostform; eauto | eapply f_ghostform; unfold VIrr; eauto].
  - (* ty_propform *) solve [eapply f_propform; eauto | eapply f_propform; unfold VIrr; eauto].
  - (* ty_cumulT *) solve [eapply f_cumulT; eauto | eapply f_cumulT; unfold VIrr; eauto].
  - (* ty_cumulG *) solve [eapply f_cumulG; eauto | eapply f_cumulG; unfold VIrr; eauto].
  - (* ty_liftT *) solve [eapply f_liftT; eauto | eapply f_liftT; unfold VIrr; eauto].
  - (* ty_liftG *) solve [eapply f_liftG; eauto | eapply f_liftG; unfold VIrr; eauto].
  - (* ty_lowerT *) eapply f_lowerT; eassumption.
  - (* ty_lowerG *) eapply f_lowerG; eassumption.
  - (* ty_piform *) solve [eapply f_piform; eauto | eapply f_piform; unfold VIrr; eauto].
  - (* ty_lam *) solve [eapply f_lam; eauto | eapply f_lam; unfold VIrr; eauto].
  - (* ty_app *) solve [eapply f_app; eauto | eapply f_app; unfold VIrr; eauto].
  - (* ty_unitform *) solve [eapply f_unitform; eauto | eapply f_unitform; unfold VIrr; eauto].
  - (* ty_star *) solve [eapply f_star; eauto | eapply f_star; unfold VIrr; eauto].
  - (* ty_emptyform *) solve [eapply f_emptyform; eauto | eapply f_emptyform; unfold VIrr; eauto].
  - (* ty_exfalso *) solve [eapply f_exfalso; eauto | eapply f_exfalso; unfold VIrr; eauto].
  - (* ty_idform *) solve [eapply f_idform; eauto | eapply f_idform; unfold VIrr; eauto].
  - (* ty_refl *) solve [eapply f_refl; eauto | eapply f_refl; unfold VIrr; eauto].
  - (* ty_J *) solve [eapply f_J; eauto | eapply f_J; unfold VIrr; eauto].
  - (* ty_Hc *) solve [eapply f_Hc; eauto | eapply f_Hc; unfold VIrr; eauto].
  - (* ty_He *) solve [eapply f_He; eauto | eapply f_He; unfold VIrr; eauto].
  - (* ty_openform *) solve [eapply f_openform; eauto | eapply f_openform; unfold VIrr; eauto].
  - (* ty_box *) solve [eapply f_box; eauto | eapply f_box; unfold VIrr; eauto].
  - (* ty_unbox *) solve [eapply f_unbox; eauto | eapply f_unbox; unfold VIrr; eauto].
  - (* ty_closedform *) solve [eapply f_closedform; eauto | eapply f_closedform; unfold VIrr; eauto].
  - (* ty_cbox *) solve [eapply f_cbox; eauto | eapply f_cbox; unfold VIrr; eauto].
  - (* ty_letbox *) eapply f_letbox; eassumption.
  - (* ty_letboxE *) eapply f_letboxE; try eassumption; unfold VIrrE; eapply VTmEq_unlock_restr; eassumption.
  - (* ty_dummy *) solve [eapply f_dummy; eauto | eapply f_dummy; unfold VIrr; eauto].
  - (* ty_fallform *) eapply f_fallform; cvN.
  - (* ty_Lam *) eapply f_Lam; cvN.
  - (* ty_inst *) eapply f_inst; cvN.
  - (* ty_unitTform *) solve [eapply f_unitTform; eauto | eapply f_unitTform; unfold VIrr; eauto].
  - (* ty_starT *) solve [eapply f_starT; eauto | eapply f_starT; unfold VIrr; eauto].
  - (* ty_sigform *) solve [eapply f_sigform; eauto | eapply f_sigform; unfold VIrr; eauto].
  - (* ty_pair *) solve [eapply f_pair; eauto | eapply f_pair; unfold VIrr; eauto].
  - (* ty_fst *) solve [eapply f_fst; eauto | eapply f_fst; unfold VIrr; eauto].
  - (* ty_snd *) solve [eapply f_snd; eauto | eapply f_snd; unfold VIrr; eauto].
  - (* ty_sumform *) solve [eapply f_sumform; eauto | eapply f_sumform; unfold VIrr; eauto].
  - (* ty_inl *) solve [eapply f_inl; eauto | eapply f_inl; unfold VIrr; eauto].
  - (* ty_inr *) solve [eapply f_inr; eauto | eapply f_inr; unfold VIrr; eauto].
  - (* ty_case *) solve [eapply f_case; eauto | eapply f_case; unfold VIrr; eauto].
  - (* ty_flatform *) solve [eapply f_flatform; eauto | eapply f_flatform; unfold VIrr; eauto].
  - (* ty_fint *) solve [eapply f_fint; eauto | eapply f_fint; unfold VIrr; eauto].
  - (* ty_flet *) solve [eapply f_flet; eauto | eapply f_flet; unfold VIrr; eauto].
  - (* ty_sharpform *) solve [eapply f_sharpform; eauto | eapply f_sharpform; unfold VIrr; eauto].
  - (* ty_sint *) solve [eapply f_sint; eauto | eapply f_sint; unfold VIrr; eauto].
  - (* ty_sel *) solve [eapply f_sel; eauto | eapply f_sel; unfold VIrr; eauto].
  - (* ty_coe *) eapply f_coe; cvN.
  - (* ty_existsform *) eapply f_existsform; cvN.
  - (* ty_pack *) eapply f_pack; cvN.
  - (* ty_unpack *) eapply f_unpack; cvN.
  - (* ty_subst *) solve [eapply f_ty_subst; eauto | eapply f_ty_subst; unfold VIrr; eauto].
  - (* ty_csubst *) solve [eapply f_ty_csubst; eauto | eapply f_ty_csubst; unfold VIrr; eauto].
  - (* tyeq_decode *) solve [eapply f_tyeq_decode; eauto | eapply f_tyeq_decode; unfold VIrr; eauto].
  - (* tyeq_decode_erased *) solve [eapply f_tyeq_decode_erased; eauto | eapply f_tyeq_decode_erased; unfold VIrr; eauto].
  - (* tyeq_refl *) solve [eapply f_tyeq_refl; eauto | eapply f_tyeq_refl; unfold VIrr; eauto].
  - (* tyeq_sym *) solve [eapply f_tyeq_sym; eauto | eapply f_tyeq_sym; unfold VIrr; eauto].
  - (* tyeq_trans *) solve [eapply f_tyeq_trans; eauto | eapply f_tyeq_trans; unfold VIrr; eauto].
  - (* tyeq_wkr *) solve [eapply f_tyeq_wkr; eauto | eapply f_tyeq_wkr; unfold VIrr; eauto].
  - (* tyeq_discharge *) solve [eapply f_tyeq_discharge; eauto | eapply f_tyeq_discharge; unfold VIrr; eauto].
  - (* tyeq_wk *) solve [eapply f_tyeq_wk; eauto | eapply f_tyeq_wk; unfold VIrr; eauto].
  - (* tyeq_subst *) solve [eapply f_tyeq_subst; eauto | eapply f_tyeq_subst; unfold VIrr; eauto].
  - (* tyeq_csubst *) solve [eapply f_tyeq_csubst; eauto | eapply f_tyeq_csubst; unfold VIrr; eauto].
  - (* eq_refl *) solve [eapply f_eq_refl; eauto | eapply f_eq_refl; unfold VIrr; eauto].
  - (* eq_sym *) solve [eapply f_eq_sym; eauto | eapply f_eq_sym; unfold VIrr; eauto].
  - (* eq_trans *) solve [eapply f_eq_trans; eauto | eapply f_eq_trans; unfold VIrr; eauto].
  - (* eq_conv *) solve [eapply f_eq_conv; eauto | eapply f_eq_conv; unfold VIrr; eauto].
  - (* eq_wk *) solve [eapply f_eq_wk; eauto | eapply f_eq_wk; unfold VIrr; eauto].
  - (* eq_wkr *) solve [eapply f_eq_wkr; eauto | eapply f_eq_wkr; unfold VIrr; eauto].
  - (* eq_discharge *) solve [eapply f_eq_discharge; eauto | eapply f_eq_discharge; unfold VIrr; eauto].
  - (* eq_cumulT *) solve [eapply f_eq_cumulT; eauto | eapply f_eq_cumulT; unfold VIrr; eauto].
  - (* eq_cumulG *) solve [eapply f_eq_cumulG; eauto | eapply f_eq_cumulG; unfold VIrr; eauto].
  - (* eq_liftT *) solve [eapply f_eq_liftT; eauto | eapply f_eq_liftT; unfold VIrr; eauto].
  - (* eq_liftG *) solve [eapply f_eq_liftG; eauto | eapply f_eq_liftG; unfold VIrr; eauto].
  - (* eq_lowerT *) eapply f_eq_lowerT; eassumption.
  - (* eq_lowerG *) eapply f_eq_lowerG; eassumption.
  - (* eq_structural *) eapply VTmEq_unlock; eassumption.
  - (* eq_contracted_sharp *) eapply f_eq_contracted; eassumption.
  - (* prop_irr *) solve [eapply f_prop_irr; eauto | eapply f_prop_irr; unfold VIrr; eauto].
  - (* ghost_irr *) solve [eapply f_ghost_irr; eauto | eapply f_ghost_irr; unfold VIrr; eauto].
  - (* pi_beta *) solve [eapply f_pi_beta; eauto | eapply f_pi_beta; unfold VIrr; eauto].
  - (* pi_eta *) solve [eapply f_pi_eta; eauto | eapply f_pi_eta; unfold VIrr; eauto].
  - (* J_beta *) solve [eapply f_J_beta; eauto | eapply f_J_beta; unfold VIrr; eauto].
  - (* H_beta *) solve [eapply f_H_beta; eauto | eapply f_H_beta; unfold VIrr; eauto].
  - (* J_beta_refl *) eapply f_J_beta_refl; eassumption.
  - (* H_beta_refl *) eapply f_H_beta_refl; eassumption.
  - (* open_beta *) solve [eapply f_open_beta; eauto | eapply f_open_beta; unfold VIrr; eauto].
  - (* open_eta *) solve [eapply f_open_eta; eauto | eapply f_open_eta; unfold VIrr; eauto].
  - (* closed_beta *) eapply f_closed_beta; eassumption.
  - (* closed_betaE *) eapply f_closed_betaE; try eassumption; unfold VIrrE; eapply VTmEq_unlock_restr; eassumption.
  - (* fall_beta *) eapply f_fall_beta; cvN.
  - (* fall_eta *) eapply f_fall_eta; cvN.
  - (* fall_irr *) eapply f_fall_irr; [apply hp_here | cvN ..].
  - (* cong_pi *) solve [eapply f_cong_pi; eauto | eapply f_cong_pi; unfold VIrr; eauto].
  - (* cong_app *) solve [eapply f_cong_app; eauto | eapply f_cong_app; unfold VIrr; eauto].
  - (* cong_id *) solve [eapply f_cong_id; eauto | eapply f_cong_id; unfold VIrr; eauto].
  - (* cong_lam *) solve [eapply f_cong_lam; eauto | eapply f_cong_lam; unfold VIrr; eauto].
  - (* cong_exfalso *) solve [eapply f_cong_exfalso; eauto | eapply f_cong_exfalso; unfold VIrr; eauto].
  - (* cong_refl *) solve [eapply f_cong_refl; eauto | eapply f_cong_refl; unfold VIrr; eauto].
  - (* cong_J *) solve [eapply f_cong_J; eauto | eapply f_cong_J; unfold VIrr; eauto].
  - (* cong_Hc *) solve [eapply f_cong_Hc; eauto | eapply f_cong_Hc; unfold VIrr; eauto].
  - (* cong_He *) solve [eapply f_cong_He; eauto | eapply f_cong_He; unfold VIrr; eauto].
  - (* cong_open *) solve [eapply f_cong_open; eauto | eapply f_cong_open; unfold VIrr; eauto].
  - (* cong_box *) solve [eapply f_cong_box; eauto | eapply f_cong_box; unfold VIrr; eauto].
  - (* cong_unbox *) solve [eapply f_cong_unbox; eauto | eapply f_cong_unbox; unfold VIrr; eauto].
  - (* cong_closed *) solve [eapply f_cong_closed; eauto | eapply f_cong_closed; unfold VIrr; eauto].
  - (* cong_cbox *) solve [eapply f_cong_cbox; eauto | eapply f_cong_cbox; unfold VIrr; eauto].
  - (* cong_letbox *) eapply f_cong_letbox; eassumption.
  - (* cong_letboxE *) eapply f_cong_letboxE; try eassumption; unfold VIrrE; eapply VTmEq_unlock_restr; eassumption.
  - (* cong_dummy *) solve [eapply f_cong_dummy; eauto | eapply f_cong_dummy; unfold VIrr; eauto].
  - (* cong_fall *) eapply f_cong_fall; cvN.
  - (* cong_Lam *) eapply f_cong_Lam; cvN.
  - (* cong_inst *) eapply f_cong_inst; cvN.
  - (* unitT_eta *) solve [eapply f_unitT_eta; eauto | eapply f_unitT_eta; unfold VIrr; eauto].
  - (* sig_beta1 *) solve [eapply f_sig_beta1; eauto | eapply f_sig_beta1; unfold VIrr; eauto].
  - (* sig_beta2 *) solve [eapply f_sig_beta2; eauto | eapply f_sig_beta2; unfold VIrr; eauto].
  - (* sig_eta *) solve [eapply f_sig_eta; eauto | eapply f_sig_eta; unfold VIrr; eauto].
  - (* sum_beta_inl *) solve [eapply f_sum_beta_inl; eauto | eapply f_sum_beta_inl; unfold VIrr; eauto].
  - (* sum_beta_inr *) solve [eapply f_sum_beta_inr; eauto | eapply f_sum_beta_inr; unfold VIrr; eauto].
  - (* cong_sig *) solve [eapply f_cong_sig; eauto | eapply f_cong_sig; unfold VIrr; eauto].
  - (* cong_pair *) solve [eapply f_cong_pair; eauto | eapply f_cong_pair; unfold VIrr; eauto].
  - (* cong_fst *) solve [eapply f_cong_fst; eauto | eapply f_cong_fst; unfold VIrr; eauto].
  - (* cong_snd *) solve [eapply f_cong_snd; eauto | eapply f_cong_snd; unfold VIrr; eauto].
  - (* cong_sum *) solve [eapply f_cong_sum; eauto | eapply f_cong_sum; unfold VIrr; eauto].
  - (* cong_inl *) solve [eapply f_cong_inl; eauto | eapply f_cong_inl; unfold VIrr; eauto].
  - (* cong_inr *) solve [eapply f_cong_inr; eauto | eapply f_cong_inr; unfold VIrr; eauto].
  - (* cong_case *) solve [eapply f_cong_case; eauto | eapply f_cong_case; unfold VIrr; eauto].
  - (* flat_beta *) solve [eapply f_flat_beta; eauto | eapply f_flat_beta; unfold VIrr; eauto].
  - (* sharp_beta *) solve [eapply f_sharp_beta; eauto | eapply f_sharp_beta; unfold VIrr; eauto].
  - (* sharp_eta *) solve [eapply f_sharp_eta; eauto | eapply f_sharp_eta; unfold VIrr; eauto].
  - (* cong_flat *) solve [eapply f_cong_flat; eauto | eapply f_cong_flat; unfold VIrr; eauto].
  - (* cong_fint *) solve [eapply f_cong_fint; eauto | eapply f_cong_fint; unfold VIrr; eauto].
  - (* cong_flet *) solve [eapply f_cong_flet; eauto | eapply f_cong_flet; unfold VIrr; eauto].
  - (* cong_sharp *) solve [eapply f_cong_sharp; eauto | eapply f_cong_sharp; unfold VIrr; eauto].
  - (* cong_sint *) solve [eapply f_cong_sint; eauto | eapply f_cong_sint; unfold VIrr; eauto].
  - (* cong_sel *) solve [eapply f_cong_sel; eauto | eapply f_cong_sel; unfold VIrr; eauto].
  - (* coe_irr *) eapply f_coe_irr; cvN.
  - (* cong_coe *) eapply f_cong_coe; cvN.
  - (* exists_beta *) eapply f_exists_beta; cvN.
  - (* exists_irr *) eapply f_exists_irr; cvN.
  - (* cong_exists *) eapply f_cong_exists; cvN.
  - (* cong_pack *) eapply f_cong_pack; cvN.
  - (* cong_unpack *) eapply f_cong_unpack; cvN.
  - (* st_open *) eapply f_st_open; eassumption.
  - (* st_flat *) eapply f_st_flat; eassumption.
  - (* st_sharp *) eapply f_st_sharp; eassumption.
  - (* st_fall *) eapply f_st_fall; cvN.
  - (* st_exists *) eapply f_st_exists; cvN.
  - (* st_unbox *) eapply f_unbox_st; eassumption.
  - (* st_sel *) eapply f_sel_st; [eapply VTy_unlock | eapply VTm_unlock]; eassumption.
  - (* st_inst *) eapply f_inst_st; cvN.
  - (* st_fint *) eapply f_fint_st; [eapply VTy_unlock | eapply VTm_unlock]; eassumption.
  - (* st_pack *) eapply f_pack_st; cvN.
  - (* eq_subst *) solve [eapply f_eq_subst; eauto | eapply f_eq_subst; unfold VIrr; eauto].
  - (* eq_csubst *) solve [eapply f_eq_csubst; eauto | eapply f_eq_csubst; unfold VIrr; eauto].
Qed.

Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** The identity substitution is valid *)

Lemma wren_cshift B k G D r : wren D r (ecrisp B k :: G) -> wren D (fun n => r (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. specialize (Hl (S n) (wk A) k' (look_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hl. rewrite ren_ren in Hl. exact Hl.
  - intros Q HQ. apply Hp. apply hp_crisp. assumption.
  - intros n A k' Hn. specialize (Hc (S n) (wk A) k' (cl_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
Qed.

Lemma wren_unlock m G D r : (m = Mflat -> haspred G Pc) -> wren D r (elock m :: G) -> wren D r G.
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

Lemma VEnt_ren D r A k P : wf D -> LRl (rank k) D (subst (fun n => tvar (r (S n))) A) k P ->
  lookup D (r 0) (ren r (wk A)) k -> VEnt D (fun n => tvar (r n)) (fun n => tvar (r n)) A k.
Proof.
  intros Hw X Hl. apply ty_var in Hl; [| exact Hw]. unfold wk in Hl. rewrite ren_ren, ren_as_subst in Hl.
  exists P, P. splits; [exact X | exact X | exact (LRl_tyrefl _ _ _ _ _ X) |].
  apply (refl_ne _ _ _ _ _ _ _ X); try apply ne_var; [exact Hl | exact Hl | apply eq_refl'; exact Hl].
Qed.

Lemma hasp_false_haspred G P : hasp G Pc = false -> ~ haspred G P.
Proof. intros E H. rewrite (haspred_hasPc _ _ H) in E. discriminate. Qed.

(** Behind a [♭]-lock outside [¶], only the crisp variables need to be
    accessible. *)
Lemma VSubEq_ren_both D : wf D -> haspred D Pe -> forall G, wf G ->
  (forall r, wren D r G -> VSubEq D (fun n => tvar (r n)) (fun n => tvar (r n)) G) /\
  (forall r, hasp G Pc = false -> (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) ->
     VSubEqC D (fun n => tvar (r n)) (fun n => tvar (r n)) G).
Proof.
  intros Hw Hp. induction G as [|[A k|Q|A k|[|]] G IH]; intros HG; split; intros r; cbn.
  - intros _. exact I.
  - intros _ _. exact I.
  - (* evar *) intros w. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    pose proof (proj1 (IH HG') _ (wren_shift _ _ _ _ _ w)) as V. split; [exact V|].
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp V) as [P (X & _)].
    destruct w as (_ & Hl & _). exact (VEnt_ren _ _ _ _ _ Hw X (Hl 0 (wk A) k (look_here A k G))).
  - intros Hn Hc. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    apply (proj2 (IH HG')); [exact Hn|]. intros n B k' Hl.
    specialize (Hc (S n) (wk B) k' (cl_there _ _ _ _ _ _ Hl)). unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
  - (* restriction *) intros w. split; [exact (proj1 (IH (wf_inv_restr _ _ HG)) _ (wren_unrestr _ _ _ _ w)) |].
    destruct w as (_ & _ & Hq & _). apply Hq. constructor.
  - intros Hn. exfalso. destruct Q; discriminate.
  - (* crisp *) intros w. destruct (wf_inv_crisp _ _ _ HG) as [HG' HA].
    pose proof (proj1 (IH HG') _ (wren_cshift _ _ _ _ _ w)) as V. split; [exact V|].
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp (VSubEq_lock Mflat _ _ _ _ V)) as [P (X & _)].
    destruct w as (_ & Hl & _). exact (VEnt_ren _ _ _ _ _ Hw X (Hl 0 (wk A) k (look_chere A k G))).
  - intros Hn Hc. destruct (wf_inv_crisp _ _ _ HG) as [HG' HA].
    assert (Hc' : forall n B k', clookup G n B k' -> clookup D (r (S n)) (ren (fun n => r (S n)) B) k').
    { intros n B k' Hl. specialize (Hc (S n) (wk B) k' (cl_cthere _ _ _ _ _ _ Hl)).
      unfold wk in Hc. rewrite ren_ren in Hc. exact Hc. }
    pose proof (proj2 (IH HG') _ Hn Hc') as V. split; [exact V|].
    assert (V' : VSubEq D (fun n => tvar (r (S n))) (fun n => tvar (r (S n))) (elock Mflat :: G))
      by (cbn; rewrite Hn; exact V).
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp V') as [P (X & _)].
    exact (VEnt_ren _ _ _ _ _ Hw X (clookup_lookup _ _ _ _ (Hc 0 (wk A) k (cl_here A k G)))).
  - (* ♭-lock *) intros w. pose proof (wf_inv_lock _ _ HG) as HG'.
    destruct (hasp G Pc) eqn:E.
    + exact (proj1 (IH HG') _ (wren_unlock Mflat _ _ _ (fun _ => proj1 (hasp_haspred _ _) E) w)).
    + apply (proj2 (IH HG')); [reflexivity|]. intros n B k' Hl. destruct w as (_ & _ & _ & Hc).
      exact (Hc _ _ _ (cl_flat _ _ _ _ Hl)).
  - intros Hn Hc. exact (proj2 (IH (wf_inv_lock _ _ HG)) _ Hn (fun n B k' Hl => Hc _ _ _ (cl_flat _ _ _ _ Hl))).
  - (* ♯-lock *) intros w. exact (proj1 (IH (wf_inv_lock _ _ HG)) _ (wren_unlock Msharp _ _ _ (fun E => ltac:(discriminate)) w)).
  - intros Hn Hc. apply (proj1 (IH (wf_inv_lock _ _ HG))). repeat split; [exact Hw | | |].
    + intros n B k' Hl. exact (clookup_lookup _ _ _ _ (Hc _ _ _ (cl_sharp _ _ _ _ Hl))).
    + intros P HP. exfalso. exact (hasp_false_haspred _ _ Hn HP).
    + intros n B k' Hl. exact (Hc _ _ _ (cl_sharp _ _ _ _ (clookup_lookup _ _ _ _ Hl))).
Qed.

Lemma VSubEq_ren D r G : wf D -> haspred D Pe -> wf G -> wren D r G ->
  VSubEq D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof. intros Hw Hp HG w. exact (proj1 (VSubEq_ren_both D Hw Hp G HG) r w). Qed.

Lemma VSubEq_id G : wf G -> haspred G Pe -> VSubEq G tvar tvar G.
Proof. intros Hw Hp. exact (VSubEq_ren G (fun n => n) G Hw Hp Hw (wren_id _ Hw)). Qed.

(** ** Reducibility of well-typed terms under [¶ₑ] *)

Theorem reducible G t A k : haspred G Pe -> typ G t A k ->
  exists P, LRl (rank k) G A k P /\ pTm P t.
Proof.
  intros Hp Ht. pose proof (typ_wf _ _ _ _ Ht) as Hw.
  destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Ht G tvar tvar Hw Hp (VSubEq_id _ Hw Hp)) as [P (X & _ & H)].
  rewrite !subst_id in X, H. exists P. split; [exact X | exact (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H))].
Qed.

(** ** Weak-head normalisation *)

Lemma kle_pred_nonrel P i k : kle (kpred P i) k -> ~ rel k.
Proof. destruct P, k; cbn; tauto. Qed.

Lemma wnf_hasnf G t A k : wnf G t A k -> hasnf t.
Proof. intros [w [(R & _) Hw]]. exists w. split; assumption. Qed.

Lemma LR_hasnf_tm l rec G A k P : LR l rec G A k P -> rel k -> forall t, pTm P t -> hasnf t.
Proof.
  induction 1; intros Hr t Ht; cbn in Ht; unfold funTm, sigTm, irrTm in Ht;
    try (exfalso; eapply kle_pred_nonrel; eassumption); try (cbn in Hr; contradiction).
  - exact (proj1 (proj2 Ht Hr)).
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Nw]]. exists w0. split; [exact R | exact (proj1 Nw)].
  - exact (wnf_hasnf _ _ _ _ (proj2 Ht Hr)).
  - exact (wnf_hasnf _ _ _ _ (proj1 (proj2 Ht Hr))).
  - exact (wnf_hasnf _ _ _ _ (proj1 (proj2 Ht Hr))).
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Hc]]. exists w0. split; [exact R|].
    destruct Hc as [[a [-> _]] | [[b [-> _]] | Nw]]; [exact I | exact I | exact (proj1 Nw)].
  - destruct (proj2 Ht Hr) as [w0 [(R & _) Hc]]. exists w0. split; [exact R|].
    destruct Hc as [[x [-> _]] | Nw]; [exact I | exact (proj1 Nw)].
  - exact (wnf_hasnf _ _ _ _ (proj1 (proj2 Ht Hr))).
  - exact (IHLR Hr t (PE_tm2 _ _ _ E Ht)).
Qed.

(** Every well-typed term of relevant sort has a weak-head normal form
    under [¶ₑ]. *)
Corollary normalising_e G t A k : haspred G Pe -> rel k -> typ G t A k -> hasnf t.
Proof.
  intros Hp Hr Ht. destruct (reducible _ _ _ _ Hp Ht) as [P (X & H)].
  destruct (rank k); cbn in X; exact (LR_hasnf_tm _ _ _ _ _ _ X Hr t H).
Qed.
