(** * Layer C: the fundamental lemma.

    Every derivable judgement is valid for the relation of layer C: its
    instances at the [¶]-worlds are related. Types are related by their
    shapes ([nfT]), terms by the logical relation ([LRC]). The types of
    the context are valid too; the [●]-β rule needs this of the domain
    of its body. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps
  CTy CNf CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid CFund0
  CFundSort CFundPi CFundSig CFundST CFundFall CFundSum CFundId CFundEx CFundCoe CFundClosed CFundFlat
  CFundParam.

(** Valid contexts: every type of the context is valid. *)
Fixpoint VCtxC (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VCtxC G /\ VTyC G A k
  | ecrisp A k :: G => VCtxC G /\ VTyC (elock Mflat :: G) A k
  | erestr :: G => VCtxC G
  | elock _ :: G => VCtxC G
  end.

Ltac dsplit := repeat match goal with H : _ /\ _ |- _ => destruct H end.

(** The validity of the context of a conclusion, from that of a premise. *)
Ltac vctx := cbn [VCtxC] in *; dsplit; repeat split; assumption.

Theorem fundamentalC :
  (forall G, wf G -> VCtxC G) /\
  (forall G A k, isty G A k -> VCtxC G /\ VTyC G A k) /\
  (forall G t A k, typ G t A k -> VCtxC G /\ VTmC G t A k) /\
  (forall G A B k, tyeq G A B k -> VCtxC G /\ VTyEqC G A B k) /\
  (forall G t u A k, tmeq G t u A k -> VCtxC G /\ VTmEqC G t u A k).
Proof.
  apply igtt_mut; intros; dsplit.
  (* contexts *)
  - (* wf_nil *) vctx.
  - (* wf_var *) vctx.
  - (* wf_restr *) vctx.
  - (* wf_crisp *) vctx.
  - (* wf_lock *) vctx.
  (* types *)
  - (* decode *) split; [vctx | eapply f_decodeC; eassumption].
  - (* isty_wk *) split; [vctx | eapply f_isty_wkC; eassumption].
  - (* isty_wkr *) split; [vctx | eapply f_isty_wkrC; eassumption].
  - (* isty_discharge *) split; [vctx | eapply f_isty_dischargeC; eassumption].
  - (* isty_subst *) split; [vctx | eapply f_isty_substC; eassumption].
  - (* isty_csubst *) split; [vctx | eapply f_isty_csubstC; eassumption].
  (* terms *)
  - (* ty_var *) split; [vctx | eapply f_varC; eassumption].
  - (* ty_conv *) split; [vctx | eapply f_ty_convC; eassumption].
  - (* ty_wk *) split; [vctx | eapply f_ty_wkC; eassumption].
  - (* ty_wkr *) split; [vctx | eapply f_ty_wkrC; eassumption].
  - (* ty_discharge *) split; [vctx | eapply f_ty_dischargeC; eassumption].
  - (* ty_typeform *) split; [vctx | eapply f_typeformC; eassumption].
  - (* ty_propform *) split; [vctx | eapply f_propformC; eassumption].
  - (* ty_cumulT *) split; [vctx | eapply f_cumulTC; eassumption].
  - (* ty_liftT *) split; [vctx | eapply f_liftTC; eassumption].
  - (* ty_lowerT *) split; [vctx | eapply f_lowerTC; eassumption].
  - (* ty_piform *) split; [vctx | eapply f_piformC; eassumption].
  - (* ty_lam *) split; [vctx | eapply f_lamC; eassumption].
  - (* ty_app *) split; [vctx | eapply f_appC; eassumption].
  - (* ty_unitform *) split; [vctx | eapply f_ty_unitformC; eassumption].
  - (* ty_star *) split; [vctx | eapply f_ty_starC; eassumption].
  - (* ty_emptyform *) split; [vctx | eapply f_ty_emptyformC; eassumption].
  - (* ty_exfalso *) split; [vctx | eapply f_ty_exfalsoC; eassumption].
  - (* ty_idform *) split; [vctx | eapply f_idformC; eassumption].
  - (* ty_refl *) split; [vctx | eapply f_reflC; eassumption].
  - (* ty_J *) split; [vctx | eapply f_JC; eassumption].
  - (* ty_H *) split; [vctx | eapply f_HC; eassumption].
  - (* ty_openform *) split; [vctx | eapply f_openformC; eassumption].
  - (* ty_box *) split; [vctx | eapply f_cong_boxC; eassumption].
  - (* ty_unbox *) split; [vctx | eapply f_cong_unboxC; eassumption].
  - (* ty_closedform *) split; [vctx | eapply f_closedformC; eassumption].
  - (* ty_cbox *) split; [vctx | apply f_propC, eq_refl', ty_cbox; eassumption].
  - (* ty_letbox *) split; [vctx | eapply f_letboxC; [eapply ty_letbox; eassumption | eassumption ..]].
  - (* ty_fallform *) split; [vctx | eapply f_fallformC; eassumption].
  - (* ty_Lam *) split; [vctx | eapply f_LamC; [eapply ty_Lam; eassumption | eassumption ..]].
  - (* ty_inst *) split; [vctx | eapply f_instC; [eapply ty_inst; eassumption | eassumption ..]].
  - (* ty_unitTform *) split; [vctx | eapply f_ty_unitTformC; eassumption].
  - (* ty_starT *) split; [vctx | eapply f_ty_starTC; eassumption].
  - (* ty_sigform *) split; [vctx | eapply f_ty_sigformC; eassumption].
  - (* ty_pair *) split; [vctx | eapply f_ty_pairC; eassumption].
  - (* ty_fst *) split; [vctx | eapply f_ty_fstC; eassumption].
  - (* ty_snd *) split; [vctx | eapply f_ty_sndC; eassumption].
  - (* ty_sumform *) split; [vctx | eapply f_sumformC; eassumption].
  - (* ty_inl *) split; [vctx | eapply f_inlC; eassumption].
  - (* ty_inr *) split; [vctx | eapply f_inrC; eassumption].
  - (* ty_case *) split; [vctx | eapply f_caseC; eassumption].
  - (* ty_flatform *) split; [vctx | eapply f_flatformC; eassumption].
  - (* ty_fint *) split; [vctx | eapply f_fintC; eassumption].
  - (* ty_flet *) split; [vctx | eapply f_fletC; [eapply ty_flet; eassumption | eassumption ..]].
  - (* ty_sharpform *) split; [vctx | eapply f_sharpformC; eassumption].
  - (* ty_sint *) split; [vctx | eapply f_sintC; eassumption].
  - (* ty_sel *) split; [vctx | eapply f_selC; eassumption].
  - (* ty_coe *) split; [vctx | eapply f_coeC; [eapply ty_coe; eassumption | eassumption ..]].
  - (* ty_existsform *) split; [vctx | eapply f_existsformC; eassumption].
  - (* ty_pack *) split; [vctx | eapply f_packC; eassumption].
  - (* ty_unpack *) split; [vctx | eapply f_unpackC; [eapply ty_unpack; eassumption | eassumption ..]].
  - (* ty_paramform *) split; [vctx | eapply f_paramformC; eassumption].
  - (* ty_plam *) split; [vctx | eapply f_plamC; eassumption].
  - (* ty_papp *) split; [vctx | eapply f_pappC; eassumption].
  - (* ty_subst *) split; [vctx | eapply f_ty_substC; eassumption].
  - (* ty_csubst *) split; [vctx | eapply f_ty_csubstC; eassumption].
  (* type equality *)
  - (* tyeq_decode *) split; [vctx | eapply f_tyeq_decodeC; eassumption].
  - (* tyeq_refl *) split; [vctx | assumption].
  - (* tyeq_sym *) split; [vctx | eapply VTyEqC_sym; eassumption].
  - (* tyeq_trans *) split; [vctx | eapply VTyEqC_trans; eassumption].
  - (* tyeq_wkr *) split; [vctx | eapply f_tyeq_wkrC; eassumption].
  - (* tyeq_discharge *) split; [vctx | eapply f_tyeq_dischargeC; eassumption].
  - (* tyeq_wk *) split; [vctx | eapply f_tyeq_wkC; eassumption].
  - (* tyeq_subst *) split; [vctx | eapply f_tyeq_substC; eassumption].
  - (* tyeq_csubst *) split; [vctx | eapply f_tyeq_csubstC; eassumption].
  - (* tyeq_liftT *) split; [vctx | eapply f_tyeq_liftTC; eassumption].
  - (* tyeq_prop_collapse *) split; [vctx | eapply VTyEqC_prop; eassumption].
  - (* tyeq_pi *) split; [vctx | eapply f_tyeq_piC; eassumption].
  - (* tyeq_sig *) split; [vctx | eapply f_tyeq_sigC; eassumption].
  - (* tyeq_sum *) split; [vctx | eapply f_tyeq_sumC; eassumption].
  - (* tyeq_id *) split; [vctx | eapply f_tyeq_idC; eassumption].
  - (* tyeq_closed *) split; [vctx | eapply VTyEqC_prop; eassumption].
  - (* tyeq_flat *) split; [vctx | eapply f_tyeq_flatC; eassumption].
  - (* tyeq_sharp *) split; [vctx | eapply f_tyeq_sharpC; eassumption].
  - (* tyeq_fall *) split; [vctx | eapply f_tyeq_fallC; eassumption].
  - (* tyeq_exists *) split; [vctx | eapply f_tyeq_existsC; eassumption].
  - (* tyeq_param *) split; [vctx | eapply f_tyeq_paramC; eassumption].
  - (* tyeq_st_open *) split; [vctx | eapply f_tyeq_st_openC; eassumption].
  - (* tyeq_st_flat *) split; [vctx | eapply f_tyeq_st_flatC; eassumption].
  - (* tyeq_st_sharp *) split; [vctx | eapply f_tyeq_st_sharpC; eassumption].
  - (* tyeq_st_fall *) split; [vctx | eapply f_tyeq_st_fallC; [eassumption | apply f_decodeC; eassumption | eassumption ..]].
  - (* tyeq_st_exists *) split; [vctx | eapply f_tyeq_st_existsC; [eassumption | apply f_decodeC; eassumption | eassumption ..]].
  - (* tyeq_param_irr *) split; [vctx | eapply f_tyeq_param_irrC; eassumption].
  (* term equality *)
  - (* eq_refl' *) split; [vctx | assumption].
  - (* eq_sym *) split; [vctx | eapply VTmEqC_sym; eassumption].
  - (* eq_trans *) split; [vctx | eapply VTmEqC_trans; eassumption].
  - (* eq_conv *) split; [vctx | eapply f_eq_convC; eassumption].
  - (* eq_wk *) split; [vctx | eapply f_eq_wkC; eassumption].
  - (* eq_wkr *) split; [vctx | eapply f_eq_wkrC; eassumption].
  - (* eq_discharge *) split; [vctx | eapply f_eq_dischargeC; eassumption].
  - (* eq_cumulT *) split; [vctx | eapply f_eq_cumulTC; eassumption].
  - (* eq_liftT *) split; [vctx | eapply f_eq_liftTC; eassumption].
  - (* eq_lowerT *) split; [vctx | eapply f_eq_lowerTC; eassumption].
  - (* eq_structural *) split; [vctx | eapply VTmEqC_unlock; eassumption].
  - (* eq_contracted_sharp *) split; [vctx | eapply f_eq_contractedC; eassumption].
  - (* prop_irr *) split; [vctx | apply f_propC, prop_irr; assumption].
  - (* pi_beta *) split; [vctx | eapply f_pi_betaC; eassumption].
  - (* pi_eta *) split; [vctx | eapply f_pi_etaC; eassumption].
  - (* J_beta *) split; [vctx | eapply f_J_betaC; eassumption].
  - (* H_beta *) split; [vctx | eapply f_H_betaC; eassumption].
  - (* J_beta_refl *) split; [vctx | eapply f_J_beta_reflC; eassumption].
  - (* H_beta_refl *) split; [vctx | eapply f_H_beta_reflC; eassumption].
  - (* open_beta *) split; [vctx | eapply f_open_betaC; eassumption].
  - (* open_eta *) split; [vctx | eapply f_open_etaC; eassumption].
  - (* closed_beta *) split; [vctx | cbn [VCtxC] in *; dsplit; eapply f_closed_betaC; [eapply closed_beta; eassumption | eassumption ..]].
  - (* fall_beta *) split; [vctx | eapply f_fall_betaC; [eapply fall_beta; eassumption | eassumption ..]].
  - (* fall_eta *) split; [vctx | eapply f_fall_etaC; eassumption].
  - (* fall_irr *) split; [vctx | eapply f_fall_irrC; [apply hp_here | eassumption ..]].
  - (* cong_pi *) split; [vctx | eapply f_cong_piC; eassumption].
  - (* cong_app *) split; [vctx | eapply f_cong_appC; eassumption].
  - (* cong_id *) split; [vctx | eapply f_cong_idC; eassumption].
  - (* cong_lam *) split; [vctx | eapply f_cong_lamC; eassumption].
  - (* cong_exfalso *) split; [vctx | eapply f_cong_exfalsoC; eassumption].
  - (* cong_refl *) split; [vctx | eapply f_cong_reflC; eassumption].
  - (* cong_J *) split; [vctx | eapply f_cong_JC; eassumption].
  - (* cong_H *) split; [vctx | eapply f_cong_HC; eassumption].
  - (* cong_open *) split; [vctx | eapply f_cong_openC; eassumption].
  - (* cong_box *) split; [vctx | eapply f_cong_boxC; eassumption].
  - (* cong_unbox *) split; [vctx | eapply f_cong_unboxC; eassumption].
  - (* cong_closed *) split; [vctx | eapply f_cong_closedC; eassumption].
  - (* cong_cbox *) split; [vctx | apply f_propC, cong_cbox; assumption].
  - (* cong_letbox *) split; [vctx | eapply f_cong_letboxC; [eapply cong_letbox; eassumption | eassumption ..]].
  - (* cong_fall *) split; [vctx | eapply f_cong_fallC; eassumption].
  - (* cong_Lam *) split; [vctx | eapply f_cong_LamC; [eapply cong_Lam; eassumption | eassumption ..]].
  - (* cong_inst *) split; [vctx | eapply f_cong_instC; [eapply cong_inst; eassumption | eassumption ..]].
  - (* unitT_eta *) split; [vctx | eapply f_unitT_etaC; eassumption].
  - (* sig_beta1 *) split; [vctx | eapply f_sig_beta1C; eassumption].
  - (* sig_beta2 *) split; [vctx | eapply f_sig_beta2C; eassumption].
  - (* sig_eta *) split; [vctx | eapply f_sig_etaC; eassumption].
  - (* sum_beta_inl *) split; [vctx | eapply f_sum_beta_inlC; eassumption].
  - (* sum_beta_inr *) split; [vctx | eapply f_sum_beta_inrC; eassumption].
  - (* cong_sig *) split; [vctx | eapply f_cong_sigC; eassumption].
  - (* cong_pair *) split; [vctx | eapply f_cong_pairC; eassumption].
  - (* cong_fst *) split; [vctx | eapply f_cong_fstC; eassumption].
  - (* cong_snd *) split; [vctx | eapply f_cong_sndC; eassumption].
  - (* cong_sum *) split; [vctx | eapply f_cong_sumC; eassumption].
  - (* cong_inl *) split; [vctx | eapply f_cong_inlC; eassumption].
  - (* cong_inr *) split; [vctx | eapply f_cong_inrC; eassumption].
  - (* cong_case *) split; [vctx | eapply f_cong_caseC; eassumption].
  - (* flat_beta *) split; [vctx | eapply f_flat_betaC; [eapply flat_beta; eassumption | eassumption ..]].
  - (* sharp_beta *) split; [vctx | eapply f_sharp_betaC; eassumption].
  - (* sharp_eta *) split; [vctx | eapply f_sharp_etaC; eassumption].
  - (* cong_flat *) split; [vctx | eapply f_cong_flatC; eassumption].
  - (* cong_fint *) split; [vctx | eapply f_cong_fintC; eassumption].
  - (* cong_flet *) split; [vctx | eapply f_cong_fletC; [eapply cong_flet; eassumption | eassumption ..]].
  - (* cong_sharp *) split; [vctx | eapply f_cong_sharpC; eassumption].
  - (* cong_sint *) split; [vctx | eapply f_cong_sintC; eassumption].
  - (* cong_sel *) split; [vctx | eapply f_cong_selC; eassumption].
  - (* coe_irr *) split; [vctx | eapply f_coe_irrC; [apply hp_here | eassumption | eassumption | eassumption | eapply coe_irr; eassumption | eassumption]].
  - (* cong_coe *) split; [vctx | eapply f_cong_coeC; [eapply cong_coe; eassumption | eassumption ..]].
  - (* exists_beta *) split; [vctx | eapply f_exists_betaC; [eapply exists_beta; eassumption | eassumption ..]].
  - (* exists_irr *) split; [vctx | eapply f_exists_irrC; [apply hp_here | eassumption ..]].
  - (* cong_exists *) split; [vctx | eapply f_cong_existsC; eassumption].
  - (* cong_pack *) split; [vctx | eapply f_cong_packC; eassumption].
  - (* cong_unpack *) split; [vctx | eapply f_cong_unpackC; [eapply cong_unpack; eassumption | eassumption ..]].
  - (* st_unbox *) split; [vctx | eapply f_st_unboxC; eassumption].
  - (* st_sel *) split; [vctx | eapply f_st_selC; eassumption].
  - (* st_inst *) split; [vctx | eapply f_st_instC; [eapply st_inst; eassumption | eassumption]].
  - (* st_fint *) split; [vctx | eapply f_st_fintC; eassumption].
  - (* st_pack *) split; [vctx | eapply f_st_packC; [eapply st_pack; eassumption | eassumption]].
  - (* param_beta *) split; [vctx | eapply f_param_betaC; [eapply param_beta; eassumption | eassumption ..]].
  - (* cong_param *) split; [vctx | eapply f_cong_paramC; eassumption].
  - (* cong_plam *) split; [vctx | eapply f_cong_plamC; eassumption].
  - (* cong_papp *) split; [vctx | eapply f_cong_pappC; eassumption].
  - (* eq_subst *) split; [vctx | eapply f_eq_substC; eassumption].
  - (* eq_csubst *) split; [vctx | eapply f_eq_csubstC; eassumption].
Qed.
