(** * The fundamental lemma for layer S

    Every judgement derivable in SepTT is valid. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4 NFund5
  NFund6 NFund7 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe NFundST NFundId NFundEx NFundLb NFundParam.

(** Premises under [Γ/♯, ¶P]: under a phase the [♯]-lock is invisible. *)
Ltac cvN := first [ eassumption
  | match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ H) end
  | match goal with H : _ |- _ => exact (tmeq_phase_unsharp _ _ _ _ _ H) end
  | unfold VIrr; match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ H) end
  | unfold VCst; match goal with H : _ |- _ => exact (VTyEq_unlock_restr _ _ _ _ _ H) end
  | unfold VBody; match goal with H : _ |- _ => exact (VTmEq_unlock_restr _ _ _ _ _ _ H) end ].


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
  - (* decode *) eapply f_decode; cvN.
  - (* isty_wk *) eapply f_isty_wk; cvN.
  - (* isty_wkr *) eapply f_isty_wkr; cvN.
  - (* isty_discharge *) eapply f_isty_discharge; cvN.
  - (* isty_subst *) eapply f_isty_subst; cvN.
  - (* isty_csubst *) eapply f_isty_csubst; cvN.
  - (* ty_var *) eapply f_var; cvN.
  - (* ty_conv *) eapply f_ty_conv; cvN.
  - (* ty_wk *) eapply f_ty_wk; cvN.
  - (* ty_wkr *) eapply f_ty_wkr; cvN.
  - (* ty_discharge *) eapply f_ty_discharge; cvN.
  - (* ty_typeform *) eapply f_typeform; cvN.
  - (* ty_propform *) eapply f_propform; cvN.
  - (* ty_cumulT *) eapply f_cumulT; cvN.
  - (* ty_liftT *) eapply f_liftT; cvN.
  - (* ty_lowerT *) eapply f_lowerT; eassumption.
  - (* ty_piform *) eapply f_piform; cvN.
  - (* ty_lam *) eapply f_lam; cvN.
  - (* ty_app *) eapply f_app; cvN.
  - (* ty_unitform *) eapply f_unitform; cvN.
  - (* ty_star *) eapply f_star; cvN.
  - (* ty_emptyform *) eapply f_emptyform; cvN.
  - (* ty_exfalso *) eapply f_exfalso; cvN.
  - (* ty_idform *) eapply f_idform; cvN.
  - (* ty_refl *) eapply f_refl; cvN.
  - (* ty_J *) eapply f_J; cvN.
  - (* ty_H *) eapply f_H; cvN.
  - (* ty_openform *) eapply f_openform; cvN.
  - (* ty_box *) eapply f_box; cvN.
  - (* ty_unbox *) eapply f_unbox; cvN.
  - (* ty_closedform *) eapply f_closedform; cvN.
  - (* ty_cbox *) eapply f_cbox; cvN.
  - (* ty_letbox *) eapply f_letbox; cvN.
  - (* ty_fallform *) eapply f_fallform; cvN.
  - (* ty_Lam *) eapply f_Lam; cvN.
  - (* ty_inst *) eapply f_inst; cvN.
  - (* ty_unitTform *) eapply f_unitTform; cvN.
  - (* ty_starT *) eapply f_starT; cvN.
  - (* ty_sigform *) eapply f_sigform; cvN.
  - (* ty_pair *) eapply f_pair; cvN.
  - (* ty_fst *) eapply f_fst; cvN.
  - (* ty_snd *) eapply f_snd; cvN.
  - (* ty_sumform *) eapply f_sumform; cvN.
  - (* ty_inl *) eapply f_inl; cvN.
  - (* ty_inr *) eapply f_inr; cvN.
  - (* ty_case *) eapply f_case; cvN.
  - (* ty_flatform *) eapply f_flatform; cvN.
  - (* ty_fint *) eapply f_fint; cvN.
  - (* ty_flet *) eapply f_flet; cvN.
  - (* ty_sharpform *) eapply f_sharpform; cvN.
  - (* ty_sint *) eapply f_sint; cvN.
  - (* ty_sel *) eapply f_sel; cvN.
  - (* ty_coe *) eapply f_coe; cvN.
  - (* ty_existsform *) eapply f_existsform; cvN.
  - (* ty_pack *) eapply f_pack; cvN.
  - (* ty_unpack *) eapply f_unpack; cvN.
  - (* ty_paramform *) eapply f_paramform; cvN.
  - (* ty_plam *) eapply f_plam; cvN.
  - (* ty_papp *) eapply f_papp; cvN.
  - (* ty_subst *) eapply f_ty_subst; cvN.
  - (* ty_csubst *) eapply f_ty_csubst; cvN.
  - (* tyeq_decode *) eapply f_tyeq_decode; cvN.
  - (* tyeq_refl *) eapply f_tyeq_refl; cvN.
  - (* tyeq_sym *) eapply f_tyeq_sym; cvN.
  - (* tyeq_trans *) eapply f_tyeq_trans; cvN.
  - (* tyeq_wkr *) eapply f_tyeq_wkr; cvN.
  - (* tyeq_discharge *) eapply f_tyeq_discharge; cvN.
  - (* tyeq_wk *) eapply f_tyeq_wk; cvN.
  - (* tyeq_subst *) eapply f_tyeq_subst; cvN.
  - (* tyeq_csubst *) eapply f_tyeq_csubst; cvN.
  - (* tyeq_liftT *) eapply f_tyeq_lift; [apply kle_S_T | eassumption].
  - (* tyeq_prop_collapse *) eapply f_tyeq_prop; eassumption.
  - (* tyeq_pi *) eapply f_tyeq_pi; cvN.
  - (* tyeq_sig *) eapply f_tyeq_sig; cvN.
  - (* tyeq_sum *) eapply f_tyeq_sum; cvN.
  - (* tyeq_id *) eapply f_tyeq_id; cvN.
  - (* tyeq_closed *) eapply f_tyeq_closed; cvN.
  - (* tyeq_flat *) eapply f_tyeq_flat; cvN.
  - (* tyeq_sharp *) eapply f_tyeq_sharp; cvN.
  - (* tyeq_fall *) eapply f_tyeq_fall; cvN.
  - (* tyeq_exists *) eapply f_tyeq_exists; cvN.
  - (* tyeq_param *) eapply f_tyeq_param; cvN.
  - (* tyeq_st_open *) eapply VTyEq_open_st, f_decode; eassumption.
  - (* tyeq_st_flat *) eapply VTyEq_flat_st, f_decode; eassumption.
  - (* tyeq_st_sharp *) eapply VTyEq_sharp_st, f_decode; eassumption.
  - (* tyeq_st_fall *) eapply VTyEq_fall_st; [eapply f_decode; eassumption | eapply f_decode; eassumption | cvN | eassumption].
  - (* tyeq_st_exists *) eapply VTyEq_exists_st; [eapply f_decode; eassumption | eapply f_decode; eassumption | cvN | eassumption].
  - (* tyeq_param_irr *) eapply f_tyeq_param_irr; cvN.
  - (* eq_refl' *) eapply f_eq_refl; cvN.
  - (* eq_sym *) eapply f_eq_sym; cvN.
  - (* eq_trans *) eapply f_eq_trans; cvN.
  - (* eq_conv *) eapply f_eq_conv; cvN.
  - (* eq_wk *) eapply f_eq_wk; cvN.
  - (* eq_wkr *) eapply f_eq_wkr; cvN.
  - (* eq_discharge *) eapply f_eq_discharge; cvN.
  - (* eq_cumulT *) eapply f_eq_cumulT; cvN.
  - (* eq_liftT *) eapply f_eq_liftT; cvN.
  - (* eq_lowerT *) eapply f_eq_lowerT; eassumption.
  - (* eq_structural *) eapply VTmEq_unlock; eassumption.
  - (* eq_contracted_sharp *) eapply f_eq_contracted; eassumption.
  - (* prop_irr *) eapply f_prop_irr; cvN.
  - (* pi_beta *) eapply f_pi_beta; cvN.
  - (* pi_eta *) eapply f_pi_eta; cvN.
  - (* J_beta *) eapply f_J_beta; cvN.
  - (* H_beta *) eapply f_H_beta; cvN.
  - (* J_beta_refl *) eapply f_J_beta_refl; eassumption.
  - (* H_beta_refl *) eapply f_H_beta_refl; eassumption.
  - (* open_beta *) eapply f_open_beta; cvN.
  - (* open_eta *) eapply f_open_eta; cvN.
  - (* closed_beta *) eapply f_closed_beta; cvN.
  - (* fall_beta *) eapply f_fall_beta; cvN.
  - (* fall_eta *) eapply f_fall_eta; cvN.
  - (* fall_irr *) eapply f_fall_irr; [apply hp_here | cvN ..].
  - (* cong_pi *) eapply f_cong_pi; cvN.
  - (* cong_app *) eapply f_cong_app; cvN.
  - (* cong_id *) eapply f_cong_id; cvN.
  - (* cong_lam *) eapply f_cong_lam; cvN.
  - (* cong_exfalso *) eapply f_cong_exfalso; cvN.
  - (* cong_refl *) eapply f_cong_refl; cvN.
  - (* cong_J *) eapply f_cong_J; cvN.
  - (* cong_H *) eapply f_cong_H; cvN.
  - (* cong_open *) eapply f_cong_open; cvN.
  - (* cong_box *) eapply f_cong_box; cvN.
  - (* cong_unbox *) eapply f_cong_unbox; cvN.
  - (* cong_closed *) eapply f_cong_closed; cvN.
  - (* cong_cbox *) eapply f_cong_cbox; cvN.
  - (* cong_letbox *) eapply f_cong_letbox; cvN.
  - (* cong_fall *) eapply f_cong_fall; cvN.
  - (* cong_Lam *) eapply f_cong_Lam; cvN.
  - (* cong_inst *) eapply f_cong_inst; cvN.
  - (* unitT_eta *) eapply f_unitT_eta; cvN.
  - (* sig_beta1 *) eapply f_sig_beta1; cvN.
  - (* sig_beta2 *) eapply f_sig_beta2; cvN.
  - (* sig_eta *) eapply f_sig_eta; cvN.
  - (* sum_beta_inl *) eapply f_sum_beta_inl; cvN.
  - (* sum_beta_inr *) eapply f_sum_beta_inr; cvN.
  - (* cong_sig *) eapply f_cong_sig; cvN.
  - (* cong_pair *) eapply f_cong_pair; cvN.
  - (* cong_fst *) eapply f_cong_fst; cvN.
  - (* cong_snd *) eapply f_cong_snd; cvN.
  - (* cong_sum *) eapply f_cong_sum; cvN.
  - (* cong_inl *) eapply f_cong_inl; cvN.
  - (* cong_inr *) eapply f_cong_inr; cvN.
  - (* cong_case *) eapply f_cong_case; cvN.
  - (* flat_beta *) eapply f_flat_beta; cvN.
  - (* sharp_beta *) eapply f_sharp_beta; cvN.
  - (* sharp_eta *) eapply f_sharp_eta; cvN.
  - (* cong_flat *) eapply f_cong_flat; cvN.
  - (* cong_fint *) eapply f_cong_fint; cvN.
  - (* cong_flet *) eapply f_cong_flet; cvN.
  - (* cong_sharp *) eapply f_cong_sharp; cvN.
  - (* cong_sint *) eapply f_cong_sint; cvN.
  - (* cong_sel *) eapply f_cong_sel; cvN.
  - (* coe_irr *) eapply f_coe_irr; cvN.
  - (* cong_coe *) eapply f_cong_coe; cvN.
  - (* exists_beta *) eapply f_exists_beta; cvN.
  - (* exists_irr *) eapply f_exists_irr; cvN.
  - (* cong_exists *) eapply f_cong_exists; cvN.
  - (* cong_pack *) eapply f_cong_pack; cvN.
  - (* cong_unpack *) eapply f_cong_unpack; cvN.
  - (* st_unbox *) eapply f_unbox_st; eassumption.
  - (* st_sel *) eapply f_sel_st; [eapply VTy_unlock | eapply VTm_unlock]; eassumption.
  - (* st_inst *) eapply f_inst_st; cvN.
  - (* st_fint *) eapply f_fint_st; [eapply VTy_unlock | eapply VTm_unlock]; eassumption.
  - (* st_pack *) eapply f_pack_st; cvN.
  - (* param_beta *) eapply f_param_beta; cvN.
  - (* cong_param *) eapply f_cong_param; cvN.
  - (* cong_plam *) eapply f_cong_plam; cvN.
  - (* cong_papp *) eapply f_cong_papp; cvN.
  - (* eq_subst *) eapply f_eq_subst; cvN.
  - (* eq_csubst *) eapply f_eq_csubst; cvN.
Qed.

Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** The identity substitution is valid *)

Lemma wren_cshift B k G D r : wren D r (ecrisp B k :: G) -> wren D (fun n => r (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. specialize (Hl (S n) (wk A) k' (look_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hl. rewrite ren_ren in Hl. exact Hl.
  - intros HQ. apply Hp. apply hp_crisp. assumption.
  - intros n A k' Hn. specialize (Hc (S n) (wk A) k' (cl_cthere _ _ _ _ _ _ Hn)).
    unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
Qed.

Lemma wren_unlock m G D r : (m = Mflat -> haspred G) -> wren D r (elock m :: G) -> wren D r G.
Proof.
  intros Hm (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k Hn. apply Hl. destruct m.
    + apply look_flat. apply cl_phase; [exact Hn | exact (Hm eq_refl)].
    + apply look_sharp. exact Hn.
  - intros HQ. apply Hp. apply hp_lock. exact HQ.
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

(** Behind a [♭]-lock outside [¶], only the crisp variables need to be
    accessible. *)
Lemma VSubEq_ren_both D : wf D -> haspred D -> forall G, wf G ->
  (forall r, wren D r G -> VSubEq D (fun n => tvar (r n)) (fun n => tvar (r n)) G) /\
  (forall r, hasp G = false -> (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) ->
     VSubEqC D (fun n => tvar (r n)) (fun n => tvar (r n)) G).
Proof.
  intros Hw Hp. induction G as [|[A k| |A k|[|]] G IH]; intros HG; split; intros r; cbn.
  - intros _. exact I.
  - intros _ _. exact I.
  - (* evar *) intros w. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    pose proof (proj1 (IH HG') _ (wren_shift _ _ _ _ _ w)) as V. split; [exact V|].
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp V) as [P (X & _)].
    destruct w as (_ & Hl & _). exact (VEnt_ren _ _ _ _ _ Hw X (Hl 0 (wk A) k (look_here A k G))).
  - intros Hn Hc. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    apply (proj2 (IH HG')); [exact Hn|]. intros n B k' Hl.
    specialize (Hc (S n) (wk B) k' (cl_there _ _ _ _ _ _ Hl)). unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
  - (* restriction *) intros w. split; [exact (proj1 (IH (wf_inv_restr _ HG)) _ (wren_unrestr _ _ _ w)) |].
    destruct w as (_ & _ & Hq & _). apply Hq. constructor.
  - intros Hn. discriminate Hn.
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
    destruct (hasp G) eqn:E.
    + exact (proj1 (IH HG') _ (wren_unlock Mflat _ _ _ (fun _ => proj1 (hasp_haspred _) E) w)).
    + apply (proj2 (IH HG')); [reflexivity|]. intros n B k' Hl. destruct w as (_ & _ & _ & Hc).
      exact (Hc _ _ _ (cl_flat _ _ _ _ Hl)).
  - intros Hn Hc. exact (proj2 (IH (wf_inv_lock _ _ HG)) _ Hn (fun n B k' Hl => Hc _ _ _ (cl_flat _ _ _ _ Hl))).
  - (* ♯-lock *) intros w. exact (proj1 (IH (wf_inv_lock _ _ HG)) _ (wren_unlock Msharp _ _ _ (fun E => ltac:(discriminate)) w)).
  - intros Hn Hc. apply (proj1 (IH (wf_inv_lock _ _ HG))). repeat split; [exact Hw | | |].
    + intros n B k' Hl. exact (clookup_lookup _ _ _ _ (Hc _ _ _ (cl_sharp _ _ _ _ Hl))).
    + intros HP. exfalso. exact (hasp_false_haspred _ Hn HP).
    + intros n B k' Hl. exact (Hc _ _ _ (cl_sharp _ _ _ _ (clookup_lookup _ _ _ _ Hl))).
Qed.

Lemma VSubEq_ren D r G : wf D -> haspred D -> wf G -> wren D r G ->
  VSubEq D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof. intros Hw Hp HG w. exact (proj1 (VSubEq_ren_both D Hw Hp G HG) r w). Qed.

Lemma VSubEq_id G : wf G -> haspred G -> VSubEq G tvar tvar G.
Proof. intros Hw Hp. exact (VSubEq_ren G (fun n => n) G Hw Hp Hw (wren_id _ Hw)). Qed.

(** ** Reducibility of well-typed terms at [¶]-worlds *)

Theorem reducible G t A k : haspred G -> typ G t A k ->
  exists P, LRl (rank k) G A k P /\ pTm P t.
Proof.
  intros Hp Ht. pose proof (typ_wf _ _ _ _ Ht) as Hw.
  destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Ht G tvar tvar Hw Hp (VSubEq_id _ Hw Hp)) as [P (X & _ & H)].
  rewrite !subst_id in X, H. exists P. split; [exact X | exact (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H))].
Qed.
