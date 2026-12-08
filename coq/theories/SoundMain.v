(** * The soundness theorem: assembly of the cases. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NSubst TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongFall SoundCongJ SoundCongMisc SoundCongFun SoundUnit SoundSig SoundSum SoundSumCase SoundCoe SoundExists
  SoundFlat SoundST.

(** ** The type-level congruences of ∀ and ∃

    The rules [tyeq_fall] and [tyeq_exists] have no premise saying that the
    family [B] is constant under [¶] and [♯] (the premise of [ty_fallform]
    and [ty_existsform]). At phase 2 their conclusion includes the equality
    of the validity predicates [fallC]/[existsC] of the two sides. Typing
    those bodies uses the conversion [E B[a] ≡ E B[err]] (the constancy),
    which the target theory, having no inversion of typing, cannot recover
    from the well-formedness premises [isty G (∀A.B)]. With the constancy
    of [B], the congruences hold: [s_tyeq_fall_cst] and [s_tyeq_exists_cst].
    So the theorem takes the soundness of these two rules as hypotheses; they
    are discharged as soon as the rules carry the premise
    [tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k]. *)

Definition fall_tyeq_sound : Prop := forall G A A' B B' kA k,
  Ptyeq G A A' kA -> Ptyeq (evar A kA :: G) B B' k ->
  Pisty G (tfall kA k A B) (kpi kA k) -> Pisty G (tfall kA k A' B') (kpi kA k) ->
  Ptyeq G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).

Definition exists_tyeq_sound : Prop := forall G A A' B B' kA k,
  Ptyeq G A A' kA -> Ptyeq (evar A kA :: G) B B' k ->
  Pisty G (texists kA k A B) (kpi kA k) -> Pisty G (texists kA k A' B') (kpi kA k) ->
  Ptyeq G (texists kA k A B) (texists kA k A' B') (kpi kA k).

(** ** The theorem *)

Theorem soundness : fall_tyeq_sound -> exists_tyeq_sound ->
  (forall G, wf G -> Pwf G) /\
  (forall G A k, isty G A k -> Pisty G A k) /\
  (forall G t A k, typ G t A k -> Ptyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ptyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ptmeq G a b A k).
Proof.
  intros Hfall Hexists. apply igtt_mut; intros.
  (* wf *)
  - apply s_wf_nil.
  - eapply s_wf_var; eassumption.
  - eapply s_wf_restr; eassumption.
  - eapply s_wf_crisp; eassumption.
  - eapply s_wf_lock; eassumption.
  (* isty *)
  - eapply s_decode; eassumption.
  - eapply sr_isty_wk; eassumption.
  - eapply s_isty_wkr; eassumption.
  - eapply sr_isty_discharge; eassumption.
  - eapply sr_isty_subst; eassumption.
  - eapply sr_isty_csubst; eassumption.
  (* typ *)
  - eapply s_var; eassumption.
  - eapply s_conv; eassumption.
  - eapply s_wk; eassumption.
  - eapply s_wkr; eassumption.
  - eapply s_discharge; eassumption.
  - apply (s_sortform G (kT i)); assumption.
  - apply (s_sortform G kP); assumption.
  - exact (s_cumul G A (kT i) H).
  - exact (s_lift G t A (kT i) H).
  - exact (s_lower G t A (kT i) H H0).
  - eapply s_piform; eassumption.
  - eapply s_lam; eassumption.
  - eapply s_app; eassumption.
  - eapply s_unitform; eassumption.
  - eapply s_star; eassumption.
  - eapply s_emptyform; eassumption.
  - eapply s_exfalso; eassumption.
  - eapply s_idform; eassumption.
  - eapply s_refl; eassumption.
  - eapply s_J; eassumption.
  - eapply s_H_flat; eassumption.
  - eapply s_openform; eassumption.
  - eapply s_box; eassumption.
  - eapply s_unbox; eassumption.
  - eapply s_closedform; eassumption.
  - eapply s_cbox; eassumption.
  - eapply s_letbox; eassumption.
  - eapply s_fallform; eassumption.
  - eapply s_Lam; eassumption.
  - eapply s_inst; eassumption.
  - eapply sr_unitTform; eassumption.
  - eapply sr_starT; eassumption.
  - eapply sr_sigform; eassumption.
  - eapply sr_pair; eassumption.
  - eapply sr_fst; eassumption.
  - eapply sr_snd; eassumption.
  - eapply sr_sumform; eassumption.
  - eapply sr_inl; eassumption.
  - eapply sr_inr; eassumption.
  - eapply sr_case; eassumption.
  - eapply s_flatform; eassumption.
  - eapply s_fint; eassumption.
  - eapply s_flet; eassumption.
  - eapply s_sharpform; eassumption.
  - eapply s_sint; eassumption.
  - eapply s_sel; eassumption.
  - eapply s_coe; eassumption.
  - eapply s_existsform; eassumption.
  - eapply s_pack; eassumption.
  - eapply s_unpack; eassumption.
  - eapply s_paramform; eassumption.
  - eapply s_plam; eassumption.
  - eapply s_papp; eassumption.
  - eapply sr_ty_subst; eassumption.
  - eapply sr_ty_csubst; eassumption.
  (* tyeq *)
  - eapply s_tyeq_decode; eassumption.
  - eapply s_tyeq_refl; eassumption.
  - eapply s_tyeq_sym; eassumption.
  - eapply s_tyeq_trans; eassumption.
  - eapply s_tyeq_wkr; eassumption.
  - eapply s_tyeq_discharge; eassumption.
  - eapply sr_tyeq_wk; eassumption.
  - eapply sr_tyeq_subst; eassumption.
  - eapply sr_tyeq_csubst; eassumption.
  - exact (s_tyeq_lift G A B (kT i) H).
  - eapply s_tyeq_prop_collapse; eassumption.
  - eapply s_tyeq_pi; eassumption.
  - eapply s_tyeq_sig; eassumption.
  - eapply s_tyeq_sum; eassumption.
  - eapply s_tyeq_id; eassumption.
  - eapply s_tyeq_closed; eassumption.
  - eapply sr_tyeq_flat; eassumption.
  - eapply sr_tyeq_sharp; eassumption.
  - (* tyeq_fall: see [fall_tyeq_sound] *) eapply Hfall; eassumption.
  - (* tyeq_exists: see [exists_tyeq_sound] *) eapply Hexists; eassumption.
  - eapply s_tyeq_param; eassumption.
  - eapply s_tyeq_st_open; eassumption.
  - eapply s_tyeq_st_flat; eassumption.
  - eapply s_tyeq_st_sharp; eassumption.
  - eapply s_tyeq_st_fall; eassumption.
  - eapply s_tyeq_st_exists; eassumption.
  - eapply s_tyeq_param_irr; eassumption.
  (* tmeq *)
  - eapply s_eq_refl; eassumption.
  - eapply s_eq_sym; eassumption.
  - eapply s_eq_trans; eassumption.
  - eapply s_eq_conv; eassumption.
  - eapply s_eq_wk; eassumption.
  - eapply s_eq_wkr; eassumption.
  - eapply s_eq_discharge; eassumption.
  - exact (s_eq_cumul G A B (kT i) H).
  - exact (s_eq_lift G a b A (kT i) H).
  - exact (s_eq_lower G a b A (kT i) H H0).
  - (* eq_structural *) match goal with H : Ptmeq (elock Msharp :: _) _ _ _ _ |- _ => exact H end.
  - (* eq_contracted_sharp *) eapply s_eq_contracted; eassumption.
  - eapply s_prop_irr; eassumption.
  - eapply s_pi_beta; eassumption.
  - eapply s_pi_eta; eassumption.
  - eapply s_J_beta; eassumption.
  - eapply s_H_beta_flat; eassumption.
  - eapply s_J_beta_refl; eassumption.
  - eapply s_H_beta_refl_flat; eassumption.
  - eapply s_open_beta; eassumption.
  - eapply s_open_eta; eassumption.
  - eapply s_closed_beta; eassumption.
  - eapply s_fall_beta; eassumption.
  - eapply s_fall_eta; eassumption.
  - eapply s_fall_irr; [apply hp_here | eassumption ..].
  - eapply s_cong_pi; eassumption.
  - eapply s_cong_app; eassumption.
  - eapply s_cong_id; eassumption.
  - eapply sr_cong_lam; eassumption.
  - eapply sr_cong_exfalso; eassumption.
  - eapply sr_cong_refl; eassumption.
  - eapply sr_cong_J; eassumption.
  - eapply sr_cong_H_flat; eassumption.
  - eapply s_cong_open; eassumption.
  - eapply sr_cong_box; eassumption.
  - eapply sr_cong_unbox; eassumption.
  - eapply sr_cong_closed; eassumption.
  - eapply sr_cong_cbox; eassumption.
  - eapply sr_cong_letbox; eassumption.
  - eapply sr_cong_fall; eassumption.
  - eapply sr_cong_Lam; eassumption.
  - eapply sr_cong_inst; eassumption.
  - eapply sr_unitT_eta; eassumption.
  - eapply sr_sig_beta1; eassumption.
  - eapply sr_sig_beta2; eassumption.
  - eapply sr_sig_eta; eassumption.
  - eapply sr_sum_beta_inl; eassumption.
  - eapply sr_sum_beta_inr; eassumption.
  - eapply sr_cong_sig; eassumption.
  - eapply sr_cong_pair; eassumption.
  - eapply sr_cong_fst; eassumption.
  - eapply sr_cong_snd; eassumption.
  - eapply sr_cong_sum; eassumption.
  - eapply sr_cong_inl; eassumption.
  - eapply sr_cong_inr; eassumption.
  - eapply sr_cong_case; eassumption.
  - eapply s_flat_beta; eassumption.
  - eapply s_sharp_beta; eassumption.
  - eapply s_sharp_eta; eassumption.
  - eapply sr_cong_flat; eassumption.
  - eapply sr_cong_fint; eassumption.
  - eapply sr_cong_flet; eassumption.
  - eapply sr_cong_sharp; eassumption.
  - eapply sr_cong_sint; eassumption.
  - eapply sr_cong_sel; eassumption.
  - eapply s_coe_irr; eassumption.
  - eapply s_cong_coe; eassumption.
  - eapply s_exists_beta; eassumption.
  - eapply s_exists_irr; eassumption.
  - eapply s_cong_exists; eassumption.
  - eapply s_cong_pack; eassumption.
  - eapply s_cong_unpack; eassumption.
  - eapply s_st_unbox; [eassumption | eassumption | apply hp_here].
  - eapply s_st_sel; eassumption.
  - eapply s_st_inst; eassumption.
  - eapply s_st_fint; eassumption.
  - eapply s_st_pack; eassumption.
  - eapply s_param_beta; eassumption.
  - eapply s_cong_param; eassumption.
  - eapply s_cong_plam; eassumption.
  - eapply s_cong_papp; eassumption.
  - eapply sr_eq_subst; eassumption.
  - eapply sr_eq_csubst; eassumption.
Qed.

Print Assumptions soundness.

(** ** Relative consistency

    A closed SepTT proof of [𝟎] translates to a closed target term of
    type [⊥] (the validity layer of [𝟎] is the empty proposition). So
    SepTT is consistent if MLTT + SProp + unit-η is. *)
Corollary relative_consistency t : fall_tyeq_sound -> exists_tyeq_sound ->
  typ [] t tempty kP -> tty [] (V t) tBot.
Proof.
  intros Hf Hx H. destruct (soundness Hf Hx) as (_ & _ & S & _).
  destruct (S _ _ _ _ H 2 (le_n _) s_wf_nil) as (_ & _ & _ & HV).
  exact (HV (le_n 2)).
Qed.

Print Assumptions relative_consistency.
