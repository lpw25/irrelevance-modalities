(** * The soundness theorem: assembly of the cases. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongFall SoundCongJ SoundCongMisc SoundCongFun SoundUnit SoundSig SoundSum SoundSumCase.

Theorem soundness :
  (forall G, wf G -> Pwf G) /\
  (forall G A k, isty G A k -> Pisty G A k) /\
  (forall G t A k, typ G t A k -> Ptyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ptyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ptmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  (* wf *)
  - apply s_wf_nil.
  - eapply s_wf_var; eassumption.
  - eapply s_wf_restr; eassumption.
  (* isty *)
  - eapply s_decode; eassumption.
  - eapply s_decode_erased; eassumption.
  - eapply sr_isty_wk; eassumption.
  - eapply s_isty_wkr; eassumption.
  - eapply sr_isty_discharge; eassumption.
  - eapply sr_isty_subst; eassumption.
  (* typ *)
  - eapply s_var; eassumption.
  - eapply s_conv; eassumption.
  - eapply s_wk; eassumption.
  - eapply s_wkr; eassumption.
  - eapply s_discharge; eassumption.
  - apply (s_sortform G (kT i)); assumption.
  - apply (s_sortform G (kG i)); assumption.
  - apply (s_sortform G kP); assumption.
  - exact (s_cumul G A (kT i) H).
  - exact (s_cumul G A (kG i) H).
  - exact (s_lift G t A (kT i) H).
  - exact (s_lift G t A (kG i) H).
  - exact (s_lower G t A (kT i) H H0).
  - exact (s_lower G t A (kG i) H H0).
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
  - eapply s_Hc; eassumption.
  - eapply s_He; eassumption.
  - eapply s_openform; eassumption.
  - eapply s_box; eassumption.
  - eapply s_unbox; eassumption.
  - eapply s_closedform; eassumption.
  - eapply s_cbox; eassumption.
  - eapply s_letbox; eassumption.
  - eapply s_extform; eassumption.
  - eapply s_inS; eassumption.
  - eapply s_outS; eassumption.
  - eapply s_dummy; eassumption.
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
  - eapply sr_ty_subst; eassumption.
  (* tyeq *)
  - eapply s_tyeq_decode; eassumption.
  - eapply s_tyeq_decode_erased; eassumption.
  - eapply s_tyeq_refl; eassumption.
  - eapply s_tyeq_sym; eassumption.
  - eapply s_tyeq_trans; eassumption.
  - eapply s_tyeq_wkr; eassumption.
  - eapply s_tyeq_discharge; eassumption.
  - eapply sr_tyeq_wk; eassumption.
  - eapply sr_tyeq_subst; eassumption.
  (* tmeq *)
  - eapply s_eq_refl; eassumption.
  - eapply s_eq_sym; eassumption.
  - eapply s_eq_trans; eassumption.
  - eapply s_eq_conv; eassumption.
  - eapply s_eq_wk; eassumption.
  - eapply s_eq_wkr; eassumption.
  - eapply s_eq_discharge; eassumption.
  - exact (s_eq_cumul G A B (kT i) H).
  - exact (s_eq_cumul G A B (kG i) H).
  - exact (s_eq_lift G a b A (kT i) H).
  - exact (s_eq_lift G a b A (kG i) H).
  - exact (s_eq_lower G a b A (kT i) H H0).
  - exact (s_eq_lower G a b A (kG i) H H0).
  - eapply s_eq_contracted; eassumption.
  - eapply s_prop_irr; eassumption.
  - eapply s_ghost_irr; eassumption.
  - eapply s_pi_beta; eassumption.
  - eapply s_pi_eta; eassumption.
  - eapply s_J_beta; eassumption.
  - eapply s_H_beta; eassumption.
  - eapply s_J_beta_refl; eassumption.
  - eapply s_H_beta_refl; eassumption.
  - eapply s_open_beta; eassumption.
  - eapply s_open_eta; eassumption.
  - eapply s_closed_beta; eassumption.
  - eapply s_ext_beta; eassumption.
  - eapply s_ext_eta; eassumption.
  - eapply s_ext_irr; eassumption.
  - eapply s_fall_beta; eassumption.
  - eapply s_fall_eta; eassumption.
  - eapply s_fall_irr; eassumption.
  - eapply s_cong_pi; eassumption.
  - eapply s_cong_app; eassumption.
  - eapply s_cong_id; eassumption.
  - eapply s_cong_outS; eassumption.
  - eapply sr_cong_lam; eassumption.
  - eapply sr_cong_exfalso; eassumption.
  - eapply sr_cong_refl; eassumption.
  - eapply sr_cong_J; eassumption.
  - eapply sr_cong_Hc; eassumption.
  - eapply sr_cong_He; eassumption.
  - eapply sr_cong_open; eassumption.
  - eapply sr_cong_box; eassumption.
  - eapply sr_cong_unbox; eassumption.
  - eapply sr_cong_closed; eassumption.
  - eapply sr_cong_cbox; eassumption.
  - eapply sr_cong_letbox; eassumption.
  - eapply sr_cong_ext; eassumption.
  - eapply sr_cong_inS; eassumption.
  - eapply sr_cong_dummy; eassumption.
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
  - eapply sr_eq_subst; eassumption.
Qed.

Print Assumptions soundness.

(** ** Relative consistency

    A closed IGTT proof of [𝟎] translates to a closed target term of
    type [⊥] (the validity layer of [𝟎] is the empty proposition). So
    IGTT is consistent if MLTT + SProp + unit-η is. *)
Corollary relative_consistency t : typ [] t tempty kP -> tty [] (V t) tBot.
Proof.
  intros H. destruct soundness as (_ & _ & S & _).
  destruct (S _ _ _ _ H 2 (le_n _) s_wf_nil) as (_ & _ & _ & HV).
  exact (HV (le_n 2)).
Qed.

Print Assumptions relative_consistency.
