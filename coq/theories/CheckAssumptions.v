(** * Axiom check

    Every main theorem, and the rules of [STEscape.v], should be
    "Closed under the global context", and so should the derived
    eliminators of the closed modalities in [ClosedElim.v]. *)

From IGTT Require Import SoundMain NFundMain CFundMain NDecl Decide ShapeTransparency STEscape LocksPhase Functionality
  ClosedElim Extension GhostLoops GhostSeparation ParamTypes.

Print Assumptions soundness.
Print Assumptions relative_consistency.
Print Assumptions tmeq_dec.
Print Assumptions tyeq_dec.
Print Assumptions fundamental.
Print Assumptions fundamentalC.
Print Assumptions eq_contracted_adm.
Print Assumptions exists_eta.
Print Assumptions flat_eta.
Print Assumptions flat_eta_var.
Print Assumptions exists_eta_full.
Print Assumptions fall_eta_one.
Print Assumptions Lam_cong_one.
Print Assumptions fall_beta_moved.
Print Assumptions openE_shape.
Print Assumptions openE_open.
Print Assumptions openE_flat.
Print Assumptions openE_sharp.
Print Assumptions openE_fall.
Print Assumptions openE_exists.
Print Assumptions boxE_code_open.
Print Assumptions locks_phase_flat.
Print Assumptions locks_phase_sharp.
Print Assumptions locks_phase_move.
Print Assumptions locks_phase_typ.
Print Assumptions locks_phase_tmeq.
Print Assumptions tyeq_unlock_phase.
Print Assumptions functionality_ty.
Print Assumptions functionality_tm.
Print Assumptions functionality_tm_c.
Print Assumptions functionality_ty_e.
Print Assumptions functionality_tm_e.
Print Assumptions letbox_st.
Print Assumptions letbox_st_at.
Print Assumptions ty_letbox_irr.
Print Assumptions closed_beta_irr.
Print Assumptions cong_letbox_irr.
Print Assumptions ty_cex.
Print Assumptions cex_beta.
Print Assumptions ty_xce.
Print Assumptions xce_beta.
Print Assumptions closedE_descend.
Print Assumptions extension.
Print Assumptions apK_eq_cK.
Print Assumptions jP_eq_cP.
Print Assumptions coeK_eq_refl.
Print Assumptions ghost_uip.
Print Assumptions trP_eq_trQ.
Print Assumptions ty_plam.
Print Assumptions ty_papp.
Print Assumptions param_beta.
Print Assumptions param_irr.
Print Assumptions param_irr_gen.
Print Assumptions isty_param.
