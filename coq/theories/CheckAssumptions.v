(** * Axiom check

    Every main theorem, the derived rules of [STEscape.v] and
    [ClosedElim.v], and the lemmas of [LocksPhase.v] and
    [Functionality.v] should be "Closed under the global context". *)

From IGTT Require Import SoundMain NDecl NSubstTyp Presup NFundMain CFundMain CComplete Decide DeclAdm
  ShapeTransparency STEscape LocksPhase Functionality ClosedElim Extension.

(** Metatheory of the typing rules *)
Print Assumptions substitution.
Print Assumptions presupposition.

(** Soundness and consistency *)
Print Assumptions soundness.
Print Assumptions relative_consistency.

(** Normalisation and decidability *)
Print Assumptions fundamental.
Print Assumptions fundamentalC.
Print Assumptions complete_c.
Print Assumptions complete_ty_c.
Print Assumptions conv_iff_nf_c.
Print Assumptions tyeq_iff_nfT_c.
Print Assumptions tyeq_code_nopc.
Print Assumptions conversion_decidable.

(** Derived rules *)
Print Assumptions eq_contracted_adm.
Print Assumptions exists_eta.
Print Assumptions flat_eta.
Print Assumptions flat_eta_var.
Print Assumptions exists_eta_full.
Print Assumptions fall_eta_one.
Print Assumptions Lam_cong_one.
Print Assumptions fall_beta_moved.
Print Assumptions tyeq_open.
Print Assumptions open_open.
Print Assumptions open_flat.
Print Assumptions open_sharp.
Print Assumptions open_fall.
Print Assumptions open_exists.
Print Assumptions locks_phase_flat.
Print Assumptions locks_phase_sharp.
Print Assumptions locks_phase_move.
Print Assumptions locks_phase_typ.
Print Assumptions locks_phase_tmeq.
Print Assumptions tyeq_unlock_phase.
Print Assumptions functionality_ty.
Print Assumptions functionality_tm.
Print Assumptions letbox_st.
Print Assumptions letbox_st_at.
Print Assumptions ty_letbox_prop.
Print Assumptions closed_beta_prop.
Print Assumptions cong_letbox_prop.
Print Assumptions ty_cex.
Print Assumptions cex_beta.
Print Assumptions ty_xce.
Print Assumptions xce_beta.
Print Assumptions closed_descend.
Print Assumptions extension.
