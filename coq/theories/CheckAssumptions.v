(** * Axiom check

    Every main theorem, and the rules of [STEscape.v], should be
    "Closed under the global context". *)

From IGTT Require Import SoundMain NFundMain CFundMain NDecl Decide ShapeTransparency STEscape.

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
