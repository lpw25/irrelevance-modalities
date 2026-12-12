(** * Strand B1 ([NormalisationL]): status.

    - [NormalisationL] (RDNfL.v) is false: [RDNfLCounter.NormalisationL_false]
      (codes are normal forms only at their minimal recorded sort) and
      [RDNfLCounter.NormalisationL_false_cumul] (a neutral code is not a
      normal form at a larger universe, even at the minimal sort).
    - Corrected normal forms [nfLx] (marked local copy, RDNfLx.v), with
      (P1) codes at every recorded sort, (P2) cumulativity at the switch,
      and optionally (P3, parameter [irrP]) proofs exempt from
      normalisation. The corrected statement is [NormalisationLx irrP].
    - With proofs normalised ([irrP := False]) the statement implies the
      consistency of the MLTT fragment at phase 0
      ([NormalisationLx_consistent]), in which [ℙ] is impredicative
      ([polyid_prop]).
    - Proved infrastructure for a proof of [NormalisationLx]: typing
      inversion for MLTT terms ([RDNfLGen.gen], [gen_var]), renaming of
      normal forms ([RDNfLRen.nfLx_ren]), no-confusion of normal codes at
      phase 0 ([RDNfLNoconf.normal_codes_same_head],
      [neLx_not_canonical]). *)

From IGTT Require Import Syntax Typing RDExist RDNfL RDNfLCounter RDNfLx RDNfLNoconf RDNfLGen RDNfLRen.

Check NormalisationL_false.
Print Assumptions NormalisationL_false.
Check NormalisationL_false_cumul.
Print Assumptions NormalisationL_false_cumul.
Check NormalisationLx_consistent.
Print Assumptions NormalisationLx_consistent.
Check polyid_prop.
Print Assumptions polyid_prop.
Check nfL_nfLx.
Check C1_fixed.
Check C2_fixed.
Print Assumptions C2_fixed.
Check neLx_not_canonical.
Print Assumptions neLx_not_canonical.
Check normal_codes_same_head.
Print Assumptions normal_codes_same_head.
Check gen.
Check gen_var.
Print Assumptions gen.
Print Assumptions gen_var.
Check nfLx_ren.
Print Assumptions nfLx_ren.
