(** * Main result: phase-0 normalisation, proofs exempt.

    [NormalisationLx True] (the statement of [RDNfLx.v] with the changes
    (P1), (P2) and (P3) to the normal forms): every MLTT term typed at a
    phase-0 context of normal types, at a normal type, is equal to an MLTT
    normal form at that type. *)

From IGTT Require Import Syntax Typing RDExist RDNfLx RDNfLFundJ RDNfLFundJne RDNfLNorm.

Theorem NormalisationLx_True : NormalisationLx True.
Proof. exact (NormalisationLx_True_Jne J_ne). Qed.

Print Assumptions NormalisationLx_True.
