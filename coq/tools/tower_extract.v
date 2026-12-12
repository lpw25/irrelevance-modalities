(** Driver for the tower generators ([theories/TowerFill.v],
    [theories/TowerFund.v], [theories/TowerLam.v]): extracts the printers
    to OCaml. Run by [tools/tower_gen.sh]; not part of the build. *)
From Coq Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString.
From IGTT Require Import TowerFill TowerFund TowerLam.
Definition fill_out := print_file 3 3.
Definition fund_out := fund_file 2 2.
Definition lam_out := lam_file 2.
Extraction "tools/tower_gen_out.ml" fill_out fund_out lam_out.
