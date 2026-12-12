(** * Transcription to [N]: the first Reedy combinator, and the checker gap

    [notes/tower.md] §8 (O2). The two-path transport [tr2], from which
    Reedy squares are built ([TowerSq.Sq]), is a closed [N]-term and the
    verified checker types it. But the *degeneracy* of a Reedy square,
    [refl : Sq p p refl refl], is typed in [N] only up to [J]-β
    ([tr2 refl refl p ≡ p]); the checker of [RDCheck.v] compares types
    syntactically and cannot infer a literal [refl], so it rejects it
    ([sqdeg_not_checked]). Every Reedy
    cell of dimension [≥ 2] (degeneracies, [coe^k], [J^r^k]) needs such
    conversions in its type. The certified checker with conversion
    [RDACheck.ackn] accepts the degenerate square ([sqdegN_ty]); the
    generated cells are checked with it in [TowerFillN.v]. *)

From Coq Require Import List Arith Lia String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping RDCheck RDNamed RDACheck.
Open Scope string_scope.

Section Lvl.
Variable i : nat.
Notation "'λ' x , b" := (Lam x b) (at level 200, x at level 0, b at level 200).
Notation "f @@ a" := (App f a) (at level 40, left associativity).

(** [tr2 B x x' y y' q0 q1 p : Id B x' y'] for [p : Id B x y]. *)
Definition tr2N : nm :=
  λ "B", λ "x", λ "x'", λ "y", λ "y'", λ "q0", λ "q1", λ "p",
    J "y1" "r1" (Id (V "B") (V "x'") (V "y1"))
      (J "x1" "r0" (Id (V "B") (V "x1") (V "y")) (V "p") (V "q0")) (V "q1").
Definition tr2T : nm :=
  Pi "B" (U i) (Pi "x" (V "B") (Pi "x'" (V "B") (Pi "y" (V "B") (Pi "y'" (V "B")
    (Arr (Id (V "B") (V "x") (V "x'")) (Arr (Id (V "B") (V "y") (V "y'"))
      (Arr (Id (V "B") (V "x") (V "y")) (Id (V "B") (V "x'") (V "y'"))))))))).
Lemma tr2N_ty D : twf D -> tty D (db [] tr2N) (db [] tr2T).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** The degenerate square [λ B x y p. refl : Sq p p refl refl], with
    [tr2] inlined (so no β-redex of a λ is involved). *)
Definition sqdegN : nm := λ "B", λ "x", λ "y", λ "p", Refl.
Definition sqdegT : nm :=
  Pi "B" (U i) (Pi "x" (V "B") (Pi "y" (V "B") (Pi "p" (Id (V "B") (V "x") (V "y"))
    (Id (Id (V "B") (V "x") (V "y"))
        (J "y1" "r1" (Id (V "B") (V "x") (V "y1"))
           (J "x1" "r0" (Id (V "B") (V "x1") (V "y")) (V "p") Refl) Refl)
        (V "p"))))).

(** The same term against the [J]-β-reduced type is accepted. *)
Definition sqdegT' : nm :=
  Pi "B" (U i) (Pi "x" (V "B") (Pi "y" (V "B") (Pi "p" (Id (V "B") (V "x") (V "y"))
    (Id (Id (V "B") (V "x") (V "y")) (V "p") (V "p"))))).
Lemma sqdeg'_checked : ckn sqdegN sqdegT' = true.
Proof. vm_compute. reflexivity. Qed.

(** The syntactic checker rejects it, although it is typable in [N] by
    [T_conv] ([J]-β twice). Two features are missing: [J]-β in type
    comparison, and inference for a literal [refl] in principal position
    (needed to even type the redex [tr2 refl refl p]). *)
Lemma sqdeg_not_checked : ckn sqdegN sqdegT = false.
Proof. vm_compute. reflexivity. Qed.
End Lvl.

(** The checker with conversion, [RDACheck.ackn], accepts it. *)
Lemma sqdegN_ty D : twf D -> tty D (db [] sqdegN) (db [] (sqdegT 0)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.
