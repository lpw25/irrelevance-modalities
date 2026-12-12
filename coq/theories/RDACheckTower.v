(** * Regression tests from the tower: [β]-laws of [Tr^2] and [CP^2]

    [TowerFillN.ackn_regressions] lists four generated terms that need
    [J]-β inside [Tr^2]-applications occurring in types, where the
    annotations to compare are convertible but not syntactically equal.
    The two [β]-laws are typed here. [CP^3] and [Tr^3] still exceed the
    checker's memory: their weak head reductions β-substitute into the
    annotated body of [Tr^2], whose λ- and application annotations (the
    remaining Π-telescopes) are copied at every step. *)

From Coq Require Import List String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping RDNamed RDACheck TowerFillN.

Lemma Tr2N_deg D : twf D -> tty D (db [] (trdegN 2)) (db [] (trdegNT 2)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Lemma CP2N_beta D : twf D -> tty D (db [] (cpbetaN 2)) (db [] (cpbetaNT 2)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Print Assumptions Tr2N_deg.
Print Assumptions CP2N_beta.
