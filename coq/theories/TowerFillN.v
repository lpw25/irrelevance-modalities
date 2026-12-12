(** * Generated Reedy combinators, checked in [N]

    [notes/tower.md] §10. The deep-mode output of the generator
    [TowerFill.v] is closed named [N]-syntax: [Tr^d] is inlined as an
    ascribed term [Asc (trT d) (trB d)]. The certified checker with
    conversion [RDACheck.ackn] then types it in [N]. Its soundness
    theorem [ackn_sound] turns each successful run into an [N]
    derivation ([tty]).

    Universe level 0 is fixed, since free levels can block evaluation. *)

From Coq Require Import List Arith Lia String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping RDNamed RDACheck TowerFill.
Open Scope string_scope.

(** [Tr^d] inlined and ascribed, by recursion on [d] (fuel [n]). *)
Fixpoint trA (n d : nat) : nm :=
  match n with
  | 0 => Refl
  | S n => Asc (trT 0 (trA n) d) (trB (trA n) d)
  end.

Definition tdeep : nat -> nm := trA 4.

Definition TrN (d : nat) : nm := trB tdeep d.
Definition TrNT (d : nat) : nm := trT 0 tdeep d.
Definition CPN (k : nat) : nm := cpB tdeep k.
Definition CPNT (k : nat) : nm := cpT 0 tdeep k.

(** ** Typed in [N]: [Tr^1], [Tr^2], [CP^1], [CP^2] and the [β]-laws at
    dimension 1 *)

Lemma Tr1N_ty D : twf D -> tty D (db [] (TrN 1)) (db [] (TrNT 1)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Lemma Tr2N_ty D : twf D -> tty D (db [] (TrN 2)) (db [] (TrNT 2)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Lemma CP1N_ty D : twf D -> tty D (db [] (CPN 1)) (db [] (CPNT 1)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Lemma CP2N_ty D : twf D -> tty D (db [] (CPN 2)) (db [] (CPNT 2)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Definition trAsc (d : nat) : nm := Asc (TrNT d) (TrN d).
Definition cpAsc (k : nat) : nm := Asc (CPNT k) (CPN k).

Definition cpbetaN (k : nat) : nm := Lam "B" (Lam (cname (base k)) (Lam "P" (Lam "p0" Refl))).
Definition cpbetaNT (k : nat) : nm := cpbetaT 0 tdeep (cpAsc k) k.
Definition trdegN (d : nat) : nm := Lam "B" (lamF (app (botProper (S d)) [cbot (S d)]) Refl).
Definition trdegNT (d : nat) : nm := trdegT 0 tdeep trAsc d.

Lemma CP1N_beta D : twf D -> tty D (db [] (cpbetaN 1)) (db [] (cpbetaNT 1)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Lemma Tr1N_deg D : twf D -> tty D (db [] (trdegN 1)) (db [] (trdegNT 1)).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** Not yet accepted by [ackn] (12 Dec), though accepted shallowly
    ([TowerFillGen.v]): [CP^3], [Tr^3], and the [β]-laws [Tr2_deg] and
    [CP2_beta]. All four need [J]-β *inside* [Tr^2]-applications that
    occur in types. That is, they need a redex whose principal [refl]
    was elaborated against a type which is convertible to, but not
    syntactically equal to, the [J]'s annotation (the checker's stated
    limitation). These are regression tests for the checker. [Tr^3]
    takes about a minute to reject, so it is listed and not run. *)
Definition ackn_regressions : list (nm * nm) :=
  [ (CPN 3, CPNT 3); (TrN 3, TrNT 3); (trdegN 2, trdegNT 2); (cpbetaN 2, cpbetaNT 2) ].
