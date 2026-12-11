(** * Path algebra in the target theory (deep conservativity).

    Closed combinators of [N], written with named variables
    ([RDNamed.v]) and typed by the verified checker. Each takes its
    universe level [i] as a parameter. *)

From Coq Require Import List Arith Lia String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping RDCheck RDNamed.
Open Scope string_scope.

Section Lvl.
Variable i : nat.
Notation "'λ' x , b" := (Lam x b) (at level 200, x at level 0, b at level 200).
Notation "f @@ a" := (App f a) (at level 40, left associativity).

(** Transport: [tr A P x y p u : P y] for [u : P x]. *)
Definition trN : nm :=
  λ "A", λ "P", λ "x", λ "y", λ "p", λ "u", J "y'" "q" (V "P" @@ V "y'") (V "u") (V "p").
Definition trT : nm :=
  Pi "A" (U i) (Pi "P" (Arr (V "A") (U i)) (Pi "x" (V "A") (Pi "y" (V "A")
    (Pi "p" (Id (V "A") (V "x") (V "y")) (Arr (V "P" @@ V "x") (V "P" @@ V "y")))))).
Lemma trN_ty D : twf D -> tty D (db [] trN) (db [] trT).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** [ap]. *)
Definition apN : nm :=
  λ "A", λ "B", λ "f", λ "x", λ "y", λ "p",
    J "y'" "q" (Id (V "B") (V "f" @@ V "x") (V "f" @@ V "y'")) Refl (V "p").
Definition apT : nm :=
  Pi "A" (U i) (Pi "B" (U i) (Pi "f" (Arr (V "A") (V "B")) (Pi "x" (V "A") (Pi "y" (V "A")
    (Arr (Id (V "A") (V "x") (V "y")) (Id (V "B") (V "f" @@ V "x") (V "f" @@ V "y"))))))).
Lemma apN_ty D : twf D -> tty D (db [] apN) (db [] apT).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** Inverse and composition. *)
Definition symN : nm :=
  λ "A", λ "x", λ "y", λ "p", J "y'" "q" (Id (V "A") (V "y'") (V "x")) Refl (V "p").
Definition symT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Arr (Id (V "A") (V "x") (V "y")) (Id (V "A") (V "y") (V "x"))))).
Lemma symN_ty D : twf D -> tty D (db [] symN) (db [] symT).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Definition transN : nm :=
  λ "A", λ "x", λ "y", λ "z", λ "p", λ "r", J "z'" "q" (Id (V "A") (V "x") (V "z'")) (V "p") (V "r").
Definition transT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "z" (V "A")
    (Arr (Id (V "A") (V "x") (V "y")) (Arr (Id (V "A") (V "y") (V "z")) (Id (V "A") (V "x") (V "z"))))))).
Lemma transN_ty D : twf D -> tty D (db [] transN) (db [] transT).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** [happly]. *)
Definition happlyN : nm :=
  λ "A", λ "B", λ "f", λ "g", λ "p", λ "a",
    J "g'" "q" (Id (V "B" @@ V "a") (V "f" @@ V "a") (V "g'" @@ V "a")) Refl (V "p").
Definition happlyT : nm :=
  Pi "A" (U i) (Pi "B" (Arr (V "A") (U i)) (Pi "f" (Pi "x" (V "A") (V "B" @@ V "x"))
    (Pi "g" (Pi "x" (V "A") (V "B" @@ V "x"))
      (Arr (Id (Pi "x" (V "A") (V "B" @@ V "x")) (V "f") (V "g"))
        (Pi "a" (V "A") (Id (V "B" @@ V "a") (V "f" @@ V "a") (V "g" @@ V "a"))))))).
Lemma happlyN_ty D : twf D -> tty D (db [] happlyN) (db [] happlyT).
Proof. intros HD. apply ckn_sound; [vm_compute; reflexivity | exact HD]. Qed.

End Lvl.
