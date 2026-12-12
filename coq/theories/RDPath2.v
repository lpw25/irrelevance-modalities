(** * More path algebra in the target theory: transport in families.

    Closed combinators of [N] whose typing needs β/J-β-conversion *in
    types*, written with named variables ([RDNamed.v]) and typed by the
    certified checker with conversion [RDACheck.ackn] (the syntactic
    checker [RDCheck.ckn] rejects them). These are the generic lemmas a
    transport-presentation readback uses: dependent [ap], transport in
    function and identity families, the groupoid laws, and transport
    along a composite. Each takes its universe level [i] as a
    parameter. *)

From Coq Require Import List Arith Lia String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping RDCheck RDNamed RDACheck.
Open Scope string_scope.

Section Lvl.
Variable i : nat.
Notation "'λ' x , b" := (Lam x b) (at level 200, x at level 0, b at level 200).
Notation "f @@ a" := (App f a) (at level 40, left associativity).

(** ** Inline path operations

    Each binds its own variable names, distinct from those of the
    lemmas below, so no capture occurs. *)

(** Transport: [tr P u e] transports [u : P a] along [e : a = b]. *)
Definition trE (y q : string) (P : nm) (u e : nm) : nm := J y q P u e.
(** [ap f p : f x = f y] for [p : x = y]. *)
Definition apE (B f x p : nm) : nm := J "ya" "qa" (Id B (f @@ x) (f @@ V "ya")) Refl p.
(** [p⁻¹ : y = x] for [p : x = y]. *)
Definition symE (A x p : nm) : nm := J "y3" "q3" (Id A (V "y3") x) Refl p.
(** [p · r : x = z] for [p : x = y], [r : y = z] (by induction on [r]). *)
Definition transE (A x p r : nm) : nm := J "zt" "qt" (Id A x (V "zt")) p r.

(** ** Dependent [ap]: [apd A P f x y p : tr p (f x) = f y] *)
Definition apdN : nm :=
  λ "A", λ "P", λ "f", λ "x", λ "y", λ "p",
    J "y1" "q1" (Id (V "P" @@ V "y1") (trE "y2" "q2" (V "P" @@ V "y2") (V "f" @@ V "x") (V "q1")) (V "f" @@ V "y1"))
      Refl (V "p").
Definition apdT : nm :=
  Pi "A" (U i) (Pi "P" (Arr (V "A") (U i)) (Pi "f" (Pi "z" (V "A") (V "P" @@ V "z"))
    (Pi "x" (V "A") (Pi "y" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y"))
      (Id (V "P" @@ V "y") (trE "y2" "q2" (V "P" @@ V "y2") (V "f" @@ V "x") (V "p")) (V "f" @@ V "y"))))))).

(** The syntactic checker rejects it: the base case needs J-β. *)
Example apdN_ckn_fails : ckn apdN apdT = false.
Proof. vm_compute. reflexivity. Qed.

Lemma apdN_ty D : twf D -> tty D (db [] apdN) (db [] apdT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** Transport in a family of function types, pointwise

    [tr_{z. P z -> Q z} p f v = tr_Q p (f (tr_P p⁻¹ v))]. *)
Definition symE' (A x y p : nm) : nm := J "y3" "q3" (Id A (V "y3") x) Refl p.
Definition trArrN : nm :=
  λ "A", λ "P", λ "Q", λ "x", λ "y", λ "p", λ "f", λ "v",
    J "y1" "q1"
      (Pi "w" (V "P" @@ V "y1")
        (Id (V "Q" @@ V "y1")
          (trE "y2" "q2" (Arr (V "P" @@ V "y2") (V "Q" @@ V "y2")) (V "f") (V "q1") @@ V "w")
          (trE "y2" "q2" (V "Q" @@ V "y2")
             (V "f" @@ trE "y2" "q2" (V "P" @@ V "y2") (V "w") (symE' (V "A") (V "x") (V "y1") (V "q1")))
             (V "q1"))))
      (λ "w", Refl) (V "p") @@ V "v".
Definition trArrT : nm :=
  Pi "A" (U i) (Pi "P" (Arr (V "A") (U i)) (Pi "Q" (Arr (V "A") (U i))
    (Pi "x" (V "A") (Pi "y" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y"))
      (Pi "f" (Arr (V "P" @@ V "x") (V "Q" @@ V "x")) (Pi "v" (V "P" @@ V "y")
        (Id (V "Q" @@ V "y")
          (trE "y2" "q2" (Arr (V "P" @@ V "y2") (V "Q" @@ V "y2")) (V "f") (V "p") @@ V "v")
          (trE "y2" "q2" (V "Q" @@ V "y2")
             (V "f" @@ trE "y2" "q2" (V "P" @@ V "y2") (V "v") (symE' (V "A") (V "x") (V "y") (V "p")))
             (V "p")))))))))).

Example trArrN_ckn_fails : ckn trArrN trArrT = false.
Proof. vm_compute. reflexivity. Qed.

Lemma trArrN_ty D : twf D -> tty D (db [] trArrN) (db [] trArrT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** Transport in a family of identity types

    [tr_{z. f z = g z} p r = (ap f p)⁻¹ · r · ap g p], by induction on
    [p]; the base case [r = refl · r] is by induction on [r]. *)
Definition trIdRHS (q : nm) : nm :=
  transE (V "B") (V "f" @@ V "y1")
    (transE (V "B") (V "f" @@ V "y1") (symE (V "B") (V "f" @@ V "x") (apE (V "B") (V "f") (V "x") q)) (V "r"))
    (apE (V "B") (V "g") (V "x") q).
Definition trIdN : nm :=
  λ "A", λ "B", λ "f", λ "g", λ "x", λ "y", λ "p", λ "r",
    J "y1" "q1"
      (Pi "r" (Id (V "B") (V "f" @@ V "x") (V "g" @@ V "x"))
        (Id (Id (V "B") (V "f" @@ V "y1") (V "g" @@ V "y1"))
          (trE "z1" "s1" (Id (V "B") (V "f" @@ V "z1") (V "g" @@ V "z1")) (V "r") (V "q1"))
          (trIdRHS (V "q1"))))
      (λ "r", J "w" "s" (Id (Id (V "B") (V "f" @@ V "x") (V "w")) (V "s")
                          (transE (V "B") (V "f" @@ V "x") Refl (V "s")))
                Refl (V "r"))
      (V "p") @@ V "r".
Definition trIdT : nm :=
  Pi "A" (U i) (Pi "B" (U i) (Pi "f" (Arr (V "A") (V "B")) (Pi "g" (Arr (V "A") (V "B"))
    (Pi "x" (V "A") (Pi "y1" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y1"))
      (Pi "r" (Id (V "B") (V "f" @@ V "x") (V "g" @@ V "x"))
        (Id (Id (V "B") (V "f" @@ V "y1") (V "g" @@ V "y1"))
          (trE "z1" "s1" (Id (V "B") (V "f" @@ V "z1") (V "g" @@ V "z1")) (V "r") (V "p"))
          (trIdRHS (V "p")))))))))).

Lemma trIdN_ty D : twf D -> tty D (db [] trIdN) (db [] trIdT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** The groupoid laws *)

(** Associativity: [(p · q) · r = p · (q · r)], by induction on [r]. *)
Definition assocN : nm :=
  λ "A", λ "x", λ "y", λ "z", λ "w", λ "p", λ "q", λ "r",
    J "w1" "r1"
      (Id (Id (V "A") (V "x") (V "w1"))
        (transE (V "A") (V "x") (transE (V "A") (V "x") (V "p") (V "q")) (V "r1"))
        (transE (V "A") (V "x") (V "p") (transE (V "A") (V "y") (V "q") (V "r1"))))
      Refl (V "r").
Definition assocT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "z" (V "A") (Pi "w" (V "A")
    (Pi "p" (Id (V "A") (V "x") (V "y")) (Pi "q" (Id (V "A") (V "y") (V "z")) (Pi "r" (Id (V "A") (V "z") (V "w"))
      (Id (Id (V "A") (V "x") (V "w"))
        (transE (V "A") (V "x") (transE (V "A") (V "x") (V "p") (V "q")) (V "r"))
        (transE (V "A") (V "x") (V "p") (transE (V "A") (V "y") (V "q") (V "r"))))))))))).

Lemma assocN_ty D : twf D -> tty D (db [] assocN) (db [] assocT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** Left unit: [refl · p = p], by induction on [p]. *)
Definition lunitN : nm :=
  λ "A", λ "x", λ "y", λ "p",
    J "y1" "p1" (Id (Id (V "A") (V "x") (V "y1")) (transE (V "A") (V "x") Refl (V "p1")) (V "p1")) Refl (V "p").
Definition lunitT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y"))
    (Id (Id (V "A") (V "x") (V "y")) (transE (V "A") (V "x") Refl (V "p")) (V "p"))))).

Lemma lunitN_ty D : twf D -> tty D (db [] lunitN) (db [] lunitT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** Right unit: [p · refl = p] holds by [refl], by J-β on a literal
    [refl] (whose endpoint the checker recovers from the type of [p]). *)
Definition runitN : nm := λ "A", λ "x", λ "y", λ "p", Refl.
Definition runitT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y"))
    (Id (Id (V "A") (V "x") (V "y")) (transE (V "A") (V "x") (V "p") Refl) (V "p"))))).

Lemma runitN_ty D : twf D -> tty D (db [] runitN) (db [] runitT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** Right inverse: [p · p⁻¹ = refl], by induction on [p]. *)
Definition rinvN : nm :=
  λ "A", λ "x", λ "y", λ "p",
    J "y1" "p1" (Id (Id (V "A") (V "x") (V "x")) (transE (V "A") (V "x") (V "p1") (symE (V "A") (V "x") (V "p1"))) Refl)
      Refl (V "p").
Definition rinvT : nm :=
  Pi "A" (U i) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "p" (Id (V "A") (V "x") (V "y"))
    (Id (Id (V "A") (V "x") (V "x")) (transE (V "A") (V "x") (V "p") (symE (V "A") (V "x") (V "p"))) Refl)))).

Lemma rinvN_ty D : twf D -> tty D (db [] rinvN) (db [] rinvT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** The degenerate square: transporting [p] along [refl] at both ends
    gives [p] back (two J-β steps on literal [refl]s, nested). *)
Definition sqdegN : nm := λ "B", λ "x", λ "y", λ "p", Refl.
Definition sqdegT : nm :=
  Pi "B" (U i) (Pi "x" (V "B") (Pi "y" (V "B") (Pi "p" (Id (V "B") (V "x") (V "y"))
    (Id (Id (V "B") (V "x") (V "y"))
        (J "y1" "r1" (Id (V "B") (V "x") (V "y1"))
           (J "x1" "r0" (Id (V "B") (V "x1") (V "y")) (V "p") Refl) Refl)
        (V "p"))))).
Lemma sqdegN_ty D : twf D -> tty D (db [] sqdegN) (db [] sqdegT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** Transport along a composite: [tr (p · q) u = tr q (tr p u)] *)
Definition trTransN : nm :=
  λ "A", λ "P", λ "x", λ "y", λ "z", λ "p", λ "q", λ "u",
    J "z1" "q1"
      (Id (V "P" @@ V "z1")
        (trE "y2" "q2" (V "P" @@ V "y2") (V "u") (transE (V "A") (V "x") (V "p") (V "q1")))
        (trE "y2" "q2" (V "P" @@ V "y2") (trE "y2" "q2" (V "P" @@ V "y2") (V "u") (V "p")) (V "q1")))
      Refl (V "q").
Definition trTransT : nm :=
  Pi "A" (U i) (Pi "P" (Arr (V "A") (U i)) (Pi "x" (V "A") (Pi "y" (V "A") (Pi "z" (V "A")
    (Pi "p" (Id (V "A") (V "x") (V "y")) (Pi "q" (Id (V "A") (V "y") (V "z")) (Pi "u" (V "P" @@ V "x")
      (Id (V "P" @@ V "z")
        (trE "y2" "q2" (V "P" @@ V "y2") (V "u") (transE (V "A") (V "x") (V "p") (V "q")))
        (trE "y2" "q2" (V "P" @@ V "y2") (trE "y2" "q2" (V "P" @@ V "y2") (V "u") (V "p")) (V "q")))))))))).

Lemma trTransN_ty D : twf D -> tty D (db [] trTransN) (db [] trTransT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** ** The computation rules, as closed terms *)

(** [tr P refl u = u] and [ap f refl = refl], by [refl]. For [ap], the
    base case of [J] is itself [refl], so the type of the literal [refl]
    path cannot be recovered from it: it is ascribed with [Asc]. *)
Definition trReflT : nm :=
  Pi "A" (U i) (Pi "P" (Arr (V "A") (U i)) (Pi "x" (V "A") (Pi "u" (V "P" @@ V "x")
    (Id (V "P" @@ V "x") (trE "y2" "q2" (V "P" @@ V "y2") (V "u") Refl) (V "u"))))).
Lemma trRefl_ty D : twf D -> tty D (db [] (λ "A", λ "P", λ "x", λ "u", Refl)) (db [] trReflT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Definition apReflT : nm :=
  Pi "A" (U i) (Pi "B" (U i) (Pi "f" (Arr (V "A") (V "B")) (Pi "x" (V "A")
    (Id (Id (V "B") (V "f" @@ V "x") (V "f" @@ V "x"))
      (apE (V "B") (V "f") (V "x") (Asc (Id (V "A") (V "x") (V "x")) Refl)) Refl)))).
Lemma apRefl_ty D : twf D -> tty D (db [] (λ "A", λ "B", λ "f", λ "x", Refl)) (db [] apReflT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

(** β, the Σ-projections and [case], in types. *)
Definition betaT : nm :=
  Pi "A" (U i) (Pi "a" (V "A") (Id (V "A") (Asc (Arr (V "A") (V "A")) (λ "x", V "x") @@ V "a") (V "a"))).
Lemma beta_ty D : twf D -> tty D (db [] (λ "A", λ "a", Refl)) (db [] betaT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Definition sigT : nm :=
  Pi "A" (U i) (Pi "B" (Arr (V "A") (U i)) (Pi "a" (V "A") (Pi "b" (V "B" @@ V "a")
    (Id (V "B" @@ V "a")
      (Snd (Asc (Sig "x" (V "A") (V "B" @@ V "x")) (Pair (V "a") (V "b")))) (V "b"))))).
Lemma sig_ty D : twf D -> tty D (db [] (λ "A", λ "B", λ "a", λ "b", Refl)) (db [] sigT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

Definition caseT : nm :=
  Pi "A" (U i) (Pi "B" (U i) (Pi "C" (U i) (Pi "l" (Arr (V "A") (V "C")) (Pi "r" (Arr (V "B") (V "C"))
    (Pi "a" (V "A")
      (Id (V "C")
        (Case "z" (V "C") "x" (V "l" @@ V "x") "y" (V "r" @@ V "y") (Asc (Sum (V "A") (V "B")) (Inl (V "a"))))
        (V "l" @@ V "a"))))))).
Lemma case_ty D : twf D -> tty D (db [] (λ "A", λ "B", λ "C", λ "l", λ "r", λ "a", Refl)) (db [] caseT).
Proof. intros HD. apply ackn_sound; [vm_compute; reflexivity | exact HD]. Qed.

End Lvl.

(** ** Soundness is not vacuous: wrong statements are rejected *)
Example reject_refl_xy :
  ackn (Lam "A" (Lam "x" (Lam "y" Refl)))
       (Pi "A" (U 0) (Pi "x" (V "A") (Pi "y" (V "A") (Id (V "A") (V "x") (V "y"))))) = false.
Proof. vm_compute. reflexivity. Qed.

Example reject_lunit_refl :
  ackn (Lam "A" (Lam "x" (Lam "y" (Lam "p" Refl)))) (lunitT 0) = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions apdN_ty.
Print Assumptions trArrN_ty.
Print Assumptions trIdN_ty.
Print Assumptions assocN_ty.
Print Assumptions lunitN_ty.
Print Assumptions runitN_ty.
Print Assumptions rinvN_ty.
Print Assumptions sqdegN_ty.
Print Assumptions trTransN_ty.
Print Assumptions trRefl_ty.
Print Assumptions apRefl_ty.
Print Assumptions beta_ty.
Print Assumptions sig_ty.
Print Assumptions case_ty.
