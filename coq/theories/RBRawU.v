(** * The universe as raw-path glue

    [notes/two-step.md] E65. With every code valid and partial codes
    built by [codeLat] (as [RBMod.GU0] does), the partiality law
    [std(lat D k) = std(k d)] at the universe is a *type* equation
    [(∀ d : D, lS(k d)) = lS(k d)]. Without univalence it fails, and with
    it the lift law for type families, and so respect at functions out
    of [A → U].

    The fix: the universe's shape points are *partial* codes, and
    validity is definedness. Then the standard type of a defined partial
    code is the standard type of its value, and the law holds
    judgementally. Raw paths between codes are partial heterogeneous raw
    relations over a type equation. [Phi] is the equation, [Psi] builds
    the relation from an equation, and [Phi (Psi e) = e] holds
    judgementally ([univL_PhiPsi]).

    So the universe is an instance of [RBRawL.GL] ([univL]). [arrL A
    univL] is again one, and respect holds for type families at every
    order ([respect_family]).

    No axioms. *)

From IGTT Require Import RBRel RBMod RBRawL.
Import EqNotations.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** Partial values at any level. *)
Inductive Lq (A : Type) : Type := lq (D : SProp) (k : D -> A).
Arguments lq {A} D k.
Definition lqD {A} (x : Lq A) : SProp := match x with lq D _ => D end.
Definition lqval {A} (x : Lq A) : lqD x -> A := match x with lq _ k => k end.
Definition lqnow {A} (a : A) : Lq A := lq sUnit (fun _ => a).
Definition lqLat {A} (D : SProp) (k : D -> Lq A) : Lq A :=
  lq (sAnd D (fun d => lqD (k d))) (fun s => lqval (k (sfst s)) (ssnd s)).

(** A heterogeneous raw relation between two codes, over an equation of
    their standard types. *)
Record HV (X Y : GL) := {
  hvT : lS X = lS Y;
  hvR : lP X -> lP Y -> Type;
  hvRv : forall a b, hvR a b -> SProp;
  hvPhi : forall a b (r : hvR a b) (va : lV X a) (vb : lV Y b),
      hvRv a b r -> rew [fun T => T] hvT in lunl a va = lunl b vb
}.
Arguments hvT {X Y}. Arguments hvR {X Y}. Arguments hvRv {X Y} _ {a b}.
Arguments hvPhi {X Y} _ a b r va vb _.

(** The relation that an equation of standard types induces. *)
Definition hvOf (X Y : GL) (e : lS X = lS Y) : HV X Y.
Proof.
  refine {| hvT := e;
            hvR := fun a b => Lq (forall va vb, rew [fun T => T] e in lunl a va = lunl b vb);
            hvRv := fun a b r => lqD r |}.
  intros a b r va vb vr. exact (lqval r vr va vb).
Defined.

Section Univ.

Definition uP : Type := Lq GL.
Definition uR (p q : uP) : Type :=
  Lq (forall (vp : lqD p) (vq : lqD q), HV (lqval p vp) (lqval q vq)).

Definition u_rgd (p q : uP) (D : SProp) (k : D -> uR p q) : uR p q :=
  lq (sAnd D (fun d => lqD (k d))) (fun s => lqval (k (sfst s)) (ssnd s)).

Definition u_rlat (D E : SProp) (f : D -> uP) (g : E -> uP)
    (k : forall d e, uR (f d) (g e)) : uR (lqLat D f) (lqLat E g).
Proof.
  refine (lq (sAnd D (fun d => sAnd E (fun e => lqD (k d e)))) _).
  intros s vp vq.
  exact (lqval (k (sfst s) (sfst (ssnd s))) (ssnd (ssnd s)) (ssnd vp) (ssnd vq)).
Defined.

Definition univL : GL.
Proof.
  refine {| lS := Type@{u0};
            lP := uP;
            lV := lqD;
            lunl := fun p v => lS (lqval p v);
            llat := lqLat;
            lVlat := fun D k d v => sand d v;
            lR := uR;
            lRv := fun p q r => lqD r;
            rgd := u_rgd;
            rgd_v := fun p q D k d v => sand d v;
            rlat := u_rlat;
            rlat_v := fun D E f g k d e v => sand d (sand e v);
            llift := fun T => lqnow (baseL T);
            lVlift := fun _ => stt |}.
  - (* the partiality law, judgementally *)
    intros D k d v v'. reflexivity.
  - (* Phi: the type equation *)
    intros p q r vp vq vr. exact (hvT (lqval r vr vp vq)).
  - (* Psi: the relation an equation induces *)
    intros p q vp vq e.
    exists (lq sUnit (fun _ vp' vq' => hvOf _ _ e)). exact (bx stt).
  - (* the lift law, judgementally *)
    intros T. reflexivity.
Defined.

(** [Phi (Psi e) = e], judgementally. *)
Lemma univL_PhiPsi p q vp vq (e : lunl (g := univL) p vp = lunl q vq) v :
  lPhi (g := univL) p q (projT1 (lPsi p q vp vq e)) vp vq v = e.
Proof. reflexivity. Qed.

End Univ.

(** Type families: respect at a family [u : (A → U) → U] at a shape [g]
    of its argument, with no further hypotheses. *)
Section Families.
Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Lemma respect_family (A : GL) (u : lP (arrL fext (arrL fext A univL) univL))
    (vu : lV (arrL fext (arrL fext A univL) univL) u)
    (g : aP A univL) (vg : aV A univL g) :
  lunl (projT1 u g) (sfst vu g vg)
  = lunl (g := arrL fext (arrL fext A univL) univL) u vu (aUnl A univL g vg).
Proof. exact (respect_higher fext A univL univL u vu g vg). Qed.
End Families.
