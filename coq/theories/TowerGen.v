(** * Generic operations of the tower: structural J^r and Reedy funext

    [notes/tower.md] §3, §6, §7. Two generic ingredients of the
    [k]-dimensional fundamental lemma, at [k = 1, 2]:

    - **[J^r] on structural relations whose corners live in unrelated
      types.** At annotation-mode positions (motives of [J]/[case], and
      the domain annotation of [J]) the corners [A_ij] of a cube are
      [¶]-equal types with no path between them. Their relations are
      structural families defined directly on all [2^k] corners, and
      [J^r^k] is the contraction of the free tube of [(y, q)]-cells:
      no composition of relations is used.
    - **Reedy funext [Λ^2].** The structural-to-transport presentation
      at [Π] needs squares of function paths whose sides are *given*
      funext paths. [Λ^2] builds such a square from pointwise squares;
      the correction [happly ∘ fe = id] enters only the input, so the
      output's boundary is judgementally [fe] of the given homotopies. *)

From Coq Require Import FunctionalExtensionality.
From IGTT Require Import TowerSq.
Set Universe Polymorphism.

(** Transport in a two-argument family (a binary relation). *)
Definition trR {X Y : Type} (R : X -> Y -> Type) {x x' : X} {y y' : Y}
  (p : x = x') (q : y = y') (r : R x y) : R x' y' :=
  match q in _ = y1 return R x' y1 with
  | eq_refl => match p in _ = x1 return R x1 y with eq_refl => r end
  end.

(** ** Dimension 1 *)

Section Jr1.
Context {A0 A1 : Type} (RA : A0 -> A1 -> Type)   (* structural relation; no path A0 = A1 *)
  {a0 : A0} {a1 : A1} (ar : RA a0 a1)
  (B0 : forall y, a0 = y -> Type) (B1 : forall y, a1 = y -> Type)
  (* the motive's relation: a family over the free tube of (y, q)-cells *)
  (RB : forall y0 y1 (yr : RA y0 y1) (q0 : a0 = y0) (q1 : a1 = y1) (qr : trR RA q0 q1 ar = yr),
          B0 y0 q0 -> B1 y1 q1 -> Type).

Definition J0 {y} (d : B0 a0 eq_refl) (q : a0 = y) : B0 y q :=
  match q with eq_refl => d end.
Definition J1 {y} (d : B1 a1 eq_refl) (q : a1 = y) : B1 y q :=
  match q with eq_refl => d end.

(** [J^r]: by [J] on [q0], [q1] and [qr], in that order. *)
Definition Jr1 (d0 : B0 a0 eq_refl) (d1 : B1 a1 eq_refl)
  (dr : RB a0 a1 ar eq_refl eq_refl eq_refl d0 d1)
  y0 y1 yr q0 q1 qr : RB y0 y1 yr q0 q1 qr (J0 d0 q0) (J1 d1 q1).
Proof. destruct q0, q1. simpl in qr. destruct qr. exact dr. Defined.

(** It computes on the canonical tube. *)
Definition Jr1_beta d0 d1 dr : Jr1 d0 d1 dr a0 a1 ar eq_refl eq_refl eq_refl = dr := eq_refl.
End Jr1.

(** ** Dimension 2: contraction of a free structural tube

    Four corner types [A_ij] (pairwise unrelated), four structural edge
    relations and a square relation, all given directly on the corners.
    A free 2-dimensional [(y, q)]-tube over the base cells [a] contracts
    to the canonical one. [J^r^2] is this with [P] the motive's
    2-dimensional relation applied to the four [J]-terms. *)

Section CP2.
Context {A00 A10 A01 A11 : Type}
  (Rb : A00 -> A10 -> Type) (Rt : A01 -> A11 -> Type)
  (Rl : A00 -> A01 -> Type) (Rr : A10 -> A11 -> Type)
  (R2 : forall x00 x10 x01 x11, Rb x00 x10 -> Rt x01 x11 -> Rl x00 x01 -> Rr x10 x11 -> Type).

(** Transport of a 2-cell of [R2] along the vertical tube. *)
Definition trR2 {a00 a10 a01 a11 y00 y10 y01 y11}
  (q00 : a00 = y00) (q10 : a10 = y10) (q01 : a01 = y01) (q11 : a11 = y11)
  {ab at_ al ar yb yt yl yr}
  (qb : trR Rb q00 q10 ab = yb) (qt : trR Rt q01 q11 at_ = yt)
  (ql : trR Rl q00 q01 al = yl) (qr : trR Rr q10 q11 ar = yr)
  (s : R2 a00 a10 a01 a11 ab at_ al ar) : R2 y00 y10 y01 y11 yb yt yl yr.
Proof. destruct q00, q10, q01, q11. simpl in *. destruct qb, qt, ql, qr. exact s. Defined.

Context {a00 : A00} {a10 : A10} {a01 : A01} {a11 : A11}
  {ab : Rb a00 a10} {at_ : Rt a01 a11} {al : Rl a00 a01} {ar : Rr a10 a11}
  (as_ : R2 _ _ _ _ ab at_ al ar).

Definition CP2
  (P : forall y00 y10 y01 y11 (q00 : a00 = y00) (q10 : a10 = y10) (q01 : a01 = y01) (q11 : a11 = y11)
         yb yt yl yr (qb : trR Rb q00 q10 ab = yb) (qt : trR Rt q01 q11 at_ = yt)
         (ql : trR Rl q00 q01 al = yl) (qr : trR Rr q10 q11 ar = yr)
         ys (qs : trR2 q00 q10 q01 q11 qb qt ql qr as_ = ys), Type)
  (p0 : P _ _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _ _ eq_refl eq_refl eq_refl eq_refl _ eq_refl)
  y00 y10 y01 y11 q00 q10 q01 q11 yb yt yl yr qb qt ql qr ys qs :
  P y00 y10 y01 y11 q00 q10 q01 q11 yb yt yl yr qb qt ql qr ys qs.
Proof.
  destruct q00, q10, q01, q11. simpl in *. destruct qb, qt, ql, qr. simpl in *. destruct qs. exact p0.
Defined.

Definition CP2_beta P p0 :
  CP2 P p0 _ _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _ _ eq_refl eq_refl eq_refl eq_refl _ eq_refl = p0
  := eq_refl.
End CP2.

(** ** Reedy funext at dimension 2 *)

Section Funext2.
Context {A : Type} {B : A -> Type}.
Local Notation Fn := (forall a, B a).

Definition fe {f g : Fn} (h : forall a, f a = g a) : f = g :=
  functional_extensionality_dep_good f g h.
Definition happly {f g : Fn} (p : f = g) (a : A) : f a = g a := f_equal (fun k => k a) p.

Lemma fe_happly {f g : Fn} (p : f = g) : fe (happly p) = p.
Proof. destruct p. apply functional_extensionality_dep_good_refl. Defined.

Lemma happly_fe {f g : Fn} (h : forall a, f a = g a) a : happly (fe h) a = h a.
Proof. apply f_equal__functional_extensionality_dep_good. Defined.

Lemma happly_tr2 {f00 f10 f01 f11 : Fn} (p0 : f00 = f10) (p1 : f01 = f11)
  (q0 : f00 = f01) (q1 : f10 = f11) a :
  happly (tr2 q0 q1 p0) a = tr2 (happly q0 a) (happly q1 a) (happly p0 a).
Proof. destruct q0, q1. reflexivity. Defined.

(** Squares of paths of functions from pointwise squares of their
    [happly]s: [J] on the vertical sides, then injectivity of [happly]. *)
Lemma sq_of_pointwise {f00 f10 f01 f11 : Fn} (p0 : f00 = f10) (p1 : f01 = f11)
  (q0 : f00 = f01) (q1 : f10 = f11)
  (H : forall a, Sq (happly p0 a) (happly p1 a) (happly q0 a) (happly q1 a)) : Sq p0 p1 q0 q1.
Proof.
  unfold Sq in *.
  refine (eq_trans (eq_sym (fe_happly _)) (eq_trans _ (fe_happly p1))).
  apply (f_equal fe). apply (functional_extensionality_dep_good _ _). intros a.
  exact (eq_trans (happly_tr2 p0 p1 q0 q1 a) (H a)).
Defined.

(** [Λ^2]: the boundary of the output is *judgementally* [fe] of the
    given homotopies. *)
Definition Lam2 {f00 f10 f01 f11 : Fn}
  (hb : forall a, f00 a = f10 a) (ht : forall a, f01 a = f11 a)
  (hl : forall a, f00 a = f01 a) (hr : forall a, f10 a = f11 a)
  (H : forall a, Sq (hb a) (ht a) (hl a) (hr a)) : Sq (fe hb) (fe ht) (fe hl) (fe hr).
Proof.
  apply sq_of_pointwise. intros a.
  rewrite !happly_fe. exact (H a).
Defined.
End Funext2.
