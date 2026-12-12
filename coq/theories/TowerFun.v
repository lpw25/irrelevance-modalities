(** * Reedy funext at dimension 3: the [η²] tube

    [notes/tower.md] §3, obstruction O3. [Λ^k] turns pointwise [k]-cells
    in [B a] into a [k]-cell of functions [Π a. B a]. Its boundary must be
    *judgementally* [Λ^(k-1)] of the faces of its input. The construction
    is [Λ^k := Ev_k^-1 ∘ (transport along η^(<k))], where:
    - [Ev_k] is the pointwise evaluation of [k]-cells;
    - [Ev_k^-1] is its inverse, which needs the *retraction*
      [Ev_(k-1)^-1 ∘ Ev_(k-1) = id];
    - [η^j : Ev_j (Λ^j H) = H] (moved along [η^(j-1)]) is the *section*
      of [Ev_j].

    At [k = 3] the section is needed at dimension 2. It holds once
    funext is a *half-adjoint* equivalence: [ap happly (ret P) = ε' (happly P)]
    ([triangle]). We obtain this by adjointifying the section of the
    standard library. With it, [Lam3] below has the demanded boundary:
    its faces are [Lam2'] of the pointwise faces, and its edges are [fe]
    of the pointwise edges.

    Only [functional_extensionality_dep] is assumed (through
    [functional_extensionality_dep_good]). *)

From Coq Require Import FunctionalExtensionality.
From IGTT Require Import TowerSq.
Set Universe Polymorphism.

(** ** Generic path algebra *)

Lemma ap_trans {X Y} (F : X -> Y) {x y z : X} (p : x = y) (q : y = z) :
  f_equal F (eq_trans p q) = eq_trans (f_equal F p) (f_equal F q).
Proof. destruct q. reflexivity. Defined.

Lemma ap_sym {X Y} (F : X -> Y) {x y : X} (p : x = y) : f_equal F (eq_sym p) = eq_sym (f_equal F p).
Proof. destruct p. reflexivity. Defined.

Lemma ap_comp {X Y Z} (F : X -> Y) (G : Y -> Z) {x y : X} (p : x = y) :
  f_equal G (f_equal F p) = f_equal (fun x => G (F x)) p.
Proof. destruct p. reflexivity. Defined.

Lemma ap_idf {X} {x y : X} (p : x = y) : f_equal (fun x => x) p = p.
Proof. destruct p. reflexivity. Defined.

Lemma nat_htpy {X Y} {F G : X -> Y} (θ : forall x, F x = G x) {x y : X} (r : x = y) :
  eq_trans (f_equal F r) (θ y) = eq_trans (θ x) (f_equal G r).
Proof. destruct r. apply eq_trans_refl_l. Defined.

Lemma cancel_r {X} {x y z : X} (a b : x = y) (t : y = z) : eq_trans a t = eq_trans b t -> a = b.
Proof. destruct t. exact (fun h => h). Defined.

(** [u = e1^-1 · m · e2] from [m · e2 = e1 · u]. *)
Lemma solve_mid {Y} {a b c d : Y} (e1 : a = b) (m : a = c) (e2 : c = d) (u : b = d) :
  eq_trans m e2 = eq_trans e1 u -> u = eq_trans (eq_sym e1) (eq_trans m e2).
Proof. intros H. rewrite H. destruct u, e1. reflexivity. Defined.

(** A homotopy [θ : G ~ id] satisfies [θ (G x) = ap G (θ x)]. *)
Lemma eta_G {X} (G : X -> X) (θ : forall x, G x = x) (x : X) : θ (G x) = f_equal G (θ x).
Proof.
  pose proof (nat_htpy (F := G) (G := fun x => x) θ (θ x)) as H.
  rewrite ap_idf in H. apply (cancel_r _ _ (θ x)). exact (eq_sym H).
Defined.

(** ** Funext as a half-adjoint equivalence *)

Section HAE.
Context {A : Type} {B : A -> Type}.
Local Notation Fn := (forall a, B a).

Definition fe {f g : Fn} (h : forall a, f a = g a) : f = g := functional_extensionality_dep_good f g h.
Definition happly {f g : Fn} (p : f = g) : forall a, f a = g a := fun a => f_equal (fun k => k a) p.

Definition ret1 {f g : Fn} (p : f = g) : fe (happly p) = p.
Proof. destruct p. apply functional_extensionality_dep_good_refl. Defined.
Definition sec1 {f g : Fn} (h : forall a, f a = g a) a : happly (fe h) a = h a :=
  f_equal__functional_extensionality_dep_good h a.

(** Funext one level up, on homotopies. *)
Definition feY {f g : Fn} {h0 h1 : forall a, f a = g a} (K : forall a, h0 a = h1 a) : h0 = h1 :=
  functional_extensionality_dep_good h0 h1 K.
Definition happlyY {f g : Fn} {h0 h1 : forall a, f a = g a} (r : h0 = h1) : forall a, h0 a = h1 a :=
  fun a => f_equal (fun k => k a) r.
Definition secY {f g : Fn} {h0 h1 : forall a, f a = g a} (K : forall a, h0 a = h1 a) a :
  happlyY (feY K) a = K a := f_equal__functional_extensionality_dep_good K a.
Definition retY {f g : Fn} {h0 h1 : forall a, f a = g a} (r : h0 = h1) : feY (happlyY r) = r.
Proof. destruct r. apply functional_extensionality_dep_good_refl. Defined.

(** The section as an equality of homotopies, and its adjointification. *)
Definition epsY {f g : Fn} (h : forall a, f a = g a) : happly (fe h) = h := feY (sec1 h).

Definition eps' {f g : Fn} (h : forall a, f a = g a) : happly (fe h) = h :=
  eq_trans (eq_sym (epsY (happly (fe h)))) (eq_trans (f_equal happly (ret1 (fe h))) (epsY h)).

Lemma triangle {f g : Fn} (P : f = g) : f_equal happly (ret1 P) = eps' (happly P).
Proof.
  unfold eps'.
  assert (HG := eta_G (fun q => fe (happly q)) ret1 P). cbv beta in HG.
  assert (Hm : f_equal happly (ret1 (fe (happly P)))
               = f_equal (fun h => happly (fe h)) (f_equal happly (ret1 P))).
  { rewrite HG. rewrite (ap_comp (fun q => fe (happly q)) happly).
    rewrite (ap_comp happly (fun h => happly (fe h))). reflexivity. }
  rewrite Hm. apply solve_mid.
  pose proof (nat_htpy (F := fun h => happly (fe h)) (G := fun h => h) epsY (f_equal happly (ret1 P))) as H.
  rewrite ap_idf in H. exact H.
Qed.

(** [ap happly] has a section, from the triangle. *)
Definition apinv {f g : Fn} {P0 P1 : f = g} (r : happly P0 = happly P1) : P0 = P1 :=
  eq_trans (eq_sym (ret1 P0)) (eq_trans (f_equal fe r) (ret1 P1)).

Lemma ap_apinv {f g : Fn} {P0 P1 : f = g} (r : happly P0 = happly P1) : f_equal happly (apinv r) = r.
Proof.
  unfold apinv. rewrite !ap_trans, ap_sym, !triangle, ap_comp.
  symmetry. apply solve_mid.
  pose proof (nat_htpy (F := fun h => happly (fe h)) (G := fun h => h) eps' r) as H.
  rewrite ap_idf in H. exact H.
Qed.

Lemma apinv_ap {f g : Fn} {P0 P1 : f = g} (s : P0 = P1) : apinv (f_equal happly s) = s.
Proof. destruct s. unfold apinv. simpl. rewrite eq_trans_refl_l. apply eq_trans_sym_inv_l. Qed.

(** ** Dimension 2: pointwise evaluation of squares, its inverse, its
    section and retraction *)

Definition E {f g : Fn} {P0 P1 : f = g} (s : P0 = P1) : forall a, happly P0 a = happly P1 a :=
  happlyY (f_equal happly s).
Definition Einv {f g : Fn} {P0 P1 : f = g} (K : forall a, happly P0 a = happly P1 a) : P0 = P1 :=
  apinv (feY K).

Lemma secE {f g : Fn} {P0 P1 : f = g} (K : forall a, happly P0 a = happly P1 a) a : E (Einv K) a = K a.
Proof. unfold E, Einv. rewrite ap_apinv. apply secY. Qed.

Lemma retE {f g : Fn} {P0 P1 : f = g} (s : P0 = P1) : Einv (E s) = s.
Proof. unfold E, Einv. rewrite retY. apply apinv_ap. Qed.

Definition Ev2 {f00 f10 f01 f11 : Fn} {P0 : f00 = f10} {P1 : f01 = f11} {Q0 : f00 = f01} {Q1 : f10 = f11}
  (s : Sq P0 P1 Q0 Q1) : forall a, Sq (happly P0 a) (happly P1 a) (happly Q0 a) (happly Q1 a).
Proof. destruct Q0, Q1. exact (E s). Defined.

Definition Inv2 {f00 f10 f01 f11 : Fn} {P0 : f00 = f10} {P1 : f01 = f11} {Q0 : f00 = f01} {Q1 : f10 = f11}
  (K : forall a, Sq (happly P0 a) (happly P1 a) (happly Q0 a) (happly Q1 a)) : Sq P0 P1 Q0 Q1.
Proof. destruct Q0, Q1. exact (Einv K). Defined.

Lemma sec2 {f00 f10 f01 f11 : Fn} {P0 : f00 = f10} {P1 : f01 = f11} {Q0 : f00 = f01} {Q1 : f10 = f11}
  (K : forall a, Sq (happly P0 a) (happly P1 a) (happly Q0 a) (happly Q1 a)) a : Ev2 (Inv2 K) a = K a.
Proof. destruct Q0, Q1. apply secE. Qed.

Lemma ret2 {f00 f10 f01 f11 : Fn} {P0 : f00 = f10} {P1 : f01 = f11} {Q0 : f00 = f01} {Q1 : f10 = f11}
  (s : Sq P0 P1 Q0 Q1) : Inv2 (Ev2 s) = s.
Proof. destruct Q0, Q1. apply retE. Qed.

(** Moving a square along equalities of its four sides. *)
Definition Sq_tr {X} {a00 a10 a01 a11 : X}
  {p0 p0' : a00 = a10} {p1 p1' : a01 = a11} {q0 q0' : a00 = a01} {q1 q1' : a10 = a11}
  (e0 : p0 = p0') (e1 : p1 = p1') (e2 : q0 = q0') (e3 : q1 = q1') (s : Sq p0 p1 q0 q1) : Sq p0' p1' q0' q1'.
Proof. destruct e0, e1, e2, e3. exact s. Defined.

(** [Λ²]: the boundary of the output is judgementally [fe] of the given
    homotopies. *)
Definition Lam2' {f00 f10 f01 f11 : Fn}
  (hb : forall a, f00 a = f10 a) (ht : forall a, f01 a = f11 a)
  (hl : forall a, f00 a = f01 a) (hr : forall a, f10 a = f11 a)
  (H : forall a, Sq (hb a) (ht a) (hl a) (hr a)) : Sq (fe hb) (fe ht) (fe hl) (fe hr) :=
  Inv2 (fun a => Sq_tr (eq_sym (sec1 hb a)) (eq_sym (sec1 ht a)) (eq_sym (sec1 hl a)) (eq_sym (sec1 hr a)) (H a)).

(** [η²]: the pointwise evaluation of [Λ² H] is [H], moved along [η¹]. *)
Definition eta2 {f00 f10 f01 f11 : Fn}
  (hb : forall a, f00 a = f10 a) (ht : forall a, f01 a = f11 a)
  (hl : forall a, f00 a = f01 a) (hr : forall a, f10 a = f11 a)
  (H : forall a, Sq (hb a) (ht a) (hl a) (hr a)) a :
  Ev2 (Lam2' hb ht hl hr H) a
  = Sq_tr (eq_sym (sec1 hb a)) (eq_sym (sec1 ht a)) (eq_sym (sec1 hl a)) (eq_sym (sec1 hr a)) (H a) :=
  sec2 _ a.

(** ** Dimension 3 *)

Definition Inv3 {f000 f100 f010 f110 f001 f101 f011 f111 : Fn}
  {pb0 : f000 = f100} {pt0 : f010 = f110} {ql0 : f000 = f010} {qr0 : f100 = f110}
  {pb1 : f001 = f101} {pt1 : f011 = f111} {ql1 : f001 = f011} {qr1 : f101 = f111}
  {z00 : f000 = f001} {z10 : f100 = f101} {z01 : f010 = f011} {z11 : f110 = f111}
  (s0 : Sq pb0 pt0 ql0 qr0) (s1 : Sq pb1 pt1 ql1 qr1)
  (Vb : Sq pb0 pb1 z00 z10) (Vt : Sq pt0 pt1 z01 z11) (Vl : Sq ql0 ql1 z00 z01) (Vr : Sq qr0 qr1 z10 z11)
  (K : forall a, Cube3 (Ev2 s0 a) (Ev2 s1 a) (Ev2 Vb a) (Ev2 Vt a) (Ev2 Vl a) (Ev2 Vr a)) :
  Cube3 s0 s1 Vb Vt Vl Vr.
Proof.
  revert s1 Vb Vt Vl Vr K. destruct z00, z10, z01, z11.
  intros s1 Vb Vt Vl Vr. unfold Sq in Vb, Vt, Vl, Vr; simpl in Vb, Vt, Vl, Vr.
  destruct Vb, Vt, Vl, Vr. intros K. unfold Cube3. simpl.
  exact (eq_trans (eq_sym (ret2 s0))
           (eq_trans (f_equal Inv2 (functional_extensionality_dep_good _ _ K)) (ret2 s1))).
Defined.


(** Moving a cube along equalities of its twelve edges. *)
Lemma Cube3_tr {X} {a000 a100 a010 a110 a001 a101 a011 a111 : X}
  {pb0 pb0' : a000 = a100} {pt0 pt0' : a010 = a110} {ql0 ql0' : a000 = a010} {qr0 qr0' : a100 = a110}
  {pb1 pb1' : a001 = a101} {pt1 pt1' : a011 = a111} {ql1 ql1' : a001 = a011} {qr1 qr1' : a101 = a111}
  {z00 z00' : a000 = a001} {z10 z10' : a100 = a101} {z01 z01' : a010 = a011} {z11 z11' : a110 = a111}
  (wpb0 : pb0 = pb0') (wpt0 : pt0 = pt0') (wql0 : ql0 = ql0') (wqr0 : qr0 = qr0')
  (wpb1 : pb1 = pb1') (wpt1 : pt1 = pt1') (wql1 : ql1 = ql1') (wqr1 : qr1 = qr1')
  (wz00 : z00 = z00') (wz10 : z10 = z10') (wz01 : z01 = z01') (wz11 : z11 = z11')
  {s0 : Sq pb0 pt0 ql0 qr0} {s1 : Sq pb1 pt1 ql1 qr1}
  {Vb : Sq pb0 pb1 z00 z10} {Vt : Sq pt0 pt1 z01 z11} {Vl : Sq ql0 ql1 z00 z01} {Vr : Sq qr0 qr1 z10 z11}
  (C : Cube3 s0 s1 Vb Vt Vl Vr) :
  Cube3 (Sq_tr wpb0 wpt0 wql0 wqr0 s0) (Sq_tr wpb1 wpt1 wql1 wqr1 s1)
        (Sq_tr wpb0 wpb1 wz00 wz10 Vb) (Sq_tr wpt0 wpt1 wz01 wz11 Vt)
        (Sq_tr wql0 wql1 wz00 wz01 Vl) (Sq_tr wqr0 wqr1 wz10 wz11 Vr).
Proof.
  destruct wpb0, wpt0, wql0, wqr0, wpb1, wpt1, wql1, wqr1, wz00, wz10, wz01, wz11. exact C.
Defined.

(** [Λ³]: pointwise cubes give a cube of functions whose faces are
    *judgementally* [Lam2'] of the pointwise faces, and whose edges are
    [fe] of the pointwise edges. The input is moved along the [η¹] edges
    and the [η²] faces ([eta2]). *)
Definition Lam3 {f000 f100 f010 f110 f001 f101 f011 f111 : Fn}
  (hpb0 : forall a, f000 a = f100 a) (hpt0 : forall a, f010 a = f110 a)
  (hql0 : forall a, f000 a = f010 a) (hqr0 : forall a, f100 a = f110 a)
  (hpb1 : forall a, f001 a = f101 a) (hpt1 : forall a, f011 a = f111 a)
  (hql1 : forall a, f001 a = f011 a) (hqr1 : forall a, f101 a = f111 a)
  (hz00 : forall a, f000 a = f001 a) (hz10 : forall a, f100 a = f101 a)
  (hz01 : forall a, f010 a = f011 a) (hz11 : forall a, f110 a = f111 a)
  (Hs0 : forall a, Sq (hpb0 a) (hpt0 a) (hql0 a) (hqr0 a))
  (Hs1 : forall a, Sq (hpb1 a) (hpt1 a) (hql1 a) (hqr1 a))
  (HVb : forall a, Sq (hpb0 a) (hpb1 a) (hz00 a) (hz10 a))
  (HVt : forall a, Sq (hpt0 a) (hpt1 a) (hz01 a) (hz11 a))
  (HVl : forall a, Sq (hql0 a) (hql1 a) (hz00 a) (hz01 a))
  (HVr : forall a, Sq (hqr0 a) (hqr1 a) (hz10 a) (hz11 a))
  (Hc : forall a, Cube3 (Hs0 a) (Hs1 a) (HVb a) (HVt a) (HVl a) (HVr a)) :
  Cube3 (Lam2' _ _ _ _ Hs0) (Lam2' _ _ _ _ Hs1) (Lam2' _ _ _ _ HVb)
        (Lam2' _ _ _ _ HVt) (Lam2' _ _ _ _ HVl) (Lam2' _ _ _ _ HVr).
Proof.
  apply Inv3. intros a.
  rewrite !eta2.
  exact (Cube3_tr _ _ _ _ _ _ _ _ _ _ _ _ (Hc a)).
Defined.
End HAE.
