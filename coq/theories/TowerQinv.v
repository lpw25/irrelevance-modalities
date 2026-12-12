(** * Quasi-inverses for the generated Reedy funext [Λ^k]

    [notes/tower.md] §14.4. The generated [Λ^k] ([TowerLam.v]) needs
    three generic facts, proved here once, uniformly:
    - [happly_qinv]: funext, as a quasi-inverse of [happ];
    - [ap_qinv]: [ap] of a quasi-inverse is a quasi-inverse (HoTT book,
      Theorem 2.11.1). Its proof uses only the quasi-inverse data, so no
      half-adjoint structure (and no adjointification, §11.3) is needed;
    - [comp_qinv]: composition.

    The forward maps compute: [fwd] of each is [happ], [f_equal] and
    composition, so all three send [eq_refl] to [eq_refl] judgementally.
    The generated [Λ^k] relies on this.

    Only [functional_extensionality_dep] is assumed (through
    [functional_extensionality_dep_good]). *)

From Coq Require Import FunctionalExtensionality.
Set Universe Polymorphism.

Record qinv (X Y : Type) := Build_qinv {
  fwd : X -> Y;
  bwd : Y -> X;
  sec : forall y, fwd (bwd y) = y;
  ret : forall x, bwd (fwd x) = x }.
Arguments fwd {X Y} _ _.
Arguments bwd {X Y} _ _.
Arguments sec {X Y} _ _.
Arguments ret {X Y} _ _.

(** ** Path algebra *)

Lemma ap_comp' {X Y Z} (F : X -> Y) (G : Y -> Z) {x y : X} (p : x = y) :
  f_equal G (f_equal F p) = f_equal (fun x => G (F x)) p.
Proof. destruct p. reflexivity. Defined.

Lemma ap_idf' {X} {x y : X} (p : x = y) : f_equal (fun x => x) p = p.
Proof. destruct p. reflexivity. Defined.

(** [ap F r] is [ap G r] conjugated by a homotopy [θ : F ~ G]. *)
Lemma conj_nat {Z W} (F G : Z -> W) (θ : forall z, F z = G z) {z z'} (r : z = z') :
  f_equal F r = eq_trans (θ z) (eq_trans (f_equal G r) (eq_sym (θ z'))).
Proof. destruct r. simpl. rewrite eq_trans_refl_l. symmetry. apply eq_trans_sym_inv_r. Defined.

Lemma conj_cancel {T} {a b c d : T} (u : a = b) (m : a = c) (v : c = d) :
  eq_trans u (eq_trans (eq_trans (eq_sym u) (eq_trans m v)) (eq_sym v)) = m.
Proof. destruct u, v, m. reflexivity. Defined.

Lemma conj_inj {T} {a b c d : T} (u : a = b) (v : c = d) (m1 m2 : b = d) :
  eq_trans u (eq_trans m1 (eq_sym v)) = eq_trans u (eq_trans m2 (eq_sym v)) -> m1 = m2.
Proof. destruct u, v. simpl. rewrite !eq_trans_refl_l. exact (fun h => h). Defined.

(** ** Funext *)

Definition happ {A} {T : A -> Type} {h0 h1 : forall a, T a} (p : h0 = h1) (a : A) : h0 a = h1 a :=
  f_equal (fun k => k a) p.

Definition happly_qinv {A} {T : A -> Type} (h0 h1 : forall a, T a) :
  qinv (h0 = h1) (forall a, h0 a = h1 a).
Proof.
  refine (Build_qinv _ _ happ (functional_extensionality_dep_good h0 h1) _ _).
  - intros K. apply functional_extensionality_dep. intros a.
    exact (f_equal__functional_extensionality_dep_good K a).
  - intros p. destruct p. apply functional_extensionality_dep_good_refl.
Defined.

(** ** [ap] of a quasi-inverse (HoTT book, Theorem 2.11.1) *)

Definition ap_qinv {X Y} (E : qinv X Y) (x x' : X) : qinv (x = x') (fwd E x = fwd E x').
Proof.
  refine (Build_qinv _ _ (@f_equal _ _ (fwd E) x x')
            (fun r => eq_trans (eq_sym (ret E x)) (eq_trans (f_equal (bwd E) r) (ret E x'))) _ _).
  - intros r.
    set (p := eq_trans (eq_sym (ret E x)) (eq_trans (f_equal (bwd E) r) (ret E x'))).
    assert (A : f_equal (bwd E) (f_equal (fwd E) p) = f_equal (bwd E) r).
    { rewrite (ap_comp' (fwd E) (bwd E)).
      rewrite (conj_nat (fun x => bwd E (fwd E x)) (fun x => x) (ret E)).
      rewrite ap_idf'. unfold p. apply conj_cancel. }
    assert (H1 : f_equal (fun y => fwd E (bwd E y)) (f_equal (fwd E) p)
                 = f_equal (fun y => fwd E (bwd E y)) r).
    { rewrite <- !(ap_comp' (bwd E) (fwd E)). rewrite A. reflexivity. }
    rewrite !(conj_nat (fun y => fwd E (bwd E y)) (fun y => y) (sec E)) in H1.
    rewrite !ap_idf' in H1.
    exact (conj_inj _ _ _ _ H1).
  - intros p. destruct p. simpl. rewrite eq_trans_refl_l. apply eq_trans_sym_inv_l.
Defined.

(** ** Composition *)

Definition comp_qinv {X Y Z} (E1 : qinv X Y) (E2 : qinv Y Z) : qinv X Z :=
  Build_qinv X Z (fun x => fwd E2 (fwd E1 x)) (fun z => bwd E1 (bwd E2 z))
    (fun z => eq_trans (f_equal (fwd E2) (sec E1 (bwd E2 z))) (sec E2 z))
    (fun x => eq_trans (f_equal (bwd E1) (ret E2 (fwd E1 x))) (ret E1 x)).

(** The forward maps send [eq_refl] to [eq_refl]. *)
Lemma fwd_refl {A} {T : A -> Type} {X} (E : qinv X (forall a, T a)) (x : X) :
  fwd (comp_qinv (ap_qinv E x x) (happly_qinv _ _)) eq_refl = fun a => eq_refl.
Proof. reflexivity. Qed.
