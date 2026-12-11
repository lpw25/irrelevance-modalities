(** * Level 2: the lift of a dependent function type

    [notes/two-step.md] E63. The lift of [Π(x : A). F x] at a shape [p]
    casts back along [T_p], the family's type equation at the raw path
    from [p] to the lift of its standard value. A valid raw action for
    the lift needs a 2-cell in the universe ([Coh]). Validity of [F] is
    a proposition, so it cannot provide that.

    This file shows that level-2 structure on [F] provides it. The
    structure is that of a raw pseudo-functor: preservation of
    composition and identities, and invariance under parallel raw paths
    with equal [Phi]. In the readback, these are [Phi₂] of [F]'s action
    on valid raw 2-paths. The lift of [Π(x : A). F x] then has a valid
    raw action ([liftD_valid]), and its standard value is the given
    function ([liftD_std]).

    On [A] we assume raw-path composition and identities, with their
    [Phi], and [Phi (Psi e) = e]. On the universe, raw paths are
    heterogeneous ([HU]): a type equation, raw paths between shape
    points, [Phi], [Psi] and partiality.

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBRel RBMod RBRawL.
Import EqNotations.

Section Level2.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

(** Raw paths in the universe: heterogeneous raw paths between two
    codes, over an equation of their standard types. *)
Record HU (X Y : GL) := {
  uD : SProp;
  uT : uD -> lS X = lS Y;
  uR : lP X -> lP Y -> Type;
  uRv : forall a b, uR a b -> SProp;
  uPhi : forall a b (r : uR a b) (va : lV X a) (vb : lV Y b) (d : uD),
      uRv a b r -> rew [fun T => T] uT d in lunl a va = lunl b vb;
  uPsi : forall a b (va : lV X a) (vb : lV Y b) (d : uD),
      rew [fun T => T] uT d in lunl a va = lunl b vb -> {r : uR a b & Bx (uRv a b r)};
  urgd : forall a b (D : SProp), (D -> uR a b) -> uR a b;
  urgd_v : forall a b D k (x : D), uRv a b (k x) -> uRv a b (urgd a b D k);
  urlat : forall (D E : SProp) fl gl, (forall d e, uR (fl d) (gl e)) -> uR (llat D fl) (llat E gl);
  urlat_v : forall D E fl gl k (d : D) (e : E), uRv _ _ (k d e) -> uRv _ _ (urlat D E fl gl k)
}.
Arguments uD {X Y}. Arguments uT {X Y} _ _. Arguments uR {X Y}. Arguments uRv {X Y} _ {a b}.
Arguments uPhi {X Y} _ a b r va vb d _. Arguments uPsi {X Y} _ a b va vb d _.
Arguments urgd {X Y} _ {a b} D _. Arguments urgd_v {X Y} _ {a b} D k x _.
Arguments urlat {X Y} _ D E fl gl _. Arguments urlat_v {X Y} _ D E fl gl k d e _.

Variable A : GL.

(** Raw-path composition and identities on [A], with [Phi]. *)
Variables
  (comp : forall p q s, lR (g := A) p q -> lR q s -> lR p s)
  (comp_v : forall p q s (r : lR p q) (r' : lR q s), lRv r -> lRv r' -> lRv (comp p q s r r'))
  (Phi_comp : forall p q s r r' vp vq vs vr vr' vc,
      lPhi p s (comp p q s r r') vp vs vc = eq_trans (lPhi p q r vp vq vr) (lPhi q s r' vq vs vr'))
  (lid : forall p, lR (g := A) p p)
  (lid_v : forall p, lRv (lid p))
  (Phi_lid : forall p vp v, lPhi p p (lid p) vp vp v = eq_refl)
  (PhiPsi : forall p q vp vq e v,
      lPhi p q (projT1 (lPsi (g := A) p q vp vq e)) vp vq v = e).

(** A family with a raw action into the universe. *)
Variables (F : lP A -> GL) (Fa : forall p q, lR p q -> HU (F p) (F q))
  (Fa_v : forall p q (r : lR p q), lV A p -> lV A q -> lRv r -> uD (Fa p q r)).

(** Level 2, as the equations that [Phi₂] gives on valid raw 2-paths. *)
Variables
  (F2 : forall p q (r r' : lR p q) vp vq vr vr' d d',
      lPhi p q r vp vq vr = lPhi p q r' vp vq vr' -> uT (Fa p q r) d = uT (Fa p q r') d')
  (Fcomp : forall p q s r r' d d1 d2,
      uT (Fa p s (comp p q s r r')) d = eq_trans (uT (Fa p q r) d1) (uT (Fa q s r') d2))
  (Fid : forall p d, uT (Fa p p (lid p)) d = eq_refl).

Definition tl p (vp : lV A p) : lR p (llift (lunl p vp)) := projT1 (toLiftL A p vp).
Definition tl_v p (vp : lV A p) : lRv (tl p vp) := unbx (projT2 (toLiftL A p vp)).

Lemma Phi_tl p vp v : lPhi _ _ (tl p vp) vp (lVlift _) v = eq_sym (lunl_lift _).
Proof. apply PhiPsi. Qed.

(** [T_p]: the family's type equation at [p]'s lift path. *)
Definition T p (vp : lV A p) : lS (F p) = lS (F (llift (lunl p vp))) :=
  uT (Fa _ _ (tl p vp)) (Fa_v _ _ _ vp (lVlift _) (tl_v p vp)).

(** The family's action at a raw path between lifts is the transport of
    [k] along the underlying equation. *)
Lemma at_lifts (k : forall x, lS (F (llift x))) x y (e : x = y)
    (rho : lR (llift x) (llift y)) vr d :
  lPhi _ _ rho (lVlift x) (lVlift y) vr = eq_trans (lunl_lift x) (eq_trans e (eq_sym (lunl_lift y))) ->
  rew [fun T => T] uT (Fa _ _ rho) d in k x = k y.
Proof.
  destruct e. intros H.
  assert (E : uT (Fa _ _ rho) d = uT (Fa _ _ (lid (llift x))) (Fa_v _ _ _ (lVlift x) (lVlift x) (lid_v _))).
  { apply (F2 _ _ _ _ (lVlift x) (lVlift x) vr (lid_v _)).
    rewrite H, Phi_lid. simpl. destruct (lunl_lift x). reflexivity. }
  rewrite E, Fid. reflexivity.
Qed.

Lemma path_cancel {X : Type} (a b c : X) (L : a = b) (w : b = c) :
  w = eq_trans (eq_sym L) (eq_trans L w).
Proof. destruct L, w. reflexivity. Qed.

Lemma transport_square (A0 B0 C0 D0 : Type) (Tp : A0 = C0) (Tr : A0 = B0) (Tq : B0 = D0)
    (Trho : C0 = D0) (z : C0) :
  eq_trans Tr Tq = eq_trans Tp Trho ->
  rew [fun T => T] Tr in rew <- [fun T => T] Tp in z = rew <- [fun T => T] Tq in rew [fun T => T] Trho in z.
Proof.
  destruct Tp, Tq. simpl. intros H. rewrite eq_trans_refl_l in H. simpl in H. rewrite H. reflexivity.
Qed.

Lemma path_cancel' {X : Type} (a b c : X) (L : a = b) (w : a = c) :
  w = eq_trans L (eq_trans (eq_sym L) w).
Proof. destruct L, w. reflexivity. Qed.

(** [Coh], in the form the lift needs. *)
Lemma coh (k : forall x, lS (F (llift x))) p q (r : lR p q) (vp : lV A p) (vq : lV A q)
    (vr : lRv r) (d : uD (Fa p q r)) :
  rew [fun T => T] uT (Fa _ _ r) d in rew <- [fun T => T] T p vp in k (lunl p vp)
  = rew <- [fun T => T] T q vq in k (lunl q vq).
Proof.
  set (x := lunl p vp). set (y := lunl q vq).
  set (e := lPhi _ _ r vp vq vr).
  set (e' := eq_trans (lunl_lift x) (eq_trans e (eq_sym (lunl_lift y)))).
  set (rho := projT1 (lPsi (llift x) (llift y) (lVlift x) (lVlift y) e')).
  pose (vrho := unbx (projT2 (lPsi (llift x) (llift y) (lVlift x) (lVlift y) e')) : lRv rho).
  assert (Prho : lPhi _ _ rho (lVlift x) (lVlift y) vrho = e') by apply PhiPsi.
  pose (d1 := Fa_v _ _ rho (lVlift x) (lVlift y) vrho).
  (* uT r ⬝ T q = T p ⬝ uT rho *)
  assert (Sq : eq_trans (uT (Fa _ _ r) d) (T q vq) = eq_trans (T p vp) (uT (Fa _ _ rho) d1)).
  { unfold T.
    rewrite <- (Fcomp _ _ _ r (tl q vq)
                 (Fa_v _ _ _ vp (lVlift _) (comp_v _ _ _ _ _ vr (tl_v q vq)))).
    rewrite <- (Fcomp _ _ _ (tl p vp) rho
                 (Fa_v _ _ _ vp (lVlift _) (comp_v _ _ _ _ _ (tl_v p vp) vrho))).
    apply (F2 _ _ _ _ vp (lVlift _) (comp_v _ _ _ _ _ vr (tl_v q vq))
              (comp_v _ _ _ _ _ (tl_v p vp) vrho)).
    rewrite (Phi_comp _ _ _ _ _ vp vq (lVlift _) vr (tl_v q vq)).
    rewrite (Phi_comp _ _ _ _ _ vp (lVlift _) (lVlift _) (tl_v p vp) vrho).
    rewrite !Phi_tl. fold x. rewrite Prho. unfold e'. apply path_cancel. }
  assert (K : rew [fun T => T] uT (Fa _ _ rho) d1 in k x = k y).
  { apply (at_lifts k x y e rho vrho d1 Prho). }
  rewrite <- K. apply transport_square. exact Sq.
Qed.

(** ** The dependent function glue over [F], and the lift *)

Definition dP2 : Type :=
  {h : forall p, lP (F p) & forall p q (r : lR p q), uR (Fa p q r) (h p) (h q)}.

Definition dV2 (f : dP2) : SProp :=
  sAnd (forall p, lV A p -> lV (F p) (projT1 f p))
       (fun _ => forall p q (r : lR p q), lV A p -> lV A q -> lRv r ->
                 uRv (Fa p q r) (projT2 f p q r)).

Definition dUnl2 (f : dP2) (v : dV2 f) : forall x : lS A, lS (F (llift x)) :=
  fun x => lunl (projT1 f (llift x)) (sfst v _ (lVlift x)).

Definition liftD (k : forall x, lS (F (llift x))) : dP2.
Proof.
  refine (existT _ (fun p => llat (lV A p)
                      (fun vp => llift (g := F p) (rew <- [fun T => T] T p vp in k (lunl p vp)))) _).
  intros p q r. apply urlat. intros vp vq.
  refine (urgd _ (lRv r) (fun vr => projT1 (uPsi (Fa p q r) _ _ (lVlift _) (lVlift _)
                                              (Fa_v _ _ _ vp vq vr) _))).
  rewrite !lunl_lift. apply (coh k p q r vp vq vr).
Defined.

Lemma liftD_valid k : dV2 (liftD k).
Proof.
  apply sand.
  - intros p vp. exact (lVlat _ _ vp (lVlift _)).
  - intros p q r vp vq vr. simpl. apply (urlat_v _ _ _ _ _ _ vp vq).
    apply (urgd_v _ _ _ vr). exact (unbx (projT2 (uPsi _ _ _ _ _ _ _))).
Qed.

Lemma liftD_std k : dUnl2 (liftD k) (liftD_valid k) = k.
Proof.
  apply fext. intros x. unfold dUnl2. simpl.
  rewrite (lunl_lat _ _ (lVlift x) (lVlift _)), lunl_lift.
  (* T at a lift is the transport along [lunl_lift] *)
  assert (K : rew [fun T => T] T (llift x) (lVlift x) in k x = k (lunl (llift x) (lVlift x))).
  { unfold T. apply (at_lifts k x _ (eq_sym (lunl_lift x)) _ (tl_v _ _)).
    rewrite Phi_tl. apply path_cancel'. }
  rewrite <- K. exact (rew_opp_l (fun T : Type => T) _ _).
Qed.

End Level2.
