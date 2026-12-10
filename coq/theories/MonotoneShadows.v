(** * Monotone shadows: the respect gap at U-valued crisp functions

    A shallow check of [notes/two-step.md] E30–E31.

    Shadows of function type carry monotonicity for the definedness
    order [le]. The order is proof-relevant at the universe: there it
    holds paths between standard types.

    Three facts follow, and the readback needs exactly these:
    - [defl]: [lift x] is the least shadow over [x];
    - [app_conv]: the application case of the fundamental lemma needs
      only convergence ([R''] in the notes) of the function and the
      argument, never a logical relation stored in a pack;
    - [pack_prop]: a pack over a shadow is a proposition, so the reading
      of [♭A] embeds into the shadows, as H-η requires.

    [bad_not_mono] shows that the shadow which breaks [♭]-β in E30 is
    not monotone, so it is not in the carrier.

    Scope ([notes/two-step.md] E33): the fragment has no [♭]. At
    [♭]-positions [unlift] is not monotone, and E31's monotone carriers
    fail there; respect then has to be type-directed data.

    Function extensionality is the only axiom. *)

From Coq Require Import FunctionalExtensionality.
From IGTT Require Import PartialShadows.
Set Universe Polymorphism.

(** The definedness order on partial elements: wherever [m] is defined,
    [n] is defined with the same value. At [L Type] the "same value" is
    a path between types, so the order is proof-relevant there. *)
Definition leL {X} (m n : L X) : Type := forall d : def m, Conv n (val m d).

Lemma leL_refl {X} (m : L X) : leL m m.
Proof. intros d. exact (@mkConv _ m _ d eq_refl). Defined.

Lemma leL_trans {X} (m n r : L X) : leL m n -> leL n r -> leL m r.
Proof.
  intros H1 H2 d. destruct (H1 d) as [c e]. destruct (H2 c) as [c' e'].
  exact (@mkConv _ r _ c' (eq_trans e' e)).
Defined.

(** A monotone pack: a standard type [S], a shadow carrier [P] with its
    definedness order and partiality algebra, and the two maps. [defl]
    says that [lift x] is below every shadow that converges to [x]. *)
Record MPack := {
  S : Type;
  P : Type;
  le : P -> P -> Type;
  le_refl : forall p, le p p;
  le_trans : forall p q r, le p q -> le q r -> le p r;
  alg : forall D : SProp, (D -> P) -> P;
  alg_le : forall D (g : D -> P) p, (forall d, le (g d) p) -> le (alg D g) p;
  alg_ge : forall D (g : D -> P) p d, le p (g d) -> le p (alg D g);
  lift : S -> P;
  unlift : P -> L S;
  lift_ok : forall x, Conv (unlift (lift x)) x;
  unlift_mono : forall p q x, le p q -> Conv (unlift p) x -> Conv (unlift q) x;
  defl : forall p x, Conv (unlift p) x -> le (lift x) p
}.

Definition bindM (A : MPack) {X} (m : L X) (k : X -> P A) : P A :=
  match m with now x => k x | later D f => alg A D (fun d => k (f d)) end.

Lemma bind_ge (A : MPack) {X} (m : L X) x (k : X -> P A) :
  Conv m x -> le A (k x) (bindM A m k).
Proof.
  intros [d e]. destruct m as [x'|D f]; simpl in *.
  - destruct e. apply le_refl.
  - destruct e. exact (alg_ge A D (fun d => k (f d)) (k (f d)) d (le_refl A _)).
Defined.

Lemma bind_le (A : MPack) {X} (m : L X) (k : X -> P A) p :
  (forall x, Conv m x -> le A (k x) p) -> le A (bindM A m k) p.
Proof.
  intros H. destruct m as [x|D f]; simpl.
  - apply H. exact (@mkConv _ (now x) x stt eq_refl).
  - apply alg_le. intros d. apply H. exact (@mkConv _ (later D f) (f d) d eq_refl).
Defined.

Lemma bind_ok (A : MPack) {X} (m : L X) x (k : X -> P A) y :
  Conv m x -> Conv (unlift A (k x)) y -> Conv (unlift A (bindM A m k)) y.
Proof. intros Hm Hk. exact (unlift_mono A _ _ y (bind_ge A m x k Hm) Hk). Defined.

(** Generic packs on [L Y]: booleans, and the universe ([Y := Type]),
    where [lift] pairs a standard type with a generic shadow. *)
Definition GenM (Y : Type) : MPack.
Proof.
  refine {| S := Y; P := L Y; le := leL;
            le_refl := leL_refl; le_trans := leL_trans;
            alg := fun D g => later (sdep D (fun d => def (g d)))
                                    (fun p => val (g (s1 p)) (s2 p));
            lift := now; unlift := fun m => m |}.
  - intros D g p H dd. exact (H (s1 dd) (s2 dd)).
  - intros D g p d H dp. destruct (H dp) as [c e].
    exact (@mkConv _ (later _ _) _ (sdepi d c) e).
  - intros x. exact (@mkConv _ (now x) x stt eq_refl).
  - intros p q x H [c e]. destruct (H c) as [c' e']. destruct e.
    exact (@mkConv _ q _ c' e').
  - intros p x c d. exact c.
Defined.

Definition BoolM := GenM bool.
Definition UM := GenM Type.

(** Functions: shadows are monotone maps, ordered pointwise. [lift]
    applies the standard function where the argument unlifts. *)
Section Arr.
  Variables A B : MPack.

  Definition Mono (f : P A -> P B) : Type :=
    forall a a', le A a a' -> le B (f a) (f a').

  Definition AP : Type := { f : P A -> P B & Mono f }.

  Definition liftA (f : S A -> S B) : P A -> P B :=
    fun a => bindM B (unlift A a) (fun x => lift B (f x)).

  Lemma liftA_mono f : Mono (liftA f).
  Proof.
    intros a a' r. unfold liftA. apply bind_le. intros x c.
    apply (bind_ge B (unlift A a') x (fun x => lift B (f x))).
    exact (unlift_mono A a a' x r c).
  Defined.

  Definition unliftA (h : AP) : L (S A -> S B) :=
    later (forall x : S A, def (unlift B (projT1 h (lift A x))))
          (fun H x => val _ (H x)).

  (** Convergence of a function shadow is convergence at lifted
      arguments. *)
  Lemma conv_at (h : AP) f :
    Conv (unliftA h) f -> forall x, Conv (unlift B (projT1 h (lift A x))) (f x).
  Proof.
    intros [c e] x. exact (@mkConv _ _ _ (c x) (f_equal (fun k => k x) e)).
  Defined.

  Lemma conv_of (h : AP) f :
    (forall x, Conv (unlift B (projT1 h (lift A x))) (f x)) -> Conv (unliftA h) f.
  Proof.
    intros H. unshelve eexists.
    - intros x. exact (cd (H x)).
    - simpl. apply functional_extensionality. intros x. exact (cv (H x)).
  Defined.

  Definition algA (D : SProp) (g : D -> AP) : AP.
  Proof.
    exists (fun a => alg B D (fun d => projT1 (g d) a)).
    intros a a' r. apply alg_le. intros d.
    apply (alg_ge B D (fun d => projT1 (g d) a') _ d). exact (projT2 (g d) a a' r).
  Defined.

  Definition ArrM : MPack.
  Proof.
    refine {| S := S A -> S B; P := AP;
              le := fun h h' => forall a, le B (projT1 h a) (projT1 h' a);
              alg := algA;
              lift := fun f => existT _ (liftA f) (liftA_mono f);
              unlift := unliftA |}.
    - intros h a. apply le_refl.
    - intros h1 h2 h3 H1 H2 a. exact (le_trans B _ _ _ (H1 a) (H2 a)).
    - intros D g p H a. apply alg_le. intros d. exact (H d a).
    - intros D g p d H a. apply (alg_ge B D (fun d => projT1 (g d) a) _ d). exact (H a).
    - intros f. apply conv_of. intros x. unfold liftA; simpl.
      exact (bind_ok B (unlift A (lift A x)) x (fun x => lift B (f x)) (f x)
                     (lift_ok A x) (lift_ok B (f x))).
    - intros h h' f H c. apply conv_of. intros x.
      exact (unlift_mono B _ _ (f x) (H (lift A x)) (conv_at h f c x)).
    - intros h f c a. simpl. unfold liftA. apply bind_le. intros x cx.
      apply (le_trans B _ (projT1 h (lift A x)) _).
      + apply defl. exact (conv_at h f c x).
      + apply (projT2 h). apply defl. exact cx.
  Defined.

  (** The application case of the fundamental lemma. Convergence of the
      function shadow (a fact about *lifted* arguments) and of the
      argument shadow give convergence of the application at the *raw*
      argument. Monotonicity carries the comparison from [lift x] up to
      [a]. *)
  Lemma app_conv (h : P ArrM) (a : P A) f x :
    Conv (unlift ArrM h) f -> Conv (unlift A a) x ->
    Conv (unlift B (projT1 h a)) (f x).
  Proof.
    intros cf cx.
    apply (unlift_mono B (projT1 h (lift A x))).
    - apply (projT2 h). apply defl. exact cx.
    - exact (conv_at h f cf x).
  Defined.
End Arr.

(** A pack over a shadow is a proposition: the standard value and its
    convergence witness are determined by the shadow. So the reading
    [Σ(s : |A|)(x : ⟦A⟧). R''(x, s)] of [♭A] embeds into the shadows. *)
Lemma pack_prop {X} (m : L X) (u v : { x : X & Conv m x }) : u = v.
Proof.
  destruct u as [x [c e]], v as [y [c' e']]. destruct e, e'. reflexivity.
Qed.

(** ** The bad shadow of E30

    At [A := (U → Bool) → U], the map
    [s ĝ := El(def(ĝ X̂ᵇ) → Bool)] at a junk code [X̂ᵇ] separates
    [lift (λX. true)] from the raw [λX. true]. Every reading that
    admits it breaks [♭]-β. It is not monotone. *)
Section Bad.
  Definition UB := ArrM UM BoolM.

  Definition junk : P UM := later sEmpty (fun e => match e with end).

  Definition g_lift : P UB := lift UB (fun _ => true).

  Definition g_raw : P UB.
  Proof. exists (fun _ => now true). intros a a' r. apply le_refl. Defined.

  Lemma g_lift_le_raw : le UB g_lift g_raw.
  Proof.
    intros a.
    change (le BoolM (bindM BoolM (unlift UM a) (fun _ => lift BoolM true)) (now true)).
    apply bind_le. intros x c. apply le_refl.
  Qed.

  Definition badT (g : P UB) : Type := Box (def (projT1 g junk)) -> bool.

  Lemma badT_lift_trivial (f f' : badT g_lift) : f = f'.
  Proof.
    apply functional_extensionality. intros [x]. simpl in x. destruct (s1 x).
  Qed.

  Lemma bad_not_mono (s : P UB -> P UM) :
    (forall g, s g = now (badT g)) -> Mono UB UM s -> False.
  Proof.
    intros Hs m.
    pose proof (m g_lift g_raw g_lift_le_raw) as H.
    rewrite (Hs g_lift), (Hs g_raw) in H.
    destruct (H stt) as [c e]. simpl in e.
    (* [e : badT g_raw = badT g_lift] *)
    pose (t := eq_rect _ (fun T => T) (fun _ : Box sUnit => true) _ e).
    pose (f := eq_rect _ (fun T => T) (fun _ : Box sUnit => false) _ e).
    assert (tf : t = f) by apply badT_lift_trivial.
    assert (back : (fun _ : Box sUnit => true) = (fun _ : Box sUnit => false)).
    { rewrite <- (rew_opp_l (fun T => T) e (fun _ : Box sUnit => true)).
      rewrite <- (rew_opp_l (fun T => T) e (fun _ : Box sUnit => false)).
      change (eq_rect _ (fun T => T) t _ (eq_sym e) = eq_rect _ (fun T => T) f _ (eq_sym e)).
      rewrite tf. reflexivity. }
    pose proof (f_equal (fun k => k (box stt)) back). discriminate.
  Qed.
End Bad.

(** ** Codes and the dependent case ([notes/two-step.md] E32)

    The order between two shadow codes is a path between their standard
    types together with a heterogeneous relation between their carriers.
    The relation transports convergence along the path (field 3 of E32),
    relates lifts (field 4), and is compatible with the partiality
    algebras. Reflexivity is the shape order of the carrier. *)

Definition tr {X Y : Type} (e : X = Y) (x : X) : Y :=
  match e in _ = Y return Y with eq_refl => x end.

Lemma tr_inv {X Y : Type} (e : X = Y) (y : Y) : tr e (tr (eq_sym e) y) = y.
Proof. destruct e. reflexivity. Defined.

Lemma tr_inv' {X Y : Type} (e : X = Y) (x : X) : tr (eq_sym e) (tr e x) = x.
Proof. destruct e. reflexivity. Defined.

Record CLe (C1 C2 : MPack) := {
  cp : S C1 = S C2;
  het : P C1 -> P C2 -> Type;
  het_unlift : forall z1 z2 v, het z1 z2 ->
      Conv (unlift C1 z1) v -> Conv (unlift C2 z2) (tr cp v);
  het_lift : forall v, het (lift C1 v) (lift C2 (tr cp v));
  het_alg_l : forall D (g : D -> P C1) z2, (forall d, het (g d) z2) -> het (alg C1 D g) z2;
  het_alg_r : forall D (g : D -> P C2) z1 d, het z1 (g d) -> het z1 (alg C2 D g)
}.
Arguments cp {C1 C2}. Arguments het {C1 C2}.
Arguments het_unlift {C1 C2}. Arguments het_lift {C1 C2}.

Definition CLe_refl (C : MPack) : CLe C C.
Proof.
  refine {| cp := eq_refl; het := le C |}.
  - exact (unlift_mono C).
  - intros v. apply le_refl.
  - exact (alg_le C).
  - exact (alg_ge C).
Defined.

Lemma het_bind_l {C1 C2} (c : CLe C1 C2) {X} (m : L X) (k : X -> P C1) z2 :
  (forall x, Conv m x -> het c (k x) z2) -> het c (bindM C1 m k) z2.
Proof.
  intros H. destruct m as [x|D f]; simpl.
  - apply H. exact (@mkConv _ (now x) x stt eq_refl).
  - apply het_alg_l. intros d. apply H. exact (@mkConv _ (later D f) (f d) d eq_refl).
Defined.

Lemma het_bind_r {C1 C2} (c : CLe C1 C2) {X} (m : L X) x (k : X -> P C2) z1 :
  Conv m x -> het c z1 (k x) -> het c z1 (bindM C2 m k).
Proof.
  intros [d e] H. destruct m as [x'|D f]; simpl in *.
  - destruct e. exact H.
  - destruct e. exact (het_alg_r _ _ c D (fun d => k (f d)) z1 d H).
Defined.

(** The arrow code former is monotone: from orders between the domains
    and between the codomains, an order between the function codes. *)
Lemma arrow_path {X1 X2 Y1 Y2 : Type} (p : X1 = X2) (q : Y1 = Y2) :
  (X1 -> Y1) = (X2 -> Y2).
Proof. destruct p, q. reflexivity. Defined.

Lemma tr_arrow {X1 X2 Y1 Y2 : Type} (p : X1 = X2) (q : Y1 = Y2) (F : X1 -> Y1) x2 :
  tr (arrow_path p q) F x2 = tr q (F (tr (eq_sym p) x2)).
Proof. destruct p, q. reflexivity. Defined.

Section ArrCode.
  Variables A1 A2 B1 B2 : MPack.
  Variable cA : CLe A1 A2.
  Variable cB : CLe B1 B2.

  Definition CLe_arr : CLe (ArrM A1 B1) (ArrM A2 B2).
  Proof.
    refine (@Build_CLe (ArrM A1 B1) (ArrM A2 B2) (arrow_path (cp cA) (cp cB))
              (fun f1 f2 => forall z1 z2, het cA z1 z2 ->
                                   het cB (projT1 f1 z1) (projT1 f2 z2)) _ _ _ _).
    - intros f1 f2 F H c. apply conv_of. intros x2.
      refine (eq_rect _ (fun v => Conv _ v) _ _ (eq_sym (tr_arrow (cp cA) (cp cB) F x2))).
      pose (x1 := tr (eq_sym (cp cA)) x2).
      assert (hl : het cA (lift A1 x1) (lift A2 x2)).
      { pose proof (het_lift cA x1) as h. unfold x1 in h |- *.
        rewrite tr_inv in h. exact h. }
      exact (het_unlift cB _ _ (F x1) (H _ _ hl) (conv_at A1 B1 f1 F c x1)).
    - intros F z1 z2 h. simpl. unfold liftA.
      apply het_bind_l. intros x1 c1.
      apply (het_bind_r cB (unlift A2 z2) (tr (cp cA) x1)).
      + exact (het_unlift cA _ _ x1 h c1).
      + refine (eq_rect _ (fun v => het cB _ (lift B2 v)) _ _
                (eq_sym (tr_arrow (cp cA) (cp cB) F (tr (cp cA) x1)))).
        rewrite tr_inv'. apply het_lift.
    - intros D g f2 H z1 z2 h. simpl. apply het_alg_l. intros d. exact (H d z1 z2 h).
    - intros D g f1 d H z1 z2 h. simpl.
      apply (het_alg_r _ _ cB D (fun d => projT1 (g d) z2) _ d). exact (H z1 z2 h).
  Defined.
End ArrCode.

(** The dependent application case. A family of shadow codes [Cf] over
    [A] is monotone, with its order between codes, and agrees with a
    standard family [Fs] at lifted arguments ([R''] at the universe).
    A dependent function shadow is monotone over the family's own
    monotonicity. Convergence of the function at lifts and of the
    argument give convergence of the application at the raw argument,
    up to the composite of the two standard paths. *)
Section DepApp.
  Variable A : MPack.
  Variable Cf : P A -> MPack.
  Variable MonoC : forall a a', le A a a' -> CLe (Cf a) (Cf a').
  Variable Fs : S A -> Type.
  Variable path : forall x, S (Cf (lift A x)) = Fs x.

  Definition DP : Type :=
    { f : forall a, P (Cf a) & forall a a' (r : le A a a'), het (MonoC a a' r) (f a) (f a') }.

  Definition unliftD (h : DP) : L (forall x, Fs x) :=
    later (forall x, def (unlift (Cf (lift A x)) (projT1 h (lift A x))))
          (fun H x => tr (path x) (val _ (H x))).

  Lemma app_convD (h : DP) (a : P A) F x (cx : Conv (unlift A a) x) :
    Conv (unliftD h) F ->
    Conv (unlift (Cf a) (projT1 h a))
         (tr (cp (MonoC _ _ (defl A a x cx))) (tr (eq_sym (path x)) (F x))).
  Proof.
    intros [c e].
    apply (het_unlift (MonoC _ _ (defl A a x cx)) (projT1 h (lift A x))).
    - apply (projT2 h).
    - exists (c x). rewrite <- e. simpl. symmetry. apply tr_inv'.
  Qed.
End DepApp.
