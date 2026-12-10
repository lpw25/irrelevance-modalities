(** * The readback of H through an embedding

    [notes/shadow-world.md] §3. The reading of [♭A] is a [Σ]-type over
    the reading of [♭○A] whose fibres are propositions (the standard
    value with its convergence witness, [pack_prop] in
    [MonotoneShadows.v]). So the projection [β] is an embedding.

    H eliminates a path *between images* of [β]. The motive is a family
    over packs. The readback [Hread] eliminates the path of images by
    [J], with the fibre element free, so the motive is only ever asked
    at packs. It then crosses the fibre along the canonical path. H-β
    ([Hread_refl]) holds up to a path. H-η is that [ap β] is an
    equivalence ([lift_path], [ap_lift], [lift_ap]).

    No axioms are used. *)

Set Universe Polymorphism.

Section HRead.
  Variable B : Type.
  Variable Fib : B -> Type.
  Hypothesis Fprop : forall b (u v : Fib b), u = v.

  Definition Pk : Type := { b : B & Fib b }.
  Definition beta (p : Pk) : B := projT1 p.

  (** A proposition is a set. *)
  Lemma prop_set b (u v : Fib b) (e1 e2 : u = v) : e1 = e2.
  Proof.
    assert (K : forall (e : u = v), e = eq_trans (eq_sym (Fprop b u u)) (Fprop b u v)).
    { intros e. destruct e. destruct (Fprop b u u). reflexivity. }
    rewrite (K e1), (K e2). reflexivity.
  Qed.

  (** The inverse of [ap beta]. *)
  Definition lift_path (p q : Pk) (e : beta p = beta q) : p = q.
  Proof.
    destruct p as [b u], q as [c v]. simpl in e. destruct e.
    exact (f_equal (existT Fib b) (Fprop b u v)).
  Defined.

  Lemma ap_lift (p q : Pk) (e : beta p = beta q) : f_equal beta (lift_path p q e) = e.
  Proof.
    destruct p as [b u], q as [c v]. simpl in e. destruct e. simpl.
    destruct (Fprop b u v). reflexivity.
  Qed.

  Lemma lift_ap (p q : Pk) (e : p = q) : lift_path p q (f_equal beta e) = e.
  Proof.
    destruct e. destruct p as [b u]. simpl.
    rewrite (prop_set b u u (Fprop b u u) eq_refl). reflexivity.
  Qed.

  (** The canonical path between two elements of a fibre: reflexive
      up to a path. *)
  Definition canon b (u v : Fib b) : u = v := eq_trans (eq_sym (Fprop b u u)) (Fprop b u v).

  Lemma canon_refl b (u : Fib b) : canon b u u = eq_refl.
  Proof. unfold canon. destruct (Fprop b u u). reflexivity. Qed.

  (** The readback of H. The motive [C] is a family over packs and
      paths of their images. The path of images is eliminated by [J]
      with the fibre element free, and the fibre is then crossed along
      the canonical path. *)
  Definition Hread (b : B) (u : Fib b)
    (C : forall w : Pk, beta (existT Fib b u) = beta w -> Type)
    (d : C (existT Fib b u) eq_refl) : forall q e, C q e.
  Proof.
    intros [c v] e. simpl in e. destruct e.
    exact (eq_rect u (fun v => C (existT Fib b v) eq_refl) d v (canon b u v)).
  Defined.

  (** H-β, up to a path. *)
  Lemma Hread_refl b u C d : Hread b u C d (existT Fib b u) eq_refl = d.
  Proof. simpl. rewrite canon_refl. reflexivity. Qed.
End HRead.
