(** * Unions over index-free carriers ([notes/two-step.md] E71)

    In the semantic readback of [RBDep]/[RBDep2] (E68), a lift is an
    ordinary value at the environment's ordinary point. For a family [T]
    over an index, the shapes of [T(a)] and [T(b)] are then different
    types. SepTT needs more: under [¶], [T(a) ≡ T(b)], and
    [box (pack(a, y)) ≡ box (pack(b, y))] by [∃]-Irr. So the two packs
    must have equal shapes, since identity shapes of [○A] are shape
    equalities.

    This file checks the fix of E71 on one index.
    - A shape-constant family has one *carrier* of shapes [Car]. Its
      lifts are *tagged* with an ordinary index. Validity and the
      bridge are per index; across indices the bridge uses the
      family's squashed transport [trP].
    - The union's shapes are the carrier, so [⌊pack(a, y)⌋ = ⌊y⌋],
      whatever index the pack names ([pack_any_index]).
    - The union's ordinary reading is the observation tuple [U] (E54).
      Its bridge evaluates the observations' *shape-mode* readings on
      the carrier shape, which do not depend on the index (erasure). It
      needs no index: validity at some index is enough, and validity is
      in [SProp] ([ostU]).
    - The bridge agrees with [pk] at every index where the shape is
      valid ([ostU_pack]). As a consequence, packs are invariant under
      squashed transport ([packs_tr]): the transport case of the packs
      lemma follows from coherence of the observations.
    - A crisp union element can be unpacked in ordinary mode, with β
      ([unpack_beta]).
    - [propFam]: a family [P(i) → Bool] over propositions has a [trP]
      with the identity law judgemental ([propTr_id]).

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBMod.
Set Universe Polymorphism.

Inductive sEx {X : Type} (P : X -> SProp) : SProp := sexi (j : X) (p : P j).
Arguments sexi {X P} j p.

Section Carrier.

Hypothesis fext : forall (A : Type) (B : A -> Type) (f g : forall a, B a),
    (forall a, f a = g a) -> f = g.

(** The index and the family's ordinary fibres, with squashed transport. *)
Variable X : Type.
Variable TA : X -> Type.
Variable trP : forall j j', Sq (j = j') -> TA j -> TA j'.
Hypothesis trP_id : forall j (q : Sq (j = j)) x, trP j j q x = x.

(** The family's structured shapes: index-free, with validity and
    bridge per index. *)
Variable P : Type.
Variable Vp : X -> P -> SProp.
Variable op : forall j p, Vp j p -> TA j.

(** The carrier: tagged lifts, structured shapes, guarded shapes. *)
Inductive Car : Type :=
| cLift (j : X) (x : TA j)
| cStr (p : P)
| cGd (D : SProp) (k : D -> Car).

Fixpoint Vc (j : X) (c : Car) : SProp :=
  match c with
  | cLift j' _ => Sq (j' = j)
  | cStr p => Vp j p
  | cGd D k => sAnd D (fun d => Vc j (k d))
  end.

Fixpoint oc (j : X) (c : Car) : Vc j c -> TA j :=
  match c return Vc j c -> TA j with
  | cLift j' x => fun q => trP j' j q x
  | cStr p => op j p
  | cGd D k => fun v => oc j (k (sfst v)) (ssnd v)
  end.

(** A lift is valid at its own index, with its value as bridge. *)
Lemma oc_lift j x : oc j (cLift j x) (sq eq_refl) = x.
Proof. apply trP_id. Qed.

(** Observations of the union. Each has an index-free result type with
    its own shapes, validity and bridge; an ordinary reading [obs]; and
    a shape-mode reading [obsS] on the carrier, which does not take the
    index (erasure), and is valid and coherent at every index. *)
Variable W : Type.
Variable R : W -> Type.
Variable RS : W -> Type.
Variable RV : forall w, RS w -> SProp.
Variable Ro : forall w (s : RS w), RV w s -> R w.
Variable obs : forall w j, TA j -> R w.
Variable obsS : forall w, Car -> RS w.
Hypothesis obsS_V : forall w j c, Vc j c -> RV w (obsS w c).
Hypothesis obsS_coh : forall w j c (v : Vc j c),
    Ro w (obsS w c) (obsS_V w j c v) = obs w j (oc j c v).

(** The union: the observation tuple, packs, and the carrier as shapes. *)
Definition U : Type := forall w, R w.
Definition pk (j : X) (x : TA j) : U := fun w => obs w j x.

Definition VU (c : Car) : SProp := sEx (fun j => Vc j c).

Definition VU_obs w c (v : VU c) : RV w (obsS w c) :=
  match v with sexi j vj => obsS_V w j c vj end.

(** The union's bridge: no index is needed. *)
Definition ostU (c : Car) (v : VU c) : U := fun w => Ro w (obsS w c) (VU_obs w c v).

(** [⌊pack(a, t)⌋ = ⌊t⌋]: packing keeps the carrier shape. *)
Definition packS (c : Car) : Car := c.

(** The bridge agrees with [pk] at any index where the shape is valid. *)
Lemma ostU_pack j c (vj : Vc j c) (v : VU (packS c)) : ostU (packS c) v = pk j (oc j c vj).
Proof. apply fext; intro w. exact (obsS_coh w j c vj). Qed.

(** [∃]-Irr: an ordinary [y : T(a)] packed at any index (as under
    [¶]) has [y]'s shape, which does not mention the pack's index. It
    is a valid union shape, and its bridge is [y]'s pack. *)
Definition pack_any_index_V a (y : TA a) : VU (packS (cLift a y)) := sexi a (sq eq_refl).

Lemma pack_any_index a (y : TA a) (v : VU (packS (cLift a y))) :
  ostU (packS (cLift a y)) v = pk a y.
Proof.
  rewrite (ostU_pack a (cLift a y) (sq eq_refl)). unfold pk. apply fext; intro w.
  f_equal. apply trP_id.
Qed.

(** The transport case of the packs lemma, from coherence of the
    observations. *)
Lemma packs_tr a b (q : Sq (a = b)) (y : TA a) : pk b (trP a b q y) = pk a y.
Proof.
  pose (v := sexi a (sq eq_refl) : VU (packS (cLift a y))).
  refine (eq_trans (eq_sym (ostU_pack b (cLift a y) q v)) _).
  exact (pack_any_index a y v).
Qed.

(** Ordinary [unpack] of a crisp union element [u], into the observation
    [w]: the projection of [u]'s bridge, which is the bridge of the
    observation's shape-mode reading. On a pack of a crisp [t] with
    shape [c] valid at [a], it is the observation at [a] of [t]'s
    ordinary value ([β]). *)
Definition unpackO (w : W) (u : U) : R w := u w.

Lemma unpack_crisp w c (v : VU c) : unpackO w (ostU c v) = Ro w (obsS w c) (VU_obs w c v).
Proof. reflexivity. Qed.

Lemma unpack_beta w a c (va : Vc a c) (v : VU (packS c)) :
  unpackO w (ostU (packS c) v) = obs w a (oc a c va).
Proof. exact (obsS_coh w a c va). Qed.

End Carrier.

(** A family over propositions has a squashed transport with the
    identity law judgemental, by definitional proof irrelevance. *)
Definition sqtr {A : Type} (Q : A -> SProp) {a b : A} (q : Sq (a = b)) (p : Q a) : Q b :=
  match q with sq e => match e in _ = y return Q y with eq_refl => p end end.

Section PropFam.
Variables (X : Type) (Q : X -> SProp).

Definition propFam (j : X) : Type := Q j -> bool.

Definition propTr j j' (q : Sq (j = j')) (f : propFam j) : propFam j' :=
  fun b => f (sqtr Q (match q with sq e => sq (eq_sym e) end) b).

Lemma propTr_id j (q : Sq (j = j)) f : propTr j j q f = f.
Proof. reflexivity. Qed.
End PropFam.
