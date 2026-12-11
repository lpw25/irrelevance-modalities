(** * Raw-path glue with partiality: closed under function types

    [RBRaw] proves respect for one function glue, given a domain with
    [Psi] and a lift. To iterate, function glue must again have [Psi] at
    *every* valid shape point (not only at lifts), a lift, and a
    partiality structure. This file shows that it does, so respect holds
    at every order ([notes/two-step.md] E61, E63).

    A code [GL] has:
    - partial shape points ([lat], as in [RBMod.GCode]);
    - raw paths [R p q] with validity [Rv], [Phi] and [Psi];
    - two partiality structures on raw paths:
      - [rgd]: a raw path between fixed endpoints, defined when [D] holds;
      - [rlat]: a raw path between two partial points;
    - a lift of standard values.

    Only the introduction directions of validity are asked for, as in
    [RBMod.gVlat].

    Instances: [baseL S] (shape points [Lp S], raw paths partial proofs
    of equality) and [arrL A B] (shape functions with a raw-path action).
    [respectL] is respect for any valid function pack.

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBRel RBMod.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section RawL.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Record GL := {
  lS : Type;
  lP : Type;
  lV : lP -> SProp;
  lunl : forall p, lV p -> lS;
  llat : forall D : SProp, (D -> lP) -> lP;
  lVlat : forall D k (d : D), lV (k d) -> lV (llat D k);
  lunl_lat : forall D k (d : D) (v : lV (k d)) (v' : lV (llat D k)),
      lunl (llat D k) v' = lunl (k d) v;
  lR : lP -> lP -> Type;
  lRv : forall p q, lR p q -> SProp;
  lPhi : forall p q (r : lR p q) (vp : lV p) (vq : lV q),
      lRv p q r -> lunl p vp = lunl q vq;
  lPsi : forall p q (vp : lV p) (vq : lV q),
      lunl p vp = lunl q vq -> {r : lR p q & Bx (lRv p q r)};
  rgd : forall p q (D : SProp), (D -> lR p q) -> lR p q;
  rgd_v : forall p q D k (d : D), lRv p q (k d) -> lRv p q (rgd p q D k);
  rlat : forall (D E : SProp) fl gl, (forall d e, lR (fl d) (gl e)) -> lR (llat D fl) (llat E gl);
  rlat_v : forall D E fl gl k (d : D) (e : E), lRv _ _ (k d e) -> lRv _ _ (rlat D E fl gl k);
  llift : lS -> lP;
  lVlift : forall x, lV (llift x);
  lunl_lift : forall x, lunl (llift x) (lVlift x) = x
}.
Arguments lunl {g} p _. Arguments llat {g} D _. Arguments lVlat {g} D k d _.
Arguments lunl_lat {g} D k d v v'.
Arguments lR {g} p q. Arguments lRv {g} {p q} _. Arguments lPhi {g} p q r vp vq _.
Arguments lPsi {g} p q vp vq _. Arguments rgd {g} {p q} D _.
Arguments rgd_v {g} {p q} D k d _. Arguments rlat {g} D E fl gl _.
Arguments rlat_v {g} D E fl gl k d e _.
Arguments llift {g} _. Arguments lVlift {g} _. Arguments lunl_lift {g} _.

(** A valid raw path from a valid point to the lift of its standard
    value. *)
Definition toLiftL (G : GL) (p : lP G) (vp : lV G p) :
    {r : lR p (llift (lunl p vp)) & Bx (lRv r)} :=
  lPsi p _ vp (lVlift _) (eq_sym (lunl_lift _)).

(** ** Base types: partial values, raw paths are partial proofs *)

Section Base.
Variable S : Type@{u0}.

Definition bR (p q : Lp S) : Type :=
  Lp (forall (vp : lpD p) (vq : lpD q), lpval p vp = lpval q vq).

Lemma b_unl_lat D (k : D -> Lp S) (d : D) (v : lpD (k d)) (v' : lpD (lpLat D k)) :
  lpval (lpLat D k) v' = lpval (k d) v.
Proof. reflexivity. Qed.

Definition b_rgd (p q : Lp S) (D : SProp) (k : D -> bR p q) : bR p q :=
  lp (sAnd D (fun d => lpD (k d))) (fun s => lpval (k (sfst s)) (ssnd s)).

Definition b_rlat (D E : SProp) (f : D -> Lp S) (g : E -> Lp S)
    (k : forall d e, bR (f d) (g e)) : bR (lpLat D f) (lpLat E g).
Proof.
  refine (lp (sAnd D (fun d => sAnd E (fun e => lpD (k d e)))) _).
  intros s vp vq.
  exact (lpval (k (sfst s) (sfst (ssnd s))) (ssnd (ssnd s)) (ssnd vp) (ssnd vq)).
Defined.

Definition baseL : GL.
Proof.
  refine {| lS := S; lP := Lp S; lV := lpD; lunl := lpval;
            llat := lpLat; lVlat := fun D k d v => sand d v;
            lunl_lat := b_unl_lat;
            lR := bR; lRv := fun p q r => lpD r;
            rgd := b_rgd; rgd_v := fun p q D k d v => sand d v;
            rlat := b_rlat; rlat_v := fun D E f g k d e v => sand d (sand e v);
            llift := lpnow; lVlift := fun _ => stt;
            lunl_lift := fun _ => eq_refl |}.
  - intros p q r vp vq vr. exact (lpval r vr vp vq).
  - intros p q vp vq H. exists (lp sUnit (fun _ _ _ => H)). exact (bx stt).
Defined.
End Base.

(** ** Function types *)

Section Arr.
Variables (A B : GL).

Definition aP : Type :=
  {h : lP A -> lP B & forall p q, lR p q -> lR (h p) (h q)}.

Definition aV (f : aP) : SProp :=
  sAnd (forall p, lV A p -> lV B (projT1 f p))
       (fun _ => forall p q (r : lR p q), lV A p -> lV A q -> lRv r -> lRv (projT2 f p q r)).

Definition aUnl (f : aP) (v : aV f) : lS A -> lS B :=
  fun x => lunl (projT1 f (llift x)) (sfst v _ (lVlift x)).

(** Respect: a valid function pack gives equal standard values at two
    valid shapes with equal standard values. *)
Lemma respectL (f : aP) (v : aV f) p q (vp : lV A p) (vq : lV A q) :
  lunl p vp = lunl q vq ->
  lunl (projT1 f p) (sfst v p vp) = lunl (projT1 f q) (sfst v q vq).
Proof.
  intros H. destruct (lPsi p q vp vq H) as [r [vr]].
  apply (lPhi _ _ (projT2 f p q r)). exact (ssnd v p q r vp vq vr).
Qed.

Lemma respectL_lift (f : aP) (v : aV f) p (vp : lV A p) :
  lunl (projT1 f p) (sfst v p vp) = aUnl f v (lunl p vp).
Proof. unfold aUnl. apply respectL. symmetry. apply lunl_lift. Qed.

(** Partial function shapes, pointwise. [D] is a proposition, so the two
    guards [d] and [e] in [rlat] are the same. *)
Definition aLat (D : SProp) (k : D -> aP) : aP :=
  existT (fun h : lP A -> lP B => forall p q, lR p q -> lR (h p) (h q))
         (fun p => llat D (fun d => projT1 (k d) p))
           (fun p q r => rlat D D (fun d => projT1 (k d) p) (fun d => projT1 (k d) q)
                              (fun d e => projT2 (k d) p q r)).

Lemma aVlat D (k : D -> aP) (d : D) : aV (k d) -> aV (aLat D k).
Proof.
  intros v. apply sand.
  - intros p vp. exact (lVlat D _ d (sfst v p vp)).
  - intros p q r vp vq vr. exact (rlat_v D D _ _ _ d d (ssnd v p q r vp vq vr)).
Qed.

Lemma aUnl_lat D (k : D -> aP) (d : D) (v : aV (k d)) (v' : aV (aLat D k)) :
  aUnl (aLat D k) v' = aUnl (k d) v.
Proof.
  apply fext. intros x. unfold aUnl. simpl.
  exact (lunl_lat D (fun d => projT1 (k d) (llift x)) d _ _).
Qed.

(** Raw paths: pointwise, valid at valid points. *)
Definition aR (f g : aP) : Type := forall p, lR (projT1 f p) (projT1 g p).
Definition aRv (f g : aP) (r : aR f g) : SProp := forall p, lV A p -> lRv (r p).

Lemma aPhi f g (r : aR f g) (vf : aV f) (vg : aV g) :
  aRv f g r -> aUnl f vf = aUnl g vg.
Proof.
  intros vr. apply fext. intros x. unfold aUnl.
  apply (lPhi _ _ (r _)). apply vr. apply lVlift.
Qed.

(** [Psi] at every valid point: at a valid [p], respect moves to the
    lift of [p]'s standard value, where the standard functions agree.
    The raw path is guarded by [p]'s validity. *)
Definition aPsi f g (vf : aV f) (vg : aV g) :
  aUnl f vf = aUnl g vg -> {r : aR f g & Bx (aRv f g r)}.
Proof.
  intros H.
  assert (E : forall p (vp : lV A p),
             lunl (projT1 f p) (sfst vf p vp) = lunl (projT1 g p) (sfst vg p vp)).
  { intros p vp. rewrite (respectL_lift f vf p vp), (respectL_lift g vg p vp).
    rewrite H. reflexivity. }
  exists (fun p => rgd (lV A p) (fun vp => projT1 (lPsi _ _ _ _ (E p vp)))).
  constructor. intros p vp. apply (rgd_v _ _ vp).
  exact (unbx (projT2 (lPsi _ _ _ _ (E p vp)))).
Defined.

Definition aRgd f g (D : SProp) (k : D -> aR f g) : aR f g :=
  fun p => rgd D (fun d => k d p).

Lemma aRgd_v f g D (k : D -> aR f g) (d : D) : aRv f g (k d) -> aRv f g (aRgd f g D k).
Proof. intros v p vp. exact (rgd_v D _ d (v p vp)). Qed.

Definition aRlat (D E : SProp) (f : D -> aP) (g : E -> aP)
    (k : forall d e, aR (f d) (g e)) : aR (aLat D f) (aLat E g) :=
  fun p => rlat D E _ _ (fun d e => k d e p).

Lemma aRlat_v D E f g k (d : D) (e : E) :
  aRv _ _ (k d e) -> aRv _ _ (aRlat D E f g k).
Proof. intros v p vp. exact (rlat_v D E _ _ _ d e (v p vp)). Qed.

(** The lift of a standard function, by [later]: at a shape point [p],
    wait for [p]'s validity, then lift. Its raw action waits for both
    endpoints and for the raw path, then uses the codomain's [Psi]. *)
Definition aLift (k : lS A -> lS B) : aP.
Proof.
  refine (existT _ (fun p => llat (lV A p) (fun vp => llift (k (lunl p vp)))) _).
  intros p q r. apply rlat. intros vp vq.
  refine (rgd (lRv r) (fun vr => projT1 (lPsi _ _ (lVlift _) (lVlift _) _))).
  rewrite !lunl_lift. f_equal. exact (lPhi _ _ r vp vq vr).
Defined.

Lemma aVlift k : aV (aLift k).
Proof.
  apply sand.
  - intros p vp. exact (lVlat _ _ vp (lVlift _)).
  - intros p q r vp vq vr. simpl. apply (rlat_v _ _ _ _ _ vp vq).
    apply (rgd_v _ _ vr). exact (unbx (projT2 (lPsi _ _ _ _ _))).
Qed.

Lemma aUnl_lift k : aUnl (aLift k) (aVlift k) = k.
Proof.
  apply fext. intros x. unfold aUnl. simpl.
  rewrite (lunl_lat _ _ (lVlift x) (lVlift _)). rewrite lunl_lift.
  f_equal. apply lunl_lift.
Qed.

Definition arrL : GL :=
  {| lS := lS A -> lS B; lP := aP; lV := aV; lunl := aUnl;
     llat := aLat; lVlat := aVlat; lunl_lat := aUnl_lat;
     lR := aR; lRv := aRv; lPhi := aPhi; lPsi := aPsi;
     rgd := aRgd; rgd_v := aRgd_v; rlat := aRlat; rlat_v := aRlat_v;
     llift := aLift; lVlift := aVlift; lunl_lift := aUnl_lift |}.
End Arr.

(** ** Respect at every order *)

(** At a higher-order crisp function [u : (A → B) → C]: at any valid
    shape [g] of its argument (a syntactic shape, not a lift), [u]'s
    standard result is its standard function at [g]'s standard value. *)
Lemma respect_higher (A B C : GL) (u : lP (arrL (arrL A B) C))
    (vu : lV (arrL (arrL A B) C) u) (g : aP A B) (vg : aV A B g) :
  lunl (projT1 u g) (sfst vu g vg) = lunl (g := arrL (arrL A B) C) u vu (aUnl A B g vg).
Proof. exact (respectL_lift (arrL A B) C u vu g vg). Qed.


(** ** Dependent functions: respect needs no further law

    A family over [A] sends shape points to codes, and raw paths to
    *heterogeneous* raw paths. A valid one carries an equation of
    standard types, and [hPhi] says the standard values agree after
    transport along it. Respect for a valid dependent function pack then
    follows exactly as before, with the transport along the family's
    equation at [toLiftL]. That equation is also what the coherence
    lemma produces at the type level, so term and type agree on the cast
    (E63). *)
Section Dep.

Record HR (X Y : GL) := {
  hD : SProp;
  hT : hD -> lS X = lS Y;
  hR : lP X -> lP Y -> Type;
  hRv : forall a b, hR a b -> SProp;
  hPhi : forall a b (r : hR a b) (va : lV X a) (vb : lV Y b) (d : hD),
      hRv a b r -> eq_rect _ (fun T => T) (lunl a va) _ (hT d) = lunl b vb
}.
Arguments hD {X Y}. Arguments hT {X Y}. Arguments hR {X Y}. Arguments hRv {X Y} h {a b}.
Arguments hPhi {X Y} h a b r va vb d _.

Variables (A : GL) (F : lP A -> GL)
  (Fact : forall p q, lR p q -> HR (F p) (F q))
  (Fact_v : forall p q (r : lR p q), lV A p -> lV A q -> lRv r -> hD (Fact p q r)).

Definition dP : Type :=
  {h : forall p, lP (F p) & forall p q (r : lR p q), hR (Fact p q r) (h p) (h q)}.

Definition dV (f : dP) : SProp :=
  sAnd (forall p, lV A p -> lV (F p) (projT1 f p))
       (fun _ => forall p q (r : lR p q), lV A p -> lV A q -> lRv r ->
                 hRv (Fact p q r) (projT2 f p q r)).

Definition dUnl (f : dP) (v : dV f) : forall x : lS A, lS (F (llift x)) :=
  fun x => lunl (projT1 f (llift x)) (sfst v _ (lVlift x)).

(** Dependent respect: at a valid shape [p], the standard value of
    [f p], transported along the family's equation at the raw path from
    [p] to the lift of its standard value, is the standard function at
    [p]'s standard value. *)
Lemma respect_dep (f : dP) (v : dV f) p (vp : lV A p) :
  let r := projT1 (toLiftL A p vp) in
  eq_rect _ (fun T => T) (lunl (projT1 f p) (sfst v p vp)) _
          (hT (Fact _ _ r) (Fact_v _ _ r vp (lVlift _) (unbx (projT2 (toLiftL A p vp)))))
  = dUnl f v (lunl p vp).
Proof.
  intros r. unfold dUnl.
  apply (hPhi (Fact _ _ r) _ _ (projT2 f _ _ r)).
  exact (ssnd v _ _ r vp (lVlift _) (unbx (projT2 (toLiftL A p vp)))).
Qed.
End Dep.

End RawL.

Arguments lunl {g} p _. Arguments llat {g} D _. Arguments lVlat {g} D k d _.
Arguments lunl_lat {g} D k d v v'.
Arguments lR {g} p q. Arguments lRv {g} {p q} _. Arguments lPhi {g} p q r vp vq _.
Arguments lPsi {g} p q vp vq _. Arguments rgd {g} {p q} D _.
Arguments rgd_v {g} {p q} D k d _. Arguments rlat {g} D E fl gl _.
Arguments rlat_v {g} D E fl gl k d e _.
Arguments llift {g} _. Arguments lVlift {g} _. Arguments lunl_lift {g} _.
