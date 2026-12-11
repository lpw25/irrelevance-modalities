(** * Raw path actions, and respect for the coherence lemma

    [notes/two-step.md] E61: the crisp case of the readback's coherence
    lemma needs, at an application [u b] of an opaque crisp [u],
    [std(h_u(g_b)) = std(h_u(lift (std g_b)))], i.e. *respect*. E40's
    glue provides it through raw path actions. [RawPathGlue.v] checks
    E39's instance; this file states it generically.

    - [GCR]: glue with raw paths between shape points, a validity of
      raw paths ([SProp]), [Phi] from valid raw paths to equal standard
      values, and [Psi] from equal standard values to valid raw paths.
    - [arrR]: non-dependent function glue. A shape point is a shape
      function with an action on raw paths; validity asks valid raw
      paths to go to valid ones. Raw paths are pointwise.
    - [respect]: for a valid pack of a function glue, the standard
      values at two shapes with equal standard values agree. In
      particular, at a shape and at the lift of its standard value.
    - [arrR_Psi]: function glue again has [Psi], so this iterates.

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBRel RBMod.

(** Strict pairs of propositions. *)
Record sAnd (A : SProp) (B : A -> SProp) : SProp := sand { sfst : A; ssnd : B sfst }.
Arguments sand {A B} _ _. Arguments sfst {A B} _. Arguments ssnd {A B} _.

Section Raw.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Record GCR := {
  cS : Type;
  cP : Type;
  cV : cP -> SProp;
  cunl : forall p, cV p -> cS;
  cR : cP -> cP -> Type;
  cRv : forall p q, cR p q -> SProp;
  cPhi : forall p q (r : cR p q) (vp : cV p) (vq : cV q), cRv p q r -> cunl p vp = cunl q vq;
  cPsi : forall p q (vp : cV p) (vq : cV q), cunl p vp = cunl q vq -> {r : cR p q & Bx (cRv p q r)}
}.
Arguments cunl {g} p _. Arguments cR {g} p q. Arguments cRv {g} p q _.

Record CLift (G : GCR) := {
  clift : cS G -> cP G;
  cVlift : forall x, cV G (clift x);
  cunl_lift : forall x, cunl (clift x) (cVlift x) = x
}.
Arguments clift {G}. Arguments cVlift {G}. Arguments cunl_lift {G}.

(** A raw path from a valid shape to the lift of its standard value. *)
Definition toLift (G : GCR) (L : CLift G) (p : cP G) (vp : cV G p) :
    {r : cR p (clift L (cunl p vp)) & Bx (cRv _ _ r)} :=
  cPsi G p _ vp (cVlift L _) (eq_sym (cunl_lift L _)).

Section Arr.
Variables (A B : GCR) (LA : CLift A).

(** Function glue: shape functions with an action on raw paths. *)
Definition arrP : Type :=
  {h : cP A -> cP B & forall p q, cR p q -> cR (h p) (h q)}.

Definition arrV (f : arrP) : SProp :=
  sAnd (forall p, cV A p -> cV B (projT1 f p))
       (fun _ => forall p q (r : cR p q), cRv p q r -> cRv _ _ (projT2 f p q r)).

Definition arrUnl (f : arrP) (v : arrV f) : cS A -> cS B :=
  fun x => cunl (projT1 f (clift LA x)) (sfst v _ (cVlift LA x)).

(** Respect: a valid pack gives equal standard values at two valid
    shapes with equal standard values. *)
Lemma respect (f : arrP) (v : arrV f) p q (vp : cV A p) (vq : cV A q) :
  cunl p vp = cunl q vq ->
  cunl (projT1 f p) (sfst v p vp) = cunl (projT1 f q) (sfst v q vq).
Proof.
  intros H. destruct (cPsi A p q vp vq H) as [r [vr]].
  apply (cPhi B _ _ (projT2 f p q r)). exact (ssnd v p q r vr).
Qed.

(** The coherence instance: a shape and the lift of its standard value
    give the same standard value. *)
Lemma respect_lift (f : arrP) (v : arrV f) p (vp : cV A p) :
  cunl (projT1 f p) (sfst v p vp) = arrUnl f v (cunl p vp).
Proof.
  unfold arrUnl. apply respect. symmetry. apply cunl_lift.
Qed.

(** Raw paths of function glue are pointwise, valid at valid points. *)
Definition arrR (f g : arrP) : Type := forall p, cR (projT1 f p) (projT1 g p).
Definition arrRv (f g : arrP) (r : arrR f g) : SProp := forall p, cV A p -> cRv _ _ (r p).

(** [Phi] for function glue: valid pointwise raw paths give equal
    standard functions. *)
Lemma arrR_Phi f g (r : arrR f g) (vf : arrV f) (vg : arrV g) :
  arrRv f g r -> arrUnl f vf = arrUnl g vg.
Proof.
  intros vr. apply fext. intros x. unfold arrUnl.
  apply (cPhi B _ _ (r _)). apply vr. apply cVlift.
Qed.
End Arr.

(** [Psi] for function glue: equal standard functions give valid raw
    paths at the lifts, by the codomain's [Psi]. At other shape points a
    raw path is needed too; in E40's glue every raw-path type has an
    error path ([later ⊥]), which is invalid, and validity only asks for
    valid paths at valid points. *)
Section ArrPsi.
Variables (A B : GCR) (LA : CLift A).

Lemma arrR_Psi_valid (f g : arrP A B) (vf : arrV A B f) (vg : arrV A B g) :
  arrUnl A B LA f vf = arrUnl A B LA g vg ->
  forall x, {r : cR (projT1 f (clift LA x)) (projT1 g (clift LA x)) & Bx (cRv _ _ r)}.
Proof.
  intros H x. apply (cPsi B _ _ (sfst vf _ (cVlift LA x)) (sfst vg _ (cVlift LA x))).
  exact (f_equal (fun k => k x) H).
Defined.
End ArrPsi.

End Raw.
