(** * Union data for [Param] stand-ins

    [RBTestEx.coe_pack_readback] reads [∃]/[coe] over an ordinary
    [Param] variable against any stand-in carrying a union, a packing
    and a squashed transport with [pack_b ∘ tr_{a,b} = pack_a]. Here:

    - [UData]: that interface, for one family over [SI].
    - [polP]: the instance for [plam i. (P i → Bool)], read by polarity
      (§28.4 of [conservative-model.md]). Its law holds by [eq_refl],
      because the index is pushed into [SProp], where transport is
      irrelevant.
    - [FCont]: *functorial continuations*. An ordinary [Param] value is
      read as a functor from shape-indexed families of types to types,
      with an action on fibrewise maps. Shapes carry their own union
      data ([UShape]). The stand-in's union data is the functor's
      action on the shapes' data; the law follows from the functor
      laws. Evaluation at a shape is an instance, and there every
      component computes to the shape's own data judgementally.

    No axioms. *)

From IGTT Require Import RBMod.

Universes u0 u1.
Constraint u0 < u1.

(** ** The interface *)

Record UData {SI : Type@{u0}} (F : SI -> Type@{u0}) := {
  utr : forall a b, Sq (a = b) -> F a -> F b;
  uU : Type@{u0};
  upk : forall a, F a -> uU;
  upk_tr : forall a b q x, upk b (utr a b q x) = upk a x
}.
Arguments utr {SI F}. Arguments uU {SI F}. Arguments upk {SI F}.
Arguments upk_tr {SI F}.

(** ** The polarity instance

    [∃i. (P i → Bool)  ↦  (Π i. P i) → Bool], with [Π i. P i] in [SProp].
    Transport needs [P b → P a]
    from a squashed path, which [SProp] elimination provides. *)

Section Pol.
Variable SI : Type@{u0}.
Variable P : SI -> SProp.

Definition sq_sym {a b : SI} (q : Sq (a = b)) (pb : P b) : P a :=
  match q with sq e => match e in _ = y return P y -> P a with eq_refl => fun p => p end pb end.

Definition polP : UData (fun i => Bx (P i) -> bool) :=
  {| utr := fun a b q (x : Bx (P a) -> bool) (pb : Bx (P b)) => x (bx (sq_sym q (unbx pb)));
     uU := (forall i, P i) -> bool;
     upk := fun a (x : Bx (P a) -> bool) all => x (bx (all a));
     upk_tr := fun a b q x => eq_refl |}.
End Pol.

(** ** Functorial continuations *)

Section FCont.
Variable SI : Type@{u0}.

(** A shape: a family over [SI] with its union data. (Its validity and
    standard map are as in [RBMod.PShape]; only the union data is new.) *)
Record UShape : Type@{u1} := {
  sfam : SI -> Type@{u0};
  sdat : UData sfam
}.

(** An ordinary [Param(I)] value: a functor from shape-indexed families
    to types. *)
Record FCont : Type@{u1} := {
  run : (UShape -> Type@{u0}) -> Type@{u0};
  fmap : forall (k1 k2 : UShape -> Type@{u0}), (forall s, k1 s -> k2 s) -> run k1 -> run k2;
  fmap_ext : forall k1 k2 (f g : forall s, k1 s -> k2 s),
      (forall s x, f s x = g s x) -> forall y, fmap k1 k2 f y = fmap k1 k2 g y;
  fmap_comp : forall k1 k2 k3 (f : forall s, k1 s -> k2 s) (g : forall s, k2 s -> k3 s) y,
      fmap k2 k3 g (fmap k1 k2 f y) = fmap k1 k3 (fun s x => g s (f s x)) y
}.

(** The fibre at [a]: the functor applied to the shapes' fibres. *)
Definition fapp (V : FCont) (a : SI) : Type@{u0} := run V (fun s => sfam s a).

(** The stand-in's union data, from the shapes'. *)
Definition fdat (V : FCont) : UData (fapp V).
Proof.
  refine {| utr := fun a b q => fmap V _ _ (fun s => utr (sdat s) a b q);
            uU := run V (fun s => uU (sdat s));
            upk := fun a => fmap V _ _ (fun s => upk (sdat s) a) |}.
  intros a b q x.
  rewrite fmap_comp. apply fmap_ext. intros s y. apply upk_tr.
Defined.

(** Evaluation at a shape. *)
Definition fev (s0 : UShape) : FCont.
Proof.
  refine {| run := fun k => k s0;
            fmap := fun k1 k2 f y => f s0 y |}.
  - intros k1 k2 f g H y. apply H.
  - reflexivity.
Defined.

(** At an evaluation, the fibre, transport, union and packing are the
    shape's own, judgementally. *)
Lemma fev_app s0 a : fapp (fev s0) a = sfam s0 a.
Proof. reflexivity. Qed.
Lemma fev_tr s0 a b q x : utr (fdat (fev s0)) a b q x = utr (sdat s0) a b q x.
Proof. reflexivity. Qed.
Lemma fev_U s0 : uU (fdat (fev s0)) = uU (sdat s0).
Proof. reflexivity. Qed.
Lemma fev_pk s0 a x : upk (fdat (fev s0)) a x = upk (sdat s0) a x.
Proof. reflexivity. Qed.

(** The polarity shape of [plam i. (P i → Bool)]. *)
Definition polShape (P : SI -> SProp) : UShape :=
  {| sfam := fun i => Bx (P i) -> bool; sdat := polP SI P |}.
End FCont.

(** ** Total standard maps and lifts are inconsistent with propositions

    The first cut of [RBMod] asked every fibre of a shape-constant
    family for a total standard map from the common shape type and a
    lift back ([TotOn] below). The family [i ↦ (P i → Empty)] over
    [bool], with [P true := ⊤] and [P false := ⊥], has no such
    structure: lifting the unique element of the fibre at [false] and
    taking its standard value at [true] gives an element of
    [⊤ → Empty]. So [RBMod.GOn] now guards the standard map by validity,
    and its shapes are algebras for partiality: [notes/two-step.md]
    E40's [L]-algebras, where the lift at [P → X] is
    [λ⋆. later P (λp. lift (x p))] ([RBPartial.v]). *)

Record TotOn (P : Type@{u0}) := {
  tS : Type@{u0};
  tstd : P -> tS;
  tlift : tS -> P
}.
Arguments tS {P}. Arguments tstd {P}. Arguments tlift {P}.

Inductive sEmpty : SProp := .

Lemma total_glue_props_inconsistent (S : Type@{u0}) (f : bool -> TotOn S)
  (Ht : tS (f true) = (sUnit -> Empty_set)) (Hf : tS (f false) = (sEmpty -> Empty_set)) :
  False.
Proof.
  pose (z := match eq_sym Hf in _ = X return X with
             | eq_refl => fun e : sEmpty => match e return Empty_set with end end).
  pose (y := match Ht in _ = X return X with eq_refl => tstd (f true) (tlift (f false) z) end).
  exact (match y stt with end).
Qed.
