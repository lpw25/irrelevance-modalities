(** * Parametricity across indices, and unions read by observation

    [notes/two-step.md] E53: a structure-constant body may apply one
    component of the unpacked element to another ([fst x (snd x)]), and
    the polarity reading ([RBPol]) cannot express that correlation. A
    union is a quotient of [Σ i. T(i)] by structural equality, which N
    does not have.

    This file checks the repair of E54, without axioms (function
    extensionality is a section hypothesis):

    - **A parametricity relation across indices.** For a family [A] over
      the index, [Rel A e i j : A e i → A e j → Prop] relates fibres at
      two indices: equality at constants, everything at propositions,
      related-to-related at arrows, componentwise at products.
    - **Parametric terms** send related environments to related values.
      Closure lemmas: variables, constants, proofs, application,
      abstraction, pairs and projections. These are what
      structure-constancy guarantees: a structure-constant body is
      parametric.
    - **Unions read by observation.** A union occurrence is read as the
      type of the observations made on it, with [pack] computing them.
      A parametric observation into a constant type takes related
      fibre elements to equal values, so related packs are equal. That
      is the form in which ∃-Irr reaches the reading. The factorization
      premise of [unpack] holds by [eq_refl].
    - **The correlated example** ([corr_*]): [T(i) := ((P i → Bool) → Bool)
      × (P i → Bool)], observed by [fst x (snd x)], with the funext
      chain of E47.3 run on the same union. Here [F] is an
      intersection element [g@i]. Both go through. *)

From IGTT Require Import RBRel RBMod RBPol.

Section Par.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable E : Type@{ut}.
Variable X : E -> Type@{ut}.

(** ** The relation *)

Record ParTy := {
  tA : forall e, X e -> Type@{ut};
  Rel : forall e i j, tA e i -> tA e j -> Prop
}.

Definition constR (B : E -> Type@{ut}) : ParTy :=
  {| tA := fun e _ => B e; Rel := fun e i j b b' => b = b' |}.

Definition propR (P : forall e, X e -> SProp) : ParTy :=
  {| tA := fun e i => Bx (P e i); Rel := fun e i j _ _ => True |}.

Definition arrR (B D : ParTy) : ParTy :=
  {| tA := fun e i => tA B e i -> tA D e i;
     Rel := fun e i j f g => forall b b', Rel B e i j b b' -> Rel D e i j (f b) (g b') |}.

Definition prodR (B D : ParTy) : ParTy :=
  {| tA := fun e i => (tA B e i * tA D e i)%type;
     Rel := fun e i j p q => Rel B e i j (fst p) (fst q) /\ Rel D e i j (snd p) (snd q) |}.

(** ** Parametric terms *)

Section Terms.
Variable Ord : forall e, X e -> Type@{ut}.
Variable Renv : forall e i j, Ord e i -> Ord e j -> Prop.

Definition Parm (A : ParTy) (v : forall e i, Ord e i -> tA A e i) : Prop :=
  forall e i j r r', Renv e i j r r' -> Rel A e i j (v e i r) (v e j r').

Lemma par_const (B : E -> Type@{ut}) (c : forall e, B e) :
  Parm (constR B) (fun e _ _ => c e).
Proof. intros e i j r r' _. reflexivity. Qed.

Lemma par_prop (P : forall e, X e -> SProp) v : Parm (propR P) v.
Proof. intros e i j r r' _. exact I. Qed.

Lemma par_app (B D : ParTy) vf va :
  Parm (arrR B D) vf -> Parm B va -> Parm D (fun e i r => vf e i r (va e i r)).
Proof. intros Hf Ha e i j r r' R. apply (Hf e i j r r' R). apply (Ha e i j r r' R). Qed.

Lemma par_pair (B D : ParTy) vb vd :
  Parm B vb -> Parm D vd -> Parm (prodR B D) (fun e i r => (vb e i r, vd e i r)).
Proof. intros Hb Hd e i j r r' R. split; [apply Hb | apply Hd]; exact R. Qed.

Lemma par_fst (B D : ParTy) v :
  Parm (prodR B D) v -> Parm B (fun e i r => fst (v e i r)).
Proof. intros H e i j r r' R. exact (proj1 (H e i j r r' R)). Qed.

Lemma par_snd (B D : ParTy) v :
  Parm (prodR B D) v -> Parm D (fun e i r => snd (v e i r)).
Proof. intros H e i j r r' R. exact (proj2 (H e i j r r' R)). Qed.
End Terms.

(** Abstraction: the extended environments are related when the old
    ones are and the new values are. *)
Section Lam.
Variable Ord : forall e, X e -> Type@{ut}.
Variable Renv : forall e i j, Ord e i -> Ord e j -> Prop.
Variable B : ParTy.

Definition OrdB e i : Type@{ut} := {r : Ord e i & tA B e i}.
Definition RenvB e i j (r : OrdB e i) (r' : OrdB e j) : Prop :=
  Renv e i j (projT1 r) (projT1 r') /\ Rel B e i j (projT2 r) (projT2 r').

Lemma par_lam (D : ParTy) vt :
  Parm OrdB RenvB D vt ->
  Parm Ord Renv (arrR B D) (fun e i r y => vt e i (existT _ r y)).
Proof. intros H e i j r r' R b b' Rb. apply (H e i j (existT _ r b) (existT _ r' b')). split; assumption. Qed.

Lemma par_var : Parm OrdB RenvB B (fun e i r => projT2 r).
Proof. intros e i j r r' [_ R]. exact R. Qed.

Lemma par_wk A v :
  Parm Ord Renv A v -> Parm OrdB RenvB A (fun e i r => v e i (projT1 r)).
Proof. intros H e i j r r' [R _]. exact (H e i j _ _ R). Qed.
End Lam.

(** ** Transport across indices

    [coe] reads through a squashed path ([RBMod.RMTm_coe]). For [coe]
    and [Param] fibres to take part in the relation, each former gets
    a squashed transport with two laws: a value and its transport are
    related ([rel_tr]); and over a path, the relation is the transport's
    graph ([rel_tr_inv]). So at a single index the relation is equality
    (up to funext), and across indices with no path it is the
    structural relation that ∃-Irr needs. *)

Record ParTr := {
  pt : ParTy;
  ptr : forall e i j, Sq (i = j) -> tA pt e i -> tA pt e j;
  rel_tr : forall e i j q x, Rel pt e i j x (ptr e i j q x);
  rel_tr_inv : forall e i j (q : Sq (j = i)) x y, Rel pt e i j x y -> ptr e j i q y = x
}.

Definition sq_sym {A : Type} {a b : A} (q : Sq (a = b)) : Sq (b = a) :=
  match q with sq e => sq (eq_sym e) end.

Definition constT (B : E -> Type@{ut}) : ParTr.
Proof.
  refine {| pt := constR B; ptr := fun e i j q b => b |}.
  - intros e i j q x. reflexivity.
  - intros e i j q x y H. symmetry. exact H.
Defined.

Definition sq_tr {A : Type} (P : A -> SProp) {a b : A} (q : Sq (a = b)) (p : P a) : P b :=
  match q with sq e => match e in _ = y return P y with eq_refl => p end end.

Definition propT (P : forall e, X e -> SProp) : ParTr.
Proof.
  refine {| pt := propR P;
            ptr := fun e i j q x => bx (sq_tr (P e) q (unbx x)) |}.
  - intros e i j q x. exact I.
  - intros e i j q x y _. apply Bx_eq.
Defined.

Definition arrT (B D : ParTr) : ParTr.
Proof.
  refine {| pt := arrR (pt B) (pt D);
            ptr := fun e i j q f b => ptr D e i j q (f (ptr B e j i (sq_sym q) b)) |}.
  - intros e i j q f b b' Rb. cbn.
    rewrite (rel_tr_inv B e i j (sq_sym q) b b' Rb).
    apply rel_tr.
  - intros e i j q f g H. apply fext. intros b. cbn.
    apply (rel_tr_inv D e i j q). apply H. apply rel_tr.
Defined.

Definition prodT (B D : ParTr) : ParTr.
Proof.
  refine {| pt := prodR (pt B) (pt D);
            ptr := fun e i j q x => (ptr B e i j q (fst x), ptr D e i j q (snd x)) |}.
  - intros e i j q x. split; apply rel_tr.
  - intros e i j q x y [H1 H2]. cbn.
    rewrite (rel_tr_inv B e i j q _ _ H1), (rel_tr_inv D e i j q _ _ H2).
    destruct x; reflexivity.
Defined.

(** At one index the relation is equality. *)
Lemma rel_refl_eq (A : ParTr) e i x y : Rel (pt A) e i i x y -> ptr A e i i (sq eq_refl) y = x.
Proof. apply rel_tr_inv. Qed.

(** ** Unions read by observation *)

Section Obs.
Variable T : ParTy.
Variable C : E -> Type@{ut}.

(** The body of [unpack] over [x : T(i)]: related fibre elements are
    related environments. *)
Definition RenvT e i j (x : tA T e i) (y : tA T e j) : Prop := Rel T e i j x y.

(** An observation into a constant type. Read the union as [C] and
    [pack] as the observation. *)
Variable o : forall e i, tA T e i -> C e.
Hypothesis o_par : Parm (tA T) RenvT (constR C) o.

Definition opk (e : E) (i : X e) (x : tA T e i) : C e := o e i x.

(** ∃-Irr in the reading: related packs are equal. *)
Lemma opk_irr e i j x y : Rel T e i j x y -> opk e i x = opk e j y.
Proof. intros R. exact (o_par e i j x y R). Qed.

(** The factorization premise of [unpack], for the body [o]: [eq_refl]. *)
Lemma opk_fact e i x : o e i x = (fun u => u) (opk e i x).
Proof. reflexivity. Qed.
End Obs.

(** With transport, the law [pack_b ∘ tr_{a,b} = pack_a] that
    [RBTestEx.coe_pack_readback] assumed of a [Param] stand-in is a
    consequence: the observation is parametric and a value is related
    to its transport. So a stand-in needs a relation between fibres
    ([ParTr]), not union data. *)
Lemma opk_tr (T : ParTr) (C : E -> Type@{ut}) (o : forall e i, tA (pt T) e i -> C e)
    (o_par : Parm (tA (pt T)) (RenvT (pt T)) (constR C) o) e a b q x :
  opk (pt T) C o e b (ptr T e a b q x) = opk (pt T) C o e a x.
Proof. symmetry. apply (opk_irr (pt T) C o o_par). apply rel_tr. Qed.

End Par.

(** ** The correlated example *)

Section Corr.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable SI : Type@{u0}.
Variable P : SI -> SProp.

Definition E1 : Type@{ut} := unit.
Definition XS (_ : E1) : Type@{ut} := SI.
Definition PP (_ : E1) (i : SI) : SProp := P i.

(** [A(i) := P i → Bool] and [T(i) := (A(i) → Bool) × A(i)]. *)
Definition AR : ParTy E1 XS := arrR _ _ (propR _ _ PP) (constR _ _ (fun _ => bool)).
Definition TR : ParTy E1 XS := prodR _ _ (arrR _ _ AR (constR _ _ (fun _ => bool))) AR.

(** The correlated observation [fst x (snd x)]. *)
Definition ocorr (e : E1) (i : SI) (x : tA _ _ TR e i) : bool := fst x (snd x).

Lemma ocorr_par : Parm E1 XS (tA _ _ TR) (RenvT _ _ TR) (constR _ _ (fun _ => bool)) ocorr.
Proof.
  refine (par_app _ _ _ _ AR (constR _ _ (fun _ => bool)) (fun e i x => fst x) (fun e i x => snd x) _ _).
  - apply (par_fst _ _ _ _ (arrR _ _ AR (constR _ _ (fun _ => bool))) AR (fun e i x => x)).
    intros e i j r r' R. exact R.
  - apply (par_snd _ _ _ _ (arrR _ _ AR (constR _ _ (fun _ => bool))) AR (fun e i x => x)).
    intros e i j r r' R. exact R.
Qed.

(** The [F] component: an intersection element [g : ∀i. (A(i) → Bool)],
    read by polarity as [(∀P → Bool) → Bool], instantiated at [i]. *)
Variable g : (Bx (forall i, P i) -> bool) -> bool.
Definition gat (i : SI) : (Bx (P i) -> bool) -> bool :=
  fun h => g (fun all => h (bx (unbx all i))).

(** [g@i] and [g@j] are related: instances of one intersection element
    are parametric. *)
Lemma gat_rel i j : Rel _ _ (arrR _ _ AR (constR _ _ (fun _ => bool))) tt i j (gat i) (gat j).
Proof.
  intros h h' Rh. cbn. unfold gat. f_equal. apply fext. intros all.
  apply Rh. exact I.
Qed.

(** The union, read by the observation, and its packs. *)
Definition pkc (i : SI) (f : Bx (P i) -> bool) : bool := opk _ _ TR (fun _ => bool) ocorr tt i (gat i, f).

(** The funext chain on this union. Given an index [a] whose fibre
    [P a → Bool] has [λ_.true = λ_.false] (e.g. [¬P a] and funext),
    [pack(b, (g@b, λ_.true)) = pack(b, (g@b, λ_.false))] for any [b],
    as SepTT proves: through the fibre at [a] and ∃-Irr. *)
Lemma corr_chain (a b : SI)
    (fp : (fun _ : Bx (P a) => true) = (fun _ => false)) :
  pkc b (fun _ => true) = pkc b (fun _ => false).
Proof.
  (* ∃-Irr from [b] to [a] and back, by parametricity *)
  assert (Hba : forall c : bool,
             pkc b (fun _ => c) = pkc a (fun _ => c)).
  { intros c. unfold pkc.
    apply (opk_irr _ _ TR (fun _ => bool) ocorr ocorr_par tt b a).
    split; cbn.
    - apply gat_rel.
    - intros p q _. reflexivity. }
  rewrite (Hba true), (Hba false).
  (* the funext path in the fibre at [a] *)
  unfold pkc. rewrite fp. reflexivity.
Qed.

(** The correlated [unpack] reads with [chat := id]. *)
Lemma corr_unpack_fact (i : SI) (x : tA _ _ TR tt i) :
  ocorr tt i x = (fun u : bool => u) (opk _ _ TR (fun _ => bool) ocorr tt i x).
Proof. reflexivity. Qed.

End Corr.

(** ** [Param] stand-ins with relations

    An ordinary [Param(I)] value is read as a functorial continuation
    over shapes (E50, [RBUnion.FCont]). With observation unions, shapes
    carry a relation with transport instead of union data, and the
    continuation needs a relational action next to [fmap]. Its fibres
    then form a [ParTr], so [Param] variables enter the fundamental
    lemma. Evaluation at a shape is an instance, and there everything
    is the shape's own, judgementally. *)

Section FContR.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable SI : Type@{u0}.

Record RShape : Type@{u1} := {
  rfam : SI -> Type@{u0};
  rtr : forall i j, Sq (i = j) -> rfam i -> rfam j;
  rrel : forall i j, rfam i -> rfam j -> Prop;
  rrel_tr : forall i j q x, rrel i j x (rtr i j q x);
  rrel_tr_inv : forall i j (q : Sq (j = i)) x y, rrel i j x y -> rtr j i q y = x
}.

Record FContR : Type@{u1} := {
  frun : (RShape -> Type@{u0}) -> Type@{u0};
  ffmap : forall k1 k2, (forall s, k1 s -> k2 s) -> frun k1 -> frun k2;
  frel : forall k1 k2, (forall s, k1 s -> k2 s -> Prop) -> frun k1 -> frun k2 -> Prop;
  (* a value is related to its image under a map in the relation's graph *)
  frel_map : forall k1 k2 (R : forall s, k1 s -> k2 s -> Prop) (f : forall s, k1 s -> k2 s),
      (forall s x, R s x (f s x)) -> forall y, frel k1 k2 R y (ffmap k1 k2 f y);
  (* over a functional relation, the relation is the graph *)
  frel_inv : forall k1 k2 (R : forall s, k1 s -> k2 s -> Prop) (g : forall s, k2 s -> k1 s),
      (forall s x y, R s x y -> g s y = x) ->
      forall y y', frel k1 k2 R y y' -> ffmap k2 k1 g y' = y
}.

(** The fibres of a stand-in, with transport and relation. *)
Definition fcfam (V : FContR) (i : SI) : Type@{u0} := frun V (fun s => rfam s i).

Definition fctr (V : FContR) i j (q : Sq (i = j)) : fcfam V i -> fcfam V j :=
  ffmap V _ _ (fun s => rtr s i j q).

Definition fcrel (V : FContR) i j : fcfam V i -> fcfam V j -> Prop :=
  frel V _ _ (fun s => rrel s i j).

Lemma fcrel_tr V i j q x : fcrel V i j x (fctr V i j q x).
Proof. apply frel_map. intros s y. apply rrel_tr. Qed.

Lemma fcrel_tr_inv V i j (q : Sq (j = i)) x y : fcrel V i j x y -> fctr V j i q y = x.
Proof. apply frel_inv. intros s a b. apply rrel_tr_inv. Qed.

(** Evaluation at a shape. *)
Definition fevR (s0 : RShape) : FContR.
Proof.
  refine {| frun := fun k => k s0;
            ffmap := fun k1 k2 f y => f s0 y;
            frel := fun k1 k2 R x y => R s0 x y |}.
  - intros k1 k2 R f H y. apply H.
  - intros k1 k2 R g H y y' Hy. exact (H s0 _ _ Hy).
Defined.

Lemma fevR_fam s0 i : fcfam (fevR s0) i = rfam s0 i.
Proof. reflexivity. Qed.
Lemma fevR_tr s0 i j q x : fctr (fevR s0) i j q x = rtr s0 i j q x.
Proof. reflexivity. Qed.
Lemma fevR_rel s0 i j x y : fcrel (fevR s0) i j x y = rrel s0 i j x y.
Proof. reflexivity. Qed.

(** The shape of [plam i. (P i → Bool)]: the same structure as the
    formers [arrT (propT P) (constT bool)], at level [u0]. *)
Definition polRShape (P : SI -> SProp) : RShape.
Proof.
  refine {| rfam := fun i => Bx (P i) -> bool;
            rtr := fun i j q f b => f (bx (sq_tr P (sq_sym q) (unbx b)));
            rrel := fun i j f g => forall b b', True -> f b = g b' |}.
  - intros i j q f b b' _. cbn. f_equal. apply Bx_eq.
  - intros i j q f g H. apply fext. intros b. apply eq_sym, H. exact I.
Defined.

End FContR.

(** ** A binary observation, factored (E58)

    Over the same union, the body [fst x (λp. fst y (λq. snd x p))] mentions
    two elements [z = pack(i, x)] and [z' = pack(j, y)] of one class. It
    factors as [O_x(O_y)] through the constant interface [Bool → Bool]:
    - [O_y := λb. fst y (λq. b)];
    - [O_x(ψ) := fst x (λp. ψ (snd x p))].

    Both are parametric into constant types, so the union is read as the
    pair of their types. Packs compute both observations, and related
    packs are equal. The binary body is [fst ẑ (snd ẑ')] on the readings,
    judgementally. No observation has a parameter of the union's own
    type. *)
Section Binary.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable SI : Type@{u0}.
Variable P : SI -> SProp.

Let TRb := TR SI P.
Let ty i := tA _ _ TRb tt i.

Definition Ox (e : E1) (i : SI) (x : tA _ _ TRb e i) : (bool -> bool) -> bool :=
  fun psi => fst x (fun p => psi (snd x p)).
Definition Oy (e : E1) (i : SI) (y : tA _ _ TRb e i) : bool -> bool :=
  fun b => fst y (fun _ => b).

Lemma Ox_par : Parm E1 (XS SI) (tA _ _ TRb) (RenvT _ _ TRb)
                 (constR _ _ (fun _ => (bool -> bool) -> bool)) Ox.
Proof.
  intros e i j x y [Hf Hs]. apply fext. intros psi. unfold Ox.
  apply Hf. intros p q _. cbn. f_equal. apply Hs. exact I.
Qed.

Lemma Oy_par : Parm E1 (XS SI) (tA _ _ TRb) (RenvT _ _ TRb)
                 (constR _ _ (fun _ => bool -> bool)) Oy.
Proof.
  intros e i j x y [Hf _]. apply fext. intros b. unfold Oy.
  apply Hf. intros p q _. reflexivity.
Qed.

(** The reading of the class: the two observations. *)
Definition Ub : Type := ((bool -> bool) -> bool) * (bool -> bool).
Definition pkb (i : SI) (x : ty i) : Ub := (Ox tt i x, Oy tt i x).

(** ∃-Irr: related packs are equal. *)
Lemma pkb_irr i j x y : Rel _ _ TRb tt i j x y -> pkb i x = pkb j y.
Proof.
  intros R. unfold pkb. f_equal.
  - exact (opk_irr _ _ TRb _ Ox Ox_par tt i j x y R).
  - exact (opk_irr _ _ TRb _ Oy Oy_par tt i j x y R).
Qed.

(** The binary body, on readings, is [O_x(O_y)], by [eq_refl]. *)
Definition Gb (u u' : Ub) : bool := fst u (snd u').

Lemma binary_fact i j (x : ty i) (y : ty j) :
  fst x (fun p => fst y (fun _ => snd x p)) = Gb (pkb i x) (pkb j y).
Proof. reflexivity. Qed.
End Binary.
