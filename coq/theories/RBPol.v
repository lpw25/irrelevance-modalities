(** * The polarity reading: factorization for structure-constant bodies

    [RBMod.RMTm_unpack] and [RBMod.RMTm_gen] take a *factorization*
    premise: the body's reading on fibres factors through the union's
    packing (for [unpack]) or is the instantiation of one element of the
    intersection (for [Λ]). This file gives a logical relation that
    produces such factorizations compositionally, so that a body built
    from the supported formers gets its premise for free.

    Over a context [e : E] with an index [i : X e]:
    - a *polarity type* ([PolTy]) over a family [A e i] has an
      intersection [Pall] with instantiation and a union [Pex] with
      packing: §28.4 of [conservative-model.md];
    - formers: constants, propositions ([∀]/[∃] in [SProp]), arrows
      ([∀(B → D) = ∃B → ∀D], [∃(B → D) = ∀B → ∃D]) and products;
    - a term is read in one of two *modes*: as an element of the union
      ([RdE], related to its fibre value by packing) or of the
      intersection ([RdA], related by instantiation), as a function of a
      *polarity environment* [γ] related to the ordinary environment
      [ρ] by [Renv];
    - closure lemmas for variables, constants, application, abstraction
      and proofs. A proof's law is automatic ([SProp]); only its
      polarity witness must be built;
    - [unpack_fact] and [gen_fact] turn a reading of the body into the
      premises of [RMTm_unpack] and [RMTm_gen].

    What the relation leaves out is exactly what structure-constancy
    forbids: an index used relevantly (e.g. passed to a [Π]-function
    whose result is not a proposition) has no reading in either mode.

    Laws that are equations of functions use function extensionality,
    a section hypothesis (the target [N] has it). No axioms. *)

From IGTT Require Import RBRel RBMod.

Section Pol.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable E : Type@{ut}.
Variable X : E -> Type@{ut}.

(** ** Polarity types *)

Record PolTy := {
  pA : forall e, X e -> Type@{ut};
  Pall : E -> Type@{ut};
  ins : forall e i, Pall e -> pA e i;
  Pex : E -> Type@{ut};
  pk : forall e i, pA e i -> Pex e
}.

(** A family that does not depend on the index. *)
Definition constP (B : E -> Type@{ut}) : PolTy :=
  {| pA := fun e _ => B e; Pall := B; ins := fun _ _ b => b;
     Pex := B; pk := fun _ _ b => b |}.

(** Strict existence. *)
Inductive sEx {A : Type} (P : A -> SProp) : SProp := sexi (a : A) (p : P a).
Arguments sexi {A P} a p.

(** A proposition depending on the index: [∀] and [∃] in [SProp]. *)
Definition propP (P : forall e, X e -> SProp) : PolTy :=
  {| pA := fun e i => Bx (P e i);
     Pall := fun e => Bx (forall i, P e i);
     ins := fun e i w => bx (unbx w i);
     Pex := fun e => Bx (sEx (P e));
     pk := fun e i a => bx (sexi i (unbx a)) |}.

(** Non-dependent functions. *)
Definition arrP (B D : PolTy) : PolTy :=
  {| pA := fun e i => pA B e i -> pA D e i;
     Pall := fun e => Pex B e -> Pall D e;
     ins := fun e i g b => ins D e i (g (pk B e i b));
     Pex := fun e => Pall B e -> Pex D e;
     pk := fun e i f b => pk D e i (f (ins B e i b)) |}.

(** Products, componentwise. *)
Definition prodP (B D : PolTy) : PolTy :=
  {| pA := fun e i => (pA B e i * pA D e i)%type;
     Pall := fun e => (Pall B e * Pall D e)%type;
     ins := fun e i w => (ins B e i (fst w), ins D e i (snd w));
     Pex := fun e => (Pex B e * Pex D e)%type;
     pk := fun e i a => (pk B e i (fst a), pk D e i (snd a)) |}.

(** A [Param] variable's family, with the stand-in's intersection and
    union. *)
Definition paramP (F : forall e, X e -> Type@{ut})
    (Inter Uni : E -> Type@{ut})
    (inst : forall e i, Inter e -> F e i) (pack : forall e i, F e i -> Uni e) : PolTy :=
  {| pA := F; Pall := Inter; ins := inst; Pex := Uni; pk := pack |}.

(** ** Readings of terms *)

Section Rd.
(** Ordinary environments over [(e, i)], polarity environments over [e],
    and the relation between them. *)
Variable Ord : forall e, X e -> Type@{ut}.
Variable Gp : E -> Type@{ut}.
Variable Renv : forall e i, Gp e -> Ord e i -> Prop.

(** Union mode: the reading packs the fibre value. *)
Definition RdE (A : PolTy) (v : forall e i, Ord e i -> pA A e i)
    (w : forall e, Gp e -> Pex A e) : Prop :=
  forall e i g r, Renv e i g r -> w e g = pk A e i (v e i r).

(** Intersection mode: the reading instantiates to the fibre value. *)
Definition RdA (A : PolTy) (v : forall e i, Ord e i -> pA A e i)
    (w : forall e, Gp e -> Pall A e) : Prop :=
  forall e i g r, Renv e i g r -> ins A e i (w e g) = v e i r.

(** Constants: both modes. *)
Lemma rd_constE (B : E -> Type@{ut}) (c : forall e, B e) (v : forall e i, Ord e i -> B e) :
  (forall e i r, v e i r = c e) -> RdE (constP B) v (fun e _ => c e).
Proof. intros H e i g r _. cbn. symmetry. apply H. Qed.

Lemma rd_constA (B : E -> Type@{ut}) (c : forall e, B e) (v : forall e i, Ord e i -> B e) :
  (forall e i r, v e i r = c e) -> RdA (constP B) v (fun e _ => c e).
Proof. intros H e i g r _. cbn. symmetry. apply H. Qed.

(** Proofs: the law holds for any witness, since proofs are irrelevant.
    What must be built is the uniform ([∀]) or packed ([∃]) proof. *)
Lemma Bx_eq {P : SProp} (a b : Bx P) : a = b.
Proof. destruct a, b. reflexivity. Qed.

Lemma rd_propA (P : forall e, X e -> SProp) v (w : forall e, Gp e -> Bx (forall i, P e i)) :
  RdA (propP P) v w.
Proof. intros e i g r _. apply Bx_eq. Qed.

Lemma rd_propE (P : forall e, X e -> SProp) v (w : forall e, Gp e -> Bx (sEx (P e))) :
  RdE (propP P) v w.
Proof. intros e i g r _. apply Bx_eq. Qed.

(** Application. A union-mode function applied to an intersection-mode
    argument is in union mode; an intersection-mode function applied to
    a union-mode argument is in intersection mode. *)
Lemma rd_appE (B D : PolTy) vf va wf wa :
  RdE (arrP B D) vf wf -> RdA B va wa ->
  RdE D (fun e i r => vf e i r (va e i r)) (fun e g => wf e g (wa e g)).
Proof.
  intros Hf Ha e i g r R. rewrite (Hf e i g r R). cbn. rewrite (Ha e i g r R). reflexivity.
Qed.

Lemma rd_appA (B D : PolTy) vf va wf wa :
  RdA (arrP B D) vf wf -> RdE B va wa ->
  RdA D (fun e i r => vf e i r (va e i r)) (fun e g => wf e g (wa e g)).
Proof.
  intros Hf Ha e i g r R. rewrite (Ha e i g r R).
  rewrite <- (Hf e i g r R). reflexivity.
Qed.

(** An element of an intersection from the enclosing context,
    instantiated at the index. *)
Lemma rd_instA (A : PolTy) (c : forall e, Pall A e) :
  RdA A (fun e i _ => ins A e i (c e)) (fun e _ => c e).
Proof. intros e i g r _. reflexivity. Qed.

(** An element of a union from the enclosing context. Only its own
    packing is related to it, so it is read in union mode only when it is
    the unpacked variable itself (see [Unpack]). *)

(** Pairs and projections, in either mode. *)
Lemma rd_pairE (B D : PolTy) vb vd wb wd :
  RdE B vb wb -> RdE D vd wd ->
  RdE (prodP B D) (fun e i r => (vb e i r, vd e i r)) (fun e g => (wb e g, wd e g)).
Proof. intros Hb Hd e i g r R. cbn. rewrite (Hb e i g r R), (Hd e i g r R). reflexivity. Qed.

Lemma rd_pairA (B D : PolTy) vb vd wb wd :
  RdA B vb wb -> RdA D vd wd ->
  RdA (prodP B D) (fun e i r => (vb e i r, vd e i r)) (fun e g => (wb e g, wd e g)).
Proof. intros Hb Hd e i g r R. cbn. rewrite (Hb e i g r R), (Hd e i g r R). reflexivity. Qed.

Lemma rd_fstE (B D : PolTy) v w :
  RdE (prodP B D) v w -> RdE B (fun e i r => fst (v e i r)) (fun e g => fst (w e g)).
Proof. intros H e i g r R. rewrite (H e i g r R). reflexivity. Qed.

Lemma rd_sndE (B D : PolTy) v w :
  RdE (prodP B D) v w -> RdE D (fun e i r => snd (v e i r)) (fun e g => snd (w e g)).
Proof. intros H e i g r R. rewrite (H e i g r R). reflexivity. Qed.

Lemma rd_fstA (B D : PolTy) v w :
  RdA (prodP B D) v w -> RdA B (fun e i r => fst (v e i r)) (fun e g => fst (w e g)).
Proof. intros H e i g r R. rewrite <- (H e i g r R). reflexivity. Qed.

Lemma rd_sndA (B D : PolTy) v w :
  RdA (prodP B D) v w -> RdA D (fun e i r => snd (v e i r)) (fun e g => snd (w e g)).
Proof. intros H e i g r R. rewrite <- (H e i g r R). reflexivity. Qed.
End Rd.

(** Abstraction. The bound variable is read in the mode dual to the
    abstraction's: a union-mode [λ] binds an intersection-mode variable,
    and conversely. *)
Section Lam.
Variable Ord : forall e, X e -> Type@{ut}.
Variable Gp : E -> Type@{ut}.
Variable Renv : forall e i, Gp e -> Ord e i -> Prop.
Variables B D : PolTy.

Definition OrdB e i : Type@{ut} := {r : Ord e i & pA B e i}.

Definition GpA e : Type@{ut} := (Gp e * Pall B e)%type.
Definition RenvA e i (g : GpA e) (r : OrdB e i) : Prop :=
  Renv e i (fst g) (projT1 r) /\ ins B e i (snd g) = projT2 r.

Lemma rd_lamE vt wt :
  RdE OrdB GpA RenvA D vt wt ->
  RdE Ord Gp Renv (arrP B D) (fun e i r y => vt e i (existT _ r y))
      (fun e g b => wt e (g, b)).
Proof.
  intros H e i g r R. apply fext. intros b. cbn.
  apply (H e i (g, b) (existT _ r (ins B e i b))). split; [exact R | reflexivity].
Qed.

Definition GpE e : Type@{ut} := (Gp e * Pex B e)%type.
Definition RenvE e i (g : GpE e) (r : OrdB e i) : Prop :=
  Renv e i (fst g) (projT1 r) /\ snd g = pk B e i (projT2 r).

Lemma rd_lamA vt wt :
  RdA OrdB GpE RenvE D vt wt ->
  RdA Ord Gp Renv (arrP B D) (fun e i r y => vt e i (existT _ r y))
      (fun e g u => wt e (g, u)).
Proof.
  intros H e i g r R. apply fext. intros y. cbn.
  apply (H e i (g, pk B e i y) (existT _ r y)). split; [exact R | reflexivity].
Qed.

(** The bound variable itself, and variables of the enclosing context. *)
Lemma rd_varA : RdA OrdB GpA RenvA B (fun e i r => projT2 r) (fun e g => snd g).
Proof. intros e i g r [_ H]. exact H. Qed.

Lemma rd_varE : RdE OrdB GpE RenvE B (fun e i r => projT2 r) (fun e g => snd g).
Proof. intros e i g r [_ H]. exact H. Qed.

Lemma rd_wkA_A A v w :
  RdA Ord Gp Renv A v w ->
  RdA OrdB GpA RenvA A (fun e i r => v e i (projT1 r)) (fun e g => w e (fst g)).
Proof. intros H e i g r [R _]. exact (H e i _ _ R). Qed.

Lemma rd_wkE_A A v w :
  RdE Ord Gp Renv A v w ->
  RdE OrdB GpA RenvA A (fun e i r => v e i (projT1 r)) (fun e g => w e (fst g)).
Proof. intros H e i g r [R _]. exact (H e i _ _ R). Qed.

Lemma rd_wkA_E A v w :
  RdA Ord Gp Renv A v w ->
  RdA OrdB GpE RenvE A (fun e i r => v e i (projT1 r)) (fun e g => w e (fst g)).
Proof. intros H e i g r [R _]. exact (H e i _ _ R). Qed.

Lemma rd_wkE_E A v w :
  RdE Ord Gp Renv A v w ->
  RdE OrdB GpE RenvE A (fun e i r => v e i (projT1 r)) (fun e g => w e (fst g)).
Proof. intros H e i g r [R _]. exact (H e i _ _ R). Qed.
End Lam.

(** ** The premises of [unpack] and [Λ] *)

(** [unpack]: the body is read over [x : T(i)], with polarity
    environment the union element. A reading at a constant motive, in
    either mode, is the factorization [chat]. *)
Section Unpack.
Variable T : PolTy.
Definition RenvU e i (u : Pex T e) (x : pA T e i) : Prop := u = pk T e i x.

Lemma unpack_factE (SC : E -> Type@{ut}) (vc : forall e i, pA T e i -> SC e) w :
  RdE (pA T) (Pex T) RenvU (constP SC) vc w ->
  forall e i x, vc e i x = w e (pk T e i x).
Proof. intros H e i x. symmetry. exact (H e i _ x eq_refl). Qed.

Lemma unpack_factA (SC : E -> Type@{ut}) (vc : forall e i, pA T e i -> SC e) w :
  RdA (pA T) (Pex T) RenvU (constP SC) vc w ->
  forall e i x, vc e i x = w e (pk T e i x).
Proof. intros H e i x. symmetry. exact (H e i _ x eq_refl). Qed.
End Unpack.

(** [Λ]: the body is read with no variables beyond the index; its
    intersection-mode reading is the element whose instances are the
    fibres. *)
Definition Unit1 (e : E) (i : X e) : Type@{ut} := unit.
Definition Gp1 (e : E) : Type@{ut} := unit.
Definition Renv1 e i (g : Gp1 e) (r : Unit1 e i) : Prop := True.

Lemma gen_fact (A : PolTy) (vt : forall e i, pA A e i) w :
  RdA Unit1 Gp1 Renv1 A (fun e i _ => vt e i) w ->
  forall e i, ins A e i (w e tt) = vt e i.
Proof. intros H e i. exact (H e i tt tt I). Qed.

End Pol.
