(** * The identity-type clause of the parametricity relation

    [RBPar]'s relation is [Prop]-valued, and total relations on paths
    break the arrow laws. The fundamental lemma of structure-constancy
    ([conservativity-readback.tex], Lemma rb-fl) needs a clause for
    [Id] at fibre types that makes [J] parametric. This is the
    proof-relevant clause of Bernardy, Jansson and Paterson: two paths
    over related endpoints are related when they transport the
    endpoints' relation witness to the given one.

    Here, with a [Type]-valued relation:
    - [IdP]: the clause;
    - [J_par]: [J] with a motive over the endpoint and the path is
      parametric. Related bases and related paths give related results;
    - [tr_par]: the special case of transport;
    - at a family that does not depend on the index, related paths are
      equal paths (up to the endpoints' equations), [IdP_const].

    No axioms. *)

From IGTT Require Import RBRel RBMod.
Import EqNotations.

Section ParId.

Variable E : Type@{ut}.
Variable X : E -> Type@{ut}.

Record PT := {
  pA : forall e, X e -> Type@{ut};
  pR : forall e i j, pA e i -> pA e j -> Type@{ut}
}.

(** ** The identity clause *)
Section Id.
Variable A : PT.
Variables (x : forall e i, pA A e i).
Variable rx : forall e i j, pR A e i j (x e i) (x e j).

(** Transport of a relation witness along a pair of paths. *)
Definition trR {e i j} {y1 : pA A e i} {y2 : pA A e j}
    (p : x e i = y1) (p' : x e j = y2) (r : pR A e i j (x e i) (x e j)) :
    pR A e i j y1 y2 :=
  match p in _ = z1 return pR A e i j z1 y2 with
  | eq_refl => match p' in _ = z2 return pR A e i j (x e i) z2 with
               | eq_refl => r end end.

(** Paths from [x] to a related endpoint [y], related when they carry
    [x]'s witness to [y]'s. *)
Definition IdP (y : forall e i, pA A e i) (ry : forall e i j, pR A e i j (y e i) (y e j)) : PT :=
  {| pA := fun e i => x e i = y e i;
     pR := fun e i j p p' => trR p p' (rx e i j) = ry e i j |}.

(** ** [J] is parametric

    A motive over the endpoint and the path, with a relation indexed by
    related endpoints and related paths. *)
Variable C : forall e i (y : pA A e i), x e i = y -> Type@{ut}.
Variable RC : forall e i j (y : pA A e i) (y' : pA A e j) (r : pR A e i j y y')
    (q : x e i = y) (q' : x e j = y'), trR q q' (rx e i j) = r ->
    C e i y q -> C e j y' q' -> Type@{ut}.

Definition Jf {e i} (d : C e i (x e i) eq_refl) (y : pA A e i) (q : x e i = y) : C e i y q :=
  match q as q0 in _ = z return C e i z q0 with eq_refl => d end.

Lemma J_par e i j (d : C e i (x e i) eq_refl) (d' : C e j (x e j) eq_refl)
    (Hd : RC e i j (x e i) (x e j) (rx e i j) eq_refl eq_refl eq_refl d d')
    (y : pA A e i) (y' : pA A e j) (q : x e i = y) (q' : x e j = y')
    (r : pR A e i j y y') (Hq : trR q q' (rx e i j) = r) :
  RC e i j y y' r q q' Hq (Jf d y q) (Jf d' y' q').
Proof.
  destruct q, q'. cbn in Hq. destruct Hq. exact Hd.
Qed.
End Id.

(** Transport, the case of a motive over the endpoint only. *)
Lemma tr_par (A : PT) (x : forall e i, pA A e i) (rx : forall e i j, pR A e i j (x e i) (x e j))
    (D : forall e i, pA A e i -> Type@{ut})
    (RD : forall e i j y y', pR A e i j y y' -> D e i y -> D e j y' -> Type@{ut})
    e i j (d : D e i (x e i)) (d' : D e j (x e j)) (Hd : RD e i j _ _ (rx e i j) d d')
    y y' (q : x e i = y) (q' : x e j = y') :
  RD e i j y y' (trR A x q q' (rx e i j))
     (match q in _ = z return D e i z with eq_refl => d end)
     (match q' in _ = z return D e j z with eq_refl => d' end).
Proof. destruct q, q'. exact Hd. Qed.

(** At a family that does not depend on the index, with equality as the
    relation, the clause relates [p] and [p'] exactly when they are
    equal: it reduces to ordinary path equality. *)
Section Const.
Variable B : E -> Type@{ut}.
Definition constPT : PT := {| pA := fun e _ => B e; pR := fun e i j b b' => b = b' |}.
Variable x : forall e, B e.

Lemma trR_const e i j y1 y2 (p : x e = y1) (p' : x e = y2) :
  trR constPT (fun e _ => x e) (e := e) (i := i) (j := j) p p' eq_refl = eq_trans (eq_sym p) p'.
Proof. destruct p, p'. reflexivity. Qed.

Lemma eq_trans_refl_l' {T : Type} (a : T) : forall z (q : a = z), eq_trans eq_refl q = q.
Proof. intros z q. destruct q. reflexivity. Qed.

Lemma IdP_const e i j y (p p' : x e = y) :
  trR constPT (fun e _ => x e) (e := e) (i := i) (j := j) p p' eq_refl = eq_refl -> p = p'.
Proof.
  rewrite trR_const. destruct p. cbn. rewrite eq_trans_refl_l'. intros H. symmetry. exact H.
Qed.
End Const.

End ParId.

(** * The whole relation, [Type]-valued

    The fundamental lemma uses one relation, so [RBPar]'s clauses are
    restated here at [Type]: equality at constants, [unit] at
    propositions, the dependent clause at [Π], products, and the
    identity clause above. The closure lemmas and the observation
    lemma go through unchanged. *)

Section Full.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable E : Type@{ut}.
Variable X : E -> Type@{ut}.

Definition cPT (B : E -> Type@{ut}) : PT E X :=
  {| pA := fun e _ => B e; pR := fun e i j b b' => b = b' |}.

Definition prPT (P : forall e, X e -> SProp) : PT E X :=
  {| pA := fun e i => Bx (P e i); pR := fun e i j _ _ => unit |}.

(** A family over a related pair: the dependent part of a [Π]. *)
Record DPT (B : PT E X) := {
  dA : forall e i, pA E X B e i -> Type@{ut};
  dR : forall e i j b b', pR E X B e i j b b' -> dA e i b -> dA e j b' -> Type@{ut}
}.
Arguments dA {B}. Arguments dR {B}.

Definition piPT (B : PT E X) (D : DPT B) : PT E X :=
  {| pA := fun e i => forall b : pA E X B e i, dA D e i b;
     pR := fun e i j f g => forall b b' (r : pR E X B e i j b b'), dR D e i j b b' r (f b) (g b') |}.

Definition prPT2 (B D : PT E X) : PT E X :=
  {| pA := fun e i => (pA E X B e i * pA E X D e i)%type;
     pR := fun e i j p q => (pR E X B e i j (fst p) (fst q) * pR E X D e i j (snd p) (snd q))%type |}.

Section Terms.
Variable Ord : forall e, X e -> Type@{ut}.
Variable Renv : forall e i j, Ord e i -> Ord e j -> Type@{ut}.

Definition ParmT (A : PT E X) (v : forall e i, Ord e i -> pA E X A e i) : Type :=
  forall e i j r r', Renv e i j r r' -> pR E X A e i j (v e i r) (v e j r').

Lemma parT_const B (c : forall e, B e) : ParmT (cPT B) (fun e _ _ => c e).
Proof. intros e i j r r' _. reflexivity. Defined.

Lemma parT_prop P v : ParmT (prPT P) v.
Proof. intros e i j r r' _. exact tt. Defined.

(** Dependent application: the argument's witness indexes the result. *)
Lemma parT_app (B : PT E X) (D : DPT B) vf va
    (Hf : ParmT (piPT B D) vf) (Ha : ParmT B va) :
  forall e i j r r' (R : Renv e i j r r'),
    dR D e i j _ _ (Ha e i j r r' R) (vf e i r (va e i r)) (vf e j r' (va e j r')).
Proof. intros e i j r r' R. exact (Hf e i j r r' R _ _ (Ha e i j r r' R)). Defined.

Lemma parT_pair B D vb vd :
  ParmT B vb -> ParmT D vd -> ParmT (prPT2 B D) (fun e i r => (vb e i r, vd e i r)).
Proof. intros Hb Hd e i j r r' R. exact (Hb e i j r r' R, Hd e i j r r' R). Defined.
End Terms.

Section Lam.
Variable Ord : forall e, X e -> Type@{ut}.
Variable Renv : forall e i j, Ord e i -> Ord e j -> Type@{ut}.
Variable B : PT E X.
Variable D : DPT B.

Definition OrdT e i : Type@{ut} := {r : Ord e i & pA E X B e i}.
Definition RenvT e i j (r : OrdT e i) (r' : OrdT e j) : Type@{ut} :=
  {R : Renv e i j (projT1 r) (projT1 r') & pR E X B e i j (projT2 r) (projT2 r')}.

(** Dependent abstraction: the body is related over the witness of the
    bound variable. *)
Lemma parT_lam (vt : forall e i (r : OrdT e i), dA D e i (projT2 r))
    (H : forall e i j r r' (R : RenvT e i j r r'),
           dR D e i j _ _ (projT2 R) (vt e i r) (vt e j r')) :
  ParmT Ord Renv (piPT B D) (fun e i r y => vt e i (existT _ r y)).
Proof.
  intros e i j r r' R b b' rb.
  exact (H e i j (existT _ r b) (existT _ r' b') (existT _ R rb)).
Defined.
End Lam.

(** ** The universe and [El]

    At the universe the relation is equality of readings: a code is a
    term of a constant type. At [El X], over related codes, it is
    transport along [X]'s witness. A function of [Γ] that is polymorphic
    in a code takes related codes and related elements to related
    results, whatever it is: this is path induction on the code's
    witness. At a code that does not depend on the index, with the
    reflexive witness, [El]'s clause is equality. *)
Definition uPT : PT E X :=
  {| pA := fun _ _ => Type@{u0}; pR := fun e i j A B => A = B |}.

Definition ElPT (Xc : forall e, X e -> Type@{u0}) (rX : forall e i j, Xc e i = Xc e j) : PT E X :=
  {| pA := fun e i => Xc e i;
     pR := fun e i j b b' => rew [fun T : Type@{u0} => T] rX e i j in b = b' |}.

Lemma ElPT_const (B : E -> Type@{u0}) e i j (b b' : B e) :
  pR E X (ElPT (fun e _ => B e) (fun e i j => eq_refl)) e i j b b' = (b = b').
Proof. reflexivity. Qed.

Lemma par_poly (F : forall T : Type@{u0}, T -> T)
    (Xc : forall e, X e -> Type@{u0}) (rX : forall e i j, Xc e i = Xc e j) e i j
    (b : Xc e i) (b' : Xc e j) :
  pR E X (ElPT Xc rX) e i j b b' -> pR E X (ElPT Xc rX) e i j (F _ b) (F _ b').
Proof.
  cbn. revert b'. generalize (rX e i j). generalize (Xc e j) as T'.
  intros T' q. destruct q. cbn. intros b' H. destruct H. reflexivity.
Qed.

(** Unions read by observation: related packs are equal. *)
Lemma opkT_irr (T : PT E X) (C : E -> Type@{ut}) (o : forall e i, pA E X T e i -> C e)
    (o_par : forall e i j x y, pR E X T e i j x y -> o e i x = o e j y) e i j x y :
  pR E X T e i j x y -> o e i x = o e j y.
Proof. apply o_par. Defined.

End Full.
