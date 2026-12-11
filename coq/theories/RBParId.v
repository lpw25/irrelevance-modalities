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

From IGTT Require Import RBRel.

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
