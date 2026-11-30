(** * Dependent products.

    Two cases are covered so far. More cases (ghost and propositional
    codomains, propositional domains) follow the same pattern.

    - [PiRR]: relevant domain, relevant codomain.
    - [PiGR]: ghost domain, relevant codomain. This is an ordinary
      (relevant) function taking a ghost argument. The argument is erased,
      so the erased layer does not see it, but the contracted layer does.

    Every equation here holds by reflexivity, i.e. definitionally in the
    target. *)

From IGTT Require Import Prelude Base.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Relevant domain, relevant codomain *)

Definition PiRR {G} (A : TyR G) (B : TyR (extR G A)) : TyR G := {|
  E  := fun g => forall a : E A g, E B (pair g a);
  E0 := fun g a => E0 B (pair g a);
  C  := fun g f => forall a (c : C A g a), C B (pair g a) (f a);
  C0 := fun g f a c => C0 B (pair g a) (f a);
  V  := fun g h f k => forall a c, V A g h a c -> V B (pair g a) (pair h c) (f a) (k a c)
|}.

Definition lamRR {G} {A : TyR G} {B : TyR (extR G A)} (b : TmR (extR G A) B)
  : TmR G (PiRR A B) :=
  @Build_TmR G (PiRR A B)
    (fun g a => te b (pair g a))
    (fun g h a c => tc b (pair g a) (pair h c))
    (fun g h k a c v => tv b (pair g a) (pair h c) (sconj k v)).

Definition appRR {G} {A : TyR G} {B : TyR (extR G A)} (f : TmR G (PiRR A B)) (t : TmR G A)
  : TmR G (subR B (consR (idS G) t)) :=
  @Build_TmR G (subR B (consR (idS G) t))
    (fun g => te f g (te t g))
    (fun g h => tc f g h (te t g) (tc t g h))
    (fun g h k => tv f g h k (te t g) (tc t g h) (tv t g h k)).

Section PiRR_laws.
  Context {G : Ctx} {A : TyR G} {B : TyR (extR G A)}.

  (** Stability under substitution. *)
  Lemma PiRR_sub {D} (s : Sub D G) : subR (PiRR A B) s = PiRR (subR A s) (subR B (liftR s)).
  Proof. reflexivity. Qed.

  Lemma lamRR_sub {D} (s : Sub D G) (b : TmR (extR G A) B) :
    subtR (lamRR b) s = lamRR (subtR b (liftR s)).
  Proof. reflexivity. Qed.

  (** beta *)
  Lemma PiRR_beta (b : TmR (extR G A) B) (t : TmR G A) :
    appRR (lamRR b) t = subtR b (consR (idS G) t).
  Proof. reflexivity. Qed.

  (** eta *)
  Lemma PiRR_eta (f : TmR G (PiRR A B)) :
    f = lamRR (B := B) (@appRR _ (subR A (pR A)) (subR B (liftR (pR A))) (subtR f (pR A)) (qR A)).
  Proof. reflexivity. Qed.
End PiRR_laws.

(** ** Ghost domain, relevant codomain *)

(** The ghost argument is not in the erased context (see [extG]), so the
    erased function does not take it. *)
Definition PiGR {G} (A : TyG G) (B : TyR (extG G A)) : TyR G :=
  @Build_TyR G
    (fun g => E B g)
    (fun g => E0 B g)
    (fun g f => forall c : gC A g, C B g f)
    (fun g f c => C0 B g f)
    (fun g h f k => forall c, gV A g h c -> V B g (pair h c) f (k c)).

Definition lamGR {G} {A : TyG G} {B : TyR (extG G A)} (b : TmR (extG G A) B)
  : TmR G (PiGR A B) :=
  @Build_TmR G (PiGR A B)
    (fun g => te b g)
    (fun g h c => tc b g (pair h c))
    (fun g h k c v => tv b g (pair h c) (sconj k v)).

Definition appGR {G} {A : TyG G} {B : TyR (extG G A)} (f : TmR G (PiGR A B)) (t : TmG G A)
  : TmR G (subR B (consG (idS G) t)) :=
  @Build_TmR G (subR B (consG (idS G) t))
    (fun g => te f g)
    (fun g h => tc f g h (uc t g h))
    (fun g h k => tv f g h k (uc t g h) (uv t g h k)).

Section PiGR_laws.
  Context {G : Ctx} {A : TyG G} {B : TyR (extG G A)}.

  Lemma PiGR_sub {D} (s : Sub D G) : subR (PiGR A B) s = PiGR (subG A s) (subR B (liftG s)).
  Proof. reflexivity. Qed.

  Lemma PiGR_beta (b : TmR (extG G A) B) (t : TmG G A) :
    appGR (lamGR b) t = subtR b (consG (idS G) t).
  Proof. reflexivity. Qed.

  Lemma PiGR_eta (f : TmR G (PiGR A B)) :
    f = lamGR (B := B) (@appGR _ (subG A (pG A)) (subR B (liftG (pG A))) (subtR f (pG A)) (qG A)).
  Proof. reflexivity. Qed.
End PiGR_laws.
