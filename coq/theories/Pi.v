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

(** ** Propositional domain

    A proof has neither an erased nor a contracted component, so neither
    layer of a function out of a proposition takes an argument. Only
    validity does: the function is valid if its body is valid whenever the
    argument is. The error-point behaviour of the paper's model shows up
    here as the fact that the body is used even when the domain is empty. *)

Definition PiPR {G} (P : TyP G) (B : TyR (extP G P)) : TyR G :=
  @Build_TyR G (fun g => E B g) (fun g => E0 B g) (fun g f => C B g f) (fun g f => C0 B g f)
    (fun g h f k => pV P g h -> V B g h f k).

Definition lamPR {G} {P : TyP G} {B : TyR (extP G P)} (b : TmR (extP G P) B) : TmR G (PiPR P B) :=
  @Build_TmR G (PiPR P B) (fun g => te b g) (fun g h => tc b g h)
    (fun g h k v => tv b g h (sconj k v)).

Definition appPR {G} {P : TyP G} {B : TyR (extP G P)} (f : TmR G (PiPR P B)) (t : TmP G P)
  : TmR G (subR B (consP (idS G) t)) :=
  @Build_TmR G (subR B (consP (idS G) t)) (fun g => te f g) (fun g h => tc f g h)
    (fun g h k => tv f g h k (pv t g h k)).

Definition PiPG {G} (P : TyP G) (B : TyG (extP G P)) : TyG G :=
  @Build_TyG G (fun g => gC B g) (fun g => gC0 B g) (fun g h f => pV P g h -> gV B g h f).

Definition lamPG {G} {P : TyP G} {B : TyG (extP G P)} (b : TmG (extP G P) B) : TmG G (PiPG P B) :=
  @Build_TmG G (PiPG P B) (fun g h => uc b g h) (fun g h k v => uv b g h (sconj k v)).

Definition appPG {G} {P : TyP G} {B : TyG (extP G P)} (f : TmG G (PiPG P B)) (t : TmP G P)
  : TmG G (subG B (consP (idS G) t)) :=
  @Build_TmG G (subG B (consP (idS G) t)) (fun g h => uc f g h) (fun g h k => uv f g h k (pv t g h k)).

Section PiP_laws.
  Context {G : Ctx} {P : TyP G}.

  Lemma PiPR_beta {B : TyR (extP G P)} (b : TmR (extP G P) B) (t : TmP G P) :
    appPR (lamPR b) t = subtR b (consP (idS G) t).
  Proof. reflexivity. Qed.

  Lemma PiPR_eta {B : TyR (extP G P)} (f : TmR G (PiPR P B)) :
    f = lamPR (B := B) (@appPR _ (subP P (pP P)) (subR B (consP (compS (pP P) (pP (subP P (pP P)))) (qP _)))
                          (subtR f (pP P)) (qP P)).
  Proof. reflexivity. Qed.

  Lemma PiPG_beta {B : TyG (extP G P)} (b : TmG (extP G P) B) (t : TmP G P) :
    appPG (lamPG b) t = subtG b (consP (idS G) t).
  Proof. reflexivity. Qed.
End PiP_laws.

(** ** Ghost and propositional codomains

    A function into a ghost type is ghost, and a function into a
    proposition is a proposition. The domain contributes its components in
    each layer as arguments: a relevant domain in both layers below
    validity, a ghost domain only in the contracted layer, a propositional
    domain in neither. *)

Definition PiRG {G} (A : TyR G) (B : TyG (extR G A)) : TyG G :=
  @Build_TyG G
    (fun g => forall a (c : C A g a), gC B (pair g a))
    (fun g a c => gC0 B (pair g a))
    (fun g h f => forall a c, V A g h a c -> gV B (pair g a) (pair h c) (f a c)).

Definition lamRG {G} {A : TyR G} {B : TyG (extR G A)} (b : TmG (extR G A) B) : TmG G (PiRG A B) :=
  @Build_TmG G (PiRG A B)
    (fun g h a c => uc b (pair g a) (pair h c))
    (fun g h k a c v => uv b (pair g a) (pair h c) (sconj k v)).

Definition appRG {G} {A : TyR G} {B : TyG (extR G A)} (f : TmG G (PiRG A B)) (t : TmR G A)
  : TmG G (subG B (consR (idS G) t)) :=
  @Build_TmG G (subG B (consR (idS G) t))
    (fun g h => uc f g h (te t g) (tc t g h))
    (fun g h k => uv f g h k (te t g) (tc t g h) (tv t g h k)).

Definition PiRP {G} (A : TyR G) (B : TyP (extR G A)) : TyP G :=
  @Build_TyP G (fun g h => forall a c, V A g h a c -> pV B (pair g a) (pair h c)).

Definition lamRP {G} {A : TyR G} {B : TyP (extR G A)} (b : TmP (extR G A) B) : TmP G (PiRP A B) :=
  @Build_TmP G (PiRP A B) (fun g h k a c v => pv b (pair g a) (pair h c) (sconj k v)).

Definition appRP {G} {A : TyR G} {B : TyP (extR G A)} (f : TmP G (PiRP A B)) (t : TmR G A)
  : TmP G (subP B (consR (idS G) t)) :=
  @Build_TmP G (subP B (consR (idS G) t)) (fun g h k => pv f g h k (te t g) (tc t g h) (tv t g h k)).

Definition PiGG {G} (A : TyG G) (B : TyG (extG G A)) : TyG G :=
  @Build_TyG G
    (fun g => forall c : gC A g, gC B g)
    (fun g c => gC0 B g)
    (fun g h f => forall c, gV A g h c -> gV B g (pair h c) (f c)).

Definition lamGG {G} {A : TyG G} {B : TyG (extG G A)} (b : TmG (extG G A) B) : TmG G (PiGG A B) :=
  @Build_TmG G (PiGG A B)
    (fun g h c => uc b g (pair h c))
    (fun g h k c v => uv b g (pair h c) (sconj k v)).

Definition appGG {G} {A : TyG G} {B : TyG (extG G A)} (f : TmG G (PiGG A B)) (t : TmG G A)
  : TmG G (subG B (consG (idS G) t)) :=
  @Build_TmG G (subG B (consG (idS G) t))
    (fun g h => uc f g h (uc t g h))
    (fun g h k => uv f g h k (uc t g h) (uv t g h k)).

Definition PiGP {G} (A : TyG G) (B : TyP (extG G A)) : TyP G :=
  @Build_TyP G (fun g h => forall c, gV A g h c -> pV B g (pair h c)).

Definition lamGP {G} {A : TyG G} {B : TyP (extG G A)} (b : TmP (extG G A) B) : TmP G (PiGP A B) :=
  @Build_TmP G (PiGP A B) (fun g h k c v => pv b g (pair h c) (sconj k v)).

Definition appGP {G} {A : TyG G} {B : TyP (extG G A)} (f : TmP G (PiGP A B)) (t : TmG G A)
  : TmP G (subP B (consG (idS G) t)) :=
  @Build_TmP G (subP B (consG (idS G) t)) (fun g h k => pv f g h k (uc t g h) (uv t g h k)).

Definition PiPP {G} (A : TyP G) (B : TyP (extP G A)) : TyP G :=
  @Build_TyP G (fun g h => pV A g h -> pV B g h).

Definition lamPP {G} {A : TyP G} {B : TyP (extP G A)} (b : TmP (extP G A) B) : TmP G (PiPP A B) :=
  @Build_TmP G (PiPP A B) (fun g h k v => pv b g h (sconj k v)).

Definition appPP {G} {A : TyP G} {B : TyP (extP G A)} (f : TmP G (PiPP A B)) (t : TmP G A)
  : TmP G (subP B (consP (idS G) t)) :=
  @Build_TmP G (subP B (consP (idS G) t)) (fun g h k => pv f g h k (pv t g h k)).

(** beta and eta for the ghost codomains. For propositional codomains both
    sides inhabit a strict proposition, so there is nothing to check. *)
Section PiG_laws.
  Context {G : Ctx}.

  Lemma PiRG_beta {A : TyR G} {B : TyG (extR G A)} (b : TmG (extR G A) B) (t : TmR G A) :
    appRG (lamRG b) t = subtG b (consR (idS G) t).
  Proof. reflexivity. Qed.

  Lemma PiRG_eta {A : TyR G} {B : TyG (extR G A)} (f : TmG G (PiRG A B)) :
    f = lamRG (B := B) (@appRG _ (subR A (pR A)) (subG B (liftR (pR A))) (subtG f (pR A)) (qR A)).
  Proof. reflexivity. Qed.

  Lemma PiGG_beta {A : TyG G} {B : TyG (extG G A)} (b : TmG (extG G A) B) (t : TmG G A) :
    appGG (lamGG b) t = subtG b (consG (idS G) t).
  Proof. reflexivity. Qed.

  Lemma PiGG_eta {A : TyG G} {B : TyG (extG G A)} (f : TmG G (PiGG A B)) :
    f = lamGG (B := B) (@appGG _ (subG A (pG A)) (subG B (liftG (pG A))) (subtG f (pG A)) (qG A)).
  Proof. reflexivity. Qed.

  Lemma PiRG_sub {D} {A : TyR G} {B : TyG (extR G A)} (s : Sub D G) :
    subG (PiRG A B) s = PiRG (subR A s) (subG B (liftR s)).
  Proof. reflexivity. Qed.

  Lemma PiGG_sub {D} {A : TyG G} {B : TyG (extG G A)} (s : Sub D G) :
    subG (PiGG A B) s = PiGG (subG A s) (subG B (liftG s)).
  Proof. reflexivity. Qed.

  Lemma PiRP_sub {D} {A : TyR G} {B : TyP (extR G A)} (s : Sub D G) :
    subP (PiRP A B) s = PiRP (subR A s) (subP B (liftR s)).
  Proof. reflexivity. Qed.
End PiG_laws.
