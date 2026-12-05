(** * Base: contexts, types, terms and substitutions of the shallow model.

    This is a shallow embedding of the model of the paper's model section:
    every SepTT context, type and term is interpreted by Coq data, layer by
    layer.

    - layer e (erased): visible under [P_erase];
    - layer c (contracted): visible under [P_contract];
    - layer v (valid): visible without restriction; it is a strict
      proposition, so it never contributes to equality.

    The interpretation is directed by sorts. A relevant variable contributes
    to all three layers. A ghost variable has no erased component. A
    propositional variable has only a validity component. This is why ghost
    and propositional data never need eta for the unit type.

    The invariant of the paper's "Types are erased" lemma is built into the
    definitions: the carrier and the contracted family of every type depend
    only on the erased part of the context ([ce G]), never on the contracted
    part ([cc G]). *)

From IGTT Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Contexts *)

(** A context in phase v. *)
Record Ctx : Type := {
  ce : Type;                               (* erased variables *)
  cc : ce -> Type;                         (* contracted variables *)
  cv : forall g, cc g -> SProp             (* validity of the variables *)
}.

(** A context in phase c: the validity layer is gone. *)
Record CtxC : Type := { kce : Type; kcc : kce -> Type }.

Definition toC (G : Ctx) : CtxC := {| kce := ce G; kcc := cc G |}.

(** ** Types, one notion per sort *)

(** Relevant types: a pointed erased carrier, a fibrewise-pointed contracted
    family over it, and a validity predicate. *)
Record TyR (G : Ctx) : Type := {
  E  : ce G -> Type;
  E0 : forall g, E g;
  C  : forall g, E g -> Type;
  C0 : forall g x, C g x;
  V  : forall g (h : cc G g) (x : E g), C g x -> SProp
}.
Arguments E {G}. Arguments E0 {G}. Arguments C {G}. Arguments C0 {G}. Arguments V {G}.

(** Ghost types: no erased carrier. A pointed contracted type and a
    validity predicate. *)
Record TyG (G : Ctx) : Type := {
  gC  : ce G -> Type;
  gC0 : forall g, gC g;
  gV  : forall g (h : cc G g), gC g -> SProp
}.
Arguments gC {G}. Arguments gC0 {G}. Arguments gV {G}.

(** Propositions: only validity. *)
Record TyP (G : Ctx) : Type := { pV : forall g (h : cc G g), SProp }.
Arguments pV {G}.

(** The same notions in phase c. *)
Record TyRC (G : CtxC) : Type := {
  kE  : kce G -> Type;
  kE0 : forall g, kE g;
  kC  : forall g, kE g -> Type;
  kC0 : forall g x, kC g x
}.
Arguments kE {G}. Arguments kE0 {G}. Arguments kC {G}. Arguments kC0 {G}.

Record TyGC (G : CtxC) : Type := { kgC : kce G -> Type; kgC0 : forall g, kgC g }.
Arguments kgC {G}. Arguments kgC0 {G}.

Definition toRC {G} (A : TyR G) : TyRC (toC G) :=
  @Build_TyRC (toC G) (E A) (E0 A) (C A) (C0 A).
Definition toGC {G} (A : TyG G) : TyGC (toC G) :=
  @Build_TyGC (toC G) (gC A) (gC0 A).

(** ** Terms *)

Record TmR (G : Ctx) (A : TyR G) : Type := {
  te : forall g, E A g;
  tc : forall g (h : cc G g), C A g (te g);
  tv : forall g h (k : cv G g h), V A g h (te g) (tc g h)
}.
Arguments te {G A}. Arguments tc {G A}. Arguments tv {G A}.

Record TmG (G : Ctx) (A : TyG G) : Type := {
  uc : forall g (h : cc G g), gC A g;
  uv : forall g h (k : cv G g h), gV A g h (uc g h)
}.
Arguments uc {G A}. Arguments uv {G A}.

Record TmP (G : Ctx) (A : TyP G) : SProp := {
  pv : forall g h (k : cv G g h), pV A g h
}.
Arguments pv {G A}.

(** A second name for [pv], usable where [pv] is shadowed. *)
Definition TmP_proj {G} {A : TyP G} (t : TmP G A) := pv t.

(** Terms in phase c. *)
Record TmRC (G : CtxC) (A : TyRC G) : Type := {
  ke : forall g, kE A g;
  kc : forall g (h : kcc G g), kC A g (ke g)
}.
Arguments ke {G A}. Arguments kc {G A}.

Record TmGC (G : CtxC) (A : TyGC G) : Type := {
  kuc : forall g (h : kcc G g), kgC A g
}.
Arguments kuc {G A}.

Definition tmRC {G} {A : TyR G} (t : TmR G A) : TmRC (toC G) (toRC A) :=
  @Build_TmRC (toC G) (toRC A) (te t) (tc t).
Definition tmGC {G} {A : TyG G} (t : TmG G A) : TmGC (toC G) (toGC A) :=
  @Build_TmGC (toC G) (toGC A) (uc t).

(** ** Context extension, one per sort *)

Definition extR (G : Ctx) (A : TyR G) : Ctx := {|
  ce := Sg (ce G) (E A);
  cc := fun p => Sg (cc G (fst p)) (fun _ => C A (fst p) (snd p));
  cv := fun p q => sAnd (cv G (fst p) (fst q)) (V A (fst p) (fst q) (snd p) (snd q))
|}.

Definition extG (G : Ctx) (A : TyG G) : Ctx := {|
  ce := ce G;
  cc := fun g => Sg (cc G g) (fun _ => gC A g);
  cv := fun g q => sAnd (cv G g (fst q)) (gV A g (fst q) (snd q))
|}.

Definition extP (G : Ctx) (A : TyP G) : Ctx := {|
  ce := ce G;
  cc := cc G;
  cv := fun g h => sAnd (cv G g h) (pV A g h)
|}.

(** ** Substitutions *)

Record Sub (D G : Ctx) : Type := {
  se : ce D -> ce G;
  sc : forall d, cc D d -> cc G (se d);
  sv : forall d h, cv D d h -> cv G (se d) (sc d h)
}.
Arguments se {D G}. Arguments sc {D G}. Arguments sv {D G}.

Definition idS (G : Ctx) : Sub G G :=
  @Build_Sub G G (fun g => g) (fun g h => h) (fun g h k => k).

Definition compS {D G H : Ctx} (s : Sub G H) (t : Sub D G) : Sub D H :=
  @Build_Sub D H
    (fun d => se s (se t d))
    (fun d h => sc s (se t d) (sc t d h))
    (fun d h k => sv s (se t d) (sc t d h) (sv t d h k)).

Definition subR {D G} (A : TyR G) (s : Sub D G) : TyR D := {|
  E  := fun d => E A (se s d);
  E0 := fun d => E0 A (se s d);
  C  := fun d x => C A (se s d) x;
  C0 := fun d x => C0 A (se s d) x;
  V  := fun d h x c => V A (se s d) (sc s d h) x c
|}.

Definition subG {D G} (A : TyG G) (s : Sub D G) : TyG D := {|
  gC  := fun d => gC A (se s d);
  gC0 := fun d => gC0 A (se s d);
  gV  := fun d h c => gV A (se s d) (sc s d h) c
|}.

Definition subP {D G} (A : TyP G) (s : Sub D G) : TyP D :=
  {| pV := fun d h => pV A (se s d) (sc s d h) |}.

Definition subtR {D G} {A : TyR G} (t : TmR G A) (s : Sub D G) : TmR D (subR A s) :=
  @Build_TmR D (subR A s)
    (fun d => te t (se s d))
    (fun d h => tc t (se s d) (sc s d h))
    (fun d h k => tv t (se s d) (sc s d h) (sv s d h k)).

Definition subtG {D G} {A : TyG G} (t : TmG G A) (s : Sub D G) : TmG D (subG A s) :=
  @Build_TmG D (subG A s)
    (fun d h => uc t (se s d) (sc s d h))
    (fun d h k => uv t (se s d) (sc s d h) (sv s d h k)).

(** Projections and variables. *)

Definition pR {G} (A : TyR G) : Sub (extR G A) G :=
  @Build_Sub (extR G A) G (fun p => fst p) (fun p q => fst q) (fun p q k => sfst k).

Definition qR {G} (A : TyR G) : TmR (extR G A) (subR A (pR A)) :=
  @Build_TmR (extR G A) (subR A (pR A))
    (fun p => snd p) (fun p q => snd q) (fun p q k => ssnd k).

Definition consR {D G} {A : TyR G} (s : Sub D G) (t : TmR D (subR A s)) : Sub D (extR G A) :=
  @Build_Sub D (extR G A)
    (fun d => pair (se s d) (te t d))
    (fun d h => pair (sc s d h) (tc t d h))
    (fun d h k => sconj (sv s d h k) (tv t d h k)).

Definition pG {G} (A : TyG G) : Sub (extG G A) G :=
  @Build_Sub (extG G A) G (fun g => g) (fun g q => fst q) (fun g q k => sfst k).

Definition qG {G} (A : TyG G) : TmG (extG G A) (subG A (pG A)) :=
  @Build_TmG (extG G A) (subG A (pG A)) (fun g q => snd q) (fun g q k => ssnd k).

Definition consG {D G} {A : TyG G} (s : Sub D G) (t : TmG D (subG A s)) : Sub D (extG G A) :=
  @Build_Sub D (extG G A)
    (fun d => se s d)
    (fun d h => pair (sc s d h) (uc t d h))
    (fun d h k => sconj (sv s d h k) (uv t d h k)).

Definition pP {G} (A : TyP G) : Sub (extP G A) G :=
  @Build_Sub (extP G A) G (fun g => g) (fun g h => h) (fun g h k => sfst k).

Definition qP {G} (A : TyP G) : TmP (extP G A) (subP A (pP A)) :=
  @Build_TmP (extP G A) (subP A (pP A)) (fun g h k => ssnd k).

Definition consP {D G} {A : TyP G} (s : Sub D G) (t : TmP D (subP A s)) : Sub D (extP G A) :=
  @Build_Sub D (extP G A) (fun d => se s d) (fun d h => sc s d h)
    (fun d h k => sconj (sv s d h k) (pv t d h k)).

Definition liftR {D G} {A : TyR G} (s : Sub D G) : Sub (extR D (subR A s)) (extR G A) :=
  consR (compS s (pR (subR A s))) (qR (subR A s)).

Definition liftG {D G} {A : TyG G} (s : Sub D G) : Sub (extG D (subG A s)) (extG G A) :=
  consG (compS s (pG (subG A s))) (qG (subG A s)).

(** ** Sanity checks: the substitution laws hold definitionally. *)

Section Laws.
  Context {G : Ctx}.

  Lemma subR_id (A : TyR G) : subR A (idS G) = A.
  Proof. reflexivity. Qed.

  Lemma pR_cons {D} {A : TyR G} (s : Sub D G) (t : TmR D (subR A s)) :
    compS (pR A) (consR s t) = s.
  Proof. reflexivity. Qed.

  Lemma qR_cons {D} {A : TyR G} (s : Sub D G) (t : TmR D (subR A s)) :
    subtR (qR A) (consR s t) = t.
  Proof. reflexivity. Qed.

  Lemma consR_eta (A : TyR G) : consR (pR A) (qR A) = idS (extR G A).
  Proof. reflexivity. Qed.

  Lemma pG_cons {D} {A : TyG G} (s : Sub D G) (t : TmG D (subG A s)) :
    compS (pG A) (consG s t) = s.
  Proof. reflexivity. Qed.

  Lemma qG_cons {D} {A : TyG G} (s : Sub D G) (t : TmG D (subG A s)) :
    subtG (qG A) (consG s t) = t.
  Proof. reflexivity. Qed.

  Lemma consG_eta (A : TyG G) : consG (pG A) (qG A) = idS (extG G A).
  Proof. reflexivity. Qed.

  Lemma pP_cons {D} {A : TyP G} (s : Sub D G) (t : TmP D (subP A s)) :
    compS (pP A) (consP s t) = s.
  Proof. reflexivity. Qed.

  Lemma consP_eta (A : TyP G) : consP (pP A) (qP A) = idS (extP G A).
  Proof. reflexivity. Qed.
End Laws.
