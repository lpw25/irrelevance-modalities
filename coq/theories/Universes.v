(** * Universes and decoding.

    A code is interpreted by:
    - an erased code (its [te] component), which determines the carrier and
      the contracted family of the decoded type;
    - a validity predicate (its [tc] component), which determines validity.

    Decoding ([ElT], [ElG], [ElP]) reads only the erased code in the
    erased and contracted layers. This is the paper's "Types are erased"
    lemma, and it gives [Decode-Erased] and [Decode-Eq-Erased]. *)

From IGTT Require Import Prelude Base Pi.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Erased codes *)

(** Erased code of a relevant type: a pointed carrier and a
    fibrewise-pointed contracted family. *)
Record TCode : Type := {
  tcE  : Type;
  tce0 : tcE;
  tcC  : tcE -> Type;
  tcc0 : forall x, tcC x
}.

(** Erased code of a ghost type: a pointed type of contracted values. *)
Record GCode : Type := { gcC : Type; gcc0 : gcC }.

(** Validity predicates: the contracted component of a code. *)
Definition Pred (a : TCode) : Type := forall x : tcE a, tcC a x -> SProp.
Definition PredG (a : GCode) : Type := gcC a -> SProp.

Definition errT@{i j} : TCode@{i j} := {| tcE := unit; tce0 := tt; tcC := fun _ => unit; tcc0 := fun _ => tt |}.
Definition errG@{i} : GCode@{i} := {| gcC := unit; gcc0 := tt |}.

(** ** The universes as types *)

Definition UT@{i j +} (G : Ctx) : TyR G :=
  @Build_TyR G (fun _ => TCode@{i j}) (fun _ => errT@{i j})
    (fun _ a => Pred a) (fun _ a => fun _ _ => sTrue) (fun _ _ _ _ => sTrue).

Definition UG@{i +} (G : Ctx) : TyR G :=
  @Build_TyR G (fun _ => GCode@{i}) (fun _ => errG@{i})
    (fun _ a => PredG a) (fun _ a => fun _ => sTrue) (fun _ _ _ _ => sTrue).

(** The universe of propositions is a ghost type. Its contracted values
    are the propositions themselves. *)
Definition UP (G : Ctx) : TyG G :=
  @Build_TyG G (fun _ => SProp) (fun _ => sTrue) (fun _ _ _ => sTrue).

(** ** Decoding *)

Definition ElT {G} (A : TmR G (UT G)) : TyR G :=
  @Build_TyR G
    (fun g => tcE (te A g))
    (fun g => tce0 (te A g))
    (fun g x => tcC (te A g) x)
    (fun g x => tcc0 (te A g) x)
    (fun g h x c => tc A g h x c).

Definition ElG {G} (A : TmR G (UG G)) : TyG G :=
  @Build_TyG G (fun g => gcC (te A g)) (fun g => gcc0 (te A g)) (fun g h c => tc A g h c).

Definition ElP {G} (A : TmG G (UP G)) : TyP G :=
  @Build_TyP G (fun g h => uc A g h).

Section Stability.
  Context {D G : Ctx} (s : Sub D G).

  Lemma UT_sub : subR (UT G) s = UT D. Proof. reflexivity. Qed.
  Lemma UG_sub : subR (UG G) s = UG D. Proof. reflexivity. Qed.
  Lemma UP_sub : subG (UP G) s = UP D. Proof. reflexivity. Qed.
  Lemma ElT_sub (A : TmR G (UT G)) : subR (ElT A) s = ElT (subtR A s). Proof. reflexivity. Qed.
  Lemma ElG_sub (A : TmR G (UG G)) : subG (ElG A) s = ElG (subtR A s). Proof. reflexivity. Qed.
  Lemma ElP_sub (A : TmG G (UP G)) : subP (ElP A) s = ElP (subtG A s). Proof. reflexivity. Qed.
End Stability.

(** ** Types are erased *)

(** In phase c, decoding needs only an erased code. Such a code can come
    from a term typed under [P_erase]; this is [Decode-Erased]. *)
Definition ElTC (G : CtxC) (a : kce G -> TCode) : TyRC G :=
  @Build_TyRC G (fun g => tcE (a g)) (fun g => tce0 (a g))
    (fun g x => tcC (a g) x) (fun g x => tcc0 (a g) x).

Definition ElGC (G : CtxC) (a : kce G -> GCode) : TyGC G :=
  @Build_TyGC G (fun g => gcC (a g)) (fun g => gcc0 (a g)).

Lemma types_erased_T {G} (A : TmR G (UT G)) : toRC (ElT A) = ElTC (toC G) (te A).
Proof. reflexivity. Qed.

Lemma types_erased_G {G} (A : TmR G (UG G)) : toGC (ElG A) = ElGC (toC G) (te A).
Proof. reflexivity. Qed.

(** [Decode-Eq-Erased]: codes with equal erased parts decode to equal types
    in phase c, whatever their validity predicates. *)
Lemma decode_eq_erased_T {G} (A B : TmR G (UT G)) :
  te A = te B -> toRC (ElT A) = toRC (ElT B).
Proof. intros H. change (ElTC (toC G) (te A) = ElTC (toC G) (te B)). now rewrite H. Qed.

Lemma decode_eq_erased_G {G} (A B : TmR G (UG G)) :
  te A = te B -> toGC (ElG A) = toGC (ElG B).
Proof. intros H. change (ElGC (toC G) (te A) = ElGC (toC G) (te B)). now rewrite H. Qed.

(** ** Codes for type formers *)

Definition piT {G} (A : TmR G (UT G)) (B : TmR (extR G (ElT A)) (UT _)) : TmR G (UT G) :=
  @Build_TmR G (UT G)
    (fun g => {|
       tcE  := forall a : tcE (te A g), tcE (te B (pair g a));
       tce0 := fun a => tce0 (te B (pair g a));
       tcC  := fun f => forall a (c : tcC (te A g) a), tcC (te B (pair g a)) (f a);
       tcc0 := fun f a c => tcc0 (te B (pair g a)) (f a) |})
    (fun g h f k => forall a c, tc A g h a c -> tc B (pair g a) (pair h c) (f a) (k a c))
    (fun _ _ _ => sI).

Lemma El_piT {G} (A : TmR G (UT G)) (B : TmR (extR G (ElT A)) (UT _)) :
  ElT (piT A B) = PiRR (ElT A) (ElT B).
Proof. reflexivity. Qed.

Definition piGT {G} (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UT _)) : TmR G (UT G) :=
  @Build_TmR G (UT G)
    (fun g => {|
       tcE  := tcE (te B g);
       tce0 := tce0 (te B g);
       tcC  := fun f => forall c : gcC (te A g), tcC (te B g) f;
       tcc0 := fun f c => tcc0 (te B g) f |})
    (fun g h f k => forall c, tc A g h c -> tc B g (pair h c) f (k c))
    (fun _ _ _ => sI).

Lemma El_piGT {G} (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UT _)) :
  ElT (piGT A B) = PiGR (ElG A) (ElT B).
Proof. reflexivity. Qed.

(** Universe codes: [𝔾 : 𝕋] and [ℙ : 𝔾]. *)

Definition codeUG {G} : TmR G (UT G) :=
  @Build_TmR G (UT G)
    (fun _ => {| tcE := GCode; tce0 := errG; tcC := PredG; tcc0 := fun _ _ => sTrue |})
    (fun _ _ _ _ => sTrue) (fun _ _ _ => sI).

Lemma El_codeUG {G} : ElT (@codeUG G) = UG G.
Proof. reflexivity. Qed.

Definition codeUP {G} : TmR G (UG G) :=
  @Build_TmR G (UG G)
    (fun _ => {| gcC := SProp; gcc0 := sTrue |})
    (fun _ _ _ => sTrue) (fun _ _ _ => sI).

Lemma El_codeUP {G} : ElG (@codeUP G) = UP G.
Proof. reflexivity. Qed.

(** ** Propositions: [𝟏] and [𝟎] *)

Definition one {G} : TmG G (UP G) := @Build_TmG G (UP G) (fun _ _ => sTrue) (fun _ _ _ => sI).
Definition zero {G} : TmG G (UP G) := @Build_TmG G (UP G) (fun _ _ => sFalse) (fun _ _ _ => sI).

Definition star {G} : TmP G (ElP (@one G)) := @Build_TmP G (ElP (@one G)) (fun _ _ _ => sI).

(** The empty context. *)
Definition Empty : Ctx := {| ce := unit; cc := fun _ => unit; cv := fun _ _ => sTrue |}.

(** Under [P_contract] the *types* [𝟏] and [𝟎] agree, since a
    propositional type has no erased or contracted layer at all, but their
    *codes* do not. *)
Lemma prop_codes_distinct_in_c : tmGC (@one Empty) <> tmGC (@zero Empty).
Proof.
  intros H.
  assert (H' : sTrue = sFalse) by exact (f_equal (fun t : TmGC (toC Empty) (toGC (UP Empty)) => kuc t tt tt) H).
  exact (sFalse_elim (match H' in _ = P return P with eq_refl => sI end)).
Qed.

(** Consistency, in miniature: a closed proof of [𝟎] would prove [sFalse]. *)
Lemma no_closed_zero : TmP Empty (ElP (@zero Empty)) -> False.
Proof. intros t. exact (sFalse_elim (pv t tt tt sI)). Qed.
