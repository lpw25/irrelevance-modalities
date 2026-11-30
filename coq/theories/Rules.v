(** * The non-standard rules of IGTT that are not tied to a type former. *)

From IGTT Require Import Prelude Base Pi Universes Forall.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** [Eq-Contracted]

    If two terms agree under [¶_c], they are equal. In the model, equality
    under [¶_c] is equality of the erased and contracted components, and
    the validity components inhabit strict propositions. *)

Definition rebuildR {G} {A : TyR G} (k : TmRC (toC G) (toRC A))
  (v : forall g h (x : cv G g h), V A g h (ke k g) (kc k g h)) : TmR G A :=
  @Build_TmR G A (ke k) (kc k) v.

Lemma eq_contracted_R {G} {A : TyR G} (t u : TmR G A) : tmRC t = tmRC u -> t = u.
Proof.
  intros H.
  exact (match H in _ = k return forall v, rebuildR (tmRC t) (tv t) = rebuildR k v
         with eq_refl => fun v => eq_refl end (tv u)).
Qed.

Definition rebuildG {G} {A : TyG G} (k : TmGC (toC G) (toGC A))
  (v : forall g h (x : cv G g h), gV A g h (kuc k g h)) : TmG G A :=
  @Build_TmG G A (kuc k) v.

Lemma eq_contracted_G {G} {A : TyG G} (t u : TmG G A) : tmGC t = tmGC u -> t = u.
Proof.
  intros H.
  exact (match H in _ = k return forall v, rebuildG (tmGC t) (uv t) = rebuildG k v
         with eq_refl => fun v => eq_refl end (uv u)).
Qed.

(** ** [Prop-Irr]

    Proofs of propositions only have a validity component. That component
    is strict, so any two proofs are equal, under any restriction. *)

(** [TmP G A] is itself a strict proposition, so [t] and [u] are
    convertible. Equality on [SProp] cannot be stated with [=], so we
    witness the conversion by transporting along it. *)
Definition prop_irr {G} {A : TyP G} (P : TmP G A -> Type) (t u : TmP G A) : P t -> P u :=
  fun x => x.

(** [Ghost-Irr] holds for the same structural reason. A ghost term has no
    erased component at all, so in phase e (which only keeps erased
    components) any two ghost terms have the same, empty, interpretation.
    There is nothing to state in Coq. *)

(** ** The open modality for [P_contract]

    [○_c A] is formed from a type that only exists under [¶_c]. It keeps
    the erased and contracted layers and has trivial validity. *)

Definition OpenC {G} (A : TyRC (toC G)) : TyR G :=
  @Build_TyR G (kE A) (kE0 A) (kC A) (kC0 A) (fun _ _ _ _ => sTrue).

Definition boxC {G} {A : TyRC (toC G)} (a : TmRC (toC G) A) : TmR G (OpenC A) :=
  @Build_TmR G (OpenC A) (ke a) (kc a) (fun _ _ _ => sI).

(** Elimination needs [¶_c], i.e. it lands in phase c. *)
Definition unboxC {G} {A : TyRC (toC G)} (t : TmR G (OpenC A)) : TmRC (toC G) A :=
  tmRC t.

Lemma openC_beta {G} {A : TyRC (toC G)} (a : TmRC (toC G) A) : unboxC (boxC a) = a.
Proof. reflexivity. Qed.

Lemma openC_eta {G} {A : TyRC (toC G)} (t : TmR G (OpenC A)) : boxC (unboxC t) = t.
Proof. reflexivity. Qed.

(** Under [¶_c], [○_c A] and [A] are the same type. *)
Lemma openC_restrict {G} (A : TyR G) : toRC (OpenC (toRC A)) = toRC A.
Proof. reflexivity. Qed.
