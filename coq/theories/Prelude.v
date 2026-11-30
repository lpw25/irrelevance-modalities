(** * Prelude: the fragment of MLTT + SProp used as the target of the model. *)

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** Strict propositions. *)
Inductive sTrue : SProp := sI.
Inductive sFalse : SProp := .

Definition sFalse_elim {A : Type} (f : sFalse) : A := match f with end.
Definition sFalse_elimS {P : SProp} (f : sFalse) : P := match f with end.

Record sAnd (P Q : SProp) : SProp := sconj { sfst : P; ssnd : Q }.
Arguments sconj {P Q}.
Arguments sfst {P Q}.
Arguments ssnd {P Q}.

(** Truncation of a type into [SProp]. *)
Inductive Squash (A : Type) : SProp := squash : A -> Squash A.
Arguments squash {A}.

(** Strict existential, used for the contracted closed modality. *)
Inductive sEx (A : Type) (P : A -> SProp) : SProp := sex : forall a, P a -> sEx A P.

(** Sigma types with definitional eta. *)
Record Sg (A : Type) (B : A -> Type) : Type := pair { fst : A; snd : B fst }.
Arguments pair {A B}.
Arguments fst {A B}.
Arguments snd {A B}.

(** Proof-relevant identity type. *)
Inductive Id {A : Type} (a : A) : A -> Type := refl : Id a a.
Arguments refl {A a}.

Definition transport {A : Type} (P : A -> Type) {a b : A} (q : Id a b) (u : P a) : P b :=
  match q with refl => u end.

(** The erased identity type: identity plus an error point. *)
Inductive EId {A : Type} (a b : A) : Type :=
| idval : Id a b -> EId a b
| iderr : EId a b.
Arguments idval {A a b}.
Arguments iderr {A a b}.

(** A point with an error point: the erased identity type on a type with
    no erased data. *)
Inductive Pt : Type := pt_ok | pt_err.
