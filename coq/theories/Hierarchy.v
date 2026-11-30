(** * The universe hierarchy.

    Codes [𝕋ᵢ : 𝕋ᵢ₊₁] and [𝔾ᵢ : 𝕋ᵢ₊₁], and cumulativity [𝕋ᵢ ⊆ 𝕋ⱼ],
    [𝔾ᵢ ⊆ 𝔾ⱼ] for [i ≤ j]. Cumulativity is the identity on components:
    it relies on the code records being cumulative inductive types. *)

From IGTT Require Import Prelude Base Universes.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section Hierarchy.
  Universes i i' j j'.
  Constraint i < j, i' < j, i < j', i' < j'.

  Context {G : Ctx}.

  (** [𝕋ᵢ : 𝕋ⱼ] for [i < j]. *)
  Definition codeUT : TmR G (UT@{j j' _ _ _ _} G) :=
    @Build_TmR G (UT@{j j' _ _ _ _} G)
      (fun _ => {| tcE := TCode@{i i'}; tce0 := errT@{i i'};
                   tcC := Pred@{i i' _}; tcc0 := fun _ _ _ => sTrue |})
      (fun _ _ _ _ => sTrue) (fun _ _ _ => sI).

  Lemma El_codeUT : ElT codeUT = UT@{i i' _ _ _ _} G.
  Proof. reflexivity. Qed.

  (** [𝔾ᵢ : 𝕋ⱼ] for [i < j]. *)
  Definition codeUGj : TmR G (UT@{j j' _ _ _ _} G) :=
    @Build_TmR G (UT@{j j' _ _ _ _} G)
      (fun _ => {| tcE := GCode@{i}; tce0 := errG@{i};
                   tcC := PredG@{i _}; tcc0 := fun _ _ => sTrue |})
      (fun _ _ _ _ => sTrue) (fun _ _ _ => sI).

  Lemma El_codeUGj : ElT codeUGj = UG@{i _ _ _ _} G.
  Proof. reflexivity. Qed.
End Hierarchy.

Section Cumulativity.
  Universes i i' j j'.
  Constraint i <= j, i' <= j'.

  Context {G : Ctx}.

  (** [Type-Cumul]: the same components, at a higher level. *)
  Definition liftT (A : TmR G (UT@{i i' _ _ _ _} G)) : TmR G (UT@{j j' _ _ _ _} G) :=
    @Build_TmR G (UT@{j j' _ _ _ _} G) (fun g => te A g) (fun g h => tc A g h) (fun _ _ _ => sI).

  Lemma El_liftT (A : TmR G (UT@{i i' _ _ _ _} G)) : ElT (liftT A) = ElT A.
  Proof. reflexivity. Qed.

  (** [Ghost-Cumul]. *)
  Definition liftG (A : TmR G (UG@{i _ _ _ _} G)) : TmR G (UG@{j _ _ _ _} G) :=
    @Build_TmR G (UG@{j _ _ _ _} G) (fun g => te A g) (fun g h => tc A g h) (fun _ _ _ => sI).

  Lemma El_liftG (A : TmR G (UG@{i _ _ _ _} G)) : ElG (liftG A) = ElG A.
  Proof. reflexivity. Qed.
End Cumulativity.
