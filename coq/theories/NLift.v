(** * Lifting the recorded sort of type judgements (admissible). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound.

Definition klift (k k' : kind) : Prop :=
  match k, k' with
  | kT i, kT j | kG i, kG j => j = S i
  | _, _ => False
  end.

Theorem lift_mut :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> forall k', klift k k' -> isty G A k') /\
  (forall G t A k, typ G t A k -> True) /\
  (forall G A B k, tyeq G A B k -> forall k', klift k k' -> tyeq G A B k') /\
  (forall G a b A k, tmeq G a b A k -> True).
Proof.
  apply igtt_mut; intros; auto;
    try (destruct k as [i|i|]; destruct k' as [j|j|]; cbn in *; try contradiction; subst).
  all: try (econstructor; eauto; fail).
  all: try (apply decode; first [apply ty_cumulT | apply ty_cumulG]; assumption).
  all: try (apply decode_erased; [assumption | first [apply ty_cumulT | apply ty_cumulG]; assumption]).
  all: try (apply tyeq_decode; first [apply eq_cumulT | apply eq_cumulG]; assumption).
  all: try (apply tyeq_decode_erased; [assumption | first [apply eq_cumulT | apply eq_cumulG]; assumption]).
  all: try (eapply isty_subst; [apply H; cbn; reflexivity | eassumption]).
  all: try (eapply tyeq_subst; [apply H; cbn; reflexivity | eassumption]).
Qed.

Lemma isty_liftG G A i : isty G A (kG i) -> isty G A (kG (S i)).
Proof. intros H; apply (proj1 (proj2 lift_mut) _ _ _ H); reflexivity. Qed.
Lemma isty_liftT G A i : isty G A (kT i) -> isty G A (kT (S i)).
Proof. intros H; apply (proj1 (proj2 lift_mut) _ _ _ H); reflexivity. Qed.
Lemma tyeq_liftG G A B i : tyeq G A B (kG i) -> tyeq G A B (kG (S i)).
Proof. intros H; apply (proj1 (proj2 (proj2 (proj2 lift_mut))) _ _ _ _ H); reflexivity. Qed.
Lemma tyeq_liftT G A B i : tyeq G A B (kT i) -> tyeq G A B (kT (S i)).
Proof. intros H; apply (proj1 (proj2 (proj2 (proj2 lift_mut))) _ _ _ _ H); reflexivity. Qed.

Lemma tyeq_liftG_le G A B i j : i <= j -> tyeq G A B (kG i) -> tyeq G A B (kG j).
Proof. induction 1; auto using tyeq_liftG. Qed.
Lemma typ_liftG_le G t A i j : i <= j -> typ G t A (kG i) -> typ G t A (kG j).
Proof. induction 1; auto using ty_liftG. Qed.
Lemma tmeq_liftG_le G a b A i j : i <= j -> tmeq G a b A (kG i) -> tmeq G a b A (kG j).
Proof. induction 1; auto using eq_liftG. Qed.

Lemma tyeq_liftT_le G A B i j : i <= j -> tyeq G A B (kT i) -> tyeq G A B (kT j).
Proof. induction 1; auto using tyeq_liftT. Qed.
Lemma typ_liftT_le G t A i j : i <= j -> typ G t A (kT i) -> typ G t A (kT j).
Proof. induction 1; auto using ty_liftT. Qed.
Lemma tmeq_liftT_le G a b A i j : i <= j -> tmeq G a b A (kT i) -> tmeq G a b A (kT j).
Proof. induction 1; auto using eq_liftT. Qed.
Lemma isty_liftT_le G A i j : i <= j -> isty G A (kT i) -> isty G A (kT j).
Proof. induction 1; auto using isty_liftT. Qed.
Lemma isty_liftG_le G A i j : i <= j -> isty G A (kG i) -> isty G A (kG j).
Proof. induction 1; auto using isty_liftG. Qed.

(** Lifting along the order on sorts of the same class. *)
Definition kleq (k k' : kind) : Prop :=
  match k, k' with
  | kT i, kT j | kG i, kG j => i <= j
  | kP, kP => True
  | _, _ => False
  end.

Lemma typ_kleq G t A k k' : kleq k k' -> typ G t A k -> typ G t A k'.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using typ_liftT_le, typ_liftG_le. Qed.
Lemma tmeq_kleq G a b A k k' : kleq k k' -> tmeq G a b A k -> tmeq G a b A k'.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using tmeq_liftT_le, tmeq_liftG_le. Qed.
Lemma tyeq_kleq G A B k k' : kleq k k' -> tyeq G A B k -> tyeq G A B k'.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using tyeq_liftT_le, tyeq_liftG_le. Qed.
Lemma isty_kleq G A k k' : kleq k k' -> isty G A k -> isty G A k'.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using isty_liftT_le, isty_liftG_le. Qed.

(** ** Lowering the recorded sort (where the type has the lower sort) *)

Lemma typ_lowerT_le G t A i j : i <= j -> isty G A (kT i) -> typ G t A (kT j) -> typ G t A (kT i).
Proof.
  intros H HA. induction H as [|m Hm IH]; intros Ht; [exact Ht|].
  apply IH. apply ty_lowerT; [exact Ht | exact (isty_liftT_le _ _ _ _ Hm HA)].
Qed.
Lemma typ_lowerG_le G t A i j : i <= j -> isty G A (kG i) -> typ G t A (kG j) -> typ G t A (kG i).
Proof.
  intros H HA. induction H as [|m Hm IH]; intros Ht; [exact Ht|].
  apply IH. apply ty_lowerG; [exact Ht | exact (isty_liftG_le _ _ _ _ Hm HA)].
Qed.
Lemma tmeq_lowerT_le G a b A i j : i <= j -> isty G A (kT i) -> tmeq G a b A (kT j) -> tmeq G a b A (kT i).
Proof.
  intros H HA. induction H as [|m Hm IH]; intros Ht; [exact Ht|].
  apply IH. apply eq_lowerT; [exact Ht | exact (isty_liftT_le _ _ _ _ Hm HA)].
Qed.
Lemma tmeq_lowerG_le G a b A i j : i <= j -> isty G A (kG i) -> tmeq G a b A (kG j) -> tmeq G a b A (kG i).
Proof.
  intros H HA. induction H as [|m Hm IH]; intros Ht; [exact Ht|].
  apply IH. apply eq_lowerG; [exact Ht | exact (isty_liftG_le _ _ _ _ Hm HA)].
Qed.

Lemma typ_lower G t A k k' : kleq k k' -> isty G A k -> typ G t A k' -> typ G t A k.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using typ_lowerT_le, typ_lowerG_le. Qed.
Lemma tmeq_lower G a b A k k' : kleq k k' -> isty G A k -> tmeq G a b A k' -> tmeq G a b A k.
Proof. destruct k, k'; cbn; intros; try contradiction; eauto using tmeq_lowerT_le, tmeq_lowerG_le. Qed.
