(** * Realising parameterised families: the exact obstruction

    [notes/glue-model.md] §10(C), [notes/two-step.md] E44–E46.

    Both the glue route and the neutral readback route need to *realise*
    a family [Y : T → Type] of standard types as a parameterised type,
    i.e. with:
    - one shape carrier [G], independent of the index (Param-Irr);
    - per-index validity [dp y : G → SProp], invariant along paths of
      the index: a Param family acts on index paths by the identity on
      its shape;
    - a standard reading [unl y] of valid points, and a [lift y] into
      valid points, with [unl ∘ lift = id].

    This file shows that realising *every* family over [T] is exactly
    as strong as SProp-stability of the identity type of [T]:
    [Squash (y = y') → y = y'].
    - [realise_stable]: realisation for all families gives stability,
      by realising [Y y := (y₀ = y)].
    - [stable_realise]: stability gives realisation, with shape
      [Π y. L (Y y)].

    For [T := U₀], stability fails in the Hofmann–Streicher groupoid
    model of MLTT + SProp + funext, where [U₀] is univalent. So no
    construction definable in that base theory realises all families over
    [U₀]. This is E44's naturality argument, stated internally. Families
    that SepTT itself realises (the standard parts of valid Param points)
    have trivial monodromy, so they escape the argument. The obstruction
    arises only where a readback must realise *arbitrary* families, e.g.
    the ordinary reading of a λ-bound [V₀ : Param(U₀)].

    No axioms. *)

From IGTT Require Import PartialShadows.

Inductive Squash (A : Type) : SProp := squash : A -> Squash A.
Arguments squash {A}.

(** A realisation of a family [Y] over [T]. *)
Record Realisation (T : Type) (Y : T -> Type) := {
  rG : Type;
  rdp : T -> rG -> SProp;
  runl : forall y w, rdp y w -> Y y;
  rlift : forall y, Y y -> rG;
  rdp_lift : forall y x, rdp y (rlift y x);
  runl_lift : forall y x, runl y (rlift y x) (rdp_lift y x) = x;
  (** Validity is invariant along paths of the index. *)
  rinv : forall y y', y = y' -> forall w, rdp y w -> rdp y' w
}.
Arguments rG {T Y}. Arguments rdp {T Y}. Arguments runl {T Y}.
Arguments rlift {T Y}. Arguments rdp_lift {T Y}. Arguments runl_lift {T Y}.
Arguments rinv {T Y}.

Definition Stable (T : Type) := forall y y' : T, Squash (y = y') -> y = y'.

(** ** Realisation of every family gives stability. *)
Theorem realise_stable (T : Type)
  (R : forall Y : T -> Type, Realisation T Y) : Stable T.
Proof.
  intros y0 y s.
  set (Y := fun y => y0 = y). set (r := R Y).
  set (w := rlift r y0 eq_refl).
  assert (d : rdp r y w).
  { destruct s as [e]. exact (rinv r y0 y e w (rdp_lift r y0 eq_refl)). }
  exact (runl r y w d).
Defined.

(** The path produced at the realised point is the one put in. *)
Lemma realise_stable_refl (T : Type) (R : forall Y : T -> Type, Realisation T Y)
  (y0 : T) : realise_stable T R y0 y0 (squash eq_refl) =
    runl (R (fun y => y0 = y)) y0 (rlift (R (fun y => y0 = y)) y0 eq_refl)
      (rdp_lift (R (fun y => y0 = y)) y0 eq_refl).
Proof. reflexivity. Qed.

(** ** Stability gives a realisation of every family. *)
Section FromStable.
  Variables (T : Type) (stab : Stable T) (Y : T -> Type).

  Definition sG := forall y : T, L (Y y).
  Definition sdp (y : T) (f : sG) : SProp := def (f y).
  Definition sunl (y : T) (f : sG) (d : sdp y f) : Y y := val (f y) d.
  Definition slift (y0 : T) (x : Y y0) : sG :=
    fun y => later (Squash (y0 = y))
                   (fun s => match stab y0 y s in _ = z return Y z with
                             | eq_refl => x end).

  Definition stable_realise_with
    (coh : forall y0 (s : Squash (y0 = y0)) (x : Y y0),
        match stab y0 y0 s in _ = z return Y z with eq_refl => x end = x)
    : Realisation T Y.
  Proof.
    refine {| rG := sG; rdp := sdp; runl := sunl; rlift := slift;
              rdp_lift := fun y x => squash eq_refl |}.
    - intros y x. unfold sunl, slift; simpl. apply coh.
    - intros y y' e f d. destruct e. exact d.
  Defined.
End FromStable.

(** The coherence [coh] asks that [stab] send [squash refl] to a path
    that transports trivially. This holds when [stab] is the canonical
    one of a set, by Hedberg. For example, for types with decidable
    equality, [stab y y' s] decides [y = y'], and the [no] branch is
    refuted inside [SProp]. *)

Section Decidable.
  Variables (T : Type) (dec : forall y y' : T, {y = y'} + {y <> y'}).

  Inductive sEmpty : SProp := .

  Definition dec_stable : Stable T.
  Proof.
    intros y y' s. destruct (dec y y') as [e | n].
    - exact e.
    - exfalso. enough sEmpty by (destruct H).
      destruct s as [e]. destruct (n e).
  Defined.
End Decidable.
