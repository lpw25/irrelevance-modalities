(** * Irrelevant functions [∀[x : A]. B], for a ghost domain [A].

    Compare [PiGR] in Pi.v. Both take a ghost argument, which the erased
    layer never sees. The difference is in the contracted layer:
    - a [PiGR] function's contracted component takes the argument's
      contracted value;
    - a [∀] function's contracted component does not.
    Only validity quantifies over the argument.

    Consequently [∀-Irr] holds by reflexivity, and the well-typedness of its
    statement, [B[a/x] ≅ B[b/x]] in phase c, is checked by Coq's conversion. *)

From IGTT Require Import Prelude Base Pi Universes.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Definition Forall {G} (A : TyG G) (B : TyR (extG G A)) : TyR G :=
  @Build_TyR G
    (fun g => E B g)
    (fun g => E0 B g)
    (fun g f => C B g f)
    (fun g f => C0 B g f)
    (fun g h f k => forall c, gV A g h c -> V B g (pair h c) f k).

Section Forall.
  Context {G : Ctx} {A : TyG G} {B : TyR (extG G A)}.

  (** The context [Γ, x : A, y : A], and the substitution [y/x]. *)
  Let A' : TyG (extG G A) := subG A (pG A).
  Let D : Ctx := extG (extG G A) A'.
  Let pp : Sub D G := compS (pG A) (pG A').
  Let swap : Sub D (extG G A) := consG pp (qG A').

  (** The premise of [∀-Intro]: [Γ, x : A, y : A; ¶_c ⊢ b ≡ b[y/x] : B].
      In phase c the erased components of both sides are definitionally
      [te b], so the premise is an equation between contracted components.
      Both sides have the same type only because the contracted family of
      [B] does not depend on contracted variables. *)
  Definition Irrelevant (b : TmR (extG G A) B) : Prop :=
    kc (tmRC (subtR b (pG A'))) = kc (tmRC (subtR b swap)).

  (** It is the same as equality of the full phase-c interpretations. *)
  Lemma irrelevant_tmRC (b : TmR (extG G A) B) (irr : Irrelevant b) :
    tmRC (subtR b (pG A')) = tmRC (subtR b swap).
  Proof.
    exact (f_equal (fun K => @Build_TmRC (toC D) (toRC (subR B (pG A'))) (fun g => te b g) K) irr).
  Qed.

  Lemma irrelevant_pointwise (b : TmR (extG G A) B) (irr : Irrelevant b) :
    forall g h c c', tc b g (pair h c) = tc b g (pair h c').
  Proof.
    intros g h c c'.
    exact (f_equal (fun K => K g (pair (pair h c) c')) irr).
  Qed.

  (** [∀-Intro]. The contracted component instantiates the ghost argument
      with the error point; the premise makes the choice irrelevant. *)
  Definition Lam (b : TmR (extG G A) B) (irr : Irrelevant b) : TmR G (Forall A B) :=
    @Build_TmR G (Forall A B)
      (fun g => te b g)
      (fun g h => tc b g (pair h (gC0 A g)))
      (fun g h k c v =>
         match irrelevant_pointwise b irr g h c (gC0 A g) in _ = y
               return V B g (pair h c) (te b g) y
         with eq_refl => tv b g (pair h c) (sconj k v) end).

  (** [∀-Elim]. *)
  Definition Inst (f : TmR G (Forall A B)) (t : TmG G A) : TmR G (subR B (consG (idS G) t)) :=
    @Build_TmR G (subR B (consG (idS G) t))
      (fun g => te f g)
      (fun g h => tc f g h)
      (fun g h k => tv f g h k (uc t g h) (uv t g h k)).

  (** [∀-Irr]: under [¶_c], [f [a] ≡ f [b]]. Its statement is well typed
      because [B[a/x]] and [B[b/x]] are convertible in phase c. *)
  Lemma forall_irr (f : TmR G (Forall A B)) (a b : TmG G A) :
    tmRC (Inst f a) = tmRC (Inst f b).
  Proof. reflexivity. Qed.

  (** [∀-β], in phase c and in all layers. It uses the premise; in the
      syntactic model the premise is judgemental, so this is judgemental too. *)
  Lemma forall_beta (b : TmR (extG G A) B) (irr : Irrelevant b) (t : TmG G A) :
    tmRC (Inst (Lam b irr) t) = tmRC (subtR b (consG (idS G) t)).
  Proof.
    exact (f_equal (fun K =>
             @Build_TmRC (toC G) (toRC (subR B (consG (idS G) t)))
               (fun g => te b g)
               (fun g h => K g (pair (pair h (gC0 A g)) (uc t g h)))) irr).
  Qed.

  (** By contrast, an ordinary function with a ghost argument is not
      irrelevant: its contracted component does depend on the argument. *)
  Remark PiGR_not_irrelevant (f : TmR G (PiGR A B)) (a : TmG G A) :
    kc (tmRC (appGR f a)) = fun g h => tc f g h (uc a g h).
  Proof. reflexivity. Qed.
End Forall.

(** [∀-η]. The premise for the eta-expanded function holds by
    reflexivity. *)
Lemma forall_eta {G} {A : TyG G} {B : TyR (extG G A)} (f : TmR G (Forall A B)) :
  f = Lam (B := B)
        (@Inst _ (subG A (pG A)) (subR B (liftG (pG A))) (subtR f (pG A)) (qG A)) eq_refl.
Proof. reflexivity. Qed.

(** The code of [∀], and its decoding. *)
Definition forallT {G} (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UT _)) : TmR G (UT G) :=
  @Build_TmR G (UT G)
    (fun g => te B g)
    (fun g h f k => forall c, tc A g h c -> tc B g (pair h c) f k)
    (fun _ _ _ => sI).

Lemma El_forallT {G} (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UT _)) :
  ElT (forallT A B) = Forall (ElG A) (ElT B).
Proof. reflexivity. Qed.

(** Under [P_erase], [∀] and [Π] with a ghost domain have the same erased
    code: the only difference is in the contracted layer. *)
Lemma forall_pi_same_erasure {G} (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UT _)) g :
  tcE (te (forallT A B) g) = tcE (te (piGT A B) g).
Proof. reflexivity. Qed.

(** ** Irrelevant functions into ghost types

    (Into propositions, [∀] and [Π] coincide, since a proposition has no
    contracted layer: use [PiGP].) *)

Definition ForallG {G} (A : TyG G) (B : TyG (extG G A)) : TyG G :=
  @Build_TyG G (fun g => gC B g) (fun g => gC0 B g)
    (fun g h f => forall c, gV A g h c -> gV B g (pair h c) f).

Section ForallG.
  Context {G : Ctx} {A : TyG G} {B : TyG (extG G A)}.

  Let A' : TyG (extG G A) := subG A (pG A).
  Let D : Ctx := extG (extG G A) A'.
  Let swap : Sub D (extG G A) := consG (compS (pG A) (pG A')) (qG A').

  Definition IrrelevantG (b : TmG (extG G A) B) : Prop :=
    kuc (tmGC (subtG b (pG A'))) = kuc (tmGC (subtG b swap)).

  Lemma irrelevantG_pointwise (b : TmG (extG G A) B) (irr : IrrelevantG b) :
    forall g h c c', uc b g (pair h c) = uc b g (pair h c').
  Proof. intros g h c c'. exact (f_equal (fun K => K g (pair (pair h c) c')) irr). Qed.

  Definition LamG (b : TmG (extG G A) B) (irr : IrrelevantG b) : TmG G (ForallG A B) :=
    @Build_TmG G (ForallG A B)
      (fun g h => uc b g (pair h (gC0 A g)))
      (fun g h k c v =>
         match irrelevantG_pointwise b irr g h c (gC0 A g) in _ = y
               return gV B g (pair h c) y
         with eq_refl => uv b g (pair h c) (sconj k v) end).

  Definition InstG (f : TmG G (ForallG A B)) (t : TmG G A) : TmG G (subG B (consG (idS G) t)) :=
    @Build_TmG G (subG B (consG (idS G) t))
      (fun g h => uc f g h) (fun g h k => uv f g h k (uc t g h) (uv t g h k)).

  Lemma forallG_irr (f : TmG G (ForallG A B)) (a b : TmG G A) :
    tmGC (InstG f a) = tmGC (InstG f b).
  Proof. reflexivity. Qed.

  Lemma forallG_beta (b : TmG (extG G A) B) (irr : IrrelevantG b) (t : TmG G A) :
    tmGC (InstG (LamG b irr) t) = tmGC (subtG b (consG (idS G) t)).
  Proof.
    exact (f_equal (fun K => @Build_TmGC (toC G) (toGC (subG B (consG (idS G) t)))
                               (fun g h => K g (pair (pair h (gC0 A g)) (uc t g h)))) irr).
  Qed.
End ForallG.

Lemma forallG_eta {G} {A : TyG G} {B : TyG (extG G A)} (f : TmG G (ForallG A B)) :
  f = LamG (B := B)
        (@InstG _ (subG A (pG A)) (subG B (liftG (pG A))) (subtG f (pG A)) (qG A)) eq_refl.
Proof. reflexivity. Qed.
