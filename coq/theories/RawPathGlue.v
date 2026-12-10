(** * Raw path glue: E39's example under the design of E40

    A shallow check of [notes/two-step.md] E40 on E39's example, with
    [B := 𝟎 → ℙ] and [T := B → U].

    The glue of a type carries raw paths, which are partial paths, and
    validity is an [SProp]. A raw path in [B] is either a partial
    identity or a pointwise family. A family is valid in [B] when it is
    defined at valid points; only defined identities are valid in
    [♭B].

    The check shows that the three facts which E39 found incompatible
    hold together:
    - [f_ne_g]: the glues of [f := λx. 𝟏] and [g := λx. 𝟎] differ
      (junk-sensitivity);
    - [respect]: a valid crisp [F : B → U] gives a path [F f = F g] in
      [U], from its own raw path action and with no further data;
    - [G_valid_flat] and [G_not_valid]: the glue of [G p := ⌜Id(♭B, p,
      f♭)⌝] is valid as a function out of [♭B] but not out of [B]. So
      [(box G)♭] lies in the reading of [♭○T] outside the image of the
      reading of [♭T], and nothing is owed for it.
    - [flat_embedding]: the reading of [♭T] is the subtype of the glue
      cut out by the [SProp] [validT], so [β] is an embedding
      ([HReadback.v]).

    No axioms. *)

From IGTT Require Import PartialShadows.
Set Universe Polymorphism.

Inductive sFalse : SProp := .

(** A [Type]-valued identity, for codes in [L Type]. *)
Inductive Idt {A : Type} (a : A) : A -> Type := idt : Idt a a.
Lemma Idt_eq {A} (a b : A) : Idt a b -> a = b.
Proof. destruct 1. reflexivity. Qed.

(** [Box] of an [SProp] has at most one element. *)
Lemma box_prop (Q : SProp) (x y : Box Q) : x = y.
Proof. destruct x, y. reflexivity. Qed.

(** Raw paths at data and at [U]: partial paths. *)
Definition RL {X} (w w' : X) : Type := L (w = w').
Definition rL {X} (w : X) : RL w w := now eq_refl.

(** ** The domain [B := 𝟎 → ℙ]

    [G_𝟎 := unit]: [¶]-normal forms erase proofs, and validity of the
    erased proof is [⟦𝟎⟧ = sFalse]. [G_ℙ := L bool], codes [⊤]/[⊥]. *)
Definition def0 (_ : unit) : SProp := sFalse.

Definition GB : Type := unit -> L bool.

(** A raw path in [B]: a partial identity, or a pointwise family. *)
Definition RB (h h' : GB) : Type :=
  (L (h = h') + (forall u, RL (h u) (h' u)))%type.
Definition rB (h : GB) : RB h h := inl (now eq_refl).

(** Validity of points of [B]: valid at valid arguments. *)
Definition defB (h : GB) : SProp := forall u, def0 u -> def (h u).
(** Validity of paths in [B] (an identity, or pointwise at valid
    points) and in [♭B] (an identity only). *)
Definition validB {h h'} (r : RB h h') : SProp :=
  match r with inl l => def l | inr v => forall u, def0 u -> def (v u) end.
Definition validFB {h h'} (r : RB h h') : SProp :=
  match r with inl l => def l | inr _ => sFalse end.

Definition f : GB := fun _ => now true.
Definition g : GB := fun _ => now false.

(** Junk-sensitivity: the glues differ, although both are valid and
    [⟦B⟧] is contractible. *)
Lemma f_ne_g : f = g -> False.
Proof.
  intros e. pose proof (f_equal (fun h => h tt) e) as e'. simpl in e'.
  discriminate e'.
Qed.

Lemma f_valid : defB f.
Proof. intros u d. exact stt. Qed.
Lemma g_valid : defB g.
Proof. intros u d. exact stt. Qed.

(** The raw path [f → g]: a pointwise family, undefined everywhere. *)
Definition rfg : RB f g := inr (fun _ => later sFalse (fun e => match e with end)).

Lemma rfg_valid : validB rfg.
Proof. intros u d. exact d. Qed.

Lemma rfg_not_validF : validFB rfg -> False.
Proof. intros d. destruct d. Qed.

(** Reflexivity is valid in [♭B]. *)
Lemma rB_validF h : validFB (rB h).
Proof. exact stt. Qed.

(** ** The universe and [T := B → U]

    [G_U := L Type], partial standard codes; raw paths are partial
    paths. A function glue carries [ap], [apR] and [apR] at reflexivity. *)
Record GT := {
  ap : GB -> L Type;
  apR : forall h h', RB h h' -> RL (ap h) (ap h');
  apR_refl : forall h, apR h h (rB h) = rL (ap h)
}.

(** Validity as a function out of [B], and out of [♭B]. Both are
    [SProp]s. *)
Record validT (F : GT) : SProp := {
  vpt : forall h, defB h -> def (ap F h);
  vpath : forall h h' (r : RB h h'), validB r -> def (apR F h h' r)
}.
Record validFT (F : GT) : SProp := {
  fvpt : forall h, defB h -> def (ap F h);
  fvpath : forall h h' (r : RB h h'), validFB r -> def (apR F h h' r)
}.

(** Respect: a valid [F] relates [F f] and [F g] by a path in [U]. It
    is the value of [F]'s own raw action on [rfg]. *)
Definition respect (F : GT) (v : validT F) : ap F f = ap F g :=
  val (apR F f g rfg) (vpath F v f g rfg rfg_valid).

(** ** [G p := ⌜Id(♭B, p, f♭)⌝]

    The standard reading of [♭B] is [Σ(h : GB). Box(defB h)]. The glue
    of [G] at [p] is the partial code [Id(⟦♭B⟧, p, f♭)], defined where
    [p] is. Its action on raw paths uses the identity component: [Id]
    over a [♭]-code acts through paths of glues. *)
Definition FB : Type := { h : GB & Box (defB h) }.
Definition fpack : FB := existT _ f (box f_valid).

Definition apG (h : GB) : L Type :=
  later (defB h) (fun d => Idt (existT (fun h => Box (defB h)) h (box d)) fpack).

(** [Id] over a [♭]-code acts through identities; on a pointwise family
    it gives the error path. *)
Definition apRG (h h' : GB) (r : RB h h') : RL (apG h) (apG h') :=
  match r with
  | inl (now e) => now (f_equal apG e)
  | inl (later D k) => later D (fun d => f_equal apG (k d))
  | inr _ => later sFalse (fun e => match e with end)
  end.

Definition Gglue : GT.
Proof.
  refine {| ap := apG; apR := apRG; apR_refl := _ |}.
  intros h. reflexivity.
Defined.

Lemma G_valid_flat : validFT Gglue.
Proof.
  constructor.
  - intros h d. exact d.
  - intros h h' [[e | D k] | v] d; exact d.
Qed.

(** [G]'s action on [rfg] is undefined; out of [♭B] nothing is owed. *)
Lemma G_rfg_undefined : def (apR Gglue f g rfg) -> False.
Proof. intros d. destruct d. Qed.

(** As a function out of [B], [G] would have to relate [Id(♭B, f♭, f♭)]
    and [Id(♭B, g♭, f♭)], which are inhabited and empty. *)
Lemma G_not_valid : validT Gglue -> False.
Proof.
  intros v.
  pose proof (respect Gglue v) as e. simpl in e.
  pose (Q := fun m : L Type => forall d : def m, val m d).
  assert (qf : Q (apG f)) by (intros d; reflexivity).
  pose proof (eq_rect _ Q qf _ e g_valid) as p. simpl in p.
  apply f_ne_g. symmetry. exact (f_equal (fun x => projT1 x) (Idt_eq _ _ p)).
Qed.

(** The reading of [♭T] embeds into the glue: its fibres are [Box] of
    an [SProp]. [G] is in the glue but not in the image. *)
Definition FT : Type := { F : GT & Box (validT F) }.
Lemma flat_embedding (x y : FT) : projT1 x = projT1 y -> x = y.
Proof.
  destruct x as [F p], y as [F' p']. simpl. intros e. destruct e.
  f_equal. apply box_prop.
Qed.
