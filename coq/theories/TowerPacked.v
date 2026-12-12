(** * Why the uniform-in-[k] tower must be external

    [notes/tower.md] §8 (O1). The natural *internal* definition of
    [k]-cubes by recursion on [k] is the iterated path space
    [Cube (S k) B = Σ c0 c1 : Cube k B, c0 = c1]. It is uniform in [k],
    and so are its functorial action [cmap] (the [k]-dimensional [ap]),
    its last-direction faces and its last-direction degeneracies: those
    commute with [cmap] *judgementally, for variable [k]*.

    Faces in the *other* directions are [ap] of a projection. They
    commute with [cmap] only up to a path ([face1_cmap]); judgementally
    they do not, already at [k = 2] ([Fail] below). The fundamental lemma
    needs all faces judgementally (the switch transfer's output must have
    the lower switch cells as its faces, in every direction; see
    [TowerSq.fund2_switch]). Making all faces judgemental internally is
    the semi-cubical types problem. Externally (meta-level recursion on
    [k] producing [N]-syntax, as in 2LTT with an outer [nat]) the faces
    of a cube are meta-level data and agree syntactically, which is why
    the construction in [notes/tower.md] is external. *)

Set Universe Polymorphism.

Fixpoint Cube (k : nat) (B : Type) : Type :=
  match k with
  | 0 => B
  | S k => { c0 : Cube k B & { c1 : Cube k B & c0 = c1 } }
  end.

Fixpoint cmap (k : nat) {B C : Type} (f : B -> C) : Cube k B -> Cube k C :=
  match k with
  | 0 => f
  | S k => fun c => existT _ (cmap k f (projT1 c))
                      (existT _ (cmap k f (projT1 (projT2 c)))
                         (f_equal (cmap k f) (projT2 (projT2 c))))
  end.

(** Last-direction faces and degeneracy. *)
Definition bot k {B} (c : Cube (S k) B) : Cube k B := projT1 c.
Definition top k {B} (c : Cube (S k) B) : Cube k B := projT1 (projT2 c).
Definition deg k {B} (c : Cube k B) : Cube (S k) B := existT _ c (existT _ c eq_refl).

(** Uniform in [k], judgemental. *)
Definition bot_cmap k {B C} (f : B -> C) (c : Cube (S k) B) :
  bot k (cmap (S k) f c) = cmap k f (bot k c) := eq_refl.
Definition top_cmap k {B C} (f : B -> C) (c : Cube (S k) B) :
  top k (cmap (S k) f c) = cmap k f (top k c) := eq_refl.
Definition cmap_deg k {B C} (f : B -> C) (c : Cube k B) :
  cmap (S k) f (deg k c) = deg k (cmap k f c) := eq_refl.

(** The first-direction face of a 2-cube: [ap] of a projection. *)
Definition face1 {B} (c : Cube 2 B) : Cube 1 B :=
  existT _ (projT1 (bot 1 c)) (existT _ (projT1 (top 1 c)) (f_equal (fun e => projT1 e) (projT2 (projT2 c)))).

(** It commutes with [cmap] only propositionally. *)
Lemma face1_cmap {B C} (f : B -> C) (c : Cube 2 B) :
  face1 (cmap 2 f c) = cmap 1 f (face1 c).
Proof.
  destruct c as [c0 [c1 w]]. destruct w. reflexivity.
Qed.

Fail Definition face1_cmap_judgemental {B C} (f : B -> C) (c : Cube 2 B) :
  face1 (cmap 2 f c) = cmap 1 f (face1 c) := eq_refl.
