(** * Glue for the universe, El, and a dependent function type

    A shallow check of [notes/crisp-readback.md] §1 and §5 in the
    dependent case.
    - [U]: partial standard codes. A raw path is a partial identity or a
      value part, and a value part carries a definedness transfer and a
      path of standard codes ([VT]).
    - [El X]: partial elements of the partial code [X]. Transport along
      a raw path of [U] is exact on identities, so it is the identity on
      [rU] judgementally ([trE_r]). On a value part it moves the
      element along the transfer.
    - [trE_law]: for a valid raw path, the standard value of the
      transported element is the standard transport along [PhiU].
    - [Pi(X:U). El X]: function glue with a dependent raw action. Its
      application case ([dapp_FL]) crosses junk in the argument by the
      function's own raw action along [PsiU].

    No axioms. *)

From IGTT Require Import PartialShadows.
Set Universe Polymorphism.

Inductive sFalse : SProp := .

(** ** The universe *)

Definition GU : Type := L Type.

(** A value part: definedness transfer and a path of standard codes. *)
Record VT (X X' : GU) : Type := {
  vf : def X -> def X';
  vp : forall d, val X d = val X' (vf d)
}.
Arguments vf {X X'}. Arguments vp {X X'}.

Definition RU (X X' : GU) : Type := (L (X = X') + L (VT X X'))%type.
Definition rU (X : GU) : RU X X := inl (now eq_refl).

Definition vvU {X X'} (r : RU X X') : SProp :=
  match r with inl l => def l | inr v => def v end.

Definition PhiU {X X'} (r : RU X X') (dX : def X) (dX' : def X') (h : vvU r) :
    val X dX = val X' dX'.
Proof.
  destruct r as [l | v]; simpl in h.
  - destruct (val l h). reflexivity.
  - exact (vp (val v h) dX).
Defined.

Definition PsiU {X X'} (dX : def X) (dX' : def X') (e : val X dX = val X' dX') :
    RU X X' :=
  inr (now {| vf := fun _ => dX'; vp := fun _ => e |}).

Lemma PhiU_PsiU {X X'} dX dX' (e : val X dX = val X' dX') :
  PhiU (PsiU dX dX' e) dX dX' stt = e.
Proof. reflexivity. Qed.

(** ** El *)

(** A point of [El X]: a proof that [X] is defined, and an element. *)
Record EP (X : GU) : Type := { edX : def X; ev : val X edX }.
Arguments edX {X}. Arguments ev {X}.

Definition GE (X : GU) : Type := L (EP X).

Definition unlE {X} (z : GE X) (dz : def z) (dX : def X) : val X dX :=
  ev (val z dz).

(** Transport along a raw path of [U]. *)
Definition trE {X X'} (r : RU X X') (z : GE X) : GE X' :=
  match r with
  | inl (now e) => eq_rect X GE z X' e
  | inl (later D k) =>
      later (sdep D (fun _ => def z))
        (fun q => eq_rect X EP (val z (s2 q)) X' (k (s1 q)))
  | inr v =>
      later (sdep (def v) (fun _ => def z))
        (fun q => {| edX := vf (val v (s1 q)) (edX (val z (s2 q)));
                     ev := eq_rect _ (fun T => T) (ev (val z (s2 q))) _
                             (vp (val v (s1 q)) (edX (val z (s2 q)))) |})
  end.

Lemma trE_r X (z : GE X) : trE (rU X) z = z.
Proof. reflexivity. Qed.

(** Transport preserves definedness along a valid raw path. *)
Lemma trE_def {X X'} (r : RU X X') (z : GE X) : vvU r -> def z -> def (trE r z).
Proof.
  destruct r as [[e | D k] | v]; simpl; intros h dz.
  - destruct e. exact dz.
  - exact (sdepi h dz).
  - exact (sdepi h dz).
Qed.

(** The transport law: standard values move along [PhiU]. *)
Lemma trE_law {X X'} (r : RU X X') (z : GE X) (h : vvU r) (dz : def z)
    (dX : def X) (dX' : def X') :
  unlE (trE r z) (trE_def r z h dz) dX'
  = eq_rect _ (fun T => T) (unlE z dz dX) _ (PhiU r dX dX' h).
Proof.
  destruct r as [[e | D k] | v]; simpl in *.
  - destruct e. reflexivity.
  - unfold unlE. simpl. destruct (k (s1 (sdepi h dz))). reflexivity.
  - unfold unlE. simpl. reflexivity.
Qed.

(** ** Raw paths in [El X] *)

Record VE {X} (z z' : GE X) : Type := {
  ef : def z -> def z';
  ep : forall d dX, unlE z d dX = unlE z' (ef d) dX
}.
Definition RE {X} (z z' : GE X) : Type := (L (z = z') + L (VE z z'))%type.
Definition vvE {X} {z z' : GE X} (r : RE z z') : SProp :=
  match r with inl l => def l | inr v => def v end.

Definition PhiE {X} {z z' : GE X} (r : RE z z') dz dz' (h : vvE r) dX :
    unlE z dz dX = unlE z' dz' dX.
Proof.
  destruct r as [l | v]; simpl in h.
  - destruct (val l h). reflexivity.
  - exact (ep _ _ (val v h) dz dX).
Defined.

(** ** [Π(X : U). El X] *)

Record GPi := {
  pap : forall X : GU, GE X;
  papR : forall X X' (r : RU X X'), RE (trE r (pap X)) (pap X')
}.

Record dPi (g : GPi) : SProp := {
  ppt : forall X, def X -> def (pap g X);
  ppath : forall X X' (r : RU X X'), def X -> def X' -> vvU r ->
          vvE (papR g X X' r)
}.

(** The standard value: at each type, the element at its lift. *)
Definition unlPi (g : GPi) (d : dPi g) : forall Y : Type, Y :=
  fun Y => unlE (pap g (now Y)) (ppt g d (now Y) stt) stt.

(** The dependent application case: at a junk-presented valid argument
    [X], the element is the standard value at [val X], crossed by [g]'s
    own raw action along [PsiU]. *)
Lemma dapp_FL (g : GPi) (d : dPi g) (X : GU) (dX : def X) :
  unlE (pap g X) (ppt g d X dX) dX = unlPi g d (val X dX).
Proof.
  pose (Y := val X dX).
  pose (r := PsiU (X' := now Y) dX stt eq_refl).
  pose proof (PhiE (papR g X (now Y) r)
                   (trE_def r _ stt (ppt g d X dX)) (ppt g d (now Y) stt)
                   (ppath g d X (now Y) r dX stt stt) stt) as e.
  rewrite (trE_law r (pap g X) stt (ppt g d X dX) dX stt) in e.
  exact e.
Qed.
