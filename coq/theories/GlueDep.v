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

(** ** Composition of raw paths in [U]

    Identities are matched first, on the left and then on the right, so
    [rU] is a judgemental unit on both sides when the other argument is
    not itself an identity ([compU_rl], [compU_rr]). Validity is
    preserved, and [PhiU] is functorial ([PhiU_comp]). This is fact 2 of
    the raw-path chain rule ([notes/crisp-readback.md] §9). *)

Definition VT_of_eq {X X'} (e : X = X') : VT X X' :=
  match e with eq_refl => {| vf := fun d => d; vp := fun d => eq_refl |} end.

Definition vofU {X X'} (r : RU X X') : L (VT X X') :=
  match r with
  | inl (now e) => now (VT_of_eq e)
  | inl (later D k) => later D (fun d => VT_of_eq (k d))
  | inr v => v
  end.

Definition vtcomp {X Y Z} (v : VT X Y) (w : VT Y Z) : VT X Z :=
  {| vf := fun d => vf w (vf v d);
     vp := fun d => eq_trans (vp v d) (vp w (vf v d)) |}.

Definition Lvcomp {X Y Z} (a : L (VT X Y)) (b : L (VT Y Z)) : L (VT X Z) :=
  later (sdep (def a) (fun _ => def b))
        (fun q => vtcomp (val a (s1 q)) (val b (s2 q))).

Definition compU {X Y Z} (r : RU X Y) (s : RU Y Z) : RU X Z :=
  match r with
  | inl (now e) =>
      match e in _ = Y' return RU Y' Z -> RU X Z with eq_refl => fun s => s end s
  | _ =>
      match s with
      | inl (now e') =>
          match e' in _ = Z' return RU X Z' with eq_refl => r end
      | _ => inr (Lvcomp (vofU r) (vofU s))
      end
  end.

Lemma compU_rl {X Z} (s : RU X Z) : compU (rU X) s = s.
Proof. reflexivity. Qed.

Lemma compU_rr {X Y} (v : L (VT X Y)) : compU (inr v) (rU Y) = inr v.
Proof. reflexivity. Qed.

Lemma vv_vofU {X X'} (r : RU X X') : vvU r -> def (vofU r).
Proof. destruct r as [[e | D k] | v]; simpl; intros h; exact h. Qed.

Lemma vv_compU {X Y Z} (r : RU X Y) (s : RU Y Z) :
  vvU r -> vvU s -> vvU (compU r s).
Proof.
  intros hr hs.
  destruct r as [[e | D k] | v].
  - destruct e. exact hs.
  - destruct s as [[e' | D' k'] | v'].
    + destruct e'. exact hr.
    + exact (sdepi (vv_vofU (inl (later D k)) hr) (vv_vofU (inl (later D' k')) hs)).
    + exact (sdepi (vv_vofU (inl (later D k)) hr) hs).
  - destruct s as [[e' | D' k'] | v'].
    + destruct e'. exact hr.
    + exact (sdepi hr (vv_vofU (inl (later D' k')) hs)).
    + exact (sdepi hr hs).
Qed.

(** [PhiU] factors through [vofU]. *)
Lemma PhiU_vof {X X'} (r : RU X X') dX dX' (h : vvU r) :
  PhiU r dX dX' h = vp (val (vofU r) (vv_vofU r h)) dX.
Proof.
  destruct r as [[e | D k] | v]; simpl.
  - destruct e. reflexivity.
  - simpl in h. destruct (k h). reflexivity.
  - reflexivity.
Qed.

Lemma PhiU_comp {X Y Z} (r : RU X Y) (s : RU Y Z) dX dY dZ
    (hr : vvU r) (hs : vvU s) :
  PhiU (compU r s) dX dZ (vv_compU r s hr hs)
  = eq_trans (PhiU r dX dY hr) (PhiU s dY dZ hs).
Proof.
  destruct r as [[e | D k] | v].
  - destruct e. simpl. destruct (PhiU s dY dZ hs). reflexivity.
  - destruct s as [[e' | D' k'] | v'].
    + destruct e'. simpl. reflexivity.
    + simpl. destruct (k hr). destruct (k' hs). reflexivity.
    + simpl. destruct (k hr). simpl. reflexivity.
  - destruct s as [[e' | D' k'] | v'].
    + destruct e'. simpl. reflexivity.
    + simpl. destruct (k' hs). simpl.
      reflexivity.
    + reflexivity.
Qed.

(** ** Raw 2-paths and the chain rule at an opaque function ([two-step.md] E42)

    A raw 2-path between raw paths of [U] is a partial identity, or a
    value part: a partial 2-path between their [PhiU]s. A function glue
    on [U] carries a 2-dimensional raw action [apR2] and a raw 2-path
    [apRc] comparing its action on a composite with the composite of
    its actions. For an *opaque* valid such function, the step of the
    raw-path chain rule then holds ([chain_step]). *)

Definition V2 {X X'} (s s' : RU X X') : Type :=
  forall dX dX' (h : vvU s) (h' : vvU s'), PhiU s dX dX' h = PhiU s' dX dX' h'.

Definition R2 {X X'} (s s' : RU X X') : Type := (L (s = s') + L (V2 s s'))%type.

Definition vv2 {X X'} {s s' : RU X X'} (t : R2 s s') : SProp :=
  match t with inl l => def l | inr v => def v end.

Definition Phi2 {X X'} {s s' : RU X X'} (t : R2 s s') (h2 : vv2 t)
    dX dX' (h : vvU s) (h' : vvU s') : PhiU s dX dX' h = PhiU s' dX dX' h'.
Proof.
  destruct t as [l | v]; simpl in h2.
  - destruct (val l h2). reflexivity.
  - exact (val v h2 dX dX' h h').
Defined.

(** [Psi2]: equal [PhiU]s give a valid raw 2-path. [PhiU] at [U] does not
    depend on the proofs of definedness, which are strict. *)
Definition Psi2 {X X'} (s s' : RU X X')
    (e : forall dX dX' (h : vvU s) (h' : vvU s'),
         PhiU s dX dX' h = PhiU s' dX dX' h') : R2 s s' :=
  inr (now e).

(** An opaque function glue on [U] with its raw actions. *)
Record GF := {
  fap : GU -> GU;
  fapR : forall X X', RU X X' -> RU (fap X) (fap X');
  fapR2 : forall X X' (s s' : RU X X'), R2 s s' -> R2 (fapR X X' s) (fapR X X' s');
  fapRc : forall X Y Z (s : RU X Y) (t : RU Y Z),
      R2 (fapR X Z (compU s t)) (compU (fapR X Y s) (fapR Y Z t))
}.

Record dF (F : GF) : SProp := {
  dfpt : forall X, def X -> def (fap F X);
  dfpath : forall X X' (s : RU X X'), def X -> def X' -> vvU s ->
           vvU (fapR F X X' s);
  dfpath2 : forall X X' (s s' : RU X X') (t : R2 s s'), def X -> def X' ->
            vvU s -> vvU s' -> vv2 t -> vv2 (fapR2 F X X' s s' t);
  dfc : forall X Y Z (s : RU X Y) (t : RU Y Z), def X -> def Y -> def Z ->
        vvU s -> vvU t -> vv2 (fapRc F X Y Z s t)
}.

(** The chain-rule step: [F] applied along [Psi (Phi s · q)] has the
    same [PhiU] as [F] along [s] followed by [F] along [Psi q]. *)
Lemma chain_step (F : GF) (dFv : dF F) {X Y Z : GU}
    (dX : def X) (dY : def Y) (dZ : def Z)
    (s : RU X Y) (hs : vvU s) (q : val Y dY = val Z dZ) :
  let p := eq_trans (PhiU s dX dY hs) q in
  PhiU (fapR F X Z (PsiU dX dZ p)) (dfpt F dFv X dX) (dfpt F dFv Z dZ)
       (dfpath F dFv X Z (PsiU dX dZ p) dX dZ stt)
  = eq_trans (PhiU (fapR F X Y s) (dfpt F dFv X dX) (dfpt F dFv Y dY)
                   (dfpath F dFv X Y s dX dY hs))
             (PhiU (fapR F Y Z (PsiU dY dZ q)) (dfpt F dFv Y dY) (dfpt F dFv Z dZ)
                   (dfpath F dFv Y Z (PsiU dY dZ q) dY dZ stt)).
Proof.
  intros p.
  pose (c := compU s (PsiU dY dZ q)).
  pose (hc := vv_compU s (PsiU dY dZ q) hs stt).
  (* the two raw paths have equal PhiU *)
  assert (E : forall dX' dZ' (h : vvU (PsiU dX dZ p)) (h' : vvU c),
             PhiU (PsiU dX dZ p) dX' dZ' h = PhiU c dX' dZ' h').
  { intros dX' dZ' h h'.
    exact (eq_sym (PhiU_comp s (PsiU dY dZ q) dX' dY dZ' hs stt)). }
  pose (t := Psi2 (PsiU dX dZ p) c E).
  pose proof (Phi2 (fapR2 F X Z _ _ t)
                (dfpath2 F dFv X Z _ _ t dX dZ stt hc stt)
                (dfpt F dFv X dX) (dfpt F dFv Z dZ)
                (dfpath F dFv X Z (PsiU dX dZ p) dX dZ stt)
                (dfpath F dFv X Z c dX dZ hc)) as E1.
  pose proof (Phi2 (fapRc F X Y Z s (PsiU dY dZ q))
                (dfc F dFv X Y Z s (PsiU dY dZ q) dX dY dZ hs stt)
                (dfpt F dFv X dX) (dfpt F dFv Z dZ)
                (dfpath F dFv X Z c dX dZ hc)
                (vv_compU _ _ (dfpath F dFv X Y s dX dY hs)
                          (dfpath F dFv Y Z (PsiU dY dZ q) dY dZ stt))) as E2.
  refine (eq_trans E1 (eq_trans E2 _)).
  exact (PhiU_comp _ _ _ (dfpt F dFv Y dY) _ _ _).
Qed.

(** ** Fact 1 of the chain rule: a code former's raw action

    A unary code former [K : Type -> Type] acts on partial codes, with
    the same definedness, and on raw paths of [U]. It sends identities
    to identities, so [rU] to [rU] judgementally ([Kact_r]), preserves
    validity ([vv_Kact]), and its [PhiU] is [ap K] of the input's
    ([PhiU_Kact]). *)
Section Former.
  Variable K : Type -> Type.

  Definition Kg (X : GU) : GU := later (def X) (fun d => K (val X d)).

  Definition Kact {X X'} (r : RU X X') : RU (Kg X) (Kg X') :=
    match r with
    | inl (now e) => inl (now (f_equal Kg e))
    | inl (later D k) => inl (later D (fun d => f_equal Kg (k d)))
    | inr v => inr (later (def v) (fun h =>
        @Build_VT (Kg X) (Kg X') (vf (val v h))
                  (fun d => f_equal K (vp (val v h) d))))
    end.

  Lemma Kact_r X : Kact (rU X) = rU (Kg X).
  Proof. reflexivity. Qed.

  Lemma vv_Kact {X X'} (r : RU X X') : vvU r -> vvU (Kact r).
  Proof. destruct r as [[e | D k] | v]; simpl; intros h; exact h. Qed.

  Lemma PhiU_Kact {X X'} (r : RU X X') dX dX' (h : vvU r) :
    PhiU (Kact r) dX dX' (vv_Kact r h) = f_equal K (PhiU r dX dX' h).
  Proof.
    destruct r as [[e | D k] | v]; simpl.
    - destruct e. reflexivity.
    - simpl in h. destruct (k h). reflexivity.
    - reflexivity.
  Qed.
End Former.
