(** * The presentation equivalence at Π, for arbitrary component paths

    [uniformity.md] §3.5 and [notes/two-step.md] E25–E27. A Π-code pair
    with component paths [Ar : A1 = A2] and [Br] has two relations:
    the *structural* one (related arguments go to related results) and
    the *transport* one (transport along the code path). They are
    equivalent for arbitrary component paths, not only reflexive ones.
    The proof generalises the paths and uses [J], with function
    extensionality taken as an equivalence ([functional_extensionality_dep_good]). *)

From Coq Require Import FunctionalExtensionality.
Set Universe Polymorphism.

Definition tr {A} (P : A -> Type) {x y : A} (p : x = y) (u : P x) : P y :=
  match p with eq_refl => u end.

Record Equiv (X Y : Type) := {
  ef : X -> Y;
  eg : Y -> X;
  eh1 : forall x, eg (ef x) = x;
  eh2 : forall y, ef (eg y) = y }.
Arguments ef {X Y}. Arguments eg {X Y}.

Definition fe {A} {B : A -> Type} {f g : forall a, B a} (h : forall a, f a = g a) : f = g :=
  functional_extensionality_dep_good f g h.

Lemma happly_fe {A} {B : A -> Type} {f g : forall a, B a} (h : forall a, f a = g a) :
  (fun a => f_equal (fun k => k a) (fe h)) = h.
Proof. apply f_equal__functional_extensionality_dep_good__fun. Qed.

Section Pi.
  Variables (A1 : Type) (B1 : A1 -> Type).

  (** Family path over [Ar], pointwise. *)
  Definition FamPath (A2 : Type) (Ar : A1 = A2) (B2 : A2 -> Type) :=
    forall a1, B1 a1 = B2 (tr (fun X => X) Ar a1).

  (** The code path of the Π-type, from the component paths. *)
  Definition PiPath (A2 : Type) (Ar : A1 = A2) (B2 : A2 -> Type)
    (Br : FamPath A2 Ar B2) : (forall a, B1 a) = (forall a, B2 a).
  Proof.
    destruct Ar. exact (f_equal (fun B => forall a, B a) (fe Br)).
  Defined.

  (** The path between fibres over related points. *)
  Definition Bat (A2 : Type) (Ar : A1 = A2) (B2 : A2 -> Type) (Br : FamPath A2 Ar B2)
    (a1 : A1) (a2 : A2) (ar : tr (fun X => X) Ar a1 = a2) : B1 a1 = B2 a2 :=
    eq_trans (Br a1) (f_equal B2 ar).

  Definition Rs A2 Ar B2 Br (f1 : forall a, B1 a) (f2 : forall a, B2 a) : Type :=
    forall a1 a2 (ar : tr (fun X => X) Ar a1 = a2),
      tr (fun X => X) (Bat A2 Ar B2 Br a1 a2 ar) (f1 a1) = f2 a2.

  Definition Rt A2 Ar B2 Br (f1 : forall a, B1 a) (f2 : forall a, B2 a) : Type :=
    tr (fun X => X) (PiPath A2 Ar B2 Br) f1 = f2.

  (** Transport along the Π-path is pointwise transport, when [Ar] is
      reflexive. This is where [fe] must compute. *)
  Lemma tr_PiPath_refl (B2 : A1 -> Type) (Br : forall a, B1 a = B2 a) (f1 : forall a, B1 a) :
    tr (fun X => X) (f_equal (fun B => forall a, B a) (fe Br)) f1
    = fun a => tr (fun X => X) (Br a) (f1 a).
  Proof.
    assert (H : forall (p : B1 = B2),
      tr (fun X => X) (f_equal (fun B => forall a, B a) p) f1
      = fun a => tr (fun X => X) (f_equal (fun k => k a) p) (f1 a)).
    { intros p. destruct p. reflexivity. }
    rewrite H.
    exact (f_equal (fun h => fun a => tr (fun X => X) (h a) (f1 a)) (happly_fe Br)).
  Qed.

  (** The equivalence, for arbitrary [Ar], [B2], [Br]: generalise and
      eliminate [Ar] ([J]); then [Rs] is pointwise and [Rt] is an
      equation of functions, related by [fe] as an equivalence. *)
  Definition E A2 Ar B2 Br f1 f2 : Equiv (Rs A2 Ar B2 Br f1 f2) (Rt A2 Ar B2 Br f1 f2).
  Proof.
    destruct Ar. unfold Rs, Rt, Bat. simpl.
    rewrite tr_PiPath_refl.
    unshelve econstructor.
    - intros r. apply fe. intros a. specialize (r a a eq_refl). simpl in r.
      exact r.
    - intros e a1 a2 ar. destruct ar. simpl.
      exact (f_equal (fun k => k a1) e).
    - intros r. apply functional_extensionality_dep. intros a1.
      apply functional_extensionality_dep. intros a2.
      apply functional_extensionality_dep. intros ar. destruct ar. simpl.
      exact (f_equal (fun h => h a1) (happly_fe _)).
    - intros e. simpl. transitivity (fe (fun a => f_equal (fun k => k a) e)).
      + reflexivity.
      + destruct e. exact (functional_extensionality_dep_good_refl _).
  Defined.

  (** Application in the transport presentation, for arbitrary paths. *)
  Definition apply_t A2 Ar B2 Br f1 f2 (e : Rt A2 Ar B2 Br f1 f2) :
    Rs A2 Ar B2 Br f1 f2 := eg (E A2 Ar B2 Br f1 f2) e.

  (** Naturality of [E] with respect to application: converting a
      structural relation proof to the transport presentation and
      applying it there gives back the structural application. This is
      the square that the induction for (Nat) needs at application
      nodes. It holds as a path, for arbitrary component paths. *)
  Lemma apply_nat A2 Ar B2 Br f1 f2 (r : Rs A2 Ar B2 Br f1 f2) a1 a2 ar :
    apply_t A2 Ar B2 Br f1 f2 (ef (E A2 Ar B2 Br f1 f2) r) a1 a2 ar = r a1 a2 ar.
  Proof.
    unfold apply_t. rewrite (eh1 _ _ (E A2 Ar B2 Br f1 f2) r). reflexivity.
  Qed.
End Pi.
