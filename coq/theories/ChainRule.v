(** * The chain rule behind (Nat♭)

    [notes/shadow-world.md] §4. Respect data and fundamental-lemma paths
    at the universe are [ap] of code formers along paths of their
    arguments. When a respect path is split through a lifted value, the
    argument paths are concatenated. The chain rule then says that the
    code path of a concatenation is the concatenation of the code paths.

    This file proves it for the two code formers whose arguments are
    dependent, where it is not plain functoriality of [f_equal]:
    - [Id], whose endpoints are compared over the path of their type;
    - [Π], whose family is compared pointwise over the path of the
      domain, through function extensionality.

    [Σ] is the [Π] case with [sigT] in place of the dependent product.
    Function extensionality, as an equivalence, is the only axiom. *)

From Coq Require Import FunctionalExtensionality.
From IGTT Require Import PresentationPi.
Set Universe Polymorphism.

(** ** [happly] and [fe] *)

Definition happly {A} {B : A -> Type} {f g : forall a, B a} (p : f = g) a : f a = g a :=
  f_equal (fun k => k a) p.

Lemma fe_happly {A} {B : A -> Type} {f g : forall a, B a} (p : f = g) : fe (happly p) = p.
Proof. destruct p. apply functional_extensionality_dep_good_refl. Qed.

Lemma happly_inj {A} {B : A -> Type} {f g : forall a, B a} (p q : f = g) :
  (forall a, happly p a = happly q a) -> p = q.
Proof.
  intros H. rewrite <- (fe_happly p), <- (fe_happly q).
  f_equal. apply functional_extensionality_dep. exact H.
Qed.

Lemma happly_trans {A} {B : A -> Type} {f g h : forall a, B a} (p : f = g) (q : g = h) a :
  happly (eq_trans p q) a = eq_trans (happly p a) (happly q a).
Proof. destruct q. reflexivity. Qed.

Lemma happly_fe' {A} {B : A -> Type} {f g : forall a, B a} (h : forall a, f a = g a) a :
  happly (fe h) a = h a.
Proof. exact (f_equal (fun k => k a) (happly_fe h)). Qed.

(** [fe] turns pointwise concatenation into concatenation. *)
Lemma fe_trans {A} {B : A -> Type} {f g k : forall a, B a}
  (h : forall a, f a = g a) (h' : forall a, g a = k a) :
  fe (fun a => eq_trans (h a) (h' a)) = eq_trans (fe h) (fe h').
Proof.
  apply happly_inj. intros a.
  rewrite happly_trans, !happly_fe'. reflexivity.
Qed.

Lemma ap_trans {X Y} (h : X -> Y) {x y z : X} (p : x = y) (q : y = z) :
  f_equal h (eq_trans p q) = eq_trans (f_equal h p) (f_equal h q).
Proof. destruct q. reflexivity. Qed.

(** ** [Id]-codes: endpoints over the path of their type *)
Section IdChain.
  Variable F : forall A : Type, A -> A -> Type.

  (** A path of argument triples. *)
  Record DPath (A1 A2 : Type) (a1 b1 : A1) (a2 b2 : A2) := {
    dA : A1 = A2;
    da : tr (fun X => X) dA a1 = a2;
    db : tr (fun X => X) dA b1 = b2 }.
  Arguments dA {A1 A2 a1 b1 a2 b2}. Arguments da {A1 A2 a1 b1 a2 b2}.
  Arguments db {A1 A2 a1 b1 a2 b2}.

  Definition dcomp {A1 A2 A3 a1 b1 a2 b2 a3 b3}
    (P : DPath A1 A2 a1 b1 a2 b2) (Q : DPath A2 A3 a2 b2 a3 b3) : DPath A1 A3 a1 b1 a3 b3.
  Proof.
    destruct P as [p pa pb], Q as [q qa qb]. destruct p, q. simpl in *.
    exact {| dA := eq_refl; da := eq_trans pa qa; db := eq_trans pb qb |}.
  Defined.

  (** The code path of [F] along a path of arguments. *)
  Definition apF {A1 A2 a1 b1 a2 b2} (P : DPath A1 A2 a1 b1 a2 b2) : F A1 a1 b1 = F A2 a2 b2.
  Proof.
    destruct P as [p pa pb]. destruct p. simpl in *. destruct pa, pb. reflexivity.
  Defined.

  Lemma apF_comp {A1 A2 A3 a1 b1 a2 b2 a3 b3}
    (P : DPath A1 A2 a1 b1 a2 b2) (Q : DPath A2 A3 a2 b2 a3 b3) :
    apF (dcomp P Q) = eq_trans (apF P) (apF Q).
  Proof.
    destruct P as [p pa pb], Q as [q qa qb]. destruct p, q. simpl in *.
    destruct pa, pb, qa, qb. reflexivity.
  Qed.
End IdChain.

(** ** [Π]-codes: the family pointwise over the path of the domain *)
Section PiChain.
  Variables (A1 : Type) (B1 : A1 -> Type).

  Definition famComp (A2 : Type) (Ar : A1 = A2) (B2 : A2 -> Type) (Br : FamPath A1 B1 A2 Ar B2)
    (A3 : Type) (Ar' : A2 = A3) (B3 : A3 -> Type) (Br' : FamPath A2 B2 A3 Ar' B3) :
    FamPath A1 B1 A3 (eq_trans Ar Ar') B3.
  Proof.
    intros a1. destruct Ar'. exact (eq_trans (Br a1) (Br' _)).
  Defined.

  Lemma PiPath_comp (A2 : Type) (Ar : A1 = A2) (B2 : A2 -> Type) (Br : FamPath A1 B1 A2 Ar B2)
    (A3 : Type) (Ar' : A2 = A3) (B3 : A3 -> Type) (Br' : FamPath A2 B2 A3 Ar' B3) :
    PiPath A1 B1 A3 (eq_trans Ar Ar') B3 (famComp A2 Ar B2 Br A3 Ar' B3 Br')
    = eq_trans (PiPath A1 B1 A2 Ar B2 Br) (PiPath A2 B2 A3 Ar' B3 Br').
  Proof.
    destruct Ar, Ar'.
    exact (eq_trans (f_equal (fun e => f_equal (fun B : A1 -> Type => forall a, B a) e) (fe_trans Br Br'))
                    (ap_trans (fun B => forall a, B a) (fe Br) (fe Br'))).
  Qed.
End PiChain.
