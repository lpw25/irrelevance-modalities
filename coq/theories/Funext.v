(** * The model refutes function extensionality.

    Take [f := λ(x : 𝟎). 𝟏] and [g := λ(x : 𝟎). 𝟎], both of type [𝟎 → ℙ].
    - Their pointwise identity [Π(x : 𝟎). Id(ℙ, f x, g x)] has a closed
      valid inhabitant, by [exfalso].
    - [Id(𝟎 → ℙ, f, g)] has none: its validity would identify the
      contracted components of [f] and [g], which are the propositions
      [sTrue] and [sFalse].
    So no closed term inhabits funext for [f] and [g]. *)

From IGTT Require Import Prelude Base Pi Universes Rules Id Ext.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section Funext.
  Let G := Empty.
  Let Z : TyP G := ElP (@zero G).
  Let GZ := extP G Z.

  (** [𝟎 → ℙ], and the two functions. *)
  Let ZtoP : TyG G := PiPG Z (UP GZ).
  Definition fT : TmG G ZtoP := lamPG (@one GZ).
  Definition fF : TmG G ZtoP := lamPG (@zero GZ).

  (** The pointwise identity, in context [x : 𝟎]. *)
  Let fx : TmG GZ (UP GZ) := @appPG GZ (subP Z (pP Z)) (UP _) (subtG fT (pP Z)) (qP Z).
  Let gx : TmG GZ (UP GZ) := @appPG GZ (subP Z (pP Z)) (UP _) (subtG fF (pP Z)) (qP Z).
  Let Pointwise : TyR G := PiPR Z (IdG (UP GZ) fx gx).

  Definition pointwise : TmR G Pointwise := lamPR (exfalsoR _ (qP Z)).

  (** The identity between the functions. *)
  Let Ident : TyR G := IdG ZtoP fT fF.

  Lemma Id_sTrue_sFalse (x : unit) (q : Id tt x) :
    Id (transport (fun _ : unit => SProp) q sTrue) sFalse -> sFalse.
  Proof. destruct q. intros r. exact (match r in Id _ P return P with refl => sI end). Defined.

  Lemma no_identity : TmR G Ident -> False.
  Proof.
    intros p.
    apply (@sFalse_elim False).
    pose proof (tv p tt tt sI) as v. cbn in v.
    destruct (te p tt) as [q|].
    - destruct v as [r]. exact (Id_sTrue_sFalse tt q r).
    - exact v.
  Qed.

  (** Funext for [f] and [g], as a closed IGTT type. *)
  Let Funext : TyR G := PiRR Pointwise (subR Ident (pR Pointwise)).

  Theorem funext_refuted : TmR G Funext -> False.
  Proof.
    intros F. apply no_identity. exact (appRR F pointwise).
  Qed.
End Funext.
