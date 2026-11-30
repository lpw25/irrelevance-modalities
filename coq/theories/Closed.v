(** * Closed modalities.

    - [●_c A] is a proposition: the strict truncation of a valid element of
      [A]. It eliminates into propositions.
    - [●_e A] is a ghost type whose contracted values are the full erased
      and contracted values of [A]. It eliminates into ghost types.

    The [●_e] eliminator feeds the contracted value of the scrutinee in as
    the *erased* component of the bound variable. That is well typed
    because the motive is ghost, so it has no erased layer that could
    depend on it: this is "ghost data may only be used in ghost positions". *)

From IGTT Require Import Prelude Base Pi Universes Rules.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** [●_c] *)

Definition ClosedC {G} (A : TyR G) : TyP G :=
  @Build_TyP G (fun g h => sEx (Sg (E A g) (C A g)) (fun p => V A g h (fst p) (snd p))).

Definition boxCC {G} {A : TyR G} (a : TmR G A) : TmP G (ClosedC A) :=
  @Build_TmP G (ClosedC A) (fun g h k => sex _ _ (pair (te a g) (tc a g h)) (tv a g h k)).

Section ClosedC_elim.
  Context {G : Ctx} {A : TyR G} (B : TyP (extP G (ClosedC A))).

  Definition boxSubC : Sub (extR G A) (extP G (ClosedC A)) :=
    consP (A := ClosedC A) (pR A) (boxCC (qR A)).

  Definition letboxC (t : TmP G (ClosedC A)) (b : TmP (extR G A) (subP B boxSubC))
    : TmP G (subP B (consP (A := ClosedC A) (idS G) t)) :=
    @Build_TmP G (subP B (consP (A := ClosedC A) (idS G) t))
      (fun g h k => match pv t g h k return pV B g h with
                    | sex _ _ p v => pv b (pair g (fst p)) (pair h (snd p)) (sconj k v)
                    end).
End ClosedC_elim.

(** ** [●_e] *)

Definition ClosedE {G} (A : TyR G) : TyG G :=
  @Build_TyG G (fun g => Sg (E A g) (C A g)) (fun g => pair (E0 A g) (C0 A g (E0 A g)))
    (fun g h p => V A g h (fst p) (snd p)).

Definition boxCE {G} {A : TyR G} (a : TmR G A) : TmG G (ClosedE A) :=
  @Build_TmG G (ClosedE A) (fun g h => pair (te a g) (tc a g h)) (fun g h k => tv a g h k).

Section ClosedE_elim.
  Context {G : Ctx} {A : TyR G} (B : TyG (extG G (ClosedE A))).

  Definition boxSubE : Sub (extR G A) (extG G (ClosedE A)) :=
    consG (A := ClosedE A) (pR A) (boxCE (qR A)).

  Definition letboxE (t : TmG G (ClosedE A)) (b : TmG (extR G A) (subG B boxSubE))
    : TmG G (subG B (consG (A := ClosedE A) (idS G) t)) :=
    @Build_TmG G (subG B (consG (A := ClosedE A) (idS G) t))
      (fun g h => uc b (pair g (fst (uc t g h))) (pair h (snd (uc t g h))))
      (fun g h k => uv b (pair g (fst (uc t g h))) (pair h (snd (uc t g h))) (sconj k (uv t g h k))).

  (** [●-β], by reflexivity. *)
  Lemma closedE_beta (a : TmR G A) (b : TmG (extR G A) (subG B boxSubE)) :
    letboxE (boxCE a) b = subtG b (consR (A := A) (idS G) a).
  Proof. reflexivity. Qed.
End ClosedE_elim.

(** Under [¶_e], [●_e A] has no erased layer: like every ghost type, all its
    elements agree there. *)
