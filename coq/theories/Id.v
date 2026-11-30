(** * Identity types.

    The erased carrier of [Id(A, a, b)] is the erased identity type between
    the erased components of [a] and [b]. Its contracted family is trivial.
    Its validity says the identity is not the error point and that the
    contracted components agree over it, truncated into [SProp].

    About unit-eta. The paper's model gives identities the contracted
    family [𝟏] and uses definitional eta for [𝟏]. Coq has no such type in
    [Type], so here the contracted component of an identity proof is a
    [unit] that need not be [tt]. That is harmless: it never matters in
    the erased or contracted layer, and in the validity layer (an [SProp])
    we may case on it, which is what [J] does below. *)

From IGTT Require Import Prelude Base Pi Universes Rules.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** Validity of an erased identity [p] between [(ae, ac)] and [(be, bc)]. *)
Definition IdV {X : Type} (Y : X -> Type) {ae be : X} (ac : Y ae) (bc : Y be) (p : EId ae be) : SProp :=
  match p with
  | idval q => Squash (Id (transport Y q ac) bc)
  | iderr => sFalse
  end.

Definition IdR {G} (A : TyR G) (a b : TmR G A) : TyR G :=
  @Build_TyR G
    (fun g => EId (te a g) (te b g)) (fun g => iderr)
    (fun g _ => unit) (fun g _ => tt)
    (fun g h p _ => IdV (C A g) (tc a g h) (tc b g h) p).

Definition reflR {G} {A : TyR G} (a : TmR G A) : TmR G (IdR A a a) :=
  @Build_TmR G (IdR A a a) (fun g => idval refl) (fun g h => tt) (fun g h k => squash refl).

(** Identity on a ghost type: ghost terms have no erased component, so the
    erased carrier is the erased identity type on [unit]. *)
Definition IdG {G} (A : TyG G) (a b : TmG G A) : TyR G :=
  @Build_TyR G
    (fun g => @EId unit tt tt) (fun g => iderr)
    (fun g _ => unit) (fun g _ => tt)
    (fun g h p _ => IdV (fun _ => gC A g) (uc a g h) (uc b g h) p).

Definition reflG {G} {A : TyG G} (a : TmG G A) : TmR G (IdG A a a) :=
  @Build_TmR G (IdG A a a) (fun g => idval refl) (fun g h => tt) (fun g h k => squash refl).

(** ** [H_c]

    [Id(○_c A, box a, box b)] and [Id(A, a, b)] have the same interpretation,
    so [H_c] is the identity and [H-β] is trivial. *)
Lemma H_contract {G} (A : TyR G) (a b : TmR G A) :
  IdR (OpenC (toRC A)) (boxC (tmRC a)) (boxC (tmRC b)) = IdR A a b.
Proof. reflexivity. Qed.

(** ** [J], for a relevant type *)

Section J.
  Context {G : Ctx} (A : TyR G).

  (** The context [Γ, x : A, y : A, p : Id(A, x, y)]. *)
  Let G1 := extR G A.
  Let A1 := subR A (pR A).
  Let G2 := extR G1 A1.
  Let x2 : TmR G2 (subR A1 (pR A1)) := subtR (qR A) (pR A1).
  Let y2 : TmR G2 (subR A1 (pR A1)) := qR A1.
  Let G3 := extR G2 (IdR (subR A1 (pR A1)) x2 y2).

  (** [z ↦ (z, z, refl z)] and [(a, b, p)]. *)
  Let sigma1 : Sub G1 G2 := consR (A := A1) (idS G1) (qR A).
  Definition reflSub : Sub G1 G3 := consR (A := IdR (subR A1 (pR A1)) x2 y2) sigma1 (reflR (qR A)).
  Definition abpSub (a b : TmR G A) (p : TmR G (IdR A a b)) : Sub G G3 :=
    consR (A := IdR (subR A1 (pR A1)) x2 y2) (consR (A := A1) (consR (A := A) (idS G) a) b) p.

  Context (B : TyR G3) (d : TmR G1 (subR B reflSub)).

  Definition Je (g : ce G) (ae be : E A g) (pe : EId ae be)
    : E B (pair (pair (pair g ae) be) pe) :=
    match pe as pe0 return E B (pair (pair (pair g ae) be) pe0) with
    | idval q =>
        match q as q0 in Id _ y return E B (pair (pair (pair g ae) y) (idval q0)) with
        | refl => te d (pair g ae)
        end
    | iderr => E0 B _
    end.

  Definition Jc (g : ce G) (h : cc G g) (ae be : E A g) (pe : EId ae be) (ac : C A g ae)
    : C B (pair (pair (pair g ae) be) pe) (Je g ae be pe) :=
    match pe as pe0 return C B (pair (pair (pair g ae) be) pe0) (Je g ae be pe0) with
    | idval q =>
        match q as q0 in Id _ y
              return C B (pair (pair (pair g ae) y) (idval q0)) (Je g ae y (idval q0)) with
        | refl => tc d (pair g ae) (pair h ac)
        end
    | iderr => C0 B _ _
    end.

  (** Validity is built in [SProp]: by cases on the erased path, then on
      the contracted [unit] (this is where unit-eta is used, propositionally),
      then by path induction on the erased path and on the untruncated
      contracted path. *)
  Definition Jv (g : ce G) (h : cc G g) (k : cv G g h) (ae be : E A g) (pe : EId ae be)
    (ac : C A g ae) (bc : C A g be) (pc : unit) (av : V A g h ae ac)
    (pv : IdV (C A g) ac bc pe)
    : V B (pair (pair (pair g ae) be) pe) (pair (pair (pair h ac) bc) pc)
        (Je g ae be pe) (Jc g h ae be pe ac).
  Proof.
    destruct pe as [q|].
    - destruct pc. destruct pv as [r]. destruct q. destruct r.
      exact (tv d (pair g ae) (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition J (a b : TmR G A) (p : TmR G (IdR A a b)) : TmR G (subR B (abpSub a b p)) :=
    @Build_TmR G (subR B (abpSub a b p))
      (fun g => Je g (te a g) (te b g) (te p g))
      (fun g h => Jc g h (te a g) (te b g) (te p g) (tc a g h))
      (fun g h k => Jv g h k (te a g) (te b g) (te p g) (tc a g h) (tc b g h) (tc p g h)
                      (tv a g h k) (tv p g h k)).

  (** [Id-β] holds by reflexivity. *)
  Lemma J_beta (a : TmR G A) : J a a (reflR a) = subtR d (consR (idS G) a).
  Proof. reflexivity. Qed.
End J.
