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
    erased carrier is a single point plus the error point. *)
Definition IdGV {X : Type} (ac bc : X) (p : Pt) : SProp :=
  match p with
  | pt_ok => Squash (Id ac bc)
  | pt_err => sFalse
  end.

Definition IdG {G} (A : TyG G) (a b : TmG G A) : TyR G :=
  @Build_TyR G
    (fun g => Pt) (fun g => pt_err)
    (fun g _ => unit) (fun g _ => tt)
    (fun g h p _ => IdGV (uc a g h) (uc b g h) p).

Definition reflG {G} {A : TyG G} (a : TmG G A) : TmR G (IdG A a a) :=
  @Build_TmR G (IdG A a a) (fun g => pt_ok) (fun g h => tt) (fun g h k => squash refl).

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

  (** *** Relevant motive *)
  Section JR.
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
  End JR.

  (** *** Ghost motive *)
  Section JRG.
  Context (B : TyG G3) (d : TmG G1 (subG B reflSub)).

  Definition JcG (g : ce G) (h : cc G g) (ae be : E A g) (pe : EId ae be) (ac : C A g ae)
    : gC B (pair (pair (pair g ae) be) pe) :=
    match pe as pe0 return gC B (pair (pair (pair g ae) be) pe0) with
    | idval q =>
        match q as q0 in Id _ y return gC B (pair (pair (pair g ae) y) (idval q0)) with
        | refl => uc d (pair g ae) (pair h ac)
        end
    | iderr => gC0 B _
    end.

  Definition JvG (g : ce G) (h : cc G g) (k : cv G g h) (ae be : E A g) (pe : EId ae be)
    (ac : C A g ae) (bc : C A g be) (pc : unit) (av : V A g h ae ac)
    (pv : IdV (C A g) ac bc pe)
    : gV B (pair (pair (pair g ae) be) pe) (pair (pair (pair h ac) bc) pc) (JcG g h ae be pe ac).
  Proof.
    destruct pe as [q|].
    - destruct pc. destruct pv as [r]. destruct q. destruct r.
      exact (uv d (pair g ae) (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition J_G (a b : TmR G A) (p : TmR G (IdR A a b)) : TmG G (subG B (abpSub a b p)) :=
    @Build_TmG G (subG B (abpSub a b p))
      (fun g h => JcG g h (te a g) (te b g) (te p g) (tc a g h))
      (fun g h k => JvG g h k (te a g) (te b g) (te p g) (tc a g h) (tc b g h) (tc p g h)
                      (tv a g h k) (tv p g h k)).

  Lemma J_G_beta (a : TmR G A) : J_G a a (reflR a) = subtG d (consR (idS G) a).
  Proof. reflexivity. Qed.
  End JRG.

  (** *** Propositional motive *)
  Section JRP.
  Context (B : TyP G3) (d : TmP G1 (subP B reflSub)).

  Definition JvP (g : ce G) (h : cc G g) (k : cv G g h) (ae be : E A g) (pe : EId ae be)
    (ac : C A g ae) (bc : C A g be) (pc : unit) (av : V A g h ae ac)
    (pv : IdV (C A g) ac bc pe)
    : pV B (pair (pair (pair g ae) be) pe) (pair (pair (pair h ac) bc) pc).
  Proof.
    destruct pe as [q|].
    - destruct pc. destruct pv as [r]. destruct q. destruct r.
      exact (TmP_proj d (pair g ae) (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition J_P (a b : TmR G A) (p : TmR G (IdR A a b)) : TmP G (subP B (abpSub a b p)) :=
    @Build_TmP G (subP B (abpSub a b p))
      (fun g h k => JvP g h k (te a g) (te b g) (te p g) (tc a g h) (tc b g h) (tc p g h)
                      (tv a g h k) (tv p g h k)).
  End JRP.
End J.

(** ** [J] for a ghost type

    Identities on a ghost type have erased carrier [Pt]: a single point
    and the error point. So [J] needs no transport in the erased layer.
    In the validity layer the contracted path is untruncated and
    eliminated. *)

Section JGhost.
  Context {G : Ctx} (A : TyG G).

  Let G1 := extG G A.
  Let A1 := subG A (pG A).
  Let G2 := extG G1 A1.
  Let x2 : TmG G2 (subG A1 (pG A1)) := subtG (qG A) (pG A1).
  Let y2 : TmG G2 (subG A1 (pG A1)) := qG A1.
  Let I2 : TyR G2 := IdG (subG A1 (pG A1)) x2 y2.
  Let G3 := extR G2 I2.

  Let sigma1 : Sub G1 G2 := consG (A := A1) (idS G1) (qG A).
  Definition reflSubG : Sub G1 G3 := consR (A := I2) sigma1 (reflG (qG A)).
  Definition abpSubG (a b : TmG G A) (p : TmR G (IdG A a b)) : Sub G G3 :=
    consR (A := I2) (consG (A := A1) (consG (A := A) (idS G) a) b) p.

  Section JGR.
  Context (B : TyR G3) (d : TmR G1 (subR B reflSubG)).

  Definition JGe (g : ce G) (pe : Pt) : E B (pair g pe) :=
    match pe as pe0 return E B (pair g pe0) with
    | pt_ok => te d g
    | pt_err => E0 B _
    end.

  Definition JGc (g : ce G) (h : cc G g) (pe : Pt) (ac : gC A g) : C B (pair g pe) (JGe g pe) :=
    match pe as pe0 return C B (pair g pe0) (JGe g pe0) with
    | pt_ok => tc d g (pair h ac)
    | pt_err => C0 B _ _
    end.

  Definition JGv (g : ce G) (h : cc G g) (k : cv G g h) (pe : Pt) (ac bc : gC A g) (pc : unit)
    (av : gV A g h ac) (pv : IdGV ac bc pe)
    : V B (pair g pe) (pair (pair (pair h ac) bc) pc) (JGe g pe) (JGc g h pe ac).
  Proof.
    destruct pe.
    - destruct pc. destruct pv as [r]. destruct r.
      exact (tv d g (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition JGhostR (a b : TmG G A) (p : TmR G (IdG A a b)) : TmR G (subR B (abpSubG a b p)) :=
    @Build_TmR G (subR B (abpSubG a b p))
      (fun g => JGe g (te p g))
      (fun g h => JGc g h (te p g) (uc a g h))
      (fun g h k => JGv g h k (te p g) (uc a g h) (uc b g h) (tc p g h) (uv a g h k) (tv p g h k)).

  Lemma JGhostR_beta (a : TmG G A) : JGhostR a a (reflG a) = subtR d (consG (idS G) a).
  Proof. reflexivity. Qed.
  End JGR.

  Section JGG.
  Context (B : TyG G3) (d : TmG G1 (subG B reflSubG)).

  Definition JGGc (g : ce G) (h : cc G g) (pe : Pt) (ac : gC A g) : gC B (pair g pe) :=
    match pe as pe0 return gC B (pair g pe0) with
    | pt_ok => uc d g (pair h ac)
    | pt_err => gC0 B _
    end.

  Definition JGGv (g : ce G) (h : cc G g) (k : cv G g h) (pe : Pt) (ac bc : gC A g) (pc : unit)
    (av : gV A g h ac) (pv : IdGV ac bc pe)
    : gV B (pair g pe) (pair (pair (pair h ac) bc) pc) (JGGc g h pe ac).
  Proof.
    destruct pe.
    - destruct pc. destruct pv as [r]. destruct r.
      exact (uv d g (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition JGhostG (a b : TmG G A) (p : TmR G (IdG A a b)) : TmG G (subG B (abpSubG a b p)) :=
    @Build_TmG G (subG B (abpSubG a b p))
      (fun g h => JGGc g h (te p g) (uc a g h))
      (fun g h k => JGGv g h k (te p g) (uc a g h) (uc b g h) (tc p g h) (uv a g h k) (tv p g h k)).

  Lemma JGhostG_beta (a : TmG G A) : JGhostG a a (reflG a) = subtG d (consG (idS G) a).
  Proof. reflexivity. Qed.
  End JGG.

  Section JGP.
  Context (B : TyP G3) (d : TmP G1 (subP B reflSubG)).

  Definition JGPv (g : ce G) (h : cc G g) (k : cv G g h) (pe : Pt) (ac bc : gC A g) (pc : unit)
    (av : gV A g h ac) (pv : IdGV ac bc pe)
    : pV B (pair g pe) (pair (pair (pair h ac) bc) pc).
  Proof.
    destruct pe.
    - destruct pc. destruct pv as [r]. destruct r.
      exact (TmP_proj d g (pair h ac) (sconj k av)).
    - destruct pv.
  Defined.

  Definition JGhostP (a b : TmG G A) (p : TmR G (IdG A a b)) : TmP G (subP B (abpSubG a b p)) :=
    @Build_TmP G (subP B (abpSubG a b p))
      (fun g h k => JGPv g h k (te p g) (uc a g h) (uc b g h) (tc p g h) (uv a g h k) (tv p g h k)).
  End JGP.
End JGhost.
