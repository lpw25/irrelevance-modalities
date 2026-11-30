(** * Extension types, the open modality for [P_erase], and [exfalso]. *)

From IGTT Require Import Prelude Base Pi Universes Rules Id.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** [exfalso]

    Proofs of [𝟎] have only a validity component. [exfalso] returns the
    error points in the erased and contracted layers; its validity comes
    from the proof of [sFalse]. In phase c, where [𝟎] is inhabited, it is
    just the error point. *)

Definition exfalsoR {G} (B : TyR G) (t : TmP G (ElP (@zero G))) : TmR G B :=
  @Build_TmR G B (fun g => E0 B g) (fun g h => C0 B g (E0 B g))
    (fun g h k => sFalse_elimS (pv t g h k)).

Definition exfalsoG {G} (B : TyG G) (t : TmP G (ElP (@zero G))) : TmG G B :=
  @Build_TmG G B (fun g h => gC0 B g) (fun g h k => sFalse_elimS (pv t g h k)).

(** ** Extension types for [P_contract]

    [{A | ¶_c ↪ a}] is a proposition: its validity is the validity of the
    boundary [a], which is only given in phase c. *)

Definition ExtC {G} (A : TyR G) (a : TmRC (toC G) (toRC A)) : TyP G :=
  @Build_TyP G (fun g h => V A g h (ke a g) (kc a g h)).

(** [Ext-Intro]: the premise [Γ; ¶_c ⊢ t ≡ a] is an equation in phase c. *)
Definition inSC {G} {A : TyR G} {a : TmRC (toC G) (toRC A)} (t : TmR G A) (H : tmRC t = a)
  : TmP G (ExtC A a) :=
  @Build_TmP G (ExtC A a)
    (fun g h k => match H in _ = a' return V A g h (ke a' g) (kc a' g h) with
                  | eq_refl => tv t g h k end).

(** [Ext-Elim]: the erased and contracted components come from the boundary. *)
Definition outSC {G} {A : TyR G} {a : TmRC (toC G) (toRC A)} (s : TmP G (ExtC A a)) : TmR G A :=
  @Build_TmR G A (ke a) (kc a) (fun g h k => pv s g h k).

(** [Ext-Irr], by reflexivity. *)
Lemma ext_irr_C {G} {A : TyR G} {a : TmRC (toC G) (toRC A)} (s : TmP G (ExtC A a)) :
  tmRC (outSC s) = a.
Proof. reflexivity. Qed.

(** [Ext-β] uses the premise. *)
Lemma ext_beta_C {G} {A : TyR G} {a : TmRC (toC G) (toRC A)} (t : TmR G A) (H : tmRC t = a) :
  outSC (inSC t H) = t.
Proof. apply Rules.eq_contracted_R. exact (eq_sym H). Qed.

(** ** Extension types for [P_erase]

    [{A | ¶_e ↪ a}] is a ghost type. The boundary only has an erased
    component. Elements keep their contracted data and validity. *)

Definition ExtE {G} (A : TyR G) (ae : forall g, E A g) : TyG G :=
  @Build_TyG G (fun g => C A g (ae g)) (fun g => C0 A g (ae g))
    (fun g h c => V A g h (ae g) c).

Definition inSE {G} {A : TyR G} {ae : forall g, E A g} (t : TmR G A) (H : te t = ae)
  : TmG G (ExtE A ae) :=
  @Build_TmG G (ExtE A ae)
    (fun g h => match H in _ = a' return C A g (a' g) with eq_refl => tc t g h end)
    (fun g h k => match H in _ = a'
                  return V A g h (a' g) (match H in _ = a'' return C A g (a'' g) with
                                         | eq_refl => tc t g h end)
                  with eq_refl => tv t g h k end).

Definition outSE {G} {A : TyR G} {ae : forall g, E A g} (s : TmG G (ExtE A ae)) : TmR G A :=
  @Build_TmR G A ae (fun g h => uc s g h) (fun g h k => uv s g h k).

(** [Ext-Irr] for [P_erase]: in phase e only the erased component is
    visible, and it is the boundary. *)
Lemma ext_irr_E {G} {A : TyR G} {ae : forall g, E A g} (s : TmG G (ExtE A ae)) :
  te (outSE s) = ae.
Proof. reflexivity. Qed.

Lemma ext_beta_E {G} {A : TyR G} (t : TmR G A) : outSE (inSE t eq_refl) = t.
Proof. reflexivity. Qed.

Lemma ext_eta_E {G} {A : TyR G} {ae : forall g, E A g} (s : TmG G (ExtE A ae)) :
  inSE (outSE s) eq_refl = s.
Proof. reflexivity. Qed.

(** ** The open modality for [P_erase]

    [○_e A] is formed from an erased type, which exists only under [¶_e].
    It keeps the erased layer. Its contracted family is trivial and its
    validity is trivial.

    [○_e-η] needs unit-eta: two elements with the same erased component may
    differ in their contracted [unit]. We prove it with the propositional
    eta of [unit]. In the paper's target, which has unit-eta, it is
    judgemental. *)

Record TyE (G : Ctx) : Type := { eE : ce G -> Type; eE0 : forall g, eE g }.
Arguments eE {G}. Arguments eE0 {G}.

Definition toE {G} (A : TyR G) : TyE G := @Build_TyE G (E A) (E0 A).

Definition OpenE {G} (A : TyE G) : TyR G :=
  @Build_TyR G (eE A) (eE0 A) (fun _ _ => unit) (fun _ _ => tt) (fun _ _ _ _ => sTrue).

Definition boxE {G} {A : TyE G} (ae : forall g, eE A g) : TmR G (OpenE A) :=
  @Build_TmR G (OpenE A) ae (fun _ _ => tt) (fun _ _ _ => sI).

Definition unboxE {G} {A : TyE G} (t : TmR G (OpenE A)) : forall g, eE A g := te t.

Lemma openE_beta {G} {A : TyE G} (ae : forall g, eE A g) : unboxE (boxE ae) = ae.
Proof. reflexivity. Qed.

Lemma unit_eta (u : unit) : u = tt.
Proof. now destruct u. Qed.

Lemma openE_eta_pointwise {G} {A : TyE G} (t : TmR G (OpenE A)) g h :
  tc (boxE (unboxE t)) g h = tc t g h.
Proof. symmetry. apply unit_eta. Qed.

(** Under [¶_e], [○_e A] and [A] have the same erased layer. *)
Lemma openE_restrict {G} (A : TyR G) : E (OpenE (toE A)) = E A.
Proof. reflexivity. Qed.

(** [H_e]: under [¶_c], [Id(○_e A, box a, box b)] and [Id(A, a, b)] have the
    same erased carrier and both have trivial contracted families, so they
    are the same type in phase c and [H_e] is the identity. *)
Lemma H_erase {G} (A : TyR G) (a b : TmR G A) :
  toRC (IdR (OpenE (toE A)) (boxE (A := toE A) (te a)) (boxE (A := toE A) (te b))) = toRC (IdR A a b).
Proof. reflexivity. Qed.
