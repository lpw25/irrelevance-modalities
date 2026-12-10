(** * The translation of SepTT into the target theory.

    Three functions, one per layer:
    - [E t]: the erased component, in the erased context [Γₑ]. SepTT
      variable [n] is target variable [n].
    - [C t]: the contracted component, in the contracted context [Γ_c].
      SepTT variable [n] has its erased part at [2n+1] and its contracted
      part at [2n].
    - [V t]: the validity component, in the valid context [Γ_v]. SepTT
      variable [n] has parts at [3n+2] (erased), [3n+1] (contracted) and
      [3n] (validity).

    Every SepTT variable has a component in every layer. Propositional
    variables have erased and contracted components of type [unit]. This
    uniformity is what the target's unit-η pays for. The code of [ℙ] is a
    relevant code with erased carrier [unit] and contracted fibre [SProp]:
    a proposition is data (its code) only in the contracted layer. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax TSyntax.

(** ** Target combinators *)

Definition tApp2 f a b := tApp (tApp f a) b.
Definition tApp3 f a b c := tApp (tApp2 f a b) c.

(** Codes of relevant types: [⟨E, e₀, C, c₀⟩]. *)
Definition mkT E e0 C c0 := tPair E (tPair e0 (tPair C c0)).
Definition cE a := tFst a.
Definition ce0 a := tFst (tSnd a).
Definition cC a := tFst (tSnd (tSnd a)).
Definition cc0 a := tSnd (tSnd (tSnd a)).

Definition TCodeTy (i : nat) : ttm :=
  tSig (tSort (TU i)) (tSig (tV 0) (tSig (tPi (tV 1) (tSort (TU i))) (tPi (tV 2) (tApp (tV 1) (tV 0))))).

Definition codeTy (k : kind) : ttm :=
  match k with kT i => TCodeTy i | kP => tUnit end.

(** The type of validity predicates for a code [a] of sort [k]. *)
Definition PredTy (k : kind) (a : ttm) : ttm :=
  match k with
  | kT _ => tPi (cE a) (tPi (tApp (cC (twk a)) (tV 0)) (tSort TS))
  | kP => tSort TS
  end.

(** Decoding, by sort. *)
Definition Ele (k : kind) (a : ttm) : ttm := match k with kT _ => cE a | _ => tUnit end.
Definition Elc (k : kind) (a x : ttm) : ttm :=
  match k with kT _ => tApp (cC a) x | kP => tUnit end.
Definition erre (k : kind) (a : ttm) : ttm := match k with kT _ => ce0 a | _ => tTt end.
Definition errc (k : kind) (a x : ttm) : ttm :=
  match k with kT _ => tApp (cc0 a) x | kP => tTt end.
Definition Elv (k : kind) (p x y : ttm) : ttm :=
  match k with kT _ => tApp2 p x y | kP => p end.

(** The trivial validity predicate, by sort. *)
Definition truePred (k : kind) : ttm :=
  match k with kT _ => tLam (tLam tTop) | kP => tTop end.

Definition isT (k : kind) : bool := match k with kT _ => true | _ => false end.
Definition isP (k : kind) : bool := match k with kP => true | _ => false end.

Definition plus k : nat -> nat := fun n => k + n.

(** ** Embeddings between the layers' index spaces *)

Definition ece (n : nat) : nat := S (n + n).
Definition eve (n : nat) : nat := S (S (n + n + n)).
Fixpoint evc (m : nat) : nat :=
  match m with 0 => 1 | 1 => 2 | S (S m) => S (S (S (evc m))) end.

(** ** The erased layer *)

Definition errT (i : nat) : ttm := mkT tUnit tTt (tLam tUnit) (tLam tTt).

(** Renaming for the contracted family of a Π-code: under binders
    [f, a, c], the codomain's own variable is [a]. *)
Definition rfac : nat -> nat := fun n => match n with 0 => 1 | S n => S (S (S n)) end.
Definition rgc : nat -> nat := fun n => match n with 0 => 1 | S n => S (S n) end.

Definition piE (kA kB : kind) (EA EB : ttm) : ttm :=
  match kB with
  | kT _ =>
      mkT (tPi (Ele kA EA) (Ele kB EB))
          (tLam (erre kB EB))
          (tLam (tPi (Ele kA (twk EA))
                     (tPi (Elc kA (tren (plus 2) EA) (tV 0))
                          (Elc kB (tren rfac EB) (tApp (tV 2) (tV 1))))))
          (tLam (tLam (tLam (errc kB (tren rfac EB) (tApp (tV 2) (tV 1))))))
  | kP => tTt
  end.

(** [∀] is an intersection: its erased code is that of the codomain at
    the domain's error point. The formation premise makes this the code of
    the codomain at every point. *)
Definition fallE (kA : kind) (EA EB : ttm) : ttm := tinst EB (erre kA EA).

Definition EIdTy (kA : kind) (EA Ea Eb : ttm) : ttm :=
  match kA with kT _ => tSum (tId (Ele kA EA) Ea Eb) tUnit | _ => tSum tUnit tUnit end.

(** [Param(I)] into [tsort k]: its elements have a single erased code (the
    common shape) and, over the erased and contracted parts of the index, a
    validity predicate for it. *)
Definition codeErr (k : kind) : ttm := match k with kT i => errT i | kP => tTt end.
Definition predErr (k : kind) : ttm := match k with kT _ => tLam (tLam tTop) | kP => tTop end.
Definition paramE (kI k : kind) (EI : ttm) : ttm :=
  mkT (codeTy k) (codeErr k)
      (tLam (tPi (Ele kI (twk EI)) (tPi (Elc kI (tren (plus 2) EI) (tV 0)) (PredTy k (tV 2)))))
      (tLam (tLam (tLam (predErr k)))).

(** ** [J]

    Each layer of [J] is an instance of a fixed generic term, written over
    a closed context of variables (see [SoundJ] for their types):
    the code [X] of [A], the motive [f] and the base case [g] as
    λ-abstractions, the endpoints [a], [b], the proof [e], and in the later
    layers their contracted and validity components. The instance is a
    substitution [sl l] of the list [l] of components. *)

Fixpoint sl (l : list ttm) : nat -> ttm :=
  match l with [] => fun _ => tTt | x :: l => scons x (sl l) end.

Definition tApp9 F a1 a2 a3 a4 a5 a6 a7 a8 a9 :=
  tApp (tApp (tApp (tApp (tApp (tApp (tApp (tApp (tApp F a1) a2) a3) a4) a5) a6) a7) a8) a9.

(** The erased layer, over [e, b, a, g, f, X]. *)
Definition JEgen (kA kB : kind) : ttm :=
  tCase (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))
        (if isT kA then tJ (Ele kB (tApp3 (tV 7) (tV 5) (tV 1) (tInl (tV 0)))) (tApp (tV 4) (tV 3)) (tV 0)
         else tApp (tV 4) (tV 3))
        (erre kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0))))
        (tV 0).
Definition JE kA kB f g a b e := tsubst (sl [e; b; a; g; f]) (JEgen kA kB).

(** ** [H]

    Structural path induction is [J] with the motive and the base case at
    the fixed endpoint [a] only: the target [J] is based. Each layer is an
    instance of a generic term like those of [J], with a two-argument motive
    [f] over [y] and a path from [a] to [y] (the motive of [J] at [x := a]),
    and the base case a single value [u] at [a] (in the later layers, with
    its contracted part [hu] and its validity [ku]). *)

(** The erased layer, over [e, b, u, f, a, X]. *)
Definition HEgen (kA kB : kind) : ttm :=
  tCase (Ele kB (tApp2 (tV 4) (tV 2) (tV 0)))
        (if isT kA then tJ (Ele kB (tApp2 (tV 6) (tV 1) (tInl (tV 0)))) (tV 3) (tV 0) else tV 3)
        (erre kB (tApp2 (tV 4) (tV 2) (tInr (tV 0))))
        (tV 0).
Definition HE kA kB f u a b e := tsubst (sl [e; b; u; f; a]) (HEgen kA kB).

(** ** Dependent pairs and sums in the erased layer

    A [Σ] keeps only its relevant components in the erased layer; its
    contracted family is the [Σ] of its components' contracted families.
    The erased carrier of a relevant sum is the target sum, whose error
    point is [inl] of the left error point (the error point need not be
    invalid); the contracted family is defined by cases. *)

Definition sigE (kA kB : kind) (EA EB : ttm) : ttm :=
  match ksig kA kB with
  | kT _ =>
      mkT (tSig (Ele kA EA) (Ele kB EB))
          (tPair (erre kA EA) (erre kB (tinst EB (erre kA EA))))
          (tLam (tSig (Elc kA (twk EA) (tFst (tV 0)))
                      (Elc kB (tsubst (scons (tFst (tV 1)) (fun n => tV (S (S n)))) EB) (tSnd (tV 1)))))
          (tLam (tPair (errc kA (twk EA) (tFst (tV 0)))
                       (errc kB (tsubst (scons (tFst (tV 0)) (fun n => tV (S n))) EB) (tSnd (tV 0)))))
  | kP => tTt
  end.

(** The contracted family of a relevant sum, over its erased carrier. *)
Definition sumCF (k : kind) (EA EB : ttm) : ttm :=
  tLam (tCase (tSort (TU (lvl k))) (Elc k (tren (plus 2) EA) (tV 0)) (Elc k (tren (plus 2) EB) (tV 0)) (tV 0)).

Definition sumE (k : kind) (EA EB : ttm) : ttm :=
  match k with
  | kT _ =>
      mkT (tSum (Ele k EA) (Ele k EB)) (tInl (erre k EA)) (sumCF k EA EB)
          (tLam (tCase (tApp (tren (plus 2) (sumCF k EA EB)) (tV 0))
                       (errc k (tren (plus 2) EA) (tV 0)) (errc k (tren (plus 2) EB) (tV 0)) (tV 0)))
  | kP => tTt
  end.

Fixpoint E (t : tm) : ttm :=
  match t with
  | tvar n => tV n
  | tsort (kT i) => mkT (TCodeTy i) (errT i) (tLam (PredTy (kT i) (tV 0))) (tLam (tLam (tLam tTop)))
  | tsort kP => mkT tUnit tTt (tLam (tSort TS)) (tLam tTop)
  | tpi kA kB A B => piE kA kB (E A) (E B)
  | tlam kB A b => if isT kB then tLam (E b) else tTt
  | tapp kB f a => if isT kB then tApp (E f) (E a) else tTt
  | tunit | tstar | tempty => tTt
  | texfalso kB B a => erre kB (E B)
  | tid kA A a b => mkT (EIdTy kA (E A) (E a) (E b)) (tInr tTt) (tLam tUnit) (tLam tTt)
  | trefl kA a => tInl (if isT kA then tRefl else tTt)
  | Syntax.tJ kA kB A B d a b e => JE kA kB (tLam (tLam (tLam (E B)))) (tLam (E d)) (E a) (E b) (E e)
  | tH kA kC A C' d a b e => HE kA kC (tLam (tLam (E C'))) (E d) (E a) (E b) (E e)
  | topen kA A => E A
  | tbox a => E a
  | tunbox a => E a
  | tclosed kA A => tTt
  | tcbox a => tTt
  (* [letbox] is its body at the error point of the annotation *)
  | tletbox kA _ A _ _ b => tsubst (scons (erre kA (E A)) tV) (E b)
  | tfall kA _ A B => fallE kA (E A) (E B)
  | Syntax.tLam kA _ A b => fallE kA (E A) (E b)
  | Syntax.tinst _ f a => E f
  | tunitT => errT 0
  | tstarT => tTt
  | tsig kA kB A B => sigE kA kB (E A) (E B)
  | tpair kA kB a b => if isT (ksig kA kB) then tPair (E a) (E b) else tTt
  | tfst kA kB p => if isT kA then tFst (E p) else tTt
  | tsnd kA kB p => if isT kB then tSnd (E p) else tTt
  | tsum k A B => sumE k (E A) (E B)
  | tinl k a => if isT k then tInl (E a) else tTt
  | tinr k b => if isT k then tInr (E b) else tTt
  | tcase k kC A B C' l r s => if isT kC then tCase (Ele kC (E C')) (E l) (E r) (E s) else tTt
  (* ♭ and ♯ are the identity; [let] is substitution *)
  | tflat _ A => E A
  | tfint a => E a
  | tflet _ _ _ _ M N => tsubst (scons (E M) tV) (E N)
  | tsharp _ A => E A
  | tsint a => E a
  | tsel M => E M
  (* [coe] moves only validity; [∃] is [B] at the error point of [A], like [∀];
     [unpack] is its body at the error point, with the scrutinee for [x] *)
  | tcoe _ _ _ _ _ _ _ v => E v
  | texists kA _ A B => fallE kA (E A) (E B)
  | tpack _ _ _ t => E t
  | tunpack kA _ _ A _ _ c s => tsubst (scons (E s) (scons (erre kA (E A)) tV)) (E c)
  (* [Param(I)]: one erased code; [λᵖi.T] is [T] at the error point of [I],
     like [Λ]; application keeps the erased code *)
  | tparam kI k X => paramE kI k (E X)
  | tplam kI _ X T => fallE kI (E X) (E T)
  | tpapp _ _ F _ => E F
  end.

(** ** The contracted layer *)

Definition Ec (t : tm) : ttm := tren ece (E t).

(** Renamings for the validity predicate of a Π-code: [CB]'s own
    variables [x_e, x_c] become [a, c] under the binders of the predicate. *)
Definition rC (k : nat) : nat -> nat :=
  fun n => match n with 0 => 1 | 1 => 2 | S (S m) => k + m end.

Definition piC (kA kB : kind) (EcA CA CB : ttm) : ttm :=
  match kB with
  | kT _ =>
      tLam (tLam (tPi (Ele kA (tren (plus 2) EcA))
        (tPi (Elc kA (tren (plus 3) EcA) (tV 0))
          (tPi (Elv kA (tren (plus 4) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 5) CB) (tApp (tV 4) (tV 2)) (tApp2 (tV 3) (tV 2) (tV 1)))))))
  | kP =>
      tPi (Ele kA EcA)
        (tPi (Elc kA (twk EcA) (tV 0))
          (tPi (Elv kA (tren (plus 2) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 3) CB) tTt tTt)))
  end.

(** The validity predicate of a [∀]-code: an element is valid at every
    point of the domain, with the codomain's predicate at that point. *)
Definition fallC (kA kB : kind) (EcA CA CB : ttm) : ttm :=
  match kB with
  | kT _ =>
      tLam (tLam (tPi (Ele kA (tren (plus 2) EcA))
        (tPi (Elc kA (tren (plus 3) EcA) (tV 0))
          (tPi (Elv kA (tren (plus 4) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 5) CB) (tV 4) (tV 3))))))
  | kP =>
      tPi (Ele kA EcA)
        (tPi (Elc kA (twk EcA) (tV 0))
          (tPi (Elv kA (tren (plus 2) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 3) CB) tTt tTt)))
  end.

(** Transport along [q] in a family [Fam] that binds [y]. *)
Definition transp (Fam q u : ttm) : ttm :=
  tJ (tren (fun n => match n with 0 => 1 | S n => S (S n) end) Fam) u q.

Definition idC (kA : kind) (EcA Eca Ecb Ca Cb : ttm) : ttm :=
  let ok :=
    match kA with
    | kT _ =>
        tSq (tId (Elc kA (tren (plus 3) EcA) (tren (plus 3) Ecb))
                 (transp (Elc kA (tren (plus 4) EcA) (tV 0)) (tV 0) (tren (plus 3) Ca))
                 (tren (plus 3) Cb))
    | kP => tTop
    end in
  tLam (tLam (tCase (tSort TS) ok tBot (tV 1))).

(** Instantiate the bound variable (contracted part at [0], erased part at
    [1]) with the error point of its type; used for [Λ]. *)
Definition errsub (kA : kind) (EcA : ttm) : nat -> ttm :=
  scons (errc kA EcA (erre kA EcA)) (scons (erre kA EcA) tV).

(** The contracted layer, over [h, ca, e, b, a, g, f, X]. *)
Definition JCgen (kA kB : kind) : ttm :=
  tCase (Elc kB (tApp3 (tV 7) (tV 5) (tV 4) (tV 0)) (JE kA kB (tV 7) (tV 6) (tV 5) (tV 4) (tV 0)))
        (if isT kA then
           tJ (Elc kB (tApp3 (tV 9) (tV 7) (tV 1) (tInl (tV 0))) (JE kA kB (tV 9) (tV 8) (tV 7) (tV 1) (tInl (tV 0))))
              (tApp2 (tV 1) (tV 5) (tV 2)) (tV 0)
         else tApp2 (tV 1) (tV 5) (tV 2))
        (errc kB (tApp3 (tV 7) (tV 5) (tV 4) (tInr (tV 0))) (JE kA kB (tV 7) (tV 6) (tV 5) (tV 4) (tInr (tV 0))))
        (tV 2).
Definition JC kA kB f g a b e ca h := tsubst (sl [h; ca; e; b; a; g; f]) (JCgen kA kB).

(** The contracted layer of [H], over [hu, e, b, u, f, a, X]. *)
Definition HCgen (kA kB : kind) : ttm :=
  tCase (Elc kB (tApp2 (tV 5) (tV 3) (tV 0)) (HE kA kB (tV 5) (tV 4) (tV 6) (tV 3) (tV 0)))
        (if isT kA then
           tJ (Elc kB (tApp2 (tV 7) (tV 1) (tInl (tV 0))) (HE kA kB (tV 7) (tV 6) (tV 8) (tV 1) (tInl (tV 0))))
              (tV 1) (tV 0)
         else tV 1)
        (errc kB (tApp2 (tV 5) (tV 3) (tInr (tV 0))) (HE kA kB (tV 5) (tV 4) (tV 6) (tV 3) (tInr (tV 0))))
        (tV 1).
Definition HC kA kB f u a b e hu := tsubst (sl [hu; e; b; u; f; a]) (HCgen kA kB).

(** The validity predicates of [Σ] and sums. [CB] lives in the context
    extended by the first component's contracted and erased parts. A
    conjunction of strict propositions is a [Σ] in [SProp]. *)
Definition sigC (kA kB : kind) (CA CB : ttm) : ttm :=
  match ksig kA kB with
  | kT _ =>
      tLam (tLam (tSig (Elv kA (tren (plus 2) CA) (tFst (tV 1)) (tFst (tV 0)))
        (Elv kB (tsubst (scons (tFst (tV 1)) (scons (tFst (tV 2)) (fun n => tV (3 + n)))) CB) (tSnd (tV 2)) (tSnd (tV 1)))))
  | kP => tSig (Elv kA CA tTt tTt) (Elv kB (tsubst (scons tTt (scons tTt (fun n => tV (S n)))) CB) tTt tTt)
  end.

Definition sumC (k : kind) (EcA EcB CA CB : ttm) : ttm :=
  match k with
  | kT _ =>
      tLam (tLam (tApp (tCase (tPi (tApp (tren (plus 3) (sumCF k EcA EcB)) (tV 0)) (tSort TS))
                              (tLam (Elv k (tren (plus 4) CA) (tV 1) (tV 0)))
                              (tLam (Elv k (tren (plus 4) CB) (tV 1) (tV 0))) (tV 1)) (tV 0)))
  | kP => tTop
  end.

(** [case] with the scrutinee a fresh variable [z]: the result's type in
    the motive of the contracted and validity layers mentions it. *)
Definition caseT0 (k kC : kind) (A B C' l r : tm) : tm :=
  tcase k kC (Syntax.wk A) (Syntax.wk B) (ren (Syntax.upr S) C') (ren (Syntax.upr S) l) (ren (Syntax.upr S) r) (tvar 0).

(** The contracted layer of [case] on a relevant sum, by cases on the
    scrutinee's erased part; the branches take its contracted part. *)
Definition caseCrel (k kC : kind) (EcA EcB EcC EcT0 Cl Cr Ecs Cs : ttm) : ttm :=
  tApp (tCase (tPi (tApp (tren (plus 1) (sumCF k EcA EcB)) (tV 0)) (Elc kC EcC EcT0)) (tLam Cl) (tLam Cr) Ecs) Cs.

(** The validity predicate of an [∃]-code: an element is valid when it
    satisfies the predicate of [B] at some valid point of [A] (truncated). *)
Definition existsC (kA kB : kind) (EcA CA CB : ttm) : ttm :=
  match kB with
  | kT _ =>
      tLam (tLam (tSq (tSig (Ele kA (tren (plus 2) EcA))
        (tSig (Elc kA (tren (plus 3) EcA) (tV 0))
          (tSig (Elv kA (tren (plus 4) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 5) CB) (tV 4) (tV 3)))))))
  | kP =>
      tSq (tSig (Ele kA EcA)
        (tSig (Elc kA (twk EcA) (tV 0))
          (tSig (Elv kA (tren (plus 2) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 3) CB) tTt tTt))))
  end.

(** The body of [unpack] at the error point of [A] in the contracted layer,
    with the scrutinee's parts for [x]. *)
Definition unpackCsub (kA : kind) (EcA Ecs Cs : ttm) : nat -> ttm :=
  scons Cs (scons Ecs (scons (errc kA EcA (erre kA EcA)) (scons (erre kA EcA) tV))).

Fixpoint C (t : tm) : ttm :=
  match t with
  | tvar n => tV (n + n)
  | tsort _ => tLam (tLam tTop)
  | tpi kA kB A B => piC kA kB (Ec A) (C A) (C B)
  | tlam kB A b => if isP kB then tTt else tLam (tLam (C b))
  | tapp kB f a => if isP kB then tTt else tApp2 (C f) (Ec a) (C a)
  | tunit => tTop
  | tempty => tBot
  | tstar => tTt
  | texfalso kB B a => errc kB (Ec B) (erre kB (Ec B))
  | tid kA A a b => idC kA (Ec A) (Ec a) (Ec b) (C a) (C b)
  | trefl kA a => tTt
  | Syntax.tJ kA kB A B d a b e =>
      JC kA kB (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))) (Ec a) (Ec b) (Ec e) (C a) (tLam (tLam (C d)))
  | tH kA kC A C' d a b e =>
      HC kA kC (tren ece (tLam (tLam (E C')))) (Ec d) (Ec a) (Ec b) (Ec e) (C d)
  | topen kA A => truePred kA
  | tbox a => C a
  | tunbox a => C a
  | tclosed kA A =>
      tSq (tSig (Ele kA (Ec A)) (tSig (Elc kA (twk (Ec A)) (tV 0)) (Elv kA (tren (plus 2) (C A)) (tV 1) (tV 0))))
  | tcbox a => tTt
  | tletbox kA _ A B a b => tsubst (errsub kA (Ec A)) (C b)
  | tfall kA kB A B => fallC kA kB (Ec A) (C A) (C B)
  | Syntax.tLam kA _ A b => tsubst (errsub kA (Ec A)) (C b)
  | Syntax.tinst _ f a => C f
  | tunitT => tLam (tLam tTop)
  | tstarT => tTt
  | tsig kA kB A B => sigC kA kB (C A) (C B)
  | tpair kA kB a b => if isP (ksig kA kB) then tTt else tPair (C a) (C b)
  | tfst kA kB p => if isP kA then tTt else tFst (C p)
  | tsnd kA kB p => if isP kB then tTt else tSnd (C p)
  | tsum k A B => sumC k (Ec A) (Ec B) (C A) (C B)
  | tinl k a => if isT k then C a else tInl (C a)
  | tinr k b => if isT k then C b else tInr (C b)
  | tcase k kC A B C' l r s =>
      if isP kC then tTt
      else caseCrel k kC (Ec A) (Ec B) (Ec C') (Ec (caseT0 k kC A B C' l r)) (C l) (C r) (Ec s) (C s)
  | tflat _ A => C A
  | tfint a => C a
  | tflet _ _ _ _ M N => tsubst (scons (C M) (scons (Ec M) tV)) (C N)
  | tsharp _ A => C A
  | tsint a => C a
  | tsel M => C M
  | tcoe _ _ _ _ _ _ _ v => C v
  | texists kA kB A B => existsC kA kB (Ec A) (C A) (C B)
  | tpack _ _ _ t => C t
  | tunpack kA _ _ A _ _ c s => tsubst (unpackCsub kA (Ec A) (Ec s) (C s)) (C c)
  | tparam _ _ _ => tLam (tLam tTop)
  | tplam _ _ _ T => tLam (tLam (C T))
  | tpapp _ _ F a => tApp2 (C F) (Ec a) (C a)
  end.

(** ** The validity layer *)

Definition Ev (t : tm) : ttm := tren eve (E t).
Definition Cv (t : tm) : ttm := tren evc (C t).

(** [letbox] in the validity layer. For the closed proposition [●A] the
    witness [⟨a_e, a_c, a_v⟩] is extracted from the truncation, and the
    body's validity is used at the witness (retyped at the error point by
    the constancy premise). *)
Definition lbVsub : nat -> ttm :=
  scons (tSnd (tSnd (tV 0))) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (S n)))).

(** The validity layer, over
    [k, F, ve, vb, va, h, ce, cb, ca, e, b, a, g, f, PA, X]. *)
Definition JVgen (kA kB : kind) : ttm :=
  tApp
    (tCase
       (tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7))
          (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tV 1) (tV 8) (tV 0))
                  (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tV 1))
                  (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tV 1) (tV 10) (tV 7))))
       (match kA with
        | kT _ =>
          tLam (tSqE
            (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
                    (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)))
                    (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)) (tV 10) (tV 7)))
            (tApp3
               (tJ (tPi (Elc kA (tV 20) (tV 1))
                     (tPi (tId (Elc kA (tV 21) (tV 2)) (transp (Elc kA (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0))
                       (tPi (Elv kA (tV 21) (tV 3) (tV 1))
                         (Elv kB (tApp9 (tV 9) (tV 19) (tV 16) (tV 12) (tV 4) (tV 2) (tV 0) (tInl (tV 3)) (tV 14) (tSqI (tV 1)))
                                 (JE kA kB (tV 21) (tV 20) (tV 19) (tV 4) (tInl (tV 3)))
                                 (JC kA kB (tV 21) (tV 20) (tV 19) (tV 4) (tInl (tV 3)) (tV 16) (tV 13))))))
                   (tLam (tLam (tJ
                      (tPi (Elv kA (tV 21) (tV 18) (tV 1))
                         (Elv kB (tApp9 (tV 9) (tV 19) (tV 16) (tV 12) (tV 19) (tV 2) (tV 0) (tInl tRefl) (tV 14) (tSqI (tV 1)))
                                 (JE kA kB (tV 21) (tV 20) (tV 19) (tV 19) (tInl tRefl))
                                 (JC kA kB (tV 21) (tV 20) (tV 19) (tV 19) (tInl tRefl) (tV 16) (tV 13))))
                      (tLam (tApp3 (tV 6) (tV 17) (tV 14) (tV 0)))
                      (tV 0))))
                   (tV 2))
               (tV 10) (tV 0) (tV 6))
            (tV 0))
        | kP => tLam (tApp3 (tV 2) (tV 13) (tV 10) (tV 6))
        end)
       (tLam (tBotE
          (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
                  (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)))
                  (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)) (tV 10) (tV 7)))
          (tV 0)))
       (tV 9))
    (tV 2).
Definition JV kA kB X PA f g a b e ca cb ce h va vb ve F k :=
  tsubst (sl [k; F; ve; vb; va; h; ce; cb; ca; e; b; a; g; f; PA; X]) (JVgen kA kB).

Definition tApp6 F a1 a2 a3 a4 a5 a6 :=
  tApp (tApp (tApp (tApp (tApp (tApp F a1) a2) a3) a4) a5) a6.

(** The validity layer of [H], over
    [ku, F, ve, vb, va, hu, ce, cb, ca, e, b, u, f, a, PA, X]. As for [J],
    by cases on the erased path, then [J] on it and on the truncated path
    of contracted parts; the base case is [ku] at every validity of [a]
    (a strict proposition). *)
Definition HVgen (kA kB : kind) : ttm :=
  tApp
    (tCase
       (tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7))
          (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tV 1) (tV 8) (tV 0))
                  (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tV 1))
                  (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tV 1) (tV 7))))
       (match kA with
        | kT _ =>
          tLam (tSqE
            (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
                    (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)))
                    (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)) (tV 7)))
            (tApp3
               (tJ (tPi (Elc kA (tV 20) (tV 1))
                     (tPi (tId (Elc kA (tV 21) (tV 2)) (transp (Elc kA (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0))
                       (tPi (Elv kA (tV 21) (tV 3) (tV 1))
                         (Elv kB (tApp6 (tV 9) (tV 4) (tV 2) (tV 0) (tInl (tV 3)) (tV 14) (tSqI (tV 1)))
                                 (HE kA kB (tV 20) (tV 19) (tV 21) (tV 4) (tInl (tV 3)))
                                 (HC kA kB (tV 20) (tV 19) (tV 21) (tV 4) (tInl (tV 3)) (tV 13))))))
                   (tLam (tLam (tJ
                      (tPi (Elv kA (tV 21) (tV 20) (tV 1))
                         (Elv kB (tApp6 (tV 9) (tV 21) (tV 2) (tV 0) (tInl tRefl) (tV 14) (tSqI (tV 1)))
                                 (HE kA kB (tV 20) (tV 19) (tV 21) (tV 21) (tInl tRefl))
                                 (HC kA kB (tV 20) (tV 19) (tV 21) (tV 21) (tInl tRefl) (tV 13))))
                      (tLam (tV 6))
                      (tV 0))))
                   (tV 2))
               (tV 10) (tV 0) (tV 6))
            (tV 0))
        | kP => tLam (tV 2)
        end)
       (tLam (tBotE
          (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
                  (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)))
                  (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)) (tV 7)))
          (tV 0)))
       (tV 9))
    (tV 2).
Definition HV kA kB X PA f u a b e ca cb ce hu va vb ve F ku :=
  tsubst (sl [ku; F; ve; vb; va; hu; ce; cb; ca; e; b; u; f; a; PA; X]) (HVgen kA kB).

(** The validity layer of [case]: by cases on the scrutinee's erased
    part, taking its contracted and validity parts. [TyT0] is the validity
    type of the result for a variable scrutinee [z]. *)
Definition caseVrel (k : kind) (EvA EvB CvS TyT0 Vl Vr Evs Cvs Vs : ttm) : ttm :=
  tApp2 (tCase (tPi (tApp (tren (plus 1) (sumCF k EvA EvB)) (tV 0)) (tPi (tApp2 (tren (plus 2) CvS) (tV 1) (tV 0)) TyT0))
               (tLam (tLam Vl)) (tLam (tLam Vr)) Evs) Cvs Vs.

(** [coe] in the validity layer: transport of the validity [w : F xe xc]
    of the element along the validity [ve] of the identity proof (whose
    erased part is [ee], contracted part [ce]), into [F ye yc]. [F] is the
    family of validity propositions over the erased and contracted parts of
    the index; [X] is the code of the index type. On [inl q], the erased
    path [q] and the truncated path of contracted parts are eliminated by
    [J]; [inr] is absurd. For a propositional index there is nothing to
    transport (unit-η). *)
Definition coeL (kA : kind) (X F xe xc ye yc w : ttm) : ttm :=
  match kA with
  | kT _ =>
      tSqE (tren (plus 2) (tApp2 F ye yc))
        (tApp2
           (tJ (tPi (Elc kA (tren (plus 5) X) (tV 1))
                 (tPi (tId (Elc kA (tren (plus 6) X) (tV 2)) (transp (Elc kA (tren (plus 7) X) (tV 0)) (tV 1) (tren (plus 6) xc)) (tV 0))
                    (tApp2 (tren (plus 7) F) (tV 3) (tV 1))))
               (tLam (tLam (tJ (tApp2 (tren (plus 7) F) (tren (plus 7) xe) (tV 1)) (tren (plus 5) w) (tV 0))))
               (tV 2))
           (tren (plus 3) yc) (tV 0))
        (tV 0)
  | kP => tren (plus 2) w
  end.

Definition coeV (kA : kind) (X F xe xc ye yc ee ce ve w : ttm) : ttm :=
  match kA with
  | kP => w
  | _ =>
      tApp (tCase (tPi (Elv (kT (lvl kA)) (idC kA (twk X) (twk xe) (twk ye) (twk xc) (twk yc)) (tV 0) (twk ce))
                       (tren (plus 2) (tApp2 F ye yc)))
                  (tLam (coeL kA X F xe xc ye yc w))
                  (tLam (tBotE (tren (plus 2) (tApp2 F ye yc)) (tV 0)))
                  ee)
           ve
  end.

(** The generic term, over [w, ve, ce, ee, yc, ye, xc, xe, F, X]. *)
Definition COEgen (kA : kind) : ttm :=
  coeV kA (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 3) (tV 2) (tV 1) (tV 0).

(** The family of validity propositions of [v] along [P]. *)
Definition coeF (k : kind) (CvP Evv Cvv : ttm) : ttm :=
  tLam (tLam (Elv k CvP (tren (plus 2) Evv) (tren (plus 2) Cvv))).

(** [unpack] in the validity layer: eliminate the truncated witness
    [⟨a_e, a_c, a_v, v⟩] of the scrutinee's validity, and use the body's
    validity at the witness (retyped at the error point). *)
Definition unpackVsub (Evs Cvs : ttm) : nat -> ttm :=
  scons (tSnd (tSnd (tSnd (tV 0)))) (scons (twk Cvs) (scons (twk Evs)
    (scons (tFst (tSnd (tSnd (tV 0)))) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (S n))))))).

Fixpoint V (t : tm) : ttm :=
  match t with
  | tvar n => tV (n + n + n)
  | tlam kB A b => tLam (tLam (tLam (V b)))
  | tapp kB f a => tApp3 (V f) (Ev a) (Cv a) (V a)
  | texfalso kB B a =>
      tBotE (Elv kB (Cv B) (erre kB (Ev B)) (errc kB (Ev B) (erre kB (Ev B)))) (V a)
  | trefl kA a => match kA with kP => tTtS | _ => tSqI tRefl end
  | Syntax.tJ kA kB A B d a b e =>
      JV kA kB (Ev A) (Cv A) (tren eve (tLam (tLam (tLam (E B))))) (tren eve (tLam (E d)))
         (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) (tren evc (tLam (tLam (C d)))) (V a) (V b) (V e)
         (tLam (tLam (tLam (tLam (tLam (tLam (tLam (tLam (tLam (Cv B))))))))))
         (tLam (tLam (tLam (V d))))
  | tH kA kC A C' d a b e =>
      HV kA kC (Ev A) (Cv A) (tren eve (tLam (tLam (E C')))) (Ev d) (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) (Cv d)
         (V a) (V b) (V e) (tLam (tLam (tLam (tLam (tLam (tLam (Cv C'))))))) (V d)
  | tcbox a => tSqI (tPair (Ev a) (tPair (Cv a) (V a)))
  | tletbox kA kC A B a b =>
      tSqE (Elv kC (Cv (inst1 B a)) (Ev (tletbox kA kC A B a b)) (Cv (tletbox kA kC A B a b)))
           (tsubst lbVsub (V b)) (V a)
  | Syntax.tLam _ _ A b => tLam (tLam (tLam (V b)))
  | Syntax.tinst kB f a => tApp3 (V f) (Ev a) (Cv a) (V a)
  | tpair kA kB a b => tPair (V a) (V b)
  | tfst kA kB p => tFst (V p)
  | tsnd kA kB p => tSnd (V p)
  | tinl k a => V a
  | tinr k b => V b
  | tcase k kC A B C' l r s =>
      caseVrel k (Ev A) (Ev B) (Cv (tsum k A B)) (Elv kC (Cv C') (Ev (caseT0 k kC A B C' l r)) (Cv (caseT0 k kC A B C' l r)))
               (V l) (V r) (Ev s) (Cv s) (V s)
  | tfint a => V a
  | tflet _ _ _ _ M N => tsubst (scons (V M) (scons (Cv M) (scons (Ev M) tV))) (V N)
  | tsint a => V a
  | tsel M => V M
  | tcoe kA k A P x y e v =>
      tsubst (sl [V v; V e; Cv e; Ev e; Cv y; Ev y; Cv x; Ev x;
                  coeF k (tren (upr (upr evc)) (C P)) (Ev v) (Cv v); Ev A]) (COEgen kA)
  | tpack _ _ a t => tSqI (tPair (Ev a) (tPair (Cv a) (tPair (V a) (V t))))
  | tunpack kA k kC A B C' c s =>
      tSqE (Elv kC (Cv (inst1 C' s)) (Ev (tunpack kA k kC A B C' c s)) (Cv (tunpack kA k kC A B C' c s)))
           (tsubst (unpackVsub (Ev s) (Cv s)) (V c)) (V s)
  | _ => tTtS
  end.
