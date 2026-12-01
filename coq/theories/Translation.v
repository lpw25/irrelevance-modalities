(** * The translation of IGTT into the target theory.

    Three functions, one per layer:
    - [E t]: the erased component, in the erased context [Γₑ]. IGTT
      variable [n] is target variable [n].
    - [C t]: the contracted component, in the contracted context [Γ_c].
      IGTT variable [n] has its erased part at [2n+1] and its contracted
      part at [2n].
    - [V t]: the validity component, in the valid context [Γ_v]. IGTT
      variable [n] has parts at [3n+2] (erased), [3n+1] (contracted) and
      [3n] (validity).

    Every IGTT variable has a component in every layer. Ghost variables
    have an erased component of type [unit], and propositional variables
    erased and contracted components of type [unit]. This uniformity is
    what the target's unit-η pays for. *)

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

(** Codes of ghost types: [⟨C, c₀⟩]. *)
Definition mkG C c0 := tPair C c0.

Definition TCodeTy (i : nat) : ttm :=
  tSig (tSort (TU i)) (tSig (tV 0) (tSig (tPi (tV 1) (tSort (TU i))) (tPi (tV 2) (tApp (tV 1) (tV 0))))).
Definition GCodeTy (i : nat) : ttm := tSig (tSort (TU i)) (tV 0).

Definition codeTy (k : kind) : ttm :=
  match k with kT i => TCodeTy i | kG i => GCodeTy i | kP => tUnit end.

(** The type of validity predicates for a code [a] of sort [k]. *)
Definition PredTy (k : kind) (a : ttm) : ttm :=
  match k with
  | kT _ => tPi (cE a) (tPi (tApp (cC (twk a)) (tV 0)) (tSort TS))
  | kG _ => tPi (tFst a) (tSort TS)
  | kP => tSort TS
  end.

(** Decoding, by sort. *)
Definition Ele (k : kind) (a : ttm) : ttm := match k with kT _ => cE a | _ => tUnit end.
Definition Elc (k : kind) (a x : ttm) : ttm :=
  match k with kT _ => tApp (cC a) x | kG _ => tFst a | kP => tUnit end.
Definition erre (k : kind) (a : ttm) : ttm := match k with kT _ => ce0 a | _ => tTt end.
Definition errc (k : kind) (a x : ttm) : ttm :=
  match k with kT _ => tApp (cc0 a) x | kG _ => tSnd a | kP => tTt end.
Definition Elv (k : kind) (p x y : ttm) : ttm :=
  match k with kT _ => tApp2 p x y | kG _ => tApp p y | kP => p end.

(** The trivial validity predicate, by sort. *)
Definition truePred (k : kind) : ttm :=
  match k with kT _ => tLam (tLam tTop) | kG _ => tLam tTop | kP => tTop end.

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
  | kG _ =>
      mkG (tPi (Ele kA EA) (tPi (Elc kA (twk EA) (tV 0)) (Elc kB (tren rgc EB) tTt)))
          (tLam (tLam (errc kB (tren rgc EB) tTt)))
  | kP => tTt
  end.

(** [∀]: the domain is ghost, so its erased part is [unit], and the
    contracted family does not take the argument's contracted part. *)
Definition fallE (kB : kind) (EB : ttm) : ttm :=
  match kB with
  | kT _ =>
      mkT (tPi tUnit (Ele kB EB))
          (tLam (erre kB EB))
          (tLam (tPi tUnit (Elc kB (tren (upr S) EB) (tApp (tV 1) (tV 0)))))
          (tLam (tLam (errc kB (tren (upr S) EB) (tApp (tV 1) (tV 0)))))
  | kG _ => mkG (tPi tUnit (Elc kB EB tTt)) (tLam (errc kB EB tTt))
  | kP => tTt
  end.

Definition EIdTy (kA : kind) (EA Ea Eb : ttm) : ttm :=
  match kA with kT _ => tSum (tId (Ele kA EA) Ea Eb) tUnit | _ => tSum tUnit tUnit end.

Definition downE (kA : kind) (EA : ttm) : ttm :=
  match kA with
  | kT _ => mkT (cE EA) (ce0 EA) (tLam tUnit) (tLam tTt)
  | kG _ => mkG tUnit tTt
  | kP => tTt
  end.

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

Fixpoint E (t : tm) : ttm :=
  match t with
  | tvar n => tV n
  | tsort (kT i) => mkT (TCodeTy i) (errT i) (tLam (PredTy (kT i) (tV 0))) (tLam (tLam (tLam tTop)))
  | tsort (kG i) => mkT (GCodeTy i) (mkG tUnit tTt) (tLam (PredTy (kG i) (tV 0))) (tLam (tLam tTop))
  | tsort kP => mkG (tSort TS) tTop
  | tpi kA kB A B => piE kA kB (E A) (E B)
  | tlam kB A b => if isT kB then tLam (E b) else tTt
  | tapp kB f a => if isT kB then tApp (E f) (E a) else tTt
  | tunit | tstar | tempty => tTt
  | texfalso kB B a => erre kB (E B)
  | tid kA A a b => mkT (EIdTy kA (E A) (E a) (E b)) (tInr tTt) (tLam tUnit) (tLam tTt)
  | trefl kA a => tInl (if isT kA then tRefl else tTt)
  | Syntax.tJ kA kB A B d a b e => JE kA kB (tLam (tLam (tLam (E B)))) (tLam (E d)) (E a) (E b) (E e)
  | tH P e => E e
  | topen Pc kA A => E A
  | topen Pe kA A => downE kA (E A)
  | tbox P a => E a
  | tunbox P a => E a
  | tclosed Pc kA A => tTt
  | tclosed Pe kA A =>
      mkG (tSig (Ele kA (E A)) (Elc kA (twk (E A)) (tV 0)))
          (tPair (erre kA (E A)) (errc kA (E A) (erre kA (E A))))
  | tcbox P a => tTt
  | tletbox P B a b => tTt
  | text Pc kA A a => tTt
  | text Pe kA A a => mkG (Elc kA (E A) (E a)) (errc kA (E A) (E a))
  | tinS P a => tTt
  | toutS P b s => E b
  | tdummy B => tTt
  | tfall kB A B => fallE kB (E B)
  | Syntax.tLam kB A b => if isT kB then tLam (E b) else tTt
  | Syntax.tinst kB f a => if isT kB then tApp (E f) (E a) else tTt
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
  | kG _ =>
      tLam (tPi (Ele kA (twk EcA))
        (tPi (Elc kA (tren (plus 2) EcA) (tV 0))
          (tPi (Elv kA (tren (plus 3) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 4) CB) tTt (tApp2 (tV 3) (tV 2) (tV 1))))))
  | kP =>
      tPi (Ele kA EcA)
        (tPi (Elc kA (twk EcA) (tV 0))
          (tPi (Elv kA (tren (plus 2) CA) (tV 1) (tV 0))
            (Elv kB (tren (rC 3) CB) tTt tTt)))
  end.

Definition fallC (kB : kind) (EcA CA CB : ttm) : ttm :=
  match kB with
  | kT _ =>
      tLam (tLam (tPi tUnit
        (tPi (tFst (tren (plus 3) EcA))
          (tPi (tApp (tren (plus 4) CA) (tV 0))
            (Elv kB (tren (rC 5) CB) (tApp (tV 4) (tV 2)) (tApp (tV 3) (tV 2)))))))
  | kG _ =>
      tLam (tPi tUnit
        (tPi (tFst (tren (plus 2) EcA))
          (tPi (tApp (tren (plus 3) CA) (tV 0))
            (Elv kB (tren (rC 4) CB) tTt (tApp (tV 3) (tV 2))))))
  | kP =>
      tPi tUnit
        (tPi (tFst (twk EcA))
          (tPi (tApp (tren (plus 2) CA) (tV 0))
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
    | kG _ => tSq (tId (Elc kA (tren (plus 3) EcA) tTt) (tren (plus 3) Ca) (tren (plus 3) Cb))
    | kP => tTop
    end in
  tLam (tLam (tCase (tSort TS) ok tBot (tV 1))).

(** Instantiate the contracted part of the bound variable with the error
    point; used for [∀]. *)
Definition errsub (EcA : ttm) : nat -> ttm := scons (tSnd (twk EcA)) (scons (tV 0) (fun n => tV (S n))).

(** [letbox] in the contracted layer: the body with the bound variable's
    erased and contracted parts taken from the pair [C a]. *)
Definition lbC (Cb Ca : ttm) : ttm := tsubst (scons (tSnd Ca) (scons (tFst Ca) tV)) Cb.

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

Fixpoint C (t : tm) : ttm :=
  match t with
  | tvar n => tV (n + n)
  | tsort kP => tLam tTop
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
  | tH P e => C e
  | topen P kA A => truePred kA
  | tbox Pc a => C a
  | tbox Pe a => tTt
  | tunbox Pc a => C a
  | tunbox Pe a => tTt
  | tclosed Pc kA A =>
      tSq (tSig (Ele kA (Ec A)) (tSig (Elc kA (twk (Ec A)) (tV 0)) (Elv kA (tren (plus 2) (C A)) (tV 1) (tV 0))))
  | tclosed Pe kA A => tLam (Elv kA (twk (C A)) (tFst (tV 0)) (tSnd (tV 0)))
  | tcbox Pc a => tTt
  | tcbox Pe a => tPair (Ec a) (C a)
  | tletbox Pc B a b => tTt
  | tletbox Pe B a b => lbC (C b) (C a)
  | text Pc kA A a => Elv kA (C A) (Ec a) (C a)
  | text Pe kA A a => tLam (Elv kA (twk (C A)) (twk (Ec a)) (tV 0))
  | tinS Pc a => tTt
  | tinS Pe a => C a
  | toutS Pc b s => C b
  | toutS Pe b s => C s
  | tdummy B => tTt
  | tfall kB A B => fallC kB (Ec A) (C A) (C B)
  | Syntax.tLam kB A b =>
      if isP kB then tTt
      else tLam (tsubst (errsub (Ec A)) (C b))
  | Syntax.tinst kB f a => if isP kB then tTt else tApp (C f) (Ec a)
  end.

(** ** The validity layer *)

Definition Ev (t : tm) : ttm := tren eve (E t).
Definition Cv (t : tm) : ttm := tren evc (C t).

(** [letbox] in the validity layer. For a closed proposition the witness
    is extracted from the truncation; for an erased ghost, it is the pair. *)
Definition lbVc (CvB Va Cva Eva Vb : ttm) : ttm :=
  tSqE (tsubst (scons Va (scons Cva (scons Eva tV))) CvB)
       (tsubst (scons (tSnd (tSnd (tV 0))) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (S n))))) Vb)
       Va.
Definition lbVe (Vb Va Cva : ttm) : ttm := tsubst (scons Va (scons (tSnd Cva) (scons (tFst Cva) tV))) Vb.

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
        | kG _ =>
          tLam (tSqE
            (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
                    (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)))
                    (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)) (tV 10) (tV 7)))
            (tApp
               (tJ (tPi (Elv kA (tV 19) (tV 15) (tV 1))
                     (Elv kB (tApp9 (tV 7) (tV 17) (tV 14) (tV 10) (tV 16) (tV 2) (tV 0) (tInl (tV 5)) (tV 12) (tSqI (tV 1)))
                             (JE kA kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)))
                             (JC kA kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)) (tV 14) (tV 11))))
                   (tLam (tApp3 (tV 4) (tV 15) (tV 12) (tV 0)))
                   (tV 0))
               (tV 6))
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
  | tH P e => V e
  | tcbox Pc a => tSqI (tPair (Ev a) (tPair (Cv a) (V a)))
  | tcbox Pe a => V a
  | tletbox Pc B a b => lbVc (Cv B) (V a) (Cv a) (Ev a) (V b)
  | tletbox Pe B a b => lbVe (V b) (V a) (Cv a)
  | tinS P a => V a
  | toutS P b s => V s
  | Syntax.tLam kB A b => tLam (tLam (tLam (V b)))
  | Syntax.tinst kB f a => tApp3 (V f) (Ev a) (Cv a) (V a)
  | _ => tTtS
  end.
