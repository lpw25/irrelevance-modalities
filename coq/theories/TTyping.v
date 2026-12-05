(** * The target theory: typing rules.

    MLTT with:
    - Russell-style universes [tSort (TU i)] with cumulative subtyping
      (as in Rocq: [U_i ≤ U_j], covariant in Σ and Π-codomains), and an
      impredicative universe [tSort TS] of definitionally proof-irrelevant
      propositions;
    - Π (also into [TS]), Σ with η (also in [TS], for conjunctions of
      strict propositions), a unit type with η, binary sums,
      identity types with based [J], [⊤], [⊥] (eliminating into every
      sort), and the truncation [‖A‖] (eliminating into [TS]).

    Weakening, single substitution and functionality are taken as
    primitive rules; in standard presentations they are admissible.

    This file is exactly what the model of SepTT relies on. *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import TSyntax.

Definition slvl (s : tsrt) : nat := match s with TU i => i | TS => 0 end.

(** The sort of a Π-type: impredicative into [TS]. *)
Definition pimax (s1 s2 : tsrt) : tsrt :=
  match s2 with TU j => TU (max (slvl s1) j) | TS => TS end.

Fixpoint tnth (G : list ttm) (n : nat) : option ttm :=
  match G, n with
  | [], _ => None
  | A :: _, 0 => Some (twk A)
  | _ :: G, S n => option_map twk (tnth G n)
  end.

(** The substitutions [x ↦ inl x] and [x ↦ inr x] used by [case]. *)
Definition sinl : nat -> ttm := scons (tInl (tV 0)) (fun n => tV (S n)).
Definition sinr : nat -> ttm := scons (tInr (tV 0)) (fun n => tV (S n)).

Inductive twf : list ttm -> Prop :=
| twf_nil : twf []
| twf_cons G A s : twf G -> tty G A (tSort s) -> twf (A :: G)

with tty : list ttm -> ttm -> ttm -> Prop :=
(* structural *)
| T_var G n A : twf G -> tnth G n = Some A -> tty G (tV n) A
| T_conv G t A B s : tty G t A -> teq G A B (tSort s) -> tty G t B
| T_sub G t A B : tty G t A -> tsub G A B -> tty G t B
| T_wk G t A B s : tty G t A -> tty G B (tSort s) -> tty (B :: G) (twk t) (twk A)
| T_subst G A t B a s : tty G A (tSort s) -> tty (A :: G) t B -> tty G a A -> tty G (tinst t a) (tinst B a)
(* universes *)
| T_sortU G i : twf G -> tty G (tSort (TU i)) (tSort (TU (S i)))
| T_sortS G : twf G -> tty G (tSort TS) (tSort (TU 0))
(* Π *)
| T_pi G A B s1 s2 : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> tty G (tPi A B) (tSort (pimax s1 s2))
| T_lam G A b B s : tty G A (tSort s) -> tty (A :: G) b B -> tty G (tLam b) (tPi A B)
| T_app G f a A B : tty G f (tPi A B) -> tty G a A -> tty G (tApp f a) (tinst B a)
(* Σ *)
| T_sig G A B i s : tty G A (tSort (TU i)) -> tty (A :: G) B (tSort s) ->
    tty G (tSig A B) (tSort (TU (max i (slvl s))))
| T_pair G A B a b i s : tty G A (tSort (TU i)) -> tty (A :: G) B (tSort s) -> tty G a A -> tty G b (tinst B a) ->
    tty G (tPair a b) (tSig A B)
| T_sigS G A B : tty G A (tSort TS) -> tty (A :: G) B (tSort TS) -> tty G (tSig A B) (tSort TS)
| T_pairS G A B a b : tty G A (tSort TS) -> tty (A :: G) B (tSort TS) -> tty G a A -> tty G b (tinst B a) ->
    tty G (tPair a b) (tSig A B)
| T_fst G p A B : tty G p (tSig A B) -> tty G (tFst p) A
| T_snd G p A B : tty G p (tSig A B) -> tty G (tSnd p) (tinst B (tFst p))
(* unit *)
| T_unit G : twf G -> tty G tUnit (tSort (TU 0))
| T_tt G : twf G -> tty G tTt tUnit
(* sums *)
| T_sum G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> tty G (tSum A B) (tSort (TU i))
| T_inl G a A B i : tty G a A -> tty G B (tSort (TU i)) -> tty G (tInl a) (tSum A B)
| T_inr G a A B i : tty G a B -> tty G A (tSort (TU i)) -> tty G (tInr a) (tSum A B)
| T_case G A B P l r x s i :
    tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> tty (tSum A B :: G) P (tSort s) ->
    tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) ->
    tty G x (tSum A B) -> tty G (tCase P l r x) (tinst P x)
(* identity *)
| T_id G A a b i : tty G A (tSort (TU i)) -> tty G a A -> tty G b A -> tty G (tId A a b) (tSort (TU i))
| T_refl G a A : tty G a A -> tty G tRefl (tId A a a)
| T_J G A a b P d e s i :
    tty G A (tSort (TU i)) -> tty G a A -> tty (tId (twk A) (twk a) (tV 0) :: A :: G) P (tSort s) ->
    tty G d (tinst2 P a tRefl) -> tty G e (tId A a b) -> tty G (tJ P d e) (tinst2 P b e)
(* strict propositions *)
| T_top G : twf G -> tty G tTop (tSort TS)
| T_ttS G : twf G -> tty G tTtS tTop
| T_bot G : twf G -> tty G tBot (tSort TS)
| T_botE G A e s : tty G A (tSort s) -> tty G e tBot -> tty G (tBotE A e) A
| T_sq G A i : tty G A (tSort (TU i)) -> tty G (tSq A) (tSort TS)
| T_sqI G a A i : tty G a A -> tty G A (tSort (TU i)) -> tty G (tSqI a) (tSq A)
| T_sqE G P A f x i : tty G A (tSort (TU i)) -> tty G P (tSort TS) -> tty (A :: G) f (twk P) -> tty G x (tSq A) ->
    tty G (tSqE P f x) P

with teq : list ttm -> ttm -> ttm -> ttm -> Prop :=
(* structural *)
| E_refl G t A : tty G t A -> teq G t t A
| E_sym G t u A : teq G t u A -> teq G u t A
| E_trans G t u v A : teq G t u A -> teq G u v A -> teq G t v A
| E_conv G t u A B s : teq G t u A -> teq G A B (tSort s) -> teq G t u B
| E_sub G t u A B : teq G t u A -> tsub G A B -> teq G t u B
| E_wk G t u A B s : teq G t u A -> tty G B (tSort s) -> teq (B :: G) (twk t) (twk u) (twk A)
| E_subst G A t u B a s : tty G A (tSort s) -> teq (A :: G) t u B -> tty G a A ->
    teq G (tinst t a) (tinst u a) (tinst B a)
| E_func G A t B a a' s : tty G A (tSort s) -> tty (A :: G) t B -> teq G a a' A ->
    teq G (tinst t a) (tinst t a') (tinst B a)
(* computation *)
| E_beta G A b B a s : tty G A (tSort s) -> tty (A :: G) b B -> tty G a A ->
    teq G (tApp (tLam b) a) (tinst b a) (tinst B a)
| E_eta G f A B : tty G f (tPi A B) -> teq G f (tLam (tApp (twk f) (tV 0))) (tPi A B)
| E_fst G A B a b i s : tty G A (tSort (TU i)) -> tty (A :: G) B (tSort s) -> tty G a A -> tty G b (tinst B a) ->
    teq G (tFst (tPair a b)) a A
| E_snd G A B a b i s : tty G A (tSort (TU i)) -> tty (A :: G) B (tSort s) -> tty G a A -> tty G b (tinst B a) ->
    teq G (tSnd (tPair a b)) b (tinst B a)
| E_sig_eta G p A B : tty G p (tSig A B) -> teq G p (tPair (tFst p) (tSnd p)) (tSig A B)
| E_unit_eta G t : tty G t tUnit -> teq G t tTt tUnit
| E_case_inl G A B P l r a s i :
    tty G A (tSort (TU i)) -> tty (tSum A B :: G) P (tSort s) ->
    tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) ->
    tty G a A -> tty G B (tSort (TU i)) -> teq G (tCase P l r (tInl a)) (tinst l a) (tinst P (tInl a))
| E_case_inr G A B P l r a s i :
    tty G B (tSort (TU i)) -> tty (tSum A B :: G) P (tSort s) ->
    tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) ->
    tty G a B -> tty G A (tSort (TU i)) -> teq G (tCase P l r (tInr a)) (tinst r a) (tinst P (tInr a))
| E_J_beta G A a P d s i :
    tty G A (tSort (TU i)) -> tty G a A -> tty (tId (twk A) (twk a) (tV 0) :: A :: G) P (tSort s) ->
    tty G d (tinst2 P a tRefl) -> teq G (tJ P d tRefl) d (tinst2 P a tRefl)
| E_irr G A p q : tty G A (tSort TS) -> tty G p A -> tty G q A -> teq G p q A
(* congruence *)
| C_pi G A A' B B' s1 s2 : tty G A (tSort s1) -> teq G A A' (tSort s1) -> teq (A :: G) B B' (tSort s2) ->
    teq G (tPi A B) (tPi A' B') (tSort (pimax s1 s2))
| C_lam G A b b' B s : tty G A (tSort s) -> teq (A :: G) b b' B -> teq G (tLam b) (tLam b') (tPi A B)
| C_app G f f' a a' A B : teq G f f' (tPi A B) -> teq G a a' A -> teq G (tApp f a) (tApp f' a') (tinst B a)
| C_sig G A A' B B' i s : tty G A (tSort (TU i)) -> teq G A A' (tSort (TU i)) -> teq (A :: G) B B' (tSort s) ->
    teq G (tSig A B) (tSig A' B') (tSort (TU (max i (slvl s))))
| C_pair G A B a a' b b' i s : tty G A (tSort (TU i)) -> tty (A :: G) B (tSort s) -> teq G a a' A ->
    teq G b b' (tinst B a) ->
    teq G (tPair a b) (tPair a' b') (tSig A B)
| C_sigS G A A' B B' : tty G A (tSort TS) -> teq G A A' (tSort TS) -> teq (A :: G) B B' (tSort TS) ->
    teq G (tSig A B) (tSig A' B') (tSort TS)
| C_fst G p p' A B : teq G p p' (tSig A B) -> teq G (tFst p) (tFst p') A
| C_snd G p p' A B : teq G p p' (tSig A B) -> teq G (tSnd p) (tSnd p') (tinst B (tFst p))
| C_sum G A A' B B' i : teq G A A' (tSort (TU i)) -> teq G B B' (tSort (TU i)) ->
    teq G (tSum A B) (tSum A' B') (tSort (TU i))
| C_inl G a a' A B i : teq G a a' A -> tty G B (tSort (TU i)) -> teq G (tInl a) (tInl a') (tSum A B)
| C_inr G a a' A B i : teq G a a' B -> tty G A (tSort (TU i)) -> teq G (tInr a) (tInr a') (tSum A B)
| C_case G A B P P' l l' r r' x x' s i :
    tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> teq (tSum A B :: G) P P' (tSort s) ->
    teq (A :: G) l l' (tsubst sinl P) -> teq (B :: G) r r' (tsubst sinr P) ->
    teq G x x' (tSum A B) -> teq G (tCase P l r x) (tCase P' l' r' x') (tinst P x)
| C_id G A A' a a' b b' i : teq G A A' (tSort (TU i)) -> teq G a a' A -> teq G b b' A ->
    teq G (tId A a b) (tId A' a' b') (tSort (TU i))
| C_J G A a b P P' d d' e e' s i :
    tty G A (tSort (TU i)) -> tty G a A -> teq (tId (twk A) (twk a) (tV 0) :: A :: G) P P' (tSort s) ->
    teq G d d' (tinst2 P a tRefl) -> teq G e e' (tId A a b) -> teq G (tJ P d e) (tJ P' d' e') (tinst2 P b e)
| C_botE G A A' e e' s : teq G A A' (tSort s) -> tty G e tBot -> tty G e' tBot ->
    teq G (tBotE A e) (tBotE A' e') A
| C_sq G A A' i : teq G A A' (tSort (TU i)) -> teq G (tSq A) (tSq A') (tSort TS)

(** Cumulative subtyping, as in Rocq: generated by [U_i ≤ U_j] for
    [i ≤ j], covariant in Σ and in the codomain of Π, and containing
    conversion. *)
with tsub : list ttm -> ttm -> ttm -> Prop :=
| S_conv G A B s : teq G A B (tSort s) -> tsub G A B
| S_univ G i j : twf G -> i <= j -> tsub G (tSort (TU i)) (tSort (TU j))
| S_trans G A B C : tsub G A B -> tsub G B C -> tsub G A C
| S_pi G A B B' s : tty G A (tSort s) -> tsub (A :: G) B B' -> tsub G (tPi A B) (tPi A B')
| S_sig G A A' B B' i : tty G A (tSort (TU i)) -> tsub G A A' -> tsub (A :: G) B B' -> tsub G (tSig A B) (tSig A' B').
