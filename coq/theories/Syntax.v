(** * Raw syntax of IGTT, with de Bruijn indices.

    This file and Typing.v are a deep embedding of IGTT, independent of the
    model. Restrictions [¶_P] in contexts do not bind variables. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Inductive pred : Type := Pc | Pe.

(** Sorts [𝕋ᵢ], [𝔾ᵢ], [ℙ]. *)
Inductive kind : Type := kT (i : nat) | kG (i : nat) | kP.

Definition lvl (k : kind) : nat := match k with kT i | kG i => i | kP => 0 end.

(** The sort of a [Π] or [∀] type: that of its codomain, at the maximum
    level ([ℙ] is impredicative). *)
Definition kpi (k1 k2 : kind) : kind :=
  match k2 with
  | kT j => kT (max (lvl k1) j)
  | kG j => kG (max (lvl k1) j)
  | kP => kP
  end.

(** [𝕂(P)]: the sort of closed modalities and extension types. *)
Definition kpred (P : pred) (i : nat) : kind := match P with Pc => kP | Pe => kG i end.

(** The sort of a [Σ] type: the larger of its components' sorts
    ([ℙ] < [𝔾] < [𝕋]), at the maximum level. *)
Definition ksig (k1 k2 : kind) : kind :=
  match k1, k2 with
  | kT i, _ => kT (max i (lvl k2))
  | _, kT j => kT (max (lvl k1) j)
  | kG i, _ => kG (max i (lvl k2))
  | _, kG j => kG (max (lvl k1) j)
  | kP, kP => kP
  end.

(** The sort of the universe [tsort k] itself. *)
Definition usort (k : kind) : kind :=
  match k with kT i => kT (S i) | kG i => kT (S i) | kP => kG 0 end.

(** Terms carry the sort annotations that the translation into the target
    theory needs (see Translation.v). [kA] is the sort of a domain or of the
    type of an identity, [kB] the sort of a codomain, motive or result. *)
Inductive tm : Type :=
| tvar (n : nat)
| tsort (k : kind)
| tpi (kA kB : kind) (A B : tm)               (* B binds 1 *)
| tlam (kB : kind) (A b : tm)                 (* b binds 1 *)
| tapp (kB : kind) (f a : tm)
| tunit | tstar | tempty
| texfalso (kB : kind) (B a : tm)
| tid (kA : kind) (A a b : tm)
| trefl (kA : kind) (a : tm)
| tJ (kA kB : kind) (A B d a b e : tm)        (* B binds 3 (x, y, p), d binds 1 (z) *)
| tH (P : pred) (kA : kind) (a e : tm)       (* a is the left endpoint *)
| topen (P : pred) (kA : kind) (A : tm)
| tbox (P : pred) (a : tm)
| tunbox (P : pred) (a : tm)
| tclosed (P : pred) (kA : kind) (A : tm)
| tcbox (P : pred) (a : tm)
| tletbox (P : pred) (B a b : tm)             (* B binds 1 (y), b binds 1 (x) *)
| text (P : pred) (kA : kind) (A a : tm)
| tinS (P : pred) (a : tm)
| toutS (P : pred) (b s : tm)                 (* b is the boundary *)
| tdummy (B : tm)
| tfall (i : nat) (kB : kind) (A B : tm)                (* B binds 1 *)
| tLam (kB : kind) (A b : tm)                 (* b binds 1 *)
| tinst (kB : kind) (f a : tm)
(* the relevant unit, with η *)
| tunitT | tstarT
(* dependent pairs, with components of any sorts *)
| tsig (kA kB : kind) (A B : tm)              (* B binds 1 *)
| tpair (kA kB : kind) (a b : tm)
| tfst (kA kB : kind) (p : tm)
| tsnd (kA kB : kind) (p : tm)
(* sums of relevant or ghost types; [kC] is the sort of the motive *)
| tsum (k : kind) (A B : tm)
| tinl (k : kind) (a : tm)
| tinr (k : kind) (b : tm)
| tcase (k kC : kind) (A B C l r s : tm).    (* C binds 1 (z), l binds 1 (x), r binds 1 (y) *)

(** ** Renaming and substitution *)

Definition upr (r : nat -> nat) : nat -> nat := fun n => match n with 0 => 0 | S n => S (r n) end.

Fixpoint upr_n (k : nat) (r : nat -> nat) : nat -> nat :=
  match k with 0 => r | S k => upr (upr_n k r) end.

Fixpoint ren (r : nat -> nat) (t : tm) : tm :=
  match t with
  | tvar n => tvar (r n)
  | tsort k => tsort k
  | tpi kA kB A B => tpi kA kB (ren r A) (ren (upr r) B)
  | tlam kB A b => tlam kB (ren r A) (ren (upr r) b)
  | tapp kB f a => tapp kB (ren r f) (ren r a)
  | tunit => tunit | tstar => tstar | tempty => tempty
  | texfalso kB B a => texfalso kB (ren r B) (ren r a)
  | tid kA A a b => tid kA (ren r A) (ren r a) (ren r b)
  | trefl kA a => trefl kA (ren r a)
  | tJ kA kB A B d a b e => tJ kA kB (ren r A) (ren (upr_n 3 r) B) (ren (upr r) d) (ren r a) (ren r b) (ren r e)
  | tH P kA a e => tH P kA (ren r a) (ren r e)
  | topen P kA A => topen P kA (ren r A)
  | tbox P a => tbox P (ren r a)
  | tunbox P a => tunbox P (ren r a)
  | tclosed P kA A => tclosed P kA (ren r A)
  | tcbox P a => tcbox P (ren r a)
  | tletbox P B a b => tletbox P (ren (upr r) B) (ren r a) (ren (upr r) b)
  | text P kA A a => text P kA (ren r A) (ren r a)
  | tinS P a => tinS P (ren r a)
  | toutS P b s => toutS P (ren r b) (ren r s)
  | tdummy B => tdummy (ren r B)
  | tfall i kB A B => tfall i kB (ren r A) (ren (upr r) B)
  | tLam kB A b => tLam kB (ren r A) (ren (upr r) b)
  | tinst kB f a => tinst kB (ren r f) (ren r a)
  | tunitT => tunitT | tstarT => tstarT
  | tsig kA kB A B => tsig kA kB (ren r A) (ren (upr r) B)
  | tpair kA kB a b => tpair kA kB (ren r a) (ren r b)
  | tfst kA kB p => tfst kA kB (ren r p)
  | tsnd kA kB p => tsnd kA kB (ren r p)
  | tsum k A B => tsum k (ren r A) (ren r B)
  | tinl k a => tinl k (ren r a)
  | tinr k b => tinr k (ren r b)
  | tcase k kC A B C l rr s => tcase k kC (ren r A) (ren r B) (ren (upr r) C) (ren (upr r) l) (ren (upr r) rr) (ren r s)
  end.

Definition wk (t : tm) : tm := ren S t.

Definition ups (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => tvar 0 | S n => wk (s n) end.

Fixpoint ups_n (k : nat) (s : nat -> tm) : nat -> tm :=
  match k with 0 => s | S k => ups (ups_n k s) end.

Fixpoint subst (s : nat -> tm) (t : tm) : tm :=
  match t with
  | tvar n => s n
  | tsort k => tsort k
  | tpi kA kB A B => tpi kA kB (subst s A) (subst (ups s) B)
  | tlam kB A b => tlam kB (subst s A) (subst (ups s) b)
  | tapp kB f a => tapp kB (subst s f) (subst s a)
  | tunit => tunit | tstar => tstar | tempty => tempty
  | texfalso kB B a => texfalso kB (subst s B) (subst s a)
  | tid kA A a b => tid kA (subst s A) (subst s a) (subst s b)
  | trefl kA a => trefl kA (subst s a)
  | tJ kA kB A B d a b e =>
      tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (subst s e)
  | tH P kA a e => tH P kA (subst s a) (subst s e)
  | topen P kA A => topen P kA (subst s A)
  | tbox P a => tbox P (subst s a)
  | tunbox P a => tunbox P (subst s a)
  | tclosed P kA A => tclosed P kA (subst s A)
  | tcbox P a => tcbox P (subst s a)
  | tletbox P B a b => tletbox P (subst (ups s) B) (subst s a) (subst (ups s) b)
  | text P kA A a => text P kA (subst s A) (subst s a)
  | tinS P a => tinS P (subst s a)
  | toutS P b x => toutS P (subst s b) (subst s x)
  | tdummy B => tdummy (subst s B)
  | tfall i kB A B => tfall i kB (subst s A) (subst (ups s) B)
  | tLam kB A b => tLam kB (subst s A) (subst (ups s) b)
  | tinst kB f a => tinst kB (subst s f) (subst s a)
  | tunitT => tunitT | tstarT => tstarT
  | tsig kA kB A B => tsig kA kB (subst s A) (subst (ups s) B)
  | tpair kA kB a b => tpair kA kB (subst s a) (subst s b)
  | tfst kA kB p => tfst kA kB (subst s p)
  | tsnd kA kB p => tsnd kA kB (subst s p)
  | tsum k A B => tsum k (subst s A) (subst s B)
  | tinl k a => tinl k (subst s a)
  | tinr k b => tinr k (subst s b)
  | tcase k kC A B C l r x => tcase k kC (subst s A) (subst s B) (subst (ups s) C) (subst (ups s) l) (subst (ups s) r) (subst s x)
  end.

Definition scons (a : tm) (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => a | S n => s n end.

(** [t[a/0]]: instantiate the last-bound variable. *)
Definition inst1 (t a : tm) : tm := subst (scons a tvar) t.

(** [t[c/2, b/1, e/0]]: instantiate the three variables bound by a [J] motive. *)
Definition inst3 (t a b e : tm) : tm := subst (scons e (scons b (scons a tvar))) t.

(** [C[inl x / z]] and [C[inr y / z]], for the branches of [case]. *)
Definition sinlI (k : kind) : nat -> tm := scons (tinl k (tvar 0)) (fun n => tvar (S n)).
Definition sinrI (k : kind) : nat -> tm := scons (tinr k (tvar 0)) (fun n => tvar (S n)).

(** Non-dependent function type. *)
Definition arrow (kA kB : kind) (A B : tm) : tm := tpi kA kB A (wk B).

(** ** Contexts *)

Inductive entry : Type := evar (A : tm) (k : kind) | erestr (P : pred).
Definition ctx := list entry.

(** Variable lookup. Restrictions do not bind, so they are skipped. The
    type is weakened past the bindings after it. *)
Inductive lookup : ctx -> nat -> tm -> kind -> Prop :=
| look_here A k G : lookup (evar A k :: G) 0 (wk A) k
| look_there A k B k' G n : lookup G n A k -> lookup (evar B k' :: G) (S n) (wk A) k
| look_restr P G n A k : lookup G n A k -> lookup (erestr P :: G) n A k.

(** [Γ ⊢ ¶_P]. *)
Inductive haspred : ctx -> pred -> Prop :=
| hp_here P G : haspred (erestr P :: G) P
| hp_var A k G P : haspred G P -> haspred (evar A k :: G) P
| hp_restr Q G P : haspred G P -> haspred (erestr Q :: G) P
| hp_erase G : haspred G Pe -> haspred G Pc.

(** Computable lookup, to discharge [lookup] goals by computation. *)
Fixpoint nth_ty (G : ctx) (n : nat) : option (tm * kind) :=
  match G with
  | nil => None
  | erestr _ :: G => nth_ty G n
  | evar A k :: G =>
      match n with
      | 0 => Some (wk A, k)
      | S n => option_map (fun p => (wk (fst p), snd p)) (nth_ty G n)
      end
  end.

Lemma nth_lookup G n A k : nth_ty G n = Some (A, k) -> lookup G n A k.
Proof.
  revert n A k. induction G as [|[B k'|Q] G IH]; intros n A k H; cbn in H.
  - discriminate.
  - destruct n as [|n].
    + injection H as <- <-. constructor.
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in H; [|discriminate].
      injection H as <- <-. constructor. now apply IH.
  - constructor. now apply IH.
Qed.
