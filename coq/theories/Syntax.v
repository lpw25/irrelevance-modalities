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

Inductive tm : Type :=
| tvar (n : nat)
| tsort (k : kind)
| tpi (A B : tm)                      (* B binds 1 *)
| tlam (A b : tm)                     (* b binds 1 *)
| tapp (f a : tm)
| tunit | tstar | tempty
| texfalso (B a : tm)
| tid (A a b : tm)
| trefl (a : tm)
| tJ (B d a b e : tm)                 (* B binds 3 (x, y, p), d binds 1 (z) *)
| tH (P : pred) (e : tm)
| topen (P : pred) (A : tm)
| tbox (P : pred) (a : tm)
| tunbox (P : pred) (a : tm)
| tclosed (P : pred) (A : tm)
| tcbox (P : pred) (a : tm)
| tletbox (P : pred) (B a b : tm)     (* B binds 1 (y), b binds 1 (x) *)
| text (P : pred) (A a : tm)
| tinS (P : pred) (a : tm)
| toutS (P : pred) (a : tm)
| tdummy (B : tm)
| tfall (A B : tm)                    (* B binds 1 *)
| tLam (A b : tm)                     (* b binds 1 *)
| tinst (f a : tm).

(** ** Renaming and substitution *)

Definition upr (r : nat -> nat) : nat -> nat := fun n => match n with 0 => 0 | S n => S (r n) end.

Fixpoint upr_n (k : nat) (r : nat -> nat) : nat -> nat :=
  match k with 0 => r | S k => upr (upr_n k r) end.

Fixpoint ren (r : nat -> nat) (t : tm) : tm :=
  match t with
  | tvar n => tvar (r n)
  | tsort k => tsort k
  | tpi A B => tpi (ren r A) (ren (upr r) B)
  | tlam A b => tlam (ren r A) (ren (upr r) b)
  | tapp f a => tapp (ren r f) (ren r a)
  | tunit => tunit | tstar => tstar | tempty => tempty
  | texfalso B a => texfalso (ren r B) (ren r a)
  | tid A a b => tid (ren r A) (ren r a) (ren r b)
  | trefl a => trefl (ren r a)
  | tJ B d a b e => tJ (ren (upr_n 3 r) B) (ren (upr r) d) (ren r a) (ren r b) (ren r e)
  | tH P e => tH P (ren r e)
  | topen P A => topen P (ren r A)
  | tbox P a => tbox P (ren r a)
  | tunbox P a => tunbox P (ren r a)
  | tclosed P A => tclosed P (ren r A)
  | tcbox P a => tcbox P (ren r a)
  | tletbox P B a b => tletbox P (ren (upr r) B) (ren r a) (ren (upr r) b)
  | text P A a => text P (ren r A) (ren r a)
  | tinS P a => tinS P (ren r a)
  | toutS P a => toutS P (ren r a)
  | tdummy B => tdummy (ren r B)
  | tfall A B => tfall (ren r A) (ren (upr r) B)
  | tLam A b => tLam (ren r A) (ren (upr r) b)
  | tinst f a => tinst (ren r f) (ren r a)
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
  | tpi A B => tpi (subst s A) (subst (ups s) B)
  | tlam A b => tlam (subst s A) (subst (ups s) b)
  | tapp f a => tapp (subst s f) (subst s a)
  | tunit => tunit | tstar => tstar | tempty => tempty
  | texfalso B a => texfalso (subst s B) (subst s a)
  | tid A a b => tid (subst s A) (subst s a) (subst s b)
  | trefl a => trefl (subst s a)
  | tJ B d a b e => tJ (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (subst s e)
  | tH P e => tH P (subst s e)
  | topen P A => topen P (subst s A)
  | tbox P a => tbox P (subst s a)
  | tunbox P a => tunbox P (subst s a)
  | tclosed P A => tclosed P (subst s A)
  | tcbox P a => tcbox P (subst s a)
  | tletbox P B a b => tletbox P (subst (ups s) B) (subst s a) (subst (ups s) b)
  | text P A a => text P (subst s A) (subst s a)
  | tinS P a => tinS P (subst s a)
  | toutS P a => toutS P (subst s a)
  | tdummy B => tdummy (subst s B)
  | tfall A B => tfall (subst s A) (subst (ups s) B)
  | tLam A b => tLam (subst s A) (subst (ups s) b)
  | tinst f a => tinst (subst s f) (subst s a)
  end.

Definition scons (a : tm) (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => a | S n => s n end.

(** [t[a/0]]: instantiate the last-bound variable. *)
Definition inst1 (t a : tm) : tm := subst (scons a tvar) t.

(** [t[c/2, b/1, e/0]]: instantiate the three variables bound by a [J] motive. *)
Definition inst3 (t a b e : tm) : tm := subst (scons e (scons b (scons a tvar))) t.

(** Non-dependent function type. *)
Definition arrow (A B : tm) : tm := tpi A (wk B).

(** ** Contexts *)

Inductive entry : Type := evar (A : tm) | erestr (P : pred).
Definition ctx := list entry.

(** Variable lookup. Restrictions do not bind, so they are skipped. The
    type is weakened past the bindings after it. *)
Inductive lookup : ctx -> nat -> tm -> Prop :=
| look_here A G : lookup (evar A :: G) 0 (wk A)
| look_there A B G n : lookup G n A -> lookup (evar B :: G) (S n) (wk A)
| look_restr P G n A : lookup G n A -> lookup (erestr P :: G) n A.

(** [Γ ⊢ ¶_P]. *)
Inductive haspred : ctx -> pred -> Prop :=
| hp_here P G : haspred (erestr P :: G) P
| hp_var A G P : haspred G P -> haspred (evar A :: G) P
| hp_restr Q G P : haspred G P -> haspred (erestr Q :: G) P
| hp_erase G : haspred G Pe -> haspred G Pc.

(** Computable lookup, to discharge [lookup] goals by computation. *)
Fixpoint nth_ty (G : ctx) (n : nat) : option tm :=
  match G with
  | nil => None
  | erestr _ :: G => nth_ty G n
  | evar A :: G => match n with 0 => Some (wk A) | S n => option_map wk (nth_ty G n) end
  end.

Lemma nth_lookup G n A : nth_ty G n = Some A -> lookup G n A.
Proof.
  revert n A. induction G as [|[B|Q] G IH]; intros n A H; cbn in H.
  - discriminate.
  - destruct n as [|n].
    + injection H as <-. constructor.
    + destruct (nth_ty G n) as [A'|] eqn:E; cbn in H; [|discriminate].
      injection H as <-. constructor. now apply IH.
  - constructor. now apply IH.
Qed.
