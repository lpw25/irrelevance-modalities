(** * Raw syntax of SepTT, with de Bruijn indices.

    This file and Typing.v are a deep embedding of SepTT, independent of the
    model. Restrictions [¶_P] in contexts do not bind variables. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Inductive pred : Type := Pc | Pe.

(** The cohesive modalities: [♭] (discrete) and [♯] (codiscrete). *)
Inductive lockm : Type := Mflat | Msharp.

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

(** [𝕂(P)]: the sort of closed modalities. *)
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
| tletbox (P : pred) (kA kC : kind) (A B a b : tm) (* [a : ●_P A], A of sort kA (an annotation);
                                                  B binds 1 (y), b binds 1 (x) *)
| tdummy (B : tm)
| tfall (kA kB : kind) (A B : tm)              (* B binds 1 *)
| tLam (kA kB : kind) (A b : tm)              (* b binds 1 *)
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
| tcase (k kC : kind) (A B C l r s : tm)     (* C binds 1 (z), l binds 1 (x), r binds 1 (y) *)
(* the cohesive modalities: [♭A], [a♭], [let u♭ ≔ M in N] (with motive),
   [♯A], [a♯], [M♮] *)
| tflat (k : kind) (A : tm)
| tfint (a : tm)
| tflet (kC k : kind) (A C M N : tm)         (* M : ♭A of sort k; C binds 1 (x : ♭A), N binds 1 (crisp u) *)
| tsharp (k : kind) (A : tm)
| tsint (a : tm)
| tsel (M : tm)
(* transport that moves only validity: [coe] along [e : Id(A, x, y)] in the
   family [P] (which binds 1) *)
| tcoe (kA k : kind) (A P x y e v : tm)
(* [∃(i : A). B], the dependent sum without its first component: an indexed
   join over [A] of a family [B] constant under the ♯-lock and [¶] *)
| texists (kA k : kind) (A B : tm)            (* B binds 1 *)
| tpack (kA k : kind) (a t : tm)              (* [a] is an annotation *)
| tunpack (kA k kC : kind) (A B C c s : tm).  (* B binds 1, C binds 1 (z), c binds 2 (i, x) *)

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
  | tletbox P kA kC A B a b => tletbox P kA kC (ren r A) (ren (upr r) B) (ren r a) (ren (upr r) b)
  | tdummy B => tdummy (ren r B)
  | tfall i kB A B => tfall i kB (ren r A) (ren (upr r) B)
  | tLam kA kB A b => tLam kA kB (ren r A) (ren (upr r) b)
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
  | tflat k A => tflat k (ren r A)
  | tfint a => tfint (ren r a)
  | tflet kC k A C M N => tflet kC k (ren r A) (ren (upr r) C) (ren r M) (ren (upr r) N)
  | tsharp k A => tsharp k (ren r A)
  | tsint a => tsint (ren r a)
  | tsel M => tsel (ren r M)
  | tcoe kA k A P x y e v => tcoe kA k (ren r A) (ren (upr r) P) (ren r x) (ren r y) (ren r e) (ren r v)
  | texists kA k A B => texists kA k (ren r A) (ren (upr r) B)
  | tpack kA k a t => tpack kA k (ren r a) (ren r t)
  | tunpack kA k kC A B C c s =>
      tunpack kA k kC (ren r A) (ren (upr r) B) (ren (upr r) C) (ren (upr_n 2 r) c) (ren r s)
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
  | tletbox P kA kC A B a b => tletbox P kA kC (subst s A) (subst (ups s) B) (subst s a) (subst (ups s) b)
  | tdummy B => tdummy (subst s B)
  | tfall i kB A B => tfall i kB (subst s A) (subst (ups s) B)
  | tLam kA kB A b => tLam kA kB (subst s A) (subst (ups s) b)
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
  | tflat k A => tflat k (subst s A)
  | tfint a => tfint (subst s a)
  | tflet kC k A C M N => tflet kC k (subst s A) (subst (ups s) C) (subst s M) (subst (ups s) N)
  | tsharp k A => tsharp k (subst s A)
  | tsint a => tsint (subst s a)
  | tsel M => tsel (subst s M)
  | tcoe kA k A P x y e v => tcoe kA k (subst s A) (subst (ups s) P) (subst s x) (subst s y) (subst s e) (subst s v)
  | texists kA k A B => texists kA k (subst s A) (subst (ups s) B)
  | tpack kA k a t => tpack kA k (subst s a) (subst s t)
  | tunpack kA k kC A B C c x =>
      tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups_n 2 s) c) (subst s x)
  end.

Definition scons (a : tm) (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => a | S n => s n end.

(** [t[a/0]]: instantiate the last-bound variable. *)
Definition inst1 (t a : tm) : tm := subst (scons a tvar) t.

(** [t[a/1, b/0]]: instantiate the two variables bound by the body of [unpack]. *)
Definition inst2 (t a b : tm) : tm := subst (scons b (scons a tvar)) t.

(** [C[pack i x / z]], for the body of [unpack]. *)
Definition packI (kA k : kind) : nat -> tm := scons (tpack kA k (tvar 1) (tvar 0)) (fun n => tvar (S (S n))).

(** [t[c/2, b/1, e/0]]: instantiate the three variables bound by a [J] motive. *)
Definition inst3 (t a b e : tm) : tm := subst (scons e (scons b (scons a tvar))) t.

(** [C[inl x / z]] and [C[inr y / z]], for the branches of [case]. *)
Definition sinlI (k : kind) : nat -> tm := scons (tinl k (tvar 0)) (fun n => tvar (S n)).
Definition sinrI (k : kind) : nat -> tm := scons (tinr k (tvar 0)) (fun n => tvar (S n)).

(** [C[u♭ / x]]: the motive of [let u♭ ≔ M in N] at the crisp variable. *)
Definition flatinst (C : tm) : tm := subst (scons (tfint (tvar 0)) (fun n => tvar (S n))) C.

(** Non-dependent function type. *)
Definition arrow (kA kB : kind) (A B : tm) : tm := tpi kA kB A (wk B).

(** ** Contexts *)

(** Entries: ordinary (cohesive) variables, crisp variables, phase
    restrictions, and locks. Restrictions and locks do not bind. *)
Inductive entry : Type :=
| evar (A : tm) (k : kind)
| erestr (P : pred)
| ecrisp (A : tm) (k : kind)
| elock (m : lockm).
Definition ctx := list entry.

(** [Γ ⊢ ¶_P]. Restrictions survive locks: phase propositions are
    discrete. *)
Inductive haspred : ctx -> pred -> Prop :=
| hp_here P G : haspred (erestr P :: G) P
| hp_var A k G P : haspred G P -> haspred (evar A k :: G) P
| hp_restr Q G P : haspred G P -> haspred (erestr Q :: G) P
| hp_erase G : haspred G Pe -> haspred G Pc
| hp_crisp A k G P : haspred G P -> haspred (ecrisp A k :: G) P
| hp_lock m G P : haspred G P -> haspred (elock m :: G) P.

(** Variable lookup ([lookup]) and crisp lookup ([clookup]: the variable
    may be used crisply). Restrictions and locks do not bind; the type is
    weakened past the bindings after it.
    - A [♯]-lock hides nothing, and makes every variable crisp.
    - A [♭]-lock hides the non-crisp variables.
    - Under a phase, every variable is crisp. *)
Inductive lookup : ctx -> nat -> tm -> kind -> Prop :=
| look_here A k G : lookup (evar A k :: G) 0 (wk A) k
| look_there A k B k' G n : lookup G n A k -> lookup (evar B k' :: G) (S n) (wk A) k
| look_restr P G n A k : lookup G n A k -> lookup (erestr P :: G) n A k
| look_chere A k G : lookup (ecrisp A k :: G) 0 (wk A) k
| look_cthere A k B k' G n : lookup G n A k -> lookup (ecrisp B k' :: G) (S n) (wk A) k
| look_sharp G n A k : lookup G n A k -> lookup (elock Msharp :: G) n A k
| look_flat G n A k : clookup G n A k -> lookup (elock Mflat :: G) n A k
with clookup : ctx -> nat -> tm -> kind -> Prop :=
| cl_here A k G : clookup (ecrisp A k :: G) 0 (wk A) k
| cl_there A k B k' G n : clookup G n A k -> clookup (evar B k' :: G) (S n) (wk A) k
| cl_cthere A k B k' G n : clookup G n A k -> clookup (ecrisp B k' :: G) (S n) (wk A) k
| cl_restr P G n A k : clookup G n A k -> clookup (erestr P :: G) n A k
| cl_flat G n A k : clookup G n A k -> clookup (elock Mflat :: G) n A k
| cl_sharp G n A k : lookup G n A k -> clookup (elock Msharp :: G) n A k
| cl_phase G n A k : lookup G n A k -> haspred G Pc -> clookup G n A k.

Scheme lookup_mut := Induction for lookup Sort Prop
  with clookup_mut := Induction for clookup Sort Prop.
Combined Scheme look_mut from lookup_mut, clookup_mut.

(** Computable (raw) lookup: it ignores modalities. *)
Fixpoint nth_ty (G : ctx) (n : nat) : option (tm * kind) :=
  match G with
  | nil => None
  | erestr _ :: G => nth_ty G n
  | elock _ :: G => nth_ty G n
  | evar A k :: G | ecrisp A k :: G =>
      match n with
      | 0 => Some (wk A, k)
      | S n => option_map (fun p => (wk (fst p), snd p)) (nth_ty G n)
      end
  end.

(** A context without locks. *)
Fixpoint nolock (G : ctx) : Prop :=
  match G with
  | nil => True
  | elock _ :: _ => False
  | _ :: G => nolock G
  end.

Lemma nth_lookup G n A k : nolock G -> nth_ty G n = Some (A, k) -> lookup G n A k.
Proof.
  revert n A k. induction G as [|[B k'|Q|B k'|m] G IH]; intros n A k NL H; cbn in H, NL.
  - discriminate.
  - destruct n as [|n].
    + injection H as <- <-. constructor.
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in H; [|discriminate].
      injection H as <- <-. constructor. now apply IH.
  - constructor. now apply IH.
  - destruct n as [|n].
    + injection H as <- <-. constructor.
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in H; [|discriminate].
      injection H as <- <-. constructor. now apply IH.
  - contradiction.
Qed.

(** Lookup with the type up to an equation, for proof search. *)
Lemma look_here' A k G A' : A' = wk A -> lookup (evar A k :: G) 0 A' k.
Proof. intros ->. constructor. Qed.
Lemma look_there' A k B k' G n A' : lookup G n A k -> A' = wk A -> lookup (evar B k' :: G) (S n) A' k.
Proof. intros H ->. now constructor. Qed.
Lemma look_chere' A k G A' : A' = wk A -> lookup (ecrisp A k :: G) 0 A' k.
Proof. intros ->. constructor. Qed.
Lemma look_cthere' A k B k' G n A' : lookup G n A k -> A' = wk A -> lookup (ecrisp B k' :: G) (S n) A' k.
Proof. intros H ->. now constructor. Qed.
Lemma cl_here' A k G A' : A' = wk A -> clookup (ecrisp A k :: G) 0 A' k.
Proof. intros ->. constructor. Qed.
Lemma cl_there' A k B k' G n A' : clookup G n A k -> A' = wk A -> clookup (evar B k' :: G) (S n) A' k.
Proof. intros H ->. now constructor. Qed.
Lemma cl_cthere' A k B k' G n A' : clookup G n A k -> A' = wk A -> clookup (ecrisp B k' :: G) (S n) A' k.
Proof. intros H ->. now constructor. Qed.

(** Proves [lookup]/[clookup] goals in concrete contexts (the variable
    must be reached through visible entries). *)
Ltac lk :=
  lazymatch goal with
  | |- lookup (erestr _ :: _) _ _ _ => apply look_restr; lk
  | |- lookup (elock Msharp :: _) _ _ _ => apply look_sharp; lk
  | |- lookup (elock Mflat :: _) _ _ _ => apply look_flat; lk
  | |- clookup (erestr _ :: _) _ _ _ => apply cl_restr; lk
  | |- clookup (elock Mflat :: _) _ _ _ => apply cl_flat; lk
  | |- clookup (elock Msharp :: _) _ _ _ => apply cl_sharp; lk
  | |- lookup (evar _ _ :: _) 0 _ _ => eapply look_here'; reflexivity
  | |- lookup (ecrisp _ _ :: _) 0 _ _ => eapply look_chere'; reflexivity
  | |- clookup (ecrisp _ _ :: _) 0 _ _ => eapply cl_here'; reflexivity
  | |- lookup (evar _ _ :: _) (S _) _ _ => eapply look_there'; [lk | reflexivity]
  | |- lookup (ecrisp _ _ :: _) (S _) _ _ => eapply look_cthere'; [lk | reflexivity]
  | |- clookup (evar _ _ :: _) (S _) _ _ => eapply cl_there'; [lk | reflexivity]
  | |- clookup (ecrisp _ _ :: _) (S _) _ _ => eapply cl_cthere'; [lk | reflexivity]
  end.
