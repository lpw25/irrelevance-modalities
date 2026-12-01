(** * The target theory: MLTT with SProp and unit-eta. Raw syntax.

    Russell-style universes ([tSort]), Curry-style lambdas, Σ-types, a unit
    type with η, binary sums, identity types with based [J], and the strict
    propositions [⊤], [⊥] and [‖A‖]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Inductive tsrt : Type := TU (i : nat) | TS.

Inductive ttm : Type :=
| tV (n : nat)
| tSort (s : tsrt)
| tPi (A B : ttm)                 (* B binds 1 *)
| tLam (b : ttm)                  (* b binds 1 *)
| tApp (f a : ttm)
| tSig (A B : ttm)                (* B binds 1 *)
| tPair (a b : ttm)
| tFst (p : ttm)
| tSnd (p : ttm)
| tUnit | tTt
| tSum (A B : ttm)
| tInl (a : ttm) | tInr (a : ttm)
| tCase (P l r s : ttm)           (* P, l, r bind 1 *)
| tId (A a b : ttm)
| tRefl
| tJ (P d e : ttm)                (* P binds 2 (y, q) *)
| tTop | tTtS | tBot
| tBotE (A e : ttm)
| tSq (A : ttm) | tSqI (a : ttm)
| tSqE (P f s : ttm).             (* f binds 1 *)

(** ** Renaming *)

Definition upr (r : nat -> nat) : nat -> nat := fun n => match n with 0 => 0 | S n => S (r n) end.

Fixpoint tren (r : nat -> nat) (t : ttm) : ttm :=
  match t with
  | tV n => tV (r n)
  | tSort s => tSort s
  | tPi A B => tPi (tren r A) (tren (upr r) B)
  | tLam b => tLam (tren (upr r) b)
  | tApp f a => tApp (tren r f) (tren r a)
  | tSig A B => tSig (tren r A) (tren (upr r) B)
  | tPair a b => tPair (tren r a) (tren r b)
  | tFst p => tFst (tren r p)
  | tSnd p => tSnd (tren r p)
  | tUnit => tUnit | tTt => tTt
  | tSum A B => tSum (tren r A) (tren r B)
  | tInl a => tInl (tren r a)
  | tInr a => tInr (tren r a)
  | tCase P l rr s => tCase (tren (upr r) P) (tren (upr r) l) (tren (upr r) rr) (tren r s)
  | tId A a b => tId (tren r A) (tren r a) (tren r b)
  | tRefl => tRefl
  | tJ P d e => tJ (tren (upr (upr r)) P) (tren r d) (tren r e)
  | tTop => tTop | tTtS => tTtS | tBot => tBot
  | tBotE A e => tBotE (tren r A) (tren r e)
  | tSq A => tSq (tren r A)
  | tSqI a => tSqI (tren r a)
  | tSqE P f s => tSqE (tren r P) (tren (upr r) f) (tren r s)
  end.

Definition twk (t : ttm) : ttm := tren S t.

(** ** Substitution *)

Definition ups (s : nat -> ttm) : nat -> ttm :=
  fun n => match n with 0 => tV 0 | S n => twk (s n) end.

Fixpoint tsubst (s : nat -> ttm) (t : ttm) : ttm :=
  match t with
  | tV n => s n
  | tSort k => tSort k
  | tPi A B => tPi (tsubst s A) (tsubst (ups s) B)
  | tLam b => tLam (tsubst (ups s) b)
  | tApp f a => tApp (tsubst s f) (tsubst s a)
  | tSig A B => tSig (tsubst s A) (tsubst (ups s) B)
  | tPair a b => tPair (tsubst s a) (tsubst s b)
  | tFst p => tFst (tsubst s p)
  | tSnd p => tSnd (tsubst s p)
  | tUnit => tUnit | tTt => tTt
  | tSum A B => tSum (tsubst s A) (tsubst s B)
  | tInl a => tInl (tsubst s a)
  | tInr a => tInr (tsubst s a)
  | tCase P l r x => tCase (tsubst (ups s) P) (tsubst (ups s) l) (tsubst (ups s) r) (tsubst s x)
  | tId A a b => tId (tsubst s A) (tsubst s a) (tsubst s b)
  | tRefl => tRefl
  | tJ P d e => tJ (tsubst (ups (ups s)) P) (tsubst s d) (tsubst s e)
  | tTop => tTop | tTtS => tTtS | tBot => tBot
  | tBotE A e => tBotE (tsubst s A) (tsubst s e)
  | tSq A => tSq (tsubst s A)
  | tSqI a => tSqI (tsubst s a)
  | tSqE P f x => tSqE (tsubst s P) (tsubst (ups s) f) (tsubst s x)
  end.

Definition scons {X : Type} (a : X) (s : nat -> X) : nat -> X :=
  fun n => match n with 0 => a | S n => s n end.

(** [t[a/0]]. *)
Definition tinst (t a : ttm) : ttm := tsubst (scons a tV) t.

(** [t[a/1, b/0]]. *)
Definition tinst2 (t a b : ttm) : ttm := tsubst (scons b (scons a tV)) t.

(** ** The σ-calculus *)

Ltac ih_solve :=
  match goal with
  | |- ?x = ?x => reflexivity
  | IH : forall _ _, _ -> tren _ ?t = tren _ ?t |- tren _ ?t = tren _ ?t => apply IH
  | IH : forall _ _, _ -> tsubst _ ?t = tsubst _ ?t |- tsubst _ ?t = tsubst _ ?t => apply IH
  end.

Lemma upr_ext r r' : (forall n, r n = r' n) -> forall n, upr r n = upr r' n.
Proof. intros H [|n]; cbn; auto. Qed.

Lemma tren_ext r r' t : (forall n, r n = r' n) -> tren r t = tren r' t.
Proof.
  revert r r'. induction t; intros r r' H; cbn; f_equal; auto;
    ih_solve; repeat apply upr_ext; auto.
Qed.

Lemma ups_ext sg sg' : (forall n, sg n = sg' n) -> forall n, ups sg n = ups sg' n.
Proof. intros H [|n]; cbn; [reflexivity | now rewrite H]. Qed.

Lemma tsubst_ext sg sg' t : (forall n, sg n = sg' n) -> tsubst sg t = tsubst sg' t.
Proof.
  revert sg sg'. induction t; intros sg sg' H; cbn; f_equal; auto;
    ih_solve; repeat apply ups_ext; auto.
Qed.

Lemma upr_comp r r' n : upr r (upr r' n) = upr (fun m => r (r' m)) n.
Proof. destruct n; reflexivity. Qed.

Lemma tren_tren r r' t : tren r (tren r' t) = tren (fun n => r (r' n)) t.
Proof.
  revert r r'. induction t; intros r r'; cbn; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4; try reflexivity;
    apply tren_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma ups_ren r sg n : ups (fun m => sg (r m)) n = ups sg (upr r n).
Proof. destruct n; reflexivity. Qed.

Lemma tsubst_tren sg r t : tsubst sg (tren r t) = tsubst (fun n => sg (r n)) t.
Proof.
  revert sg r. induction t; intros sg r; cbn; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4; try reflexivity;
    apply tsubst_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma ren_ups r sg n : tren (upr r) (ups sg n) = ups (fun m => tren r (sg m)) n.
Proof.
  destruct n; cbn; [reflexivity|]. unfold twk. rewrite !tren_tren. apply tren_ext. reflexivity.
Qed.

Lemma tren_tsubst r sg t : tren r (tsubst sg t) = tsubst (fun n => tren r (sg n)) t.
Proof.
  revert r sg. induction t; intros r sg; cbn; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4; try reflexivity;
    apply tsubst_ext; intros [|[|n]]; cbn; unfold twk; rewrite ?tren_tren; try reflexivity;
    apply tren_ext; reflexivity.
Qed.

Lemma ups_comp sg sg' n : tsubst (ups sg) (ups sg' n) = ups (fun m => tsubst sg (sg' m)) n.
Proof.
  destruct n; cbn; [reflexivity|]. unfold twk.
  rewrite tsubst_tren, tren_tsubst. apply tsubst_ext. reflexivity.
Qed.

Lemma tsubst_tsubst sg sg' t : tsubst sg (tsubst sg' t) = tsubst (fun n => tsubst sg (sg' n)) t.
Proof.
  revert sg sg'. induction t; intros sg sg'; cbn; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4; try reflexivity;
    apply tsubst_ext; intros [|[|n]]; cbn; unfold twk; try reflexivity;
    rewrite ?tsubst_tren, ?tren_tsubst; apply tsubst_ext; intros; cbn; unfold twk;
    rewrite ?tren_tren; reflexivity.
Qed.

Lemma ups_id n : ups tV n = tV n.
Proof. destruct n; reflexivity. Qed.

Lemma tsubst_id_ext sg t : (forall n, sg n = tV n) -> tsubst sg t = t.
Proof.
  revert sg. induction t; intros sg H; cbn; f_equal; auto;
    (apply IHt || apply IHt1 || apply IHt2 || apply IHt3 || apply IHt4); intros [|[|n]]; cbn;
    rewrite ?H; try reflexivity; unfold twk; cbn; rewrite ?H; reflexivity.
Qed.

Lemma tsubst_id t : tsubst tV t = t.
Proof. apply tsubst_id_ext. reflexivity. Qed.

Lemma tren_as_tsubst r t : tren r t = tsubst (fun n => tV (r n)) t.
Proof.
  revert r. induction t; intros r; cbn; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4; try reflexivity;
    apply tsubst_ext; intros [|[|n]]; reflexivity.
Qed.

(** Useful instances. *)

Lemma tinst_twk t a : tinst (twk t) a = t.
Proof. unfold tinst, twk. rewrite tsubst_tren. apply tsubst_id. Qed.

(** ** Commutation with instantiation *)

Lemma ups_scons_tV sg a n :
  tsubst (scons (tsubst sg a) sg) (ups (fun m => tV m) n) = scons (tsubst sg a) sg n.
Proof. destruct n; reflexivity. Qed.

Lemma tsubst_tinst sg t a : tsubst sg (tinst t a) = tinst (tsubst (ups sg) t) (tsubst sg a).
Proof.
  unfold tinst. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity|].
  unfold twk. rewrite tsubst_tren. symmetry. apply tsubst_id.
Qed.

Lemma tsubst_tinst2 sg t a b :
  tsubst sg (tinst2 t a b) = tinst2 (tsubst (ups (ups sg)) t) (tsubst sg a) (tsubst sg b).
Proof.
  unfold tinst2. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold twk. rewrite !tsubst_tren. symmetry. apply tsubst_id.
Qed.

Lemma tsubst_twk sg t : tsubst (ups sg) (twk t) = twk (tsubst sg t).
Proof. unfold twk. rewrite tsubst_tren, tren_tsubst. reflexivity. Qed.

(** ** Closed terms

    [clb k t] holds when the free variables of [t] are all below [k]. A
    substitution then only matters on [0 .. k-1]. *)

Fixpoint clb (k : nat) (t : ttm) : bool :=
  match t with
  | tV n => Nat.ltb n k
  | tSort _ => true
  | tPi A B => clb k A && clb (S k) B
  | tLam b => clb (S k) b
  | tApp f a => clb k f && clb k a
  | tSig A B => clb k A && clb (S k) B
  | tPair a b => clb k a && clb k b
  | tFst p => clb k p
  | tSnd p => clb k p
  | tUnit | tTt => true
  | tSum A B => clb k A && clb k B
  | tInl a => clb k a
  | tInr a => clb k a
  | tCase P l r s => clb (S k) P && clb (S k) l && clb (S k) r && clb k s
  | tId A a b => clb k A && clb k a && clb k b
  | tRefl => true
  | tJ P d e => clb (S (S k)) P && clb k d && clb k e
  | tTop | tTtS | tBot => true
  | tBotE A e => clb k A && clb k e
  | tSq A => clb k A
  | tSqI a => clb k a
  | tSqE P f s => clb k P && clb (S k) f && clb k s
  end.

Lemma ups_agree k sg sg' : (forall n, n < k -> sg n = sg' n) -> forall n, n < S k -> ups sg n = ups sg' n.
Proof. intros H [|n] Hn; cbn; [reflexivity | rewrite H; [reflexivity | lia]]. Qed.

Lemma clb_subst t : forall k sg sg', clb k t = true -> (forall n, n < k -> sg n = sg' n) -> tsubst sg t = tsubst sg' t.
Proof.
  induction t; intros k sg sg' H Hs; cbn in *;
    repeat match goal with H : andb _ _ = true |- _ => apply andb_prop in H; destruct H end;
    try (apply Hs; apply Nat.ltb_lt; exact H); f_equal.
  all: try reflexivity; first [ eapply IHt | eapply IHt1 | eapply IHt2 | eapply IHt3 | eapply IHt4 ];
    first [ eassumption | apply ups_agree, ups_agree, Hs | apply ups_agree, Hs | exact Hs ].
Qed.
