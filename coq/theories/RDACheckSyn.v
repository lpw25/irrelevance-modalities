(** * Annotated target terms: syntax and erasure.

    The verified checker of [RDCheck.v] compares types syntactically. To
    compare them up to β- and J-β-conversion, without inversion or
    injectivity for [N], we work on an annotated syntax [atm]: each
    eliminator records the types that the corresponding computation rule
    of [N] needs as premises.
    - [aLam A B b] and [aApp A B f a]: the domain and codomain of the
      function ([E_beta]);
    - [aPair A B a b], [aFst A B p], [aSnd A B p]: the Σ-type
      ([E_fst], [E_snd]);
    - [aInl A B a], [aInr A B a], [aCase A B P l r s]: the summands
      ([E_case_inl], [E_case_inr]);
    - [aJ A a b P d e]: the type [A] and the endpoints [a], [b] of the
      type of [e] ([E_J_beta]).
    - [aAsc c A a]: a type ascription, erased to [(λT. λx. x) A a]. When
      the flag [c] is [true], the ascription is closed: substitution
      leaves it alone (so large closed combinators are not copied), and
      its erasure is closed by construction ([cl]).
    [er] erases annotations to [N]'s syntax [ttm]. Renaming and
    substitution commute with erasure ([er_ren], [er_subst]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import TSyntax.

Inductive atm : Type :=
| aV (n : nat)
| aSort (s : tsrt)
| aPi (A B : atm)                          (* B binds 1 *)
| aLam (A B b : atm)                       (* B, b bind 1 *)
| aApp (A B f a : atm)                     (* B binds 1 *)
| aSig (A B : atm)                         (* B binds 1 *)
| aPair (A B a b : atm)                    (* B binds 1 *)
| aFst (A B p : atm)                       (* B binds 1 *)
| aSnd (A B p : atm)                       (* B binds 1 *)
| aUnit | aTt
| aSum (A B : atm)
| aInl (A B a : atm) | aInr (A B a : atm)
| aCase (A B P l r s : atm)                (* P, l, r bind 1 *)
| aId (A a b : atm)
| aRefl
| aJ (A a b P d e : atm)                   (* P binds 2 *)
| aTop | aTtS | aBot
| aBotE (A e : atm)
| aSq (A : atm) | aSqI (a : atm)
| aSqE (P f s : atm)                       (* f binds 1 *)
| aAsc (c : bool) (A a : atm).             (* ascription [a : A]; [c]: closed *)

(** Closing a term: free variables become [tUnit]. On closed terms it is
    the identity ([cl_closed]). *)
Definition cl (t : ttm) : ttm := tsubst (fun _ => tUnit) t.

Fixpoint er (t : atm) : ttm :=
  match t with
  | aV n => tV n
  | aSort s => tSort s
  | aPi A B => tPi (er A) (er B)
  | aLam _ _ b => tLam (er b)
  | aApp _ _ f a => tApp (er f) (er a)
  | aSig A B => tSig (er A) (er B)
  | aPair _ _ a b => tPair (er a) (er b)
  | aFst _ _ p => tFst (er p)
  | aSnd _ _ p => tSnd (er p)
  | aUnit => tUnit | aTt => tTt
  | aSum A B => tSum (er A) (er B)
  | aInl _ _ a => tInl (er a)
  | aInr _ _ a => tInr (er a)
  | aCase _ _ P l r s => tCase (er P) (er l) (er r) (er s)
  | aId A a b => tId (er A) (er a) (er b)
  | aRefl => tRefl
  | aJ _ _ _ P d e => tJ (er P) (er d) (er e)
  | aTop => tTop | aTtS => tTtS | aBot => tBot
  | aBotE A e => tBotE (er A) (er e)
  | aSq A => tSq (er A)
  | aSqI a => tSqI (er a)
  | aSqE P f s => tSqE (er P) (er f) (er s)
  | aAsc c A a =>
      if c then tApp (tApp (tLam (tLam (tV 0))) (cl (er A))) (cl (er a))
      else tApp (tApp (tLam (tLam (tV 0))) (er A)) (er a)
  end.

(** ** Renaming and substitution *)

Fixpoint aren (r : nat -> nat) (t : atm) : atm :=
  match t with
  | aV n => aV (r n)
  | aSort s => aSort s
  | aPi A B => aPi (aren r A) (aren (upr r) B)
  | aLam A B b => aLam (aren r A) (aren (upr r) B) (aren (upr r) b)
  | aApp A B f a => aApp (aren r A) (aren (upr r) B) (aren r f) (aren r a)
  | aSig A B => aSig (aren r A) (aren (upr r) B)
  | aPair A B a b => aPair (aren r A) (aren (upr r) B) (aren r a) (aren r b)
  | aFst A B p => aFst (aren r A) (aren (upr r) B) (aren r p)
  | aSnd A B p => aSnd (aren r A) (aren (upr r) B) (aren r p)
  | aUnit => aUnit | aTt => aTt
  | aSum A B => aSum (aren r A) (aren r B)
  | aInl A B a => aInl (aren r A) (aren r B) (aren r a)
  | aInr A B a => aInr (aren r A) (aren r B) (aren r a)
  | aCase A B P l rr s =>
      aCase (aren r A) (aren r B) (aren (upr r) P) (aren (upr r) l) (aren (upr r) rr) (aren r s)
  | aId A a b => aId (aren r A) (aren r a) (aren r b)
  | aRefl => aRefl
  | aJ A a b P d e => aJ (aren r A) (aren r a) (aren r b) (aren (upr (upr r)) P) (aren r d) (aren r e)
  | aTop => aTop | aTtS => aTtS | aBot => aBot
  | aBotE A e => aBotE (aren r A) (aren r e)
  | aSq A => aSq (aren r A)
  | aSqI a => aSqI (aren r a)
  | aSqE P f s => aSqE (aren r P) (aren (upr r) f) (aren r s)
  | aAsc c A a => if c then aAsc true A a else aAsc false (aren r A) (aren r a)
  end.

Definition awk (t : atm) : atm := aren S t.

Definition aups (sg : nat -> atm) : nat -> atm :=
  fun n => match n with 0 => aV 0 | S n => awk (sg n) end.

Fixpoint asubst (sg : nat -> atm) (t : atm) : atm :=
  match t with
  | aV n => sg n
  | aSort s => aSort s
  | aPi A B => aPi (asubst sg A) (asubst (aups sg) B)
  | aLam A B b => aLam (asubst sg A) (asubst (aups sg) B) (asubst (aups sg) b)
  | aApp A B f a => aApp (asubst sg A) (asubst (aups sg) B) (asubst sg f) (asubst sg a)
  | aSig A B => aSig (asubst sg A) (asubst (aups sg) B)
  | aPair A B a b => aPair (asubst sg A) (asubst (aups sg) B) (asubst sg a) (asubst sg b)
  | aFst A B p => aFst (asubst sg A) (asubst (aups sg) B) (asubst sg p)
  | aSnd A B p => aSnd (asubst sg A) (asubst (aups sg) B) (asubst sg p)
  | aUnit => aUnit | aTt => aTt
  | aSum A B => aSum (asubst sg A) (asubst sg B)
  | aInl A B a => aInl (asubst sg A) (asubst sg B) (asubst sg a)
  | aInr A B a => aInr (asubst sg A) (asubst sg B) (asubst sg a)
  | aCase A B P l r s =>
      aCase (asubst sg A) (asubst sg B) (asubst (aups sg) P) (asubst (aups sg) l) (asubst (aups sg) r)
        (asubst sg s)
  | aId A a b => aId (asubst sg A) (asubst sg a) (asubst sg b)
  | aRefl => aRefl
  | aJ A a b P d e =>
      aJ (asubst sg A) (asubst sg a) (asubst sg b) (asubst (aups (aups sg)) P) (asubst sg d) (asubst sg e)
  | aTop => aTop | aTtS => aTtS | aBot => aBot
  | aBotE A e => aBotE (asubst sg A) (asubst sg e)
  | aSq A => aSq (asubst sg A)
  | aSqI a => aSqI (asubst sg a)
  | aSqE P f s => aSqE (asubst sg P) (asubst (aups sg) f) (asubst sg s)
  | aAsc c A a => if c then aAsc true A a else aAsc false (asubst sg A) (asubst sg a)
  end.

(** [t[a/0]] and [t[a/1, b/0]]. *)
Definition ainst (t a : atm) : atm := asubst (scons a aV) t.
Definition ainst2 (t a b : atm) : atm := asubst (scons b (scons a aV)) t.

(** The erasure of a substitution. *)
Definition esg (sg : nat -> atm) : nat -> ttm := fun n => er (sg n).

(** ** Erasure commutes with renaming and substitution *)

Lemma cl_subst sg t : tsubst sg (cl t) = cl t.
Proof. unfold cl. rewrite tsubst_tsubst. apply tsubst_ext. reflexivity. Qed.

Lemma cl_ren r t : tren r (cl t) = cl t.
Proof. rewrite tren_as_tsubst. apply cl_subst. Qed.

Lemma cl_closed t : clb 0 t = true -> cl t = t.
Proof.
  intros H. unfold cl. rewrite (clb_subst t 0 _ tV H); [apply tsubst_id | intros n Hn; inversion Hn].
Qed.

Ltac dest_c := try match goal with c : bool |- _ => destruct c end.

Lemma er_ren r t : er (aren r t) = tren r (er t).
Proof.
  revert r; induction t; intros r; dest_c; cbn; f_equal; auto; rewrite ?IHt1, ?IHt2, ?cl_ren; reflexivity.
Qed.

Lemma esg_aups sg n : esg (aups sg) n = ups (esg sg) n.
Proof. destruct n; cbn; [reflexivity|]. unfold esg, awk, twk. apply er_ren. Qed.

Lemma esg_aups_ext sg : forall n, esg (aups sg) n = ups (esg sg) n.
Proof. apply esg_aups. Qed.

Lemma esg_aups2_ext sg : forall n, esg (aups (aups sg)) n = ups (ups (esg sg)) n.
Proof.
  intros n. rewrite esg_aups. apply ups_ext. apply esg_aups_ext.
Qed.

Lemma er_subst sg t : er (asubst sg t) = tsubst (esg sg) (er t).
Proof.
  revert sg; induction t; intros sg; dest_c; cbn; f_equal; auto;
    rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6, ?cl_subst; try reflexivity;
    apply tsubst_ext; first [ apply esg_aups2_ext | apply esg_aups_ext ].
Qed.

Lemma tsubst_esg_aups sg t : tsubst (esg (aups sg)) t = tsubst (ups (esg sg)) t.
Proof. apply tsubst_ext, esg_aups_ext. Qed.

Lemma tsubst_esg_aups2 sg t : tsubst (esg (aups (aups sg))) t = tsubst (ups (ups (esg sg))) t.
Proof. apply tsubst_ext, esg_aups2_ext. Qed.

Lemma er_subst1 sg t : er (asubst (aups sg) t) = tsubst (ups (esg sg)) (er t).
Proof. rewrite er_subst. apply tsubst_esg_aups. Qed.

Lemma er_subst2 sg t : er (asubst (aups (aups sg)) t) = tsubst (ups (ups (esg sg))) (er t).
Proof. rewrite er_subst. apply tsubst_esg_aups2. Qed.

Lemma er_awk t : er (awk t) = twk (er t).
Proof. apply er_ren. Qed.

Lemma esg_scons a sg : forall n, esg (scons a sg) n = scons (er a) (esg sg) n.
Proof. intros [|n]; reflexivity. Qed.

Lemma esg_aV : forall n, esg aV n = tV n.
Proof. reflexivity. Qed.

Lemma er_ainst t a : er (ainst t a) = tinst (er t) (er a).
Proof.
  unfold ainst, tinst. rewrite er_subst. apply tsubst_ext. intros [|n]; reflexivity.
Qed.

Lemma er_ainst2 t a b : er (ainst2 t a b) = tinst2 (er t) (er a) (er b).
Proof.
  unfold ainst2, tinst2. rewrite er_subst. apply tsubst_ext. intros [|[|n]]; reflexivity.
Qed.

(** ** Renaming as substitution, and the identity substitution *)

Lemma aups_ext sg sg' : (forall n, sg n = sg' n) -> forall n, aups sg n = aups sg' n.
Proof. intros H [|n]; cbn; [reflexivity | now rewrite H]. Qed.

Lemma asubst_ext sg sg' t : (forall n, sg n = sg' n) -> asubst sg t = asubst sg' t.
Proof.
  revert sg sg'; induction t; intros sg sg' H; dest_c; cbn; f_equal; auto;
    first [ apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4 | apply IHt5 | apply IHt6 | apply IHt ];
    repeat apply aups_ext; auto.
Qed.

Lemma aren_asubst r t : aren r t = asubst (fun n => aV (r n)) t.
Proof.
  revert r; induction t; intros r; dest_c; cbn; f_equal; auto;
    rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6, ?IHt; apply asubst_ext;
    intros [|[|n]]; reflexivity.
Qed.

Lemma asubst_id t : asubst aV t = t.
Proof.
  assert (H : forall sg t, (forall n, sg n = aV n) -> asubst sg t = t).
  { intros sg t0. revert sg. induction t0; intros sg H; dest_c; cbn; f_equal; auto;
      first [ apply IHt0_1 | apply IHt0_2 | apply IHt0_3 | apply IHt0_4 | apply IHt0_5 | apply IHt0_6
            | apply IHt0 ];
      intros [|[|n]]; cbn; rewrite ?H; reflexivity. }
  apply H. reflexivity.
Qed.
