(** * Named target terms (deep conservativity).

    A front end for writing closed terms of [N] with named variables. The
    named term is compiled to de Bruijn syntax by [db]; its typing is then
    checked by the verified checker [RDCheck.ck]. Closed terms typed in
    the empty context are typed in every context ([closed_ty]). *)

From Coq Require Import List Arith Lia String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas RDCheck.

Open Scope string_scope.

Inductive nm : Type :=
| V (x : string)
| Srt (s : tsrt)
| Pi (x : string) (A B : nm)
| Lam (x : string) (b : nm)
| App (f a : nm)
| Sig (x : string) (A B : nm)
| Pair (a b : nm)
| Fst (p : nm)
| Snd (p : nm)
| Unit | Tt
| Sum (A B : nm)
| Inl (a : nm) | Inr (a : nm)
| Case (z : string) (P : nm) (x : string) (l : nm) (y : string) (r : nm) (s : nm)
| Id (A a b : nm)
| Refl
| J (y q : string) (P d e : nm)
| Top | TtS | Bot
| BotE (A e : nm)
| Sq (A : nm) | SqI (a : nm)
| SqE (P : nm) (x : string) (f s : nm).

Fixpoint idx (env : list string) (x : string) : nat :=
  match env with
  | [] => 1000
  | y :: env => if String.eqb x y then 0 else S (idx env x)
  end.

Fixpoint db (env : list string) (t : nm) : ttm :=
  match t with
  | V x => tV (idx env x)
  | Srt s => tSort s
  | Pi x A B => tPi (db env A) (db (x :: env) B)
  | Lam x b => tLam (db (x :: env) b)
  | App f a => tApp (db env f) (db env a)
  | Sig x A B => tSig (db env A) (db (x :: env) B)
  | Pair a b => tPair (db env a) (db env b)
  | Fst p => tFst (db env p)
  | Snd p => tSnd (db env p)
  | Unit => tUnit | Tt => tTt
  | Sum A B => tSum (db env A) (db env B)
  | Inl a => tInl (db env a) | Inr a => tInr (db env a)
  | Case z P x l y r s => tCase (db (z :: env) P) (db (x :: env) l) (db (y :: env) r) (db env s)
  | Id A a b => tId (db env A) (db env a) (db env b)
  | Refl => tRefl
  | J y q P d e => tJ (db (q :: y :: env) P) (db env d) (db env e)
  | Top => tTop | TtS => tTtS | Bot => tBot
  | BotE A e => tBotE (db env A) (db env e)
  | Sq A => tSq (db env A) | SqI a => tSqI (db env a)
  | SqE P x f s => tSqE (db env P) (db (x :: env) f) (db env s)
  end.

Definition U (i : nat) : nm := Srt (TU i).
Definition Arr (A B : nm) : nm := Pi "_" A B.

(** Closed terms. *)
Lemma tren_closed t r : clb 0 t = true -> tren r t = t.
Proof.
  intros H. rewrite tren_as_tsubst. rewrite (clb_subst t 0 _ tV H); [apply tsubst_id | intros; lia].
Qed.

Lemma closed_ty D t T : twf D -> clb 0 t = true -> clb 0 T = true -> tty [] t T -> tty D t T.
Proof.
  intros HD Ht HT H. induction D as [|X D IH].
  - exact H.
  - inversion HD as [|? ? s HD' HX]; subst.
    rewrite <- (tren_closed t S Ht), <- (tren_closed T S HT).
    eapply T_wk; [exact (IH HD') | exact HX].
Qed.

(** Checking a closed named term against a closed named type. *)
Definition ckn (t T : nm) : bool :=
  match ck 2000 (db [] t) [] (Some (db [] T)) with
  | Some _ => clb 0 (db [] t) && clb 0 (db [] T)
  | None => false
  end.

Lemma ckn_sound t T : ckn t T = true -> forall D, twf D -> tty D (db [] t) (db [] T).
Proof.
  unfold ckn. destruct (ck 2000 (db [] t) [] (Some (db [] T))) eqn:E; [|discriminate].
  intros Hc D HD. apply Bool.andb_true_iff in Hc as [H1 H2].
  apply closed_ty; auto. eapply ck_ty_e; [apply ck_sound | constructor | exact E].
Qed.

Ltac ckn := apply ckn_sound; vm_compute; reflexivity.
