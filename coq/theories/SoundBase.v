(** * Infrastructure for the soundness of the translation.

    - the phase of a context and the translation of contexts;
    - variable lookup in translated contexts;
    - embedding judgements of a lower layer into a higher layer's
      context (via the substitution lemma);
    - typing of the decoding combinators. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta Translation TransSubst.

(** ** Phases: 2 = valid, 1 = contracted, 0 = erased *)

Fixpoint ph (G : ctx) : nat :=
  match G with
  | [] => 2
  | evar _ _ :: G => ph G
  | erestr Pc :: G => min 1 (ph G)
  | erestr Pe :: G => 0
  end.

Definition pbound (P : pred) : nat := match P with Pc => 1 | Pe => 0 end.

Lemma ph_bound G P : haspred G P -> ph G <= pbound P.
Proof.
  induction 1; cbn.
  - destruct P; cbn; [destruct (ph G); lia | lia].
  - exact IHhaspred.
  - destruct Q; cbn; [destruct (ph G); cbn in *; lia | lia].
  - cbn in IHhaspred. lia.
Qed.

Lemma ph_haspred G P : haspred G P -> ph (erestr P :: G) = ph G.
Proof.
  intros H. pose proof (ph_bound G P H). destruct P; cbn in *; [|lia].
  destruct (ph G) as [|[|]]; cbn; lia.
Qed.

Lemma ph_restr_le P G : ph (erestr P :: G) <= ph G.
Proof. destruct P; cbn; [destruct (ph G); lia | lia]. Qed.

Lemma ph_restr_not2 P G : ph (erestr P :: G) <> 2.
Proof. destruct P; cbn; [destruct (ph G); lia | lia]. Qed.

(** ** Translation of contexts *)

Fixpoint ctxE (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G => Ele k (E A) :: ctxE G
  | erestr _ :: G => ctxE G
  end.

Fixpoint ctxC (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G => Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G
  | erestr _ :: G => ctxC G
  end.

Fixpoint ctxV (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G =>
      Elv k (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc k (twk (Ev A)) (tV 0) :: Ele k (Ev A) :: ctxV G
  | erestr _ :: G => ctxV G
  end.

(** ** Lookup *)

Lemma E_wk u : E (Syntax.wk u) = twk (E u).
Proof. unfold Syntax.wk. apply E_ren. Qed.

Lemma Ev_wk u : Ev (Syntax.wk u) = twk (twk (twk (Ev u))).
Proof. unfold Syntax.wk. rewrite Ev_ren. apply shift3. Qed.

Lemma Cv_wk u : Cv (Syntax.wk u) = twk (twk (twk (Cv u))).
Proof. unfold Syntax.wk. rewrite Cv_ren. apply shift3. Qed.

Ltac lk IH :=
  cbn; try rewrite IH; cbn;
  rewrite ?E_wk, ?Ec_wk, ?Ev_wk, ?Cv_wk; unfold twk;
  rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, ?tren_tren; cbn; try reflexivity.

Lemma lookE G n A k : lookup G n A k -> tnth (ctxE G) n = Some (Ele k (E A)).
Proof. induction 1; [lk IHlookup | lk IHlookup | exact IHlookup]. Qed.

Lemma lookC_e G n A k : lookup G n A k -> tnth (ctxC G) (S (n + n)) = Some (Ele k (Ec A)).
Proof.
  induction 1; [lk IHlookup | | exact IHlookup].
  replace (S n + S n) with (S (S (n + n))) by lia. lk IHlookup.
Qed.

Lemma lookC_c G n A k : lookup G n A k -> tnth (ctxC G) (n + n) = Some (Elc k (Ec A) (tV (S (n + n)))).
Proof.
  induction 1; [lk IHlookup | | exact IHlookup].
  replace (S n + S n) with (S (S (n + n))) by lia. lk IHlookup.
Qed.

Lemma lookV_e G n A k : lookup G n A k -> tnth (ctxV G) (S (S (n + n + n))) = Some (Ele k (Ev A)).
Proof.
  induction 1; [lk IHlookup | | exact IHlookup].
  replace (S n + S n + S n) with (S (S (S (n + n + n)))) by lia. lk IHlookup.
Qed.

Lemma lookV_c G n A k : lookup G n A k ->
  tnth (ctxV G) (S (n + n + n)) = Some (Elc k (Ev A) (tV (S (S (n + n + n))))).
Proof.
  induction 1; [lk IHlookup | | exact IHlookup].
  replace (S n + S n + S n) with (S (S (S (n + n + n)))) by lia. lk IHlookup.
Qed.

Lemma lookV_v G n A k : lookup G n A k ->
  tnth (ctxV G) (n + n + n) = Some (Elv k (Cv A) (tV (S (S (n + n + n)))) (tV (S (n + n + n)))).
Proof.
  induction 1; [lk IHlookup | | exact IHlookup].
  replace (S n + S n + S n) with (S (S (S (n + n + n)))) by lia. lk IHlookup.
Qed.
