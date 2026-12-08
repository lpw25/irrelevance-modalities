(** * Infrastructure for the soundness of the translation.

    - the phase of a context and the translation of contexts;
    - variable lookup in translated contexts;
    - embedding judgements of a lower layer into a higher layer's
      context (via the substitution lemma);
    - typing of the decoding combinators. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst.

(** ** Phases: 2 = valid, 1 = contracted, 0 = erased

    A context without [¶] has phase 2 and one with [¶] phase 1. Phase 0
    (the erased layer alone) is the phase of no context any more (it was
    that of the erased restriction [¶ₑ], which is gone); it survives only
    as the lowest value of the layer index [q ≤ ph Γ] in the soundness
    statement. *)

Fixpoint ph (G : ctx) : nat :=
  match G with
  | [] => 2
  | evar _ _ :: G => ph G
  | ecrisp _ _ :: G => ph G
  | elock _ :: G => ph G
  | erestr :: G => min 1 (ph G)
  end.

Lemma ph_bound G : haspred G -> ph G <= 1.
Proof.
  induction 1; cbn; try assumption; destruct (ph G); cbn in *; lia.
Qed.

Lemma ph_haspred G : haspred G -> ph (erestr :: G) = ph G.
Proof.
  intros H. pose proof (ph_bound G H). cbn.
  destruct (ph G) as [|[|]]; cbn; lia.
Qed.

Lemma ph_restr_le G : ph (erestr :: G) <= ph G.
Proof. cbn; destruct (ph G); lia. Qed.

Lemma ph_restr_not2 G : ph (erestr :: G) <> 2.
Proof. cbn; destruct (ph G); lia. Qed.

Lemma ph_pos G : 1 <= ph G.
Proof. induction G as [|[] G IH]; cbn; try lia. destruct (ph G); lia. Qed.

(** ** Translation of contexts *)

Fixpoint ctxE (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G => Ele k (E A) :: ctxE G
  | ecrisp A k :: G => Ele k (E A) :: ctxE G
  | erestr :: G => ctxE G
  | elock _ :: G => ctxE G
  end.

Fixpoint ctxC (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G => Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G
  | ecrisp A k :: G => Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G
  | erestr :: G => ctxC G
  | elock _ :: G => ctxC G
  end.

Fixpoint ctxV (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A k :: G =>
      Elv k (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc k (twk (Ev A)) (tV 0) :: Ele k (Ev A) :: ctxV G
  | ecrisp A k :: G =>
      Elv k (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc k (twk (Ev A)) (tV 0) :: Ele k (Ev A) :: ctxV G
  | erestr :: G => ctxV G
  | elock _ :: G => ctxV G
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

Lemma plus2_SS n : S n + S n = S (S (n + n)). Proof. lia. Qed.
Lemma plus3_SS n : S n + S n + S n = S (S (S (n + n + n))). Proof. lia. Qed.

(** Each layer's lookup, for [lookup] and [clookup] alike: locks and
    restrictions are erased, crisp variables are ordinary ones. *)
Ltac lkall := intros; rewrite ?plus3_SS, ?plus2_SS;
  try assumption;
  match goal with
  | H : tnth _ _ = _ |- _ => lk H
  | _ => lk I
  end.

Lemma lookE_mut :
  (forall G n A k, lookup G n A k -> tnth (ctxE G) n = Some (Ele k (E A))) /\
  (forall G n A k, clookup G n A k -> tnth (ctxE G) n = Some (Ele k (E A))).
Proof. apply look_mut; lkall. Qed.
Lemma lookC_e_mut :
  (forall G n A k, lookup G n A k -> tnth (ctxC G) (S (n + n)) = Some (Ele k (Ec A))) /\
  (forall G n A k, clookup G n A k -> tnth (ctxC G) (S (n + n)) = Some (Ele k (Ec A))).
Proof. apply look_mut; lkall. Qed.
Lemma lookC_c_mut :
  (forall G n A k, lookup G n A k -> tnth (ctxC G) (n + n) = Some (Elc k (Ec A) (tV (S (n + n))))) /\
  (forall G n A k, clookup G n A k -> tnth (ctxC G) (n + n) = Some (Elc k (Ec A) (tV (S (n + n))))).
Proof. apply look_mut; lkall. Qed.
Lemma lookV_e_mut :
  (forall G n A k, lookup G n A k -> tnth (ctxV G) (S (S (n + n + n))) = Some (Ele k (Ev A))) /\
  (forall G n A k, clookup G n A k -> tnth (ctxV G) (S (S (n + n + n))) = Some (Ele k (Ev A))).
Proof. apply look_mut; lkall. Qed.
Lemma lookV_c_mut :
  (forall G n A k, lookup G n A k -> tnth (ctxV G) (S (n + n + n)) = Some (Elc k (Ev A) (tV (S (S (n + n + n)))))) /\
  (forall G n A k, clookup G n A k -> tnth (ctxV G) (S (n + n + n)) = Some (Elc k (Ev A) (tV (S (S (n + n + n)))))).
Proof. apply look_mut; lkall. Qed.
Lemma lookV_v_mut :
  (forall G n A k, lookup G n A k ->
     tnth (ctxV G) (n + n + n) = Some (Elv k (Cv A) (tV (S (S (n + n + n)))) (tV (S (n + n + n))))) /\
  (forall G n A k, clookup G n A k ->
     tnth (ctxV G) (n + n + n) = Some (Elv k (Cv A) (tV (S (S (n + n + n)))) (tV (S (n + n + n))))).
Proof. apply look_mut; lkall. Qed.

Lemma lookE G n A k : lookup G n A k -> tnth (ctxE G) n = Some (Ele k (E A)).
Proof. apply lookE_mut. Qed.
Lemma lookC_e G n A k : lookup G n A k -> tnth (ctxC G) (S (n + n)) = Some (Ele k (Ec A)).
Proof. apply lookC_e_mut. Qed.
Lemma lookC_c G n A k : lookup G n A k -> tnth (ctxC G) (n + n) = Some (Elc k (Ec A) (tV (S (n + n)))).
Proof. apply lookC_c_mut. Qed.
Lemma lookV_e G n A k : lookup G n A k -> tnth (ctxV G) (S (S (n + n + n))) = Some (Ele k (Ev A)).
Proof. apply lookV_e_mut. Qed.
Lemma lookV_c G n A k : lookup G n A k ->
  tnth (ctxV G) (S (n + n + n)) = Some (Elc k (Ev A) (tV (S (S (n + n + n))))).
Proof. apply lookV_c_mut. Qed.
Lemma lookV_v G n A k : lookup G n A k ->
  tnth (ctxV G) (n + n + n) = Some (Elv k (Cv A) (tV (S (S (n + n + n)))) (tV (S (n + n + n)))).
Proof. apply lookV_v_mut. Qed.

(** ** Embedding a lower layer into a higher layer's context *)

Arguments ece : simpl never.
Arguments eve : simpl never.
Arguments evc : simpl never.

Lemma ece_S n : ece (S n) = S (S (ece n)). Proof. unfold ece. lia. Qed.
Lemma eve_S n : eve (S n) = S (S (S (eve n))). Proof. unfold eve. lia. Qed.

Lemma nthC_ece G n : tnth (ctxC G) (ece n) = option_map (tren ece) (tnth (ctxE G) n).
Proof.
  revert n. induction G as [|[A k| |A k|m] G IH]; intros n; cbn.
  - destruct n; reflexivity.
  - destruct n as [|m].
    + change (ece 0) with 1. cbn. f_equal. unfold twk, Ec. rewrite !Ele_ren, !tren_tren. f_equal.
      apply tren_ext. intros. unfold ece. lia.
    + rewrite ece_S. cbn. rewrite IH. destruct (tnth (ctxE G) m); cbn; [|reflexivity].
      f_equal. unfold twk. rewrite !tren_tren. apply tren_ext. intros. unfold ece. lia.
  - apply IH.
  - destruct n as [|m].
    + change (ece 0) with 1. cbn. f_equal. unfold twk, Ec. rewrite !Ele_ren, !tren_tren. f_equal.
      apply tren_ext. intros. unfold ece. lia.
    + rewrite ece_S. cbn. rewrite IH. destruct (tnth (ctxE G) m); cbn; [|reflexivity].
      f_equal. unfold twk. rewrite !tren_tren. apply tren_ext. intros. unfold ece. lia.
  - apply IH.
Qed.

Lemma nthV_evc G m : tnth (ctxV G) (evc m) = option_map (tren evc) (tnth (ctxC G) m).
Proof.
  revert m. induction G as [|[A k| |A k|mm] G IH]; intros m; cbn.
  - destruct m as [|[|m]]; reflexivity.
  - destruct m as [|[|m]].
    + change (evc 0) with 1. cbn. f_equal. unfold twk, Ev, Ec. rewrite !Elc_ren, !tren_tren. cbn.
      change (evc 1) with 2. f_equal.
      apply tren_ext. intros n. rewrite evc_SS. do 3 f_equal. symmetry. apply evc_ece.
    + change (evc 1) with 2. cbn. f_equal. unfold twk, Ev, Ec. rewrite !Ele_ren, !tren_tren. f_equal.
      apply tren_ext. intros n. rewrite evc_SS. do 3 f_equal. symmetry. apply evc_ece.
    + rewrite evc_SS. cbn. rewrite IH. destruct (tnth (ctxC G) m); cbn; [|reflexivity].
      f_equal. unfold twk. rewrite !tren_tren. apply tren_ext. intros. reflexivity.
  - apply IH.
  - destruct m as [|[|m]].
    + change (evc 0) with 1. cbn. f_equal. unfold twk, Ev, Ec. rewrite !Elc_ren, !tren_tren. cbn.
      change (evc 1) with 2. f_equal.
      apply tren_ext. intros n. rewrite evc_SS. do 3 f_equal. symmetry. apply evc_ece.
    + change (evc 1) with 2. cbn. f_equal. unfold twk, Ev, Ec. rewrite !Ele_ren, !tren_tren. f_equal.
      apply tren_ext. intros n. rewrite evc_SS. do 3 f_equal. symmetry. apply evc_ece.
    + rewrite evc_SS. cbn. rewrite IH. destruct (tnth (ctxC G) m); cbn; [|reflexivity].
      f_equal. unfold twk. rewrite !tren_tren. apply tren_ext. intros. reflexivity.
  - apply IH.
Qed.

Lemma nthV_eve G n : tnth (ctxV G) (eve n) = option_map (tren eve) (tnth (ctxE G) n).
Proof.
  rewrite <- evc_ece, nthV_evc, nthC_ece. destruct (tnth (ctxE G) n); cbn; [|reflexivity].
  rewrite tren_tren. f_equal. apply tren_ext. apply evc_ece.
Qed.


Lemma embC G : twf (ctxC G) ->
  (forall t A, tty (ctxE G) t A -> tty (ctxC G) (tren ece t) (tren ece A)) /\
  (forall t u A, teq (ctxE G) t u A -> teq (ctxC G) (tren ece t) (tren ece u) (tren ece A)).
Proof. intros HG. apply emb; [exact HG|]. intros n B E. now rewrite nthC_ece, E. Qed.

Lemma embV G : twf (ctxV G) ->
  (forall t A, tty (ctxC G) t A -> tty (ctxV G) (tren evc t) (tren evc A)) /\
  (forall t u A, teq (ctxC G) t u A -> teq (ctxV G) (tren evc t) (tren evc u) (tren evc A)).
Proof. intros HG. apply emb; [exact HG|]. intros n B E. now rewrite nthV_evc, E. Qed.

Lemma embVE G : twf (ctxV G) ->
  (forall t A, tty (ctxE G) t A -> tty (ctxV G) (tren eve t) (tren eve A)) /\
  (forall t u A, teq (ctxE G) t u A -> teq (ctxV G) (tren eve t) (tren eve u) (tren eve A)).
Proof. intros HG. apply emb; [exact HG|]. intros n B E. now rewrite nthV_eve, E. Qed.

(* degho-done *)
