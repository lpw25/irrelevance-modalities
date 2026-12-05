(** * Renaming and substitution on SepTT syntax: extensionality and composition. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax.

Ltac ih_solve ext ext_n :=
  match goal with
  | IH : forall _ _, (forall n, _ = _) -> ?f _ ?t = ?f _ ?t |- ?f _ ?t = ?f _ ?t =>
      apply IH; intros; first [ solve [auto] | solve [repeat (intros; apply ext); auto] | apply ext_n; auto ]
  end.

Lemma upr_ext r r' : (forall n, r n = r' n) -> forall n, upr r n = upr r' n.
Proof. intros H [|n]; cbn; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma upr_n_ext k r r' : (forall n, r n = r' n) -> forall n, upr_n k r n = upr_n k r' n.
Proof. induction k; intros H; cbn; [exact H | apply upr_ext, IHk, H]. Qed.

Lemma ren_ext t : forall r r', (forall n, r n = r' n) -> ren r t = ren r' t.
Proof.
  induction t; intros r r' H; cbn [ren]; f_equal; try reflexivity; try apply H; try ih_solve upr_ext upr_n_ext.
Qed.

Lemma upr_comp r r' n : upr r (upr r' n) = upr (fun m => r (r' m)) n.
Proof. destruct n; reflexivity. Qed.

Lemma upr_n_comp k r r' n : upr_n k r (upr_n k r' n) = upr_n k (fun m => r (r' m)) n.
Proof.
  revert n. induction k; intros n; cbn; [reflexivity |].
  rewrite upr_comp. apply upr_ext. exact IHk.
Qed.

Lemma ren_ren t : forall r r', ren r (ren r' t) = ren (fun n => r (r' n)) t.
Proof.
  induction t; intros r r'; cbn [ren]; f_equal; try reflexivity; auto;
    match goal with IH : forall _ _, ren _ (ren _ ?t) = _ |- ren _ (ren _ ?t) = _ =>
      rewrite IH; apply ren_ext; intros; first [apply upr_comp | apply upr_n_comp] end.
Qed.

Lemma ups_ext s s' : (forall n, s n = s' n) -> forall n, ups s n = ups s' n.
Proof. intros H [|n]; cbn; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma ups_n_ext k s s' : (forall n, s n = s' n) -> forall n, ups_n k s n = ups_n k s' n.
Proof. induction k; intros H; cbn; [exact H | apply ups_ext, IHk, H]. Qed.

Lemma subst_ext t : forall s s', (forall n, s n = s' n) -> subst s t = subst s' t.
Proof.
  induction t; intros s s' H; cbn [subst]; f_equal; try reflexivity; try apply H; try ih_solve ups_ext ups_n_ext.
Qed.

(** Renaming then substituting. *)
Lemma ups_upr s r n : ups s (upr r n) = ups (fun m => s (r m)) n.
Proof. destruct n; reflexivity. Qed.

Lemma ups_n_upr_n k s r n : ups_n k s (upr_n k r n) = ups_n k (fun m => s (r m)) n.
Proof.
  revert n. induction k; intros n; cbn; [reflexivity |].
  rewrite ups_upr. apply ups_ext. exact IHk.
Qed.

Lemma subst_ren t : forall s r, subst s (ren r t) = subst (fun n => s (r n)) t.
Proof.
  induction t; intros s r; cbn [ren subst]; f_equal; try reflexivity; auto;
    match goal with IH : forall _ _, subst _ (ren _ ?t) = _ |- subst _ (ren _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros; first [apply ups_upr | apply ups_n_upr_n] end.
Qed.

(** Substituting then renaming. *)
Lemma upr_ups r s n : ren (upr r) (ups s n) = ups (fun m => ren r (s m)) n.
Proof.
  destruct n; cbn; [reflexivity |]. unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

Lemma upr_n_ups_n k r s n : ren (upr_n k r) (ups_n k s n) = ups_n k (fun m => ren r (s m)) n.
Proof.
  revert n. induction k; intros n; cbn; [reflexivity |].
  rewrite upr_ups. apply ups_ext. exact IHk.
Qed.

Lemma ren_subst t : forall r s, ren r (subst s t) = subst (fun n => ren r (s n)) t.
Proof.
  induction t; intros r s; cbn [ren subst]; f_equal; try reflexivity; auto;
    match goal with IH : forall _ _, ren _ (subst _ ?t) = _ |- ren _ (subst _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros; first [apply upr_ups | apply upr_n_ups_n] end.
Qed.

Lemma wk_ren r t : wk (ren r t) = ren (upr r) (wk t).
Proof. unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity. Qed.

Lemma wk_subst s t : wk (subst s t) = subst (ups s) (wk t).
Proof. unfold wk. rewrite ren_subst, subst_ren. apply subst_ext. intros; reflexivity. Qed.

Lemma ren_uprS_ren r t : ren (upr S) (ren (upr r) t) = ren (upr (upr r)) (ren (upr S) t).
Proof. rewrite !ren_ren. apply ren_ext. intros [|n]; reflexivity. Qed.

Lemma ren_uprS_subst s t : ren (upr S) (subst (ups s) t) = subst (ups (ups s)) (ren (upr S) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; cbn; [reflexivity |].
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.
