(** * Substitution calculus for SepTT syntax, for the normalisation proof. *)

From Coq Require Import List Arith Lia FunctionalExtensionality.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing.

(** Renaming is a substitution. *)
Lemma upr_ups_var r n : tvar (upr r n) = ups (fun m => tvar (r m)) n.
Proof. destruct n; reflexivity. Qed.

Lemma upr_n_ups_n_var k r n : tvar (upr_n k r n) = ups_n k (fun m => tvar (r m)) n.
Proof.
  revert n; induction k; intros n; cbn; [reflexivity|].
  destruct n; cbn; [reflexivity|]. rewrite <- IHk. reflexivity.
Qed.

Lemma ren_as_subst t : forall r, ren r t = subst (fun n => tvar (r n)) t.
Proof.
  induction t; intros r; cbn [ren subst]; f_equal; auto;
    match goal with IH : forall _, ren _ ?t = _ |- ren _ ?t = _ =>
      rewrite IH; apply subst_ext; intros; first [apply upr_ups_var | apply upr_n_ups_n_var] end.
Qed.

(** Substitution composition. *)
Lemma ups_comp s s' n : subst (ups s) (ups s' n) = ups (fun m => subst s (s' m)) n.
Proof.
  destruct n; cbn; [reflexivity|]. unfold wk. rewrite subst_ren, ren_subst.
  apply subst_ext. intros; reflexivity.
Qed.

Lemma ups_n_comp k s s' n : subst (ups_n k s) (ups_n k s' n) = ups_n k (fun m => subst s (s' m)) n.
Proof.
  revert n; induction k; intros n; cbn; [reflexivity|].
  rewrite ups_comp. apply ups_ext. exact IHk.
Qed.

Lemma subst_subst t : forall s s', subst s (subst s' t) = subst (fun n => subst s (s' n)) t.
Proof.
  induction t; intros s s'; cbn [subst]; f_equal; auto;
    match goal with IH : forall _ _, subst _ (subst _ ?t) = _ |- subst _ (subst _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros; first [apply ups_comp | apply ups_n_comp] end.
Qed.

Lemma ups_id n : ups tvar n = tvar n.
Proof. destruct n; reflexivity. Qed.

Lemma ups_n_id k n : ups_n k tvar n = tvar n.
Proof.
  revert n; induction k; intros n; cbn; [reflexivity|].
  rewrite (ups_ext _ tvar); [apply ups_id | exact IHk].
Qed.


Lemma subst_var_id t : forall s, (forall n, s n = tvar n) -> subst s t = t.
Proof.
  induction t; intros s H; cbn [subst]; f_equal; auto;
    match goal with IH : forall _, (forall _, _ = _) -> subst _ ?t = ?t |- subst _ ?t = ?t =>
      apply IH; intros; first [ rewrite (ups_ext _ tvar); [apply ups_id | assumption]
                              | rewrite (ups_n_ext _ _ tvar); [apply ups_n_id | assumption] ] end.
Qed.

Lemma subst_id t : subst tvar t = t.
Proof. apply subst_var_id; reflexivity. Qed.

Lemma ren_var_id t : forall r, (forall n, r n = n) -> ren r t = t.
Proof.
  intros r H. rewrite ren_as_subst. apply subst_var_id. intros n; rewrite H; reflexivity.
Qed.

Lemma ren_id t : ren (fun n => n) t = t.
Proof. apply ren_var_id; reflexivity. Qed.


Ltac var_case :=
  cbn; try reflexivity; unfold wk;
  repeat first [ rewrite subst_ren | rewrite ren_ren ];
  rewrite ?ren_as_subst; try (apply subst_ext; intros; reflexivity);
  try (symmetry; apply subst_var_id; intros; reflexivity).

(** ** Single and triple instantiation. *)

Lemma inst1_wk t a : inst1 (wk t) a = t.
Proof. unfold inst1, wk. rewrite subst_ren. apply subst_var_id. reflexivity. Qed.

Lemma ren_inst1 r t a : ren r (inst1 t a) = inst1 (ren (upr r) t) (ren r a).
Proof.
  unfold inst1. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma subst_inst1 s t a : subst s (inst1 t a) = inst1 (subst (ups s) t) (subst s a).
Proof.
  unfold inst1. rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_inst3 r t a b e :
  ren r (inst3 t a b e) = inst3 (ren (upr_n 3 r) t) (ren r a) (ren r b) (ren r e).
Proof.
  unfold inst3. rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma subst_inst3 s t a b e :
  subst s (inst3 t a b e) = inst3 (subst (ups_n 3 s) t) (subst s a) (subst s b) (subst s e).
Proof.
  unfold inst3. rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_reflinst r k B : ren (upr r) (reflinst k B) = reflinst k (ren (upr_n 3 r) B).
Proof.
  unfold reflinst. rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma subst_reflinst s k B : subst (ups s) (reflinst k B) = reflinst k (subst (ups_n 3 s) B).
Proof.
  unfold reflinst. rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_boxinst r B : ren (upr r) (boxinst B) = boxinst (ren (upr r) B).
Proof.
  unfold boxinst. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma subst_boxinst s B : subst (ups s) (boxinst B) = boxinst (subst (ups s) B).
Proof.
  unfold boxinst. rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_flatinst r C : ren (upr r) (flatinst C) = flatinst (ren (upr r) C).
Proof.
  unfold flatinst. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma inst1_flatinst C a : inst1 (flatinst C) a = inst1 C (tfint a).
Proof. unfold inst1, flatinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma subst_flatinst s C : subst (ups s) (flatinst C) = flatinst (subst (ups s) C).
Proof.
  unfold flatinst. rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_sinl r k C : ren (upr r) (subst (sinlI k) C) = subst (sinlI k) (ren (upr r) C).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma ren_sinr r k C : ren (upr r) (subst (sinrI k) C) = subst (sinrI k) (ren (upr r) C).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma subst_sinl s k C : subst (ups s) (subst (sinlI k) C) = subst (sinlI k) (subst (ups s) C).
Proof.
   rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma subst_sinr s k C : subst (ups s) (subst (sinrI k) C) = subst (sinrI k) (subst (ups s) C).
Proof.
   rewrite !subst_subst. apply subst_ext. intros [|[|[|n]]]; var_case.
Qed.

Lemma ren_wk r t : ren (upr r) (wk t) = wk (ren r t).
Proof. symmetry. apply wk_ren. Qed.

Lemma subst_wk s t : subst (ups s) (wk t) = wk (subst s t).
Proof. symmetry. apply wk_subst. Qed.

Lemma ren_uprS_wk_ren r t : ren (upr (upr r)) (ren (upr S) t) = ren (upr S) (ren (upr r) t).
Proof. symmetry. apply ren_uprS_ren. Qed.

Lemma ren_wk_wk r t : ren (upr (upr r)) (wk (wk t)) = wk (wk (ren r t)).
Proof. rewrite !ren_wk. reflexivity. Qed.

Lemma ren_arrow r kA kB A B : ren r (arrow kA kB A B) = arrow kA kB (ren r A) (ren r B).
Proof. unfold arrow. cbn. rewrite ren_wk. reflexivity. Qed.

(** ** [unpack]: the body's instantiation and the [pack] substitution. *)
Lemma ren_inst2 r t a b : ren r (inst2 t a b) = inst2 (ren (upr (upr r)) t) (ren r a) (ren r b).
Proof. unfold inst2. rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma subst_inst2 s t a b : subst s (inst2 t a b) = inst2 (subst (ups (ups s)) t) (subst s a) (subst s b).
Proof. unfold inst2. rewrite !subst_subst. apply subst_ext. intros [|[|n]]; var_case. Qed.

Lemma ren_packI r kA k C : ren (upr (upr r)) (subst (packI kA k) C) = subst (packI kA k) (ren (upr r) C).
Proof. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma subst_packI s kA k C : subst (ups (ups s)) (subst (packI kA k) C) = subst (packI kA k) (subst (ups s) C).
Proof. rewrite !subst_subst. apply subst_ext. intros [|n]; var_case. Qed.

Lemma ren_uprS2_ren r t : ren (upr (upr (upr r))) (ren (upr (upr S)) t) = ren (upr (upr S)) (ren (upr (upr r)) t).
Proof. rewrite !ren_ren. apply ren_ext. intros [|[|n]]; reflexivity. Qed.

Lemma inst2_packI kA k C a b : inst2 (subst (packI kA k) C) a b = inst1 C (tpack kA k a b).
Proof. unfold inst2, inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(* degho-done *)
