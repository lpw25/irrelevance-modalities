(** * Phase-indexed weak-head reduction for IGTT.

    A phase is the set of predicates that hold: none, [¶c], or [¶c] and
    [¶e]. Reduction is ordinary weak-head reduction, except that when [P]
    holds, [outS_P b x] reduces to its boundary [b] unless [x] is
    syntactically [inS_P a] (Ext-Irr), and [H_P (refl x)] reduces to
    [refl (unbox_P x)] unless [x] is syntactically [box_P a] (H-β with
    ○-η). *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst.

Inductive phase : Type := ph0 | phc | phe.

Definition holds (ph : phase) (P : pred) : bool :=
  match ph, P with
  | ph0, _ => false
  | phc, Pc => true
  | phc, Pe => false
  | phe, _ => true
  end.

Definition phle (p q : phase) : Prop := forall P, holds p P = true -> holds q P = true.

Fixpoint hasp (G : ctx) (P : pred) : bool :=
  match G with
  | [] => false
  | evar _ _ :: G => hasp G P
  | erestr Q :: G =>
      match Q, P with
      | Pc, Pc | Pe, _ => true
      | Pc, Pe => hasp G P
      end || hasp G P
  end.

Lemma hasp_erase G : hasp G Pe = true -> hasp G Pc = true.
Proof.
  induction G as [|[A k|Q] G IH]; cbn; intros H; auto. destruct Q; reflexivity.
Qed.

Lemma hasp_haspred G P : hasp G P = true <-> haspred G P.
Proof.
  split.
  - induction G as [|[A k|Q] G IH]; cbn; intros H; [discriminate| constructor; auto |].
    apply orb_true_iff in H as [H|H]; [| apply hp_restr; auto].
    destruct Q, P; cbn in H; try discriminate.
    + constructor.
    + apply hp_restr; auto.
    + apply hp_erase; constructor.
    + constructor.
  - intros H; induction H; cbn.
    + destruct P; reflexivity.
    + assumption.
    + rewrite IHhaspred, orb_true_r. reflexivity.
    + apply hasp_erase. assumption.
Qed.

(** The phase of a context. *)
Definition cph (G : ctx) : phase :=
  if hasp G Pe then phe else if hasp G Pc then phc else ph0.

Lemma holds_cph G P : holds (cph G) P = true <-> haspred G P.
Proof.
  rewrite <- hasp_haspred. unfold cph.
  destruct (hasp G Pe) eqn:E.
  - destruct P; cbn; split; auto. intros _.
    apply hasp_haspred. apply hp_erase. apply hasp_haspred. assumption.
  - destruct (hasp G Pc) eqn:E'; destruct P; cbn; split; auto; congruence.
Qed.

(** ** Weak-head normal forms *)

(** Whether [t] is a weak-head normal form at phase [ph]: a canonical form,
    or an eliminator whose scrutinee is a normal form that does not match
    it. [exfalso] is always stuck. [outS_P b x] is stuck only if [P] does
    not hold. *)
Fixpoint whnf (ph : phase) (t : tm) : Prop :=
  match t with
  | tvar _ => True
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | topen _ _ _ | tbox _ _ | tclosed _ _ _ | tcbox _ _ | text _ _ _ _ | tinS _ _ | tdummy _
  | tfall _ _ _ _ | tLam _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _ => True
  | texfalso _ _ _ => True
  | tapp _ f _ => whnf ph f /\ match f with tlam _ _ _ => False | _ => True end
  | tinst _ f _ => whnf ph f /\ match f with tLam _ _ _ => False | _ => True end
  | tJ _ _ _ _ _ _ _ e => whnf ph e /\ match e with trefl _ _ => False | _ => True end
  | tH P e =>
      match e with
      | trefl _ x => holds ph P = false /\ whnf ph x /\ match x with tbox Q _ => P <> Q | _ => True end
      | _ => whnf ph e
      end
  | tunbox P a => whnf ph a /\ match a with tbox Q _ => P <> Q | _ => True end
  | tletbox P _ a _ => whnf ph a /\ match a with tcbox Q _ => P <> Q | _ => True end
  | toutS P _ x => holds ph P = false /\ whnf ph x /\ match x with tinS Q _ => P <> Q | _ => True end
  | tfst _ _ p | tsnd _ _ p => whnf ph p /\ match p with tpair _ _ _ _ => False | _ => True end
  | tcase _ _ _ _ _ _ _ s => whnf ph s /\ match s with tinl _ _ | tinr _ _ => False | _ => True end
  end.

(** Neutral: a whnf that is not canonical. *)
Definition canonical (t : tm) : Prop :=
  match t with
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | topen _ _ _ | tbox _ _ | tclosed _ _ _ | tcbox _ _ | text _ _ _ _ | tinS _ _ | tdummy _
  | tfall _ _ _ _ | tLam _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _ => True
  | _ => False
  end.

Definition neutral (ph : phase) (t : tm) : Prop := whnf ph t /\ ~ canonical t.

(** ** One step of weak-head reduction *)

Inductive red (ph : phase) : tm -> tm -> Prop :=
| r_beta kB kB' A b a : red ph (tapp kB (tlam kB' A b) a) (inst1 b a)
| r_app kB f f' a : red ph f f' -> red ph (tapp kB f a) (tapp kB f' a)
| r_ibeta k k' A b a : red ph (tinst k (tLam k' A b) a) (inst1 b a)
| r_inst k f f' a : red ph f f' -> red ph (tinst k f a) (tinst k f' a)
| r_Jbeta kA kB A B d a b k x : red ph (tJ kA kB A B d a b (trefl k x)) (inst1 d a)
| r_J kA kB A B d a b e e' : red ph e e' -> red ph (tJ kA kB A B d a b e) (tJ kA kB A B d a b e')
| r_Hbeta P k a : red ph (tH P (trefl k (tbox P a))) (trefl k a)
| r_H P e e' : red ph e e' -> red ph (tH P e) (tH P e')
| r_Hrefl P k x x' : holds ph P = false -> red ph x x' -> red ph (tH P (trefl k x)) (tH P (trefl k x'))
| r_Hirr P k x : holds ph P = true -> (forall a, x <> tbox P a) ->
    red ph (tH P (trefl k x)) (trefl k (tunbox P x))
| r_unboxbeta P a : red ph (tunbox P (tbox P a)) a
| r_unbox P a a' : red ph a a' -> red ph (tunbox P a) (tunbox P a')
| r_letboxbeta P B a b : red ph (tletbox P B (tcbox P a) b) (inst1 b a)
| r_letbox P B a a' b : red ph a a' -> red ph (tletbox P B a b) (tletbox P B a' b)
| r_outSbeta P b a : red ph (toutS P b (tinS P a)) a
| r_outS P b x x' : holds ph P = false -> red ph x x' -> red ph (toutS P b x) (toutS P b x')
| r_outSirr P b x : holds ph P = true -> (forall a, x <> tinS P a) -> red ph (toutS P b x) b
| r_fstbeta kA kB kA' kB' a b : red ph (tfst kA kB (tpair kA' kB' a b)) a
| r_fst kA kB p p' : red ph p p' -> red ph (tfst kA kB p) (tfst kA kB p')
| r_sndbeta kA kB kA' kB' a b : red ph (tsnd kA kB (tpair kA' kB' a b)) b
| r_snd kA kB p p' : red ph p p' -> red ph (tsnd kA kB p) (tsnd kA kB p')
| r_casel k kC A B C l r k' a : red ph (tcase k kC A B C l r (tinl k' a)) (inst1 l a)
| r_caser k kC A B C l r k' b : red ph (tcase k kC A B C l r (tinr k' b)) (inst1 r b)
| r_case k kC A B C l r s s' : red ph s s' -> red ph (tcase k kC A B C l r s) (tcase k kC A B C l r s').

Inductive reds (ph : phase) : tm -> tm -> Prop :=
| reds_refl t : reds ph t t
| reds_step t u v : red ph t u -> reds ph u v -> reds ph t v.

Lemma reds_trans ph t u v : reds ph t u -> reds ph u v -> reds ph t v.
Proof. induction 1; intros; [assumption | econstructor; eauto]. Qed.

Lemma reds_one ph t u : red ph t u -> reds ph t u.
Proof. intros; econstructor; [eassumption | constructor]. Qed.

(** ** Normal forms do not reduce *)

Lemma whnf_no_red ph t u : red ph t u -> whnf ph t -> False.
Proof.
  induction 1; cbn; intros Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try contradiction; try congruence; auto.
  - destruct e; auto. inversion H.
Qed.

(** Determinism. *)
Lemma red_det ph t u v : red ph t u -> red ph t v -> u = v.
Proof.
  intros H; revert v; induction H; intros v Hv; inversion Hv; subst;
    try reflexivity;
    try match goal with H : red _ (tlam _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tLam _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (trefl _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tbox _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tcbox _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tinS _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tpair _ _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tinl _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tinr _ _) _ |- _ => inversion H end;
    try congruence;
    try (repeat f_equal; auto; fail);
    exfalso; match goal with H : forall a, _ <> _ |- _ => eapply H; reflexivity end.
Qed.

(** ** Stability under renaming *)

Lemma ren_not_inS r P x : (forall a, x <> tinS P a) -> forall a, ren r x <> tinS P a.
Proof. intros H a E. destruct x; cbn in E; try discriminate. injection E as -> _. eapply H; reflexivity. Qed.

Lemma ren_not_box r P x : (forall a, x <> tbox P a) -> forall a, ren r x <> tbox P a.
Proof. intros H a E. destruct x; cbn in E; try discriminate. injection E as -> _. eapply H; reflexivity. Qed.



Lemma ren_red ph r t u : red ph t u -> red ph (ren r t) (ren r u).
Proof.
  induction 1; cbn [ren]; try rewrite ren_inst1;
    first [ apply r_Hrefl; auto | econstructor; eauto using ren_not_inS, ren_not_box ].
Qed.

Lemma ren_reds ph r t u : reds ph t u -> reds ph (ren r t) (ren r u).
Proof. induction 1; econstructor; eauto using ren_red. Qed.

Lemma ren_whnf_aux ph r t :
  (whnf ph t -> whnf ph (ren r t)) /\ (forall k x, t = trefl k x -> whnf ph x -> whnf ph (ren r x)).
Proof.
  induction t; split; intros; try discriminate;
    try (match goal with E : trefl _ _ = trefl _ _ |- _ => injection E as -> ->; apply IHt; assumption end).
  all: try (cbn; exact I).
  all: try (match goal with H : whnf _ (tH _ ?e) |- _ =>
              destruct e; cbn [ren whnf] in *; auto;
              [destruct H as [? [? ?]]; repeat split; auto;
               [apply (proj2 IHt _ _ eq_refl); assumption |
                match goal with |- match ren _ ?x with _ => _ end => destruct x; cbn in *; auto; congruence end]] end).
  all: cbn [ren whnf] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto;
    try (match goal with IH : (whnf _ ?x -> _) /\ _ |- whnf _ (ren _ ?x) => apply IH; assumption end);
    try (match goal with |- match ren _ ?x with _ => _ end => destruct x; cbn [ren] in *; auto; try congruence end).
  destruct H as [? [? ?]]. repeat split; auto.
  - apply (H1 _ _ eq_refl); assumption.
  - destruct t; cbn in *; auto; congruence.
Qed.

Lemma ren_whnf ph r t : whnf ph t -> whnf ph (ren r t).
Proof. apply ren_whnf_aux. Qed.



Lemma ren_canonical r t : canonical t -> canonical (ren r t).
Proof. destruct t; cbn; auto. Qed.

Lemma ren_canonical_inv r t : canonical (ren r t) -> canonical t.
Proof. destruct t; cbn; auto. Qed.

Lemma ren_neutral ph r t : neutral ph t -> neutral ph (ren r t).
Proof. intros [H1 H2]; split; [apply ren_whnf; assumption | intros H; apply H2; eapply ren_canonical_inv; eassumption]. Qed.
