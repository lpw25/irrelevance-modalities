(** * Phase-indexed weak-head reduction for SepTT.

    A phase is the set of predicates that hold: none, [¶], or [¶] and
    [¶ₑ]. Reduction is ordinary weak-head reduction, except that when [P]
    holds, [outS_P b x] reduces to its boundary [b] unless [x] is
    syntactically [inS_P a] (Ext-Irr).

    [H_P] records its left endpoint [a], and [H_P a (refl x)] reduces to
    [refl a] at every phase, whatever [x] is. This is H-β combined with
    [x ≡ box a], which the type of [refl x] forces. Reducing to [refl x']
    (for [x = box x']) instead would be wrong outside [P]: [x'] is typed
    only under [¶P], and at phase 0 it can even be a non-terminating
    proof that [¶] makes well typed. *)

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
  | ecrisp _ _ :: G => hasp G P
  | elock _ :: G => hasp G P
  | erestr Q :: G =>
      match Q, P with
      | Pc, Pc | Pe, _ => true
      | Pc, Pe => hasp G P
      end || hasp G P
  end.

Lemma hasp_erase G : hasp G Pe = true -> hasp G Pc = true.
Proof.
  induction G as [|[A k|Q|A k|m] G IH]; cbn; intros H; auto. destruct Q; reflexivity.
Qed.

Lemma hasp_haspred G P : hasp G P = true <-> haspred G P.
Proof.
  split.
  - induction G as [|[A k|Q|A k|m] G IH]; cbn; intros H; [discriminate| constructor; auto | | constructor; auto | constructor; auto].
    apply orb_true_iff in H as [H|H]; [| apply hp_restr; auto].
    destruct Q, P; cbn in H; try discriminate.
    + constructor.
    + apply hp_restr; auto.
    + apply hp_erase; constructor.
    + constructor.
  - intros H; induction H; cbn; try assumption.
    + destruct P; reflexivity.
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

(** ** Irrelevant scrutinees of [♭]

    The scrutinee of [let u♭ ≔ M in N] (with [M : ♭A] of sort [k]) is
    irrelevant when [k] is ghost at phase e, or [ℙ] at phases c and e. Then
    [M] is equal to any other element of [♭A], and the [let] reduces to
    [N] at a canonical element of [A]: the dummy at phase e, [⋆] for a
    proposition (under [¶] every proposition is [𝟏] as a type). *)
Definition fletirr (ph : phase) (k : kind) (A : tm) : option tm :=
  match k, ph with
  | kG _, phe => Some (tdummy A)
  | kP, phe | kP, phc => Some tstar
  | _, _ => None
  end.

Lemma fletirr_ren_some ph k A d r : fletirr ph k A = Some d -> fletirr ph k (ren r A) = Some (ren r d).
Proof. destruct k, ph; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma fletirr_ren_none ph k A r : fletirr ph k A = None -> fletirr ph k (ren r A) = None.
Proof. destruct k, ph; cbn; intros H; try discriminate; reflexivity. Qed.

Lemma fletirr_subst_some ph k A d s : fletirr ph k A = Some d -> fletirr ph k (subst s A) = Some (subst s d).
Proof. destruct k, ph; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma fletirr_subst_none ph k A s : fletirr ph k A = None -> fletirr ph k (subst s A) = None.
Proof. destruct k, ph; cbn; intros H; try discriminate; reflexivity. Qed.

(** ** Irrelevant scrutinees of [unpack]

    [unpack] on an [∃] of sort [k] does not inspect its scrutinee when [k]
    is ghost at phase e, or [ℙ] at phases c and e: every element is then
    equal to [pack] of error points, which exist under [¶] ([𝟎] and [𝟏] are
    equal types there, so [exfalso ⋆] has any type). *)
Definition exirr (ph : phase) (k : kind) : bool :=
  match k, ph with
  | kG _, phe => true
  | kP, phe | kP, phc => true
  | _, _ => false
  end.

Definition errt (k : kind) (A : tm) : tm := texfalso k A tstar.

Definition unpackirr (kA k : kind) (A B c : tm) : tm :=
  inst2 c (errt kA A) (errt k (inst1 B (errt kA A))).

Lemma ren_unpackirr r kA k A B c :
  ren r (unpackirr kA k A B c) = unpackirr kA k (ren r A) (ren (upr r) B) (ren (upr (upr r)) c).
Proof. unfold unpackirr, errt. rewrite ren_inst2. cbn [ren]. rewrite ren_inst1. reflexivity. Qed.

(** ** Weak-head normal forms *)

(** Whether [t] is a weak-head normal form at phase [ph]: a canonical form,
    or an eliminator whose scrutinee is a normal form that does not match
    it. [exfalso] is always stuck. [outS_P b x] is stuck only if [P] does
    not hold. *)
Fixpoint whnf (ph : phase) (t : tm) : Prop :=
  match t with
  | tvar _ => True
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | topen _ _ _ | tbox _ _ | tclosed _ _ _ | tcbox _ _ | tdummy _
  | tfall _ _ _ _ | tLam _ _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _
  | tflat _ _ | tfint _ | tsharp _ _ | tsint _ => True
  | texfalso _ _ _ => True
  | tapp _ f _ => whnf ph f /\ match f with tlam _ _ _ => False | _ => True end
  | tinst _ f _ => whnf ph f /\ match f with tLam _ _ _ _ => False | _ => True end
  | tJ _ _ _ _ _ _ _ e => whnf ph e /\ match e with trefl _ _ => False | _ => True end
  | tH _ _ _ e => whnf ph e /\ match e with trefl _ _ => False | _ => True end
  | tunbox P a => whnf ph a /\ match a with tbox Q _ => P <> Q | _ => True end
  | tletbox P _ a _ => whnf ph a /\ match a with tcbox Q _ => P <> Q | _ => True end
  | tfst _ _ p | tsnd _ _ p => whnf ph p /\ match p with tpair _ _ _ _ => False | _ => True end
  | tcase _ _ _ _ _ _ _ s => whnf ph s /\ match s with tinl _ _ | tinr _ _ => False | _ => True end
  | tflet _ k A _ M _ => fletirr ph k A = None /\ whnf ph M /\ match M with tfint _ => False | _ => True end
  | tsel M => whnf ph M /\ match M with tsint _ => False | _ => True end
  | tcoe _ _ _ _ _ _ _ _ => holds ph Pc = false
  | texists _ _ _ _ | tpack _ _ _ _ => True
  | tunpack _ k _ _ _ _ _ s => exirr ph k = false /\ whnf ph s /\ match s with tpack _ _ _ _ => False | _ => True end
  end.

(** Neutral: a whnf that is not canonical. *)
Definition canonical (t : tm) : Prop :=
  match t with
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | topen _ _ _ | tbox _ _ | tclosed _ _ _ | tcbox _ _ | tdummy _
  | tfall _ _ _ _ | tLam _ _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _
  | tflat _ _ | tfint _ | tsharp _ _ | tsint _ | texists _ _ _ _ | tpack _ _ _ _ => True
  | _ => False
  end.

Definition neutral (ph : phase) (t : tm) : Prop := whnf ph t /\ ~ canonical t.

(** ** One step of weak-head reduction *)

Inductive red (ph : phase) : tm -> tm -> Prop :=
| r_beta kB kB' A b a : red ph (tapp kB (tlam kB' A b) a) (inst1 b a)
| r_app kB f f' a : red ph f f' -> red ph (tapp kB f a) (tapp kB f' a)
| r_ibeta k kA k' A b a : red ph (tinst k (tLam kA k' A b) a) (inst1 b a)
| r_inst k f f' a : red ph f f' -> red ph (tinst k f a) (tinst k f' a)
| r_Jbeta kA kB A B d a b k x : red ph (tJ kA kB A B d a b (trefl k x)) (inst1 d a)
| r_J kA kB A B d a b e e' : red ph e e' -> red ph (tJ kA kB A B d a b e) (tJ kA kB A B d a b e')
| r_Hbeta P k a k' x : red ph (tH P k a (trefl k' x)) (trefl k (tfint a))
| r_H P k a e e' : red ph e e' -> red ph (tH P k a e) (tH P k a e')
| r_unboxbeta P a : red ph (tunbox P (tbox P a)) a
| r_unbox P a a' : red ph a a' -> red ph (tunbox P a) (tunbox P a')
| r_letboxbeta P B a b : red ph (tletbox P B (tcbox P a) b) (inst1 b a)
| r_letbox P B a a' b : red ph a a' -> red ph (tletbox P B a b) (tletbox P B a' b)
| r_fstbeta kA kB kA' kB' a b : red ph (tfst kA kB (tpair kA' kB' a b)) a
| r_fst kA kB p p' : red ph p p' -> red ph (tfst kA kB p) (tfst kA kB p')
| r_sndbeta kA kB kA' kB' a b : red ph (tsnd kA kB (tpair kA' kB' a b)) b
| r_snd kA kB p p' : red ph p p' -> red ph (tsnd kA kB p) (tsnd kA kB p')
| r_casel k kC A B C l r k' a : red ph (tcase k kC A B C l r (tinl k' a)) (inst1 l a)
| r_caser k kC A B C l r k' b : red ph (tcase k kC A B C l r (tinr k' b)) (inst1 r b)
| r_case k kC A B C l r s s' : red ph s s' -> red ph (tcase k kC A B C l r s) (tcase k kC A B C l r s')
| r_fletirr kC k A C M N d : fletirr ph k A = Some d -> red ph (tflet kC k A C M N) (inst1 N d)
| r_fletbeta kC k A C a N : fletirr ph k A = None -> red ph (tflet kC k A C (tfint a) N) (inst1 N a)
| r_flet kC k A C M M' N : fletirr ph k A = None -> red ph M M' -> red ph (tflet kC k A C M N) (tflet kC k A C M' N)
| r_selbeta a : red ph (tsel (tsint a)) a
| r_sel M M' : red ph M M' -> red ph (tsel M) (tsel M')
| r_coe kA k A P x y e w : holds ph Pc = true -> red ph (tcoe kA k A P x y e w) w
| r_unpackirr kA k kC A B C c s : exirr ph k = true ->
    red ph (tunpack kA k kC A B C c s) (unpackirr kA k A B c)
| r_unpackbeta kA k kC A B C c kA' k' a t : exirr ph k = false ->
    red ph (tunpack kA k kC A B C c (tpack kA' k' a t)) (inst2 c a t)
| r_unpack kA k kC A B C c s s' : exirr ph k = false -> red ph s s' ->
    red ph (tunpack kA k kC A B C c s) (tunpack kA k kC A B C c s').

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
Qed.

(** Determinism. *)
Lemma red_det ph t u v : red ph t u -> red ph t v -> u = v.
Proof.
  intros H; revert v; induction H; intros v Hv; inversion Hv; subst;
    try reflexivity;
    try match goal with H : red _ (tlam _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tLam _ _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (trefl _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tbox _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tcbox _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tpair _ _ _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tinl _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tinr _ _) _ |- _ => inversion H end;
    try match goal with H : red _ (tfint _) _ |- _ => inversion H end;
    try match goal with H : red _ (tsint _) _ |- _ => inversion H end;
    try match goal with H : red _ (tpack _ _ _ _) _ |- _ => inversion H end;
    try congruence;
    try (repeat f_equal; auto; fail);
    exfalso; match goal with H : forall a, _ <> _ |- _ => eapply H; reflexivity end.
Qed.

(** ** Stability under renaming *)

Lemma ren_not_box r P x : (forall a, x <> tbox P a) -> forall a, ren r x <> tbox P a.
Proof. intros H a E. destruct x; cbn in E; try discriminate. injection E as -> _. eapply H; reflexivity. Qed.



Lemma ren_red ph r t u : red ph t u -> red ph (ren r t) (ren r u).
Proof.
  induction 1; cbn [ren]; try rewrite ren_inst1; try rewrite ren_inst2; try rewrite ren_unpackirr;
    try (apply r_fletirr; apply fletirr_ren_some; assumption);
    try (apply r_fletbeta; apply fletirr_ren_none; assumption);
    try (apply r_flet; [apply fletirr_ren_none; assumption | assumption]);
    econstructor; eauto using ren_not_box, fletirr_ren_some, fletirr_ren_none.
Qed.

Lemma ren_reds ph r t u : reds ph t u -> reds ph (ren r t) (ren r u).
Proof. induction 1; econstructor; eauto using ren_red. Qed.

Lemma ren_whnf ph r t : whnf ph t -> whnf ph (ren r t).
Proof.
  induction t; intros; cbn [ren whnf] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto;
    try (apply fletirr_ren_none; assumption);
    try (match goal with |- match ren _ ?x with _ => _ end => destruct x; cbn [ren] in *; auto; try congruence end).
Qed.

Lemma ren_canonical r t : canonical t -> canonical (ren r t).
Proof. destruct t; cbn; auto. Qed.

Lemma ren_canonical_inv r t : canonical (ren r t) -> canonical t.
Proof. destruct t; cbn; auto. Qed.

Lemma ren_neutral ph r t : neutral ph t -> neutral ph (ren r t).
Proof. intros [H1 H2]; split; [apply ren_whnf; assumption | intros H; apply H2; eapply ren_canonical_inv; eassumption]. Qed.
