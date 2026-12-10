(** * Phase-indexed weak-head reduction for SepTT.

    A phase says whether [¶] holds and, if so, whether we are reducing a
    type to its shape:
    - [ph0]: [¶] does not hold; reduction is ordinary weak-head
      reduction.
    - [phc]: [¶] holds. The validity-only formers are identities on terms
      (shape transparency for terms, ST-Tm), so [box a], [unbox a], [a♭],
      [let u♭ ≔ M in N], [a♯], [M♮], [Λi.u], [f • a], [pack a t],
      [unpack s] and [coe] reduce to their content ([Λ] and [unpack] at
      the error point of the domain), and so does [letbox s], whose
      scrutinee is a proof of a proposition.
    - [phs]: shape reduction of types where [¶] holds. As [phc], and in
      addition the validity-only type formers [○A], [♭A], [♯A],
      [∀(i:A).B] and [∃(i:A).B] reduce to their shape (ST). This is
      reduction of types only: as codes in a universe, [○A] and [A] are
      not equal under [¶].

    [H a (refl x)] reduces to [refl (a♭)] at every phase, whatever [x] is.
    This is H-β combined with [x ≡ (box a)♭], which the type of [refl x]
    forces. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst.

Inductive phase : Type := ph0 | phc | phs.

(** Whether [¶] holds. *)
Definition holds (ph : phase) : bool := match ph with ph0 => false | _ => true end.

(** Whether the validity-only type formers are stripped. *)
Definition strips (ph : phase) : bool := match ph with phs => true | _ => false end.

(** The phase at which scrutinees are reduced: stripping happens at the
    head of a type only. (No eliminator has a scrutinee in a universe, so
    a well-typed scrutinee is never a type.) *)
Definition sub (ph : phase) : phase := match ph with phs => phc | p => p end.

Lemma holds_sub ph : holds (sub ph) = holds ph.
Proof. destruct ph; reflexivity. Qed.

Fixpoint hasp (G : ctx) : bool :=
  match G with
  | [] => false
  | erestr :: _ => true
  | _ :: G => hasp G
  end.

Lemma hasp_haspred G : hasp G = true <-> haspred G.
Proof.
  split.
  - induction G as [|[A k| |A k|m] G IH]; cbn; intros H;
      [discriminate | constructor; auto | constructor | constructor; auto | constructor; auto].
  - intros H; induction H; cbn; auto.
Qed.

Lemma hasp_false_haspred G : hasp G = false -> ~ haspred G.
Proof. intros H H'. apply hasp_haspred in H'. congruence. Qed.

(** The term phase of a context. *)
Definition cph (G : ctx) : phase := if hasp G then phc else ph0.

Lemma holds_cph G : holds (cph G) = true <-> haspred G.
Proof.
  rewrite <- hasp_haspred. unfold cph. destruct (hasp G); cbn; split; auto.
Qed.

(** ** Error points

    [exfalso ⋆] has every type under [¶] ([𝟎] and [𝟏] are equal types
    there). It is the point of a domain at which [Λ] and [unpack] reduce
    under shape transparency. *)
Definition errt (k : kind) (A : tm) : tm := texfalso k A tstar.

(** ** Weak-head normal forms *)

(** Whether [t] is a weak-head normal form at phase [ph]: a canonical form,
    or an eliminator whose scrutinee is a normal form that does not match
    it. [exfalso] is always stuck. *)
Fixpoint whnf (ph : phase) (t : tm) : Prop :=
  match t with
  | tvar _ => True
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | tclosed _ _ | tcbox _
  | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _ | tparam _ _ _ | tplam _ _ _ _ => True
  | topen _ _ | tflat _ _ | tsharp _ _ | tfall _ _ _ _ | texists _ _ _ _ => strips ph = false
  | tbox _ | tfint _ | tsint _ | tLam _ _ _ _ | tpack _ _ _ _ => holds ph = false
  | texfalso _ _ _ => True
  | tapp _ f _ => whnf (sub ph) f /\ match f with tlam _ _ _ => False | _ => True end
  | tinst _ f _ => holds ph = false /\ whnf (sub ph) f /\ match f with tLam _ _ _ _ => False | _ => True end
  | tJ _ _ _ _ _ _ _ e => whnf (sub ph) e /\ match e with trefl _ _ => False | _ => True end
  | tH _ _ _ _ _ _ _ e => whnf (sub ph) e /\ match e with trefl _ _ => False | _ => True end
  | tunbox a => holds ph = false /\ whnf (sub ph) a /\ match a with tbox _ => False | _ => True end
  | tletbox _ _ _ _ a _ => holds ph = false /\ whnf (sub ph) a /\ match a with tcbox _ => False | _ => True end
  | tfst _ _ p | tsnd _ _ p => whnf (sub ph) p /\ match p with tpair _ _ _ _ => False | _ => True end
  | tcase _ _ _ _ _ _ _ s => whnf (sub ph) s /\ match s with tinl _ _ | tinr _ _ => False | _ => True end
  | tflet _ _ _ _ M _ => holds ph = false /\ whnf (sub ph) M /\ match M with tfint _ => False | _ => True end
  | tsel M => holds ph = false /\ whnf (sub ph) M /\ match M with tsint _ => False | _ => True end
  | tcoe _ _ _ _ _ _ _ _ => holds ph = false
  | tunpack _ _ _ _ _ _ _ s => holds ph = false /\ whnf (sub ph) s /\ match s with tpack _ _ _ _ => False | _ => True end
  | tpapp _ _ F _ => whnf (sub ph) F /\ match F with tplam _ _ _ _ => False | _ => True end
  end.

(** Neutral: a whnf that is not canonical. *)
Definition canonical (t : tm) : Prop :=
  match t with
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | topen _ _ | tbox _ | tclosed _ _ | tcbox _
  | tfall _ _ _ _ | tLam _ _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _
  | tflat _ _ | tfint _ | tsharp _ _ | tsint _ | texists _ _ _ _ | tpack _ _ _ _
  | tparam _ _ _ | tplam _ _ _ _ => True
  | _ => False
  end.

Definition neutral (ph : phase) (t : tm) : Prop := whnf ph t /\ ~ canonical t.

(** Canonical forms that are weak-head normal at every phase. *)
Definition stable (t : tm) : Prop :=
  match t with
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tunit | tstar | tempty | tid _ _ _ _ | trefl _ _
  | tclosed _ _ | tcbox _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tsum _ _ _ | tinl _ _ | tinr _ _ | tparam _ _ _ | tplam _ _ _ _ => True
  | _ => False
  end.

(** ** One step of weak-head reduction *)

Inductive red : phase -> tm -> tm -> Prop :=
| r_beta ph kB kB' A b a : red ph (tapp kB (tlam kB' A b) a) (inst1 b a)
| r_app ph kB f f' a : red (sub ph) f f' -> red ph (tapp kB f a) (tapp kB f' a)
| r_ibeta ph k kA k' A b a : holds ph = false -> red ph (tinst k (tLam kA k' A b) a) (inst1 b a)
| r_inst ph k f f' a : holds ph = false -> red (sub ph) f f' -> red ph (tinst k f a) (tinst k f' a)
| r_Jbeta ph kA kB A B d a b k x : red ph (tJ kA kB A B d a b (trefl k x)) (inst1 d a)
| r_J ph kA kB A B d a b e e' : red (sub ph) e e' -> red ph (tJ kA kB A B d a b e) (tJ kA kB A B d a b e')
| r_Hbeta ph k kC A C d a b k' x : red ph (tH k kC A C d a b (trefl k' x)) d
| r_H ph k kC A C d a b e e' : red (sub ph) e e' -> red ph (tH k kC A C d a b e) (tH k kC A C d a b e')
| r_unboxbeta ph a : holds ph = false -> red ph (tunbox (tbox a)) a
| r_unbox ph a a' : holds ph = false -> red (sub ph) a a' -> red ph (tunbox a) (tunbox a')
| r_letboxbeta ph kA kC A B a b : holds ph = false -> red ph (tletbox kA kC A B (tcbox a) b) (inst1 b a)
| r_letbox ph kA kC A B a a' b : holds ph = false -> red (sub ph) a a' -> red ph (tletbox kA kC A B a b) (tletbox kA kC A B a' b)
| r_fstbeta ph kA kB kA' kB' a b : red ph (tfst kA kB (tpair kA' kB' a b)) a
| r_fst ph kA kB p p' : red (sub ph) p p' -> red ph (tfst kA kB p) (tfst kA kB p')
| r_sndbeta ph kA kB kA' kB' a b : red ph (tsnd kA kB (tpair kA' kB' a b)) b
| r_snd ph kA kB p p' : red (sub ph) p p' -> red ph (tsnd kA kB p) (tsnd kA kB p')
| r_casel ph k kC A B C l r k' a : red ph (tcase k kC A B C l r (tinl k' a)) (inst1 l a)
| r_caser ph k kC A B C l r k' b : red ph (tcase k kC A B C l r (tinr k' b)) (inst1 r b)
| r_case ph k kC A B C l r s s' : red (sub ph) s s' -> red ph (tcase k kC A B C l r s) (tcase k kC A B C l r s')
| r_fletbeta ph kC k A C a N : holds ph = false -> red ph (tflet kC k A C (tfint a) N) (inst1 N a)
| r_flet ph kC k A C M M' N : holds ph = false -> red (sub ph) M M' -> red ph (tflet kC k A C M N) (tflet kC k A C M' N)
| r_selbeta ph a : holds ph = false -> red ph (tsel (tsint a)) a
| r_sel ph M M' : holds ph = false -> red (sub ph) M M' -> red ph (tsel M) (tsel M')
| r_coe ph kA k A P x y e w : holds ph = true -> red ph (tcoe kA k A P x y e w) w
| r_unpackbeta ph kA k kC A B C c kA' k' a t : holds ph = false ->
    red ph (tunpack kA k kC A B C c (tpack kA' k' a t)) (inst2 c a t)
| r_unpack ph kA k kC A B C c s s' : holds ph = false -> red (sub ph) s s' ->
    red ph (tunpack kA k kC A B C c s) (tunpack kA k kC A B C c s')
| r_pbeta ph kI k kI' k' I T a : red ph (tpapp kI k (tplam kI' k' I T) a) (inst1 T a)
| r_papp ph kI k F F' a : red (sub ph) F F' -> red ph (tpapp kI k F a) (tpapp kI k F' a)
(* shape transparency for terms, where [¶] holds *)
| r_box_st ph a : holds ph = true -> red ph (tbox a) a
| r_unbox_st ph a : holds ph = true -> red ph (tunbox a) a
| r_fint_st ph a : holds ph = true -> red ph (tfint a) a
| r_flet_st ph kC k A C M N : holds ph = true -> red ph (tflet kC k A C M N) (inst1 N M)
| r_sint_st ph a : holds ph = true -> red ph (tsint a) a
| r_sel_st ph M : holds ph = true -> red ph (tsel M) M
| r_Lam_st ph kA k A b : holds ph = true -> red ph (tLam kA k A b) (inst1 b (errt kA A))
| r_inst_st ph k f a : holds ph = true -> red ph (tinst k f a) f
| r_pack_st ph kA k a t : holds ph = true -> red ph (tpack kA k a t) t
| r_unpack_st ph kA k kC A B C c s : holds ph = true ->
    red ph (tunpack kA k kC A B C c s) (inst2 c (errt kA A) s)
(* [●A] is a proposition where [¶] holds: [letbox] is its body at the error point *)
| r_letbox_st ph kA kC A B a b : holds ph = true -> red ph (tletbox kA kC A B a b) (inst1 b (errt kA A))
(* shape transparency for types *)
| r_open_st ph k A : strips ph = true -> red ph (topen k A) A
| r_flat_st ph k A : strips ph = true -> red ph (tflat k A) A
| r_sharp_st ph k A : strips ph = true -> red ph (tsharp k A) A
| r_fall_st ph kA k A B : strips ph = true -> red ph (tfall kA k A B) (inst1 B (errt kA A))
| r_exists_st ph kA k A B : strips ph = true -> red ph (texists kA k A B) (inst1 B (errt kA A)).

Inductive reds (ph : phase) : tm -> tm -> Prop :=
| reds_refl t : reds ph t t
| reds_step t u v : red ph t u -> reds ph u v -> reds ph t v.

Lemma reds_trans ph t u v : reds ph t u -> reds ph u v -> reds ph t v.
Proof. induction 1; intros; [assumption | econstructor; eauto]. Qed.

Lemma reds_one ph t u : red ph t u -> reds ph t u.
Proof. intros; econstructor; [eassumption | constructor]. Qed.

(** Shape reduction contains term reduction. *)
Lemma red_phc_phs t u : red phc t u -> red phs t u.
Proof. intros H; inversion H; subst; cbn in *; try discriminate; econstructor; eauto. Qed.

Lemma reds_phc_phs t u : reds phc t u -> reds phs t u.
Proof. induction 1; econstructor; eauto using red_phc_phs. Qed.

(** ** Normal forms do not reduce *)

Lemma whnf_no_red ph t u : red ph t u -> whnf ph t -> False.
Proof.
  induction 1; cbn; intros Hw;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    rewrite ?holds_sub in *; try contradiction; try congruence; auto.
Qed.

(** Determinism. *)
Lemma red_det ph t u v : red ph t u -> red ph t v -> u = v.
Proof.
  intros H; revert v; induction H; intros v Hv; inversion Hv; subst;
    try reflexivity;
    repeat match goal with
      | H : red _ (tlam _ _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tLam _ _ _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (trefl _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tbox _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tcbox _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tpair _ _ _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tinl _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tinr _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tfint _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tsint _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tpack _ _ _ _) _ |- _ => inversion H; subst; clear H
      | H : red _ (tplam _ _ _ _) _ |- _ => inversion H; subst; clear H
      end;
    rewrite ?holds_sub in *; try congruence;
    try (repeat f_equal; auto; fail).
Qed.

Lemma whnf_phs_phc t : whnf phs t -> whnf phc t.
Proof. destruct t; cbn; tauto. Qed.

(** Away from the head, shape and term reduction agree: a neutral is the
    same at both phases. *)
Lemma neutral_phs_phc t : neutral phs t <-> neutral phc t.
Proof. unfold neutral; destruct t; cbn; tauto. Qed.

(** ** Stability under renaming *)

Lemma ren_red ph r t u : red ph t u -> red ph (ren r t) (ren r u).
Proof.
  induction 1; cbn [ren]; try rewrite ren_inst1; try rewrite ren_inst2;
    econstructor; eauto.
Qed.

Lemma ren_reds ph r t u : reds ph t u -> reds ph (ren r t) (ren r u).
Proof. induction 1; econstructor; eauto using ren_red. Qed.

Lemma ren_whnf ph r t : whnf ph t -> whnf ph (ren r t).
Proof.
  revert ph r; induction t; intros ph r ?; cbn [ren whnf] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto;
    try (match goal with |- match ren _ ?x with _ => _ end => destruct x; cbn [ren] in *; auto; try congruence end).
Qed.

Lemma ren_canonical r t : canonical t -> canonical (ren r t).
Proof. destruct t; cbn; auto. Qed.

Lemma ren_canonical_inv r t : canonical (ren r t) -> canonical t.
Proof. destruct t; cbn; auto. Qed.

Lemma ren_neutral ph r t : neutral ph t -> neutral ph (ren r t).
Proof. intros [H1 H2]; split; [apply ren_whnf; assumption | intros H; apply H2; eapply ren_canonical_inv; eassumption]. Qed.

(** A shape-reduction step is a term step, or a head step of shape
    transparency, whose redex is a phase-c normal form. *)
Lemma red_phs_cases t u : red phs t u -> red phc t u \/ whnf phc t.
Proof. intros H; inversion H; subst; cbn in *; try discriminate; auto; left; econstructor; eauto. Qed.

(** So a type with a shape normal form has a term normal form. *)
Lemma reds_phs_whnf_phc t W : reds phs t W -> whnf phs W -> exists w, reds phc t w /\ whnf phc w.
Proof.
  induction 1 as [t|t u v R _ IH]; intros HW.
  - exists t. split; [constructor | apply whnf_phs_phc; exact HW].
  - destruct (red_phs_cases _ _ R) as [R'|Hw].
    + destruct (IH HW) as [w [Hr Hw]]. exists w. split; [econstructor; eassumption | exact Hw].
    + exists t. split; [constructor | exact Hw].
Qed.
