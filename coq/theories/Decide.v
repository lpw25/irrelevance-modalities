(** * Decidability of conversion

    Term and type equality of well-formed terms and types are decidable in
    every context.
    - In a context that proves [¶], terms are compared by their normal
      forms ([nfC]) and types by their shapes ([nfT]): two of them are equal
      iff their normal forms are ([CComplete]), and [CDecide] computes the
      normal forms.
    - In a context that does not prove [¶], terms are compared at [Γ, ¶],
      where they are equal iff they are equal in [Γ] (Eq-Contracted). Types
      are compared as codes: there two types are equal iff their codes are
      ([tyeq_code_nopc]), since the rules that equate types but not codes
      (Prop-Collapse, shape transparency, Param-Irr) all need [¶]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl
  CNf CNfDet CFundFall CDecide CComplete.

(** ** Whether a context proves [¶] *)

(** [¬¶] passes between a context and its extensions by a variable or a lock. *)
Ltac nopc := let Hx := fresh in intros Hx;
  first [ inversion Hx; subst; contradiction
        | match goal with N : ~ haspred _ |- _ => apply N; constructor; exact Hx end ].

Definition haspred_dec G : {haspred G} + {~ haspred G}.
Proof.
  induction G as [|e G IH]; [right; intros H; inversion H |].
  destruct e; try (left; apply hp_here); (destruct IH; [left; constructor; assumption | right; nopc]).
Defined.

(** ** Sums are of relevant sorts *)

Lemma sum_sort_gen :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> forall k0 A1 A2, A = tsum k0 A1 A2 -> sumsort k0) /\
  (forall G t A k, typ G t A k -> forall k0 A1 A2, t = tsum k0 A1 A2 -> sumsort k0) /\
  (forall G A B k, tyeq G A B k -> True) /\
  (forall G t u A k, tmeq G t u A k -> True).
Proof.
  apply igtt_mut; intros; try exact Logic.I; try discriminate; subst; eauto.
  all: try match goal with
    | E : wk ?X = tsum _ _ _ |- _ => destruct X; cbn in E; try discriminate; injection E; intros; subst; solve [eauto]
    | E : inst1 ?X _ = tsum _ _ _ |- _ => destruct X; cbn in E; try discriminate;
        [destruct n; cbn in E; [subst; solve [eauto] | discriminate] | injection E; intros; subst; solve [eauto]]
    end.
  all: match goal with E : tsum _ _ _ = tsum _ _ _ |- _ => injection E; intros; subst; assumption end.
Qed.

(** ** Contexts without [¶]: type equality is code equality *)

(** [∀] and [∃]: the constancy premise of the right-hand side is obtained
    at [Γ/♯, ¶], where the congruence of codes is derived and then moved
    back by Eq-Contracted♯. *)
Lemma binder_code (mk : kind -> kind -> tm -> tm -> tm) G A A' B B' kA k :
  (forall D A A' B B', tmeq D A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: D) B B' (tsort k) (usort k) ->
     tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx D A' kA) (wk B') (ren (upr S) B') k ->
     tmeq D (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))) ->
  tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  isty G (mk kA k A B) (kpi kA k) -> isty G (mk kA k A' B') (kpi kA k) ->
  tmeq G (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros Hcong EA EB C H1 H2. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HA.
  destruct (irr_ctx _ _ _ (isty_wf _ _ _ HA) HA) as (W0 & HA0 & W1).
  pose proof (ren_tmeq _ _ _ _ _ _ _ EA W0) as EA0. rewrite !ren_id in EA0.
  pose proof (ren_tmeq _ _ _ _ _ _ _ EB W1) as EB0. rewrite !ren_upr_id0 in EB0.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 C) as C0.
  pose proof (cst_cong _ _ _ _ _ _ _ (hp_here _) (tyeq_decode _ _ _ _ EA0) (tyeq_decode _ _ _ _ EB0) C0) as C0'.
  apply locked_adm; [exact (isty_code _ _ _ H1) | exact (isty_code _ _ _ H2) | exact (Hcong _ _ _ _ _ EA0 EB0 C0 C0')].
Qed.

Lemma tyeq_code_gen :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> True) /\
  (forall G t A k, typ G t A k -> True) /\
  (forall G A B k, tyeq G A B k -> ~ haspred G -> tmeq G A B (tsort k) (usort k)) /\
  (forall G t u A k, tmeq G t u A k -> True).
Proof.
  apply igtt_mut; intros; try exact Logic.I;
    try solve [exfalso; match goal with H : ~ haspred _ |- _ => apply H; solve [assumption | constructor] end].
  - (* decode *) assumption.
  - (* refl *) apply eq_refl', isty_code. assumption.
  - (* sym *) apply eq_sym. auto.
  - (* trans *) eapply eq_trans; eauto.
  - (* wk *) exact (eq_wk _ _ _ _ _ _ _ (H ltac:(nopc)) i).
  - (* subst *) exact (eq_subst _ _ _ _ _ _ _ _ (H ltac:(nopc)) t0).
  - (* csubst *) exact (eq_csubst _ _ _ _ _ _ _ _ (H ltac:(nopc)) t0).
  - (* liftT *) apply eq_cumulT. auto.
  - (* pi *) apply cong_pi; [auto | apply H0; nopc].
  - (* sig *) apply cong_sig; [auto | apply H0; nopc].
  - (* sum *) apply cong_sum; [exact (proj1 (proj2 sum_sort_gen) _ _ _ i _ _ _ eq_refl) | auto | auto].
  - (* id *) apply cong_id; auto.
  - (* closed *) apply cong_closed. auto.
  - (* flat *) apply cong_flat. apply H. nopc.
  - (* sharp *) apply cong_sharp. auto.
  - (* fall *) apply (binder_code tfall); [intros; apply cong_fall; assumption | auto | apply H0; nopc | assumption ..].
  - (* exists *) apply (binder_code texists); [intros; apply cong_exists; assumption | auto | apply H0; nopc | assumption ..].
  - (* param *) apply cong_param. auto.
Qed.

Theorem tyeq_code_nopc G A B k : ~ haspred G -> tyeq G A B k <-> tmeq G A B (tsort k) (usort k).
Proof.
  intros Hn. split; [| apply tyeq_decode].
  intros E. exact (proj1 (proj2 (proj2 (proj2 tyeq_code_gen))) _ _ _ _ E Hn).
Qed.

(** ** Term equality *)

Definition tmeq_dec_pc G t u A k : haspred G -> typ G t A k -> typ G u A k ->
  {tmeq G t u A k} + {~ tmeq G t u A k}.
Proof.
  intros Hp Ht Hu.
  destruct (nfC_find _ _ _ _ (normalise_c _ _ _ _ Hp Ht)) as [v Hv].
  destruct (nfC_find _ _ _ _ (normalise_c _ _ _ _ Hp Hu)) as [w Hw].
  destruct (tm_eq_dec v w) as [<-|Hne].
  - left. exact (proj2 (conv_iff_nf_c _ _ _ _ _ _ Hp Hv Hu) Hw).
  - right. intros E. apply Hne. pose proof (proj1 (conv_iff_nf_c _ _ _ _ _ _ Hp Hv Hu) E) as Hw'.
    exact (proj1 nfC_det _ _ _ _ _ Hw' _ _ Hw (samecls_refl _)).
Defined.

Definition tmeq_dec G t u A k : typ G t A k -> typ G u A k -> {tmeq G t u A k} + {~ tmeq G t u A k}.
Proof.
  intros Ht Hu. destruct (haspred_dec G) as [Hp|Hn].
  - exact (tmeq_dec_pc _ _ _ _ _ Hp Ht Hu).
  - destruct (tmeq_dec_pc (erestr :: G) t u A k (hp_here _) (ty_wkr _ _ _ _ Ht) (ty_wkr _ _ _ _ Hu)) as [E|NE].
    + left. exact (eq_contracted_adm _ _ _ _ _ Ht Hu E).
    + right. intros E. exact (NE (eq_wkr _ _ _ _ _ E)).
Defined.

(** ** Type equality *)

Definition tyeq_dec G A B k : isty G A k -> isty G B k -> {tyeq G A B k} + {~ tyeq G A B k}.
Proof.
  intros HA HB. destruct (haspred_dec G) as [Hp|Hn].
  - destruct (nfT_find _ _ _ (shape_c _ _ _ Hp HA)) as [v Hv].
    destruct (nfT_find _ _ _ (shape_c _ _ _ Hp HB)) as [w Hw].
    destruct (tm_eq_dec v w) as [<-|Hne].
    + left. exact (proj2 (tyeq_iff_nfT_c _ _ _ _ _ Hp Hv HB) Hw).
    + right. intros E. apply Hne. pose proof (proj1 (tyeq_iff_nfT_c _ _ _ _ _ Hp Hv HB) E) as Hw'.
      exact (proj2 (proj2 (proj2 nfC_det)) _ _ _ _ Hw' _ _ Hw (samecls_refl _)).
  - destruct (tmeq_dec G A B (tsort k) (usort k) (isty_code _ _ _ HA) (isty_code _ _ _ HB)) as [E|NE].
    + left. exact (tyeq_decode _ _ _ _ E).
    + right. intros E. exact (NE (proj1 (tyeq_code_nopc _ _ _ _ Hn) E)).
Defined.

(** ** Decidability of conversion *)

Theorem conversion_decidable :
  (forall G t u A k, typ G t A k -> typ G u A k -> {tmeq G t u A k} + {~ tmeq G t u A k}) *
  (forall G A B k, isty G A k -> isty G B k -> {tyeq G A B k} + {~ tyeq G A B k}).
Proof. exact (tmeq_dec, tyeq_dec). Defined.
