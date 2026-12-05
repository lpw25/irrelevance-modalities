(** * Decidability of conversion (Theorem 1)

    Term and type equality of well-formed terms and types are decidable in
    every context. A context either proves [¶e] (decided by phase-e normal
    forms, [MDecide]) or does not (decided by phase-c normal forms at
    [Γ, ¶c], [CDecide]/[CComplete]). Type equality reduces to equality of
    codes: under [¶e] when the context proves [¶c], and in the context
    itself when it does not (such a context has no restrictions, so every
    type and type equality comes from a code). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen NDecl MDecide MComplete
  CTy CNf CNfDet CDecide CComplete.

(** ** Predicates of contexts are decidable *)

Lemma pred_eq_dec' (P Q : pred) : {P = Q} + {P <> Q}.
Proof. decide equality. Defined.

Definition haspred_dec (G : ctx) (P : pred) : {haspred G P} + {~ haspred G P}.
Proof.
  induction G as [|[A k|Q|A k|m] G IH].
  - right. intros H. inversion H; subst. inversion H0.
  - destruct IH as [H|H]; [left; apply hp_var; exact H|].
    right. intros H'. exact (H (haspred_var_inv _ _ _ _ H')).
  - destruct (pred_eq_dec' P Q) as [->|NE]; [left; apply hp_here|].
    destruct IH as [H|H]; [left; apply hp_restr; exact H|].
    destruct P, Q; try (exfalso; apply NE; reflexivity).
    + left. apply hp_erase. apply hp_here.
    + right. intros H'. destruct (haspred_restr_cases _ _ _ H') as [E | [E | [_ E]]];
        [discriminate | exact (H E) | discriminate].
  - destruct IH as [H|H]; [left; apply hp_crisp; exact H|].
    right. intros H'. exact (H (haspred_crisp_inv _ _ _ _ H')).
  - destruct IH as [H|H]; [left; apply hp_lock; exact H|].
    right. intros H'. exact (H (haspred_lock_inv _ _ _ H')).
Defined.

(** ** Contexts without [¶c]: types are codes *)

Lemma nopc_var G A k : ~ haspred G Pc -> ~ haspred (evar A k :: G) Pc.
Proof. intros H H'. exact (H (haspred_var_inv _ _ _ _ H')). Qed.

Lemma nopc_inv G A k : ~ haspred (evar A k :: G) Pc -> ~ haspred G Pc.
Proof. intros H H'. exact (H (hp_var _ _ _ _ H')). Qed.

Lemma nopc_crisp G A k : ~ haspred G Pc -> ~ haspred (ecrisp A k :: G) Pc.
Proof. intros H H'. exact (H (haspred_crisp_inv _ _ _ _ H')). Qed.

Lemma nopc_lock G m : ~ haspred G Pc -> ~ haspred (elock m :: G) Pc.
Proof. intros H H'. exact (H (haspred_lock_inv _ _ _ H')). Qed.

Lemma nopc_restr G P : ~ ~ haspred (erestr P :: G) Pc.
Proof. intros H. apply H. destruct P; [apply hp_here | apply hp_erase; apply hp_here]. Qed.

Lemma nopc_codes :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> ~ haspred G Pc -> typ G A (tsort k) (usort k)) /\
  (forall G t A k, typ G t A k -> True) /\
  (forall G A B k, tyeq G A B k -> ~ haspred G Pc -> tmeq G A B (tsort k) (usort k)) /\
  (forall G t u A k, tmeq G t u A k -> True).
Proof.
  apply igtt_mut; intros; try exact I.
  - (* decode *) assumption.
  - (* decode_erased *) contradiction.
  - (* isty_wk *) exact (ty_wk _ _ _ _ _ _ (H (nopc_inv _ _ _ H1)) i0).
  - (* isty_wkr *) exfalso. exact (nopc_restr _ _ H0).
  - (* isty_discharge *) exfalso. apply H0. destruct P; [exact h | apply hp_erase; exact h].
  - (* isty_subst *) match goal with Hn : ~ haspred G Pc, Ta : typ G _ _ _ |- _ => exact (ty_subst _ _ _ _ _ _ _ (H (nopc_var _ _ _ Hn)) Ta) end.
  - (* isty_csubst *) match goal with Hn : ~ haspred G Pc, Ta : typ (elock Mflat :: G) _ _ _ |- _ =>
      exact (ty_csubst _ _ _ _ _ _ _ (H (nopc_crisp _ _ _ Hn)) Ta) end.
  - (* tyeq_decode *) assumption.
  - (* tyeq_decode_erased *) contradiction.
  - (* tyeq_refl *) apply eq_refl'. exact (H H0).
  - (* tyeq_sym *) apply eq_sym. exact (H H0).
  - (* tyeq_trans *) exact (eq_trans _ _ _ _ _ _ (H H1) (H0 H1)).
  - (* tyeq_wkr *) exfalso. exact (nopc_restr _ _ H0).
  - (* tyeq_discharge *) exfalso. apply H0. destruct P; [exact h | apply hp_erase; exact h].
  - (* tyeq_wk *) exact (eq_wk _ _ _ _ _ _ _ (H (nopc_inv _ _ _ H1)) i).
  - (* tyeq_subst *) match goal with Hn : ~ haspred G Pc, Ta : typ G _ _ _ |- _ => exact (eq_subst _ _ _ _ _ _ _ _ (H (nopc_var _ _ _ Hn)) Ta) end.
  - (* tyeq_csubst *) match goal with Hn : ~ haspred G Pc, Ta : typ (elock Mflat :: G) _ _ _ |- _ =>
      exact (eq_csubst _ _ _ _ _ _ _ _ (H (nopc_crisp _ _ _ Hn)) Ta) end.
Qed.

(** ** Term equality *)

Theorem tmeq_dec_c G t u A k : ~ haspred G Pe -> typ G t A k -> typ G u A k ->
  {tmeq G t u A k} + {~ tmeq G t u A k}.
Proof.
  intros Hn Ht Hu.
  destruct (nfC_find _ _ _ _ (normalise_c _ _ _ _ Hn Ht) (hp_here _ _)) as [v Hv].
  destruct (nfC_find _ _ _ _ (normalise_c _ _ _ _ Hn Hu) (hp_here _ _)) as [w Hw].
  destruct (tm_eq_dec v w) as [<-|Hne].
  - left. exact (sound_c _ _ _ _ _ _ Ht Hu Hv Hw).
  - right. intros E. apply Hne. destruct (complete_c _ _ _ _ _ Hn E) as (v' & H1 & H2).
    rewrite (proj1 nfC_det _ _ _ _ _ Hv _ _ H1 (samecls_refl _)).
    symmetry. exact (proj1 nfC_det _ _ _ _ _ Hw _ _ H2 (samecls_refl _)).
Defined.

Theorem tmeq_dec G t u A k : typ G t A k -> typ G u A k -> {tmeq G t u A k} + {~ tmeq G t u A k}.
Proof.
  intros Ht Hu. destruct (haspred_dec G Pe) as [Hp|Hn].
  - exact (tmeq_dec_e _ _ _ _ _ Hp Ht Hu).
  - exact (tmeq_dec_c _ _ _ _ _ Hn Ht Hu).
Defined.

(** ** Type equality *)

Theorem tyeq_dec G A B k : isty G A k -> isty G B k -> {tyeq G A B k} + {~ tyeq G A B k}.
Proof.
  intros HA HB. destruct (haspred_dec G Pc) as [Hp|Hn].
  - destruct (tmeq_dec_e (erestr Pe :: G) A B (tsort k) (usort k) (hp_here _ _) (c_code _ _ _ HA) (c_code _ _ _ HB))
      as [E|NE].
    + left. exact (tyeq_decode_erased _ _ _ _ Hp E).
    + right. intros E. exact (NE (c_tyeq_code _ _ _ _ E)).
  - assert (Hne : ~ haspred G Pe) by (intros H; exact (Hn (hp_erase _ H))).
    destruct (tmeq_dec G A B (tsort k) (usort k) (proj1 (proj2 nopc_codes) _ _ _ HA Hn)
                (proj1 (proj2 nopc_codes) _ _ _ HB Hn)) as [E|NE].
    + left. exact (tyeq_decode _ _ _ _ E).
    + right. intros E. exact (NE (proj1 (proj2 (proj2 (proj2 nopc_codes))) _ _ _ _ E Hn)).
Defined.
