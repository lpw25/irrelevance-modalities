(** * [NormalisationL] (RDNfL.v) is false as stated.

    Two counterexamples, both about how the normal forms [nfL] record
    sorts. They are inputs that satisfy every hypothesis of
    [NormalisationL] (normal MLTT context without [¶], MLTT term, normal
    MLTT type) and have no normal form.

    (C1) Codes only at their minimal sort. Every code clause of [nfL]
    ([nfL_sort], [nfL_cpi], ..., [nfL_cclosed]) concludes at the recorded
    sort [usort k'] of the universe [tsort k']. But the recorded sort of
    a judgement can be lifted ([ty_liftT]): [⊢ ⊤ : ℙ] is recorded at
    [usort ℙ = 𝕋₀], and lifted to [𝕋₁]. Then [⊤] has no normal form at
    [ℙ] recorded at [𝕋₁]: the code clauses do not apply, and in the empty
    context there is no neutral ([NormalisationL_false]). The same
    happens inside normal forms (e.g. an argument of a function whose
    domain [ℙ] is annotated with a sort above [𝕋₀]).

    (C2) No cumulativity at neutral codes. A neutral is a normal form at
    [A] only if its inferred type is equal to [A] ([nfL_ne], [tyeqk]).
    With [X : 𝕋₀], cumulativity gives [X : 𝕋₁]
    ([ty_cumulT]), but [𝕋₀ ≢ 𝕋₁], and [X] is equal to no canonical code:
    [X] has no normal form at [𝕋₁] ([NormalisationL_false_cumul]). Here
    the recorded sort [𝕋₂ = usort 𝕋₁] is the minimal one, so (C2) is
    independent of (C1).

    The corrected normal forms are in [RDNfLx.v]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf RDExist RDNfL CComplete RDN0Inj.

(** ** No neutrals, and no elements of [𝟎], in the empty context *)

Lemma nfL_nil_empty :
  (forall G v A k, nfL G v A k -> G = [] -> A = tempty -> False) /\
  (forall G n T k, neL G n T k -> G = [] -> False).
Proof.
  apply nfL_ind2; intros; subst; try discriminate; eauto.
  match goal with H : lookup [] _ _ _ |- _ => inversion H end.
Qed.

Lemma neL_nil G n T k : neL G n T k -> G = [] -> False.
Proof. exact (proj2 nfL_nil_empty G n T k). Qed.

(** ** (C1) *)

Lemma typ_prop_T1 : typ [] (tsort kP) (tsort (kT 1)) (usort (kT 1)).
Proof. apply (ty_cumulT [] (tsort kP) 0). apply ty_propform, wf_nil. Qed.

Lemma typ_unit_T1 : typ [] tunit (tsort kP) (kT 1).
Proof. apply (ty_liftT [] tunit (tsort kP) 0). apply ty_unitform, wf_nil. Qed.

Lemma nf_prop_T1 : nfL [] (tsort kP) (tsort (kT 1)) (usort (kT 1)).
Proof. apply nfL_sort; [cbn; lia | exact typ_prop_T1]. Qed.

(** [⊤ : ℙ], recorded at [𝕋₁], has no normal form. *)
Lemma no_nf_unit_T1 v : nfL [] v (tsort kP) (kT 1) -> False.
Proof.
  intros H. inversion H; subst; try discriminate.
  eapply neL_nil; [eassumption | reflexivity].
Qed.

Theorem NormalisationL_false : ~ NormalisationL.
Proof.
  intros N.
  destruct (N [] tunit (tsort kP) (kT 1) nctxL_nil ltac:(intros Hp; inversion Hp) Logic.I Logic.I
              nf_prop_T1 typ_unit_T1) as (v & Hv & _).
  exact (no_nf_unit_T1 v Hv).
Qed.

(** ** (C2) *)

Definition G0 : ctx := [evar (tsort (kT 0)) (kT 1)].

Lemma wf_G0 : wf G0.
Proof. apply wf_var; [apply wf_nil | apply decode, ty_typeform, wf_nil]. Qed.

Lemma nopc_G0 : ~ haspred G0.
Proof. intros H; inversion H; subst. match goal with H : haspred [] |- _ => inversion H end. Qed.

Lemma nctxL_G0 : nctxL G0.
Proof.
  apply nctxL_var; [apply nctxL_nil | exact Logic.I |].
  apply nfL_sort; [cbn; lia | apply ty_typeform, wf_nil].
Qed.

Lemma typ_X_T1 : typ G0 (tvar 0) (tsort (kT 1)) (kT 2).
Proof.
  apply (ty_cumulT G0 (tvar 0) 0). apply ty_var; [exact wf_G0 |].
  change (tsort (kT 0)) with (wk (tsort (kT 0))). apply look_here.
Qed.

Lemma nf_T1_G0 : nfL G0 (tsort (kT 1)) (tsort (kT 2)) (usort (kT 2)).
Proof. apply nfL_sort; [cbn; lia | apply ty_typeform, wf_G0]. Qed.

(** The only neutral of [G0] is the variable, and [𝟎] has no element. *)
Lemma nfL_G0 :
  (forall G v A k, nfL G v A k -> G = G0 -> A = tempty -> False) /\
  (forall G n T k, neL G n T k -> G = G0 -> n = tvar 0 /\ T = tsort (kT 0)).
Proof.
  apply nfL_ind2; intros; subst; try discriminate;
    repeat match goal with
      | IH : G0 = G0 -> _ |- _ => specialize (IH eq_refl)
      | IH : tempty = tempty -> _ |- _ => specialize (IH eq_refl)
      | H : _ /\ _ |- _ => destruct H
      end; subst; try discriminate; try contradiction.
  - (* a neutral at 𝟎 *)
    match goal with H : tyeqk _ _ _ _ |- _ => destruct H as [j Hj] end.
    pose proof (noconf0 _ _ _ _ nopc_G0 Hj Logic.I Logic.I Logic.I Logic.I) as E. discriminate.
  - (* the variable *)
    match goal with H : lookup _ _ _ _ |- _ => inversion H; subst end;
      [split; reflexivity | match goal with H : lookup [] _ _ _ |- _ => inversion H end].
Qed.

(** Normal forms of neutrals and of variables at [¶]-worlds have no
    type-former head. *)
Lemma nfneC_chead G n v T k : nfneC G n v T k -> chead v = 0.
Proof. destruct 1; reflexivity. Qed.

Lemma nfcC_chead G w k v : nfcC G w k v -> canonical w \/ chead v = 0.
Proof.
  destruct 1; try (left; exact Logic.I).
  right. eapply nfneC_chead; eassumption.
Qed.

Lemma nfC_var_chead G x A k v : nfC G (tvar x) A k v -> chead v = 0.
Proof.
  intros H; inversion H; subst; try reflexivity.
  - match goal with R : redTmC _ _ _ _ _, N : nfcC _ _ _ _ |- _ =>
      destruct R as (R & _); apply CTy.reds_whnf_eq in R; [subst | exact Logic.I];
      destruct (nfcC_chead _ _ _ _ N) as [C | C]; [destruct C | exact C] end.
  - eapply nfneC_chead; eassumption.
Qed.

(** [X : 𝕋₀] has no normal form at [𝕋₁] equal to it. *)
Lemma no_nf_X_T1 v : nfL G0 v (tsort (kT 1)) (kT 2) -> tmeq G0 (tvar 0) v (tsort (kT 1)) (kT 2) -> False.
Proof.
  intros H E.
  assert (Ev : tyeq G0 (tvar 0) v (kT 1)) by (apply tyeq_decode; exact E).
  destruct (normalise_c (erestr :: G0) (tvar 0) (tsort (kT 1)) (usort (kT 1)) (hp_here _)
              (ty_wkr _ _ _ _ typ_X_T1)) as [w Nw].
  pose proof (nfC_var_chead _ _ _ _ _ Nw) as C0.
  assert (canon : whnf phc v -> canonical v -> chead v = 0).
  { intros Hw Hc. rewrite <- (chead_invariant _ _ _ _ _ nopc_G0 Ev Hw Hc Nw). exact C0. }
  inversion H; subst; try discriminate;
    try (specialize (canon Logic.I Logic.I); discriminate).
  (* the neutral clause *)
  match goal with N : neL _ _ _ _, T : tyeqk _ _ _ _ |- _ =>
    destruct (proj2 nfL_G0 _ _ _ _ N eq_refl) as [-> ->]; destruct T as [j Hj] end.
  pose proof (inj0_sort _ nopc_G0 _ _ _ Hj) as E'. discriminate.
Qed.

Theorem NormalisationL_false_cumul :
  nctxL G0 /\ ~ haspred G0 /\ mlttS (tvar 0) /\ mlttS (tsort (kT 1)) /\
  nfL G0 (tsort (kT 1)) (tsort (kT 2)) (usort (kT 2)) /\ typ G0 (tvar 0) (tsort (kT 1)) (kT 2) /\
  ~ exists v, nfL G0 v (tsort (kT 1)) (kT 2) /\ tmeq G0 (tvar 0) v (tsort (kT 1)) (kT 2).
Proof.
  repeat split; try exact Logic.I.
  - exact nctxL_G0.
  - exact nopc_G0.
  - exact nf_T1_G0.
  - exact typ_X_T1.
  - intros (v & Hv & E). exact (no_nf_X_T1 v Hv E).
Qed.

Print Assumptions NormalisationL_false.
Print Assumptions NormalisationL_false_cumul.
