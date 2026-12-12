(** * Generation with sort classes, and its analysis at phase 0 (milestone 1).

    [RDNfLGen.gen] relates the canonical type [U] of a term to its type
    [T] by [tsub], whose equality steps are at arbitrary sorts. In a
    typing derivation every conversion is at the recorded sort of the
    element ([ty_conv]), and the recorded sort changes only within its
    class ([ty_liftT], [ty_lowerT], [ty_cumulT] at relevant sorts). So the
    steps can be kept in one class ([tsubc], [gen2], [gen_var2]).

    At a context without [¶], a chain of such steps collapses
    ([tsubc_TS]): [U] and [T] are equal in the class, or both are equal to
    universes [𝕋ᵢ], [𝕋ⱼ] with [i < j]. This uses only transitivity within a
    class ([tyeqk_trans]) and the injectivity of [tsort] ([inj0_sort]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp Presup NRed NLRe
  CNf CNfDet CNfAux RDN0Inj RDExist RDNfLGen.

Inductive tsubc (G : ctx) (c : kind) : tm -> tm -> Prop :=
| tsc_refl U : tsubc G c U U
| tsc_eq U T k : samecls k c -> tyeq G U T k -> tsubc G c U T
| tsc_cum i : tsubc G c (tsort (kT i)) (tsort (kT (S i)))
| tsc_trans U V T : tsubc G c U V -> tsubc G c V T -> tsubc G c U T.

Lemma tsubc_cls G c c' U T : samecls c c' -> tsubc G c U T -> tsubc G c' U T.
Proof.
  intros Hc. induction 1; [apply tsc_refl | eapply tsc_eq; [eapply samecls_trans; eassumption | eassumption]
                          | apply tsc_cum | eapply tsc_trans; eauto].
Qed.

Lemma tsubc_subst G c U T D s : tsubc G c U T -> wsub D s G -> tsubc D c (subst s U) (subst s T).
Proof.
  induction 1; intros Hs; cbn [subst].
  - apply tsc_refl.
  - eapply tsc_eq; [eassumption | eapply sub_tyeq; eassumption].
  - apply tsc_cum.
  - eapply tsc_trans; eauto.
Qed.

Lemma tsubc_ren G c U T D r : tsubc G c U T -> wren D r G -> tsubc D c (ren r U) (ren r T).
Proof. intros H W. rewrite !ren_as_subst. exact (tsubc_subst _ _ _ _ _ _ H (wsub_ren _ _ _ W)). Qed.

Lemma tsubc_ren_id G c U T D : tsubc G c U T -> wren D (fun n => n) G -> tsubc D c U T.
Proof. intros H W. pose proof (tsubc_ren _ _ _ _ _ _ H W) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma tsubc_flat_out G c U T : tsubc (elock Mflat :: G) c U T -> tsubc G c U T.
Proof.
  induction 1; [apply tsc_refl | eapply tsc_eq; [eassumption | eapply tyeq_flat_out; eassumption]
               | apply tsc_cum | eapply tsc_trans; eauto].
Qed.

Lemma samecls_TT i j : samecls (kT i) (kT j).
Proof. exact Logic.I. Qed.

Theorem gen_var2 : forall G t T k, typ G t T k -> forall n, t = tvar n ->
  exists U kU, lookup G n U kU /\ samecls kU k /\ tsubc G k U T.
Proof.
  induction 1; intros m Em; try discriminate.
  - injection Em as ->. eexists _, _. split; [eassumption | split; [apply samecls_refl | apply tsc_refl]].
  - destruct (IHtyp m Em) as (U & kU & L & C & S'). exists U, kU. split; [exact L | split; [exact C |]].
    eapply tsc_trans; [exact S' | eapply tsc_eq; [apply samecls_refl | eassumption]].
  - destruct t; cbn in Em; try discriminate. injection Em as <-.
    destruct (IHtyp n eq_refl) as (U & kU & L & C & S').
    exists (wk U), kU. split; [apply look_there; exact L | split; [exact C |]].
    eapply tsubc_ren; [exact S' | apply wren_wk1, wf_var; [exact (typ_wf _ _ _ _ H) | assumption]].
  - subst t. destruct (IHtyp m eq_refl) as (U & kU & L & C & S').
    exists U, kU. split; [apply look_restr; exact L | split; [exact C |]].
    eapply tsubc_ren_id; [exact S' | apply wren_wkr, typ_wf with (t := tvar m) (A := A) (k := k); assumption].
  - subst t. destruct (IHtyp m eq_refl) as (U & kU & L & C & S').
    exists U, kU. split; [apply lookup_restr_inv; exact L | split; [exact C |]].
    eapply tsubc_ren_id; [exact S' | apply wren_discharge; [exact (wf_inv_restr _ (typ_wf _ _ _ _ H0)) | exact H]].
  - destruct (IHtyp m Em) as (U & kU & L & C & S'). exists U, kU. split; [exact L | split].
    + eapply samecls_trans; [exact C | apply samecls_TT].
    + eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S') | apply tsc_cum].
  - destruct (IHtyp m Em) as (U & kU & L & C & S'). exists U, kU. split; [exact L | split].
    + eapply samecls_trans; [exact C | apply samecls_TT].
    + exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S').
  - destruct (IHtyp m Em) as (U & kU & L & C & S'). exists U, kU. split; [exact L | split].
    + eapply samecls_trans; [exact C | apply samecls_TT].
    + exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S').
  - destruct (subst_var_inv _ _ _ Em) as ([|n] & -> & E); cbn in E.
    + subst a. destruct (IHtyp2 m eq_refl) as (U & kU & L & C & S').
      destruct (IHtyp1 0 eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst.
      exists U, kU. split; [exact L | split; [eapply samecls_trans; eassumption |]].
      eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ C' S') |].
      pose proof (tsubc_subst _ _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A) (tvar m)) in T'. rewrite inst1_wk in T'. exact T'.
    + injection E as ->. destruct (IHtyp1 (S m) eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst.
      eexists _, _. split; [eassumption | split; [exact C' |]].
      pose proof (tsubc_subst _ _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A0) a) in T'. rewrite inst1_wk in T'. exact T'.
  - pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ H0)) as Hw.
    assert (Ws : wsub G (scons a tvar) (ecrisp A k :: G)).
    { apply wsub_cscons; [exact (wsub_id _ Hw) | rewrite subst_id; exact H0]. }
    destruct (subst_var_inv _ _ _ Em) as ([|n] & -> & E); cbn in E.
    + subst a. destruct (IHtyp2 m eq_refl) as (U & kU & L & C & S').
      destruct (IHtyp1 0 eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst. inversion L; subst.
      exists U, kU. split; [apply clookup_lookup; assumption | split; [eapply samecls_trans; eassumption |]].
      eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ C' (tsubc_flat_out _ _ _ _ S')) |].
      pose proof (tsubc_subst _ _ _ _ _ _ S'' Ws) as T'.
      fold (inst1 (wk A) (tvar m)) in T'. rewrite inst1_wk in T'. exact T'.
    + injection E as ->. destruct (IHtyp1 (S m) eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst.
      eexists _, _. split; [eassumption | split; [exact C' |]].
      pose proof (tsubc_subst _ _ _ _ _ _ S'' Ws) as T'.
      fold (inst1 (wk A0) a) in T'. rewrite inst1_wk in T'. exact T'.
Qed.

Theorem gen2 : forall G t T k, typ G t T k -> mhead t ->
  exists U kU, CT G t U kU /\ samecls kU k /\ tsubc G k U T.
Proof.
  induction 1; intros Hm; cbn in Hm; try contradiction;
    try solve [ eexists _, _; split;
                [ cbn [CT]; repeat match goal with |- exists _, _ => eexists end;
                  repeat split; first [reflexivity | eassumption]
                | split; [apply samecls_refl | apply tsc_refl] ] ].
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S'). exists U, kU. split; [exact C | split; [exact Hc |]].
    eapply tsc_trans; [exact S' | eapply tsc_eq; [apply samecls_refl | eassumption]].
  - destruct (mhead_subst (fun n => tvar (S n)) t ltac:(rewrite <- ren_as_subst; exact Hm)) as [[n ->] | Hm'];
      [contradiction |].
    destruct (IHtyp Hm') as (U & kU & C & Hc & S').
    assert (W : wren (evar B k' :: G) S G) by (apply wren_wk1, wf_var; [exact (typ_wf _ _ _ _ H) | assumption]).
    exists (wk U), kU. split; [| split; [exact Hc | exact (tsubc_ren _ _ _ _ _ _ S' W)]].
    unfold wk. rewrite !ren_as_subst. exact (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)).
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S').
    assert (W : wren (erestr :: G) (fun n => n) G) by (apply wren_wkr, (typ_wf _ _ _ _ H)).
    exists U, kU. split; [| split; [exact Hc | exact (tsubc_ren_id _ _ _ _ _ S' W)]].
    pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C'. rewrite !subst_tvar_id in C'. exact C'.
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S').
    assert (W : wren G (fun n => n) (erestr :: G)) by (apply wren_discharge; [exact (wf_inv_restr _ (typ_wf _ _ _ _ H0)) | exact H]).
    exists U, kU. split; [| split; [exact Hc | exact (tsubc_ren_id _ _ _ _ _ S' W)]].
    pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C'. rewrite !subst_tvar_id in C'. exact C'.
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S'). exists U, kU. split; [exact C | split].
    + eapply samecls_trans; [exact Hc | apply samecls_TT].
    + eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S') | apply tsc_cum].
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S'). exists U, kU. split; [exact C | split].
    + eapply samecls_trans; [exact Hc | apply samecls_TT].
    + exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S').
  - destruct (IHtyp Hm) as (U & kU & C & Hc & S'). exists U, kU. split; [exact C | split].
    + eapply samecls_trans; [exact Hc | apply samecls_TT].
    + exact (tsubc_cls _ _ _ _ _ (samecls_TT _ _) S').
  - destruct (mhead_subst _ _ Hm) as [[n ->] | Hm'].
    + destruct n as [|n]; cbn in Hm; [| contradiction].
      destruct (IHtyp2 Hm) as (U & kU & C & Hc & S').
      destruct (gen_var2 _ _ _ _ H 0 eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst.
      exists U, kU. split; [exact C | split; [eapply samecls_trans; eassumption |]].
      eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ C' S') |].
      pose proof (tsubc_subst _ _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A) a) in T'. rewrite inst1_wk in T'. exact T'.
    + destruct (IHtyp1 Hm') as (U & kU & C & Hc & S').
      exists (inst1 U a), kU. split; [| split; [exact Hc |]].
      * exact (CT_subst _ _ _ _ _ _ C (wsub_inst1 _ _ _ _ H0)).
      * exact (tsubc_subst _ _ _ _ _ _ S' (wsub_inst1 _ _ _ _ H0)).
  - pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ H0)) as Hw.
    assert (Ws : wsub G (scons a tvar) (ecrisp A k :: G)).
    { apply wsub_cscons; [exact (wsub_id _ Hw) | rewrite subst_id; exact H0]. }
    destruct (mhead_subst _ _ Hm) as [[n ->] | Hm'].
    + destruct n as [|n]; cbn in Hm; [| contradiction].
      destruct (IHtyp2 Hm) as (U & kU & C & Hc & S').
      destruct (gen_var2 _ _ _ _ H 0 eq_refl) as (U' & kU' & L' & C' & S'').
      inversion L'; subst.
      assert (W : wren G (fun n => n) (elock Mflat :: G)) by (apply wren_flat_out, Hw).
      exists U, kU. split; [| split; [eapply samecls_trans; eassumption |]].
      * pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C1. rewrite !subst_tvar_id in C1. exact C1.
      * eapply tsc_trans; [exact (tsubc_cls _ _ _ _ _ C' (tsubc_flat_out _ _ _ _ S')) |].
        pose proof (tsubc_subst _ _ _ _ _ _ S'' Ws) as T'.
        fold (inst1 (wk A) a) in T'. rewrite inst1_wk in T'. exact T'.
    + destruct (IHtyp1 Hm') as (U & kU & C & Hc & S').
      exists (inst1 U a), kU. split; [| split; [exact Hc |]].
      * exact (CT_subst _ _ _ _ _ _ C Ws).
      * exact (tsubc_subst _ _ _ _ _ _ S' Ws).
Qed.

(** ** Analysis at phase 0 *)

Definition equC (G : ctx) (c : kind) (A B : tm) : Prop := A = B \/ tyeqk G A B c.

Definition TS (G : ctx) (c : kind) (U T : tm) : Prop :=
  equC G c U T \/
  exists i j, i < j /\ equC G c U (tsort (kT i)) /\ equC G c (tsort (kT j)) T.

Lemma equC_trans G c A B C : equC G c A B -> equC G c B C -> equC G c A C.
Proof.
  intros [-> | E1] [-> | E2]; [left; reflexivity | right; exact E2 | right; exact E1 |].
  right. eapply tyeqk_trans; eassumption.
Qed.

Lemma equC_sym G c A B : equC G c A B -> equC G c B A.
Proof. intros [-> | E]; [left; reflexivity | right; apply tyeqk_sym, E]. Qed.

Lemma equC_sort G c i j : ~ haspred G -> equC G c (tsort (kT i)) (tsort (kT j)) -> i = j.
Proof.
  intros Hn [E | [m E]]; [injection E; auto |].
  pose proof (inj0_sort _ Hn _ _ _ E) as E'. injection E'; auto.
Qed.

Theorem tsubc_TS G c U T : ~ haspred G -> tsubc G c U T -> TS G c U T.
Proof.
  intros Hn. induction 1.
  - left; left; reflexivity.
  - left; right. eapply tyeqk_of; [apply samecls_sym; eassumption | eassumption].
  - right. exists i, (S i). split; [lia | split; left; reflexivity].
  - destruct IHtsubc1 as [E1 | (i & j & Hij & E1 & E1')]; destruct IHtsubc2 as [E2 | (i' & j' & Hij' & E2 & E2')].
    + left. eapply equC_trans; eassumption.
    + right. exists i', j'. split; [exact Hij' | split; [eapply equC_trans; eassumption | exact E2']].
    + right. exists i, j. split; [exact Hij | split; [exact E1 | eapply equC_trans; eassumption]].
    + pose proof (equC_sort _ _ _ _ Hn (equC_trans _ _ _ _ _ E1' E2)) as ->.
      right. exists i, j'. split; [lia | split; assumption].
Qed.

(** A canonical type other than a universe is below only types equal to it. *)
Lemma TS_noU G c U T : ~ haspred G -> whnf phc U -> canonical U -> chead U <> 1 ->
  TS G c U T -> equC G c U T.
Proof.
  intros Hn Hw Hc H1 [E | (i & j & _ & E & _)]; [exact E |].
  exfalso. destruct E as [E | [m E]].
  - subst U. apply H1. reflexivity.
  - apply H1. rewrite (noconf0 _ _ _ _ Hn E Hw Hc Logic.I Logic.I). reflexivity.
Qed.

Print Assumptions gen2.
Print Assumptions tsubc_TS.
