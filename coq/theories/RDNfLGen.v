(** * Generation (typing inversion) for the term formers of the MLTT fragment.

    A fundamental lemma for MLTT terms cannot go by induction on their
    typing derivations: those are declarative, with substitution,
    weakening, discharge and conversion as primitive rules, and their
    premises mention arbitrary SepTT types and terms, not only in
    equality premises. For example [ty_subst] may substitute a non-MLTT
    term [a] into a term [t] that does not use it, [ty_conv] may pass
    through a non-MLTT type (such as the [coe] code [T2 ≡ 𝟏] of
    [RDN0Obstr.v]), and the type families of [ty_pair], [ty_app] or
    [ty_inl] (the other summand) are not recorded in the term and may be
    non-MLTT. So such a lemma has to go by induction on the *term*, with
    inversion of its typing. This file provides that inversion, for all
    formers of [mlttS] at once:

    [gen]: a typing [Γ ⊢ t : T] of a term with an MLTT head gives the
    premises of the head's own rule ([CT]), in [Γ], at a type [U] below
    [T] up to conversion and cumulativity of universes ([tsub]).
    [gen_var]: likewise for variables, through [lookup].

    The structural rules are absorbed by the stability of [CT] and [tsub]
    under well-typed substitutions ([CT_subst], [tsub_subst]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp Presup RDExist.

(** ** Conversion and cumulativity *)

Inductive tsub (G : ctx) : tm -> tm -> Prop :=
| tsub_refl U : tsub G U U
| tsub_eq U T k : tyeq G U T k -> tsub G U T
| tsub_cum i : tsub G (tsort (kT i)) (tsort (kT (S i)))
| tsub_trans U V T : tsub G U V -> tsub G V T -> tsub G U T.

Lemma tsub_subst G U T D s : tsub G U T -> wsub D s G -> tsub D (subst s U) (subst s T).
Proof.
  induction 1; intros Hs; cbn [subst].
  - apply tsub_refl.
  - eapply tsub_eq. eapply sub_tyeq; eassumption.
  - apply tsub_cum.
  - eapply tsub_trans; eauto.
Qed.

Lemma tsub_ren G U T D r : tsub G U T -> wren D r G -> tsub D (ren r U) (ren r T).
Proof. intros H W. rewrite !ren_as_subst. exact (tsub_subst _ _ _ _ _ H (wsub_ren _ _ _ W)). Qed.

Lemma tsub_ren_id G U T D : tsub G U T -> wren D (fun n => n) G -> tsub D U T.
Proof. intros H W. pose proof (tsub_ren _ _ _ _ _ H W) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma tsub_flat_out G U T : tsub (elock Mflat :: G) U T -> tsub G U T.
Proof.
  induction 1.
  - apply tsub_refl.
  - eapply tsub_eq. eapply tyeq_flat_out; eassumption.
  - apply tsub_cum.
  - eapply tsub_trans; eauto.
Qed.

(** ** Well-typed substitutions under binders, from well-formedness *)

Lemma SubCtx_all G : wf G -> SubCtx G.
Proof.
  induction 1; cbn; repeat split; auto; intros D s Hs; eapply sub_isty; eassumption.
Qed.

Lemma wsub_upw A k G D s : wf (evar A k :: G) -> wsub D s G ->
  wsub (evar (subst s A) k :: D) (ups s) (evar A k :: G).
Proof. intros Hw Hs. apply wsub_up; [exact (SubCtx_all _ Hw) | exact Hs | reflexivity]. Qed.

Lemma wsub_Jctxw G A k D s : wf (Jctx G A k) -> wsub D s G ->
  wsub (Jctx D (subst s A) k) (ups_n 3 s) (Jctx G A k).
Proof. intros Hw Hs. apply wsub_Jctx; [exact (SubCtx_all _ Hw) | exact Hs]. Qed.

Lemma wsub_cstw G A k D s : wf (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) -> wsub D s G ->
  wsub (erestr :: elock Msharp :: evar (wk (subst s A)) k :: evar (subst s A) k :: D) (ups (ups s))
       (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G).
Proof.
  intros Hw Hs. apply wsub_restr, wsub_lock.
  pose proof (wf_inv_lock _ _ (wf_inv_restr _ Hw)) as H2.
  pose proof (proj1 (wf_inv_var _ _ _ H2)) as H3.
  rewrite <- subst_wk. apply wsub_upw; [exact H2 | apply wsub_upw; [exact H3 | exact Hs]].
Qed.

(** ** The premises of the rule of each MLTT former *)

Definition mhead (t : tm) : Prop :=
  match t with
  | tsort _ | tpi _ _ _ _ | tlam _ _ _ | tapp _ _ _ | tunit | tstar | tempty | texfalso _ _ _
  | tid _ _ _ _ | trefl _ _ | tJ _ _ _ _ _ _ _ _ | tunitT | tstarT | tsig _ _ _ _ | tpair _ _ _ _
  | tfst _ _ _ | tsnd _ _ _ | tsum _ _ _ | tinl _ _ | tinr _ _ | tcase _ _ _ _ _ _ _ _
  | tclosed _ _ | tcbox _ | tletbox _ _ _ _ _ _ => True
  | _ => False
  end.

Lemma mltt_mhead t : mlttS t -> (exists n, t = tvar n) \/ mhead t.
Proof. destruct t; cbn; try tauto; left; eexists; reflexivity. Qed.

(** The constancy premise of [letbox]. *)
Definition cst_lb (G : ctx) (A B b : tm) (k kC : kind) : Prop :=
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC.

Definition CT (G : ctx) (t U : tm) (kU : kind) : Prop :=
  match t with
  | tsort k0 => U = tsort (usort k0) /\ kU = usort (usort k0) /\ wf G
  | tpi kA kB A B => U = tsort (kpi kA kB) /\ kU = usort (kpi kA kB) /\
      typ G A (tsort kA) (usort kA) /\ typ (evar A kA :: G) B (tsort kB) (usort kB)
  | tlam kB X b => exists kA B, U = tpi kA kB X B /\ kU = kpi kA kB /\ isty G X kA /\
      typ (evar X kA :: G) b B kB
  | tapp kB f a => exists A B kA, U = inst1 B a /\ kU = kB /\
      typ G f (tpi kA kB A B) (kpi kA kB) /\ typ G a A kA /\ isty (evar A kA :: G) B kB
  | tunit => U = tsort kP /\ kU = usort kP /\ wf G
  | tempty => U = tsort kP /\ kU = usort kP /\ wf G
  | tstar => U = tunit /\ kU = kP /\ wf G
  | texfalso k B a => U = B /\ kU = k /\ typ G a tempty kP /\ isty G B k
  | tid k A a b => U = tsort (kT (lvl k)) /\ kU = usort (kT (lvl k)) /\
      typ G A (tsort k) (usort k) /\ typ G a A k /\ typ G b A k
  | trefl k a => exists A, U = tid k A a a /\ kU = kT (lvl k) /\ isty G A k /\ typ G a A k
  | tJ kA kB A B d a b e => U = inst3 B a b e /\ kU = kB /\ isty G A kA /\ isty (Jctx G A kA) B kB /\
      typ (evar A kA :: G) d (reflinst kA B) kB /\ typ G a A kA /\ typ G b A kA /\
      typ G e (tid kA A a b) (kT (lvl kA))
  | tunitT => U = tsort (kT 0) /\ kU = usort (kT 0) /\ wf G
  | tstarT => U = tunitT /\ kU = kT 0 /\ wf G
  | tsig kA kB A B => U = tsort (ksig kA kB) /\ kU = usort (ksig kA kB) /\
      typ G A (tsort kA) (usort kA) /\ typ (evar A kA :: G) B (tsort kB) (usort kB)
  | tpair kA kB a b => exists A B, U = tsig kA kB A B /\ kU = ksig kA kB /\ isty G A kA /\
      isty (evar A kA :: G) B kB /\ typ G a A kA /\ typ G b (inst1 B a) kB
  | tfst kA kB p => exists A B, U = A /\ kU = kA /\ typ G p (tsig kA kB A B) (ksig kA kB) /\
      isty G A kA /\ isty (evar A kA :: G) B kB
  | tsnd kA kB p => exists A B, U = inst1 B (tfst kA kB p) /\ kU = kB /\
      typ G p (tsig kA kB A B) (ksig kA kB) /\ isty G A kA /\ isty (evar A kA :: G) B kB
  | tsum k A B => U = tsort k /\ kU = usort k /\ sumsort k /\ typ G A (tsort k) (usort k) /\
      typ G B (tsort k) (usort k)
  | tinl k a => exists A B, U = tsum k A B /\ kU = k /\ sumsort k /\ isty G B k /\ typ G a A k
  | tinr k b => exists A B, U = tsum k A B /\ kU = k /\ sumsort k /\ isty G A k /\ typ G b B k
  | tcase k kC A B C l r s => U = inst1 C s /\ kU = kC /\ sumsort k /\ isty G A k /\ isty G B k /\
      isty (evar (tsum k A B) k :: G) C kC /\ typ (evar A k :: G) l (subst (sinlI k) C) kC /\
      typ (evar B k :: G) r (subst (sinrI k) C) kC /\ typ G s (tsum k A B) k
  | tclosed k A => U = tsort kP /\ kU = usort kP /\ typ G A (tsort k) (usort k)
  | tcbox a => exists k A, U = tclosed k A /\ kU = kP /\ typ G a A k
  | tletbox k kC A B a b => U = inst1 B a /\ kU = kC /\ isty G A k /\ typ G a (tclosed k A) kP /\
      isty (evar (tclosed k A) kP :: G) B kC /\ typ (evar A k :: G) b (boxinst B) kC /\ cst_lb G A B b k kC
  | _ => False
  end.

(** ** Stability under substitution *)

Ltac sub_rw_in H :=
  rewrite ?subst_inst1, ?subst_inst3, ?subst_reflinst, ?subst_boxinst, ?subst_sinl, ?subst_sinr,
    ?subst_wk, ?subst_uprS in H; cbn [subst] in H.

Ltac ws Hs :=
  first
    [ exact Hs
    | apply wsub_upw; [solve [eauto using typ_wf, isty_wf, tmeq_wf] | ws Hs]
    | apply wsub_Jctxw; [solve [eauto using typ_wf, isty_wf, tmeq_wf] | exact Hs] ].

(** One premise, from a hypothesis, at the substitution or its lifts. *)
Ltac sub_try Hs :=
  match goal with
  | H : typ _ _ _ _ |- typ _ _ _ _ =>
      first [ exact (sub_typ _ _ _ _ _ _ H Hs)
            | exact (sub_typ _ _ _ _ _ _ H (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ H) Hs))
            | let HH := fresh in pose proof (sub_typ _ _ _ _ _ _ H Hs) as HH; sub_rw_in HH; exact HH
            | let HH := fresh in
              pose proof (sub_typ _ _ _ _ _ _ H (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ H) Hs)) as HH;
              sub_rw_in HH; exact HH ]
  | H : isty _ _ _ |- isty _ _ _ =>
      first [ exact (sub_isty _ _ _ _ _ H Hs)
            | exact (sub_isty _ _ _ _ _ H (wsub_upw _ _ _ _ _ (isty_wf _ _ _ H) Hs))
            | exact (sub_isty _ _ _ _ _ H (wsub_Jctxw _ _ _ _ _ (isty_wf _ _ _ H) Hs)) ]
  | H : cst_lb _ _ _ _ _ _ |- cst_lb _ _ _ _ _ _ =>
      unfold cst_lb in *;
      let HH := fresh in
      pose proof (sub_tmeq _ _ _ _ _ _ _ H (wsub_cstw _ _ _ _ _ (tmeq_wf _ _ _ _ _ H) Hs)) as HH;
      rewrite !subst_wk, subst_uprS, subst_boxinst in HH; exact HH
  end.

Lemma CT_subst G t U kU D s : CT G t U kU -> wsub D s G -> CT D (subst s t) (subst s U) kU.
Proof.
  intros H Hs. destruct t; cbn [CT subst] in H |- *; try contradiction;
    repeat match goal with
           | H : exists _, _ |- _ => destruct H
           | H : _ /\ _ |- _ => destruct H
           end; subst U kU; cbn [subst];
    repeat match goal with |- exists _, _ => eexists end;
    repeat split;
    try solve [ reflexivity | assumption | exact (proj1 Hs) | sub_try Hs
              | rewrite subst_inst1; reflexivity | apply subst_inst3 ].
Qed.

(** ** Variables *)

Lemma subst_var_inv s t n : subst s t = tvar n -> exists m, t = tvar m /\ s m = tvar n.
Proof. destruct t; cbn; intros H; try discriminate. eexists; split; [reflexivity | exact H]. Qed.

Theorem gen_var : forall G t T k, typ G t T k -> forall n, t = tvar n ->
  exists U kU, lookup G n U kU /\ tsub G U T.
Proof.
  induction 1; intros m Em; try discriminate.
  - injection Em as ->. eexists _, _. split; [eassumption | apply tsub_refl].
  - destruct (IHtyp m Em) as (U & kU & L & S'). exists U, kU. split; [exact L |].
    eapply tsub_trans; [exact S' | eapply tsub_eq; eassumption].
  - destruct t; cbn in Em; try discriminate. injection Em as <-.
    destruct (IHtyp n eq_refl) as (U & kU & L & S').
    exists (wk U), kU. split; [apply look_there; exact L |].
    eapply tsub_ren; [exact S' | apply wren_wk1, wf_var; [exact (typ_wf _ _ _ _ H) | assumption]].
  - subst t. destruct (IHtyp m eq_refl) as (U & kU & L & S').
    exists U, kU. split; [apply look_restr; exact L |].
    eapply tsub_ren_id; [exact S' | apply wren_wkr, typ_wf with (t := tvar m) (A := A) (k := k); assumption].
  - subst t. destruct (IHtyp m eq_refl) as (U & kU & L & S').
    exists U, kU. split; [apply lookup_restr_inv; exact L |].
    eapply tsub_ren_id; [exact S' | apply wren_discharge; [exact (wf_inv_restr _ (typ_wf _ _ _ _ H0)) | exact H]].
  - destruct (IHtyp m Em) as (U & kU & L & S'). exists U, kU. split; [exact L |].
    eapply tsub_trans; [exact S' | apply tsub_cum].
  - exact (IHtyp m Em).
  - exact (IHtyp m Em).
  - (* substitution *)
    destruct (subst_var_inv _ _ _ Em) as ([|n] & -> & E); cbn in E.
    + subst a. destruct (IHtyp2 m eq_refl) as (U & kU & L & S').
      destruct (IHtyp1 0 eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst.
      exists U, kU. split; [exact L |]. eapply tsub_trans; [exact S' |].
      pose proof (tsub_subst _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A) (tvar m)) in T'. rewrite inst1_wk in T'. exact T'.
    + injection E as ->. destruct (IHtyp1 (S m) eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst.
      eexists _, _. split; [eassumption |].
      pose proof (tsub_subst _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A0) a) in T'. rewrite inst1_wk in T'. exact T'.
  - (* crisp substitution *)
    pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ H0)) as Hw.
    assert (Ws : wsub G (scons a tvar) (ecrisp A k :: G)).
    { apply wsub_cscons; [exact (wsub_id _ Hw) | rewrite subst_id; exact H0]. }
    destruct (subst_var_inv _ _ _ Em) as ([|n] & -> & E); cbn in E.
    + subst a. destruct (IHtyp2 m eq_refl) as (U & kU & L & S').
      destruct (IHtyp1 0 eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst. inversion L; subst.
      exists U, kU. split; [apply clookup_lookup; assumption |].
      eapply tsub_trans; [exact (tsub_flat_out _ _ _ S') |].
      pose proof (tsub_subst _ _ _ _ _ S'' Ws) as T'.
      fold (inst1 (wk A) (tvar m)) in T'. rewrite inst1_wk in T'. exact T'.
    + injection E as ->. destruct (IHtyp1 (S m) eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst.
      eexists _, _. split; [eassumption |].
      pose proof (tsub_subst _ _ _ _ _ S'' Ws) as T'.
      fold (inst1 (wk A0) a) in T'. rewrite inst1_wk in T'. exact T'.
Qed.

(** ** Formers *)

Lemma mhead_subst s t : mhead (subst s t) -> (exists n, t = tvar n) \/ mhead t.
Proof. destruct t; cbn; auto. intros _; left; eexists; reflexivity. Qed.

Lemma subst_tvar_id t : subst (fun n => tvar ((fun m => m) n)) t = t.
Proof. apply subst_var_id. reflexivity. Qed.

Theorem gen : forall G t T k, typ G t T k -> mhead t -> exists U kU, CT G t U kU /\ tsub G U T.
Proof.
  induction 1; intros Hm; cbn in Hm; try contradiction;
    try solve [ eexists _, _; split;
                [ cbn [CT]; repeat match goal with |- exists _, _ => eexists end;
                  repeat split; first [reflexivity | eassumption]
                | apply tsub_refl ] ].
  - (* conversion *)
    destruct (IHtyp Hm) as (U & kU & C & S'). exists U, kU. split; [exact C |].
    eapply tsub_trans; [exact S' | eapply tsub_eq; eassumption].
  - (* weakening *)
    destruct (mhead_subst (fun n => tvar (S n)) t ltac:(rewrite <- ren_as_subst; exact Hm)) as [[n ->] | Hm'];
      [contradiction |].
    destruct (IHtyp Hm') as (U & kU & C & S').
    assert (W : wren (evar B k' :: G) S G) by (apply wren_wk1, wf_var; [exact (typ_wf _ _ _ _ H) | assumption]).
    exists (wk U), kU. split.
    + unfold wk. rewrite !ren_as_subst. exact (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)).
    + exact (tsub_ren _ _ _ _ _ S' W).
  - destruct (IHtyp Hm) as (U & kU & C & S').
    assert (W : wren (erestr :: G) (fun n => n) G) by (apply wren_wkr, (typ_wf _ _ _ _ H)).
    exists U, kU. split; [| exact (tsub_ren_id _ _ _ _ S' W)].
    pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C'. rewrite !subst_tvar_id in C'. exact C'.
  - destruct (IHtyp Hm) as (U & kU & C & S').
    assert (W : wren G (fun n => n) (erestr :: G)) by (apply wren_discharge; [exact (wf_inv_restr _ (typ_wf _ _ _ _ H0)) | exact H]).
    exists U, kU. split; [| exact (tsub_ren_id _ _ _ _ S' W)].
    pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C'. rewrite !subst_tvar_id in C'. exact C'.
  - (* cumulativity *)
    destruct (IHtyp Hm) as (U & kU & C & S'). exists U, kU. split; [exact C |].
    eapply tsub_trans; [exact S' | apply tsub_cum].
  - exact (IHtyp Hm).
  - exact (IHtyp Hm).
  - (* substitution *)
    destruct (mhead_subst _ _ Hm) as [[n ->] | Hm'].
    + destruct n as [|n]; cbn in Hm; [| contradiction].
      destruct (IHtyp2 Hm) as (U & kU & C & S').
      destruct (gen_var _ _ _ _ H 0 eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst.
      exists U, kU. split; [exact C |]. eapply tsub_trans; [exact S' |].
      pose proof (tsub_subst _ _ _ _ _ S'' (wsub_inst1 _ _ _ _ H0)) as T'.
      fold (inst1 (wk A) a) in T'. rewrite inst1_wk in T'. exact T'.
    + destruct (IHtyp1 Hm') as (U & kU & C & S').
      exists (inst1 U a), kU. split.
      * exact (CT_subst _ _ _ _ _ _ C (wsub_inst1 _ _ _ _ H0)).
      * exact (tsub_subst _ _ _ _ _ S' (wsub_inst1 _ _ _ _ H0)).
  - (* crisp substitution *)
    pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ H0)) as Hw.
    assert (Ws : wsub G (scons a tvar) (ecrisp A k :: G)).
    { apply wsub_cscons; [exact (wsub_id _ Hw) | rewrite subst_id; exact H0]. }
    destruct (mhead_subst _ _ Hm) as [[n ->] | Hm'].
    + destruct n as [|n]; cbn in Hm; [| contradiction].
      destruct (IHtyp2 Hm) as (U & kU & C & S').
      destruct (gen_var _ _ _ _ H 0 eq_refl) as (U' & kU' & L' & S'').
      inversion L'; subst.
      assert (W : wren G (fun n => n) (elock Mflat :: G)) by (apply wren_flat_out, Hw).
      exists U, kU. split.
      * pose proof (CT_subst _ _ _ _ _ _ C (wsub_ren _ _ _ W)) as C'. rewrite !subst_tvar_id in C'. exact C'.
      * eapply tsub_trans; [exact (tsub_flat_out _ _ _ S') |].
        pose proof (tsub_subst _ _ _ _ _ S'' Ws) as T'.
        fold (inst1 (wk A) a) in T'. rewrite inst1_wk in T'. exact T'.
    + destruct (IHtyp1 Hm') as (U & kU & C & S').
      exists (inst1 U a), kU. split.
      * exact (CT_subst _ _ _ _ _ _ C Ws).
      * exact (tsub_subst _ _ _ _ _ S' Ws).
Qed.

Print Assumptions gen.
