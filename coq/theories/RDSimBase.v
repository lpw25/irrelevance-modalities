(** * Strand B2, preliminaries: phase-0 normal forms seen from a [¶]-world.

    The [¶]-inversion of normal forms ([RDSim.v]) compares two η-long
    phase-0 normal forms ([RDNfLx.nfLx]) through layer C. The comparison
    is made in a [¶]-world [Δ] into which the two (¶-free) contexts of the
    normal forms embed by identity conversion renamings ([cv]): under
    binders the two contexts need not be equal at phase 0, only under
    [¶], because the inferred types of two equal neutrals are only equal
    under [¶] (motives may differ in propositions in type positions).

    This file provides:
    - [cv Δ Γ]: [Γ] embeds into [Δ] by the identity, up to conversion;
    - normal contexts [nctxS] and normal types [nTy], and the fact that
      neutrals infer normal types ([neLx_nTy]);
    - normal types are weak-head normal at the shape phase ([nTy_whnf]);
    - the domain annotation of a normal [λ] is its domain at phase 0
      ([lam_ann]), by generation and code normal forms at [Γ, ¶];
    - a head function [hd] and the fact that the layer-C normal form of a
      phase-0 normal form at a relevant normal type has the same head
      ([hd_nfC]), with the inversion lemmas that read off its components. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NEInv Presup
  CTy CNf CNfAux CNfDet CNfRen CNfSound CNfSoundMain CComplete Decide RDN0Inj
  RDNfLx RDNfLNoconf RDNfLGen RDNfLRen.

(** ** Identity conversion renamings *)

Definition cv (D G : ctx) : Prop := wrenc D (fun n => n) G.

Lemma wrenc_ext_r D r r' G : (forall n, r n = r' n) -> wrenc D r G -> wrenc D r' G.
Proof.
  intros Hr (Hw & Hl & Hp & Hc). repeat split; [exact Hw | | exact Hp |].
  - intros n A k L. destruct (Hl _ _ _ L) as (A' & L' & E). exists A'.
    rewrite <- Hr, <- (ren_ext A r r' Hr). split; assumption.
  - intros n A k L. destruct (Hc _ _ _ L) as (A' & L' & E). exists A'.
    rewrite <- Hr, <- (ren_ext A r r' Hr). split; assumption.
Qed.

Lemma cv_typ D G t A k : cv D G -> typ G t A k -> typ D t A k.
Proof. intros c H. pose proof (renc_typ _ _ _ _ _ _ H c) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma cv_isty D G A k : cv D G -> isty G A k -> isty D A k.
Proof. intros c H. pose proof (renc_isty _ _ _ _ _ H c) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma cv_tyeq D G A B k : cv D G -> tyeq G A B k -> tyeq D A B k.
Proof. intros c H. pose proof (renc_tyeq _ _ _ _ _ _ H c) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma cv_tmeq D G a b A k : cv D G -> tmeq G a b A k -> tmeq D a b A k.
Proof. intros c H. pose proof (renc_tmeq _ _ _ _ _ _ _ H c) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma cv_tyeqk D G A B k : cv D G -> tyeqk G A B k -> tyeqk D A B k.
Proof. intros c [j E]. exists j. exact (cv_tyeq _ _ _ _ _ c E). Qed.

Lemma cv_ext D G A A' k : cv D G -> isty D A' k -> tyeq D A' A k -> cv (evar A' k :: D) (evar A k :: G).
Proof.
  intros c HA E. apply (wrenc_ext_r _ (upr (fun n => n))); [intros n; apply (upr_n_id 1) |].
  apply wrenc_ext; [exact c | exact HA | rewrite ren_id; exact E].
Qed.

Lemma cv_lookup D G x T k : cv D G -> lookup G x T k -> exists T', lookup D x T' k /\ tyeq D T' T k.
Proof. intros (_ & Hl & _) L. destruct (Hl _ _ _ L) as (T' & L' & E). rewrite ren_id in E. exists T'. auto. Qed.

Lemma cv_wf D G : cv D G -> wf D.
Proof. intros c. exact (proj1 c). Qed.

(** The initial world: [Γ, ¶]. *)
Lemma cv_restr G : wf G -> cv (erestr :: G) G.
Proof. intros Hw. apply wren_wrenc. apply wren_wkr, Hw. Qed.

(** ** Type equality at [¶]-worlds can be lowered within a class *)

Lemma tyeq_lower_c D A B k k' : haspred D -> samecls k k' -> isty D A k -> isty D B k ->
  tyeq D A B k' -> tyeq D A B k.
Proof.
  intros Hp Hs HA HB E. destruct (shape_c _ _ _ Hp HA) as [v NA].
  destruct (shape_c _ _ _ Hp (tyeq_isty_l _ _ _ _ E)) as [v' NA'].
  pose proof (nfT_det _ _ _ _ _ _ NA NA' Hs) as <-.
  pose proof (proj1 (tyeq_iff_nfT_c _ _ _ _ _ Hp NA' (tyeq_isty_r _ _ _ _ E)) E) as NB'.
  destruct (shape_c _ _ _ Hp HB) as [u NB].
  pose proof (nfT_det _ _ _ _ _ _ NB NB' Hs) as ->.
  exact (nfT_sound _ _ _ _ _ Hp NA NB).
Qed.

Lemma tyeqk_tyeq_c D A B k : haspred D -> isty D A k -> isty D B k -> tyeqk D A B k -> tyeq D A B k.
Proof.
  intros Hp HA HB [j E]. eapply tyeq_lower_c; [exact Hp | | exact HA | exact HB | exact E].
  apply samecls_kcls.
Qed.

(** ** Normal types and contexts *)

Section Normal.
Variable irrP : Prop.

Definition nTy (G : ctx) (A : tm) (k : kind) : Prop := nfLx irrP G A (tsort k) (usort k).

Inductive nctxS : ctx -> Prop :=
| nctxS_nil : nctxS []
| nctxS_var G A k : nctxS G -> nTy G A k -> nctxS (evar A k :: G).

Lemma nctxLx_nctxS G : nctxLx irrP G -> nctxS G.
Proof. induction 1; constructor; auto. Qed.

Lemma nTy_wk G A k B kB : wf (evar B kB :: G) -> nTy G A k -> nTy (evar B kB :: G) (wk A) k.
Proof.
  intros Hw H. pose proof (proj1 (nfLx_ren irrP) _ _ _ _ H _ _ (wren_wk1 _ _ _ Hw)) as H'.
  exact H'.
Qed.

Lemma nctxS_lookup G x T k : nctxS G -> wf G -> lookup G x T k -> nTy G T k.
Proof.
  intros N. revert x T k. induction N as [|G A k0 N IH HA]; intros x T k Hw L; inversion L; subst.
  - apply nTy_wk; [exact Hw | exact HA].
  - apply nTy_wk; [exact Hw |]. eapply IH; [exact (proj1 (wf_inv_var _ _ _ Hw)) | eassumption].
Qed.

(** Inversion of normal codes at a universe. *)
Ltac nty_inv_tac :=
  first [ repeat split; assumption
        | match goal with N : neLx _ _ _ _ _ |- _ => inversion N end
        | match goal with E : kP = usort ?k |- _ => destruct k; discriminate end ].

Lemma nTy_pi_inv G kA kB F B k : nTy G (tpi kA kB F B) k ->
  nTy G F kA /\ nTy (evar F kA :: G) B kB.
Proof. unfold nTy; intros H. inversion H; subst; nty_inv_tac. Qed.

Lemma nTy_sig_inv G kA kB F B k : nTy G (tsig kA kB F B) k ->
  nTy G F kA /\ nTy (evar F kA :: G) B kB.
Proof. unfold nTy; intros H. inversion H; subst; nty_inv_tac. Qed.

Lemma nTy_sum_inv G k0 A1 A2 k : nTy G (tsum k0 A1 A2) k -> nTy G A1 k0 /\ nTy G A2 k0.
Proof. unfold nTy; intros H. inversion H; subst; nty_inv_tac. Qed.

Lemma nTy_id_inv G kA A0 a b k : nTy G (tid kA A0 a b) k ->
  nTy G A0 kA /\ nfLx irrP G a A0 kA /\ nfLx irrP G b A0 kA.
Proof. unfold nTy; intros H. inversion H; subst; nty_inv_tac. Qed.

(** Neutrals infer normal types. *)
Lemma neLx_nTy G n T kn : neLx irrP G n T kn -> nctxS G -> nTy G T kn.
Proof.
  intros H. revert H.
  apply (neLx_mut irrP (fun _ _ _ _ _ => True) (fun G n T kn _ => nctxS G -> nTy G T kn));
    intros; try exact Logic.I; try assumption.
  - eapply nctxS_lookup; eassumption.
  - match goal with IH : nctxS ?G -> nTy ?G (tsig _ _ _ _) _, N : nctxS ?G |- _ =>
      exact (proj1 (nTy_sig_inv _ _ _ _ _ _ (IH N))) end.
Qed.

(** ** Normal types are weak-head normal at the shape phase *)

Lemma whnf_phc_phs t : whnf phc t -> match t with tletbox _ _ _ _ _ _ => False | _ => True end ->
  match t with tunbox _ | tinst _ _ _ | tflet _ _ _ _ _ _ | tsel _ | tcoe _ _ _ _ _ _ _ _
             | tunpack _ _ _ _ _ _ _ _ | tbox _ | tfint _ | tsint _ | tLam _ _ _ _ | tpack _ _ _ _
             | topen _ _ | tflat _ _ | tsharp _ _ | tfall _ _ _ _ | texists _ _ _ _ => False | _ => True end ->
  whnf phs t.
Proof. destruct t; cbn; tauto. Qed.

Lemma neLx_whnf_phs G n T kn : neLx irrP G n T kn -> notP kn -> whnf phs n /\ ~ canonical n.
Proof.
  intros H Hk. pose proof (neLx_neutral _ _ _ _ _ H Hk) as [Hw Hc]. split; [| exact Hc].
  apply whnf_phc_phs; [exact Hw | |]; destruct H; cbn; tauto.
Qed.

Lemma nTy_whnf G A k : nTy G A k -> whnf phs A.
Proof.
  unfold nTy; intros H. inversion H; subst; cbn; try exact Logic.I.
  - match goal with N : neLx _ _ _ ?T ?kn, C : cumL _ _ _ _ _ |- _ =>
      destruct C as [S _]; refine (proj1 (neLx_whnf_phs _ _ _ _ N _)); destruct kn, k; cbn in *; tauto end.
  - match goal with E : kP = usort ?k |- _ => destruct k; discriminate end.
Qed.

End Normal.

(** ** The domain annotation of a [λ] *)

(** Code normal forms at [Γ, ¶], at any universe. *)
Definition cnf (G : ctx) (U v : tm) : Prop := exists k, nfC (erestr :: G) U (tsort k) (usort k) v.

Definition ncinv G X k v (N : nfC G X (tsort k) (usort k) v) (Hw : whnf phc X) (Hc : canonical X) : nfcC G X k v :=
  nfC_code_inv G X k v Hw Hc N.

(** Normal forms at a universe go through [nfcC]. *)
Lemma nfC_univ_inv G U k kk v : nfC G U (tsort k) kk v -> notP kk ->
  exists w, redTmC G U w (tsort k) kk /\ nfcC G w k v.
Proof.
  intros H Hk. inversion H; subst;
    try match goal with R : redTy _ (tsort _) _ _ |- _ =>
      let R0 := fresh in destruct R as (R0 & _); apply reds_whnf_eq in R0; [|exact Logic.I] end;
    try discriminate; try contradiction; subst.
  - match goal with E : tsort _ = tsort _ |- _ => injection E as <- end. eexists; split; eassumption.
  - match goal with X : neDataC _ |- _ => inversion X; subst end.
    match goal with H : neutral phs (tsort _) |- _ => destruct H as [_ Hn]; exfalso; exact (Hn Logic.I) end.
Qed.

Lemma cnf_det G U v v' : cnf G U v -> cnf G U v' -> v = v'.
Proof.
  intros [k N] [k' N'].
  destruct (nfC_univ_inv _ _ _ _ _ N ltac:(destruct k; exact Logic.I)) as (w & R & M).
  destruct (nfC_univ_inv _ _ _ _ _ N' ltac:(destruct k'; exact Logic.I)) as (w' & R' & M').
  pose proof (redTmC_det _ _ _ _ _ _ _ _ R (nfcC_whnf _ _ _ _ M) R' (nfcC_whnf _ _ _ _ M')) as <-.
  exact (proj1 (proj2 nfC_det) _ _ _ _ M _ _ M').
Qed.

Definition tsubI (G : ctx) (U T : tm) : Prop :=
  U = T \/ (exists v, cnf G U v /\ cnf G T v) \/ (exists i j, cnf G U (tsort i) /\ cnf G T (tsort j)).

Lemma cnf_sort G k0 : wf G -> cnf G (tsort k0) (tsort k0).
Proof.
  intros Hw. destruct k0 as [i|].
  - destruct (normalise_c (erestr :: G) _ _ _ (hp_here G) (ty_wkr _ _ _ _ (ty_typeform _ i Hw))) as [v N].
    pose proof (ncinv _ _ _ _ N Logic.I Logic.I) as N'. rewrite (nfcC_sort_inv _ _ _ _ N') in N.
    exists (kT (S i)). exact N.
  - destruct (normalise_c (erestr :: G) _ _ _ (hp_here G) (ty_wkr _ _ _ _ (ty_propform _ Hw))) as [v N].
    pose proof (ncinv _ _ _ _ N Logic.I Logic.I) as N'. rewrite (nfcC_sort_inv _ _ _ _ N') in N.
    exists (kT 0). exact N.
Qed.

Lemma tsub_tsubI G U T : ~ haspred G -> wf G -> tsub G U T -> tsubI G U T.
Proof.
  intros Hn Hw. induction 1 as [U | U T k E | i | U V T S1 IH1 S2 IH2].
  - left. reflexivity.
  - right; left. destruct (complete_c _ _ _ _ _ (hp_here G) (code_eq_pc _ _ _ _ Hn E)) as (v & N1 & N2).
    exists v. split; exists k; assumption.
  - right; right. exists (kT i), (kT (S i)). split; apply cnf_sort; exact Hw.
  - destruct IH1 as [<- | [(v & C1 & C2) | (i & j & C1 & C2)]]; [exact IH2 | |].
    + destruct IH2 as [<- | [(v' & C3 & C4) | (i & j & C3 & C4)]].
      * right; left. exists v. auto.
      * pose proof (cnf_det _ _ _ _ C2 C3) as Ecd. subst v'. right; left. exists v. auto.
      * pose proof (cnf_det _ _ _ _ C2 C3) as Ecd. subst v. right; right. exists i, j. auto.
    + destruct IH2 as [<- | [(v' & C3 & C4) | (i' & j' & C3 & C4)]].
      * right; right. exists i, j. auto.
      * pose proof (cnf_det _ _ _ _ C2 C3) as Ecd. subst v'. right; right. exists i, j. auto.
      * right; right. exists i, j'. auto.
Qed.

Lemma pi_comp_typ G kA kB F B k : isty G (tpi kA kB F B) k ->
  typ G F (tsort kA) (usort kA) /\ typ (evar F kA :: G) B (tsort kB) (usort kB).
Proof.
  intros H. destruct (gen _ _ _ _ (isty_code _ _ _ H) Logic.I) as (U & kU & C & _).
  cbn [CT] in C. tauto.
Qed.

Lemma lam_ann G kB X b kA kB' F B k : ~ haspred G -> typ G (tlam kB X b) (tpi kA kB' F B) k ->
  tyeq G X F kA.
Proof.
  intros Hn Ht. pose proof (typ_wf _ _ _ _ Ht) as Hw.
  destruct (gen _ _ _ _ Ht Logic.I) as (U & kU & C & S').
  cbn [CT] in C. destruct C as (kA' & B' & -> & _ & HX & Hb).
  pose proof (typ_isty _ _ _ _ Ht) as HT.
  destruct (tsub_tsubI _ _ _ Hn Hw S') as [E | [(v & C1 & C2) | (i & j & C1 & C2)]].
  - injection E as <- <- <- <-. apply tyeq_refl. exact HX.
  - destruct C1 as [k1 N1]. destruct C2 as [k2 N2].
    pose proof (ncinv _ _ _ _ N1 Logic.I Logic.I) as M1.
    pose proof (ncinv _ _ _ _ N2 Logic.I Logic.I) as M2.
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ M1) as (vF & vB & -> & NF & _).
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ M2) as (vF' & vB' & Ev & NF' & _).
    injection Ev; intros; subst.
    pose proof (isty_code _ _ _ HX) as TX.
    pose proof (proj1 (pi_comp_typ _ _ _ _ _ _ HT)) as TF.
    apply tyeq_decode. apply eq_contracted_adm; [exact TX | exact TF |].
    exact (nfC_sound' _ _ _ _ _ _ (hp_here _) NF NF').
  - destruct C1 as [k1 N1]. pose proof (ncinv _ _ _ _ N1 Logic.I Logic.I) as M1.
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ M1) as (? & ? & E & _). discriminate.
Qed.

(** ** Inversion of layer-C normal forms of normal forms *)

Ltac clean_red :=
  repeat match goal with
  | R : redTy _ ?A ?X _ |- _ =>
      let R0 := fresh "R0" in destruct R as (R0 & _); apply reds_whnf_eq in R0; [| first [exact Logic.I | assumption | apply neutral_whnf; assumption]];
      first [ discriminate | injection R0; intros; subst | subst ]
  | R : redTmC _ ?A ?X _ _ |- _ =>
      let R0 := fresh "R0" in destruct R as (R0 & _); apply reds_whnf_eq in R0; [| first [exact Logic.I | assumption | apply neutral_whnf; assumption]];
      first [ discriminate | injection R0; intros; subst | subst ]
  | X : neDataC _ |- _ => inversion X; subst; clear X
  | H : neutral _ _ |- _ => let H' := fresh in destruct H as [_ H']; exfalso; exact (H' Logic.I)
  | H : notP kP |- _ => destruct H
  end.

Lemma nfC_pi_inv D v kA kB F B k w : nfC D v (tpi kA kB F B) k w -> notP k ->
  exists vb, w = tlam kB tstar vb /\ nfC (evar F kA :: D) (tapp kB (wk v) (tvar 0)) B kB vb.
Proof. intros H Hk. inversion H; subst; clean_red; eauto. Qed.

Lemma nfC_sig_inv D v kA kB F B k w : nfC D v (tsig kA kB F B) k w -> notP k ->
  exists w1 w2, w = tpair kA kB w1 w2 /\ nfC D (tfst kA kB v) F kA w1 /\
    nfC D (tsnd kA kB v) (inst1 B (tfst kA kB v)) kB w2.
Proof. intros H Hk. inversion H; subst; clean_red; eauto 6. Qed.

Lemma nfC_unitT_inv D v k w : nfC D v tunitT k w -> notP k -> w = tstarT.
Proof. intros H Hk. inversion H; subst; clean_red; eauto. Qed.

Lemma nfC_unit_inv D v k w : nfC D v tunit k w -> notP k -> False.
Proof. intros H Hk. inversion H; subst; clean_red. Qed.

Lemma nfC_closed_inv D v k0 A k w : nfC D v (tclosed k0 A) k w -> notP k -> False.
Proof. intros H Hk. inversion H; subst; clean_red. Qed.

Lemma nfC_inl_inv D k0 a k0' X Y k w : nfC D (tinl k0 a) (tsum k0' X Y) k w -> notP k ->
  exists wa, w = tinl k0 wa /\ k0 = k0' /\ nfC D a X k0 wa.
Proof. intros H Hk. inversion H; subst; clean_red; eauto. Qed.

Lemma nfC_inr_inv D k0 a k0' X Y k w : nfC D (tinr k0 a) (tsum k0' X Y) k w -> notP k ->
  exists wa, w = tinr k0 wa /\ k0 = k0' /\ nfC D a Y k0 wa.
Proof. intros H Hk. inversion H; subst; clean_red; eauto. Qed.

Lemma nfC_refl_inv D kA x kA' X a b k w : nfC D (trefl kA x) (tid kA' X a b) k w -> notP k ->
  exists wx, w = trefl kA wx /\ kA = kA' /\ nfC D x X kA wx.
Proof. intros H Hk. inversion H; subst; clean_red; eauto. Qed.

Lemma nfC_code_inv2 D c k' k w : nfC D c (tsort k') k w -> notP k -> whnf phc c -> nfcC D c k' w.
Proof.
  intros H Hk Hw. destruct (nfC_univ_inv _ _ _ _ _ H Hk) as (w' & R & M).
  destruct R as (R0 & _). apply reds_whnf_eq in R0; [subst; exact M | exact Hw].
Qed.

Lemma nfC_ne_inv D n A k w : neutral phc n -> whnf phs A ->
  match A with tpi _ _ _ _ | tsig _ _ _ _ | tunitT => False | _ => True end ->
  nfC D n A k w -> notP k -> exists T kn, nfneC D n w T kn.
Proof.
  intros Hn HA HA' H Hk. inversion H; subst; clean_red; cbn in HA'; try contradiction; eauto.
  match goal with M : nfcC _ _ _ _ |- _ => inversion M; subst; clean_red; eauto end.
Qed.

(** Heads. *)
Definition hd (t : tm) : nat :=
  match t with
  | tvar _ => 1 | tsort _ => 2 | tpi _ _ _ _ => 3 | tlam _ _ _ => 4 | tapp _ _ _ => 5 | tunit => 6
  | tstar => 7 | tempty => 8 | texfalso _ _ _ => 9 | tid _ _ _ _ => 10 | trefl _ _ => 11
  | tJ _ _ _ _ _ _ _ _ => 12 | tunitT => 13 | tstarT => 14 | tsig _ _ _ _ => 15 | tpair _ _ _ _ => 16
  | tfst _ _ _ => 17 | tsnd _ _ _ => 18 | tsum _ _ _ => 19 | tinl _ _ => 20 | tinr _ _ => 21
  | tcase _ _ _ _ _ _ _ _ => 22 | tclosed _ _ => 23 | tcbox _ => 24 | tletbox _ _ _ _ _ _ => 25
  | _ => 0
  end.

Lemma nfneC_hd D n w T kn : nfneC D n w T kn -> hd w = hd n.
Proof. destruct 1; reflexivity. Qed.

Lemma nfcC_hd D c k' w : nfcC D c k' w -> canonical c -> hd w = hd c.
Proof. destruct 1; intros Hc; try reflexivity. destruct H as [_ H]. contradiction. Qed.

Section Hd.
Variable irrP : Prop.

Lemma hd_nfC G v A k D w : nfLx irrP G v A k -> notP k -> nTy irrP G A k -> nfC D v A k w -> hd w = hd v.
Proof.
  intros H Hk HA N. inversion H; subst;
    try solve [ apply (nfcC_hd _ _ _ _ (nfC_code_inv2 _ _ _ _ _ N Hk Logic.I) Logic.I)
              | destruct (nfC_pi_inv _ _ _ _ _ _ _ _ N Hk) as (? & -> & _); reflexivity
              | destruct (nfC_sig_inv _ _ _ _ _ _ _ _ N Hk) as (? & ? & -> & _); reflexivity
              | rewrite (nfC_unitT_inv _ _ _ _ N Hk); reflexivity
              | destruct (nfC_unit_inv _ _ _ _ N Hk)
              | destruct (nfC_closed_inv _ _ _ _ _ _ N Hk)
              | destruct (nfC_inl_inv _ _ _ _ _ _ _ _ N Hk) as (? & -> & _); reflexivity
              | destruct (nfC_inr_inv _ _ _ _ _ _ _ _ N Hk) as (? & -> & _); reflexivity
              | destruct (nfC_refl_inv _ _ _ _ _ _ _ _ _ N Hk) as (? & -> & _); reflexivity
              | contradiction ].
  (* the switch *)
  match goal with Ne : neLx _ _ _ ?T ?kn, C : cumL _ _ _ _ _, B : RDNfL.baseL _ |- _ =>
    destruct C as [S _];
    assert (Hkn : notP kn) by (destruct kn, k; cbn in *; tauto);
    pose proof (neLx_neutral _ _ _ _ _ Ne Hkn) as Hne;
    destruct (nfC_ne_inv _ _ _ _ _ Hne (nTy_whnf _ _ _ _ HA) ltac:(destruct A; cbn in *; tauto) N Hk)
      as (T' & kn' & M);
    exact (nfneC_hd _ _ _ _ _ M) end.
Qed.

End Hd.
