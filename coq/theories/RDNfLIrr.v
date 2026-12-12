(** * The phase-0 relation: irrelevance (milestone 2c).

    Two packs at indices equal at phase 0 (in one class of sorts, at any
    levels) have the same elements ([R_irr]). The head of an index is
    determined up to phase-0 equality: canonical heads by [noconf0],
    neutral ones by [neLx_not_canonical] ([HN_same_head]); components by
    the injectivity lemmas of [RDN0Inj.v]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CTy RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDNfLGen2 RDNfLRel RDNfLRel2.

Lemma PU_lvl l1 l2 D k' k k2 X : rank k' < l1 -> rank k' < l2 -> samecls k k2 ->
  PU (Rb l1) D k' k X -> PU (Rb l2) D k' k2 X.
Proof.
  intros H1 H2 Hs (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
  split; [exact (TypC_cls _ _ _ _ _ Hs h1) | split; [exact h2 |]].
  exists N', k'', P'. split; [exact h3 | split; [exact h4 | split; [exact (TmC_cls _ _ _ _ _ _ Hs h5) |]]].
  pose proof (kle_rank _ _ h3) as Hr.
  apply (Rb_spec l2 (rank k'') ltac:(lia)). apply (Rb_spec l1 (rank k'') ltac:(lia)). exact h6.
Qed.

Lemma tyeqk_tyeq D A B k : tyeqk D A B k -> exists k0, tyeq D A B k0.
Proof. intros [j E]. eauto. Qed.

Lemma NeS_conv D t N N' k k' : NeS D t N k -> samecls k k' -> tyeqk D N N' k -> isty D N' k' -> NeS D t N' k'.
Proof.
  intros (n & T & kn & Hn & Hs & HT & MT & E & Mn & Et) Hk EN HN'.
  exists n, T, kn. repeat split; try assumption.
  - eapply samecls_trans; eassumption.
  - eapply tyeqk_trans; [exact E |]. eapply tyeqk_samecls; [| exact EN]. apply samecls_sym; exact Hs.
  - apply (TmC_conv _ _ _ N); [exact (TmC_cls _ _ _ _ _ _ Hk Et) | eapply tyeqk_samecls; [exact Hk | exact EN] | exact HN'].
Qed.

Lemma TypC_conv' D t N N' k k' : TypC D t N k -> samecls k k' -> tyeqk D N N' k -> isty D N' k' -> TypC D t N' k'.
Proof.
  intros H Hk E HN'. apply (TypC_conv _ _ N); [exact (TypC_cls _ _ _ _ _ Hk H) | eapply tyeqk_samecls; eassumption | exact HN'].
Qed.

Lemma TmC_conv' D t u N N' k k' : TmC D t u N k -> samecls k k' -> tyeqk D N N' k -> isty D N' k' -> TmC D t u N' k'.
Proof.
  intros H Hk E HN'. apply (TmC_conv _ _ _ N); [exact (TmC_cls _ _ _ _ _ _ Hk H) | eapply tyeqk_samecls; eassumption | exact HN'].
Qed.

(** Phase-0 heads of indices. *)
Lemma head_eq D N N' k k' P Q l1 l2 : R l1 D N k P -> R l2 D N' k' Q -> samecls k k' -> notP k ->
  tyeqk D N N' k -> chead N = chead N'.
Proof.
  intros H1 H2 Hs Hk E. destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0].
  exact (HN_same_head _ _ _ _ _ _ (proj2 (LR_W _ _ _ _ _ _ H1)) (LR_HN _ _ _ _ _ _ H1) (LR_HN _ _ _ _ _ _ H2)
           Hk (samecls_notP _ _ Hs Hk) E0).
Qed.

Lemma tyeqk_wren D A B k D' r : tyeqk D A B k -> Wr D' r D -> tyeqk D' (ren r A) (ren r B) k.
Proof. intros E [w _]. exact (tyeqk_ren _ _ _ _ _ _ E w). Qed.

Lemma tyeqk_body D F kA B B' kB D' r a :
  tmeq (evar F kA :: D) B B' (tsort kB) (usort kB) -> Wr D' r D -> typ D' a (ren r F) kA ->
  tyeqk D' (inst1 (ren (upr r) B) a) (inst1 (ren (upr r) B') a) kB.
Proof.
  intros E [w _] Ha.
  pose proof (wren_upw _ _ _ _ _ (tmeq_wf _ _ _ _ _ E) w) as w'.
  pose proof (ren_tmeq _ _ _ _ _ _ _ E w') as E'. cbn [ren] in E'.
  apply (tyeqk_of _ _ _ kB); [apply samecls_refl |].
  apply (tyeq_subst _ _ _ _ _ _ _ (tyeq_decode _ _ _ _ E') Ha).
Qed.

Ltac hd_contra :=
  match goal with
  | Hh : chead _ = chead _ |- _ =>
      cbn [chead] in Hh;
      first [ discriminate Hh
            | match goal with Hn : neLx _ _ ?n _ _ |- _ => rewrite (neLx_chead _ _ _ _ _ Hn) in Hh; discriminate Hh end ]
  end.

Ltac cls_contra :=
  match goal with
  | Hs : samecls _ _ |- _ => cbn in Hs; first [contradiction | (cbn in *; tauto) | lia]
  end.

Theorem R_irr l1 : forall D N k P, R l1 D N k P -> forall l2 N' k' Q, R l2 D N' k' Q -> samecls k k' ->
  tyeqk D N N' k -> forall t, P t <-> Q t.
Proof.
  apply (LR_ind' l1 (Rb l1) (fun D N k P => forall l2 N' k' Q, R l2 D N' k' Q -> samecls k k' ->
           tyeqk D N N' k -> forall t, P t <-> Q t)); intros.
  - (* prop *)
    rename H2 into H2', H3 into Hs, H4 into E.
    unfold R in H2'. destruct H2'.
    2-8: exfalso; repeat match goal with H : samecls kP ?x |- _ => destruct x; cbn in *; try contradiction end;
         cbn in *; try contradiction; try tauto;
         repeat match goal with H : kle (usort ?y) _ |- _ => destruct y; cbn in H; try contradiction end.
    rewrite H1, H4. unfold Pprop. destruct E as [j E]; cbn in E.
    split; intros [h1 h2]; (split; [| exact h2]); eapply ty_conv; first [exact h1 | exact E | exact (tyeq_sym _ _ _ _ E)].
  - (* universe *)
    rename H3 into H2', H4 into Hs, H5 into E.
    assert (Hk : notP k) by (eapply kle_notP'; [eassumption | apply notP_usort]).
    pose proof (head_eq _ _ _ _ _ _ _ _ _ (LRU l1 (Rb l1) _ _ _ _ H H0 H1 H2) H2' Hs Hk E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0]. pose proof (inj0_sort _ (proj2 H) _ _ _ E0) as <-.
      rewrite H2, H6. split; apply PU_lvl; try assumption; apply samecls_sym; assumption.
  - (* neutral *)
    rename H6 into H2', H7 into Hs, H8 into E.
    pose proof (head_eq _ _ _ _ _ _ _ _ _ (LRne l1 (Rb l1) _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5) H2' Hs H0 E) as Hh.
    rewrite (neLx_chead _ _ _ _ _ H2) in Hh.
    unfold R in H2'. destruct H2'; try (cbn [chead] in Hh; discriminate Hh).
    + exfalso. destruct k; cbn in *; tauto.
    + rewrite H5, H12. unfold Pne.
      pose proof (tyeqk_sym _ _ _ _ E) as E'.
      split; intros (h1 & h2 & h3); (split; [| split; [exact h2 |]]).
      * exact (TypC_conv' _ _ _ _ _ _ h1 Hs E H8).
      * exact (NeS_conv _ _ _ _ _ _ h3 Hs E H8).
      * exact (TypC_conv' _ _ _ _ _ _ h1 (samecls_sym _ _ Hs) (tyeqk_samecls _ _ _ _ _ Hs E') H1).
      * exact (NeS_conv _ _ _ _ _ _ h3 (samecls_sym _ _ Hs) (tyeqk_samecls _ _ _ _ _ Hs E') H1).
  - (* unit *)
    rename H2 into H2', H3 into Hs, H4 into E.
    assert (Hk : notP k) by (eapply kle_notP'; [eassumption | exact Logic.I]).
    pose proof (head_eq _ _ _ _ _ _ _ _ _ (LRunitT l1 (Rb l1) _ _ _ H H0 H1) H2' Hs Hk E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + rewrite H1, H4. unfold PunitT.
      split; intros (h1 & h2); (split; [| exact h2]).
      * exact (TypC_cls _ _ _ _ _ Hs h1).
      * exact (TypC_cls _ _ _ _ _ (samecls_sym _ _ Hs) h1).
  - (* Π *)
    rename H9 into H2', H10 into Hs, H11 into E.
    pose proof (head_eq _ _ _ _ _ _ _ _ _
      (LRpi l1 (Rb l1) _ _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5 (fun D' r w => proj1 (H6 D' r w))
         (fun D' r a w h => match H7 D' r a w h with ex_intro _ NB (conj n1 (conj e1 (conj L1 _))) =>
                              ex_intro _ NB (conj n1 (conj e1 L1)) end) H8) H2' Hs H0 E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + rename F0 into F', B0 into B', PF0 into PF', PG0 into PG', kA0 into kA', kB0 into kB'.
      destruct (comps_pi _ _ _ _ _ _ H2) as [TF TB]. destruct (comps_pi _ _ _ _ _ _ H12) as [TF' TB'].
      destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0].
      destruct (inj0_pi _ (proj2 H) _ _ _ _ _ _ _ _ _ TF TB TF' TB' E0) as (<- & <- & EF & EB).
      assert (DF : forall D' r a, Wr D' r D -> PF D' r a <-> PF' D' r a).
      { intros D' r a w. apply (proj2 (H6 D' r w) l2 (ren r F') kA (PF' D' r) (H16 D' r w) (samecls_refl _)).
        exact (tyeqk_wren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) w). }
      assert (DG : forall D' r a, Wr D' r D -> PF D' r a -> forall t, PG D' r a t <-> PG' D' r a t).
      { intros D' r a w h u.
        destruct (H7 D' r a w h) as (NB & n1 & e1 & L1 & IH1).
        destruct (H17 D' r a w (proj1 (DF D' r a w) h)) as (NB' & n2 & e2 & L2).
        apply (IH1 l2 NB' kB (PG' D' r a) L2 (samecls_refl _)).
        eapply tyeqk_trans; [apply tyeqk_sym; exact e1 |]. eapply tyeqk_trans; [| exact e2].
        apply (tyeqk_body _ _ _ _ _ _ _ _ _ EB w).
        destruct (LR_el _ _ _ _ _ _ _ (proj1 (H6 D' r w)) h) as [Ta _].
        exact (TypC_exact _ _ _ _ _ Ta (samecls_refl _) (LR_isty _ _ _ _ _ _ (proj1 (H6 D' r w)))). }
      rewrite H8, H18. unfold Ppi.
      split; intros (h1 & h2 & h3); (split; [| split; [exact h2 |]]).
      * exact (TypC_conv' _ _ _ _ _ _ h1 Hs E H12).
      * intros D' r a w h. apply (DG D' r a w (proj2 (DF D' r a w) h)). apply h3; [exact w | apply DF; assumption].
      * exact (TypC_conv' _ _ _ _ _ _ h1 (samecls_sym _ _ Hs) (tyeqk_samecls _ _ _ _ _ Hs (tyeqk_sym _ _ _ _ E)) H2).
      * intros D' r a w h. apply (DG D' r a w h). apply h3; [exact w | apply DF; assumption].
  - (* Σ *)
    rename H9 into H2', H10 into Hs, H11 into E.
    pose proof (head_eq _ _ _ _ _ _ _ _ _
      (LRsig l1 (Rb l1) _ _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5 (fun D' r w => proj1 (H6 D' r w))
         (fun D' r a w h => match H7 D' r a w h with ex_intro _ NB (conj n1 (conj e1 (conj L1 _))) =>
                              ex_intro _ NB (conj n1 (conj e1 L1)) end) H8) H2' Hs H0 E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + rename F0 into F', B0 into B', PF0 into PF', PG0 into PG', kA0 into kA', kB0 into kB'.
      destruct (comps_sig _ _ _ _ _ _ H2) as [TF TB]. destruct (comps_sig _ _ _ _ _ _ H12) as [TF' TB'].
      destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0].
      destruct (inj0_sig _ (proj2 H) _ _ _ _ _ _ _ _ _ TF TB TF' TB' E0) as (<- & <- & EF & EB).
      assert (DF : forall D' r a, Wr D' r D -> PF D' r a <-> PF' D' r a).
      { intros D' r a w. apply (proj2 (H6 D' r w) l2 (ren r F') kA (PF' D' r) (H16 D' r w) (samecls_refl _)).
        exact (tyeqk_wren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) w). }
      assert (DG : forall D' r a, Wr D' r D -> PF D' r a -> forall t, PG D' r a t <-> PG' D' r a t).
      { intros D' r a w h u.
        destruct (H7 D' r a w h) as (NB & n1 & e1 & L1 & IH1).
        destruct (H17 D' r a w (proj1 (DF D' r a w) h)) as (NB' & n2 & e2 & L2).
        apply (IH1 l2 NB' kB (PG' D' r a) L2 (samecls_refl _)).
        eapply tyeqk_trans; [apply tyeqk_sym; exact e1 |]. eapply tyeqk_trans; [| exact e2].
        apply (tyeqk_body _ _ _ _ _ _ _ _ _ EB w).
        destruct (LR_el _ _ _ _ _ _ _ (proj1 (H6 D' r w)) h) as [Ta _].
        exact (TypC_exact _ _ _ _ _ Ta (samecls_refl _) (LR_isty _ _ _ _ _ _ (proj1 (H6 D' r w)))). }
      rewrite H8, H18. unfold Psig.
      split; intros (h1 & h2 & h3); (split; [| split; [exact h2 |]]).
      * exact (TypC_conv' _ _ _ _ _ _ h1 Hs E H12).
      * intros D' r w. destruct (h3 D' r w) as [p1 p2].
        split; [apply DF; assumption | apply DG; assumption].
      * exact (TypC_conv' _ _ _ _ _ _ h1 (samecls_sym _ _ Hs) (tyeqk_samecls _ _ _ _ _ Hs (tyeqk_sym _ _ _ _ E)) H2).
      * intros D' r w. destruct (h3 D' r w) as [p1 p2].
        assert (p1' : PF D' r (tfst kA kB (ren r t))) by (apply DF; assumption).
        split; [exact p1' | apply (DG D' r _ w p1'); exact p2].
  - (* sum *)
    rename H12 into H2', H13 into Hs, H14 into E.
    pose proof (head_eq _ _ _ _ _ _ _ _ _ (LRsum l1 (Rb l1) _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5 H6 H7 H9 H11) H2' Hs H0 E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + rename k1 into k0', A0 into A1', A3 into A2', P0 into P1', P3 into P2'.
      destruct (comps_sum _ _ _ _ _ H3) as (_ & T1 & T2). destruct (comps_sum _ _ _ _ _ H16) as (_ & T1' & T2').
      destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0].
      destruct (inj0_sum _ (proj2 H) _ _ _ _ _ _ _ T1 T2 T1' T2' E0) as (<- & E1 & E2).
      assert (D1 : forall t, P1 t <-> P1' t)
        by (intros u; eapply H8; [eassumption | apply samecls_refl | exact (tyeqk_of_tmeq _ _ _ _ E1)]).
      assert (D2 : forall t, P2 t <-> P2' t)
        by (intros u; eapply H10; [eassumption | apply samecls_refl | exact (tyeqk_of_tmeq _ _ _ _ E2)]).
      rewrite H11, H20. unfold Psum.
      pose proof (tyeqk_samecls _ _ _ _ _ Hs (tyeqk_sym _ _ _ _ E)) as E'.
      split; intros (h1 & h2 & h3); (split; [| split; [exact h2 |]]).
      * exact (TypC_conv' _ _ _ _ _ _ h1 Hs E H16).
      * destruct h3 as [(a & Pa & Ea) | [(b & Pb & Eb) | Ne]].
        -- left. exists a. split; [apply D1, Pa | exact (TmC_conv' _ _ _ _ _ _ _ Ea Hs E H16)].
        -- right; left. exists b. split; [apply D2, Pb | exact (TmC_conv' _ _ _ _ _ _ _ Eb Hs E H16)].
        -- right; right. exact (NeS_conv _ _ _ _ _ _ Ne Hs E H16).
      * exact (TypC_conv' _ _ _ _ _ _ h1 (samecls_sym _ _ Hs) E' H3).
      * destruct h3 as [(a & Pa & Ea) | [(b & Pb & Eb) | Ne]].
        -- left. exists a. split; [apply D1, Pa | exact (TmC_conv' _ _ _ _ _ _ _ Ea (samecls_sym _ _ Hs) E' H3)].
        -- right; left. exists b. split; [apply D2, Pb | exact (TmC_conv' _ _ _ _ _ _ _ Eb (samecls_sym _ _ Hs) E' H3)].
        -- right; right. exact (NeS_conv _ _ _ _ _ _ Ne (samecls_sym _ _ Hs) E' H3).
  - (* Id *)
    rename H12 into H2', H13 into Hs, H14 into E.
    pose proof (head_eq _ _ _ _ _ _ _ _ _ (LRid l1 (Rb l1) _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5 H6 H7 H9 H10 H11) H2' Hs H0 E) as Hh.
    unfold R in H2'. destruct H2'; try hd_contra.
    + exfalso. destruct k; cbn in *; tauto.
    + rename kA0 into kA', A1 into A0', a0 into a', b0 into b', PA0 into PA'.
      destruct (comps_id _ _ _ _ _ _ H2) as (T0 & Ta & Tb). destruct (comps_id _ _ _ _ _ _ H15) as (T0' & Ta' & Tb').
      destruct (tyeqk_tyeq _ _ _ _ E) as [kx E0].
      destruct (inj0_id _ (proj2 H) _ _ _ _ _ _ _ _ _ T0 Ta Tb T0' Ta' Tb' E0) as (<- & E1 & _ & _).
      assert (D1 : forall t, PA t <-> PA' t)
        by (intros u; eapply H8; [eassumption | apply samecls_refl | exact (tyeqk_of_tmeq _ _ _ _ E1)]).
      match goal with E' : forall t, P0 t <-> _ |- _ => rewrite H11, E' end. unfold Pid.
      pose proof (tyeqk_samecls _ _ _ _ _ Hs (tyeqk_sym _ _ _ _ E)) as E'.
      split; intros (h1 & h2 & h3); (split; [| split; [exact h2 |]]).
      * exact (TypC_conv' _ _ _ _ _ _ h1 Hs E H15).
      * destruct h3 as [(x & Px & Ex) | Ne].
        -- left. exists x. split; [apply D1, Px | exact (TmC_conv' _ _ _ _ _ _ _ Ex Hs E H15)].
        -- right. exact (NeS_conv _ _ _ _ _ _ Ne Hs E H15).
      * exact (TypC_conv' _ _ _ _ _ _ h1 (samecls_sym _ _ Hs) E' H2).
      * destruct h3 as [(x & Px & Ex) | Ne].
        -- left. exists x. split; [apply D1, Px | exact (TmC_conv' _ _ _ _ _ _ _ Ex (samecls_sym _ _ Hs) E' H2)].
        -- right. exact (NeS_conv _ _ _ _ _ _ Ne (samecls_sym _ _ Hs) E' H2).
Qed.

Print Assumptions R_irr.
