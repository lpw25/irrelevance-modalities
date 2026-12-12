(** * The phase-0 relation: reflection and reification (milestone 3).

    For every pack [R l Δ N k P]:
    - (reify) every element [t ∈ P] has a normal form [v] at every
      head-normal type [T] equal to [N] at phase 0, at the same sort;
    - (reflect) every normal neutral whose inferred type is head-normal and
      equal to [N] is an element.

    The two are proved together by the nested induction [LR_ind']. The
    target type of reification and the inferred type of reflection are
    arbitrary head-normal types: indices are compared only by phase-0
    equality. Exact equations, needed by the normal forms of [snd], [app]
    and [pair], come from [tyeqk_exact]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp.

(** ** Auxiliary lemmas *)

Lemma Wr_wk1 D F k : W D -> isty D F k -> Wr (evar F k :: D) S D.
Proof.
  intros [w n] i. split; [apply wren_wk1, wf_var; assumption |].
  intros H. inversion H; subst. contradiction.
Qed.

Lemma W_ext D F k : W D -> isty D F k -> W (evar F k :: D).
Proof. intros w i. exact (Wr_W _ _ _ (Wr_wk1 _ _ _ w i)). Qed.

Lemma TypC_to D t N T k k' : TypC D t N k -> tyeqk D N T k -> samecls k k' -> isty D T k' -> typ D t T k'.
Proof.
  intros H E s i. apply (TypC_exact _ _ _ k'); [exact (TypC_conv' _ _ _ _ _ _ H s E i) | apply samecls_refl | exact i].
Qed.

Lemma typ_to D t N T k k' : typ D t N k -> tyeqk D N T k -> samecls k k' -> isty D T k' -> typ D t T k'.
Proof. intros H. apply TypC_to, TypC_of, H. Qed.

Lemma TmC_to D t u N T k k' : TmC D t u N k -> tyeqk D N T k -> samecls k k' -> isty D T k' -> tmeq D t u T k'.
Proof.
  intros H E s i. apply (TmC_exact _ _ _ _ k'); [exact (TmC_conv' _ _ _ _ _ _ _ H s E i) | apply samecls_refl | exact i].
Qed.

Lemma HN_eq_head D X T kX k kx : ~ haspred D -> HN D X kX -> notP kX -> HN D T k -> notP k -> tyeqk D X T kx ->
  chead X = chead T.
Proof.
  intros Hn HX nX HT nT E. destruct (tyeqk_tyeq _ _ _ _ E) as [k0 E0].
  exact (HN_same_head _ _ _ _ _ _ Hn HX HT nX nT E0).
Qed.

Ltac hn_inv H nk :=
  destruct H; try (cbn in nk; contradiction); try hd_contra.

Lemma HN_pi_inv D T k kA kB F B : HN D T k -> notP k -> chead (tpi kA kB F B) = chead T ->
  exists kA' kB' F' B', T = tpi kA' kB' F' B' /\ isty D F' kA' /\ HN D F' kA' /\ HN (evar F' kA' :: D) B' kB'.
Proof. intros H nk E. hn_inv H nk. eauto 10. Qed.

Lemma HN_sig_inv D T k kA kB F B : HN D T k -> notP k -> chead (tsig kA kB F B) = chead T ->
  exists kA' kB' F' B', T = tsig kA' kB' F' B' /\ isty D F' kA' /\ HN D F' kA' /\ HN (evar F' kA' :: D) B' kB'.
Proof. intros H nk E. hn_inv H nk. eauto 10. Qed.

Lemma HN_sum_inv D T k k0 A1 A2 : HN D T k -> notP k -> chead (tsum k0 A1 A2) = chead T ->
  exists k0' A1' A2', T = tsum k0' A1' A2' /\ HN D A1' k0' /\ HN D A2' k0'.
Proof. intros H nk E. hn_inv H nk. eauto 10. Qed.

Lemma HN_id_inv D T k kA A0 a b : HN D T k -> notP k -> chead (tid kA A0 a b) = chead T ->
  exists kA' A0' a' b', T = tid kA' A0' a' b' /\ HN D A0' kA'.
Proof. intros H nk E. hn_inv H nk. eauto 10. Qed.

Lemma HN_sort_inv D T k k' : HN D T k -> notP k -> chead (tsort k') = chead T -> exists k'', T = tsort k''.
Proof. intros H nk E. hn_inv H nk. eauto. Qed.

Lemma HN_unitT_inv D T k : HN D T k -> notP k -> chead tunitT = chead T -> T = tunitT.
Proof. intros H nk E. hn_inv H nk. reflexivity. Qed.

Lemma neLx_baseL irrP D n T k : neLx irrP D n T k -> baseL n.
Proof. destruct 1; exact Logic.I. Qed.

Lemma HN_ne_base D T k : HN D T k -> notP k -> chead T = 0 -> baseL T.
Proof.
  intros H nk E. destruct H; try (cbn in nk; contradiction); try (cbn [chead] in E; discriminate E).
  eapply neLx_baseL; eassumption.
Qed.

Lemma inj_pi D kA kB F B kA' kB' F' B' k1 k2 kx : ~ haspred D -> isty D (tpi kA kB F B) k1 ->
  isty D (tpi kA' kB' F' B') k2 -> tyeqk D (tpi kA kB F B) (tpi kA' kB' F' B') kx ->
  kA = kA' /\ kB = kB' /\ tmeq D F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: D) B B' (tsort kB) (usort kB).
Proof.
  intros Hn i1 i2 E. destruct (comps_pi _ _ _ _ _ _ i1) as [a1 b1]. destruct (comps_pi _ _ _ _ _ _ i2) as [a2 b2].
  destruct (tyeqk_tyeq _ _ _ _ E) as [k0 E0]. exact (inj0_pi _ Hn _ _ _ _ _ _ _ _ _ a1 b1 a2 b2 E0).
Qed.

Lemma inj_sig D kA kB F B kA' kB' F' B' k1 k2 kx : ~ haspred D -> isty D (tsig kA kB F B) k1 ->
  isty D (tsig kA' kB' F' B') k2 -> tyeqk D (tsig kA kB F B) (tsig kA' kB' F' B') kx ->
  kA = kA' /\ kB = kB' /\ tmeq D F F' (tsort kA) (usort kA) /\ tmeq (evar F kA :: D) B B' (tsort kB) (usort kB).
Proof.
  intros Hn i1 i2 E. destruct (comps_sig _ _ _ _ _ _ i1) as [a1 b1]. destruct (comps_sig _ _ _ _ _ _ i2) as [a2 b2].
  destruct (tyeqk_tyeq _ _ _ _ E) as [k0 E0]. exact (inj0_sig _ Hn _ _ _ _ _ _ _ _ _ a1 b1 a2 b2 E0).
Qed.

Lemma inj_sum D k0 A1 A2 k0' A1' A2' k1 k2 kx : ~ haspred D -> isty D (tsum k0 A1 A2) k1 ->
  isty D (tsum k0' A1' A2') k2 -> tyeqk D (tsum k0 A1 A2) (tsum k0' A1' A2') kx ->
  k0 = k0' /\ tmeq D A1 A1' (tsort k0) (usort k0) /\ tmeq D A2 A2' (tsort k0) (usort k0).
Proof.
  intros Hn i1 i2 E. destruct (comps_sum _ _ _ _ _ i1) as (_ & a1 & b1). destruct (comps_sum _ _ _ _ _ i2) as (_ & a2 & b2).
  destruct (tyeqk_tyeq _ _ _ _ E) as [k E0]. exact (inj0_sum _ Hn _ _ _ _ _ _ _ a1 b1 a2 b2 E0).
Qed.

Lemma inj_id D kA A0 a b kA' A0' a' b' k1 k2 kx : ~ haspred D -> isty D (tid kA A0 a b) k1 ->
  isty D (tid kA' A0' a' b') k2 -> tyeqk D (tid kA A0 a b) (tid kA' A0' a' b') kx ->
  kA = kA' /\ tmeq D A0 A0' (tsort kA) (usort kA) /\ tmeq D a a' A0 kA /\ tmeq D b b' A0 kA.
Proof.
  intros Hn i1 i2 E. destruct (comps_id _ _ _ _ _ _ i1) as (x1 & y1 & z1).
  destruct (comps_id _ _ _ _ _ _ i2) as (x2 & y2 & z2).
  destruct (tyeqk_tyeq _ _ _ _ E) as [k E0]. exact (inj0_id _ Hn _ _ _ _ _ _ _ _ _ x1 y1 z1 x2 y2 z2 E0).
Qed.

Lemma equC_sort_eq D c a b : ~ haspred D -> equC D c (tsort a) (tsort b) -> a = b.
Proof.
  intros Hn [E | [m E]]; [injection E; auto |]. exact (inj0_sort _ Hn _ _ _ E).
Qed.

Lemma isty_sort_kle D k1 k0 : ~ haspred D -> isty D (tsort k1) k0 -> kle (usort k1) k0.
Proof.
  intros Hn H. destruct (isty_CT _ _ _ H Logic.I) as (U & kU & (-> & -> & _) & _ & Ts).
  destruct (tsubc_TS _ _ _ _ Hn Ts) as [E | (i & j & L & E1 & E2)].
  - rewrite (equC_sort_eq _ _ _ _ Hn E). apply kle_refl0.
  - rewrite (equC_sort_eq _ _ _ _ Hn E1). rewrite <- (equC_sort_eq _ _ _ _ Hn E2). cbn; lia.
Qed.

Lemma typ_code_move D X k1 k0 k2 k3 : ~ haspred D -> typ D X (tsort k1) k0 -> kle k1 k2 -> kle (usort k2) k3 ->
  typ D X (tsort k2) k3.
Proof.
  intros Hn H L L3. pose proof (isty_sort_kle _ _ _ Hn (typ_isty _ _ _ _ H)) as L0.
  pose proof (typ_lower _ _ _ _ _ (kle_kleq _ _ L0) (isty_sort _ _ (typ_wf _ _ _ _ H)) H) as T1.
  pose proof (tmeq_typ_l _ _ _ _ _ (code_up _ _ _ _ _ L (eq_refl' _ _ _ _ T1))) as T2.
  exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ L3) T2).
Qed.

Lemma isty_code_move D X k1 k0 : ~ haspred D -> typ D X (tsort k1) k0 -> isty D X k1.
Proof.
  intros Hn H. apply decode. apply (typ_code_move _ _ _ _ _ _ Hn H (kle_refl0 _) (kle_refl0 _)).
Qed.

Lemma refl_inv D kA x kA' A0 a b k : ~ haspred D -> typ D (trefl kA x) (tid kA' A0 a b) k ->
  kA = kA' /\ tmeq D x a A0 kA /\ tmeq D x b A0 kA.
Proof.
  intros Hn H. destruct (gen2 _ _ _ _ H Logic.I) as (U & kU & (A & -> & -> & iA & tx) & _ & Ts).
  pose proof (tsubc_TS _ _ _ _ Hn Ts) as TS0.
  assert (E : equC D k (tid kA A x x) (tid kA' A0 a b)).
  { apply (TS_noU _ _ _ _ Hn); [cbn; repeat split; first [discriminate | exact Logic.I]
                              | cbn; exact Logic.I | cbn; discriminate | exact TS0]. }
  destruct E as [E | E].
  - injection E as <- <- <- <-. split; [reflexivity | split; apply eq_refl'; exact tx].
  - pose proof (decode _ _ _ (ty_idform _ _ _ _ _ (isty_code _ _ _ iA) tx tx)) as i1.
    destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ Hn i1 (typ_isty _ _ _ _ H) E) as (<- & EA & Ea & Eb).
    pose proof (tyeq_decode _ _ _ _ EA) as EA'.
    split; [reflexivity | split; apply (eq_conv _ _ _ A); assumption].
Qed.

Lemma samecls_notP2 k k' : notP k -> notP k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma tyeqk_tmeq_code D A B k : tmeq D A B (tsort k) (usort k) -> tyeqk D A B k.
Proof. exact (tyeqk_of_tmeq D A B k). Qed.

Lemma ren_S_wk t : ren S t = wk t.
Proof. reflexivity. Qed.

(** ** The statements *)

Definition Reify (D : ctx) (N : tm) (k : kind) (P : tm -> Prop) : Prop :=
  forall t T, P t -> HN D T k -> isty D T k -> mlttS T -> tyeqk D N T k ->
    exists v, nfLx True D v T k /\ mlttS v /\ TmC D t v T k.

Definition Reflect (D : ctx) (N : tm) (k : kind) (P : tm -> Prop) : Prop :=
  forall n T kn, neLx True D n T kn -> samecls kn k -> HN D T kn -> mlttS T -> tyeqk D T N kn -> mlttS n -> P n.

Lemma ne_TypC D n T kn N k : neLx True D n T kn -> samecls kn k -> tyeqk D T N kn -> isty D N k -> TypC D n N k.
Proof. intros ne s E i. exact (TypC_conv' _ _ _ _ _ _ (TypC_of _ _ _ _ (neLx_typ _ _ _ _ _ ne)) s E i). Qed.

Lemma NeS_reify D t N k T : NeS D t N k -> isty D T k -> tyeqk D N T k -> baseL T ->
  exists v, nfLx True D v T k /\ mlttS v /\ TmC D t v T k.
Proof.
  intros (n & T1 & kn & g1 & g2 & g3 & g4 & g5 & g6 & g7) iT E bT.
  exists n. split; [| split; [exact g6 |]].
  - apply (nfLx_ne True D n T1 kn T k g1 bT); [split; [exact g2 | left] |].
    + eapply tyeqk_trans; [exact g5 | exact (tyeqk_samecls _ _ _ _ _ (samecls_sym _ _ g2) E)].
    + exact (TypC_to _ _ _ _ _ _ (TmC_typ_r _ _ _ _ _ g7) E (samecls_refl _) iT).
  - exact (TmC_conv' _ _ _ _ _ _ _ g7 (samecls_refl _) E iT).
Qed.

Lemma NeS_self D n T kn N k : neLx True D n T kn -> samecls kn k -> HN D T kn -> mlttS T -> tyeqk D T N kn ->
  mlttS n -> isty D N k -> NeS D n N k.
Proof.
  intros ne s hT mT E mn i. exists n, T, kn. do 6 (split; [assumption |]).
  apply TmC_refl. exact (ne_TypC _ _ _ _ _ _ ne s E i).
Qed.

(** ** Reflection and reification *)

Theorem RR l : forall D N k P, R l D N k P -> Reify D N k P /\ Reflect D N k P.
Proof.
  intros D0 N0 k0 P0 H0.
  refine (LR_ind' l (Rb l) (fun D N k P => R l D N k P -> Reify D N k P /\ Reflect D N k P)
            _ _ _ _ _ _ _ _ D0 N0 k0 P0 H0 H0); clear D0 N0 k0 P0 H0.
  (* proposition *)
  - intros D N P w i pe HR. split.
    + intros t T Pt HT iT mT E. apply pe in Pt as [Tt Mt].
      pose proof (typ_to _ _ _ _ _ _ Tt E (samecls_refl _) iT) as Tt'.
      exists t. split; [apply nfLx_prf; [exact Logic.I | exact Tt'] |].
      split; [exact Mt |]. apply TmC_refl, TypC_of, Tt'.
    + intros n T kn ne s hT mT E mn. apply pe. split; [| exact mn].
      apply samecls_P in s. subst kn. exact (typ_to _ _ _ _ _ _ (neLx_typ _ _ _ _ _ ne) E (samecls_refl _) i).
  (* universe *)
  - intros D k' k P w r kl pe HR. pose proof (proj2 w) as Hn.
    assert (nk : notP k) by (eapply kle_notP'; [exact kl | apply notP_usort]).
    split.
    + intros t T Pt HT iT mT E. apply pe in Pt as (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
      destruct (HN_sort_inv _ _ _ k' HT nk (HN_eq_head _ _ _ _ _ _ Hn (HNsort D k' k nk) nk HT nk E)) as [k2 ->].
      assert (k2 = k') as ->.
      { destruct (tyeqk_tyeq _ _ _ _ E) as [kx Ex]. symmetry. exact (inj0_sort _ Hn _ _ _ Ex). }
      exists N'. split; [exact (proj2 h4 _ _ h3 kl) | split; [exact (proj1 h4) | exact h5]].
    + intros n T kn ne s hT mT E mn.
      assert (nkn : notP kn) by (eapply samecls_notP; [apply samecls_sym, s | exact nk]).
      destruct (HN_sort_inv _ _ _ k' hT nkn (Logic.eq_sym (HN_eq_head _ _ _ _ _ _ Hn hT nkn (HNsort D k' k nk) nk E)))
        as [k2 ->].
      assert (k2 = k') as ->.
      { destruct (tyeqk_tyeq _ _ _ _ E) as [kx Ex]. exact (inj0_sort _ Hn _ _ _ Ex). }
      pose proof (neLx_typ _ _ _ _ _ ne) as Tn.
      apply pe. split; [exists kn; split; [exact s | exact Tn] | split; [exact mn |]].
      destruct k' as [i0|].
      * exists n, (kT i0), (Pne D n (kT i0)).
        split; [apply kle_refl0 | split; [| split]].
        -- split; [exact mn |]. intros j kN Lj LN.
           apply (nfLx_ne True D n (tsort (kT i0)) kn (tsort j) kN ne Logic.I).
           ++ split; [apply samecls_notP2; [exact nkn | eapply kle_notP'; [exact LN | apply notP_usort]] |].
              destruct j as [j0|]; [| cbn in Lj; contradiction]. right. exists i0, j0.
              split; [exact Lj | split; apply tyeq_refl, isty_sort, (typ_wf _ _ _ _ Tn)].
           ++ exact (typ_code_move _ _ _ _ _ _ Hn Tn Lj LN).
        -- apply TmC_refl. exists kn. split; [exact s | exact Tn].
        -- apply (proj2 (Rb_spec l _ r _ _ _ _)).
           eapply LRne; [exact w | exact Logic.I | exact (isty_code_move _ _ _ _ Hn Tn) | exact ne | exact nkn
                        | exact mn |].
           intros t; reflexivity.
      * exists n, kP, (Pprop D n).
        split; [apply kle_refl0 | split; [| split]].
        -- split; [exact mn |]. intros j kN Lj LN. destruct j; cbn in Lj; [contradiction |].
           apply (nfLx_ne True D n (tsort kP) kn (tsort kP) kN ne Logic.I).
           ++ split; [apply samecls_notP2; [exact nkn | eapply kle_notP'; [exact LN | apply notP_usort]] |].
              left. apply tyeqk_refl, (typ_isty _ _ _ _ Tn).
           ++ exact (typ_code_move _ _ _ _ _ _ Hn Tn (kle_refl0 _) LN).
        -- apply TmC_refl. exists kn. split; [exact s | exact Tn].
        -- apply (proj2 (Rb_spec l _ r _ _ _ _)).
           eapply LRprop; [exact w | exact (isty_code_move _ _ _ _ Hn Tn) |]. intros t; reflexivity.
  (* neutral types *)
  - intros D N k T0 kn0 P w nk i ne0 nkn0 mN pe HR. pose proof (proj2 w) as Hn. split.
    + intros t T Pt HT iT mT E. apply pe in Pt as (h1 & h2 & h3).
      apply (NeS_reify _ _ _ _ _ h3 iT E).
      apply (HN_ne_base _ _ _ HT nk).
      rewrite <- (HN_eq_head _ _ _ _ _ _ Hn (HNne D N T0 kn0 k nk ne0 nkn0) nk HT nk E).
      exact (neLx_chead _ _ _ _ _ ne0).
    + intros n T kn ne s hT mT E mn. pose proof (ne_TypC _ _ _ _ _ _ ne s E i) as Tn.
      apply pe. split; [exact Tn | split; [exact mn |]]. exact (NeS_self _ _ _ _ _ _ ne s hT mT E mn i).
  (* unit type *)
  - intros D k P w kl pe HR. pose proof (proj2 w) as Hn.
    assert (nk : notP k) by (eapply kle_notP'; [exact kl | exact Logic.I]).
    pose proof (proj1 w) as wD.
    assert (iU0 : isty D tunitT (kT 0)) by exact (decode _ _ _ (ty_unitTform _ wD)).
    split.
    + intros t T Pt HT iT mT E. apply pe in Pt as [h1 h2].
      pose proof (HN_unitT_inv _ _ _ HT nk (HN_eq_head _ _ _ _ _ _ Hn (HNunitT D k nk) nk HT nk E)) as ->.
      exists tstarT. split; [apply nfLx_starT; exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) (ty_starT _ wD)) |].
      split; [exact Logic.I |].
      apply (TmC_cls _ _ _ _ (kT 0)); [exact (kle_samecls _ _ kl) |]. apply TmC_of, unitT_eta.
      exact (TypC_exact _ _ _ _ _ h1 (samecls_sym _ _ (kle_samecls _ _ kl)) iU0).
    + intros n T kn ne s hT mT E mn. apply pe.
      split; [exact (ne_TypC _ _ _ _ _ _ ne s E (LR_isty _ _ _ _ _ _ HR)) | exact mn].
  (* Π *)
  - intros D k kA kB F B PF PG P w nk kl i hn mF mB HF HG pe HR. pose proof (proj2 w) as Hn. split.
    + intros t T Pt HT iT mT E. pose proof (proj1 (pe t) Pt) as (h1 & h2 & h3).
      destruct (HN_pi_inv _ _ _ kA kB F B HT nk (HN_eq_head _ _ _ _ _ _ Hn hn nk HT nk E))
        as (kA' & kB' & F' & B' & -> & iF' & hF' & hB').
      destruct (inj_pi _ _ _ _ _ _ _ _ _ _ _ _ Hn i iT E) as (<- & <- & EF & EB).
      cbn in mT. destruct mT as [mF' mB'].
      pose proof (Wr_wk1 _ _ _ w iF') as w1.
      destruct (HF _ _ w1) as [LF IHF]. destruct (IHF LF) as [_ RflF].
      assert (h0 : PF (evar F' kA :: D) S (tvar 0)).
      { apply (RflF (tvar 0) (wk F') kA).
        - apply neLx_var; [exact (proj1 (Wr_W _ _ _ w1)) | apply look_here].
        - apply samecls_refl.
        - exact (HN_ren _ _ _ hF' _ _ (proj1 w1)).
        - apply mlttS_ren, mF'.
        - apply tyeqk_sym. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) (proj1 w1)).
        - exact Logic.I. }
      destruct (HG _ _ _ w1 h0) as (NB & nNB & eNB & LB & IHB).
      pose proof (h3 _ _ _ w1 h0) as happ.
      pose proof (comps_pi _ _ _ _ _ _ iT) as [TF' TB'].
      pose proof (decode _ _ _ TB') as iB'.
      assert (EB1 : tyeqk (evar F' kA :: D) NB B' kB).
      { eapply tyeqk_trans; [apply tyeqk_sym; exact eNB |].
        pose proof (tyeqk_body _ _ _ _ _ _ _ _ _ EB w1 (typ_of_el _ _ _ _ _ _ LF h0)) as Eb.
        rewrite (inst1_upS_var0 B), (inst1_upS_var0 B') in Eb. rewrite (inst1_upS_var0 B). exact Eb. }
      destruct (proj1 (IHB LB) _ B' happ hB' iB' mB' EB1) as (vb & nvb & mvb & Evb).
      exists (tlam kB F' vb).
      assert (Tv : typ D (tlam kB F' vb) (tpi kA kB F' B') (kpi kA kB))
        by (apply ty_lam; [exact iF' | exact (nfLx_typ _ _ _ _ _ nvb)]).
      split; [apply nfLx_lam; [exact nvb | exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) Tv)] |].
      split; [cbn; split; assumption |].
      apply (TmC_cls _ _ _ _ (kpi kA kB)); [exact (kle_samecls _ _ kl) |]. apply TmC_of.
      pose proof (isty_pi_comp _ _ _ _ _ _ iT) as iTc.
      apply pi_eta; [exact iF' | exact (TypC_to _ _ _ _ _ _ h1 E (samecls_sym _ _ (kle_samecls _ _ kl)) iTc)
                    | exact Tv |].
      apply (eq_trans _ _ vb).
      * exact (TmC_exact _ _ _ _ _ _ Evb (samecls_refl _) iB').
      * apply eq_sym. change (wk (tlam kB F' vb)) with (tlam kB (ren S F') (ren (upr S) vb)).
        pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ iF' (proj1 w1)) (proj1 w1)) as w2.
        pose proof (pi_beta _ _ _ _ (tvar 0) _ _ (ren_typ _ _ _ _ _ _ (nfLx_typ _ _ _ _ _ nvb) w2)) as Hb.
        rewrite !inst1_upS_var0 in Hb. apply Hb.
        apply ty_var; [exact (proj1 (Wr_W _ _ _ w1)) | apply look_here].
    + intros n T0 kn ne s hT mT E mn.
      assert (nkn : notP kn) by (eapply samecls_notP; [apply samecls_sym, s | exact nk]).
      pose proof (neLx_typ _ _ _ _ _ ne) as Tn. pose proof (typ_isty _ _ _ _ Tn) as iT0.
      apply pe. split; [exact (ne_TypC _ _ _ _ _ _ ne s E i) | split; [exact mn |]].
      destruct (HN_pi_inv _ _ _ kA kB F B hT nkn (Logic.eq_sym (HN_eq_head _ _ _ _ _ _ Hn hT nkn hn nk E)))
        as (kA' & kB' & F0 & B0 & -> & iF0 & hF0 & hB0).
      destruct (inj_pi _ _ _ _ _ _ _ _ _ _ _ _ Hn i iT0 (tyeqk_sym _ _ _ _ E)) as (<- & <- & EF & EB).
      cbn in mT. destruct mT as [mF0 mB0].
      intros D' r a w' ha.
      destruct (HF _ _ w') as [LF IHF]. destruct (IHF LF) as [RfyF _].
      pose proof (proj1 w') as wr. pose proof (proj2 w') as Hn'.
      destruct (RfyF a (ren r F0) ha (HN_ren _ _ _ hF0 _ _ wr) (ren_isty _ _ _ _ _ iF0 wr) (mlttS_ren _ _ mF0)
                  (tyeqk_wren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) w')) as (va & nva & mva & Eva).
      destruct (HG _ _ _ w' ha) as (NB & nNB & eNB & LB & IHB). destruct (IHB LB) as [_ RflB].
      pose proof (typ_of_el _ _ _ _ _ _ LF ha) as Ta.
      pose proof (ren_isty _ _ _ _ _ iF0 wr) as iF0r.
      pose proof (TmC_exact _ _ _ _ _ _ Eva (samecls_refl _) iF0r) as Eva'.
      pose proof (comps_pi _ _ _ _ _ _ iT0) as [_ TB0].
      pose proof (wren_up_isty _ _ _ _ _ iF0r wr) as wup.
      pose proof (decode _ _ _ (ren_typ _ _ _ _ _ _ TB0 wup)) as iB0r. cbn [ren] in iB0r.
      pose proof (NT_isty _ _ _ nNB) as iNB.
      assert (EBn : tyeq D' (inst1 (ren (upr r) B0) va) NB kB).
      { apply (tyeqk_exact _ _ _ _ Hn').
        - exact (isty_subst _ _ _ _ _ _ iB0r (nfLx_typ _ _ _ _ _ nva)).
        - exact iNB.
        - eapply tyeqk_trans; [apply (tyeqk_of _ _ _ kB); [apply samecls_refl
                                 | exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eva') iB0r)] |].
          eapply tyeqk_trans; [| exact eNB].
          apply tyeqk_sym. exact (tyeqk_body _ _ _ _ _ _ _ _ _ EB w' Ta). }
      assert (Tn' : typ D' (ren r n) (tpi kA kB (ren r F0) (ren (upr r) B0)) (kpi kA kB)).
      { pose proof (ren_typ _ _ _ _ _ _ Tn wr) as X. cbn [ren] in X.
        apply (typ_to _ _ _ _ _ _ X); [apply tyeqk_refl, (typ_isty _ _ _ _ X) | |].
        - eapply samecls_trans; [exact s | apply samecls_sym, kle_samecls, kl].
        - exact (isty_pi_comp _ _ _ _ _ _ (typ_isty _ _ _ _ X)). }
      assert (Tapp : typ D' (tapp kB (ren r n) va) NB kB).
      { apply (ty_conv _ _ (inst1 (ren (upr r) B0) va)); [| exact EBn].
        apply (ty_app _ _ _ (ren r F0) _ kA kB); [exact Tn' | exact (nfLx_typ _ _ _ _ _ nva) | exact iB0r]. }
      assert (Pva : PG D' r a (tapp kB (ren r n) va)).
      { apply (RflB (tapp kB (ren r n) va) NB kB).
        - apply (neLx_app True D' kn kA kB (ren r n) va (ren r F0) (ren (upr r) B0) NB).
          + pose proof (proj2 (nfLx_ren True) _ _ _ _ ne _ _ wr) as X. cbn [ren] in X. exact X.
          + exact nva.
          + exact (proj1 nNB).
          + exact EBn.
          + exact Tapp.
        - apply samecls_refl.
        - exact (NT_HN _ _ _ nNB).
        - exact (proj2 nNB).
        - exact (tyeqk_refl _ _ _ iNB).
        - cbn. split; [apply mlttS_ren, mn | exact mva]. }
      apply (R_clos _ _ _ _ _ LB _ _ Pva).
      * apply TmC_of. apply (eq_conv _ _ _ (inst1 (ren (upr r) B0) va)); [| exact EBn].
        apply (cong_app _ _ _ _ _ (ren r F0) _ kA kB); [exact (eq_refl' _ _ _ _ Tn') | exact (eq_sym _ _ _ _ _ Eva') | exact iB0r].
      * cbn. split; [apply mlttS_ren, mn | exact (proj2 (LR_el _ _ _ _ _ _ _ LF ha))].
  (* Σ *)
  - intros D k kA kB F B PF PG P w nk kl i hn mF mB HF HG pe HR. pose proof (proj2 w) as Hn. split.
    + intros t T Pt HT iT mT E. pose proof (proj1 (pe t) Pt) as (h1 & h2 & h3).
      destruct (HN_sig_inv _ _ _ kA kB F B HT nk (HN_eq_head _ _ _ _ _ _ Hn hn nk HT nk E))
        as (kA' & kB' & F' & B' & -> & iF' & hF' & hB').
      destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ Hn i iT E) as (<- & <- & EF & EB).
      cbn in mT. destruct mT as [mF' mB'].
      pose proof (Wr_id _ w) as wid.
      destruct (HF _ _ wid) as [LF IHF]. destruct (IHF LF) as [RfyF _].
      destruct (h3 _ _ wid) as [p1 p2]. rewrite ren_id' in p1, p2.
      assert (EF1 : tyeqk D (ren (fun n => n) F) F' kA) by (rewrite ren_id'; exact (tyeqk_of_tmeq _ _ _ _ EF)).
      destruct (RfyF _ F' p1 hF' iF' mF' EF1) as (v1 & nv1 & mv1 & E1).
      destruct (HG _ _ _ wid p1) as (NB & nNB & eNB & LB & IHB). destruct (IHB LB) as [RfyB _].
      pose proof (NT_isty _ _ _ nNB) as iNB.
      destruct (RfyB _ NB p2 (NT_HN _ _ _ nNB) iNB (proj2 nNB) (tyeqk_refl _ _ _ iNB)) as (v2 & nv2 & mv2 & E2).
      pose proof (comps_sig _ _ _ _ _ _ iT) as [TF' TB'].
      pose proof (decode _ _ _ TB') as iB'.
      pose proof (typ_of_el _ _ _ _ _ _ LF p1) as Tf0.
      pose proof (TmC_exact _ _ _ _ _ _ E1 (samecls_refl _) iF') as E1'.
      assert (EBt : tyeq D (inst1 B' (tfst kA kB t)) NB kB).
      { apply (tyeqk_exact _ _ _ _ Hn).
        - exact (isty_subst _ _ _ _ _ _ iB' (tmeq_typ_l _ _ _ _ _ E1')).
        - exact iNB.
        - pose proof (tyeqk_body _ _ _ _ _ _ _ _ _ EB wid Tf0) as Eb. rewrite (ren_upr_id0 B), (ren_upr_id0 B') in Eb. rewrite (ren_upr_id0 B) in eNB.
          eapply tyeqk_trans; [apply tyeqk_sym; exact Eb | exact eNB]. }
      assert (EBv : tyeq D (inst1 B' v1) NB kB).
      { eapply tyeq_trans; [| exact EBt]. exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ E1') iB'). }
      pose proof (nfLx_typ _ _ _ _ _ nv1) as Tv1. pose proof (nfLx_typ _ _ _ _ _ nv2) as Tv2.
      assert (Tv : typ D (tpair kA kB v1 v2) (tsig kA kB F' B') (ksig kA kB)).
      { apply ty_pair; [exact iF' | exact iB' | exact Tv1 | apply (ty_conv _ _ NB); [exact Tv2 | apply tyeq_sym, EBv]]. }
      exists (tpair kA kB v1 v2).
      split; [apply (nfLx_pair True D k kA kB F' B' v1 v2 NB nv1 (proj1 nNB) EBv nv2);
              exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) Tv) |].
      split; [cbn; split; assumption |].
      apply (TmC_cls _ _ _ _ (ksig kA kB)); [exact (kle_samecls _ _ kl) |]. apply TmC_of.
      pose proof (isty_sig_comp _ _ _ _ _ _ iT) as iTc.
      pose proof (TypC_to _ _ _ _ _ _ h1 E (samecls_sym _ _ (kle_samecls _ _ kl)) iTc) as Tt.
      apply (eq_trans _ _ (tpair kA kB (tfst kA kB t) (tsnd kA kB t))); [apply sig_eta; assumption |].
      apply cong_pair; [exact iF' | exact iB' | exact E1' |].
      apply (eq_conv _ _ _ NB); [| apply tyeq_sym, EBt]. exact (TmC_exact _ _ _ _ _ _ E2 (samecls_refl _) iNB).
    + intros n T0 kn ne s hT mT E mn.
      assert (nkn : notP kn) by (eapply samecls_notP; [apply samecls_sym, s | exact nk]).
      pose proof (neLx_typ _ _ _ _ _ ne) as Tn. pose proof (typ_isty _ _ _ _ Tn) as iT0.
      apply pe. split; [exact (ne_TypC _ _ _ _ _ _ ne s E i) | split; [exact mn |]].
      destruct (HN_sig_inv _ _ _ kA kB F B hT nkn (Logic.eq_sym (HN_eq_head _ _ _ _ _ _ Hn hT nkn hn nk E)))
        as (kA' & kB' & F0 & B0 & -> & iF0 & hF0 & hB0).
      destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ Hn i iT0 (tyeqk_sym _ _ _ _ E)) as (<- & <- & EF & EB).
      cbn in mT. destruct mT as [mF0 mB0].
      intros D' r w'.
      destruct (HF _ _ w') as [LF IHF]. destruct (IHF LF) as [_ RflF].
      pose proof (proj1 w') as wr. pose proof (proj2 w') as Hn'.
      pose proof (ren_isty _ _ _ _ _ iF0 wr) as iF0r.
      pose proof (comps_sig _ _ _ _ _ _ iT0) as [_ TB0].
      pose proof (wren_up_isty _ _ _ _ _ iF0r wr) as wup.
      pose proof (decode _ _ _ (ren_typ _ _ _ _ _ _ TB0 wup)) as iB0r. cbn [ren] in iB0r.
      assert (Tn' : typ D' (ren r n) (tsig kA kB (ren r F0) (ren (upr r) B0)) (ksig kA kB)).
      { pose proof (ren_typ _ _ _ _ _ _ Tn wr) as X. cbn [ren] in X.
        apply (typ_to _ _ _ _ _ _ X); [apply tyeqk_refl, (typ_isty _ _ _ _ X) | |].
        - eapply samecls_trans; [exact s | apply samecls_sym, kle_samecls, kl].
        - exact (isty_sig_comp _ _ _ _ _ _ (typ_isty _ _ _ _ X)). }
      pose proof (proj2 (nfLx_ren True) _ _ _ _ ne _ _ wr) as ner. cbn [ren] in ner.
      assert (Tf : typ D' (tfst kA kB (ren r n)) (ren r F0) kA) by (apply ty_fst with (B := ren (upr r) B0); assumption).
      assert (nf : neLx True D' (tfst kA kB (ren r n)) (ren r F0) kA).
      { exact (neLx_fst True D' kn kA kB (ren r n) (ren r F0) (ren (upr r) B0) ner Tf). }
      assert (p1 : PF D' r (tfst kA kB (ren r n))).
      { apply (RflF _ (ren r F0) kA nf (samecls_refl _) (HN_ren _ _ _ hF0 _ _ wr) (mlttS_ren _ _ mF0)).
        - apply tyeqk_sym. exact (tyeqk_wren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) w').
        - cbn. apply mlttS_ren, mn. }
      split; [exact p1 |].
      destruct (HG _ _ _ w' p1) as (NB & nNB & eNB & LB & IHB). destruct (IHB LB) as [_ RflB].
      pose proof (NT_isty _ _ _ nNB) as iNB.
      pose proof (typ_of_el _ _ _ _ _ _ LF p1) as Ta.
      assert (EBn : tyeq D' (inst1 (ren (upr r) B0) (tfst kA kB (ren r n))) NB kB).
      { apply (tyeqk_exact _ _ _ _ Hn'); [exact (isty_subst _ _ _ _ _ _ iB0r Tf) | exact iNB |].
        eapply tyeqk_trans; [| exact eNB]. apply tyeqk_sym. exact (tyeqk_body _ _ _ _ _ _ _ _ _ EB w' Ta). }
      apply (RflB (tsnd kA kB (ren r n)) NB kB).
      * apply (neLx_snd True D' kn kA kB (ren r n) (ren r F0) (ren (upr r) B0) NB ner (proj1 nNB) EBn).
        apply (ty_conv _ _ (inst1 (ren (upr r) B0) (tfst kA kB (ren r n)))); [| exact EBn].
        apply (ty_snd _ (ren r F0)); [exact Tn' | exact iF0r | exact iB0r].
      * apply samecls_refl.
      * exact (NT_HN _ _ _ nNB).
      * exact (proj2 nNB).
      * exact (tyeqk_refl _ _ _ iNB).
      * cbn. apply mlttS_ren, mn.
  (* sums *)
  - intros D k k0 A1 A2 P1 P2 P w nk s0 kl i hn m1 m2 L1 IH1 L2 IH2 pe HR. pose proof (proj2 w) as Hn. split.
    + intros t T Pt HT iT mT E. pose proof (proj1 (pe t) Pt) as (h1 & h2 & h3).
      destruct (HN_sum_inv _ _ _ k0 A1 A2 HT nk (HN_eq_head _ _ _ _ _ _ Hn hn nk HT nk E))
        as (k0' & A1' & A2' & -> & hA1' & hA2').
      destruct (inj_sum _ _ _ _ _ _ _ _ _ _ Hn i iT E) as (<- & EA1 & EA2).
      cbn in mT. destruct mT as (_ & mA1' & mA2').
      destruct (comps_sum _ _ _ _ _ iT) as (_ & TA1' & TA2').
      pose proof (decode _ _ _ TA1') as iA1'. pose proof (decode _ _ _ TA2') as iA2'.
      pose proof (kle_samecls _ _ kl) as sk.
      destruct h3 as [(a & Pa & Ea) | [(b & Pb & Eb) | Ne]].
      * destruct (proj1 (IH1 L1) a A1' Pa hA1' iA1' mA1' (tyeqk_of_tmeq _ _ _ _ EA1)) as (va & nva & mva & Eva).
        pose proof (TmC_exact _ _ _ _ _ _ Eva (samecls_refl _) iA1') as Eva'.
        assert (Tv : typ D (tinl k0 va) (tsum k0 A1' A2') k0)
          by (apply ty_inl; [exact s0 | exact iA2' | exact (nfLx_typ _ _ _ _ _ nva)]).
        exists (tinl k0 va). split; [apply nfLx_inl; [exact nva | exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) Tv)] |].
        split; [cbn; split; assumption |].
        eapply TmC_trans; [exact (TmC_of _ _ _ _ _ (TmC_to _ _ _ _ _ _ _ Ea E (samecls_refl _) iT)) |].
        apply (TmC_cls _ _ _ _ k0 _ sk). apply TmC_of. apply cong_inl; [exact s0 | exact iA2' | exact Eva'].
      * destruct (proj1 (IH2 L2) b A2' Pb hA2' iA2' mA2' (tyeqk_of_tmeq _ _ _ _ EA2)) as (vb & nvb & mvb & Evb).
        pose proof (TmC_exact _ _ _ _ _ _ Evb (samecls_refl _) iA2') as Evb'.
        assert (Tv : typ D (tinr k0 vb) (tsum k0 A1' A2') k0)
          by (apply ty_inr; [exact s0 | exact iA1' | exact (nfLx_typ _ _ _ _ _ nvb)]).
        exists (tinr k0 vb). split; [apply nfLx_inr; [exact nvb | exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) Tv)] |].
        split; [cbn; split; assumption |].
        eapply TmC_trans; [exact (TmC_of _ _ _ _ _ (TmC_to _ _ _ _ _ _ _ Eb E (samecls_refl _) iT)) |].
        apply (TmC_cls _ _ _ _ k0 _ sk). apply TmC_of. apply cong_inr; [exact s0 | exact iA1' | exact Evb'].
      * apply (NeS_reify _ _ _ _ _ Ne iT E). exact Logic.I.
    + intros n T kn ne s hT mT E mn. pose proof (ne_TypC _ _ _ _ _ _ ne s E i) as Tn.
      apply pe. split; [exact Tn | split; [exact mn | right; right]]. exact (NeS_self _ _ _ _ _ _ ne s hT mT E mn i).
  (* identity types *)
  - intros D k kA A0 a b PA P w nk kl i hn m0 ma mb L0 IH0 pa pb pe HR. pose proof (proj2 w) as Hn. split.
    + intros t T Pt HT iT mT E. pose proof (proj1 (pe t) Pt) as (h1 & h2 & h3).
      destruct (HN_id_inv _ _ _ kA A0 a b HT nk (HN_eq_head _ _ _ _ _ _ Hn hn nk HT nk E))
        as (kA' & A0' & a' & b' & -> & hA0').
      destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ Hn i iT E) as (<- & EA0 & Ea & Eb).
      cbn in mT. destruct mT as (mA0' & ma' & mb').
      destruct (comps_id _ _ _ _ _ _ iT) as (TA0' & Ta' & Tb').
      pose proof (decode _ _ _ TA0') as iA0'.
      destruct h3 as [(x & Px & Ex) | Ne].
      * destruct (proj1 (IH0 L0) x A0' Px hA0' iA0' mA0' (tyeqk_of_tmeq _ _ _ _ EA0)) as (vx & nvx & mvx & Evx).
        pose proof (TmC_exact _ _ _ _ _ _ Evx (samecls_refl _) iA0') as Evx'.
        pose proof (TmC_to _ _ _ _ _ _ _ Ex E (samecls_refl _) iT) as Ex'.
        destruct (refl_inv _ _ _ _ _ _ _ _ Hn (tmeq_typ_r _ _ _ _ _ Ex')) as (_ & Exa & Exb).
        assert (Eid : tyeq D (tid kA A0' vx vx) (tid kA A0' a' b') (kT (lvl kA))).
        { apply tyeq_decode. apply cong_id; [exact (eq_refl' _ _ _ _ TA0') | |];
            (eapply eq_trans; [apply eq_sym; exact Evx' |]); assumption. }
        assert (Tv : typ D (trefl kA vx) (tid kA A0' a' b') (kT (lvl kA))).
        { apply (ty_conv _ _ (tid kA A0' vx vx)); [apply ty_refl; [exact iA0' | exact (nfLx_typ _ _ _ _ _ nvx)] | exact Eid]. }
        exists (trefl kA vx). split; [apply nfLx_refl; [exact nvx | exact (typ_kleq _ _ _ _ _ (kle_kleq _ _ kl) Tv)] |].
        split; [cbn; exact mvx |].
        apply TmC_of. eapply eq_trans; [exact Ex' |].
        apply (tmeq_kleq _ _ _ _ _ _ (kle_kleq _ _ kl)).
        apply (eq_conv _ _ _ (tid kA A0' x x)).
        -- apply cong_refl; [exact iA0' | exact Evx'].
        -- apply tyeq_decode, cong_id; [exact (eq_refl' _ _ _ _ TA0') | exact Exa | exact Exb].
      * apply (NeS_reify _ _ _ _ _ Ne iT E). exact Logic.I.
    + intros n T kn ne s hT mT E mn. pose proof (ne_TypC _ _ _ _ _ _ ne s E i) as Tn.
      apply pe. split; [exact Tn | split; [exact mn | right]]. exact (NeS_self _ _ _ _ _ _ ne s hT mT E mn i).
Qed.

Print Assumptions RR.
