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
