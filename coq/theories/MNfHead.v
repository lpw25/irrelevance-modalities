(** * Neutral normal forms of eliminations, for the second pass of layer e.

    Given a neutral whose inferred type is equal to a [Π] (resp. [∀], [Σ],
    [○]) type, its inferred type reduces to the same former (by layer-e
    injectivity, first pass), so eliminating it gives a neutral with a
    normal form. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NEInv NNfE NNfEDet NNfEAux NNfERen NNfESound MLRe MNf.

(** A type's weak-head normal form is reached at any of its (non-prop) sorts. *)
Lemma redTy_at G T X k : haspred G Pe -> notP k -> isty G T k -> reds phe T X -> whnf phe X -> redTy G T X k.
Proof.
  intros Hp Hk Hi R HX. destruct (e_LR0 _ _ _ Hp Hi) as (l & P0 & _ & X0 & _).
  revert Hp Hk Hi R HX. destruct X0; intros Hp Hk Hi R HX; [cbn in Hk; contradiction | ..].
  all: match goal with r : redTy _ _ ?W _ |- _ =>
         assert (EW : W = X) by (eapply reds_whnf_det; [exact (proj1 r) | | exact R | exact HX];
                                 first [ apply canonical_whnf; exact I
                                       | match goal with n0 : neutral phe _ |- _ => exact (proj1 n0) end ]);
         subst; exact r end.
Qed.

Lemma tyeqc_split G T A i : tyeqc G T A -> exists M, i <= M /\ tyeq G T A (kT M).
Proof. intros [m E]. exists (max m i). split; [lia|]. eapply tyeq_liftT_le; [| exact E]. lia. Qed.

Ltac head_start Hk R :=
  match type of Hk with rel ?k =>
    destruct k as [i| |]; [| contradiction | contradiction] end.

Section Heads.
  Variables (D : ctx) (Hp : haspred D Pe).

  Lemma ne_head_pi A k kA kB F B n : rel k -> redTy D A (tpi kA kB F B) k -> neNf D n A ->
    exists vn T kn F' B', nfneE D n vn T kn /\ rel kn /\ redTy D T (tpi kA kB F' B') kn /\
      typ D n (tpi kA kB F' B') (kpi kA kB) /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hk R (vn & T & kn & Hn & Hkn & Hc). destruct k as [i| |]; try contradiction.
    destruct (tyeqc_split _ _ _ i Hc) as (M & HM & E).
    pose proof (redTy_liftT_le _ _ _ i M HM R) as RA.
    destruct (e_inv_pi _ _ _ (kT M) _ _ _ _ Hp I (tyeq_sym _ _ _ _ E) RA) as (F' & B' & RT & EF & Hpw).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_pi _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (Hkle & HF' & HB').
    exists vn, T, kn, F', B'. split; [exact Hn|]. split; [exact Hkn|]. split; [exact RTn|].
    split; [|split; assumption].
    eapply typ_lower; [exact (kle_kleq0 _ _ Hkle) | exact (isty_pi_e _ _ _ _ _ Hp HF' HB') |].
    eapply ty_conv; [exact Tn | exact (proj2 (proj2 (proj2 RTn)))].
  Qed.

  Lemma ne_head_fall A k i kB F B n : rel k -> redTy D A (tfall i kB F B) k -> neNf D n A ->
    exists vn T kn F' B', nfneE D n vn T kn /\ rel kn /\ redTy D T (tfall i kB F' B') kn /\
      typ D n (tfall i kB F' B') (kpi (kG i) kB) /\ tyeq D F F' (kG i) /\ Pointwise D F B B' (kG i) kB.
  Proof.
    intros Hk R (vn & T & kn & Hn & Hkn & Hc). destruct k as [j| |]; try contradiction.
    destruct (tyeqc_split _ _ _ j Hc) as (M & HM & E).
    pose proof (redTy_liftT_le _ _ _ j M HM R) as RA.
    destruct (e_inv_fall _ _ _ (kT M) _ _ _ _ Hp I (tyeq_sym _ _ _ _ E) RA) as (F' & B' & RT & EF & Hpw).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_fall _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (Hkle & HF' & HB').
    exists vn, T, kn, F', B'. split; [exact Hn|]. split; [exact Hkn|]. split; [exact RTn|].
    split; [|split; assumption].
    eapply typ_lower; [exact (kle_kleq0 _ _ Hkle) | exact (isty_fall_e _ _ _ _ _ Hp HF' HB') |].
    eapply ty_conv; [exact Tn | exact (proj2 (proj2 (proj2 RTn)))].
  Qed.

  Lemma ne_head_sig A k kA kB F B n : rel k -> redTy D A (tsig kA kB F B) k -> neNf D n A ->
    exists vn T kn F' B', nfneE D n vn T kn /\ rel kn /\ redTy D T (tsig kA kB F' B') kn /\
      typ D n (tsig kA kB F' B') (ksig kA kB) /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hk R (vn & T & kn & Hn & Hkn & Hc). destruct k as [i| |]; try contradiction.
    destruct (tyeqc_split _ _ _ i Hc) as (M & HM & E).
    pose proof (redTy_liftT_le _ _ _ i M HM R) as RA.
    destruct (e_inv_sig _ _ _ (kT M) _ _ _ _ Hp I (tyeq_sym _ _ _ _ E) RA) as (F' & B' & RT & EF & Hpw).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (Hkle & HF' & HB').
    exists vn, T, kn, F', B'. split; [exact Hn|]. split; [exact Hkn|]. split; [exact RTn|].
    split; [|split; assumption].
    eapply typ_lower; [exact (kle_kleq0 _ _ Hkle) | exact (isty_sig_e _ _ _ _ _ Hp HF' HB') |].
    eapply ty_conv; [exact Tn | exact (proj2 (proj2 (proj2 RTn)))].
  Qed.

  Lemma ne_head_open A k P k0 A0 n : rel k -> redTy D A (topen P k0 A0) k -> neNf D n A ->
    exists vn T kn A0', nfneE D n vn T kn /\ rel kn /\ redTy D T (topen P k0 A0') kn /\
      typ D n (topen P k0 A0') k0 /\ tyeq D A0 A0' k0.
  Proof.
    intros Hk R (vn & T & kn & Hn & Hkn & Hc). destruct k as [i| |]; try contradiction.
    destruct (tyeqc_split _ _ _ i Hc) as (M & HM & E).
    pose proof (redTy_liftT_le _ _ _ i M HM R) as RA.
    destruct (e_inv_open _ _ _ (kT M) _ _ _ Hp I (tyeq_sym _ _ _ _ E) RA) as (A0' & RT & E0).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_open _ _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (Hkle & HA0').
    exists vn, T, kn, A0'. split; [exact Hn|]. split; [exact Hkn|]. split; [exact RTn|].
    split; [|assumption].
    eapply typ_lower; [exact (kle_kleq0 _ _ Hkle) | exact (isty_open_e _ _ _ _ Hp HA0') |].
    eapply ty_conv; [exact Tn | exact (proj2 (proj2 (proj2 RTn)))].
  Qed.
End Heads.

(** Related neutrals are declaratively equal (soundness of normal forms). *)
Lemma neNf2_tmeq D n m A k : haspred D Pe -> neNf2 D n m A -> isty D A k -> rel k -> tmeq D n m A k.
Proof.
  intros Hp (v & T & kn & T2 & kn2 & Hn & Hkn & Hc & Hm & _ & _) HA Hk.
  destruct (proj2 (proj2 nf_sound) _ _ _ _ _ Hn Hp _ _ _ Hm) as (_ & _ & E).
  exact (tmeq_tyeqc2 _ _ _ _ _ _ _ Hkn Hk E Hc HA).
Qed.

Section Elims.
  Variables (D : ctx) (Hp : haspred D Pe).

  Lemma neNf_app A k kA kB F B n a va : rel k -> redTy D A (tpi kA kB F B) k -> neNf D n A ->
    nfE D a F kA va -> rel kB -> neNf D (tapp kB n a) (inst1 B a).
  Proof.
    intros Hk R Hn Ha HkB.
    destruct (ne_head_pi _ Hp _ _ _ _ _ _ _ Hk R Hn) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    exists (tapp kB vn va), (inst1 B' a), kB. split; [eapply nfneE_app; [exact Hnn | exact Hkn | exact RT | exact Tn |
      exact (nfE_conv _ _ _ _ _ _ Ha Hp EF)] |]. split; [exact HkB|].
    apply (tyeqc_rel _ _ _ kB HkB). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw (nfE_typ _ _ _ _ _ Ha)).
  Qed.

  Lemma neNf2_app A k kA kB F B n m a b va : rel k -> redTy D A (tpi kA kB F B) k -> neNf2 D n m A ->
    nfE D a F kA va -> nfE D b F kA va -> rel kB -> isty (evar F kA :: D) B kB ->
    neNf2 D (tapp kB n a) (tapp kB m b) (inst1 B a).
  Proof.
    intros Hk R H2 Ha Hb HkB HB. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_pi _ Hp _ _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (ne_head_pi _ Hp _ _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & Fm & Bm & Hmm & Hknm & RTm & Tm' & EFm & Hpwm).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    pose proof (nfE_sound _ _ _ _ _ _ Hp Ha Hb) as Eab.
    exists (tapp kB v va), (inst1 B' a), kB, (inst1 Bm b), kB.
    split; [eapply nfneE_app; [exact Hnn | exact Hkn | exact RT | exact Tn | exact (nfE_conv _ _ _ _ _ _ Ha Hp EF)]|].
    split; [exact HkB|].
    split; [apply (tyeqc_rel _ _ _ kB HkB); apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpw (nfE_typ _ _ _ _ _ Ha))|].
    split; [eapply nfneE_app; [exact Hmm | exact Hknm | exact RTm | exact Tm' | exact (nfE_conv _ _ _ _ _ _ Hb Hp EFm)]|].
    split; [exact HkB|]. apply (tyeqc_rel _ _ _ kB HkB).
    eapply tyeq_trans; [apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpwm (nfE_typ _ _ _ _ _ Hb))|].
    exact (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) (Typing.eq_sym _ _ _ _ _ Eab)).
  Qed.

  Lemma neNf_inst A k i kB F B n a : rel k -> redTy D A (tfall i kB F B) k -> neNf D n A ->
    typ D a F (kG i) -> rel kB -> neNf D (tinst kB n a) (inst1 B a).
  Proof.
    intros Hk R Hn Ta HkB.
    destruct (ne_head_fall _ Hp _ _ _ _ _ _ _ Hk R Hn) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    exists (tinst kB vn tstar), (inst1 B' a), kB.
    split; [eapply nfneE_inst; [exact Hnn | exact Hkn | exact RT | exact Tn | exact (ty_conv _ _ _ _ _ Ta EF)]|].
    split; [exact HkB|]. apply (tyeqc_rel _ _ _ kB HkB). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta).
  Qed.

  Lemma neNf2_inst A k i kB F B n m a b : rel k -> redTy D A (tfall i kB F B) k -> neNf2 D n m A ->
    typ D a F (kG i) -> typ D b F (kG i) -> rel kB -> isty (evar F (kG i) :: D) B kB ->
    neNf2 D (tinst kB n a) (tinst kB m b) (inst1 B a).
  Proof.
    intros Hk R H2 Ta Tb HkB HB. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_fall _ Hp _ _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (ne_head_fall _ Hp _ _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & Fm & Bm & Hmm & Hknm & RTm & Tm' & EFm & Hpwm).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    pose proof (ghost_irr _ _ _ _ _ Hp (e_typ_isty _ _ _ _ Hp Ta) Ta Tb) as Eab.
    exists (tinst kB v tstar), (inst1 B' a), kB, (inst1 Bm b), kB.
    split; [eapply nfneE_inst; [exact Hnn | exact Hkn | exact RT | exact Tn | exact (ty_conv _ _ _ _ _ Ta EF)]|].
    split; [exact HkB|].
    split; [apply (tyeqc_rel _ _ _ kB HkB); apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpw Ta)|].
    split; [eapply nfneE_inst; [exact Hmm | exact Hknm | exact RTm | exact Tm' | exact (ty_conv _ _ _ _ _ Tb EFm)]|].
    split; [exact HkB|]. apply (tyeqc_rel _ _ _ kB HkB).
    eapply tyeq_trans; [apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpwm Tb)|].
    exact (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) (Typing.eq_sym _ _ _ _ _ Eab)).
  Qed.

  Lemma neNf_fst A k kA kB F B n : rel k -> redTy D A (tsig kA kB F B) k -> neNf D n A -> rel kA ->
    neNf D (tfst kA kB n) F.
  Proof.
    intros Hk R Hn HkA.
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R Hn) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    exists (tfst kA kB vn), F', kA. split; [eapply nfneE_fst; eassumption|]. split; [exact HkA|].
    apply (tyeqc_rel _ _ _ kA HkA). apply tyeq_sym. exact EF.
  Qed.

  Lemma neNf2_fst A k kA kB F B n m : rel k -> redTy D A (tsig kA kB F B) k -> neNf2 D n m A -> rel kA ->
    neNf2 D (tfst kA kB n) (tfst kA kB m) F.
  Proof.
    intros Hk R H2 HkA. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & Fm & Bm & Hmm & Hknm & RTm & Tm' & EFm & Hpwm).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    exists (tfst kA kB v), F', kA, Fm, kA.
    split; [eapply nfneE_fst; eassumption|]. split; [exact HkA|].
    split; [apply (tyeqc_rel _ _ _ kA HkA); apply tyeq_sym; exact EF|].
    split; [eapply nfneE_fst; eassumption|]. split; [exact HkA|].
    apply (tyeqc_rel _ _ _ kA HkA); apply tyeq_sym; exact EFm.
  Qed.

  Lemma neNf_snd A k kA kB F B n : rel k -> redTy D A (tsig kA kB F B) k -> neNf D n A -> rel kB ->
    neNf D (tsnd kA kB n) (inst1 B (tfst kA kB n)).
  Proof.
    intros Hk R Hn HkB.
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R Hn) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT) as (_ & HF' & HB').
    pose proof (ty_conv _ _ _ _ _ (ty_fst _ _ _ _ _ _ Tn HF' HB') (tyeq_sym _ _ _ _ EF)) as Tf.
    exists (tsnd kA kB vn), (inst1 B' (tfst kA kB n)), kB. split; [eapply nfneE_snd; eassumption|].
    split; [exact HkB|]. apply (tyeqc_rel _ _ _ kB HkB). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  Qed.

  Lemma neNf2_snd A k kA kB F B n m : rel k -> redTy D A (tsig kA kB F B) k -> neNf2 D n m A -> rel kB ->
    isty (evar F kA :: D) B kB -> rel kA ->
    neNf2 D (tsnd kA kB n) (tsnd kA kB m) (inst1 B (tfst kA kB n)).
  Proof.
    intros Hk R H2 HkB HB HkA. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & Fm & Bm & Hmm & Hknm & RTm & Tm' & EFm & Hpwm).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT) as (_ & HF' & HB').
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hknm) RTm) as (_ & HFm & HBm).
    pose proof (ty_conv _ _ _ _ _ (ty_fst _ _ _ _ _ _ Tn HF' HB') (tyeq_sym _ _ _ _ EF)) as Tf.
    pose proof (ty_conv _ _ _ _ _ (ty_fst _ _ _ _ _ _ Tm' HFm HBm) (tyeq_sym _ _ _ _ EFm)) as Tfm.
    pose proof (neNf2_tmeq _ _ _ _ _ Hp (neNf2_fst _ _ _ _ _ _ _ _ Hk R H2 HkA) (e_typ_isty _ _ _ _ Hp Tf) HkA) as Efst.
    exists (tsnd kA kB v), (inst1 B' (tfst kA kB n)), kB, (inst1 Bm (tfst kA kB m)), kB.
    split; [eapply nfneE_snd; eassumption|]. split; [exact HkB|].
    split; [apply (tyeqc_rel _ _ _ kB HkB); apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpw Tf)|].
    split; [eapply nfneE_snd; eassumption|]. split; [exact HkB|]. apply (tyeqc_rel _ _ _ kB HkB).
    eapply tyeq_trans; [apply tyeq_sym; exact (body_at _ _ _ _ _ _ _ Hpwm Tfm)|].
    exact (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) (Typing.eq_sym _ _ _ _ _ Efst)).
  Qed.

  Lemma neNf_unbox A k P k0 A0 n : rel k -> redTy D A (topen P k0 A0) k -> neNf D n A -> rel k0 ->
    neNf D (tunbox P n) A0.
  Proof.
    intros Hk R Hn Hk0. destruct (ne_head_open _ Hp _ _ _ _ _ _ Hk R Hn) as (vn & T & kn & A0' & Hnn & Hkn & RT & Tn & E0).
    exists (tunbox P vn), A0', k0. split; [eapply nfneE_unbox; eassumption|]. split; [exact Hk0|].
    apply (tyeqc_rel _ _ _ k0 Hk0). apply tyeq_sym. exact E0.
  Qed.

  Lemma neNf2_unbox A k P k0 A0 n m : rel k -> redTy D A (topen P k0 A0) k -> neNf2 D n m A -> rel k0 ->
    neNf2 D (tunbox P n) (tunbox P m) A0.
  Proof.
    intros Hk R H2 Hk0. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_open _ Hp _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & A0' & Hnn & Hkn & RT & Tn & E0).
    destruct (ne_head_open _ Hp _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & A0m & Hmm & Hknm & RTm & Tm' & E0m).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    exists (tunbox P v), A0', k0, A0m, k0.
    split; [eapply nfneE_unbox; eassumption|]. split; [exact Hk0|].
    split; [apply (tyeqc_rel _ _ _ k0 Hk0); apply tyeq_sym; exact E0|].
    split; [eapply nfneE_unbox; eassumption|]. split; [exact Hk0|].
    apply (tyeqc_rel _ _ _ k0 Hk0); apply tyeq_sym; exact E0m.
  Qed.
End Elims.
