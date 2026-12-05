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
    isty (evar F kA :: D) B kB -> tmeq D (tfst kA kB n) (tfst kA kB m) F kA ->
    neNf2 D (tsnd kA kB n) (tsnd kA kB m) (inst1 B (tfst kA kB n)).
  Proof.
    intros Hk R H2 HkB HB Efst. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & F' & B' & Hnn & Hkn & RT & Tn & EF & Hpw).
    destruct (ne_head_sig _ Hp _ _ _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & Fm & Bm & Hmm & Hknm & RTm & Tm' & EFm & Hpwm).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT) as (_ & HF' & HB').
    destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hknm) RTm) as (_ & HFm & HBm).
    pose proof (ty_conv _ _ _ _ _ (ty_fst _ _ _ _ _ _ Tn HF' HB') (tyeq_sym _ _ _ _ EF)) as Tf.
    pose proof (ty_conv _ _ _ _ _ (ty_fst _ _ _ _ _ _ Tm' HFm HBm) (tyeq_sym _ _ _ _ EFm)) as Tfm.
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

(** ** [H] on a neutral proof

    The type inferred for [H] is read off the inferred type of its proof:
    by layer-e inversion it reduces to an identity type of a modal type. *)

Lemma tyeq_id_cong D k A A' a a' b b' : haspred D Pe -> tyeq D A A' k -> tmeq D a a' A k -> tmeq D b b' A k ->
  tyeq D (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof. intros Hp EA Ea Eb. apply tyeq_decode, cong_id; [exact (tyeq_code_e _ _ _ _ Hp EA) | exact Ea | exact Eb]. Qed.

Section HNf.
  Variables (D : ctx) (Hp : haspred D Pe) (P : pred) (A a b : tm).

  Let Hpf : haspred (elock Mflat :: D) Pe := hp_lock Mflat _ _ Hp.

  Lemma H_head k e ve T kn : notP k -> nfneE D e ve T kn -> rel kn ->
    tyeqc D T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) -> isty (elock Mflat :: D) A k ->
    exists X x y X1 A1, redTy D T (tid k X x y) kn /\ redTy D X (tflat k X1) k /\
      redTy (elock Mflat :: D) X1 (topen P k A1) k /\ tyeq (elock Mflat :: D) A A1 k.
  Proof.
    intros Hk Hn Hkn Hc HA. destruct (tyeqc_split _ _ _ 0 Hc) as (M & _ & E).
    pose proof (isty_open_e _ P _ _ Hpf HA) as HO. pose proof (flat_isty_e _ _ _ Hp HO) as HF.
    assert (HI : isty D (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT M))
      by exact (proj2 (e_tyeq_isty _ _ _ _ Hp E)).
    destruct (e_inv_id _ _ _ (kT M) _ _ _ _ Hp I (tyeq_sym _ _ _ _ E) (redTy_refl _ _ _ HI)) as (X & x & y & RT & EX & _ & _).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (e_inv_flat _ _ _ k _ _ Hp Hk EX (redTy_refl _ _ _ HF)) as (X1 & RX & EX1).
    destruct (e_inv_open _ _ _ k _ _ _ Hpf Hk EX1 (redTy_refl _ _ _ HO)) as (A1 & RX1 & EA).
    exists X, x, y, X1, A1. split; [exact RTn|]. split; [exact RX|]. split; assumption.
  Qed.

  Lemma H_nf k e ve T kn va : notP k -> nfneE D e ve T kn -> rel kn ->
    tyeqc D T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ D e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
    typ (elock Mflat :: D) b A k -> nfE (elock Mflat :: D) a A k va ->
    exists T', nfneE D (tH P k a e) (tH P k va ve) T' (kT (lvl k)) /\
      tyeq D T' (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
  Proof.
    intros Hk Hn Hkn Hc Te Tb Ha. pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA.
    destruct (H_head _ _ _ _ _ Hk Hn Hkn Hc HA) as (X & x & y & X1 & A1 & RT & RX & RX1 & EA).
    pose proof (nfE_conv _ _ _ _ _ _ Ha Hpf EA) as Ha1.
    pose proof (proj2 (e_tyeq_isty _ _ _ _ Hpf EA)) as HA1.
    destruct (H_facts _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX RX1 Hc Tb HA1) as (EA1 & Ey).
    exists (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)). split.
    - eapply nfneE_H; eassumption.
    - pose proof (nfE_typ _ _ _ _ _ Ha1) as Ta1.
      apply tyeq_id_cong; [exact Hp | | apply eq_refl'; exact (ty_fint _ _ _ _ HA1 Ta1) |].
      + apply tyeq_decode, cong_flat. exact (tyeq_code_e _ _ _ _ Hpf EA1).
      + eapply Typing.eq_trans; [exact Ey|]. apply eq_refl'. apply ty_fint; [exact HA1|].
        eapply ty_conv; [exact Tb | apply tyeq_sym; exact EA1].
  Qed.

  Lemma HP_nf e ve T kn : nfneE D e ve T kn -> rel kn ->
    tyeqc D T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ D e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: D) b A kP -> typ (elock Mflat :: D) a A kP ->
    exists T', nfneE D (tH P kP a e) (tH P kP tstar ve) T' (kT 0) /\
      tyeq D T' (tid kP (tflat kP A) (tfint a) (tfint b)) (kT 0).
  Proof.
    intros Hn Hkn Hc Te Tb Ta. pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA.
    destruct (tyeqc_split _ _ _ 0 Hc) as (M & _ & E).
    assert (HI : isty D (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT M))
      by exact (proj2 (e_tyeq_isty _ _ _ _ Hp E)).
    destruct (e_inv_id _ _ _ (kT M) _ _ _ _ Hp I (tyeq_sym _ _ _ _ E) (redTy_refl _ _ _ HI)) as (X & x & y & RT & _ & _ & _).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_id _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (_ & HX & _ & Ty).
    pose proof (flat_isty_e _ _ _ Hp HA) as HiF.
    pose proof (tyeq_prop _ _ _ Hp HX HiF) as EXF.
    pose proof (ty_fint _ _ _ _ HA Ta) as Tfa. pose proof (ty_fint _ _ _ _ HA Tb) as Tfb.
    exists (tid kP X (tfint a) y). split.
    - eapply nfneE_HP; eassumption.
    - apply tyeq_id_cong; [exact Hp | exact EXF | apply eq_refl'; eapply ty_conv; [exact Tfa | apply tyeq_sym; exact EXF] |].
      apply prop_irr; [apply haspred_any; exact Hp | exact HX | exact Ty |].
      eapply ty_conv; [exact Tfb | apply tyeq_sym; exact EXF].
  Qed.
End HNf.

(** Two [H]s on related neutral proofs, with equal endpoints, are related. *)
Lemma neNf2_H D P k A a a' b e e' : haspred D Pe ->
  typ (elock Mflat :: D) a A k -> typ (elock Mflat :: D) a' A k -> typ (elock Mflat :: D) b A k ->
  tmeq (elock Mflat :: D) a a' A k ->
  (notP k -> exists va, nfE (elock Mflat :: D) a A k va /\ nfE (elock Mflat :: D) a' A k va) ->
  neNf2 D e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
  typ D e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  typ D e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  neNf2 D (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)).
Proof.
  intros Hp Ta Ta' Tb Eaa' Hva H2 Te Te'.
  pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct H2 as (v & T & kn & T2 & kn2 & Hn & Hkn & Hc & Hm & Hkm & Hcm).
  pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA. pose proof (isty_open_e _ P _ _ Hpf HA) as HO.
  pose proof (flat_isty_e _ _ _ Hp HA) as HFA.
  assert (EIa' : tyeq D (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b)))
                        (tid k (tflat k (topen P k A)) (tfint (tbox P a')) (tfint (tbox P b))) (kT (lvl k))).
  { apply tyeq_id_cong; [exact Hp | apply tyeq_refl'; exact (flat_isty_e _ _ _ Hp HO)
                        | apply cong_fint; [exact HO | apply cong_box, eq_wkr, Eaa'] |].
    apply eq_refl'. apply ty_fint; [exact HO|]. apply ty_box, ty_wkr, Tb. }
  assert (EIa : tyeq D (tid k (tflat k A) (tfint a') (tfint b)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))).
  { apply tyeq_id_cong; [exact Hp | apply tyeq_refl'; exact HFA
                        | apply cong_fint; [exact HA | apply Typing.eq_sym; exact Eaa'] | apply eq_refl'; exact (ty_fint _ _ _ _ HA Tb)]. }
  pose proof (tyeqc_trans _ _ _ _ Hcm (tyeqc_rel _ _ _ (kT (lvl k)) I EIa')) as Hcm'.
  pose proof (ty_conv _ _ _ _ _ Te' EIa') as Te''.
  destruct k as [i|i|].
  1, 2: destruct (Hva I) as (va & Ha & Ha');
    destruct ((fun Hk0 => H_nf _ Hp _ _ _ _ _ _ _ _ _ _ Hk0 Hn Hkn Hc Te Tb Ha) I) as (T' & HT' & ET');
    destruct ((fun Hk0 => H_nf _ Hp _ _ _ _ _ _ _ _ _ _ Hk0 Hm Hkm Hcm' Te'' Tb Ha') I) as (T2' & HT2' & ET2');
    do 5 eexists; splits;
    [exact HT' | exact I | exact (ex_intro _ _ ET') | exact HT2' | exact I
    | exact (ex_intro _ _ (tyeq_trans _ _ _ _ _ ET2' EIa))].
  destruct (HP_nf _ Hp _ _ _ _ _ _ _ _ Hn Hkn Hc Te Tb Ta) as (T' & HT' & ET').
  destruct (HP_nf _ Hp _ _ _ _ _ _ _ _ Hm Hkm Hcm' Te'' Tb Ta') as (T2' & HT2' & ET2').
  exists (tH P kP tstar v), T', (kT 0), T2', (kT 0). splits;
    [exact HT' | exact I | exact (ex_intro _ _ ET') | exact HT2' | exact I
    | exact (ex_intro _ _ (tyeq_trans _ _ _ _ _ ET2' EIa))].
Qed.

(** ** [♮] and [let u♭ ≔ −] on neutrals *)

Section SelFlet.
  Variables (D : ctx) (Hp : haspred D Pe).

  Lemma ne_head_sharp A k k0 A0 n : rel k -> redTy D A (tsharp k0 A0) k -> neNf D n A ->
    exists vn T kn A0', nfneE D n vn T kn /\ rel kn /\ redTy D T (tsharp k0 A0') kn /\
      typ D n (tsharp k0 A0') k0 /\ tyeq D A0 A0' k0.
  Proof.
    intros Hk R (vn & T & kn & Hn & Hkn & Hc). destruct k as [i| |]; try contradiction.
    destruct (tyeqc_split _ _ _ i Hc) as (M & HM & E).
    pose proof (redTy_liftT_le _ _ _ i M HM R) as RA.
    destruct (e_inv_sharp _ _ _ (kT M) _ _ Hp I (tyeq_sym _ _ _ _ E) RA) as (A0' & RT & E0).
    pose proof (nfneE_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (e_typ_isty _ _ _ _ Hp Tn) as HT.
    pose proof (redTy_at _ _ _ _ Hp (rel_notP _ Hkn) HT (proj1 RT) I) as RTn.
    destruct (inv_sharp _ _ _ _ _ Hp (rel_notP _ Hkn) RTn) as (Hkle & HA0').
    exists vn, T, kn, A0'. split; [exact Hn|]. split; [exact Hkn|]. split; [exact RTn|].
    split; [|assumption].
    eapply typ_lower; [exact (kle_kleq0 _ _ Hkle) | apply decode, ty_sharpform, isty_code_e; assumption |].
    eapply ty_conv; [exact Tn | exact (proj2 (proj2 (proj2 RTn)))].
  Qed.

  Lemma neNf_sel A k k0 A0 n : rel k -> redTy D A (tsharp k0 A0) k -> neNf D n A -> rel k0 ->
    neNf D (tsel n) A0.
  Proof.
    intros Hk R Hn Hk0. destruct (ne_head_sharp _ _ _ _ _ Hk R Hn) as (vn & T & kn & A0' & Hnn & Hkn & RT & Tn & E0).
    exists (tsel vn), A0', k0. split; [eapply nfneE_sel; eassumption|]. split; [exact Hk0|].
    apply (tyeqc_rel _ _ _ k0 Hk0). apply tyeq_sym. exact E0.
  Qed.

  Lemma neNf2_sel A k k0 A0 n m : rel k -> redTy D A (tsharp k0 A0) k -> neNf2 D n m A -> rel k0 ->
    neNf2 D (tsel n) (tsel m) A0.
  Proof.
    intros Hk R H2 Hk0. pose proof H2 as (v & T0 & kn0 & T2 & kn2 & Hn0 & _ & _ & Hm0 & _ & _).
    destruct (ne_head_sharp _ _ _ _ _ Hk R (neNf2_l _ _ _ _ H2)) as (vn & T & kn & A0' & Hnn & Hkn & RT & Tn & E0).
    destruct (ne_head_sharp _ _ _ _ _ Hk R (neNf2_r _ _ _ _ H2)) as (vm & Tm & knm & A0m & Hmm & Hknm & RTm & Tm' & E0m).
    destruct (nfneE_det _ _ _ _ _ _ _ _ Hn0 Hnn) as (<- & _ & _). destruct (nfneE_det _ _ _ _ _ _ _ _ Hm0 Hmm) as (<- & _ & _).
    exists (tsel v), A0', k0, A0m, k0.
    split; [eapply nfneE_sel; eassumption|]. split; [exact Hk0|].
    split; [apply (tyeqc_rel _ _ _ k0 Hk0); apply tyeq_sym; exact E0|].
    split; [eapply nfneE_sel; eassumption|]. split; [exact Hk0|].
    apply (tyeqc_rel _ _ _ k0 Hk0); apply tyeq_sym; exact E0m.
  Qed.

  Lemma neNf_flet kC k A C M N vC vN : neNf D M (tflat k A) -> rel k -> rel kC ->
    typ D M (tflat k A) k -> isty (elock Mflat :: D) A k ->
    nfE (evar (tflat k A) k :: D) C (tsort kC) (usort kC) vC -> nfE (ecrisp A k :: D) N (flatinst C) kC vN ->
    neNf D (tflet kC k A C M N) (inst1 C M).
  Proof.
    intros (vM & T & kn & Hn & Hkn & Hc) Hk HkC TM HA HC HN.
    exists (tflet kC k tstar vC vM vN), (inst1 C M), kC. split; [eapply nfneE_flet; eassumption|].
    split; [exact HkC|]. destruct kC as [j| |]; try contradiction. exists j. apply tyeq_refl'.
    eapply isty_subst; [apply decode; exact (nfE_typ _ _ _ _ _ HC) | exact TM].
  Qed.
End SelFlet.
