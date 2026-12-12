(** * The phase-0 relation: sorts and levels (milestone 2e).

    - [tyeq_lower0], [tyeqk_exact]: at a context without [¶], type equality
      in a class of sorts holds at every sort of the class at which both
      sides are types. The proof goes through code normal forms at [Γ, ¶]
      ([normalise_c], [complete_c]), which do not depend on the universe
      ([nfC_univ_up], [nfC_det]), and back by [tmeq0_iff_nf].
    - [LR_ext]: packs are determined up to extensional equality.
    - [LR_up]: a pack at a sort is a pack at every larger sort.
    - [R_low]: a pack at sort [k] is one at every level [≥ rank k]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy CComplete CFundSort RDN0Inj Decide RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr.

(** ** Lowering type equality at phase 0 *)

Lemma tyeq_lowerT0 D A B i j : ~ haspred D -> i <= j -> isty D A (kT i) -> isty D B (kT i) ->
  tyeq D A B (kT j) -> tyeq D A B (kT i).
Proof.
  intros Hn L HA HB E.
  apply (proj1 (tyeq_code_nopc _ _ _ _ Hn)) in E.
  pose proof (isty_code _ _ _ HA) as TA. pose proof (isty_code _ _ _ HB) as TB.
  pose proof (hp_here D) as Hp.
  destruct (normalise_c _ _ _ _ Hp (ty_wkr _ _ _ _ TA)) as [vA NA].
  destruct (normalise_c _ _ _ _ Hp (ty_wkr _ _ _ _ TB)) as [vB NB].
  assert (Lk : kle (kT i) (kT j)) by (cbn; exact L).
  assert (Cu : forall t u, tmeq (erestr :: D) t u (tsort (kT i)) (usort (kT i)) ->
                 tmeq (erestr :: D) t u (tsort (kT j)) (usort (kT j))).
  { intros t u Etu. exact (code_up _ _ _ _ _ Lk Etu). }
  assert (Ct : forall t, typ (erestr :: D) t (tsort (kT i)) (usort (kT i)) ->
                 typ (erestr :: D) t (tsort (kT j)) (usort (kT j))).
  { intros t Tt. exact (tmeq_typ_l _ _ _ _ _ (Cu _ _ (eq_refl' _ _ _ _ Tt))). }
  pose proof (typ_wf _ _ _ _ (ty_wkr _ _ _ _ TA)) as Hw.
  pose proof (nfC_univ_up _ _ _ _ _ Hw Lk Ct Cu NA) as NA'.
  pose proof (nfC_univ_up _ _ _ _ _ Hw Lk Ct Cu NB) as NB'.
  destruct (complete_c _ _ _ _ _ Hp (eq_wkr _ _ _ _ _ E)) as (v & N1 & N2).
  pose proof (proj1 nfC_det _ _ _ _ _ NA' _ _ N1 (samecls_refl _)) as <-.
  pose proof (proj1 nfC_det _ _ _ _ _ NB' _ _ N2 (samecls_refl _)) as <-.
  apply tyeq_decode. exact (proj2 (tmeq0_iff_nf _ _ _ _ _ _ TA TB NA) NB).
Qed.

Lemma tyeq_lower0 D A B k k' : ~ haspred D -> samecls k k' -> isty D A k -> isty D B k ->
  tyeq D A B k' -> tyeq D A B k.
Proof.
  intros Hn Hs HA HB E. destruct k as [i|], k' as [j|]; cbn in Hs; try contradiction; [| exact E].
  destruct (le_lt_dec i j) as [L | L].
  - exact (tyeq_lowerT0 _ _ _ _ _ Hn L HA HB E).
  - apply (tyeq_kleq _ _ _ (kT j)); [cbn; lia | exact E].
Qed.

Lemma tyeqk_exact D A B k : ~ haspred D -> isty D A k -> isty D B k -> tyeqk D A B k -> tyeq D A B k.
Proof.
  intros Hn HA HB [j E]. eapply tyeq_lower0; [exact Hn | apply samecls_kcls | exact HA | exact HB | exact E].
Qed.

(** ** Extensionality *)

Lemma LR_ext l rec D N k P P' : LR l rec D N k P -> (forall t, P t <-> P' t) -> LR l rec D N k P'.
Proof.
  intros H E. destruct H;
    [ eapply LRprop | eapply LRU | eapply LRne | eapply LRunitT | eapply LRpi | eapply LRsig
    | eapply LRsum | eapply LRid ];
    try eassumption; intros t; rewrite <- E; match goal with h : _ |- _ => apply h end.
Qed.

(** ** Larger sorts *)

Lemma NeS_cls D t N k k2 : samecls k k2 -> NeS D t N k -> NeS D t N k2.
Proof.
  intros Hs (n & T & kn & h1 & h2 & h3 & h4 & h5 & h6 & h7). exists n, T, kn.
  split; [exact h1 |]. split; [eapply samecls_trans; eassumption |].
  do 4 (split; [assumption |]). exact (TmC_cls _ _ _ _ _ _ Hs h7).
Qed.

Lemma HN_up D T k k2 : HN D T k -> kle k k2 -> HN D T k2.
Proof.
  intros H L. destruct H.
  - destruct k2; cbn in L; [contradiction | apply HNprop; assumption].
  - apply HNsort; eapply kle_notP'; eassumption.
  - apply HNunitT; eapply kle_notP'; eassumption.
  - apply HNpi; [eapply kle_notP'; eassumption | assumption ..].
  - apply HNsig; [eapply kle_notP'; eassumption | assumption ..].
  - apply HNsum; [eapply kle_notP'; eassumption | assumption ..].
  - apply HNid; [eapply kle_notP'; eassumption | assumption ..].
  - eapply HNne; [eapply kle_notP'; eassumption | eassumption | assumption].
Qed.

Ltac cls_tac Hs :=
  repeat match goal with
  | |- _ <-> _ => split
  | |- _ -> _ => intros
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end.

Lemma P_cls_TypC D t N k k2 : samecls k k2 -> TypC D t N k <-> TypC D t N k2.
Proof. intros Hs; split; apply TypC_cls; [exact Hs | apply samecls_sym, Hs]. Qed.

Lemma P_cls_TmC D t u N k k2 : samecls k k2 -> TmC D t u N k <-> TmC D t u N k2.
Proof. intros Hs; split; apply TmC_cls; [exact Hs | apply samecls_sym, Hs]. Qed.

Lemma P_cls_NeS D t N k k2 : samecls k k2 -> NeS D t N k <-> NeS D t N k2.
Proof. intros Hs; split; apply NeS_cls; [exact Hs | apply samecls_sym, Hs]. Qed.

Lemma LR_up l rec D N k k2 P : LR l rec D N k P -> kle k k2 -> LR l rec D N k2 P.
Proof.
  intros H L. pose proof (kle_samecls _ _ L) as Hs.
  pose proof (isty_kleq _ _ _ _ (kle_kleq _ _ L) (LR_isty _ _ _ _ _ _ H)) as Hi.
  pose proof (HN_up _ _ _ _ (LR_HN _ _ _ _ _ _ H) L) as Hh.
  destruct H as [? ? ? w i pe | ? ? ? ? w r kl pe | ? ? ? ? ? ? w n i ne n0 m pe | ? ? ? w kl pe
                | ? ? ? ? ? ? ? ? ? w n kl i hn mF mB HF HG pe | ? ? ? ? ? ? ? ? ? w n kl i hn mF mB HF HG pe
                | ? ? ? ? ? ? ? ? w n s kl i hn m1 m2 L1 L2 pe | ? ? ? ? ? ? ? ? w n kl i hn m0 ma mb L0 pa pb pe].
  - destruct k2; cbn in L; [contradiction |]. eapply LRprop; eassumption.
  - eapply LRU; [exact w | exact r | eapply kle_trans0; eassumption |].
    intros t. rewrite pe. unfold PU. rewrite (P_cls_TypC _ _ _ _ _ Hs).
    split; intros (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6); (split; [exact h1 | split; [exact h2 |]]);
      exists N', k'', P'; (split; [exact h3 | split; [exact h4 | split; [| exact h6]]]);
      revert h5; apply TmC_cls; [exact Hs | apply samecls_sym, Hs].
  - eapply LRne; [exact w | eapply kle_notP'; eassumption | exact Hi | exact ne | exact n0 | exact m |].
    intros t. rewrite pe. unfold Pne. rewrite (P_cls_TypC _ _ _ _ _ Hs), (P_cls_NeS _ _ _ _ _ Hs). reflexivity.
  - eapply LRunitT; [exact w | eapply kle_trans0; eassumption |].
    intros t. rewrite pe. unfold PunitT. rewrite (P_cls_TypC _ _ _ _ _ Hs). reflexivity.
  - eapply LRpi; [exact w | eapply kle_notP'; eassumption | eapply kle_trans0; eassumption | exact Hi | exact Hh
                 | exact mF | exact mB | exact HF | exact HG |].
    intros t. rewrite pe. unfold Ppi. rewrite (P_cls_TypC _ _ _ _ _ Hs). reflexivity.
  - eapply LRsig; [exact w | eapply kle_notP'; eassumption | eapply kle_trans0; eassumption | exact Hi | exact Hh
                  | exact mF | exact mB | exact HF | exact HG |].
    intros t. rewrite pe. unfold Psig. rewrite (P_cls_TypC _ _ _ _ _ Hs). reflexivity.
  - eapply LRsum; [exact w | eapply kle_notP'; eassumption | exact s | eapply kle_trans0; eassumption | exact Hi | exact Hh
                  | exact m1 | exact m2 | exact L1 | exact L2 |].
    intros t. rewrite pe. unfold Psum. rewrite (P_cls_TypC _ _ _ _ _ Hs), (P_cls_NeS _ _ _ _ _ Hs).
    setoid_rewrite (P_cls_TmC _ _ _ _ _ _ Hs). reflexivity.
  - eapply LRid; [exact w | eapply kle_notP'; eassumption | eapply kle_trans0; eassumption | exact Hi | exact Hh
                 | exact m0 | exact ma | exact mb | exact L0 | exact pa | exact pb |].
    intros t. rewrite pe. unfold Pid. rewrite (P_cls_TypC _ _ _ _ _ Hs), (P_cls_NeS _ _ _ _ _ Hs).
    setoid_rewrite (P_cls_TmC _ _ _ _ _ _ Hs). reflexivity.
Qed.

(** ** Levels: a pack at [k] lives at level [rank k] *)

Lemma rank_pi kA kB k : kle (kpi kA kB) k -> notP k -> rank kA <= rank k /\ rank kB <= rank k.
Proof. destruct kA, kB, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_sig kA kB k : kle (ksig kA kB) k -> notP k -> rank kA <= rank k /\ rank kB <= rank k.
Proof. destruct kA, kB, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_id kA k : kle (kT (lvl kA)) k -> rank kA <= rank k.
Proof. destruct kA, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_U k' k : kle (usort k') k -> rank k' < rank k.
Proof. destruct k', k; cbn; intros; try contradiction; lia. Qed.

Lemma R_low l D N k P : R l D N k P -> forall l', rank k <= l' -> R l' D N k P.
Proof.
  unfold R. revert D N k P.
  apply (LR_ind' l (Rb l) (fun D N k P => forall l', rank k <= l' -> LR l' (Rb l') D N k P)).
  - intros D N P w i pe l' _. eapply LRprop; eassumption.
  - intros D k' k P w r kl pe l' Hl. pose proof (rank_U _ _ kl) as Hr.
    eapply LRU; [exact w | lia | exact kl |].
    intros t. rewrite pe. apply PU_rec_iff. intros m Hm D' N' k0 P'.
    rewrite (Rb_spec l m ltac:(lia)), (Rb_spec l' m ltac:(lia)). reflexivity.
  - intros D N k T kn P w n i ne n0 m pe l' _. eapply LRne; eassumption.
  - intros D k P w kl pe l' _. eapply LRunitT; eassumption.
  - intros D k kA kB F B PF PG P w n kl i hn mF mB HF HG pe l' Hl.
    destruct (rank_pi _ _ _ kl n) as [ra rb].
    eapply LRpi; try eassumption.
    + intros D' r wr. apply (proj2 (HF D' r wr)). lia.
    + intros D' r a wr h. destruct (HG D' r a wr h) as (NB & h1 & h2 & _ & h4).
      exists NB. split; [exact h1 | split; [exact h2 | apply h4; lia]].
  - intros D k kA kB F B PF PG P w n kl i hn mF mB HF HG pe l' Hl.
    destruct (rank_sig _ _ _ kl n) as [ra rb].
    eapply LRsig; try eassumption.
    + intros D' r wr. apply (proj2 (HF D' r wr)). lia.
    + intros D' r a wr h. destruct (HG D' r a wr h) as (NB & h1 & h2 & _ & h4).
      exists NB. split; [exact h1 | split; [exact h2 | apply h4; lia]].
  - intros D k k0 A1 A2 P1 P2 P w n s kl i hn m1 m2 L1 IH1 L2 IH2 pe l' Hl.
    pose proof (kle_rank _ _ kl).
    eapply LRsum; try eassumption; [apply IH1 | apply IH2]; lia.
  - intros D k kA A0 a b PA P w n kl i hn m0 ma mb L0 IH0 pa pb pe l' Hl.
    pose proof (rank_id _ _ kl).
    eapply LRid; try eassumption. apply IH0. lia.
Qed.

Print Assumptions tyeqk_exact.
Print Assumptions R_low.
Print Assumptions LR_up.
