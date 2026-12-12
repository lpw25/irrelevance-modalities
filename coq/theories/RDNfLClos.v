(** * The phase-0 relation: closure under equality (milestone 2d).

    Elements of a pack are closed under phase-0 equality to MLTT terms
    ([R_clos]); Kripke monotonicity combined with irrelevance ([R_mono_el]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CTy Functionality RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDNfLGen2
  RDNfLRel RDNfLRel2 RDNfLIrr.

Lemma R_mono_el l D N k P t : R l D N k P -> P t -> forall l' D' r N' k' Q, Wr D' r D -> R l' D' N' k' Q ->
  samecls k k' -> tyeqk D' (ren r N) N' k -> Q (ren r t).
Proof.
  intros H Ht l' D' r N' k' Q w H' Hs E. destruct (R_wk _ _ _ _ _ H _ _ w) as (Q0 & H0 & M).
  apply (R_irr _ _ _ _ _ H0 _ _ _ _ H' Hs E). apply M, Ht.
Qed.

Lemma NT_isty D N k : NT D N k -> isty D N k.
Proof. intros [H _]. apply decode, (nfLx_typ _ _ _ _ _ H). Qed.

Lemma typ_of_el l D N k P a : R l D N k P -> P a -> typ D a N k.
Proof.
  intros H h. destruct (LR_el _ _ _ _ _ _ _ H h) as [T _].
  exact (TypC_exact _ _ _ _ _ T (samecls_refl _) (LR_isty _ _ _ _ _ _ H)).
Qed.

Lemma NeS_clos D t t' N k : NeS D t N k -> TmC D t t' N k -> NeS D t' N k.
Proof.
  intros (n & T & kn & h1 & h2 & h3 & h4 & h5 & h6 & h7) E. exists n, T, kn.
  do 6 (split; [assumption |]). eapply TmC_trans; [apply TmC_sym; exact E | exact h7].
Qed.

Theorem R_clos l : forall D N k P, R l D N k P -> forall t t', P t -> TmC D t t' N k -> mlttS t' -> P t'.
Proof.
  apply (LR_ind' l (Rb l) (fun D N k P => forall t t', P t -> TmC D t t' N k -> mlttS t' -> P t')); intros.
  - apply H1. apply H1 in H2 as [h1 h2]. split; [| exact H4].
    exact (tmeq_typ_r _ _ _ _ _ (TmC_exact _ _ _ _ _ _ H3 (samecls_refl _) H0)).
  - apply H2. apply H2 in H3 as (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
    split; [exact (TmC_typ_r _ _ _ _ _ H4) | split; [exact H5 |]].
    exists N', k'', P'. split; [exact h3 |]. split; [exact h4 |]. split; [| exact h6].
    eapply TmC_trans; [apply TmC_sym; exact H4 | exact h5].
  - apply H5. apply H5 in H6 as (h1 & h2 & n & T0 & kn0 & h3 & h4 & h5 & h6 & h7 & h8 & h9).
    split; [exact (TmC_typ_r _ _ _ _ _ H7) | split; [exact H8 |]].
    exists n, T0, kn0. repeat split; try assumption. eapply TmC_trans; [apply TmC_sym; exact H7 | exact h9].
  - apply H1. apply H1 in H2 as (h1 & h2). split; [exact (TmC_typ_r _ _ _ _ _ H3) | exact H4].
  - (* Π *)
    apply H8. apply H8 in H9 as (h1 & h2 & h3).
    split; [exact (TmC_typ_r _ _ _ _ _ H10) | split; [exact H11 |]].
    intros D' r a w h. specialize (h3 D' r a w h).
    destruct (H7 D' r a w h) as (NB & n1 & e1 & L1 & IH1).
    apply (IH1 _ _ h3); [| cbn; split; [apply mlttS_ren; exact H11 | exact (proj2 (LR_el _ _ _ _ _ _ _ (proj1 (H6 D' r w)) h))]].
    pose proof (proj1 w) as wn.
    pose proof (ren_isty _ _ _ _ _ H2 wn) as Hi. cbn [ren] in Hi.
    destruct (comps_pi _ _ _ _ _ _ Hi) as [TF TB].
    pose proof (TmC_ren _ _ _ _ _ _ _ H10 wn) as E. cbn [ren] in E.
    pose proof (TmC_exact _ _ _ _ _ _ E (samecls_sym _ _ (kle_samecls _ _ H1)) (isty_pi_comp _ _ _ _ _ _ Hi)) as E'.
    pose proof (typ_of_el _ _ _ _ _ _ (proj1 (H6 D' r w)) h) as Ta.
    pose proof (cong_app _ _ _ _ _ _ _ _ _ E' (eq_refl' _ _ _ _ Ta) (decode _ _ _ TB)) as C.
    apply (TmC_conv _ _ _ (inst1 (ren (upr r) B) a)); [apply TmC_of, C | exact e1 | exact (LR_isty _ _ _ _ _ _ L1)].
  - (* Σ *)
    apply H8. apply H8 in H9 as (h1 & h2 & h3).
    split; [exact (TmC_typ_r _ _ _ _ _ H10) | split; [exact H11 |]].
    intros D' r w. destruct (h3 D' r w) as [p1 p2].
    pose proof (proj1 w) as wn.
    pose proof (ren_isty _ _ _ _ _ H2 wn) as Hi. cbn [ren] in Hi.
    destruct (comps_sig _ _ _ _ _ _ Hi) as [TF TB].
    pose proof (TmC_ren _ _ _ _ _ _ _ H10 wn) as E. cbn [ren] in E.
    pose proof (TmC_exact _ _ _ _ _ _ E (samecls_sym _ _ (kle_samecls _ _ H1)) (isty_sig_comp _ _ _ _ _ _ Hi)) as E'.
    pose proof (cong_fst _ _ _ _ _ _ _ E' (decode _ _ _ TF) (decode _ _ _ TB)) as Cf.
    destruct (H6 D' r w) as [LF IHF].
    assert (p1' : PF D' r (tfst kA kB (ren r t'))).
    { apply (IHF _ _ p1); [apply TmC_of, Cf | cbn; apply mlttS_ren; exact H11]. }
    split; [exact p1' |].
    destruct (H7 D' r _ w p1) as (NB & n1 & e1 & L1 & IH1).
    destruct (H7 D' r _ w p1') as (NB' & n2 & e2 & L2 & IH2).
    assert (EB : tyeqk D' NB NB' kB).
    { eapply tyeqk_trans; [apply tyeqk_sym; exact e1 |]. eapply tyeqk_trans; [| exact e2].
      apply (tyeqk_of _ _ _ kB); [apply samecls_refl |].
      exact (functionality_ty _ _ _ _ _ _ _ Cf (decode _ _ _ TB)). }
    apply (proj1 (R_irr _ _ _ _ _ L1 _ _ _ _ L2 (samecls_refl _) EB _)).
    apply (IH1 _ _ p2); [| cbn; apply mlttS_ren; exact H11].
    pose proof (cong_snd _ _ _ _ _ _ _ E' (decode _ _ _ TF) (decode _ _ _ TB)) as Cs.
    apply (TmC_conv _ _ _ (inst1 (ren (upr r) B) (tfst kA kB (ren r t)))); [apply TmC_of, Cs | exact e1 | exact (LR_isty _ _ _ _ _ _ L1)].
  - (* sum *)
    apply H11. apply H11 in H12 as (h1 & h2 & h3).
    split; [exact (TmC_typ_r _ _ _ _ _ H13) | split; [exact H14 |]].
    destruct h3 as [(a & Pa & Ea) | [(b & Pb & Eb) | g]].
    + left. exists a. split; [exact Pa | eapply TmC_trans; [apply TmC_sym; exact H13 | exact Ea]].
    + right; left. exists b. split; [exact Pb | eapply TmC_trans; [apply TmC_sym; exact H13 | exact Eb]].
    + right; right. exact (NeS_clos _ _ _ _ _ g H13).
  - (* Id *)
    apply H11. apply H11 in H12 as (h1 & h2 & h3).
    split; [exact (TmC_typ_r _ _ _ _ _ H13) | split; [exact H14 |]].
    destruct h3 as [(x & Px & Ex) | g].
    + left. exists x. split; [exact Px | eapply TmC_trans; [apply TmC_sym; exact H13 | exact Ex]].
    + right. exact (NeS_clos _ _ _ _ _ g H13).
Qed.

Print Assumptions R_clos.
