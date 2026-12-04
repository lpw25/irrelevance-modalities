(** * Neutral normal forms for the second pass of layer e. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NNfE NNfEDet NNfEAux NNfERen
  MLRe.

Lemma nfneE_det G n v T kn v' T' kn' : nfneE G n v T kn -> nfneE G n v' T' kn' -> v = v' /\ T = T' /\ kn = kn'.
Proof. intros H H'. exact (proj2 (proj2 nf_det) _ _ _ _ _ H _ _ _ H'). Qed.

Lemma nfcE_det G w k v k' v' : nfcE G w k v -> nfcE G w k' v' -> v = v'.
Proof. intros H H'. exact (proj1 (proj2 nf_det) _ _ _ _ H _ _ H'). Qed.

Lemma neNf_ren G n A D r : haspred G Pe -> wren D r G -> neNf G n A -> neNf D (ren r n) (ren r A).
Proof.
  intros Hp w (v & T & kn & H & Hk & Hc). pose proof (wren_wrenc _ _ _ w) as wc.
  destruct (nfneE_renc _ _ _ _ _ _ _ H Hp wc) as (T' & H' & E).
  exists (ren r v), T', kn. split; [exact H'|]. split; [exact Hk|].
  eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hk E) | exact (tyeqc_renc _ _ _ _ _ Hc wc)].
Qed.

Lemma neNf2_ren G n m A D r : haspred G Pe -> wren D r G -> neNf2 G n m A -> neNf2 D (ren r n) (ren r m) (ren r A).
Proof.
  intros Hp w (v & T & kn & T2 & kn2 & H & Hk & Hc & H2 & Hk2 & Hc2). pose proof (wren_wrenc _ _ _ w) as wc.
  destruct (nfneE_renc _ _ _ _ _ _ _ H Hp wc) as (T' & H' & E).
  destruct (nfneE_renc _ _ _ _ _ _ _ H2 Hp wc) as (T2' & H2' & E2).
  exists (ren r v), T', kn, T2', kn2. repeat split; try assumption.
  - eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hk E) | exact (tyeqc_renc _ _ _ _ _ Hc wc)].
  - eapply tyeqc_trans; [exact (tyeqc_rel _ _ _ _ Hk2 E2) | exact (tyeqc_renc _ _ _ _ _ Hc2 wc)].
Qed.

Lemma nfcE_ren G N k v D r : haspred G Pe -> wren D r G -> nfcE G N k v -> nfcE D (ren r N) k (ren r v).
Proof. intros Hp w H. exact (proj1 (proj2 nf_renc) _ _ _ _ H Hp _ _ (wren_wrenc _ _ _ w)). Qed.

Lemma neNf_conv G n A B : neNf G n A -> tyeqc G A B -> neNf G n B.
Proof. intros (v & T & kn & H & Hk & Hc) E. exists v, T, kn. repeat split; try assumption. eapply tyeqc_trans; eassumption. Qed.

Lemma neNf2_conv G n m A B : neNf2 G n m A -> tyeqc G A B -> neNf2 G n m B.
Proof.
  intros (v & T & kn & T2 & kn2 & H & Hk & Hc & H2 & Hk2 & Hc2) E. exists v, T, kn, T2, kn2.
  repeat split; try assumption; eapply tyeqc_trans; eassumption.
Qed.

Lemma neNf2_sym G n m A : neNf2 G n m A -> neNf2 G m n A.
Proof. intros (v & T & kn & T2 & kn2 & H & Hk & Hc & H2 & Hk2 & Hc2). exists v, T2, kn2, T, kn. repeat split; assumption. Qed.

Lemma neNf2_trans G n m o A : neNf2 G n m A -> neNf2 G m o A -> neNf2 G n o A.
Proof.
  intros (v & T & kn & T2 & kn2 & H & Hk & Hc & H2 & Hk2 & Hc2) (v' & T' & kn' & T3 & kn3 & H' & Hk' & Hc' & H3 & Hk3 & Hc3).
  destruct (nfneE_det _ _ _ _ _ _ _ _ H2 H') as (<- & _ & _).
  exists v, T, kn, T3, kn3. repeat split; assumption.
Qed.

Lemma neNf2_l G n m A : neNf2 G n m A -> neNf G n A.
Proof. intros (v & T & kn & T2 & kn2 & H & Hk & Hc & _). exists v, T, kn. repeat split; assumption. Qed.

Lemma neNf2_r G n m A : neNf2 G n m A -> neNf G m A.
Proof. intros (v & T & kn & T2 & kn2 & _ & _ & _ & H & Hk & Hc). exists v, T2, kn2. repeat split; assumption. Qed.

Lemma neNf_refl G n A : neNf G n A -> neNf2 G n n A.
Proof. intros (v & T & kn & H & Hk & Hc). exists v, T, kn, T, kn. repeat split; assumption. Qed.

Lemma kle_trans' k1 k2 k3 : kle k1 k2 -> kle k2 k3 -> kle k1 k3.
Proof. destruct k1, k2, k3; cbn; try tauto; lia. Qed.

Lemma nfcE_up G N k k' v : nfcE G N k v -> kle k k' -> nfcE G N k' v.
Proof.
  intros H Hk. destruct H; [constructor; assumption .. |].
  eapply nfcE_ne; [eassumption | eassumption | eassumption | | eassumption].
  match goal with H1 : kle ?a ?b, H2 : kle ?b ?c |- kle ?a ?c => exact (kle_trans' _ _ _ H1 H2) end.
Qed.

(** Common normal forms of types are an equivalence. *)
Lemma nfTyEq_sym G N N' k : nfTyEq G N N' k -> nfTyEq G N' N k.
Proof. intros (v & H & H'). exists v. split; assumption. Qed.

Lemma nfTyEq_trans G N N' N'' k : nfTyEq G N N' k -> nfTyEq G N' N'' k -> nfTyEq G N N'' k.
Proof.
  intros (v & H & H') (v' & H2 & H3). pose proof (nfcE_det _ _ _ _ _ _ H' H2) as <-. exists v. split; assumption.
Qed.

Lemma rel_dec k : {rel k} + {~ rel k}.
Proof. destruct k; cbn; auto. Qed.

Section NeIff.
  Variables (G : ctx) (A B : tm).
  Hypothesis HAB : tyeqc G A B.

  Lemma neNf_iff n : neNf G n A <-> neNf G n B.
  Proof. split; intros H; eapply neNf_conv; [exact H | exact HAB | exact H | apply tyeqc_sym; exact HAB]. Qed.

  Lemma neNf2_iff n m : neNf2 G n m A <-> neNf2 G n m B.
  Proof. split; intros H; eapply neNf2_conv; [exact H | exact HAB | exact H | apply tyeqc_sym; exact HAB]. Qed.
End NeIff.

Lemma nfTyEq_iff G N N' k : nfTyEq G N N' k -> forall N1, nfTyEq G N N1 k <-> nfTyEq G N' N1 k.
Proof.
  intros E N1. split; intros H; [exact (nfTyEq_trans _ _ _ _ _ (nfTyEq_sym _ _ _ _ E) H) | exact (nfTyEq_trans _ _ _ _ _ E H)].
Qed.

#[export] Hint Resolve neNf2_l neNf2_r neNf2_sym neNf_refl : core.

Lemma nfTyEq_up G N N' k k' : nfTyEq G N N' k -> kle k k' -> nfTyEq G N N' k'.
Proof. intros (v & H & H') Hk. exists v. split; eapply nfcE_up; eassumption. Qed.
