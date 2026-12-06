(** * Level independence of the layer-e relation.

    A derivation at kind [k] uses the relation of the level below only at
    kinds of rank below [rank k] (for universes), so it can be moved to
    any level at least [rank k], with an equivalent pack. *)

From Coq Require Import List Arith Lia Setoid.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe MLRe NNfE NNfEAux MNf MLReProps.

(** ** Ranks of components *)

Lemma rank_kle2 k0 k : kle k0 k -> rank k0 <= rank k.
Proof. destruct k0, k; cbn; intros; lia. Qed.

Lemma rank_usort2 k' k : kle (usort k') k -> rank k' < rank k.
Proof. destruct k', k; cbn; intros; lia. Qed.

Lemma rank_pi2 kA kB k : notP k -> kle (kpi kA kB) k -> rank kA <= rank k /\ rank kB <= rank k.
Proof. destruct kA, kB, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_sig2 kA kB k : notP k -> kle (ksig kA kB) k -> rank kA <= rank k /\ rank kB <= rank k.
Proof. destruct kA, kB, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_id2 kA k : kle (kT (lvl kA)) k -> rank kA <= rank k.
Proof. destruct kA, k; cbn; intros; try contradiction; lia. Qed.

Lemma rank_pred2 P k0 k : notP k -> kle (kpred P (lvl k0)) k -> rank k0 <= rank k.
Proof. destruct P, k0, k; cbn; intros; try contradiction; lia. Qed.

(** ** Transfer *)

Section Transfer.
  Variables (l l' N : nat) (rec rec' : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis HN : N <= l'.
  Hypothesis Hrr : forall G X k P, rank k < N -> rec G X k P -> exists P', rec' G X k P' /\ PackEq P P'.
  Hypothesis Hrr' : forall G X k P', rank k < N -> rec' G X k P' -> exists P, rec G X k P /\ PackEq P P'.

  Lemma uPack_transfer2 G A k k' : rank k' < N -> PackEq (uPack G A k rec k') (uPack G A k rec' k').
  Proof.
    intros Hk'. split; [|split]; cbn.
    - intros B; reflexivity.
    - intros X. split; intros [Ht Hr]; split; try exact Ht; intros Hk; destruct (Hr Hk) as [Hn Hc];
        split; try exact Hn; destruct Hc as [P0 [X0]].
      + destruct (Hrr _ _ _ _ Hk' X0) as [P1 [X1 _]]. exists P1; constructor; exact X1.
      + destruct (Hrr' _ _ _ _ Hk' X0) as [P1 [X1 _]]. exists P1; constructor; exact X1.
    - intros X Y. split; intros (Ht & Hu & He & Hr); (split; [assumption|]); (split; [assumption|]);
        (split; [assumption|]); intros Hk; destruct (Hr Hk) as (Hn1 & Hn2 & Hc);
        (split; [assumption|]); (split; [assumption|]); 
        destruct Hc as [P0 [[X0] [[P1 [X1]] E]]].
      + destruct (Hrr _ _ _ _ Hk' X0) as [Q0 [Y0 (E0 & _)]]. destruct (Hrr _ _ _ _ Hk' X1) as [Q1 [Y1 _]].
        exists Q0. repeat split; [exact Y0 | exists Q1; constructor; exact Y1 | apply E0; exact E].
      + destruct (Hrr' _ _ _ _ Hk' X0) as [Q0 [Y0 (E0 & _)]]. destruct (Hrr' _ _ _ _ Hk' X1) as [Q1 [Y1 _]].
        exists Q0. repeat split; [exact Y0 | exists Q1; constructor; exact Y1 | apply E0; exact E].
  Qed.

  Theorem LR_transfer2 G A k P : LR2 l rec G A k P -> rank k <= N \/ l <= N ->
    exists P', LR2 l' rec' G A k P' /\ PackEq P P'.
  Proof.
    induction 1; intros Hr.
    (* prop *)
    - exists (propPack G A kP). split; [apply LRprop2; assumption | apply PackEq_refl2].
    (* universe *)
    - pose proof (rank_usort2 _ _ k0) as Hk'.
      exists (uPack G A k rec' k'). split; [apply LRU2; try assumption; lia | apply uPack_transfer2; lia].
    (* neutral *)
    - exists (nePack2 G A k N0). split; [apply LRne2; assumption | apply PackEq_refl2].
    (* unit *)
    - exists (unitPack G A k). split; [apply LRunit2; assumption | apply PackEq_refl2].
    (* pi *)
    - destruct (rank_pi2 _ _ _ n k0) as [HrA HrB].
      pose (PF' := fun D r (w : wren D r G) => canon2 l' rec' D (ren r F) kA).
      assert (HF : forall D r w, PackEq (PF D r w) (PF' D r w)).
      { intros D' r' w'. destruct (H D' r' w' ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      pose (PG' := fun D r (w : wren D r G) a (h : pTm (PF' D r w) a) =>
                     canon2 l' rec' D (inst1 (ren (upr r) Gc) a) kB).
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')).
      { intros D' r' w' a' h1 h1'. destruct (H0 D' r' w' a' h1 ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      exists (mkPack (fun B => binderEq G A k PF' PG' B (tpi kA kB))
                (funTm G A k PF' PG' (tapp kB) Gc kB False) (funTmEq G A k PF' PG' (tapp kB) Gc kB False)).
      split.
      + apply (LRpi2 _ _ _ _ _ kA kB F Gc PF' PG'); try assumption.
        * intros D' r' w'. destruct (H D' r' w' ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' h'. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact h').
          destruct (H0 D' r' w' a' h1 ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' b' ha hb Hab. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact ha).
          apply (HG D' r' w' a' h1 ha). apply p; [apply (HF D' r' w'); exact hb|].
          apply (HF D' r' w'). exact Hab.
      + apply binder_PackEq2; [exact HF | exact HG | | | |]; intros.
        * eapply funTm_resp2; [exact HF | exact HG | assumption].
        * eapply (funTm_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
        * eapply funTmEq_resp2; [exact HF | exact HG | assumption].
        * eapply (funTmEq_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
    (* fall *)
    - destruct (rank_pi2 _ _ _ n k0) as [HrA HrB].
      pose (PF' := fun D r (w : wren D r G) => canon2 l' rec' D (ren r F) kA).
      assert (HF : forall D r w, PackEq (PF D r w) (PF' D r w)).
      { intros D' r' w'. destruct (H0 D' r' w' ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      pose (PG' := fun D r (w : wren D r G) a (h : pTm (PF' D r w) a) =>
                     canon2 l' rec' D (inst1 (ren (upr r) Gc) a) kB).
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')).
      { intros D' r' w' a' h1 h1'. destruct (H D' r' w' a' h1 ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      exists (mkPack (fun B => binderEq G A k PF' PG' B (tfall kA kB))
                (funTm G A k PF' PG' (tinst kB) Gc kB True) (funTmEq G A k PF' PG' (tinst kB) Gc kB True)).
      split.
      + apply (LRfall2 _ _ _ _ _ kA kB F Gc PF' PG'); try assumption.
        * intros D' r' w' a' h'. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact h').
          destruct (H D' r' w' a' h1 ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' b' ha hb. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact ha).
          apply (HG D' r' w' a' h1 ha). apply p. apply (HF D' r' w'); exact hb.
        * intros D' r' w'. destruct (H0 D' r' w' ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
      + apply binder_PackEq2; [exact HF | exact HG | | | |]; intros.
        * eapply funTm_resp2; [exact HF | exact HG | assumption].
        * eapply (funTm_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
        * eapply funTmEq_resp2; [exact HF | exact HG | assumption].
        * eapply (funTmEq_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
    (* exists *)
    - destruct (rank_pi2 _ _ _ n k0) as [HrA HrB].
      pose (PF' := fun D r (w : wren D r G) => canon2 l' rec' D (ren r F) kA).
      assert (HF : forall D r w, PackEq (PF D r w) (PF' D r w)).
      { intros D' r' w'. destruct (H0 D' r' w' ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      pose (PG' := fun D r (w : wren D r G) a (h : pTm (PF' D r w) a) =>
                     canon2 l' rec' D (inst1 (ren (upr r) Gc) a) kB).
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')).
      { intros D' r' w' a' h1 h1'. destruct (H D' r' w' a' h1 ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      exists (mkPack (fun B => binderEq G A k PF' PG' B (texists kA kB))
                (exTm2 G A k PF' PG' kA kB) (exTmEq2 G A k PF' PG' kA kB)).
      split.
      + apply (LRexists2 _ _ _ _ _ kA kB F Gc PF' PG'); try assumption.
        * intros D' r' w' a' h'. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact h').
          destruct (H D' r' w' a' h1 ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' b' ha hb. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact ha).
          apply (HG D' r' w' a' h1 ha). apply p. apply (HF D' r' w'); exact hb.
        * intros D' r' w'. destruct (H0 D' r' w' ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
      + apply binder_PackEq2; [exact HF | exact HG | | | |]; intros.
        * eapply exTm2_resp; [exact HF | exact HG | assumption].
        * eapply (exTm2_resp _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
        * eapply exTmEq2_resp; [exact HF | exact HG | assumption].
        * eapply (exTmEq2_resp _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
    (* sig *)
    - destruct (rank_sig2 _ _ _ n k0) as [HrA HrB].
      pose (PF' := fun D r (w : wren D r G) => canon2 l' rec' D (ren r F) kA).
      assert (HF : forall D r w, PackEq (PF D r w) (PF' D r w)).
      { intros D' r' w'. destruct (H D' r' w' ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      pose (PG' := fun D r (w : wren D r G) a (h : pTm (PF' D r w) a) =>
                     canon2 l' rec' D (inst1 (ren (upr r) Gc) a) kB).
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')).
      { intros D' r' w' a' h1 h1'. destruct (H0 D' r' w' a' h1 ltac:(lia)) as [Q [Y E]].
        eapply PackEq_trans2; [exact E | apply canon_eq2; exact Y]. }
      exists (mkPack (fun B => binderEq G A k PF' PG' B (tsig kA kB))
                (sigTm G A k PF' PG' Gc kB kA F) (sigTmEq G A k PF' PG' Gc kB kA F)).
      split.
      + apply (LRsig2 _ _ _ _ _ kA kB F Gc PF' PG'); try assumption.
        * intros D' r' w'. destruct (H D' r' w' ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' h'. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact h').
          destruct (H0 D' r' w' a' h1 ltac:(lia)) as [Q [Y _]]. exact (LR_canon2 _ _ _ _ _ _ Y).
        * intros D' r' w' a' b' ha hb Hab. assert (h1 : pTm (PF D' r' w') a') by (apply (HF D' r' w'); exact ha).
          apply (HG D' r' w' a' h1 ha). apply p; [apply (HF D' r' w'); exact hb|].
          apply (HF D' r' w'). exact Hab.
      + apply binder_PackEq2; [exact HF | exact HG | | | |]; intros.
        * eapply sigTm_resp2; [exact HF | exact HG | assumption].
        * eapply (sigTm_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
        * eapply sigTmEq_resp2; [exact HF | exact HG | assumption].
        * eapply (sigTmEq_resp2 _ _ _ _ _ _ _ (fun D r w => PackEq_sym2 _ _ (HF D r w))
                   (fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h))); assumption.
    (* sum *)
    - pose proof (rank_kle2 _ _ k1) as Hk0.
      destruct (IHLR2_1 ltac:(lia)) as [Q1 [Y1 E1]]. destruct (IHLR2_2 ltac:(lia)) as [Q2 [Y2 E2]].
      exists (sumPack2 G A k Q1 k0 Q2 A1 A2). split; [apply LRsum2; assumption|].
      destruct E1 as (E1a & E1b & E1c). destruct E2 as (E2a & E2b & E2c).
      split; [|split]; cbn; intros; [setoid_rewrite E1a; setoid_rewrite E2a
        | setoid_rewrite E1b; setoid_rewrite E2b | setoid_rewrite E1c; setoid_rewrite E2c]; reflexivity.
    (* id *)
    - pose proof (rank_id2 _ _ k0) as HkA.
      destruct (IHLR2 ltac:(lia)) as [Q [Y (Ea & Eb & Ec)]].
      exists (idPack2 G A k Q kA A0 a b). split; [apply LRid2; try assumption; apply Eb; assumption|].
      split; [|split]; cbn; intros; [setoid_rewrite Ea; setoid_rewrite Ec
        | setoid_rewrite Eb; setoid_rewrite Ec | setoid_rewrite Ec]; reflexivity.
    (* open *)
    - pose proof (rank_kle2 _ _ k1) as Hk0.
      destruct (IHLR2 ltac:(lia)) as [Q [Y (Ea & Eb & Ec)]].
      exists (openPack G A k Q k0 P A0). split; [apply LRopen2; assumption|].
      split; [|split]; cbn; intros; [setoid_rewrite Ea | setoid_rewrite Eb | setoid_rewrite Ec]; reflexivity.
    (* closed *)
    - pose proof (rank_pred2 _ _ _ n k1) as Hk0.
      destruct (IHLR2 ltac:(lia)) as [Q [Y (Ea & Eb & Ec)]].
      exists (closedPack G A k Q k0 P A0). split; [apply LRclosed2; assumption|].
      split; [|split]; cbn; intros; [setoid_rewrite Ea | reflexivity | reflexivity]; reflexivity.
    (* flat *)
    - pose proof (rank_kle2 _ _ k1) as Hk0.
      destruct (IHLR2 ltac:(lia)) as [Q [Y (Ea & Eb & Ec)]].
      exists (flatPack2 G A k Q k0 A0). split; [apply LRflat2; assumption|].
      split; [|split]; cbn; intros; [setoid_rewrite Ea | setoid_rewrite Eb | setoid_rewrite Ec]; reflexivity.
    (* sharp *)
    - pose proof (rank_kle2 _ _ k1) as Hk0.
      destruct (IHLR2 ltac:(lia)) as [Q [Y (Ea & Eb & Ec)]].
      exists (sharpPack G A k Q k0 A0). split; [apply LRsharp2; assumption|].
      split; [|split]; cbn; intros; [setoid_rewrite Ea | setoid_rewrite Eb | setoid_rewrite Ec]; reflexivity.
    (* conv *)
    - destruct (IHLR2 Hr) as [Q' [Y E']]. exists Q'. split; [exact Y | eapply PackEq_trans2; [apply PackEq_sym2; exact E | exact E']].
  Qed.
End Transfer.

Theorem LRl_level2 N : forall l l' G A k P, rank k <= N -> N <= l -> N <= l' -> LRl2 l G A k P ->
  exists P', LRl2 l' G A k P' /\ PackEq P P'.
Proof.
  induction N; intros l l' G A k P Hk Hl Hl' X.
    destruct l, l'; cbn in *; eapply (LR_transfer2 _ _ 0); try exact X; try (left; exact Hk); try lia;
      intros; lia.
  - destruct l as [|l]; [lia|]. destruct l' as [|l']; [lia|]. cbn in X |- *.
    eapply (LR_transfer2 _ _ (S N)); [lia | | | exact X | left; exact Hk].
    + intros G0 X0 k0 P0 Hk0 Y. apply (IHN l l' G0 X0 k0 P0); [lia | lia | lia | exact Y].
    + intros G0 X0 k0 P0 Hk0 Y. destruct (IHN l' l G0 X0 k0 P0 ltac:(lia) ltac:(lia) ltac:(lia) Y) as [Q [YQ E]].
      exists Q. split; [exact YQ | apply PackEq_sym2; exact E].
Qed.

(** The canonical level of a kind. *)
Corollary LRl_canon2 l G A k P : rank k <= l -> LRl2 l G A k P ->
  exists P', LRl2 (rank k) G A k P' /\ PackEq P P'.
Proof. intros H X. apply (LRl_level2 (rank k) l); [lia | exact H | lia | exact X]. Qed.

Corollary LRl_up2 l l' G A k P : rank k <= l -> rank k <= l' -> LRl2 l G A k P ->
  exists P', LRl2 l' G A k P' /\ PackEq P P'.
Proof. intros H H' X. apply (LRl_level2 (rank k) l); [lia | exact H | exact H' | exact X]. Qed.

(** Upward monotonicity in the level, at any kind. *)
Theorem LRl_mono2 l : forall l' G A k P, l <= l' -> LRl2 l G A k P -> exists P', LRl2 l' G A k P' /\ PackEq P P'.
Proof.
  induction l; intros l' G A k P Hl X.
  - destruct l'; cbn in *.
    + exists P. split; [exact X | apply PackEq_refl2].
    + eapply (LR_transfer2 _ _ 0); try exact X; try (right; lia); try lia; intros; lia.
  - destruct l' as [|l']; [lia|]. cbn in X |- *.
    eapply (LR_transfer2 _ _ (S l)); [lia | | | exact X | right; lia].
    + intros G0 X0 k0 P0 Hk0 Y. apply (IHl l' G0 X0 k0 P0); [lia | exact Y].
    + intros G0 X0 k0 P0 Hk0 Y. destruct (LRl_level2 (rank k0) l' l G0 X0 k0 P0 ltac:(lia) ltac:(lia) ltac:(lia) Y) as [Q [YQ E]].
      exists Q. split; [exact YQ | apply PackEq_sym2; exact E].
Qed.
