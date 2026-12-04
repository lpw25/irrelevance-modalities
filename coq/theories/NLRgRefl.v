(** * Reflexivity of the layer-e relation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReRefl NLRg NLRgProps NLRgWk.

Section Generic.
Context {ph : phase} {fi : Prop}.
Local Notation LR := (LRg ph fi).
Local Notation LR0 := (LRg0 ph fi).
Local Notation LRl := (LRgl ph fi).
Local Notation LRprop := (LRgprop ph fi).
Local Notation LRU := (LRgU ph fi).
Local Notation LRne := (LRgne ph fi).
Local Notation LRunit := (LRgunit ph fi).
Local Notation LRpi := (LRgpi ph fi).
Local Notation LRfall := (LRgfall ph fi).
Local Notation LRsig := (LRgsig ph fi).
Local Notation LRsum := (LRgsum ph fi).
Local Notation LRid := (LRgid ph fi).
Local Notation LRopen := (LRgopen ph fi).
Local Notation LRclosed := (LRgclosed ph fi).
Local Notation LRext := (LRgext ph fi).
Local Notation LRconv := (LRgconv ph fi).
Local Notation LR0prop := (LRg0prop ph fi).
Local Notation LR0U := (LRg0U ph fi).
Local Notation LR0ne := (LRg0ne ph fi).
Local Notation LR0unit := (LRg0unit ph fi).
Local Notation LR0pi := (LRg0pi ph fi).
Local Notation LR0fall := (LRg0fall ph fi).
Local Notation LR0sig := (LRg0sig ph fi).
Local Notation LR0sum := (LRg0sum ph fi).
Local Notation LR0id := (LRg0id ph fi).
Local Notation LR0open := (LRg0open ph fi).
Local Notation LR0closed := (LRg0closed ph fi).
Local Notation LR0ext := (LRg0ext ph fi).
Local Notation funTm := (funTmg ph).
Local Notation funTmEq := (funTmEqg ph).
Local Notation sigTm := (sigTmg ph).
Local Notation sigTmEq := (sigTmEqg ph).
Local Notation nePack := (nePackg ph).
Local Notation uPack := (uPackg ph).
Local Notation unitPack := (unitPackg ph).
Local Notation idPack := (idPackg ph).
Local Notation openPack := (openPackg ph).
Local Notation closedPack := (closedPackg ph).
Local Notation extPack := (extPackg ph).
Local Notation sumPack := (sumPackg ph).
Local Notation redTm := (redTmg ph).
Local Notation wnf := (wnfg ph).
Local Notation hasnf := (hasnfg ph).
Local Notation rel := notP.


Ltac destr_g := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits_g := repeat match goal with |- _ /\ _ => split end.

Lemma redTy_isty_r_g G A B k : redTy G A B k -> isty G B k.
Proof. intros (_ & _ & H & _); exact H. Qed.

Lemma redTy_isty_l_g G A B k : redTy G A B k -> isty G A k.
Proof. intros (_ & H & _ & _); exact H. Qed.

Lemma redTy_refl_whnf_g G A B k : redTy G A B k -> redTy G B B k.
Proof. intros (_ & _ & H & _). repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Section Refl.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : forall G X k P, rec G X k P -> pEq P X.

  Theorem LR_tmrefl_g G A k P : LR l rec G A k P -> forall t, pTm P t -> pTmEq P t t.
  Proof.
    induction 1; intros t Ht;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall t, pTm ?P0 t -> pTmEq ?P0 t t |- _ =>
             apply (PE_tmeq1 _ _ _ _ E), IH, (PE_tm2 _ _ _ E), Ht end; fail);
      cbn in *; unfold irrTm, irrTmEq, funTmEqg, sigTmEqg in *; destr_g;
      splits_g; try assumption; try (apply eq_refl'; assumption).
    all: try (apply eq_refl'; apply Ht).
    all: try (unfold funTmg, sigTmg in Ht); destr_g; intros Hk;
      repeat match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr_g.
    (* universe *)
    - splits_g; try assumption. intros Ek.
      match goal with H : _ = _ -> exists P, _ |- _ => destruct (H Ek) as [P0 [X0]] end.
      eexists. splits_g; [constructor; exact X0 | eexists; constructor; exact X0 | apply (Hrec _ _ _ _ X0)].
    (* neutral *)
    - eexists; eexists; splits_g; eassumption.
    (* unit *)
    - split; assumption.
    (* pi *)
    - intros ?D ?r ?w ?a ?h ?Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
      match goal with Ha : forall D r w a h, elimOk _ _ _ _ _ _ _ _ -> pTm _ _ |- _ => apply Ha; assumption end.
    (* fall *)
    - intros ?D ?r ?w ?a ?h ?Ho. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
      match goal with Ha : forall D r w a h, elimOk _ _ _ _ _ _ _ _ -> pTm _ _ |- _ => apply Ha; assumption end.
    (* sig *)
    - intros D0 r0 w0 Ho.
      match goal with Hc : forall D r w, projOk _ _ _ _ _ _ _ _ _ _ _ -> exists h, _ |- _ => destruct (Hc D0 r0 w0 Ho) as [h0 Hs] end.
      split.
      + match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t |- _ => apply IH end. exact h0.
      + intros h1. match goal with IH : forall D r w a h t, pTm _ t -> pTmEq _ t t |- _ => apply IH end.
        match goal with XG : forall D r w a h, LR _ _ _ _ _ _ |- _ =>
          destruct (LR_irrel_g _ _ _ _ _ _ (XG D0 r0 w0 _ h0) _ (XG D0 r0 w0 _ h1)) as [_ [E _]] end.
        apply E. exact Hs.
    (* sum *)
    - eexists; eexists. splits_g; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[a [-> Ha]] | [[b [-> Hb]] | Hn]] end.
      + left. eexists; eexists. splits_g; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right; left. eexists; eexists. splits_g; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t, IH2 : forall t, pTm _ t -> pTmEq _ t t |- _ =>
          first [apply IH2; assumption | apply IH; assumption] end.
      + right; right. split; assumption.
    (* id *)
    - eexists; eexists. splits_g; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[x1 [Ex [Hx [Hax Hbx]]]] | Hn] end.
      + left. exists x1, x1. splits_g; auto.
        all: match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right. split; assumption.
    (* open *)
    - splits_g; try assumption. intros Eh Ek.
      match goal with IH : forall t, pTm _ t -> pTmEq _ t t, Hu : _ -> _ = _ -> pTm _ _ |- _ => apply IH; apply Hu; assumption end.
    (* closed *)
    - eexists; eexists. splits_g; try eassumption.
      match goal with Hc : _ \/ _ |- _ => destruct Hc as [[a [-> Ha]] | Hn] end.
      + left. eexists; eexists. splits_g; [reflexivity | reflexivity |].
        match goal with IH : forall t, pTm _ t -> pTmEq _ t t |- _ => apply IH; assumption end.
      + right. split; assumption.
    (* ext *)
    - splits_g; try assumption. intros Eh Ek D0 r0 w0 b' Hb' Ht.
      match goal with IH : forall D r w t, pTm _ t -> pTmEq _ t t, Hu : _ = _ -> _ = _ -> forall D r w b', _ -> _ -> pTm _ _ |- _ =>
        apply IH; apply Hu; assumption end.
  Qed.

  Theorem LR_tyrefl_g G A k P : LR l rec G A k P -> pEq P A.
  Proof.
    induction 1;
      try (match goal with E : PackEq ?P0 ?Q, IH : pEq ?P0 _ |- pEq ?Q _ => exact (PE_eq1 _ _ _ E IH) end; fail);
      cbn; unfold binderEq; splits_g;
      try (apply tyeq_refl; first [assumption | eapply redTy_isty_l_g; eassumption]);
      try assumption.
    all: try (eexists; splits_g; [eassumption | assumption | apply tyeq_refl; eapply redTy_isty_r_g; eassumption]).
    all: try (do 2 eexists; splits_g; [eassumption | assumption | assumption]).
    all: try (do 3 eexists; splits_g; [eassumption | assumption | apply eq_refl'; assumption | apply eq_refl'; assumption]).
    all: try (eexists; splits_g; [eassumption | assumption]).
    all: try (do 2 eexists; splits_g; [eassumption | assumption | apply eq_refl'; assumption]).
    all: do 2 eexists; splits_g; [eassumption | assumption | assumption].
  Qed.
End Refl.

End Generic.
