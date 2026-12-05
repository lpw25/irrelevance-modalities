(** * Joinable reducible terms are related.

    Two reducible, declaratively equal terms that reduce to a common term
    are related: reduction is deterministic, so they reach the same weak
    head normal forms, and the eliminations of the clauses join too. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReAnti
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgFwd.

Section Generic.
Context {ph : phase} {fi : Prop}.
Local Notation LR := (LRg ph fi).
Local Notation redTm := (redTmg ph).
Local Notation funTm := (funTmg ph).
Local Notation funTmEq := (funTmEqg ph).
Local Notation sigTm := (sigTmg ph).
Local Notation sigTmEq := (sigTmEqg ph).

Ltac splits_g := repeat match goal with |- _ /\ _ => split end.

Lemma join_whnf t u v w w' : reds ph t v -> reds ph u v -> reds ph t w -> whnf ph w -> reds ph u w' -> whnf ph w' ->
  w = w'.
Proof.
  intros Rt Ru Rw Hw Rw' Hw'. pose proof (reds_prefix _ _ _ _ Rt Rw Hw) as Rvw.
  exact (reds_whnf_det _ _ _ _ (reds_trans _ _ _ _ Ru Rvw) Hw Rw' Hw').
Qed.

Definition JoinProp G A k P : Prop :=
  forall t u v, reds ph t v -> reds ph u v -> pTm P t -> pTm P u -> tmeq G t u A k -> pTmEq P t u.

Section Join.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).
  Hypothesis Hrec_pack : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k ->
    exists P, rec G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

  Let props := LR_props_g (ph:=ph) (fi:=fi) l rec Hrec_refl Hrec_conv.
  Let refl := LR_tmrefl_g (ph:=ph) (fi:=fi) l rec Hrec_refl.

  Ltac start := intros ?t ?u ?v ?Rt ?Ru ?Ht ?Hu ?Etu; cbn in *.

  Theorem LR_join_g G A k P : LR l rec G A k P -> JoinProp G A k P.
  Proof.
    induction 1.
    (* prop *)
    - start. unfold irrTm, irrTmEq in *. splits_g; assumption.
    (* universe *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [N1 _]. destruct (Hru Hk) as [N2 _]. splits_g; try assumption.
      pose proof (kle_kleq0 _ _ k0) as Hq. pose proof (isty_usort _ k' w) as HU.
      assert (Dc : forall X, typ G X A k -> isty G X k')
        by (intros X HX; exact (decode _ _ _ (typ_lower _ _ _ _ _ Hq HU (ty_conv _ _ _ _ _ HX (proj2 (proj2 (proj2 r))))))).
      destruct (Hrec_pack _ _ _ l0 w h (Dc _ Ht)) as [P0 [X0 C0]].
      destruct (Hrec_pack _ _ _ l0 w h (Dc _ Hu)) as [P1 [X1 _]].
      exists P0. splits_g; [constructor; exact X0 | exists P1; constructor; exact X1 |].
      apply C0; [exact (Dc _ Hu) | apply tyeq_decode; eapply tmeq_lower; [exact Hq | exact HU | eapply eq_conv; [exact Etu | apply r]]].
    (* neutral *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [n1 [R1 N1]]. destruct (Hru Hk) as [n2 [R2 N2]].
      exists n1, n2. splits_g; assumption.
    (* unit *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      split; [exact (Hrt Hk) | exact (Hru Hk)].
    (* pi, fall *)
    - start; pose proof Ht as Ft; pose proof Hu as Fu; destruct Ht as [Ht Hrt]; destruct Hu as [Hu Hru];
      refine (conj Ft (conj Fu (conj Etu _))); intros Hk D r0 w0 a ha Ho;
      destruct (Hrt Hk) as (_ & H1 & _); destruct (Hru Hk) as (_ & H2 & _);
      match goal with IH : forall D r w a h, JoinProp D _ _ (PG D r w a h) |- _ => eapply (IH D r0 w0 a ha) end;
      [ first [apply reds_app | apply reds_inst]; apply ren_reds; exact Rt
      | first [apply reds_app | apply reds_inst]; apply ren_reds; exact Ru
      | exact (H1 D r0 w0 a ha Ho) | exact (H2 D r0 w0 a ha Ho)
      | apply (proj2 Ho); eapply ren_tmeq; eassumption ].
    - start; pose proof Ht as Ft; pose proof Hu as Fu; destruct Ht as [Ht Hrt]; destruct Hu as [Hu Hru];
      refine (conj Ft (conj Fu (conj Etu _))); intros Hk D r0 w0 a ha Ho;
      destruct (Hrt Hk) as (_ & H1 & _); destruct (Hru Hk) as (_ & H2 & _);
      match goal with IH : forall D r w a h, JoinProp D _ _ (PG D r w a h) |- _ => eapply (IH D r0 w0 a ha) end;
      [ first [apply reds_app | apply reds_inst]; apply ren_reds; exact Rt
      | first [apply reds_app | apply reds_inst]; apply ren_reds; exact Ru
      | exact (H1 D r0 w0 a ha Ho) | exact (H2 D r0 w0 a ha Ho)
      | apply (proj2 Ho); eapply ren_tmeq; eassumption ].
    (* sig *)
    - start. pose proof Ht as St. pose proof Hu as Su. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru].
      refine (conj St (conj Su (conj Etu _))). intros Hk D0 r0 w0 Ho. pose proof Ho as (O1 & O2 & O3 & O4).
      destruct (Hrt Hk) as [_ Hct]. destruct (Hru Hk) as [_ Hcu].
      destruct (Hct D0 r0 w0 Ho) as [ht Hst]. destruct (Hcu D0 r0 w0 Ho) as [hu Hsu].
      assert (Ef : pTmEq (PF D0 r0 w0) (tfst kA kB (ren r0 t)) (tfst kA kB (ren r0 u))).
      { match goal with IH : forall D r w, JoinProp D _ _ (PF D r w) |- _ => eapply (IH D0 r0 w0) end;
          [apply reds_fst, ren_reds; exact Rt | apply reds_fst, ren_reds; exact Ru | exact ht | exact hu |].
        apply O2. eapply ren_tmeq; eassumption. }
      split; [exact Ef|]. intros hh.
      pose proof (p D0 r0 w0 _ _ hh hu Ef) as Eq.
      pose proof (proj2 ((proj2 (proj2 (props _ _ _ _ (l1 D0 r0 w0 _ hh)))) _ _ (l1 D0 r0 w0 _ hu) Eq)) as CG.
      apply (H0 D0 r0 w0 _ hh _ _ (tsnd kA kB (ren r0 v))).
      + apply reds_snd, ren_reds; exact Rt.
      + apply reds_snd, ren_reds; exact Ru.
      + exact (PE_tm1 _ _ _ (LR_irrel_g _ _ _ _ _ _ (l1 D0 r0 w0 _ ht) _ (l1 D0 r0 w0 _ hh)) Hst).
      + exact (PE_tm2 _ _ _ CG Hsu).
      + apply O4; [eapply ren_tmeq; eassumption | exact hh].
    (* sum *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [w1 [R1 C1]]. destruct (Hru Hk) as [w2 [R2 C2]].
      exists w1, w2. splits_g; try assumption.
      assert (Wh : forall w0, ((exists a, w0 = tinl k0 a /\ pTm P1 a) \/ (exists b, w0 = tinr k0 b /\ pTm P2 b) \/
                                neutral ph w0) -> whnf ph w0)
        by (intros w0 [(a & -> & _) | [(b & -> & _) | Hn]]; [exact I | exact I | exact (proj1 Hn)]).
      pose proof (join_whnf _ _ _ _ _ Rt Ru (proj1 R1) (Wh _ C1) (proj1 R2) (Wh _ C2)) as <-.
      destruct C1 as [(a & -> & Ha) | [(b & -> & Hb) | Hn]].
      + left. exists a, a. splits_g; [reflexivity | reflexivity | eapply refl; eassumption].
      + right; left. exists b, b. splits_g; [reflexivity | reflexivity | eapply refl; eassumption].
      + right; right. split; assumption.
    (* id *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [w1 [R1 C1]]. destruct (Hru Hk) as [w2 [R2 C2]].
      exists w1, w2. splits_g; try assumption.
      assert (Wh : forall w0, ((exists x, w0 = trefl kA x /\ pTm PA x /\ tmeq G a x A0 kA /\ tmeq G b x A0 kA) \/
                                neutral ph w0) -> whnf ph w0)
        by (intros w0 [(x & -> & _) | Hn]; [exact I | exact (proj1 Hn)]).
      pose proof (join_whnf _ _ _ _ _ Rt Ru (proj1 R1) (Wh _ C1) (proj1 R2) (Wh _ C2)) as <-.
      destruct C1 as [(x & -> & Hx & Hax & Hbx) | Hn].
      + left. exists x, x. splits_g; try reflexivity; try assumption. eapply refl; eassumption.
      + right. split; assumption.
    (* open *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [W1 C1]. destruct (Hru Hk) as [W2 C2]. splits_g; try assumption. intros Eh.
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      apply (IHLRg _ _ _ (reds_unbox _ _ _ _ Rt) (reds_unbox _ _ _ _ Ru) (C1 Eh) (C2 Eh)).
      apply cong_unbox; [eapply tmeq_lower; [exact Hq | exact HO | eapply eq_conv; [exact Etu | apply r]] | destruct P; [apply hp_erase|]; exact h | exact HA0].
    (* closed *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [w1 [R1 C1]]. destruct (Hru Hk) as [w2 [R2 C2]].
      exists w1, w2. splits_g; try assumption.
      assert (Wh : forall w0, ((exists a, w0 = tcbox P a /\ pTm PA a) \/ neutral ph w0) -> whnf ph w0)
        by (intros w0 [(a & -> & _) | Hn]; [exact I | exact (proj1 Hn)]).
      pose proof (join_whnf _ _ _ _ _ Rt Ru (proj1 R1) (Wh _ C1) (proj1 R2) (Wh _ C2)) as <-.
      destruct C1 as [(a & -> & Ha) | Hn].
      + left. exists a, a. splits_g; [reflexivity | reflexivity | eapply refl; eassumption].
      + right. split; assumption.
    (* ext *)
    - start. destruct Ht as [Ht Hrt]. destruct Hu as [Hu Hru]. splits_g; try assumption. intros Hk.
      destruct (Hrt Hk) as [W1 C1]. destruct (Hru Hk) as [W2 C2]. splits_g; try assumption.
      intros HP D r0 w0 b' Hb' Hbb.
      pose proof (wren_haspred _ _ _ Pe w0 h) as hD. pose proof (ren_isty _ _ _ _ _ i w0) as iD.
      assert (EA : tyeq D (ren r0 A) (text P k0 (ren r0 A0) b') k).
      { eapply outS_ty_g; [exact hD | exact k1 | | exact iD | exact Hb' | exact Hbb].
        pose proof (ren_tyeq _ _ _ _ _ _ (proj2 (proj2 (proj2 r))) w0) as E. exact E. }
      pose proof (ext_isty_g _ P _ _ _ hD iD Hb') as iX. pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : forall D r w, JoinProp D (ren r A0) k0 (PF D r w) |- _ =>
        apply (IH D r0 w0 _ _ _ (reds_outS_g _ _ _ _ HP (ren_reds _ _ _ _ Rt)) (reds_outS_g _ _ _ _ HP (ren_reds _ _ _ _ Ru))
                 (C1 HP D r0 w0 b' Hb' Hbb) (C2 HP D r0 w0 b' Hb' Hbb)) end.
      eapply cong_outS; [eapply tmeq_lower; [exact Hq | exact iX | eapply eq_conv; [eapply ren_tmeq; [exact Etu | exact w0] | exact EA]] | apply eq_refl', ty_wkr; exact Hb' | exact iD].
    (* conv *)
    - intros t u v Rt Ru Ht Hu Etu. apply (PE_tmeq1 _ _ _ _ E).
      apply (IHLRg t u v Rt Ru (PE_tm2 _ _ _ E Ht) (PE_tm2 _ _ _ E Hu) Etu).
  Qed.
End Join.
End Generic.
