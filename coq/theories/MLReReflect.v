(** * Neutral reflection for the layer-e relation.

    Well-typed neutral terms are reducible2, and well-typed neutral terms
    that are declaratively equal are reducibly equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Neutrals *)

Lemma redTm_refl2 G t A k : typ G t A k -> redTm G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

Lemma redTy_refl2 G A k : isty G A k -> redTy G A A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Lemma wnf_ne2 G n A k : typ G n A k -> neutral phe n -> wnf G n A k.
Proof. intros H [Hw _]. exists n. split; [apply redTm_refl2; exact H | exact Hw]. Qed.

Lemma hasnf_ne2 n : neutral phe n -> hasnf n.
Proof. intros [Hw _]. exists n. split; [constructor | exact Hw]. Qed.

Lemma ne_app2 kB f a : neutral phe f -> neutral phe (tapp kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_inst2 kB f a : neutral phe f -> neutral phe (tinst kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_fst2 kA kB p : neutral phe p -> neutral phe (tfst kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_snd2 kA kB p : neutral phe p -> neutral phe (tsnd kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_unbox2 P a : neutral phe a -> neutral phe (tunbox P a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma haspred_any2 G P : haspred G Pe -> haspred G P.
Proof. intros H; destruct P; [apply hp_erase |]; exact H. Qed.

(** A neutral type is reducible2, at any level. *)
Lemma LR_ne_ty2 l rec G X k : wf G -> haspred G Pe -> isty G X k -> neutral phe X ->
  {P : Pack & (LR2 l rec G X k P * (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> pEq P Y))%type}.
Proof.
  intros Hw Hp HX NX. destruct k as [i|i|].
  - exists (nePack2 G X (kT i) X). split.
    + apply LRne2; [exact Hw | exact Hp | exact I | apply redTy_refl2; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits2; [apply redTy_refl2; exact HY | exact NY | exact E].
  - exists (nePack2 G X (kG i) X). split.
    + apply LRne2; [exact Hw | exact Hp | exact I | apply redTy_refl2; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits2; [apply redTy_refl2; exact HY | exact NY | exact E].
  - exists (propPack G X kP). split; [apply LRprop2; assumption|]. intros Y HY NY E; cbn; split; assumption.
Qed.

Definition Reflects2 G A k P : Prop :=
  (forall n, typ G n A k -> neutral phe n -> pTm P n) /\
  (forall n m, typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k -> pTmEq P n m).

(** ** Functions, generically in the elimination *)

Section FunRefl.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f a, neutral phe f -> neutral phe (elim f a).
  Hypothesis IG : forall D r w a h, Reflects2 D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_ne2 irr n : typ G n A k -> neutral phe n -> funTm G A k PF PG elim Cod kC irr n.
  Proof.
    intros Hn Nn. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|]. split.
    - intros D r w a h [Ho _]. apply (proj1 (IG D r w a h)).
      + apply Ho. eapply ren_typ; eassumption.
      + apply Helim, ren_neutral, Nn.
    - intros D r w a b h hb _ Ho Ho2. destruct (Ho2 (ren r n)) as [Ht2 He]; [eapply ren_typ; eassumption|].
      apply (proj2 (IG D r w a h)); [ | exact Ht2 | apply Helim, ren_neutral, Nn | apply Helim, ren_neutral, Nn | exact He].
      apply (proj1 Ho). eapply ren_typ; eassumption.
  Qed.

  Lemma funTmEq_ne2 irr n m : typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k ->
    funTmEq G A k PF PG elim Cod kC irr n m.
  Proof.
    intros Hn Hm Nn Nm Hnm. split; [apply funTm_ne2; assumption|]. split; [apply funTm_ne2; assumption|].
    split; [exact Hnm|]. intros Hk D r w a h Ho. apply (proj2 (IG D r w a h)).
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply Helim, ren_neutral, Nn.
    - apply Helim, ren_neutral, Nm.
    - apply (proj2 Ho). eapply ren_tmeq; eassumption.
  Qed.
End FunRefl.

Section Reflect.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_ne : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k -> neutral phe X ->
    {P : Pack & (rec G X k P * (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> pEq P Y))%type}.

  Ltac ne_tm2 := intros nt Hn Nn.
  Ltac ne_eq2 := intros nt mt Hn Hm Nn Nm Hnm.

  Theorem LR_reflect2 G A k P : LR2 l rec G A k P -> Reflects2 G A k P.
  Proof.
    induction 1; split; cbn; unfold irrTm, irrTmEq.
    (* prop *)
    - auto.
    - auto.
    (* universe *)
    - ne_tm2. split; [exact Hn|]. intros Hk. split; [apply hasnf_ne2; exact Nn|].
      pose proof (kle_kleq02 _ _ k0) as Hq2. pose proof (isty_usort2 _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX Nn) as [P0 [X0 _]]. exists P0. constructor. exact X0.
    - ne_eq2. splits2; try assumption. intros Hk. split; [apply hasnf_ne2; exact Nn|].
      split; [apply hasnf_ne2; exact Nm|].
      pose proof (kle_kleq02 _ _ k0) as Hq2. pose proof (isty_usort2 _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      assert (HY : isty G mt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hm | apply r]]).
      assert (HE : tyeq G nt mt k') by (apply tyeq_decode; eapply tmeq_lower; [exact Hq2 | exact HU | eapply eq_conv; [exact Hnm | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX Nn) as [P0 [X0 E0]].
      destruct (Hrec_ne G mt k' l0 w h HY Nm) as [P1 [X1 _]].
      exists P0. splits2; [constructor; exact X0 | exists P1; constructor; exact X1 | apply E0; assumption].
    (* neutral *)
    - ne_tm2. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl2; exact Hn | exact Nn].
    - ne_eq2. splits2; try assumption. intros Hk. exists nt, mt. splits2; try (apply redTm_refl2; assumption); assumption.
    (* unit *)
    - ne_tm2. split; [exact Hn|]. intros Hk. apply wnf_ne2; assumption.
    - ne_eq2. splits2; try assumption. intros Hk. split; apply wnf_ne2; assumption.
    (* pi *)
    - ne_tm2. apply funTm_ne2; [intros; apply ne_app2; assumption | assumption | exact Hn | exact Nn].
    - ne_eq2. apply funTmEq_ne2; [intros; apply ne_app2; assumption | assumption ..].
    (* fall *)
    - ne_tm2. apply funTm_ne2; [intros; apply ne_inst2; assumption | assumption | exact Hn | exact Nn].
    - ne_eq2. apply funTmEq_ne2; [intros; apply ne_inst2; assumption | assumption ..].
    (* sig *)
    - ne_tm2. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
      intros D0 r0 w0 (H1 & H2 & H3 & H4).
      assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
      pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
      exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)).
      + apply H3; [eapply ren_typ; eassumption | exact hf].
      + apply ne_snd2, ren_neutral, Nn.
    - ne_eq2. split; [|split; [|split; [exact Hnm|]]].
      + split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd2, ren_neutral, Nn].
      + split; [exact Hm|]. intros Hk. split; [apply wnf_ne2; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nm))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd2, ren_neutral, Nm].
      + intros Hk D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hfn : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        assert (Hfm : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hfm (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nm))) as hm.
        assert (Heq : pTmEq (PF D0 r0 w0) (tfst kA kB (ren r0 nt)) (tfst kA kB (ren r0 mt))).
        { apply (proj2 (H D0 r0 w0)); try assumption; try (apply ne_fst2, ren_neutral; assumption).
          apply H2. eapply ren_tmeq; eassumption. }
        split; [exact Heq|]. intros hh.
        apply (proj2 (H0 D0 r0 w0 _ hh)).
        * apply H3; [eapply ren_typ; eassumption | exact hh].
        * eapply ty_conv; [apply H3; [eapply ren_typ; eassumption | exact hm] |].
          apply tyeq_sym. eapply LR_pEq2; [apply l1 | apply (p D0 r0 w0 _ _ hh hm Heq)].
        * apply ne_snd2, ren_neutral, Nn.
        * apply ne_snd2, ren_neutral, Nm.
        * apply H4; [eapply ren_tmeq; eassumption | exact hh].
    (* sum *)
    - ne_tm2. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl2; exact Hn | right; right; exact Nn].
    - ne_eq2. splits2; try assumption. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption). right; right; split; assumption.
    (* id *)
    - ne_tm2. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl2; exact Hn | right; exact Nn].
    - ne_eq2. splits2; try assumption. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption). right; split; assumption.
    (* open *)
    - ne_tm2. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
      match goal with X : LR2 _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq02 _ _ k1) as Hq2.
      match goal with IH : Reflects2 _ _ _ _ |- _ => apply (proj1 IH) end; [| apply ne_unbox2; exact Nn].
      apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any2; exact h | match goal with X : LR2 _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) end].
    - ne_eq2. splits2; try assumption. intros Hk. split; [apply wnf_ne2; assumption|].
      split; [apply wnf_ne2; assumption|].
      match goal with X : LR2 _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq02 _ _ k1) as Hq2.
      match goal with IH : Reflects2 _ _ _ _ |- _ => apply (proj2 IH) end; try (apply ne_unbox2; assumption).
      + apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any2; exact h | match goal with X : LR2 _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) end].
      + apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Hm | apply r]] | apply haspred_any2; exact h | match goal with X : LR2 _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) end].
      + apply cong_unbox; [eapply tmeq_lower; [exact Hq2 | exact HO | eapply eq_conv; [exact Hnm | apply r]] | apply haspred_any2; exact h | match goal with X : LR2 _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) end].
    (* closed, ext *)
    - auto.
    - auto.
    - auto.
    - auto.
    (* conv *)
    - ne_tm2. apply (PE_tm12 _ _ _ E). match goal with IH : Reflects2 _ _ _ _ |- _ => apply (proj1 IH); assumption end.
    - ne_eq2. apply (PE_tmeq12 _ _ _ _ E). match goal with IH : Reflects2 _ _ _ _ |- _ => apply (proj2 IH); assumption end.
  Qed.
End Reflect.

Theorem LRl_reflect2 l G A k P : LRl2 l G A k P -> Reflects2 G A k P.
Proof.
  destruct l; cbn; apply LR_reflect2.
  - intros; lia.
  - intros G0 X k0 _ Hw Hp HX NX. destruct l; cbn; apply LR_ne_ty2; assumption.
Qed.
