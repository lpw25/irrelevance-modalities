(** * Neutral reflection for the layer-e relation.

    Well-typed neutral terms are reducible, and well-typed neutral terms
    that are declaratively equal are reducibly equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Neutrals *)

Lemma redTm_refl G t A k : typ G t A k -> redTm G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

Lemma redTy_refl G A k : isty G A k -> redTy G A A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Lemma wnf_ne G n A k : typ G n A k -> neutral phe n -> wnf G n A k.
Proof. intros H [Hw _]. exists n. split; [apply redTm_refl; exact H | exact Hw]. Qed.

Lemma hasnf_ne n : neutral phe n -> hasnf n.
Proof. intros [Hw _]. exists n. split; [constructor | exact Hw]. Qed.

Lemma ne_app kB f a : neutral phe f -> neutral phe (tapp kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_inst kB f a : neutral phe f -> neutral phe (tinst kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_fst kA kB p : neutral phe p -> neutral phe (tfst kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_snd kA kB p : neutral phe p -> neutral phe (tsnd kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_unbox P a : neutral phe a -> neutral phe (tunbox P a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_sel a : neutral phe a -> neutral phe (tsel a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_flet kC k A C a N : fletirr phe k A = None -> neutral phe a -> neutral phe (tflet kC k A C a N).
Proof. intros Hk [Hw Hc]. split; [cbn; split; [exact Hk | split; [exact Hw | destruct a; cbn in *; tauto]] | cbn; tauto]. Qed.

(** Under [¶ₑ] the [♭]-lock is invisible. *)
Lemma typ_flat_in_e G t A k : haspred G Pe -> typ G t A k -> typ (elock Mflat :: G) t A k.
Proof.
  intros Hp H. pose proof (ren_typ _ _ _ _ _ _ H (wren_flat_in_phase _ (typ_wf _ _ _ _ H) (hp_erase _ Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.
Lemma isty_flat_in_e G A k : haspred G Pe -> isty G A k -> isty (elock Mflat :: G) A k.
Proof.
  intros Hp H. pose proof (ren_isty _ _ _ _ _ H (wren_flat_in_phase _ (isty_wf _ _ _ H) (hp_erase _ Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.
Lemma tmeq_flat_in_e G a b A k : haspred G Pe -> tmeq G a b A k -> tmeq (elock Mflat :: G) a b A k.
Proof.
  intros Hp H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_flat_in_phase _ (tmeq_wf _ _ _ _ _ H) (hp_erase _ Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.
Lemma tyeq_flat_in_e G A B k : haspred G Pe -> tyeq G A B k -> tyeq (elock Mflat :: G) A B k.
Proof.
  intros Hp H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_flat_in_phase _ (tyeq_wf _ _ _ _ H) (hp_erase _ Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.

(** [♮] of an element of a type that reduces to [♯A₀]. *)
Lemma sel_typ_e G n A k k0 A0 : haspred G Pe -> typ G n A k -> redTy G A (tsharp k0 A0) k -> kle k0 k ->
  isty G A0 k0 -> typ G (tsel n) A0 k0.
Proof.
  intros Hp Hn R Hk HA0.
  assert (HS : isty G (tsharp k0 A0) k0) by (apply decode, ty_sharpform, isty_code_e; assumption).
  apply ty_sel; [apply isty_flat_in_e; assumption|].
  apply typ_flat_in_e; [assumption|].
  eapply typ_lower; [apply kle_kleq0; exact Hk | exact HS | eapply ty_conv; [exact Hn | apply R]].
Qed.

Lemma sel_tmeq_e G n m A k k0 A0 : haspred G Pe -> tmeq G n m A k -> redTy G A (tsharp k0 A0) k -> kle k0 k ->
  isty G A0 k0 -> tmeq G (tsel n) (tsel m) A0 k0.
Proof.
  intros Hp Hn R Hk HA0.
  assert (HS : isty G (tsharp k0 A0) k0) by (apply decode, ty_sharpform, isty_code_e; assumption).
  apply cong_sel; [apply isty_flat_in_e; assumption|].
  apply tmeq_flat_in_e; [assumption|].
  eapply tmeq_lower; [apply kle_kleq0; exact Hk | exact HS | eapply eq_conv; [exact Hn | apply R]].
Qed.

Lemma haspred_any G P : haspred G Pe -> haspred G P.
Proof. intros H; destruct P; [apply hp_erase |]; exact H. Qed.

(** A neutral type is reducible, at any level. *)
Lemma LR_ne_ty l rec G X k : wf G -> haspred G Pe -> isty G X k -> neutral phe X ->
  {P : Pack & (LR l rec G X k P * (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> pEq P Y))%type}.
Proof.
  intros Hw Hp HX NX. destruct k as [i|i|].
  - exists (nePack G X (kT i) X). split.
    + apply LRne; [exact Hw | exact Hp | exact I | apply redTy_refl; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits; [apply redTy_refl; exact HY | exact NY | exact E].
  - exists (nePack G X (kG i) X). split.
    + apply LRne; [exact Hw | exact Hp | exact I | apply redTy_refl; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits; [apply redTy_refl; exact HY | exact NY | exact E].
  - exists (propPack G X kP). split; [apply LRprop; assumption|]. intros Y HY NY E; cbn; split; assumption.
Qed.

Definition Reflects G A k P : Prop :=
  (forall n, typ G n A k -> neutral phe n -> pTm P n) /\
  (forall n m, typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k -> pTmEq P n m).

(** ** Functions, generically in the elimination *)

Section FunRefl.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f a, neutral phe f -> neutral phe (elim f a).
  Hypothesis IG : forall D r w a h, Reflects D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_ne irr n : typ G n A k -> neutral phe n -> funTm G A k PF PG elim Cod kC irr n.
  Proof.
    intros Hn Nn. split; [exact Hn|]. intros Hk. split; [apply wnf_ne; assumption|]. split.
    - intros D r w a h [Ho _]. apply (proj1 (IG D r w a h)).
      + apply Ho. eapply ren_typ; eassumption.
      + apply Helim, ren_neutral, Nn.
    - intros D r w a b h hb _ Ho Ho2. destruct (Ho2 (ren r n)) as [Ht2 He]; [eapply ren_typ; eassumption|].
      apply (proj2 (IG D r w a h)); [ | exact Ht2 | apply Helim, ren_neutral, Nn | apply Helim, ren_neutral, Nn | exact He].
      apply (proj1 Ho). eapply ren_typ; eassumption.
  Qed.

  Lemma funTmEq_ne irr n m : typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k ->
    funTmEq G A k PF PG elim Cod kC irr n m.
  Proof.
    intros Hn Hm Nn Nm Hnm. split; [apply funTm_ne; assumption|]. split; [apply funTm_ne; assumption|].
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

  Ltac ne_tm := intros nt Hn Nn.
  Ltac ne_eq := intros nt mt Hn Hm Nn Nm Hnm.

  Theorem LR_reflect G A k P : LR l rec G A k P -> Reflects G A k P.
  Proof.
    induction 1; split; cbn; unfold irrTm, irrTmEq.
    (* prop *)
    - auto.
    - auto.
    (* universe *)
    - ne_tm. split; [exact Hn|]. intros Hk. split; [apply hasnf_ne; exact Nn|].
      pose proof (kle_kleq0 _ _ k0) as Hq. pose proof (isty_usort _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX Nn) as [P0 [X0 _]]. exists P0. constructor. exact X0.
    - ne_eq. splits; try assumption. intros Hk. split; [apply hasnf_ne; exact Nn|].
      split; [apply hasnf_ne; exact Nm|].
      pose proof (kle_kleq0 _ _ k0) as Hq. pose proof (isty_usort _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      assert (HY : isty G mt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hm | apply r]]).
      assert (HE : tyeq G nt mt k') by (apply tyeq_decode; eapply tmeq_lower; [exact Hq | exact HU | eapply eq_conv; [exact Hnm | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX Nn) as [P0 [X0 E0]].
      destruct (Hrec_ne G mt k' l0 w h HY Nm) as [P1 [X1 _]].
      exists P0. splits; [constructor; exact X0 | exists P1; constructor; exact X1 | apply E0; assumption].
    (* neutral *)
    - ne_tm. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl; exact Hn | exact Nn].
    - ne_eq. splits; try assumption. intros Hk. exists nt, mt. splits; try (apply redTm_refl; assumption); assumption.
    (* unit *)
    - ne_tm. split; [exact Hn|]. intros Hk. apply wnf_ne; assumption.
    - ne_eq. splits; try assumption. intros Hk. split; apply wnf_ne; assumption.
    (* pi *)
    - ne_tm. apply funTm_ne; [intros; apply ne_app; assumption | assumption | exact Hn | exact Nn].
    - ne_eq. apply funTmEq_ne; [intros; apply ne_app; assumption | assumption ..].
    (* fall *)
    - ne_tm. apply funTm_ne; [intros; apply ne_inst; assumption | assumption | exact Hn | exact Nn].
    - ne_eq. apply funTmEq_ne; [intros; apply ne_inst; assumption | assumption ..].
    (* exists *)
    - ne_tm. unfold exTm. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl; exact Hn | right; exact Nn].
    - ne_eq. unfold exTmEq. splits; try assumption. intros Hk. exists nt, mt.
      splits; try (apply redTm_refl; assumption). right; split; assumption.
    (* sig *)
    - ne_tm. split; [exact Hn|]. intros Hk. split; [apply wnf_ne; assumption|].
      intros D0 r0 w0 (H1 & H2 & H3 & H4).
      assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
      pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
      exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)).
      + apply H3; [eapply ren_typ; eassumption | exact hf].
      + apply ne_snd, ren_neutral, Nn.
    - ne_eq. split; [|split; [|split; [exact Hnm|]]].
      + split; [exact Hn|]. intros Hk. split; [apply wnf_ne; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd, ren_neutral, Nn].
      + split; [exact Hm|]. intros Hk. split; [apply wnf_ne; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst _ _ _ (ren_neutral _ r0 _ Nm))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd, ren_neutral, Nm].
      + intros Hk D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hfn : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        assert (Hfm : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hfm (ne_fst _ _ _ (ren_neutral _ r0 _ Nm))) as hm.
        assert (Heq : pTmEq (PF D0 r0 w0) (tfst kA kB (ren r0 nt)) (tfst kA kB (ren r0 mt))).
        { apply (proj2 (H D0 r0 w0)); try assumption; try (apply ne_fst, ren_neutral; assumption).
          apply H2. eapply ren_tmeq; eassumption. }
        split; [exact Heq|]. intros hh.
        apply (proj2 (H0 D0 r0 w0 _ hh)).
        * apply H3; [eapply ren_typ; eassumption | exact hh].
        * eapply ty_conv; [apply H3; [eapply ren_typ; eassumption | exact hm] |].
          apply tyeq_sym. eapply LR_pEq; [apply l1 | apply (p D0 r0 w0 _ _ hh hm Heq)].
        * apply ne_snd, ren_neutral, Nn.
        * apply ne_snd, ren_neutral, Nm.
        * apply H4; [eapply ren_tmeq; eassumption | exact hh].
    (* sum *)
    - ne_tm. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl; exact Hn | right; right; exact Nn].
    - ne_eq. splits; try assumption. intros Hk. exists nt, mt.
      splits; try (apply redTm_refl; assumption). right; right; split; assumption.
    (* id *)
    - ne_tm. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl; exact Hn | right; exact Nn].
    - ne_eq. splits; try assumption. intros Hk. exists nt, mt.
      splits; try (apply redTm_refl; assumption). right; split; assumption.
    (* open *)
    - ne_tm. split; [exact Hn|]. intros Hk. split; [apply wnf_ne; assumption|].
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : Reflects _ _ _ _ |- _ => apply (proj1 IH) end; [| apply ne_unbox; exact Nn].
      apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) end].
    - ne_eq. splits; try assumption. intros Hk. split; [apply wnf_ne; assumption|].
      split; [apply wnf_ne; assumption|].
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : Reflects _ _ _ _ |- _ => apply (proj2 IH) end; try (apply ne_unbox; assumption).
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) end].
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hm | apply r]] | apply haspred_any; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) end].
      + apply cong_unbox; [eapply tmeq_lower; [exact Hq | exact HO | eapply eq_conv; [exact Hnm | apply r]] | apply haspred_any; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) end].
    (* closed *)
    - auto.
    - auto.
    (* flat *)
    - ne_tm. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl; exact Hn | right; exact Nn].
    - ne_eq. splits; try assumption. intros Hk. exists nt, mt.
      splits; try (apply redTm_refl; assumption). right; split; assumption.
    (* sharp *)
    - ne_tm. split; [exact Hn|]. intros Hk. split; [apply wnf_ne; assumption|].
      match goal with IH : Reflects _ _ _ _ |- _ => apply (proj1 IH) end; [| apply ne_sel; exact Nn].
      eapply sel_typ_e; try eassumption. match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) end.
    - ne_eq. splits; try assumption. intros Hk. split; [apply wnf_ne; assumption|].
      split; [apply wnf_ne; assumption|].
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ X))) as HA0 end.
      match goal with IH : Reflects _ _ _ _ |- _ => apply (proj2 IH) end; try (apply ne_sel; assumption).
      + eapply sel_typ_e; eassumption.
      + eapply sel_typ_e; eassumption.
      + eapply sel_tmeq_e; eassumption.
    (* conv *)
    - ne_tm. apply (PE_tm1 _ _ _ E). match goal with IH : Reflects _ _ _ _ |- _ => apply (proj1 IH); assumption end.
    - ne_eq. apply (PE_tmeq1 _ _ _ _ E). match goal with IH : Reflects _ _ _ _ |- _ => apply (proj2 IH); assumption end.
  Qed.
End Reflect.

Theorem LRl_reflect l G A k P : LRl l G A k P -> Reflects G A k P.
Proof.
  destruct l; cbn; apply LR_reflect.
  - intros; lia.
  - intros G0 X k0 _ Hw Hp HX NX. destruct l; cbn; apply LR_ne_ty; assumption.
Qed.
