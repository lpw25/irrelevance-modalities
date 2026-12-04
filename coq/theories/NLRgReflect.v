(** * Neutral reflection for the layer-e relation.

    Well-typed neutral terms are reducible, and well-typed neutral terms
    that are declaratively equal are reducibly equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReReflect NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NCode.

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

(** ** Neutrals *)

Lemma redTm_refl_g G t A k : typ G t A k -> redTm G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

Lemma redTy_refl_g G A k : isty G A k -> redTy G A A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Lemma wnf_ne_g G n A k : typ G n A k -> neutral ph n -> wnf G n A k.
Proof. intros H [Hw _]. exists n. split; [apply redTm_refl_g; exact H | exact Hw]. Qed.

Lemma hasnf_ne_g n : neutral ph n -> hasnf n.
Proof. intros [Hw _]. exists n. split; [constructor | exact Hw]. Qed.

Lemma ne_app_g kB f a : neutral ph f -> neutral ph (tapp kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_inst_g kB f a : neutral ph f -> neutral ph (tinst kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_fst_g kA kB p : neutral ph p -> neutral ph (tfst kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_snd_g kA kB p : neutral ph p -> neutral ph (tsnd kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_unbox_g P a : neutral ph a -> neutral ph (tunbox P a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma haspred_any_g G P : haspred G Pe -> haspred G P.
Proof. intros H; destruct P; [apply hp_erase |]; exact H. Qed.


Lemma ne_outS_g P b x : holds ph P = false -> neutral ph x -> neutral ph (toutS P b x).
Proof. intros Hp [Hw Hc]. split; [cbn; splits_g; [exact Hp | exact Hw | destruct x; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma outS_ty_g D A P k0 A0 b b' k : haspred D Pe -> kle (kpred P (lvl k0)) k -> tyeq D A (text P k0 A0 b) k ->
  isty D A0 k0 -> typ D b' A0 k0 -> tmeq D b b' A0 k0 ->
  tyeq D A (text P k0 A0 b') k.
Proof.
  intros Hp Hk E Hi Hb' Hbb. eapply tyeq_trans; [exact E|]. eapply tyeq_kleq; [apply kle_kleq0; exact Hk|].
  apply tyeq_decode, cong_ext.
  - apply eq_refl'. apply isty_code_e; assumption.
  - apply eq_wkr. exact Hbb.
Qed.

Lemma ext_isty_g D P k0 A0 b : haspred D Pe -> isty D A0 k0 -> typ D b A0 k0 ->
  isty D (text P k0 A0 b) (kpred P (lvl k0)).
Proof. intros Hp Hi Hb. apply decode, ty_extform; [apply isty_code_e; assumption | apply ty_wkr; exact Hb]. Qed.

(** A neutral type is reducible, at any level. *)
Lemma LR_ne_ty_g l rec G X k : wf G -> haspred G Pe -> isty G X k -> neutral phe X ->
  {P : Pack & (LR l rec G X k P * (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> pEq P Y))%type}.
Proof.
  intros Hw Hp HX NX. destruct k as [i|i|].
  - exists (nePack G X (kT i) X). split.
    + apply LRne; [exact Hw | exact Hp | exact I | apply redTy_refl_g; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits_g; [apply redTy_refl_g; exact HY | exact NY | exact E].
  - exists (nePack G X (kG i) X). split.
    + apply LRne; [exact Hw | exact Hp | exact I | apply redTy_refl_g; exact HX | exact NX].
    + intros Y HY NY E. cbn. split; [exact E|]. exists Y. splits_g; [apply redTy_refl_g; exact HY | exact NY | exact E].
  - exists (propPack G X kP). split; [apply LRprop; assumption|]. intros Y HY NY E; cbn; split; assumption.
Qed.

Definition Reflects_g G A k P : Prop :=
  (forall n, typ G n A k -> neutral ph n -> pTm P n) /\
  (forall n m, typ G n A k -> typ G m A k -> neutral ph n -> neutral ph m -> tmeq G n m A k -> pTmEq P n m).

(** ** Functions, generically in the elimination *)

Section FunRefl.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f a, neutral ph f -> neutral ph (elim f a).
  Hypothesis IG : forall D r w a h, Reflects_g D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).

  Lemma funTm_ne_g irr n : typ G n A k -> neutral ph n -> funTm G A k PF PG elim Cod kC irr n.
  Proof.
    intros Hn Nn. split; [exact Hn|]. intros Hk. split; [apply wnf_ne_g; assumption|]. split.
    - intros D r w a h [Ho _]. apply (proj1 (IG D r w a h)).
      + apply Ho. eapply ren_typ; eassumption.
      + apply Helim, ren_neutral, Nn.
    - intros D r w a b h hb _ Ho Ho2. destruct (Ho2 (ren r n)) as [Ht2 He]; [eapply ren_typ; eassumption|].
      apply (proj2 (IG D r w a h)); [ | exact Ht2 | apply Helim, ren_neutral, Nn | apply Helim, ren_neutral, Nn | exact He].
      apply (proj1 Ho). eapply ren_typ; eassumption.
  Qed.

  Lemma funTmEq_ne_g irr n m : typ G n A k -> typ G m A k -> neutral ph n -> neutral ph m -> tmeq G n m A k ->
    funTmEq G A k PF PG elim Cod kC irr n m.
  Proof.
    intros Hn Hm Nn Nm Hnm. split; [apply funTm_ne_g; assumption|]. split; [apply funTm_ne_g; assumption|].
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
  (** Every type of a lower level has a pack (proved from layer e, in [NLRgPack]). *)
  Hypothesis Hrec_ne : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k ->
    exists P, rec G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

  Ltac ne_tm_g := intros nt Hn Nn.
  Ltac ne_eq_g := intros nt mt Hn Hm Nn Nm Hnm.

  Theorem LR_reflect_g G A k P : LR l rec G A k P -> Reflects_g G A k P.
  Proof.
    induction 1; split; cbn; unfold irrTm, irrTmEq.
    (* prop *)
    - auto.
    - auto.
    (* universe *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. split; [apply hasnf_ne_g; exact Nn|].
      pose proof (kle_kleq0 _ _ k0) as Hq. pose proof (isty_usort _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX) as [P0 [X0 _]]. exists P0. constructor. exact X0.
    - ne_eq_g. splits_g; try assumption. intros Hk. split; [apply hasnf_ne_g; exact Nn|].
      split; [apply hasnf_ne_g; exact Nm|].
      pose proof (kle_kleq0 _ _ k0) as Hq. pose proof (isty_usort _ k' w) as HU.
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      assert (HY : isty G mt k') by (apply decode; eapply typ_lower; [exact Hq | exact HU | eapply ty_conv; [exact Hm | apply r]]).
      assert (HE : tyeq G nt mt k') by (apply tyeq_decode; eapply tmeq_lower; [exact Hq | exact HU | eapply eq_conv; [exact Hnm | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX) as [P0 [X0 E0]].
      destruct (Hrec_ne G mt k' l0 w h HY) as [P1 [X1 _]].
      exists P0. splits_g; [constructor; exact X0 | exists P1; constructor; exact X1 | apply E0; assumption].
    (* neutral *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl_g; exact Hn | exact Nn].
    - ne_eq_g. splits_g; try assumption. intros Hk. exists nt, mt. splits_g; try (apply redTm_refl_g; assumption); assumption.
    (* unit *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. apply wnf_ne_g; assumption.
    - ne_eq_g. splits_g; try assumption. intros Hk. split; apply wnf_ne_g; assumption.
    (* pi *)
    - ne_tm_g. apply funTm_ne_g; [intros; apply ne_app_g; assumption | assumption | exact Hn | exact Nn].
    - ne_eq_g. apply funTmEq_ne_g; [intros; apply ne_app_g; assumption | assumption ..].
    (* fall *)
    - ne_tm_g. apply funTm_ne_g; [intros; apply ne_inst_g; assumption | assumption | exact Hn | exact Nn].
    - ne_eq_g. apply funTmEq_ne_g; [intros; apply ne_inst_g; assumption | assumption ..].
    (* sig *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. split; [apply wnf_ne_g; assumption|].
      intros D0 r0 w0 (H1 & H2 & H3 & H4).
      assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
      pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst_g _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
      exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)).
      + apply H3; [eapply ren_typ; eassumption | exact hf].
      + apply ne_snd_g, ren_neutral, Nn.
    - ne_eq_g. split; [|split; [|split; [exact Hnm|]]].
      + split; [exact Hn|]. intros Hk. split; [apply wnf_ne_g; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst_g _ _ _ (ren_neutral _ r0 _ Nn))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd_g, ren_neutral, Nn].
      + split; [exact Hm|]. intros Hk. split; [apply wnf_ne_g; assumption|].
        intros D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hf : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hf (ne_fst_g _ _ _ (ren_neutral _ r0 _ Nm))) as hf.
        exists hf. apply (proj1 (H0 D0 r0 w0 _ hf)); [apply H3; [eapply ren_typ; eassumption | exact hf] | apply ne_snd_g, ren_neutral, Nm].
      + intros Hk D0 r0 w0 (H1 & H2 & H3 & H4).
        assert (Hfn : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        assert (Hfm : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        pose proof (proj1 (H D0 r0 w0) _ Hfm (ne_fst_g _ _ _ (ren_neutral _ r0 _ Nm))) as hm.
        assert (Heq : pTmEq (PF D0 r0 w0) (tfst kA kB (ren r0 nt)) (tfst kA kB (ren r0 mt))).
        { apply (proj2 (H D0 r0 w0)); try assumption; try (apply ne_fst_g, ren_neutral; assumption).
          apply H2. eapply ren_tmeq; eassumption. }
        split; [exact Heq|]. intros hh.
        apply (proj2 (H0 D0 r0 w0 _ hh)).
        * apply H3; [eapply ren_typ; eassumption | exact hh].
        * eapply ty_conv; [apply H3; [eapply ren_typ; eassumption | exact hm] |].
          apply tyeq_sym. eapply LR_pEq_g; [apply l1 | apply (p D0 r0 w0 _ _ hh hm Heq)].
        * apply ne_snd_g, ren_neutral, Nn.
        * apply ne_snd_g, ren_neutral, Nm.
        * apply H4; [eapply ren_tmeq; eassumption | exact hh].
    (* sum *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl_g; exact Hn | right; right; exact Nn].
    - ne_eq_g. splits_g; try assumption. intros Hk. exists nt, mt.
      splits_g; try (apply redTm_refl_g; assumption). right; right; split; assumption.
    (* id *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl_g; exact Hn | right; exact Nn].
    - ne_eq_g. splits_g; try assumption. intros Hk. exists nt, mt.
      splits_g; try (apply redTm_refl_g; assumption). right; split; assumption.
    (* open *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. split; [apply wnf_ne_g; assumption|]. intros Eh.
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : Reflects_g _ _ _ _ |- _ => apply (proj1 IH) end; [| apply ne_unbox_g; exact Nn].
      apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any_g; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) end].
    - ne_eq_g. splits_g; try assumption. intros Hk. split; [apply wnf_ne_g; assumption|].
      split; [apply wnf_ne_g; assumption|]. intros Eh.
      match goal with X : LR _ _ _ A0 _ _ |- _ => pose proof (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) as HA0 end.
      assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
      pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : Reflects_g _ _ _ _ |- _ => apply (proj2 IH) end; try (apply ne_unbox_g; assumption).
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hn | apply r]] | apply haspred_any_g; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) end].
      + apply ty_unbox; [eapply typ_lower; [exact Hq | exact HO | eapply ty_conv; [exact Hm | apply r]] | apply haspred_any_g; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) end].
      + apply cong_unbox; [eapply tmeq_lower; [exact Hq | exact HO | eapply eq_conv; [exact Hnm | apply r]] | apply haspred_any_g; exact h | match goal with X : LR _ _ _ A0 _ _ |- _ => exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ X))) end].
    (* closed *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. exists nt. split; [apply redTm_refl_g; exact Hn | right; exact Nn].
    - ne_eq_g. splits_g; try assumption. intros Hk. exists nt, mt.
      splits_g; try (apply redTm_refl_g; assumption). right; split; assumption.
    (* ext *)
    - ne_tm_g. split; [exact Hn|]. intros Hk. split; [apply wnf_ne_g; assumption|]. intros HP D0 r0 w0 b' Hb' Hbb.
      pose proof (wren_haspred _ _ _ Pe w0 h) as hD. pose proof (ren_isty _ _ _ _ _ i w0) as iD.
      assert (EA : tyeq D0 (ren r0 A) (text P k0 (ren r0 A0) b') k).
      { eapply outS_ty_g; [exact hD | exact k1 | | exact iD | exact Hb' | exact Hbb].
        pose proof (ren_tyeq _ _ _ _ _ _ (proj2 (proj2 (proj2 r))) w0) as E. exact E. }
      pose proof (ext_isty_g _ P _ _ _ hD iD Hb') as iX. pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : forall D r w, Reflects_g _ _ _ _ |- _ => apply (proj1 (IH D0 r0 w0)) end.
      + eapply ty_outS; [| apply ty_wkr; exact Hb' | exact iD].
        eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [| exact EA]]. eapply ren_typ; [exact Hn | exact w0].
      + apply ne_outS_g; [exact HP | apply ren_neutral; exact Nn].
    - ne_eq_g. splits_g; try assumption. intros Hk. split; [apply wnf_ne_g; assumption|].
      split; [apply wnf_ne_g; assumption|]. intros HP D0 r0 w0 b' Hb' Hbb.
      pose proof (wren_haspred _ _ _ Pe w0 h) as hD. pose proof (ren_isty _ _ _ _ _ i w0) as iD.
      assert (EA : tyeq D0 (ren r0 A) (text P k0 (ren r0 A0) b') k).
      { eapply outS_ty_g; [exact hD | exact k1 | | exact iD | exact Hb' | exact Hbb].
        pose proof (ren_tyeq _ _ _ _ _ _ (proj2 (proj2 (proj2 r))) w0) as E. exact E. }
      pose proof (ext_isty_g _ P _ _ _ hD iD Hb') as iX. pose proof (kle_kleq0 _ _ k1) as Hq.
      match goal with IH : forall D r w, Reflects_g _ _ _ _ |- _ => apply (proj2 (IH D0 r0 w0)) end.
      + eapply ty_outS; [| apply ty_wkr; exact Hb' | exact iD].
        eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [| exact EA]]. eapply ren_typ; [exact Hn | exact w0].
      + eapply ty_outS; [| apply ty_wkr; exact Hb' | exact iD].
        eapply typ_lower; [exact Hq | exact iX | eapply ty_conv; [| exact EA]]. eapply ren_typ; [exact Hm | exact w0].
      + apply ne_outS_g; [exact HP | apply ren_neutral; exact Nn].
      + apply ne_outS_g; [exact HP | apply ren_neutral; exact Nm].
      + eapply cong_outS; [| apply eq_refl', ty_wkr; exact Hb' | exact iD].
        eapply tmeq_lower; [exact Hq | exact iX | eapply eq_conv; [| exact EA]]. eapply ren_tmeq; [exact Hnm | exact w0].
    (* conv *)
    - ne_tm_g. apply (PE_tm1 _ _ _ E). match goal with IH : Reflects_g _ _ _ _ |- _ => apply (proj1 IH); assumption end.
    - ne_eq_g. apply (PE_tmeq1 _ _ _ _ E). match goal with IH : Reflects_g _ _ _ _ |- _ => apply (proj2 IH); assumption end.
  Qed.
End Reflect.

End Generic.
