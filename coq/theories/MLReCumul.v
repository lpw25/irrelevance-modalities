(** * Cumulativity of the layer-e relation: a type reducible2 at a sort is
    reducible2 at every larger sort of the same class, and its reducible2
    terms stay reducible2. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

Lemma kle_kleq2 k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma kle_trans2 k1 k2 k3 : kle k1 k2 -> kle k2 k3 -> kle k1 k3.
Proof. destruct k1, k2, k3; cbn; intros; try contradiction; auto; lia. Qed.

Lemma kle_antisym2 k1 k2 : kle k1 k2 -> kle k2 k1 -> k1 = k2.
Proof. destruct k1, k2; cbn; intros; try contradiction; auto; f_equal; lia. Qed.

Lemma kle_rel2 k k' : kle k k' -> rel k' -> rel k.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma kle_notP2 k k' : kle k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; auto. Qed.

(** If [k₀ ≤ k ≤ k'] and [k' = k₀] then [k = k₀]. *)
Lemma kle_squeeze2 k0 k k' : kle k0 k -> kle k k' -> k' = k0 -> k = k0.
Proof. intros H1 H2 ->. apply kle_antisym2; assumption. Qed.

Section Lift.
  Variables (G : ctx) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq2 : kleq k k' := kle_kleq2 _ _ Hkk.

  Lemma redTy_kle2 A B : redTy G A B k -> redTy G A B k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply isty_kleq | eapply isty_kleq | eapply tyeq_kleq]; eassumption. Qed.
  Lemma redTm_kle2 t u A : redTm G t u A k -> redTm G t u A k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption. Qed.
  Lemma wnf_kle2 t A : wnf G t A k -> wnf G t A k'.
  Proof. intros [w [H1 H2]]. exists w. split; [apply redTm_kle2; exact H1 | exact H2]. Qed.
End Lift.

Section ElimLift.
  Variables (k k' : kind) (A : tm).
  Hypothesis Hkk : kle k k'.
  Let Hq2 : kleq k k' := kle_kleq2 _ _ Hkk.

  Lemma elimOk_kle2 elim Cod kC D r a : elimOk A k' elim Cod kC D r a -> elimOk A k elim Cod kC D r a.
  Proof. intros [H1 H2]. split; intros; [apply H1 | apply H2]; eauto using typ_kleq, tmeq_kleq. Qed.

  Lemma elimOk2_kle2 elim Cod kC D r a b : elimOk2 A k' elim Cod kC D r a b -> elimOk2 A k elim Cod kC D r a b.
  Proof. intros H f Hf. apply H. eauto using typ_kleq. Qed.

  Lemma projOk_kle2 G PF Cod kC kA Dom D r w :
    projOk G A k' PF Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits2; intros; [apply H1 | apply H2 | apply H3 | apply H4];
      eauto using typ_kleq, tmeq_kleq.
  Qed.
End ElimLift.

Section BinderLift.
  Variables (G : ctx) (A : tm) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq2 : kleq k k' := kle_kleq2 _ _ Hkk.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Lemma binderEq_kle2 B mk : binderEq G A k PF PG B mk -> binderEq G A k' PF PG B mk.
  Proof.
    intros [H1 [F' [G' [H2 H3]]]]. split; [eapply tyeq_kleq; eassumption|].
    exists F', G'. split; [eapply redTy_kle2; eassumption | exact H3].
  Qed.

  Lemma exTm2_kle ka kb p : exTm2 G A k PF PG ka kb p -> exTm2 G A k' PF PG ka kb p.
  Proof.
    unfold exTm2. intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk.
    destruct (Hr (kle_rel2 _ _ Hkk Hk)) as [v [Hv Hc]]. exists v. split; [eapply redTm_kle2; eassumption | exact Hc].
  Qed.

  Lemma exTmEq2_kle ka kb p q : exTmEq2 G A k PF PG ka kb p q -> exTmEq2 G A k' PF PG ka kb p q.
  Proof.
    unfold exTmEq2. intros (Hp & Hq' & He & Hr). split; [eapply typ_kleq; eassumption|].
    split; [eapply typ_kleq; eassumption|]. split; [eapply tmeq_kleq; eassumption|]. intros Hk.
    destruct (Hr (kle_rel2 _ _ Hkk Hk)) as (vp & vq & Hvp & Hvq & Hc). exists vp, vq.
    split; [eapply redTm_kle2; eassumption|]. split; [eapply redTm_kle2; eassumption | exact Hc].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_kle2 irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k' PF PG elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_rel2 _ _ Hkk Hk)) as (Hw & H1 & H2).
    split; [eapply wnf_kle2; eassumption|]. split.
    - intros D r w a h Ho. apply H1. eapply elimOk_kle2; eassumption.
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption; [eapply elimOk_kle2 | eapply elimOk2_kle2]; eassumption.
  Qed.

  Lemma funTmEq_kle2 irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k' PF PG elim Cod kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTm_kle2; assumption|]. split; [apply funTm_kle2; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w a h Ho. apply Hr; [apply (kle_rel2 _ _ Hkk Hk)|].
    eapply elimOk_kle2; eassumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma sigTm_kle2 p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k' PF PG Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_rel2 _ _ Hkk Hk)) as (Hw & H1).
    split; [eapply wnf_kle2; eassumption|]. intros D r w Ho. apply H1. eapply projOk_kle2; eassumption.
  Qed.

  Lemma sigTmEq_kle2 p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k' PF PG Cod kC kA Dom p q.
  Proof.
    intros (Hp & Hq' & He & Hr). split; [apply sigTm_kle2; assumption|]. split; [apply sigTm_kle2; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w Ho. apply Hr; [apply (kle_rel2 _ _ Hkk Hk)|].
    eapply projOk_kle2; eassumption.
  Qed.
End BinderLift.

Definition PackSub2 (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' B) /\ (forall t, pTm P t -> pTm P' t) /\
  (forall t u, pTmEq P t u -> pTmEq P' t u).

Lemma PackEq_Sub2 P P' : PackEq P P' -> PackSub2 P P'.
Proof. intros (H1 & H2 & H3). split; [|split]; intros; [apply H1 | apply H2 | apply H3]; assumption. Qed.

Section Cumul.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Ltac lift2 := first [ eapply redTy_kle2; eassumption | eapply redTm_kle2; eassumption | eapply wnf_kle2; eassumption
                     | eapply typ_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply tmeq_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply tyeq_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply isty_kleq; [apply kle_kleq2; eassumption | eassumption] ].

  Theorem LR_cumul2 G A k P : LR2 l rec G A k P -> forall kt, kle k kt ->
    exists P', LR2 l rec G A kt P' /\ PackSub2 P P'.
  Proof.
    induction 1; intros kt Hkk.
    (* prop *)
    - destruct kt; cbn in Hkk; try contradiction.
      exists (propPack G A kP). split; [apply LRprop2; assumption | apply PackEq_Sub2, PackEq_refl2].
    (* universe *)
    - exists (uPack G A kt rec k'). split.
      + apply LRU2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [Hn Hc]. split; [exact Hn|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (Hn1 & Hn2 & Hc). split; [exact Hn1|]. split; [exact Hn2|].
          exact Hc.
    (* neutral *)
    - exists (nePack2 G A kt N). split.
      + apply LRne2; try assumption; [eapply kle_notP2; eassumption | lift2 |].
        destruct nf as [v Hv]. exists v. eapply nfcE_up; eassumption.
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * eexists; splits2; [lift2 | assumption | lift2 | eapply nfTyEq_up; eassumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [nn [R0 N0]]. exists nn. split; [lift2 | exact N0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (nn & mm & R0 & R1 & N0 & N1 & Hnf).
          exists nn, mm. splits2; [lift2 | lift2 | exact N0 | exact N1 | exact Hnf].
    (* unit *)
    - exists (unitPack G A kt). split.
      + apply LRunit2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * intros Hk. eapply wnf_kle2; [exact Hkk | exact (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end))].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)). split; eapply wnf_kle2; eassumption.
    (* pi *)
    - eexists. split.
      + eapply LRpi2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply funTm_kle2 | eapply funTmEq_kle2]; eassumption.
    (* fall *)
    - eexists. split.
      + eapply LRfall2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply funTm_kle2 | eapply funTmEq_kle2]; eassumption.
    (* exists *)
    - eexists. split.
      + eapply LRexists2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply exTm2_kle | eapply exTmEq2_kle]; eassumption.
    (* sig *)
    - eexists. split.
      + eapply LRsig2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply sigTm_kle2 | eapply sigTmEq_kle2]; eassumption.
    (* sum *)
    - exists (sumPack2 G A kt P1 k0 P2 A1 A2). split.
      + apply LRsum2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * do 2 eexists; splits2; [lift2 | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits2; [lift2 | lift2 | exact C0].
    (* id *)
    - exists (idPack2 G A kt PA kA A0 a b). split.
      + apply LRid2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * do 3 eexists; splits2; [lift2 | assumption | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits2; [lift2 | lift2 | exact C0].
    (* open *)
    - exists (openPack G A kt PA k0 P A0). split.
      + apply LRopen2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * eexists; splits2; [lift2 | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift2|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift2|]. split; [lift2|].
          exact Hc.
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). split.
      + apply LRclosed2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr2; splits2; try lift2.
        eexists; splits2; [lift2 | assumption].
    (* flat *)
    - exists (flatPack2 G A kt PA k0 A0). split.
      + apply LRflat2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * eexists; splits2; [lift2 | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits2; [lift2 | lift2 | exact C0].
    (* sharp *)
    - exists (sharpPack G A kt PA k0 A0). split.
      + apply LRsharp2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split; [|split]; cbn; intros; destr2; splits2; try lift2.
        * eexists; splits2; [lift2 | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift2|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift2|]. split; [lift2|].
          exact Hc.
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' (S1 & S2 & S3)]] end.
      exists P'. split; [exact X'|]. split; [|split]; intros;
        [apply S1, (PE_eq22 _ _ _ E) | apply S2, (PE_tm22 _ _ _ E) | apply S3, (PE_tmeq22 _ _ _ _ E)]; assumption.
  Qed.
End Cumul.

Corollary LRl_cumul2 l G A k P k' : LRl2 l G A k P -> kle k k' -> exists P', LRl2 l G A k' P' /\ PackSub2 P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul2 _ _ _ _ _ _ X _ H). Qed.

(** ** Lowering: the lifted pack reflects back to the lower sort

    For terms typed at the lower sort, membership in the lifted pack
    gives membership in the original one (judgements can be lowered
    where the type has the lower sort). *)

Lemma kle_rel_up2 k k' : kle k k' -> rel k -> rel k'.
Proof. destruct k, k'; cbn; auto. Qed.

Section Low.
  Variables (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq2 : kleq k k' := kle_kleq2 _ _ Hkk.

  Lemma redTm_low2 G t u A : isty G A k -> typ G t A k -> redTm G t u A k' -> redTm G t u A k.
  Proof.
    intros HA Ht (H1 & _ & H3 & H4). repeat split; [exact H1 | exact Ht | eapply typ_lower | eapply tmeq_lower]; eassumption.
  Qed.

  Lemma wnf_low2 G t A : isty G A k -> typ G t A k -> wnf G t A k' -> wnf G t A k.
  Proof. intros HA Ht [w [H1 H2]]. exists w. split; [eapply redTm_low2; eassumption | exact H2]. Qed.

  Lemma elimOk_low2 A elim Cod kC D r a : isty D (ren r A) k ->
    elimOk A k elim Cod kC D r a -> elimOk A k' elim Cod kC D r a.
  Proof. intros HA [H1 H2]. split; intros; [apply H1 | apply H2]; eauto using typ_lower, tmeq_lower. Qed.

  Lemma elimOk2_low2 A elim Cod kC D r a b : isty D (ren r A) k ->
    elimOk2 A k elim Cod kC D r a b -> elimOk2 A k' elim Cod kC D r a b.
  Proof. intros HA H f Hf. apply H. eauto using typ_lower. Qed.

  Lemma projOk_low2 G A PF Cod kC kA Dom D r w : isty D (ren r A) k ->
    projOk G A k PF Cod kC kA Dom D r w -> projOk G A k' PF Cod kC kA Dom D r w.
  Proof.
    intros HA (H1 & H2 & H3 & H4). unfold projOk. splits2; intros; [apply H1 | apply H2 | apply H3 | apply H4];
      eauto using typ_lower, tmeq_lower.
  Qed.

  Variables (G : ctx) (A : tm).
  Hypothesis HA : isty G A k.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Lemma exTm2_low ka kb p : typ G p A k -> exTm2 G A k' PF PG ka kb p -> exTm2 G A k PF PG ka kb p.
  Proof.
    unfold exTm2. intros Ht [_ Hr]. split; [exact Ht|]. intros Hk.
    destruct (Hr (kle_rel_up2 _ _ Hkk Hk)) as [v [Hv Hc]].
    exists v. split; [eapply redTm_low2; eassumption | exact Hc].
  Qed.

  Lemma exTmEq2_low ka kb p q : typ G p A k -> typ G q A k ->
    exTmEq2 G A k' PF PG ka kb p q -> exTmEq2 G A k PF PG ka kb p q.
  Proof.
    unfold exTmEq2. intros Hp Hq' (_ & _ & He & Hr). split; [exact Hp|]. split; [exact Hq'|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk.
    destruct (Hr (kle_rel_up2 _ _ Hkk Hk)) as (vp & vq & Hvp & Hvq & Hc). exists vp, vq.
    split; [eapply redTm_low2; eassumption|]. split; [eapply redTm_low2; eassumption | exact Hc].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_low2 irr f : typ G f A k -> funTm G A k' PF PG elim Cod kC irr f -> funTm G A k PF PG elim Cod kC irr f.
  Proof.
    intros Ht [_ Hr]. split; [exact Ht|]. intros Hk. destruct (Hr (kle_rel_up2 _ _ Hkk Hk)) as (Hw & H1 & H2).
    split; [eapply wnf_low2; eassumption|]. split.
    - intros D r w a h Ho. apply H1. eapply elimOk_low2; [eapply ren_isty; eassumption | exact Ho].
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption;
        [eapply elimOk_low2 | eapply elimOk2_low2]; try eassumption; eapply ren_isty; eassumption.
  Qed.

  Lemma funTmEq_low2 irr f g : typ G f A k -> typ G g A k ->
    funTmEq G A k' PF PG elim Cod kC irr f g -> funTmEq G A k PF PG elim Cod kC irr f g.
  Proof.
    intros Hf Hg (Hf' & Hg' & He & Hr). split; [apply funTm_low2; assumption|]. split; [apply funTm_low2; assumption|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk D r w a h Ho. apply Hr; [apply (kle_rel_up2 _ _ Hkk Hk)|].
    eapply elimOk_low2; [eapply ren_isty; eassumption | exact Ho].
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma sigTm_low2 p : typ G p A k -> sigTm G A k' PF PG Cod kC kA Dom p -> sigTm G A k PF PG Cod kC kA Dom p.
  Proof.
    intros Ht [_ Hr]. split; [exact Ht|]. intros Hk. destruct (Hr (kle_rel_up2 _ _ Hkk Hk)) as (Hw & H1).
    split; [eapply wnf_low2; eassumption|]. intros D r w Ho. apply H1.
    eapply projOk_low2; [eapply ren_isty; eassumption | exact Ho].
  Qed.

  Lemma sigTmEq_low2 p q : typ G p A k -> typ G q A k ->
    sigTmEq G A k' PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom p q.
  Proof.
    intros Hp Hq' (Hp' & Hq'' & He & Hr). split; [apply sigTm_low2; assumption|]. split; [apply sigTm_low2; assumption|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk D r w Ho. apply Hr; [apply (kle_rel_up2 _ _ Hkk Hk)|].
    eapply projOk_low2; [eapply ren_isty; eassumption | exact Ho].
  Qed.
End Low.

Definition PackRev2 (G : ctx) (A : tm) (k : kind) (P P' : Pack) : Prop :=
  (forall t, typ G t A k -> pTm P' t -> pTm P t) /\
  (forall t u, typ G t A k -> typ G u A k -> pTmEq P' t u -> pTmEq P t u).

Section CumulRev.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Ltac lift2 := first [ eapply redTy_kle2; eassumption | eapply redTm_kle2; eassumption | eapply wnf_kle2; eassumption
                     | eapply typ_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply tmeq_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply tyeq_kleq; [apply kle_kleq2; eassumption | eassumption]
                     | eapply isty_kleq; [apply kle_kleq2; eassumption | eassumption] ].

  Ltac get_isty2 := match goal with r : redTy ?G ?A _ ?k |- _ => pose proof (proj1 (proj2 r)) as HiA end.

  Ltac low2 := first [ eapply redTm_low2; eassumption | eapply wnf_low2; eassumption
                    | eapply tmeq_lower; [apply kle_kleq2; eassumption | eassumption | eassumption] ].

  Ltac rev_rel2 Hkk := intros ?Hk; repeat match goal with H : rel _ -> _ |- _ => specialize (H (kle_rel_up2 _ _ Hkk Hk)) end.

  Theorem LR_cumul_rev2 G A k P : LR2 l rec G A k P -> forall kt, kle k kt ->
    exists P', LR2 l rec G A kt P' /\ PackSub2 P P' /\ PackRev2 G A k P P'.
  Proof.
    induction 1; intros kt Hkk.
    (* prop *)
    - destruct kt; cbn in Hkk; try contradiction.
      exists (propPack G A kP). split; [apply LRprop2; assumption|].
      split; [apply PackEq_Sub2, PackEq_refl2 | split; cbn; unfold irrTm, irrTmEq; intros; destr2; splits2; assumption].
    (* universe *)
    - destruct (LR_cumul2 _ _ _ _ _ _ (LRU2 l rec G A k k' w h n r k0 l0) kt Hkk) as [P' [X' S]].
      exists (uPack G A kt rec k'). split.
      + apply LRU2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + get_isty2. split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2; intros Hk;
            match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end.
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2; splits2; eauto.
    (* neutral *)
    - exists (nePack2 G A kt N). get_isty2. split.
      + apply LRne2; try assumption; [eapply kle_notP2; eassumption | lift2 |].
        destruct nf as [v Hv]. exists v. eapply nfcE_up; eassumption.
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- eexists; splits2; [lift2 | assumption | lift2 | eapply nfTyEq_up; eassumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [nn [R0 N0]]. exists nn. split; [lift2 | exact N0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (nn & mm & R0 & R1 & N0 & N1 & Hnf).
             exists nn, mm. splits2; [lift2 | lift2 | exact N0 | exact N1 | exact Hnf].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2.
          -- eexists; splits2; [low2 | eassumption | eassumption].
          -- do 2 eexists; splits2; [low2 | low2 | eassumption | eassumption | eassumption].
    (* unit *)
    - exists (unitPack G A kt). get_isty2. split.
      + apply LRunit2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- intros Hk. eapply wnf_kle2; [exact Hkk | exact (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end))].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)). split; eapply wnf_kle2; eassumption.
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2; splits2; low2.
    (* pi *)
    - eexists. split.
      + eapply LRpi2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + get_isty2. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply funTm_kle2 | eapply funTmEq_kle2]; eassumption.
        * split; cbn; intros; [eapply funTm_low2 | eapply funTmEq_low2]; eassumption.
    (* fall *)
    - eexists. split.
      + eapply LRfall2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + get_isty2. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply funTm_kle2 | eapply funTmEq_kle2]; eassumption.
        * split; cbn; intros; [eapply funTm_low2 | eapply funTmEq_low2]; eassumption.
    (* exists *)
    - eexists. split.
      + eapply LRexists2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + get_isty2. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply exTm2_kle | eapply exTmEq2_kle]; eassumption.
        * split; cbn; intros; [eapply exTm2_low | eapply exTmEq2_low]; eassumption.
    (* sig *)
    - eexists. split.
      + eapply LRsig2; try eassumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + get_isty2. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle2 | eapply sigTm_kle2 | eapply sigTmEq_kle2]; eassumption.
        * split; cbn; intros; [eapply sigTm_low2 | eapply sigTmEq_low2]; eassumption.
    (* sum *)
    - exists (sumPack2 G A kt P1 k0 P2 A1 A2). get_isty2. split.
      + apply LRsum2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- do 2 eexists; splits2; [lift2 | assumption | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits2; [lift2 | lift2 | exact C0].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2.
          -- eexists; split; [low2 | eassumption].
          -- do 2 eexists; splits2; [low2 | low2 | eassumption].
    (* id *)
    - exists (idPack2 G A kt PA kA A0 a b). get_isty2. split.
      + apply LRid2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- do 3 eexists; splits2; [lift2 | assumption | assumption | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits2; [lift2 | lift2 | exact C0].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2.
          -- eexists; split; [low2 | eassumption].
          -- do 2 eexists; splits2; [low2 | low2 | eassumption].
    (* open *)
    - exists (openPack G A kt PA k0 P A0). get_isty2. split.
      + apply LRopen2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- eexists; splits2; [lift2 | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift2 | exact Hc].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift2|]. split; [lift2 | exact Hc].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2; splits2; try low2; assumption.
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). get_isty2. split.
      + apply LRclosed2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr2; splits2; try lift2.
          eexists; splits2; [lift2 | assumption].
        * split; cbn; unfold irrTm, irrTmEq; intros; destr2; splits2; try assumption; low2.
    (* flat *)
    - exists (flatPack2 G A kt PA k0 A0). get_isty2. split.
      + apply LRflat2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- eexists; splits2; [lift2 | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift2 | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits2; [lift2 | lift2 | exact C0].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2.
          -- eexists; split; [low2 | eassumption].
          -- do 2 eexists; splits2; [low2 | low2 | eassumption].
    (* sharp *)
    - exists (sharpPack G A kt PA k0 A0). get_isty2. split.
      + apply LRsharp2; try assumption; [eapply kle_notP2; eassumption | lift2 | eapply kle_trans2; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr2; splits2; try lift2.
          -- eexists; splits2; [lift2 | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift2 | exact Hc].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel2 _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift2|]. split; [lift2 | exact Hc].
        * split; cbn; intros; destr2; splits2; try assumption; try low2; rev_rel2 Hkk; destr2; splits2; try low2; assumption.
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' ((S1 & S2 & S3) & R1 & R2)]] end.
      exists P'. split; [exact X'|]. split; [split; [|split]; intros;
        [apply S1, (PE_eq22 _ _ _ E) | apply S2, (PE_tm22 _ _ _ E) | apply S3, (PE_tmeq22 _ _ _ _ E)]; assumption|].
      split; intros; [apply (PE_tm12 _ _ _ E), R1 | apply (PE_tmeq12 _ _ _ _ E), R2]; assumption.
  Qed.
End CumulRev.

Corollary LRl_cumul_rev2 l G A k P k' : LRl2 l G A k P -> kle k k' ->
  exists P', LRl2 l G A k' P' /\ PackSub2 P P' /\ PackRev2 G A k P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul_rev2 _ _ _ _ _ _ X _ H). Qed.
