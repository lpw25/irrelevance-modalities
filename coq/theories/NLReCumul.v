(** * Cumulativity of the layer-e relation: a type reducible at a sort is
    reducible at every larger sort of the same class, and its reducible
    terms stay reducible. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

Lemma kle_kleq k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma kle_trans k1 k2 k3 : kle k1 k2 -> kle k2 k3 -> kle k1 k3.
Proof. destruct k1, k2, k3; cbn; intros; try contradiction; auto; lia. Qed.

Lemma kle_antisym k1 k2 : kle k1 k2 -> kle k2 k1 -> k1 = k2.
Proof. destruct k1, k2; cbn; intros; try contradiction; auto; f_equal; lia. Qed.

Lemma kle_rel k k' : kle k k' -> rel k' -> rel k.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma kle_notP k k' : kle k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; auto. Qed.

(** If [k₀ ≤ k ≤ k'] and [k' = k₀] then [k = k₀]. *)
Lemma kle_squeeze k0 k k' : kle k0 k -> kle k k' -> k' = k0 -> k = k0.
Proof. intros H1 H2 ->. apply kle_antisym; assumption. Qed.

Section Lift.
  Variables (G : ctx) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq : kleq k k' := kle_kleq _ _ Hkk.

  Lemma redTy_kle A B : redTy G A B k -> redTy G A B k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply isty_kleq | eapply isty_kleq | eapply tyeq_kleq]; eassumption. Qed.
  Lemma redTm_kle t u A : redTm G t u A k -> redTm G t u A k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption. Qed.
  Lemma wnf_kle t A : wnf G t A k -> wnf G t A k'.
  Proof. intros [w [H1 H2]]. exists w. split; [apply redTm_kle; exact H1 | exact H2]. Qed.
End Lift.

Section ElimLift.
  Variables (k k' : kind) (A : tm).
  Hypothesis Hkk : kle k k'.
  Let Hq : kleq k k' := kle_kleq _ _ Hkk.

  Lemma elimOk_kle elim Cod kC D r a : elimOk A k' elim Cod kC D r a -> elimOk A k elim Cod kC D r a.
  Proof. intros [H1 H2]. split; intros; [apply H1 | apply H2]; eauto using typ_kleq, tmeq_kleq. Qed.

  Lemma elimOk2_kle elim Cod kC D r a b : elimOk2 A k' elim Cod kC D r a b -> elimOk2 A k elim Cod kC D r a b.
  Proof. intros H f Hf. apply H. eauto using typ_kleq. Qed.

  Lemma projOk_kle G PF Cod kC kA Dom D r w :
    projOk G A k' PF Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits; intros; [apply H1 | apply H2 | apply H3 | apply H4];
      eauto using typ_kleq, tmeq_kleq.
  Qed.
End ElimLift.

Section BinderLift.
  Variables (G : ctx) (A : tm) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq : kleq k k' := kle_kleq _ _ Hkk.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Lemma binderEq_kle B mk : binderEq G A k PF PG B mk -> binderEq G A k' PF PG B mk.
  Proof.
    intros [H1 [F' [G' [H2 H3]]]]. split; [eapply tyeq_kleq; eassumption|].
    exists F', G'. split; [eapply redTy_kle; eassumption | exact H3].
  Qed.

  Lemma exTm_kle ka kb p : exTm G A k PF PG ka kb p -> exTm G A k' PF PG ka kb p.
  Proof.
    unfold exTm. intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk.
    destruct (Hr (kle_rel _ _ Hkk Hk)) as [v [Hv Hc]]. exists v. split; [eapply redTm_kle; eassumption | exact Hc].
  Qed.

  Lemma exTmEq_kle ka kb p q : exTmEq G A k PF PG ka kb p q -> exTmEq G A k' PF PG ka kb p q.
  Proof.
    unfold exTmEq. intros (Hp & Hq' & He & Hr). split; [eapply typ_kleq; eassumption|].
    split; [eapply typ_kleq; eassumption|]. split; [eapply tmeq_kleq; eassumption|]. intros Hk.
    destruct (Hr (kle_rel _ _ Hkk Hk)) as (vp & vq & Hvp & Hvq & Hc). exists vp, vq.
    split; [eapply redTm_kle; eassumption|]. split; [eapply redTm_kle; eassumption | exact Hc].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_kle irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k' PF PG elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_rel _ _ Hkk Hk)) as (Hw & H1 & H2).
    split; [eapply wnf_kle; eassumption|]. split.
    - intros D r w a h Ho. apply H1. eapply elimOk_kle; eassumption.
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption; [eapply elimOk_kle | eapply elimOk2_kle]; eassumption.
  Qed.

  Lemma funTmEq_kle irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k' PF PG elim Cod kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTm_kle; assumption|]. split; [apply funTm_kle; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w a h Ho. apply Hr; [apply (kle_rel _ _ Hkk Hk)|].
    eapply elimOk_kle; eassumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma sigTm_kle p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k' PF PG Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_rel _ _ Hkk Hk)) as (Hw & H1).
    split; [eapply wnf_kle; eassumption|]. intros D r w Ho. apply H1. eapply projOk_kle; eassumption.
  Qed.

  Lemma sigTmEq_kle p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k' PF PG Cod kC kA Dom p q.
  Proof.
    intros (Hp & Hq' & He & Hr). split; [apply sigTm_kle; assumption|]. split; [apply sigTm_kle; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w Ho. apply Hr; [apply (kle_rel _ _ Hkk Hk)|].
    eapply projOk_kle; eassumption.
  Qed.
End BinderLift.

Definition PackSub (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' B) /\ (forall t, pTm P t -> pTm P' t) /\
  (forall t u, pTmEq P t u -> pTmEq P' t u).

Lemma PackEq_Sub P P' : PackEq P P' -> PackSub P P'.
Proof. intros (H1 & H2 & H3). split; [|split]; intros; [apply H1 | apply H2 | apply H3]; assumption. Qed.

Section Cumul.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Ltac lift := first [ eapply redTy_kle; eassumption | eapply redTm_kle; eassumption | eapply wnf_kle; eassumption
                     | eapply typ_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tmeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tyeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply isty_kleq; [apply kle_kleq; eassumption | eassumption] ].

  Theorem LR_cumul G A k P : LR l rec G A k P -> forall kt, kle k kt ->
    exists P', LR l rec G A kt P' /\ PackSub P P'.
  Proof.
    induction 1; intros kt Hkk.
    (* prop *)
    - destruct kt; cbn in Hkk; try contradiction.
      exists (propPack G A kP). split; [apply LRprop; assumption | apply PackEq_Sub, PackEq_refl].
    (* universe *)
    - exists (uPack G A kt rec k'). split.
      + apply LRU; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [Hn Hc]. split; [exact Hn|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hn1 & Hn2 & Hc). split; [exact Hn1|]. split; [exact Hn2|].
          exact Hc.
    (* neutral *)
    - exists (nePack G A kt N). split.
      + apply LRne; try assumption; [eapply kle_notP; eassumption | lift].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * eexists; splits; [lift | assumption | lift].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [nn [R0 N0]]. exists nn. split; [lift | exact N0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (nn & mm & R0 & R1 & N0 & N1).
          exists nn, mm. splits; [lift | lift | exact N0 | exact N1].
    (* unit *)
    - exists (unitPack G A kt). split.
      + apply LRunit; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * intros Hk. eapply wnf_kle; [exact Hkk | exact (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end))].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)). split; eapply wnf_kle; eassumption.
    (* pi *)
    - eexists. split.
      + eapply LRpi; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle | eapply funTm_kle | eapply funTmEq_kle]; eassumption.
    (* fall *)
    - eexists. split.
      + eapply LRfall; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle | eapply funTm_kle | eapply funTmEq_kle]; eassumption.
    (* exists *)
    - eexists. split.
      + eapply LRexists; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle | eapply exTm_kle | eapply exTmEq_kle]; eassumption.
    (* sig *)
    - eexists. split.
      + eapply LRsig; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle | eapply sigTm_kle | eapply sigTmEq_kle]; eassumption.
    (* sum *)
    - exists (sumPack G A kt P1 k0 P2 A1 A2). split.
      + apply LRsum; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * do 2 eexists; splits; [lift | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits; [lift | lift | exact C0].
    (* id *)
    - exists (idPack G A kt PA kA A0 a b). split.
      + apply LRid; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * do 3 eexists; splits; [lift | assumption | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits; [lift | lift | exact C0].
    (* open *)
    - exists (openPack G A kt PA k0 P A0). split.
      + apply LRopen; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * eexists; splits; [lift | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift|]. split; [lift|].
          exact Hc.
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). split.
      + apply LRclosed; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr; splits; try lift.
        eexists; splits; [lift | assumption].
    (* flat *)
    - exists (flatPack G A kt PA k0 A0). split.
      + apply LRflat; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * eexists; splits; [lift | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits; [lift | lift | exact C0].
    (* sharp *)
    - exists (sharpPack G A kt PA k0 A0). split.
      + apply LRsharp; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr; splits; try lift.
        * eexists; splits; [lift | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift|].
          exact Hc.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift|]. split; [lift|].
          exact Hc.
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' (S1 & S2 & S3)]] end.
      exists P'. split; [exact X'|]. split; [|split]; intros;
        [apply S1, (PE_eq2 _ _ _ E) | apply S2, (PE_tm2 _ _ _ E) | apply S3, (PE_tmeq2 _ _ _ _ E)]; assumption.
  Qed.
End Cumul.

Corollary LRl_cumul l G A k P k' : LRl l G A k P -> kle k k' -> exists P', LRl l G A k' P' /\ PackSub P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul _ _ _ _ _ _ X _ H). Qed.

(** ** Lowering: the lifted pack reflects back to the lower sort

    For terms typed at the lower sort, membership in the lifted pack
    gives membership in the original one (judgements can be lowered
    where the type has the lower sort). *)

Lemma kle_rel_up k k' : kle k k' -> rel k -> rel k'.
Proof. destruct k, k'; cbn; auto. Qed.

Section Low.
  Variables (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq : kleq k k' := kle_kleq _ _ Hkk.

  Lemma redTm_low G t u A : isty G A k -> typ G t A k -> redTm G t u A k' -> redTm G t u A k.
  Proof.
    intros HA Ht (H1 & _ & H3 & H4). repeat split; [exact H1 | exact Ht | eapply typ_lower | eapply tmeq_lower]; eassumption.
  Qed.

  Lemma wnf_low G t A : isty G A k -> typ G t A k -> wnf G t A k' -> wnf G t A k.
  Proof. intros HA Ht [w [H1 H2]]. exists w. split; [eapply redTm_low; eassumption | exact H2]. Qed.

  Lemma elimOk_low A elim Cod kC D r a : isty D (ren r A) k ->
    elimOk A k elim Cod kC D r a -> elimOk A k' elim Cod kC D r a.
  Proof. intros HA [H1 H2]. split; intros; [apply H1 | apply H2]; eauto using typ_lower, tmeq_lower. Qed.

  Lemma elimOk2_low A elim Cod kC D r a b : isty D (ren r A) k ->
    elimOk2 A k elim Cod kC D r a b -> elimOk2 A k' elim Cod kC D r a b.
  Proof. intros HA H f Hf. apply H. eauto using typ_lower. Qed.

  Lemma projOk_low G A PF Cod kC kA Dom D r w : isty D (ren r A) k ->
    projOk G A k PF Cod kC kA Dom D r w -> projOk G A k' PF Cod kC kA Dom D r w.
  Proof.
    intros HA (H1 & H2 & H3 & H4). unfold projOk. splits; intros; [apply H1 | apply H2 | apply H3 | apply H4];
      eauto using typ_lower, tmeq_lower.
  Qed.

  Variables (G : ctx) (A : tm).
  Hypothesis HA : isty G A k.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Lemma exTm_low ka kb p : typ G p A k -> exTm G A k' PF PG ka kb p -> exTm G A k PF PG ka kb p.
  Proof.
    unfold exTm. intros Ht [_ Hr]. split; [exact Ht|]. intros Hk.
    destruct (Hr (kle_rel_up _ _ Hkk Hk)) as [v [Hv Hc]].
    exists v. split; [eapply redTm_low; eassumption | exact Hc].
  Qed.

  Lemma exTmEq_low ka kb p q : typ G p A k -> typ G q A k ->
    exTmEq G A k' PF PG ka kb p q -> exTmEq G A k PF PG ka kb p q.
  Proof.
    unfold exTmEq. intros Hp Hq' (_ & _ & He & Hr). split; [exact Hp|]. split; [exact Hq'|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk.
    destruct (Hr (kle_rel_up _ _ Hkk Hk)) as (vp & vq & Hvp & Hvq & Hc). exists vp, vq.
    split; [eapply redTm_low; eassumption|]. split; [eapply redTm_low; eassumption | exact Hc].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_low irr f : typ G f A k -> funTm G A k' PF PG elim Cod kC irr f -> funTm G A k PF PG elim Cod kC irr f.
  Proof.
    intros Ht [_ Hr]. split; [exact Ht|]. intros Hk. destruct (Hr (kle_rel_up _ _ Hkk Hk)) as (Hw & H1 & H2).
    split; [eapply wnf_low; eassumption|]. split.
    - intros D r w a h Ho. apply H1. eapply elimOk_low; [eapply ren_isty; eassumption | exact Ho].
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption;
        [eapply elimOk_low | eapply elimOk2_low]; try eassumption; eapply ren_isty; eassumption.
  Qed.

  Lemma funTmEq_low irr f g : typ G f A k -> typ G g A k ->
    funTmEq G A k' PF PG elim Cod kC irr f g -> funTmEq G A k PF PG elim Cod kC irr f g.
  Proof.
    intros Hf Hg (Hf' & Hg' & He & Hr). split; [apply funTm_low; assumption|]. split; [apply funTm_low; assumption|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk D r w a h Ho. apply Hr; [apply (kle_rel_up _ _ Hkk Hk)|].
    eapply elimOk_low; [eapply ren_isty; eassumption | exact Ho].
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma sigTm_low p : typ G p A k -> sigTm G A k' PF PG Cod kC kA Dom p -> sigTm G A k PF PG Cod kC kA Dom p.
  Proof.
    intros Ht [_ Hr]. split; [exact Ht|]. intros Hk. destruct (Hr (kle_rel_up _ _ Hkk Hk)) as (Hw & H1).
    split; [eapply wnf_low; eassumption|]. intros D r w Ho. apply H1.
    eapply projOk_low; [eapply ren_isty; eassumption | exact Ho].
  Qed.

  Lemma sigTmEq_low p q : typ G p A k -> typ G q A k ->
    sigTmEq G A k' PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom p q.
  Proof.
    intros Hp Hq' (Hp' & Hq'' & He & Hr). split; [apply sigTm_low; assumption|]. split; [apply sigTm_low; assumption|].
    split; [eapply tmeq_lower; eassumption|]. intros Hk D r w Ho. apply Hr; [apply (kle_rel_up _ _ Hkk Hk)|].
    eapply projOk_low; [eapply ren_isty; eassumption | exact Ho].
  Qed.
End Low.

Definition PackRev (G : ctx) (A : tm) (k : kind) (P P' : Pack) : Prop :=
  (forall t, typ G t A k -> pTm P' t -> pTm P t) /\
  (forall t u, typ G t A k -> typ G u A k -> pTmEq P' t u -> pTmEq P t u).

Section CumulRev.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Ltac lift := first [ eapply redTy_kle; eassumption | eapply redTm_kle; eassumption | eapply wnf_kle; eassumption
                     | eapply typ_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tmeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tyeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply isty_kleq; [apply kle_kleq; eassumption | eassumption] ].

  Ltac get_isty := match goal with r : redTy ?G ?A _ ?k |- _ => pose proof (proj1 (proj2 r)) as HiA end.

  Ltac low := first [ eapply redTm_low; eassumption | eapply wnf_low; eassumption
                    | eapply tmeq_lower; [apply kle_kleq; eassumption | eassumption | eassumption] ].

  Ltac rev_rel Hkk := intros ?Hk; repeat match goal with H : rel _ -> _ |- _ => specialize (H (kle_rel_up _ _ Hkk Hk)) end.

  Theorem LR_cumul_rev G A k P : LR l rec G A k P -> forall kt, kle k kt ->
    exists P', LR l rec G A kt P' /\ PackSub P P' /\ PackRev G A k P P'.
  Proof.
    induction 1; intros kt Hkk.
    (* prop *)
    - destruct kt; cbn in Hkk; try contradiction.
      exists (propPack G A kP). split; [apply LRprop; assumption|].
      split; [apply PackEq_Sub, PackEq_refl | split; cbn; unfold irrTm, irrTmEq; intros; destr; splits; assumption].
    (* universe *)
    - destruct (LR_cumul _ _ _ _ _ _ (LRU l rec G A k k' w h n r k0 l0) kt Hkk) as [P' [X' S]].
      exists (uPack G A kt rec k'). split.
      + apply LRU; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + get_isty. split.
        * split; [|split]; cbn; intros; destr; splits; try lift; intros Hk;
            match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end.
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr; splits; eauto.
    (* neutral *)
    - exists (nePack G A kt N). get_isty. split.
      + apply LRne; try assumption; [eapply kle_notP; eassumption | lift].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- eexists; splits; [lift | assumption | lift].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [nn [R0 N0]]. exists nn. split; [lift | exact N0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (nn & mm & R0 & R1 & N0 & N1).
             exists nn, mm. splits; [lift | lift | exact N0 | exact N1].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr.
          -- eexists; split; [low | eassumption].
          -- do 2 eexists; splits; [low | low | eassumption | eassumption].
    (* unit *)
    - exists (unitPack G A kt). get_isty. split.
      + apply LRunit; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- intros Hk. eapply wnf_kle; [exact Hkk | exact (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end))].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)). split; eapply wnf_kle; eassumption.
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr; splits; low.
    (* pi *)
    - eexists. split.
      + eapply LRpi; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + get_isty. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle | eapply funTm_kle | eapply funTmEq_kle]; eassumption.
        * split; cbn; intros; [eapply funTm_low | eapply funTmEq_low]; eassumption.
    (* fall *)
    - eexists. split.
      + eapply LRfall; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + get_isty. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle | eapply funTm_kle | eapply funTmEq_kle]; eassumption.
        * split; cbn; intros; [eapply funTm_low | eapply funTmEq_low]; eassumption.
    (* exists *)
    - eexists. split.
      + eapply LRexists; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + get_isty. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle | eapply exTm_kle | eapply exTmEq_kle]; eassumption.
        * split; cbn; intros; [eapply exTm_low | eapply exTmEq_low]; eassumption.
    (* sig *)
    - eexists. split.
      + eapply LRsig; try eassumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + get_isty. split.
        * split; [|split]; cbn; intros; [eapply binderEq_kle | eapply sigTm_kle | eapply sigTmEq_kle]; eassumption.
        * split; cbn; intros; [eapply sigTm_low | eapply sigTmEq_low]; eassumption.
    (* sum *)
    - exists (sumPack G A kt P1 k0 P2 A1 A2). get_isty. split.
      + apply LRsum; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- do 2 eexists; splits; [lift | assumption | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits; [lift | lift | exact C0].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr.
          -- eexists; split; [low | eassumption].
          -- do 2 eexists; splits; [low | low | eassumption].
    (* id *)
    - exists (idPack G A kt PA kA A0 a b). get_isty. split.
      + apply LRid; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- do 3 eexists; splits; [lift | assumption | assumption | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits; [lift | lift | exact C0].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr.
          -- eexists; split; [low | eassumption].
          -- do 2 eexists; splits; [low | low | eassumption].
    (* open *)
    - exists (openPack G A kt PA k0 P A0). get_isty. split.
      + apply LRopen; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- eexists; splits; [lift | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift | exact Hc].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift|]. split; [lift | exact Hc].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr; splits; try low; assumption.
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). get_isty. split.
      + apply LRclosed; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr; splits; try lift.
          eexists; splits; [lift | assumption].
        * split; cbn; unfold irrTm, irrTmEq; intros; destr; splits; try assumption; low.
    (* flat *)
    - exists (flatPack G A kt PA k0 A0). get_isty. split.
      + apply LRflat; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- eexists; splits; [lift | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift | exact C0].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
             exists w0, w1. splits; [lift | lift | exact C0].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr.
          -- eexists; split; [low | eassumption].
          -- do 2 eexists; splits; [low | low | eassumption].
    (* sharp *)
    - exists (sharpPack G A kt PA k0 A0). get_isty. split.
      + apply LRsharp; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split.
        * split; [|split]; cbn; intros; destr; splits; try lift.
          -- eexists; splits; [lift | assumption].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift | exact Hc].
          -- intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift|]. split; [lift | exact Hc].
        * split; cbn; intros; destr; splits; try assumption; try low; rev_rel Hkk; destr; splits; try low; assumption.
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' ((S1 & S2 & S3) & R1 & R2)]] end.
      exists P'. split; [exact X'|]. split; [split; [|split]; intros;
        [apply S1, (PE_eq2 _ _ _ E) | apply S2, (PE_tm2 _ _ _ E) | apply S3, (PE_tmeq2 _ _ _ _ E)]; assumption|].
      split; intros; [apply (PE_tm1 _ _ _ E), R1 | apply (PE_tmeq1 _ _ _ _ E), R2]; assumption.
  Qed.
End CumulRev.

Corollary LRl_cumul_rev l G A k P k' : LRl l G A k P -> kle k k' ->
  exists P', LRl l G A k' P' /\ PackSub P P' /\ PackRev G A k P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul_rev _ _ _ _ _ _ X _ H). Qed.
