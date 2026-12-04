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
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hn1 & Hn2 & Hc). split; [exact Hn1|]. split; [exact Hn2|].
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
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
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_rel _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift|]. split; [lift|].
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). split.
      + apply LRclosed; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr; splits; try lift.
        eexists; splits; [lift | assumption].
    (* ext *)
    - exists (extPack G A kt PA k0 P A0 b). split.
      + apply LRext; try assumption; [eapply kle_notP; eassumption | lift | eapply kle_trans; eassumption].
      + split; [|split]; cbn; unfold irrTm, irrTmEq; intros; destr; splits; try lift.
        do 2 eexists; splits; [lift | assumption | assumption].
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' (S1 & S2 & S3)]] end.
      exists P'. split; [exact X'|]. split; [|split]; intros;
        [apply S1, (PE_eq2 _ _ _ E) | apply S2, (PE_tm2 _ _ _ E) | apply S3, (PE_tmeq2 _ _ _ _ E)]; assumption.
  Qed.
End Cumul.

Corollary LRl_cumul l G A k P k' : LRl l G A k P -> kle k k' -> exists P', LRl l G A k' P' /\ PackSub P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul _ _ _ _ _ _ X _ H). Qed.
