(** * Cumulativity of the layer-e relation: a type reducible at a sort is
    reducible at every larger sort of the same class, and its reducible
    terms stay reducible. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReCumul NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgLevel.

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


Lemma kle_notP_down k k' : kle k k' -> notP k' -> notP k.
Proof. destruct k, k'; cbn; auto. Qed.

Section Lift.
  Variables (G : ctx) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq_g : kleq k k' := kle_kleq _ _ Hkk.

  Lemma redTy_kle_g A B : redTy G A B k -> redTy G A B k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply isty_kleq | eapply isty_kleq | eapply tyeq_kleq]; eassumption. Qed.
  Lemma redTm_kle_g t u A : redTm G t u A k -> redTm G t u A k'.
  Proof. intros (H1 & H2 & H3 & H4). repeat split; [exact H1 | eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption. Qed.
  Lemma wnf_kle_g t A : wnf G t A k -> wnf G t A k'.
  Proof. intros [w [H1 H2]]. exists w. split; [apply redTm_kle_g; exact H1 | exact H2]. Qed.
End Lift.

Section ElimLift.
  Variables (k k' : kind) (A : tm).
  Hypothesis Hkk : kle k k'.
  Let Hq_g : kleq k k' := kle_kleq _ _ Hkk.

  Lemma elimOk_kle_g elim Cod kC D r a : elimOk A k' elim Cod kC D r a -> elimOk A k elim Cod kC D r a.
  Proof. intros [H1 H2]. split; intros; [apply H1 | apply H2]; eauto using typ_kleq, tmeq_kleq. Qed.

  Lemma elimOk2_kle_g elim Cod kC D r a b : elimOk2 A k' elim Cod kC D r a b -> elimOk2 A k elim Cod kC D r a b.
  Proof. intros H f Hf. apply H. eauto using typ_kleq. Qed.

  Lemma projOk_kle_g G PF Cod kC kA Dom D r w :
    projOk G A k' PF Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits_g; intros; [apply H1 | apply H2 | apply H3 | apply H4];
      eauto using typ_kleq, tmeq_kleq.
  Qed.
End ElimLift.

Section BinderLift.
  Variables (G : ctx) (A : tm) (k k' : kind).
  Hypothesis Hkk : kle k k'.
  Let Hq_g : kleq k k' := kle_kleq _ _ Hkk.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Lemma binderEq_kle_g B mk : binderEq G A k PF PG B mk -> binderEq G A k' PF PG B mk.
  Proof.
    intros [H1 [F' [G' [H2 H3]]]]. split; [eapply tyeq_kleq; eassumption|].
    exists F', G'. split; [eapply redTy_kle_g; eassumption | exact H3].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_kle_g irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k' PF PG elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_notP_down _ _ Hkk Hk)) as (Hw & H1 & H2).
    split; [eapply wnf_kle_g; eassumption|]. split.
    - intros D r w a h Ho. apply H1. eapply elimOk_kle_g; eassumption.
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption; [eapply elimOk_kle_g | eapply elimOk2_kle_g]; eassumption.
  Qed.

  Lemma funTmEq_kle_g irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k' PF PG elim Cod kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTm_kle_g; assumption|]. split; [apply funTm_kle_g; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w a h Ho. apply Hr; [apply (kle_notP_down _ _ Hkk Hk)|].
    eapply elimOk_kle_g; eassumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma sigTm_kle_g p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k' PF PG Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [eapply typ_kleq; eassumption|]. intros Hk. destruct (Hr (kle_notP_down _ _ Hkk Hk)) as (Hw & H1).
    split; [eapply wnf_kle_g; eassumption|]. intros D r w Ho. apply H1. eapply projOk_kle_g; eassumption.
  Qed.

  Lemma sigTmEq_kle_g p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k' PF PG Cod kC kA Dom p q.
  Proof.
    intros (Hp & Hq' & He & Hr). split; [apply sigTm_kle_g; assumption|]. split; [apply sigTm_kle_g; assumption|].
    split; [eapply tmeq_kleq; eassumption|]. intros Hk D r w Ho. apply Hr; [apply (kle_notP_down _ _ Hkk Hk)|].
    eapply projOk_kle_g; eassumption.
  Qed.
End BinderLift.

Definition PackSub_g (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' B) /\ (forall t, pTm P t -> pTm P' t) /\
  (forall t u, pTmEq P t u -> pTmEq P' t u).

Lemma PackEq_Sub_g P P' : PackEq P P' -> PackSub_g P P'.
Proof. intros (H1 & H2 & H3). split; [|split]; intros; [apply H1 | apply H2 | apply H3]; assumption. Qed.

Section Cumul.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Ltac lift_g := first [ eapply redTy_kle_g; eassumption | eapply redTm_kle_g; eassumption | eapply wnf_kle_g; eassumption
                     | eapply typ_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tmeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply tyeq_kleq; [apply kle_kleq; eassumption | eassumption]
                     | eapply isty_kleq; [apply kle_kleq; eassumption | eassumption] ].

  Theorem LR_cumul_g G A k P : LR l rec G A k P -> forall kt, kle k kt ->
    exists P', LR l rec G A kt P' /\ PackSub_g P P'.
  Proof.
    induction 1; intros kt Hkk.
    (* prop *)
    - destruct kt; cbn in Hkk; try contradiction.
      exists (propPack G A kP). split; [apply LRprop; assumption | apply PackEq_Sub_g, PackEq_refl].
    (* universe *)
    - exists (uPack G A kt rec k'). split.
      + apply LRU; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [Hn Hc]. split; [exact Hn|].
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (Hn1 & Hn2 & Hc). split; [exact Hn1|]. split; [exact Hn2|].
          intros Ek. apply Hc. eapply kle_squeeze; eassumption.
    (* neutral *)
    - exists (nePack G A kt N). split.
      + apply LRne; try assumption; [eapply kle_notP; eassumption | lift_g].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * eexists; splits_g; [lift_g | assumption | lift_g].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [nn [R0 N0]]. exists nn. split; [lift_g | exact N0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (nn & mm & R0 & R1 & N0 & N1).
          exists nn, mm. splits_g; [lift_g | lift_g | exact N0 | exact N1].
    (* unit *)
    - exists (unitPack G A kt). split.
      + apply LRunit; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * intros Hk. eapply wnf_kle_g; [exact Hkk | exact (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end))].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)). split; eapply wnf_kle_g; eassumption.
    (* pi *)
    - eexists. split.
      + eapply LRpi; try eassumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle_g | eapply funTm_kle_g | eapply funTmEq_kle_g]; eassumption.
    (* fall *)
    - eexists. split.
      + eapply LRfall; try eassumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle_g | eapply funTm_kle_g | eapply funTmEq_kle_g]; eassumption.
    (* sig *)
    - eexists. split.
      + eapply LRsig; try eassumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; [eapply binderEq_kle_g | eapply sigTm_kle_g | eapply sigTmEq_kle_g]; eassumption.
    (* sum *)
    - exists (sumPack G A kt P1 k0 P2 A1 A2). split.
      + apply LRsum; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * do 2 eexists; splits_g; [lift_g | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift_g | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits_g; [lift_g | lift_g | exact C0].
    (* id *)
    - exists (idPack G A kt PA kA A0 a b). split.
      + apply LRid; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * do 3 eexists; splits_g; [lift_g | assumption | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift_g | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits_g; [lift_g | lift_g | exact C0].
    (* open *)
    - exists (openPack G A kt PA k0 P A0). split.
      + apply LRopen; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * eexists; splits_g; [lift_g | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift_g|].
          intros Eh Ek. apply Hc; [exact Eh | eapply kle_squeeze; eassumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift_g|]. split; [lift_g|].
          intros Eh Ek. apply Hc; [exact Eh | eapply kle_squeeze; eassumption].
    (* closed *)
    - exists (closedPack G A kt PA k0 P A0). split.
      + apply LRclosed; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * eexists; splits_g; [lift_g | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [w0 [R0 C0]]. exists w0. split; [lift_g | exact C0].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (w0 & w1 & R0 & R1 & C0).
          exists w0, w1. splits_g; [lift_g | lift_g | exact C0].
    (* ext *)
    - exists (extPack G A kt PF k0 P A0 b). split.
      + apply LRext; try assumption; [eapply kle_notP; eassumption | lift_g | eapply kle_trans; eassumption].
      + split; [|split]; cbn; intros; destr_g; splits_g; try lift_g.
        * do 2 eexists; splits_g; [lift_g | assumption | assumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as [Hw Hc]. split; [lift_g|].
          intros Eh Ek. apply Hc; [exact Eh | eapply kle_squeeze; eassumption].
        * intros Hk. destruct (ltac:(match goal with H : rel _ -> _ |- _ => exact (H (kle_notP_down _ _ Hkk Hk)) end)) as (Hw1 & Hw2 & Hc). split; [lift_g|]. split; [lift_g|].
          intros Eh Ek. apply Hc; [exact Eh | eapply kle_squeeze; eassumption].
    (* conv *)
    - match goal with IH : forall kt, kle _ kt -> exists P', _ |- _ => destruct (IH kt Hkk) as [P' [X' (S1 & S2 & S3)]] end.
      exists P'. split; [exact X'|]. split; [|split]; intros;
        [apply S1, (PE_eq2 _ _ _ E) | apply S2, (PE_tm2 _ _ _ E) | apply S3, (PE_tmeq2 _ _ _ _ E)]; assumption.
  Qed.
End Cumul.

Corollary LRl_cumul_g l G A k P k' : LRl l G A k P -> kle k k' -> exists P', LRl l G A k' P' /\ PackSub_g P P'.
Proof. intros X H. destruct l; cbn in *; exact (LR_cumul_g _ _ _ _ _ _ X _ H). Qed.

End Generic.
