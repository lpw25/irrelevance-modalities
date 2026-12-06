(** * Weakening of the layer-e relation along well-typed renamings. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps.

Lemma ren_comp_eq r' r t : ren r' (ren r t) = ren (fun n => r' (r n)) t.
Proof. apply ren_ren. Qed.

Lemma ren_up_comp_eq r' r t : ren (upr r') (ren (upr r) t) = ren (upr (fun n => r' (r n))) t.
Proof. rewrite ren_ren. apply ren_ext. intros n. apply upr_comp. Qed.

Lemma redTy_ren G A B k D r : redTy G A B k -> wren D r G -> redTy D (ren r A) (ren r B) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_isty | eapply ren_isty | eapply ren_tyeq]; eassumption.
Qed.

Lemma redTm_ren G t u A k D r : redTm G t u A k -> wren D r G -> redTm D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_typ | eapply ren_typ | eapply ren_tmeq]; eassumption.
Qed.

Lemma wnf_ren G t A k D r : wnf G t A k -> wren D r G -> wnf D (ren r t) (ren r A) k.
Proof.
  intros [w [Hr Hw]] Hd. exists (ren r w). split; [eapply redTm_ren; eassumption | apply ren_whnf; assumption].
Qed.

Lemma hasnf_ren r t : hasnf t -> hasnf (ren r t).
Proof. intros [w [H1 H2]]. exists (ren r w). split; [apply ren_reds; exact H1 | apply ren_whnf; exact H2]. Qed.

Definition PackWk (r : nat -> nat) (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' (ren r B)) /\ (forall t, pTm P t -> pTm P' (ren r t)) /\
  (forall t u, pTmEq P t u -> pTmEq P' (ren r t) (ren r u)).

Definition LRwkProp (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wren D r G -> exists P', R D (ren r A) k P' /\ PackWk r P P'.

Lemma LR_rw l rec G A A' k P : A = A' -> LR l rec G A k P -> LR l rec G A' k P.
Proof. intros ->; auto. Qed.

Definition wcomp {G D D' r r'} (w' : wren D' r' D) (w : wren D r G) : wren D' (fun n => r' (r n)) G :=
  wren_comp D D' G r r' w' w.

Section BinderWk.
  Variables (G D : ctx) (r : nat -> nat) (wr : wren D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wren D' r' G -> Pack.
  Variable PG : forall D' r' (w : wren D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wren D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wren D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wren D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)).
  Hypothesis Hb : forall D' r' (w' : wren D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0).

  Lemma to_orig D' r' (w' : wren D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcomp w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEq_wk B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEq G A k PF PG B mk -> binderEq D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply ren_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_ren; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq. apply H1.
    - intros D' r' w' a h. pose proof (to_orig D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq. apply H2.
  Qed.


  Lemma exWit_wk a u : exWit G PF PG a u -> exWit D PF' PG' (ren r a) (ren r u).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcomp w' wr)) as [h0 Hs]. rewrite !ren_comp_eq.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma exWitEq_wk a u b v : exWitEq G PF PG a u b v -> exWitEq D PF' PG' (ren r a) (ren r u) (ren r b) (ren r v).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcomp w' wr)) as [h0 [h0' (Ht & Hu & Hs)]]. rewrite !ren_comp_eq.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    assert (h' : pTm (PF' D' r' w') (ren (fun n => r' (r n)) b)) by (apply (Ha D' r' w'); exact h0').
    exists h, h'. split; [apply (Hb D' r' w' _ h h0); exact Ht|].
    split; [apply (Hb D' r' w' _ h' h0'); exact Hu | apply (Hb D' r' w' _ h h0); exact Hs].
  Qed.

  Lemma exTm_wk kA kB p : exTm G A k PF PG kA kB p -> exTm D (ren r A) k PF' PG' kA kB (ren r p).
  Proof.
    unfold exTm. intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk.
    destruct (Hr Hk) as [v [Hv Hc]]. exists (ren r v). split; [eapply redTm_ren; eassumption|].
    destruct Hc as [(a & u & -> & W)|Hn].
    - left. exists (ren r a), (ren r u). split; [reflexivity | apply exWit_wk; exact W].
    - right. apply ren_neutral; assumption.
  Qed.

  Lemma exTmEq_wk kA kB p q : exTmEq G A k PF PG kA kB p q -> exTmEq D (ren r A) k PF' PG' kA kB (ren r p) (ren r q).
  Proof.
    unfold exTmEq. intros (Hp & Hq & He & Hr).
    split; [eapply ren_typ; eassumption|]. split; [eapply ren_typ; eassumption|].
    split; [eapply ren_tmeq; eassumption|]. intros Hk.
    destruct (Hr Hk) as (vp & vq & Hvp & Hvq & Hc). exists (ren r vp), (ren r vq).
    split; [eapply redTm_ren; eassumption|]. split; [eapply redTm_ren; eassumption|].
    destruct Hc as [(a & u & b & v & -> & -> & W)|[Hn1 Hn2]].
    - left. exists (ren r a), (ren r u), (ren r b), (ren r v).
      split; [reflexivity|]. split; [reflexivity|]. apply exWitEq_wk; exact W.
    - right. split; apply ren_neutral; assumption.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma codT_wk r' a : codT (ren (upr r) Cod) r' a = codT Cod (fun n => r' (r n)) a.
  Proof. unfold codT. rewrite ren_up_comp_eq. reflexivity. Qed.

  Lemma elimOk_wk D' r' a :
    elimOk (ren r A) k elim (ren (upr r) Cod) kC D' r' a -> elimOk A k elim Cod kC D' (fun n => r' (r n)) a.
  Proof. unfold elimOk. rewrite !codT_wk, ren_comp_eq. auto. Qed.

  Lemma elimOk2_wk D' r' a b :
    elimOk2 (ren r A) k elim (ren (upr r) Cod) kC D' r' a b -> elimOk2 A k elim Cod kC D' (fun n => r' (r n)) a b.
  Proof. unfold elimOk2. rewrite !codT_wk, ren_comp_eq. auto. Qed.

  Lemma funTm_wk irr f : funTm G A k PF PG elim Cod kC irr f ->
    funTm D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw [H1 H2]].
    split; [eapply wnf_ren; eassumption|]. split.
    - intros D' r' w' a h Ho. pose proof (to_orig D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq. apply H1. apply elimOk_wk; exact Ho.
    - intros D' r' w' a b h hb Hab Ho Ho2. pose proof (to_orig D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq.
      apply H2; [apply to_orig; assumption | | apply elimOk_wk; exact Ho | apply elimOk2_wk; exact Ho2].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (Ha D' r' w'); assumption].
  Qed.

  Lemma funTmEq_wk irr f g : funTmEq G A k PF PG elim Cod kC irr f g ->
    funTmEq D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f) (ren r g).
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_wk; assumption|]. split; [apply funTm_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' a h Ho. pose proof (to_orig D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq. apply Hr; [assumption|]. apply elimOk_wk; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_wk D' r' (w' : wren D' r' D) :
    projOk D (ren r A) k PF' (ren (upr r) Cod) kC kA (ren r Dom) D' r' w' ->
    projOk G A k PF Cod kC kA Dom D' (fun n => r' (r n)) (wcomp w' wr).
  Proof.
    unfold projOk. rewrite !ren_comp_eq. intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    - exact H1.
    - exact H2.
    - intros p Hp Hf. rewrite <- codT_wk. apply H3; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
    - intros p q Hp Hf. rewrite <- codT_wk. apply H4; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
  Qed.

  Lemma sigTm_wk p : sigTm G A k PF PG Cod kC kA Dom p ->
    sigTm D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [eapply wnf_ren; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcomp w' wr) (projOk_wk _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEq_wk p q : sigTmEq G A k PF PG Cod kC kA Dom p q ->
    sigTmEq D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq [He Hr]]]. split; [apply sigTm_wk; assumption|]. split; [apply sigTm_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' Ho. destruct (Hr Hk D' _ (wcomp w' wr) (projOk_wk _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_orig D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWk.

(** The constancy premise of [∀], renamed into a later world. *)
Lemma cst_ren D F Gc kA kB E r : isty D F kA ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: D) (wk Gc) (ren (upr S) Gc) kB -> wren E r D ->
  tyeq (erestr Pc :: evar (wk (ren r F)) kA :: evar (ren r F) kA :: E)
       (wk (ren (upr r) Gc)) (ren (upr S) (ren (upr r) Gc)) kB.
Proof.
  intros HF Hc w. pose proof (ren_isty _ _ _ _ _ HF w) as HF'.
  pose proof (wren_up_isty _ _ _ _ _ HF' w) as W1.
  assert (HF2 : isty (evar (ren r F) kA :: E) (ren (upr r) (wk F)) kA).
  { rewrite ren_wk. apply isty_wk; exact HF'. }
  pose proof (wren_restr Pc _ _ _ (wren_up_isty _ _ _ _ _ HF2 W1)) as W3.
  pose proof (ren_tyeq _ _ _ _ _ _ Hc W3) as R.
  rewrite !ren_wk, ren_uprS_wk_ren in R. exact R.
Qed.

Ltac wk_ty wr := first [ eapply ren_isty; [eassumption | exact wr]
                       | eapply ren_typ; [eassumption | exact wr]
                       | eapply ren_tyeq; [eassumption | exact wr]
                       | eapply ren_tmeq; [eassumption | exact wr] ].

Ltac wk_basic wr :=
  first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; [exact wr | eassumption] | assumption
        | match goal with H : redTy _ _ ?W _ |- redTy _ _ _ _ =>
            let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end ].

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac pw := unfold PackWk; split; [|split]; intros; cbn in *; unfold irrTm, irrTmEq in *; destr; splits.

Ltac binder_wk_fields wr XF XG XE :=
      first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | assumption
      | match goal with H : redTy _ _ _ _ |- redTy _ _ _ _ =>
          let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end
      | eapply ren_isty; [eassumption | exact wr]
      | eapply ren_isty; [eassumption | apply wren_up_isty; [eapply ren_isty; [eassumption | exact wr] | exact wr]]
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        intros D' r' w'; rewrite ren_comp_eq; exact (XF D' _ (wcomp w' wr))
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let hh := fresh "hh" in
        intros D' r' w' a hh; rewrite ren_up_comp_eq; exact (XG D' _ (wcomp w' wr) a hh)
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        let hab := fresh "hab" in
        intros D' r' w' a b ha hb hab; cbn; rewrite ren_up_comp_eq; apply XE; assumption ].

Section Wk.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : LRwkProp rec.

  Theorem LR_wk : LRwkProp (LR l rec).
  Proof.
    intros G A k P H; induction H; intros D0 r0 wr.
    (* prop *)
    - exists (propPack D0 (ren r0 A) kP). split.
      + apply LRprop; [exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | wk_ty wr].
      + pw; wk_ty wr.
    (* universe *)
    - exists (uPack D0 (ren r0 A) k rec k'). split.
      + apply LRU; wk_basic wr.
      + pw; try wk_ty wr; try wk_basic wr.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn Hu] end.
          split; [eapply hasnf_ren; exact Hn|]. destruct Hu as [P0 [X]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P1 [X1 _]]. exists P1; constructor; exact X1.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn1 [Hn2 Hu]] end.
          split; [eapply hasnf_ren; exact Hn1|]. split; [eapply hasnf_ren; exact Hn2|].
          destruct Hu as [P0 [[X] [[P1 [X1]] He]]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P0' [X0' [Hw _]]].
          destruct (Hrec _ _ _ _ X1 _ _ wr) as [P1' [X1' _]].
          exists P0'. split; [constructor; exact X0'|]. split; [exists P1'; constructor; exact X1'|].
          apply Hw; assumption.
    (* neutral *)
    - exists (nePack D0 (ren r0 A) k (ren r0 N)). split.
      + apply LRne; try wk_basic wr; try (eapply redTy_ren; eassumption); apply ren_neutral; assumption.
      + pw; try wk_ty wr.
        all: try (eexists; split; [eapply redTy_ren; eassumption | split; [apply ren_neutral; assumption | wk_ty wr]]).
        all: intros Hk; repeat match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr;
             first [ eexists; split; [eapply redTm_ren; eassumption | apply ren_neutral; eassumption]
                   | do 2 eexists; splits; first [eapply redTm_ren; eassumption | apply ren_neutral; eassumption] ].
    (* unit *)
    - exists (unitPack D0 (ren r0 A) k). split.
      + apply LRunit; wk_basic wr.
      + pw; try wk_ty wr; try wk_basic wr.
        all: intros Hk; match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr;
             splits; eapply wnf_ren; eassumption.
    (* pi *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
        by (intros; eapply LR_irrel; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)).
      split.
      + apply (LRpi _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
        by (intros; eapply LR_irrel; apply l0).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tfall kA kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)).
      split.
      + apply (LRfall _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try (binder_wk_fields wr l2 l0 p).
        * intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq. apply p. exact hb.
        * exact (cst_ren _ _ _ _ _ _ _ i1 c wr).
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
        by (intros; eapply LR_irrel; apply l0).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (texists kA kB))
                    (exTm D0 (ren r0 A) k PF' PG' kA kB)
                    (exTmEq D0 (ren r0 A) k PF' PG' kA kB)).
      split.
      + apply (LRexists _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try (binder_wk_fields wr l2 l0 p).
        * intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq. apply p. exact hb.
        * exact (cst_ren _ _ _ _ _ _ _ i1 c wr).
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply exTm_wk; [exact Ha | exact Hb | eassumption].
        * eapply exTmEq_wk; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
        by (intros; eapply LR_irrel; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                    (sigTm D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                    (sigTmEq D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
      split.
      + apply (LRsig _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply sigTm_wk; [exact Ha | exact Hb | eassumption].
        * eapply sigTmEq_wk; [exact Ha | exact Hb | eassumption].
    - destruct (IHLR1 D0 r0 wr) as [P1' [R1 (W1e & W1t & W1q)]].
      destruct (IHLR2 D0 r0 wr) as [P2' [R2 (W2e & W2t & W2q)]].
      exists (sumPack D0 (ren r0 A) k P1' k0 P2' (ren r0 A1) (ren r0 A2)). split.
      + apply LRsum; try wk_basic wr; assumption.
      + pw; try wk_ty wr.
        * exists (ren r0 x), (ren r0 x0). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
          -- right; right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren; eassumption|]. split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [[b0 [b1 [-> [-> Hb0]]]] | [Hn1 Hn2]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits; auto.
          -- right; left; exists (ren r0 b0), (ren r0 b1); splits; auto.
          -- right; right; split; apply ren_neutral; assumption.
    - destruct (IHLR D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (idPack D0 (ren r0 A) k PA' kA (ren r0 A0) (ren r0 a) (ren r0 b)). split.
      + apply LRid; try wk_basic wr; auto.
      + pw; try wk_ty wr.
        * exists (ren r0 x), (ren r0 x0), (ren r0 x1). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[x [-> [Hx1 [Hx2 Hx3]]]] | Hn].
          -- left; exists (ren r0 x); splits; auto.
          -- right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren; eassumption|]. split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[x [y [-> [-> [Hxy [Hx1 [Hx2 [Hy1 Hy2]]]]]]]] | [Hn1 Hn2]].
          -- left; exists (ren r0 x), (ren r0 y); splits; auto.
          -- right; split; apply ren_neutral; assumption.
    - destruct (IHLR D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (openPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRopen; try wk_basic wr; auto.
      + pw; try wk_ty wr.
        * exists (ren r0 x). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw Hu]. split; [eapply wnf_ren; eassumption | apply (WAt _ Hu)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw [Hw' Hu]].
          splits; [eapply wnf_ren; eassumption | eapply wnf_ren; eassumption | apply (WAq _ _ Hu)].
    - destruct (IHLR D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (closedPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRclosed; try wk_basic wr; auto.
      + pw; try wk_ty wr.
        exists (ren r0 x). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
    - destruct (IHLR (elock Mflat :: D0) r0 (wren_lock Mflat _ _ _ wr)) as [PA' [RA (WAe & WAt & WAq)]].
      exists (flatPack D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRflat; try wk_basic wr; auto.
      + pw; try wk_ty wr.
        * exists (ren r0 x). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | Hn].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren; eassumption|]. split; [eapply redTm_ren; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 Hn2]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits; auto.
          -- right; split; apply ren_neutral; assumption.
    - destruct (IHLR D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (sharpPack D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRsharp; try wk_basic wr; auto.
      + pw; try wk_ty wr.
        * exists (ren r0 x). splits; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw Hu]. split; [eapply wnf_ren; eassumption | apply (WAt _ Hu)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw [Hw' Hu]].
          splits; [eapply wnf_ren; eassumption | eapply wnf_ren; eassumption | apply (WAq _ _ Hu)].
    (* conv *)
    - match goal with IH : forall D r, wren D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
      exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
      split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
  Qed.
End Wk.

Theorem LRl_wk l : LRwkProp (LRl l).
Proof.
  induction l; cbn; apply LR_wk.
  - intros G A k P [].
  - exact IHl.
Qed.
