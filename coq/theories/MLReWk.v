(** * Weakening of the layer-e relation along well-typed renamings. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe MLRe NNfE NNfEAux MNf MLReProps.

Lemma ren_comp_eq2 r' r t : ren r' (ren r t) = ren (fun n => r' (r n)) t.
Proof. apply ren_ren. Qed.

Lemma ren_up_comp_eq2 r' r t : ren (upr r') (ren (upr r) t) = ren (upr (fun n => r' (r n))) t.
Proof. rewrite ren_ren. apply ren_ext. intros n. apply upr_comp. Qed.

Lemma redTy_ren2 G A B k D r : redTy G A B k -> wren D r G -> redTy D (ren r A) (ren r B) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_isty | eapply ren_isty | eapply ren_tyeq]; eassumption.
Qed.

Lemma redTm_ren2 G t u A k D r : redTm G t u A k -> wren D r G -> redTm D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_typ | eapply ren_typ | eapply ren_tmeq]; eassumption.
Qed.

Lemma wnf_ren2 G t A k D r : wnf G t A k -> wren D r G -> wnf D (ren r t) (ren r A) k.
Proof.
  intros [w [Hr Hw]] Hd. exists (ren r w). split; [eapply redTm_ren2; eassumption | apply ren_whnf; assumption].
Qed.

Lemma hasnf_ren2 r t : hasnf t -> hasnf (ren r t).
Proof. intros [w [H1 H2]]. exists (ren r w). split; [apply ren_reds; exact H1 | apply ren_whnf; exact H2]. Qed.

Definition PackWk2 (r : nat -> nat) (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' (ren r B)) /\ (forall t, pTm P t -> pTm P' (ren r t)) /\
  (forall t u, pTmEq P t u -> pTmEq P' (ren r t) (ren r u)).

Definition LRwkProp2 (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wren D r G -> exists P', R D (ren r A) k P' /\ PackWk2 r P P'.

Lemma LR_rw2 l rec G A A' k P : A = A' -> LR2 l rec G A k P -> LR2 l rec G A' k P.
Proof. intros ->; auto. Qed.

Definition wcomp2 {G D D' r r'} (w' : wren D' r' D) (w : wren D r G) : wren D' (fun n => r' (r n)) G :=
  wren_comp D D' G r r' w' w.

Section BinderWk.
  Variables (G D : ctx) (r : nat -> nat) (wr : wren D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wren D' r' G -> Pack.
  Variable PG : forall D' r' (w : wren D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wren D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wren D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wren D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcomp2 w' wr)).
  Hypothesis Hb : forall D' r' (w' : wren D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp2 w' wr) a h0).

  Lemma to_orig2 D' r' (w' : wren D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcomp2 w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEq_wk2 B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEq G A k PF PG B mk -> binderEq D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply ren_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_ren2; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq2. apply H1.
    - intros D' r' w' a h. pose proof (to_orig2 D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq2. apply H2.
  Qed.

  Lemma exWit_wk2 a u : exWit G PF PG a u -> exWit D PF' PG' (ren r a) (ren r u).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcomp2 w' wr)) as [h0 Hs]. rewrite !ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma exWitEq_wk2 a u b v : exWitEq G PF PG a u b v -> exWitEq D PF' PG' (ren r a) (ren r u) (ren r b) (ren r v).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcomp2 w' wr)) as [h0 [h0' (Ht & Hu & Hs)]]. rewrite !ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    assert (h' : pTm (PF' D' r' w') (ren (fun n => r' (r n)) b)) by (apply (Ha D' r' w'); exact h0').
    exists h, h'. split; [apply (Hb D' r' w' _ h h0); exact Ht|].
    split; [apply (Hb D' r' w' _ h' h0'); exact Hu | apply (Hb D' r' w' _ h h0); exact Hs].
  Qed.

  Lemma exTm2_wk (hp : haspred G Pe) kA kB p : exTm2 G A k PF PG kA kB p -> exTm2 D (ren r A) k PF' PG' kA kB (ren r p).
  Proof.
    unfold exTm2. intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk.
    destruct (Hr Hk) as [v [Hv Hc]]. exists (ren r v). split; [eapply redTm_ren2; eassumption|].
    destruct Hc as [(a & u & -> & W)|[Hn Hnf]].
    - left. exists (ren r a), (ren r u). split; [reflexivity | apply exWit_wk2; exact W].
    - right. split; [apply ren_neutral; assumption | exact (neNf_ren _ _ _ _ _ hp wr Hnf)].
  Qed.

  Lemma exTmEq2_wk (hp : haspred G Pe) kA kB p q : exTmEq2 G A k PF PG kA kB p q ->
    exTmEq2 D (ren r A) k PF' PG' kA kB (ren r p) (ren r q).
  Proof.
    unfold exTmEq2. intros (Hp & Hq & He & Hr).
    split; [eapply ren_typ; eassumption|]. split; [eapply ren_typ; eassumption|].
    split; [eapply ren_tmeq; eassumption|]. intros Hk.
    destruct (Hr Hk) as (vp & vq & Hvp & Hvq & Hc). exists (ren r vp), (ren r vq).
    split; [eapply redTm_ren2; eassumption|]. split; [eapply redTm_ren2; eassumption|].
    destruct Hc as [(a & u & b & v & -> & -> & W)|(Hn1 & Hn2 & Hnf)].
    - left. exists (ren r a), (ren r u), (ren r b), (ren r v).
      split; [reflexivity|]. split; [reflexivity|]. apply exWitEq_wk2; exact W.
    - right. split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
      exact (neNf2_ren _ _ _ _ _ _ hp wr Hnf).
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma codT_wk2 r' a : codT (ren (upr r) Cod) r' a = codT Cod (fun n => r' (r n)) a.
  Proof. unfold codT. rewrite ren_up_comp_eq2. reflexivity. Qed.

  Lemma elimOk_wk2 D' r' a :
    elimOk (ren r A) k elim (ren (upr r) Cod) kC D' r' a -> elimOk A k elim Cod kC D' (fun n => r' (r n)) a.
  Proof. unfold elimOk. rewrite !codT_wk2, ren_comp_eq2. auto. Qed.

  Lemma elimOk2_wk2 D' r' a b :
    elimOk2 (ren r A) k elim (ren (upr r) Cod) kC D' r' a b -> elimOk2 A k elim Cod kC D' (fun n => r' (r n)) a b.
  Proof. unfold elimOk2. rewrite !codT_wk2, ren_comp_eq2. auto. Qed.

  Lemma funTm_wk2 irr f : funTm G A k PF PG elim Cod kC irr f ->
    funTm D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw [H1 H2]].
    split; [eapply wnf_ren2; eassumption|]. split.
    - intros D' r' w' a h Ho. pose proof (to_orig2 D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq2. apply H1. apply elimOk_wk2; exact Ho.
    - intros D' r' w' a b h hb Hab Ho Ho2. pose proof (to_orig2 D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq2.
      apply H2; [apply to_orig2; assumption | | apply elimOk_wk2; exact Ho | apply elimOk2_wk2; exact Ho2].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (Ha D' r' w'); assumption].
  Qed.

  Lemma funTmEq_wk2 irr f g : funTmEq G A k PF PG elim Cod kC irr f g ->
    funTmEq D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f) (ren r g).
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_wk2; assumption|]. split; [apply funTm_wk2; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' a h Ho. pose proof (to_orig2 D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq2. apply Hr; [assumption|]. apply elimOk_wk2; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_wk2 D' r' (w' : wren D' r' D) :
    projOk D (ren r A) k PF' (ren (upr r) Cod) kC kA (ren r Dom) D' r' w' ->
    projOk G A k PF Cod kC kA Dom D' (fun n => r' (r n)) (wcomp2 w' wr).
  Proof.
    unfold projOk. rewrite !ren_comp_eq2. intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    - exact H1.
    - exact H2.
    - intros p Hp Hf. rewrite <- codT_wk2. apply H3; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
    - intros p q Hp Hf. rewrite <- codT_wk2. apply H4; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
  Qed.

  Lemma sigTm_wk2 p : sigTm G A k PF PG Cod kC kA Dom p ->
    sigTm D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [eapply wnf_ren2; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcomp2 w' wr) (projOk_wk2 _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEq_wk2 p q : sigTmEq G A k PF PG Cod kC kA Dom p q ->
    sigTmEq D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTm_wk2; assumption|]. split; [apply sigTm_wk2; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' Ho. destruct (Hr Hk D' _ (wcomp2 w' wr) (projOk_wk2 _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq2. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_orig2 D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWk.

(** The constancy premise of [∀], renamed into a later world. *)
Lemma cst_ren2 D F Gc kA kB E r : isty D F kA ->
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

Ltac wk_ty2 wr := first [ eapply ren_isty; [eassumption | exact wr]
                       | eapply ren_typ; [eassumption | exact wr]
                       | eapply ren_tyeq; [eassumption | exact wr]
                       | eapply ren_tmeq; [eassumption | exact wr] ].

Ltac wk_basic2 wr :=
  first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; [exact wr | eassumption] | assumption
        | match goal with H : redTy _ _ ?W _ |- redTy _ _ _ _ =>
            let H' := fresh in pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end ].

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac pw2 := unfold PackWk2; split; [|split]; intros; cbn in *; unfold irrTm, irrTmEq in *; destr2; splits2.

Ltac binder_wk_fields2 wr XF XG XE :=
      first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | assumption
      | match goal with H : redTy _ _ _ _ |- redTy _ _ _ _ =>
          let H' := fresh in pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end
      | eapply ren_isty; [eassumption | exact wr]
      | eapply ren_isty; [eassumption | apply wren_up_isty; [eapply ren_isty; [eassumption | exact wr] | exact wr]]
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        intros D' r' w'; rewrite ren_comp_eq2; exact (XF D' _ (wcomp2 w' wr))
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let hh := fresh "hh" in
        intros D' r' w' a hh; rewrite ren_up_comp_eq2; exact (XG D' _ (wcomp2 w' wr) a hh)
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        let hab := fresh "hab" in
        intros D' r' w' a b ha hb hab; cbn; rewrite ren_up_comp_eq2; apply XE; assumption ].

Section Wk.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : LRwkProp2 rec.

  Theorem LR_wk2 : LRwkProp2 (LR2 l rec).
  Proof.
    intros G A k P H; induction H; intros D0 r0 wr.
    (* prop *)
    - exists (propPack D0 (ren r0 A) kP). split.
      + apply LRprop2; [exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | wk_ty2 wr].
      + pw2; wk_ty2 wr.
    (* universe *)
    - exists (uPack D0 (ren r0 A) k rec k'). split.
      + apply LRU2; wk_basic2 wr.
      + pw2; try wk_ty2 wr; try wk_basic2 wr.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn Hu] end.
          split; [eapply hasnf_ren2; exact Hn|]. destruct Hu as [P0 [X]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P1 [X1 _]]. exists P1; constructor; exact X1.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn1 [Hn2 Hu]] end.
          split; [eapply hasnf_ren2; exact Hn1|]. split; [eapply hasnf_ren2; exact Hn2|].
          destruct Hu as [P0 [[X] [[P1 [X1]] He]]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P0' [X0' [Hw _]]].
          destruct (Hrec _ _ _ _ X1 _ _ wr) as [P1' [X1' _]].
          exists P0'. split; [constructor; exact X0'|]. split; [exists P1'; constructor; exact X1'|].
          apply Hw; assumption.
    (* neutral *)
    - exists (nePack2 D0 (ren r0 A) k (ren r0 N)). split.
      + apply LRne2; try wk_basic2 wr; [apply ren_neutral; assumption |].
        destruct nf as [v Hv]. exists (ren r0 v). exact (nfcE_ren _ _ _ _ _ _ h wr Hv).
      + unfold PackWk2; split; [|split]; intros; cbn in *.
        * match goal with H : _ /\ _ |- _ => destruct H as (E & N' & R' & HN' & EN & v & H1 & H2) end.
          split; [wk_ty2 wr|]. exists (ren r0 N'). split; [exact (redTy_ren2 _ _ _ _ _ _ R' wr)|].
          split; [apply ren_neutral; exact HN'|]. split; [wk_ty2 wr|].
          exists (ren r0 v). split; apply (nfcE_ren _ _ _ _ _ _ h wr); assumption.
        * match goal with H : _ /\ _ |- _ => destruct H as [Ht Hn] end. split; [wk_ty2 wr|].
          intros Hk. destruct (Hn Hk) as (n' & Rn & Nn & Hnf).
          exists (ren r0 n'). split; [eapply redTm_ren2; eassumption|]. split; [apply ren_neutral; exact Nn|].
          exact (neNf_ren _ _ _ _ _ h wr Hnf).
        * match goal with H : _ /\ _ |- _ => destruct H as (Ht & Hu & Htu & Hn) end.
          split; [wk_ty2 wr|]. split; [wk_ty2 wr|]. split; [wk_ty2 wr|].
          intros Hk. destruct (Hn Hk) as (n' & m' & Rn & Rm & Nn & Nm & Hnf).
          exists (ren r0 n'), (ren r0 m'). split; [eapply redTm_ren2; eassumption|]. split; [eapply redTm_ren2; eassumption|].
          split; [apply ren_neutral; exact Nn|]. split; [apply ren_neutral; exact Nm|].
          exact (neNf2_ren _ _ _ _ _ _ h wr Hnf).
    (* unit *)
    - exists (unitPack D0 (ren r0 A) k). split.
      + apply LRunit2; wk_basic2 wr.
      + pw2; try wk_ty2 wr; try wk_basic2 wr.
        all: intros Hk; match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr2;
             splits2; eapply wnf_ren2; eassumption.
    (* pi *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp2 w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp2 w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp2 w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp2 w' wr) a h0))
        by (intros; eapply LR_irrel2; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)).
      split.
      + apply (LRpi2 _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields2 wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk2; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk2; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk2; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp2 w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp2 w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp2 w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp2 w' wr) a h0))
        by (intros; eapply LR_irrel2; apply l0).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tfall kA kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)).
      split.
      + apply (LRfall2 _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try (binder_wk_fields2 wr l2 l0 p).
        * intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq2. apply p. exact hb.
        * exact (cst_ren2 _ _ _ _ _ _ _ i1 c wr).
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk2; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk2; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk2; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp2 w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp2 w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp2 w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp2 w' wr) a h0))
        by (intros; eapply LR_irrel2; apply l0).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (texists kA kB))
                    (exTm2 D0 (ren r0 A) k PF' PG' kA kB)
                    (exTmEq2 D0 (ren r0 A) k PF' PG' kA kB)).
      split.
      + apply (LRexists2 _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try (binder_wk_fields2 wr l2 l0 p).
        * intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq2. apply p. exact hb.
        * exact (cst_ren2 _ _ _ _ _ _ _ i1 c wr).
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk2; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply exTm2_wk; [exact Ha | exact Hb | exact h | eassumption].
        * eapply exTmEq2_wk; [exact Ha | exact Hb | exact h | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp2 w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp2 w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp2 w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp2 w' wr) a h0))
        by (intros; eapply LR_irrel2; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                    (sigTm D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                    (sigTmEq D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
      split.
      + apply (LRsig2 _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields2 wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk2; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply sigTm_wk2; [exact Ha | exact Hb | eassumption].
        * eapply sigTmEq_wk2; [exact Ha | exact Hb | eassumption].
    - destruct (IHLR2_1 D0 r0 wr) as [P1' [R1 (W1e & W1t & W1q)]].
      destruct (IHLR2_2 D0 r0 wr) as [P2' [R2 (W2e & W2t & W2q)]].
      exists (sumPack2 D0 (ren r0 A) k P1' k0 P2' (ren r0 A1) (ren r0 A2)). split.
      + apply LRsum2; try wk_basic2 wr; assumption.
      + pw2; try wk_ty2 wr.
        * exists (ren r0 x), (ren r0 x0). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
          -- right; right; destruct Hn as [Hn Hnf]; split; [apply ren_neutral; assumption | exact (neNf_ren _ _ _ _ _ h wr Hnf)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren2; eassumption|]. split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [[b0 [b1 [-> [-> Hb0]]]] | [Hn1 [Hn2 Hnf]]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; left; exists (ren r0 b0), (ren r0 b1); splits2; auto.
          -- right; right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNf2_ren _ _ _ _ _ _ h wr Hnf).
    - destruct (IHLR2 D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (idPack2 D0 (ren r0 A) k PA' kA (ren r0 A0) (ren r0 a) (ren r0 b)). split.
      + apply LRid2; try wk_basic2 wr; auto.
      + pw2; try wk_ty2 wr.
        * exists (ren r0 x), (ren r0 x0), (ren r0 x1). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[x [-> [Hx1 [Hx2 Hx3]]]] | [Hn Hnf]].
          -- left; exists (ren r0 x); splits2; auto.
          -- right; split; [apply ren_neutral; assumption | exact (neNf_ren _ _ _ _ _ h wr Hnf)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren2; eassumption|]. split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[x [y [-> [-> [Hxy [Hx1 [Hx2 [Hy1 Hy2]]]]]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 x), (ren r0 y); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNf2_ren _ _ _ _ _ _ h wr Hnf).
    - destruct (IHLR2 D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (openPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRopen2; try wk_basic2 wr; auto.
      + pw2; try wk_ty2 wr.
        * exists (ren r0 x). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw Hu]. split; [eapply wnf_ren2; eassumption | apply (WAt _ Hu)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw [Hw' Hu]].
          splits2; [eapply wnf_ren2; eassumption | eapply wnf_ren2; eassumption | apply (WAq _ _ Hu)].
    - destruct (IHLR2 D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (closedPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRclosed2; try wk_basic2 wr; auto.
      + pw2; try wk_ty2 wr.
        exists (ren r0 x). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
    - destruct (IHLR2 (elock Mflat :: D0) r0 (wren_lock Mflat _ _ _ wr)) as [PA' [RA (WAe & WAt & WAq)]].
      exists (flatPack2 D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRflat2; try wk_basic2 wr; auto.
      + pw2; try wk_ty2 wr.
        * exists (ren r0 x). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | [Hn Hnf]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNf_ren _ _ _ _ _ h wr Hnf)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren2; eassumption|]. split; [eapply redTm_ren2; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNf2_ren _ _ _ _ _ _ h wr Hnf).
    - destruct (IHLR2 D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (sharpPack D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRsharp2; try wk_basic2 wr; auto.
      + pw2; try wk_ty2 wr.
        * exists (ren r0 x). splits2; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren2 _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw Hu]. split; [eapply wnf_ren2; eassumption | apply (WAt _ Hu)].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw [Hw' Hu]].
          splits2; [eapply wnf_ren2; eassumption | eapply wnf_ren2; eassumption | apply (WAq _ _ Hu)].
    (* conv *)
    - match goal with IH : forall D r, wren D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
      exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
      split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
  Qed.
End Wk.

Theorem LRl_wk2 l : LRwkProp2 (LRl2 l).
Proof.
  induction l; cbn; apply LR_wk2.
  - intros G A k P [].
  - exact IHl.
Qed.
