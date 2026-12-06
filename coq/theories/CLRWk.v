(** * Phase c: the relation is closed under weakening. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NNfE NNfERen
  NLReWk MLReProps MLReWk CTy CNf CNfDet CNfAux CNfRen CLR CLRProps.

Definition LRCwkProp (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wren D r G -> exists P', R D (ren r A) k P' /\ PackWk2 r P P'.

Definition wcompc {G D D' r r'} (w' : wren D' r' D) (w : wren D r G) : wren D' (fun n => r' (r n)) G :=
  wren_comp D D' G r r' w' w.

Lemma wren_hpc D r G P : wren D r G -> haspred G P -> haspred D P.
Proof. intros w Hp. exact (proj1 (proj2 (proj2 w)) _ Hp). Qed.

Lemma redTmC_ren G t u A k D r : redTmC G t u A k -> wren D r G -> redTmC D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply ren_typ | eapply ren_typ | eapply ren_tmeq]; eassumption.
Qed.

(** ** Normal-form data at every weakening *)

Lemma neNfC_ren G n A k D r : haspred G Pc -> wren D r G -> neNfC G n A k -> neNfC D (ren r n) (ren r A) k.
Proof. intros _ w H D' r' w'. rewrite !ren_comp_eq2. exact (H _ _ (wcompc w' w)). Qed.

Lemma neNfC2_ren G n m A k D r : haspred G Pc -> wren D r G -> neNfC2 G n m A k -> neNfC2 D (ren r n) (ren r m) (ren r A) k.
Proof. intros _ w H D' r' w'. rewrite !ren_comp_eq2. exact (H _ _ (wcompc w' w)). Qed.

Lemma nfK_ren G t A k D r : wren D r G -> nfK G t A k -> nfK D (ren r t) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq2. exact (H _ _ (wcompc w' w)). Qed.

Lemma nfK2_ren G t u A k D r : wren D r G -> nfK2 G t u A k -> nfK2 D (ren r t) (ren r u) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq2. exact (H _ _ (wcompc w' w)). Qed.

(** ** Binders *)

Section BinderWkC.
  Variables (G D : ctx) (r : nat -> nat) (wr : wren D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wren D' r' G -> Pack.
  Variable PG : forall D' r' (w : wren D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wren D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wren D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wren D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)).
  Hypothesis Hb : forall D' r' (w' : wren D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0).

  Lemma to_origC D' r' (w' : wren D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcompc w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEqC_wk B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEqC G A k PF PG B mk -> binderEqC D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply ren_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_ren; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq2. apply H1.
    - intros D' r' w' a h. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq2. apply H2.
  Qed.

  Lemma exWitC_wk a u : exWit G PF PG a u -> exWit D PF' PG' (ren r a) (ren r u).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcompc w' wr)) as [h0 Hs]. rewrite !ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma exWitEqC_wk a u b v : exWitEq G PF PG a u b v -> exWitEq D PF' PG' (ren r a) (ren r u) (ren r b) (ren r v).
  Proof.
    intros H D' r' w'. destruct (H D' _ (wcompc w' wr)) as [h0 [h0' (Ht & Hu & Hs)]]. rewrite !ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (ren (fun n => r' (r n)) a)) by (apply (Ha D' r' w'); exact h0).
    assert (h' : pTm (PF' D' r' w') (ren (fun n => r' (r n)) b)) by (apply (Ha D' r' w'); exact h0').
    exists h, h'. split; [apply (Hb D' r' w' _ h h0); exact Ht|].
    split; [apply (Hb D' r' w' _ h' h0'); exact Hu | apply (Hb D' r' w' _ h h0); exact Hs].
  Qed.

  Lemma exTmC_wk (hp : haspred G Pc) kA kB p : exTmC G A k PF PG kA kB p -> exTmC D (ren r A) k PF' PG' kA kB (ren r p).
  Proof.
    unfold exTmC. intros [Ht (v & Hv & Hc)]. split; [eapply ren_typ; eassumption|].
    exists (ren r v). split; [eapply redTmC_ren; eassumption|].
    destruct Hc as [(a & u & -> & W)|[Hn Hnf]].
    - left. exists (ren r a), (ren r u). split; [reflexivity | apply exWitC_wk; exact W].
    - right. split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ hp wr Hnf)].
  Qed.

  Lemma exTmEqC_wk (hp : haspred G Pc) kA kB p q : exTmEqC G A k PF PG kA kB p q ->
    exTmEqC D (ren r A) k PF' PG' kA kB (ren r p) (ren r q).
  Proof.
    unfold exTmEqC. intros (Hp & Hq & He & vp & vq & Hvp & Hvq & Hc).
    split; [eapply ren_typ; eassumption|]. split; [eapply ren_typ; eassumption|].
    split; [eapply ren_tmeq; eassumption|]. exists (ren r vp), (ren r vq).
    split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
    destruct Hc as [(a & u & b & v & -> & -> & W)|(Hn1 & Hn2 & Hnf)].
    - left. exists (ren r a), (ren r u), (ren r b), (ren r v).
      split; [reflexivity|]. split; [reflexivity|]. apply exWitEqC_wk; exact W.
    - right. split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
      exact (neNfC2_ren _ _ _ _ _ _ _ hp wr Hnf).
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmC_wk irr f : funTmC G A k PF PG elim Cod kC irr f ->
    funTmC D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f).
  Proof.
    intros [Ht [H1 H2]]. split; [eapply ren_typ; eassumption|]. split.
    - intros D' r' w' a h Ho. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq2. apply H1. apply elimOk_wk2; exact Ho.
    - intros D' r' w' a b h hb Hab Ho Ho2. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq2.
      apply H2; [apply to_origC; assumption | | apply elimOk_wk2; exact Ho | apply elimOk2_wk2; exact Ho2].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (Ha D' r' w'); assumption].
  Qed.

  Lemma funTmEqC_wk irr f g : funTmEqC G A k PF PG elim Cod kC irr f g ->
    funTmEqC D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f) (ren r g).
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTmC_wk; assumption|]. split; [apply funTmC_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros D' r' w' a h Ho. pose proof (to_origC D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq2. apply Hr. apply elimOk_wk2; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOkC_wk D' r' (w' : wren D' r' D) :
    projOkC D (ren r A) k PF' (ren (upr r) Cod) kC kA (ren r Dom) D' r' w' ->
    projOkC G A k PF Cod kC kA Dom D' (fun n => r' (r n)) (wcompc w' wr).
  Proof.
    unfold projOkC. rewrite !ren_comp_eq2. intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    - exact H1.
    - exact H2.
    - intros p Hp Hf. rewrite <- codT_wk2. apply H3; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
    - intros p q Hp Hf. rewrite <- codT_wk2. apply H4; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
  Qed.

  Lemma sigTmC_wk p : sigTmC G A k PF PG Cod kC kA Dom p ->
    sigTmC D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p).
  Proof.
    intros [Ht Hc]. split; [eapply ren_typ; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcompc w' wr) (projOkC_wk _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEqC_wk p q : sigTmEqC G A k PF PG Cod kC kA Dom p q ->
    sigTmEqC D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTmC_wk; assumption|]. split; [apply sigTmC_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros D' r' w' Ho. destruct (Hr D' _ (wcompc w' wr) (projOkC_wk _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq2. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_origC D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWkC.



(** ** The theorem *)

Ltac wk_tyC wr := first [ eapply ren_isty; [eassumption | exact wr]
                        | eapply ren_typ; [eassumption | exact wr]
                        | eapply ren_tyeq; [eassumption | exact wr]
                        | eapply ren_tmeq; [eassumption | exact wr]
                        | eapply ren_typ; [eassumption | exact (wren_restr Pe _ _ _ wr)]
                        | eapply ren_isty; [eassumption | exact (wren_restr Pe _ _ _ wr)]
                        | eapply ren_tyeq; [eassumption | exact (wren_restr Pe _ _ _ wr)]
                        | eapply ren_tmeq; [eassumption | exact (wren_restr Pe _ _ _ wr)] ].

Ltac wk_basicC wr :=
  first [ exact (wren_wf _ _ _ wr) | eapply wren_hpc; [exact wr | eassumption] | assumption
        | match goal with H : redTy _ _ ?W _ |- redTy _ _ _ _ =>
            let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end ].

Ltac redTy_wkC wr :=
  match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
    let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.

Ltac binder_wk_fieldsC wr XF XG XE :=
      first [ exact (wren_wf _ _ _ wr) | eapply wren_hpc; eassumption | assumption
      | match goal with H : redTy _ _ _ _ |- redTy _ _ _ _ =>
          let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end
      | eapply ren_isty; [eassumption | exact wr]
      | eapply renc_isty; [eassumption | apply wrenc_ext; [exact (wren_wrenc _ _ _ wr) | eapply ren_isty; [eassumption | exact wr] |
                                                           apply tyeq_refl; eapply ren_isty; [eassumption | exact wr]]]
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        intros D' r' w'; rewrite ren_comp_eq2; exact (XF D' _ (wcompc w' wr))
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let hh := fresh "hh" in
        intros D' r' w' a hh; rewrite ren_up_comp_eq2; exact (XG D' _ (wcompc w' wr) a hh)
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        let hab := fresh "hab" in
        intros D' r' w' a b ha hb hab; cbn; rewrite ren_up_comp_eq2; apply XE; assumption
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        intros D' r' w' a b ha hb; cbn; rewrite ren_up_comp_eq2; apply XE; assumption ].

Section Wk.
  Theorem LRC_wk : LRCwkProp (LRC).
  Proof.
    intros G A k P H; induction H; intros D0 r0 wr.
    (* prop *)
    - exists (propPack D0 (ren r0 A) kP). split.
      + apply LRCprop; [exact (wren_wf _ _ _ wr) | eapply wren_hpc; eassumption | wk_tyC wr].
      + pw2; wk_tyC wr.
    (* universe *)
    - exists (uPackC D0 (ren r0 A) k k'). split.
      + apply LRCU; wk_basicC wr.
      + pw2; try wk_tyC wr; try wk_basicC wr.
        all: first [ eapply nfK2_ren; eassumption | eapply nfK_ren; eassumption ].
    (* neutral *)
    - exists (nePackC D0 (ren r0 A) k (ren r0 N)). split.
      + apply LRCne; try wk_basicC wr. apply ren_neutral; assumption.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). split; [redTy_wkC wr|].
          split; [apply ren_neutral; assumption | wk_tyC wr].
        * exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
          split; [apply ren_neutral; assumption|].
          match goal with Hnf : neNfC _ _ _ _ |- _ => exact (neNfC_ren _ _ _ _ _ _ h wr Hnf) end.
        * exists (ren r0 x), (ren r0 x0). split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
          split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
          match goal with Hnf : neNfC2 _ _ _ _ _ |- _ => exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf) end.
    (* unit *)
    - exists (unitPackC D0 (ren r0 A) k). split.
      + apply LRCunit; wk_basicC wr.
      + pw2; try wk_tyC wr; try wk_basicC wr.
    (* pi *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                    (funTmC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                    (funTmEqC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)).
      split.
      + apply (LRCpi _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTmC_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEqC_wk; [exact Ha | exact Hb | eassumption].
    (* fall *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tfall kA kB))
                    (funTmC D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)
                    (funTmEqC D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB True)).
      split.
      + apply (LRCfall _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTmC_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEqC_wk; [exact Ha | exact Hb | eassumption].
    (* exists *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (texists kA kB))
                    (exTmC D0 (ren r0 A) k PF' PG' kA kB)
                    (exTmEqC D0 (ren r0 A) k PF' PG' kA kB)).
      split.
      + apply (LRCexists _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply exTmC_wk; [exact Ha | exact Hb | exact h | eassumption].
        * eapply exTmEqC_wk; [exact Ha | exact Hb | exact h | eassumption].
    (* sig *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                    (sigTmC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                    (sigTmEqC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
      split.
      + apply (LRCsig _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply sigTmC_wk; [exact Ha | exact Hb | eassumption].
        * eapply sigTmEqC_wk; [exact Ha | exact Hb | eassumption].
    (* sum *)
    - destruct (IHLRC1 D0 r0 wr) as [P1' [R1 (W1e & W1t & W1q)]].
      destruct (IHLRC2 D0 r0 wr) as [P2' [R2 (W2e & W2t & W2q)]].
      exists (sumPackC D0 (ren r0 A) k P1' k0 P2' (ren r0 A1) (ren r0 A2)). split.
      + apply LRCsum; try wk_basicC wr; assumption.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x), (ren r0 x0). splits2; auto. redTy_wkC wr.
        * match goal with Hc : (exists a, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
          -- right; right; destruct Hn as [Hn Hnf]; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [a1 [-> [-> Ha0]]]] | [[b0 [b1 [-> [-> Hb0]]]] | [Hn1 [Hn2 Hnf]]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; left; exists (ren r0 b0), (ren r0 b1); splits2; auto.
          -- right; right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf).
    (* id *)
    - destruct (IHLRC D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (idPackC D0 (ren r0 A) k PA' kA (ren r0 A0) (ren r0 a) (ren r0 b)). split.
      + apply LRCid; try wk_basicC wr; try wk_tyC wr; auto.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x), (ren r0 x0), (ren r0 x1). splits2; auto; try wk_tyC wr. redTy_wkC wr.
        * match goal with Hc : (exists x, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[x' [-> Hx]] | [Hn Hnf]].
          -- left; exists (ren r0 x'); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists x y, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[x' [y' [-> [-> Hxy]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 x'), (ren r0 y'); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf).
    (* openc *)
    - destruct (IHLRC D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (opencPackC D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRCopenc; try wk_basicC wr; auto.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). splits2; auto. redTy_wkC wr.
        * match goal with H : pTm PA _ |- _ => exact (WAt _ H) end.
        * match goal with H : pTmEq PA _ _ |- _ => exact (WAq _ _ H) end.
    (* opene *)
    - exists (openePackC D0 (ren r0 A) k (ren r0 A0) k0). split.
      + apply LRCopene; try wk_basicC wr; wk_tyC wr.
      + pw2; try wk_tyC wr.
        exists (ren r0 x). splits2; [redTy_wkC wr | wk_tyC wr].
    (* closed *)
    - destruct (IHLRC D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (closedPackC D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRCclosed; try wk_basicC wr; auto.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). splits2; auto. redTy_wkC wr.
        * match goal with Hc : (exists a, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [-> Ha0]] | [Hn Hnf]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf).
    (* flat *)
    - destruct (IHLRC (elock Mflat :: D0) r0 (wren_lock Mflat _ _ _ wr)) as [PA' [RA (WAe & WAt & WAq)]].
      exists (flatPackC D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRCflat; try wk_basicC wr; auto.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). splits2; auto. redTy_wkC wr.
        * match goal with Hc : (exists a, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [-> Ha0]] | [Hn Hnf]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
          destruct Hc0 as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf).
    (* sharp *)
    - destruct (IHLRC D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (sharpPackC D0 (ren r0 A) k PA' k0 (ren r0 A0)). split.
      + apply LRCsharp; try wk_basicC wr; auto.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). splits2; auto. redTy_wkC wr.
        * match goal with H : pTm PA _ |- _ => exact (WAt _ H) end.
        * match goal with H : pTmEq PA _ _ |- _ => exact (WAq _ _ H) end.
    (* conv *)
    - match goal with IH : forall D r, wren D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
      exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
      split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
  Qed.
End Wk.
