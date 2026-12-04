(** * Phase c: the relation is closed under conversion renamings. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NNfE NNfERen
  MLReProps MLReWk CTy CNf CNfDet CNfAux CNfRen CLR CLRProps.

Definition LRCwkProp (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wrenc D r G -> exists P', R D (ren r A) k P' /\ PackWk2 r P P'.

Definition wcompc {G D D' r r'} (w' : wrenc D' r' D) (w : wrenc D r G) : wrenc D' (fun n => r' (r n)) G :=
  wrenc_compc D' D G r' r w' w.

(** ** Normal forms of neutrals *)

Lemma neNfC_ren G n A k D r : haspred G Pc -> wrenc D r G -> neNfC G n A k -> neNfC D (ren r n) (ren r A) k.
Proof.
  intros Hp w (v & T & kn & Hn & Hs & E).
  destruct (nfneC_renc _ _ _ _ _ _ _ Hn Hp w) as (T' & Hn' & ET).
  exists (ren r v), T', kn. split; [exact Hn'|]. split; [exact Hs|].
  eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ E w)].
Qed.

Lemma neNfC2_ren G n m A k D r : haspred G Pc -> wrenc D r G -> neNfC2 G n m A k -> neNfC2 D (ren r n) (ren r m) (ren r A) k.
Proof.
  intros Hp w (v & T & kn & T2 & kn2 & Hn & Hs & E & Hm & Hs2 & E2).
  destruct (nfneC_renc _ _ _ _ _ _ _ Hn Hp w) as (T' & Hn' & ET).
  destruct (nfneC_renc _ _ _ _ _ _ _ Hm Hp w) as (T2' & Hm' & ET2).
  exists (ren r v), T', kn, T2', kn2. split; [exact Hn'|]. split; [exact Hs|]. split.
  { eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) | exact (tyeqk_renc _ _ _ _ _ _ E w)]. }
  split; [exact Hm'|]. split; [exact Hs2|].
  eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) ET2) | exact (tyeqk_renc _ _ _ _ _ _ E2 w)].
Qed.

Lemma nfC_ren_c G t A k v D r : haspred G Pc -> wrenc D r G -> nfC G t A k v -> nfC D (ren r t) (ren r A) k (ren r v).
Proof.
  intros Hp w H. apply (nfC_renc' _ _ _ _ _ _ _ _ H Hp w). apply tyeq_refl.
  exact (renc_isty _ _ _ _ _ (c_typ_isty _ _ _ _ Hp (nfC_typ _ _ _ _ _ H)) w).
Qed.

(** ** Binders *)

Section BinderWkC.
  Variables (G D : ctx) (r : nat -> nat) (wr : wrenc D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wrenc D' r' G -> Pack.
  Variable PG : forall D' r' (w : wrenc D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wrenc D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wrenc D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wrenc D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)).
  Hypothesis Hb : forall D' r' (w' : wrenc D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0).

  Lemma to_origC D' r' (w' : wrenc D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcompc w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEqC_wk B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEqC G A k PF PG B mk -> binderEqC D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply renc_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_renc; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq2. apply H1.
    - intros D' r' w' a h. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq2. apply H2.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmC_wk irr f : funTmC G A k PF PG elim Cod kC irr f ->
    funTmC D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f).
  Proof.
    intros [Ht [H1 H2]]. split; [eapply renc_typ; eassumption|]. split.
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
    split; [eapply renc_tmeq; eassumption|].
    intros D' r' w' a h Ho. pose proof (to_origC D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq2. apply Hr. apply elimOk_wk2; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOkC_wk D' r' (w' : wrenc D' r' D) :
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
    intros [Ht Hc]. split; [eapply renc_typ; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcompc w' wr) (projOkC_wk _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq2.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEqC_wk p q : sigTmEqC G A k PF PG Cod kC kA Dom p q ->
    sigTmEqC D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTmC_wk; assumption|]. split; [apply sigTmC_wk; assumption|].
    split; [eapply renc_tmeq; eassumption|].
    intros D' r' w' Ho. destruct (Hr D' _ (wcompc w' wr) (projOkC_wk _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq2. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_origC D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWkC.

Lemma ghostDomC_wk G F i D r (wr : wrenc D r G) D' r' (w' : wrenc D' r' D) :
  PackEq (ghostDomC D (ren r F) i D' r' w') (ghostDomC G F i D' _ (wcompc w' wr)).
Proof. unfold ghostDomC. rewrite ren_comp_eq2. apply PackEq_refl2. Qed.

(** ** The theorem *)

Ltac wk_tyC wr := first [ eapply renc_isty; [eassumption | exact wr]
                        | eapply renc_typ; [eassumption | exact wr]
                        | eapply renc_tyeq; [eassumption | exact wr]
                        | eapply renc_tmeq; [eassumption | exact wr]
                        | eapply renc_typ; [eassumption | exact (wrenc_restr Pe _ _ _ wr)]
                        | eapply renc_isty; [eassumption | exact (wrenc_restr Pe _ _ _ wr)]
                        | eapply renc_tyeq; [eassumption | exact (wrenc_restr Pe _ _ _ wr)]
                        | eapply renc_tmeq; [eassumption | exact (wrenc_restr Pe _ _ _ wr)] ].

Ltac wk_basicC wr :=
  first [ exact (wrenc_wf _ _ _ wr) | eapply wrenc_hpc; [exact wr | eassumption] | assumption
        | match goal with H : redTy _ _ ?W _ |- redTy _ _ _ _ =>
            let H' := fresh in pose proof (redTy_renc _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end ].

Ltac redTy_wkC wr :=
  match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
    let H' := fresh in pose proof (redTy_renc _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.

Ltac binder_wk_fieldsC wr XF XG XE :=
      first [ exact (wrenc_wf _ _ _ wr) | eapply wrenc_hpc; eassumption | assumption
      | match goal with H : redTy _ _ _ _ |- redTy _ _ _ _ =>
          let H' := fresh in pose proof (redTy_renc _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end
      | eapply renc_isty; [eassumption | exact wr]
      | eapply renc_isty; [eassumption | apply wrenc_ext; [exact wr | eapply renc_isty; [eassumption | exact wr] |
                                                           apply tyeq_refl; eapply renc_isty; [eassumption | exact wr]]]
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        intros D' r' w'; rewrite ren_comp_eq2; exact (XF D' _ (wcompc w' wr))
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let hh := fresh "hh" in
        intros D' r' w' a hh; rewrite ren_up_comp_eq2; exact (XG D' _ (wcompc w' wr) a hh)
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        let hab := fresh "hab" in
        intros D' r' w' a b ha hb hab; cbn; rewrite ren_up_comp_eq2; apply XE; assumption ].

Section Wk.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : LRCwkProp rec.

  Theorem LRC_wk : LRCwkProp (LRC l rec).
  Proof.
    intros G A k P H; induction H; intros D0 r0 wr.
    (* prop *)
    - exists (propPack D0 (ren r0 A) kP). split.
      + apply LRCprop; [exact (wrenc_wf _ _ _ wr) | eapply wrenc_hpc; eassumption | wk_tyC wr].
      + pw2; wk_tyC wr.
    (* universe *)
    - exists (uPackC D0 (ren r0 A) k rec k'). split.
      + apply LRCU; wk_basicC wr.
      + pw2; try wk_tyC wr; try wk_basicC wr.
        all: first
          [ match goal with H1 : nfC _ ?t1 _ _ ?v, H2 : nfC _ ?t2 _ _ ?v
                            |- exists _, nfC _ (ren _ ?t1) _ _ _ /\ nfC _ (ren _ ?t2) _ _ _ =>
              exists (ren r0 v); split; [exact (nfC_ren_c _ _ _ _ _ _ _ h wr H1) | exact (nfC_ren_c _ _ _ _ _ _ _ h wr H2)] end
          | match goal with H1 : nfC _ ?t1 _ _ ?v |- exists _, nfC _ (ren _ ?t1) _ _ _ =>
              exists (ren r0 v); exact (nfC_ren_c _ _ _ _ _ _ _ h wr H1) end
          | match goal with XX : rec _ ?T1 _ ?P0, XY : rec _ ?T2 _ ?P1, He : pEq ?P0 ?T2
                            |- exists _, rec _ (ren _ ?T1) _ _ /\ _ =>
              destruct (Hrec _ _ _ _ XX _ _ wr) as [P0' [X0' [Hw _]]];
              destruct (Hrec _ _ _ _ XY _ _ wr) as [P1' [X1' _]];
              exists P0'; split; [exact X0'|]; split; [exists P1'; exact X1'|]; apply Hw; exact He end
          | match goal with XX : rec _ ?T1 _ _ |- exists _, rec _ (ren _ ?T1) _ _ =>
              destruct (Hrec _ _ _ _ XX _ _ wr) as [P1 [X1 _]]; exists P1; exact X1 end ].
    (* neutral *)
    - exists (nePackC D0 (ren r0 A) k (ren r0 N)). split.
      + apply LRCne; try wk_basicC wr. apply ren_neutral; assumption.
      + pw2; try wk_tyC wr.
        * exists (ren r0 x). split; [redTy_wkC wr|].
          split; [apply ren_neutral; assumption | wk_tyC wr].
        * exists (ren r0 x). split; [eapply redTmC_renc; eassumption|].
          split; [apply ren_neutral; assumption|].
          match goal with Hnf : neNfC _ _ _ _ |- _ => exact (neNfC_ren _ _ _ _ _ _ h wr Hnf) end.
        * exists (ren r0 x), (ren r0 x0). split; [eapply redTmC_renc; eassumption|]. split; [eapply redTmC_renc; eassumption|].
          split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
          match goal with Hnf : neNfC2 _ _ _ _ _ |- _ => exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf) end.
    (* unit *)
    - exists (unitPackC D0 (ren r0 A) k). split.
      + apply LRCunit; wk_basicC wr.
      + pw2; try wk_tyC wr; try wk_basicC wr.
    (* pi *)
    - pose (PF' := fun D' r' (w' : wrenc D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wrenc D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wrenc D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wrenc D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                    (funTmC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                    (funTmEqC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)).
      split.
      + apply (LRCpi _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTmC_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEqC_wk; [exact Ha | exact Hb | eassumption].
    (* fall *)
    - pose (Ha := fun D' r' (w' : wrenc D' r' D0) => ghostDomC_wk G F i D0 r0 wr D' r' w').
      pose (cast := fun D' r' (w' : wrenc D' r' D0) a (hh : pTm (ghostDomC D0 (ren r0 F) i D' r' w') a) =>
                      proj1 (proj1 (proj2 (Ha D' r' w')) a) hh).
      pose (PG' := fun D' r' (w' : wrenc D' r' D0) a (hh : pTm (ghostDomC D0 (ren r0 F) i D' r' w') a) =>
                     PG D' _ (wcompc w' wr) a (cast D' r' w' a hh)).
      assert (Hb : forall D' r' (w' : wrenc D' r' D0) a hh h0,
                 PackEq (PG' D' r' w' a hh) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l0).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k (ghostDomC D0 (ren r0 F) i) PG' B (tfall i kB))
                    (funTmC D0 (ren r0 A) k (ghostDomC D0 (ren r0 F) i) PG' (tinst kB) (ren (upr r0) Gc) kB True)
                    (funTmEqC D0 (ren r0 A) k (ghostDomC D0 (ren r0 F) i) PG' (tinst kB) (ren (upr r0) Gc) kB True)).
      split.
      + apply (LRCfall _ _ _ _ _ i kB (ren r0 F) (ren (upr r0) Gc) PG'); try (binder_wk_fieldsC wr l0 l0 p).
        * intros D' r' w' a hh. rewrite ren_up_comp_eq2. exact (l0 D' _ (wcompc w' wr) a _).
        * intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq2. apply p. apply (Ha D' r' w'). exact hb.
      + split; [|split]; intros; cbn in *.
        * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTmC_wk; [exact Ha | exact Hb | eassumption].
        * eapply funTmEqC_wk; [exact Ha | exact Hb | eassumption].
    (* sig *)
    - pose (PF' := fun D' r' (w' : wrenc D' r' D0) => PF D' _ (wcompc w' wr)).
      pose (PG' := fun D' r' (w' : wrenc D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcompc w' wr) a h).
      assert (Ha : forall D' r' (w' : wrenc D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcompc w' wr)))
        by (intros; apply PackEq_refl2).
      assert (Hb : forall D' r' (w' : wrenc D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcompc w' wr) a h0))
        by (intros; eapply LRC_irrel; apply l1).
      exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                    (sigTmC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                    (sigTmEqC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
      split.
      + apply (LRCsig _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fieldsC wr l0 l1 p.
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
          exists (ren r0 x). split; [eapply redTmC_renc; eassumption|].
          destruct Hc0 as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
          -- right; right; destruct Hn as [Hn Hnf]; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_renc; eassumption|]. split; [eapply redTmC_renc; eassumption|].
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
          exists (ren r0 x). split; [eapply redTmC_renc; eassumption|].
          destruct Hc0 as [[x' [-> Hx]] | [Hn Hnf]].
          -- left; exists (ren r0 x'); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists x y, _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_renc; eassumption|]. split; [eapply redTmC_renc; eassumption|].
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
          exists (ren r0 x). split; [eapply redTmC_renc; eassumption|].
          destruct Hc0 as [[a0 [-> Ha0]] | [Hn Hnf]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ h wr Hnf)].
        * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
          exists (ren r0 x), (ren r0 x0).
          split; [eapply redTmC_renc; eassumption|]. split; [eapply redTmC_renc; eassumption|].
          destruct Hc0 as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 [Hn2 Hnf]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits2; auto.
          -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
             exact (neNfC2_ren _ _ _ _ _ _ _ h wr Hnf).
    (* ext *)
    - pose (PF' := fun D' r' (w' : wrenc D' r' D0) => PF D' _ (wcompc w' wr)).
      exists (extPackC D0 (ren r0 A) k PF' k0 (ren r0 A0) (ren r0 b)). split.
      + apply LRCext; try wk_basicC wr; try wk_tyC wr.
        intros D' r' w'. rewrite ren_comp_eq2. exact (X D' _ (wcompc w' wr)).
      + unfold PackWk2; split; [|split]; intros; cbn in *; destr2.
        * split; [wk_tyC wr|]. exists (ren r0 x), (ren r0 x0). split; [redTy_wkC wr|]. split; [|wk_tyC wr].
          intros D' r' w'. subst PF'. cbn. rewrite ren_comp_eq2. auto.
        * split; [wk_tyC wr|]. intros D' r' w' b1 b2 E1 E2. subst PF'. cbn.
          rewrite ren_comp_eq2. rewrite !ren_comp_eq2 in E1, E2. apply H1; assumption.
        * split; [wk_tyC wr|]. split; [wk_tyC wr|]. split; [wk_tyC wr|].
          intros D' r' w' b1 b2 E1 E2. subst PF'. cbn.
          rewrite !ren_comp_eq2. rewrite !ren_comp_eq2 in E1, E2. apply H3; assumption.
    (* conv *)
    - match goal with IH : forall D r, wrenc D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
      exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
      split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
  Qed.
End Wk.

Theorem LRCl_wk l : LRCwkProp (LRCl l).
Proof.
  induction l; cbn.
  - apply LRC_wk. intros G A k P [].
  - apply LRC_wk. exact IHl.
Qed.
