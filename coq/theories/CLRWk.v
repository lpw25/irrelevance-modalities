(** * Layer C: the relation is closed under weakening. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps NLReWk
  CTy CNf CNfDet CNfAux CNfRen CLR CLRProps.

Definition LRCwkProp (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wren D r G -> exists P', R D (ren r A) k P' /\ PackWk r P P'.

Lemma redTmC_ren G t u A k D r : redTmC G t u A k -> wren D r G -> redTmC D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (R & H1 & H2 & E) w. split; [apply ren_reds; exact R|].
  split; [|split]; [eapply ren_typ | eapply ren_typ | eapply ren_tmeq]; eassumption.
Qed.

(** ** Normal-form data at every weakening *)

Lemma neNfC_ren G n A k D r : wren D r G -> neNfC G n A k -> neNfC D (ren r n) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

Lemma neNfC2_ren G n m A k D r : wren D r G -> neNfC2 G n m A k -> neNfC2 D (ren r n) (ren r m) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

Lemma nfK_ren G t A k D r : wren D r G -> nfK G t A k -> nfK D (ren r t) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

Lemma nfK2_ren G t u A k D r : wren D r G -> nfK2 G t u A k -> nfK2 D (ren r t) (ren r u) (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

Lemma nfTK_ren G A k D r : wren D r G -> nfTK G A k -> nfTK D (ren r A) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

Lemma nfTK2_ren G A B k D r : wren D r G -> nfTK2 G A B k -> nfTK2 D (ren r A) (ren r B) k.
Proof. intros w H D' r' w'. rewrite !ren_comp_eq. exact (H _ _ (wcomp w' w)). Qed.

(** ** Binders *)

Section BinderWkC.
  Variables (G D : ctx) (r : nat -> nat) (wr : wren D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wren D' r' G -> Pack.
  Variable PG : forall D' r' (w : wren D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wren D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wren D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wren D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)).
  Hypothesis Hb : forall D' r' (w' : wren D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0).

  Lemma to_origC D' r' (w' : wren D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcomp w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEqC_wk B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEqC G A k PF PG B mk -> binderEqC D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply ren_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_ren; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq. apply H1.
    - intros D' r' w' a h. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq. apply H2.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmC_wk f : funTmC G A k PF PG elim Cod kC f ->
    funTmC D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC (ren r f).
  Proof.
    intros [Ht [H1 H2]]. split; [eapply ren_typ; eassumption|]. split.
    - intros D' r' w' a h Ho. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq. apply H1. eapply elimOk_wk; exact Ho.
    - intros D' r' w' a b h hb Hab Ho Ho2. pose proof (to_origC D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq.
      apply H2; [apply to_origC; assumption | apply (Ha D' r' w'); assumption
                | eapply elimOk_wk; exact Ho | eapply elimOk2_wk; exact Ho2].
  Qed.

  Lemma funTmEqC_wk f g : funTmEqC G A k PF PG elim Cod kC f g ->
    funTmEqC D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC (ren r f) (ren r g).
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTmC_wk; assumption|]. split; [apply funTmC_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros D' r' w' a h Ho. pose proof (to_origC D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq. apply Hr. eapply elimOk_wk; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOkC_wk D' r' (w' : wren D' r' D) :
    projOkC D (ren r A) k PF' (ren (upr r) Cod) kC kA (ren r Dom) D' r' w' ->
    projOkC G A k PF Cod kC kA Dom D' (fun n => r' (r n)) (wcomp w' wr).
  Proof.
    unfold projOkC. rewrite !ren_comp_eq. intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    - exact H1.
    - exact H2.
    - intros p Hp Hf. rewrite <- codT_wk. apply H3; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
    - intros p q Hp Hf. rewrite <- codT_wk. apply H4; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
  Qed.

  Lemma sigTmC_wk p : sigTmC G A k PF PG Cod kC kA Dom p ->
    sigTmC D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p).
  Proof.
    intros [Ht Hc]. split; [eapply ren_typ; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcomp w' wr) (projOkC_wk _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEqC_wk p q : sigTmEqC G A k PF PG Cod kC kA Dom p q ->
    sigTmEqC D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTmC_wk; assumption|]. split; [apply sigTmC_wk; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros D' r' w' Ho. destruct (Hr D' _ (wcomp w' wr) (projOkC_wk _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_origC D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWkC.

(** ** Families *)

Lemma famWhnf_ren G I kI k' w D r : haspred G -> wren D r G -> famWhnf G I kI k' w -> famWhnf D (ren r I) kI k' (ren r w).
Proof.
  intros Hp wr (X & T & -> & EX & Cs). exists (ren r X), (ren (upr r) T). split; [reflexivity|].
  split; [exact (ren_tyeq _ _ _ _ _ _ EX wr)|].
  pose proof (renc_tyeq _ _ _ _ _ _ Cs (wrenc_lctx _ _ _ _ _ (wren_wrenc _ _ _ wr) (proj1 (c_tyeq_isty _ _ _ _ Hp EX))))
    as Cs'.
  rewrite <- !wk_ren, <- ren_uprS_ren in Cs'. exact Cs'.
Qed.

(** ** The theorem *)

Ltac redTy_wkC wr :=
  match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
    let H' := fresh in pose proof (redTy_ren _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.

Theorem LRC_wk : LRCwkProp LRC.
Proof.
  intros G A k P H; induction H; intros D0 r0 wr.
  (* prop *)
  - exists (propPack D0 (ren r0 A) kP). split.
    + apply LRCprop; [exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | wk_ty wr].
    + pw; wk_ty wr.
  (* universe *)
  - exists (uPackC D0 (ren r0 A) k k'). split.
    + apply LRCU; wk_basic wr.
    + pw; try wk_ty wr; try wk_basic wr.
      all: first [ eapply nfK2_ren; eassumption | eapply nfK_ren; eassumption
                 | eapply nfTK2_ren; eassumption | eapply nfTK_ren; eassumption ].
  (* neutral *)
  - exists (nePackC D0 (ren r0 A) k (ren r0 N)). split.
    + apply LRCne; try wk_basic wr. apply ren_neutral; assumption.
    + pw; try wk_ty wr.
      * exists (ren r0 x). split; [redTy_wkC wr|].
        split; [apply ren_neutral; assumption | wk_ty wr].
      * exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
        split; [apply ren_neutral; assumption|].
        match goal with Hnf : neNfC _ _ _ _ |- _ => exact (neNfC_ren _ _ _ _ _ _ wr Hnf) end.
      * exists (ren r0 x), (ren r0 x0). split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
        split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
        match goal with Hnf : neNfC2 _ _ _ _ _ |- _ => exact (neNfC2_ren _ _ _ _ _ _ _ wr Hnf) end.
  (* unit *)
  - exists (unitPackC D0 (ren r0 A) k). split.
    + apply LRCunit; wk_basic wr.
    + pw; try wk_ty wr; try wk_basic wr.
  (* pi *)
  - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
    pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
    assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
      by (intros; apply PackEq_refl).
    assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
      by (intros; eapply LRC_irrel; apply l1).
    exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                  (funTmC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB)
                  (funTmEqC D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB)).
    split.
    + apply (LRCpi _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields wr l0 l1 p.
    + split; [|split]; intros; cbn in *.
      * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
      * eapply funTmC_wk; [exact Ha | exact Hb | eassumption].
      * eapply funTmEqC_wk; [exact Ha | exact Hb | eassumption].
  (* sig *)
  - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp w' wr)).
    pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp w' wr) a h).
    assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp w' wr)))
      by (intros; apply PackEq_refl).
    assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp w' wr) a h0))
      by (intros; eapply LRC_irrel; apply l1).
    exists (mkPack (fun B => binderEqC D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                  (sigTmC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                  (sigTmEqC D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
    split.
    + apply (LRCsig _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields wr l0 l1 p.
    + split; [|split]; intros; cbn in *.
      * eapply binderEqC_wk; [exact Ha | exact Hb | reflexivity | eassumption].
      * eapply sigTmC_wk; [exact Ha | exact Hb | eassumption].
      * eapply sigTmEqC_wk; [exact Ha | exact Hb | eassumption].
  (* sum *)
  - destruct (IHLRC1 D0 r0 wr) as [P1' [R1 (W1e & W1t & W1q)]].
    destruct (IHLRC2 D0 r0 wr) as [P2' [R2 (W2e & W2t & W2q)]].
    exists (sumPackC D0 (ren r0 A) k P1' k0 P2' (ren r0 A1) (ren r0 A2)). split.
    + apply LRCsum; try wk_basic wr; assumption.
    + pw; try wk_ty wr.
      * exists (ren r0 x), (ren r0 x0). splits; auto. redTy_wkC wr.
      * match goal with Hc : (exists a, _) \/ _ |- _ => rename Hc into Hc0 end.
        exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
        destruct Hc0 as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
        -- left; exists (ren r0 a0); split; [reflexivity | auto].
        -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
        -- right; right; destruct Hn as [Hn Hnf]; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ wr Hnf)].
      * match goal with Hc : (exists a a', _) \/ _ |- _ => rename Hc into Hc0 end.
        exists (ren r0 x), (ren r0 x0).
        split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
        destruct Hc0 as [[a0 [a1 [-> [-> Ha0]]]] | [[b0 [b1 [-> [-> Hb0]]]] | [Hn1 [Hn2 Hnf]]]].
        -- left; exists (ren r0 a0), (ren r0 a1); splits; auto.
        -- right; left; exists (ren r0 b0), (ren r0 b1); splits; auto.
        -- right; right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
           exact (neNfC2_ren _ _ _ _ _ _ _ wr Hnf).
  (* id *)
  - destruct (IHLRC D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
    exists (idPackC D0 (ren r0 A) k PA' kA (ren r0 A0) (ren r0 a) (ren r0 b)). split.
    + apply LRCid; try wk_basic wr; try wk_ty wr; auto.
    + pw; try wk_ty wr.
      * exists (ren r0 x), (ren r0 x0), (ren r0 x1). splits; auto; try wk_ty wr. redTy_wkC wr.
      * match goal with Hc : (exists x, _) \/ _ |- _ => rename Hc into Hc0 end.
        exists (ren r0 x). split; [eapply redTmC_ren; eassumption|].
        destruct Hc0 as [[x' [-> Hx]] | [Hn Hnf]].
        -- left; exists (ren r0 x'); split; [reflexivity | auto].
        -- right; split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ wr Hnf)].
      * match goal with Hc : (exists x y, _) \/ _ |- _ => rename Hc into Hc0 end.
        exists (ren r0 x), (ren r0 x0).
        split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
        destruct Hc0 as [[x' [y' [-> [-> Hxy]]]] | [Hn1 [Hn2 Hnf]]].
        -- left; exists (ren r0 x'), (ren r0 y'); splits; auto.
        -- right; split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
           exact (neNfC2_ren _ _ _ _ _ _ _ wr Hnf).
  (* param *)
  - pose (PI' := fun D' r' (w' : wren D' r' D0) => PI D' _ (wcomp w' wr)).
    exists (paramPackC D0 (ren r0 A) k (ren r0 I) PI' kI k'). split.
    + apply (LRCparam _ _ _ _ _ (ren r0 I) PI'); try wk_basic wr; try wk_ty wr.
      intros D' r' w'. rewrite ren_comp_eq. exact (X D' _ (wcomp w' wr)).
    + unfold PackWk; split; [|split]; cbn; unfold famTmEqC, famTmC.
      * intros B (He & I0 & Hr & Hp). split; [wk_ty wr|]. exists (ren r0 I0). split; [redTy_wkC wr|].
        intros D' r' w'. rewrite ren_comp_eq. exact (Hp D' _ (wcomp w' wr)).
      * intros F (Ht & (w0 & Rw & Hw) & Ha & Hab & Hirr). split; [wk_ty wr|].
        split; [| split; [| split]].
        -- exists (ren r0 w0). split; [eapply redTmC_ren; eassumption|].
           destruct Hw as [Hw | [Hn Hnf]]; [left; exact (famWhnf_ren _ _ _ _ _ _ _ h wr Hw)|].
           right. split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ wr Hnf)].
        -- intros D' r' w' a ha. rewrite ren_comp_eq. exact (Ha D' _ (wcomp w' wr) a ha).
        -- intros D' r' w' a b hab. rewrite ren_comp_eq. exact (Hab D' _ (wcomp w' wr) a b hab).
        -- intros D' r' w' a b ha hb. rewrite ren_comp_eq. exact (Hirr D' _ (wcomp w' wr) a b ha hb).
      * intros F F' ((Ht1 & (w1 & Rw1 & Hw1) & Ha1 & Hab1 & Hirr1) & (Ht2 & (w2 & Rw2 & Hw2) & Ha2 & Hab2 & Hirr2)
                     & He & (v1 & v2 & Rv1 & Rv2 & Hv) & Hf).
        split; [|split; [|split; [|split]]].
        -- split; [wk_ty wr|]. split; [| split; [| split]].
           ++ exists (ren r0 w1). split; [eapply redTmC_ren; eassumption|].
              destruct Hw1 as [Hw | [Hn Hnf]]; [left; exact (famWhnf_ren _ _ _ _ _ _ _ h wr Hw)|].
              right. split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ wr Hnf)].
           ++ intros D' r' w' a ha. rewrite ren_comp_eq. exact (Ha1 D' _ (wcomp w' wr) a ha).
           ++ intros D' r' w' a b hab. rewrite ren_comp_eq. exact (Hab1 D' _ (wcomp w' wr) a b hab).
           ++ intros D' r' w' a b ha hb. rewrite ren_comp_eq. exact (Hirr1 D' _ (wcomp w' wr) a b ha hb).
        -- split; [wk_ty wr|]. split; [| split; [| split]].
           ++ exists (ren r0 w2). split; [eapply redTmC_ren; eassumption|].
              destruct Hw2 as [Hw | [Hn Hnf]]; [left; exact (famWhnf_ren _ _ _ _ _ _ _ h wr Hw)|].
              right. split; [apply ren_neutral; assumption | exact (neNfC_ren _ _ _ _ _ _ wr Hnf)].
           ++ intros D' r' w' a ha. rewrite ren_comp_eq. exact (Ha2 D' _ (wcomp w' wr) a ha).
           ++ intros D' r' w' a b hab. rewrite ren_comp_eq. exact (Hab2 D' _ (wcomp w' wr) a b hab).
           ++ intros D' r' w' a b ha hb. rewrite ren_comp_eq. exact (Hirr2 D' _ (wcomp w' wr) a b ha hb).
        -- wk_ty wr.
        -- exists (ren r0 v1), (ren r0 v2). split; [eapply redTmC_ren; eassumption|]. split; [eapply redTmC_ren; eassumption|].
           destruct Hv as [[Hw Hw'] | (Hn1 & Hn2 & Hnf)].
           ++ left. split; [exact (famWhnf_ren _ _ _ _ _ _ _ h wr Hw) | exact (famWhnf_ren _ _ _ _ _ _ _ h wr Hw')].
           ++ right. split; [apply ren_neutral; assumption|]. split; [apply ren_neutral; assumption|].
              exact (neNfC2_ren _ _ _ _ _ _ _ wr Hnf).
        -- intros D' r' w' a ha. rewrite !ren_comp_eq. exact (Hf D' _ (wcomp w' wr) a ha).
  (* conv *)
  - match goal with IH : forall D r, wren D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
    exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
    split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
Qed.
