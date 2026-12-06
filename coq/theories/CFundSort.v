(** * Phase c, fundamental lemma: universes, lifting, lowering, cumulativity. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NValid NFund0 NFund1 NFundMain MLReProps MLReWk NNfEAux
  CTy CNf CNfDet CNfAux CNfRen CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid CFund0.

(** ** Sorts of the same class *)

Lemma kleq_notP k k' : kleq k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kleq_samecls k k' : kleq k k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma samecls_sym k k' : samecls k k' -> samecls k' k.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma samecls_trans k k' k'' : samecls k k' -> samecls k' k'' -> samecls k k''.
Proof. destruct k, k', k''; cbn; tauto. Qed.

Lemma kle_trans' a b c : kle a b -> kle b c -> kle a c.
Proof. destruct a, b, c; cbn; intros; try contradiction; try exact I; lia. Qed.

(** ** Typed reductions at two sorts *)

Lemma redTy_kleq G A B k k' : kleq k k' -> redTy G A B k -> redTy G A B k'.
Proof.
  intros L (R & H1 & H2 & E). split; [exact R|].
  split; [|split]; [eapply isty_kleq | eapply isty_kleq | eapply tyeq_kleq]; eassumption.
Qed.

Lemma redTy_lowerk G A W k k' : kleq k k' -> notP k -> haspred G Pc -> isty G A k ->
  redTy G A W k' -> whnf phe W -> redTy G A W k.
Proof.
  intros L Hk Hp HA R Hw. destruct (c_whnf _ _ _ Hp Hk HA) as [W' [R' Hw']].
  assert (W' = W) by exact (redTy_det2 _ _ _ _ _ _ R' Hw' R Hw). subst. exact R'.
Qed.

Lemma redTmC_kleq G t u A k k' : kleq k k' -> redTmC G t u A k -> redTmC G t u A k'.
Proof.
  intros L (R & H1 & H2 & E). split; [exact R|].
  split; [|split]; [eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption.
Qed.

Lemma redTmC_lowerk G t u A k k' : kleq k k' -> isty G A k -> redTmC G t u A k' -> redTmC G t u A k.
Proof.
  intros L HA (R & H1 & H2 & E). split; [exact R|].
  split; [|split]; [eapply typ_lower | eapply typ_lower | eapply tmeq_lower]; eassumption.
Qed.

(** ** Normal forms at two sorts *)

Lemma nfC_kleq G t A k k' v : kleq k k' -> nfC G t A k v -> nfC G t A k' v.
Proof.
  intros L H. revert k' L. destruct H; intros k1 L.
  - destruct k1; cbn in L; try contradiction. apply nfC_irr. assumption.
  - eapply nfC_code; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                     | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_pi; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption
                   | eapply redTy_kleq; eassumption | eassumption].
  - eapply nfC_fall; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption
                     | eapply redTy_kleq; eassumption | eassumption].
  - eapply nfC_sig; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption
                    | eapply redTy_kleq; eassumption | eassumption | eassumption].
  - eapply nfC_unit; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption | eapply redTy_kleq; eassumption].
  - eapply nfC_inl; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                    | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_inr; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                    | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_refl; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                     | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_cbox; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                     | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_openc; [eapply kleq_notP; eassumption | eassumption | eapply typ_kleq; eassumption
                      | eapply redTy_kleq; eassumption | eassumption].
  - eapply nfC_opene; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption
                      | eapply redTy_kleq; eassumption | eassumption].
  - eapply nfC_fint; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                     | eapply redTmC_kleq; eassumption | eassumption].
  - eapply nfC_sharp; [eapply kleq_notP; eassumption | eapply typ_kleq; eassumption
                      | eapply redTy_kleq; eassumption | eassumption].
  - eapply nfC_pack; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption
                     | eapply redTmC_kleq; eassumption | eassumption | eassumption].
  - eapply nfC_ne; [eapply kleq_notP; eassumption | eapply redTy_kleq; eassumption | eassumption
                   | eapply redTmC_kleq; eassumption | eassumption | eassumption
                   | eapply samecls_trans; [eassumption | apply kleq_samecls; exact L] | eassumption].
Qed.

Ltac lowW := eapply redTy_lowerk; [eassumption | eassumption | eassumption | eassumption | eassumption | ].

Lemma nfC_lowerk G t A k k' v : kleq k k' -> notP k -> haspred G Pc -> isty G A k ->
  nfC G t A k' v -> nfC G t A k v.
Proof.
  intros L Hk Hp HA H. revert k L Hk HA. destruct H; intros k1 L Hk1 HA.
  - destruct k1; cbn in L, Hk1; contradiction.
  - eapply nfC_code; [exact Hk1 | lowW; whnf_ofC (tsort k') | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_pi; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC (tpi kA kB F B) | eassumption].
  - eapply nfC_fall; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC (tfall kA kB F B) | eassumption].
  - eapply nfC_sig; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC (tsig kA kB F B)
                    | eassumption | eassumption].
  - eapply nfC_unit; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC tunitT].
  - eapply nfC_inl; [exact Hk1 | lowW; whnf_ofC (tsum k0 A1 A2) | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_inr; [exact Hk1 | lowW; whnf_ofC (tsum k0 A1 A2) | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_refl; [exact Hk1 | lowW; whnf_ofC (tid kA A0 a b) | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_cbox; [exact Hk1 | lowW; whnf_ofC (tclosed Pe k0 A0) | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_openc; [exact Hk1 | eassumption | eapply typ_lower; eassumption
                      | lowW; whnf_ofC (topen Pc k0 A0) | eassumption].
  - eapply nfC_opene; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC (topen Pe k0 A0) | eassumption].
  - eapply nfC_fint; [exact Hk1 | lowW; whnf_ofC (tflat k0 A0) | eapply redTmC_lowerk; eassumption | eassumption].
  - eapply nfC_sharp; [exact Hk1 | eapply typ_lower; eassumption | lowW; whnf_ofC (tsharp k0 A0) | eassumption].
  - eapply nfC_pack; [exact Hk1 | lowW; whnf_ofC (texists kA k0 F B) | eapply redTmC_lowerk; eassumption | eassumption
                     | eassumption].
  - eapply nfC_ne; [exact Hk1 | lowW; apply neDataC_whnf; assumption | eassumption
                   | eapply redTmC_lowerk; eassumption | eassumption | eassumption
                   | eapply samecls_trans; [eassumption | apply samecls_sym, kleq_samecls; exact L] | eassumption].
Qed.

(** Codes in a bigger universe. *)
Lemma nfcC_up G w k1 k2 v : nfcC G w k1 v -> kle k1 k2 -> nfcC G w k2 v.
Proof.
  intros H L. destruct H.
  - apply nfcC_sort.
  - eapply nfcC_pi; [eapply kle_trans'; eassumption | eassumption | eassumption].
  - eapply nfcC_fall; [eapply kle_trans'; eassumption | eassumption | eassumption].
  - eapply nfcC_exists; [eapply kle_trans'; eassumption | eassumption | eassumption].
  - eapply nfcC_sig; [eapply kle_trans'; eassumption | eassumption | eassumption].
  - eapply nfcC_sum; [eassumption | eapply kle_trans'; eassumption | eassumption | eassumption].
  - eapply nfcC_id; [eapply kle_trans'; eassumption | eassumption | eassumption | eassumption].
  - eapply nfcC_openc; [eapply kle_trans'; eassumption | eassumption].
  - eapply nfcC_opene; [eapply kle_trans'; eassumption | eassumption].
  - eapply nfcC_closed; [eapply kle_trans'; eassumption | eassumption].
  - eapply nfcC_flat; [eapply kle_trans'; eassumption | eassumption].
  - eapply nfcC_sharp; [eapply kle_trans'; eassumption | eassumption].
  - apply nfcC_unit.
  - apply nfcC_empty.
  - apply nfcC_unitT.
  - apply (nfcC_ne G n k2 v T kn k0); try assumption. eapply kle_trans'; eassumption.
Qed.

(** ** Changing the sort of a type within its class *)

Definition KC (G : ctx) (A : tm) (k k' : kind) : Prop :=
  notP k /\ notP k' /\ samecls k k' /\ haspred G Pc /\ wf G /\
  (forall W, whnf phe W -> (redTy G A W k <-> redTy G A W k')) /\
  (forall D r, wren D r G ->
     (forall t, typ D t (ren r A) k <-> typ D t (ren r A) k') /\
     (forall t u, tmeq D t u (ren r A) k <-> tmeq D t u (ren r A) k') /\
     (forall t v, nfC D t (ren r A) k v <-> nfC D t (ren r A) k' v)).

Lemma KC_sym G A k k' : KC G A k k' -> KC G A k' k.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7). split; [exact H2|]. split; [exact H1|].
  split; [apply samecls_sym; exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [intros W Hw; symmetry; apply H6; exact Hw|].
  intros D r w. destruct (H7 D r w) as (I1 & I2 & I3).
  split; [intros; symmetry; apply I1|]. split; intros; symmetry; [apply I2 | apply I3].
Qed.

Lemma KC_of G A k k' : kleq k k' -> notP k -> wf G -> haspred G Pc -> isty G A k -> KC G A k k'.
Proof.
  intros L Hk Hw Hp HA. split; [exact Hk|]. split; [exact (kleq_notP _ _ L Hk)|].
  split; [exact (kleq_samecls _ _ L)|]. split; [exact Hp|]. split; [exact Hw|].
  split.
  - intros W HW. split; [apply redTy_kleq; exact L|]. intros R. eapply redTy_lowerk; eassumption.
  - intros D r w. pose proof (ren_isty _ _ _ _ _ HA w) as HA'. pose proof (wren_hpc _ _ _ _ w Hp) as Hp'.
    split; [|split]; intros; split; intros.
    + eapply typ_kleq; eassumption.
    + eapply typ_lower; eassumption.
    + eapply tmeq_kleq; eassumption.
    + eapply tmeq_lower; eassumption.
    + eapply nfC_kleq; eassumption.
    + eapply nfC_lowerk; eassumption.
Qed.

Section KCProps.
  Variables (G : ctx) (A : tm) (k k' : kind) (K : KC G A k k').

  Let Kw : forall D r, wren D r G ->
     (forall t, typ D t (ren r A) k <-> typ D t (ren r A) k') /\
     (forall t u, tmeq D t u (ren r A) k <-> tmeq D t u (ren r A) k') /\
     (forall t v, nfC D t (ren r A) k v <-> nfC D t (ren r A) k' v)
    := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 K))))).

  Lemma KC_typ t : typ G t A k <-> typ G t A k'.
  Proof.
    pose proof K as K0; destruct K0 as (_ & _ & _ & _ & Hw & _). destruct (Kw _ _ (wren_id _ Hw)) as (I & _).
    rewrite ren_id in I. apply I.
  Qed.

  Lemma KC_tmeq t u : tmeq G t u A k <-> tmeq G t u A k'.
  Proof.
    pose proof K as K0; destruct K0 as (_ & _ & _ & _ & Hw & _). destruct (Kw _ _ (wren_id _ Hw)) as (_ & I & _).
    rewrite ren_id in I. apply I.
  Qed.

  Lemma KC_redTmC t u : redTmC G t u A k <-> redTmC G t u A k'.
  Proof. unfold redTmC. rewrite !KC_typ, KC_tmeq. reflexivity. Qed.

  Lemma KC_redTy W : whnf phe W -> (redTy G A W k <-> redTy G A W k').
  Proof. pose proof K as K0; destruct K0 as (_ & _ & _ & _ & _ & H & _). apply H. Qed.

  Lemma KC_nfK t : nfK G t A k <-> nfK G t A k'.
  Proof.
    unfold nfK. split; intros H D r w; destruct (H D r w) as [v Hv]; exists v;
      destruct (Kw D r w) as (_ & _ & I); apply I; exact Hv.
  Qed.

  Lemma KC_nfK2 t u : nfK2 G t u A k <-> nfK2 G t u A k'.
  Proof.
    unfold nfK2. split; intros H D r w; destruct (H D r w) as [v [Hv Hv']]; exists v;
      destruct (Kw D r w) as (_ & _ & I); split; apply I; assumption.
  Qed.

  Lemma KC_neNfC n : neNfC G n A k <-> neNfC G n A k'.
  Proof.
    pose proof K as K0; destruct K0 as (_ & _ & Hs & _). pose proof (samecls_sym _ _ Hs) as Hs'.
    unfold neNfC, neNfC0. split; intros H D r w; destruct (H D r w) as (v & T & kn & H1 & H2 & H3);
      exists v, T, kn; (split; [exact H1|]); (split; [|exact H3]); first [exact (samecls_trans _ _ _ H2 Hs) | exact (samecls_trans _ _ _ H2 Hs')].
  Qed.

  Lemma KC_neNfC2 n m : neNfC2 G n m A k <-> neNfC2 G n m A k'.
  Proof.
    pose proof K as K0; destruct K0 as (_ & _ & Hs & _). pose proof (samecls_sym _ _ Hs) as Hs'.
    unfold neNfC2, neNfC20. split; intros H D r w;
      destruct (H D r w) as (v & T & kn & T' & kn' & H1 & H2 & H3 & H4 & H5 & H6);
      exists v, T, kn, T', kn'; repeat split; try assumption;
      first [exact (samecls_trans _ _ _ H2 Hs) | exact (samecls_trans _ _ _ H2 Hs') | exact (samecls_trans _ _ _ H5 Hs) | exact (samecls_trans _ _ _ H5 Hs')].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma KC_elimOk D r a : wren D r G -> (elimOk A k elim Cod kC D r a <-> elimOk A k' elim Cod kC D r a).
  Proof.
    intros w. destruct (Kw D r w) as (I1 & I2 & _). unfold elimOk.
    split; intros [H1 H2]; split; intros; [apply H1, I1 | apply H2, I2 | apply H1, I1 | apply H2, I2]; assumption.
  Qed.

  Lemma KC_elimOk2 D r a b : wren D r G -> (elimOk2 A k elim Cod kC D r a b <-> elimOk2 A k' elim Cod kC D r a b).
  Proof.
    intros w. destruct (Kw D r w) as (I1 & _). unfold elimOk2.
    split; intros H f Hf; apply H, I1; exact Hf.
  Qed.

  Variables (PF : forall D r, wren D r G -> Pack) (PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack).

  Lemma KC_funTmC irr f : funTmC G A k PF PG elim Cod kC irr f <-> funTmC G A k' PF PG elim Cod kC irr f.
  Proof.
    unfold funTmC. rewrite KC_typ. split; intros [Ht [H1 H2]]; (split; [exact Ht|]); split.
    - intros D r w a h Ho. apply H1. apply (KC_elimOk D r a w). exact Ho.
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption.
      + apply (KC_elimOk D r a w). exact Ho.
      + apply (KC_elimOk2 D r a b w). exact Ho2.
    - intros D r w a h Ho. apply H1. apply (KC_elimOk D r a w). exact Ho.
    - intros D r w a b h hb Hab Ho Ho2. apply H2; try assumption.
      + apply (KC_elimOk D r a w). exact Ho.
      + apply (KC_elimOk2 D r a b w). exact Ho2.
  Qed.

  Lemma KC_funTmEqC irr f g : funTmEqC G A k PF PG elim Cod kC irr f g <-> funTmEqC G A k' PF PG elim Cod kC irr f g.
  Proof.
    unfold funTmEqC. rewrite !KC_funTmC, KC_tmeq. split; intros (H1 & H2 & H3 & H4);
      (split; [exact H1|]); (split; [exact H2|]); (split; [exact H3|]);
      intros D r w a h Ho; apply H4; apply (KC_elimOk D r a w); exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma KC_projOkC D r w : projOkC G A k PF Cod kC kA Dom D r w <-> projOkC G A k' PF Cod kC kA Dom D r w.
  Proof.
    destruct (Kw D r w) as (I1 & I2 & _). unfold projOkC.
    split; intros (H1 & H2 & H3 & H4); repeat split; intros;
      first [ apply H1; apply I1; assumption | apply H2; apply I2; assumption
            | apply H3; [apply I1; assumption | assumption] | apply H4; [apply I2; assumption | assumption] ].
  Qed.

  Lemma KC_sigTmC p : sigTmC G A k PF PG Cod kC kA Dom p <-> sigTmC G A k' PF PG Cod kC kA Dom p.
  Proof.
    unfold sigTmC. rewrite KC_typ. split; intros [Ht H]; (split; [exact Ht|]); intros D r w Ho;
      apply H; apply (KC_projOkC D r w); exact Ho.
  Qed.

  Lemma KC_sigTmEqC p q : sigTmEqC G A k PF PG Cod kC kA Dom p q <-> sigTmEqC G A k' PF PG Cod kC kA Dom p q.
  Proof.
    unfold sigTmEqC. rewrite !KC_sigTmC, KC_tmeq. split; intros (H1 & H2 & H3 & H4);
      (split; [exact H1|]); (split; [exact H2|]); (split; [exact H3|]);
      intros D r w Ho; apply H4; apply (KC_projOkC D r w); exact Ho.
  Qed.

  Lemma KC_exTmC ka kb p : exTmC G A k PF PG ka kb p <-> exTmC G A k' PF PG ka kb p.
  Proof.
    unfold exTmC. rewrite KC_typ. setoid_rewrite KC_redTmC. setoid_rewrite KC_neNfC. reflexivity.
  Qed.

  Lemma KC_exTmEqC ka kb p q : exTmEqC G A k PF PG ka kb p q <-> exTmEqC G A k' PF PG ka kb p q.
  Proof.
    unfold exTmEqC. rewrite !KC_typ, KC_tmeq. setoid_rewrite KC_redTmC. setoid_rewrite KC_neNfC2. reflexivity.
  Qed.
End KCProps.

(** ** Packs at two sorts of a class have the same elements *)

Definition PIff (P Q : Pack) : Prop :=
  (forall t, pTm P t <-> pTm Q t) /\ (forall t u, pTmEq P t u <-> pTmEq Q t u).

Lemma PIff_PE P Q : PackEq P Q -> PIff P Q.
Proof. intros (_ & H1 & H2). split; assumption. Qed.

Lemma PIff_trans P Q R : PIff P Q -> PIff Q R -> PIff P R.
Proof.
  intros [H1 H2] [H3 H4]. split; intros.
  - rewrite H1. apply H3.
  - rewrite H2. apply H4.
Qed.

Lemma inv_neC G A k P N : LRC G A k P -> notP k -> redTy G A N k -> neutral phe N -> PackEq P (nePackC G A k N).
Proof.
  intros X Hk R Hn. destruct (LRC_LRC0 _ _ _ _ X) as [P0 [X0 E0]].
  inversion X0; subst; killC; try (same_whnfC; subst; killC). apply PackEq_sym2. exact E0.
Qed.

Section PIffBinder.
  Variables (G : ctx) (A : tm) (k k' : kind) (K : KC G A k k').
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').

  Let HF' : forall D r w, PackEq (PF' D r w) (PF D r w) := fun D r w => PackEq_sym2 _ _ (HF D r w).
  Let HG' : forall D r w a h h', PackEq (PG' D r w a h) (PG D r w a h') :=
    fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h).

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind) (irr : Prop) (B1 B2 : tm -> Prop).

  Lemma PIff_fun :
    PIff (mkPack B1 (funTmC G A k PF PG elim Cod kC irr) (funTmEqC G A k PF PG elim Cod kC irr))
         (mkPack B2 (funTmC G A k' PF' PG' elim Cod kC irr) (funTmEqC G A k' PF' PG' elim Cod kC irr)).
  Proof.
    split; cbn; intros.
    - rewrite (KC_funTmC _ _ _ _ K). split; intros H.
      + exact (funTmC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ _ _ H).
      + exact (funTmC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ _ _ H).
    - rewrite (KC_funTmEqC _ _ _ _ K). split; intros H.
      + exact (funTmEqC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ _ _ _ H).
      + exact (funTmEqC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ _ _ _ H).
  Qed.

  Lemma PIff_ex ka kb :
    PIff (mkPack B1 (exTmC G A k PF PG ka kb) (exTmEqC G A k PF PG ka kb))
         (mkPack B2 (exTmC G A k' PF' PG' ka kb) (exTmEqC G A k' PF' PG' ka kb)).
  Proof.
    split; cbn; intros.
    - rewrite (KC_exTmC _ _ _ _ K). split; intros H.
      + exact (exTmC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ H).
      + exact (exTmC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ H).
    - rewrite (KC_exTmEqC _ _ _ _ K). split; intros H.
      + exact (exTmEqC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ _ H).
      + exact (exTmEqC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ _ H).
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma PIff_sig :
    PIff (mkPack B1 (sigTmC G A k PF PG Cod kC kA Dom) (sigTmEqC G A k PF PG Cod kC kA Dom))
         (mkPack B2 (sigTmC G A k' PF' PG' Cod kC kA Dom) (sigTmEqC G A k' PF' PG' Cod kC kA Dom)).
  Proof.
    split; cbn; intros.
    - rewrite (KC_sigTmC _ _ _ _ K). split; intros H.
      + exact (sigTmC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ _ _ H).
      + exact (sigTmC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ _ _ H).
    - rewrite (KC_sigTmEqC _ _ _ _ K). split; intros H.
      + exact (sigTmEqC_resp _ _ _ PF PF' PG PG' HF HG _ _ _ _ _ _ H).
      + exact (sigTmEqC_resp _ _ _ PF' PF PG' PG HF' HG' _ _ _ _ _ _ H).
  Qed.
End PIffBinder.

Ltac comp_k K :=
  repeat match goal with
         | E : PackEq _ _ |- _ => let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
                                destruct E as (E1 & E2 & E3)
         end;
  unfold PIff; cbn; split; [intros ?t | intros ?t ?u];
  repeat first
    [ setoid_rewrite (KC_typ _ _ _ _ K) | setoid_rewrite (KC_tmeq _ _ _ _ K)
    | setoid_rewrite (KC_redTmC _ _ _ _ K) | setoid_rewrite (KC_nfK _ _ _ _ K)
    | setoid_rewrite (KC_nfK2 _ _ _ _ K) | setoid_rewrite (KC_neNfC _ _ _ _ K)
    | setoid_rewrite (KC_neNfC2 _ _ _ _ K)
    | match goal with
      | E : forall x, pTm _ x <-> pTm _ x |- _ => setoid_rewrite E; clear E
      | E : forall x y, pTmEq _ x y <-> pTmEq _ x y |- _ => setoid_rewrite E; clear E
      end ];
  reflexivity.

Ltac irr_all :=
  repeat match goal with
         | Xa : LRC ?G1 ?A1 ?k1 ?Pa, Xb : LRC ?G1 ?A1 ?k1 ?Pb |- _ =>
             lazymatch Pa with Pb => fail | _ =>
               let E := fresh "E" in pose proof (LRC_irrel _ _ _ _ Xa _ Xb) as E; clear Xb end
         end.

Ltac mid_with EQ := eapply PIff_trans; cycle 1; [apply PIff_PE, PackEq_sym2; exact EQ|].

Theorem LRC_kind G A k k' P Q : KC G A k k' -> LRC G A k P -> LRC G A k' Q -> PIff P Q.
Proof.
  intros K X Y. pose proof K as (Hk & Hk' & Hs & Hp & Hw & HR & _).
  destruct (LRC_LRC0 _ _ _ _ X) as [P0 [X0 E0]].
  apply (PIff_trans P P0 Q); [apply PIff_PE, PackEq_sym2, E0|]. clear X E0.
  inversion X0; subst; killC;
    match goal with R : redTy G A ?W k |- _ =>
      assert (R' : redTy G A W k') by (apply HR; [whnf_ofC W | exact R]) end.
  - (* U *) mid_with (inv_UC _ _ _ _ Y _ Hk' R'). comp_k K.
  - (* ne *) match goal with Hn : neutral phe _ |- _ => mid_with (inv_neC _ _ _ _ _ Y Hk' R' Hn) end. comp_k K.
  - (* unit *) mid_with (inv_unitC _ _ _ _ Y Hk' R'). comp_k K.
  - (* pi *) destruct (inv_piC _ _ _ _ Y _ _ _ _ Hk' R') as (PF' & PG' & l0' & l1' & _ & EQ). mid_with EQ.
    eapply PIff_fun; [exact K | intros; eapply LRC_irrel; eauto | intros; eapply LRC_irrel; eauto].
  - (* fall *) destruct (inv_fallC _ _ _ _ Y _ _ _ _ Hk' R') as (PF' & PG' & l0' & l1' & _ & EQ). mid_with EQ.
    eapply PIff_fun; [exact K | intros; eapply LRC_irrel; eauto | intros; eapply LRC_irrel; eauto].
  - (* exists *) destruct (inv_existsC _ _ _ _ Y _ _ _ _ Hk' R') as (PF' & PG' & l0' & l1' & _ & EQ). mid_with EQ.
    eapply PIff_ex; [exact K | intros; eapply LRC_irrel; eauto | intros; eapply LRC_irrel; eauto].
  - (* sig *) destruct (inv_sigC _ _ _ _ Y _ _ _ _ Hk' R') as (PF' & PG' & l0' & l1' & _ & EQ). mid_with EQ.
    eapply PIff_sig; [exact K | intros; eapply LRC_irrel; eauto | intros; eapply LRC_irrel; eauto].
  - (* sum *) destruct (inv_sumC _ _ _ _ Y _ _ _ Hk' R') as (P1' & P2' & X1' & X2' & EQ). mid_with EQ.
    irr_all. comp_k K.
  - (* id *) destruct (inv_idC _ _ _ _ Y _ _ _ _ Hk' R') as (PA' & XA' & EQ). mid_with EQ. irr_all. comp_k K.
  - (* openc *) destruct (inv_opencC _ _ _ _ Y _ _ Hk' R') as (PA' & XA' & EQ). mid_with EQ. irr_all. comp_k K.
  - (* opene *) mid_with (inv_openeC _ _ _ _ Y _ _ Hk' R'). comp_k K.
  - (* closed *) destruct (inv_closedC _ _ _ _ Y _ _ Hk' R') as (PA' & XA' & EQ). mid_with EQ. irr_all. comp_k K.
  - (* flat *) destruct (inv_flatC _ _ _ _ Y _ _ Hk' R') as (PA' & XA' & EQ). mid_with EQ. irr_all. comp_k K.
  - (* sharp *) destruct (inv_sharpC _ _ _ _ Y _ _ Hk' R') as (PA' & XA' & EQ). mid_with EQ. irr_all. comp_k K.
Qed.

(** ** Lifting and lowering *)

Lemma VTmEqC_kleq G t u A k k' : kleq k k' -> notP k -> VTmEqC G t u A k -> VTmEqC G t u A k'.
Proof.
  intros L Hk Vt. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [P (X & E & H)].
  destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA).
  pose proof (KC_of _ _ _ _ L Hk Hw Hp HA) as K.
  destruct (packability _ _ _ Hp (isty_kleq _ _ _ _ L HA)) as [Q Y].
  exists Q. split; [exact Y|]. split.
  - apply (LRC_pEq_complete _ _ _ _ Y). apply (tyeq_kleq _ _ _ _ _ L). exact (LRC_pEq _ _ _ _ _ X E).
  - apply (proj2 (LRC_kind _ _ _ _ _ _ K X Y)). exact H.
Qed.

Lemma VTmEqC_lowerk G t u A k k' : kleq k k' -> notP k -> isty G A k -> VTmEqC G t u A k' -> VTmEqC G t u A k.
Proof.
  intros L Hk HA Vt. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [Q (Y & _ & H)].
  destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HA V) as [P (X & E)].
  destruct (LRC_wf _ _ _ _ X) as (_ & _ & HA').
  pose proof (KC_of _ _ _ _ L Hk Hw Hp HA') as K.
  exists P. split; [exact X|]. split; [exact E|].
  apply (proj2 (LRC_kind _ _ _ _ _ _ K X Y)). exact H.
Qed.

Lemma kleq_T i : kleq (kT i) (kT (S i)). Proof. cbn; lia. Qed.
Lemma kleq_G i : kleq (kG i) (kG (S i)). Proof. cbn; lia. Qed.

Lemma f_liftTC G t A i : VTmC G t A (kT i) -> VTmC G t A (kT (S i)).
Proof. apply VTmEqC_kleq; [apply kleq_T | exact I]. Qed.
Lemma f_liftGC G t A i : VTmC G t A (kG i) -> VTmC G t A (kG (S i)).
Proof. apply VTmEqC_kleq; [apply kleq_G | exact I]. Qed.
Lemma f_eq_liftTC G a b A i : VTmEqC G a b A (kT i) -> VTmEqC G a b A (kT (S i)).
Proof. apply VTmEqC_kleq; [apply kleq_T | exact I]. Qed.
Lemma f_eq_liftGC G a b A i : VTmEqC G a b A (kG i) -> VTmEqC G a b A (kG (S i)).
Proof. apply VTmEqC_kleq; [apply kleq_G | exact I]. Qed.

Lemma f_lowerTC G t A i : VTmC G t A (kT (S i)) -> isty G A (kT i) -> VTmC G t A (kT i).
Proof. intros V HA. exact (VTmEqC_lowerk _ _ _ _ _ _ (kleq_T i) I HA V). Qed.
Lemma f_lowerGC G t A i : VTmC G t A (kG (S i)) -> isty G A (kG i) -> VTmC G t A (kG i).
Proof. intros V HA. exact (VTmEqC_lowerk _ _ _ _ _ _ (kleq_G i) I HA V). Qed.
Lemma f_eq_lowerTC G a b A i : VTmEqC G a b A (kT (S i)) -> isty G A (kT i) -> VTmEqC G a b A (kT i).
Proof. intros V HA. exact (VTmEqC_lowerk _ _ _ _ _ _ (kleq_T i) I HA V). Qed.
Lemma f_eq_lowerGC G a b A i : VTmEqC G a b A (kG (S i)) -> isty G A (kG i) -> VTmEqC G a b A (kG i).
Proof. intros V HA. exact (VTmEqC_lowerk _ _ _ _ _ _ (kleq_G i) I HA V). Qed.

(** ** Universes *)

(** The pack of a universe. *)
Lemma LRC_univ D k1 : wf D -> haspred D Pc -> LRC D (tsort k1) (usort k1) (uPackC D (tsort k1) (usort k1) k1).
Proof.
  intros Hw Hp. apply LRCU; [exact Hw | exact Hp | apply notP_usort | | apply kle_refl].
  apply redTy_refl. apply isty_sort. exact Hw.
Qed.

Lemma univ_packeq D k1 P : LRC D (tsort k1) (usort k1) P -> PackEq P (uPackC D (tsort k1) (usort k1) k1).
Proof.
  intros X. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & _).
  exact (LRC_irrel _ _ _ _ X _ (LRC_univ _ _ Hw Hp)).
Qed.

(** Normal forms of codes, in a universe. *)
Lemma nfC_univ_inv D X k1 v : nfC D X (tsort k1) (usort k1) v ->
  exists w, redTmC D X w (tsort k1) (usort k1) /\ nfcC D w k1 v.
Proof.
  intros H. inversion H; subst;
    try (destruct k1; discriminate);
    match goal with R : redTy _ (tsort k1) ?W _ |- _ =>
      let E := fresh "E" in
      assert (E : tsort k1 = W)
        by (eapply redTy_det2; [apply redTy_refl, (proj1 (proj2 R)) | whnf_ofC (tsort k1) | exact R
                               | first [whnf_ofC W | apply neDataC_whnf; assumption]]);
      try discriminate E; try (injection E; intros; subst); try subst W
    end.
  - exists w. split; assumption.
  - match goal with Hd : neDataC _ |- _ => inversion Hd; subst end. killC.
Qed.

Lemma nfC_univ_up D X k1 k2 v : wf D -> kle k1 k2 ->
  (forall t, typ D t (tsort k1) (usort k1) -> typ D t (tsort k2) (usort k2)) ->
  (forall t u, tmeq D t u (tsort k1) (usort k1) -> tmeq D t u (tsort k2) (usort k2)) ->
  nfC D X (tsort k1) (usort k1) v -> nfC D X (tsort k2) (usort k2) v.
Proof.
  intros Hw L Ct Cu H. destruct (nfC_univ_inv _ _ _ _ H) as [w [(R & T1 & T2 & E) Hc]].
  eapply nfC_code; [apply notP_usort | apply redTy_refl, isty_sort; exact Hw | | eapply nfcC_up; eassumption].
  split; [exact R|]. pose proof (Cu _ _ E) as E'.
  split; [|split; [|exact E']].
  - apply Ct; exact T1.
  - apply Ct; exact T2.
Qed.

(** Cumulativity of codes. *)
Lemma VTmEqC_cumul G A B k1 k2 : kle k1 k2 ->
  (forall D t, typ D t (tsort k1) (usort k1) -> typ D t (tsort k2) (usort k2)) ->
  (forall D t u, tmeq D t u (tsort k1) (usort k1) -> tmeq D t u (tsort k2) (usort k2)) ->
  VTmEqC G A B (tsort k1) (usort k1) -> VTmEqC G A B (tsort k2) (usort k2).
Proof.
  intros L Ct Cu Vt. vstartC. destruct (Vt Hn D s s' Hw Hp V) as [P (X & E & H)]. cbn in X, H |- *.
  pose proof (univ_packeq _ _ _ X) as EP. apply (PE_tmeq1 _ _ _ _ EP) in H. cbn in H.
  destruct H as (T1 & T2 & EA & NF).
  exists (uPackC D (tsort k2) (usort k2) k2). split; [apply LRC_univ; assumption|].
  split; [cbn; split; [apply tyeq_refl, isty_sort; exact Hw | apply redTy_refl, isty_sort; exact Hw]|].
  cbn. split; [apply Ct; exact T1|]. split; [apply Ct; exact T2|]. split; [apply Cu; exact EA|].
  intros D' r w. destruct (NF D' r w) as [v [N1 N2]]. exists v. cbn in N1, N2 |- *.
  split; (eapply nfC_univ_up; [exact (wren_wf _ _ _ w) | exact L | apply Ct | apply Cu | eassumption]).
Qed.

Lemma kle_T i : kle (kT i) (kT (S i)). Proof. cbn; lia. Qed.
Lemma kle_G i : kle (kG i) (kG (S i)). Proof. cbn; lia. Qed.

Lemma f_cumulTC G A i : VTmC G A (tsort (kT i)) (usort (kT i)) -> VTmC G A (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply VTmEqC_cumul; [apply kle_T | intros; apply ty_cumulT; assumption | intros; apply eq_cumulT; assumption]. Qed.
Lemma f_cumulGC G A i : VTmC G A (tsort (kG i)) (usort (kG i)) -> VTmC G A (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply VTmEqC_cumul; [apply kle_G | intros; apply ty_cumulG; assumption | intros; apply eq_cumulG; assumption]. Qed.
Lemma f_eq_cumulTC G A B i : VTmEqC G A B (tsort (kT i)) (usort (kT i)) ->
  VTmEqC G A B (tsort (kT (S i))) (usort (kT (S i))).
Proof. apply VTmEqC_cumul; [apply kle_T | intros; apply ty_cumulT; assumption | intros; apply eq_cumulT; assumption]. Qed.
Lemma f_eq_cumulGC G A B i : VTmEqC G A B (tsort (kG i)) (usort (kG i)) ->
  VTmEqC G A B (tsort (kG (S i))) (usort (kG (S i))).
Proof. apply VTmEqC_cumul; [apply kle_G | intros; apply ty_cumulG; assumption | intros; apply eq_cumulG; assumption]. Qed.

(** Sorts as codes. *)
Lemma VTm_sortC G k0 k1 : (forall D, wf D -> typ D (tsort k0) (tsort k1) (usort k1)) ->
  VTmC G (tsort k0) (tsort k1) (usort k1).
Proof.
  intros HT. vstartC. cbn. exists (uPackC D (tsort k1) (usort k1) k1). split; [apply LRC_univ; assumption|].
  split; [cbn; split; [apply tyeq_refl, isty_sort; exact Hw | apply redTy_refl, isty_sort; exact Hw]|].
  pose proof (HT D Hw) as Ht. cbn. split; [exact Ht|]. split; [exact Ht|]. split; [apply eq_refl'; exact Ht|].
  intros D' r w. exists (tsort k0). cbn. pose proof (HT D' (wren_wf _ _ _ w)) as Ht'.
  assert (N : nfC D' (tsort k0) (tsort k1) (usort k1) (tsort k0)).
  { eapply nfC_code; [apply notP_usort | apply redTy_refl, isty_sort; exact (wren_wf _ _ _ w)
                     | apply redTmC_refl; exact Ht' | apply nfcC_sort]. }
  split; exact N.
Qed.

Lemma f_typeformC G i : wf G -> VTmC G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. intros _. apply VTm_sortC. intros D Hw. apply ty_typeform. exact Hw. Qed.
Lemma f_ghostformC G i : wf G -> VTmC G (tsort (kG i)) (tsort (kT (S i))) (usort (kT (S i))).
Proof. intros _. apply VTm_sortC. intros D Hw. apply ty_ghostform. exact Hw. Qed.
Lemma f_propformC G : wf G -> VTmC G (tsort kP) (tsort (kG 0)) (usort (kG 0)).
Proof. intros _. apply VTm_sortC. intros D Hw. apply ty_propform. exact Hw. Qed.
