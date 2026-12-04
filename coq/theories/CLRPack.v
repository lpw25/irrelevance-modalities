(** * Phase c: packability.

    Every type at a [¶c]-world has a pack. The type structure comes from
    layer e: packs are built by induction on the layer-e derivation of the
    type under [¶e], whose Kripke structure (over weakenings) the phase-c
    relation shares. Codomain arguments are in layer-e packs by layer-e
    reducibility, and the equality components of families come from the
    completeness of pack equality for declarative type equality. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReLevel NValid NFundMain NNfE NNfEAux NNfERen MLReProps MLReWk MLReRefl
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl.

(** ** Pack equality is complete for type equality *)

Theorem LRC_pEq_complete G A k P : LRC G A k P -> forall B, tyeq G A B k -> pEq P B.
Proof.
  induction 1; intros B0 EB; cbn.
  (* prop *)
  - split; [exact (proj2 (c_tyeq_isty _ _ _ _ h EB)) | exact EB].
  (* U *)
  - split; [exact EB | exact (c_inv_U _ _ _ _ h w n EB _ r)].
  (* ne *)
  - split; [exact EB|]. exact (c_inv_ne _ _ _ _ h w n EB _ r n0).
  (* unit *)
  - split; [exact EB | exact (c_inv_unit _ _ _ _ h w n EB r)].
  (* pi *)
  - split; [exact EB|]. destruct (c_inv_pi _ _ _ _ h w n EB _ _ _ _ r) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact R'|]. split.
    + intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EF w0).
    + intros D r0 w0 a h0. apply H0. apply Hpw; [exact w0 | exact (LRC_pTm _ _ _ _ _ (l0 D r0 w0) h0)].
  (* fall *)
  - split; [exact EB|]. destruct (c_inv_fall _ _ _ _ h w n EB _ _ _ _ r) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact R'|]. split.
    + intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EF w0).
    + intros D r0 w0 a h0. apply H0. apply Hpw; [exact w0 | exact (LRC_pTm _ _ _ _ _ (l0 D r0 w0) h0)].
  (* sig *)
  - split; [exact EB|]. destruct (c_inv_sig _ _ _ _ h w n EB _ _ _ _ r) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact R'|]. split.
    + intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EF w0).
    + intros D r0 w0 a h0. apply H0. apply Hpw; [exact w0 | exact (LRC_pTm _ _ _ _ _ (l0 D r0 w0) h0)].
  (* sum *)
  - split; [exact EB|]. destruct (c_inv_sum _ _ _ _ h w n EB _ _ _ r) as (A1' & A2' & R' & E1 & E2).
    exists A1', A2'. split; [exact R'|]. split; [apply IHLRC1; exact E1 | apply IHLRC2; exact E2].
  (* id *)
  - split; [exact EB|]. destruct (c_inv_id _ _ _ _ h w n EB _ _ _ _ r) as (A0' & a' & b' & R' & E0 & Ea & Eb).
    exists A0', a', b'. split; [exact R'|]. split; [apply IHLRC; exact E0 | split; assumption].
  (* openc *)
  - split; [exact EB|]. destruct (c_inv_open _ _ _ _ h w n EB _ _ _ r) as (A0' & R' & E0).
    exists A0'. split; [exact R'|]. apply IHLRC. exact (c_tyeq _ _ _ _ h w E0).
  (* opene *)
  - split; [exact EB|]. destruct (c_inv_open _ _ _ _ h w n EB _ _ _ r) as (A0' & R' & E0).
    exists A0'. split; [exact R' | exact E0].
  (* closed *)
  - split; [exact EB|]. destruct (c_inv_closed _ _ _ _ h w n EB _ _ _ r) as (A0' & R' & E0).
    exists A0'. split; [exact R'|]. apply IHLRC. exact E0.
  (* ext *)
  - split; [exact EB|]. destruct (c_inv_ext _ _ _ _ h w n EB _ _ _ _ r) as (A0' & b' & R' & E0 & Eb).
    exists A0', b'. split; [exact R'|]. split; [| exact Eb].
    intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ E0 w0).
  (* conv *)
  - apply (PE_eq12 _ _ _ E). apply IHLRC. exact EB.
Qed.

(** ** Typed terms are in layer-e packs *)

Lemma LRl_typ_in l G A k P t : haspred G Pe -> LRl l G A k P -> typ G t A k -> pTm P t.
Proof.
  intros Hp X Ht. destruct (reducible _ _ _ _ Hp Ht) as (Q & Y & Hq).
  destruct (LRl_mono l (Nat.max l (rank k)) _ _ _ _ ltac:(lia) X) as (P' & X' & EP).
  destruct (LRl_mono (rank k) (Nat.max l (rank k)) _ _ _ _ ltac:(lia) Y) as (Q' & Y' & EQ).
  pose proof (LRl_irrel _ _ _ _ _ _ X' Y') as E.
  apply (proj2 (proj1 (proj2 EP) t)). apply (proj2 (proj1 (proj2 E) t)). apply (proj1 (proj1 (proj2 EQ) t)). exact Hq.
Qed.

(** ** Packability *)

Lemma proj2_sig' G A k : (exists P, LRC G A k P) -> LRC G A k (canonC G A k).
Proof. intros [P X]. exact (LRC_canon _ _ _ _ X). Qed.

Section Packable.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hin : forall W A k P t, LR l rec W A k P -> haspred W Pe -> typ W t A k -> pTm P t.

  Definition PackableAt (G : ctx) (A : tm) (k : kind) : Prop :=
    haspred G Pc -> forall D r, wren D r G -> exists P, LRC D (ren r A) k P.

  Lemma redTy_at G A X k D r : haspred G Pc -> wren D r G -> redTy (erestr Pe :: G) A X k -> redTy D (ren r A) (ren r X) k.
  Proof.
    intros Hp w R. pose proof (redTy_ren _ _ _ _ _ _ R (wren_restr Pe _ _ _ w)) as R'.
    exact (c_redTy _ _ _ _ (wren_haspred _ _ _ _ w Hp) (wren_wf _ _ _ w) R').
  Qed.

  Lemma pk_dom G0 F kA (Hp : haspred G0 Pc)
    (IHF : forall W r (w : wren W r (erestr Pe :: G0)) G1, W = erestr Pe :: G1 -> PackableAt G1 (ren r F) kA)
    D r0 (w0 : wren D r0 G0) E s (ws : wren E s D) :
    LRC E (ren s (ren r0 F)) kA (canonC E (ren s (ren r0 F)) kA).
  Proof.
    pose (w2 := wcompc ws w0). pose proof (wren_wf _ _ _ ws) as HwE.
    destruct (IHF _ _ (wren_restr Pe _ _ _ w2) E eq_refl (wren_haspred _ _ _ _ w2 Hp) E _ (wren_id _ HwE)) as [P Y].
    rewrite ren_id in Y. rewrite ren_comp_eq2. exact (LRC_canon _ _ _ _ Y).
  Qed.

  Lemma pk_cod G0 F Gc kA kB (Hp : haspred G0 Pc) (PFe : forall W r, wren W r (erestr Pe :: G0) -> Pack)
    (l0 : forall W r (w : wren W r (erestr Pe :: G0)), LR l rec W (ren r F) kA (PFe W r w))
    (IHG : forall W r (w : wren W r (erestr Pe :: G0)) a (h : pTm (PFe W r w) a) G1, W = erestr Pe :: G1 ->
       PackableAt G1 (inst1 (ren (upr r) Gc) a) kB)
    D r0 (w0 : wren D r0 G0) E s (ws : wren E s D) a : typ E a (ren s (ren r0 F)) kA ->
    LRC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB (canonC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB).
  Proof.
    intros Ta. pose (w2 := wcompc ws w0). pose proof (wren_wf _ _ _ ws) as HwE. rewrite ren_comp_eq2 in Ta.
    pose (w1 := wren_restr Pe _ _ _ w2).
    pose proof (Hin _ _ _ _ _ (l0 _ _ w1) (hp_here _ _) (e_typ _ _ _ _ Ta)) as he.
    destruct (IHG _ _ w1 a he E eq_refl (wren_haspred _ _ _ _ w2 Hp) E _ (wren_id _ HwE)) as [P Y].
    rewrite ren_id in Y. rewrite ren_up_comp_eq2. exact (LRC_canon _ _ _ _ Y).
  Qed.

  Lemma pk_cod_ghost G0 F Gc i kB (Hp : haspred G0 Pc)
    (IHG : forall W r (w : wren W r (erestr Pe :: G0)) a (h : pTm (ghostDom (erestr Pe :: G0) F i W r w) a) G1,
       W = erestr Pe :: G1 -> PackableAt G1 (inst1 (ren (upr r) Gc) a) kB)
    D r0 (w0 : wren D r0 G0) E s (ws : wren E s D) a : typ E a (ren s (ren r0 F)) (kG i) ->
    LRC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB (canonC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB).
  Proof.
    intros Ta. pose (w2 := wcompc ws w0). pose proof (wren_wf _ _ _ ws) as HwE. rewrite ren_comp_eq2 in Ta.
    pose (w1 := wren_restr Pe _ _ _ w2).
    assert (he : pTm (ghostDom (erestr Pe :: G0) F i _ _ w1) a) by (exact (e_typ _ _ _ _ Ta)).
    destruct (IHG _ _ w1 a he E eq_refl (wren_haspred _ _ _ _ w2 Hp) E _ (wren_id _ HwE)) as [P Y].
    rewrite ren_id in Y. rewrite ren_up_comp_eq2. exact (LRC_canon _ _ _ _ Y).
  Qed.

  Lemma pk_peq E kA kB F B a b P PB : haspred E Pc -> isty (evar F kA :: E) B kB ->
    LRC E F kA P -> pTmEq P a b -> LRC E (inst1 B a) kB PB -> pEq PB (inst1 B b).
  Proof.
    intros HpE HB XF Hab XB. apply (LRC_pEq_complete _ _ _ _ XB).
    apply (inst_tyeq_c _ HpE F kA); [apply tyeq_refl; exact HB | apply e_tmeq; exact (LRC_pTmEq _ _ _ _ _ _ XF Hab)].
  Qed.

  Ltac at_D := match goal with
    | Hp : haspred ?G Pc, w : wren ?D ?r ?G |- _ =>
        let HpD := fresh "HpD" in let HwD := fresh "HwD" in
        pose proof (wren_haspred _ _ _ _ w Hp) as HpD; pose proof (wren_wf _ _ _ w) as HwD
    end.

  Ltac binder_pk mk Hinv IHF IHG :=
    match goal with
    | R0 : redTy _ ?A0 (mk ?F ?Gc) ?k0, Hp : haspred ?G0 Pc, w0 : wren ?D ?r0 ?G0 |- _ =>
        pose proof (redTy_at _ _ _ _ _ _ Hp w0 R0) as R; cbn [ren] in R
    end.

  Theorem packable G' A k P : LR l rec G' A k P -> forall G, G' = erestr Pe :: G -> PackableAt G A k.
  Proof.
    induction 1; intros G0 -> Hp D r0 w0; at_D.
    (* prop *)
    - eexists. apply LRCprop; [exact HwD | exact HpD |]. apply (c_isty _ _ _ HpD HwD).
      exact (ren_isty _ _ _ _ _ i (wren_restr Pe _ _ _ w0)).
    (* U *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R. eapply LRCU; eassumption.
    (* ne *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. eapply LRCne; [eassumption .. | apply ren_neutral; exact n0].
    (* unit *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R. eapply LRCunit; eassumption.
    (* pi *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R.
      destruct (inv_pi_c _ _ _ HpD HwD n _ _ _ _ R) as (Hkle & HF & HB).
      apply (LRCpi _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc)
               (fun E s _ => canonC E (ren s (ren r0 F)) kA)
               (fun E s _ a _ => canonC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB));
        [exact HwD | exact HpD | exact n | exact R | exact Hkle | exact HF | exact HB | | |].
      + intros E s ws. exact (pk_dom _ _ _ Hp H _ _ w0 E s ws).
      + intros E s ws a ha. apply (pk_cod _ _ _ _ _ Hp _ l0 H0 _ _ w0 E s ws a).
        exact (LRC_pTm _ _ _ _ _ (pk_dom _ _ _ Hp H _ _ w0 E s ws) ha).
      + intros E s ws a b ha hb hab. cbn.
        pose proof (pk_dom _ _ _ Hp H _ _ w0 E s ws) as XF.
        refine (pk_peq _ _ _ _ _ _ _ _ _ (wren_haspred _ _ _ _ ws HpD) _ XF hab
                  (pk_cod _ _ _ _ _ Hp _ l0 H0 _ _ w0 E s ws a (LRC_pTm _ _ _ _ _ XF ha))).
        exact (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ XF))) ws)).
    (* fall *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R.
      destruct (inv_fall_c _ _ _ HpD HwD n _ _ _ _ R) as (Hkle & HF & HB).
      apply (LRCfall _ _ _ i kB (ren r0 F) (ren (upr r0) Gc)
               (fun E s _ => canonC E (ren s (ren r0 F)) (kG i))
               (fun E s _ a _ => canonC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB));
        [exact HwD | exact HpD | exact n | exact R | exact Hkle | exact HF | exact HB | | |].
      + intros E s ws. exact (pk_dom _ _ _ Hp H0 _ _ w0 E s ws).
      + intros E s ws a ha. apply (pk_cod_ghost _ _ _ _ _ Hp H _ _ w0 E s ws a).
        exact (LRC_pTm _ _ _ _ _ (pk_dom _ _ _ Hp H0 _ _ w0 E s ws) ha).
      + intros E s ws a b ha0 hb0. cbn.
        pose proof (pk_dom _ _ _ Hp H0 _ _ w0 E s ws) as XF.
        pose proof (LRC_pTm _ _ _ _ _ XF ha0) as ha. pose proof (LRC_pTm _ _ _ _ _ XF hb0) as hb.
        apply (LRC_pEq_complete _ _ _ _ (pk_cod_ghost _ _ _ _ _ Hp H _ _ w0 E s ws a ha)).
        pose proof (wren_haspred _ _ _ _ ws HpD) as HpE.
        pose proof (ren_isty _ _ _ _ _ HF ws) as HFE.
        apply (inst_tyeq_c _ HpE (ren s (ren r0 F)) (kG i));
          [apply tyeq_refl; exact (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFE ws))|].
        exact (ghost_irr _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HFE) (e_typ _ _ _ _ ha) (e_typ _ _ _ _ hb)).
    (* sig *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R.
      destruct (inv_sig_c _ _ _ HpD HwD n _ _ _ _ R) as (Hkle & HF & HB).
      apply (LRCsig _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc)
               (fun E s _ => canonC E (ren s (ren r0 F)) kA)
               (fun E s _ a _ => canonC E (inst1 (ren (upr s) (ren (upr r0) Gc)) a) kB));
        [exact HwD | exact HpD | exact n | exact R | exact Hkle | exact HF | exact HB | | |].
      + intros E s ws. exact (pk_dom _ _ _ Hp H _ _ w0 E s ws).
      + intros E s ws a ha. apply (pk_cod _ _ _ _ _ Hp _ l0 H0 _ _ w0 E s ws a).
        exact (LRC_pTm _ _ _ _ _ (pk_dom _ _ _ Hp H _ _ w0 E s ws) ha).
      + intros E s ws a b ha hb hab. cbn.
        pose proof (pk_dom _ _ _ Hp H _ _ w0 E s ws) as XF.
        refine (pk_peq _ _ _ _ _ _ _ _ _ (wren_haspred _ _ _ _ ws HpD) _ XF hab
                  (pk_cod _ _ _ _ _ Hp _ l0 H0 _ _ w0 E s ws a (LRC_pTm _ _ _ _ _ XF ha))).
        exact (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ XF))) ws)).
    (* sum *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R.
      eapply LRCsum; [exact HwD | exact HpD | exact n | exact R | exact k1 | |].
      + exact (proj2_sig' _ _ _ (IHLR1 G0 eq_refl Hp D r0 w0)).
      + exact (proj2_sig' _ _ _ (IHLR2 G0 eq_refl Hp D r0 w0)).
    (* id *)
    - eexists. pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R. cbn [ren] in R.
      eapply LRCid; [exact HwD | exact HpD | exact n | exact R | exact k0 | exact (proj2_sig' _ _ _ (IHLR G0 eq_refl Hp D r0 w0)) | |].
      + exact (ren_typ _ _ _ _ _ _ (LR_pTm _ _ _ _ _ _ _ H p) (wren_restr Pe _ _ _ w0)).
      + exact (ren_typ _ _ _ _ _ _ (LR_pTm _ _ _ _ _ _ _ H p0) (wren_restr Pe _ _ _ w0)).
    (* open *)
    - destruct P; pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R; cbn [ren] in R; eexists.
      + eapply LRCopenc; [exact HwD | exact HpD | exact n | exact R | exact k1 | exact (proj2_sig' _ _ _ (IHLR G0 eq_refl Hp D r0 w0))].
      + eapply LRCopene; [exact HwD | exact HpD | exact n | exact R | exact k1 |].
        exact (ren_isty _ _ _ _ _ (proj2 (proj2 (LR_wf _ _ _ _ _ _ H))) (wren_restr Pe _ _ _ w0)).
    (* closed *)
    - destruct P; pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R; cbn [ren] in R; eexists.
      + destruct k; cbn in k1, n; contradiction.
      + eapply LRCclosed; [exact HwD | exact HpD | exact n | exact R | exact k1 | exact (proj2_sig' _ _ _ (IHLR G0 eq_refl Hp D r0 w0))].
    (* ext *)
    - destruct P; pose proof (redTy_at _ _ _ _ _ _ Hp w0 r) as R; cbn [ren] in R; eexists.
      + destruct k; cbn in k1, n; contradiction.
      + destruct (inv_ext_c _ _ _ HpD HwD n _ _ _ _ R) as (_ & HA0 & _).
        apply (LRCext _ _ _ k0 (ren r0 A0) (ren r0 b) (fun E s _ => canonC E (ren s (ren r0 A0)) k0));
          [exact HwD | exact HpD | exact n | exact R | exact k1 | exact HA0 | |].
        * intros E s ws. pose (w2 := wcompc ws w0). rewrite ren_comp_eq2.
          destruct (IHLR G0 eq_refl Hp E _ w2) as [Q Y]. exact (LRC_canon _ _ _ _ Y).
        * exact (ren_typ _ _ _ _ _ _ (LR_pTm _ _ _ _ _ _ _ H p) (wren_restr Pe _ _ _ w0)).
    (* conv *)
    - eexists. exact (proj2_sig' _ _ _ (IHLR G0 eq_refl Hp D r0 w0)).
    Unshelve. all: exact (mkPack (fun _ => True) (fun _ => True) (fun _ _ => True)).
  Qed.
End Packable.

(** ** Every type at a [¶c]-world has a pack *)

Lemma packable_l l G' A k P : LRl l G' A k P -> forall G, G' = erestr Pe :: G -> PackableAt G A k.
Proof.
  destruct l; cbn; intros X; (eapply packable; [| exact X]); intros W A' k' P' t X' Hp Ht.
  - exact (LRl_typ_in 0 _ _ _ _ _ Hp X' Ht).
  - exact (LRl_typ_in (S l) _ _ _ _ _ Hp X' Ht).
Qed.

Theorem packability G A k : haspred G Pc -> isty G A k -> exists P, LRC G A k P.
Proof.
  intros Hp HA. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (e_isty _ _ _ HA) as HAe.
  pose proof (isty_wf _ _ _ HAe) as Hwe.
  destruct (proj1 (proj2 fundamental) _ _ _ HAe (erestr Pe :: G) tvar tvar Hwe (hp_here _ _) (VSubEq_id _ Hwe (hp_here _ _)))
    as (P & X & _).
  rewrite subst_id in X.
  destruct (packable_l _ _ _ _ _ X G eq_refl Hp G _ (wren_id _ Hw)) as [Q Y]. rewrite ren_id in Y. exists Q. exact Y.
Qed.

Corollary packability_canon G A k : haspred G Pc -> isty G A k -> LRC G A k (canonC G A k).
Proof. intros Hp HA. exact (proj2_sig' _ _ _ (packability _ _ _ Hp HA)). Qed.
