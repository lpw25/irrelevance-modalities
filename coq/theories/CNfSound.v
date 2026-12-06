(** * Normal forms at phase c are sound: equal normal forms give equal terms.

    Term equalities are built at the [¶]-context itself, from the typing
    that normal forms record and the congruence rules. Type equalities,
    substitution into types and canonical forms come from layer e under
    [¶ₑ] (types are codes there), and go back by Decode-Eq-Erased. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFund0 NFundSum NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen NNfESound CTy CNf CNfDet CNfAux CNfRen.

(** ** Inserting [¶ₑ] below binders *)

Lemma wren_ext_id D r G : wren D r G -> (forall n, r n = n) -> wren D (fun n => n) G.
Proof.
  intros (Hw & Hl & Hp & Hc) Hr. repeat split; [exact Hw | | exact Hp |]; intros n A k H.
  - pose proof (Hl _ _ _ H) as H'. rewrite (ren_ext A r (fun n => n) Hr), Hr in H'. exact H'.
  - pose proof (Hc _ _ _ H) as H'. rewrite (ren_ext A r (fun n => n) Hr), Hr in H'. exact H'.
Qed.

Lemma wf_ins D P G : wf (D ++ G) -> wf (D ++ erestr P :: G) /\ wren (D ++ erestr P :: G) (fun n => n) (D ++ G).
Proof.
  induction D as [|[B k'|Q|B k'|m] D IH]; intros Hw; cbn in *.
  - split; [constructor; exact Hw | apply wren_wkr; exact Hw].
  - destruct (wf_inv_var _ _ _ Hw) as [Hw' HB]. destruct (IH Hw') as [_ w].
    pose proof (NRen.wren_up B B k' _ _ _ (proj1 NRen.renaming _ Hw) w (Logic.eq_sym (ren_id B))) as w'.
    split; [exact (wren_wf _ _ _ w') | apply (wren_ext_id _ _ _ w'); intros [|n]; reflexivity].
  - destruct (IH (wf_inv_restr _ _ Hw)) as [_ w]. pose proof (wren_restr Q _ _ _ w) as w'.
    split; [exact (wren_wf _ _ _ w') | exact w'].
  - destruct (wf_inv_crisp _ _ _ Hw) as [Hw' HB]. destruct (IH Hw') as [_ w].
    pose proof (NRen.wren_cup B B k' _ _ _ (proj1 NRen.renaming _ Hw) w (Logic.eq_sym (ren_id B))) as w'.
    split; [exact (wren_wf _ _ _ w') | apply (wren_ext_id _ _ _ w'); intros [|n]; reflexivity].
  - destruct (IH (wf_inv_lock _ _ Hw)) as [_ w]. pose proof (wren_lock m _ _ _ w) as w'.
    split; [exact (wren_wf _ _ _ w') | exact w'].
Qed.

Lemma wren_front D G : wf (D ++ G) -> wren (D ++ erestr Pe :: G) (fun n => n) (erestr Pe :: D ++ G).
Proof.
  intros Hw. destruct (wf_ins D Pe G Hw) as [Hw' w].
  assert (HP : forall P, haspred (D ++ erestr Pe :: G) P) by (intros P; apply haspred_any; apply haspred_app; apply hp_here).
  assert (Hl : forall n A k, lookup (erestr Pe :: D ++ G) n A k -> lookup (D ++ erestr Pe :: G) n (ren (fun n => n) A) k).
  { intros n A k L. exact (proj1 (proj2 w) _ _ _ (lookup_restr_inv _ _ _ _ _ L)). }
  repeat split; [exact Hw' | exact Hl | intros P _; apply HP |].
  intros n A k C. apply cl_phase; [apply Hl; exact (clookup_lookup _ _ _ _ C) | apply HP].
Qed.

Lemma tmeq_front D G a b A k : wf (D ++ G) -> tmeq (erestr Pe :: D ++ G) a b A k -> tmeq (D ++ erestr Pe :: G) a b A k.
Proof. intros Hw H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_front _ _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

(** Type equality under binders, with [¶ₑ] below them. *)
Lemma tyeq_bind_e D G B B' k : tyeq (D ++ G) B B' k -> tyeq (D ++ erestr Pe :: G) B B' k.
Proof.
  intros E. apply tyeq_decode. apply tmeq_front; [exact (tyeq_wf _ _ _ _ E) | exact (c_tyeq_code _ _ _ _ E)].
Qed.

Lemma isty_bind_e D G B k : isty (D ++ G) B k -> isty (D ++ erestr Pe :: G) B k.
Proof.
  intros H. destruct (wf_ins D Pe G (isty_wf _ _ _ H)) as [_ w].
  pose proof (ren_isty _ _ _ _ _ H w) as H'. rewrite ren_id in H'. exact H'.
Qed.

(** ** Substitution into types at [¶], through layer e *)

Section CSubst.
  Variable G : ctx.
  Hypothesis Hp : haspred G Pc.

  Lemma inst_tyeq_c A kA B B' kB a a' : tyeq (evar A kA :: G) B B' kB -> tmeq (erestr Pe :: G) a a' A kA ->
    tyeq G (inst1 B a) (inst1 B' a') kB.
  Proof.
    intros EB Ha. apply c_tyeq; [exact Hp | exact (wf_inv_restr _ _ (tmeq_wf _ _ _ _ _ Ha)) |].
    exact (inst_tyeq _ _ _ _ _ _ _ _ (hp_here _ _) (tyeq_bind_e [evar A kA] G _ _ _ EB) Ha).
  Qed.

  Lemma sinl_tyeq_c A B k C C' kC : sumsort k -> isty G A k -> isty G B k ->
    tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar A k :: G) (subst (sinlI k) C) (subst (sinlI k) C') kC.
  Proof.
    intros Hs HA HB E. apply c_tyeq1; [exact Hp | exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) |].
    exact (sinl_tyeq _ _ _ _ _ _ _ (hp_here _ _) Hs (e_isty _ _ _ HA) (e_isty _ _ _ HB)
             (tyeq_bind_e [evar (tsum k A B) k] G _ _ _ E)).
  Qed.

  Lemma sinr_tyeq_c A B k C C' kC : sumsort k -> isty G A k -> isty G B k ->
    tyeq (evar (tsum k A B) k :: G) C C' kC -> tyeq (evar B k :: G) (subst (sinrI k) C) (subst (sinrI k) C') kC.
  Proof.
    intros Hs HA HB E. apply c_tyeq1; [exact Hp | exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB) |].
    exact (sinr_tyeq _ _ _ _ _ _ _ (hp_here _ _) Hs (e_isty _ _ _ HA) (e_isty _ _ _ HB)
             (tyeq_bind_e [evar (tsum k A B) k] G _ _ _ E)).
  Qed.

  Lemma reflinst_tyeq_c A kA B B' kB : isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
    tyeq (evar A kA :: G) (reflinst kA B) (reflinst kA B') kB.
  Proof.
    intros HA E. apply c_tyeq1; [exact Hp | exact (wf_var _ _ _ (isty_wf _ _ _ HA) HA) |].
    exact (reflinst_tyeq _ _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HA)
             (tyeq_bind_e [evar (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl kA)); evar (wk A) kA; evar A kA] G _ _ _ E)).
  Qed.

  Lemma inst3_tyeq_c A kA B B' kB a a' b b' e e' : isty G A kA -> tyeq (Jctx G A kA) B B' kB ->
    tmeq (erestr Pe :: G) a a' A kA -> tmeq (erestr Pe :: G) b b' A kA ->
    tmeq (erestr Pe :: G) e e' (tid kA A a b) (kT (lvl kA)) ->
    tyeq G (inst3 B a b e) (inst3 B' a' b' e') kB.
  Proof.
    intros HA E Ha Hb He. apply c_tyeq; [exact Hp | exact (isty_wf _ _ _ HA) |].
    exact (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HA)
             (tyeq_bind_e [evar (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl kA)); evar (wk A) kA; evar A kA] G _ _ _ E)
             Ha Hb He).
  Qed.
End CSubst.

(** ** Types of formers at [¶] *)

Section CFormers.
  Variable G : ctx.
  Hypothesis Hp : haspred G Pc.

  Lemma isty_pi_c kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tpi kA kB F B) (kpi kA kB).
  Proof.
    intros HF HB. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    exact (isty_pi_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF) (isty_bind_e [evar F kA] G _ _ HB)).
  Qed.

  Lemma isty_fall_c kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB ->
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
    isty G (tfall kA kB F B) (kpi kA kB).
  Proof.
    intros HF HB HC. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    exact (isty_fall_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF) (isty_bind_e [evar F kA] G _ _ HB)
             (tyeq_bind_e [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ HC)).
  Qed.

  Lemma isty_exists_c kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB ->
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
    isty G (texists kA kB F B) (kpi kA kB).
  Proof.
    intros HF HB HC. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    apply decode, ty_existsform;
      [exact (isty_code_e _ _ _ (hp_here _ _) (e_isty _ _ _ HF))
      | exact (isty_code_e _ _ _ (hp_var _ _ _ _ (hp_here _ _)) (isty_bind_e [evar F kA] G _ _ HB))
      | exact (tyeq_phase_sharp _ _ _ _ _ (tyeq_bind_e [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ HC))].
  Qed.

  Lemma isty_sig_c kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tsig kA kB F B) (ksig kA kB).
  Proof.
    intros HF HB. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    exact (isty_sig_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF) (isty_bind_e [evar F kA] G _ _ HB)).
  Qed.

  Lemma isty_open_c P k A : wf G -> isty (erestr Pe :: G) A k -> isty G (topen P k A) k.
  Proof. intros Hw HA. apply c_isty; [exact Hp | exact Hw | exact (isty_open_e _ _ _ _ (hp_here _ _) HA)]. Qed.

  Lemma isty_closed_c P k A : isty G A k -> isty G (tclosed P k A) (kpred P (lvl k)).
  Proof.
    intros HA. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HA) |].
    apply decode, ty_closedform. exact (c_code _ _ _ HA).
  Qed.

  Lemma isty_sum_c k A B : sumsort k -> isty G A k -> isty G B k -> isty G (tsum k A B) k.
  Proof.
    intros Hs HA HB. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HA) |].
    apply decode, ty_sumform; [exact Hs | exact (c_code _ _ _ HA) | exact (c_code _ _ _ HB)].
  Qed.

  Lemma isty_unitT_c : wf G -> isty G tunitT (kT 0).
  Proof. exact (isty_unitT G). Qed.

  (** Canonical form of [refl], from layer e. *)
  Lemma canon_refl_c A k kA A0 a b x : notP k -> redTy G A (tid kA A0 a b) k -> typ G (trefl kA x) A k ->
    tmeq (erestr Pe :: G) a x A0 kA /\ tmeq (erestr Pe :: G) b x A0 kA.
  Proof.
    intros Hk R Ht. pose proof (inv_id_c _ _ _ Hp (typ_wf _ _ _ _ Ht) Hk _ _ _ _ R) as (Hkle & _).
    assert (Hr : rel k) by (destruct k; cbn in Hkle |- *; tauto).
    destruct (canon_refl _ _ _ _ _ _ _ _ _ (hp_here _ _) Hr (e_redTy _ _ _ _ R) (e_typ _ _ _ _ Ht)) as (_ & E1 & E2).
    split; assumption.
  Qed.
End CFormers.

(** ** Sorts *)

Lemma kle_kcls_samecls k0 kn m : kle k0 (kcls kn m) -> samecls kn k0.
Proof. destruct k0, kn; cbn; tauto. Qed.

Lemma notP_kcls kn m : notP kn -> notP (kcls kn m).
Proof. destruct kn; cbn; tauto. Qed.

Lemma tyeqk_tyeq G A B kn : tyeqk G A B kn -> exists m, tyeq G A B (kcls kn m).
Proof. intros [m E]. exists m. exact E. Qed.

(** Two types equal in a class, and a whnf of one of them. *)
Lemma tyeqk_join G T T2 X X2 kn : tyeqk G T X kn -> tyeqk G T2 X2 kn -> tyeq G T T2 kn -> tyeqk G X X2 kn.
Proof.
  intros H1 H2 E. eapply tyeqk_trans; [apply tyeqk_sym; exact H1|].
  eapply tyeqk_trans; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) E) | exact H2].
Qed.
