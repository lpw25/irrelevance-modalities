(** * Normal forms at phase c are sound: equal normal forms give equal terms.

    Term equalities are built at the [¶c]-context itself, from the typing
    that normal forms record and the congruence rules. Type equalities,
    substitution into types and canonical forms come from layer e under
    [¶e] (types are codes there), and go back by Decode-Eq-Erased. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFund0 NFundSum NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen NNfESound CTy CNf CNfDet CNfAux CNfRen.

(** ** Inserting [¶e] below binders *)

Lemma lookup_ins D P G n A k : lookup (D ++ G) n A k -> lookup (D ++ erestr P :: G) n A k.
Proof.
  revert n A k. induction D as [|[B k'|Q] D IH]; intros n A k H; cbn in *.
  - apply look_restr. exact H.
  - inversion H; subst; [apply look_here | apply look_there, IH; assumption].
  - inversion H; subst. apply look_restr, IH; assumption.
Qed.

Lemma haspred_ins D P G Q : haspred (D ++ G) Q -> haspred (D ++ erestr P :: G) Q.
Proof.
  revert Q. induction D as [|[B k'|R] D IH]; intros Q H; cbn in *.
  - apply hp_restr. exact H.
  - apply hp_var, IH. exact (haspred_var_inv _ _ _ _ H).
  - destruct (haspred_restr_cases _ _ _ H) as [->|[H'|[-> ->]]];
      [apply hp_here | apply hp_restr, IH; exact H' | apply hp_erase, hp_here].
Qed.

Lemma wf_ins D P G : wf (D ++ G) -> wf (D ++ erestr P :: G) /\ wren (D ++ erestr P :: G) (fun n => n) (D ++ G).
Proof.
  induction D as [|[B k'|Q] D IH]; intros Hw; cbn in *.
  - split; [constructor; exact Hw | apply wren_wkr; exact Hw].
  - destruct (wf_inv_var _ _ _ Hw) as [Hw' HB]. destruct (IH Hw') as [Hw'' w].
    pose proof (ren_isty _ _ _ _ _ HB w) as HB'. rewrite ren_id in HB'.
    assert (Hw3 : wf (evar B k' :: D ++ erestr P :: G)) by (apply wf_var; assumption).
    split; [exact Hw3|]. repeat split; [exact Hw3 | |].
    + intros n A k Hl. rewrite ren_id. exact (lookup_ins (evar B k' :: D) P G n A k Hl).
    + intros Q HQ. exact (haspred_ins (evar B k' :: D) P G Q HQ).
  - pose proof (wf_inv_restr _ _ Hw) as Hw'. destruct (IH Hw') as [Hw'' _].
    assert (Hw3 : wf (erestr Q :: D ++ erestr P :: G)) by (constructor; exact Hw'').
    split; [exact Hw3|]. repeat split; [exact Hw3 | |].
    + intros n A k Hl. rewrite ren_id. exact (lookup_ins (erestr Q :: D) P G n A k Hl).
    + intros R HR. exact (haspred_ins (erestr Q :: D) P G R HR).
Qed.

Lemma wren_front D G : wf (D ++ G) -> wren (D ++ erestr Pe :: G) (fun n => n) (erestr Pe :: D ++ G).
Proof.
  intros Hw. destruct (wf_ins D Pe G Hw) as [Hw' _]. repeat split; [exact Hw' | |].
  - intros n A k Hl. rewrite ren_id. inversion Hl; subst. apply lookup_ins. assumption.
  - intros P _. apply haspred_any. apply haspred_app. apply hp_here.
Qed.

Lemma tmeq_front D G a b A k : wf (D ++ G) -> tmeq (erestr Pe :: D ++ G) a b A k -> tmeq (D ++ erestr Pe :: G) a b A k.
Proof. intros Hw H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_front _ _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

(** Type equality under binders, with [¶e] below them. *)
Lemma tyeq_bind_e D G B B' k : tyeq (D ++ G) B B' k -> tyeq (D ++ erestr Pe :: G) B B' k.
Proof.
  intros E. apply tyeq_decode. apply tmeq_front; [exact (tyeq_wf _ _ _ _ E) | exact (c_tyeq_code _ _ _ _ E)].
Qed.

Lemma isty_bind_e D G B k : isty (D ++ G) B k -> isty (D ++ erestr Pe :: G) B k.
Proof.
  intros H. destruct (wf_ins D Pe G (isty_wf _ _ _ H)) as [_ w].
  pose proof (ren_isty _ _ _ _ _ H w) as H'. rewrite ren_id in H'. exact H'.
Qed.

(** ** Substitution into types at [¶c], through layer e *)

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

(** ** Types of formers at [¶c] *)

Section CFormers.
  Variable G : ctx.
  Hypothesis Hp : haspred G Pc.

  Lemma isty_pi_c kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB -> isty G (tpi kA kB F B) (kpi kA kB).
  Proof.
    intros HF HB. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    exact (isty_pi_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF) (isty_bind_e [evar F kA] G _ _ HB)).
  Qed.

  Lemma isty_fall_c i kB F B : isty G F (kG i) -> isty (evar F (kG i) :: G) B kB -> isty G (tfall i kB F B) (kpi (kG i) kB).
  Proof.
    intros HF HB. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HF) |].
    exact (isty_fall_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF) (isty_bind_e [evar F (kG i)] G _ _ HB)).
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

  Lemma isty_ext_c P k A b : isty G A k -> typ (erestr Pe :: G) b A k -> isty G (text P k A b) (kpred P (lvl k)).
  Proof.
    intros HA Hb. apply c_isty; [exact Hp | exact (isty_wf _ _ _ HA) |].
    apply decode, ty_extform; [exact (c_code _ _ _ HA) |].
    pose proof (ren_typ _ _ _ _ _ _ Hb (wren_wkr _ P (typ_wf _ _ _ _ Hb))) as Hb'. rewrite !ren_id in Hb'. exact Hb'.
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
