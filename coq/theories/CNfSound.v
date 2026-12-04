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
