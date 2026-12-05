(** * The generic relation at a level: summary of its properties.

    With packability (from layer e), every property holds at every level
    without hypotheses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NEInv NLRg NLRgProps NLRgWk
  NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgFwd NLRgJoin NLRgPack.

Section Sum.
Context {ph : phase} {fi : Prop}.
Local Notation LRl := (LRgl ph fi).

Lemma LRgl_tmrefl l G A k P t : LRl l G A k P -> pTm P t -> pTmEq P t t.
Proof.
  intros X; destruct l; cbn in X; eapply LR_tmrefl_g; try exact X;
    [intros; contradiction | intros; eapply LRl_tyrefl_g; eassumption].
Qed.

Lemma LRgl_pTmEq_pTm l G A k P t u : LRl l G A k P -> pTmEq P t u -> pTm P t /\ pTm P u.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq_pTm_g; exact X. Qed.

Lemma LRgl_wf l G A k P : LRl l G A k P -> wf G /\ haspred G Pe /\ isty G A k.
Proof. intros X; destruct l; cbn in X; eapply LR_wf_g; exact X. Qed.

Lemma LRgl_escTm l G A k P t : LRl l G A k P -> pTm P t -> typ G t A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTm_g; exact X. Qed.

Lemma LRgl_escTmEq l G A k P t u : LRl l G A k P -> pTmEq P t u -> tmeq G t u A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq_g; exact X. Qed.

Lemma LRgl_escEq l G A k P B : LRl l G A k P -> pEq P B -> tyeq G A B k.
Proof. intros X; destruct l; cbn in X; eapply LR_pEq_g; exact X. Qed.

Lemma LRgl_irrel l G A k P P' : LRl l G A k P -> LRl l G A k P' -> PackEq P P'.
Proof. intros X Y; destruct l; cbn in X, Y; eapply LR_irrel_g; eassumption. Qed.

Theorem LRgl_reflect l G A k P : LRl l G A k P -> Reflects_g (ph:=ph) G A k P.
Proof.
  intros X; destruct l as [|l]; cbn in X; eapply LR_reflect_g; try exact X.
  - intros; lia.
  - intros G0 X0 k0 Hl Hw Hp Hi. apply (packable (ph:=ph) (fi:=fi) l); [lia | assumption ..].
Qed.

Theorem LRgl_anti l G A k P : LRl l G A k P -> AntiProp_g (ph:=ph) G A k P.
Proof. apply LRl_antired_g. intros; apply packable. Qed.

(** Packs of equal types are equivalent. *)
Lemma LRgl_pEq l G A B k P : LRl l G A k P -> rank k <= l -> tyeq G A B k -> pEq P B.
Proof.
  intros X Hl E. destruct (LRgl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  destruct (packable (ph:=ph) (fi:=fi) l G A k Hl Hw Hp Hi) as [P0 [X0 C0]].
  apply (PE_eq1 _ _ _ (LRgl_irrel _ _ _ _ _ _ X0 X)). apply C0; [| exact E].
  apply NEInv.e_isty_r with A; assumption.
Qed.

Lemma LRgl_exists l G A k : rank k <= l -> wf G -> haspred G Pe -> isty G A k -> exists P, LRl l G A k P.
Proof. intros Hl Hw Hp Hi. destruct (packable (ph:=ph) (fi:=fi) l G A k Hl Hw Hp Hi) as [P [X _]]. exists P; exact X. Qed.
End Sum.

Section Fwd.
Context {ph : phase} {fi : Prop}.

Theorem LRgl_fwd l G A k P : LRgl ph fi l G A k P -> FwdProp (ph:=ph) G A k P.
Proof.
  intros X; destruct l as [|l]; cbn in X; eapply LR_fwd_g; try exact X.
  - intros; contradiction.
  - intros; contradiction.
  - intros; lia.
  - intros; eapply LRl_tyrefl_g; eassumption.
  - apply LRl_conv_hyp_g.
  - intros G0 X0 k0 Hl Hw Hp Hi. apply (packable (ph:=ph) (fi:=fi) l); [lia | assumption ..].
Qed.
End Fwd.

Section Join.
Context {ph : phase} {fi : Prop}.

Theorem LRgl_join l G A k P : LRgl ph fi l G A k P -> JoinProp (ph:=ph) G A k P.
Proof.
  intros X; destruct l as [|l]; cbn in X; eapply LR_join_g; try exact X.
  - intros; contradiction.
  - intros; contradiction.
  - intros; lia.
  - intros; eapply LRl_tyrefl_g; eassumption.
  - apply LRl_conv_hyp_g.
  - intros G0 X0 k0 Hl Hw Hp Hi. apply (packable (ph:=ph) (fi:=fi) l); [lia | assumption ..].
Qed.
End Join.
