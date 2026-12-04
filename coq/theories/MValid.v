(** * Validity for the layer-e relation.

    A judgement is valid when every pair of reducibly equal substitutions
    into a context that proves [¶e] sends it to a reducible2 one. Validity
    is a [Prop]; families of packs are chosen canonically ([canon2]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk MLReRefl
  MLReConv MLReAnti.

(** ** The relation at a level: summary of its properties *)

Lemma LRl_tmrefl2 l G A k P t : LRl2 l G A k P -> pTm P t -> pTmEq P t t.
Proof.
  intros X; destruct l; cbn in X; eapply LR_tmrefl2; try exact X; [intros; contradiction | apply LRl_tyrefl2].
Qed.

Lemma LRl_pTmEq_pTm2 l G A k P t u : LRl2 l G A k P -> pTmEq P t u -> pTm P t /\ pTm P u.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq_pTm2; exact X. Qed.

Lemma LRl_wf2 l G A k P : LRl2 l G A k P -> wf G /\ haspred G Pe /\ isty G A k.
Proof. intros X; destruct l; cbn in X; eapply LR_wf2; exact X. Qed.

Lemma LRl_escTm2 l G A k P t : LRl2 l G A k P -> pTm P t -> typ G t A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTm2; exact X. Qed.

Lemma LRl_escTmEq2 l G A k P t u : LRl2 l G A k P -> pTmEq P t u -> tmeq G t u A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq2; exact X. Qed.

Lemma LRl_escEq2 l G A k P B : LRl2 l G A k P -> pEq P B -> tyeq G A B k.
Proof. intros X; destruct l; cbn in X; eapply LR_pEq2; exact X. Qed.

Lemma LRl_irrel2 l G A k P P' : LRl2 l G A k P -> LRl2 l G A k P' -> PackEq P P'.
Proof. intros X Y; destruct l; cbn in X, Y; eapply LR_irrel2; eassumption. Qed.

Definition shift2 (s : nat -> tm) : nat -> tm := fun n => s (S n).

Lemma lookup_nth2 G n A k : lookup G n A k -> nth_ty G n = Some (A, k).
Proof. induction 1; cbn; [reflexivity | rewrite IHlookup; reflexivity | exact IHlookup]. Qed.

(** ** Substitutions *)

Fixpoint VSubEq2 (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G =>
      VSubEq2 D (shift2 s) (shift2 s') G /\
      exists P P', LRl2 (rank k) D (subst (shift2 s) A) k P /\ LRl2 (rank k) D (subst (shift2 s') A) k P' /\
                   pEq P (subst (shift2 s') A) /\ pTmEq P (s 0) (s' 0)
  | erestr Q :: G => VSubEq2 D s s' G /\ haspred D Q
  end.

Lemma VSubEq_haspred2 D s s' G Q : VSubEq2 D s s' G -> haspred G Q -> haspred D Q.
Proof.
  intros V H. revert s s' V. induction H; intros s s' V; cbn in V.
  - exact (proj2 V).
  - exact (IHhaspred _ _ (proj1 V)).
  - exact (IHhaspred _ _ (proj1 V)).
  - apply hp_erase. exact (IHhaspred _ _ V).
Qed.

Lemma VSubEq_refl_l2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s s G.
Proof.
  revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P [P' (X & X' & E & H)]]]. split; [exact (IH _ _ V)|].
    exists P, P. split; [exact X|]. split; [exact X|]. split; [exact (LRl_tyrefl2 _ _ _ _ _ X)|].
    apply (LRl_tmrefl2 _ _ _ _ _ _ X). exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H)).
  - destruct V as [V H]. split; [exact (IH _ _ V) | exact H].
Qed.

Lemma VSubEq_sym2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s' s G.
Proof.
  revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P [P' (X & X' & E & H)]]]. split; [exact (IH _ _ V)|].
    exists P', P. split; [assumption|]. split; [assumption|]. split; [exact (LRl_tysym2 _ _ _ _ _ _ _ X X' E)|].
    apply (LRl_conv2 _ _ _ _ _ _ _ X X' E). exact (LRl_tmsym2 _ _ _ _ _ _ _ X H).
  - destruct V as [V H]. split; [exact (IH _ _ V) | exact H].
Qed.

Lemma VSubEq_refl_r2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s' s' G.
Proof. intros V. apply (VSubEq_refl_l2 _ _ s). apply VSubEq_sym2. exact V. Qed.

Lemma shift_ren2 r s : (fun n => ren r (shift2 s n)) = shift2 (fun n => ren r (s n)).
Proof. reflexivity. Qed.

Lemma VSubEq_wk2 E r D s s' G : wren E r D -> VSubEq2 D s s' G ->
  VSubEq2 E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof.
  intros w. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P [P' (X & X' & Eq & H)]]]. split; [exact (IH _ _ V)|].
    destruct (LRl_wk2 _ _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
    destruct (LRl_wk2 _ _ _ _ _ X' _ _ w) as [P1' [X1' _]].
    rewrite ren_subst in X1, X1'. exists P1, P1'. split; [assumption|]. split; [assumption|].
    split; [| apply W3; exact H]. specialize (W1 _ Eq). rewrite ren_subst in W1. exact W1.
  - destruct V as [V H]. split; [exact (IH _ _ V) | eapply wren_haspred; eassumption].
Qed.

Lemma VSubEq_var2 D s s' G : VSubEq2 D s s' G -> forall n A k, nth_ty G n = Some (A, k) ->
  exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n).
Proof.
  revert s s'. induction G as [|[B k'|Q] G IH]; intros s s' V n A k Hn; cbn in *.
  - discriminate.
  - destruct V as [V [P [P' (X & X' & Eq & H)]]]. destruct n as [|n].
    + injection Hn as <- <-. unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in Hn; [|discriminate].
      injection Hn as <- <-. unfold wk. rewrite !subst_ren.
      exact (IH _ _ V n A' k'' E).
  - destruct V as [V H]. exact (IH _ _ V n A k Hn).
Qed.

(** ** Valid judgements *)

Definition VTy2 (G : ctx) (A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
    exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A).

Definition VTyEq2 (G : ctx) (A B : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
    exists P Q, LRl2 (rank k) D (subst s A) k P /\ LRl2 (rank k) D (subst s B) k Q /\ pEq P (subst s' B).

Definition VTm2 (G : ctx) (t A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
    exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' t).

Definition VTmEq2 (G : ctx) (t u A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
    exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' u).
