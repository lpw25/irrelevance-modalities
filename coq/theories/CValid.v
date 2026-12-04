(** * Validity for the phase-c relation.

    A judgement in a context that does not prove [¶e] is valid when every
    pair of reducibly equal substitutions into a [¶c]-world sends it to a
    reducible one. Contexts proving [¶e] are left to layer e: under [¶e]
    the equations of IGTT include irrelevance rules that phase-c normal
    forms do not respect. Type judgements need no induction: substituted
    types are well formed and equal by layer e, and have packs by
    packability. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NValid NFund0 NFundMain MLReProps MLReWk
  CTy CNf CNfDet CNfAux CNfRen CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti.

(** ** Substitutions *)

Fixpoint VSubEqC (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G =>
      VSubEqC D (shift s) (shift s') G /\
      exists P, LRC D (subst (shift s) A) k P /\ pEq P (subst (shift s') A) /\ pTmEq P (s 0) (s' 0)
  | erestr Q :: G => VSubEqC D s s' G /\ haspred D Q
  end.

Lemma VSubEqC_haspred D s s' G Q : VSubEqC D s s' G -> haspred G Q -> haspred D Q.
Proof.
  intros V H. revert s s' V. induction H; intros s s' V; cbn in V.
  - exact (proj2 V).
  - exact (IHhaspred _ _ (proj1 V)).
  - exact (IHhaspred _ _ (proj1 V)).
  - apply hp_erase. exact (IHhaspred _ _ V).
Qed.

Lemma VSubEqC_var D s s' G : VSubEqC D s s' G -> forall n A k, nth_ty G n = Some (A, k) ->
  exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n).
Proof.
  revert s s'. induction G as [|[B k'|Q] G IH]; intros s s' V n A k Hn; cbn in *.
  - discriminate.
  - destruct V as [V [P (X & Eq & H)]]. destruct n as [|n].
    + injection Hn as <- <-. unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in Hn; [|discriminate].
      injection Hn as <- <-. unfold wk. rewrite !subst_ren.
      exact (IH _ _ V n A' k'' E).
  - destruct V as [V H]. exact (IH _ _ V n A k Hn).
Qed.

Lemma VSubEqC_wk E r D s s' G : wren E r D -> VSubEqC D s s' G ->
  VSubEqC E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof.
  intros w. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & Eq & H)]]. split; [exact (IH _ _ V)|].
    destruct (LRC_wk _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
    rewrite ren_subst in X1. exists P1. split; [exact X1|].
    split; [| apply W3; exact H]. specialize (W1 _ Eq). rewrite ren_subst in W1. exact W1.
  - destruct V as [V H]. split; [exact (IH _ _ V) | eapply wren_haspred; eassumption].
Qed.

Lemma VSubEqC_refl_l D s s' G : VSubEqC D s s' G -> VSubEqC D s s G.
Proof.
  revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & E & H)]]. split; [exact (IH _ _ V)|].
    exists P. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
    apply (LRC_tmrefl _ _ _ _ X). exact (proj1 (LRC_pTmEq_pTm _ _ _ _ X _ _ H)).
  - destruct V as [V H]. split; [exact (IH _ _ V) | exact H].
Qed.

Lemma VSubEqC_sym D s s' G : haspred D Pc -> VSubEqC D s s' G -> VSubEqC D s' s G.
Proof.
  intros Hp. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & E & H)]]. split; [exact (IH _ _ V)|].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp (LRC_pEq _ _ _ _ _ X E))) as Hi.
    destruct (packability _ _ _ Hp Hi) as [P' X'].
    exists P'. split; [exact X'|]. split; [exact (LRC_tysym _ _ _ _ _ _ X X' E)|].
    apply (LRC_conv _ _ _ _ _ _ X X' E). exact (LRC_tmsym _ _ _ _ _ _ X H).
  - destruct V as [V H]. split; [exact (IH _ _ V) | exact H].
Qed.

Lemma VSubEqC_refl_r D s s' G : haspred D Pc -> VSubEqC D s s' G -> VSubEqC D s' s' G.
Proof. intros Hp V. apply (VSubEqC_refl_l _ _ s). apply VSubEqC_sym; assumption. Qed.

Lemma VSubEqC_ext D s s' G A k a a' P :
  VSubEqC D s s' G -> LRC D (subst s A) k P -> pEq P (subst s' A) -> pTmEq P a a' ->
  VSubEqC D (scons a s) (scons a' s') (evar A k :: G).
Proof. intros V X E H. cbn. split; [exact V|]. exists P. repeat split; assumption. Qed.

(** ** The bridge to layer e *)

Lemma e_pair D T T' a a' k : haspred D Pe -> tyeq D T T' k -> tmeq D a a' T k ->
  exists P P', LRl (rank k) D T k P /\ LRl (rank k) D T' k P' /\ pEq P T' /\ pTmEq P a a'.
Proof.
  intros Hp ET Ea. pose proof (tyeq_wf _ _ _ _ ET) as Hw.
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ ET D tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as (P & Q & X & Y & E). rewrite !subst_id in X, Y, E.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ Ea D tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as (P1 & X1 & _ & H1). rewrite !subst_id in X1. rewrite !subst_id in H1.
  exists P, Q. split; [exact X|]. split; [exact Y|]. split; [exact E|].
  apply (LRl_irrel _ _ _ _ _ _ X1 X). exact H1.
Qed.

Lemma VSubEqC_e D s s' G : wf D -> haspred D Pc -> VSubEqC D s s' G -> VSubEq (erestr Pe :: D) s s' G.
Proof.
  intros Hw Hp. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & E & H)]]. split; [exact (IH _ _ V)|].
    apply e_pair; [apply hp_here | apply e_tyeq; exact (LRC_pEq _ _ _ _ _ X E) | apply e_tmeq; exact (LRC_pTmEq _ _ _ _ _ _ X H)].
  - destruct V as [V H]. split; [exact (IH _ _ V)|]. destruct Q; [apply hp_erase|]; apply hp_here.
Qed.

Section Subst.
  Variables (D : ctx) (s s' : nat -> tm) (Hw : wf D) (Hp : haspred D Pc).

  Let Hwe : wf (erestr Pe :: D) := wf_restr _ _ Hw.

  Lemma subst_isty_c G A k : isty G A k -> VSubEqC D s s' G ->
    isty D (subst s A) k /\ tyeq D (subst s A) (subst s' A) k.
  Proof.
    intros HA V. destruct (proj1 (proj2 fundamental) _ _ _ HA _ s s' Hwe (hp_here _ _) (VSubEqC_e _ _ _ _ Hw Hp V))
      as (P & X & E).
    split; [exact (c_isty _ _ _ Hp Hw (proj2 (proj2 (LRl_wf _ _ _ _ _ X)))) | exact (c_tyeq _ _ _ _ Hp Hw (LRl_escEq _ _ _ _ _ _ X E))].
  Qed.

  Lemma subst_tyeq_c G A B k : tyeq G A B k -> VSubEqC D s s' G -> tyeq D (subst s A) (subst s' B) k.
  Proof.
    intros HA V. destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ HA _ s s' Hwe (hp_here _ _) (VSubEqC_e _ _ _ _ Hw Hp V))
      as (P & Q & X & Y & E).
    exact (c_tyeq _ _ _ _ Hp Hw (LRl_escEq _ _ _ _ _ _ X E)).
  Qed.

  Lemma VSubEqC_e2 G : VSubEqC D s s' G -> VSubEq (erestr Pe :: D) s s' (erestr Pe :: G).
  Proof. intros V. split; [exact (VSubEqC_e _ _ _ _ Hw Hp V) | apply hp_here]. Qed.

  (** Judgements under [¶e]. *)
  Lemma subst_e_isty G A k : isty (erestr Pe :: G) A k -> VSubEqC D s s' G ->
    isty (erestr Pe :: D) (subst s A) k /\ tyeq (erestr Pe :: D) (subst s A) (subst s' A) k.
  Proof.
    intros HA V. destruct (proj1 (proj2 fundamental) _ _ _ HA _ s s' Hwe (hp_here _ _) (VSubEqC_e2 _ V)) as (P & X & E).
    split; [exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))) | exact (LRl_escEq _ _ _ _ _ _ X E)].
  Qed.

  Lemma subst_e_tmeq G t u A k : tmeq (erestr Pe :: G) t u A k -> VSubEqC D s s' G ->
    tmeq (erestr Pe :: D) (subst s t) (subst s' u) (subst s A) k.
  Proof.
    intros H V. destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ H _ s s' Hwe (hp_here _ _) (VSubEqC_e2 _ V))
      as (P & X & _ & E). exact (LRl_escTmEq _ _ _ _ _ _ _ X E).
  Qed.

  Lemma subst_e_typ G t A k : typ (erestr Pe :: G) t A k -> VSubEqC D s s' G ->
    typ (erestr Pe :: D) (subst s t) (subst s A) k /\ tmeq (erestr Pe :: D) (subst s t) (subst s' t) (subst s A) k.
  Proof.
    intros H V. destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ H _ s s' Hwe (hp_here _ _) (VSubEqC_e2 _ V))
      as (P & X & _ & E).
    split; [exact (LRl_escTm _ _ _ _ _ _ X (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X E))) | exact (LRl_escTmEq _ _ _ _ _ _ _ X E)].
  Qed.

  (** Packs of substituted types. *)
  Lemma ty_pack_c G A k : isty G A k -> VSubEqC D s s' G ->
    exists P, LRC D (subst s A) k P /\ pEq P (subst s' A).
  Proof.
    intros HA V. destruct (subst_isty_c _ _ _ HA V) as [Hi E].
    destruct (packability _ _ _ Hp Hi) as [P X]. exists P. split; [exact X | exact (LRC_pEq_complete _ _ _ _ X _ E)].
  Qed.

  Lemma tyeq_pack_c G A B k : tyeq G A B k -> VSubEqC D s s' G ->
    exists P, LRC D (subst s A) k P /\ pEq P (subst s' B).
  Proof.
    intros HAB V. pose proof (subst_tyeq_c _ _ _ _ HAB V) as E.
    destruct (packability _ _ _ Hp (proj1 (c_tyeq_isty _ _ _ _ Hp E))) as [P X].
    exists P. split; [exact X | exact (LRC_pEq_complete _ _ _ _ X _ E)].
  Qed.
End Subst.

(** ** Valid judgements *)

Definition VTmEqC (G : ctx) (t u A : tm) (k : kind) : Prop :=
  ~ haspred G Pe -> forall D s s', wf D -> haspred D Pc -> VSubEqC D s s' G ->
    exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' u).

Definition VTmC (G : ctx) (t A : tm) (k : kind) : Prop := VTmEqC G t t A k.

(** Results at a given pack. *)
Lemma VTmEqC_at G t u A k D s s' P : VTmEqC G t u A k -> ~ haspred G Pe -> wf D -> haspred D Pc ->
  VSubEqC D s s' G -> LRC D (subst s A) k P -> pTmEq P (subst s t) (subst s' u).
Proof.
  intros V Hn Hw Hp Vs X. destruct (V Hn D s s' Hw Hp Vs) as (P0 & X0 & _ & H).
  apply (LRC_irrel _ _ _ _ X0 _ X). exact H.
Qed.

Lemma VTmEqC_typ_l G t u A k D s s' : VTmEqC G t u A k -> ~ haspred G Pe -> wf D -> haspred D Pc ->
  VSubEqC D s s' G -> typ D (subst s t) (subst s A) k.
Proof.
  intros V Hn Hw Hp Vs. destruct (V Hn D s s' Hw Hp Vs) as (P0 & X0 & _ & H).
  exact (LRC_pTm _ _ _ _ _ X0 (proj1 (LRC_pTmEq_pTm _ _ _ _ X0 _ _ H))).
Qed.

Lemma VTmEqC_tmeq G t u A k D s s' : VTmEqC G t u A k -> ~ haspred G Pe -> wf D -> haspred D Pc ->
  VSubEqC D s s' G -> tmeq D (subst s t) (subst s' u) (subst s A) k.
Proof.
  intros V Hn Hw Hp Vs. destruct (V Hn D s s' Hw Hp Vs) as (P0 & X0 & _ & H).
  exact (LRC_pTmEq _ _ _ _ _ _ X0 H).
Qed.
