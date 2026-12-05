(** * Validity for the layer-e relation.

    A judgement is valid when every pair of reducibly equal substitutions
    into a context that proves [¶e] sends it to a reducible one. Validity
    is a [Prop]; families of packs are chosen canonically ([canon]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReWk NLReRefl
  NLReConv NLReAnti.

(** ** The relation at a level: summary of its properties *)

Lemma LRl_tmrefl l G A k P t : LRl l G A k P -> pTm P t -> pTmEq P t t.
Proof.
  intros X; destruct l; cbn in X; eapply LR_tmrefl; try exact X; [intros; contradiction | apply LRl_tyrefl].
Qed.

Lemma LRl_pTmEq_pTm l G A k P t u : LRl l G A k P -> pTmEq P t u -> pTm P t /\ pTm P u.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq_pTm; exact X. Qed.

Lemma LRl_wf l G A k P : LRl l G A k P -> wf G /\ haspred G Pe /\ isty G A k.
Proof. intros X; destruct l; cbn in X; eapply LR_wf; exact X. Qed.

Lemma LRl_escTm l G A k P t : LRl l G A k P -> pTm P t -> typ G t A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTm; exact X. Qed.

Lemma LRl_escTmEq l G A k P t u : LRl l G A k P -> pTmEq P t u -> tmeq G t u A k.
Proof. intros X; destruct l; cbn in X; eapply LR_pTmEq; exact X. Qed.

Lemma LRl_escEq l G A k P B : LRl l G A k P -> pEq P B -> tyeq G A B k.
Proof. intros X; destruct l; cbn in X; eapply LR_pEq; exact X. Qed.

Lemma LRl_irrel l G A k P P' : LRl l G A k P -> LRl l G A k P' -> PackEq P P'.
Proof. intros X Y; destruct l; cbn in X, Y; eapply LR_irrel; eassumption. Qed.

Definition shift (s : nat -> tm) : nat -> tm := fun n => s (S n).

Lemma lookup_nth_both :
  (forall G n A k, lookup G n A k -> nth_ty G n = Some (A, k)) /\
  (forall G n A k, clookup G n A k -> nth_ty G n = Some (A, k)).
Proof.
  apply look_mut; intros; cbn; try reflexivity;
    repeat match goal with H : nth_ty _ _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

Lemma lookup_nth G n A k : lookup G n A k -> nth_ty G n = Some (A, k).
Proof. exact (proj1 lookup_nth_both G n A k). Qed.

(** ** Substitutions *)

Definition VEnt (D : ctx) (s s' : nat -> tm) (A : tm) (k : kind) : Prop :=
  exists P P', LRl (rank k) D (subst (shift s) A) k P /\ LRl (rank k) D (subst (shift s') A) k P' /\
               pEq P (subst (shift s') A) /\ pTmEq P (s 0) (s' 0).

(** Valid substitutions. Behind a [♭]-lock only the crisply accessible
    variables are constrained ([VSubEqC]): the crisp ones, and all of them
    when the context proves [¶c] (or behind a [♯]-lock). *)
Fixpoint VSubEq (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubEq D (shift s) (shift s') G /\ VEnt D s s' A k
  | ecrisp A k :: G => VSubEq D (shift s) (shift s') G /\ VEnt D s s' A k
  | erestr Q :: G => VSubEq D s s' G /\ haspred D Q
  | elock Msharp :: G => VSubEq D s s' G
  | elock Mflat :: G => if hasp G Pc then VSubEq D s s' G else VSubEqC D s s' G
  end
with VSubEqC (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubEqC D (shift s) (shift s') G
  | ecrisp A k :: G => VSubEqC D (shift s) (shift s') G /\ VEnt D s s' A k
  | erestr Q :: G => VSubEqC D s s' G /\ haspred D Q
  | elock Msharp :: G => VSubEq D s s' G
  | elock Mflat :: G => VSubEqC D s s' G
  end.

Lemma haspred_hasPc G Q : haspred G Q -> hasp G Pc = true.
Proof. intros H. apply hasp_haspred. destruct Q; [exact H | apply hp_erase; exact H]. Qed.

Lemma VSubEq_haspred D s s' G Q : VSubEq D s s' G -> haspred G Q -> haspred D Q.
Proof.
  intros V H. revert s s' V. induction H; intros s s' V; cbn in V;
    first [ exact (proj2 V) | exact (IHhaspred _ _ (proj1 V)) | apply hp_erase; exact (IHhaspred _ _ V) | idtac ].
  destruct m; [| exact (IHhaspred _ _ V)].
  rewrite (haspred_hasPc _ _ H) in V. exact (IHhaspred _ _ V).
Qed.

Lemma VEnt_refl_l D s s' A k : VEnt D s s' A k -> VEnt D s s A k.
Proof.
  intros [P [P' (X & X' & E & H)]]. exists P, P. split; [exact X|]. split; [exact X|].
  split; [exact (LRl_tyrefl _ _ _ _ _ X)|].
  apply (LRl_tmrefl _ _ _ _ _ _ X). exact (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H)).
Qed.

Lemma VEnt_sym D s s' A k : VEnt D s s' A k -> VEnt D s' s A k.
Proof.
  intros [P [P' (X & X' & E & H)]]. exists P', P. split; [assumption|]. split; [assumption|].
  split; [exact (LRl_tysym _ _ _ _ _ _ _ X X' E)|].
  apply (LRl_conv _ _ _ _ _ _ _ X X' E). exact (LRl_tmsym _ _ _ _ _ _ _ X H).
Qed.

Lemma VSubEq_refl_both D G : forall s s',
  (VSubEq D s s' G -> VSubEq D s s G) /\ (VSubEqC D s s' G -> VSubEqC D s s G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_refl_l _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_refl_l _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_refl_l _ _ _ _ _ E)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_refl_l D s s' G : VSubEq D s s' G -> VSubEq D s s G.
Proof. exact (proj1 (VSubEq_refl_both D G s s')). Qed.

Lemma VSubEq_sym_both D G : forall s s',
  (VSubEq D s s' G -> VSubEq D s' s G) /\ (VSubEqC D s s' G -> VSubEqC D s' s G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_sym _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_sym _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_sym _ _ _ _ _ E)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_sym D s s' G : VSubEq D s s' G -> VSubEq D s' s G.
Proof. exact (proj1 (VSubEq_sym_both D G s s')). Qed.

Lemma VSubEq_refl_r D s s' G : VSubEq D s s' G -> VSubEq D s' s' G.
Proof. intros V. apply (VSubEq_refl_l _ _ s). apply VSubEq_sym. exact V. Qed.

(** A full substitution is also a crisp one. *)
Lemma VSubEq_C_both D G : forall s s', (VSubEq D s s' G -> VSubEqC D s s' G) /\ (VSubEqC D s s' G -> VSubEqC D s s' G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V; try exact V.
  - exact (proj1 (IH _ _) (proj1 V)).
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact V].
Qed.

Lemma VSubEq_C D s s' G : VSubEq D s s' G -> VSubEqC D s s' G.
Proof. exact (proj1 (VSubEq_C_both D G s s')). Qed.

Lemma VSubEq_lock m D s s' G : VSubEq D s s' G -> VSubEq D s s' (elock m :: G).
Proof. intros V. destruct m; cbn; [destruct (hasp G Pc); [exact V | exact (VSubEq_C _ _ _ _ V)] | exact V]. Qed.

Lemma shift_ren r s : (fun n => ren r (shift s n)) = shift (fun n => ren r (s n)).
Proof. reflexivity. Qed.

Lemma VEnt_wk E r D s s' A k : wren E r D -> VEnt D s s' A k ->
  VEnt E (fun n => ren r (s n)) (fun n => ren r (s' n)) A k.
Proof.
  intros w [P [P' (X & X' & Eq & H)]].
  destruct (LRl_wk _ _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
  destruct (LRl_wk _ _ _ _ _ X' _ _ w) as [P1' [X1' _]].
  rewrite ren_subst in X1, X1'. exists P1, P1'. split; [assumption|]. split; [assumption|].
  split; [| apply W3; exact H]. specialize (W1 _ Eq). rewrite ren_subst in W1. exact W1.
Qed.

Lemma VSubEq_wk_both E r D G : wren E r D -> forall s s',
  (VSubEq D s s' G -> VSubEq E (fun n => ren r (s n)) (fun n => ren r (s' n)) G) /\
  (VSubEqC D s s' G -> VSubEqC E (fun n => ren r (s n)) (fun n => ren r (s' n)) G).
Proof.
  intros w. induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_wk _ _ _ _ _ _ _ w Ee)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_wk _ _ _ _ _ _ _ w Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_wk _ _ _ _ _ _ _ w Ee)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_wk E r D s s' G : wren E r D -> VSubEq D s s' G ->
  VSubEq E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof. intros w. exact (proj1 (VSubEq_wk_both E r D G w s s')). Qed.

(** Variables: by the accessibility judgement. *)
Lemma VEnt_var D s s' A k : VEnt D s s' A k ->
  exists P, LRl (rank k) D (subst s (wk A)) k P /\ pEq P (subst s' (wk A)) /\ pTmEq P (s 0) (s' 0).
Proof.
  intros [P [P' (X & X' & Eq & H)]]. unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
Qed.

Definition VSI (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  if hasp G Pc then VSubEq D s s' G else VSubEqC D s s' G.

Lemma VSI_there D s s' B k G : VSI D s s' (evar B k :: G) -> VSI D (shift s) (shift s') G.
Proof. unfold VSI; cbn. destruct (hasp G Pc); intros V; [exact (proj1 V) | exact V]. Qed.
Lemma VSI_cthere D s s' B k G : VSI D s s' (ecrisp B k :: G) -> VSI D (shift s) (shift s') G.
Proof. unfold VSI; cbn. destruct (hasp G Pc); intros V; exact (proj1 V). Qed.
Lemma VSI_cent D s s' A k G : VSI D s s' (ecrisp A k :: G) -> VEnt D s s' A k.
Proof. unfold VSI; cbn. destruct (hasp G Pc); intros V; exact (proj2 V). Qed.
Lemma VSI_restr D s s' P G : VSI D s s' (erestr P :: G) -> VSI D s s' G.
Proof.
  unfold VSI. rewrite (haspred_hasPc _ _ (hp_here P G)). cbn. intros V.
  destruct (hasp G Pc); [exact (proj1 V) | exact (VSubEq_C _ _ _ _ (proj1 V))].
Qed.
Lemma VSI_flat D s s' G : VSI D s s' (elock Mflat :: G) -> VSI D s s' G.
Proof. unfold VSI; cbn. destruct (hasp G Pc); intros V; exact V. Qed.
Lemma VSI_sharp D s s' G : VSI D s s' (elock Msharp :: G) -> VSubEq D s s' G.
Proof. unfold VSI; cbn. destruct (hasp G Pc); intros V; exact V. Qed.
Lemma VSI_phase D s s' G : haspred G Pc -> VSI D s s' G -> VSubEq D s s' G.
Proof. unfold VSI. intros H. rewrite (proj2 (hasp_haspred _ _) H). exact (fun V => V). Qed.

Lemma VSubEq_var_both :
  (forall G n A k, lookup G n A k -> forall D s s', VSubEq D s s' G ->
     exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)) /\
  (forall G n A k, clookup G n A k -> forall D s s', VSI D s s' G ->
     exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)).
Proof.
  apply look_mut; intros.
  - exact (VEnt_var _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (proj1 H0)).
  - exact (VEnt_var _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ H0).
  - exact (H _ _ _ H0).
  - exact (VEnt_var _ _ _ _ _ (VSI_cent _ _ _ _ _ _ H)).
  - destruct (H _ _ _ (VSI_there _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - destruct (H _ _ _ (VSI_cthere _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (VSI_restr _ _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_flat _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_sharp _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_phase _ _ _ _ h H0)).
Qed.

Lemma VSubEq_var D s s' G n A k : VSubEq D s s' G -> lookup G n A k ->
  exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n).
Proof. intros V H. exact (proj1 VSubEq_var_both _ _ _ _ H _ _ _ V). Qed.

(** ** Valid judgements *)

Definition VTy (G : ctx) (A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
    exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A).

Definition VTyEq (G : ctx) (A B : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
    exists P Q, LRl (rank k) D (subst s A) k P /\ LRl (rank k) D (subst s B) k Q /\ pEq P (subst s' B).

Definition VTm (G : ctx) (t A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
    exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' t).

Definition VTmEq (G : ctx) (t u A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VSubEq D s s' G ->
    exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' u).
