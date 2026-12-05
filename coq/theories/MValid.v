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

Lemma lookup_nth_both2 :
  (forall G n A k, lookup G n A k -> nth_ty G n = Some (A, k)) /\
  (forall G n A k, clookup G n A k -> nth_ty G n = Some (A, k)).
Proof.
  apply look_mut; intros; cbn; try reflexivity;
    repeat match goal with H : nth_ty _ _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

Lemma lookup_nth2 G n A k : lookup G n A k -> nth_ty G n = Some (A, k).
Proof. exact (proj1 lookup_nth_both2 G n A k). Qed.

(** ** Substitutions *)

Definition VEnt2 (D : ctx) (s s' : nat -> tm) (A : tm) (k : kind) : Prop :=
  exists P P', LRl2 (rank k) D (subst (shift2 s) A) k P /\ LRl2 (rank k) D (subst (shift2 s') A) k P' /\
               pEq P (subst (shift2 s') A) /\ pTmEq P (s 0) (s' 0).

(** Valid substitutions. Behind a [♭]-lock only the crisply accessible
    variables are constrained ([VSubEqC2]): the crisp ones, and all of them
    when the context proves [¶c] (or behind a [♯]-lock). *)
Fixpoint VSubEq2 (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubEq2 D (shift2 s) (shift2 s') G /\ VEnt2 D s s' A k
  | ecrisp A k :: G => VSubEq2 D (shift2 s) (shift2 s') G /\ VEnt2 D s s' A k
  | erestr Q :: G => VSubEq2 D s s' G /\ haspred D Q
  | elock Msharp :: G => VSubEq2 D s s' G
  | elock Mflat :: G => if hasp G Pc then VSubEq2 D s s' G else VSubEqC2 D s s' G
  end
with VSubEqC2 (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubEqC2 D (shift2 s) (shift2 s') G
  | ecrisp A k :: G => VSubEqC2 D (shift2 s) (shift2 s') G /\ VEnt2 D s s' A k
  | erestr Q :: G => VSubEqC2 D s s' G /\ haspred D Q
  | elock Msharp :: G => VSubEq2 D s s' G
  | elock Mflat :: G => VSubEqC2 D s s' G
  end.

Lemma haspred_hasPc2 G Q : haspred G Q -> hasp G Pc = true.
Proof. intros H. apply hasp_haspred. destruct Q; [exact H | apply hp_erase; exact H]. Qed.

Lemma VSubEq_haspred2 D s s' G Q : VSubEq2 D s s' G -> haspred G Q -> haspred D Q.
Proof.
  intros V H. revert s s' V. induction H; intros s s' V; cbn in V;
    first [ exact (proj2 V) | exact (IHhaspred _ _ (proj1 V)) | apply hp_erase; exact (IHhaspred _ _ V) | idtac ].
  destruct m; [| exact (IHhaspred _ _ V)].
  rewrite (haspred_hasPc2 _ _ H) in V. exact (IHhaspred _ _ V).
Qed.

Lemma VEnt_refl_l2 D s s' A k : VEnt2 D s s' A k -> VEnt2 D s s A k.
Proof.
  intros [P [P' (X & X' & E & H)]]. exists P, P. split; [exact X|]. split; [exact X|].
  split; [exact (LRl_tyrefl2 _ _ _ _ _ X)|].
  apply (LRl_tmrefl2 _ _ _ _ _ _ X). exact (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H)).
Qed.

Lemma VEnt_sym2 D s s' A k : VEnt2 D s s' A k -> VEnt2 D s' s A k.
Proof.
  intros [P [P' (X & X' & E & H)]]. exists P', P. split; [assumption|]. split; [assumption|].
  split; [exact (LRl_tysym2 _ _ _ _ _ _ _ X X' E)|].
  apply (LRl_conv2 _ _ _ _ _ _ _ X X' E). exact (LRl_tmsym2 _ _ _ _ _ _ _ X H).
Qed.

Lemma VSubEq_refl_both2 D G : forall s s',
  (VSubEq2 D s s' G -> VSubEq2 D s s G) /\ (VSubEqC2 D s s' G -> VSubEqC2 D s s G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_refl_l2 _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_refl_l2 _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_refl_l2 _ _ _ _ _ E)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_refl_l2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s s G.
Proof. exact (proj1 (VSubEq_refl_both2 D G s s')). Qed.

Lemma VSubEq_sym_both2 D G : forall s s',
  (VSubEq2 D s s' G -> VSubEq2 D s' s G) /\ (VSubEqC2 D s s' G -> VSubEqC2 D s' s G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_sym2 _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_sym2 _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_sym2 _ _ _ _ _ E)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_sym2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s' s G.
Proof. exact (proj1 (VSubEq_sym_both2 D G s s')). Qed.

Lemma VSubEq_refl_r2 D s s' G : VSubEq2 D s s' G -> VSubEq2 D s' s' G.
Proof. intros V. apply (VSubEq_refl_l2 _ _ s). apply VSubEq_sym2. exact V. Qed.

(** A full substitution is also a crisp one. *)
Lemma VSubEq_C_both2 D G : forall s s', (VSubEq2 D s s' G -> VSubEqC2 D s s' G) /\ (VSubEqC2 D s s' G -> VSubEqC2 D s s' G).
Proof.
  induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V; try exact V.
  - exact (proj1 (IH _ _) (proj1 V)).
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact V].
Qed.

Lemma VSubEq_C2 D s s' G : VSubEq2 D s s' G -> VSubEqC2 D s s' G.
Proof. exact (proj1 (VSubEq_C_both2 D G s s')). Qed.

Lemma VSubEq_lock2 m D s s' G : VSubEq2 D s s' G -> VSubEq2 D s s' (elock m :: G).
Proof. intros V. destruct m; cbn; [destruct (hasp G Pc); [exact V | exact (VSubEq_C2 _ _ _ _ V)] | exact V]. Qed.

Lemma shift_ren2 r s : (fun n => ren r (shift2 s n)) = shift2 (fun n => ren r (s n)).
Proof. reflexivity. Qed.

Lemma VEnt_wk2 E r D s s' A k : wren E r D -> VEnt2 D s s' A k ->
  VEnt2 E (fun n => ren r (s n)) (fun n => ren r (s' n)) A k.
Proof.
  intros w [P [P' (X & X' & Eq & H)]].
  destruct (LRl_wk2 _ _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
  destruct (LRl_wk2 _ _ _ _ _ X' _ _ w) as [P1' [X1' _]].
  rewrite ren_subst in X1, X1'. exists P1, P1'. split; [assumption|]. split; [assumption|].
  split; [| apply W3; exact H]. specialize (W1 _ Eq). rewrite ren_subst in W1. exact W1.
Qed.

Lemma VSubEq_wk_both2 E r D G : wren E r D -> forall s s',
  (VSubEq2 D s s' G -> VSubEq2 E (fun n => ren r (s n)) (fun n => ren r (s' n)) G) /\
  (VSubEqC2 D s s' G -> VSubEqC2 E (fun n => ren r (s n)) (fun n => ren r (s' n)) G).
Proof.
  intros w. induction G as [|[A k|Q|A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact I.
  - exact I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_wk2 _ _ _ _ _ _ _ w Ee)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEnt_wk2 _ _ _ _ _ _ _ w Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _) V) | exact (VEnt_wk2 _ _ _ _ _ _ _ w Ee)].
  - destruct (hasp G Pc); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubEq_wk2 E r D s s' G : wren E r D -> VSubEq2 D s s' G ->
  VSubEq2 E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof. intros w. exact (proj1 (VSubEq_wk_both2 E r D G w s s')). Qed.

(** Variables: by the accessibility judgement. *)
Lemma VEnt_var2 D s s' A k : VEnt2 D s s' A k ->
  exists P, LRl2 (rank k) D (subst s (wk A)) k P /\ pEq P (subst s' (wk A)) /\ pTmEq P (s 0) (s' 0).
Proof.
  intros [P [P' (X & X' & Eq & H)]]. unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
Qed.

Definition VSI2 (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  if hasp G Pc then VSubEq2 D s s' G else VSubEqC2 D s s' G.

Lemma VSI_there2 D s s' B k G : VSI2 D s s' (evar B k :: G) -> VSI2 D (shift2 s) (shift2 s') G.
Proof. unfold VSI2; cbn. destruct (hasp G Pc); intros V; [exact (proj1 V) | exact V]. Qed.
Lemma VSI_cthere2 D s s' B k G : VSI2 D s s' (ecrisp B k :: G) -> VSI2 D (shift2 s) (shift2 s') G.
Proof. unfold VSI2; cbn. destruct (hasp G Pc); intros V; exact (proj1 V). Qed.
Lemma VSI_cent2 D s s' A k G : VSI2 D s s' (ecrisp A k :: G) -> VEnt2 D s s' A k.
Proof. unfold VSI2; cbn. destruct (hasp G Pc); intros V; exact (proj2 V). Qed.
Lemma VSI_restr2 D s s' P G : VSI2 D s s' (erestr P :: G) -> VSI2 D s s' G.
Proof.
  unfold VSI2. rewrite (haspred_hasPc2 _ _ (hp_here P G)). cbn. intros V.
  destruct (hasp G Pc); [exact (proj1 V) | exact (VSubEq_C2 _ _ _ _ (proj1 V))].
Qed.
Lemma VSI_flat2 D s s' G : VSI2 D s s' (elock Mflat :: G) -> VSI2 D s s' G.
Proof. unfold VSI2; cbn. destruct (hasp G Pc); intros V; exact V. Qed.
Lemma VSI_sharp2 D s s' G : VSI2 D s s' (elock Msharp :: G) -> VSubEq2 D s s' G.
Proof. unfold VSI2; cbn. destruct (hasp G Pc); intros V; exact V. Qed.
Lemma VSI_phase2 D s s' G : haspred G Pc -> VSI2 D s s' G -> VSubEq2 D s s' G.
Proof. unfold VSI2. intros H. rewrite (proj2 (hasp_haspred _ _) H). exact (fun V => V). Qed.

Lemma VSubEq_var_both2 :
  (forall G n A k, lookup G n A k -> forall D s s', VSubEq2 D s s' G ->
     exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)) /\
  (forall G n A k, clookup G n A k -> forall D s s', VSI2 D s s' G ->
     exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)).
Proof.
  apply look_mut; intros.
  - exact (VEnt_var2 _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (proj1 H0)).
  - exact (VEnt_var2 _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ H0).
  - exact (H _ _ _ H0).
  - exact (VEnt_var2 _ _ _ _ _ (VSI_cent2 _ _ _ _ _ _ H)).
  - destruct (H _ _ _ (VSI_there2 _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - destruct (H _ _ _ (VSI_cthere2 _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (VSI_restr2 _ _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_flat2 _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_sharp2 _ _ _ _ H0)).
  - exact (H _ _ _ (VSI_phase2 _ _ _ _ h H0)).
Qed.

Lemma VSubEq_var2 D s s' G n A k : VSubEq2 D s s' G -> lookup G n A k ->
  exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n).
Proof. intros V H. exact (proj1 VSubEq_var_both2 _ _ _ _ H _ _ _ V). Qed.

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
