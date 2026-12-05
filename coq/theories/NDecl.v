(** * Declarative facts used by the normalisation proof. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen.

(** ** Every judgement has a well-formed context. *)

Lemma wf_inv_var G A k : wf (evar A k :: G) -> wf G /\ isty G A k.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_inv_restr G P : wf (erestr P :: G) -> wf G.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_inv_crisp G A k : wf (ecrisp A k :: G) -> wf G /\ isty (elock Mflat :: G) A k.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_inv_lock G m : wf (elock m :: G) -> wf G.
Proof. intros H; inversion H; subst; auto. Qed.

Theorem ctx_wf :
  (forall G, wf G -> wf G) /\
  (forall G A k, isty G A k -> wf G) /\
  (forall G t A k, typ G t A k -> wf G) /\
  (forall G A B k, tyeq G A B k -> wf G) /\
  (forall G a b A k, tmeq G a b A k -> wf G).
Proof.
  apply igtt_mut; intros; auto;
    repeat match goal with
           | H : wf (evar _ _ :: _) |- _ => apply wf_inv_var in H as [? ?]
           | H : wf (erestr _ :: _) |- _ => apply wf_inv_restr in H
           | H : wf (ecrisp _ _ :: _) |- _ => apply wf_inv_crisp in H as [? ?]
           | H : wf (elock _ :: _) |- _ => apply wf_inv_lock in H
           end;
    try assumption;
    try (constructor; assumption);
    try (constructor; [assumption | assumption]).
Qed.

Lemma isty_wf G A k : isty G A k -> wf G. Proof. apply ctx_wf. Qed.
Lemma typ_wf G t A k : typ G t A k -> wf G. Proof. apply ctx_wf. Qed.
Lemma tyeq_wf G A B k : tyeq G A B k -> wf G. Proof. apply ctx_wf. Qed.
Lemma tmeq_wf G a b A k : tmeq G a b A k -> wf G. Proof. apply ctx_wf. Qed.

(** ** Renamings *)

Lemma wren_id G : wf G -> wren G (fun n => n) G.
Proof.
  intros H. repeat split; auto; intros n A k Hl; rewrite ren_id; assumption.
Qed.

Lemma wren_comp D E G r s : wren E s D -> wren D r G -> wren E (fun n => s (r n)) G.
Proof.
  intros (Hw & Hl & Hp & Hc) (_ & Hl' & Hp' & Hc'). repeat split; auto.
  - intros n A k H. rewrite <- ren_ren. apply Hl, Hl', H.
  - intros n A k H. rewrite <- ren_ren. apply Hc, Hc', H.
Qed.

Lemma wren_wk1 G B k : wf (evar B k :: G) -> wren (evar B k :: G) S G.
Proof.
  intros H. repeat split; auto.
  - intros n A k' Hl. apply look_there. assumption.
  - intros P HP. constructor. assumption.
  - intros n A k' Hl. apply cl_there. assumption.
Qed.

(** Weakening by a crisp variable. *)
Lemma wren_wkc G B k : wf (ecrisp B k :: G) -> wren (ecrisp B k :: G) S G.
Proof.
  intros H. repeat split; auto.
  - intros n A k' Hl. apply look_cthere. assumption.
  - intros P HP. constructor. assumption.
  - intros n A k' Hl. apply cl_cthere. assumption.
Qed.

Lemma wren_wkr G P : wf G -> wren (erestr P :: G) (fun n => n) G.
Proof.
  intros H. repeat split.
  - constructor; assumption.
  - intros n A k Hl. rewrite ren_id. constructor. assumption.
  - intros Q HQ. apply hp_restr. assumption.
  - intros n A k Hl. rewrite ren_id. constructor. assumption.
Qed.

(** ** Locks *)

(** Adding a [♯]-lock (the unit [1 ⇒ ♯]). *)
Lemma wren_sharp_in G : wf G -> wren (elock Msharp :: G) (fun n => n) G.
Proof.
  intros H. repeat split.
  - constructor; assumption.
  - intros n A k Hl. rewrite ren_id. constructor. assumption.
  - intros Q HQ. constructor. assumption.
  - intros n A k Hl. rewrite ren_id. constructor. apply clookup_lookup. assumption.
Qed.

(** Removing a [♭]-lock (the counit [♭ ⇒ 1]). *)
Lemma wren_flat_out G : wf G -> wren G (fun n => n) (elock Mflat :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (elock Mflat :: G) n A k -> lookup G n A k).
  { intros n A k Hn. inversion Hn; subst. apply clookup_lookup. assumption. }
  repeat split.
  - assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc].
    + apply cl_phase; [auto | eapply haspred_lock_inv; eassumption].
    + exact Hc.
Qed.

(** Under a phase, a [♭]-lock hides nothing. *)
Lemma wren_flat_in_phase G : wf G -> haspred G Pc -> wren (elock Mflat :: G) (fun n => n) G.
Proof.
  intros H HP. repeat split.
  - constructor; assumption.
  - intros n A k Hl. rewrite ren_id. constructor. apply cl_phase; assumption.
  - intros Q HQ. constructor. assumption.
  - intros n A k Hl. rewrite ren_id. constructor. assumption.
Qed.

(** Lock composition: the outer lock wins. *)
Lemma wren_flat_sharp G : wf G -> wren (elock Mflat :: elock Msharp :: G) (fun n => n) (elock Msharp :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (elock Msharp :: G) n A k -> lookup (elock Mflat :: elock Msharp :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. apply look_flat. apply cl_sharp. assumption. }
  repeat split.
  - repeat constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. constructor. assumption.
  - intros n A k Hn. rewrite ren_id. apply cl_flat. assumption.
Qed.

Lemma wren_sharp_flat G : wf G -> wren (elock Mflat :: G) (fun n => n) (elock Msharp :: elock Mflat :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (elock Msharp :: elock Mflat :: G) n A k -> lookup (elock Mflat :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. assumption. }
  repeat split.
  - constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc].
    + apply cl_phase; [auto | eapply haspred_lock_inv; eassumption].
    + cbn in Hc. inversion Hc; subst. apply cl_flat. assumption.
Qed.

Lemma wren_flat_flat G : wf G -> wren (elock Mflat :: G) (fun n => n) (elock Mflat :: elock Mflat :: G).
Proof.
  intros H.
  assert (Hc0 : forall n A k, clookup (elock Mflat :: G) n A k -> clookup G n A k \/ (lookup (elock Mflat :: G) n A k /\ haspred G Pc)).
  { intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc]; [right; split; [exact L | eapply haspred_lock_inv; eassumption] | left; exact Hc]. }
  assert (Hl : forall n A k, lookup (elock Mflat :: elock Mflat :: G) n A k -> lookup (elock Mflat :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. destruct (Hc0 _ _ _ H1) as [Hc | [L HP]]; [apply look_flat; exact Hc | exact L]. }
  repeat split.
  - constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc].
    + apply cl_phase; [auto | eapply haspred_lock_inv; eassumption].
    + cbn in Hc. destruct (Hc0 _ _ _ Hc) as [Hc' | [L HP]]; [apply cl_flat; exact Hc' | apply cl_phase; [exact L | constructor; exact HP]].
Qed.

Lemma wren_flat_dup G : wf G -> wren (elock Mflat :: elock Mflat :: G) (fun n => n) (elock Mflat :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (elock Mflat :: G) n A k -> lookup (elock Mflat :: elock Mflat :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. apply look_flat. apply cl_flat. assumption. }
  repeat split.
  - repeat constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. constructor. assumption.
  - intros n A k Hn. rewrite ren_id. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc].
    + apply cl_phase; [auto | constructor; exact HP].
    + apply cl_flat. apply cl_flat. exact Hc.
Qed.

Lemma wren_sharp_sharp G : wf G -> wren (elock Msharp :: G) (fun n => n) (elock Msharp :: elock Msharp :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (elock Msharp :: elock Msharp :: G) n A k -> lookup (elock Msharp :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. assumption. }
  repeat split.
  - constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | Hc].
    + apply cl_phase; [auto | eapply haspred_lock_inv; eassumption].
    + cbn in Hc. apply cl_sharp. inversion Hc; subst. assumption.
Qed.

(** Discharging a restriction that already holds is a renaming. *)
Lemma wren_discharge G P : wf G -> haspred G P -> wren G (fun n => n) (erestr P :: G).
Proof.
  intros H HP. apply wren_restr_r; [apply wren_id; assumption | assumption].
Qed.

Lemma ren_isty G A k D r : isty G A k -> wren D r G -> isty D (ren r A) k.
Proof. intros H Hr. apply (proj1 (proj2 renaming) _ _ _ H). assumption. Qed.

Lemma ren_typ G t A k D r : typ G t A k -> wren D r G -> typ D (ren r t) (ren r A) k.
Proof. intros H Hr. apply (proj1 (proj2 (proj2 renaming)) _ _ _ _ H). assumption. Qed.

Lemma ren_tyeq G A B k D r : tyeq G A B k -> wren D r G -> tyeq D (ren r A) (ren r B) k.
Proof. intros H Hr. apply (proj1 (proj2 (proj2 (proj2 renaming))) _ _ _ _ H). assumption. Qed.

Lemma ren_tmeq G a b A k D r : tmeq G a b A k -> wren D r G -> tmeq D (ren r a) (ren r b) (ren r A) k.
Proof. intros H Hr. apply (proj2 (proj2 (proj2 (proj2 renaming))) _ _ _ _ _ H). assumption. Qed.

(** Judgements in a context that proves [P] hold without the restriction. *)
Lemma discharge_typ G P t A k : haspred G P -> typ (erestr P :: G) t A k -> typ G t A k.
Proof. intros; eapply ty_discharge; eassumption. Qed.

(** ** Presuppositions of equality, as far as they are easy *)

Lemma tyeq_refl' G A k : isty G A k -> tyeq G A A k.
Proof. apply tyeq_refl. Qed.

Lemma wren_up_isty G A k D r : isty D (ren r A) k -> wren D r G -> wren (evar (ren r A) k :: D) (upr r) (evar A k :: G).
Proof.
  intros HA Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n B k', lookup (evar A k :: G) n B k' -> lookup (evar (ren r A) k :: D) (upr r n) (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_here.
    + cbn. rewrite <- wk_ren. apply look_there. apply Hl. assumption. }
  assert (Hp' : forall P, haspred (evar A k :: G) P -> haspred (evar (ren r A) k :: D) P).
  { intros P HP. constructor. apply Hp. eapply haspred_var_inv. eassumption. }
  repeat split; try assumption.
  - constructor; assumption.
  - intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | (n' & A' & -> & -> & Hn')].
    + apply cl_phase; [apply Hl' | apply Hp']; assumption.
    + cbn. rewrite <- wk_ren. apply cl_there. apply Hc. assumption.
Qed.

Lemma wren_haspred D r G P : wren D r G -> haspred G P -> haspred D P.
Proof. intros (_ & _ & Hp & _). apply Hp. Qed.

Lemma wren_wf D r G : wren D r G -> wf D.
Proof. intros [H _]. exact H. Qed.

(** ** Admissible lock rules *)

Lemma isty_sharp_in G A k : isty G A k -> isty (elock Msharp :: G) A k.
Proof. intros H. pose proof (ren_isty _ _ _ _ _ H (wren_sharp_in _ (isty_wf _ _ _ H))) as R. rewrite ren_id in R. exact R. Qed.
Lemma typ_sharp_in G t A k : typ G t A k -> typ (elock Msharp :: G) t A k.
Proof. intros H. pose proof (ren_typ _ _ _ _ _ _ H (wren_sharp_in _ (typ_wf _ _ _ _ H))) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tyeq_sharp_in G A B k : tyeq G A B k -> tyeq (elock Msharp :: G) A B k.
Proof. intros H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_sharp_in _ (tyeq_wf _ _ _ _ H))) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tmeq_sharp_in G a b A k : tmeq G a b A k -> tmeq (elock Msharp :: G) a b A k.
Proof. intros H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_sharp_in _ (tmeq_wf _ _ _ _ _ H))) as R. rewrite !ren_id in R. exact R. Qed.

Lemma isty_flat_out G A k : isty (elock Mflat :: G) A k -> isty G A k.
Proof. intros H. pose proof (ren_isty _ _ _ _ _ H (wren_flat_out _ (wf_inv_lock _ _ (isty_wf _ _ _ H)))) as R. rewrite ren_id in R. exact R. Qed.
Lemma typ_flat_out G t A k : typ (elock Mflat :: G) t A k -> typ G t A k.
Proof. intros H. pose proof (ren_typ _ _ _ _ _ _ H (wren_flat_out _ (wf_inv_lock _ _ (typ_wf _ _ _ _ H)))) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tyeq_flat_out G A B k : tyeq (elock Mflat :: G) A B k -> tyeq G A B k.
Proof. intros H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_flat_out _ (wf_inv_lock _ _ (tyeq_wf _ _ _ _ H)))) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tmeq_flat_out G a b A k : tmeq (elock Mflat :: G) a b A k -> tmeq G a b A k.
Proof. intros H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_flat_out _ (wf_inv_lock _ _ (tmeq_wf _ _ _ _ _ H)))) as R. rewrite !ren_id in R. exact R. Qed.

Lemma isty_wren_id G D A k : isty G A k -> wren D (fun n => n) G -> isty D A k.
Proof. intros H w. pose proof (ren_isty _ _ _ _ _ H w) as R. rewrite ren_id in R. exact R. Qed.
Lemma typ_wren_id G D t A k : typ G t A k -> wren D (fun n => n) G -> typ D t A k.
Proof. intros H w. pose proof (ren_typ _ _ _ _ _ _ H w) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tyeq_wren_id G D A B k : tyeq G A B k -> wren D (fun n => n) G -> tyeq D A B k.
Proof. intros H w. pose proof (ren_tyeq _ _ _ _ _ _ H w) as R. rewrite !ren_id in R. exact R. Qed.
Lemma tmeq_wren_id G D a b A k : tmeq G a b A k -> wren D (fun n => n) G -> tmeq D a b A k.
Proof. intros H w. pose proof (ren_tmeq _ _ _ _ _ _ _ H w) as R. rewrite !ren_id in R. exact R. Qed.

(** ** ♭-β is well typed on both sides *)

(** The right-hand side of [flat_beta] is typed by crisp substitution. *)
Lemma flat_beta_rhs G A C a N k kC :
  typ (elock Mflat :: G) a A k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  typ G (inst1 N a) (inst1 C (tfint a)) kC.
Proof. intros Ha HN. rewrite <- inst1_flatinst. exact (ty_csubst _ _ _ _ _ _ _ HN Ha). Qed.

Lemma flat_beta_lhs G A C a N k kC :
  isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  typ (elock Mflat :: G) a A k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  typ G (tflet kC k A C (tfint a) N) (inst1 C (tfint a)) kC.
Proof. intros HA HC Ha HN. eapply ty_flet; [exact HA | exact HC | apply ty_fint; assumption | exact HN]. Qed.
