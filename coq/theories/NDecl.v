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

(** ** Under a phase the [♯]-lock is invisible

    [Γ, ¶P] and [Γ/♯, ¶P] prove the same judgements: both renamings are
    the identity. *)

Lemma wren_phase_sharp P G : wf G -> wren (erestr P :: elock Msharp :: G) (fun n => n) (erestr P :: G).
Proof. intros H. apply wren_restr. exact (wren_sharp_in _ H). Qed.

Lemma tmeq_phase_sharp P G a b A k : tmeq (erestr P :: G) a b A k -> tmeq (erestr P :: elock Msharp :: G) a b A k.
Proof.
  intros H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_phase_sharp P G (wf_inv_restr _ _ (tmeq_wf _ _ _ _ _ H)))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma tmeq_phase_unsharp P G a b A k : tmeq (erestr P :: elock Msharp :: G) a b A k -> tmeq (erestr P :: G) a b A k.
Proof.
  intros H. pose proof (ren_tmeq _ _ _ _ _ _ _ H
    (wren_phase_unsharp P G (wf_inv_lock _ _ (wf_inv_restr _ _ (tmeq_wf _ _ _ _ _ H))))) as R.
  rewrite !ren_id in R. exact R.
Qed.

(** ** The rules with their premises under [Γ, ¶P] are admissible *)

(** The old one-step [Eq-Contracted]: lift the premise into [Γ/♯, ¶], then
    apply [Eq-Contracted♯] and [Eq-Structural]. *)
Lemma eq_contracted_adm G a b A k : typ G a A k -> typ G b A k -> tmeq (erestr Pc :: G) a b A k -> tmeq G a b A k.
Proof.
  intros Ha Hb E. apply eq_structural; [exact Ha | exact Hb |].
  apply eq_contracted_sharp; [exact (typ_sharp_in _ _ _ _ Ha) | exact (typ_sharp_in _ _ _ _ Hb) |].
  exact (tmeq_phase_sharp _ _ _ _ _ _ E).
Qed.

Lemma tyeq_phase_sharp P G A B k : tyeq (erestr P :: G) A B k -> tyeq (erestr P :: elock Msharp :: G) A B k.
Proof.
  intros H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_phase_sharp P G (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H)))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma tyeq_phase_unsharp P G A B k : tyeq (erestr P :: elock Msharp :: G) A B k -> tyeq (erestr P :: G) A B k.
Proof.
  intros H. pose proof (ren_tyeq _ _ _ _ _ _ H
    (wren_phase_unsharp P G (wf_inv_lock _ _ (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H))))) as R.
  rewrite !ren_id in R. exact R.
Qed.

(** The [∀] rules with their premises in [Γ, x, y, ¶] (without the lock). *)
Lemma ty_fallform_adm G A B kA k :
  typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros H1 H2 H3. exact (ty_fallform _ _ _ _ _ H1 H2 (tyeq_phase_sharp _ _ _ _ _ H3)). Qed.

Lemma ty_Lam_adm G A b B kA k :
  isty G A kA -> typ (evar A kA :: G) b B k ->
  tmeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof.
  intros H1 H2 H3 H4.
  exact (ty_Lam _ _ _ _ _ _ H1 H2 (tmeq_phase_sharp _ _ _ _ _ _ H3) (tyeq_phase_sharp _ _ _ _ _ H4)).
Qed.

Lemma ty_inst_adm G f a A B kA k : typ G f (tfall kA k A B) (kpi kA k) -> typ G a A kA ->
  isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G (tinst k f a) (inst1 B a) k.
Proof. intros H1 H2 H3 H4. exact (ty_inst _ _ _ _ _ _ _ H1 H2 H3 (tyeq_phase_sharp _ _ _ _ _ H4)). Qed.

Lemma fall_beta_adm G A b B a kA k :
  isty G A kA -> typ (evar A kA :: G) b B k ->
  tmeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tmeq G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros H1 H2 H3 H4 H5.
  exact (fall_beta _ _ _ _ _ _ _ H1 H2 (tmeq_phase_sharp _ _ _ _ _ _ H3) (tyeq_phase_sharp _ _ _ _ _ H4) H5).
Qed.

Lemma cong_Lam_adm G A A' b b' B kA k : tyeq G A A' kA -> tmeq (evar A kA :: G) b b' B k ->
  tmeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tmeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (erestr Pc :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tmeq G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros H1 H2 H3 H4 H5.
  exact (cong_Lam _ _ _ _ _ _ _ _ H1 H2 (tmeq_phase_sharp _ _ _ _ _ _ H3) (tmeq_phase_sharp _ _ _ _ _ _ H4)
           (tyeq_phase_sharp _ _ _ _ _ H5)).
Qed.

(** ** Every type is a code, possibly only under [¶ₑ] *)

Lemma ren_upr_id0 t : ren (upr (fun n => n)) t = t.
Proof. rewrite (ren_ext t (upr (fun n => n)) (fun n => n)); [apply ren_id | intros [|n]; reflexivity]. Qed.

Lemma isty_code G A k : isty G A k ->
  typ G A (tsort k) (usort k) \/ (haspred G Pc /\ typ (erestr Pe :: G) A (tsort k) (usort k)).
Proof.
  induction 1 as [G A k H | G A k Hp H | G A k B k' H IH HB _ | G P A k H IH | G P A k HP H IH
                 | G A k B k' a H IH Ha | G A k B k' a H IH Ha].
  - left; exact H.
  - right; split; assumption.
  - assert (Hw : wf (evar B k' :: G)) by (constructor; [exact (isty_wf _ _ _ HB) | exact HB]).
    destruct IH as [IH | [Hp IH]].
    + left. exact (ty_wk _ _ _ _ _ _ IH HB).
    + right. split; [constructor; exact Hp|].
      exact (ren_typ _ _ _ _ _ _ IH (wren_restr Pe _ _ _ (wren_wk1 _ _ _ Hw))).
  - destruct IH as [IH | [Hp IH]].
    + left. exact (ty_wkr _ _ _ _ _ IH).
    + right. split; [constructor; exact Hp|].
      exact (typ_wren_id _ _ _ _ _ IH (wren_restr Pe _ _ _ (wren_wkr _ _ (isty_wf _ _ _ H)))).
  - destruct IH as [IH | [Hp IH]].
    + left. exact (ty_discharge _ _ _ _ _ HP IH).
    + right. split.
      * destruct (haspred_restr_cases _ _ _ Hp) as [<- | [Hp' | [_ ->]]]; [exact HP | exact Hp' | exact (hp_erase _ HP)].
      * pose proof (wf_inv_restr _ _ (isty_wf _ _ _ H)) as Hw.
        exact (typ_wren_id _ _ _ _ _ IH (wren_restr Pe _ _ _ (wren_discharge _ _ Hw HP))).
  - destruct IH as [IH | [Hp IH]].
    + left. exact (ty_subst _ _ _ _ _ _ _ IH Ha).
    + right. split; [exact (haspred_var_inv _ _ _ _ Hp)|].
      pose proof (typ_wf _ _ _ _ Ha) as Hw. pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ H))) as HA.
      assert (HA' : isty (erestr Pe :: G) (ren (fun n => n) A) k) by (rewrite ren_id; exact (isty_wkr _ _ _ _ HA)).
      pose proof (wren_restr_r Pe _ _ _ (wren_up_isty _ _ _ _ _ HA' (wren_wkr _ _ Hw)) (hp_var _ _ _ _ (hp_here _ _))) as W.
      pose proof (ren_typ _ _ _ _ _ _ IH W) as IH'. cbn [ren] in IH'. rewrite ren_upr_id0, ren_id in IH'.
      exact (ty_subst _ _ _ _ _ _ _ IH' (ty_wkr _ _ _ _ _ Ha)).
  - destruct IH as [IH | [Hp IH]].
    + left. exact (ty_csubst _ _ _ _ _ _ _ IH Ha).
    + right. split; [exact (haspred_crisp_inv _ _ _ _ Hp)|].
      pose proof (wf_inv_lock _ _ (typ_wf _ _ _ _ Ha)) as Hw.
      pose proof (proj2 (wf_inv_crisp _ _ _ (isty_wf _ _ _ H))) as HA.
      assert (WL : wren (elock Mflat :: erestr Pe :: G) (fun n => n) (elock Mflat :: G))
        by exact (wren_lock _ _ _ _ (wren_wkr _ _ Hw)).
      assert (HR : RenCtx (ecrisp A k :: G)).
      { split; [exact (proj1 renaming _ Hw) |]. intros D r w. exact (ren_isty _ _ _ _ _ HA w). }
      pose proof (wren_restr_r Pe _ _ _ (wren_cup A _ k G _ _ HR (wren_wkr _ _ Hw) eq_refl) (hp_crisp _ _ _ _ (hp_here _ _))) as W.
      pose proof (ren_typ _ _ _ _ _ _ IH W) as IH'. cbn [ren] in IH'. rewrite ren_upr_id0 in IH'.
      rewrite ren_id in W, IH'.
      exact (ty_csubst _ _ _ _ _ _ _ IH' (typ_wren_id _ _ _ _ _ Ha WL)).
Qed.

(** ** Prop-Collapse is admissible

    [ℙ] is a ghost type, so under [¶ₑ] any two codes of propositions are
    equal (Ghost-Irr), and under [¶] types are compared at [¶ₑ]
    (Decode-Eq-Erased). *)

Lemma isty_code_e G A k : haspred G Pc -> isty G A k -> typ (erestr Pe :: G) A (tsort k) (usort k).
Proof. intros Hp H. destruct (isty_code _ _ _ H) as [H' | [_ H']]; [exact (ty_wkr _ _ _ _ _ H') | exact H']. Qed.

Theorem tyeq_prop_collapse G P Q : haspred G Pc -> isty G P kP -> isty G Q kP -> tyeq G P Q kP.
Proof.
  intros Hp HP HQ. pose proof (isty_code_e _ _ _ Hp HP) as TP. pose proof (isty_code_e _ _ _ Hp HQ) as TQ.
  apply tyeq_decode_erased; [exact Hp|].
  apply ghost_irr; [apply hp_here | apply decode, ty_propform, (typ_wf _ _ _ _ TP) | exact TP | exact TQ].
Qed.

(** ** Functionality of a code in a variable, by [β] *)

Lemma ty_sort_sort G k : wf G -> typ G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros H. destruct k; cbn; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact H. Qed.

Lemma code_cong G A kA B k a a' : isty G A kA -> typ (evar A kA :: G) B (tsort k) (usort k) ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA ->
  tmeq G (inst1 B a) (inst1 B a') (tsort k) (usort k).
Proof.
  intros HA HB Ha Ha' E.
  assert (HS : isty (evar A kA :: G) (tsort k) (usort k)) by (apply decode, ty_sort_sort, (typ_wf _ _ _ _ HB)).
  pose proof (ty_lam _ _ _ _ _ _ HA HB) as Hf.
  pose proof (pi_beta _ _ _ _ _ _ _ HB Ha) as B1. pose proof (pi_beta _ _ _ _ _ _ _ HB Ha') as B2.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf) E HS) as C. cbn in B1, B2, C.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ C B2)).
Qed.

(** ** [∀] over a ghost domain: the formation premise is derivable

    Under [¶ₑ] the two variables of the premise are equal (Ghost-Irr), so
    the family agrees on them as a code, and under [¶] types are compared
    at [¶ₑ] (Decode-Eq-Erased). *)

Lemma inst1_ren_upr r t a : inst1 (ren (upr r) t) a = subst (scons a (fun n => tvar (r n))) t.
Proof. unfold inst1. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma fall_cst_ghost G A B i k : isty G A (kG i) -> isty (evar A (kG i) :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk B) (ren (upr S) B) k.
Proof.
  intros HA HBt. apply tyeq_decode_erased; [apply hp_here|].
  assert (HB : typ (erestr Pe :: evar A (kG i) :: G) B (tsort k) (usort k))
    by (destruct (isty_code _ _ _ HBt) as [H | [_ H]]; [exact (ty_wkr _ _ _ _ _ H) | exact H]).
  set (G2 := evar (wk A) (kG i) :: evar A (kG i) :: G).
  set (D := erestr Pe :: erestr Pc :: elock Msharp :: G2).
  assert (Hw1 : wf (evar A (kG i) :: G)) by (constructor; [exact (isty_wf _ _ _ HA) | exact HA]).
  assert (Hw2 : wf G2) by (constructor; [exact Hw1 | exact (isty_wk _ _ _ _ _ HA HA)]).
  assert (HwD : wf D) by (apply wf_restr, wf_restr, wf_lock, Hw2).
  assert (WD : wren D (fun n => n) G2).
  { exact (wren_comp _ _ _ _ _ (wren_wkr _ _ (wf_restr _ _ (wf_lock _ _ Hw2)))
             (wren_comp _ _ _ _ _ (wren_wkr _ _ (wf_lock _ _ Hw2)) (wren_sharp_in _ Hw2))). }
  assert (W2 : wren G2 (fun n => S (S n)) G)
    by exact (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)).
  pose proof (wren_comp _ _ _ _ _ WD W2) as W. cbn beta in W.
  pose proof (ren_isty _ _ _ _ _ HA W) as HAD.
  pose proof (wren_restr_r Pe _ _ _ (wren_up_isty _ _ _ _ _ HAD W) (hp_var _ _ _ _ (hp_here _ _))) as W'.
  pose proof (ren_typ _ _ _ _ _ _ HB W') as HBD0. cbn [ren] in HBD0.
  pose proof HBD0 as HBD.
  assert (Hx : typ D (tvar 1) (ren (fun n => S (S n)) A) (kG i)).
  { apply ty_var; [exact HwD|]. apply look_restr, look_restr, look_sharp.
    replace (ren (fun n => S (S n)) A) with (wk (wk A)) by (unfold wk; rewrite ren_ren; reflexivity).
    apply look_there, look_here. }
  assert (Hy : typ D (tvar 0) (ren (fun n => S (S n)) A) (kG i)).
  { apply ty_var; [exact HwD|]. apply look_restr, look_restr, look_sharp.
    replace (ren (fun n => S (S n)) A) with (wk (wk A)) by (unfold wk; rewrite ren_ren; reflexivity).
    apply look_here. }
  pose proof (ghost_irr _ _ _ _ _ (hp_here _ _) HAD Hx Hy) as Exy.
  pose proof (code_cong _ _ _ _ _ _ _ HAD HBD Hx Hy Exy) as R.
  rewrite !inst1_ren_upr in R.
  replace (wk B) with (subst (scons (tvar 1) (fun n => tvar (S (S n)))) B)
    by (unfold wk; rewrite ren_as_subst; apply subst_ext; intros [|n]; reflexivity).
  replace (ren (upr S) B) with (subst (scons (tvar 0) (fun n => tvar (S (S n)))) B)
    by (rewrite ren_as_subst; apply subst_ext; intros [|n]; reflexivity).
  exact R.
Qed.

(** The old ghost-domain [∀]-formation. *)
Lemma ty_fallform_ghost G A B i k :
  typ G A (tsort (kG i)) (usort (kG i)) -> typ (evar A (kG i) :: G) B (tsort k) (usort k) ->
  typ G (tfall (kG i) k A B) (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros HA HB. apply ty_fallform; [exact HA | exact HB |].
  exact (fall_cst_ghost _ _ _ _ _ (decode _ _ _ HA) (decode _ _ _ HB)).
Qed.

(** The constancy premise of [∀], instantiated at two arguments (at [¶]). *)
Lemma cst_inst G F B kA k a b : haspred G Pc ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a F kA -> typ G b F kA -> tyeq G (inst1 B a) (inst1 B b) k.
Proof.
  intros Hp H Ha Hb.
  pose proof (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H)) as Hw2.
  destruct (wf_inv_var _ _ _ Hw2) as [Hw1 _]. destruct (wf_inv_var _ _ _ Hw1) as [_ HF].
  pose proof (tyeq_discharge _ _ _ _ _ (hp_var _ _ _ _ (hp_var _ _ _ _ Hp)) H) as H1.
  pose proof (tyeq_subst _ _ _ _ _ _ _ H1 (ty_wk _ _ _ _ _ _ Hb HF)) as H2.
  rewrite inst1_wk in H2.
  replace (inst1 (ren (upr S) B) (wk b)) with (wk (inst1 B b)) in H2
    by (unfold inst1, wk; rewrite subst_ren, ren_subst; apply subst_ext; intros [|n]; reflexivity).
  pose proof (tyeq_subst _ _ _ _ _ _ _ H2 Ha) as H3.
  rewrite inst1_wk in H3. exact H3.
Qed.

Lemma ren_upr2_id0 t : ren (upr (upr (fun n => n))) t = t.
Proof. rewrite (ren_ext t _ (fun n => n)); [apply ren_id | intros [|[|n]]; reflexivity]. Qed.

(** [∀-Irr] in a context that proves [¶], with its premises there: the
    rule (stated under [🔒♯, ¶]) followed by [Eq-Contracted♯] and
    [Eq-Structural]. *)
Lemma fall_irr_adm G A B f a b kA k : haspred G Pc ->
  typ G f (tfall kA k A B) (kpi kA k) -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G b A kA -> tmeq G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof.
  intros Hp Hf HB Hc Ha Hb.
  pose proof (typ_wf _ _ _ _ Hf) as Hw.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Pc (wf_lock _ _ Hw)) (wren_sharp_in _ Hw)) as W0. cbn beta in W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA0.
  pose proof (wren_up_isty _ _ _ _ _ HA0 W0) as W1. rewrite ren_id in HA0, W1.
  pose proof (ren_isty _ _ _ _ _ HB W1) as HB'. rewrite ren_upr_id0 in HB'.
  assert (HA2 : isty (evar A kA :: erestr Pc :: elock Msharp :: G) (ren (upr (fun n => n)) (wk A)) kA)
    by (rewrite ren_upr_id0; exact (isty_wk _ _ _ _ _ HA0 HA0)).
  pose proof (wren_up_isty _ _ _ _ _ HA2 W1) as W2. rewrite ren_upr_id0 in W2.
  pose proof (wren_restr Pc _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
  pose proof (ren_tyeq _ _ _ _ _ _ Hc W3) as Hc'. rewrite !ren_upr2_id0 in Hc'.
  pose proof (ren_typ _ _ _ _ _ _ Hf W0) as Hf'. pose proof (ren_typ _ _ _ _ _ _ Ha W0) as Ha'.
  pose proof (ren_typ _ _ _ _ _ _ Hb W0) as Hb'. rewrite !ren_id in Hf', Ha', Hb'.
  pose proof (fall_irr _ _ _ _ _ _ _ _ Hf' HB' Hc' Ha' Hb') as E.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Hc) Hb Ha) as Eba.
  pose proof (ty_inst _ _ _ _ _ _ _ Hf Ha HB Hc) as T1.
  pose proof (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf Hb HB Hc) Eba) as T2.
  apply eq_structural; [exact T1 | exact T2 |].
  apply eq_contracted_sharp; [exact (typ_sharp_in _ _ _ _ T1) | exact (typ_sharp_in _ _ _ _ T2) | exact E].
Qed.

(** The ingredients of an [Irr] rule's premises moved under [🔒♯, ¶]. *)
Lemma irr_ctx G A kA : wf G -> isty G A kA ->
  wren (erestr Pc :: elock Msharp :: G) (fun n => n) G /\
  isty (erestr Pc :: elock Msharp :: G) A kA /\
  wren (evar A kA :: erestr Pc :: elock Msharp :: G) (upr (fun n => n)) (evar A kA :: G).
Proof.
  intros Hw HA.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Pc (wf_lock _ _ Hw)) (wren_sharp_in _ Hw)) as W0. cbn beta in W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA0.
  pose proof (wren_up_isty _ _ _ _ _ HA0 W0) as W1. rewrite ren_id in HA0, W1.
  split; [exact W0 | split; [exact HA0 | exact W1]].
Qed.

Lemma irr_cst G A B kA k : isty (erestr Pc :: elock Msharp :: G) A kA ->
  wren (evar A kA :: erestr Pc :: elock Msharp :: G) (upr (fun n => n)) (evar A kA :: G) ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: elock Msharp :: G)
    (wk B) (ren (upr S) B) k.
Proof.
  intros HA0 W1 Hc.
  assert (HA2 : isty (evar A kA :: erestr Pc :: elock Msharp :: G) (ren (upr (fun n => n)) (wk A)) kA)
    by (rewrite ren_upr_id0; exact (isty_wk _ _ _ _ _ HA0 HA0)).
  pose proof (wren_up_isty _ _ _ _ _ HA2 W1) as W2. rewrite ren_upr_id0 in W2.
  pose proof (wren_restr Pc _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
  pose proof (ren_tyeq _ _ _ _ _ _ Hc W3) as Hc'. rewrite !ren_upr2_id0 in Hc'. exact Hc'.
Qed.

(** [coe-Irr] in a context that proves [¶]. *)
Lemma coe_irr_adm G A P x y e v kA k : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) P k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
  typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) -> typ G v (inst1 P x) k ->
  tmeq G (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros Hp HA HP Hc Hx Hy He Hv.
  pose proof (isty_wf _ _ _ HA) as Hw.
  destruct (irr_ctx _ _ _ Hw HA) as (W0 & HA0 & W1).
  pose proof (ren_isty _ _ _ _ _ HP W1) as HP'. rewrite ren_upr_id0 in HP'.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 Hc) as Hc'.
  pose proof (ren_typ _ _ _ _ _ _ Hx W0) as Hx'. pose proof (ren_typ _ _ _ _ _ _ Hy W0) as Hy'.
  pose proof (ren_typ _ _ _ _ _ _ He W0) as He'. pose proof (ren_typ _ _ _ _ _ _ Hv W0) as Hv'.
  rewrite !ren_id in Hx', Hy', He', Hv'.
  pose proof (coe_irr _ _ _ _ _ _ _ _ _ HA0 HP' Hc' Hx' Hy' He' Hv') as E.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Hc) Hx Hy) as Exy.
  pose proof (ty_coe _ _ _ _ _ _ _ _ _ HA HP Hc Hx Hy He Hv) as T1.
  pose proof (ty_conv _ _ _ _ _ Hv Exy) as T2.
  apply eq_structural; [exact T1 | exact T2 |].
  apply eq_contracted_sharp; [exact (typ_sharp_in _ _ _ _ T1) | exact (typ_sharp_in _ _ _ _ T2) | exact E].
Qed.

(** [∃-Irr] in a context that proves [¶]. *)
Lemma exists_irr_adm G A B a b t kA k : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G b A kA -> typ G t (inst1 B a) k ->
  tmeq G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha Hb Ht.
  pose proof (isty_wf _ _ _ HA) as Hw.
  destruct (irr_ctx _ _ _ Hw HA) as (W0 & HA0 & W1).
  pose proof (ren_isty _ _ _ _ _ HB W1) as HB'. rewrite ren_upr_id0 in HB'.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 Hc) as Hc'.
  pose proof (ren_typ _ _ _ _ _ _ Ha W0) as Ha'. pose proof (ren_typ _ _ _ _ _ _ Hb W0) as Hb'.
  pose proof (ren_typ _ _ _ _ _ _ Ht W0) as Ht'.
  rewrite !ren_id in Ha', Hb', Ht'.
  pose proof (exists_irr _ _ _ _ _ _ _ _ HA0 HB' Hc' Ha' Hb' Ht') as E.
  pose proof (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ _ Hc) Ha Hb) as Eab.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Ha Ht) as T1.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Hb (ty_conv _ _ _ _ _ Ht Eab)) as T2.
  apply eq_structural; [exact T1 | exact T2 |].
  apply eq_contracted_sharp; [exact (typ_sharp_in _ _ _ _ T1) | exact (typ_sharp_in _ _ _ _ T2) | exact E].
Qed.

(** ** Shape transparency: the term-level rules in any context proving [¶]

    Each rule is stated in [Γ/♯, ¶]; in a context that proves [¶] it
    follows by moving the premises there, then [Eq-Contracted♯] and
    [Eq-Structural]. *)

Lemma locked_adm G a b A k : typ G a A k -> typ G b A k ->
  tmeq (erestr Pc :: elock Msharp :: G) a b A k -> tmeq G a b A k.
Proof.
  intros T1 T2 E. apply eq_structural; [exact T1 | exact T2 |].
  apply eq_contracted_sharp; [exact (typ_sharp_in _ _ _ _ T1) | exact (typ_sharp_in _ _ _ _ T2) | exact E].
Qed.

Lemma locked_wren G : wf G -> wren (erestr Pc :: elock Msharp :: G) (fun n => n) G.
Proof.
  intros Hw. pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Pc (wf_lock _ _ Hw)) (wren_sharp_in _ Hw)) as W0.
  cbn beta in W0. exact W0.
Qed.

Lemma st_unbox_adm G A r k : haspred G Pc -> isty G A k -> typ G r (topen Pc k A) k -> typ G r A k ->
  tmeq G (tunbox Pc r) r A k.
Proof.
  intros Hp HA Hr Hr2. pose proof (locked_wren _ (isty_wf _ _ _ HA)) as W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA'. pose proof (ren_typ _ _ _ _ _ _ Hr W0) as Hr'.
  pose proof (ren_typ _ _ _ _ _ _ Hr2 W0) as Hr2'. cbn [ren] in Hr'. repeat rewrite ren_id in *.
  apply locked_adm; [exact (ty_unbox _ _ _ _ _ Hr Hp HA) | exact Hr2 |].
  exact (st_unbox _ _ _ _ HA' Hr' Hr2').
Qed.

Lemma st_sel_adm G A M k : haspred G Pc -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) M (tsharp k A) k -> typ G M A k -> tmeq G (tsel M) M A k.
Proof.
  intros Hp HA HM HM2. pose proof (locked_wren _ (typ_wf _ _ _ _ HM2)) as W0.
  pose proof (wren_lock Mflat _ _ _ W0) as W1.
  pose proof (ren_isty _ _ _ _ _ HA W1) as HA'. pose proof (ren_typ _ _ _ _ _ _ HM W1) as HM'.
  pose proof (ren_typ _ _ _ _ _ _ HM2 W0) as HM2'. cbn [ren] in HM'. repeat rewrite ren_id in *.
  apply locked_adm; [exact (ty_sel _ _ _ _ HA HM) | exact HM2 |].
  exact (st_sel _ _ _ _ HA' HM' HM2').
Qed.

Lemma st_inst_adm G A B g a kA k : haspred G Pc ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G a A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G g (inst1 B a) k -> tmeq G (tinst k g a) g (inst1 B a) k.
Proof.
  intros Hp Hg Ha HB Hc Hg2.
  pose proof (typ_wf _ _ _ _ Hg) as Hw.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  destruct (irr_ctx _ _ _ Hw HA) as (W0 & HA0 & W1).
  pose proof (ren_isty _ _ _ _ _ HB W1) as HB'. rewrite ren_upr_id0 in HB'.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 Hc) as Hc'.
  pose proof (ren_typ _ _ _ _ _ _ Hg W0) as Hg'. pose proof (ren_typ _ _ _ _ _ _ Ha W0) as Ha'.
  pose proof (ren_typ _ _ _ _ _ _ Hg2 W0) as Hg2'. repeat rewrite ren_id in *.
  apply locked_adm; [exact (ty_inst _ _ _ _ _ _ _ Hg Ha HB Hc) | exact Hg2 |].
  exact (st_inst _ _ _ _ _ _ _ Hg' Ha' HB' Hc' Hg2').
Qed.

Lemma st_fint_adm G A a k : haspred G Pc -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) a A k -> typ G a (tflat k A) k -> tmeq G (tfint a) a (tflat k A) k.
Proof.
  intros Hp HA Ha Ha2. pose proof (locked_wren _ (typ_wf _ _ _ _ Ha2)) as W0.
  pose proof (wren_lock Mflat _ _ _ W0) as W1.
  pose proof (ren_isty _ _ _ _ _ HA W1) as HA'. pose proof (ren_typ _ _ _ _ _ _ Ha W1) as Ha'.
  pose proof (ren_typ _ _ _ _ _ _ Ha2 W0) as Ha2'. cbn [ren] in Ha2'. repeat rewrite ren_id in *.
  apply locked_adm; [exact (ty_fint _ _ _ _ HA Ha) | exact Ha2 |].
  exact (st_fint _ _ _ _ HA' Ha' Ha2').
Qed.

Lemma st_pack_adm G A B a t kA k : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G t (inst1 B a) k -> typ G t (texists kA k A B) (kpi kA k) ->
  tmeq G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha Ht Ht2.
  pose proof (isty_wf _ _ _ HA) as Hw.
  destruct (irr_ctx _ _ _ Hw HA) as (W0 & HA0 & W1).
  pose proof (ren_isty _ _ _ _ _ HB W1) as HB'. rewrite ren_upr_id0 in HB'.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 Hc) as Hc'.
  pose proof (ren_typ _ _ _ _ _ _ Ha W0) as Ha'. pose proof (ren_typ _ _ _ _ _ _ Ht W0) as Ht'.
  pose proof (ren_typ _ _ _ _ _ _ Ht2 W0) as Ht2'. cbn [ren] in Ht2'.
  repeat rewrite ren_id in *. rewrite ren_upr_id0 in Ht2'.
  apply locked_adm; [exact (ty_pack _ _ _ _ _ _ _ HA HB Hc Ha Ht) | exact Ht2 |].
  exact (st_pack _ _ _ _ _ _ _ HA0 HB' Hc' Ha' Ht' Ht2').
Qed.
