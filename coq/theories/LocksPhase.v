(** * Locks under the phase (the paper's Lemma "Locks under the phase").

    In a context that proves [¶] every usable variable is crisply usable
    ([cl_phase]), so neither lock hides anything there. The paper states:
    + if [Δ ⊢ ¶], then [Δ, 🔒♭ ⊢ J] iff [Δ ⊢ J] iff [Δ, 🔒♯ ⊢ J];
    + if [Γ ⊢ A type], then [(Γ, x : A), 🔒♯, ¶, Θ ⊢ J] iff
      [(Γ, 🔒♯, ¶), x : A, Θ ⊢ J].

    Here both are proved for every judgement form ([wf], [isty], [typ],
    [tyeq], [tmeq]) and under an arbitrary telescope [Θ] (also in (1)).
    Contexts are lists with the last entry first, so [Δ, 🔒♭] is
    [elock Mflat :: Δ] and [Θ] on top of [Δ] is [Θ ++ Δ].

    The induction on derivations is the renaming theorem ([NRen.renaming]):
    a judgement moves along any [wren Δ ρ Γ], a map of variables that
    preserves (crisp) usability and predicates. Each direction is the
    identity renaming, so the work is to check usability, which is the
    observation of the paper: under [¶] [cl_phase] makes every usable
    variable crisply usable. The rules whose conclusion lives in
    [Γ, 🔒♯, ¶] ([∀-Irr], [coe-Irr], [∃-Irr], the term-level
    shape-transparency rules) are the cases of the renaming theorem that
    go through [Eq-Contracted♯] and [Eq-Structural] ([ren_locked]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

(** ** Identity renamings under a telescope *)

Lemma wren_ext D r r' G : (forall n, r n = r' n) -> wren D r G -> wren D r' G.
Proof.
  intros E (Hw & Hl & Hp & Hc). repeat split; [exact Hw | | exact Hp |].
  - intros n A k H. rewrite <- E, <- (ren_ext A r r' E). apply Hl, H.
  - intros n A k H. rewrite <- E, <- (ren_ext A r r' E). apply Hc, H.
Qed.

(** Extending a renaming by a crisp variable whose type is known to be
    well formed in the target. *)
Lemma wren_cup_isty A k G D r : isty (elock Mflat :: D) (ren r A) k -> wren D r G ->
  wren (ecrisp (ren r A) k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros HA Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (ecrisp (ren r A) k :: D)) by (constructor; assumption).
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' ->
                lookup (ecrisp (ren r A) k :: D) (upr r n) (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_chere.
    + cbn. rewrite <- wk_ren. apply look_cthere. apply Hl. assumption. }
  assert (Hp' : forall P, haspred (ecrisp A k :: G) P -> haspred (ecrisp (ren r A) k :: D) P).
  { intros P HP. constructor. apply Hp. eapply haspred_crisp_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn.
  destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & A' & -> & -> & Hn')]].
  - apply cl_phase; [apply Hl' | apply Hp']; assumption.
  - cbn. rewrite <- wk_ren. apply cl_here.
  - cbn. rewrite <- wk_ren. apply cl_cthere. apply Hc. assumption.
Qed.

Lemma wf_app_inv T G : wf (T ++ G) -> wf G.
Proof.
  induction T as [|e T IH]; cbn; intros H; [exact H|]. apply IH.
  destruct e; [exact (proj1 (wf_inv_var _ _ _ H)) | exact (wf_inv_restr _ _ H)
              | exact (proj1 (wf_inv_crisp _ _ _ H)) | exact (wf_inv_lock _ _ H)].
Qed.

(** An identity renaming [Δ ← Γ] extends to [Θ ++ Δ ← Θ ++ Γ]: the types
    of [Θ] are moved along the renaming already built below them. *)
Lemma wren_id_app T D G : wren D (fun n => n) G -> wf (T ++ G) ->
  wren (T ++ D) (fun n => n) (T ++ G).
Proof.
  intros W. induction T as [|e T IH]; cbn; intros Hw; [exact W|].
  destruct e as [B k|P|B k|m].
  - destruct (wf_inv_var _ _ _ Hw) as [Hw' HB]. pose proof (IH Hw') as W'.
    pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HB W') W') as W2. rewrite ren_id in W2.
    eapply wren_ext; [|exact W2]. intros [|n]; reflexivity.
  - apply wren_restr. exact (IH (wf_inv_restr _ _ Hw)).
  - destruct (wf_inv_crisp _ _ _ Hw) as [Hw' HB]. pose proof (IH Hw') as W'.
    pose proof (wren_cup_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HB (wren_lock Mflat _ _ _ W')) W') as W2.
    rewrite ren_id in W2.
    eapply wren_ext; [|exact W2]. intros [|n]; reflexivity.
  - apply wren_lock. exact (IH (wf_inv_lock _ _ Hw)).
Qed.

(** ** Transfer of all judgements *)

(** [judg_le Γ Δ]: every judgement in [Γ] under any telescope [Θ] holds
    in [Δ] under [Θ]. *)
Definition judg_le (G D : ctx) : Prop :=
  forall T,
    (wf (T ++ G) -> wf (T ++ D)) /\
    (forall A k, isty (T ++ G) A k -> isty (T ++ D) A k) /\
    (forall t A k, typ (T ++ G) t A k -> typ (T ++ D) t A k) /\
    (forall A B k, tyeq (T ++ G) A B k -> tyeq (T ++ D) A B k) /\
    (forall a b A k, tmeq (T ++ G) a b A k -> tmeq (T ++ D) a b A k).

Definition judg_equiv (G D : ctx) : Prop := judg_le G D /\ judg_le D G.

Lemma judg_le_of_wren G D : (wf G -> wren D (fun n => n) G) -> judg_le G D.
Proof.
  intros W T.
  assert (WT : wf (T ++ G) -> wren (T ++ D) (fun n => n) (T ++ G))
    by (intros Hw; exact (wren_id_app _ _ _ (W (wf_app_inv _ _ Hw)) Hw)).
  repeat split.
  - intros Hw. exact (wren_wf _ _ _ (WT Hw)).
  - intros A k H. exact (isty_wren_id _ _ _ _ H (WT (isty_wf _ _ _ H))).
  - intros t A k H. exact (typ_wren_id _ _ _ _ _ H (WT (typ_wf _ _ _ _ H))).
  - intros A B k H. exact (tyeq_wren_id _ _ _ _ _ H (WT (tyeq_wf _ _ _ _ H))).
  - intros a b A k H. exact (tmeq_wren_id _ _ _ _ _ _ H (WT (tmeq_wf _ _ _ _ _ H))).
Qed.

(** ** Part (1): under [¶] neither lock changes the judgements *)

(** Under [¶] a [♯]-lock can be removed (it hides nothing). *)
Lemma wren_sharp_out_pc G : wf G -> haspred G Pc -> wren G (fun n => n) (elock Msharp :: G).
Proof.
  intros H HP.
  assert (Hl : forall n A k, lookup (elock Msharp :: G) n A k -> lookup G n A k)
    by (intros n A k Hn; inversion Hn; subst; assumption).
  repeat split.
  - exact H.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. apply cl_phase; [apply Hl, clookup_lookup; exact Hn | exact HP].
Qed.

(** Lock weakening, in every context: removing a [♭]-lock and adding a
    [♯]-lock (the counit and the unit). *)
Theorem flat_out_judg D : judg_le (elock Mflat :: D) D.
Proof. apply judg_le_of_wren. intros Hw. exact (wren_flat_out _ (wf_inv_lock _ _ Hw)). Qed.

Theorem sharp_in_judg D : judg_le D (elock Msharp :: D).
Proof. apply judg_le_of_wren. intros Hw. exact (wren_sharp_in _ Hw). Qed.

(** Lemma (Locks under the phase), part (1). *)
Theorem locks_phase_flat D : haspred D Pc -> judg_equiv (elock Mflat :: D) D.
Proof.
  intros Hp. split; [exact (flat_out_judg D)|].
  apply judg_le_of_wren. intros Hw. exact (wren_flat_in_phase _ Hw Hp).
Qed.

Theorem locks_phase_sharp D : haspred D Pc -> judg_equiv D (elock Msharp :: D).
Proof.
  intros Hp. split; [exact (sharp_in_judg D)|].
  apply judg_le_of_wren. intros Hw. exact (wren_sharp_out_pc _ (wf_inv_lock _ _ Hw) Hp).
Qed.

(** ** Part (2): a variable moves across [🔒♯, ¶] *)

Lemma wren_move_in G A k : wf (evar A k :: erestr Pc :: elock Msharp :: G) ->
  wren (evar A k :: erestr Pc :: elock Msharp :: G) (fun n => n) (erestr Pc :: elock Msharp :: evar A k :: G).
Proof.
  intros Hw.
  assert (HL : forall n B k', lookup (erestr Pc :: elock Msharp :: evar A k :: G) n B k' ->
             lookup (evar A k :: erestr Pc :: elock Msharp :: G) n B k').
  { intros n B k' Hl. apply lookup_restr_inv in Hl. inversion Hl; subst.
    match goal with H : lookup (evar _ _ :: _) _ _ _ |- _ => inversion H; subst end.
    - apply look_here.
    - apply look_there, look_restr, look_sharp. assumption. }
  assert (HPc : haspred (evar A k :: erestr Pc :: elock Msharp :: G) Pc) by (apply hp_var, hp_here).
  repeat split.
  - exact Hw.
  - intros n B k' Hn. rewrite ren_id. apply HL, Hn.
  - intros P H. apply hp_var. apply haspred_restr_cases in H as [-> | [H | [-> _]]].
    + apply hp_here.
    + apply hp_restr, hp_lock. exact (haspred_var_inv _ _ _ _ (haspred_lock_inv _ _ _ H)).
    + apply hp_here.
  - intros n B k' Hn. rewrite ren_id. apply cl_phase; [apply HL, clookup_lookup; exact Hn | exact HPc].
Qed.

Lemma wren_move_out G A k : wf (erestr Pc :: elock Msharp :: evar A k :: G) ->
  wren (erestr Pc :: elock Msharp :: evar A k :: G) (fun n => n) (evar A k :: erestr Pc :: elock Msharp :: G).
Proof.
  intros Hw.
  assert (HL : forall n B k', lookup (evar A k :: erestr Pc :: elock Msharp :: G) n B k' ->
             lookup (erestr Pc :: elock Msharp :: evar A k :: G) n B k').
  { intros n B k' Hl. inversion Hl; subst.
    - apply look_restr, look_sharp, look_here.
    - match goal with H : lookup (erestr _ :: _) _ _ _ |- _ => apply lookup_restr_inv in H; inversion H; subst end.
      apply look_restr, look_sharp, look_there. assumption. }
  repeat split.
  - exact Hw.
  - intros n B k' Hn. rewrite ren_id. apply HL, Hn.
  - intros P H. apply haspred_var_inv in H. apply haspred_restr_cases in H as [-> | [H | [-> _]]].
    + apply hp_here.
    + apply hp_restr, hp_lock, hp_var. exact (haspred_lock_inv _ _ _ H).
    + apply hp_here.
  - intros n B k' Hn. rewrite ren_id. apply cl_phase; [apply HL, clookup_lookup; exact Hn | apply hp_here].
Qed.

(** Lemma (Locks under the phase), part (2): [(Γ, x : A), 🔒♯, ¶, Θ] and
    [(Γ, 🔒♯, ¶), x : A, Θ] prove the same judgements. *)
Theorem locks_phase_move G A k : isty G A k ->
  judg_equiv (erestr Pc :: elock Msharp :: evar A k :: G) (evar A k :: erestr Pc :: elock Msharp :: G).
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw.
  split; apply judg_le_of_wren; intros _.
  - apply wren_move_in. apply wf_var; [apply wf_restr, wf_lock, Hw |].
    apply isty_wkr, isty_sharp_in, HA.
  - apply wren_move_out. apply wf_restr, wf_lock, wf_var; [exact Hw | exact HA].
Qed.

(** ** The instances without a telescope *)

Corollary locks_phase_typ D t A k : haspred D Pc ->
  (typ (elock Mflat :: D) t A k <-> typ D t A k) /\ (typ D t A k <-> typ (elock Msharp :: D) t A k).
Proof.
  intros Hp. destruct (locks_phase_flat D Hp) as [F1 F2]. destruct (locks_phase_sharp D Hp) as [S1 S2].
  split; split; intros H; [exact (proj1 (proj2 (proj2 (F1 []))) _ _ _ H) | exact (proj1 (proj2 (proj2 (F2 []))) _ _ _ H)
                         | exact (proj1 (proj2 (proj2 (S1 []))) _ _ _ H) | exact (proj1 (proj2 (proj2 (S2 []))) _ _ _ H)].
Qed.

Corollary locks_phase_tmeq D a b A k : haspred D Pc ->
  (tmeq (elock Mflat :: D) a b A k <-> tmeq D a b A k) /\ (tmeq D a b A k <-> tmeq (elock Msharp :: D) a b A k).
Proof.
  intros Hp. destruct (locks_phase_flat D Hp) as [F1 F2]. destruct (locks_phase_sharp D Hp) as [S1 S2].
  split; split; intros H; [exact (proj2 (proj2 (proj2 (proj2 (F1 [])))) _ _ _ _ H)
                         | exact (proj2 (proj2 (proj2 (proj2 (F2 [])))) _ _ _ _ H)
                         | exact (proj2 (proj2 (proj2 (proj2 (S1 [])))) _ _ _ _ H)
                         | exact (proj2 (proj2 (proj2 (proj2 (S2 [])))) _ _ _ _ H)].
Qed.

(** The rule [TyEq-Unlock¶] of the paper: [Γ, 🔒♯, ¶ ⊢ A ≅ B] gives
    [Γ, ¶ ⊢ A ≅ B] (an identity renaming, [wren_phase_unsharp]). *)
Corollary tyeq_unlock_phase G A B k :
  tyeq (erestr Pc :: elock Msharp :: G) A B k -> tyeq (erestr Pc :: G) A B k.
Proof. apply tyeq_phase_unsharp. Qed.
