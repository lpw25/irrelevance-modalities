(** * Well-typed renamings and the renaming lemma for IGTT.

    [wren Δ ρ Γ]: [ρ] maps the variables of [Γ] to variables of [Δ] of the
    renamed types, every predicate of [Γ] holds in [Δ], and [Δ] is well
    formed. Redundant restrictions are invisible to [wren], so moving,
    inserting or discharging a restriction is a renaming. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst.

Definition wren (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wf D /\ (forall n A k, lookup G n A k -> lookup D (r n) (ren r A) k) /\
  (forall P, haspred G P -> haspred D P).

(** Renaming facts for the entries of a context, carried through the
    induction so that binder cases can extend a renaming. *)
Fixpoint RenCtx (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => RenCtx G /\ (forall D r, wren D r G -> isty D (ren r A) k)
  | erestr _ :: G => RenCtx G
  end.

Lemma lookup_restr_inv P G n A k : lookup (erestr P :: G) n A k -> lookup G n A k.
Proof. intros H; inversion H; subst; assumption. Qed.


(** Predicates of a context, by a cleaner characterisation. *)
Lemma haspred_var_inv A k G P : haspred (evar A k :: G) P -> haspred G P.
Proof.
  intros H. remember (evar A k :: G) as G' eqn:E. revert A k G E.
  induction H; intros A' k' G' E; try discriminate.
  - injection E as <- <- <-. assumption.
  - subst. constructor. eapply IHhaspred. reflexivity.
Qed.

Lemma haspred_restr_cases Q G P : haspred (erestr Q :: G) P -> P = Q \/ haspred G P \/ (P = Pc /\ Q = Pe).
Proof.
  intros H. remember (erestr Q :: G) as G' eqn:E. revert Q G E.
  induction H; intros Q' G' E; try discriminate.
  - injection E as <- <-. auto.
  - injection E as <- <-. auto.
  - subst. destruct (IHhaspred _ _ eq_refl) as [->|[H'|[_ ->]]].
    + right; right; auto.
    + right; left; constructor; assumption.
    + right; right; auto.
Qed.

Lemma wren_up A A' k G D r :
  RenCtx (evar A k :: G) -> wren D r G -> A' = ren r A -> wren (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros [HG HA] [Hwf [Hl Hp]] ->. repeat split.
  - constructor; [assumption | apply HA; repeat split; assumption].
  - intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_here.
    + cbn. rewrite <- wk_ren. apply look_there. apply Hl. assumption.
  - intros P HP. constructor. apply Hp. eapply haspred_var_inv. eassumption.
Qed.

Lemma wren_restr P G D r : wren D r G -> wren (erestr P :: D) r (erestr P :: G).
Proof.
  intros [Hwf [Hl Hp]]. repeat split.
  - constructor; assumption.
  - intros n A k Hn. constructor. apply Hl. eapply lookup_restr_inv. eassumption.
  - intros Q HQ. destruct (haspred_restr_cases _ _ _ HQ) as [->|[H|[-> ->]]].
    + constructor.
    + constructor. apply Hp. assumption.
    + apply hp_erase. constructor.
Qed.

Lemma wren_unrestr P G D r : wren D r (erestr P :: G) -> wren D r G.
Proof.
  intros [Hwf [Hl Hp]]. repeat split; [assumption | |].
  - intros n A k Hn. apply Hl. constructor. assumption.
  - intros Q HQ. apply Hp. constructor. assumption.
Qed.

Lemma wren_restr_r P G D r : wren D r G -> haspred D P -> wren D r (erestr P :: G).
Proof.
  intros [Hwf [Hl Hp]] HP. repeat split; [assumption | |].
  - intros n A k Hn. apply Hl. eapply lookup_restr_inv. eassumption.
  - intros Q HQ. destruct (haspred_restr_cases _ _ _ HQ) as [->|[H|[-> ->]]].
    + assumption.
    + apply Hp. assumption.
    + apply hp_erase. assumption.
Qed.

Lemma wren_shift B k G D r : wren D r (evar B k :: G) -> wren D (fun n => r (S n)) G.
Proof.
  intros [Hwf [Hl Hp]]. repeat split; [assumption | |].
  - intros n A k' Hn. specialize (Hl (S n) (wk A) k' (look_there _ _ _ _ _ _ Hn)).
    unfold wk in Hl. rewrite ren_ren in Hl. exact Hl.
  - intros Q HQ. apply Hp. constructor. assumption.
Qed.

Lemma ren_wk_shift r t : ren r (wk t) = ren (fun n => r (S n)) t.
Proof. unfold wk. rewrite ren_ren. reflexivity. Qed.

(** ** Statements *)

Definition Rwf G := RenCtx G.
Definition Risty G A k := RenCtx G /\ forall D r, wren D r G -> isty D (ren r A) k.
Definition Rtyp G t A k := RenCtx G /\ forall D r, wren D r G -> typ D (ren r t) (ren r A) k.
Definition Rtyeq G A B k := RenCtx G /\ forall D r, wren D r G -> tyeq D (ren r A) (ren r B) k.
Definition Rtmeq G a b A k := RenCtx G /\ forall D r, wren D r G -> tmeq D (ren r a) (ren r b) (ren r A) k.

Lemma wren_Jctx G A k D r :
  RenCtx (Jctx G A k) -> wren D r G -> wren (Jctx D (ren r A) k) (upr_n 3 r) (Jctx G A k).
Proof.
  intros HR Hr. unfold Jctx in *. cbn [upr_n].
  apply wren_up; [exact HR| |].
  - apply wren_up; [exact (proj1 HR)| |].
    + apply wren_up; [exact (proj1 (proj1 HR)) | exact Hr | reflexivity].
    + rewrite <- wk_ren. reflexivity.
  - cbn. rewrite <- !wk_ren. reflexivity.
Qed.

Lemma wren_Lam G A i D r :
  RenCtx (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) -> wren D r G ->
  wren (erestr Pc :: evar (wk (ren r A)) (kG i) :: evar (ren r A) (kG i) :: D) (upr (upr r))
       (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G).
Proof.
  intros HR Hr. apply wren_restr. cbn [RenCtx] in HR.
  apply wren_up; [exact HR | |].
  - apply wren_up; [exact (proj1 HR) | exact Hr | reflexivity].
  - rewrite <- wk_ren. reflexivity.
Qed.

Ltac ren_rw :=
  repeat first
    [ rewrite ren_inst1 | rewrite ren_inst3 | rewrite ren_reflinst | rewrite ren_boxinst
    | rewrite ren_sinl | rewrite ren_sinr | rewrite ren_wk | rewrite ren_uprS_wk_ren ].

Ltac destr_R :=
  repeat match goal with
         | H : Rwf _ |- _ => unfold Rwf in H
         | H : Risty _ _ _ |- _ => destruct H
         | H : Rtyp _ _ _ _ |- _ => destruct H
         | H : Rtyeq _ _ _ _ |- _ => destruct H
         | H : Rtmeq _ _ _ _ _ |- _ => destruct H
         end.

Ltac ren_ctx :=
  cbn [RenCtx Jctx] in *; first [ assumption | tauto | (repeat split; assumption) | intuition idtac ].

Ltac wren_solve :=
  first
    [ eassumption
    | apply wren_restr; wren_solve
    | apply wren_Jctx; [ren_ctx | wren_solve]
    | apply wren_Lam; [ren_ctx | wren_solve]
    | eapply wren_up; [ren_ctx | wren_solve | try reflexivity; ren_rw; reflexivity] ].

Ltac ren_rw_back :=
  repeat first
    [ rewrite <- ren_reflinst | rewrite <- ren_boxinst | rewrite <- ren_sinl | rewrite <- ren_sinr
    | rewrite <- ren_inst1 | rewrite <- ren_inst3 | rewrite <- ren_wk | rewrite <- ren_uprS_wk_ren ].

Ltac ren_prem Hr :=
  first
    [ assumption
    | match goal with
      | H : forall D r, wren D r _ -> _ |- _ => eapply H; wren_solve
      end
    | progress ren_rw_back; match goal with
      | H : forall D r, wren D r _ -> _ |- _ => eapply H; wren_solve
      end
    | apply (proj1 (proj2 Hr))
    | apply (proj2 (proj2 Hr)); assumption
    | apply (proj1 Hr)
    | apply (proj2 (proj2 Hr)); constructor ].

Ltac ren_case rule :=
  destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren] in *; ren_rw;
                             eapply rule; ren_prem Hr].

Theorem renaming :
  (forall G, wf G -> Rwf G) /\
  (forall G A k, isty G A k -> Risty G A k) /\
  (forall G t A k, typ G t A k -> Rtyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Rtyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Rtmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  - exact I.
  - destr_R. cbn. split; assumption.
  - exact H.
  - ren_case decode.
  - ren_case decode_erased.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply isty_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case isty_subst.
  - split; [assumption | intros ?D ?r ?Hr; cbn; apply ty_var; [apply (proj1 Hr) | apply (proj1 (proj2 Hr)); assumption]].
  - ren_case ty_conv.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply ty_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case ty_typeform.
  - ren_case ty_ghostform.
  - ren_case ty_propform.
  - ren_case ty_cumulT.
  - ren_case ty_cumulG.
  - ren_case ty_liftT.
  - ren_case ty_liftG.
  - ren_case ty_lowerT.
  - ren_case ty_lowerG.
  - ren_case ty_piform.
  - ren_case ty_lam.
  - ren_case ty_app.
  - ren_case ty_unitform.
  - ren_case ty_star.
  - ren_case ty_emptyform.
  - ren_case ty_exfalso.
  - ren_case ty_idform.
  - ren_case ty_refl.
  - ren_case ty_J.
  - ren_case ty_Hc.
  - ren_case ty_He.
  - ren_case ty_openform.
  - ren_case ty_box.
  - ren_case ty_unbox.
  - ren_case ty_closedform.
  - ren_case ty_cbox.
  - ren_case ty_letbox.
  - ren_case ty_extform.
  - ren_case ty_inS.
  - ren_case ty_outS.
  - ren_case ty_dummy.
  - ren_case ty_fallform.
  - ren_case ty_Lam.
  - ren_case ty_inst.
  - ren_case ty_unitTform.
  - ren_case ty_starT.
  - ren_case ty_sigform.
  - ren_case ty_pair.
  - ren_case ty_fst.
  - ren_case ty_snd.
  - ren_case ty_sumform.
  - ren_case ty_inl.
  - ren_case ty_inr.
  - ren_case ty_case.
  - ren_case ty_subst.
  - ren_case tyeq_decode.
  - ren_case tyeq_decode_erased.
  - ren_case tyeq_refl.
  - ren_case tyeq_sym.
  - ren_case tyeq_trans.
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply tyeq_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - ren_case tyeq_subst.
  - ren_case eq_refl'.
  - ren_case eq_sym.
  - ren_case eq_trans.
  - ren_case eq_conv.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply eq_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case eq_cumulT.
  - ren_case eq_cumulG.
  - ren_case eq_liftT.
  - ren_case eq_liftG.
  - ren_case eq_lowerT.
  - ren_case eq_lowerG.
  - ren_case eq_contracted.
  - ren_case prop_irr.
  - ren_case ghost_irr.
  - ren_case pi_beta.
  - ren_case pi_eta.
  - ren_case J_beta.
  - ren_case H_beta.
  - ren_case J_beta_refl.
  - ren_case H_beta_refl.
  - ren_case open_beta.
  - ren_case open_eta.
  - ren_case closed_beta.
  - ren_case ext_beta.
  - ren_case ext_eta.
  - ren_case ext_irr.
  - ren_case fall_beta.
  - ren_case fall_eta.
  - ren_case fall_irr.
  - ren_case cong_pi.
  - ren_case cong_app.
  - ren_case cong_id.
  - ren_case cong_outS.
  - ren_case cong_lam.
  - ren_case cong_exfalso.
  - ren_case cong_refl.
  - ren_case cong_J.
  - ren_case cong_Hc.
  - ren_case cong_He.
  - ren_case cong_open.
  - ren_case cong_box.
  - ren_case cong_unbox.
  - ren_case cong_closed.
  - ren_case cong_cbox.
  - ren_case cong_letbox.
  - ren_case cong_ext.
  - ren_case cong_inS.
  - ren_case cong_dummy.
  - ren_case cong_fall.
  - ren_case cong_Lam.
  - ren_case cong_inst.
  - ren_case unitT_eta.
  - ren_case sig_beta1.
  - ren_case sig_beta2.
  - ren_case sig_eta.
  - ren_case sum_beta_inl.
  - ren_case sum_beta_inr.
  - ren_case cong_sig.
  - ren_case cong_pair.
  - ren_case cong_fst.
  - ren_case cong_snd.
  - ren_case cong_sum.
  - ren_case cong_inl.
  - ren_case cong_inr.
  - ren_case cong_case.
  - ren_case eq_subst.
Qed.
