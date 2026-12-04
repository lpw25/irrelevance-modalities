(** * Conversion renamings: renamings that may send a variable to one of an
    equal type. They give renaming, context conversion and their
    combination. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen NDecl.

Lemma lookup_isty G n A k : wf G -> lookup G n A k -> isty G A k.
Proof.
  intros Hw H. induction H.
  - destruct (wf_inv_var _ _ _ Hw) as [HG HA]. exact (isty_wk _ _ _ _ _ HA HA).
  - destruct (wf_inv_var _ _ _ Hw) as [HG HB]. exact (isty_wk _ _ _ _ _ (IHlookup HG) HB).
  - exact (isty_wkr _ _ _ _ (IHlookup (wf_inv_restr _ _ Hw))).
Qed.

Definition wrenc (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wf D /\ (forall n A k, lookup G n A k -> exists A', lookup D (r n) A' k /\ tyeq D A' (ren r A) k) /\
  (forall P, haspred G P -> haspred D P).

Lemma wren_wrenc D r G : wren D r G -> wrenc D r G.
Proof.
  intros [Hw [Hl Hp]]. repeat split; [exact Hw | | exact Hp].
  intros n A k Hn. exists (ren r A). split; [exact (Hl _ _ _ Hn)|].
  apply tyeq_refl. exact (lookup_isty _ _ _ _ Hw (Hl _ _ _ Hn)).
Qed.

(** Renaming facts for the entries of a context, carried through the
    induction so that binder cases can extend a renaming. *)
Fixpoint RenCtxC (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => RenCtxC G /\ (forall D r, wrenc D r G -> isty D (ren r A) k)
  | erestr _ :: G => RenCtxC G
  end.

Lemma wrenc_ext A A' k G D r :
  wrenc D r G -> isty D A' k -> tyeq D A' (ren r A) k -> wrenc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros [Hwf [Hl Hp]] HA HE. repeat split.
  - constructor; assumption.
  - intros n B k' Hn. inversion Hn; subst.
    + exists (wk A'). split; [apply look_here|]. cbn. rewrite <- wk_ren. exact (tyeq_wk _ _ _ _ _ _ HE HA).
    + match goal with H : lookup G _ _ _ |- _ => destruct (Hl _ _ _ H) as [A'' [HL HE']] end.
      exists (wk A''). split; [cbn; apply look_there; exact HL|]. cbn. rewrite <- wk_ren.
      exact (tyeq_wk _ _ _ _ _ _ HE' HA).
  - intros P HP. constructor. apply Hp. eapply haspred_var_inv. eassumption.
Qed.

Lemma wrenc_up A A' k G D r :
  RenCtxC (evar A k :: G) -> wrenc D r G -> A' = ren r A -> wrenc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros [HG HA] Hr ->. pose proof (HA _ _ Hr) as HiA.
  exact (wrenc_ext _ _ _ _ _ _ Hr HiA (tyeq_refl _ _ _ HiA)).
Qed.

Lemma wrenc_restr P G D r : wrenc D r G -> wrenc (erestr P :: D) r (erestr P :: G).
Proof.
  intros [Hwf [Hl Hp]]. repeat split.
  - constructor; assumption.
  - intros n A k Hn. destruct (Hl _ _ _ (lookup_restr_inv _ _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [constructor; exact HL | apply tyeq_wkr; exact HE].
  - intros Q HQ. destruct (haspred_restr_cases _ _ _ HQ) as [->|[H|[-> ->]]].
    + constructor.
    + constructor. apply Hp. assumption.
    + apply hp_erase. constructor.
Qed.

Lemma wrenc_unrestr P G D r : wrenc D r (erestr P :: G) -> wrenc D r G.
Proof.
  intros [Hwf [Hl Hp]]. repeat split; [assumption | |].
  - intros n A k Hn. apply Hl. constructor. assumption.
  - intros Q HQ. apply Hp. constructor. assumption.
Qed.

Lemma wrenc_restr_r P G D r : wrenc D r G -> haspred D P -> wrenc D r (erestr P :: G).
Proof.
  intros [Hwf [Hl Hp]] HP. repeat split; [assumption | |].
  - intros n A k Hn. apply Hl. eapply lookup_restr_inv. eassumption.
  - intros Q HQ. destruct (haspred_restr_cases _ _ _ HQ) as [->|[H|[-> ->]]].
    + assumption.
    + apply Hp. assumption.
    + apply hp_erase. assumption.
Qed.

Lemma wrenc_shift B k G D r : wrenc D r (evar B k :: G) -> wrenc D (fun n => r (S n)) G.
Proof.
  intros [Hwf [Hl Hp]]. repeat split; [assumption | |].
  - intros n A k' Hn. destruct (Hl (S n) (wk A) k' (look_there _ _ _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [exact HL|]. rewrite ren_wk_shift in HE. exact HE.
  - intros Q HQ. apply Hp. constructor. assumption.
Qed.


(** ** Statements *)

Definition Cwf G := RenCtxC G.
Definition Cisty G A k := RenCtxC G /\ forall D r, wrenc D r G -> isty D (ren r A) k.
Definition Ctyp G t A k := RenCtxC G /\ forall D r, wrenc D r G -> typ D (ren r t) (ren r A) k.
Definition Ctyeq G A B k := RenCtxC G /\ forall D r, wrenc D r G -> tyeq D (ren r A) (ren r B) k.
Definition Ctmeq G a b A k := RenCtxC G /\ forall D r, wrenc D r G -> tmeq D (ren r a) (ren r b) (ren r A) k.

Lemma wrenc_Jctx G A k D r :
  RenCtxC (Jctx G A k) -> wrenc D r G -> wrenc (Jctx D (ren r A) k) (upr_n 3 r) (Jctx G A k).
Proof.
  intros HR Hr. unfold Jctx in *. cbn [upr_n].
  apply wrenc_up; [exact HR| |].
  - apply wrenc_up; [exact (proj1 HR)| |].
    + apply wrenc_up; [exact (proj1 (proj1 HR)) | exact Hr | reflexivity].
    + rewrite <- wk_ren. reflexivity.
  - cbn. rewrite <- !wk_ren. reflexivity.
Qed.

Lemma wrenc_Lam G A i D r :
  RenCtxC (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) -> wrenc D r G ->
  wrenc (erestr Pc :: evar (wk (ren r A)) (kG i) :: evar (ren r A) (kG i) :: D) (upr (upr r))
       (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G).
Proof.
  intros HR Hr. apply wrenc_restr. cbn [RenCtxC] in HR.
  apply wrenc_up; [exact HR | |].
  - apply wrenc_up; [exact (proj1 HR) | exact Hr | reflexivity].
  - rewrite <- wk_ren. reflexivity.
Qed.

Ltac renc_rw :=
  repeat first
    [ rewrite ren_inst1 | rewrite ren_inst3 | rewrite ren_reflinst | rewrite ren_boxinst
    | rewrite ren_sinl | rewrite ren_sinr | rewrite ren_wk | rewrite ren_uprS_wk_ren ].

Ltac destr_C :=
  repeat match goal with
         | H : Cwf _ |- _ => unfold Cwf in H
         | H : Cisty _ _ _ |- _ => destruct H
         | H : Ctyp _ _ _ _ |- _ => destruct H
         | H : Ctyeq _ _ _ _ |- _ => destruct H
         | H : Ctmeq _ _ _ _ _ |- _ => destruct H
         end.

Ltac renc_ctx :=
  cbn [RenCtxC Jctx] in *; first [ assumption | tauto | (repeat split; assumption) | intuition idtac ].

Ltac wrenc_solve :=
  first
    [ eassumption
    | apply wrenc_restr; wrenc_solve
    | apply wrenc_Jctx; [renc_ctx | wrenc_solve]
    | apply wrenc_Lam; [renc_ctx | wrenc_solve]
    | eapply wrenc_up; [renc_ctx | wrenc_solve | try reflexivity; renc_rw; reflexivity] ].

Ltac renc_rw_back :=
  repeat first
    [ rewrite <- ren_reflinst | rewrite <- ren_boxinst | rewrite <- ren_sinl | rewrite <- ren_sinr
    | rewrite <- ren_inst1 | rewrite <- ren_inst3 | rewrite <- ren_wk | rewrite <- ren_uprS_wk_ren ].

Ltac renc_prem Hr :=
  first
    [ assumption
    | match goal with
      | H : forall D r, wrenc D r _ -> _ |- _ => eapply H; wrenc_solve
      end
    | progress renc_rw_back; match goal with
      | H : forall D r, wrenc D r _ -> _ |- _ => eapply H; wrenc_solve
      end
    | apply (proj1 (proj2 Hr))
    | apply (proj2 (proj2 Hr)); assumption
    | apply (proj1 Hr)
    | apply (proj2 (proj2 Hr)); constructor ].

Ltac renc_case rule :=
  destr_C; split; [renc_ctx | intros ?D ?r ?Hr; cbn [ren] in *; renc_rw;
                             eapply rule; renc_prem Hr].

Theorem renaming_conv :
  (forall G, wf G -> Cwf G) /\
  (forall G A k, isty G A k -> Cisty G A k) /\
  (forall G t A k, typ G t A k -> Ctyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ctyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ctmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  - exact I.
  - destr_C. cbn. split; assumption.
  - exact H.
  - renc_case decode.
  - renc_case decode_erased.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply isty_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case isty_subst.
  - split; [assumption | intros ?D ?r ?Hr; cbn;
      match goal with H : lookup _ _ _ _ |- _ => destruct (proj1 (proj2 Hr) _ _ _ H) as [A' [HL HE]] end;
      eapply ty_conv; [apply ty_var; [apply (proj1 Hr) | exact HL] | exact HE]].
  - renc_case ty_conv.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply ty_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case ty_typeform.
  - renc_case ty_ghostform.
  - renc_case ty_propform.
  - renc_case ty_cumulT.
  - renc_case ty_cumulG.
  - renc_case ty_liftT.
  - renc_case ty_liftG.
  - renc_case ty_lowerT.
  - renc_case ty_lowerG.
  - renc_case ty_piform.
  - renc_case ty_lam.
  - renc_case ty_app.
  - renc_case ty_unitform.
  - renc_case ty_star.
  - renc_case ty_emptyform.
  - renc_case ty_exfalso.
  - renc_case ty_idform.
  - renc_case ty_refl.
  - renc_case ty_J.
  - renc_case ty_Hc.
  - renc_case ty_He.
  - renc_case ty_openform.
  - renc_case ty_box.
  - renc_case ty_unbox.
  - renc_case ty_closedform.
  - renc_case ty_cbox.
  - renc_case ty_letbox.
  - renc_case ty_extform.
  - renc_case ty_inS.
  - renc_case ty_outS.
  - renc_case ty_dummy.
  - renc_case ty_fallform.
  - renc_case ty_Lam.
  - renc_case ty_inst.
  - renc_case ty_unitTform.
  - renc_case ty_starT.
  - renc_case ty_sigform.
  - renc_case ty_pair.
  - renc_case ty_fst.
  - renc_case ty_snd.
  - renc_case ty_sumform.
  - renc_case ty_inl.
  - renc_case ty_inr.
  - renc_case ty_case.
  - renc_case ty_subst.
  - renc_case tyeq_decode.
  - renc_case tyeq_decode_erased.
  - renc_case tyeq_refl.
  - renc_case tyeq_sym.
  - renc_case tyeq_trans.
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply tyeq_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - renc_case tyeq_subst.
  - renc_case eq_refl'.
  - renc_case eq_sym.
  - renc_case eq_trans.
  - renc_case eq_conv.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply eq_discharge; [apply (proj2 (proj2 Hr)); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case eq_cumulT.
  - renc_case eq_cumulG.
  - renc_case eq_liftT.
  - renc_case eq_liftG.
  - renc_case eq_lowerT.
  - renc_case eq_lowerG.
  - renc_case eq_contracted.
  - renc_case prop_irr.
  - renc_case ghost_irr.
  - renc_case pi_beta.
  - renc_case pi_eta.
  - renc_case J_beta.
  - renc_case H_beta.
  - renc_case J_beta_refl.
  - renc_case H_beta_refl.
  - renc_case open_beta.
  - renc_case open_eta.
  - renc_case closed_beta.
  - renc_case ext_beta.
  - renc_case ext_eta.
  - renc_case ext_irr.
  - renc_case fall_beta.
  - renc_case fall_eta.
  - renc_case fall_irr.
  - renc_case cong_pi.
  - renc_case cong_app.
  - renc_case cong_id.
  - renc_case cong_outS.
  - renc_case cong_lam.
  - renc_case cong_exfalso.
  - renc_case cong_refl.
  - renc_case cong_J.
  - renc_case cong_Hc.
  - renc_case cong_He.
  - renc_case cong_open.
  - renc_case cong_box.
  - renc_case cong_unbox.
  - renc_case cong_closed.
  - renc_case cong_cbox.
  - renc_case cong_letbox.
  - renc_case cong_ext.
  - renc_case cong_inS.
  - renc_case cong_dummy.
  - renc_case cong_fall.
  - renc_case cong_Lam.
  - renc_case cong_inst.
  - renc_case unitT_eta.
  - renc_case sig_beta1.
  - renc_case sig_beta2.
  - renc_case sig_eta.
  - renc_case sum_beta_inl.
  - renc_case sum_beta_inr.
  - renc_case cong_sig.
  - renc_case cong_pair.
  - renc_case cong_fst.
  - renc_case cong_snd.
  - renc_case cong_sum.
  - renc_case cong_inl.
  - renc_case cong_inr.
  - renc_case cong_case.
  - renc_case eq_subst.
Qed.

(** ** Corollaries *)

Lemma ren_upr_id' t : ren (upr (fun n => n)) t = t.
Proof. apply ren_var_id. intros [|n]; reflexivity. Qed.

Lemma RenCtxC_all G : wf G -> RenCtxC G.
Proof. intros H. exact (proj1 renaming_conv G H). Qed.

Lemma renc_isty G A k D r : isty G A k -> wrenc D r G -> isty D (ren r A) k.
Proof. intros H w. exact (proj2 (proj1 (proj2 renaming_conv) _ _ _ H) D r w). Qed.
Lemma renc_typ G t A k D r : typ G t A k -> wrenc D r G -> typ D (ren r t) (ren r A) k.
Proof. intros H w. exact (proj2 (proj1 (proj2 (proj2 renaming_conv)) _ _ _ _ H) D r w). Qed.
Lemma renc_tyeq G A B k D r : tyeq G A B k -> wrenc D r G -> tyeq D (ren r A) (ren r B) k.
Proof. intros H w. exact (proj2 (proj1 (proj2 (proj2 (proj2 renaming_conv))) _ _ _ _ H) D r w). Qed.
Lemma renc_tmeq G a b A k D r : tmeq G a b A k -> wrenc D r G -> tmeq D (ren r a) (ren r b) (ren r A) k.
Proof. intros H w. exact (proj2 (proj2 (proj2 (proj2 (proj2 renaming_conv))) _ _ _ _ _ H) D r w). Qed.

Lemma wrenc_id G : wf G -> wrenc G (fun n => n) G.
Proof. intros H. apply wren_wrenc, wren_id, H. Qed.

Lemma wrenc_comp E D G s r : wren E s D -> wrenc D r G -> wrenc E (fun n => s (r n)) G.
Proof.
  intros ws [Hw [Hl Hp]]. repeat split; [exact (proj1 ws) | | intros P HP; exact (proj2 (proj2 ws) _ (Hp _ HP))].
  intros n A k Hn. destruct (Hl _ _ _ Hn) as [A' [HL HE]].
  exists (ren s A'). split; [exact (proj1 (proj2 ws) _ _ _ HL)|].
  pose proof (ren_tyeq _ _ _ _ _ _ HE ws) as H. rewrite ren_ren in H. exact H.
Qed.

(** Context conversion at the head. *)
Lemma wrenc_head G A A' k : wf G -> isty G A' k -> tyeq G A' A k ->
  wrenc (evar A' k :: G) (upr (fun n => n)) (evar A k :: G).
Proof.
  intros Hw HA E. apply (wrenc_ext A A' k G G (fun n => n) (wrenc_id _ Hw) HA). rewrite ren_id. exact E.
Qed.

Lemma typ_ctx_conv G A A' k t T k' : typ (evar A k :: G) t T k' -> isty G A' k -> tyeq G A' A k ->
  typ (evar A' k :: G) t T k'.
Proof.
  intros Ht HA E. pose proof (renc_typ _ _ _ _ _ _ Ht (wrenc_head _ _ _ _ (isty_wf _ _ _ HA) HA E)) as H.
  rewrite !ren_upr_id' in H. exact H.
Qed.

Lemma tmeq_ctx_conv G A A' k a b T k' : tmeq (evar A k :: G) a b T k' -> isty G A' k -> tyeq G A' A k ->
  tmeq (evar A' k :: G) a b T k'.
Proof.
  intros Ht HA E. pose proof (renc_tmeq _ _ _ _ _ _ _ Ht (wrenc_head _ _ _ _ (isty_wf _ _ _ HA) HA E)) as H.
  rewrite !ren_upr_id' in H. exact H.
Qed.

Lemma isty_ctx_conv G A A' k T k' : isty (evar A k :: G) T k' -> isty G A' k -> tyeq G A' A k ->
  isty (evar A' k :: G) T k'.
Proof.
  intros Ht HA E. pose proof (renc_isty _ _ _ _ _ Ht (wrenc_head _ _ _ _ (isty_wf _ _ _ HA) HA E)) as H.
  rewrite !ren_upr_id' in H. exact H.
Qed.

Lemma tyeq_ctx_conv G A A' k T T' k' : tyeq (evar A k :: G) T T' k' -> isty G A' k -> tyeq G A' A k ->
  tyeq (evar A' k :: G) T T' k'.
Proof.
  intros Ht HA E. pose proof (renc_tyeq _ _ _ _ _ _ Ht (wrenc_head _ _ _ _ (isty_wf _ _ _ HA) HA E)) as H.
  rewrite !ren_upr_id' in H. exact H.
Qed.
