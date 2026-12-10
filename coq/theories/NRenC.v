(** * Conversion renamings: renamings that may send a variable to one of an
    equal type. They give renaming, context conversion and their
    combination. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

(** Types of variables are types; a crisp variable's type is a type
    under a [♭]-lock. *)
Lemma look_isty :
  (forall G n A k, lookup G n A k -> wf G -> isty G A k) /\
  (forall G n A k, clookup G n A k -> wf G -> isty (elock Mflat :: G) A k).
Proof.
  apply look_mut; intros.
  - destruct (wf_inv_var _ _ _ H) as [HG HA]. exact (isty_wk _ _ _ _ _ HA HA).
  - destruct (wf_inv_var _ _ _ H0) as [HG HB]. exact (isty_wk _ _ _ _ _ (H HG) HB).
  - exact (isty_wkr _ _ _ (H (wf_inv_restr _ H0))).
  - destruct (wf_inv_crisp _ _ _ H) as [HG HA].
    exact (ren_isty _ _ _ _ _ (isty_flat_out _ _ _ HA) (wren_wkc _ _ _ H)).
  - destruct (wf_inv_crisp _ _ _ H0) as [HG HB].
    exact (ren_isty _ _ _ _ _ (H HG) (wren_wkc _ _ _ H0)).
  - exact (isty_sharp_in _ _ _ (H (wf_inv_lock _ _ H0))).
  - exact (H (wf_inv_lock _ _ H0)).
  - destruct (wf_inv_crisp _ _ _ H) as [HG HA].
    exact (ren_isty _ _ _ _ _ HA (wren_lock _ _ _ _ (wren_wkc _ _ _ H))).
  - destruct (wf_inv_var _ _ _ H0) as [HG HB].
    exact (ren_isty _ _ _ _ _ (H HG) (wren_lock _ _ _ _ (wren_wk1 _ _ _ H0))).
  - destruct (wf_inv_crisp _ _ _ H0) as [HG HB].
    exact (ren_isty _ _ _ _ _ (H HG) (wren_lock _ _ _ _ (wren_wkc _ _ _ H0))).
  - pose proof (H (wf_inv_restr _ H0)) as R.
    pose proof (wren_lock Mflat _ _ _ (wren_wkr _ (wf_inv_restr _ H0))) as w.
    pose proof (ren_isty _ _ _ _ _ R w) as R'. rewrite ren_id in R'. exact R'.
  - pose proof (H (wf_inv_lock _ _ H0)) as R.
    exact (isty_wren_id _ _ _ _ R (wren_flat_dup _ (wf_inv_lock _ _ H0))).
  - pose proof (isty_sharp_in _ _ _ (H (wf_inv_lock _ _ H0))) as R.
    exact (isty_wren_id _ _ _ _ R (wren_flat_sharp _ (wf_inv_lock _ _ H0))).
  - exact (isty_wren_id _ _ _ _ (H H0) (wren_flat_in_phase _ H0 h)).
Qed.

Lemma lookup_isty G n A k : wf G -> lookup G n A k -> isty G A k.
Proof. intros Hw H. exact (proj1 look_isty _ _ _ _ H Hw). Qed.

Lemma clookup_isty G n A k : wf G -> clookup G n A k -> isty (elock Mflat :: G) A k.
Proof. intros Hw H. exact (proj2 look_isty _ _ _ _ H Hw). Qed.

(** Conversion renamings: a variable goes to one of an equal type; a
    crisp variable to a crisp one, of a type equal under a [♭]-lock. *)
Definition wrenc (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wf D /\ (forall n A k, lookup G n A k -> exists A', lookup D (r n) A' k /\ tyeq D A' (ren r A) k) /\
  (haspred G -> haspred D) /\
  (forall n A k, clookup G n A k -> exists A', clookup D (r n) A' k /\ tyeq (elock Mflat :: D) A' (ren r A) k).

Lemma wren_wrenc D r G : wren D r G -> wrenc D r G.
Proof.
  intros (Hw & Hl & Hp & Hc). repeat split; [exact Hw | | exact Hp |].
  - intros n A k Hn. exists (ren r A). split; [exact (Hl _ _ _ Hn)|].
    apply tyeq_refl. exact (lookup_isty _ _ _ _ Hw (Hl _ _ _ Hn)).
  - intros n A k Hn. exists (ren r A). split; [exact (Hc _ _ _ Hn)|].
    apply tyeq_refl. exact (clookup_isty _ _ _ _ Hw (Hc _ _ _ Hn)).
Qed.

(** Renaming facts for the entries of a context, carried through the
    induction so that binder cases can extend a renaming. *)
Fixpoint RenCtxC (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => RenCtxC G /\ (forall D r, wrenc D r G -> isty D (ren r A) k)
  | erestr :: G => RenCtxC G
  | ecrisp A k :: G => RenCtxC G /\ (forall D r, wrenc D r (elock Mflat :: G) -> isty D (ren r A) k)
  | elock _ :: G => RenCtxC G
  end.

(** The phase case of a crisp lookup, for conversion renamings. *)
Lemma wrenc_cl_phase D r G : wrenc D r G -> forall n A k, lookup G n A k -> haspred G ->
  exists A', clookup D (r n) A' k /\ tyeq (elock Mflat :: D) A' (ren r A) k.
Proof.
  intros (Hwf & Hl & Hp & Hc) n A k L HP. destruct (Hl _ _ _ L) as [A' [HL HE]].
  pose proof (Hp HP) as HP'. exists A'. split; [apply cl_phase; assumption|].
  exact (tyeq_wren_id _ _ _ _ _ HE (wren_flat_in_phase _ Hwf HP')).
Qed.

Lemma wrenc_ext A A' k G D r :
  wrenc D r G -> isty D A' k -> tyeq D A' (ren r A) k -> wrenc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros Hr HA HE. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (evar A' k :: D)) by (constructor; assumption).
  assert (Hl' : forall n B k', lookup (evar A k :: G) n B k' ->
             exists A0, lookup (evar A' k :: D) (upr r n) A0 k' /\ tyeq (evar A' k :: D) A0 (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + exists (wk A'). split; [apply look_here|]. cbn. rewrite <- wk_ren. exact (tyeq_wk _ _ _ _ _ _ HE HA).
    + match goal with H : lookup G _ _ _ |- _ => destruct (Hl _ _ _ H) as [A'' [HL HE']] end.
      exists (wk A''). split; [cbn; apply look_there; exact HL|]. cbn. rewrite <- wk_ren.
      exact (tyeq_wk _ _ _ _ _ _ HE' HA). }
  assert (Hp' : haspred (evar A k :: G) -> haspred (evar A' k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_var_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | (n' & A0 & -> & -> & Hn')].
  - destruct (Hl' _ _ _ L) as [A0 [HL HE0]]. exists A0. split; [apply cl_phase; [exact HL | exact (Hp' HP)]|].
    exact (tyeq_wren_id _ _ _ _ _ HE0 (wren_flat_in_phase _ Hw (Hp' HP))).
  - destruct (Hc _ _ _ Hn') as [A'' [HL HE']]. exists (wk A''). split; [cbn; apply cl_there; exact HL|].
    cbn. rewrite <- wk_ren. exact (ren_tyeq _ _ _ _ _ _ HE' (wren_lock _ _ _ _ (wren_wk1 _ _ _ Hw))).
Qed.

Lemma wrenc_up A A' k G D r :
  RenCtxC (evar A k :: G) -> wrenc D r G -> A' = ren r A -> wrenc (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros [HG HA] Hr ->. pose proof (HA _ _ Hr) as HiA.
  exact (wrenc_ext _ _ _ _ _ _ Hr HiA (tyeq_refl _ _ _ HiA)).
Qed.

Lemma wrenc_lock m G D r : wrenc D r G -> wrenc (elock m :: D) r (elock m :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (elock m :: D)) by (constructor; assumption).
  assert (Hl' : forall n A k, lookup (elock m :: G) n A k ->
             exists A', lookup (elock m :: D) (r n) A' k /\ tyeq (elock m :: D) A' (ren r A) k).
  { intros n A k Hn. inversion Hn; subst.
    + match goal with H : lookup G _ _ _ |- _ => destruct (Hl _ _ _ H) as [A' [HL HE]] end.
      exists A'. split; [apply look_sharp; exact HL | exact (tyeq_sharp_in _ _ _ _ HE)].
    + match goal with H : clookup G _ _ _ |- _ => destruct (Hc _ _ _ H) as [A' [HL HE]] end.
      exists A'. split; [apply look_flat; exact HL | exact HE]. }
  assert (Hp' : haspred (elock m :: G) -> haspred (elock m :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_lock_inv. eassumption. }
  repeat split; try assumption.
  intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
  - destruct (Hl' _ _ _ L) as [A0 [HL HE0]]. exists A0. split; [apply cl_phase; [exact HL | exact (Hp' HP)]|].
    exact (tyeq_wren_id _ _ _ _ _ HE0 (wren_flat_in_phase _ Hw (Hp' HP))).
  - destruct m.
    + destruct (Hc _ _ _ H) as [A' [HL HE]]. exists A'. split; [apply cl_flat; exact HL|].
      exact (tyeq_wren_id _ _ _ _ _ HE (wren_flat_dup _ Hwf)).
    + destruct (Hl _ _ _ H) as [A' [HL HE]]. exists A'. split; [apply cl_sharp; exact HL|].
      exact (tyeq_wren_id _ _ _ _ _ (tyeq_sharp_in _ _ _ _ HE) (wren_flat_sharp _ Hwf)).
Qed.

(** A renaming out of [Γ/♯] also renames into [Δ/♯]. *)
Lemma wrenc_sharp_both G D r : wrenc D r (elock Msharp :: G) -> wrenc (elock Msharp :: D) r (elock Msharp :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc). repeat split.
  - constructor. exact Hwf.
  - intros n A k Hn. destruct (Hl _ _ _ Hn) as [A' [HL HE]].
    exists A'. split; [apply look_sharp; exact HL | exact (tyeq_sharp_in _ _ _ _ HE)].
  - intros HP. apply hp_lock. apply Hp. exact HP.
  - intros n A k Hn. destruct (Hl _ _ _ (clookup_lookup _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [apply cl_sharp; exact HL|].
    exact (tyeq_wren_id _ _ _ _ _ (tyeq_sharp_in _ _ _ _ HE) (wren_flat_sharp _ Hwf)).
Qed.

Lemma wrenc_cext A A' k G D r :
  wrenc D r G -> isty (elock Mflat :: D) A' k -> tyeq (elock Mflat :: D) A' (ren r A) k ->
  wrenc (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros Hr HA HE. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (ecrisp A' k :: D)) by (constructor; assumption).
  pose proof (wren_wkc _ _ _ Hw) as w. pose proof (wren_lock Mflat _ _ _ w) as wl.
  assert (HE0 : tyeq D A' (ren r A) k) by exact (tyeq_flat_out _ _ _ _ HE).
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' ->
             exists A0, lookup (ecrisp A' k :: D) (upr r n) A0 k' /\ tyeq (ecrisp A' k :: D) A0 (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + exists (wk A'). split; [apply look_chere|]. cbn. rewrite <- wk_ren. exact (ren_tyeq _ _ _ _ _ _ HE0 w).
    + match goal with H : lookup G _ _ _ |- _ => destruct (Hl _ _ _ H) as [A'' [HL HE']] end.
      exists (wk A''). split; [cbn; apply look_cthere; exact HL|]. cbn. rewrite <- wk_ren.
      exact (ren_tyeq _ _ _ _ _ _ HE' w). }
  assert (Hp' : haspred (ecrisp A k :: G) -> haspred (ecrisp A' k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_crisp_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & A0 & -> & -> & Hn')]].
  - destruct (Hl' _ _ _ L) as [A0 [HL HE1]]. exists A0. split; [apply cl_phase; [exact HL | exact (Hp' HP)]|].
    exact (tyeq_wren_id _ _ _ _ _ HE1 (wren_flat_in_phase _ Hw (Hp' HP))).
  - exists (wk A'). split; [apply cl_here|]. cbn. rewrite <- wk_ren. exact (ren_tyeq _ _ _ _ _ _ HE wl).
  - destruct (Hc _ _ _ Hn') as [A'' [HL HE']]. exists (wk A''). split; [cbn; apply cl_cthere; exact HL|].
    cbn. rewrite <- wk_ren. exact (ren_tyeq _ _ _ _ _ _ HE' wl).
Qed.

Lemma wrenc_cup A A' k G D r :
  RenCtxC (ecrisp A k :: G) -> wrenc D r G -> A' = ren r A -> wrenc (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros [HG HA] Hr ->. pose proof (HA _ _ (wrenc_lock Mflat _ _ _ Hr)) as HiA.
  exact (wrenc_cext _ _ _ _ _ _ Hr HiA (tyeq_refl _ _ _ HiA)).
Qed.

Lemma wrenc_restr G D r : wrenc D r G -> wrenc (erestr :: D) r (erestr :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (erestr :: D)) by (constructor; assumption).
  assert (Hl' : forall n A k, lookup (erestr :: G) n A k ->
             exists A', lookup (erestr :: D) (r n) A' k /\ tyeq (erestr :: D) A' (ren r A) k).
  { intros n A k Hn. destruct (Hl _ _ _ (lookup_restr_inv _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [constructor; exact HL | apply tyeq_wkr; exact HE]. }
  assert (Hp' : haspred (erestr :: G) -> haspred (erestr :: D)).
  { intros _. first [constructor | assumption]. }
  repeat split; try assumption.
  intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
  - destruct (Hl' _ _ _ L) as [A0 [HL HE0]]. exists A0. split; [apply cl_phase; [exact HL | exact (Hp' HP)]|].
    exact (tyeq_wren_id _ _ _ _ _ HE0 (wren_flat_in_phase _ Hw (Hp' HP))).
  - destruct (Hc _ _ _ H) as [A' [HL HE]]. exists A'. split; [constructor; exact HL|].
    exact (tyeq_wren_id _ _ _ _ _ HE (wren_lock Mflat _ _ _ (wren_wkr _ Hwf))).
Qed.

Lemma wrenc_unrestr G D r : wrenc D r (erestr :: G) -> wrenc D r G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k Hn. apply Hl. constructor. assumption.
  - intros HQ. apply Hp. constructor; assumption.
  - intros n A k Hn. apply Hc. constructor. assumption.
Qed.

Lemma wrenc_restr_r G D r : wrenc D r G -> haspred D -> wrenc D r (erestr :: G).
Proof.
  intros Hr HP. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hp' : haspred (erestr :: G) -> haspred D).
  { intros _. first [constructor | assumption]. }
  repeat split; try assumption.
  - intros n A k Hn. apply Hl. eapply lookup_restr_inv. eassumption.
  - intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP'] | H].
    + destruct (Hl _ _ _ (lookup_restr_inv _ _ _ _ L)) as [A0 [HL HE0]].
      exists A0. split; [apply cl_phase; [exact HL | exact (Hp' HP')]|].
      exact (tyeq_wren_id _ _ _ _ _ HE0 (wren_flat_in_phase _ Hwf (Hp' HP'))).
    + apply Hc. exact H.
Qed.

Lemma wrenc_shift B k G D r : wrenc D r (evar B k :: G) -> wrenc D (fun n => r (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. destruct (Hl (S n) (wk A) k' (look_there _ _ _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [exact HL|]. rewrite ren_wk_shift in HE. exact HE.
  - intros HQ. apply Hp. constructor; assumption.
  - intros n A k' Hn. destruct (Hc (S n) (wk A) k' (cl_there _ _ _ _ _ _ Hn)) as [A' [HL HE]].
    exists A'. split; [exact HL|]. rewrite ren_wk_shift in HE. exact HE.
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

Lemma wrenc_Hctx G A k a D r :
  RenCtxC (Hctx G A k a) -> wrenc D r G -> wrenc (Hctx D (ren r A) k (ren r a)) (upr_n 2 r) (Hctx G A k a).
Proof.
  intros HR Hr. unfold Hctx in *. cbn [upr_n].
  apply wrenc_up; [exact HR| |].
  - apply wrenc_cup; [exact (proj1 HR) | exact Hr | reflexivity].
  - cbn. rewrite <- !wk_ren. reflexivity.
Qed.

Ltac renc_rw :=
  repeat first
    [ rewrite ren_inst1 | rewrite ren_inst3 | rewrite ren_reflinst | rewrite ren_boxinst | rewrite ren_flatinst
    | rewrite ren_sinl | rewrite ren_sinr | rewrite ren_wk | rewrite ren_uprS_wk_ren
    | rewrite ren_inst2 | rewrite ren_packI | rewrite ren_uprS2_ren ].

Ltac destr_C :=
  repeat match goal with
         | H : Cwf _ |- _ => unfold Cwf in H
         | H : Cisty _ _ _ |- _ => destruct H
         | H : Ctyp _ _ _ _ |- _ => destruct H
         | H : Ctyeq _ _ _ _ |- _ => destruct H
         | H : Ctmeq _ _ _ _ _ |- _ => destruct H
         end.

Ltac renc_ctx :=
  cbn [RenCtxC Jctx Hctx] in *; first [ assumption | tauto | (repeat split; assumption) | intuition idtac ].

Ltac wrenc_solve :=
  first
    [ eassumption
    | apply wrenc_restr; wrenc_solve
    | apply wrenc_lock; wrenc_solve
    | apply wrenc_Jctx; [renc_ctx | wrenc_solve]
    | apply wrenc_Hctx; [renc_ctx | wrenc_solve]
    | eapply wrenc_up; [renc_ctx | wrenc_solve | try reflexivity; renc_rw; reflexivity]
    | eapply wrenc_cup; [renc_ctx | wrenc_solve | try reflexivity; renc_rw; reflexivity] ].

Ltac renc_rw_back :=
  repeat first
    [ rewrite <- ren_reflinst | rewrite <- ren_boxinst | rewrite <- ren_flatinst | rewrite <- ren_sinl | rewrite <- ren_sinr
    | rewrite <- ren_inst1 | rewrite <- ren_inst3 | rewrite <- ren_wk | rewrite <- ren_uprS_wk_ren
    | rewrite <- ren_inst2 | rewrite <- ren_packI | rewrite <- ren_uprS2_ren ].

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
    | apply (proj1 (proj2 (proj2 Hr))); assumption
    | apply (proj1 Hr)
    | apply (proj1 (proj2 (proj2 Hr))); constructor ].

Ltac renc_case rule :=
  destr_C; split; [renc_ctx | intros ?D ?r ?Hr; cbn [ren] in *; renc_rw;
                             eapply rule; renc_prem Hr].

Ltac renc_premH Hr :=
  first
    [ renc_prem Hr
    | match goal with
      | H : forall D r, wrenc D r _ -> ?J D (ren r ?t) (ren r (inst2 ?C ?a ?e)) _ |- ?J _ (ren _ ?t) _ _ =>
          let HH := fresh in pose proof (H _ _ Hr) as HH; rewrite ren_inst2 in HH; cbn [ren] in HH; exact HH
      | H : forall D r, wrenc D r _ -> ?J D (ren r ?t) (ren r ?t') (ren r (inst2 ?C ?a ?e)) _ |- ?J _ (ren _ ?t) _ _ _ =>
          let HH := fresh in pose proof (H _ _ Hr) as HH; rewrite ren_inst2 in HH; cbn [ren] in HH; exact HH
      end ].

Ltac renc_caseH rule :=
  destr_C; split; [renc_ctx | intros ?D ?r ?Hr; cbn [ren upr_n] in *; unfold Hid in *; renc_rw;
                             eapply rule; renc_premH Hr].

Ltac body_premc r A B k kA G D :=
    match goal with H : forall D r, wrenc D r (erestr :: elock Msharp :: evar (wk _) _ :: evar (wk _) _ :: evar _ _ :: _) -> tmeq _ _ _ _ _ |- _ =>
      let W := fresh in
      assert (W : wrenc (erestr :: elock Msharp :: evar (wk (ren (upr r) B)) k :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: D)
                    (upr (upr (upr r))) (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)) by wrenc_solve;
      let HH := fresh in pose proof (H _ _ W) as HH; rewrite ?ren_uprS_wk_ren, ?ren_uprS2_ren, ?ren_packI in HH; exact HH end.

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
  - destr_C. cbn. split; assumption.
  - exact H.
  - renc_case decode.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply isty_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case isty_subst.
  - renc_case isty_csubst.
  - split; [assumption | intros ?D ?r ?Hr; cbn;
      match goal with H : lookup _ _ _ _ |- _ => destruct (proj1 (proj2 Hr) _ _ _ H) as [A' [HL HE]] end;
      eapply ty_conv; [apply ty_var; [apply (proj1 Hr) | exact HL] | exact HE]].
  - renc_case ty_conv.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply ty_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case ty_typeform.
  - renc_case ty_propform.
  - renc_case ty_cumulT.
  - renc_case ty_liftT.
  - renc_case ty_lowerT.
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
  - renc_caseH ty_H.
  - renc_case ty_openform.
  - renc_case ty_box.
  - renc_case ty_unbox.
  - renc_case ty_closedform.
  - renc_case ty_cbox.
  - renc_case ty_letbox.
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
  - renc_case ty_flatform.
  - renc_case ty_fint.
  - renc_case ty_flet.
  - renc_case ty_sharpform.
  - renc_case ty_sint.
  - renc_case ty_sel.
  - renc_case ty_coe.
  - renc_case ty_existsform.
  - renc_case ty_pack.
  - destr_C; split; [renc_ctx | intros ?D ?r ?Hr; cbn [ren] in *; renc_rw; eapply ty_unpack].
    1-5,7: renc_prem Hr.
    body_premc r A B k kA G D.
  - renc_case ty_paramform.  (* new *)
  - renc_case ty_plam.  (* new *)
  - renc_case ty_papp.  (* new *)
  - renc_case ty_subst.
  - renc_case ty_csubst.
  - renc_case tyeq_decode.
  - renc_case tyeq_refl.
  - renc_case tyeq_sym.
  - renc_case tyeq_trans.
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply tyeq_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - renc_case tyeq_subst.
  - renc_case tyeq_csubst.
  - renc_case tyeq_liftT.  (* new *)
  - renc_case tyeq_prop_collapse.  (* new *)
  - renc_case tyeq_pi.  (* new *)
  - renc_case tyeq_sig.  (* new *)
  - renc_case tyeq_sum.  (* new *)
  - renc_case tyeq_id.  (* new *)
  - renc_case tyeq_closed.  (* new *)
  - renc_case tyeq_flat.  (* new *)
  - renc_case tyeq_sharp.  (* new *)
  - renc_case tyeq_fall.  (* new *)
  - renc_case tyeq_exists.  (* new *)
  - renc_case tyeq_param.  (* new *)
  - renc_case tyeq_st_open.  (* new *)
  - renc_case tyeq_st_flat.  (* new *)
  - renc_case tyeq_st_sharp.  (* new *)
  - renc_case tyeq_st_fall.  (* new *)
  - renc_case tyeq_st_exists.  (* new *)
  - renc_case tyeq_param_irr.  (* new *)
  - renc_case eq_refl'.
  - renc_case eq_sym.
  - renc_case eq_trans.
  - renc_case eq_conv.
  - destr_C. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_shift; eassumption end].
  - destr_C. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; eapply wrenc_unrestr; eassumption end].
  - destr_C. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply eq_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wrenc D r _ -> _ |- _ => eapply H; apply wrenc_restr; eassumption end]].
  - renc_case eq_cumulT.
  - renc_case eq_liftT.
  - renc_case eq_lowerT.
  - renc_case eq_structural.
  - (* eq_contracted_sharp: conclude at [Δ/♯], then [eq_structural] *)
    destr_C; split; [renc_ctx | intros ?D ?r ?Hr].
    pose proof (wrenc_sharp_both _ _ _ Hr) as Hs.
    apply eq_structural.
    + match goal with H : forall D r, wrenc D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hr) end.
    + match goal with H : forall D r, wrenc D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hr) end.
    + apply eq_contracted_sharp.
      * match goal with H : forall D r, wrenc D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
      * match goal with H : forall D r, wrenc D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
      * match goal with H : forall D r, wrenc D r (erestr :: elock Msharp :: _) -> tmeq D _ _ _ _ |- _ =>
          exact (H _ _ (wrenc_restr _ _ _ Hs)) end.
  - renc_case prop_irr.
  - renc_case pi_beta.
  - renc_case pi_eta.
  - renc_case J_beta.
  - renc_case J_beta_refl.
  - renc_caseH H_beta.
  - renc_case open_beta.
  - renc_case open_eta.
  - renc_case closed_beta.
  - renc_case fall_beta.
  - renc_case fall_eta.
  - (* fall_irr: the admissible form in Δ (which proves ¶) *)
    destr_C; split; [renc_ctx | intros ?D ?r ?Hr].
    rename H7 into IHf, H4 into IHB, H8 into IHc, H6 into IHa, H5 into IHb, H0 into HR.
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    assert (W1 : wrenc (evar (ren r A) kA :: D) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [exact HR | exact Hr | reflexivity]).
    assert (W2 : wrenc (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r))
                       (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [renc_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHf _ _ Hr) as Tf. cbn [ren] in Tf |- *. rewrite ren_inst1.
    exact (fall_irr_adm _ _ _ _ _ _ _ _ HpcD Tf (IHB _ _ W1) Hc (IHa _ _ Hr) (IHb _ _ Hr)).
  - renc_case cong_pi.
  - renc_case cong_app.
  - renc_case cong_id.
  - renc_case cong_lam.
  - renc_case cong_exfalso.
  - renc_case cong_refl.
  - renc_case cong_J.
  - renc_caseH cong_H.
  - renc_case cong_open.
  - renc_case cong_box.
  - renc_case cong_unbox.
  - renc_case cong_closed.
  - renc_case cong_cbox.
  - renc_case cong_letbox.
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
  - renc_case flat_beta.
  - renc_case sharp_beta.
  - renc_case sharp_eta.
  - renc_case cong_flat.
  - renc_case cong_fint.
  - renc_case cong_flet.
  - renc_case cong_sharp.
  - renc_case cong_sint.
  - renc_case cong_sel.
  - (* coe_irr: the admissible form in Δ (which proves ¶) *)
    destr_C; split; [renc_ctx | intros ?D ?r ?Hr].
    rename H7 into IHA, H6 into IHP, H12 into IHc, H11 into IHx, H10 into IHy, H9 into IHe, H8 into IHv, H0 into HR.
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    assert (W1 : wrenc (evar (ren r A) kA :: D) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [exact HR | exact Hr | reflexivity]).
    assert (W2 : wrenc (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r))
                       (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [renc_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHe _ _ Hr) as Te. cbn [ren] in Te |- *.
    pose proof (IHv _ _ Hr) as Tv. rewrite ren_inst1 in Tv |- *.
    exact (coe_irr_adm _ _ _ _ _ _ _ _ _ HpcD (IHA _ _ Hr) (IHP _ _ W1) Hc (IHx _ _ Hr) (IHy _ _ Hr) Te Tv).
  - renc_case cong_coe.
  - renc_case exists_beta.
  - (* exists_irr: the admissible form in Δ (which proves ¶) *)
    destr_C; split; [renc_ctx | intros ?D ?r ?Hr].
    rename H6 into IHA, H5 into IHB, H10 into IHc, H9 into IHa, H8 into IHb, H7 into IHt, H0 into HR.
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    assert (W1 : wrenc (evar (ren r A) kA :: D) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [exact HR | exact Hr | reflexivity]).
    assert (W2 : wrenc (evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r))
                       (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wrenc_up; [renc_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wrenc_restr _ _ _ (wrenc_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHt _ _ Hr) as Tt. rewrite ren_inst1 in Tt. cbn [ren].
    exact (exists_irr_adm _ _ _ _ _ _ _ _ HpcD (IHA _ _ Hr) (IHB _ _ W1) Hc (IHa _ _ Hr) (IHb _ _ Hr) Tt).
  - renc_case cong_exists.
  - renc_case cong_pack.
  - destr_C; split; [renc_ctx | intros ?D ?r ?Hr; cbn [ren] in *; renc_rw; eapply cong_unpack].
    1-6,9: renc_prem Hr.
    all: body_premc r A B k kA G D.
  - renc_case st_unbox_adm.
  - renc_case st_sel_adm.
  - renc_case st_inst_adm.
  - renc_case st_fint_adm.
  - renc_case st_pack_adm.
  - renc_case param_beta.  (* new *)
  - renc_case cong_param.  (* new *)
  - renc_case cong_plam.  (* new *)
  - renc_case cong_papp.  (* new *)
  - renc_case eq_subst.
  - renc_case eq_csubst.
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
  intros ws (Hw & Hl & Hp & Hc). repeat split; [exact (proj1 ws) | | intros HP; exact (proj1 (proj2 (proj2 ws)) (Hp HP)) |].
  - intros n A k Hn. destruct (Hl _ _ _ Hn) as [A' [HL HE]].
    exists (ren s A'). split; [exact (proj1 (proj2 ws) _ _ _ HL)|].
    pose proof (ren_tyeq _ _ _ _ _ _ HE ws) as H. rewrite ren_ren in H. exact H.
  - intros n A k Hn. destruct (Hc _ _ _ Hn) as [A' [HL HE]].
    exists (ren s A'). split; [exact (proj2 (proj2 (proj2 ws)) _ _ _ HL)|].
    pose proof (ren_tyeq _ _ _ _ _ _ HE (wren_lock Mflat _ _ _ ws)) as H. rewrite ren_ren in H. exact H.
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

