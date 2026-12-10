(** * Well-typed renamings and the renaming lemma for SepTT.

    [wren Δ ρ Γ]: [ρ] maps the variables of [Γ] to variables of [Δ] of the
    renamed types, every predicate of [Γ] holds in [Δ], and [Δ] is well
    formed. Redundant restrictions are invisible to [wren], so moving,
    inserting or discharging a restriction is a renaming. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst.

Definition wren (D : ctx) (r : nat -> nat) (G : ctx) : Prop :=
  wf D /\ (forall n A k, lookup G n A k -> lookup D (r n) (ren r A) k) /\
  (haspred G -> haspred D) /\
  (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k).

(** Renaming facts for the entries of a context, carried through the
    induction so that binder cases can extend a renaming. *)
Fixpoint RenCtx (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => RenCtx G /\ (forall D r, wren D r G -> isty D (ren r A) k)
  | erestr :: G => RenCtx G
  | ecrisp A k :: G => RenCtx G /\ (forall D r, wren D r (elock Mflat :: G) -> isty D (ren r A) k)
  | elock _ :: G => RenCtx G
  end.

Lemma lookup_restr_inv G n A k : lookup (erestr :: G) n A k -> lookup G n A k.
Proof. intros H; inversion H; subst; assumption. Qed.


(** Predicates of a context, by a cleaner characterisation. *)
Lemma haspred_var_inv A k G : haspred (evar A k :: G) -> haspred G.
Proof. intros H; inversion H; assumption. Qed.

Lemma haspred_crisp_inv A k G : haspred (ecrisp A k :: G) -> haspred G.
Proof. intros H; inversion H; assumption. Qed.

Lemma haspred_lock_inv m G : haspred (elock m :: G) -> haspred G.
Proof. intros H; inversion H; assumption. Qed.

(** Crisp lookup implies lookup. *)
Lemma clookup_lookup G n A k : clookup G n A k -> lookup G n A k.
Proof.
  induction 1.
  - constructor.
  - now constructor.
  - now constructor.
  - now constructor.
  - apply look_flat. assumption.
  - now constructor.
  - assumption.
Qed.

(** The phase-crisp case of a crisp lookup, made uniform. *)
Lemma clookup_cases G n A k : clookup G n A k ->
  (lookup G n A k /\ haspred G) \/
  match G with
  | evar B k' :: G' => exists n' A', n = S n' /\ A = wk A' /\ clookup G' n' A' k
  | ecrisp B k' :: G' => (n = 0 /\ A = wk B /\ k = k') \/ exists n' A', n = S n' /\ A = wk A' /\ clookup G' n' A' k
  | erestr :: G' => clookup G' n A k
  | elock Mflat :: G' => clookup G' n A k
  | elock Msharp :: G' => lookup G' n A k
  | [] => False
  end.
Proof.
  intros H. destruct H.
  - right. left. auto.
  - right. exists n, A. auto.
  - right. right. exists n, A. auto.
  - right. assumption.
  - right. assumption.
  - right. assumption.
  - left. auto.
Qed.

Lemma wren_cl_phase D r G : wren D r G ->
  forall n A k, lookup G n A k -> haspred G -> clookup D (r n) (ren r A) k.
Proof. intros (Hwf & Hl & Hp & Hc) n A k L HP. apply cl_phase; [apply Hl | apply Hp]; assumption. Qed.

Lemma wren_up A A' k G D r :
  RenCtx (evar A k :: G) -> wren D r G -> A' = ren r A -> wren (evar A' k :: D) (upr r) (evar A k :: G).
Proof.
  intros [HG HA] Hr ->. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (evar (ren r A) k :: D)) by (constructor; [assumption | apply HA; exact Hr]).
  assert (Hl' : forall n B k', lookup (evar A k :: G) n B k' -> lookup (evar (ren r A) k :: D) (upr r n) (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_here.
    + cbn. rewrite <- wk_ren. apply look_there. apply Hl. assumption. }
  assert (Hp' : haspred (evar A k :: G) -> haspred (evar (ren r A) k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_var_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | (n' & A' & -> & -> & Hn')].
  - apply cl_phase; [apply Hl' | apply Hp']; assumption.
  - cbn. rewrite <- wk_ren. apply cl_there. apply Hc. assumption.
Qed.

(** Extending a renaming by a crisp variable. *)
Lemma wren_lock m G D r : wren D r G -> wren (elock m :: D) r (elock m :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n A k, lookup (elock m :: G) n A k -> lookup (elock m :: D) (r n) (ren r A) k).
  { intros n A k Hn. inversion Hn; subst.
    + apply look_sharp. apply Hl. assumption.
    + apply look_flat. apply Hc. assumption. }
  assert (Hp' : haspred (elock m :: G) -> haspred (elock m :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_lock_inv. eassumption. }
  repeat split; try assumption.
  - constructor. assumption.
  - intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
    + apply cl_phase; [apply Hl' | apply Hp']; assumption.
    + destruct m.
      * apply cl_flat. apply Hc. assumption.
      * apply cl_sharp. apply Hl. assumption.
Qed.

(** A renaming out of [Γ/♯] also renames into [Δ/♯]. *)
Lemma wren_sharp_both G D r : wren D r (elock Msharp :: G) -> wren (elock Msharp :: D) r (elock Msharp :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc). repeat split.
  - constructor. exact Hwf.
  - intros n A k Hn. apply look_sharp. apply Hl. exact Hn.
  - intros HP. apply hp_lock. apply Hp. exact HP.
  - intros n A k Hn. apply cl_sharp. apply Hl. apply clookup_lookup. exact Hn.
Qed.

Lemma wren_cup A A' k G D r :
  RenCtx (ecrisp A k :: G) -> wren D r G -> A' = ren r A -> wren (ecrisp A' k :: D) (upr r) (ecrisp A k :: G).
Proof.
  intros [HG HA] Hr ->. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (ecrisp (ren r A) k :: D)) by (constructor; [assumption | apply HA; apply wren_lock; exact Hr]).
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' -> lookup (ecrisp (ren r A) k :: D) (upr r n) (ren (upr r) B) k').
  { intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_chere.
    + cbn. rewrite <- wk_ren. apply look_cthere. apply Hl. assumption. }
  assert (Hp' : haspred (ecrisp A k :: G) -> haspred (ecrisp (ren r A) k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_crisp_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & A' & -> & -> & Hn')]].
  - apply cl_phase; [apply Hl' | apply Hp']; assumption.
  - cbn. rewrite <- wk_ren. apply cl_here.
  - cbn. rewrite <- wk_ren. apply cl_cthere. apply Hc. assumption.
Qed.

Lemma wren_restr G D r : wren D r G -> wren (erestr :: D) r (erestr :: G).
Proof.
  intros Hr. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n A k, lookup (erestr :: G) n A k -> lookup (erestr :: D) (r n) (ren r A) k).
  { intros n A k Hn. constructor. apply Hl. eapply lookup_restr_inv. eassumption. }
  assert (Hp' : haspred (erestr :: G) -> haspred (erestr :: D)).
  { intros _. constructor. }
  repeat split; try assumption.
  - constructor; assumption.
  - intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
    + apply cl_phase; [apply Hl' | apply Hp']; assumption.
    + constructor. apply Hc. assumption.
Qed.

Lemma wren_unrestr G D r : wren D r (erestr :: G) -> wren D r G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k Hn. apply Hl. constructor. assumption.
  - intros _. apply Hp. constructor.
  - intros n A k Hn. apply Hc. constructor. assumption.
Qed.

Lemma wren_restr_r G D r : wren D r G -> haspred D -> wren D r (erestr :: G).
Proof.
  intros Hr HP. pose proof Hr as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n A k, lookup (erestr :: G) n A k -> lookup D (r n) (ren r A) k).
  { intros n A k Hn. apply Hl. eapply lookup_restr_inv. eassumption. }
  assert (Hp' : haspred (erestr :: G) -> haspred D).
  { intros _. assumption. }
  repeat split; try assumption.
  intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP'] | H].
  - apply cl_phase; [apply Hl' | apply Hp']; assumption.
  - apply Hc. assumption.
Qed.

Lemma wren_shift B k G D r : wren D r (evar B k :: G) -> wren D (fun n => r (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. specialize (Hl (S n) (wk A) k' (look_there _ _ _ _ _ _ Hn)).
    unfold wk in Hl. rewrite ren_ren in Hl. exact Hl.
  - intros HQ. apply Hp. constructor. assumption.
  - intros n A k' Hn. specialize (Hc (S n) (wk A) k' (cl_there _ _ _ _ _ _ Hn)).
    unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
Qed.

Lemma ren_wk_shift r t : ren r (wk t) = ren (fun n => r (S n)) t.
Proof. unfold wk. rewrite ren_ren. reflexivity. Qed.

Lemma wren_comp D E G r s : wren E s D -> wren D r G -> wren E (fun n => s (r n)) G.
Proof.
  intros (Hw & Hl & Hp & Hc) (_ & Hl' & Hp' & Hc'). repeat split; auto.
  - intros n A k H. rewrite <- ren_ren. apply Hl, Hl', H.
  - intros n A k H. rewrite <- ren_ren. apply Hc, Hc', H.
Qed.

Lemma haspred_phase_unsharp G : haspred (erestr :: elock Msharp :: G) -> haspred (erestr :: G).
Proof. intros _. apply hp_here. Qed.

Lemma wren_phase_unsharp G : wf G -> wren (erestr :: G) (fun n => n) (erestr :: elock Msharp :: G).
Proof.
  intros H.
  assert (Hl : forall n A k, lookup (erestr :: elock Msharp :: G) n A k -> lookup (erestr :: G) n A k).
  { intros n A k Hn. inversion Hn; subst. match goal with L : lookup (elock Msharp :: G) _ _ _ |- _ =>
      inversion L; subst end. constructor. assumption. }
  assert (HPc : haspred (erestr :: G)) by apply hp_here.
  repeat split.
  - constructor; assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros HQ. exact (haspred_phase_unsharp _ HQ).
  - intros n A k Hn. rewrite ren_id. apply cl_phase; [apply Hl; exact (clookup_lookup _ _ _ _ Hn) | exact HPc].
Qed.

(** Constancy of a family gives equal instances (lock-free form). *)
Lemma cst_inst0 G F B kA k a b : haspred G -> isty G F kA ->
  tyeq (erestr :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a F kA -> typ G b F kA -> tyeq G (inst1 B a) (inst1 B b) k.
Proof.
  intros Hp HF H Ha Hb.
  pose proof (tyeq_discharge _ _ _ _ (hp_var _ _ _ (hp_var _ _ _ Hp)) H) as H1.
  pose proof (tyeq_subst _ _ _ _ _ _ _ H1 (ty_wk _ _ _ _ _ _ Hb HF)) as H2.
  rewrite inst1_wk in H2.
  replace (inst1 (ren (upr S) B) (wk b)) with (wk (inst1 B b)) in H2
    by (unfold inst1, wk; rewrite subst_ren, ren_subst; apply subst_ext; intros [|n]; reflexivity).
  pose proof (tyeq_subst _ _ _ _ _ _ _ H2 Ha) as H3.
  rewrite inst1_wk in H3. exact H3.
Qed.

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

Lemma wren_Hctx G A k a D r :
  RenCtx (Hctx G A k a) -> wren D r G -> wren (Hctx D (ren r A) k (ren r a)) (upr_n 2 r) (Hctx G A k a).
Proof.
  intros HR Hr. unfold Hctx in *. cbn [upr_n].
  apply wren_up; [exact HR| |].
  - apply wren_cup; [exact (proj1 HR) | exact Hr | reflexivity].
  - cbn. rewrite <- !wk_ren. reflexivity.
Qed.

Lemma wren_Lam G A kA D r :
  RenCtx (erestr :: evar (wk A) kA :: evar A kA :: G) -> wren D r G ->
  wren (erestr :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: D) (upr (upr r))
       (erestr :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros HR Hr. apply wren_restr. cbn [RenCtx] in HR.
  apply wren_up; [exact HR | |].
  - apply wren_up; [exact (proj1 HR) | exact Hr | reflexivity].
  - rewrite <- wk_ren. reflexivity.
Qed.

Ltac ren_rw :=
  repeat first
    [ rewrite ren_inst1 | rewrite ren_inst3 | rewrite ren_reflinst | rewrite ren_boxinst | rewrite ren_flatinst
    | rewrite ren_sinl | rewrite ren_sinr | rewrite ren_wk | rewrite ren_uprS_wk_ren
    | rewrite ren_inst2 | rewrite ren_packI | rewrite ren_uprS2_ren ].

Ltac destr_R :=
  repeat match goal with
         | H : Rwf _ |- _ => unfold Rwf in H
         | H : Risty _ _ _ |- _ => destruct H
         | H : Rtyp _ _ _ _ |- _ => destruct H
         | H : Rtyeq _ _ _ _ |- _ => destruct H
         | H : Rtmeq _ _ _ _ _ |- _ => destruct H
         end.

Ltac ren_ctx :=
  cbn [RenCtx Jctx Hctx] in *; first [ assumption | tauto | (repeat split; assumption) | intuition idtac ].

Ltac wren_solve :=
  first
    [ eassumption
    | apply wren_restr; wren_solve
    | apply wren_lock; wren_solve
    | apply wren_Jctx; [ren_ctx | wren_solve]
    | apply wren_Hctx; [ren_ctx | wren_solve]
    | apply wren_Lam; [ren_ctx | wren_solve]
    | eapply wren_up; [ren_ctx | wren_solve | try reflexivity; ren_rw; reflexivity]
    | eapply wren_cup; [ren_ctx | wren_solve | try reflexivity; ren_rw; reflexivity] ].

Ltac ren_rw_back :=
  repeat first
    [ rewrite <- ren_reflinst | rewrite <- ren_boxinst | rewrite <- ren_flatinst | rewrite <- ren_sinl | rewrite <- ren_sinr
    | rewrite <- ren_inst1 | rewrite <- ren_inst3 | rewrite <- ren_wk | rewrite <- ren_uprS_wk_ren
    | rewrite <- ren_inst2 | rewrite <- ren_packI | rewrite <- ren_uprS2_ren ].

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
    | apply (proj1 (proj2 (proj2 Hr))); assumption
    | apply (proj1 Hr)
    | apply (proj1 (proj2 (proj2 Hr))); constructor ].

Ltac ren_case rule :=
  destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren] in *; ren_rw;
                             eapply rule; ren_prem Hr].

Ltac ren_premH Hr :=
  first
    [ ren_prem Hr
    | match goal with
      | H : forall D r, wren D r _ -> ?J D (ren r ?t) (ren r (inst2 ?C ?a ?e)) _ |- ?J _ (ren _ ?t) _ _ =>
          let HH := fresh in pose proof (H _ _ Hr) as HH; rewrite ren_inst2 in HH; cbn [ren] in HH; exact HH
      | H : forall D r, wren D r _ -> ?J D (ren r ?t) (ren r ?t') (ren r (inst2 ?C ?a ?e)) _ |- ?J _ (ren _ ?t) _ _ _ =>
          let HH := fresh in pose proof (H _ _ Hr) as HH; rewrite ren_inst2 in HH; cbn [ren] in HH; exact HH
      end ].

Ltac ren_caseH rule :=
  destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren upr_n] in *; unfold Hid in *; ren_rw;
                             eapply rule; ren_premH Hr].

Ltac body_prem r A B k kA G D :=
    match goal with H : forall D r, wren D r (erestr :: elock Msharp :: evar (wk _) _ :: evar (wk _) _ :: evar _ _ :: _) -> tmeq _ _ _ _ _ |- _ =>
      let W := fresh in
      assert (W : wren (erestr :: elock Msharp :: evar (wk (ren (upr r) B)) k :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: D)
                    (upr (upr (upr r))) (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)) by wren_solve;
      let HH := fresh in pose proof (H _ _ W) as HH; rewrite ?ren_uprS_wk_ren, ?ren_uprS2_ren, ?ren_packI in HH; exact HH end.

(** Renaming a judgement stated in [Γ/♯, ¶]: conclude in [Δ/♯, ¶], then
    [Eq-Contracted♯] and [Eq-Structural], given both sides typed at every
    renaming. *)
Lemma ren_locked G D r a b A k : wren D r (erestr :: elock Msharp :: G) ->
  (forall E, wren E r (erestr :: elock Msharp :: G) -> typ E a A k /\ typ E b A k) ->
  (wren (erestr :: elock Msharp :: D) r (erestr :: elock Msharp :: G) ->
     tmeq (erestr :: elock Msharp :: D) a b A k) ->
  tmeq D a b A k.
Proof.
  intros Hr TI Hc. pose proof Hr as (HwD & _ & HpD & _).
  pose proof (HpD (hp_here _)) as HpcD.
  pose proof (wren_sharp_both _ _ _ (wren_unrestr _ _ _ Hr)) as Hs.
  pose proof (wren_restr _ _ _ Hs) as Hs2.
  assert (Hs1 : wren (elock Msharp :: D) r (erestr :: elock Msharp :: G))
    by (apply wren_restr_r; [exact Hs | apply hp_lock; exact HpcD]).
  destruct (TI _ Hr) as [T1 T2]. destruct (TI _ Hs1) as [S1 S2].
  apply eq_structural; [exact T1 | exact T2 |].
  apply eq_contracted_sharp; [exact S1 | exact S2 | exact (Hc Hs2)].
Qed.

Lemma wren_pc G E r : wren E r (erestr :: elock Msharp :: G) -> haspred E.
Proof. intros (_ & _ & Hp & _). apply Hp, hp_here. Qed.

Ltac st_case rule ty :=
  destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren] in *; ren_rw;
    apply (ren_locked _ _ _ _ _ _ _ Hr);
    [ intros ?E ?HE; split;
        [ eapply ty; first [ exact (wren_pc _ _ _ HE) | ren_prem HE ]
        | ren_prem HE ]
    | intros ?HE; eapply rule; ren_prem HE ]].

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
  - destr_R. cbn. split; assumption.
  - exact H.
  - ren_case decode.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply isty_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case isty_subst.
  - ren_case isty_csubst.
  - split; [assumption | intros ?D ?r ?Hr; cbn; apply ty_var; [apply (proj1 Hr) | apply (proj1 (proj2 Hr)); assumption]].
  - ren_case ty_conv.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply ty_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case ty_typeform.
  - ren_case ty_propform.
  - ren_case ty_cumulT.
  - ren_case ty_liftT.
  - ren_case ty_lowerT.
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
  - ren_caseH ty_H.
  - ren_case ty_openform.
  - ren_case ty_box.
  - ren_case ty_unbox.
  - ren_case ty_closedform.
  - ren_case ty_cbox.
  - ren_case ty_letbox.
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
  - ren_case ty_flatform.
  - ren_case ty_fint.
  - ren_case ty_flet.
  - ren_case ty_sharpform.
  - ren_case ty_sint.
  - ren_case ty_sel.
  - ren_case ty_coe.
  - ren_case ty_existsform.
  - ren_case ty_pack.
  - destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren] in *; ren_rw; eapply ty_unpack].
    1-5,7: ren_prem Hr.
    body_prem r A B k kA G D.
  - ren_case ty_paramform.  (* new *)
  - ren_case ty_plam.  (* new *)
  - ren_case ty_papp.  (* new *)
  - ren_case ty_subst.
  - ren_case ty_csubst.
  - ren_case tyeq_decode.
  - ren_case tyeq_refl.
  - ren_case tyeq_sym.
  - ren_case tyeq_trans.
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply tyeq_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - ren_case tyeq_subst.
  - ren_case tyeq_csubst.
  - ren_case tyeq_liftT.  (* new *)
  - ren_case tyeq_prop_collapse.  (* new *)
  - ren_case tyeq_pi.  (* new *)
  - ren_case tyeq_sig.  (* new *)
  - ren_case tyeq_sum.  (* new *)
  - ren_case tyeq_id.  (* new *)
  - ren_case tyeq_closed.  (* new *)
  - ren_case tyeq_flat.  (* new *)
  - ren_case tyeq_sharp.  (* new *)
  - ren_case tyeq_fall.  (* new *)
  - ren_case tyeq_exists.  (* new *)
  - ren_case tyeq_param.  (* new *)
  - ren_case tyeq_st_open.  (* new *)
  - ren_case tyeq_st_flat.  (* new *)
  - ren_case tyeq_st_sharp.  (* new *)
  - ren_case tyeq_st_fall.  (* new *)
  - ren_case tyeq_st_exists.  (* new *)
  - ren_case tyeq_param_irr.  (* new *)
  - ren_case eq_refl'.
  - ren_case eq_sym.
  - ren_case eq_trans.
  - ren_case eq_conv.
  - destr_R. split; [cbn; split; assumption | intros ?D ?r ?Hr; rewrite ?ren_wk_shift; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_shift; eassumption end].
  - destr_R. split; [cbn; assumption | intros ?D ?r ?Hr; match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; eapply wren_unrestr; eassumption end].
  - destr_R. split; [cbn in *; assumption | intros ?D ?r ?Hr; eapply eq_discharge; [apply (proj1 (proj2 (proj2 Hr))); eassumption | match goal with H : forall D r, wren D r _ -> _ |- _ => eapply H; apply wren_restr; eassumption end]].
  - ren_case eq_cumulT.
  - ren_case eq_liftT.
  - ren_case eq_lowerT.
  - ren_case eq_structural.
  - (* eq_contracted_sharp: conclude at [Δ/♯], then [eq_structural] *)
    destr_R; split; [ren_ctx | intros ?D ?r ?Hr].
    pose proof (wren_sharp_both _ _ _ Hr) as Hs.
    apply eq_structural.
    + match goal with H : forall D r, wren D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hr) end.
    + match goal with H : forall D r, wren D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hr) end.
    + apply eq_contracted_sharp.
      * match goal with H : forall D r, wren D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
      * match goal with H : forall D r, wren D r (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
      * match goal with H : forall D r, wren D r (erestr :: elock Msharp :: _) -> tmeq D _ _ _ _ |- _ =>
          exact (H _ _ (wren_restr _ _ _ Hs)) end.
  - ren_case prop_irr.
  - ren_case pi_beta.
  - ren_case pi_eta.
  - ren_case J_beta.
  - ren_case J_beta_refl.
  - ren_caseH H_beta.
  - ren_case open_beta.
  - ren_case open_eta.
  - ren_case closed_beta.
  - ren_case fall_beta.
  - ren_case fall_eta.
  - (* fall_irr: conclude at [Δ/♯, ¶], then [Eq-Contracted♯] and [Eq-Structural] *)
    destr_R; split; [ren_ctx | intros ?D ?r ?Hr].
    rename H7 into IHf, H4 into IHB, H8 into IHc, H6 into IHa, H5 into IHb, H0 into HR.
    assert (TI : forall E, wren E r (erestr :: elock Msharp :: G) ->
      typ E (tinst k (ren r f) (ren r a)) (inst1 (ren (upr r) B) (ren r a)) k /\
      typ E (tinst k (ren r f) (ren r b)) (inst1 (ren (upr r) B) (ren r a)) k).
    { intros E HE. pose proof HE as (HwE & _ & HpE & _).
      pose proof (HpE (hp_here _)) as HpcE.
      pose proof (proj2 HR _ _ HE) as HAE.
      assert (W1 : wren (evar (ren r A) kA :: E) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [exact HR | exact HE | reflexivity]).
      pose proof (IHB _ _ W1) as HBE.
      assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: E) (upr (upr r))
                        (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
      pose proof (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
      pose proof (IHc _ _ W3) as HcE. rewrite ren_wk, ren_uprS_wk_ren in HcE.
      assert (HcU : tyeq (erestr :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: E)
                 (ren (upr (upr r)) (wk B)) (ren (upr (upr r)) (ren (upr S) B)) k)
        by exact (IHc _ _ (wren_comp _ _ _ _ _ (wren_phase_unsharp _ (proj1 W2)) W3)).
      rewrite ren_wk, ren_uprS_wk_ren in HcU.
      pose proof (IHf _ _ HE) as TfE. cbn [ren] in TfE.
      pose proof (IHa _ _ HE) as TaE. pose proof (IHb _ _ HE) as TbE.
      pose proof (ty_inst _ _ _ _ _ _ _ TfE TaE HBE HcE) as T1.
      pose proof (ty_inst _ _ _ _ _ _ _ TfE TbE HBE HcE) as T2.
      split; [exact T1|].
      apply (ty_conv _ _ _ _ _ T2). apply tyeq_sym.
      exact (cst_inst0 _ _ _ _ _ _ _ HpcE HAE HcU TaE TbE). }
    cbn [ren]. rewrite ren_inst1.
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    pose proof (wren_sharp_both _ _ _ (wren_unrestr _ _ _ Hr)) as Hs.
    pose proof (wren_restr _ _ _ Hs) as Hs2.
    assert (Hs1 : wren (elock Msharp :: D) r (erestr :: elock Msharp :: G))
      by (apply wren_restr_r; [exact Hs | apply hp_lock; exact HpcD]).
    destruct (TI _ Hr) as [T1 T2]. destruct (TI _ Hs1) as [S1 S2].
    apply eq_structural; [exact T1 | exact T2 |].
    apply eq_contracted_sharp; [exact S1 | exact S2 |].
    assert (W1 : wren (evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr r)
                      (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [exact HR | exact Hs2 | reflexivity]).
    assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr (upr r))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHf _ _ Hs2) as Tf. cbn [ren] in Tf.
    exact (fall_irr _ _ _ _ _ _ _ _ Tf (IHB _ _ W1) Hc (IHa _ _ Hs2) (IHb _ _ Hs2)).
  - ren_case cong_pi.
  - ren_case cong_app.
  - ren_case cong_id.
  - ren_case cong_lam.
  - ren_case cong_exfalso.
  - ren_case cong_refl.
  - ren_case cong_J.
  - ren_caseH cong_H.
  - ren_case cong_open.
  - ren_case cong_box.
  - ren_case cong_unbox.
  - ren_case cong_closed.
  - ren_case cong_cbox.
  - ren_case cong_letbox.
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
  - ren_case flat_beta.
  - ren_case sharp_beta.
  - ren_case sharp_eta.
  - ren_case cong_flat.
  - ren_case cong_fint.
  - ren_case cong_flet.
  - ren_case cong_sharp.
  - ren_case cong_sint.
  - ren_case cong_sel.
  - (* coe_irr *)
    destr_R; split; [ren_ctx | intros ?D ?r ?Hr].
    rename H7 into IHA, H6 into IHP, H12 into IHc, H11 into IHx, H10 into IHy, H9 into IHe, H8 into IHv, H0 into HR.
    assert (TI : forall E, wren E r (erestr :: elock Msharp :: G) ->
      typ E (tcoe kA k (ren r A) (ren (upr r) P) (ren r x) (ren r y) (ren r e) (ren r v)) (inst1 (ren (upr r) P) (ren r y)) k /\
      typ E (ren r v) (inst1 (ren (upr r) P) (ren r y)) k).
    { intros E HE. pose proof HE as (HwE & _ & HpE & _).
      pose proof (HpE (hp_here _)) as HpcE.
      pose proof (IHA _ _ HE) as HAE.
      assert (W1 : wren (evar (ren r A) kA :: E) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [exact HR | exact HE | reflexivity]).
      pose proof (IHP _ _ W1) as HPE.
      assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: E) (upr (upr r))
                        (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
      pose proof (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
      pose proof (IHc _ _ W3) as HcE. rewrite ren_wk, ren_uprS_wk_ren in HcE.
      assert (HcU : tyeq (erestr :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: E)
                 (ren (upr (upr r)) (wk P)) (ren (upr (upr r)) (ren (upr S) P)) k)
        by exact (IHc _ _ (wren_comp _ _ _ _ _ (wren_phase_unsharp _ (proj1 W2)) W3)).
      rewrite ren_wk, ren_uprS_wk_ren in HcU.
      pose proof (IHx _ _ HE) as TxE. pose proof (IHy _ _ HE) as TyE.
      pose proof (IHe _ _ HE) as TeE. cbn [ren] in TeE.
      pose proof (IHv _ _ HE) as TvE. rewrite ren_inst1 in TvE.
      split; [exact (ty_coe _ _ _ _ _ _ _ _ _ HAE HPE HcE TxE TyE TeE TvE)|].
      apply (ty_conv _ _ _ _ _ TvE).
      exact (cst_inst0 _ _ _ _ _ _ _ HpcE HAE HcU TxE TyE). }
    cbn [ren]. rewrite ren_inst1.
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    pose proof (wren_sharp_both _ _ _ (wren_unrestr _ _ _ Hr)) as Hs.
    pose proof (wren_restr _ _ _ Hs) as Hs2.
    assert (Hs1 : wren (elock Msharp :: D) r (erestr :: elock Msharp :: G))
      by (apply wren_restr_r; [exact Hs | apply hp_lock; exact HpcD]).
    destruct (TI _ Hr) as [T1 T2]. destruct (TI _ Hs1) as [S1 S2].
    apply eq_structural; [exact T1 | exact T2 |].
    apply eq_contracted_sharp; [exact S1 | exact S2 |].
    assert (W1 : wren (evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr r)
                      (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [exact HR | exact Hs2 | reflexivity]).
    assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr (upr r))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHe _ _ Hs2) as Te. cbn [ren] in Te.
    pose proof (IHv _ _ Hs2) as Tv. rewrite ren_inst1 in Tv.
    exact (coe_irr _ _ _ _ _ _ _ _ _ (IHA _ _ Hs2) (IHP _ _ W1) Hc (IHx _ _ Hs2) (IHy _ _ Hs2) Te Tv).
  - ren_case cong_coe.
  - ren_case exists_beta.
  - (* exists_irr *)
    destr_R; split; [ren_ctx | intros ?D ?r ?Hr].
    rename H6 into IHA, H5 into IHB, H10 into IHc, H9 into IHa, H8 into IHb, H7 into IHt, H0 into HR.
    assert (TI : forall E, wren E r (erestr :: elock Msharp :: G) ->
      typ E (tpack kA k (ren r a) (ren r t)) (texists kA k (ren r A) (ren (upr r) B)) (kpi kA k) /\
      typ E (tpack kA k (ren r b) (ren r t)) (texists kA k (ren r A) (ren (upr r) B)) (kpi kA k)).
    { intros E HE. pose proof HE as (HwE & _ & HpE & _).
      pose proof (HpE (hp_here _)) as HpcE.
      pose proof (IHA _ _ HE) as HAE.
      assert (W1 : wren (evar (ren r A) kA :: E) (upr r) (evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [exact HR | exact HE | reflexivity]).
      pose proof (IHB _ _ W1) as HBE.
      assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: E) (upr (upr r))
                        (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
        by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
      pose proof (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
      pose proof (IHc _ _ W3) as HcE. rewrite ren_wk, ren_uprS_wk_ren in HcE.
      assert (HcU : tyeq (erestr :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: E)
                 (ren (upr (upr r)) (wk B)) (ren (upr (upr r)) (ren (upr S) B)) k)
        by exact (IHc _ _ (wren_comp _ _ _ _ _ (wren_phase_unsharp _ (proj1 W2)) W3)).
      rewrite ren_wk, ren_uprS_wk_ren in HcU.
      pose proof (IHa _ _ HE) as TaE. pose proof (IHb _ _ HE) as TbE.
      pose proof (IHt _ _ HE) as TtE. rewrite ren_inst1 in TtE.
      split; [exact (ty_pack _ _ _ _ _ _ _ HAE HBE HcE TaE TtE)|].
      apply (ty_pack _ _ _ _ _ _ _ HAE HBE HcE TbE).
      apply (ty_conv _ _ _ _ _ TtE).
      exact (cst_inst0 _ _ _ _ _ _ _ HpcE HAE HcU TaE TbE). }
    cbn [ren].
    pose proof Hr as (HwD & _ & HpD & _).
    pose proof (HpD (hp_here _)) as HpcD.
    pose proof (wren_sharp_both _ _ _ (wren_unrestr _ _ _ Hr)) as Hs.
    pose proof (wren_restr _ _ _ Hs) as Hs2.
    assert (Hs1 : wren (elock Msharp :: D) r (erestr :: elock Msharp :: G))
      by (apply wren_restr_r; [exact Hs | apply hp_lock; exact HpcD]).
    destruct (TI _ Hr) as [T1 T2]. destruct (TI _ Hs1) as [S1 S2].
    apply eq_structural; [exact T1 | exact T2 |].
    apply eq_contracted_sharp; [exact S1 | exact S2 |].
    assert (W1 : wren (evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr r)
                      (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [exact HR | exact Hs2 | reflexivity]).
    assert (W2 : wren (evar (wk (ren r A)) kA :: evar (ren r A) kA :: erestr :: elock Msharp :: D) (upr (upr r))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wren_up; [ren_ctx | exact W1 | apply wk_ren]).
    pose proof (IHc _ _ (wren_restr _ _ _ (wren_lock Msharp _ _ _ W2))) as Hc.
    rewrite ren_wk, ren_uprS_wk_ren in Hc.
    pose proof (IHt _ _ Hs2) as Tt. rewrite ren_inst1 in Tt.
    exact (exists_irr _ _ _ _ _ _ _ _ (IHA _ _ Hs2) (IHB _ _ W1) Hc (IHa _ _ Hs2) (IHb _ _ Hs2) Tt).
  - ren_case cong_exists.
  - ren_case cong_pack.
  - destr_R; split; [ren_ctx | intros ?D ?r ?Hr; cbn [ren] in *; ren_rw; eapply cong_unpack].
    1-6,9: ren_prem Hr.
    all: body_prem r A B k kA G D.
  - st_case st_unbox ty_unbox.
  - st_case st_sel ty_sel.
  - st_case st_inst ty_inst.
  - st_case st_fint ty_fint.
  - st_case st_pack ty_pack.
  - ren_case param_beta.  (* new *)
  - ren_case cong_param.  (* new *)
  - ren_case cong_plam.  (* new *)
  - ren_case cong_papp.  (* new *)
  - ren_case eq_subst.
  - ren_case eq_csubst.
Qed.

