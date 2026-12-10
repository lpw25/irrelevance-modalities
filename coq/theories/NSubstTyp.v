(** * Well-typed substitutions and the substitution theorem for SepTT.

    [wsub Δ σ Γ]: [σ] sends every variable of [Γ] to a term of [Δ] of the
    substituted type, a variable that may be used crisply to a term typed
    under a [♭]-lock, every predicate of [Γ] holds in [Δ], and [Δ] is well
    formed. This is the analogue of well-typed renamings ([wren], NRen.v),
    and the proof of the theorem follows that of [renaming].

    The typing rules have single substitution at the last variable as a
    primitive rule; the theorem gives substitution of any number of
    variables, under binders, locks and restrictions, and context
    conversion (a substitution of variables by variables of equal types). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Definition wsub (D : ctx) (s : nat -> tm) (G : ctx) : Prop :=
  wf D /\ (forall n A k, lookup G n A k -> typ D (s n) (subst s A) k) /\
  (haspred G -> haspred D) /\
  (forall n A k, clookup G n A k -> typ (elock Mflat :: D) (s n) (subst s A) k).

(** ** Moving a term between lock contexts, by renamings *)

Lemma typ_flat_in_pc D t A k : haspred D -> typ D t A k -> typ (elock Mflat :: D) t A k.
Proof. intros Hp H. exact (typ_wren_id _ _ _ _ _ H (wren_flat_in_phase _ (typ_wf _ _ _ _ H) Hp)). Qed.

Lemma typ_flat_dup D t A k : typ (elock Mflat :: D) t A k -> typ (elock Mflat :: elock Mflat :: D) t A k.
Proof. intros H. exact (typ_wren_id _ _ _ _ _ H (wren_flat_dup _ (wf_inv_lock _ _ (typ_wf _ _ _ _ H)))). Qed.

(** [Δ ⊢ t : A] gives [Δ/♯/♭ ⊢ t : A]. *)
Lemma typ_flat_sharp_in D t A k : typ D t A k -> typ (elock Mflat :: elock Msharp :: D) t A k.
Proof.
  intros H. pose proof (typ_wf _ _ _ _ H) as Hw.
  exact (typ_wren_id _ _ _ _ _ H (wren_comp _ _ _ _ _ (wren_flat_sharp _ Hw) (wren_sharp_in _ Hw))).
Qed.

(** Weakening a term under a [♭]-lock by a variable or a crisp variable. *)
Lemma typ_flat_wk D B kB t A k : wf (evar B kB :: D) -> typ (elock Mflat :: D) t A k ->
  typ (elock Mflat :: evar B kB :: D) (wk t) (wk A) k.
Proof. intros Hw H. exact (ren_typ _ _ _ _ _ _ H (wren_lock Mflat _ _ _ (wren_wk1 _ _ _ Hw))). Qed.

Lemma typ_flat_wkc D B kB t A k : wf (ecrisp B kB :: D) -> typ (elock Mflat :: D) t A k ->
  typ (elock Mflat :: ecrisp B kB :: D) (wk t) (wk A) k.
Proof. intros Hw H. exact (ren_typ _ _ _ _ _ _ H (wren_lock Mflat _ _ _ (wren_wkc _ _ _ Hw))). Qed.

(** ** Operations on well-typed substitutions *)

Lemma wsub_haspred D s G : wsub D s G -> haspred G -> haspred D.
Proof. intros (_ & _ & Hp & _). exact Hp. Qed.

(** Extending by a variable, of a type equal to the substituted one. *)
Lemma wsub_ext A A' k G D s :
  wsub D s G -> isty D A' k -> tyeq D A' (subst s A) k -> wsub (evar A' k :: D) (ups s) (evar A k :: G).
Proof.
  intros Hs HA E. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (evar A' k :: D)) by (constructor; assumption).
  assert (Hl' : forall n B k', lookup (evar A k :: G) n B k' ->
                  typ (evar A' k :: D) (ups s n) (subst (ups s) B) k').
  { intros n B k' Hn. inversion Hn; subst; cbn [ups]; rewrite subst_wk.
    - exact (ty_conv _ _ _ _ _ (ty_var _ _ _ _ Hw (look_here _ _ _)) (tyeq_wk _ _ _ _ _ _ E HA)).
    - exact (ty_wk _ _ _ _ _ _ (Hl _ _ _ ltac:(eassumption)) HA). }
  assert (Hp' : haspred (evar A k :: G) -> haspred (evar A' k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_var_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | (n' & B' & -> & -> & Hn')].
  - exact (typ_flat_in_pc _ _ _ _ (Hp' HP) (Hl' _ _ _ L)).
  - cbn [ups]. rewrite subst_wk. exact (typ_flat_wk _ _ _ _ _ _ Hw (Hc _ _ _ Hn')).
Qed.

Lemma wsub_up_isty A k G D s : wsub D s G -> isty D (subst s A) k ->
  wsub (evar (subst s A) k :: D) (ups s) (evar A k :: G).
Proof. intros Hs HA. exact (wsub_ext _ _ _ _ _ _ Hs HA (tyeq_refl _ _ _ HA)). Qed.

(** Extending by a crisp variable, of a type equal under a [♭]-lock to the
    substituted one. *)
Lemma wsub_cext A A' k G D s :
  wsub D s G -> isty (elock Mflat :: D) A' k -> tyeq (elock Mflat :: D) A' (subst s A) k ->
  wsub (ecrisp A' k :: D) (ups s) (ecrisp A k :: G).
Proof.
  intros Hs HA E. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hw : wf (ecrisp A' k :: D)) by (constructor; assumption).
  pose proof (wren_wkc _ _ _ Hw) as w. pose proof (wren_lock Mflat _ _ _ w) as wl.
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' ->
                  typ (ecrisp A' k :: D) (ups s n) (subst (ups s) B) k').
  { intros n B k' Hn. inversion Hn; subst; cbn [ups]; rewrite subst_wk.
    - exact (ty_conv _ _ _ _ _ (ty_var _ _ _ _ Hw (look_chere _ _ _)) (ren_tyeq _ _ _ _ _ _ (tyeq_flat_out _ _ _ _ E) w)).
    - exact (ren_typ _ _ _ _ _ _ (Hl _ _ _ ltac:(eassumption)) w). }
  assert (Hp' : haspred (ecrisp A k :: G) -> haspred (ecrisp A' k :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_crisp_inv. eassumption. }
  repeat split; try assumption.
  intros n B k' Hn.
  destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & B' & -> & -> & Hn')]].
  - exact (typ_flat_in_pc _ _ _ _ (Hp' HP) (Hl' _ _ _ L)).
  - cbn [ups]. rewrite subst_wk.
    exact (ty_conv _ _ _ _ _ (ty_var _ _ _ _ (wf_lock _ _ Hw) (look_flat _ _ _ _ (cl_here _ _ _)))
             (ren_tyeq _ _ _ _ _ _ E wl)).
  - cbn [ups]. rewrite subst_wk. exact (typ_flat_wkc _ _ _ _ _ _ Hw (Hc _ _ _ Hn')).
Qed.

Lemma wsub_lock m G D s : wsub D s G -> wsub (elock m :: D) s (elock m :: G).
Proof.
  intros Hs. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n A k, lookup (elock m :: G) n A k -> typ (elock m :: D) (s n) (subst s A) k).
  { intros n A k Hn. inversion Hn; subst.
    - exact (typ_sharp_in _ _ _ _ (Hl _ _ _ ltac:(eassumption))).
    - exact (Hc _ _ _ ltac:(eassumption)). }
  assert (Hp' : haspred (elock m :: G) -> haspred (elock m :: D)).
  { intros HP. constructor. apply Hp. eapply haspred_lock_inv. eassumption. }
  repeat split; try assumption.
  - constructor. assumption.
  - intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
    + exact (typ_flat_in_pc _ _ _ _ (Hp' HP) (Hl' _ _ _ L)).
    + destruct m.
      * exact (typ_flat_dup _ _ _ _ (Hc _ _ _ H)).
      * exact (typ_flat_sharp_in _ _ _ _ (Hl _ _ _ H)).
Qed.

(** A substitution out of [Γ/♯] is also one into [Δ/♯]. *)
Lemma wsub_sharp_both G D s : wsub D s (elock Msharp :: G) -> wsub (elock Msharp :: D) s (elock Msharp :: G).
Proof.
  intros Hs. pose proof Hs as (Hwf & Hl & Hp & Hc). repeat split.
  - constructor. exact Hwf.
  - intros n A k Hn. exact (typ_sharp_in _ _ _ _ (Hl _ _ _ Hn)).
  - intros HP. apply hp_lock. apply Hp. exact HP.
  - intros n A k Hn. exact (typ_flat_sharp_in _ _ _ _ (Hl _ _ _ (clookup_lookup _ _ _ _ Hn))).
Qed.

Lemma wsub_restr G D s : wsub D s G -> wsub (erestr :: D) s (erestr :: G).
Proof.
  intros Hs. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n A k, lookup (erestr :: G) n A k -> typ (erestr :: D) (s n) (subst s A) k).
  { intros n A k Hn. apply ty_wkr. apply Hl. eapply lookup_restr_inv. eassumption. }
  repeat split; try assumption.
  - constructor; assumption.
  - intros _. constructor.
  - intros n A k Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | H].
    + exact (typ_flat_in_pc _ _ _ _ (hp_here _) (Hl' _ _ _ L)).
    + exact (typ_wren_id _ _ _ _ _ (Hc _ _ _ H) (wren_lock Mflat _ _ _ (wren_wkr _ Hwf))).
Qed.

Lemma wsub_unrestr G D s : wsub D s (erestr :: G) -> wsub D s G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k Hn. apply Hl. constructor. assumption.
  - intros _. apply Hp. constructor.
  - intros n A k Hn. apply Hc. constructor. assumption.
Qed.

Lemma wsub_shift B k G D s : wsub D s (evar B k :: G) -> wsub D (fun n => s (S n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [assumption | | |].
  - intros n A k' Hn. pose proof (Hl (S n) (wk A) k' (look_there _ _ _ _ _ _ Hn)) as H.
    unfold wk in H. rewrite subst_ren in H. exact H.
  - intros HQ. apply Hp. constructor. assumption.
  - intros n A k' Hn. pose proof (Hc (S n) (wk A) k' (cl_there _ _ _ _ _ _ Hn)) as H.
    unfold wk in H. rewrite subst_ren in H. exact H.
Qed.

Lemma subst_wk_shift s t : subst s (wk t) = subst (fun n => s (S n)) t.
Proof. unfold wk. rewrite subst_ren. reflexivity. Qed.

Lemma subst_uprS s t : subst (ups (ups s)) (ren (upr S) t) = ren (upr S) (subst (ups s) t).
Proof. symmetry. apply ren_uprS_subst. Qed.

Lemma subst_uprS2 s t :
  subst (ups (ups (ups s))) (ren (upr (upr S)) t) = ren (upr (upr S)) (subst (ups (ups s)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

(** ** The induction

    Substitution facts for the entries of a context, carried through the
    induction so that binder cases can extend a substitution. *)

Fixpoint SubCtx (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => SubCtx G /\ (forall D s, wsub D s G -> isty D (subst s A) k)
  | erestr :: G => SubCtx G
  | ecrisp A k :: G => SubCtx G /\ (forall D s, wsub D s (elock Mflat :: G) -> isty D (subst s A) k)
  | elock _ :: G => SubCtx G
  end.

Lemma wsub_up A A' k G D s :
  SubCtx (evar A k :: G) -> wsub D s G -> A' = subst s A -> wsub (evar A' k :: D) (ups s) (evar A k :: G).
Proof.
  intros [_ HA] Hs ->. exact (wsub_up_isty _ _ _ _ _ Hs (HA _ _ Hs)).
Qed.

Lemma wsub_cup A A' k G D s :
  SubCtx (ecrisp A k :: G) -> wsub D s G -> A' = subst s A -> wsub (ecrisp A' k :: D) (ups s) (ecrisp A k :: G).
Proof.
  intros [_ HA] Hs ->. pose proof (HA _ _ (wsub_lock Mflat _ _ _ Hs)) as HiA.
  exact (wsub_cext _ _ _ _ _ _ Hs HiA (tyeq_refl _ _ _ HiA)).
Qed.

Lemma wsub_Jctx G A k D s :
  SubCtx (Jctx G A k) -> wsub D s G -> wsub (Jctx D (subst s A) k) (ups_n 3 s) (Jctx G A k).
Proof.
  intros HS Hs. unfold Jctx in *. cbn [ups_n].
  apply wsub_up; [exact HS| |].
  - apply wsub_up; [exact (proj1 HS)| |].
    + apply wsub_up; [exact (proj1 (proj1 HS)) | exact Hs | reflexivity].
    + rewrite subst_wk. reflexivity.
  - cbn. rewrite !subst_wk. reflexivity.
Qed.

Lemma wsub_Hctx G A k a D s :
  SubCtx (Hctx G A k a) -> wsub D s G -> wsub (Hctx D (subst s A) k (subst s a)) (ups_n 2 s) (Hctx G A k a).
Proof.
  intros HS Hs. unfold Hctx in *. cbn [ups_n].
  apply wsub_up; [exact HS| |].
  - apply wsub_cup; [exact (proj1 HS) | exact Hs | reflexivity].
  - cbn. rewrite !subst_wk. reflexivity.
Qed.

Definition Swf G := SubCtx G.
Definition Sisty G A k := SubCtx G /\ forall D s, wsub D s G -> isty D (subst s A) k.
Definition Styp G t A k := SubCtx G /\ forall D s, wsub D s G -> typ D (subst s t) (subst s A) k.
Definition Styeq G A B k := SubCtx G /\ forall D s, wsub D s G -> tyeq D (subst s A) (subst s B) k.
Definition Stmeq G a b A k := SubCtx G /\ forall D s, wsub D s G -> tmeq D (subst s a) (subst s b) (subst s A) k.

Ltac sub_rw :=
  repeat first
    [ rewrite subst_inst1 | rewrite subst_inst3 | rewrite subst_reflinst | rewrite subst_boxinst
    | rewrite subst_flatinst | rewrite subst_sinl | rewrite subst_sinr | rewrite subst_wk | rewrite subst_uprS
    | rewrite subst_inst2 | rewrite subst_packI | rewrite subst_uprS2 ].

Ltac sub_rw_back :=
  repeat first
    [ rewrite <- subst_reflinst | rewrite <- subst_boxinst | rewrite <- subst_flatinst | rewrite <- subst_sinl
    | rewrite <- subst_sinr | rewrite <- subst_inst1 | rewrite <- subst_inst3 | rewrite <- subst_wk
    | rewrite <- subst_uprS | rewrite <- subst_inst2 | rewrite <- subst_packI | rewrite <- subst_uprS2 ].

Ltac destr_S :=
  repeat match goal with
         | H : Swf _ |- _ => unfold Swf in H
         | H : Sisty _ _ _ |- _ => destruct H
         | H : Styp _ _ _ _ |- _ => destruct H
         | H : Styeq _ _ _ _ |- _ => destruct H
         | H : Stmeq _ _ _ _ _ |- _ => destruct H
         end.

Ltac sub_ctx :=
  cbn [SubCtx Jctx Hctx] in *; first [ assumption | tauto | (repeat split; assumption) | intuition idtac ].

Ltac wsub_solve :=
  first
    [ eassumption
    | apply wsub_restr; wsub_solve
    | apply wsub_lock; wsub_solve
    | apply wsub_Jctx; [sub_ctx | wsub_solve]
    | apply wsub_Hctx; [sub_ctx | wsub_solve]
    | eapply wsub_up; [sub_ctx | wsub_solve | try reflexivity; sub_rw; reflexivity]
    | eapply wsub_cup; [sub_ctx | wsub_solve | try reflexivity; sub_rw; reflexivity] ].

Ltac sub_prem Hs :=
  first
    [ assumption
    | match goal with
      | H : forall D s, wsub D s _ -> _ |- _ => eapply H; wsub_solve
      end
    | progress sub_rw_back; match goal with
      | H : forall D s, wsub D s _ -> _ |- _ => eapply H; wsub_solve
      end
    | apply (proj1 (proj2 (proj2 Hs))); assumption
    | apply (proj1 Hs)
    | apply (proj1 (proj2 (proj2 Hs))); constructor
    | (* the [η] premises, at the variable [ups σ 0 = 0] *)
      progress sub_rw_back; match type of Hs with wsub _ ?sg _ => match goal with
      | H : forall D s, wsub D s _ -> _ |- _ => eapply (H _ (ups sg)); wsub_solve
      end end ].

Ltac sub_case rule :=
  destr_S; split; [sub_ctx | intros ?D ?s ?Hs; cbn [subst] in *; sub_rw; eapply rule; sub_prem Hs].

Ltac sub_premH Hs :=
  first
    [ sub_prem Hs
    | match goal with
      | H : forall D s, wsub D s _ -> ?J D (subst s ?t) (subst s (inst2 ?C ?a ?e)) _ |- ?J _ (subst _ ?t) _ _ =>
          let HH := fresh in pose proof (H _ _ Hs) as HH; rewrite subst_inst2 in HH; cbn [subst] in HH; exact HH
      | H : forall D s, wsub D s _ -> ?J D (subst s ?t) (subst s ?t') (subst s (inst2 ?C ?a ?e)) _ |- ?J _ (subst _ ?t) _ _ _ =>
          let HH := fresh in pose proof (H _ _ Hs) as HH; rewrite subst_inst2 in HH; cbn [subst] in HH; exact HH
      end ].

Ltac sub_caseH rule :=
  destr_S; split; [sub_ctx | intros ?D ?s ?Hs; cbn [subst ups_n] in *; unfold Hid in *; sub_rw; eapply rule; sub_premH Hs].

(** The body premise of [unpack], under [Γ, i : A, x : B, 🔒♯, ¶]. *)
Ltac body_prem Hs :=
  match type of Hs with wsub ?D ?sg ?G =>
  match goal with
  | H : forall D s, wsub D s (erestr :: elock Msharp :: evar (wk ?B) ?k :: evar (wk ?A) ?kA :: evar ?A ?kA :: G) ->
          tmeq _ _ _ _ _ |- _ =>
    let W := fresh in
    assert (W : wsub (erestr :: elock Msharp :: evar (wk (subst (ups sg) B)) k :: evar (wk (subst sg A)) kA
                        :: evar (subst sg A) kA :: D)
                  (ups (ups (ups sg))) (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G))
      by wsub_solve;
    let HH := fresh in pose proof (H _ _ W) as HH; rewrite ?subst_uprS, ?subst_uprS2, ?subst_packI in HH; exact HH
  end end.

(** The rules whose conclusion is in [Γ/♯, ¶] ([∀-Irr], [coe-Irr],
    [∃-Irr], the shape-transparency rules) are instantiated in [Δ], which
    proves [¶], by their admissible forms there (NDecl.v). *)

Theorem substitution_gen :
  (forall G, wf G -> Swf G) /\
  (forall G A k, isty G A k -> Sisty G A k) /\
  (forall G t A k, typ G t A k -> Styp G t A k) /\
  (forall G A B k, tyeq G A B k -> Styeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Stmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  - exact I.
  - destr_S. cbn. split; assumption.
  - exact H.
  - destr_S. cbn. split; assumption.
  - exact H.
  - sub_case decode.
  - destr_S. split; [cbn; split; assumption | intros ?D ?s ?Hs; rewrite ?subst_wk_shift; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_shift; eassumption end].
  - destr_S. split; [cbn; assumption | intros ?D ?s ?Hs; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_unrestr; eassumption end].
  - destr_S. split; [cbn in *; assumption | intros ?D ?s ?Hs; eapply isty_discharge; [apply (proj1 (proj2 (proj2 Hs))); eassumption | match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; apply wsub_restr; eassumption end]].
  - sub_case isty_subst.
  - sub_case isty_csubst.
  - split; [assumption | intros ?D ?s ?Hs; cbn; apply (proj1 (proj2 Hs)); assumption].
  - sub_case ty_conv.
  - destr_S. split; [cbn; split; assumption | intros ?D ?s ?Hs; rewrite ?subst_wk_shift; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_shift; eassumption end].
  - destr_S. split; [cbn; assumption | intros ?D ?s ?Hs; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_unrestr; eassumption end].
  - destr_S. split; [cbn in *; assumption | intros ?D ?s ?Hs; eapply ty_discharge; [apply (proj1 (proj2 (proj2 Hs))); eassumption | match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; apply wsub_restr; eassumption end]].
  - sub_case ty_typeform.
  - sub_case ty_propform.
  - sub_case ty_cumulT.
  - sub_case ty_liftT.
  - sub_case ty_lowerT.
  - sub_case ty_piform.
  - sub_case ty_lam.
  - sub_case ty_app.
  - sub_case ty_unitform.
  - sub_case ty_star.
  - sub_case ty_emptyform.
  - sub_case ty_exfalso.
  - sub_case ty_idform.
  - sub_case ty_refl.
  - sub_case ty_J.
  - sub_caseH ty_H.
  - sub_case ty_openform.
  - sub_case ty_box.
  - sub_case ty_unbox.
  - sub_case ty_closedform.
  - sub_case ty_cbox.
  - sub_case ty_letbox.
  - sub_case ty_fallform.
  - sub_case ty_Lam.
  - sub_case ty_inst.
  - sub_case ty_unitTform.
  - sub_case ty_starT.
  - sub_case ty_sigform.
  - sub_case ty_pair.
  - sub_case ty_fst.
  - sub_case ty_snd.
  - sub_case ty_sumform.
  - sub_case ty_inl.
  - sub_case ty_inr.
  - sub_case ty_case.
  - sub_case ty_flatform.
  - sub_case ty_fint.
  - sub_case ty_flet.
  - sub_case ty_sharpform.
  - sub_case ty_sint.
  - sub_case ty_sel.
  - sub_case ty_coe.
  - sub_case ty_existsform.
  - sub_case ty_pack.
  - destr_S; split; [sub_ctx | intros ?D ?s ?Hs; cbn [subst] in *; sub_rw; eapply ty_unpack].
    1-5,7: sub_prem Hs.
    body_prem Hs.
  - sub_case ty_paramform.
  - sub_case ty_plam.
  - sub_case ty_papp.
  - sub_case ty_subst.
  - sub_case ty_csubst.
  - sub_case tyeq_decode.
  - sub_case tyeq_refl.
  - sub_case tyeq_sym.
  - sub_case tyeq_trans.
  - destr_S. split; [cbn; assumption | intros ?D ?s ?Hs; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_unrestr; eassumption end].
  - destr_S. split; [cbn in *; assumption | intros ?D ?s ?Hs; eapply tyeq_discharge; [apply (proj1 (proj2 (proj2 Hs))); eassumption | match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; apply wsub_restr; eassumption end]].
  - destr_S. split; [cbn; split; assumption | intros ?D ?s ?Hs; rewrite ?subst_wk_shift; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_shift; eassumption end].
  - sub_case tyeq_subst.
  - sub_case tyeq_csubst.
  - sub_case tyeq_liftT.
  - sub_case tyeq_prop_collapse.
  - sub_case tyeq_pi.
  - sub_case tyeq_sig.
  - sub_case tyeq_sum.
  - sub_case tyeq_id.
  - sub_case tyeq_closed.
  - sub_case tyeq_flat.
  - sub_case tyeq_sharp.
  - sub_case tyeq_fall.
  - sub_case tyeq_exists.
  - sub_case tyeq_param.
  - sub_case tyeq_st_open.
  - sub_case tyeq_st_flat.
  - sub_case tyeq_st_sharp.
  - sub_case tyeq_st_fall.
  - sub_case tyeq_st_exists.
  - sub_case tyeq_param_irr.
  - sub_case eq_refl'.
  - sub_case eq_sym.
  - sub_case eq_trans.
  - sub_case eq_conv.
  - destr_S. split; [cbn; split; assumption | intros ?D ?s ?Hs; rewrite ?subst_wk_shift; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_shift; eassumption end].
  - destr_S. split; [cbn; assumption | intros ?D ?s ?Hs; match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; eapply wsub_unrestr; eassumption end].
  - destr_S. split; [cbn in *; assumption | intros ?D ?s ?Hs; eapply eq_discharge; [apply (proj1 (proj2 (proj2 Hs))); eassumption | match goal with H : forall D s, wsub D s _ -> _ |- _ => eapply H; apply wsub_restr; eassumption end]].
  - sub_case eq_cumulT.
  - sub_case eq_liftT.
  - sub_case eq_lowerT.
  - sub_case eq_structural.
  - (* eq_contracted_sharp: conclude at [Δ/♯], then [eq_structural] *)
    destr_S; split; [sub_ctx | intros ?D ?s ?Hs].
    pose proof (wsub_sharp_both _ _ _ Hs) as Hs'.
    apply eq_structural.
    + match goal with H : forall D s, wsub D s (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
    + match goal with H : forall D s, wsub D s (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs) end.
    + apply eq_contracted_sharp.
      * match goal with H : forall D s, wsub D s (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs') end.
      * match goal with H : forall D s, wsub D s (elock Msharp :: _) -> typ D _ _ _ |- _ => exact (H _ _ Hs') end.
      * match goal with H : forall D s, wsub D s (erestr :: elock Msharp :: _) -> tmeq D _ _ _ _ |- _ =>
          exact (H _ _ (wsub_restr _ _ _ Hs')) end.
  - sub_case prop_irr.
  - sub_case pi_beta.
  - sub_case pi_eta.
  - sub_case J_beta.
  - sub_case J_beta_refl.
  - sub_caseH H_beta.
  - sub_case open_beta.
  - sub_case open_eta.
  - sub_case closed_beta.
  - sub_case fall_beta.
  - sub_case fall_eta.
  - (* fall_irr *)
    destr_S; split; [sub_ctx | intros ?D ?s ?Hs].
    rename H7 into IHf, H4 into IHB, H8 into IHc, H6 into IHa, H5 into IHb, H0 into HR.
    pose proof (wsub_haspred _ _ _ Hs (hp_here _)) as HpD.
    assert (W1 : wsub (evar (subst s A) kA :: D) (ups s) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [exact HR | exact Hs | reflexivity]).
    assert (W2 : wsub (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [sub_ctx | exact W1 | apply wk_subst]).
    pose proof (IHc _ _ (wsub_restr _ _ _ (wsub_lock Msharp _ _ _ W2))) as Hc.
    rewrite subst_wk, subst_uprS in Hc.
    pose proof (IHf _ _ Hs) as Tf. cbn [subst] in Tf |- *. rewrite subst_inst1.
    exact (fall_irr_adm _ _ _ _ _ _ _ _ HpD Tf (IHB _ _ W1) Hc (IHa _ _ Hs) (IHb _ _ Hs)).
  - sub_case cong_pi.
  - sub_case cong_app.
  - sub_case cong_id.
  - sub_case cong_lam.
  - sub_case cong_exfalso.
  - sub_case cong_refl.
  - sub_case cong_J.
  - sub_caseH cong_H.
  - sub_case cong_open.
  - sub_case cong_box.
  - sub_case cong_unbox.
  - sub_case cong_closed.
  - sub_case cong_cbox.
  - sub_case cong_letbox.
  - sub_case cong_fall.
  - sub_case cong_Lam.
  - sub_case cong_inst.
  - sub_case unitT_eta.
  - sub_case sig_beta1.
  - sub_case sig_beta2.
  - sub_case sig_eta.
  - sub_case sum_beta_inl.
  - sub_case sum_beta_inr.
  - sub_case cong_sig.
  - sub_case cong_pair.
  - sub_case cong_fst.
  - sub_case cong_snd.
  - sub_case cong_sum.
  - sub_case cong_inl.
  - sub_case cong_inr.
  - sub_case cong_case.
  - sub_case flat_beta.
  - sub_case sharp_beta.
  - sub_case sharp_eta.
  - sub_case cong_flat.
  - sub_case cong_fint.
  - sub_case cong_flet.
  - sub_case cong_sharp.
  - sub_case cong_sint.
  - sub_case cong_sel.
  - (* coe_irr *)
    destr_S; split; [sub_ctx | intros ?D ?s ?Hs].
    rename H7 into IHA, H6 into IHP, H12 into IHc, H11 into IHx, H10 into IHy, H9 into IHe, H8 into IHv, H0 into HR.
    pose proof (wsub_haspred _ _ _ Hs (hp_here _)) as HpD.
    assert (W1 : wsub (evar (subst s A) kA :: D) (ups s) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [exact HR | exact Hs | reflexivity]).
    assert (W2 : wsub (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [sub_ctx | exact W1 | apply wk_subst]).
    pose proof (IHc _ _ (wsub_restr _ _ _ (wsub_lock Msharp _ _ _ W2))) as Hc.
    rewrite subst_wk, subst_uprS in Hc.
    pose proof (IHe _ _ Hs) as Te. cbn [subst] in Te |- *.
    pose proof (IHv _ _ Hs) as Tv. rewrite subst_inst1 in Tv |- *.
    exact (coe_irr_adm _ _ _ _ _ _ _ _ _ HpD (IHA _ _ Hs) (IHP _ _ W1) Hc (IHx _ _ Hs) (IHy _ _ Hs) Te Tv).
  - sub_case cong_coe.
  - sub_case exists_beta.
  - (* exists_irr *)
    destr_S; split; [sub_ctx | intros ?D ?s ?Hs].
    rename H6 into IHA, H5 into IHB, H10 into IHc, H9 into IHa, H8 into IHb, H7 into IHt, H0 into HR.
    pose proof (wsub_haspred _ _ _ Hs (hp_here _)) as HpD.
    assert (W1 : wsub (evar (subst s A) kA :: D) (ups s) (evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [exact HR | exact Hs | reflexivity]).
    assert (W2 : wsub (evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) (ups (ups s))
                      (evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G))
      by (apply wsub_up; [sub_ctx | exact W1 | apply wk_subst]).
    pose proof (IHc _ _ (wsub_restr _ _ _ (wsub_lock Msharp _ _ _ W2))) as Hc.
    rewrite subst_wk, subst_uprS in Hc.
    pose proof (IHt _ _ Hs) as Tt. rewrite subst_inst1 in Tt. cbn [subst].
    exact (exists_irr_adm _ _ _ _ _ _ _ _ HpD (IHA _ _ Hs) (IHB _ _ W1) Hc (IHa _ _ Hs) (IHb _ _ Hs) Tt).
  - sub_case cong_exists.
  - sub_case cong_pack.
  - destr_S; split; [sub_ctx | intros ?D ?s ?Hs; cbn [subst] in *; sub_rw; eapply cong_unpack].
    1-6,9: sub_prem Hs.
    all: body_prem Hs.
  - sub_case st_unbox_adm.
  - sub_case st_sel_adm.
  - sub_case st_inst_adm.
  - sub_case st_fint_adm.
  - sub_case st_pack_adm.
  - sub_case param_beta.
  - sub_case cong_param.
  - sub_case cong_plam.
  - sub_case cong_papp.
  - sub_case eq_subst.
  - sub_case eq_csubst.
Qed.

(** ** The substitution theorem *)

Theorem substitution :
  (forall G A k, isty G A k -> forall D s, wsub D s G -> isty D (subst s A) k) /\
  (forall G t A k, typ G t A k -> forall D s, wsub D s G -> typ D (subst s t) (subst s A) k) /\
  (forall G A B k, tyeq G A B k -> forall D s, wsub D s G -> tyeq D (subst s A) (subst s B) k) /\
  (forall G a b A k, tmeq G a b A k -> forall D s, wsub D s G -> tmeq D (subst s a) (subst s b) (subst s A) k).
Proof.
  destruct substitution_gen as (_ & HA & Ht & HE & Hm).
  split; [|split; [|split]]; intros.
  - exact (proj2 (HA _ _ _ H) _ _ H0).
  - exact (proj2 (Ht _ _ _ _ H) _ _ H0).
  - exact (proj2 (HE _ _ _ _ H) _ _ H0).
  - exact (proj2 (Hm _ _ _ _ _ H) _ _ H0).
Qed.

Lemma sub_isty G A k D s : isty G A k -> wsub D s G -> isty D (subst s A) k.
Proof. intros H Hs. exact (proj1 substitution _ _ _ H _ _ Hs). Qed.
Lemma sub_typ G t A k D s : typ G t A k -> wsub D s G -> typ D (subst s t) (subst s A) k.
Proof. intros H Hs. exact (proj1 (proj2 substitution) _ _ _ _ H _ _ Hs). Qed.
Lemma sub_tyeq G A B k D s : tyeq G A B k -> wsub D s G -> tyeq D (subst s A) (subst s B) k.
Proof. intros H Hs. exact (proj1 (proj2 (proj2 substitution)) _ _ _ _ H _ _ Hs). Qed.
Lemma sub_tmeq G a b A k D s : tmeq G a b A k -> wsub D s G -> tmeq D (subst s a) (subst s b) (subst s A) k.
Proof. intros H Hs. exact (proj2 (proj2 (proj2 substitution)) _ _ _ _ _ H _ _ Hs). Qed.

(** ** Well-typed substitutions *)

Lemma subst_scons_wk a s t : subst (scons a s) (wk t) = subst s t.
Proof. unfold wk. rewrite subst_ren. reflexivity. Qed.

Lemma subst_wk_id a t : subst (scons a tvar) (wk t) = t.
Proof. rewrite subst_scons_wk. apply subst_id. Qed.

Lemma inst1_ups s t a : inst1 (subst (ups s) t) a = subst (scons a s) t.
Proof.
  unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; cbn; [reflexivity|].
  rewrite subst_scons_wk. apply subst_id.
Qed.

Lemma wsub_id G : wf G -> wsub G tvar G.
Proof.
  intros Hw. repeat split; [exact Hw | | exact (fun H => H) |]; intros n A k Hn; rewrite subst_id.
  - exact (ty_var _ _ _ _ Hw Hn).
  - exact (ty_var _ _ _ _ (wf_lock _ _ Hw) (look_flat _ _ _ _ Hn)).
Qed.

(** A well-typed renaming is a well-typed substitution. *)
Lemma wsub_ren D r G : wren D r G -> wsub D (fun n => tvar (r n)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc). repeat split; [exact Hwf | | exact Hp |]; intros n A k Hn;
    rewrite <- ren_as_subst.
  - exact (ty_var _ _ _ _ Hwf (Hl _ _ _ Hn)).
  - exact (ty_var _ _ _ _ (wf_lock _ _ Hwf) (look_flat _ _ _ _ (Hc _ _ _ Hn))).
Qed.

Lemma wsub_wk1 G A k : wf (evar A k :: G) -> wsub (evar A k :: G) (fun n => tvar (S n)) G.
Proof. intros Hw. exact (wsub_ren _ _ _ (wren_wk1 _ _ _ Hw)). Qed.

Lemma wsub_wkc G A k : wf (ecrisp A k :: G) -> wsub (ecrisp A k :: G) (fun n => tvar (S n)) G.
Proof. intros Hw. exact (wsub_ren _ _ _ (wren_wkc _ _ _ Hw)). Qed.

(** Instantiating a variable, or a crisp variable. *)
Lemma wsub_scons D s G A k a : wsub D s G -> typ D a (subst s A) k -> wsub D (scons a s) (evar A k :: G).
Proof.
  intros Hs Ha. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n B k', lookup (evar A k :: G) n B k' -> typ D (scons a s n) (subst (scons a s) B) k').
  { intros n B k' Hn. inversion Hn; subst; rewrite subst_scons_wk; [exact Ha | exact (Hl _ _ _ ltac:(eassumption))]. }
  assert (Hp' : haspred (evar A k :: G) -> haspred D) by (intros HP; apply Hp; eapply haspred_var_inv; eassumption).
  repeat split; try assumption.
  intros n B k' Hn. destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | (n' & B' & -> & -> & Hn')].
  - exact (typ_flat_in_pc _ _ _ _ (Hp' HP) (Hl' _ _ _ L)).
  - rewrite subst_scons_wk. exact (Hc _ _ _ Hn').
Qed.

Lemma wsub_cscons D s G A k a : wsub D s G -> typ (elock Mflat :: D) a (subst s A) k ->
  wsub D (scons a s) (ecrisp A k :: G).
Proof.
  intros Hs Ha. pose proof Hs as (Hwf & Hl & Hp & Hc).
  assert (Hl' : forall n B k', lookup (ecrisp A k :: G) n B k' -> typ D (scons a s n) (subst (scons a s) B) k').
  { intros n B k' Hn. inversion Hn; subst; rewrite subst_scons_wk;
      [exact (typ_flat_out _ _ _ _ Ha) | exact (Hl _ _ _ ltac:(eassumption))]. }
  assert (Hp' : haspred (ecrisp A k :: G) -> haspred D) by (intros HP; apply Hp; eapply haspred_crisp_inv; eassumption).
  repeat split; try assumption.
  intros n B k' Hn.
  destruct (clookup_cases _ _ _ _ Hn) as [[L HP] | [(-> & -> & ->) | (n' & B' & -> & -> & Hn')]].
  - exact (typ_flat_in_pc _ _ _ _ (Hp' HP) (Hl' _ _ _ L)).
  - rewrite subst_scons_wk. exact Ha.
  - rewrite subst_scons_wk. exact (Hc _ _ _ Hn').
Qed.

(** ** Instances *)

Lemma wsub_inst1 G A k a : typ G a A k -> wsub G (scons a tvar) (evar A k :: G).
Proof.
  intros Ha. apply wsub_scons; [exact (wsub_id _ (typ_wf _ _ _ _ Ha)) | rewrite subst_id; exact Ha].
Qed.

(** The two variables of the body of [unpack]. *)
Lemma wsub_inst2 G A kA B kB a b : typ G a A kA -> typ G b (inst1 B a) kB ->
  wsub G (scons b (scons a tvar)) (evar B kB :: evar A kA :: G).
Proof. intros Ha Hb. exact (wsub_scons _ _ _ _ _ _ (wsub_inst1 _ _ _ _ Ha) Hb). Qed.

Lemma typ_inst2 G A kA B kB C kC c a b : typ (evar B kB :: evar A kA :: G) c C kC ->
  typ G a A kA -> typ G b (inst1 B a) kB -> typ G (inst2 c a b) (inst2 C a b) kC.
Proof. intros Hc Ha Hb. exact (sub_typ _ _ _ _ _ _ Hc (wsub_inst2 _ _ _ _ _ _ _ Ha Hb)). Qed.

(** The three variables of a [J] motive. *)
Lemma wsub_inst3 G A kA a b e : typ G a A kA -> typ G b A kA -> typ G e (tid kA A a b) (kT (lvl kA)) ->
  wsub G (scons e (scons b (scons a tvar))) (Jctx G A kA).
Proof.
  intros Ha Hb He. unfold Jctx. apply wsub_scons; [apply wsub_scons; [exact (wsub_inst1 _ _ _ _ Ha) |] |].
  - rewrite subst_scons_wk, subst_id. exact Hb.
  - cbn [subst]. rewrite !subst_scons_wk, subst_id. exact He.
Qed.

Lemma isty_inst3 G A kA B kB a b e : isty (Jctx G A kA) B kB ->
  typ G a A kA -> typ G b A kA -> typ G e (tid kA A a b) (kT (lvl kA)) -> isty G (inst3 B a b e) kB.
Proof. intros HB Ha Hb He. exact (sub_isty _ _ _ _ _ HB (wsub_inst3 _ _ _ _ _ _ Ha Hb He)). Qed.

Lemma tyeq_inst3 G A kA B B' kB a b e : tyeq (Jctx G A kA) B B' kB ->
  typ G a A kA -> typ G b A kA -> typ G e (tid kA A a b) (kT (lvl kA)) ->
  tyeq G (inst3 B a b e) (inst3 B' a b e) kB.
Proof. intros HB Ha Hb He. exact (sub_tyeq _ _ _ _ _ _ HB (wsub_inst3 _ _ _ _ _ _ Ha Hb He)). Qed.

(** The two variables of an [H] motive: a crisp endpoint and a path. *)
Lemma wsub_instH G A k a b e : typ (elock Mflat :: G) b A k -> typ G e (Hid k A a b) (kT (lvl k)) ->
  wsub G (scons e (scons b tvar)) (Hctx G A k a).
Proof.
  intros Hb He. unfold Hctx. apply wsub_scons.
  - apply wsub_cscons; [exact (wsub_id _ (typ_wf _ _ _ _ He)) | rewrite subst_id; exact Hb].
  - cbn [subst]. rewrite !subst_scons_wk, !subst_id. exact He.
Qed.

Lemma isty_instH G A k a C kC b e : isty (Hctx G A k a) C kC ->
  typ (elock Mflat :: G) b A k -> typ G e (Hid k A a b) (kT (lvl k)) -> isty G (inst2 C b e) kC.
Proof. intros HC Hb He. exact (sub_isty _ _ _ _ _ HC (wsub_instH _ _ _ _ _ _ Hb He)). Qed.

Lemma tyeq_instH G A k a C C' kC b e : tyeq (Hctx G A k a) C C' kC ->
  typ (elock Mflat :: G) b A k -> typ G e (Hid k A a b) (kT (lvl k)) -> tyeq G (inst2 C b e) (inst2 C' b e) kC.
Proof. intros HC Hb He. exact (sub_tyeq _ _ _ _ _ _ HC (wsub_instH _ _ _ _ _ _ Hb He)). Qed.

(** *** The substitutions of the premises of the eliminators

    [z ↦ (z, z, refl z)] in the premise of [J]. *)
Lemma wsub_reflinst G A kA : isty G A kA ->
  wsub (evar A kA :: G) (scons (trefl kA (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n)))))
    (Jctx G A kA).
Proof.
  intros HA. pose proof (wf_var _ _ _ (isty_wf _ _ _ HA) HA) as Hw.
  pose proof (ty_var _ _ _ _ Hw (look_here _ _ _)) as T0.
  pose proof (wsub_wk1 _ _ _ Hw) as W. unfold Jctx.
  assert (E : subst (fun n => tvar (S n)) A = wk A) by (rewrite <- ren_as_subst; reflexivity).
  apply wsub_scons; [apply wsub_scons; [apply wsub_scons; [exact W | rewrite E; exact T0] |] |].
  - rewrite subst_scons_wk, E. exact T0.
  - cbn [subst scons]. rewrite !subst_scons_wk, E. exact (ty_refl _ _ _ _ (isty_wk _ _ _ _ _ HA HA) T0).
Qed.

Lemma wsub_boxinst G A k : isty G A k ->
  wsub (evar A k :: G) (scons (tcbox (tvar 0)) (fun n => tvar (S n))) (evar (tclosed k A) kP :: G).
Proof.
  intros HA. pose proof (wf_var _ _ _ (isty_wf _ _ _ HA) HA) as Hw.
  apply wsub_scons; [exact (wsub_wk1 _ _ _ Hw)|].
  rewrite <- ren_as_subst. cbn [ren]. fold (wk A).
  exact (ty_cbox _ _ _ _ (ty_var _ _ _ _ Hw (look_here _ _ _))).
Qed.

Lemma wsub_sinl G A B k : sumsort k -> isty G A k -> isty G B k ->
  wsub (evar A k :: G) (sinlI k) (evar (tsum k A B) k :: G).
Proof.
  intros Hk HA HB. pose proof (wf_var _ _ _ (isty_wf _ _ _ HA) HA) as Hw.
  apply wsub_scons; [exact (wsub_wk1 _ _ _ Hw)|].
  rewrite <- ren_as_subst. cbn [ren]. fold (wk A) (wk B).
  exact (ty_inl _ _ _ _ _ Hk (isty_wk _ _ _ _ _ HB HA) (ty_var _ _ _ _ Hw (look_here _ _ _))).
Qed.

Lemma wsub_sinr G A B k : sumsort k -> isty G A k -> isty G B k ->
  wsub (evar B k :: G) (sinrI k) (evar (tsum k A B) k :: G).
Proof.
  intros Hk HA HB. pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HB) as Hw.
  apply wsub_scons; [exact (wsub_wk1 _ _ _ Hw)|].
  rewrite <- ren_as_subst. cbn [ren]. fold (wk A) (wk B).
  exact (ty_inr _ _ _ _ _ Hk (isty_wk _ _ _ _ _ HA HB) (ty_var _ _ _ _ Hw (look_here _ _ _))).
Qed.

Lemma wsub_flatinst G A k : isty (elock Mflat :: G) A k ->
  wsub (ecrisp A k :: G) (scons (tfint (tvar 0)) (fun n => tvar (S n))) (evar (tflat k A) k :: G).
Proof.
  intros HA. pose proof (wf_crisp _ _ _ (wf_inv_lock _ _ (isty_wf _ _ _ HA)) HA) as Hw.
  apply wsub_scons; [exact (wsub_wkc _ _ _ Hw)|].
  rewrite <- ren_as_subst. cbn [ren]. fold (wk A).
  apply ty_fint.
  - exact (ren_isty _ _ _ _ _ HA (wren_lock Mflat _ _ _ (wren_wkc _ _ _ Hw))).
  - exact (ty_var _ _ _ _ (wf_lock _ _ Hw) (look_flat _ _ _ _ (cl_here _ _ _))).
Qed.

(** ** Context conversion *)

Lemma subst_ups_id t : subst (ups tvar) t = t.
Proof. apply subst_var_id, ups_id. Qed.

Lemma subst_ups2_id t : subst (ups (ups tvar)) t = t.
Proof. apply subst_var_id. intros n. exact (ups_n_id 2 n). Qed.

Lemma subst_ups3_id t : subst (ups (ups (ups tvar))) t = t.
Proof. apply subst_var_id. intros n. exact (ups_n_id 3 n). Qed.

(** Context conversion at the last variable. *)
Lemma wsub_conv G A A' k : isty G A' k -> tyeq G A' A k -> wsub (evar A' k :: G) (ups tvar) (evar A k :: G).
Proof. intros HA E. apply wsub_ext; [exact (wsub_id _ (isty_wf _ _ _ HA)) | exact HA | rewrite subst_id; exact E]. Qed.

(** Of the context [Γ, i : A, j : A] of two variables of one type, and of
    the context [Γ, i : A, j : A, 🔒♯, ¶] of a constancy premise. *)
Lemma wsub_conv_twice G A A' kA : isty G A' kA -> tyeq G A' A kA ->
  wsub (evar (wk A') kA :: evar A' kA :: G) (ups (ups tvar)) (evar (wk A) kA :: evar A kA :: G).
Proof.
  intros HA E. apply (wsub_ext _ _ _ _ _ _ (wsub_conv _ _ _ _ HA E) (isty_wk _ _ _ _ _ HA HA)).
  rewrite subst_wk, subst_id. exact (tyeq_wk _ _ _ _ _ _ E HA).
Qed.

Lemma wsub_cst_conv G A A' kA : isty G A' kA -> tyeq G A' A kA ->
  wsub (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (ups (ups tvar))
    (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G).
Proof. intros HA E. exact (wsub_restr _ _ _ (wsub_lock _ _ _ _ (wsub_conv_twice _ _ _ _ HA E))). Qed.

Lemma tyeq_cst_conv G A A' kA X Y k : isty G A' kA -> tyeq G A' A kA ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) X Y k ->
  tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) X Y k.
Proof.
  intros HA E H. pose proof (sub_tyeq _ _ _ _ _ _ H (wsub_cst_conv _ _ _ _ HA E)) as R.
  rewrite !subst_ups2_id in R. exact R.
Qed.

Lemma tmeq_cst_conv G A A' kA x y X k : isty G A' kA -> tyeq G A' A kA ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) x y X k ->
  tmeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) x y X k.
Proof.
  intros HA E H. pose proof (sub_tmeq _ _ _ _ _ _ _ H (wsub_cst_conv _ _ _ _ HA E)) as R.
  rewrite !subst_ups2_id in R. exact R.
Qed.

(** Of the context [Γ, i : A, x : B] of the body of [unpack], and of its
    constancy context. *)
Lemma wsub_conv2 G A A' kA B B' k : isty G A' kA -> tyeq G A' A kA ->
  isty (evar A' kA :: G) B' k -> tyeq (evar A' kA :: G) B' B k ->
  wsub (evar B' k :: evar A' kA :: G) (ups (ups tvar)) (evar B k :: evar A kA :: G).
Proof.
  intros HA EA HB EB. apply (wsub_ext _ _ _ _ _ _ (wsub_conv _ _ _ _ HA EA) HB).
  rewrite subst_ups_id. exact EB.
Qed.

Lemma tmeq_body_conv G A A' kA B B' k c c' X kC : isty G A' kA -> tyeq G A' A kA ->
  isty (evar A' kA :: G) B' k -> tyeq (evar A' kA :: G) B' B k ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) c c' X kC ->
  tmeq (erestr :: elock Msharp :: evar (wk B') k :: evar (wk A') kA :: evar A' kA :: G) c c' X kC.
Proof.
  intros HA EA HB EB H. pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (wsub_conv_twice _ _ _ _ HA EA) as W2.
  assert (W3 : wsub (evar (wk B') k :: evar (wk A') kA :: evar A' kA :: G) (ups (ups (ups tvar)))
                 (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)).
  { apply (wsub_ext _ _ _ _ _ _ W2 (isty_wk _ _ _ _ _ HB HA2)).
    rewrite subst_wk, subst_ups_id. exact (tyeq_wk _ _ _ _ _ _ EB HA2). }
  pose proof (sub_tmeq _ _ _ _ _ _ _ H (wsub_restr _ _ _ (wsub_lock Msharp _ _ _ W3))) as R.
  rewrite !subst_ups3_id in R. exact R.
Qed.

(** Of the context of a [J] motive. *)
Lemma wsub_Jctx_conv G A A' kA : isty G A kA -> isty G A' kA -> tyeq G A' A kA ->
  wsub (Jctx G A' kA) (ups (ups (ups tvar))) (Jctx G A kA).
Proof.
  intros HA0 HA E. pose proof (isty_wk _ _ _ _ _ HA HA) as HA2. unfold Jctx.
  pose proof (wsub_conv_twice _ _ _ _ HA E) as W2.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HA2) HA2) as Hw2.
  pose proof (ty_var _ _ _ _ Hw2 (look_there _ _ _ _ _ _ (look_here _ _ _))) as T1.
  pose proof (ty_var _ _ _ _ Hw2 (look_here _ _ _)) as T0.
  pose proof (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ E HA) HA2) as E2.
  pose proof (isty_wk _ _ _ _ _ (isty_wk _ _ _ _ _ HA0 HA) HA2) as HA3.
  assert (HI : isty (evar (wk A') kA :: evar A' kA :: G) (tid kA (wk (wk A')) (tvar 1) (tvar 0)) (kT (lvl kA)))
    by (apply decode, ty_idform; [apply isty_code, (isty_wk _ _ _ _ _ HA2 HA2) | exact T1 | exact T0]).
  apply (wsub_ext _ _ _ _ _ _ W2 HI). rewrite subst_ups2_id.
  apply tyeq_id; [exact E2 | apply eq_refl', T1 | apply eq_refl', T0 | exact HI |].
  apply decode, ty_idform; [apply isty_code, HA3 | exact (ty_conv _ _ _ _ _ T1 E2) | exact (ty_conv _ _ _ _ _ T0 E2)].
Qed.
