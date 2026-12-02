(** * Metatheory of the target: the substitution lemma.

    Typing is stable under well-typed simultaneous substitutions. Renaming,
    and in particular weakening by interleaved variables, is the special
    case of a substitution by variables. This is the only metatheorem of
    the target that the translation needs. *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import TSyntax TTyping.

Scheme twf_mut := Induction for twf Sort Prop
  with tty_mut := Induction for tty Sort Prop
  with teq_mut := Induction for teq Sort Prop
  with tsub_mut := Induction for tsub Sort Prop.

(** [sg] is a well-typed substitution from [G] to [D]. *)
Definition sbs (sg : nat -> ttm) (G D : list ttm) : Prop :=
  forall n A, tnth D n = Some A -> tty G (sg n) (tsubst sg A).

Lemma sbs_up sg G D A s :
  twf G -> sbs sg G D -> tty G (tsubst sg A) (tSort s) -> sbs (ups sg) (tsubst sg A :: G) (A :: D).
Proof.
  intros HG H HA [|n] B E; cbn in E.
  - injection E as <-. rewrite tsubst_twk. apply T_var; [econstructor; eauto | reflexivity].
  - destruct (tnth D n) as [B'|] eqn:E'; cbn in E; [|discriminate].
    injection E as <-. rewrite tsubst_twk. cbn. eapply T_wk; [apply H; exact E'| exact HA].
Qed.

Lemma sbs_tail sg G B D : sbs sg G (B :: D) -> sbs (fun n => sg (S n)) G D.
Proof.
  intros H n A E. specialize (H (S n) (twk A)). cbn in H. rewrite E in H. cbn in H.
  specialize (H eq_refl). unfold twk in H. rewrite tsubst_tren in H. exact H.
Qed.

(** Substitution commutes with the syntactic operations used in the rules. *)

Lemma tsubst_sinl sg P : tsubst (ups sg) (tsubst sinl P) = tsubst sinl (tsubst (ups sg) P).
Proof.
  rewrite !tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity|].
  unfold twk. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros; reflexivity.
Qed.

Lemma tsubst_sinr sg P : tsubst (ups sg) (tsubst sinr P) = tsubst sinr (tsubst (ups sg) P).
Proof.
  rewrite !tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity|].
  unfold twk. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros; reflexivity.
Qed.

Lemma tsubst_Jctx sg A a :
  tsubst (ups sg) (tId (twk A) (twk a) (tV 0)) = tId (twk (tsubst sg A)) (twk (tsubst sg a)) (tV 0).
Proof. cbn. rewrite !tsubst_twk. reflexivity. Qed.

Lemma tsubst_twk_lam sg f : tsubst sg (tLam (tApp (twk f) (tV 0))) = tLam (tApp (twk (tsubst sg f)) (tV 0)).
Proof. cbn. rewrite tsubst_twk. reflexivity. Qed.

Ltac sub_rw :=
  repeat first [ rewrite tsubst_tinst | rewrite tsubst_tinst2 | rewrite tsubst_twk
               | rewrite tsubst_sinl | rewrite tsubst_sinr ].

Combined Scheme tmut from twf_mut, tty_mut, teq_mut, tsub_mut.

Lemma tsubst_twk' sg t : tsubst sg (twk t) = tsubst (fun n => sg (S n)) t.
Proof. unfold twk. apply tsubst_tren. Qed.

(** Find the induction hypothesis for a premise by its subject term. *)
Ltac ih :=
  match goal with
  | |- tty _ (tsubst _ ?t) _ =>
      match goal with IH : forall G sg, twf G -> sbs sg G _ -> tty G (tsubst sg t) _ |- _ => eapply IH end
  | |- teq _ (tsubst _ ?t) _ _ =>
      match goal with IH : forall G sg, twf G -> sbs sg G _ -> teq G (tsubst sg t) _ _ |- _ =>
        eapply IH end
  | |- tsub _ (tsubst _ ?t) _ =>
      match goal with IH : forall G sg, twf G -> sbs sg G _ -> tsub G (tsubst sg t) _ |- _ => eapply IH end
  end.

(** Typing of a type, from its induction hypothesis. *)
Ltac tyA A :=
  match goal with
  | IH : forall G sg, twf G -> sbs sg G _ -> tty G (tsubst sg A) (tsubst sg (tSort ?s)),
    HG : twf ?G0, Hs : sbs ?sg ?G0 _ |- _ => exact (IH G0 sg HG Hs)
  end.

Lemma tsubst_tinst2_refl sg t a :
  tsubst sg (tinst2 t a tRefl) = tinst2 (tsubst (ups (ups sg)) t) (tsubst sg a) tRefl.
Proof. apply tsubst_tinst2. Qed.

Ltac ihr := first [ ih | rewrite <- tsubst_tinst; ih | rewrite <- tsubst_tinst2_refl; ih
                  | rewrite <- tsubst_tinst2; ih ].

Ltac tyT := first [ ih | simpl; eapply T_sum; ih | simpl; eapply T_id; ih ].

Ltac side :=
  match goal with
  | |- twf (_ :: _) => eapply twf_cons; [assumption | tyT; repeat side]
  | |- sbs (ups ?sg) (_ :: ?G) (?A :: ?D) =>
      eapply (sbs_up sg G D A); [assumption | assumption | tyT; repeat side]
  | |- twf _ => assumption
  | |- sbs _ _ _ => assumption
  end.

Ltac go := first [ assumption | ihr; repeat side | side ].
Ltac go2 := try go; try go; try go.

Lemma sbs_J sg G D A a s :
  twf G -> sbs sg G D -> tty G (tsubst sg A) (tSort (TU s)) -> tty G (tsubst sg a) (tsubst sg A) ->
  twf (tsubst (ups sg) (tId (twk A) (twk a) (tV 0)) :: tsubst sg A :: G) /\
  sbs (ups (ups sg)) (tsubst (ups sg) (tId (twk A) (twk a) (tV 0)) :: tsubst sg A :: G)
      (tId (twk A) (twk a) (tV 0) :: A :: D).
Proof.
  intros HG Hs HA Ha.
  assert (HG1 : twf (tsubst sg A :: G)) by (eapply twf_cons; eauto).
  assert (Hs1 : sbs (ups sg) (tsubst sg A :: G) (A :: D)) by (eapply sbs_up; eauto).
  assert (HI : tty (tsubst sg A :: G) (tsubst (ups sg) (tId (twk A) (twk a) (tV 0))) (tSort (TU s))).
  { rewrite tsubst_Jctx. eapply T_id.
    - change (tSort (TU s)) with (twk (tSort (TU s))). eapply T_wk; eauto.
    - eapply T_wk; eauto.
    - apply T_var; [exact HG1 | reflexivity]. }
  split.
  - eapply twf_cons; eauto.
  - change (tSort (TU s)) with (tsubst (ups sg) (tSort (TU s))) in HI. eapply sbs_up; eauto.
Qed.

Ltac jside :=
  match goal with
  | HA : forall G sg, twf G -> sbs sg G ?D -> tty G (tsubst sg ?A) (tsubst sg (tSort (TU ?i))),
    Ha : forall G sg, twf G -> sbs sg G ?D -> tty G (tsubst sg ?a) (tsubst sg ?A),
    HG : twf ?G0, Hs : sbs ?sg ?G0 ?D
    |- context [tId (twk ?A) (twk ?a) (tV 0)] =>
      let H := fresh in
      pose proof (sbs_J sg G0 D A a i HG Hs (HA G0 sg HG Hs) (Ha G0 sg HG Hs)) as H;
      first [ exact (proj1 H) | exact (proj2 H) ]
  end.

Ltac wk_case :=
  rewrite !tsubst_twk';
  match goal with IH : forall G sg, twf G -> sbs sg G ?D -> _, HG : twf ?G0, Hs : sbs ?sg ?G0 (_ :: ?D) |- _ =>
    eapply (IH G0 _ HG (sbs_tail _ _ _ _ Hs)) end.

Ltac jcase C :=
  match goal with
  | IHP : forall G sg, twf G -> sbs sg G (tId (twk ?A) (twk ?a) (tV 0) :: ?A :: ?D) -> _,
    Hs : sbs ?sg ?G0 ?D |- _ =>
      eapply C with (A := tsubst sg A) (a := tsubst sg a)
  end.

Ltac sumcase C :=
  match goal with
  | IHP : forall G sg, twf G -> sbs sg G (tSum ?A ?B :: ?D) -> _, Hs : sbs ?sg ?G0 ?D |- _ =>
      eapply C with (A := tsubst sg A) (B := tsubst sg B)
  end.

Ltac jprem := rewrite <- tsubst_Jctx; ih; jside.

Ltac sinl_go := try (rewrite <- ?tsubst_sinl, <- ?tsubst_sinr, <- ?tsubst_twk; go); try go; try go.

Theorem subst_lemma :
  (forall D, twf D -> True) /\
  (forall D t A, tty D t A -> forall G sg, twf G -> sbs sg G D -> tty G (tsubst sg t) (tsubst sg A)) /\
  (forall D t u A, teq D t u A -> forall G sg, twf G -> sbs sg G D ->
     teq G (tsubst sg t) (tsubst sg u) (tsubst sg A)) /\
  (forall D A B, tsub D A B -> forall G sg, twf G -> sbs sg G D -> tsub G (tsubst sg A) (tsubst sg B)).
Proof.
  apply tmut; intros; try exact I; cbn; sub_rw.
  (* tty *)
  - match goal with Hs : sbs _ _ _ |- _ => now apply Hs end.            (* T_var *)
  - eapply T_conv; go2.
  - eapply T_sub; go2.
  - wk_case.
  - eapply T_subst; go2.
  - eapply T_sortU; go2.
  - eapply T_sortS; go2.
  - eapply T_pi; go2.
  - eapply T_lam; go2.
  - eapply T_app; go2.
  - eapply T_sig; go2.
  - eapply T_pair; go2.
  - eapply T_sigS; go2.
  - eapply T_pairS; go2.
  - eapply T_fst; go2.
  - eapply T_snd; go2.
  - eapply T_unit; go2.
  - eapply T_tt; go2.
  - eapply T_sum; go2.
  - eapply T_inl; go2.
  - eapply T_inr; go2.
  - sumcase T_case; sinl_go.
  - eapply T_id; go2.
  - eapply T_refl; go2.
  - jcase T_J; [go | go | jprem | go2 | go2].
  - eapply T_top; go2.
  - eapply T_ttS; go2.
  - eapply T_bot; go2.
  - eapply T_botE; go2.
  - eapply T_sq; go2.
  - eapply T_sqI; go2.
  - eapply T_sqE; sinl_go.
  (* teq *)
  - eapply E_refl; go2.
  - eapply E_sym; go2.
  - eapply E_trans; go2.
  - eapply E_conv; go2.
  - eapply E_sub; go2.
  - wk_case.
  - eapply E_subst; go2.
  - eapply E_func; go2.
  - eapply E_beta; go2.
  - eapply E_eta; go2.
  - eapply E_fst; go2.
  - eapply E_snd; go2.
  - eapply E_sig_eta; go2.
  - eapply E_unit_eta; go2.
  - sumcase E_case_inl; sinl_go.
  - sumcase E_case_inr; sinl_go.
  - jcase E_J_beta; [go | go | jprem | go2].
  - eapply E_irr; go2.
  - eapply C_pi; go2.
  - eapply C_lam; go2.
  - eapply C_app; go2.
  - eapply C_sig; go2.
  - eapply C_pair; go2.
  - eapply C_sigS; go2.
  - eapply C_fst; go2.
  - eapply C_snd; go2.
  - eapply C_sum; go2.
  - eapply C_inl; go2.
  - eapply C_inr; go2.
  - sumcase C_case; sinl_go.
  - eapply C_id; go2.
  - jcase C_J; [go | go | jprem | go2 | go2].
  - eapply C_botE; go2.
  - eapply C_sq; go2.
  (* tsub *)
  - eapply S_conv; go2.
  - eapply S_univ; go2.
  - eapply S_trans; go2.
  - eapply S_pi; go2.
  - eapply S_sig; go2.
Qed.
