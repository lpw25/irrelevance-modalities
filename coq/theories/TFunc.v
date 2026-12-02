(** * Metatheory of the target: functionality of substitution.

    Pointwise judgmentally equal well-typed substitutions send a typed term
    to judgmentally equal terms. *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta.

Definition seqs (sg sg' : nat -> ttm) (G D : list ttm) : Prop :=
  forall n A, tnth D n = Some A -> teq G (sg n) (sg' n) (tsubst sg A).

Lemma subst_ty G D sg t A : twf G -> sbs sg G D -> tty D t A -> tty G (tsubst sg t) (tsubst sg A).
Proof. intros HG Hs H. exact (proj1 (proj2 subst_lemma) _ _ _ H G sg HG Hs). Qed.

Lemma subst_eq G D sg t u A : twf G -> sbs sg G D -> teq D t u A -> teq G (tsubst sg t) (tsubst sg u) (tsubst sg A).
Proof. intros HG Hs H. exact (proj1 (proj2 (proj2 subst_lemma)) _ _ _ _ H G sg HG Hs). Qed.

Lemma subst_sub G D sg A B : twf G -> sbs sg G D -> tsub D A B -> tsub G (tsubst sg A) (tsubst sg B).
Proof. intros HG Hs H. exact (proj2 (proj2 (proj2 subst_lemma)) _ _ _ H G sg HG Hs). Qed.

Lemma sbs_up_conv sg sg' G D A s :
  twf G -> sbs sg' G D -> tty G (tsubst sg A) (tSort s) -> teq G (tsubst sg A) (tsubst sg' A) (tSort s) ->
  sbs (ups sg') (tsubst sg A :: G) (A :: D).
Proof.
  intros HG Hs HA HAA [|n] B E; cbn in E.
  - injection E as <-. rewrite tsubst_twk. eapply (T_conv _ _ _ _ s); [apply T_var; [eapply twf_cons; eauto | reflexivity] |].
    change (tSort s) with (twk (tSort s)). eapply E_wk; [exact HAA | exact HA].
  - destruct (tnth D n) as [B'|] eqn:E'; cbn in E; [|discriminate].
    injection E as <-. rewrite tsubst_twk. cbn. eapply T_wk; [apply Hs; exact E' | exact HA].
Qed.

Lemma seqs_up sg sg' G D A s :
  twf G -> seqs sg sg' G D -> tty G (tsubst sg A) (tSort s) ->
  seqs (ups sg) (ups sg') (tsubst sg A :: G) (A :: D).
Proof.
  intros HG Hq HA [|n] B E; cbn in E.
  - injection E as <-. rewrite tsubst_twk. apply E_refl, T_var; [eapply twf_cons; eauto | reflexivity].
  - destruct (tnth D n) as [B'|] eqn:E'; cbn in E; [|discriminate].
    injection E as <-. rewrite tsubst_twk. cbn. eapply E_wk; [apply Hq; exact E' | exact HA].
Qed.

Lemma seqs_tail sg sg' G B D : seqs sg sg' G (B :: D) -> seqs (fun n => sg (S n)) (fun n => sg' (S n)) G D.
Proof.
  intros H n A E. specialize (H (S n) (twk A)). cbn in H. rewrite E in H. cbn in H.
  specialize (H eq_refl). unfold twk in H. rewrite tsubst_tren in H. exact H.
Qed.

Lemma tsubst_tinst' sg t a : tsubst sg (tinst t a) = tsubst (scons (tsubst sg a) sg) t.
Proof. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sbs_scons sg G A D a : twf G -> sbs sg G D -> tty G a (tsubst sg A) -> sbs (scons a sg) G (A :: D).
Proof.
  intros HG Hs Ha [|n] B E; cbn in E.
  - injection E as <-. unfold twk. rewrite tsubst_tren. exact Ha.
  - destruct (tnth D n) as [B'|] eqn:E'; cbn in E; [|discriminate]. injection E as <-.
    unfold twk. rewrite tsubst_tren. apply Hs, E'.
Qed.

Lemma seqs_scons sg sg' G A D a a' : seqs sg sg' G D -> teq G a a' (tsubst sg A) -> seqs (scons a sg) (scons a' sg') G (A :: D).
Proof.
  intros Hq Ha [|n] B E; cbn in E.
  - injection E as <-. unfold twk. rewrite tsubst_tren. exact Ha.
  - destruct (tnth D n) as [B'|] eqn:E'; cbn in E; [|discriminate]. injection E as <-.
    unfold twk. rewrite tsubst_tren. apply Hq, E'.
Qed.

Definition Pf (D : list ttm) (t A : ttm) : Prop :=
  forall G sg sg', twf G -> sbs sg G D -> sbs sg' G D -> seqs sg sg' G D -> teq G (tsubst sg t) (tsubst sg' t) (tsubst sg A).

Lemma up_all' sg sg' G D A s :
  twf G -> sbs sg G D -> sbs sg' G D -> seqs sg sg' G D -> tty G (tsubst sg A) (tSort s) ->
  teq G (tsubst sg A) (tsubst sg' A) (tSort s) ->
  twf (tsubst sg A :: G) /\ sbs (ups sg) (tsubst sg A :: G) (A :: D) /\ sbs (ups sg') (tsubst sg A :: G) (A :: D) /\
  seqs (ups sg) (ups sg') (tsubst sg A :: G) (A :: D).
Proof.
  intros HG Hs Hs' Hq HA' HAA.
  split; [eapply twf_cons; eauto | split; [eapply sbs_up; eauto | split; [eapply sbs_up_conv; eauto | eapply seqs_up; eauto]]].
Qed.

(** Binders: the two substitutions lifted under a binder whose type is translated by [sg]. *)
Lemma up_all sg sg' G D A s :
  twf G -> sbs sg G D -> sbs sg' G D -> seqs sg sg' G D -> tty D A (tSort s) -> Pf D A (tSort s) ->
  twf (tsubst sg A :: G) /\ sbs (ups sg) (tsubst sg A :: G) (A :: D) /\ sbs (ups sg') (tsubst sg A :: G) (A :: D) /\
  seqs (ups sg) (ups sg') (tsubst sg A :: G) (A :: D).
Proof.
  intros HG Hs Hs' Hq HA IHA. pose proof (subst_ty _ _ _ _ _ HG Hs HA) as HA'. cbn in HA'.
  pose proof (IHA G sg sg' HG Hs Hs' Hq) as HAA. cbn in HAA.
  split; [eapply twf_cons; eauto | split; [eapply sbs_up; eauto | split; [eapply sbs_up_conv; eauto | eapply seqs_up; eauto]]].
Qed.

Ltac fin := intros G' sg sg' HG Hs Hs' Hq; cbn [tsubst].

Theorem func_lemma :
  (forall D, twf D -> True) /\ (forall D t A, tty D t A -> Pf D t A) /\ (forall D t u A, teq D t u A -> True) /\
  (forall D A B, tsub D A B -> True).
Proof.
  apply tmut; try (intros; exact I).
  (* T_var *)
  - intros D n A _ _ E. fin. apply Hq, E.
  (* T_conv *)
  - intros D t A B s Ht IHt HAB _. fin. eapply E_conv; [exact (IHt G' sg sg' HG Hs Hs' Hq) | exact (subst_eq _ _ _ _ _ _ HG Hs HAB)].
  (* T_sub *)
  - intros D t A B Ht IHt HAB _. fin. eapply E_sub; [exact (IHt G' sg sg' HG Hs Hs' Hq) | exact (subst_sub _ _ _ _ _ HG Hs HAB)].
  (* T_wk *)
  - intros D t A B s Ht IHt HB _. fin. rewrite !tsubst_twk'.
    exact (IHt G' _ _ HG (sbs_tail _ _ _ _ Hs) (sbs_tail _ _ _ _ Hs') (seqs_tail _ _ _ _ _ Hq)).
  (* T_subst *)
  - intros D A t B a s HA IHA Ht IHt Ha IHa. fin. rewrite !tsubst_tinst'.
    apply IHt; [exact HG | | |].
    + apply sbs_scons; [exact HG | exact Hs | exact (subst_ty _ _ _ _ _ HG Hs Ha)].
    + apply sbs_scons; [exact HG | exact Hs' | exact (subst_ty _ _ _ _ _ HG Hs' Ha)].
    + apply seqs_scons; [exact Hq | exact (IHa G' sg sg' HG Hs Hs' Hq)].
  (* T_sortU *)
  - intros D i _ _. fin. apply E_refl, T_sortU, HG.
  (* T_sortS *)
  - intros D _ _. fin. apply E_refl, T_sortS, HG.
  (* T_pi *)
  - intros D A B s1 s2 HA IHA HB IHB. fin.
    destruct (up_all sg sg' G' D A s1 HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    apply C_pi; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHB _ _ _ H1 H2 H3 H4)].
  (* T_lam *)
  - intros D A b B s HA IHA Hb IHb. fin.
    destruct (up_all sg sg' G' D A s HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    eapply C_lam; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (IHb _ _ _ H1 H2 H3 H4)].
  (* T_app *)
  - intros D f a A B Hf IHf Ha IHa. fin. rewrite tsubst_tinst.
    eapply C_app; [exact (IHf G' sg sg' HG Hs Hs' Hq) | exact (IHa G' sg sg' HG Hs Hs' Hq)].
  (* T_sig *)
  - intros D A B i s HA IHA HB IHB. fin.
    destruct (up_all sg sg' G' D A (TU i) HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    apply C_sig; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHB _ _ _ H1 H2 H3 H4)].
  (* T_pair *)
  - intros D A B a b i s HA IHA HB IHB Ha IHa Hb IHb. fin.
    destruct (up_all sg sg' G' D A (TU i) HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    eapply C_pair; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (subst_ty _ _ _ _ _ H1 H2 HB) |
                    exact (IHa G' sg sg' HG Hs Hs' Hq) | rewrite <- tsubst_tinst; exact (IHb G' sg sg' HG Hs Hs' Hq)].
  (* T_sigS *)
  - intros D A B HA IHA HB IHB. fin.
    destruct (up_all sg sg' G' D A TS HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    apply C_sigS; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHB _ _ _ H1 H2 H3 H4)].
  (* T_pairS *)
  - intros D A B a b HA IHA HB IHB Ha IHa Hb IHb. fin.
    destruct (up_all sg sg' G' D A TS HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    assert (HP : tty D (tPair a b) (tSig A B)) by (eapply T_pairS; eauto).
    assert (HS : teq G' (tsubst sg (tSig A B)) (tsubst sg' (tSig A B)) (tSort TS)).
    { cbn [tsubst]. apply C_sigS; [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHB _ _ _ H1 H2 H3 H4)]. }
    apply E_irr; [exact (subst_ty _ _ _ _ _ HG Hs (T_sigS _ _ _ HA HB)) | exact (subst_ty _ _ _ _ _ HG Hs HP) |].
    eapply T_conv; [exact (subst_ty _ _ _ _ _ HG Hs' HP) | apply E_sym, HS].
  (* T_fst *)
  - intros D p A B Hp IHp. fin. eapply C_fst. exact (IHp G' sg sg' HG Hs Hs' Hq).
  (* T_snd *)
  - intros D p A B Hp IHp. fin. rewrite tsubst_tinst. eapply C_snd. exact (IHp G' sg sg' HG Hs Hs' Hq).
  (* T_unit *)
  - intros D _ _. fin. apply E_refl, T_unit, HG.
  (* T_tt *)
  - intros D _ _. fin. apply E_refl, T_tt, HG.
  (* T_sum *)
  - intros D A B i HA IHA HB IHB. fin. apply C_sum; [exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHB G' sg sg' HG Hs Hs' Hq)].
  (* T_inl *)
  - intros D a A B i Ha IHa HB IHB. fin. eapply C_inl; [exact (IHa G' sg sg' HG Hs Hs' Hq) | exact (subst_ty _ _ _ _ _ HG Hs HB)].
  (* T_inr *)
  - intros D a A B i Ha IHa HA IHA. fin. eapply C_inr; [exact (IHa G' sg sg' HG Hs Hs' Hq) | exact (subst_ty _ _ _ _ _ HG Hs HA)].
  (* T_case *)
  - intros D A B P l r x s i HA IHA HB IHB HP IHP Hl IHl Hr IHr Hx IHx. fin. rewrite tsubst_tinst.
    assert (HS : tty D (tSum A B) (tSort (TU i))) by (apply T_sum; auto).
    assert (IHS : Pf D (tSum A B) (tSort (TU i))).
    { intros G1 s1 s1' HG1 Hs1 Hs1' Hq1. cbn. apply C_sum; [apply IHA | apply IHB]; auto. }
    destruct (up_all sg sg' G' D (tSum A B) (TU i) HG Hs Hs' Hq HS IHS) as (H1 & H2 & H3 & H4).
    destruct (up_all sg sg' G' D A (TU i) HG Hs Hs' Hq HA IHA) as (H1a & H2a & H3a & H4a).
    destruct (up_all sg sg' G' D B (TU i) HG Hs Hs' Hq HB IHB) as (H1b & H2b & H3b & H4b).
    eapply C_case with (A := tsubst sg A) (B := tsubst sg B);
      [exact (subst_ty _ _ _ _ _ HG Hs HA) | exact (subst_ty _ _ _ _ _ HG Hs HB) | exact (IHP _ _ _ H1 H2 H3 H4) | | |
       exact (IHx G' sg sg' HG Hs Hs' Hq)].
    + rewrite <- tsubst_sinl. exact (IHl _ _ _ H1a H2a H3a H4a).
    + rewrite <- tsubst_sinr. exact (IHr _ _ _ H1b H2b H3b H4b).
  (* T_id *)
  - intros D A a b i HA IHA Ha IHa Hb IHb. fin.
    apply C_id; [exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (IHa G' sg sg' HG Hs Hs' Hq) | exact (IHb G' sg sg' HG Hs Hs' Hq)].
  (* T_refl *)
  - intros D a A Ha IHa. fin. apply E_refl, T_refl. exact (subst_ty _ _ _ _ _ HG Hs Ha).
  (* T_J *)
  - intros D A a b P d e s i HA IHA Ha IHa HP IHP Hd IHd He IHe. fin. rewrite tsubst_tinst2.
    destruct (up_all sg sg' G' D A (TU i) HG Hs Hs' Hq HA IHA) as (H1 & H2 & H3 & H4).
    pose proof (subst_ty _ _ _ _ _ HG Hs HA) as HA'. pose proof (subst_ty _ _ _ _ _ HG Hs Ha) as Ha'.
    pose proof (IHA G' sg sg' HG Hs Hs' Hq) as HAA. pose proof (IHa G' sg sg' HG Hs Hs' Hq) as Haa. cbn in HA', HAA.
    assert (HX : tty (tsubst sg A :: G') (tsubst (ups sg) (tId (twk A) (twk a) (tV 0))) (tSort (TU i))).
    { rewrite tsubst_Jctx. eapply T_id; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply T_wk; eauto | eapply T_wk; eauto |
        apply T_var; [exact H1 | reflexivity]]. }
    assert (HXX : teq (tsubst sg A :: G') (tsubst (ups sg) (tId (twk A) (twk a) (tV 0))) (tsubst (ups sg') (tId (twk A) (twk a) (tV 0))) (tSort (TU i))).
    { rewrite !tsubst_Jctx. apply C_id; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply E_wk; eauto | eapply E_wk; eauto |
        apply E_refl, T_var; [exact H1 | reflexivity]]. }
    destruct (up_all' (ups sg) (ups sg') _ (A :: D) (tId (twk A) (twk a) (tV 0)) (TU i) H1 H2 H3 H4 HX HXX) as (J1 & J2 & J3 & J4).
    rewrite tsubst_Jctx in J1, J2, J3, J4.
    eapply C_J with (A := tsubst sg A) (a := tsubst sg a); [exact HA' | exact Ha' | | | exact (IHe G' sg sg' HG Hs Hs' Hq)].
    + rewrite <- tsubst_Jctx. rewrite <- tsubst_Jctx in J1, J2, J3, J4. exact (IHP _ _ _ J1 J2 J3 J4).
    + rewrite <- tsubst_tinst2_refl. exact (IHd G' sg sg' HG Hs Hs' Hq).
  (* T_top *)
  - intros D _ _. fin. apply E_refl, T_top, HG.
  (* T_ttS *)
  - intros D _ _. fin. apply E_refl, T_ttS, HG.
  (* T_bot *)
  - intros D _ _. fin. apply E_refl, T_bot, HG.
  (* T_botE *)
  - intros D A e s HA IHA He IHe. fin. eapply C_botE; [exact (IHA G' sg sg' HG Hs Hs' Hq) | exact (subst_ty _ _ _ _ _ HG Hs He) |
      exact (subst_ty _ _ _ _ _ HG Hs' He)].
  (* T_sq *)
  - intros D A i HA IHA. fin. eapply C_sq. exact (IHA G' sg sg' HG Hs Hs' Hq).
  (* T_sqI *)
  - intros D a A i Ha IHa HA IHA. fin. pose proof (IHA G' sg sg' HG Hs Hs' Hq) as HAA. cbn in HAA.
    apply E_irr; [eapply T_sq; exact (subst_ty _ _ _ _ _ HG Hs HA) | eapply T_sqI; [exact (subst_ty _ _ _ _ _ HG Hs Ha) | exact (subst_ty _ _ _ _ _ HG Hs HA)] |].
    eapply T_conv; [eapply T_sqI; [exact (subst_ty _ _ _ _ _ HG Hs' Ha) | exact (subst_ty _ _ _ _ _ HG Hs' HA)] |].
    apply E_sym. eapply C_sq. exact HAA.
  (* T_sqE *)
  - intros D P A f x i HA IHA HP IHP Hf IHf Hx IHx. fin. pose proof (IHP G' sg sg' HG Hs Hs' Hq) as HPP. cbn in HPP.
    assert (HcT : tty D (tSqE P f x) P) by (eapply T_sqE; eauto).
    pose proof (subst_ty _ _ _ _ _ HG Hs HcT) as Hl. pose proof (subst_ty _ _ _ _ _ HG Hs' HcT) as Hr. cbn in Hl, Hr.
    apply E_irr; [exact (subst_ty _ _ _ _ _ HG Hs HP) | exact Hl | eapply T_conv; [exact Hr | apply E_sym, HPP]].
Qed.

Lemma func_ty G D sg sg' t A : twf G -> sbs sg G D -> sbs sg' G D -> seqs sg sg' G D -> tty D t A ->
  teq G (tsubst sg t) (tsubst sg' t) (tsubst sg A).
Proof. intros HG Hs Hs' Hq H. exact (proj1 (proj2 func_lemma) _ _ _ H G sg sg' HG Hs Hs' Hq). Qed.
