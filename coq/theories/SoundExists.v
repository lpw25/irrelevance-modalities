(** * Soundness: [∃] as an indexed join.

    [∃(i : A). B] is the dual of [∀]: in the erased and contracted layers
    it is [B] at the error point of [A] (the formation premise makes this
    the code of [B] at every point), [pack a t] is [t], and [unpack] is its
    body at the error point of [A], with the scrutinee for [x] (the
    premise on the body makes this its value at every point). The validity
    of an element is the truncation of: a valid point of [A] at which the
    element satisfies [B]'s predicate. [unpack] eliminates the truncation
    into the validity of its result, a strict proposition. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundCong SoundCongPi SoundSubst SoundCongMisc SoundFall SoundJ SoundCongFall.

#[local] Hint Extern 1 (twf _) => tw : core.

Definition bctx (G : ctx) (A B : tm) (kA k : kind) : ctx :=
  erestr Pc :: elock Msharp :: evar (Syntax.wk B) k :: evar (Syntax.wk A) kA :: evar A kA :: G.

(** ** The validity predicate of [∃] *)

Section ExistsBody.
  Context (Γ : list ttm) (kA k : kind) (EcA CA F EB CB : ttm)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA))
    (HB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB))
    (Hc : teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k))
    (Δ : list ttm) (d : nat) (HD : twf Δ) (Hd : rok (plus d) Γ Δ).

  Local Notation Γ5 := (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0) :: Elc kA (tren (plus (S d)) EcA) (tV 0)
                        :: Ele kA (tren (plus d) EcA) :: Δ).

  Lemma eb_last X Y :
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    tty Γ5 (Elv k (tren (rC (S (S (S d)))) CB) X Y) (tSort TS).
  Proof.
    intros HX HY. pose proof (fb_G5 Γ kA EcA CA HA HCA Δ d HD Hd) as G5.
    specialize (HX G5). specialize (HY G5).
    pose proof (fb_rC Γ kA EcA CA Δ d Hd) as HrC. pose proof (fb_c5 Γ kA k EcA CA F EB HA HCA Hc Δ d HD Hd) as Hc5.
    apply (ty_Elv _ _ (tren (rC (S (S (S d)))) EB)); [exact G5 | | | |].
    - eapply ty_ren'; [exact G5 | exact HrC | exact HB | apply codeTy_ren].
    - eapply ty_ren'; [exact G5 | exact HrC | exact HCB | apply PredTy_ren].
    - eapply T_conv; [exact HX | apply (eq_Ele _ _ _ _ G5), E_sym, Hc5].
    - eapply T_conv; [exact HY | apply eq_Elc; [exact G5 | apply E_sym, Hc5 | apply E_refl, HX]].
  Qed.

  Lemma eb_sig X Y :
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    tty Δ (tSig (Ele kA (tren (plus d) EcA)) (tSig (Elc kA (tren (plus (S d)) EcA) (tV 0))
            (tSig (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB) X Y))))
        (tSort (TU (lvl kA))).
  Proof.
    intros HX HY.
    pose proof (TTyping.T_sigS _ _ _ (fb_v4 Γ kA EcA CA HA HCA Δ d HD Hd) (eb_last X Y HX HY)) as H3.
    pose proof (TLemmas.T_sigS _ _ _ _ _ (fb_c3 Γ kA EcA HA Δ d HD Hd) H3 (le_n _)) as H2.
    exact (T_sigU _ _ _ _ _ _ (ty_Ele _ _ _ HD (fb_A0 Γ kA EcA HA Δ d HD Hd)) H2 (le_n _) (le_n _)).
  Qed.

  Lemma eb_body X Y :
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    tty Δ (tSq (tSig (Ele kA (tren (plus d) EcA)) (tSig (Elc kA (tren (plus (S d)) EcA) (tV 0))
            (tSig (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB) X Y)))))
        (tSort TS).
  Proof. intros HX HY. eapply T_sq. exact (eb_sig X Y HX HY). Qed.

  Lemma eb_body_eq EcA' CA' CB' X Y :
    teq Γ EcA EcA' (codeTy kA) -> teq Γ CA CA' (PredTy kA EcA) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy k EB) ->
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    teq Δ (tSq (tSig (Ele kA (tren (plus d) EcA)) (tSig (Elc kA (tren (plus (S d)) EcA) (tV 0))
            (tSig (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB) X Y)))))
          (tSq (tSig (Ele kA (tren (plus d) EcA')) (tSig (Elc kA (tren (plus (S d)) EcA') (tV 0))
            (tSig (Elv kA (tren (plus (S (S d))) CA') (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB') X Y)))))
          (tSort TS).
  Proof.
    intros QA QCA QCB HX HY. pose proof (fb_G5 Γ kA EcA CA HA HCA Δ d HD Hd) as G5.
    pose proof (fb_G3 Γ kA EcA HA Δ d HD Hd) as G3. pose proof (fb_G4 Γ kA EcA HA Δ d HD Hd) as G4.
    pose proof (fb_rC Γ kA EcA CA Δ d Hd) as HrC. pose proof (fb_c5 Γ kA k EcA CA F EB HA HCA Hc Δ d HD Hd) as Hc5.
    assert (Hr3 : rok (plus (S d)) Γ (Ele kA (tren (plus d) EcA) :: Δ)) by exact (rok_comp _ _ _ _ _ Hd (rok_wk _ _)).
    assert (Hr4 : rok (plus (S (S d))) Γ (Elc kA (tren (plus (S d)) EcA) (tV 0) :: Ele kA (tren (plus d) EcA) :: Δ))
      by exact (rok_comp _ _ _ _ _ Hr3 (rok_wk _ _)).
    specialize (HX G5). specialize (HY G5).
    apply C_sq with (i := lvl kA).
    replace (TU (lvl kA)) with (TU (max (lvl kA) (slvl (TU (lvl kA))))) by (cbn; f_equal; lia).
    eapply (C_sig _ _ _ _ _ (lvl kA) (TU (lvl kA))); [apply ty_Ele; [exact HD | exact (fb_A0 Γ kA EcA HA Δ d HD Hd)] |
      apply eq_Ele; [exact HD | eapply eq_ren'; [exact HD | exact Hd | exact QA | apply codeTy_ren]] |].
    replace (TU (lvl kA)) with (TU (max (lvl kA) (slvl TS))) by (cbn; f_equal; lia).
    eapply (C_sig _ _ _ _ _ (lvl kA) TS); [exact (fb_c3 Γ kA EcA HA Δ d HD Hd) | |].
    { apply eq_Elc; [exact G3 | eapply eq_ren'; [exact G3 | exact Hr3 | exact QA | apply codeTy_ren] |].
      apply E_refl. eapply T_var'; [exact G3 |]. cbn. unfold twk. rewrite Ele_ren, tren_tren. reflexivity. }
    apply C_sigS; [exact (fb_v4 Γ kA EcA CA HA HCA Δ d HD Hd) | |].
    { eapply (eq_Elv _ _ (tren (plus (S (S d))) EcA)).
      - eapply eq_ren'; [exact G4 | exact Hr4 | exact QCA | apply PredTy_ren].
      - apply E_refl. eapply T_var'; [exact G4 |]. cbn. unfold twk. rewrite !Ele_ren, !tren_tren. reflexivity.
      - apply E_refl. eapply T_var'; [exact G4 |]. cbn. unfold twk. rewrite !Elc_ren, !tren_tren. reflexivity. }
    eapply (eq_Elv _ _ (tren (rC (S (S (S d)))) EB)).
    - eapply eq_ren'; [exact G5 | exact HrC | exact QCB | apply PredTy_ren].
    - apply E_refl. eapply T_conv; [exact HX | apply (eq_Ele _ _ _ _ G5), E_sym, Hc5].
    - apply E_refl. eapply T_conv; [exact HY | apply eq_Elc; [exact G5 | apply E_sym, Hc5 | apply E_refl, HX]].
  Qed.
End ExistsBody.

Section ExistsC.
  Context (Γ : list ttm) (kA : kind) (EcA CA F EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA)).

  Lemma ty_existsC k :
    tty Γ F (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k) ->
    tty Γ (existsC kA k EcA CA CB) (PredTy k F).
  Proof.
    intros HF HB HCB Hc. destruct k as [j|j|]; cbn [existsC PredTy].
    - assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
      assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
      assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
      { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
      assert (HD : twf (tApp (cC (twk F)) (tV 0) :: cE F :: Γ)) by (eapply twf_cons; eauto).
      eapply T_lam; [exact HF1 |]. eapply T_lam; [exact HF2 |].
      exact (eb_body Γ kA (kT j) EcA CA F EB CB HA HCA HB HCB Hc _ 2 HD (rok_plus2 _ _ _) (tV 4) (tV 3)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
      assert (HD : twf (tFst F :: Γ)) by (eapply twf_cons; eauto).
      eapply T_lam; [exact HF1 |].
      exact (eb_body Γ kA (kG j) EcA CA F EB CB HA HCA HB HCB Hc _ 1 HD (rok_wk _ _) tTt (tV 3)
               (fun H5 => T_tt _ H5)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - pose proof (eb_body Γ kA kP EcA CA F EB CB HA HCA HB HCB Hc Γ 0 HG
                    (fun n T E' => ltac:(rewrite tren_plus0; exact E')) tTt tTt
                    (fun H5 => T_tt _ H5) (fun H5 => T_tt _ H5)) as H.
      rewrite !tren_plus0 in H. exact H.
  Qed.

  Lemma eq_existsC k EcA' CA' CB' :
    tty Γ F (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k) ->
    teq Γ EcA EcA' (codeTy kA) -> teq Γ CA CA' (PredTy kA EcA) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy k EB) ->
    teq Γ (existsC kA k EcA CA CB) (existsC kA k EcA' CA' CB') (PredTy k F).
  Proof.
    intros HF HB HCB Hc QA QCA QCB. destruct k as [j|j|]; cbn [existsC PredTy].
    - assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
      assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
      assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
      { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
      assert (HD : twf (tApp (cC (twk F)) (tV 0) :: cE F :: Γ)) by (eapply twf_cons; eauto).
      eapply C_lam; [exact HF1 |]. eapply C_lam; [exact HF2 |].
      exact (eb_body_eq Γ kA (kT j) EcA CA F EB CB HA HCA Hc _ 2 HD (rok_plus2 _ _ _) EcA' CA' CB' (tV 4) (tV 3)
               QA QCA QCB
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
      assert (HD : twf (tFst F :: Γ)) by (eapply twf_cons; eauto).
      eapply C_lam; [exact HF1 |].
      exact (eb_body_eq Γ kA (kG j) EcA CA F EB CB HA HCA Hc _ 1 HD (rok_wk _ _) EcA' CA' CB' tTt (tV 3)
               QA QCA QCB (fun H5 => T_tt _ H5)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - pose proof (eb_body_eq Γ kA kP EcA CA F EB CB HA HCA Hc Γ 0 HG
                    (fun n T E' => ltac:(rewrite tren_plus0; exact E')) EcA' CA' CB' tTt tTt QA QCA QCB
                    (fun H5 => T_tt _ H5) (fun H5 => T_tt _ H5)) as H.
      rewrite !tren_plus0 in H. exact H.
  Qed.
End ExistsC.

(** ** The unfolded validity of an element of [∃] *)

Definition exSig (kA k : kind) (EcA CA CB X Y : ttm) : ttm :=
  tSig (Ele kA EcA) (tSig (Elc kA (twk EcA) (tV 0))
    (tSig (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)))).


Lemma subst_up1 Γ A1 A2 B s s' a : twf Γ -> tty Γ a A1 -> tty Γ (tinst A2 a) (tSort s') ->
  tty (A2 :: A1 :: Γ) B (tSort s) -> tty (tinst A2 a :: Γ) (tsubst (ups (scons a tV)) B) (tSort s).
Proof.
  intros HG Ha HA2 HB. assert (G1 : twf (tinst A2 a :: Γ)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ G1 (sbs_up _ _ _ _ _ HG (sbs_one _ _ _ HG Ha) HA2) HB) as H. exact H.
Qed.

Section ExV.
  Context (Γ : list ttm) (kA k : kind) (EcA CA F EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA)) (HF : tty Γ F (codeTy k))
    (HB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB))
    (Hc : teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k))
    (X Y : ttm) (HX : tty Γ X (Ele k F)) (HY : tty Γ Y (Elc k F X)).

  Local Notation Γ1 := (Ele kA EcA :: Γ).
  Local Notation Γ2 := (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ).
  Local Notation Γ3 := (Elv kA (twk (twk CA)) (tV 1) (tV 0) :: Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ).

  Lemma xv_A1 : tty Γ (Ele kA EcA) (tSort (TU (lvl kA))). Proof. apply ty_Ele; auto. Qed.
  Lemma xv_G1 : twf Γ1. Proof. apply twf_extE; auto. Qed.
  Lemma xv_G2 : twf Γ2. Proof. apply twf_extC; auto. Qed.
  Lemma xv_A2 : tty Γ1 (Elc kA (twk EcA) (tV 0)) (tSort (TU (lvl kA))).
  Proof. apply ty_Elc; [exact xv_G1 | eapply ty_wkcode; [exact HA | exact xv_A1] | apply ty_v0E; auto]. Qed.
  Lemma xv_A3 : tty Γ2 (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (tSort TS).
  Proof.
    apply (ty_Elv _ _ (twk (twk EcA))); [exact xv_G2 | | | |].
    - eapply ty_wkcode; [eapply ty_wkcode; [exact HA | exact xv_A1] | exact xv_A2].
    - eapply T_wk'; [eapply T_wk'; [exact HCA | exact xv_A1 | reflexivity] | exact xv_A2 |].
      unfold twk. rewrite !PredTy_ren. reflexivity.
    - eapply T_var'; [exact xv_G2 | cbn; rn].
    - eapply T_var'; [exact xv_G2 | cbn; rn].
  Qed.
  Lemma xv_G3 : twf Γ3. Proof. eapply twf_cons; [exact xv_G2 | exact xv_A3]. Qed.

  Lemma xv_last : tty Γ3 (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)) (tSort TS).
  Proof.
    assert (Hr : rok (plus 3) Γ Γ3) by rokp.
    assert (Hc3 : teq Γ3 (twk EB) (twk (twk (twk F))) (codeTy k))
      by (eapply E_wk'; [exact Hc | exact xv_A3 | unfold twk; apply codeTy_ren]).
    assert (Hc3' : teq Γ3 (twk EB) (tren (plus 3) F) (codeTy k)).
    { replace (tren (plus 3) F) with (twk (twk (twk F))) by (unfold twk; rewrite !tren_tren; reflexivity). exact Hc3. }
    assert (X3 : tty Γ3 (tren (plus 3) X) (Ele k (tren (plus 3) F))) by (eapply ty_ren'; [exact xv_G3 | exact Hr | exact HX | apply Ele_ren]).
    assert (Y3 : tty Γ3 (tren (plus 3) Y) (Elc k (tren (plus 3) F) (tren (plus 3) X))) by (eapply ty_ren'; [exact xv_G3 | exact Hr | exact HY | apply Elc_ren]).
    apply (ty_Elv _ _ (twk EB)); [exact xv_G3 | | | |].
    - eapply ty_wkcode; [exact HB | exact xv_A3].
    - eapply T_wk'; [exact HCB | exact xv_A3 | unfold twk; apply PredTy_ren].
    - eapply T_conv; [exact X3 | apply (eq_Ele _ _ _ _ xv_G3), E_sym, Hc3'].
    - eapply T_conv; [exact Y3 | apply eq_Elc; [exact xv_G3 | apply E_sym, Hc3' | apply E_refl, X3]].
  Qed.

  Definition xv_in := tSig (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)).
  Definition xv_mid := tSig (Elc kA (twk EcA) (tV 0)) xv_in.

  Lemma xv_in_ty : tty Γ2 xv_in (tSort TS). Proof. exact (TTyping.T_sigS _ _ _ xv_A3 xv_last). Qed.
  Lemma xv_mid_ty : tty Γ1 xv_mid (tSort (TU (lvl kA))). Proof. exact (TLemmas.T_sigS _ _ _ _ _ xv_A2 xv_in_ty (le_n _)). Qed.
  Lemma xv_sig : tty Γ (exSig kA k EcA CA CB X Y) (tSort (TU (lvl kA))).
  Proof. exact (T_sigU _ _ _ _ _ _ xv_A1 xv_mid_ty (le_n _) (le_n _)). Qed.
  Lemma xv_sq : tty Γ (tSq (exSig kA k EcA CA CB X Y)) (tSort TS). Proof. eapply T_sq. exact xv_sig. Qed.

  (** A witness: a valid point of [A] at which [Y] satisfies [B]'s predicate. *)
  Lemma xv_pack ea ca va vt : tty Γ ea (Ele kA EcA) -> tty Γ ca (Elc kA EcA ea) -> tty Γ va (Elv kA CA ea ca) ->
    tty Γ vt (Elv k (tsubst (scons ca (scons ea tV)) CB) X Y) ->
    tty Γ (tSqI (tPair ea (tPair ca (tPair va vt)))) (tSq (exSig kA k EcA CA CB X Y)).
  Proof.
    intros Hea Hca Hva Hvt. eapply T_sqI; [| exact xv_sig].
    eapply T_pair; [exact xv_A1 | exact xv_mid_ty | exact Hea |].
    assert (Hm : tinst xv_mid ea = tSig (Elc kA EcA ea) (tsubst (ups (scons ea tV)) xv_in)).
    { unfold xv_mid, tinst. cbn [tsubst]. f_equal. exact (inst_Elc_wk kA EcA ea). }
    match goal with |- tty _ ?t _ => change (tty Γ t (tinst xv_mid ea)) end. rewrite Hm.
    assert (HAc : tty Γ (Elc kA EcA ea) (tSort (TU (lvl kA)))) by (apply ty_Elc; auto).
    assert (HAc' : tty Γ (tinst (Elc kA (twk EcA) (tV 0)) ea) (tSort (TU (lvl kA)))) by (rewrite inst_Elc_wk; exact HAc).
    pose proof (subst_up1 _ _ _ _ _ _ _ HG Hea HAc' xv_in_ty) as Hin. rewrite inst_Elc_wk in Hin.
    eapply T_pair; [exact HAc | exact Hin | exact Hca |].
    assert (G1 : twf (Elc kA EcA ea :: Γ)) by (eapply twf_cons; eauto).
    assert (Hi : tinst (tsubst (ups (scons ea tV)) xv_in) ca =
                 tSig (Elv kA CA ea ca) (tsubst (ups (scons ca (scons ea tV))) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)))).
    { unfold xv_in, tinst. cbn [tsubst]. rewrite !tsubst_tsubst. f_equal.
      - nrm.
      - apply tsubst_ext. intros [|[|[|n]]]; cbn [ups scons]; try reflexivity; unfold twk; pw_sub. }
    match goal with |- tty _ ?t _ => change (tty Γ t (tinst (tsubst (ups (scons ea tV)) xv_in) ca)) end. rewrite Hi.
    assert (HAv : tty Γ (Elv kA CA ea ca) (tSort TS)) by (apply (ty_Elv _ _ EcA); auto).
    eapply TTyping.T_pairS; [exact HAv | | exact Hva |].
    - assert (Hs : sbs (ups (scons ca (scons ea tV))) (Elv kA CA ea ca :: Γ) (Elv kA (twk (twk CA)) (tV 1) (tV 0) :: Γ2)).
      { replace (Elv kA CA ea ca) with (tsubst (scons ca (scons ea tV)) (Elv kA (twk (twk CA)) (tV 1) (tV 0))) at 1
          by (rewrite Elv_sub; unfold twk; rewrite !tsubst_tren; cbn; rewrite (tsubst_id_ext _ CA) by (intros; reflexivity); reflexivity).
        eapply sbs_up; [exact HG | | ].
        - apply sbs_scons; [exact HG | apply sbs_one; [exact HG | exact Hea] | rewrite <- inst_Elc_wk in Hca; exact Hca].
        - rewrite Elv_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite (tsubst_id_ext _ CA) by (intros; reflexivity). exact HAv. }
      pose proof (subst_ty _ _ _ _ _ (twf_cons _ _ _ HG HAv) Hs xv_last) as H. exact H.
    - unfold tinst. rewrite tsubst_tsubst, Elv_sub. unfold twk. rewrite !tsubst_tren.
      rewrite (tsubst_id_ext _ X) by (intros; reflexivity). rewrite (tsubst_id_ext _ Y) by (intros; reflexivity).
      erewrite tsubst_ext; [exact Hvt |]. intros n. cbn [ups]. unfold twk. rewrite tsubst_tren. apply tsubst_id_ext. intros; reflexivity.
  Qed.

End ExV.

Lemma exSig_ren kA k EcA CA CB X Y r :
  tren r (exSig kA k EcA CA CB X Y) = exSig kA k (tren r EcA) (tren r CA) (tren (upr (upr r)) CB) (tren r X) (tren r Y).
Proof.
  unfold exSig. cbn [tren]. rewrite !Ele_ren, !Elc_ren, !Elv_ren. cbn [tren upr].
  rewrite !sh_wk, sh_p3. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma xs_proj Γ kA k EcA CA CB X Y p : tty Γ p (exSig kA k EcA CA CB X Y) ->
  tty Γ (tFst p) (Ele kA EcA) /\ tty Γ (tFst (tSnd p)) (Elc kA EcA (tFst p)) /\
  tty Γ (tFst (tSnd (tSnd p))) (Elv kA CA (tFst p) (tFst (tSnd p))) /\
  tty Γ (tSnd (tSnd (tSnd p))) (Elv k (tsubst (scons (tFst (tSnd p)) (scons (tFst p) tV)) CB) X Y).
Proof.
  intros Hp. unfold exSig in Hp.
  set (ea := tFst p). set (ca := tFst (tSnd p)).
  pose proof (T_fst' _ _ _ _ _ Hp eq_refl) as H0.
  assert (E1 : tinst (tSig (Elc kA (twk EcA) (tV 0))
              (tSig (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)))) ea =
            tSig (Elc kA EcA ea) (tsubst (ups (scons ea tV))
              (tSig (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y))))).
  { unfold tinst. cbn [tsubst]. f_equal. exact (inst_Elc_wk kA EcA ea). }
  pose proof (T_snd' _ _ _ _ _ Hp E1) as H1.
  pose proof (T_fst' _ _ _ _ _ H1 eq_refl) as H2.
  assert (E2 : tinst (tsubst (ups (scons ea tV))
              (tSig (Elv kA (twk (twk CA)) (tV 1) (tV 0)) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)))) ca =
            tSig (Elv kA CA ea ca) (tsubst (ups (scons ca (scons ea tV))) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y)))).
  { unfold tinst. cbn [tsubst]. rewrite !tsubst_tsubst. f_equal.
    - nrm.
    - apply tsubst_ext. intros [|[|[|n]]]; cbn [ups scons]; try reflexivity; unfold twk; pw_sub. }
  pose proof (T_snd' _ _ _ _ _ H1 E2) as H3.
  pose proof (T_fst' _ _ _ _ _ H3 eq_refl) as H4.
  assert (E3 : tinst (tsubst (ups (scons ca (scons ea tV))) (Elv k (twk CB) (tren (plus 3) X) (tren (plus 3) Y))) (tFst (tSnd (tSnd p))) =
               Elv k (tsubst (scons ca (scons ea tV)) CB) X Y).
  { unfold tinst. rewrite tsubst_tsubst, Elv_sub. unfold twk. rewrite !tsubst_tren.
    rewrite (tsubst_id_ext _ X) by (intros; reflexivity). rewrite (tsubst_id_ext _ Y) by (intros; reflexivity).
    f_equal. apply tsubst_ext. intros n. cbn [ups]. unfold twk. rewrite tsubst_tren. apply tsubst_id_ext. intros; reflexivity. }
  pose proof (T_snd' _ _ _ _ _ H3 E3) as H5.
  repeat split; assumption.
Qed.

(** ** Formation *)

Lemma Ec_exists kA k A B : Ec (texists kA k A B) = Ec (tfall kA k A B). Proof. reflexivity. Qed.
Lemma Ev_exists kA k A B : Ev (texists kA k A B) = Ev (tfall kA k A B). Proof. reflexivity. Qed.

Lemma Cv_exists kA k A B : Cv (texists kA k A B) = existsC kA k (Ev A) (Cv A) (tren (upr (upr evc)) (C B)).
Proof. unfold Cv at 1. cbn [C]. rewrite existsC_ren, Cv_Ec. reflexivity. Qed.

Lemma existsC_typed q G A B kA k : 1 <= q -> Pwfq q G -> Vty q G A kA ->
  tty (ctxE (evar A kA :: G)) (E B) (codeTy k) ->
  tty (ctxC G) (C A) (PredTy kA (Ec A)) -> tty (ctxC (evar A kA :: G)) (C B) (PredTy k (Ec B)) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  tty (ctxC G) (C (texists kA k A B)) (PredTy (kpi kA k) (Ec (texists kA k A B))).
Proof.
  intros Hq HW VA EB CA CB Hcst. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof HW as (HwE & HwC & _). pose proof HW1 as (_ & HwC1 & _). specialize (HwC Hq). specialize (HwC1 Hq).
  rewrite PredTy_kpi. cbn [C].
  apply (ty_existsC _ _ _ _ _ (Ec B)); [exact HwC | apply eC_code; [exact HwC | exact (proj1 VA)] | exact CA | | | exact CB |].
  - apply eC_code; [exact HwC |]. cbn [E]. apply ty_fallE; auto. exact (proj1 VA).
  - exact (eC_code (evar A kA :: G) B k HwC1 EB).
  - exact (cst_C q G A kA B k Hq HW VA Hcst).
Qed.

Lemma exists_typed q G A B kA k : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Vty q G (texists kA k A B) (kpi kA k).
Proof.
  intros HW VA [EB CB] Hcst. pose proof HW as (HwE & _).
  split.
  - cbn [E]. eapply T_sub; [apply ty_fallE; [exact HwE | exact (proj1 VA) | exact EB] | apply sub_codeTy_kpi, HwE].
  - intros Hq2. apply (existsC_typed q); [lia | exact HW | exact VA | exact EB | apply (proj2 VA); lia | apply CB; lia | exact Hcst].
Qed.

Lemma s_existsform G A B kA k :
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G (texists kA k A B) (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros IH1 IH2 IHc q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _).
  assert (VA : Vty q G A kA) by (apply Vty_code; auto; intros; apply HA2; lia).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IH2 q Hq HW1) as (_ & HB1 & HB2 & _).
  assert (VB : Vty q (evar A kA :: G) B k) by (apply Vty_code; auto; intros; apply HB2; lia).
  pose proof VA as [EA _]. pose proof VB as [EB _]. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | cbn [E]; eapply T_sub; [apply ty_fallE; [exact HwE | exact EA | exact EB] | apply sub_codeTy_kpi, HwE] | | reflexivity].
  intros Hq1. apply (existsC_typed q); [exact Hq1 | exact HW | exact VA | exact EB | | | exact IHc].
  - specialize (HA2 Hq1). unfold Ec in HA2 at 1. rewrite E_sort_ren in HA2.
    eapply T_conv; [exact HA2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
  - assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); auto).
    specialize (HB2 Hq1). unfold Ec in HB2 at 1. rewrite E_sort_ren in HB2.
    eapply T_conv; [exact HB2 | apply eq_Elc_sort; [auto | apply (eC_code (evar A kA :: G)); auto]].
Qed.

(** ** Decoding the validity of an [∃]-type *)

Section ExUnfold.
  Context (q : nat) (G : ctx) (A B : tm) (kA k : kind) (Hq2 : 2 <= q) (HW : Pwfq q G) (VA : Vty q G A kA)
    (VB : Vty q (evar A kA :: G) B k) (Hcst : Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k).

  Let Γ := ctxV G.
  Let F := Ev (texists kA k A B).
  Let CB3 := tren (upr (upr evc)) (C B).
  Let EB3 := tren (upr (upr evc)) (Ec B).

  Lemma xu_wf : twf Γ. Proof. destruct HW as (_ & _ & H & _). exact (H Hq2). Qed.
  Lemma xu_EA : tty Γ (Ev A) (codeTy kA). Proof. apply eV_code; [exact xu_wf | exact (proj1 VA)]. Qed.
  Lemma xu_CA : tty Γ (Cv A) (PredTy kA (Ev A)). Proof. apply vC_pred; [exact xu_wf | apply (proj2 VA); exact Hq2]. Qed.
  Lemma xu_F : tty Γ F (codeTy k).
  Proof. apply eV_code; [exact xu_wf | cbn [E]; apply ty_fallE; [destruct HW as (H & _); exact H | exact (proj1 VA) | exact (proj1 VB)]]. Qed.
  Lemma xu_Gx : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ). Proof. apply twf_extC; [exact xu_wf | exact xu_EA]. Qed.
  Lemma xu_B : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) EB3 (codeTy k).
  Proof.
    pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof HW1 as (_ & HwC1 & _).
    eapply ty_ren'; [exact xu_Gx | apply rok_V_bind | exact (eC_code (evar A kA :: G) B k (HwC1 ltac:(lia)) (proj1 VB)) | apply codeTy_ren].
  Qed.
  Lemma xu_CB : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) CB3 (PredTy k EB3).
  Proof. eapply ty_ren'; [exact xu_Gx | apply rok_V_bind | exact (proj2 VB Hq2) | apply PredTy_ren]. Qed.
  Lemma xu_c : teq (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) EB3 (twk (twk F)) (codeTy k).
  Proof.
    pose proof (eq_ren _ _ _ _ _ _ xu_Gx (rok_V_bind G A kA) (cst_C q G A kA B k ltac:(lia) HW VA Hcst)) as R.
    rewrite codeTy_ren, !sh_wk, Cv_Ec in R. exact R.
  Qed.

  Lemma exists_V_unfold X Y : tty Γ X (Ele k F) -> tty Γ Y (Elc k F X) ->
    teq Γ (Elv k (Cv (texists kA k A B)) X Y) (tSq (exSig kA k (Ev A) (Cv A) CB3 X Y)) (tSort TS).
  Proof.
    intros HX HY. pose proof xu_wf as HwV.
    assert (Ht : tty Γ (tSq (exSig kA k (Ev A) (Cv A) CB3 X Y)) (tSort TS))
      by (eapply (xv_sq Γ kA k (Ev A) (Cv A) F EB3 CB3); first [exact HwV | exact xu_EA | exact xu_CA | exact xu_F | exact xu_B | exact xu_CB | exact xu_c | exact HX | exact HY]).
    pose proof xu_F as HF0. pose proof xu_B as HB0. pose proof xu_CB as HCB0. pose proof xu_c as Hc0.
    pose proof xu_EA as HEA. pose proof xu_CA as HCA.
    rewrite Cv_exists. fold CB3. clearbody F CB3 EB3. destruct k as [j|j|].
    - change (Elv (kT j) (existsC kA (kT j) (Ev A) (Cv A) CB3) X Y)
        with (tApp2 (tLam (tLam (tSq (tSig (Ele kA (tren (plus 2) (Ev A)))
          (tSig (Elc kA (tren (plus 3) (Ev A)) (tV 0))
            (tSig (Elv kA (tren (plus 4) (Cv A)) (tV 1) (tV 0))
              (Elv (kT j) (tren (rC 5) CB3) (tV 4) (tV 3)))))))) X Y).
      assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF0).
      assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
      assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
      { apply (ty_appC _ j); [eapply T_wk'; [exact HF0 | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
      assert (HD : twf (tApp (cC (twk F)) (tV 0) :: cE F :: Γ)) by (eapply twf_cons; eauto).
      pose proof (eb_body Γ kA (kT j) (Ev A) (Cv A) F EB3 CB3 HEA HCA HB0 HCB0 Hc0 _ 2 HD (rok_plus2 _ _ _) (tV 4) (tV 3)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))) as Hb.
      assert (HY' : tty Γ Y (tinst (tApp (cC (twk F)) (tV 0)) X)) by (rewrite inst_cC; exact HY).
      pose proof (eq_beta2 Γ (cE F) (tApp (cC (twk F)) (tV 0)) _ (tSort TS) X Y (TU j) (TU j) HwV HF1 HF2 Hb HX HY') as Hbeta.
      match type of Hbeta with teq _ _ ?t _ => replace t with (tSq (exSig kA (kT j) (Ev A) (Cv A) CB3 X Y)) in Hbeta; [exact Hbeta |] end.
      clear. unfold exSig, rC. sn.
    - change (Elv (kG j) (existsC kA (kG j) (Ev A) (Cv A) CB3) X Y)
        with (tApp (tLam (tSq (tSig (Ele kA (twk (Ev A)))
          (tSig (Elc kA (tren (plus 2) (Ev A)) (tV 0))
            (tSig (Elv kA (tren (plus 3) (Cv A)) (tV 1) (tV 0))
              (Elv (kG j) (tren (rC 4) CB3) tTt (tV 3))))))) Y).
      assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF0 | reflexivity]).
      assert (HD : twf (tFst F :: Γ)) by (eapply twf_cons; eauto).
      pose proof (eb_body Γ kA (kG j) (Ev A) (Cv A) F EB3 CB3 HEA HCA HB0 HCB0 Hc0 _ 1 HD (rok_wk _ _) tTt (tV 3)
               (fun H5 => T_tt _ H5)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))) as Hb.
      pose proof (E_beta Γ (tFst F) _ (tSort TS) Y (TU j) HF1 Hb HY) as Hbeta.
      match type of Hbeta with teq _ _ ?t _ => replace t with (tSq (exSig kA (kG j) (Ev A) (Cv A) CB3 tTt Y)) in Hbeta; [exact Hbeta |] end.
      clear. unfold exSig, rC. sn.
    - change (Elv kP (existsC kA kP (Ev A) (Cv A) CB3) X Y) with (existsC kA kP (Ev A) (Cv A) CB3).
      replace (existsC kA kP (Ev A) (Cv A) CB3) with (tSq (exSig kA kP (Ev A) (Cv A) CB3 tTt tTt)); [apply E_refl; exact Ht |].
      clear. unfold exSig, rC. cbn [existsC]. sn.
  Qed.
End ExUnfold.

(** ** [pack] *)

Lemma sub2_evc T e c vv : tsubst (scons c (scons e tV)) (tren (upr (upr evc)) T) = tinst3 (tren evc T) e c vv.
Proof. unfold tinst3. rewrite !tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma pack_body q G A B a t kA k : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Tbody q G a A kA -> Tbody q G t (inst1 B a) k ->
  Tbody q G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof.
  intros HW VA VB Hcst (_ & Ea & Ca & Va) (_ & Et & Ct & Vt).
  pose proof HW as (HwE & HwC & HwV & _).
  pose proof (inst_code q G A B kA k a HW VA Hcst Ea) as Hcode.
  assert (Et' : tty (ctxE G) (E t) (Ele k (E (texists kA k A B)))) by (eapply T_conv; [exact Et | apply (eq_Ele _ _ _ _ HwE), Hcode]).
  assert (Ct' : 1 <= q -> tty (ctxC G) (C t) (Elc k (Ec (texists kA k A B)) (Ec t))).
  { intros Hq1. specialize (Ct Hq1). specialize (HwC Hq1).
    pose proof (proj2 (embC _ HwC) _ _ _ Hcode) as HcC. rewrite codeTy_ren in HcC.
    eapply T_conv; [exact Ct | apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Et]]]. }
  split; [exact (exists_typed q G A B kA k HW VA VB Hcst) |].
  rewrite Ele_kpi, Elc_kpi, Elv_kpi. cbn [E C]. split; [exact Et' | split; [exact Ct' |]].
  intros Hq2. assert (Hq1 : 1 <= q) by lia. specialize (HwV Hq2). specialize (Ct' Hq1).
  specialize (Ca Hq1). specialize (Va Hq2). specialize (Vt Hq2). specialize (HwC Hq1).
  pose proof (eV_ty G _ _ _ HwV Et') as HX. pose proof (vC_ty G _ _ _ HwV Ct') as HY.
  eapply T_conv; [| apply E_sym, (exists_V_unfold q G A B kA k Hq2 HW VA VB Hcst _ _ HX HY)].
  change (V (tpack kA k a t)) with (tSqI (tPair (Ev a) (tPair (Cv a) (tPair (V a) (V t))))).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof HW1 as (_ & HwC1 & _).
  pose proof VB as [EB CB].
  eapply (xv_pack (ctxV G) kA k (Ev A) (Cv A) (Ev (texists kA k A B)) (tren (upr (upr evc)) (Ec B))).
  all: first [ exact HwV | exact (xu_EA q G A kA Hq2 HW VA) | exact (xu_CA q G A kA Hq2 HW VA)
             | exact (xu_B q G A B kA k Hq2 HW VA VB) | exact (xu_CB q G A B kA k Hq2 HW VA VB)
             | exact (xu_c q G A B kA k Hq2 HW VA Hcst) | exact HX | exact HY | idtac ].
  - apply eV_ty; auto.
  - pose proof (proj1 (embV G HwV) _ _ Ca) as H. rewrite Elc_ren, !Cv_Ec in H. exact H.
  - exact Va.
  - rewrite (sub2_evc _ _ _ (V a)). fold (Cv B). rewrite <- Cv_inst1. exact Vt.
Qed.

Lemma s_pack G A B a t kA k :
  Pisty G A kA -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G a A kA -> Ptyp G t (inst1 B a) k ->
  Ptyp G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof.
  intros IHA IHB IHc IHa IHt q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  apply pack_body; auto.
Qed.

Lemma s_exists_irr G A B a b t kA k :
  Pisty (erestr Pc :: elock Msharp :: G) A kA -> Pisty (evar A kA :: erestr Pc :: elock Msharp :: G) B k ->
  Ptyeq (fctx (erestr Pc :: elock Msharp :: G) A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp (erestr Pc :: elock Msharp :: G) a A kA -> Ptyp (erestr Pc :: elock Msharp :: G) b A kA ->
  Ptyp (erestr Pc :: elock Msharp :: G) t (inst1 B a) k ->
  Ptmeq (erestr Pc :: elock Msharp :: G) (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof.
  intros IHA IHB IHc IHa IHb IHt q Hq HW.
  destruct (s_pack _ _ _ _ _ _ _ IHA IHB IHc IHa IHt q Hq HW) as (VP & E1 & C1 & _).
  cbn [E C] in E1, C1 |- *.
  split; [exact VP | split; [split; [exact E1 | split; [exact E1 | apply E_refl, E1]] |]].
  intros Hq1. split; [exact (C1 Hq1) | split; [exact (C1 Hq1) | apply E_refl, (C1 Hq1)]].
Qed.

Lemma s_cong_pack G A B a a' t t' kA k :
  Pisty G A kA -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptmeq G a a' A kA -> Ptmeq G t t' (inst1 B a) k ->
  Ptmeq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros IHA IHB IHc IHa IHt q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  destruct (IHa q Hq HW) as (_ & (Ea & _) & _). destruct (IHt q Hq HW) as (_ & (Et1 & Et2 & Etq) & Ct).
  pose proof HW as (HwE & HwC & _).
  pose proof (inst_code q G A B kA k a HW VA IHc Ea) as Hcode.
  pose proof (eq_Ele _ _ _ _ HwE Hcode) as HE.
  split; [exact (exists_typed q G A B kA k HW VA VB IHc) |].
  rewrite !Ele_kpi, !Elc_kpi. cbn [E C].
  split; [split; [eapply T_conv; [exact Et1 | exact HE] | split; [eapply T_conv; [exact Et2 | exact HE] | eapply E_conv; [exact Etq | exact HE]]] |].
  intros Hq1. destruct (Ct Hq1) as (C1 & C2 & Cq). specialize (HwC Hq1).
  pose proof (proj2 (embC _ HwC) _ _ _ Hcode) as HcC. rewrite codeTy_ren in HcC.
  assert (Hc1 : teq (ctxC G) (Elc k (Ec (inst1 B a)) (Ec t)) (Elc k (Ec (texists kA k A B)) (Ec t)) (tSort (TU (lvl k))))
    by (apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Et1]]).
  assert (Hc2 : teq (ctxC G) (Elc k (Ec (inst1 B a)) (Ec t')) (Elc k (Ec (texists kA k A B)) (Ec t')) (tSort (TU (lvl k))))
    by (apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Et2]]).
  split; [eapply T_conv; [exact C1 | exact Hc1] | split; [eapply T_conv; [exact C2 | exact Hc2] | eapply E_conv; [exact Cq | exact Hc1]]].
Qed.

Lemma s_cong_exists G A A' B B' kA k :
  Ptmeq G A A' (Syntax.tsort kA) (usort kA) -> Ptmeq (evar A kA :: G) B B' (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyeq (fctx G A' kA) (Syntax.wk B') (ren (Syntax.upr S) B') k ->
  Ptmeq G (texists kA k A B) (texists kA k A' B') (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros IHA IHB IHc IHc' q Hq HW.
  destruct (sr_cong_fall G A A' B B' kA k IHA IHB IHc IHc' q Hq HW) as (VS & HE & _).
  destruct (IHA q Hq HW) as (_ & (EA1 & EA2 & EAe) & CAs).
  pose proof HW as (HwE & HwC & _).
  assert (HS : teq (ctxE G) (Ele (usort kA) (E (Syntax.tsort kA))) (codeTy kA) (tSort (TU (lvl (usort kA)))))
    by (apply eq_Ele_sort, HwE).
  assert (EA : tty (ctxE G) (E A) (codeTy kA)) by (eapply T_conv; eauto).
  assert (EA' : tty (ctxE G) (E A') (codeTy kA)) by (eapply T_conv; eauto).
  assert (EAq : teq (ctxE G) (E A) (E A') (codeTy kA)) by (eapply E_conv; eauto).
  assert (CAp : 1 <= q -> tty (ctxC G) (C A) (PredTy kA (Ec A)) /\ tty (ctxC G) (C A') (PredTy kA (Ec A')) /\
                         teq (ctxC G) (C A) (C A') (PredTy kA (Ec A))).
  { intros Hq1. specialize (HwC Hq1). destruct (CAs Hq1) as (C1 & C2 & C3).
    unfold Ec in C1 at 1, C2 at 1, C3 at 1. rewrite E_sort_ren in C1, C2, C3.
    split; [| split].
    - eapply T_conv; [exact C1 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply T_conv; [exact C2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply E_conv; [exact C3 | apply eq_Elc_sort; [auto | apply eC_code; auto]]. }
  assert (VA : Vty q G A kA) by (split; [exact EA | intros; apply CAp; lia]).
  assert (VA' : Vty q G A' kA) by (split; [exact EA' | intros; apply CAp; lia]).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Pwfq_ext _ _ _ _ HW VA') as HW1'.
  destruct (IHB q Hq HW1) as (_ & (EB1 & EB2 & EBe) & CBs).
  pose proof HW1 as (HwE1 & HwC1 & _). pose proof HW1' as (HwE1' & HwC1' & _).
  assert (EB : tty (ctxE (evar A kA :: G)) (E B) (codeTy k)) by (eapply T_conv; [exact EB1 | apply eq_Ele_sort, HwE1]).
  assert (EB' : tty (ctxE (evar A kA :: G)) (E B') (codeTy k)) by (eapply T_conv; [exact EB2 | apply eq_Ele_sort, HwE1]).
  cbn [ctxE] in EB, EB', HwE1, HwE1'.
  assert (EB'' : tty (Ele kA (E A') :: ctxE G) (E B') (codeTy k)).
  { eapply ctx_conv1; [exact HwE1' | apply ty_Ele; [exact HwE | exact EA'] | apply E_sym, eq_Ele; [exact HwE | exact EAq] | exact EB']. }
  destruct HE as (HE1 & HE2 & HE3).
  assert (HS' : teq (ctxE G) (Ele (usort (kpi kA k)) (E (Syntax.tsort (kpi kA k)))) (codeTy (kpi kA k)) (tSort (TU (lvl (usort (kpi kA k))))))
    by (apply eq_Ele_sort, HwE).
  apply s_code_eq; [exact HW | eapply T_conv; [exact HE1 | exact HS'] | eapply T_conv; [exact HE2 | exact HS'] | eapply E_conv; [exact HE3 | exact HS'] |].
  intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1). specialize (HwC1' Hq1). destruct (CAp Hq1) as (CA & CA' & CAq).
  destruct (CBs Hq1) as (C1 & C2 & C3).
  assert (HSB : forall X, tty (ctxE (evar A kA :: G)) (E X) (codeTy k) ->
            teq (ctxC (evar A kA :: G)) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X)) (PredTy k (Ec X)) (tSort (TU (lvl (usort k))))).
  { intros X HX. unfold Ec at 1. rewrite E_sort_ren. apply eq_Elc_sort; [auto | apply (eC_code (evar A kA :: G)); auto]. }
  assert (CB : tty (ctxC (evar A kA :: G)) (C B) (PredTy k (Ec B))) by (eapply T_conv; [exact C1 | apply HSB, EB]).
  assert (CB' : tty (ctxC (evar A kA :: G)) (C B') (PredTy k (Ec B'))) by (eapply T_conv; [exact C2 | apply HSB, EB']).
  assert (CBq : teq (ctxC (evar A kA :: G)) (C B) (C B') (PredTy k (Ec B))) by (eapply E_conv; [exact C3 | apply HSB, EB]).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (EcA' : tty (ctxC G) (Ec A') (codeTy kA)) by (apply eC_code; auto).
  assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
  assert (HwC1c : twf (ctxC (evar A kA :: G))) by exact HwC1.
  cbn [ctxC] in CB, CB', CBq, HwC1, HwC1'.
  assert (Hc0 : twf (Ele kA (Ec A') :: ctxC G)) by (apply twf_extE; auto).
  assert (CB'' : tty (ctxC (evar A' kA :: G)) (C B') (PredTy k (Ec B'))).
  { cbn [ctxC]. eapply ctx_conv2; [exact HwC1' | apply ty_Ele; [exact HwC | exact EcA'] | apply E_sym, eq_Ele; [exact HwC | exact EcAq] | | | exact CB'].
    - apply ty_Elc; [exact Hc0 | eapply ty_wkcode; [exact EcA' | apply ty_Ele; auto] | apply ty_v0E; auto].
    - apply eq_Elc; [exact Hc0 | eapply E_wk'; [apply E_sym, EcAq | apply ty_Ele; auto | apply codeTy_ren] |].
      apply E_refl, ty_v0E; auto. }
  split; [| split].
  - apply (existsC_typed q); auto.
  - apply (existsC_typed q); auto.
  - rewrite PredTy_kpi. cbn [C].
    apply (eq_existsC _ _ _ _ _ (Ec B)); [exact HwC | exact EcA | exact CA | | | exact CB | | exact EcAq | exact CAq | exact CBq].
    + apply eC_code; [exact HwC | cbn [E]; apply ty_fallE; auto].
    + exact (eC_code (evar A kA :: G) B k HwC1c EB).
    + exact (cst_C q G A kA B k Hq1 HW VA IHc).
Qed.

(** ** [unpack]: the premise on the body *)

Definition Epk : nat -> ttm := scons (tV 0) (fun n => tV (S (S n))).
Definition Cpk : nat -> ttm := scons (tV 0) (scons (tV 1) (fun n => tV (S (S (S (S n)))))).

Lemma E_packI kA k C' : E (subst (packI kA k) C') = tsubst Epk (E C').
Proof. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma s2_shift2 m : s2 (fun n => tvar (S (S n))) m = tV (S (S (S (S m)))).
Proof.
  destruct (split2 m) as [n [-> | ->]]; [rewrite s2_even | rewrite s2_odd]; cbn.
  - f_equal. lia.
  - unfold Ec. cbn. unfold ece. f_equal. lia.
Qed.

Lemma C_packI kA k C' : C (subst (packI kA k) C') = tsubst Cpk (C C').
Proof.
  rewrite C_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |].
  rewrite s2_SS. exact (s2_shift2 m).
Qed.

Lemma tsub_fallE r kA EA EB : tsubst r (fallE kA EA EB) = tsubst (scons (erre kA (tsubst r EA)) r) EB.
Proof. unfold fallE. rewrite tsubst_tinst', erre_sub. reflexivity. Qed.

Lemma tsub_errsub r kA X Y : tsubst r (tsubst (errsub kA X) Y) =
  tsubst (scons (errc kA (tsubst r X) (erre kA (tsubst r X))) (scons (erre kA (tsubst r X)) r)) Y.
Proof. rewrite tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn; rewrite ?errc_sub, ?erre_sub; reflexivity. Qed.

Lemma Pwfq_bctx q G A B kA k : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B k -> Pwfq q (bctx G A B kA k).
Proof.
  intros HW VA VB. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof (Pwfq_ext _ _ _ _ HW1 (Vty_wk _ _ _ _ _ _ HW1 VA)) as HW2.
  unfold bctx. apply (proj2 (Pwfq_restr _ _ _)), (proj2 (Pwfq_lock _ _ _)).
  apply Pwfq_ext; [exact HW2 | exact (Vty_wk _ _ _ _ _ _ HW2 VB)].
Qed.

Section BodyCst.
  Context (q : nat) (G : ctx) (A B C' c : tm) (kA k kC : kind) (HW : Pwfq q G) (VA : Vty q G A kA)
    (VB : Vty q (evar A kA :: G) B k)
    (Hbody : Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
               (ren (Syntax.upr S) (subst (packI kA k) C')) kC).

  Lemma bcst_E Δ ρ es ea : twf Δ -> sbs ρ Δ (ctxE G) ->
    tty Δ es (Ele k (tsubst ρ (E (texists kA k A B)))) -> tty Δ ea (Ele kA (tsubst ρ (E A))) ->
    teq Δ (tsubst (scons es (scons (erre kA (tsubst ρ (E A))) ρ)) (E c)) (tsubst (scons es (scons ea ρ)) (E c))
          (Ele kC (tsubst (scons es ρ) (E C'))).
  Proof.
    intros HD Hρ Hes Hea.
    pose proof (Pwfq_bctx q G A B kA k HW VA VB) as HWb.
    destruct (Hbody 0 (Nat.le_0_l _) (Pwfq_mono _ 0 _ (Nat.le_0_l _) HWb)) as (_ & (_ & _ & EQ) & _).
    assert (HEA : tty Δ (tsubst ρ (E A)) (codeTy kA)) by (rewrite <- (codeTy_sub ρ); exact (subst_ty _ _ _ _ _ HD Hρ (proj1 VA))).
    set (err := erre kA (tsubst ρ (E A))).
    assert (Hs : sbs (scons es (scons ea (scons err ρ))) Δ (ctxE (bctx G A B kA k))).
    { cbn [ctxE bctx]. apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | exact Hρ |] |] |].
      - rewrite Ele_sub. apply ty_erre; [exact HD | exact HEA].
      - rewrite E_wk, Ele_sub. unfold twk. rewrite tsubst_tren. exact Hea.
      - rewrite E_wk, Ele_sub. unfold twk. rewrite tsubst_tren. cbn [E] in Hes. rewrite tsub_fallE in Hes. exact Hes. }
    pose proof (subst_eq _ _ _ _ _ _ HD Hs EQ) as R.
    rewrite !E_ren, Ele_sub, E_packI in R.
    assert (X1 : tsubst (scons es (scons ea (scons err ρ))) (tren (Syntax.upr S) (E c)) = tsubst (scons es (scons err ρ)) (E c))
      by (rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    assert (X2 : tsubst (scons es (scons ea (scons err ρ))) (tren (Syntax.upr (Syntax.upr S)) (E c)) = tsubst (scons es (scons ea ρ)) (E c))
      by (rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
    assert (X3 : tsubst (scons es (scons ea (scons err ρ))) (tren (Syntax.upr S) (tsubst Epk (E C'))) = tsubst (scons es ρ) (E C'))
      by (rewrite tsubst_tren, tsubst_tsubst; apply tsubst_ext; intros [|n]; reflexivity).
    rewrite X1, X2, X3 in R. exact R.
  Qed.

  Lemma bcst_C Δ ρ es cs ea ca : 1 <= q -> q <= ph G -> twf Δ -> sbs ρ Δ (ctxC G) ->
    tty Δ es (Ele k (tsubst ρ (Ec (texists kA k A B)))) -> tty Δ cs (Elc k (tsubst ρ (Ec (texists kA k A B))) es) ->
    tty Δ ea (Ele kA (tsubst ρ (Ec A))) -> tty Δ ca (Elc kA (tsubst ρ (Ec A)) ea) ->
    let erc := erre kA (tsubst ρ (Ec A)) in let crc := errc kA (tsubst ρ (Ec A)) erc in
    teq Δ (tsubst (scons cs (scons es (scons crc (scons erc ρ)))) (C c)) (tsubst (scons cs (scons es (scons ca (scons ea ρ)))) (C c))
          (Elc kC (tsubst (scons cs (scons es ρ)) (Ec C')) (tsubst (scons cs (scons es (scons crc (scons erc ρ)))) (Ec c))).
  Proof.
    intros Hq1 Hq HD Hρ Hes Hcs Hea Hca erc crc.
    pose proof (Pwfq_bctx q G A B kA k HW VA VB) as HWb.
    assert (Hph : 1 <= ph (bctx G A B kA k)) by (unfold bctx; cbn [ph]; lia).
    destruct (Hbody 1 Hph (Pwfq_mono _ 1 _ Hq1 HWb)) as (_ & _ & HC). destruct (HC (le_n 1)) as (_ & _ & EQ).
    pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    assert (HEA : tty Δ (tsubst ρ (Ec A)) (codeTy kA))
      by (rewrite <- (codeTy_sub ρ); exact (subst_ty _ _ _ _ _ HD Hρ (eC_code _ _ _ HwC (proj1 VA)))).
    assert (Herc : tty Δ erc (Ele kA (tsubst ρ (Ec A)))) by (apply ty_erre; [exact HD | exact HEA]).
    assert (Hs : sbs (scons cs (scons es (scons ca (scons ea (scons crc (scons erc ρ)))))) Δ (ctxC (bctx G A B kA k))).
    { cbn [ctxC bctx]. rewrite !Ec_wk.
      apply sbs_scons; [exact HD |..]; [apply sbs_scons; [exact HD |..] |]; [apply sbs_scons; [exact HD |..] | |];
        [apply sbs_scons; [exact HD |..] | | |]; [apply sbs_scons; [exact HD |..] | | | |];
        [apply sbs_scons; [exact HD | exact Hρ |] | | | | |].
      - rewrite Ele_sub. exact Herc.
      - rewrite Elc_sub. unfold twk. rewrite tsubst_tren. cbn. apply ty_errc; [exact HD | exact HEA | exact Herc].
      - rewrite Ele_sub. unfold twk. rewrite !tsubst_tren. exact Hea.
      - rewrite Elc_sub. unfold twk. rewrite !tsubst_tren. exact Hca.
      - rewrite Ele_sub. unfold twk. rewrite !tsubst_tren. change (Ec (texists kA k A B)) with (tren ece (fallE kA (E A) (E B))) in Hes.
        rewrite <- (errsub_Ec kA A B), tsub_errsub in Hes. exact Hes.
      - rewrite Elc_sub. unfold twk. rewrite !tsubst_tren. cbn.
        change (Ec (texists kA k A B)) with (tren ece (fallE kA (E A) (E B))) in Hcs.
        rewrite <- (errsub_Ec kA A B), tsub_errsub in Hcs. exact Hcs. }
    pose proof (subst_eq _ _ _ _ _ _ HD Hs EQ) as R.
    rewrite !C_ren, !Ec_ren, Elc_sub in R.
    assert (Hr1 : forall m, r2 (Syntax.upr S) m = TSyntax.upr (TSyntax.upr (fun n => S (S n))) m)
      by (intros m; rewrite r2_upr; destruct m as [|[|m]]; cbn [TSyntax.upr]; [reflexivity | reflexivity | rewrite r2_S; reflexivity]).
    assert (Hr2 : forall m, r2 (Syntax.upr (Syntax.upr S)) m = TSyntax.upr (TSyntax.upr (TSyntax.upr (TSyntax.upr (fun n => S (S n))))) m)
      by (intros m; rewrite r2_upr; destruct m as [|[|m]]; cbn [TSyntax.upr]; [reflexivity | reflexivity | rewrite Hr1; reflexivity]).
    set (σ := scons cs (scons es (scons ca (scons ea (scons crc (scons erc ρ)))))) in R.
    assert (X1 : forall Z, tsubst σ (tren (r2 (Syntax.upr S)) Z) = tsubst (scons cs (scons es (scons crc (scons erc ρ)))) Z).
    { intros Z. rewrite tsubst_tren. apply tsubst_ext. intros m. rewrite Hr1. destruct m as [|[|m]]; reflexivity. }
    assert (X2 : tsubst σ (tren (r2 (Syntax.upr (Syntax.upr S))) (C c)) = tsubst (scons cs (scons es (scons ca (scons ea ρ)))) (C c)).
    { rewrite tsubst_tren. apply tsubst_ext. intros m. rewrite Hr2. destruct m as [|[|[|[|m]]]]; reflexivity. }
    assert (X3 : tsubst (scons cs (scons es (scons crc (scons erc ρ)))) (Ec (subst (packI kA k) C')) = tsubst (scons cs (scons es ρ)) (Ec C')).
    { unfold Ec. rewrite E_packI, tsubst_tren, tsubst_tren, tsubst_tsubst. apply tsubst_ext. intros [|n]; [reflexivity |].
      cbn [Epk scons tsubst]. unfold ece. replace (S (S n) + S (S n)) with (S (S (S (S (n + n))))) by lia.
      replace (S n + S n) with (S (S (n + n))) by lia. reflexivity. }
    rewrite X1, X1, X2, X1, X3 in R. exact R.
  Qed.
End BodyCst.

(** ** [unpack]: the erased and contracted layers *)

Lemma ece_SS n : ece (S (S n)) = S (S (S (S (ece n)))). Proof. unfold ece. lia. Qed.
Lemma ece_S n : ece (S n) = S (S (ece n)). Proof. unfold ece. lia. Qed.

Lemma Epk_inst Es X Y : tsubst (scons Es (scons X tV)) (tsubst Epk Y) = tinst Y Es.
Proof. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma Ec_packI_sub kA k C' cs es Z1 Z2 r :
  tsubst (scons cs (scons es (scons Z1 (scons Z2 r)))) (Ec (subst (packI kA k) C')) = tsubst (scons cs (scons es r)) (Ec C').
Proof.
  unfold Ec. rewrite E_packI, !tsubst_tren, tsubst_tsubst. apply tsubst_ext. intros [|n]; [reflexivity |].
  cbn [Epk scons tsubst]. rewrite ece_SS, ece_S. reflexivity.
Qed.

Lemma Ec_inst1_sub C' s : Ec (inst1 C' s) = tsubst (scons (C s) (scons (Ec s) tV)) (Ec C').
Proof.
  unfold Ec. rewrite E_inst1. unfold tinst. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
  rewrite ece_S. reflexivity.
Qed.

Lemma Ec_unpack kA k kC A B C' c s :
  Ec (tunpack kA k kC A B C' c s) = tsubst (unpackCsub kA (Ec A) (Ec s) (C s)) (Ec c).
Proof.
  unfold Ec at 1. cbn [E]. unfold Ec. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
  intros [|[|n]]; cbn; [reflexivity | rewrite erre_ren; reflexivity |]. rewrite ece_SS. reflexivity.
Qed.

Section Unpack.
  Context (q : nat) (G : ctx) (A B C' c s : tm) (kA k kC : kind) (HW : Pwfq q G) (Hq : q <= ph G)
    (VA : Vty q G A kA) (VB : Vty q (evar A kA :: G) B k)
    (Hcst : Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k)
    (VC : Vty q (evar (texists kA k A B) (kpi kA k) :: G) C' kC)
    (Tc : Tbody q (evar B k :: evar A kA :: G) c (subst (packI kA k) C') kC)
    (Hbody : Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
               (ren (Syntax.upr S) (subst (packI kA k) C')) kC)
    (Ts : Tbody q G s (texists kA k A B) (kpi kA k)).

  Lemma up_wfE : twf (ctxE G). Proof. destruct HW as (H & _). exact H. Qed.

  Lemma sbs_unpE Es : tty (ctxE G) Es (Ele k (E (texists kA k A B))) ->
    sbs (scons Es (scons (erre kA (E A)) tV)) (ctxE G) (ctxE (evar B k :: evar A kA :: G)).
  Proof.
    intros HEs. cbn [ctxE]. apply sbs_scons; [exact up_wfE | apply sbs_scons; [exact up_wfE | apply sbs_id, up_wfE |] |].
    - rewrite tsubst_id. apply ty_erre; [exact up_wfE | exact (proj1 VA)].
    - rewrite Ele_sub. exact HEs.
  Qed.

  Lemma unpack_E : tty (ctxE G) (E (tunpack kA k kC A B C' c s)) (Ele kC (E (inst1 C' s))).
  Proof.
    destruct Tc as (_ & Ec0 & _). destruct Ts as (_ & Es & _). rewrite Ele_kpi in Es.
    pose proof (subst_ty _ _ _ _ _ up_wfE (sbs_unpE _ Es) Ec0) as R.
    rewrite Ele_sub, E_packI, Epk_inst in R. rewrite E_inst1. exact R.
  Qed.

  Lemma sbs_unpC Δ ρ es cs ea ca : twf Δ -> sbs ρ Δ (ctxC G) ->
    tty Δ ea (Ele kA (tsubst ρ (Ec A))) -> tty Δ ca (Elc kA (tsubst ρ (Ec A)) ea) ->
    tty Δ es (Ele k (tsubst (scons ca (scons ea ρ)) (Ec B))) -> tty Δ cs (Elc k (tsubst (scons ca (scons ea ρ)) (Ec B)) es) ->
    sbs (scons cs (scons es (scons ca (scons ea ρ)))) Δ (ctxC (evar B k :: evar A kA :: G)).
  Proof.
    intros HD Hρ Hea Hca Hes Hcs. cbn [ctxC].
    apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | exact Hρ |] |] |] |].
    - rewrite Ele_sub. exact Hea.
    - rewrite Elc_sub. unfold twk. rewrite tsubst_tren. exact Hca.
    - rewrite Ele_sub. exact Hes.
    - rewrite Elc_sub. unfold twk. rewrite tsubst_tren. exact Hcs.
  Qed.

  Lemma unpack_C : 1 <= q -> tty (ctxC G) (C (tunpack kA k kC A B C' c s)) (Elc kC (Ec (inst1 C' s)) (Ec (tunpack kA k kC A B C' c s))).
  Proof.
    intros Hq1. destruct Tc as (_ & _ & Cc0 & _). destruct Ts as (_ & Es & Cs & _). specialize (Cc0 Hq1). specialize (Cs Hq1).
    pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    rewrite Elc_kpi in Cs. rewrite Ele_kpi in Es.
    assert (HEA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; [exact HwC | exact (proj1 VA)]).
    pose proof (ty_erre _ _ _ HwC HEA) as Herc.
    pose proof (ty_errc _ _ _ _ HwC HEA Herc) as Hcrc.
    assert (Hs : sbs (unpackCsub kA (Ec A) (Ec s) (C s)) (ctxC G) (ctxC (evar B k :: evar A kA :: G))).
    { unfold unpackCsub. apply sbs_unpC; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact Herc | rewrite tsubst_id; exact Hcrc | |].
      - change (scons (errc kA (Ec A) (erre kA (Ec A))) (scons (erre kA (Ec A)) tV)) with (errsub kA (Ec A)).
        rewrite errsub_Ec. change (tren ece (fallE kA (E A) (E B))) with (Ec (texists kA k A B)). apply eC_ty; [exact HwC | exact Es].
      - change (scons (errc kA (Ec A) (erre kA (Ec A))) (scons (erre kA (Ec A)) tV)) with (errsub kA (Ec A)).
        rewrite errsub_Ec. exact Cs. }
    pose proof (subst_ty _ _ _ _ _ HwC Hs Cc0) as R.
    rewrite Elc_sub in R. unfold unpackCsub in R. rewrite Ec_packI_sub in R.
    rewrite Ec_inst1_sub, Ec_unpack. exact R.
  Qed.
End Unpack.

(** ** [unpack]: the validity layer *)

Definition ρE : nat -> ttm := fun n => tV (S (eve n)).
Definition ρC : nat -> ttm := fun n => tV (S (evc n)).

Lemma eve_S n : eve (S n) = S (S (S (eve n))). Proof. unfold eve. lia. Qed.

Lemma I3 X : tsubst ρE X = twk (tren eve X).
Proof. unfold twk. rewrite tren_tren, tren_as_tsubst. reflexivity. Qed.

Lemma I7 X : tsubst ρC (Ec X) = twk (Ev X).
Proof. unfold Ec, Ev, twk. rewrite tsubst_tren, tren_tren, tren_as_tsubst. apply tsubst_ext. intros n. unfold ρC. rewrite evc_ece. reflexivity. Qed.

Lemma I1 Evs Cvs c : tsubst (unpackVsub Evs Cvs) (Ev c) = tsubst (scons (twk Evs) (scons (tFst (tV 0)) ρE)) (E c).
Proof.
  unfold Ev. rewrite tsubst_tren. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |].
  rewrite !eve_S. reflexivity.
Qed.

Lemma I2 kA k kC A B C' c s : twk (Ev (tunpack kA k kC A B C' c s)) =
  tsubst (scons (twk (Ev s)) (scons (erre kA (twk (Ev A))) ρE)) (E c).
Proof.
  unfold Ev at 1. cbn [E]. unfold twk. rewrite tren_tsubst, tren_tsubst. apply tsubst_ext. intros [|[|n]]; cbn [scons].
  - unfold Ev. rewrite tren_tren. reflexivity.
  - rewrite !erre_ren. unfold Ev. rewrite tren_tren. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma I4 C' s : twk (Ev (inst1 C' s)) = tsubst (scons (twk (Ev s)) ρE) (E C').
Proof.
  unfold Ev at 1. rewrite E_inst1. unfold tinst, twk. rewrite tren_tsubst, tren_tsubst. apply tsubst_ext. intros [|n]; cbn [scons].
  - unfold Ev. rewrite tren_tren. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma I5 Evs Cvs c : tsubst (unpackVsub Evs Cvs) (Cv c) =
  tsubst (scons (twk Cvs) (scons (twk Evs) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) ρC)))) (C c).
Proof.
  unfold Cv. rewrite tsubst_tren. apply tsubst_ext. intros [|[|[|[|n]]]]; reflexivity.
Qed.

Lemma I6 kA k kC A B C' c s : twk (Cv (tunpack kA k kC A B C' c s)) =
  tsubst (scons (twk (Cv s)) (scons (twk (Ev s)) (scons (errc kA (twk (Ev A)) (erre kA (twk (Ev A))))
    (scons (erre kA (twk (Ev A))) ρC)))) (C c).
Proof.
  unfold Cv at 1. cbn [C]. unfold twk. rewrite tren_tsubst, tren_tsubst. apply tsubst_ext. intros [|[|[|[|n]]]]; cbn [unpackCsub scons].
  - unfold Cv. rewrite tren_tren. reflexivity.
  - rewrite Cv_Ec. unfold Ev. rewrite tren_tren. reflexivity.
  - rewrite !errc_ren, !erre_ren, !Cv_Ec. unfold Ev. rewrite !tren_tren. reflexivity.
  - rewrite !erre_ren, !Cv_Ec. unfold Ev. rewrite !tren_tren. reflexivity.
  - cbn. reflexivity.
Qed.

Lemma I8 cs es Z1 Z2 c : tsubst (scons cs (scons es (scons Z1 (scons Z2 ρC)))) (Ec c) = tsubst (scons es (scons Z2 ρE)) (E c).
Proof.
  unfold Ec. rewrite tsubst_tren. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |].
  rewrite ece_SS. cbn [scons]. unfold ρC, ρE. rewrite evc_ece. reflexivity.
Qed.

Lemma I9 cs es C' : tsubst (scons cs (scons es ρC)) (Ec C') = tsubst (scons es ρE) (E C').
Proof.
  unfold Ec. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
  rewrite ece_S. cbn [scons]. unfold ρC, ρE. rewrite evc_ece. reflexivity.
Qed.

Lemma I10 kA k C' s : tsubst (unpackVsub (Ev s) (Cv s)) (Cv (subst (packI kA k) C')) = twk (Cv (inst1 C' s)).
Proof.
  rewrite Cv_inst1. unfold tinst3. unfold Cv. rewrite C_packI, tsubst_tren, tsubst_tsubst. unfold twk.
  rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity.
Qed.

Lemma I12 P0 P1 P2 B : tsubst (scons P2 (scons P1 (scons P0 (fun n => tV (S n))))) (Ev B) =
  tsubst (scons P1 (scons P0 (fun n => tV (S n)))) (tren (upr (upr evc)) (Ec B)).
Proof.
  unfold Ev, Ec. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
  rewrite eve_S, ece_S. cbn [scons upr]. rewrite evc_ece. reflexivity.
Qed.

Lemma I11 P0 P1 P2 B : tsubst (scons P2 (scons P1 (scons P0 (fun n => tV (S n))))) (Cv B) =
  tsubst (scons P1 (scons P0 tV)) (tren (upr (upr S)) (tren (upr (upr evc)) (C B))).
Proof.
  unfold Cv. rewrite !tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity.
Qed.

Lemma tsubst_S X : tsubst (fun n => tV (S n)) X = twk X.
Proof. unfold twk. rewrite tren_as_tsubst. reflexivity. Qed.

Section UnpackV.
  Context (q : nat) (G : ctx) (A B C' c s : tm) (kA k kC : kind) (HW : Pwfq q G) (Hq : q <= ph G) (Hq2 : 2 <= q)
    (VA : Vty q G A kA) (VB : Vty q (evar A kA :: G) B k)
    (Hcst : Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k)
    (VC : Vty q (evar (texists kA k A B) (kpi kA k) :: G) C' kC)
    (Tc : Tbody q (evar B k :: evar A kA :: G) c (subst (packI kA k) C') kC)
    (Hbody : Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
               (ren (Syntax.upr S) (subst (packI kA k) C')) kC)
    (Ts : Tbody q G s (texists kA k A B) (kpi kA k)).

  Lemma unpack_V : tty (ctxV G) (V (tunpack kA k kC A B C' c s))
    (Elv kC (Cv (inst1 C' s)) (Ev (tunpack kA k kC A B C' c s)) (Cv (tunpack kA k kC A B C' c s))).
  Proof.
    assert (Hq1 : 1 <= q) by lia.
    pose proof HW as (HwE & HwC & HwV & _). specialize (HwC Hq1). specialize (HwV Hq2).
    pose proof (unpack_E q G A B C' c s kA k kC HW VA Tc Ts) as HUE.
    pose proof (unpack_C q G A B C' c s kA k kC HW VA Tc Ts Hq1) as HUC.
    pose proof Ts as (_ & Es0 & Cs0 & Vs0). specialize (Cs0 Hq1). specialize (Vs0 Hq2).
    pose proof Tc as (_ & Ec0 & Cc0 & Vc0). specialize (Cc0 Hq1). specialize (Vc0 Hq2).
    pose proof (exists_typed q G A B kA k HW VA VB Hcst) as VX.
    pose proof (Vty_inst1 q G _ C' s _ kC HW VX VC Es0 (fun _ => Cs0)) as VCs.
    rewrite Ele_kpi in Es0. rewrite Elc_kpi in Cs0. rewrite Elv_kpi in Vs0.
    set (Γ := ctxV G) in *.
    set (F := Ev (texists kA k A B)).
    set (CB3 := tren (upr (upr evc)) (C B)).
    set (EB3 := tren (upr (upr evc)) (Ec B)).
    pose proof (eV_ty G _ _ _ HwV Es0) as HX. pose proof (vC_ty G _ _ _ HwV Cs0) as HY.
    pose proof (exists_V_unfold q G A B kA k Hq2 HW VA VB Hcst _ _ HX HY) as Hunf. fold CB3 in Hunf.
    set (Sig := exSig kA k (Ev A) (Cv A) CB3 (Ev s) (Cv s)) in *.
    pose proof (xu_EA q G A kA Hq2 HW VA) as HEA. pose proof (xu_CA q G A kA Hq2 HW VA) as HCA.
    pose proof (xu_B q G A B kA k Hq2 HW VA VB) as HB0. pose proof (xu_CB q G A B kA k Hq2 HW VA VB) as HCB0.
    pose proof (xu_c q G A B kA k Hq2 HW VA Hcst) as Hc0. pose proof (xu_F q G A B kA k Hq2 HW VA VB) as HF0.
    fold Γ F CB3 EB3 in HEA, HCA, HB0, HCB0, Hc0, HF0.
    assert (HSig : tty Γ Sig (tSort (TU (lvl kA)))).
    { unfold Sig. eapply (xv_sig Γ kA k (Ev A) (Cv A) F EB3 CB3); first [exact HwV | exact HEA | exact HCA | exact HF0 | exact HB0 | exact HCB0 | exact Hc0 | exact HX | exact HY]. }
    assert (Vs' : tty Γ (V s) (tSq Sig)) by (eapply T_conv; [exact Vs0 | exact Hunf]).
    (* the result type *)
    assert (HCE : tty Γ (Ev (inst1 C' s)) (codeTy kC)) by (apply eV_code; [exact HwV | exact (proj1 VCs)]).
    assert (HCP : tty Γ (Cv (inst1 C' s)) (PredTy kC (Ev (inst1 C' s)))) by (apply vC_pred; [exact HwV | exact (proj2 VCs Hq2)]).
    assert (HUEv : tty Γ (Ev (tunpack kA k kC A B C' c s)) (Ele kC (Ev (inst1 C' s)))) by (apply eV_ty; [exact HwV | exact HUE]).
    assert (HUCv : tty Γ (Cv (tunpack kA k kC A B C' c s)) (Elc kC (Ev (inst1 C' s)) (Ev (tunpack kA k kC A B C' c s))))
      by (apply vC_ty; [exact HwV | exact HUC]).
    assert (HP : tty Γ (Elv kC (Cv (inst1 C' s)) (Ev (tunpack kA k kC A B C' c s)) (Cv (tunpack kA k kC A B C' c s))) (tSort TS))
      by (apply (ty_Elv _ _ (Ev (inst1 C' s))); auto).
    rewrite V_unpack.
    eapply T_sqE with (A := Sig) (i := lvl kA); [exact HSig | exact HP | | exact Vs'].
    (* the body, under the witness *)
    set (Γw := Sig :: Γ).
    assert (HGw : twf Γw) by (eapply twf_cons; [exact HwV | exact HSig]).
    assert (Hw0 : tty Γw (tV 0) (exSig kA k (twk (Ev A)) (twk (Cv A)) (tren (upr (upr S)) CB3) (twk (Ev s)) (twk (Cv s)))).
    { eapply T_var'; [exact HGw |]. unfold Γw. cbn [tnth option_map]. unfold twk, Sig. rewrite exSig_ren. reflexivity. }
    destruct (xs_proj _ _ _ _ _ _ _ _ _ Hw0) as (P0 & P1 & P2 & P3).
    set (p0 := tFst (tV 0)) in *. set (p1 := tFst (tSnd (tV 0))) in *. set (p2 := tFst (tSnd (tSnd (tV 0)))) in *.
    assert (Hwk : sbs (fun n => tV (S n)) Γw Γ) by (apply (sbs_ren S); [exact HGw | apply rok_wk]).
    assert (Hwk2 : sbs (scons p1 (scons p0 (fun n => tV (S n)))) Γw (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)).
    { apply sbs_scons; [exact HGw | apply sbs_scons; [exact HGw | exact Hwk |] |].
      - rewrite tsubst_S. unfold twk. rewrite Ele_ren. exact P0.
      - rewrite Elc_sub. rewrite !tsubst_twk'. rewrite tsubst_S. exact P1. }
    pose proof (subst_eq _ _ _ _ _ _ HGw Hwk2 Hc0) as Hcw. rewrite codeTy_sub in Hcw.
    replace (tsubst (scons p1 (scons p0 (fun n => tV (S n)))) (twk (twk F))) with (twk F) in Hcw
      by (unfold twk; rewrite !tsubst_tren, tren_as_tsubst; apply tsubst_ext; intros; reflexivity).
    unfold EB3 in Hcw. rewrite <- I12 with (P2 := p2) in Hcw.
    assert (HXw : tty Γw (twk (Ev s)) (Ele k (twk F))) by (eapply T_wk'; [exact HX | exact HSig | unfold twk; apply Ele_ren]).
    assert (HYw : tty Γw (twk (Cv s)) (Elc k (twk F) (twk (Ev s)))) by (eapply T_wk'; [exact HY | exact HSig | unfold twk; apply Elc_ren]).
    set (σ3 := scons p2 (scons p1 (scons p0 (fun n => tV (S n))))) in *.
    assert (HsV : sbs (unpackVsub (Ev s) (Cv s)) Γw (ctxV (evar B k :: evar A kA :: G))).
    { cbn [ctxV]. unfold unpackVsub.
      apply sbs_scons; [exact HGw |..]; [apply sbs_scons; [exact HGw |..] |]; [apply sbs_scons; [exact HGw |..] | |];
        [apply sbs_scons; [exact HGw |..] | | |]; [apply sbs_scons; [exact HGw |..] | | | |];
        [apply sbs_scons; [exact HGw | exact Hwk |] | | | | |].
      - rewrite Ele_sub, tsubst_S. exact P0.
      - rewrite Elc_sub. unfold twk at 1. rewrite tsubst_tren, tsubst_S. exact P1.
      - rewrite Elv_sub. rewrite !tsubst_twk'. rewrite tsubst_S. exact P2.
      - rewrite Ele_sub. fold σ3. eapply T_conv; [exact HXw | apply (eq_Ele _ _ _ _ HGw), E_sym, Hcw].
      - rewrite Elc_sub. rewrite !tsubst_twk'. fold σ3.
        eapply T_conv; [exact HYw | apply eq_Elc; [exact HGw | apply E_sym, Hcw | apply E_refl, HXw]].
      - rewrite Elv_sub. rewrite !tsubst_twk'. fold σ3. cbn [tsubst scons].
        replace (tsubst (fun n => scons (twk (Cv s)) (scons (twk (Ev s)) σ3) (S (S n))) (Cv B)) with (tsubst σ3 (Cv B)) by reflexivity.
        rewrite I11. exact P3. }
    pose proof (subst_ty _ _ _ _ _ HGw HsV Vc0) as R.
    rewrite Elv_sub, I10, I1, I5 in R.
    eapply T_conv; [exact R |].
    (* the premise on the body, at the witness, in both layers *)
    assert (HρE : sbs ρE Γw (ctxE G)) by (apply (sbs_ren (fun n => S (eve n))); [exact HGw | exact (rok_comp _ _ _ _ _ (rok_eve G) (rok_wk _ _))]).
    assert (HρC : sbs ρC Γw (ctxC G)) by (apply (sbs_ren (fun n => S (evc n))); [exact HGw | exact (rok_comp _ _ _ _ _ (rok_evc G) (rok_wk _ _))]).
    pose proof (bcst_E q G A B C' c kA k kC HW VA VB Hbody Γw ρE (twk (Ev s)) p0 HGw HρE) as BE.
    rewrite !I3 in BE. specialize (BE ltac:(fold (Ev (texists kA k A B)) F; exact HXw) P0).
    pose proof (bcst_C q G A B C' c kA k kC HW VA VB Hbody Γw ρC (twk (Ev s)) (twk (Cv s)) p0 p1 Hq1 Hq HGw HρC) as BC.
    rewrite !I7 in BC. specialize (BC ltac:(exact HXw) ltac:(exact HYw) P0 P1).
    cbv zeta in BC. rewrite ?I7, I8, I9 in BC.
    fold (Ev A) in BE. rewrite <- (I2 kA k kC A B C' c s), <- (I4 C' s) in BE.
    rewrite <- (I2 kA k kC A B C' c s), <- (I4 C' s) in BC. rewrite <- (I6 kA k kC A B C' c s) in BC.
    match goal with |- teq _ _ (twk ?T) _ => change (twk T) with (tren S T) end. rewrite Elv_ren.
    change (tren S (Cv (inst1 C' s))) with (twk (Cv (inst1 C' s))).
    change (tren S (Ev (tunpack kA k kC A B C' c s))) with (twk (Ev (tunpack kA k kC A B C' c s))).
    change (tren S (Cv (tunpack kA k kC A B C' c s))) with (twk (Cv (tunpack kA k kC A B C' c s))).
    apply E_sym. eapply (eq_Elv _ _ (twk (Ev (inst1 C' s)))).
    - apply E_refl. eapply T_wk'; [exact HCP | exact HSig | unfold twk; apply PredTy_ren].
    - exact BE.
    - exact BC.
  Qed.
End UnpackV.

(** ** The soundness cases for [unpack] *)

Lemma s_unpack G A B C' c s kA k kC :
  Pisty G A kA -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Pisty (evar (texists kA k A B) (kpi kA k) :: G) C' kC ->
  Ptyp (evar B k :: evar A kA :: G) c (subst (packI kA k) C') kC ->
  Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
    (ren (Syntax.upr S) (subst (packI kA k) C')) kC ->
  Ptyp G s (texists kA k A B) (kpi kA k) ->
  Ptyp G (tunpack kA k kC A B C' c s) (inst1 C' s) kC.
Proof.
  intros IHA IHB IHc IHC IHcb IHbody IHs q Hq HW.
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof (exists_typed q G A B kA k HW VA VB IHc) as VX.
  pose proof (IHC q Hq (Pwfq_ext _ _ _ _ HW VX)) as VC.
  pose proof (IHcb q Hq (Pwfq_ext _ _ _ _ HW1 VB)) as Tc.
  pose proof (IHs q Hq HW) as Ts.
  pose proof Ts as (_ & Es & Cs & _).
  split; [exact (Vty_inst1 q G _ C' s _ kC HW VX VC Es Cs) |].
  split; [exact (unpack_E q G A B C' c s kA k kC HW VA Tc Ts) |].
  split; [intros Hq1; exact (unpack_C q G A B C' c s kA k kC HW VA Tc Ts Hq1) |].
  intros Hq2. exact (unpack_V q G A B C' c s kA k kC HW Hq Hq2 VA VB IHc VC Tc IHbody Ts).
Qed.

Lemma E_inst2 c a t : E (inst2 c a t) = tsubst (scons (E t) (scons (E a) tV)) (E c).
Proof. unfold inst2. rewrite E_subst. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma C_inst2 c a t : C (inst2 c a t) = tsubst (scons (C t) (scons (Ec t) (scons (C a) (scons (Ec a) tV)))) (C c).
Proof.
  unfold inst2. rewrite C_subst. apply tsubst_ext. intros [|[|[|[|m]]]]; try reflexivity.
  rewrite !s2_SS. apply SoundPi.s2_tvar.
Qed.

Lemma Ec_inst2 c a t : Ec (inst2 c a t) = tsubst (scons (C t) (scons (Ec t) (scons (C a) (scons (Ec a) tV)))) (Ec c).
Proof.
  unfold Ec at 1. rewrite E_inst2. unfold Ec. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
  intros [|[|n]]; [reflexivity | reflexivity |]. rewrite ece_SS. reflexivity.
Qed.

Lemma s_exists_beta G A B C' c a t kA k kC :
  Pisty G A kA -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Pisty (evar (texists kA k A B) (kpi kA k) :: G) C' kC ->
  Ptyp (evar B k :: evar A kA :: G) c (subst (packI kA k) C') kC ->
  Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
    (ren (Syntax.upr S) (subst (packI kA k) C')) kC ->
  Ptyp G a A kA -> Ptyp G t (inst1 B a) k ->
  Ptmeq G (tunpack kA k kC A B C' c (tpack kA k a t)) (inst2 c a t) (inst1 C' (tpack kA k a t)) kC.
Proof.
  intros IHA IHB IHc IHC IHcb IHbody IHa IHt q Hq HW.
  pose proof (s_unpack G A B C' c (tpack kA k a t) kA k kC IHA IHB IHc IHC IHcb IHbody
                (s_pack G A B a t kA k IHA IHB IHc IHa IHt) q Hq HW) as (VU & EU & CU & _).
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHB q Hq HW1) as VB.
  destruct (IHa q Hq HW) as (_ & Ea & Ca & _). destruct (IHt q Hq HW) as (_ & Et & Ct & _).
  pose proof (IHcb q Hq (Pwfq_ext _ _ _ _ HW1 VB)) as (_ & Ec0 & Cc0 & _).
  pose proof HW as (HwE & HwC & _).
  pose proof (inst_code q G A B kA k a HW VA IHc Ea) as Hcode.
  split; [exact VU |]. split.
  - (* erased layer *)
    assert (Hs : sbs (scons (E t) (scons (E a) tV)) (ctxE G) (ctxE (evar B k :: evar A kA :: G))).
    { cbn [ctxE]. apply sbs_scons; [exact HwE | apply sbs_scons; [exact HwE | apply sbs_id, HwE |] |].
      - rewrite tsubst_id. exact Ea.
      - rewrite Ele_sub. rewrite E_inst1 in Et. exact Et. }
    pose proof (subst_ty _ _ _ _ _ HwE Hs Ec0) as R. rewrite Ele_sub, E_packI, Epk_inst, <- E_inst2 in R.
    pose proof (bcst_E q G A B C' c kA k kC HW VA VB IHbody (ctxE G) tV (E t) (E a) HwE (sbs_id _ HwE)) as BE.
    rewrite !tsubst_id in BE.
    specialize (BE ltac:(eapply T_conv; [exact Et | apply (eq_Ele _ _ _ _ HwE), Hcode]) Ea).
    rewrite <- E_inst2 in BE.
    rewrite E_inst1 in EU |- *. change (E (tpack kA k a t)) with (E t) in EU |- *.
    split; [exact EU | split; [exact R | exact BE]].
  - (* contracted layer *)
    intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Ct Hq1). specialize (Cc0 Hq1). specialize (CU Hq1).
    pose proof (proj2 (embC _ HwC) _ _ _ Hcode) as HcC. rewrite codeTy_ren in HcC.
    assert (HEt : tty (ctxC G) (Ec t) (Ele k (Ec (inst1 B a)))) by (apply eC_ty; [exact HwC | exact Et]).
    assert (HEa : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; [exact HwC | exact Ea]).
    assert (Hs : sbs (scons (C t) (scons (Ec t) (scons (C a) (scons (Ec a) tV)))) (ctxC G) (ctxC (evar B k :: evar A kA :: G))).
    { eapply sbs_unpC; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact HEa |
        rewrite tsubst_id; exact Ca | rewrite <- Ec_inst1_sub; exact HEt | rewrite <- Ec_inst1_sub; exact Ct]. }
    pose proof (subst_ty _ _ _ _ _ HwC Hs Cc0) as R.
    rewrite Elc_sub, Ec_packI_sub, <- Ec_inst2, <- C_inst2 in R.
    assert (HEt' : tty (ctxC G) (Ec t) (Ele k (Ec (texists kA k A B)))) by (eapply T_conv; [exact HEt | apply (eq_Ele _ _ _ _ HwC), HcC]).
    assert (HCt' : tty (ctxC G) (C t) (Elc k (Ec (texists kA k A B)) (Ec t)))
      by (eapply T_conv; [exact Ct | apply eq_Elc; [exact HwC | exact HcC | apply E_refl, HEt]]).
    pose proof (bcst_C q G A B C' c kA k kC HW VA VB IHbody (ctxC G) tV (Ec t) (C t) (Ec a) (C a) Hq1 Hq HwC (sbs_id _ HwC)) as BC.
    rewrite !tsubst_id in BC. specialize (BC HEt' HCt' HEa Ca). cbv zeta in BC.
    rewrite <- C_inst2 in BC.
    rewrite Ec_inst1_sub in CU |- *. change (C (tpack kA k a t)) with (C t) in CU |- *. change (Ec (tpack kA k a t)) with (Ec t) in CU |- *.
    rewrite ?Ec_inst1_sub in R. change (C (tpack kA k a t)) with (C t) in R. change (Ec (tpack kA k a t)) with (Ec t) in R.
    rewrite Ec_unpack in CU |- *.
    split; [exact CU | split; [exact R | exact BC]].
Qed.

Lemma s_cong_unpack G A A' B B' C' C'' c c' s s' kA k kC :
  Ptyeq G A A' kA -> Ptyeq (evar A kA :: G) B B' k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyeq (fctx G A' kA) (Syntax.wk B') (ren (Syntax.upr S) B') k ->
  Ptyeq (evar (texists kA k A B) (kpi kA k) :: G) C' C'' kC ->
  Ptmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C') kC ->
  Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c) (ren (Syntax.upr (Syntax.upr S)) c)
    (ren (Syntax.upr S) (subst (packI kA k) C')) kC ->
  Ptmeq (bctx G A B kA k) (ren (Syntax.upr S) c') (ren (Syntax.upr (Syntax.upr S)) c')
    (ren (Syntax.upr S) (subst (packI kA k) C')) kC ->
  Ptmeq G s s' (texists kA k A B) (kpi kA k) ->
  Ptmeq G (tunpack kA k kC A B C' c s) (tunpack kA k kC A' B' C'' c' s') (inst1 C' s) kC.
Proof.
  intros IHA IHB IHc IHc' IHC IHcc IHb1 IHb2 IHs q Hq HW.
  destruct (IHA q Hq HW) as (VA & VA' & EAq & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. destruct (IHB q Hq HW1) as (VB & _).
  pose proof (exists_typed q G A B kA k HW VA VB IHc) as VX.
  destruct (IHC q Hq (Pwfq_ext _ _ _ _ HW VX)) as (VC & _).
  destruct (IHcc q Hq (Pwfq_ext _ _ _ _ HW1 VB)) as (VCp & (Ec1 & Ec2 & Ecq) & Ccs).
  destruct (IHs q Hq HW) as (_ & (Es1 & Es2 & Esq) & Css).
  pose proof HW as (HwE & HwC & _).
  split; [exact (Vty_inst1 q G _ C' s _ kC HW VX VC Es1 (fun H => proj1 (Css H))) |].
  pose proof VA as [EA _]. pose proof VB as [EB _].
  assert (HAs : tty (ctxE G) (Ele kA (E A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HEC : tty (Ele (kpi kA k) (E (texists kA k A B)) :: ctxE G) (E C') (codeTy kC)) by exact (proj1 VC).
  assert (HXs : tty (ctxE G) (Ele (kpi kA k) (E (texists kA k A B))) (tSort (TU (lvl (kpi kA k)))))
    by (apply ty_Ele; [exact HwE | exact (proj1 VX)]).
  split.
  - (* erased layer *)
    set (σ := scons (E s) (scons (erre kA (E A)) tV)). set (σ' := scons (E s') (scons (erre kA (E A')) tV)).
    assert (Herr : teq (ctxE G) (erre kA (E A)) (erre kA (E A')) (Ele kA (E A))) by (apply eq_erre; auto).
    assert (HB1 : teq (ctxE G) (tinst (E B) (erre kA (E A))) (tinst (E B) (erre kA (E A'))) (codeTy k)).
    { pose proof (E_func _ _ _ _ _ _ _ HAs EB Herr) as R. rewrite tinst_codeTy in R. exact R. }
    assert (Hs1 : sbs σ (ctxE G) (ctxE (evar B k :: evar A kA :: G))).
    { cbn [ctxE]. apply sbs_scons; [exact HwE | apply sbs_scons; [exact HwE | apply sbs_id, HwE |] |].
      - rewrite tsubst_id. apply ty_erre; auto.
      - rewrite Ele_sub. rewrite Ele_kpi in Es1. exact Es1. }
    assert (Hs2 : sbs σ' (ctxE G) (ctxE (evar B k :: evar A kA :: G))).
    { cbn [ctxE]. apply sbs_scons; [exact HwE | apply sbs_scons; [exact HwE | apply sbs_id, HwE |] |].
      - rewrite tsubst_id. eapply T_conv; [apply ty_erre; [exact HwE | exact (proj1 VA')] | apply (eq_Ele _ _ _ _ HwE), E_sym, EAq].
      - rewrite Ele_sub. rewrite Ele_kpi in Es2. eapply T_conv; [exact Es2 | apply (eq_Ele _ _ _ _ HwE), HB1]. }
    assert (Hq' : seqs σ σ' (ctxE G) (ctxE (evar B k :: evar A kA :: G))).
    { cbn [ctxE]. apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwE |] |].
      - rewrite tsubst_id. exact Herr.
      - rewrite Ele_sub. rewrite Ele_kpi in Esq. exact Esq. }
    pose proof (subst_ty _ _ _ _ _ HwE Hs1 Ec1) as R1. unfold σ in R1. rewrite Ele_sub, E_packI, Epk_inst in R1.
    pose proof (subst_ty _ _ _ _ _ HwE Hs2 Ec2) as R2. unfold σ' in R2. rewrite Ele_sub, E_packI, Epk_inst in R2.
    pose proof (E_trans _ _ _ _ _ (subst_eq _ _ _ _ _ _ HwE Hs1 Ecq) (func_ty _ _ _ _ _ _ HwE Hs1 Hs2 Hq' Ec2)) as Q.
    unfold σ in Q. rewrite Ele_sub, E_packI, Epk_inst in Q.
    assert (HC1 : teq (ctxE G) (tinst (E C') (E s')) (tinst (E C') (E s)) (codeTy kC)).
    { pose proof (E_func _ _ _ _ _ _ _ HXs HEC (E_sym _ _ _ _ Esq)) as R. rewrite tinst_codeTy in R. exact R. }
    rewrite E_inst1. cbn [E]. fold σ σ'.
    split; [exact R1 | split; [eapply T_conv; [exact R2 | apply (eq_Ele _ _ _ _ HwE), HC1] | exact Q]].
  - (* contracted layer *)
    intros Hq1. specialize (HwC Hq1). destruct (Ccs Hq1) as (Cc1 & Cc2 & Ccq). destruct (Css Hq1) as (Cs1 & Cs2 & Csq).
    rewrite Elc_kpi in Cs1, Cs2, Csq. rewrite Ele_kpi in Es1, Es2, Esq.
    assert (HEA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (HEA' : tty (ctxC G) (Ec A') (codeTy kA)) by (apply eC_code; [auto | exact (proj1 VA')]).
    assert (HEAq : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
    set (erc := erre kA (Ec A)). set (crc := errc kA (Ec A) erc).
    set (erc' := erre kA (Ec A')). set (crc' := errc kA (Ec A') erc').
    assert (Herc : tty (ctxC G) erc (Ele kA (Ec A))) by (apply ty_erre; auto).
    assert (Hcrc : tty (ctxC G) crc (Elc kA (Ec A) erc)) by (apply ty_errc; auto).
    assert (Herq : teq (ctxC G) erc erc' (Ele kA (Ec A))) by (apply eq_erre; auto).
    assert (Hcrq : teq (ctxC G) crc crc' (Elc kA (Ec A) erc)) by (apply eq_errc; auto).
    assert (Herc' : tty (ctxC G) erc' (Ele kA (Ec A)))
      by (eapply T_conv; [apply ty_erre; [exact HwC | exact HEA'] | apply (eq_Ele _ _ _ _ HwC), E_sym, HEAq]).
    assert (Hcrc' : tty (ctxC G) crc' (Elc kA (Ec A) erc')).
    { eapply T_conv; [apply ty_errc; [exact HwC | exact HEA' | apply ty_erre; auto] |].
      apply eq_Elc; [exact HwC | apply E_sym, HEAq | apply E_refl, ty_erre; auto]. }
    (* the code of [B] at the two error points *)
    assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); auto).
    pose proof (eC_code (evar A kA :: G) B k HwC1 EB) as HEB. cbn [ctxC] in HEB.
    assert (Hs2a : sbs (scons crc (scons erc tV)) (ctxC G) (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G)).
    { apply sbs_scons; [exact HwC | apply sbs_scons; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact Herc] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Hcrc. }
    assert (Hs2b : sbs (scons crc' (scons erc' tV)) (ctxC G) (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G)).
    { apply sbs_scons; [exact HwC | apply sbs_scons; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact Herc'] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Hcrc'. }
    assert (Hq2a : seqs (scons crc (scons erc tV)) (scons crc' (scons erc' tV)) (ctxC G) (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G)).
    { apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwC | rewrite tsubst_id; exact Herq] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Hcrq. }
    pose proof (func_ty _ _ _ _ _ _ HwC Hs2a Hs2b Hq2a HEB) as HBq. rewrite codeTy_sub in HBq.
    assert (HBe : tsubst (scons crc (scons erc tV)) (Ec B) = Ec (texists kA k A B))
      by (change (scons crc (scons erc tV)) with (errsub kA (Ec A)); rewrite errsub_Ec; reflexivity).
    rewrite HBe in HBq.
    set (σ := scons (C s) (scons (Ec s) (scons crc (scons erc tV)))).
    set (σ' := scons (C s') (scons (Ec s') (scons crc' (scons erc' tV)))).
    assert (HEs1 : tty (ctxC G) (Ec s) (Ele k (Ec (texists kA k A B)))) by (apply eC_ty; auto).
    assert (HEs2 : tty (ctxC G) (Ec s') (Ele k (Ec (texists kA k A B)))) by (apply eC_ty; auto).
    assert (HEsq : teq (ctxC G) (Ec s) (Ec s') (Ele k (Ec (texists kA k A B)))).
    { unfold Ec. rewrite <- Ele_ren. apply (proj2 (embC G HwC)). exact Esq. }
    assert (Hs1 : sbs σ (ctxC G) (ctxC (evar B k :: evar A kA :: G))).
    { eapply sbs_unpC; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact Herc | rewrite tsubst_id; exact Hcrc | |];
        rewrite HBe; [exact HEs1 | exact Cs1]. }
    assert (Hs2 : sbs σ' (ctxC G) (ctxC (evar B k :: evar A kA :: G))).
    { eapply sbs_unpC; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact Herc' | rewrite tsubst_id; exact Hcrc' | |].
      - eapply T_conv; [exact HEs2 | apply (eq_Ele _ _ _ _ HwC), HBq].
      - eapply T_conv; [exact Cs2 | apply eq_Elc; [exact HwC | exact HBq | apply E_refl, HEs2]]. }
    assert (Hq' : seqs σ σ' (ctxC G) (ctxC (evar B k :: evar A kA :: G))).
    { cbn [ctxC]. apply seqs_scons; [apply seqs_scons; [apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwC |] |] |] |].
      - rewrite Ele_sub, tsubst_id. exact Herq.
      - rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Hcrq.
      - rewrite Ele_sub. rewrite <- HBe in HEsq. exact HEsq.
      - rewrite Elc_sub. unfold twk. rewrite tsubst_tren. rewrite <- HBe in Csq. exact Csq. }
    pose proof (subst_ty _ _ _ _ _ HwC Hs1 Cc1) as R1. rewrite Elc_sub in R1. unfold σ in R1. rewrite Ec_packI_sub in R1.
    pose proof (subst_ty _ _ _ _ _ HwC Hs2 Cc2) as R2. rewrite Elc_sub in R2. unfold σ' in R2. rewrite Ec_packI_sub in R2.
    assert (HwCx : twf (ctxC (evar B k :: evar A kA :: G))) by (destruct (Pwfq_ext _ _ _ _ HW1 VB) as (_ & H & _); auto).
    pose proof (proj2 (embC _ HwCx) _ _ _ Ecq) as Ecq'. rewrite Ele_ren in Ecq'.
    pose proof (subst_eq _ _ _ _ _ _ HwC Hs1 Ecq') as EcqS. rewrite Ele_sub in EcqS.
    pose proof (subst_eq _ _ _ _ _ _ HwC Hs1 Ccq) as F1. rewrite Elc_sub in F1.
    pose proof (func_ty _ _ _ _ _ _ HwC Hs1 Hs2 Hq' Cc2) as F2. rewrite Elc_sub in F2.
    assert (HcodeP : tty (ctxC G) (tsubst σ (Ec (subst (packI kA k) C'))) (codeTy kC)).
    { rewrite <- (codeTy_sub σ). exact (subst_ty _ _ _ _ _ HwC Hs1 (eC_code _ _ _ HwCx (proj1 VCp))). }
    assert (Ht : teq (ctxC G) (Elc kC (tsubst σ (Ec (subst (packI kA k) C'))) (tsubst σ (Ec c')))
                   (Elc kC (tsubst σ (Ec (subst (packI kA k) C'))) (tsubst σ (Ec c))) (tSort (TU (lvl kC))))
      by (apply eq_Elc; [exact HwC | apply E_refl, HcodeP | apply E_sym; exact EcqS]).
    pose proof (E_trans _ _ _ _ _ F1 (E_conv _ _ _ _ _ _ F2 Ht)) as Q.
    unfold σ in Q. rewrite Ec_packI_sub in Q.
    (* the codes and the erased parts of the two results *)
    pose proof VC as [_ HCC].
    assert (HwCX : twf (ctxC (evar (texists kA k A B) (kpi kA k) :: G))) by (destruct (Pwfq_ext _ _ _ _ HW VX) as (_ & H & _); auto).
    pose proof (eC_code _ C' kC HwCX (proj1 VC)) as HECC. cbn [ctxC] in HECC. rewrite !Ele_kpi, !Elc_kpi in HECC.
    assert (Hs3a : sbs (scons (C s) (scons (Ec s) tV)) (ctxC G) (Elc k (twk (Ec (texists kA k A B))) (tV 0) :: Ele k (Ec (texists kA k A B)) :: ctxC G)).
    { apply sbs_scons; [exact HwC | apply sbs_scons; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact HEs1] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Cs1. }
    assert (Hs3b : sbs (scons (C s') (scons (Ec s') tV)) (ctxC G) (Elc k (twk (Ec (texists kA k A B))) (tV 0) :: Ele k (Ec (texists kA k A B)) :: ctxC G)).
    { apply sbs_scons; [exact HwC | apply sbs_scons; [exact HwC | apply sbs_id, HwC | rewrite tsubst_id; exact HEs2] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Cs2. }
    assert (Hq3 : seqs (scons (C s) (scons (Ec s) tV)) (scons (C s') (scons (Ec s') tV)) (ctxC G)
                    (Elc k (twk (Ec (texists kA k A B))) (tV 0) :: Ele k (Ec (texists kA k A B)) :: ctxC G)).
    { apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwC | rewrite tsubst_id; exact HEsq] |].
      rewrite Elc_sub. unfold twk. rewrite tsubst_tren, tsubst_id. exact Csq. }
    pose proof (func_ty _ _ _ _ _ _ HwC Hs3a Hs3b Hq3 HECC) as HCq. rewrite codeTy_sub in HCq.
    rewrite Ec_inst1_sub, !Ec_unpack. unfold unpackCsub. fold erc crc erc' crc'. fold σ σ'.
    assert (HEc2 : tty (ctxC G) (tsubst σ' (Ec c')) (Ele kC (tsubst (scons (C s') (scons (Ec s') tV)) (Ec C')))).
    { pose proof (eC_ty _ _ _ _ HwCx Ec2) as H. pose proof (subst_ty _ _ _ _ _ HwC Hs2 H) as H'.
      rewrite Ele_sub in H'. unfold σ' in H'. rewrite Ec_packI_sub in H'. exact H'. }
    split; [exact R1 | split; [eapply T_conv; [exact R2 | apply eq_Elc; [exact HwC | apply E_sym, HCq | apply E_refl, HEc2]] | exact Q]].
Qed.
