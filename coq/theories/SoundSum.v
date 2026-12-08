(** * Soundness of sums. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

(** ** Target-level helpers *)

Lemma su_p0 t : tren (plus 0) t = t.
Proof. rewrite <- (tren_id' t) at 2. apply tren_ext. reflexivity. Qed.

Lemma su_s0 n a t : tsubst (scons a tV) (tren (plus (S n)) t) = tren (plus n) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.
Lemma su_s1 n a t : tsubst (ups (scons a tV)) (tren (plus (S (S n))) t) = tren (plus (S n)) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.
Lemma su_t1 n x y t : tsubst (ups (scons y (scons x tV))) (tren (plus (S (S (S n)))) t) = tren (plus (S n)) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.
Lemma su_t2 n x y t : tsubst (ups (ups (scons y (scons x tV)))) (tren (plus (S (S (S (S n))))) t) = tren (plus (S (S n))) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.
Lemma su_sl n t : tsubst sinl (tren (plus (S n)) t) = tren (plus (S n)) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.
Lemma su_sr n t : tsubst sinr (tren (plus (S n)) t) = tren (plus (S n)) t.
Proof. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros m. reflexivity. Qed.

Lemma su_wkp n Γ Δ t T T' : twf Δ -> rok (plus n) Γ Δ -> tty Γ t T -> tren (plus n) T = T' -> tty Δ (tren (plus n) t) T'.
Proof. intros HD Hr Ht <-. eapply ty_renp; eauto. Qed.

Lemma su_case G A B P l r x s j T : tty G A (tSort (TU j)) -> tty G B (tSort (TU j)) -> tty (tSum A B :: G) P (tSort s) ->
  tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) -> tty G x (tSum A B) -> tinst P x = T ->
  tty G (tCase P l r x) T.
Proof. intros H1 H2 H3 H4 H5 H6 <-. exact (T_case G A B P l r x s j H1 H2 H3 H4 H5 H6). Qed.

Lemma su_case_inl G A B P l r a s j u T : tty G A (tSort (TU j)) -> tty G B (tSort (TU j)) -> tty (tSum A B :: G) P (tSort s) ->
  tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) -> tty G a A -> tinst l a = u -> tinst P (tInl a) = T ->
  teq G (tCase P l r (tInl a)) u T.
Proof. intros H1 H2 H3 H4 H5 H6 <- <-. exact (E_case_inl G A B P l r a s j H1 H3 H4 H5 H6 H2). Qed.

Lemma su_case_inr G A B P l r a s j u T : tty G A (tSort (TU j)) -> tty G B (tSort (TU j)) -> tty (tSum A B :: G) P (tSort s) ->
  tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) -> tty G a B -> tinst r a = u -> tinst P (tInr a) = T ->
  teq G (tCase P l r (tInr a)) u T.
Proof. intros H1 H2 H3 H4 H5 H6 <- <-. exact (E_case_inr G A B P l r a s j H2 H3 H4 H5 H6 H1). Qed.

Lemma su_beta G A b B a s u T : tty G A (tSort s) -> tty (A :: G) b B -> tty G a A -> tinst b a = u -> tinst B a = T ->
  teq G (tApp (tLam b) a) u T.
Proof. intros H1 H2 H3 <- <-. eapply E_beta; eauto. Qed.

Ltac su_v := eapply T_var'; [assumption | cbn [tnth option_map]; f_equal; unfold twk, cE, cC, ce0, cc0; cbn [tren];
  rewrite ?tren_tren; reflexivity].

(** ** The erased code of a relevant sum *)

Section SumT.
  Context (i : nat).
  Local Notation k := (kT i).

  Definition su_F X Y := tCase (tSort (TU i)) (tApp (cC (tren (plus 2) X)) (tV 0)) (tApp (cC (tren (plus 2) Y)) (tV 0)) (tV 0).
  Lemma su_CF_eq X Y : sumCF k X Y = tLam (su_F X Y). Proof. reflexivity. Qed.

  Definition su_c X Y := tCase (tApp (tren (plus 2) (sumCF k X Y)) (tV 0))
    (tApp (cc0 (tren (plus 2) X)) (tV 0)) (tApp (cc0 (tren (plus 2) Y)) (tV 0)) (tV 0).
  Lemma su_sumE_T X Y : sumE k X Y = mkT (tSum (cE X) (cE Y)) (tInl (ce0 X)) (sumCF k X Y) (tLam (su_c X Y)).
  Proof. reflexivity. Qed.

  Lemma su_ty_S Δ X Y : tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ (tSum (cE X) (cE Y)) (tSort (TU i)).
  Proof. intros. apply T_sum; eapply ty_cE; eauto. Qed.

  Lemma su_brl Δ X : twf Δ -> tty Δ X (TCodeTy i) -> tty (cE X :: Δ) (tApp (cC (tren (plus 1) X)) (tV 0)) (tSort (TU i)).
  Proof.
    intros HD HX. assert (H1 : twf (cE X :: Δ)) by (eapply twf_cons; [exact HD | eapply ty_cE; exact HX]).
    apply (ty_appC _ i); [eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity] | su_v].
  Qed.

  Lemma su_ty_F Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty (tSum (cE X) (cE Y) :: Δ) (su_F X Y) (tSort (TU i)).
  Proof.
    intros HD HX HY. pose proof (su_ty_S Δ X Y HX HY) as HS.
    assert (H1 : twf (tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; eauto).
    assert (X1 : tty (tSum (cE X) (cE Y) :: Δ) (tren (plus 1) X) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity]).
    assert (Y1 : tty (tSum (cE X) (cE Y) :: Δ) (tren (plus 1) Y) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HY | reflexivity]).
    unfold su_F. eapply (su_case _ (cE (tren (plus 1) X)) (cE (tren (plus 1) Y)) _ _ _ _ (TU (S i)) i).
    - eapply ty_cE; exact X1.
    - eapply ty_cE; exact Y1.
    - apply T_sortU. eapply twf_cons; [exact H1 | apply su_ty_S; eauto].
    - pose proof (su_brl _ _ H1 X1) as H. rewrite tren_tren in H. exact H.
    - pose proof (su_brl _ _ H1 Y1) as H. rewrite tren_tren in H. exact H.
    - su_v.
    - reflexivity.
  Qed.

  Lemma su_ty_CF Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ (sumCF k X Y) (tPi (tSum (cE X) (cE Y)) (tSort (TU i))).
  Proof. intros HD HX HY. rewrite su_CF_eq. eapply T_lam; [apply su_ty_S; eauto | apply su_ty_F; auto]. Qed.

  Lemma su_F_inl Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE X) ->
    teq Δ (tinst (su_F X Y) (tInl a)) (tApp (cC X) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha.
    replace (tinst (su_F X Y) (tInl a)) with
      (tCase (tSort (TU i)) (tApp (cC (tren (plus 1) X)) (tV 0)) (tApp (cC (tren (plus 1) Y)) (tV 0)) (tInl a))
      by (unfold su_F, tinst, cC; cbn [tsubst]; rewrite !su_s1; reflexivity).
    eapply (su_case_inl _ (cE X) (cE Y) _ _ _ _ (TU (S i)) i).
    - eapply ty_cE; exact HX.
    - eapply ty_cE; exact HY.
    - apply T_sortU. eapply twf_cons; [exact HD | apply su_ty_S; eauto].
    - apply su_brl; auto.
    - apply su_brl; auto.
    - exact Ha.
    - unfold tinst, cC. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
    - reflexivity.
  Qed.

  Lemma su_F_inr Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE Y) ->
    teq Δ (tinst (su_F X Y) (tInr a)) (tApp (cC Y) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha.
    replace (tinst (su_F X Y) (tInr a)) with
      (tCase (tSort (TU i)) (tApp (cC (tren (plus 1) X)) (tV 0)) (tApp (cC (tren (plus 1) Y)) (tV 0)) (tInr a))
      by (unfold su_F, tinst, cC; cbn [tsubst]; rewrite !su_s1; reflexivity).
    eapply (su_case_inr _ (cE X) (cE Y) _ _ _ _ (TU (S i)) i).
    - eapply ty_cE; exact HX.
    - eapply ty_cE; exact HY.
    - apply T_sortU. eapply twf_cons; [exact HD | apply su_ty_S; eauto].
    - apply su_brl; auto.
    - apply su_brl; auto.
    - exact Ha.
    - unfold tinst, cC. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
    - reflexivity.
  Qed.

  Lemma su_CF_inl Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE X) ->
    teq Δ (tApp (sumCF k X Y) (tInl a)) (tApp (cC X) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha. rewrite su_CF_eq. eapply E_trans; [| apply (su_F_inl Δ X Y a); auto].
    eapply (su_beta _ (tSum (cE X) (cE Y))); [apply su_ty_S; eauto | apply su_ty_F; auto | | reflexivity | reflexivity].
    eapply T_inl; [exact Ha | eapply ty_cE; exact HY].
  Qed.

  Lemma su_CF_inr Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE Y) ->
    teq Δ (tApp (sumCF k X Y) (tInr a)) (tApp (cC Y) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha. rewrite su_CF_eq. eapply E_trans; [| apply (su_F_inr Δ X Y a); auto].
    eapply (su_beta _ (tSum (cE X) (cE Y))); [apply su_ty_S; eauto | apply su_ty_F; auto | | reflexivity | reflexivity].
    eapply T_inr; [exact Ha | eapply ty_cE; exact HX].
  Qed.

  Lemma su_ty_c0 Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ (tLam (su_c X Y)) (tPi (tSum (cE X) (cE Y)) (tApp (twk (sumCF k X Y)) (tV 0))).
  Proof.
    intros HD HX HY. pose proof (su_ty_S Δ X Y HX HY) as HS.
    assert (H1 : twf (tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; eauto).
    assert (X1 : tty (tSum (cE X) (cE Y) :: Δ) (tren (plus 1) X) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity]).
    assert (Y1 : tty (tSum (cE X) (cE Y) :: Δ) (tren (plus 1) Y) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HY | reflexivity]).
    assert (H2l : twf (cE (tren (plus 1) X) :: tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; [exact H1 | eapply ty_cE; exact X1]).
    assert (H2r : twf (cE (tren (plus 1) Y) :: tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; [exact H1 | eapply ty_cE; exact Y1]).
    assert (H2s : twf (tSum (cE (tren (plus 1) X)) (cE (tren (plus 1) Y)) :: tSum (cE X) (cE Y) :: Δ))
      by (eapply twf_cons; [exact H1 | apply su_ty_S; eauto]).
    eapply T_lam; [exact HS |]. unfold su_c.
    eapply (su_case _ (cE (tren (plus 1) X)) (cE (tren (plus 1) Y)) _ _ _ _ (TU i) i).
    - eapply ty_cE; exact X1.
    - eapply ty_cE; exact Y1.
    - eapply T_app'; [eapply su_wkp; [exact H2s | rokp | apply su_ty_CF; eauto | reflexivity] | su_v | reflexivity].
    - cbn [tsubst]. rewrite su_sl, sumCF_ren. unfold sinl; cbn [scons].
      assert (X2 : tty (cE (tren (plus 1) X) :: tSum (cE X) (cE Y) :: Δ) (tren (plus 2) X) (TCodeTy i))
        by (eapply su_wkp; [exact H2l | rokp | exact HX | reflexivity]).
      assert (Y2 : tty (cE (tren (plus 1) X) :: tSum (cE X) (cE Y) :: Δ) (tren (plus 2) Y) (TCodeTy i))
        by (eapply su_wkp; [exact H2l | rokp | exact HY | reflexivity]).
      eapply T_conv; [apply (ty_appc0 _ i); [exact X2 | su_v] |].
      apply E_sym. apply su_CF_inl; [exact H2l | exact X2 | exact Y2 | su_v].
    - cbn [tsubst]. rewrite su_sr, sumCF_ren. unfold sinr; cbn [scons].
      assert (X2 : tty (cE (tren (plus 1) Y) :: tSum (cE X) (cE Y) :: Δ) (tren (plus 2) X) (TCodeTy i))
        by (eapply su_wkp; [exact H2r | rokp | exact HX | reflexivity]).
      assert (Y2 : tty (cE (tren (plus 1) Y) :: tSum (cE X) (cE Y) :: Δ) (tren (plus 2) Y) (TCodeTy i))
        by (eapply su_wkp; [exact H2r | rokp | exact HY | reflexivity]).
      eapply T_conv; [apply (ty_appc0 _ i); [exact Y2 | su_v] |].
      apply E_sym. apply su_CF_inr; [exact H2r | exact X2 | exact Y2 | su_v].
    - su_v.
    - unfold tinst. cbn [tsubst]. rewrite su_s0. reflexivity.
  Qed.

  Lemma su_ty_e0 Δ X Y : tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ (tInl (ce0 X)) (tSum (cE X) (cE Y)).
  Proof. intros HX HY. eapply T_inl; [eapply ty_ce0; eauto | eapply ty_cE; exact HY]. Qed.

  Lemma su_ty_sumE_T Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ (sumE k X Y) (TCodeTy i).
  Proof.
    intros HD HX HY. pose proof (su_ty_S Δ X Y HX HY). pose proof (su_ty_e0 Δ X Y HX HY).
    pose proof (su_ty_CF Δ X Y HD HX HY). pose proof (su_ty_c0 Δ X Y HD HX HY).
    rewrite su_sumE_T. apply ty_mkT; assumption.
  Qed.

  Lemma su_EleT Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    teq Δ (cE (sumE k X Y)) (tSum (cE X) (cE Y)) (tSort (TU i)).
  Proof.
    intros HD HX HY. pose proof (su_ty_S Δ X Y HX HY). pose proof (su_ty_e0 Δ X Y HX HY).
    pose proof (su_ty_CF Δ X Y HD HX HY). pose proof (su_ty_c0 Δ X Y HD HX HY).
    rewrite su_sumE_T. apply eq_cE_mkT; assumption.
  Qed.

  Lemma su_ElcT_inl Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE X) ->
    teq Δ (tApp (cC (sumE k X Y)) (tInl a)) (tApp (cC X) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha. pose proof (su_ty_S Δ X Y HX HY). pose proof (su_ty_e0 Δ X Y HX HY).
    pose proof (su_ty_CF Δ X Y HD HX HY). pose proof (su_ty_c0 Δ X Y HD HX HY).
    eapply E_trans; [| apply (su_CF_inl Δ X Y a); auto].
    rewrite su_sumE_T. eapply C_app'; [apply (eq_cC_mkT _ i); assumption | | reflexivity].
    apply E_refl. eapply T_inl; [exact Ha | eapply ty_cE; exact HY].
  Qed.

  Lemma su_ElcT_inr Δ X Y a : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ a (cE Y) ->
    teq Δ (tApp (cC (sumE k X Y)) (tInr a)) (tApp (cC Y) a) (tSort (TU i)).
  Proof.
    intros HD HX HY Ha. pose proof (su_ty_S Δ X Y HX HY). pose proof (su_ty_e0 Δ X Y HX HY).
    pose proof (su_ty_CF Δ X Y HD HX HY). pose proof (su_ty_c0 Δ X Y HD HX HY).
    eapply E_trans; [| apply (su_CF_inr Δ X Y a); auto].
    rewrite su_sumE_T. eapply C_app'; [apply (eq_cC_mkT _ i); assumption | | reflexivity].
    apply E_refl. eapply T_inr; [exact Ha | eapply ty_cE; exact HX].
  Qed.

  (** The validity predicate of a relevant sum. *)
  Definition su_Mo n X Y := tPi (tApp (tren (plus n) (sumCF k X Y)) (tV 0)) (tSort TS).
  Definition su_lb n P := tLam (tApp2 (tren (plus n) P) (tV 1) (tV 0)).
  Lemma su_sumC_T X Y P Q : sumC k X Y P Q = tLam (tLam (tApp (tCase (su_Mo 3 X Y) (su_lb 4 P) (su_lb 4 Q) (tV 1)) (tV 0))).
  Proof. reflexivity. Qed.

  Lemma su_ty_Mo Δ X Y : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty (tSum (cE X) (cE Y) :: Δ) (su_Mo 1 X Y) (tSort (TU i)).
  Proof.
    intros HD HX HY. assert (H1 : twf (tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; [exact HD | apply su_ty_S; eauto]).
    unfold su_Mo. eapply B_piU; [exact H1 | | apply le_n | intros H2; eapply ty_lift; [apply T_sortS, H2 | lia]].
    eapply T_app'; [eapply su_wkp; [exact H1 | rokp | apply su_ty_CF; eauto | reflexivity] | su_v | reflexivity].
  Qed.

  Lemma su_ty_lb Δ X Y P : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ P (PredTy k X) ->
    tty (cE X :: Δ) (su_lb 2 P) (tsubst sinl (su_Mo 1 X Y)).
  Proof.
    intros HD HX HY HP. unfold su_Mo. cbn [tsubst]. rewrite su_sl, sumCF_ren. unfold sinl; cbn [scons].
    assert (H1 : twf (cE X :: Δ)) by (eapply twf_cons; [exact HD | eapply ty_cE; exact HX]).
    assert (X1 : tty (cE X :: Δ) (tren (plus 1) X) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity]).
    assert (Y1 : tty (cE X :: Δ) (tren (plus 1) Y) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HY | reflexivity]).
    pose proof (su_brl Δ X HD HX) as HB.
    assert (H2 : twf (tApp (cC (tren (plus 1) X)) (tV 0) :: cE X :: Δ)) by (eapply twf_cons; eauto).
    eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HB | apply E_sym, su_CF_inl; [exact H1 | exact X1 | exact Y1 | su_v] |
                                                            apply E_refl, T_sortS, H2]].
    unfold su_lb. eapply T_lam; [exact HB |].
    change (tApp2 (tren (plus 2) P) (tV 1) (tV 0)) with (Elv k (tren (plus 2) P) (tV 1) (tV 0)).
    apply (ty_Elv _ k (tren (plus 2) X)); [exact H2 | eapply su_wkp; [exact H2 | rokp | exact HX | reflexivity] |
      eapply su_wkp; [exact H2 | rokp | exact HP | apply PredTy_ren] | su_v | su_v].
  Qed.

  Lemma su_ty_rb Δ X Y Q : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) -> tty Δ Q (PredTy k Y) ->
    tty (cE Y :: Δ) (su_lb 2 Q) (tsubst sinr (su_Mo 1 X Y)).
  Proof.
    intros HD HX HY HQ. unfold su_Mo. cbn [tsubst]. rewrite su_sr, sumCF_ren. unfold sinr; cbn [scons].
    assert (H1 : twf (cE Y :: Δ)) by (eapply twf_cons; [exact HD | eapply ty_cE; exact HY]).
    assert (X1 : tty (cE Y :: Δ) (tren (plus 1) X) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity]).
    assert (Y1 : tty (cE Y :: Δ) (tren (plus 1) Y) (TCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HY | reflexivity]).
    pose proof (su_brl Δ Y HD HY) as HB.
    assert (H2 : twf (tApp (cC (tren (plus 1) Y)) (tV 0) :: cE Y :: Δ)) by (eapply twf_cons; eauto).
    eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HB | apply E_sym, su_CF_inr; [exact H1 | exact X1 | exact Y1 | su_v] |
                                                            apply E_refl, T_sortS, H2]].
    unfold su_lb. eapply T_lam; [exact HB |].
    change (tApp2 (tren (plus 2) Q) (tV 1) (tV 0)) with (Elv k (tren (plus 2) Q) (tV 1) (tV 0)).
    apply (ty_Elv _ k (tren (plus 2) Y)); [exact H2 | eapply su_wkp; [exact H2 | rokp | exact HY | reflexivity] |
      eapply su_wkp; [exact H2 | rokp | exact HQ | apply PredTy_ren] | su_v | su_v].
  Qed.

  Lemma su_ty_Cbody Δ X Y P Q : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) ->
    tty (su_F X Y :: tSum (cE X) (cE Y) :: Δ) (tApp (tCase (su_Mo 3 X Y) (su_lb 4 P) (su_lb 4 Q) (tV 1)) (tV 0)) (tSort TS).
  Proof.
    intros HD HX HY HP HQ. pose proof (su_ty_S Δ X Y HX HY) as HS.
    assert (H1 : twf (tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; eauto).
    pose proof (su_ty_F Δ X Y HD HX HY) as HF.
    assert (H2 : twf (su_F X Y :: tSum (cE X) (cE Y) :: Δ)) by (eapply twf_cons; eauto).
    set (Δ2 := su_F X Y :: tSum (cE X) (cE Y) :: Δ) in *.
    assert (X2 : tty Δ2 (tren (plus 2) X) (TCodeTy i)) by (eapply su_wkp; [exact H2 | rokp | exact HX | reflexivity]).
    assert (Y2 : tty Δ2 (tren (plus 2) Y) (TCodeTy i)) by (eapply su_wkp; [exact H2 | rokp | exact HY | reflexivity]).
    assert (P2 : tty Δ2 (tren (plus 2) P) (PredTy k (tren (plus 2) X))) by (eapply su_wkp; [exact H2 | rokp | exact HP | apply PredTy_ren]).
    assert (Q2 : tty Δ2 (tren (plus 2) Q) (PredTy k (tren (plus 2) Y))) by (eapply su_wkp; [exact H2 | rokp | exact HQ | apply PredTy_ren]).
    assert (HMo : su_Mo 1 (tren (plus 2) X) (tren (plus 2) Y) = su_Mo 3 X Y)
      by (unfold su_Mo; rewrite !sumCF_ren, !tren_tren; reflexivity).
    eapply (T_app' _ _ _ (tApp (tren (plus 2) (sumCF k X Y)) (tV 1)) (tSort TS)); [| | reflexivity].
    - eapply (su_case _ (cE (tren (plus 2) X)) (cE (tren (plus 2) Y)) _ _ _ _ (TU i) i).
      + eapply ty_cE; exact X2.
      + eapply ty_cE; exact Y2.
      + rewrite <- HMo. apply su_ty_Mo; auto.
      + pose proof (su_ty_lb Δ2 _ _ _ H2 X2 Y2 P2) as H. rewrite HMo in H. unfold su_lb in *. rewrite tren_tren in H. exact H.
      + pose proof (su_ty_rb Δ2 _ _ _ H2 X2 Y2 Q2) as H. rewrite HMo in H. unfold su_lb in *. rewrite tren_tren in H. exact H.
      + subst Δ2. su_v.
      + unfold su_Mo, tinst. cbn [tsubst]. rewrite su_s0. reflexivity.
    - subst Δ2. assert (Hb : teq (tSum (cE X) (cE Y) :: Δ) (tApp (twk (sumCF k X Y)) (tV 0)) (su_F X Y) (tSort (TU i)))
        by (rewrite su_CF_eq; eapply eq_beta_wk; eauto).
      assert (Heq : tApp (tren (plus 2) (sumCF k X Y)) (tV 1) = twk (tApp (twk (sumCF k X Y)) (tV 0)))
        by (unfold twk; cbn [tren]; rewrite tren_tren; reflexivity).
      eapply T_conv; [eapply T_var'; [exact H2 | reflexivity] |]. rewrite Heq. apply E_sym.
      eapply E_wk'; [exact Hb | exact HF | reflexivity].
  Qed.

  Lemma su_ty_sumC_T Δ X Y P Q : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ (sumC k X Y P Q) (PredTy k (sumE k X Y)).
  Proof.
    intros HD HX HY HP HQ. pose proof (su_ty_S Δ X Y HX HY). pose proof (su_ty_e0 Δ X Y HX HY).
    pose proof (su_ty_F Δ X Y HD HX HY). pose proof (su_ty_c0 Δ X Y HD HX HY).
    rewrite su_sumE_T. rewrite su_CF_eq.
    eapply T_conv; [| apply E_sym, (PredTy_mkT Δ i); assumption].
    rewrite su_sumC_T. eapply T_lam; [eassumption |]. eapply T_lam; [eassumption |]. apply su_ty_Cbody; auto.
  Qed.

  Lemma su_C_inl Δ X Y P Q a c : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ a (cE X) -> tty Δ c (tApp (cC X) a) ->
    teq Δ (tApp2 (sumC k X Y P Q) (tInl a) c) (tApp2 P a c) (tSort TS).
  Proof.
    intros HD HX HY HP HQ Ha Hc. pose proof (su_ty_S Δ X Y HX HY) as HS. pose proof (su_ty_F Δ X Y HD HX HY) as HF.
    assert (Hia : tty Δ (tInl a) (tSum (cE X) (cE Y))) by (eapply T_inl; [exact Ha | eapply ty_cE; exact HY]).
    assert (Hc' : tty Δ c (tinst (su_F X Y) (tInl a))) by (eapply T_conv; [exact Hc | apply E_sym, su_F_inl; auto]).
    assert (Hcc : tty Δ c (tApp (sumCF k X Y) (tInl a))) by (eapply T_conv; [exact Hc | apply E_sym, su_CF_inl; auto]).
    rewrite su_sumC_T.
    eapply E_trans; [apply (eq_beta2 Δ (tSum (cE X) (cE Y)) (su_F X Y) _ (tSort TS) (tInl a) c (TU i) (TU i));
                     [exact HD | exact HS | exact HF | apply su_ty_Cbody; auto | exact Hia | exact Hc'] |].
    replace (tinst2 (tApp (tCase (su_Mo 3 X Y) (su_lb 4 P) (su_lb 4 Q) (tV 1)) (tV 0)) (tInl a) c)
      with (tApp (tCase (su_Mo 1 X Y) (su_lb 2 P) (su_lb 2 Q) (tInl a)) c)
      by (unfold tinst2, su_Mo, su_lb, tApp2; cbn [tsubst]; rewrite su_t1, !su_t2; reflexivity).
    eapply E_trans.
    - eapply (C_app' _ _ (tLam (tApp2 (tren (plus 1) P) (twk a) (tV 0))) _ _ (tApp (sumCF k X Y) (tInl a)) (tSort TS));
        [| apply E_refl, Hcc | reflexivity].
      eapply (su_case_inl _ (cE X) (cE Y) _ _ _ _ (TU i) i).
      + eapply ty_cE; exact HX.
      + eapply ty_cE; exact HY.
      + apply su_ty_Mo; auto.
      + apply su_ty_lb; auto.
      + apply su_ty_rb; auto.
      + exact Ha.
      + unfold su_lb, tinst, tApp2. cbn [tsubst]. rewrite su_s1. reflexivity.
      + unfold su_Mo, tinst. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
    - assert (HA : tty Δ (tApp (cC X) a) (tSort (TU i))) by (apply ty_appC; auto).
      assert (H1 : twf (tApp (cC X) a :: Δ)) by (eapply twf_cons; eauto).
      eapply (su_beta _ (tApp (cC X) a) _ (tSort TS) _ (TU i)); [exact HA | | exact Hc | | reflexivity].
      + change (tApp2 (tren (plus 1) P) (twk a) (tV 0)) with (Elv k (twk P) (twk a) (tV 0)).
        apply (ty_Elv _ k (twk X)); [exact H1 | eapply T_wk'; [exact HX | exact HA | reflexivity] |
          eapply T_wk'; [exact HP | exact HA | unfold twk; apply PredTy_ren] | eapply T_wk'; [exact Ha | exact HA | reflexivity] | su_v].
      + unfold tinst, tApp2. cbn [tsubst]. rewrite su_s0, su_p0, sc_wk. reflexivity.
  Qed.

  Lemma su_C_inr Δ X Y P Q b c : twf Δ -> tty Δ X (TCodeTy i) -> tty Δ Y (TCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ b (cE Y) -> tty Δ c (tApp (cC Y) b) ->
    teq Δ (tApp2 (sumC k X Y P Q) (tInr b) c) (tApp2 Q b c) (tSort TS).
  Proof.
    intros HD HX HY HP HQ Ha Hc. pose proof (su_ty_S Δ X Y HX HY) as HS. pose proof (su_ty_F Δ X Y HD HX HY) as HF.
    assert (Hia : tty Δ (tInr b) (tSum (cE X) (cE Y))) by (eapply T_inr; [exact Ha | eapply ty_cE; exact HX]).
    assert (Hc' : tty Δ c (tinst (su_F X Y) (tInr b))) by (eapply T_conv; [exact Hc | apply E_sym, su_F_inr; auto]).
    assert (Hcc : tty Δ c (tApp (sumCF k X Y) (tInr b))) by (eapply T_conv; [exact Hc | apply E_sym, su_CF_inr; auto]).
    rewrite su_sumC_T.
    eapply E_trans; [apply (eq_beta2 Δ (tSum (cE X) (cE Y)) (su_F X Y) _ (tSort TS) (tInr b) c (TU i) (TU i));
                     [exact HD | exact HS | exact HF | apply su_ty_Cbody; auto | exact Hia | exact Hc'] |].
    replace (tinst2 (tApp (tCase (su_Mo 3 X Y) (su_lb 4 P) (su_lb 4 Q) (tV 1)) (tV 0)) (tInr b) c)
      with (tApp (tCase (su_Mo 1 X Y) (su_lb 2 P) (su_lb 2 Q) (tInr b)) c)
      by (unfold tinst2, su_Mo, su_lb, tApp2; cbn [tsubst]; rewrite su_t1, !su_t2; reflexivity).
    eapply E_trans.
    - eapply (C_app' _ _ (tLam (tApp2 (tren (plus 1) Q) (twk b) (tV 0))) _ _ (tApp (sumCF k X Y) (tInr b)) (tSort TS));
        [| apply E_refl, Hcc | reflexivity].
      eapply (su_case_inr _ (cE X) (cE Y) _ _ _ _ (TU i) i).
      + eapply ty_cE; exact HX.
      + eapply ty_cE; exact HY.
      + apply su_ty_Mo; auto.
      + apply su_ty_lb; auto.
      + apply su_ty_rb; auto.
      + exact Ha.
      + unfold su_lb, tinst, tApp2. cbn [tsubst]. rewrite su_s1. reflexivity.
      + unfold su_Mo, tinst. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
    - assert (HA : tty Δ (tApp (cC Y) b) (tSort (TU i))) by (apply ty_appC; auto).
      assert (H1 : twf (tApp (cC Y) b :: Δ)) by (eapply twf_cons; eauto).
      eapply (su_beta _ (tApp (cC Y) b) _ (tSort TS) _ (TU i)); [exact HA | | exact Hc | | reflexivity].
      + change (tApp2 (tren (plus 1) Q) (twk b) (tV 0)) with (Elv k (twk Q) (twk b) (tV 0)).
        apply (ty_Elv _ k (twk Y)); [exact H1 | eapply T_wk'; [exact HY | exact HA | reflexivity] |
          eapply T_wk'; [exact HQ | exact HA | unfold twk; apply PredTy_ren] | eapply T_wk'; [exact Ha | exact HA | reflexivity] | su_v].
      + unfold tinst, tApp2. cbn [tsubst]. rewrite su_s0, su_p0, sc_wk. reflexivity.
  Qed.
End SumT.

(** ** The erased code of a ghost sum *)

Section SumG.
  Context (i : nat).
  Local Notation k := (kG i).

  Definition su_G P Q := tCase (tSort TS) (tApp (tren (plus 2) P) (tV 0)) (tApp (tren (plus 2) Q) (tV 0)) (tV 0).
  Lemma su_sumE_G X Y : sumE k X Y = mkG (tSum (tFst X) (tFst Y)) (tInl (tSnd X)). Proof. reflexivity. Qed.
  Lemma su_sumC_G X Y P Q : sumC k X Y P Q = tLam (su_G P Q). Proof. reflexivity. Qed.

  Lemma su_ty_SG Δ X Y : tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) -> tty Δ (tSum (tFst X) (tFst Y)) (tSort (TU i)).
  Proof. intros HX HY. apply T_sum; (eapply T_fst'; [eassumption | reflexivity]). Qed.

  Lemma su_ty_sumE_G Δ X Y : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) -> tty Δ (sumE k X Y) (GCodeTy i).
  Proof.
    intros HD HX HY. rewrite su_sumE_G. apply ty_mkG; [exact HD | apply su_ty_SG; auto |].
    eapply T_inl; [eapply T_snd'; [exact HX | reflexivity] | eapply T_fst'; [exact HY | reflexivity]].
  Qed.

  Lemma su_fstG Δ X Y : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) ->
    teq Δ (tFst (sumE k X Y)) (tSum (tFst X) (tFst Y)) (tSort (TU i)).
  Proof.
    intros HD HX HY. rewrite su_sumE_G. apply eq_fst_mkG; [exact HD | apply su_ty_SG; auto |].
    eapply T_inl; [eapply T_snd'; [exact HX | reflexivity] | eapply T_fst'; [exact HY | reflexivity]].
  Qed.

  Lemma su_brG Δ X P : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ P (PredTy k X) ->
    tty (tFst X :: Δ) (tApp (tren (plus 1) P) (tV 0)) (tSort TS).
  Proof.
    intros HD HX HP. assert (H1 : twf (tFst X :: Δ)) by (eapply twf_cons; [exact HD | eapply T_fst'; [exact HX | reflexivity]]).
    eapply (T_appS _ _ _ (tFst (tren (plus 1) X))); [eapply su_wkp; [exact H1 | rokp | exact HP | reflexivity] | su_v].
  Qed.

  Lemma su_ty_GB Δ X Y P Q : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty (tSum (tFst X) (tFst Y) :: Δ) (su_G P Q) (tSort TS).
  Proof.
    intros HD HX HY HP HQ. pose proof (su_ty_SG Δ X Y HX HY) as HS.
    assert (H1 : twf (tSum (tFst X) (tFst Y) :: Δ)) by (eapply twf_cons; eauto).
    assert (X1 : tty (tSum (tFst X) (tFst Y) :: Δ) (tren (plus 1) X) (GCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HX | reflexivity]).
    assert (Y1 : tty (tSum (tFst X) (tFst Y) :: Δ) (tren (plus 1) Y) (GCodeTy i)) by (eapply su_wkp; [exact H1 | rokp | exact HY | reflexivity]).
    assert (P1 : tty (tSum (tFst X) (tFst Y) :: Δ) (tren (plus 1) P) (PredTy k (tren (plus 1) X)))
      by (eapply su_wkp; [exact H1 | rokp | exact HP | apply PredTy_ren]).
    assert (Q1 : tty (tSum (tFst X) (tFst Y) :: Δ) (tren (plus 1) Q) (PredTy k (tren (plus 1) Y)))
      by (eapply su_wkp; [exact H1 | rokp | exact HQ | apply PredTy_ren]).
    unfold su_G. eapply (su_case _ (tFst (tren (plus 1) X)) (tFst (tren (plus 1) Y)) _ _ _ _ (TU 0) i).
    - eapply T_fst'; [exact X1 | reflexivity].
    - eapply T_fst'; [exact Y1 | reflexivity].
    - apply T_sortS. eapply twf_cons; [exact H1 | apply su_ty_SG; eauto].
    - pose proof (su_brG _ _ _ H1 X1 P1) as H. rewrite tren_tren in H. exact H.
    - pose proof (su_brG _ _ _ H1 Y1 Q1) as H. rewrite tren_tren in H. exact H.
    - su_v.
    - reflexivity.
  Qed.

  Lemma su_ty_sumC_G Δ X Y P Q : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ (sumC k X Y P Q) (PredTy k (sumE k X Y)).
  Proof.
    intros HD HX HY HP HQ. pose proof (su_ty_SG Δ X Y HX HY) as HS.
    assert (H1 : twf (tSum (tFst X) (tFst Y) :: Δ)) by (eapply twf_cons; eauto).
    rewrite su_sumC_G. cbn [PredTy].
    eapply T_conv; [eapply T_lam; [exact HS | apply su_ty_GB; auto] |].
    eapply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HS | apply E_sym, su_fstG; auto | apply E_refl, T_sortS, H1].
  Qed.

  Lemma su_C_inlG Δ X Y P Q c : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ c (tFst X) ->
    teq Δ (tApp (sumC k X Y P Q) (tInl c)) (tApp P c) (tSort TS).
  Proof.
    intros HD HX HY HP HQ Hc. pose proof (su_ty_SG Δ X Y HX HY) as HS.
    rewrite su_sumC_G. eapply E_trans.
    - eapply (su_beta _ (tSum (tFst X) (tFst Y)) _ (tSort TS) _ (TU i)
               (tCase (tSort TS) (tApp (tren (plus 1) P) (tV 0)) (tApp (tren (plus 1) Q) (tV 0)) (tInl c)));
        [exact HS | apply su_ty_GB; auto | | | reflexivity].
      + eapply T_inl; [exact Hc | eapply T_fst'; [exact HY | reflexivity]].
      + unfold su_G, tinst. cbn [tsubst]. rewrite !su_s1. reflexivity.
    - eapply (su_case_inl _ (tFst X) (tFst Y) _ _ _ _ (TU 0) i).
      + eapply T_fst'; [exact HX | reflexivity].
      + eapply T_fst'; [exact HY | reflexivity].
      + apply T_sortS. eapply twf_cons; [exact HD | exact HS].
      + apply su_brG; auto.
      + apply su_brG; auto.
      + exact Hc.
      + unfold tinst. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
      + reflexivity.
  Qed.

  Lemma su_C_inrG Δ X Y P Q c : twf Δ -> tty Δ X (GCodeTy i) -> tty Δ Y (GCodeTy i) ->
    tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ c (tFst Y) ->
    teq Δ (tApp (sumC k X Y P Q) (tInr c)) (tApp Q c) (tSort TS).
  Proof.
    intros HD HX HY HP HQ Hc. pose proof (su_ty_SG Δ X Y HX HY) as HS.
    rewrite su_sumC_G. eapply E_trans.
    - eapply (su_beta _ (tSum (tFst X) (tFst Y)) _ (tSort TS) _ (TU i)
               (tCase (tSort TS) (tApp (tren (plus 1) P) (tV 0)) (tApp (tren (plus 1) Q) (tV 0)) (tInr c)));
        [exact HS | apply su_ty_GB; auto | | | reflexivity].
      + eapply T_inr; [exact Hc | eapply T_fst'; [exact HX | reflexivity]].
      + unfold su_G, tinst. cbn [tsubst]. rewrite !su_s1. reflexivity.
    - eapply (su_case_inr _ (tFst X) (tFst Y) _ _ _ _ (TU 0) i).
      + eapply T_fst'; [exact HX | reflexivity].
      + eapply T_fst'; [exact HY | reflexivity].
      + apply T_sortS. eapply twf_cons; [exact HD | exact HS].
      + apply su_brG; auto.
      + apply su_brG; auto.
      + exact Hc.
      + unfold tinst. cbn [tsubst]. rewrite su_s0, su_p0. reflexivity.
      + reflexivity.
  Qed.
End SumG.

(** ** Both sorts *)

Lemma su_ty_sumE Δ k X Y : sumsort k -> twf Δ -> tty Δ X (codeTy k) -> tty Δ Y (codeTy k) -> tty Δ (sumE k X Y) (codeTy k).
Proof. destruct k as [i|i|]; intros Hk; [apply su_ty_sumE_T | apply su_ty_sumE_G | destruct Hk]. Qed.  (* DROPG-MANUAL *)

Lemma su_ty_sumC Δ k X Y P Q : sumsort k -> twf Δ -> tty Δ X (codeTy k) -> tty Δ Y (codeTy k) ->
  tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) -> tty Δ (sumC k X Y P Q) (PredTy k (sumE k X Y)).
Proof. destruct k as [i|i|]; intros Hk; [apply su_ty_sumC_T | apply su_ty_sumC_G | destruct Hk]. Qed.  (* DROPG-MANUAL *)

Lemma su_eq_sumE Δ k X X' Y Y' : sumsort k -> twf Δ -> tty Δ X (codeTy k) -> tty Δ X' (codeTy k) ->
  tty Δ Y (codeTy k) -> tty Δ Y' (codeTy k) -> teq Δ X X' (codeTy k) -> teq Δ Y Y' (codeTy k) ->
  teq Δ (sumE k X Y) (sumE k X' Y') (codeTy k).
Proof.
  intros Hk HD HX HX' HY HY' HXX HYY. destruct (gen_ctx1 Δ k HD) as [H1 _].
  assert (H2 : twf (codeTy k :: codeTy k :: Δ)) by (eapply twf_cons; [exact H1 | apply ty_codeTy, H1]).
  assert (HM : tty (codeTy k :: codeTy k :: Δ) (sumE k (tV 1) (tV 0)) (codeTy k)).
  { apply su_ty_sumE; [exact Hk | exact H2 | |];
      (eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !codeTy_ren; reflexivity]). }
  assert (Hi : forall x, tinst (codeTy k) x = codeTy k) by (intros; unfold tinst; apply codeTy_sub).
  pose proof (func2 Δ (codeTy k) (codeTy k) _ _ X X' Y Y' HD HM HX HX' HXX
                ltac:(rewrite Hi; exact HY) ltac:(rewrite Hi; exact HY') ltac:(rewrite Hi; exact HYY)) as H.
  unfold tinst2 in H. rewrite !sumE_sub, codeTy_sub in H. exact H.
Qed.

Lemma su_eq_sumC Δ k X X' Y Y' P P' Q Q' : sumsort k -> twf Δ -> tty Δ X (codeTy k) -> tty Δ X' (codeTy k) ->
  tty Δ Y (codeTy k) -> tty Δ Y' (codeTy k) -> teq Δ X X' (codeTy k) -> teq Δ Y Y' (codeTy k) ->
  tty Δ P (PredTy k X) -> tty Δ P' (PredTy k X') -> teq Δ P P' (PredTy k X) ->
  tty Δ Q (PredTy k Y) -> tty Δ Q' (PredTy k Y') -> teq Δ Q Q' (PredTy k Y) ->
  teq Δ (sumC k X Y P Q) (sumC k X' Y' P' Q') (PredTy k (sumE k X Y)).
Proof.
  intros Hk HD HX HX' HY HY' HXX HYY HP HP' HPP HQ HQ' HQQ. destruct (gen_ctx1 Δ k HD) as [H1 _].
  assert (H2 : twf (codeTy k :: codeTy k :: Δ)) by (eapply twf_cons; [exact H1 | apply ty_codeTy, H1]).
  assert (V1 : tty (codeTy k :: codeTy k :: Δ) (tV 1) (codeTy k))
    by (eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !codeTy_ren; reflexivity]).
  assert (H3 : twf (PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ)) by (eapply twf_cons; [exact H2 | apply ty_PredTy; eauto]).
  assert (V2 : tty (PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ) (tV 1) (codeTy k))
    by (eapply T_var'; [exact H3 | cbn; unfold twk; rewrite !codeTy_ren; reflexivity]).
  assert (H4 : twf (PredTy k (tV 1) :: PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ))
    by (eapply twf_cons; [exact H3 | apply ty_PredTy; eauto]).
  assert (HM : tty (PredTy k (tV 1) :: PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ)
                 (sumC k (tV 3) (tV 2) (tV 1) (tV 0)) (PredTy k (sumE k (tV 3) (tV 2)))).
  { apply su_ty_sumC; [exact Hk | exact H4 | | | |];
      (eapply T_var'; [exact H4 | cbn; unfold twk; rewrite ?codeTy_ren, ?PredTy_ren; reflexivity]). }
  assert (Hs : forall X Y P Q, tty Δ X (codeTy k) -> tty Δ Y (codeTy k) -> tty Δ P (PredTy k X) -> tty Δ Q (PredTy k Y) ->
             sbs (scons Q (scons P (scons Y (scons X tV)))) Δ (PredTy k (tV 1) :: PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ)).
  { intros X0 Y0 P0 Q0 HX0 HY0 HP0 HQ0.
    apply sbs_scons; [exact HD | | rewrite PredTy_sub; exact HQ0].
    apply sbs_scons; [exact HD | | rewrite PredTy_sub; exact HP0].
    apply sbs_scons; [exact HD | | rewrite codeTy_sub; exact HY0].
    apply sbs_scons; [exact HD | apply sbs_id, HD | rewrite codeTy_sub; exact HX0]. }
  assert (Hq : seqs (scons Q (scons P (scons Y (scons X tV)))) (scons Q' (scons P' (scons Y' (scons X' tV)))) Δ
                 (PredTy k (tV 1) :: PredTy k (tV 1) :: codeTy k :: codeTy k :: Δ)).
  { apply seqs_scons; [| rewrite PredTy_sub; exact HQQ].
    apply seqs_scons; [| rewrite PredTy_sub; exact HPP].
    apply seqs_scons; [| rewrite codeTy_sub; exact HYY].
    apply seqs_scons; [apply seqs_id, HD | rewrite codeTy_sub; exact HXX]. }
  pose proof (func_ty _ _ _ _ _ _ HD (Hs X Y P Q HX HY HP HQ) (Hs X' Y' P' Q' HX' HY' HP' HQ') Hq HM) as H.
  rewrite !sumC_sub, PredTy_sub, sumE_sub in H. exact H.
Qed.

(** ** The translation of sums *)

Lemma su_Ec_sum k A B : Ec (tsum k A B) = sumE k (Ec A) (Ec B).
Proof. unfold Ec. cbn [E]. apply sumE_ren. Qed.

Lemma su_Ev_sum k A B : Ev (tsum k A B) = sumE k (Ev A) (Ev B).
Proof. unfold Ev. cbn [E]. apply sumE_ren. Qed.

Lemma su_Cv_sum k A B : Cv (tsum k A B) = sumC k (Ev A) (Ev B) (Cv A) (Cv B).
Proof. unfold Cv. cbn [C]. rewrite sumC_ren, !Cv_Ec. reflexivity. Qed.

Lemma su_Vty q G k A B : sumsort k -> Pwfq q G -> Vty q G A k -> Vty q G B k -> Vty q G (tsum k A B) k.
Proof.
  intros Hk HW [EA CA] [EB CB]. pose proof HW as (HwE & HwC & _). split.
  - cbn [E]. apply su_ty_sumE; auto.
  - intros Hq2. assert (HC : twf (ctxC G)) by (apply HwC; lia). cbn [C]. rewrite su_Ec_sum.
    apply su_ty_sumC; [exact Hk | exact HC | apply eC_code; auto | apply eC_code; auto | apply CA, Hq2 | apply CB, Hq2].
Qed.

Lemma sr_sumform G A B k : sumsort k -> Ptyp G A (tsort k) (usort k) -> Ptyp G B (tsort k) (usort k) ->
  Ptyp G (tsum k A B) (tsort k) (usort k).
Proof.
  intros Hk IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _). destruct (IH2 q Hq HW) as (_ & HB1 & HB2 & _).
  pose proof (code_of q G A k HW HA1) as EA. pose proof (code_of q G B k HW HB1) as EB.
  pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | cbn [E]; apply su_ty_sumE; auto | | reflexivity].
  intros Hq1. pose proof (HwC Hq1) as HC. cbn [C]. rewrite su_Ec_sum.
  apply su_ty_sumC; [exact Hk | exact HC | apply eC_code; auto | apply eC_code; auto | |].
  - apply (pred_of q); auto.
  - apply (pred_of q); auto.
Qed.

Lemma sr_inl G A B a k : sumsort k -> Pisty G B k -> Ptyp G a A k -> Ptyp G (tinl k a) (tsum k A B) k.
Proof.
  intros Hk IHB IHa q Hq HW. destruct (IHa q Hq HW) as (VA & Ea & Ca & Va). pose proof (IHB q Hq HW) as VB.
  split; [apply su_Vty; auto |]. pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as (HwE & HwC & HwV & _).
  destruct k as [i|i|]; [| | destruct Hk]; split; [| split | | split].  (* DROPG-MANUAL *)
  - cbn [E isT]. eapply T_conv; [eapply T_inl; [exact Ea | eapply ty_cE; exact EB] | apply E_sym, su_EleT; auto].
  - intros Hq1. specialize (HwC Hq1). cbn [C isT]. rewrite su_Ec_sum. change (Ec (tinl (kT i) a)) with (tInl (Ec a)).
    eapply T_conv; [exact (Ca Hq1) |]. apply E_sym, su_ElcT_inl; [exact HwC | apply (eC_code G A (kT i)); auto |
      apply (eC_code G B (kT i)); auto | apply (eC_ty G a A (kT i)); auto].
  - intros Hq2. specialize (HwV Hq2). assert (HC : twf (ctxC G)) by (apply HwC; lia). cbn [V]. rewrite su_Cv_sum.
    change (Ev (tinl (kT i) a)) with (tInl (Ev a)). change (Cv (tinl (kT i) a)) with (Cv a).
    eapply T_conv; [exact (Va Hq2) |]. apply E_sym, su_C_inl; [exact HwV | apply (eV_code G A (kT i)); auto |
      apply (eV_code G B (kT i)); auto | apply (vC_pred G A (kT i)); auto | apply (vC_pred G B (kT i)); auto |
      apply (eV_ty G a A (kT i)); auto | apply (vC_ty G a A (kT i)); [exact HwV | apply Ca; lia]].
  - cbn [E isT]. apply T_tt, HwE.
  - intros Hq1. specialize (HwC Hq1). cbn [C isT]. rewrite su_Ec_sum.
    assert (EcB : tty (ctxC G) (Ec B) (GCodeTy i)) by (apply (eC_code G B (kG i)); auto).
    assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by (apply (eC_code G A (kG i)); auto).
    eapply T_conv; [eapply T_inl; [exact (Ca Hq1) | eapply T_fst'; [exact EcB | reflexivity]] |].
    apply E_sym, su_fstG; auto.
  - intros Hq2. specialize (HwV Hq2). assert (HC : twf (ctxC G)) by (apply HwC; lia). cbn [V]. rewrite su_Cv_sum.
    change (Cv (tinl (kG i) a)) with (tInl (Cv a)).
    eapply T_conv; [exact (Va Hq2) |]. apply E_sym, su_C_inlG; [exact HwV | apply (eV_code G A (kG i)); auto |
      apply (eV_code G B (kG i)); auto | apply (vC_pred G A (kG i)); auto | apply (vC_pred G B (kG i)); auto |
      apply (vC_ty G a A (kG i)); [exact HwV | apply Ca; lia]].
Qed.

Lemma sr_inr G A B b k : sumsort k -> Pisty G A k -> Ptyp G b B k -> Ptyp G (tinr k b) (tsum k A B) k.
Proof.
  intros Hk IHA IHb q Hq HW. destruct (IHb q Hq HW) as (VB & Eb & Cb & Vb). pose proof (IHA q Hq HW) as VA.
  split; [apply su_Vty; auto |]. pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as (HwE & HwC & HwV & _).
  destruct k as [i|i|]; [| | destruct Hk]; split; [| split | | split].  (* DROPG-MANUAL *)
  - cbn [E isT]. eapply T_conv; [eapply T_inr; [exact Eb | eapply ty_cE; exact EA] | apply E_sym, su_EleT; auto].
  - intros Hq1. specialize (HwC Hq1). cbn [C isT]. rewrite su_Ec_sum. change (Ec (tinr (kT i) b)) with (tInr (Ec b)).
    eapply T_conv; [exact (Cb Hq1) |]. apply E_sym, su_ElcT_inr; [exact HwC | apply (eC_code G A (kT i)); auto |
      apply (eC_code G B (kT i)); auto | apply (eC_ty G b B (kT i)); auto].
  - intros Hq2. specialize (HwV Hq2). assert (HC : twf (ctxC G)) by (apply HwC; lia). cbn [V]. rewrite su_Cv_sum.
    change (Ev (tinr (kT i) b)) with (tInr (Ev b)). change (Cv (tinr (kT i) b)) with (Cv b).
    eapply T_conv; [exact (Vb Hq2) |]. apply E_sym, su_C_inr; [exact HwV | apply (eV_code G A (kT i)); auto |
      apply (eV_code G B (kT i)); auto | apply (vC_pred G A (kT i)); auto | apply (vC_pred G B (kT i)); auto |
      apply (eV_ty G b B (kT i)); auto | apply (vC_ty G b B (kT i)); [exact HwV | apply Cb; lia]].
  - cbn [E isT]. apply T_tt, HwE.
  - intros Hq1. specialize (HwC Hq1). cbn [C isT]. rewrite su_Ec_sum.
    assert (EcB : tty (ctxC G) (Ec B) (GCodeTy i)) by (apply (eC_code G B (kG i)); auto).
    assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by (apply (eC_code G A (kG i)); auto).
    eapply T_conv; [eapply T_inr; [exact (Cb Hq1) | eapply T_fst'; [exact EcA | reflexivity]] |].
    apply E_sym, su_fstG; auto.
  - intros Hq2. specialize (HwV Hq2). assert (HC : twf (ctxC G)) by (apply HwC; lia). cbn [V]. rewrite su_Cv_sum.
    change (Cv (tinr (kG i) b)) with (tInr (Cv b)).
    eapply T_conv; [exact (Vb Hq2) |]. apply E_sym, su_C_inrG; [exact HwV | apply (eV_code G A (kG i)); auto |
      apply (eV_code G B (kG i)); auto | apply (vC_pred G A (kG i)); auto | apply (vC_pred G B (kG i)); auto |
      apply (vC_ty G b B (kG i)); [exact HwV | apply Cb; lia]].
Qed.

Lemma sr_cong_sum G A A' B B' k : sumsort k -> Ptmeq G A A' (tsort k) (usort k) -> Ptmeq G B B' (tsort k) (usort k) ->
  Ptmeq G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Proof.
  intros Hk IHA IHB q Hq HW. destruct (code_eqs q G A A' k Hq HW IHA) as (EA & EA' & EAA & HCA).
  destruct (code_eqs q G B B' k Hq HW IHB) as (EB & EB' & EBB & HCB). pose proof HW as (HwE & HwC & _).
  apply s_code_eq; [exact HW | cbn [E]; apply su_ty_sumE; auto | cbn [E]; apply su_ty_sumE; auto |
                    cbn [E]; apply su_eq_sumE; auto |].
  intros Hq1. specialize (HwC Hq1). destruct (HCA Hq1) as (CA & CA' & CAA). destruct (HCB Hq1) as (CB & CB' & CBB).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (EcA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; auto).
  assert (EcB : tty (ctxC G) (Ec B) (codeTy k)) by (apply eC_code; auto).
  assert (EcB' : tty (ctxC G) (Ec B') (codeTy k)) by (apply eC_code; auto).
  assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
  assert (EcBB : teq (ctxC G) (Ec B) (Ec B') (codeTy k)) by (apply eC_eqcode; auto).
  cbn [C]. rewrite !su_Ec_sum.
  split; [apply su_ty_sumC; auto | split; [apply su_ty_sumC; auto | apply su_eq_sumC; auto]].
Qed.

Lemma sr_cong_inl G A B a a' k : sumsort k -> Pisty G B k -> Ptmeq G a a' A k -> Ptmeq G (tinl k a) (tinl k a') (tsum k A B) k.
Proof.
  intros Hk IHB IHa. destruct (lowT [] G a a' A k IHa) as [La La'].
  pose proof (sr_inl (erestr :: G) A B a k Hk (lowI [] G B k IHB) La) as HL.
  pose proof (sr_inl (erestr :: G) A B a' k Hk (lowI [] G B k IHB) La') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHa q Hq HW) as (VA & _). apply su_Vty; auto.
  - intros q Hq HW. destruct (IHa q Hq HW) as ([EA _] & (Ea & Ea' & Eaa) & _). destruct (IHB q Hq HW) as [EB _].
    pose proof HW as (HwE & _). destruct k as [i|i|]; [| | destruct Hk]; cbn [E isT].  (* DROPG-MANUAL *)
    + eapply E_conv; [eapply C_inl; [exact Eaa | eapply ty_cE; exact EB] | apply E_sym, su_EleT; auto].
    + apply E_refl, T_tt, HwE.
  - intros q Hq HW Hq1. destruct (IHa q Hq HW) as ([EA _] & (Ea & Ea' & Eaa) & Cs). destruct (Cs Hq1) as (Ca & Ca' & Caa).
    destruct (IHB q Hq HW) as [EB _]. pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
    destruct k as [i|i|]; [| | destruct Hk]; cbn [C isT]; rewrite su_Ec_sum.  (* DROPG-MANUAL *)
    + change (Ec (tinl (kT i) a)) with (tInl (Ec a)).
      eapply E_conv; [exact Caa |]. apply E_sym, su_ElcT_inl; [exact HwC | apply (eC_code G A (kT i)); auto |
        apply (eC_code G B (kT i)); auto | apply (eC_ty G a A (kT i)); auto].
    + assert (EcB : tty (ctxC G) (Ec B) (GCodeTy i)) by (apply (eC_code G B (kG i)); auto).
      assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by (apply (eC_code G A (kG i)); auto).
      eapply E_conv; [eapply C_inl; [exact Caa | eapply T_fst'; [exact EcB | reflexivity]] |].
      apply E_sym, su_fstG; auto.
Qed.

Lemma sr_cong_inr G A B b b' k : sumsort k -> Pisty G A k -> Ptmeq G b b' B k -> Ptmeq G (tinr k b) (tinr k b') (tsum k A B) k.
Proof.
  intros Hk IHA IHb. destruct (lowT [] G b b' B k IHb) as [Lb Lb'].
  pose proof (sr_inr (erestr :: G) A B b k Hk (lowI [] G A k IHA) Lb) as HL.
  pose proof (sr_inr (erestr :: G) A B b' k Hk (lowI [] G A k IHA) Lb') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHb q Hq HW) as (VB & _). apply su_Vty; auto.
  - intros q Hq HW. destruct (IHb q Hq HW) as ([EB _] & (Eb & Eb' & Ebb) & _). destruct (IHA q Hq HW) as [EA _].
    pose proof HW as (HwE & _). destruct k as [i|i|]; [| | destruct Hk]; cbn [E isT].  (* DROPG-MANUAL *)
    + eapply E_conv; [eapply C_inr; [exact Ebb | eapply ty_cE; exact EA] | apply E_sym, su_EleT; auto].
    + apply E_refl, T_tt, HwE.
  - intros q Hq HW Hq1. destruct (IHb q Hq HW) as ([EB _] & (Eb & Eb' & Ebb) & Cs). destruct (Cs Hq1) as (Cb & Cb' & Cbb).
    destruct (IHA q Hq HW) as [EA _]. pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
    destruct k as [i|i|]; [| | destruct Hk]; cbn [C isT]; rewrite su_Ec_sum.  (* DROPG-MANUAL *)
    + change (Ec (tinr (kT i) b)) with (tInr (Ec b)).
      eapply E_conv; [exact Cbb |]. apply E_sym, su_ElcT_inr; [exact HwC | apply (eC_code G A (kT i)); auto |
        apply (eC_code G B (kT i)); auto | apply (eC_ty G b B (kT i)); auto].
    + assert (EcB : tty (ctxC G) (Ec B) (GCodeTy i)) by (apply (eC_code G B (kG i)); auto).
      assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by (apply (eC_code G A (kG i)); auto).
      eapply E_conv; [eapply C_inr; [exact Cbb | eapply T_fst'; [exact EcA | reflexivity]] |].
      apply E_sym, su_fstG; auto.
Qed.

(* degho-done *)
