(** * Soundness: congruence of the Π-type former.

    The codomain of a Π-code sits under binders, so its congruence is not an
    instance of functionality; we follow the typing derivations of the codes
    ([SoundPi]) with the congruence rules. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundCong.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Congruence of the error elements *)

Lemma eq_erre G k a a' : twf G -> teq G a a' (codeTy k) -> teq G (erre k a) (erre k a') (Ele k a).
Proof.
  intros HG H. destruct k; cbn in *.
  - unfold ce0. eapply C_fst'; [eapply C_snd'; [exact H | reflexivity] | reflexivity].
  - apply E_refl, T_tt, HG.
  - apply E_refl, T_tt, HG.
Qed.

Lemma eq_errc G k a a' x x' : twf G -> teq G a a' (codeTy k) -> teq G x x' (Ele k a) ->
  teq G (errc k a x) (errc k a' x') (Elc k a x).
Proof.
  intros HG H Hx. destruct k; cbn in *.
  - assert (Hc0 : teq G (cc0 a) (cc0 a') (tPi (cE a) (tApp (cC (twk a)) (tV 0)))).
    { unfold cc0, cC, cE. eapply C_snd'; [eapply C_snd'; [eapply C_snd'; [exact H | reflexivity] | reflexivity] |].
      cbn. f_equal. f_equal. rewrite !tsubst_tren, tsubst_tsubst. apply tsubst_id_ext. intros; reflexivity. }
    eapply C_app'; [exact Hc0 | exact Hx |]. unfold tinst. cbn [tsubst]. f_equal. apply inst_cC.
  - eapply C_snd'; [exact H | reflexivity].
  - apply E_refl, T_tt, HG.
Qed.

(** ** Congruence of code tuples *)

Lemma eq_mkT G i E0 E0' e0 e0' C0 C0' c0 c0' : twf G ->
  tty G E0 (tSort (TU i)) -> tty G e0 E0 -> tty G C0 (tPi E0 (tSort (TU i))) -> tty G c0 (tPi E0 (tApp (twk C0) (tV 0))) ->
  teq G E0 E0' (tSort (TU i)) -> teq G e0 e0' E0 -> teq G C0 C0' (tPi E0 (tSort (TU i))) ->
  teq G c0 c0' (tPi E0 (tApp (twk C0) (tV 0))) ->
  teq G (mkT E0 e0 C0 c0) (mkT E0' e0' C0' c0') (TCodeTy i).
Proof.
  intros HG HE He HC Hc QE Qe QC Qc. unfold mkT. rewrite TCodeTy_B1.
  eapply C_pair with (i := S i) (s := TU (S i)); [tcl | eapply ty_B1; exact HG | exact QE |].
  rewrite inst_B1.
  eapply C_pair with (i := i) (s := TU (S i)); [exact HE | eapply ty_B2; [exact HG | exact HE] | exact Qe |].
  rewrite inst_B2.
  eapply C_pair with (i := S i) (s := TU i); [tcl | eapply ty_B3; [exact HG | exact HE] | exact QC |].
  replace (tinst (B3 E0) C0) with (tPi E0 (tApp (twk C0) (tV 0))); [exact Qc |].
  unfold B3, tinst. cbn [tsubst ups scons]. rewrite sc_wk. reflexivity.
Qed.

Lemma eq_mkG G i C0 C0' c0 c0' : twf G -> tty G C0 (tSort (TU i)) ->
  teq G C0 C0' (tSort (TU i)) -> teq G c0 c0' C0 -> teq G (mkG C0 c0) (mkG C0' c0') (GCodeTy i).
Proof.
  intros HG HC QC Qc. unfold mkG, GCodeTy.
  eapply C_pair with (i := S i) (s := TU i); [tcl | | exact QC | exact Qc].
  eapply T_var'; [apply (twf_cons _ _ (TU (S i))); [exact HG | tcl] | reflexivity].
Qed.

Lemma eq_ren' D Γ r t u T T' : twf Γ -> rok r D Γ -> teq D t u T -> tren r T = T' -> teq Γ (tren r t) (tren r u) T'.
Proof. intros HG Hr H <-. eapply eq_ren; eauto. Qed.

Lemma E_wk' G t u A X s T : teq G t u A -> tty G X (tSort s) -> twk A = T -> teq (X :: G) (twk t) (twk u) T.
Proof. intros H HX <-. eapply TTyping.E_wk; eauto. Qed.

(** ** The erased code *)

Section EqPiE.
  Context (Γ : list ttm) (kA kB : kind) (EA EA' EB EB' : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB))
    (QA : teq Γ EA EA' (codeTy kA)) (QB : teq (Ele kA EA :: Γ) EB EB' (codeTy kB)).

  Lemma eq_E0 : teq Γ (E0 kA kB EA EB) (E0 kA kB EA' EB') (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    unfold E0. apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (lvl kB))); [apply ty_Ele; auto | apply eq_Ele; auto |].
    apply eq_Ele; [apply twf_extE; auto | exact QB].
  Qed.

  Lemma eq_e0 : teq Γ (tLam (erre kB EB)) (tLam (erre kB EB')) (E0 kA kB EA EB).
  Proof. eapply C_lam; [apply ty_Ele; auto | apply eq_erre; [apply twf_extE; auto | exact QB]]. Qed.

  Let HE0 := ty_E0 Γ kA kB EA EB HG HA HB.
  Let G1 : twf (E0 kA kB EA EB :: Γ) := twf_cons _ _ _ HG HE0.
  Let G3 := pE_HG3 Γ kA kB EA EB HG HA HB.
  Let G4 := pE_HG4 Γ kA kB EA EB HG HA HB.

  Lemma eq_Ff : teq (E0 kA kB EA EB :: Γ) (Ff kA kB EA EB) (Ff kA kB EA' EB') (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    unfold Ff. eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (max (lvl kA) (lvl kB)))) | cbn; lia].
    - apply ty_Ele; [exact G1 | eapply pE_HA1; eauto].
    - apply eq_Ele; [exact G1 | eapply E_wk'; [exact QA | exact HE0 | apply codeTy_ren]].
    - apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (lvl kB))); [eapply pE_HAc; eauto | |].
      + apply eq_Elc; [exact G3 | (eapply eq_ren'; [exact G3 | | exact QA | apply codeTy_ren]; unfold rok; cond0) |
          apply E_refl; eapply pE_Hv0; eauto].
      + apply eq_Elc; [exact G4 | | apply E_refl; eapply ty_app21; eauto].
        eapply eq_ren'; [exact G4 | exact (rfac_cond _ (Ele kA EA) _ _ _ ltac:(unfold twk; rewrite Ele_ren; reflexivity)) | exact QB | apply codeTy_ren].
  Qed.

  Lemma eq_fc0 : teq (E0 kA kB EA EB :: Γ) (tLam (tLam (errc kB (tren rfac EB) (tApp (tV 2) (tV 1)))))
                   (tLam (tLam (errc kB (tren rfac EB') (tApp (tV 2) (tV 1))))) (Ff kA kB EA EB).
  Proof.
    unfold Ff. eapply C_lam; [apply ty_Ele; [exact G1 | eapply pE_HA1; eauto] |].
    eapply C_lam; [eapply pE_HAc; eauto |].
    apply eq_errc; [exact G4 | | apply E_refl; eapply ty_app21; eauto].
    eapply eq_ren'; [exact G4 | exact (rfac_cond _ (Ele kA EA) _ _ _ ltac:(unfold twk; rewrite Ele_ren; reflexivity)) | exact QB | apply codeTy_ren].
  Qed.
End EqPiE.

Lemma eq_piE Γ kA kB EA EA' EB EB' : twf Γ -> tty Γ EA (codeTy kA) -> tty (Ele kA EA :: Γ) EB (codeTy kB) ->
  teq Γ EA EA' (codeTy kA) -> teq (Ele kA EA :: Γ) EB EB' (codeTy kB) ->
  teq Γ (piE kA kB EA EB) (piE kA kB EA' EB') (codeTy (kpi kA kB)).
Proof.
  intros HG HA HB QA QB. pose proof (twf_extE _ _ _ HG HA) as HG1.
  destruct kB as [j|j|]; cbn [piE kpi codeTy].
  - pose proof (ty_E0 Γ kA (kT j) EA EB HG HA HB) as HE0.
    pose proof (ty_Ff Γ kA (kT j) EA EB HG HA HB) as HFf.
    apply eq_mkT; [exact HG | exact HE0 | exact (ty_e0 Γ kA (kT j) EA EB HG HA HB) | eapply T_lam; [exact HE0 | exact HFf] | | | | |].
    + eapply ty_code_c0; [exact HG | exact HE0 | exact HFf | exact (ty_fc0 Γ kA (kT j) EA EB HG HA HB)].
    + eapply eq_E0; eassumption.
    + eapply eq_e0; eassumption.
    + eapply C_lam; [exact HE0 | eapply eq_Ff; eassumption].
    + eapply C_lam; [exact HE0 |].
      eapply E_conv; [eapply eq_fc0; eassumption |].
      apply E_sym. eapply eq_beta_wk; [exact HG | exact HE0 | exact HFf].
  - assert (HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
    assert (HA1 : tty (Ele kA EA :: Γ) (twk EA) (codeTy kA)) by (eapply ty_wkcode; eauto).
    assert (HAc : tty (Ele kA EA :: Γ) (Elc kA (twk EA) (tV 0)) (tSort (TU (lvl kA))))
      by (apply ty_Elc; [exact HG1 | exact HA1 | apply ty_v0E; auto]).
    assert (HG2 : twf (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ)) by (eapply twf_cons; eauto).
    assert (Hr : rok rgc (Ele kA EA :: Γ) (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ)) by (exact (rgc_cond _ _ _ _ eq_refl)).
    assert (HBg : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) (tren rgc EB) (codeTy (kG j))).
    { rewrite <- (codeTy_ren rgc). eapply ty_ren; [exact HG2 | exact Hr | exact HB]. }
    assert (QBg : teq (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) (tren rgc EB) (tren rgc EB') (codeTy (kG j)))
      by (eapply eq_ren'; [exact HG2 | exact Hr | exact QB | apply codeTy_ren]).
    apply eq_mkG; [exact HG | | |].
    + apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [exact HAs | | lia | lia].
      apply (T_piU _ _ _ (lvl kA) j); [exact HAc | | lia | lia].
      apply ty_Elc; [exact HG2 | exact HBg | apply T_tt; exact HG2].
    + eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (max (lvl kA) j))) | cbn; lia].
      * exact HAs.
      * apply eq_Ele; auto.
      * apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU j)); [exact HAc | |].
        -- apply eq_Elc; [exact HG1 | eapply E_wk'; [exact QA | exact HAs | apply codeTy_ren] | apply E_refl, ty_v0E; auto].
        -- apply eq_Elc; [exact HG2 | exact QBg | apply E_refl, T_tt; exact HG2].
    + eapply C_lam; [exact HAs |]. eapply C_lam; [exact HAc |].
      apply eq_errc; [exact HG2 | exact QBg | apply E_refl, T_tt; exact HG2].
  - apply E_refl, T_tt, HG.
Qed.

(** ** The contracted code *)

Section EqPiC.
  Context (Γ : list ttm) (kA kB : kind) (EcA EcA' CA CA' EB CB CB' : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA))
    (HB : tty (Ele kA EcA :: Γ) EB (codeTy kB))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy kB (tren rgc EB)))
    (QA : teq Γ EcA EcA' (codeTy kA)) (QCA : teq Γ CA CA' (PredTy kA EcA))
    (QCB : teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy kB (tren rgc EB))).

  Lemma eq_piC_T j : kB = kT j ->
    teq Γ (piC kA kB EcA CA CB) (piC kA kB EcA' CA' CB') (PredTy (kpi kA kB) (piE kA kB EcA EB)).
  Proof.
    intros ->. cbn [kpi piE piC].
    pose proof (ty_E0 Γ kA (kT j) EcA EB HG HA HB) as HE0.
    pose proof (ty_Ff Γ kA (kT j) EcA EB HG HA HB) as HFf.
    eapply E_conv; [| apply E_sym, PredTy_mkT;
       [exact HG | exact HE0 | exact (ty_e0 Γ kA (kT j) EcA EB HG HA HB) | exact HFf |]].
    2: { eapply ty_code_c0; [exact HG | exact HE0 | exact HFf | exact (ty_fc0 Γ kA (kT j) EcA EB HG HA HB)]. }
    eapply C_lam; [exact HE0 |]. eapply C_lam; [exact HFf |].
    pose proof (pc_G2 Γ kA j EcA EB HG HA HB) as G2.
    pose proof (pc_G3 Γ kA j EcA EB HG HA HB) as G3.
    pose proof (pc_G4 Γ kA j EcA EB HG HA HB) as G4.
    pose proof (pc_G5 Γ kA j EcA CA EB HG HA HCA HB) as G5.
    unfold body5.
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [apply ty_Ele; [exact G2 | eapply pc_A2; eauto] | |].
    { apply eq_Ele; [exact G2 | (eapply eq_ren'; [exact G2 | | exact QA | apply codeTy_ren]; unfold rok; cond0)]. }
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [eapply pc_c3; eauto | |].
    { apply eq_Elc; [exact G3 | (eapply eq_ren'; [exact G3 | | exact QA | apply codeTy_ren]; unfold rok; cond0) |].
      apply E_refl. eapply T_var'; [exact G3 | cbn; rn]. }
    apply (C_pi _ _ _ _ _ TS TS); [eapply pc_v4; eauto | |].
    { eapply (eq_Elv _ _ (tren (plus 4) EcA)).
      - (eapply eq_ren'; [exact G4 | | exact QCA | apply PredTy_ren]; unfold rok; cond0).
      - apply E_refl. eapply T_var'; [exact G4 | cbn; rn].
      - apply E_refl. eapply T_var'; [exact G4 | cbn; rn]. }
    eapply (eq_Elv _ _ (tren (rC 5) (tren rgc EB))).
    - (eapply eq_ren'; [exact G5 | | exact QCB | apply PredTy_ren]; unfold rok; cond2).
    - apply E_refl. eapply pc_f2; eauto.
    - apply E_refl. eapply pc_cf; eauto.
  Qed.

  Lemma eq_piC_G j : kB = kG j ->
    teq Γ (piC kA kB EcA CA CB) (piC kA kB EcA' CA' CB') (PredTy (kpi kA kB) (piE kA kB EcA EB)).
  Proof.
    intros ->.
    set (G0 := tPi (Ele kA EcA) (tPi (Elc kA (twk EcA) (tV 0)) (Elc (kG j) (tren rgc EB) tTt))).
    assert (HG0 : tty Γ G0 (tSort (TU (max (lvl kA) j)))).
    { apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [eapply pg_As; eauto | | lia | lia].
      apply (T_piU _ _ _ (lvl kA) j); [| | lia | lia].
      - apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact HA | eapply pg_As; eauto] | apply ty_v0E; auto].
      - apply ty_Elc; [eapply pg_D2; eauto | eapply pg_EB2; eauto | apply T_tt; eapply pg_D2; eauto]. }
    assert (Hg0 : tty Γ (tLam (tLam (errc (kG j) (tren rgc EB) tTt))) G0).
    { eapply T_lam; [eapply pg_As; eauto |]. eapply T_lam; [apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact HA | eapply pg_As; eauto] | apply ty_v0E; auto] |].
      apply ty_errc; [eapply pg_D2; eauto | eapply pg_EB2; eauto | apply T_tt; eapply pg_D2; eauto]. }
    cbn [kpi piE piC PredTy].
    eapply E_conv; [| eapply (C_pi _ _ _ _ _ (TU (max (lvl kA) j)) (TU 0));
       [exact HG0 | apply E_sym, eq_fst_mkG; eauto | apply E_refl, T_sortS; eapply twf_cons; eauto]].
    assert (G1 : twf (G0 :: Γ)) by (eapply twf_cons; eauto).
    assert (G2 : twf (Ele kA (twk EcA) :: G0 :: Γ)) by (eapply pg_G2; eauto).
    assert (G3 : twf (Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: G0 :: Γ)) by (eapply pg_G3; eauto).
    assert (G4 : twf (Elv kA (tren (plus 3) CA) (tV 1) (tV 0) :: Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: G0 :: Γ))
      by (eapply pg_G4; eauto).
    assert (Happ : tty (Elv kA (tren (plus 3) CA) (tV 1) (tV 0) :: Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: G0 :: Γ)
                     (tApp2 (tV 3) (tV 2) (tV 1)) (Elc (kG j) (tren (rC 4) (tren rgc EB)) tTt)).
    { eapply (T_app2 _ _ _ _ (Ele kA (tren (plus 4) EcA)) (Elc kA (tren (plus 5) EcA) (tV 0))
                             (Elc (kG j) (tren (upr (upr (plus 4))) (tren rgc EB)) tTt)).
      - eapply T_var'; [exact G4 | cbn; subst G0; rn].
      - eapply T_var'; [exact G4 | cbn; rn].
      - eapply T_var'; [exact G4 | cbn; sn].
      - unfold rC, rgc. sn. }
    eapply C_lam; [exact HG0 |].
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [apply ty_Ele; [exact G1 | eapply pg_A1; eauto] | |].
    { apply eq_Ele; [exact G1 | eapply E_wk'; [exact QA | exact HG0 | apply codeTy_ren]]. }
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [eapply pg_c2; eauto | |].
    { apply eq_Elc; [exact G2 | (eapply eq_ren'; [exact G2 | | exact QA | apply codeTy_ren]; unfold rok; cond0) |].
      apply E_refl. eapply T_var'; [exact G2 | cbn; rn]. }
    apply (C_pi _ _ _ _ _ TS TS); [eapply pg_v3; eauto | |].
    { eapply (eq_Elv _ _ (tren (plus 3) EcA)).
      - (eapply eq_ren'; [exact G3 | | exact QCA | apply PredTy_ren]; unfold rok; cond0).
      - apply E_refl. eapply T_var'; [exact G3 | cbn; rn].
      - apply E_refl. eapply T_var'; [exact G3 | cbn; rn]. }
    eapply (eq_Elv _ _ (tren (rC 4) (tren rgc EB))).
    - (eapply eq_ren'; [exact G4 | | exact QCB | apply PredTy_ren]; unfold rok; cond2).
    - apply E_refl, T_tt, G4.
    - apply E_refl, Happ.
  Qed.

  Lemma eq_piC_P : kB = kP ->
    teq Γ (piC kA kB EcA CA CB) (piC kA kB EcA' CA' CB') (PredTy (kpi kA kB) (piE kA kB EcA EB)).
  Proof.
    intros ->. cbn [kpi piE piC PredTy].
    assert (HD2 : twf (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ)) by (eapply pg_D2; eauto).
    assert (G1 : twf (Ele kA EcA :: Γ)) by (apply twf_extE; auto).
    assert (HA1 : tty (Ele kA EcA :: Γ) (twk EcA) (codeTy kA)) by (eapply ty_wkcode; [exact HA | eapply pg_As; eauto]).
    assert (HV : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) (Elv kA (tren (plus 2) CA) (tV 1) (tV 0)) (tSort TS)).
    { apply (ty_Elv _ _ (tren (plus 2) EcA)); [exact HD2 | | | |].
      - rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HD2 | cond0 | exact HA].
      - rewrite <- PredTy_ren. eapply ty_ren; [exact HD2 | cond0 | exact HCA].
      - eapply T_var'; [exact HD2 | cbn; rn].
      - eapply T_var'; [exact HD2 | cbn; rn]. }
    assert (HD3 : twf (Elv kA (tren (plus 2) CA) (tV 1) (tV 0) :: Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ))
      by (eapply twf_cons; eauto).
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [eapply pg_As; eauto | apply eq_Ele; auto |].
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [apply ty_Elc; [exact G1 | exact HA1 | apply ty_v0E; auto] | |].
    { apply eq_Elc; [exact G1 | eapply E_wk'; [exact QA | eapply pg_As; eauto | apply codeTy_ren] | apply E_refl, ty_v0E; auto]. }
    apply (C_pi _ _ _ _ _ TS TS); [exact HV | |].
    { eapply (eq_Elv _ _ (tren (plus 2) EcA)).
      - (eapply eq_ren'; [exact HD2 | | exact QCA | apply PredTy_ren]; unfold rok; cond0).
      - apply E_refl. eapply T_var'; [exact HD2 | cbn; rn].
      - apply E_refl. eapply T_var'; [exact HD2 | cbn; rn]. }
    (eapply eq_ren'; [exact HD3 | | exact QCB | reflexivity]; unfold rok; cond2).
  Qed.
End EqPiC.

Lemma eq_piC Γ kA kB EcA EcA' CA CA' EB CB CB' : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy kB) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy kB (tren rgc EB)) ->
  teq Γ EcA EcA' (codeTy kA) -> teq Γ CA CA' (PredTy kA EcA) ->
  teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy kB (tren rgc EB)) ->
  teq Γ (piC kA kB EcA CA CB) (piC kA kB EcA' CA' CB') (PredTy (kpi kA kB) (piE kA kB EcA EB)).
Proof.
  intros. destruct kB as [j|j|]; [eapply eq_piC_T | eapply eq_piC_G | eapply eq_piC_P]; eauto.
Qed.
