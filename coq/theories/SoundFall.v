(** * Soundness: irrelevant functions [∀]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound SoundPi.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** The erased code of a ∀-type *)

Section FallE.
  Context (Γ : list ttm) (kB : kind) (EB : ttm) (HG : twf Γ) (HB : tty (tUnit :: Γ) EB (codeTy kB)).

  Definition E0f := tPi tUnit (Ele kB EB).
  Definition Fff := tPi tUnit (Elc kB (tren (upr S) EB) (tApp (tV 1) (tV 0))).

  Lemma fe_G1 : twf (tUnit :: Γ). Proof. eapply twf_cons; [exact HG | apply (T_unit _ HG)]. Qed.
  Lemma ty_E0f : tty Γ E0f (tSort (TU (lvl kB))).
  Proof. unfold E0f. apply (T_piU _ _ _ 0 (lvl kB)); [apply T_unit, HG | apply ty_Ele; [exact fe_G1 | exact HB] | lia | lia]. Qed.
  Lemma ty_e0f : tty Γ (tLam (erre kB EB)) E0f.
  Proof. eapply T_lam; [apply T_unit, HG | apply ty_erre; [exact fe_G1 | exact HB]]. Qed.

  Lemma fe_G2 : twf (E0f :: Γ). Proof. eapply twf_cons; [exact HG | exact ty_E0f]. Qed.
  Lemma fe_G3 : twf (tUnit :: E0f :: Γ). Proof. eapply twf_cons; [exact fe_G2 | apply T_unit, fe_G2]. Qed.
  Lemma fe_EB3 : tty (tUnit :: E0f :: Γ) (tren (upr S) EB) (codeTy kB).
  Proof. eapply (ty_ren' _ _ (upr S)); [exact fe_G3 | | exact HB | apply codeTy_ren]. apply rok_up'; [reflexivity | apply rok_wk]. Qed.
  Lemma fe_app : tty (tUnit :: E0f :: Γ) (tApp (tV 1) (tV 0)) (Ele kB (tren (upr S) EB)).
  Proof.
    eapply (T_app' _ _ _ tUnit (Ele kB (tren (upr (fun n => S (S n))) EB))).
    - eapply T_var'; [exact fe_G3 | cbn; unfold E0f; rn].
    - eapply T_var'; [exact fe_G3 | reflexivity].
    - sn.
  Qed.

  Lemma ty_Fff : tty (E0f :: Γ) Fff (tSort (TU (lvl kB))).
  Proof.
    unfold Fff. apply (T_piU _ _ _ 0 (lvl kB)); [apply T_unit, fe_G2 | apply ty_Elc; [exact fe_G3 | exact fe_EB3 | exact fe_app] | lia | lia].
  Qed.

  Lemma ty_fc0f : tty (E0f :: Γ) (tLam (errc kB (tren (upr S) EB) (tApp (tV 1) (tV 0)))) Fff.
  Proof. unfold Fff. eapply T_lam; [apply T_unit, fe_G2 | apply ty_errc; [exact fe_G3 | exact fe_EB3 | exact fe_app]]. Qed.
End FallE.

Lemma ty_fallE Γ i kB EB : twf Γ -> tty (tUnit :: Γ) EB (codeTy kB) ->
  tty Γ (fallE kB EB) (codeTy (kpi (kG i) kB)).
Proof.
  intros HG HB. pose proof (fe_G1 Γ HG) as HG1.
  destruct kB as [j|j|]; cbn [fallE kpi codeTy lvl].
  - apply ty_mkT; [exact HG | eapply ty_lift; [exact (ty_E0f _ _ _ HG HB) | cbn; lia] | exact (ty_e0f _ _ _ HG HB) | |].
    + eapply T_lam; [exact (ty_E0f _ _ _ HG HB) | eapply ty_lift; [exact (ty_Fff _ _ _ HG HB) | cbn; lia]].
    + eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact (ty_E0f _ _ _ HG HB) | | ].
      * eapply ty_lift; [exact (ty_Fff _ _ _ HG HB) | cbn; lia].
      * exact (ty_fc0f _ _ _ HG HB).
  - apply ty_mkG; [exact HG | |].
    + apply (T_piU _ _ _ 0 j); [apply T_unit, HG | apply ty_Elc; [exact HG1 | exact HB | apply T_tt, HG1] | lia | lia].
    + eapply T_lam; [apply T_unit, HG | apply ty_errc; [exact HG1 | exact HB | apply T_tt, HG1]].
  - apply T_tt, HG.
Qed.

(** ** The contracted code of a ∀-type *)

Section FallC.
  Context (Γ : list ttm) (i : nat) (kB : kind) (EcA CA EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (GCodeTy i)) (HCA : tty Γ CA (tPi (tFst EcA) (tSort TS)))
    (HB : tty (tUnit :: Γ) EB (codeTy kB))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy kB (tren rgc EB))).

  Lemma fc_D2 : twf (tFst (twk EcA) :: tUnit :: Γ).
  Proof.
    eapply twf_cons; [exact (fe_G1 _ HG) |]. eapply T_fst'; [| reflexivity].
    eapply T_wk'; [exact HA | apply T_unit, HG | reflexivity].
  Qed.

  Lemma fc_EB2 : tty (tFst (twk EcA) :: tUnit :: Γ) (tren rgc EB) (codeTy kB).
  Proof. eapply ty_ren'; [exact fc_D2 | unfold rok; apply rgc_cond; reflexivity | exact HB | apply codeTy_ren]. Qed.

  (** Over an arbitrary first binder [X]: [X, a : unit, c : |A|_c, v : A_v c]. *)
  Section Over.
    Context (X : ttm) (s : tsrt) (HX : tty Γ X (tSort s)).
    Lemma fo_G1 : twf (X :: Γ). Proof. eapply twf_cons; eauto. Qed.
    Lemma fo_G2 : twf (tUnit :: X :: Γ). Proof. eapply twf_cons; [exact fo_G1 | apply T_unit, fo_G1]. Qed.
    Lemma fo_A2 : tty (tUnit :: X :: Γ) (tren (plus 2) EcA) (GCodeTy i).
    Proof. eapply ty_ren'; [exact fo_G2 | | exact HA | reflexivity]. unfold rok. cond0. Qed.
    Lemma fo_c2 : tty (tUnit :: X :: Γ) (tFst (tren (plus 2) EcA)) (tSort (TU i)).
    Proof. eapply T_fst'; [exact fo_A2 | reflexivity]. Qed.
    Lemma fo_G3 : twf (tFst (tren (plus 2) EcA) :: tUnit :: X :: Γ). Proof. eapply twf_cons; [exact fo_G2 | exact fo_c2]. Qed.
    Lemma fo_v3 : tty (tFst (tren (plus 2) EcA) :: tUnit :: X :: Γ) (tApp (tren (plus 3) CA) (tV 0)) (tSort TS).
    Proof.
      eapply T_appS; [| eapply T_var'; [exact fo_G3 | reflexivity]].
      eapply ty_ren'; [exact fo_G3 | | exact HCA | cbn; rn]. unfold rok. cond0.
    Qed.
    Lemma fo_G4 : twf (tApp (tren (plus 3) CA) (tV 0) :: tFst (tren (plus 2) EcA) :: tUnit :: X :: Γ).
    Proof. eapply twf_cons; [exact fo_G3 | exact fo_v3]. Qed.
    Local Notation Γ4 := (tApp (tren (plus 3) CA) (tV 0) :: tFst (tren (plus 2) EcA) :: tUnit :: X :: Γ).
    Lemma fo_rC4 : rok (rC 4) (tFst (twk EcA) :: tUnit :: Γ) Γ4.
    Proof. unfold rok. cond2. Qed.
    Lemma fo_EB4 : tty Γ4 (tren (rC 4) (tren rgc EB)) (codeTy kB).
    Proof. eapply ty_ren'; [exact fo_G4 | exact fo_rC4 | exact fc_EB2 | apply codeTy_ren]. Qed.
    Lemma fo_CB4 : tty Γ4 (tren (rC 4) CB) (PredTy kB (tren (rC 4) (tren rgc EB))).
    Proof. eapply ty_ren'; [exact fo_G4 | exact fo_rC4 | exact HCB | apply PredTy_ren]. Qed.
  End Over.

  Section Over2.
    Context (X1 X2 : ttm) (s1 s2 : tsrt) (HX1 : tty Γ X1 (tSort s1)) (HX2 : tty (X1 :: Γ) X2 (tSort s2)).
    Lemma f2_G1 : twf (X2 :: X1 :: Γ). Proof. eapply twf_cons; [eapply twf_cons; eauto | exact HX2]. Qed.
    Lemma f2_G2 : twf (tUnit :: X2 :: X1 :: Γ). Proof. eapply twf_cons; [exact f2_G1 | apply T_unit, f2_G1]. Qed.
    Lemma f2_A2 : tty (tUnit :: X2 :: X1 :: Γ) (tren (plus 3) EcA) (GCodeTy i).
    Proof. eapply ty_ren'; [exact f2_G2 | | exact HA | reflexivity]. unfold rok. cond0. Qed.
    Lemma f2_c2 : tty (tUnit :: X2 :: X1 :: Γ) (tFst (tren (plus 3) EcA)) (tSort (TU i)).
    Proof. eapply T_fst'; [exact f2_A2 | reflexivity]. Qed.
    Lemma f2_G3 : twf (tFst (tren (plus 3) EcA) :: tUnit :: X2 :: X1 :: Γ). Proof. eapply twf_cons; [exact f2_G2 | exact f2_c2]. Qed.
    Lemma f2_v3 : tty (tFst (tren (plus 3) EcA) :: tUnit :: X2 :: X1 :: Γ) (tApp (tren (plus 4) CA) (tV 0)) (tSort TS).
    Proof.
      eapply T_appS; [| eapply T_var'; [exact f2_G3 | reflexivity]].
      eapply ty_ren'; [exact f2_G3 | | exact HCA | cbn; rn]. unfold rok. cond0.
    Qed.
    Lemma f2_G4 : twf (tApp (tren (plus 4) CA) (tV 0) :: tFst (tren (plus 3) EcA) :: tUnit :: X2 :: X1 :: Γ).
    Proof. eapply twf_cons; [exact f2_G3 | exact f2_v3]. Qed.
    Local Notation Γ5 := (tApp (tren (plus 4) CA) (tV 0) :: tFst (tren (plus 3) EcA) :: tUnit :: X2 :: X1 :: Γ).
    Lemma f2_rC5 : rok (rC 5) (tFst (twk EcA) :: tUnit :: Γ) Γ5.
    Proof. unfold rok. cond2. Qed.
    Lemma f2_EB5 : tty Γ5 (tren (rC 5) (tren rgc EB)) (codeTy kB).
    Proof. eapply ty_ren'; [exact f2_G4 | exact f2_rC5 | exact fc_EB2 | apply codeTy_ren]. Qed.
    Lemma f2_CB5 : tty Γ5 (tren (rC 5) CB) (PredTy kB (tren (rC 5) (tren rgc EB))).
    Proof. eapply ty_ren'; [exact f2_G4 | exact f2_rC5 | exact HCB | apply PredTy_ren]. Qed.
  End Over2.
End FallC.

Definition body5f kB EcA CA CB :=
  tPi tUnit (tPi (tFst (tren (plus 3) EcA)) (tPi (tApp (tren (plus 4) CA) (tV 0))
    (Elv kB (tren (rC 5) CB) (tApp (tV 4) (tV 2)) (tApp (tV 3) (tV 2))))).

Definition body4f kB EcA CA CB :=
  tPi tUnit (tPi (tFst (tren (plus 2) EcA)) (tPi (tApp (tren (plus 3) CA) (tV 0))
    (Elv kB (tren (rC 4) CB) tTt (tApp (tV 3) (tV 2))))).

Definition G0f kB EB := tPi tUnit (Elc kB EB tTt).

Section FallCTy.
  Context (Γ : list ttm) (i : nat) (EcA CA EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (GCodeTy i)) (HCA : tty Γ CA (tPi (tFst EcA) (tSort TS))).

  Lemma ty_body5f j (HB : tty (tUnit :: Γ) EB (codeTy (kT j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kT j) (tren rgc EB))) :
    tty (Fff (kT j) EB :: E0f (kT j) EB :: Γ) (body5f (kT j) EcA CA CB) (tSort TS).
  Proof.
    pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    assert (G5 : twf (tApp (tren (plus 4) CA) (tV 0) :: tFst (tren (plus 3) EcA) :: tUnit :: Fff (kT j) EB :: E0f (kT j) EB :: Γ))
      by (eapply f2_G4; eauto).
    unfold body5f. eapply T_piS; [apply T_unit; eapply f2_G1; eauto |].
    eapply T_piS; [eapply f2_c2; eauto |].
    eapply T_piS; [eapply f2_v3; eauto |].
    apply (ty_Elv _ _ (tren (rC 5) (tren rgc EB))); [exact G5 | eapply f2_EB5; eauto | eapply f2_CB5; eauto | |].
    - eapply (T_app' _ _ _ tUnit (Ele (kT j) (tren (upr (plus 5)) EB))).
      + eapply T_var'; [exact G5 | cbn; unfold E0f; rn].
      + eapply T_var'; [exact G5 | reflexivity].
      + unfold rC, rgc. sn.
    - eapply (T_app' _ _ _ tUnit (Elc (kT j) (tren (upr (plus 4)) (tren (upr S) EB)) (tApp (tV 5) (tV 0)))).
      + eapply T_var'; [exact G5 | cbn; unfold Fff; rn].
      + eapply T_var'; [exact G5 | reflexivity].
      + unfold rC, rgc. sn.
  Qed.

  Lemma ty_fallC_T j (HB : tty (tUnit :: Γ) EB (codeTy (kT j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kT j) (tren rgc EB))) :
    tty Γ (fallC (kT j) EcA CA CB) (PredTy (kpi (kG i) (kT j)) (fallE (kT j) EB)).
  Proof.
    pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    cbn [kpi fallE fallC lvl]. fold (Fff (kT j) EB) (E0f (kT j) EB).
    eapply T_conv; [| apply E_sym, PredTy_mkT; [exact HG | eapply ty_lift; [exact HE0 | cbn; lia] | exact (ty_e0f _ _ _ HG HB)
                                                | eapply ty_lift; [exact HF | cbn; lia] |]].
    - eapply T_lam; [exact HE0 |]. eapply T_lam; [exact HF |]. fold (body5f (kT j) EcA CA CB). apply ty_body5f; auto.
    - eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact (ty_fc0f _ _ _ HG HB)].
  Qed.

  Lemma ty_G0f j (HB : tty (tUnit :: Γ) EB (codeTy (kG j))) : tty Γ (G0f (kG j) EB) (tSort (TU j)).
  Proof.
    pose proof (fe_G1 _ HG) as HG1. unfold G0f.
    apply (T_piU _ _ _ 0 j); [apply T_unit, HG | apply ty_Elc; [exact HG1 | exact HB | apply T_tt, HG1] | lia | lia].
  Qed.

  Lemma ty_body4f j (HB : tty (tUnit :: Γ) EB (codeTy (kG j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kG j) (tren rgc EB))) :
    tty (G0f (kG j) EB :: Γ) (body4f (kG j) EcA CA CB) (tSort TS).
  Proof.
    pose proof (ty_G0f j HB) as HG0.
    assert (G4 : twf (tApp (tren (plus 3) CA) (tV 0) :: tFst (tren (plus 2) EcA) :: tUnit :: G0f (kG j) EB :: Γ))
      by (eapply fo_G4; eauto).
    unfold body4f. eapply T_piS; [apply T_unit; eapply fo_G1; eauto |].
    eapply T_piS; [eapply fo_c2; eauto |].
    eapply T_piS; [eapply fo_v3; eauto |].
    apply (ty_Elv _ _ (tren (rC 4) (tren rgc EB))); [exact G4 | eapply fo_EB4; eauto | eapply fo_CB4; eauto | apply T_tt, G4 |].
    eapply (T_app' _ _ _ tUnit (Elc (kG j) (tren (upr (plus 4)) EB) tTt)).
    - eapply T_var'; [exact G4 | cbn; unfold G0f; rn].
    - eapply T_var'; [exact G4 | reflexivity].
    - unfold rC, rgc. unfold Elc. sn.
  Qed.

  Lemma ty_fallC_G j (HB : tty (tUnit :: Γ) EB (codeTy (kG j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kG j) (tren rgc EB))) :
    tty Γ (fallC (kG j) EcA CA CB) (PredTy (kpi (kG i) (kG j)) (fallE (kG j) EB)).
  Proof.
    pose proof (ty_G0f j HB) as HG0. pose proof (fe_G1 _ HG) as HG1.
    cbn [kpi fallE fallC PredTy lvl]. fold (G0f (kG j) EB).
    eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU (max i j)) (TU 0));
      [eapply ty_lift; [exact HG0 | cbn; lia] | apply E_sym; eapply eq_lift; [apply eq_fst_mkG; [exact HG | exact HG0 |] | lia] |
       apply E_refl, T_sortS; eapply twf_cons; [exact HG | eapply ty_lift; [exact HG0 | apply (Nat.le_max_r i j)]]]].
    - eapply T_lam; [exact HG0 |]. fold (body4f (kG j) EcA CA CB). apply ty_body4f; auto.
    - eapply T_lam; [apply T_unit, HG | apply ty_errc; [exact HG1 | exact HB | apply T_tt, HG1]].
  Qed.

  Lemma ty_fallC_P (HB : tty (tUnit :: Γ) EB (codeTy kP))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy kP (tren rgc EB))) :
    tty Γ (fallC kP EcA CA CB) (PredTy (kpi (kG i) kP) (fallE kP EB)).
  Proof.
    cbn [kpi fallE fallC PredTy].
    assert (HU : tty Γ tUnit (tSort (TU 0))) by (apply T_unit, HG).
    eapply T_piS; [exact HU |].
    eapply T_piS; [eapply T_fst'; [eapply T_wk'; [exact HA | exact HU | reflexivity] | reflexivity] |].
    assert (G3' : twf (tFst (twk EcA) :: tUnit :: Γ)) by (eapply fc_D2; eauto).
    eapply T_piS.
    - eapply T_appS; [| eapply T_var'; [exact G3' | reflexivity]].
      eapply ty_ren'; [exact G3' | | exact HCA | cbn; rn]. unfold rok. cond0.
    - change (tty (tApp (tren (plus 2) CA) (tV 0) :: tFst (twk EcA) :: tUnit :: Γ) (tren (rC 3) CB) (tren (rC 3) (PredTy kP (tren rgc EB)))).
      eapply ty_ren; [eapply twf_cons; [exact G3' |] | | exact HCB].
      + eapply T_appS; [| eapply T_var'; [exact G3' | reflexivity]].
        eapply ty_ren'; [exact G3' | | exact HCA | cbn; rn]. unfold rok. cond0.
      + cond2.
  Qed.
End FallCTy.
