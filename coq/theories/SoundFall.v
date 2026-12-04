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

Lemma ty_fallC Γ i kB EcA CA EB CB : twf Γ -> tty Γ EcA (GCodeTy i) -> tty Γ CA (tPi (tFst EcA) (tSort TS)) ->
  tty (tUnit :: Γ) EB (codeTy kB) -> tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy kB (tren rgc EB)) ->
  tty Γ (fallC kB EcA CA CB) (PredTy (kpi (kG i) kB) (fallE kB EB)).
Proof. intros. destruct kB; [apply ty_fallC_T | apply ty_fallC_G | apply ty_fallC_P]; auto. Qed.

Lemma fallE_ren kB EB r : tren r (fallE kB EB) = fallE kB (tren (upr r) EB).
Proof.
  destruct kB; cbn [fallE]; unfold mkT, mkG; cbn [tren];
    rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren; cbn [tren];
    rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren; cbn [tren]; rewrite ?Elc_ren, ?errc_ren;
    rewrite ?sh_uprS; reflexivity.
Qed.

Lemma Ec_fall i k A B : Ec (tfall i k A B) = fallE k (tren (upr ece) (E B)).
Proof. unfold Ec at 1. cbn [E]. apply fallE_ren. Qed.

Lemma fallC_typed G A B i k :
  twf (ctxC (evar A (kG i) :: G)) -> tty (ctxE G) (E A) (codeTy (kG i)) -> tty (ctxE (evar A (kG i) :: G)) (E B) (codeTy k) ->
  tty (ctxC G) (C A) (PredTy (kG i) (Ec A)) -> tty (ctxC (evar A (kG i) :: G)) (C B) (PredTy k (Ec B)) ->
  tty (ctxC G) (C (tfall i k A B)) (PredTy (kpi (kG i) k) (Ec (tfall i k A B))).
Proof.
  intros HwC1 EA EB CA CB. pose proof (proj1 (twf_inv _ _ HwC1)) as H1. pose proof (proj1 (twf_inv _ _ H1)) as H0.
  rewrite Ec_fall. cbn [C]. apply ty_fallC; [exact H0 | exact (eC_code G A (kG i) H0 EA) | exact CA | |].
  - exact (ty_EB_C G A (kG i) B k H1 EB).
  - rewrite <- Ec_rgc. exact CB.
Qed.

Lemma fall_typed q G A B i k : Pwfq q G -> Vty q G A (kG i) -> Vty q (evar A (kG i) :: G) B k ->
  Vty q G (tfall i k A B) (kpi (kG i) k).
Proof.
  intros HW [EA CA] [EB CB]. pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as HW1.
  split; [cbn [E]; apply ty_fallE; [destruct HW as (H0 & _); exact H0 | exact EB] |].
  intros Hq2. apply fallC_typed; auto. destruct HW1 as (_ & H & _). apply H; lia.
Qed.

Lemma s_fallform G A B i k :
  Ptyp G A (Syntax.tsort (kG i)) (usort (kG i)) -> Ptyp (evar A (kG i) :: G) B (Syntax.tsort k) (usort k) ->
  Ptyp G (tfall i k A B) (Syntax.tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _).
  assert (VA : Vty q G A (kG i)) by (apply Vty_code; auto; intros; apply HA2; lia).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IH2 q Hq HW1) as (_ & HB1 & HB2 & _).
  assert (VB : Vty q (evar A (kG i) :: G) B k) by (apply Vty_code; auto; intros; apply HB2; lia).
  destruct VA as [EA _]. destruct VB as [EB _].
  apply s_code; [exact HW | cbn [E]; apply ty_fallE; [destruct HW as (H0 & _); exact H0 | exact EB] | | reflexivity].
  intros Hq1. destruct HW as (HwE & HwC & HwV & Hok).
  assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); auto).
  apply fallC_typed; [exact HwC1 | exact EA | exact EB | |].
  - specialize (HA2 Hq1). unfold Ec in HA2 at 1. rewrite E_sort_ren in HA2.
    eapply T_conv; [exact HA2 | apply eq_Elc_sort; [auto | apply eC_code; [auto | exact EA]]].
  - specialize (HB2 Hq1). unfold Ec in HB2 at 1. rewrite E_sort_ren in HB2.
    eapply T_conv; [exact HB2 | apply eq_Elc_sort; [auto | apply (eC_code (evar A (kG i) :: G)); [auto | exact EB]]].
Qed.

(** ** Decoding a ∀-code *)

Section FallDec.
  Context (Γ : list ttm) (i : nat) (EB : ttm) (HG : twf Γ).

  Lemma eq_Ele_fallT j (HB : tty (tUnit :: Γ) EB (codeTy (kT j))) :
    teq Γ (Ele (kpi (kG i) (kT j)) (fallE (kT j) EB)) (E0f (kT j) EB) (tSort (TU (max i j))).
  Proof.
    pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    cbn [kpi fallE lvl]. unfold Ele at 1. fold (Fff (kT j) EB) (E0f (kT j) EB).
    apply eq_cE_mkT; [exact HG | eapply ty_lift; [exact HE0 | cbn; lia] | exact (ty_e0f _ _ _ HG HB) | |].
    - eapply T_lam; [exact HE0 | eapply ty_lift; [exact HF | cbn; lia]].
    - eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact (ty_fc0f _ _ _ HG HB)].
  Qed.

  Lemma inst_Fff kB x : tinst (Fff kB EB) x = tPi tUnit (Elc kB EB (tApp (twk x) (tV 0))).
  Proof. unfold Fff. sn. Qed.

  Lemma eq_Elc_fallT j x (HB : tty (tUnit :: Γ) EB (codeTy (kT j))) (Hx : tty Γ x (E0f (kT j) EB)) :
    teq Γ (Elc (kpi (kG i) (kT j)) (fallE (kT j) EB) x) (tPi tUnit (Elc (kT j) EB (tApp (twk x) (tV 0)))) (tSort (TU (max i j))).
  Proof.
    pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    rewrite <- inst_Fff. cbn [kpi fallE lvl]. unfold Elc at 1. fold (Fff (kT j) EB) (E0f (kT j) EB). eapply E_trans.
    - eapply (C_app' _ _ _ _ _ (E0f (kT j) EB) (tSort (TU (max i j)))); [| apply E_refl, Hx | reflexivity].
      apply eq_cC_mkT; [exact HG | eapply ty_lift; [exact HE0 | cbn; lia] | exact (ty_e0f _ _ _ HG HB) | |].
      + eapply T_lam; [exact HE0 | eapply ty_lift; [exact HF | cbn; lia]].
      + eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact (ty_fc0f _ _ _ HG HB)].
    - change (tSort (TU (max i j))) with (tinst (tSort (TU (max i j))) x).
      eapply (E_beta _ _ _ _ _ (TU j)); [exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact Hx].
  Qed.

  Lemma eq_Elc_fallG j x (HB : tty (tUnit :: Γ) EB (codeTy (kG j))) :
    teq Γ (Elc (kpi (kG i) (kG j)) (fallE (kG j) EB) x) (G0f (kG j) EB) (tSort (TU (max i j))).
  Proof.
    pose proof (fe_G1 _ HG) as HG1. pose proof (ty_G0f Γ EB HG j HB) as HG0.
    cbn [kpi fallE lvl]. unfold Elc at 1. fold (G0f (kG j) EB).
    eapply eq_lift; [apply eq_fst_mkG; [exact HG | exact HG0 |] | lia].
    eapply T_lam; [apply T_unit, HG | apply ty_errc; [exact HG1 | exact HB | apply T_tt, HG1]].
  Qed.
End FallDec.

(** ** The error substitution for the contracted part of a ghost variable *)

Lemma ty_errsub Γ i EcA t T : twf Γ -> tty Γ EcA (GCodeTy i) ->
  tty (tFst (twk EcA) :: tUnit :: Γ) t T -> tty (tUnit :: Γ) (tsubst (errsub EcA) t) (tsubst (errsub EcA) T).
Proof.
  intros HG HA Ht. pose proof (fe_G1 _ HG) as HG1. destruct subst_lemma as [_ [H _]]. eapply H; [exact Ht | exact HG1 |].
  intros [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold errsub. eapply T_snd'; [eapply T_wk'; [exact HA | apply T_unit, HG | reflexivity] |]. sn.
  - injection E' as <-. cbn. eapply T_var'; [exact HG1 | reflexivity].
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold errsub. cbn. eapply T_var'; [exact HG1 | cbn; rewrite Hn; cbn; sn].
Qed.

Lemma errsub_rgc EcA X : tsubst (errsub EcA) (tren rgc X) = X.
Proof. rewrite tsubst_tren. apply tsubst_id_ext. unfold rgc. intros [|n]; reflexivity. Qed.

(** ** ∀-introduction: the erased and contracted layers *)

Lemma s_Lam_EC G A b B i k q : q <= ph G -> Pwfq q G -> Vty q G A (kG i) ->
  Tbody q (evar A (kG i) :: G) b B k ->
  tty (ctxE G) (E (Syntax.tLam k A b)) (Ele (kpi (kG i) k) (E (tfall i k A B))) /\
  (1 <= q -> tty (ctxC G) (C (Syntax.tLam k A b)) (Elc (kpi (kG i) k) (Ec (tfall i k A B)) (Ec (Syntax.tLam k A b)))).
Proof.
  intros Hq HW [EA CA] (VB & Hb1 & Hb2 & _). pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as HW1.
  destruct VB as [EB _]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & Hok).
  destruct HW1 as (HwE1 & HwC1 & _). cbn [ctxE ctxC] in *. split.
  - destruct k as [j|j|]; cbn [E isT].
    + cbn [E]. eapply T_conv; [eapply T_lam; [apply T_unit; exact HwE | exact Hb1] | apply E_sym, eq_Ele_fallT; [exact HwE | exact EB]].
    + unfold Ele. apply T_tt; exact HwE.
    + unfold Ele. apply T_tt; exact HwE.
  - intros Hq1. specialize (Hb2 Hq1). specialize (HwC1 Hq1). specialize (HwC Hq1).
    pose proof (proj1 (twf_inv _ _ HwC1)) as HG1.
    assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by exact (eC_code G A (kG i) HwC EA).
    assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k)) by exact (ty_EB_C G A (kG i) B k HG1 EB).
    assert (Hbs : tty (tUnit :: ctxC G) (tsubst (errsub (Ec A)) (C b))
                    (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b)))).
    { replace (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b))) with (tsubst (errsub (Ec A)) (Elc k (Ec B) (Ec b))).
      - eapply ty_errsub; [exact HwC | exact EcA | exact Hb2].
      - rewrite Elc_sub, !Ec_rgc, !errsub_rgc. reflexivity. }
    rewrite Ec_fall. destruct k as [j|j|]; cbn [C isP].
    + change (Ec (Syntax.tLam (kT j) A b)) with (tLam (tren (upr ece) (E b))).
      assert (Hx : tty (ctxC G) (tLam (tren (upr ece) (E b))) (E0f (kT j) (tren (upr ece) (E B)))).
      { eapply T_lam; [apply T_unit; exact HwC | exact (ty_Eb_C G A (kG i) b B (kT j) HG1 Hb1)]. }
      eapply T_conv; [| apply E_sym, eq_Elc_fallT; [exact HwC | exact EB' | exact Hx]].
      eapply T_conv; [eapply T_lam; [apply T_unit; exact HwC | exact Hbs] |].
      apply (C_pi _ _ _ _ _ (TU 0) (TU j)); [apply T_unit; exact HwC | apply E_refl, T_unit; exact HwC |].
      apply eq_Elc; [exact HG1 | apply E_refl, EB' | apply E_sym].
      eapply eq_beta_wk; [exact HwC | apply T_unit; exact HwC | exact (ty_Eb_C G A (kG i) b B (kT j) HG1 Hb1)].
    + eapply T_conv; [| apply E_sym, eq_Elc_fallG; [exact HwC | exact EB']].
      unfold G0f. eapply T_lam; [apply T_unit; exact HwC |]. unfold Elc in Hbs |- *. exact Hbs.
    + unfold Elc. apply T_tt; exact HwC.
Qed.

(** ** Irrelevance in the contracted layer *)

(** The substitution [x'_c ↦ x_c, x'_e ↦ x_e, x_c ↦ err, x_e ↦ x_e] from the
    contracted context of [Γ, x : A, x' : A] to that of [Γ, x : A]. *)
Definition sigC (EcA : ttm) : nat -> ttm :=
  fun n => match n with
           | 0 => tV 0 | 1 => tV 1 | 2 => tSnd (twk (twk EcA)) | 3 => tV 1
           | S (S (S (S m))) => tV (S (S m)) end.

Lemma r2_uprS m : r2 (Syntax.upr S) m = upr (upr (fun n => S (S n))) m.
Proof. rewrite r2_upr. apply upr_ext. intros n. apply upr_ext. intros k. apply r2_S. Qed.

Lemma C_irr G A i b B k :
  twf (ctxC (evar A (kG i) :: G)) -> tty (ctxE G) (E A) (codeTy (kG i)) ->
  teq (ctxC (evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G)) (C (Syntax.wk b)) (C (ren (Syntax.upr S) b))
      (Elc k (Ec (Syntax.wk B)) (Ec (Syntax.wk b))) ->
  teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc k (Ec B) (Ec b)).
Proof.
  intros HwC1 EA Hirr. pose proof (proj1 (twf_inv _ _ HwC1)) as HG1. pose proof (proj1 (twf_inv _ _ HG1)) as HG0.
  assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by exact (eC_code G A (kG i) HG0 EA).
  destruct subst_lemma as [_ [_ [H _]]]. specialize (H _ _ _ _ Hirr (ctxC (evar A (kG i) :: G)) (sigC (Ec A)) HwC1).
  replace (tsubst (sigC (Ec A)) (C (Syntax.wk b))) with (tren rgc (tsubst (errsub (Ec A)) (C b))) in H.
  2: { rewrite C_wk. unfold twk. rewrite !tsubst_tren, tren_tsubst. apply tsubst_ext.
       intros [|[|n]]; cbn; unfold twk; rewrite ?tren_tren; reflexivity. }
  replace (tsubst (sigC (Ec A)) (C (ren (Syntax.upr S) b))) with (C b) in H.
  2: { rewrite C_ren, tsubst_tren. symmetry. apply tsubst_id_ext. intros n. rewrite r2_uprS.
       destruct n as [|[|n]]; reflexivity. }
  replace (tsubst (sigC (Ec A)) (Elc k (Ec (Syntax.wk B)) (Ec (Syntax.wk b)))) with (Elc k (Ec B) (Ec b)) in H.
  2: { rewrite Elc_sub, !Ec_wk. unfold twk, Ec. rewrite !tsubst_tren. rewrite !tren_as_tsubst.
       f_equal; apply tsubst_ext; unfold ece; intros [|n]; reflexivity. }
  apply H. cbn [ctxC]. intros [|[|[|[|n]]]] T E'; cbn in E' |- *.
  - injection E' as <-. rewrite Ec_wk. eapply T_var'; [exact HwC1 | cbn; unfold Elc; sn].
  - injection E' as <-. eapply T_var'; [exact HwC1 | cbn; unfold Ele; sn].
  - injection E' as <-. destruct (twf_inv _ _ HwC1) as [_ [s Hs]].
    assert (H2 : tty (ctxC (evar A (kG i) :: G)) (twk (twk (Ec A))) (GCodeTy i)).
    { change (GCodeTy i) with (codeTy (kG i)). cbn [ctxC].
      apply (ty_wkcode _ _ s (kG i)); [apply (ty_wkcode _ _ (TU 0) (kG i)); [exact EcA | unfold Ele; apply T_unit, HG0] | exact Hs]. }
    eapply T_snd'; [exact H2 |]. unfold Elc. sn.
  - injection E' as <-. eapply T_var'; [exact HwC1 | cbn; unfold Ele; sn].
  - destruct (tnth (ctxC G) n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    eapply T_var'; [exact HwC1 | cbn; rewrite Hn; cbn; sn].
Qed.

Lemma irr_C G A i b B k q : 1 <= q -> q <= ph G -> Pwfq q G -> Vty q G A (kG i) ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc k (Ec B) (Ec b)).
Proof.
  intros Hq1 Hq HW VA IH. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof (Pwfq_ext _ _ _ _ HW1 (Vty_wk _ _ _ _ _ _ HW1 VA)) as HW2.
  assert (Hph : 1 <= ph (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G)) by (cbn; destruct (ph G); lia).
  destruct (IH 1 Hph (Pwfq_mono q 1 _ Hq1 HW2)) as (_ & _ & Hc). destruct (Hc (le_n 1)) as (_ & _ & Hirr).
  apply C_irr; [destruct HW1 as (_ & H & _); apply H; lia | exact (proj1 VA) | exact Hirr].
Qed.

Lemma Ev_fall i k A B : Ev (tfall i k A B) = fallE k (tren (upr eve) (E B)).
Proof. unfold Ev at 1. cbn [E]. apply fallE_ren. Qed.

Lemma Cv_fall i k A B : Cv (tfall i k A B) = fallC k (Ev A) (Cv A) (tren (upr (upr evc)) (C B)).
Proof. unfold Cv at 1. cbn [C]. rewrite fallC_ren, Cv_Ec. reflexivity. Qed.

Lemma s_Lam_V_T G A b B i j q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A (kG i) -> Tbody q (evar A (kG i) :: G) b B (kT j) ->
  teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc (kT j) (Ec B) (Ec b)) ->
  tty (ctxV G) (V (Syntax.tLam (kT j) A b))
      (Elv (kpi (kG i) (kT j)) (Cv (tfall i (kT j) A B)) (Ev (Syntax.tLam (kT j) A b)) (Cv (Syntax.tLam (kT j) A b))).
Proof.
  intros Hq2 Hq HW VA Tb Hirr.
  destruct (s_Lam_EC G A b B i (kT j) q Hq HW VA Tb) as [HE HC]. specialize (HC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (CB Hq2). specialize (Hb2 ltac:(lia)). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  destruct HW1 as (_ & HwC1 & HwV1 & _). specialize (HwV1 Hq2). specialize (HwC1 ltac:(lia)).
  set (Γ := ctxV G) in *.
  set (EB3 := tren (upr eve) (E B)). set (CB3 := tren (upr (upr evc)) (C B)).
  set (x := Ev (Syntax.tLam (kT j) A b)). set (y := Cv (Syntax.tLam (kT j) A b)).
  assert (HEvA : tty Γ (Ev A) (GCodeTy i)) by exact (eV_code G A (kG i) HwV EA).
  assert (HCvA : tty Γ (Cv A) (tPi (tFst (Ev A)) (tSort TS))) by exact (vC_pred G A (kG i) HwV CA).
  assert (HG1 : twf (tUnit :: Γ)) by exact (fe_G1 _ HwV).
  assert (HEB3 : tty (tUnit :: Γ) EB3 (codeTy (kT j))).
  { eapply ty_ren'; [exact HG1 | exact (rok_E_bindV G A (kG i)) | exact EB | apply codeTy_ren]. }
  assert (HGc : twf (tFst (twk (Ev A)) :: tUnit :: Γ)) by (eapply fc_D2; eauto).
  assert (HCB3 : tty (tFst (twk (Ev A)) :: tUnit :: Γ) CB3 (PredTy (kT j) (tren rgc EB3))).
  { eapply ty_ren'; [exact HGc | exact (rok_V_bind G A (kG i)) | exact CB |]. rewrite PredTy_ren, uuevc_Ec. reflexivity. }
  assert (Hx : tty Γ x (E0f (kT j) EB3)).
  { eapply T_conv; [apply eV_ty; [exact HwV | exact HE] |]. rewrite Ev_fall. apply eq_Ele_fallT; auto. }
  assert (Hy : tty Γ y (tinst (Fff (kT j) EB3) x)).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact HC] |]. rewrite Ev_fall, inst_Fff. apply eq_Elc_fallT; auto. }
  rewrite Cv_fall. fold CB3. unfold Elv at 1. cbn [kpi fallC]. fold (body5f (kT j) (Ev A) (Cv A) CB3).
  eapply T_conv; [| apply E_sym; exact (eq_beta2 Γ _ _ _ (tSort TS) x y _ _ HwV (ty_E0f _ _ _ HwV HEB3)
      (ty_Fff _ _ _ HwV HEB3) (ty_body5f Γ i (Ev A) (Cv A) EB3 CB3 HwV HEvA HCvA j HEB3 HCB3) Hx Hy)].
  set (r3 := fun n => S (S (S n))).
  assert (Heq : tinst2 (body5f (kT j) (Ev A) (Cv A) CB3) x y =
    tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
      (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp (tren r3 y) (tV 2)))))).
  { clearbody x y. unfold body5f, CB3, Cv, r3. unfold rC. sn. }
  rewrite Heq. clear Heq.
  cbn [ctxV] in HwV1, Hb3.
  set (Δ3 := Elv (kG i) (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc (kG i) (twk (Ev A)) (tV 0) :: Ele (kG i) (Ev A) :: Γ) in *.
  assert (HAc : tty (tUnit :: Γ) (tFst (twk (Ev A))) (tSort (TU i))).
  { eapply T_fst'; [eapply T_wk'; [exact HEvA | apply T_unit, HwV | reflexivity] | reflexivity]. }
  assert (HAv : tty (tFst (twk (Ev A)) :: tUnit :: Γ) (tApp (twk (twk (Cv A))) (tV 0)) (tSort TS)).
  { eapply T_appS; [| eapply T_var'; [exact HGc | reflexivity]].
    eapply T_wk'; [eapply T_wk'; [exact HCvA | apply T_unit, HwV | reflexivity] | exact HAc | reflexivity]. }
  assert (Hr : rok r3 Γ Δ3) by apply rok_plus3.
  (* β for the erased part *)
  assert (Hbx : teq Δ3 (tApp (tren r3 x) (tV 2)) (Ev b) (Ele (kT j) (Ev B))).
  { subst x. change (Ev (Syntax.tLam (kT j) A b)) with (tren eve (tLam (E b))).
    replace (Ev b) with (tinst (tren (upr r3) (tren (upr eve) (E b))) (tV 2)) by (unfold Ev, r3, eve; sn).
    replace (Ele (kT j) (Ev B)) with (tinst (tren (upr r3) (Ele (kT j) EB3)) (tV 2)) by (unfold Ev, EB3, r3, eve; sn).
    apply (eq_beta_ren r3 Γ Δ3 tUnit _ _ 2 (TU 0)); [exact HwV1 | exact Hr | apply T_unit, HwV | |].
    - eapply ty_ren'; [exact HG1 | exact (rok_E_bindV G A (kG i)) | exact Hb1 | rewrite Ele_ren; reflexivity].
    - eapply T_var'; [exact HwV1 | reflexivity]. }
  (* β for the contracted part, followed by irrelevance *)
  assert (Hby : teq Δ3 (tApp (tren r3 y) (tV 2)) (Cv b) (Elc (kT j) (Ev B) (Ev b))).
  { assert (HCs : tty (tUnit :: ctxC G) (tsubst (errsub (Ec A)) (C b)) (Elc (kT j) (tren (upr ece) (E B)) (tren (upr ece) (E b)))).
    { replace (Elc (kT j) (tren (upr ece) (E B)) (tren (upr ece) (E b))) with (tsubst (errsub (Ec A)) (Elc (kT j) (Ec B) (Ec b))).
      - eapply ty_errsub; [exact HwC | exact (eC_code G A (kG i) HwC EA) | exact Hb2].
      - rewrite Elc_sub, !Ec_rgc, !errsub_rgc. reflexivity. }
    assert (Hrv : rok (upr evc) (tUnit :: ctxC G) (tUnit :: Γ)) by (apply rok_up'; [reflexivity | apply rok_evc]).
    assert (HCs' : tty (tUnit :: Γ) (tren (upr evc) (tsubst (errsub (Ec A)) (C b))) (Elc (kT j) EB3 (tren (upr eve) (E b)))).
    { eapply ty_ren'; [exact HG1 | exact Hrv | exact HCs |]. rewrite Elc_ren. unfold EB3.
      f_equal; rewrite tren_tren; apply tren_ext; intros [|n]; cbn; try reflexivity; f_equal; apply evc_ece. }
    eapply E_trans.
    - subst y. change (Cv (Syntax.tLam (kT j) A b)) with (tren evc (tLam (tsubst (errsub (Ec A)) (C b)))).
      replace (Elc (kT j) (Ev B) (Ev b)) with (tinst (tren (upr r3) (Elc (kT j) EB3 (tren (upr eve) (E b)))) (tV 2))
        by (unfold Ev, EB3, r3, eve; sn).
      refine (eq_beta_ren r3 Γ Δ3 tUnit _ _ 2 (TU 0) HwV1 Hr (T_unit _ HwV) HCs' _).
      eapply T_var'; [exact HwV1 | reflexivity].
    - replace (tinst (tren (upr r3) (tren (upr evc) (tsubst (errsub (Ec A)) (C b)))) (tV 2)) with
        (tren evc (tren rgc (tsubst (errsub (Ec A)) (C b)))).
      2: { unfold tinst, r3, rgc. rewrite !tren_tsubst, !tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn.
           - unfold twk. rewrite !tren_tren, !tsubst_tren. f_equal. rewrite tren_as_tsubst. apply tsubst_ext. intros; reflexivity.
           - reflexivity.
           - reflexivity. }
      replace (Elc (kT j) (Ev B) (Ev b)) with (tren evc (Elc (kT j) (Ec B) (Ec b))) by (rewrite Elc_ren, !Cv_Ec; reflexivity).
      apply (eq_ren (ctxC (evar A (kG i) :: G))); [exact HwV1 | | exact Hirr].
      intros n T E'. change (tnth (ctxV (evar A (kG i) :: G)) (evc n) = Some (tren evc T)). rewrite nthV_evc, E'. reflexivity. }
  change (V (Syntax.tLam (kT j) A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_conv; [eapply T_lam; [apply T_unit, HwV |]; eapply T_lam; [exact HAc |]; eapply T_lam; [exact HAv | exact Hb3] |].
  apply (C_pi _ _ _ _ _ (TU 0) TS); [apply T_unit, HwV | apply E_refl, T_unit, HwV |].
  apply (C_pi _ _ _ _ _ (TU i) TS); [exact HAc | apply E_refl, HAc |].
  apply (C_pi _ _ _ _ _ TS TS); [exact HAv | apply E_refl, HAv |].
  eapply eq_Elv; [apply E_refl; apply (vC_pred (evar A (kG i) :: G)); [exact HwV1 | exact CB] | apply E_sym, Hbx | apply E_sym, Hby].
Qed.

Lemma beta_Cv_Lam G A b B i kB : isP kB = false ->
  twf (ctxV G) -> twf (ctxV (evar A (kG i) :: G)) -> twf (ctxC G) -> tty (ctxE G) (E A) (codeTy (kG i)) ->
  tty (ctxC (evar A (kG i) :: G)) (C b) (Elc kB (Ec B) (Ec b)) ->
  teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc kB (Ec B) (Ec b)) ->
  teq (ctxV (evar A (kG i) :: G)) (tApp (tren (fun n => S (S (S n))) (Cv (Syntax.tLam kB A b))) (tV 2)) (Cv b) (Elc kB (Ev B) (Ev b)).
Proof.
  intros HnP HwV HwV1 HwC EA Hb2 Hirr. cbn [ctxV] in HwV1 |- *.
  set (Γ := ctxV G) in *. set (r3 := fun n => S (S (S n))).
  set (Δ3 := Elv (kG i) (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc (kG i) (twk (Ev A)) (tV 0) :: Ele (kG i) (Ev A) :: Γ) in *.
  assert (HG1 : twf (tUnit :: Γ)) by exact (fe_G1 _ HwV).
  assert (Hr : rok r3 Γ Δ3) by apply rok_plus3.
  assert (HCs : tty (tUnit :: ctxC G) (tsubst (errsub (Ec A)) (C b)) (Elc kB (tren (upr ece) (E B)) (tren (upr ece) (E b)))).
  { replace (Elc kB (tren (upr ece) (E B)) (tren (upr ece) (E b))) with (tsubst (errsub (Ec A)) (Elc kB (Ec B) (Ec b))).
    - eapply ty_errsub; [exact HwC | exact (eC_code G A (kG i) HwC EA) | exact Hb2].
    - rewrite Elc_sub, !Ec_rgc, !errsub_rgc. reflexivity. }
  assert (Hrv : rok (upr evc) (tUnit :: ctxC G) (tUnit :: Γ)) by (apply rok_up'; [reflexivity | apply rok_evc]).
  assert (HCs' : tty (tUnit :: Γ) (tren (upr evc) (tsubst (errsub (Ec A)) (C b))) (Elc kB (tren (upr eve) (E B)) (tren (upr eve) (E b)))).
  { eapply ty_ren'; [exact HG1 | exact Hrv | exact HCs |]. rewrite Elc_ren.
    f_equal; rewrite tren_tren; apply tren_ext; intros [|n]; cbn; try reflexivity; f_equal; apply evc_ece. }
  eapply E_trans.
  - replace (Cv (Syntax.tLam kB A b)) with (tren evc (tLam (tsubst (errsub (Ec A)) (C b))))
      by (unfold Cv; cbn [C]; rewrite HnP; reflexivity).
    replace (Elc kB (Ev B) (Ev b)) with (tinst (tren (upr r3) (Elc kB (tren (upr eve) (E B)) (tren (upr eve) (E b)))) (tV 2))
      by (unfold Ev, r3, eve; sn).
    refine (eq_beta_ren r3 Γ Δ3 tUnit _ _ 2 (TU 0) HwV1 Hr (T_unit _ HwV) HCs' _).
    eapply T_var'; [exact HwV1 | reflexivity].
  - replace (tinst (tren (upr r3) (tren (upr evc) (tsubst (errsub (Ec A)) (C b)))) (tV 2)) with
      (tren evc (tren rgc (tsubst (errsub (Ec A)) (C b)))).
    2: { unfold tinst, r3, rgc. rewrite !tren_tsubst, !tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn.
         - unfold twk. rewrite !tren_tren, !tsubst_tren. f_equal. rewrite tren_as_tsubst. apply tsubst_ext. intros; reflexivity.
         - reflexivity.
         - reflexivity. }
    replace (Elc kB (Ev B) (Ev b)) with (tren evc (Elc kB (Ec B) (Ec b))) by (rewrite Elc_ren, !Cv_Ec; reflexivity).
    apply (eq_ren (ctxC (evar A (kG i) :: G))); [exact HwV1 | | exact Hirr].
    intros n T E'. change (tnth (ctxV (evar A (kG i) :: G)) (evc n) = Some (tren evc T)). rewrite nthV_evc, E'. reflexivity.
Qed.

Lemma s_Lam_V_G G A b B i j q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A (kG i) -> Tbody q (evar A (kG i) :: G) b B (kG j) ->
  teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc (kG j) (Ec B) (Ec b)) ->
  tty (ctxV G) (V (Syntax.tLam (kG j) A b))
      (Elv (kpi (kG i) (kG j)) (Cv (tfall i (kG j) A B)) (Ev (Syntax.tLam (kG j) A b)) (Cv (Syntax.tLam (kG j) A b))).
Proof.
  intros Hq2 Hq HW VA Tb Hirr.
  destruct (s_Lam_EC G A b B i (kG j) q Hq HW VA Tb) as [HE HC]. specialize (HC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (CB Hq2). specialize (Hb2 ltac:(lia)). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  destruct HW1 as (_ & HwC1 & HwV1 & _). specialize (HwV1 Hq2). specialize (HwC1 ltac:(lia)).
  pose proof (beta_Cv_Lam G A b B i (kG j) eq_refl HwV HwV1 HwC EA Hb2 Hirr) as Hby.
  set (Γ := ctxV G) in *.
  set (EB3 := tren (upr eve) (E B)). set (CB3 := tren (upr (upr evc)) (C B)).
  set (y := Cv (Syntax.tLam (kG j) A b)).
  assert (HEvA : tty Γ (Ev A) (GCodeTy i)) by exact (eV_code G A (kG i) HwV EA).
  assert (HCvA : tty Γ (Cv A) (tPi (tFst (Ev A)) (tSort TS))) by exact (vC_pred G A (kG i) HwV CA).
  assert (HG1 : twf (tUnit :: Γ)) by exact (fe_G1 _ HwV).
  assert (HEB3 : tty (tUnit :: Γ) EB3 (codeTy (kG j))).
  { eapply ty_ren'; [exact HG1 | exact (rok_E_bindV G A (kG i)) | exact EB | apply codeTy_ren]. }
  assert (HGc : twf (tFst (twk (Ev A)) :: tUnit :: Γ)) by (eapply fc_D2; eauto).
  assert (HCB3 : tty (tFst (twk (Ev A)) :: tUnit :: Γ) CB3 (PredTy (kG j) (tren rgc EB3))).
  { eapply ty_ren'; [exact HGc | exact (rok_V_bind G A (kG i)) | exact CB |]. rewrite PredTy_ren, uuevc_Ec. reflexivity. }
  assert (Hy : tty Γ y (G0f (kG j) EB3)).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact HC] |]. rewrite Ev_fall. apply eq_Elc_fallG; auto. }
  pose proof (ty_G0f Γ EB3 HwV j HEB3) as HG0.
  rewrite Cv_fall. fold CB3. unfold Elv at 1. cbn [kpi fallC]. fold (body4f (kG j) (Ev A) (Cv A) CB3).
  pose proof (ty_body4f Γ i (Ev A) (Cv A) EB3 CB3 HwV HEvA HCvA j HEB3 HCB3) as Hb4.
  eapply T_conv; [| apply E_sym; exact (E_beta Γ _ _ (tSort TS) y _ HG0 Hb4 Hy)].
  set (r3 := fun n => S (S (S n))).
  assert (Heq : tinst (body4f (kG j) (Ev A) (Cv A) CB3) y =
    tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
      (Elv (kG j) (Cv B) tTt (tApp (tren r3 y) (tV 2)))))).
  { clearbody y. clear Hy Hb4. unfold body4f, CB3, Cv, r3. unfold rC. sn. }
  rewrite Heq. clear Heq.
  cbn [ctxV] in HwV1, Hb3, Hby.
  assert (HAc : tty (tUnit :: Γ) (tFst (twk (Ev A))) (tSort (TU i))).
  { eapply T_fst'; [eapply T_wk'; [exact HEvA | apply T_unit, HwV | reflexivity] | reflexivity]. }
  assert (HAv : tty (tFst (twk (Ev A)) :: tUnit :: Γ) (tApp (twk (twk (Cv A))) (tV 0)) (tSort TS)).
  { eapply T_appS; [| eapply T_var'; [exact HGc | reflexivity]].
    eapply T_wk'; [eapply T_wk'; [exact HCvA | apply T_unit, HwV | reflexivity] | exact HAc | reflexivity]. }
  change (V (Syntax.tLam (kG j) A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_conv; [eapply T_lam; [apply T_unit, HwV |]; eapply T_lam; [exact HAc |]; eapply T_lam; [exact HAv | exact Hb3] |].
  apply (C_pi _ _ _ _ _ (TU 0) TS); [apply T_unit, HwV | apply E_refl, T_unit, HwV |].
  apply (C_pi _ _ _ _ _ (TU i) TS); [exact HAc | apply E_refl, HAc |].
  apply (C_pi _ _ _ _ _ TS TS); [exact HAv | apply E_refl, HAv |].
  eapply eq_Elv; [apply E_refl; apply (vC_pred (evar A (kG i) :: G)); [exact HwV1 | exact CB] | | apply E_sym, Hby].
  apply unit_eq; [| apply T_tt; exact HwV1].
  change tUnit with (Ele (kG j) (Ev B)). apply (eV_ty (evar A (kG i) :: G)); [exact HwV1 | exact Hb1].
Qed.

Lemma s_Lam_V_P G A b B i q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A (kG i) -> Tbody q (evar A (kG i) :: G) b B kP ->
  tty (ctxV G) (V (Syntax.tLam kP A b))
      (Elv (kpi (kG i) kP) (Cv (tfall i kP A B)) (Ev (Syntax.tLam kP A b)) (Cv (Syntax.tLam kP A b))).
Proof.
  intros Hq2 Hq HW VA Tb.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2).
  set (Γ := ctxV G) in *.
  assert (HEvA : tty Γ (Ev A) (GCodeTy i)) by exact (eV_code G A (kG i) HwV EA).
  assert (HCvA : tty Γ (Cv A) (tPi (tFst (Ev A)) (tSort TS))) by exact (vC_pred G A (kG i) HwV CA).
  assert (HGc : twf (tFst (twk (Ev A)) :: tUnit :: Γ)) by (eapply fc_D2; eauto).
  assert (HAc : tty (tUnit :: Γ) (tFst (twk (Ev A))) (tSort (TU i))).
  { eapply T_fst'; [eapply T_wk'; [exact HEvA | apply T_unit, HwV | reflexivity] | reflexivity]. }
  assert (HAv : tty (tFst (twk (Ev A)) :: tUnit :: Γ) (tApp (twk (twk (Cv A))) (tV 0)) (tSort TS)).
  { eapply T_appS; [| eapply T_var'; [exact HGc | reflexivity]].
    eapply T_wk'; [eapply T_wk'; [exact HCvA | apply T_unit, HwV | reflexivity] | exact HAc | reflexivity]. }
  cbn [ctxV] in Hb3.
  replace (Elv (kpi (kG i) kP) (Cv (tfall i kP A B)) (Ev (Syntax.tLam kP A b)) (Cv (Syntax.tLam kP A b))) with
    (tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0)) (Elv kP (Cv B) (Ev b) (Cv b))))).
  2: { rewrite Cv_fall. unfold Elv. cbn [kpi fallC]. unfold Cv, rC. sn. }
  change (V (Syntax.tLam kP A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_lam; [apply T_unit, HwV |]. eapply T_lam; [exact HAc |]. eapply T_lam; [exact HAv | exact Hb3].
Qed.

Lemma s_Lam G A b B i k : Pisty G A (kG i) -> Ptyp (evar A (kG i) :: G) b B k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  Ptyp G (Syntax.tLam k A b) (tfall i k A B) (kpi (kG i) k).
Proof.
  intros IH1 IH2 IH3 q Hq HW. pose proof (IH1 q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IH2 q Hq HW1) as Tb.
  destruct (s_Lam_EC G A b B i k q Hq HW VA Tb) as [HE HC].
  split; [apply fall_typed; [exact HW | exact VA | exact (proj1 Tb)] |].
  split; [exact HE | split; [exact HC |]].
  intros Hq2. pose proof (irr_C G A i b B k q ltac:(lia) Hq HW VA IH3) as Hirr.
  destruct k as [j|j|].
  - apply (s_Lam_V_T G A b B i j q); auto.
  - apply (s_Lam_V_G G A b B i j q); auto.
  - apply (s_Lam_V_P G A b B i q); auto.
Qed.

(** ** Decoding the validity of a ∀-type *)

Section FallV.
  Context (G : ctx) (A B : tm) (i : nat) (q : nat) (Hq2 : 2 <= q) (HW : Pwfq q G)
    (VA : Vty q G A (kG i)).

  Let Γ := ctxV G.
  Let EB3 := tren (upr eve) (E B).
  Let r3 := fun n => S (S (S n)).

  Lemma fv_wf : twf Γ. Proof. destruct HW as (_ & _ & H & _). apply H; lia. Qed.
  Lemma fv_EvA : tty Γ (Ev A) (GCodeTy i). Proof. exact (eV_code G A (kG i) fv_wf (proj1 VA)). Qed.
  Lemma fv_CvA : tty Γ (Cv A) (tPi (tFst (Ev A)) (tSort TS)).
  Proof. exact (vC_pred G A (kG i) fv_wf (proj2 VA ltac:(lia))). Qed.
  Lemma fv_HG1 : twf (tUnit :: Γ). Proof. exact (fe_G1 _ fv_wf). Qed.
  Lemma fv_HGc : twf (tFst (twk (Ev A)) :: tUnit :: Γ). Proof. eapply fc_D2; [exact fv_wf | exact fv_EvA]. Qed.

  Section WithB.
    Context (k : kind) (VB : Vty q (evar A (kG i) :: G) B k).
    Lemma fv_EB3 : tty (tUnit :: Γ) EB3 (codeTy k).
    Proof. eapply ty_ren'; [exact fv_HG1 | exact (rok_E_bindV G A (kG i)) | exact (proj1 VB) | apply codeTy_ren]. Qed.
    Lemma fv_CB3 : tty (tFst (twk (Ev A)) :: tUnit :: Γ) (tren (upr (upr evc)) (C B)) (PredTy k (tren rgc EB3)).
    Proof.
      eapply ty_ren'; [exact fv_HGc | exact (rok_V_bind G A (kG i)) | exact (proj2 VB ltac:(lia)) |].
      rewrite PredTy_ren, uuevc_Ec. reflexivity.
    Qed.
  End WithB.

  Lemma eq_Elv_fallT j x y (VB : Vty q (evar A (kG i) :: G) B (kT j)) :
    tty Γ x (E0f (kT j) EB3) -> tty Γ y (tinst (Fff (kT j) EB3) x) ->
    teq Γ (Elv (kpi (kG i) (kT j)) (Cv (tfall i (kT j) A B)) x y)
      (tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
        (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp (tren r3 y) (tV 2)))))) (tSort TS).
  Proof.
    intros Hx Hy. rewrite Cv_fall. unfold Elv at 1. cbn [kpi fallC].
    fold (body5f (kT j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))).
    pose proof (ty_body5f Γ i (Ev A) (Cv A) EB3 _ fv_wf fv_EvA fv_CvA j (fv_EB3 _ VB) (fv_CB3 _ VB)) as Hb5.
    eapply E_trans; [exact (eq_beta2 Γ _ _ _ (tSort TS) x y _ _ fv_wf (ty_E0f _ _ _ fv_wf (fv_EB3 _ VB))
      (ty_Fff _ _ _ fv_wf (fv_EB3 _ VB)) Hb5 Hx Hy) |].
    assert (Heq : tinst2 (body5f (kT j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))) x y =
      tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
        (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp (tren r3 y) (tV 2)))))).
    { clear Hx Hy Hb5. unfold body5f, Cv, r3. unfold rC. sn. }
    rewrite <- Heq. apply E_refl. change (tSort TS) with (tinst2 (tSort TS) x y).
    eapply ty_subst2; [exact fv_wf | exact Hb5 | exact Hx | exact Hy].
  Qed.

  Lemma eq_Elv_fallG j y (VB : Vty q (evar A (kG i) :: G) B (kG j)) :
    tty Γ y (G0f (kG j) EB3) ->
    teq Γ (Elv (kpi (kG i) (kG j)) (Cv (tfall i (kG j) A B)) tTt y)
      (tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
        (Elv (kG j) (Cv B) tTt (tApp (tren r3 y) (tV 2)))))) (tSort TS).
  Proof.
    intros Hy. pose proof (ty_G0f Γ EB3 fv_wf j (fv_EB3 _ VB)) as HG0.
    rewrite Cv_fall. unfold Elv at 1. cbn [kpi fallC].
    fold (body4f (kG j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))).
    pose proof (ty_body4f Γ i (Ev A) (Cv A) EB3 _ fv_wf fv_EvA fv_CvA j (fv_EB3 _ VB) (fv_CB3 _ VB)) as Hb4.
    eapply E_trans; [exact (E_beta Γ _ _ (tSort TS) y _ HG0 Hb4 Hy) |].
    assert (Heq : tinst (body4f (kG j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))) y =
      tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0))
        (Elv (kG j) (Cv B) tTt (tApp (tren r3 y) (tV 2)))))).
    { clear Hy Hb4 HG0. unfold body4f, Cv, r3. unfold rC. sn. }
    rewrite <- Heq. apply E_refl. change (tSort TS) with (tinst (tSort TS) y). eapply T_subst; [exact HG0 | exact Hb4 | exact Hy].
  Qed.

  Lemma eq_Elv_fallP x y :
    Elv (kpi (kG i) kP) (Cv (tfall i kP A B)) x y =
      tPi tUnit (tPi (tFst (twk (Ev A))) (tPi (tApp (twk (twk (Cv A))) (tV 0)) (Elv kP (Cv B) tTt tTt))).
  Proof. rewrite Cv_fall. unfold Elv. cbn [kpi fallC]. unfold Cv, rC. sn. Qed.
End FallV.

(** ** ∀-elimination *)

Lemma Ec_inst_T j f a : Ec (Syntax.tinst (kT j) f a) = tApp (Ec f) (Ec a). Proof. reflexivity. Qed.
Lemma Ev_inst_T j f a : Ev (Syntax.tinst (kT j) f a) = tApp (Ev f) (Ev a). Proof. reflexivity. Qed.
Lemma Cv_inst_nP k f a : isP k = false -> Cv (Syntax.tinst k f a) = tApp (Cv f) (Ev a).
Proof. intros H. unfold Cv. cbn [C]. rewrite H. cbn [tren]. fold (Cv f). rewrite Cv_Ec. reflexivity. Qed.

Lemma s_inst_q G f a A B i k q : q <= ph G -> Pwfq q G ->
  Tbody q G f (tfall i k A B) (kpi (kG i) k) -> Tbody q G a A (kG i) -> Vty q (evar A (kG i) :: G) B k ->
  Tbody q G (Syntax.tinst k f a) (inst1 B a) k.
Proof.
  intros Hq HW Tf Ta VB.
  destruct Tf as (_ & Ef & Cf & Vf). destruct Ta as (VA & Ea & Ca & Va).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  split; [eapply Vty_inst1; eauto |].
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  split; [|split].
  - destruct k as [j|j|]; cbn [E isT].
    + rewrite E_inst1. eapply T_app'; [eapply T_conv; [exact Ef | apply eq_Ele_fallT; [exact HwE | exact EB]] | exact Ea |].
      unfold tinst. rewrite Ele_sub. reflexivity.
    + unfold Ele. apply T_tt; auto.
    + unfold Ele. apply T_tt; auto.
  - intros Hq1. specialize (Cf Hq1). specialize (Ca Hq1). specialize (HwC Hq1).
    assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
    assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k))
      by exact (ty_EB_C G A (kG i) B k (proj1 (twf_inv _ _ HwC1)) EB).
    assert (Eca : tty (ctxC G) (Ec a) tUnit) by exact (eC_ty G a A (kG i) HwC Ea).
    assert (Ecf : tty (ctxC G) (Ec f) (Ele (kpi (kG i) k) (fallE k (tren (upr ece) (E B))))).
    { rewrite <- (Ec_fall i k A B). apply eC_ty; auto. }
    rewrite Ec_fall in Cf. destruct k as [j|j|]; cbn [C isP].
    + eapply T_app'; [eapply T_conv; [exact Cf | apply eq_Elc_fallT; [exact HwC | exact EB' |]] | exact Eca |].
      { eapply T_conv; [exact Ecf | apply eq_Ele_fallT; [exact HwC | exact EB']]. }
      rewrite Ec_inst_T, Ec_inst1'. sn.
    + eapply T_app'; [eapply T_conv; [exact Cf | apply eq_Elc_fallG; [exact HwC | exact EB']] | exact Eca |].
      rewrite Ec_inst1'. unfold G0f. unfold Elc. sn.
    + unfold Elc. apply T_tt; auto.
  - intros Hq2. specialize (Vf Hq2). specialize (Va Hq2). specialize (HwV Hq2).
    assert (Hq1 : 1 <= q) by lia. specialize (Cf Hq1). specialize (Ca Hq1). specialize (HwC Hq1).
    assert (Eva : tty (ctxV G) (Ev a) tUnit) by exact (eV_ty G a A (kG i) HwV Ea).
    assert (Cva : tty (ctxV G) (Cv a) (tFst (Ev A))) by exact (vC_ty G a A (kG i) HwV Ca).
    assert (EB3 : tty (tUnit :: ctxV G) (tren (upr eve) (E B)) (codeTy k))
      by (eapply ty_ren'; [exact (fe_G1 _ HwV) | exact (rok_E_bindV G A (kG i)) | exact EB | apply codeTy_ren]).
    assert (Evf : tty (ctxV G) (Ev f) (Ele (kpi (kG i) k) (fallE k (tren (upr eve) (E B))))).
    { rewrite <- (Ev_fall i k A B). apply eV_ty; auto. }
    assert (Cvf : tty (ctxV G) (Cv f) (Elc (kpi (kG i) k) (fallE k (tren (upr eve) (E B))) (Ev f))).
    { rewrite <- (Ev_fall i k A B). apply vC_ty; auto. }
    unfold tinst3 in *. rewrite Cv_inst1. destruct k as [j|j|].
    + assert (Hx : tty (ctxV G) (Ev f) (E0f (kT j) (tren (upr eve) (E B))))
        by (eapply T_conv; [exact Evf | apply eq_Ele_fallT; [exact HwV | exact EB3]]).
      assert (Hy : tty (ctxV G) (Cv f) (tinst (Fff (kT j) (tren (upr eve) (E B))) (Ev f))).
      { eapply T_conv; [exact Cvf |]. rewrite inst_Fff. apply eq_Elc_fallT; [exact HwV | exact EB3 | exact Hx]. }
      cbn [V]. eapply T_app3; [eapply T_conv; [exact Vf | eapply eq_Elv_fallT; eauto] | exact Eva | | |].
      * unfold tinst. cbn. rewrite sc_wk. exact Cva.
      * unfold tinst2. cbn. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Va.
      * rewrite Ev_inst_T, Cv_inst_nP by reflexivity. unfold tinst3. sn.
    + assert (Hy : tty (ctxV G) (Cv f) (G0f (kG j) (tren (upr eve) (E B)))).
      { eapply T_conv; [exact Cvf | apply eq_Elc_fallG; [exact HwV | exact EB3]]. }
      change (Elv (kpi (kG i) (kG j)) (Cv (tfall i (kG j) A B)) (Ev f) (Cv f))
        with (Elv (kpi (kG i) (kG j)) (Cv (tfall i (kG j) A B)) tTt (Cv f)) in Vf.
      cbn [V]. eapply T_app3; [eapply T_conv; [exact Vf | eapply eq_Elv_fallG; eauto] | exact Eva | | |].
      * unfold tinst. cbn. rewrite sc_wk. exact Cva.
      * unfold tinst2. cbn. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Va.
      * rewrite Cv_inst_nP by reflexivity. unfold tinst3. unfold Elv. sn.
    + cbn [V]. eapply T_app3; [rewrite eq_Elv_fallP in Vf; exact Vf | exact Eva | | |].
      * unfold tinst. cbn. rewrite sc_wk. exact Cva.
      * unfold tinst2. cbn. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Va.
      * unfold tinst3. unfold Elv. sn.
Qed.

Lemma s_inst G f a A B i k : Ptyp G f (tfall i k A B) (kpi (kG i) k) -> Ptyp G a A (kG i) ->
  Pisty (evar A (kG i) :: G) B k -> Ptyp G (Syntax.tinst k f a) (inst1 B a) k.
Proof.
  intros IHf IHa IHB q Hq HW. pose proof (IHa q Hq HW) as Ta.
  apply (s_inst_q G f a A B i k q); auto. apply IHB; [exact Hq | apply Pwfq_ext; [exact HW | exact (proj1 Ta)]].
Qed.

(** ** Substitution lemmas for equalities *)

Lemma eq_subst2 Γ X0 X1 t u T a c :
  twf Γ -> teq (X1 :: X0 :: Γ) t u T -> tty Γ a X0 -> tty Γ c (tinst X1 a) ->
  teq Γ (tinst2 t a c) (tinst2 u a c) (tinst2 T a c).
Proof.
  intros HG Ht Ha Hc. destruct subst_lemma as [_ [_ [H _]]]. unfold tinst2. eapply H; [exact Ht | exact HG |].
  intros [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Ha.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply T_var; [exact HG | exact Hn].
Qed.

Lemma eq_errsub Γ i EcA t u T : twf Γ -> tty Γ EcA (GCodeTy i) ->
  teq (tFst (twk EcA) :: tUnit :: Γ) t u T ->
  teq (tUnit :: Γ) (tsubst (errsub EcA) t) (tsubst (errsub EcA) u) (tsubst (errsub EcA) T).
Proof.
  intros HG HA Ht. pose proof (fe_G1 _ HG) as HG1. destruct subst_lemma as [_ [_ [H _]]]. eapply H; [exact Ht | exact HG1 |].
  intros [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold errsub. eapply T_snd'; [eapply T_wk'; [exact HA | apply T_unit, HG | reflexivity] |]. sn.
  - injection E' as <-. cbn. eapply T_var'; [exact HG1 | reflexivity].
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold errsub. cbn. eapply T_var'; [exact HG1 | cbn; rewrite Hn; cbn; sn].
Qed.

(** ** ∀-β *)

Lemma s_fall_beta G A b B a i k : Pisty G A (kG i) -> Ptyp (evar A (kG i) :: G) b B k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  Ptyp G a A (kG i) ->
  Ptmeq G (Syntax.tinst k (Syntax.tLam k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros IHA IHb IHirr IHa q Hq HW. pose proof (IHa q Hq HW) as Ta. pose proof (IHA q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHb q Hq HW1) as Tb.
  pose proof (s_Lam G A b B i k IHA IHb IHirr q Hq HW) as Tl.
  pose proof (s_inst_q G (Syntax.tLam k A b) a A B i k q Hq HW Tl Ta (proj1 Tb)) as Tp.
  destruct Tp as (VBa & Ep & Cp & _). destruct Ta as (_ & Ea & Ca & _). destruct Tb as (VB & Eb & Cb & _).
  destruct VA as [EA CA]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele k (E (inst1 B a)))) by (eapply ty_inst1_E; eauto).
  assert (HEq : teq (ctxE G) (E (Syntax.tinst k (Syntax.tLam k A b) a)) (E (inst1 b a)) (Ele k (E (inst1 B a)))).
  { destruct k as [j|j|]; cbn [E isT].
    - rewrite !E_inst1. replace (Ele (kT j) (tinst (E B) (E a))) with (tinst (Ele (kT j) (E B)) (E a))
        by (unfold tinst; rewrite Ele_sub; reflexivity).
      eapply E_beta; [apply T_unit; exact HwE | exact Eb | exact Ea].
    - apply unit_eq; [unfold Ele; apply T_tt; auto | exact Er].
    - apply unit_eq; [unfold Ele; apply T_tt; auto | exact Er]. }
  split; [exact VBa | split; [split; [exact Ep | split; [exact Er | exact HEq]] |]].
  intros Hq1. specialize (Cp Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (HwC Hq1).
  assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (Eca : tty (ctxC G) (Ec a) tUnit) by exact (eC_ty G a A (kG i) HwC Ea).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc k (Ec (inst1 B a)) (Ec (inst1 b a)))) by (eapply ty_inst1_C; eauto).
  split; [exact Cp | split; [exact Cr |]].
  assert (Hirr : teq (ctxC (evar A (kG i) :: G)) (tren rgc (tsubst (errsub (Ec A)) (C b))) (C b) (Elc k (Ec B) (Ec b)))
    by exact (irr_C G A i b B k q Hq1 Hq HW (conj EA CA) IHirr).
  assert (Hsub : teq (ctxC G) (tinst (tsubst (errsub (Ec A)) (C b)) (Ec a)) (C (inst1 b a))
                     (Elc k (Ec (inst1 B a)) (Ec (inst1 b a)))).
  { replace (tinst (tsubst (errsub (Ec A)) (C b)) (Ec a)) with (tinst2 (tren rgc (tsubst (errsub (Ec A)) (C b))) (Ec a) (C a))
      by (unfold tinst, tinst2, rgc; rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    rewrite C_inst1, !Ec_inst1. replace (Elc k (tinst2 (Ec B) (Ec a) (C a)) (tinst2 (Ec b) (Ec a) (C a)))
      with (tinst2 (Elc k (Ec B) (Ec b)) (Ec a) (C a)) by (unfold tinst2; rewrite Elc_sub; reflexivity).
    cbn [ctxC] in Hirr. eapply eq_subst2; [exact HwC | exact Hirr | exact Eca |].
    unfold tinst. unfold Elc. cbn. rewrite sc_wk. exact Ca. }
  assert (Hbeta : isP k = false -> teq (ctxC G) (C (Syntax.tinst k (Syntax.tLam k A b) a)) (tinst (tsubst (errsub (Ec A)) (C b)) (Ec a))
                     (Elc k (Ec (inst1 B a)) (Ec (inst1 b a)))).
  { intros HnP. cbn [C]. rewrite HnP. rewrite !Ec_inst1'.
    replace (Elc k (tinst (tren (upr ece) (E B)) (Ec a)) (tinst (tren (upr ece) (E b)) (Ec a)))
      with (tinst (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b))) (Ec a)) by (unfold tinst; rewrite Elc_sub; reflexivity).
    eapply E_beta; [apply T_unit; exact HwC | | exact Eca].
    replace (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b))) with (tsubst (errsub (Ec A)) (Elc k (Ec B) (Ec b))).
    - eapply ty_errsub; [exact HwC | exact (eC_code G A (kG i) HwC EA) | exact Cb].
    - rewrite Elc_sub, !Ec_rgc, !errsub_rgc. reflexivity. }
  destruct k as [j|j|].
  - eapply E_conv; [eapply E_trans; [apply Hbeta; reflexivity | exact Hsub] | apply E_sym; eapply convC; eauto].
  - eapply E_conv; [eapply E_trans; [apply Hbeta; reflexivity | exact Hsub] | apply E_sym; eapply convC; eauto].
  - apply unit_eq; [unfold Elc; apply T_tt; auto | exact Cr].
Qed.

(** ** ∀-η *)

Lemma s_fall_eta G A B f g i k : Pisty G A (kG i) ->
  Ptyp G f (tfall i k A B) (kpi (kG i) k) -> Ptyp G g (tfall i k A B) (kpi (kG i) k) ->
  Ptmeq (evar A (kG i) :: G) (Syntax.tinst k (Syntax.wk f) (tvar 0)) (Syntax.tinst k (Syntax.wk g) (tvar 0)) B k ->
  Ptmeq G f g (tfall i k A B) (kpi (kG i) k).
Proof.
  intros IHA IHf IHg IHe q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IHf q Hq HW) as (Vp & Ef & Cf & _). destruct (IHg q Hq HW) as (_ & Eg & Cg & _).
  destruct (IHe q Hq HW1) as (VB & (_ & _ & He) & Hc).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (HE : teq (ctxE G) (E f) (E g) (Ele (kpi (kG i) k) (E (tfall i k A B)))).
  { destruct k as [j|j|].
    - cbn [E]. eapply E_conv; [| apply E_sym, eq_Ele_fallT; [exact HwE | exact EB]].
      apply (eq_eta1 _ _ _ _ _ (TU 0)); [exact HwE | apply T_unit, HwE | | |].
      + eapply T_conv; [exact Ef | apply eq_Ele_fallT; [exact HwE | exact EB]].
      + eapply T_conv; [exact Eg | apply eq_Ele_fallT; [exact HwE | exact EB]].
      + cbn [E isT] in He. rewrite !E_wk in He. exact He.
    - apply unit_eq; [exact Ef | exact Eg].
    - apply unit_eq; [exact Ef | exact Eg]. }
  split; [exact Vp | split; [split; [exact Ef | split; [exact Eg | exact HE]] |]].
  intros Hq1. specialize (Cf Hq1). specialize (Cg Hq1). specialize (Hc Hq1). specialize (HwC Hq1).
  destruct Hc as (_ & _ & Hc).
  assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by exact (eC_code G A (kG i) HwC EA).
  assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k))
    by exact (ty_EB_C G A (kG i) B k (proj1 (twf_inv _ _ HwC1)) EB).
  assert (Cg' : tty (ctxC G) (C g) (Elc (kpi (kG i) k) (Ec (tfall i k A B)) (Ec f))).
  { eapply T_conv; [exact Cg |]. apply E_sym. eapply (convC G q (tfall i k A B)); eauto. }
  split; [exact Cf | split; [exact Cg |]].
  cbn [ctxC] in Hc. rewrite Ec_fall in Cf, Cg' |- *.
  assert (Hc' : isP k = false ->
    teq (tUnit :: ctxC G) (tApp (twk (C f)) (tV 0)) (tApp (twk (C g)) (tV 0))
        (Elc k (tren (upr ece) (E B)) (tsubst (errsub (Ec A)) (Ec (Syntax.tinst k (Syntax.wk f) (tvar 0)))))).
  { intros HnP. cbn [C] in Hc. rewrite HnP in Hc. rewrite !C_wk in Hc. change (Ec (tvar 0)) with (tV 1) in Hc.
    pose proof (eq_errsub (ctxC G) i (Ec A) _ _ _ HwC EcA Hc) as H.
    replace (tsubst (errsub (Ec A)) (tApp (twk (twk (C f))) (tV 1))) with (tApp (twk (C f)) (tV 0)) in H by (unfold errsub; sn).
    replace (tsubst (errsub (Ec A)) (tApp (twk (twk (C g))) (tV 1))) with (tApp (twk (C g)) (tV 0)) in H by (unfold errsub; sn).
    rewrite Elc_sub, (Ec_rgc B), errsub_rgc in H. exact H. }
  destruct k as [j|j|].
  - assert (Ecf : tty (ctxC G) (Ec f) (E0f (kT j) (tren (upr ece) (E B)))).
    { eapply T_conv; [| apply eq_Ele_fallT; [exact HwC | exact EB']]. rewrite <- (Ec_fall i (kT j) A B). apply eC_ty; [exact HwC | exact Ef]. }
    eapply E_conv; [| apply E_sym, eq_Elc_fallT; [exact HwC | exact EB' | exact Ecf]].
    apply (eq_eta1 _ _ _ _ _ (TU 0)); [exact HwC | apply T_unit, HwC | | |].
    3: { pose proof (Hc' eq_refl) as H. replace (tsubst (errsub (Ec A)) (Ec (Syntax.tinst (kT j) (Syntax.wk f) (tvar 0))))
           with (tApp (twk (Ec f)) (tV 0)) in H; [exact H |].
         change (Ec (Syntax.tinst (kT j) (Syntax.wk f) (tvar 0))) with (tApp (Ec (Syntax.wk f)) (Ec (tvar 0))).
         change (Ec (tvar 0)) with (tV 1). rewrite Ec_wk. unfold errsub. sn. }
    + eapply T_conv; [exact Cf | apply eq_Elc_fallT; [exact HwC | exact EB' | exact Ecf]].
    + eapply T_conv; [exact Cg' | apply eq_Elc_fallT; [exact HwC | exact EB' | exact Ecf]].
  - eapply E_conv; [| apply E_sym, eq_Elc_fallG; [exact HwC | exact EB']].
    apply (eq_eta1 _ _ _ _ _ (TU 0)); [exact HwC | apply T_unit, HwC | | |].
    + eapply T_conv; [exact Cf | apply eq_Elc_fallG; [exact HwC | exact EB']].
    + eapply T_conv; [exact Cg' | apply eq_Elc_fallG; [exact HwC | exact EB']].
    + pose proof (Hc' eq_refl) as H. unfold Elc in H |- *. exact H.
  - apply unit_eq; [exact Cf | exact Cg'].
Qed.

(** ** ∀-irrelevance *)

Lemma s_fall_irr G A B f a b i k : haspred G Pc ->
  Ptyp G f (tfall i k A B) (kpi (kG i) k) -> Pisty (evar A (kG i) :: G) B k ->
  Ptyp G a A (kG i) -> Ptyp G b A (kG i) ->
  Ptmeq G (Syntax.tinst k f a) (Syntax.tinst k f b) (inst1 B a) k.
Proof.
  intros Hp IHf IHB IHa IHb q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  pose proof (IHf q Hq HW) as Tf. pose proof (IHa q Hq HW) as Ta. pose proof (IHb q Hq HW) as Tb.
  pose proof (Pwfq_ext _ _ _ _ HW (proj1 Ta)) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof (s_inst_q G f a A B i k q Hq HW Tf Ta VB) as (VBa & Ea' & Ca' & _).
  pose proof (s_inst_q G f b A B i k q Hq HW Tf Tb VB) as (_ & Eb' & Cb' & _).
  destruct Tf as (_ & Ef & Cf & _). destruct Ta as ([EA CA] & Ea & Ca & _). destruct Tb as (_ & Eb & Cb & _).
  destruct VB as [EB _]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (Hab : teq (ctxE G) (E a) (E b) (Ele (kG i) (E A))) by (apply unit_eq; [exact Ea | exact Eb]).
  assert (Hcode : teq (ctxE G) (E (inst1 B b)) (E (inst1 B a)) (codeTy k)) by (eapply eq_inst1_E; eauto; apply E_sym, Hab).
  split; [exact VBa | split].
  - split; [exact Ea' | split; [eapply T_conv; [exact Eb' | apply eq_Ele; [exact HwE | exact Hcode]] |]].
    destruct k as [j|j|]; cbn [E isT].
    + eapply C_app'; [apply E_refl; eapply T_conv; [exact Ef | apply eq_Ele_fallT; [exact HwE | exact EB]] | exact Hab |].
      rewrite E_inst1. unfold tinst. rewrite Ele_sub. reflexivity.
    + apply E_refl. unfold Ele. apply T_tt; exact HwE.
    + apply E_refl. unfold Ele. apply T_tt; exact HwE.
  - intros Hq1. specialize (Cf Hq1). specialize (Ca' Hq1). specialize (Cb' Hq1). specialize (HwC Hq1).
    assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
    assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k))
      by exact (ty_EB_C G A (kG i) B k (proj1 (twf_inv _ _ HwC1)) EB).
    assert (Habc : teq (ctxC G) (Ec a) (Ec b) tUnit) by exact (eC_eq G a b A (kG i) HwC Hab).
    split; [exact Ca' | split].
    + eapply T_conv; [exact Cb' | apply eq_Elc; [exact HwC | | apply E_refl, eC_ty; [exact HwC | exact Eb']]].
      unfold Ec. rewrite <- (codeTy_ren ece). apply (proj2 (embC G HwC)). exact Hcode.
    + rewrite Ec_fall in Cf. destruct k as [j|j|]; cbn [C isP].
      * assert (Ecf : tty (ctxC G) (Ec f) (E0f (kT j) (tren (upr ece) (E B)))).
        { eapply T_conv; [| apply eq_Ele_fallT; [exact HwC | exact EB']]. rewrite <- (Ec_fall i (kT j) A B). apply eC_ty; [exact HwC | exact Ef]. }
        eapply C_app'; [apply E_refl; eapply T_conv; [exact Cf | apply eq_Elc_fallT; [exact HwC | exact EB' | exact Ecf]] | exact Habc |].
        rewrite Ec_inst_T, Ec_inst1'. sn.
      * eapply C_app'; [apply E_refl; eapply T_conv; [exact Cf | apply eq_Elc_fallG; [exact HwC | exact EB']] | exact Habc |].
        rewrite Ec_inst1'. unfold Elc. sn.
      * apply E_refl. unfold Elc. apply T_tt; exact HwC.
Qed.
