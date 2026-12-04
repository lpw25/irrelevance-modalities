(** * Soundness of the congruence rule for [∀]-codes. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** The erased code *)

Lemma eq_fallE Γ i kB EB EB' : twf Γ -> tty (tUnit :: Γ) EB (codeTy kB) -> teq (tUnit :: Γ) EB EB' (codeTy kB) ->
  teq Γ (fallE kB EB) (fallE kB EB') (codeTy (kpi (kG i) kB)).
Proof.
  intros HG HB QB. pose proof (fe_G1 Γ HG) as HG1.
  assert (HU : tty Γ tUnit (tSort (TU 0))) by (apply T_unit, HG).
  destruct kB as [j|j|]; cbn [fallE kpi codeTy lvl].
  - pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    pose proof (fe_G2 _ _ _ HG HB) as G2. pose proof (fe_G3 _ _ _ HG HB) as G3.
    pose proof (fe_app _ _ _ HG HB) as Happ.
    assert (QB3 : teq (tUnit :: E0f (kT j) EB :: Γ) (tren (upr S) EB) (tren (upr S) EB') (codeTy (kT j))).
    { eapply eq_ren'; [exact G3 | | exact QB | apply codeTy_ren]. apply rok_up'; [reflexivity | apply rok_wk]. }
    apply eq_mkT; [exact HG | eapply ty_lift; [exact HE0 | cbn; lia] | exact (ty_e0f _ _ _ HG HB) | | | | | |].
    + eapply T_lam; [exact HE0 | eapply ty_lift; [exact HF | cbn; lia]].
    + eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact (ty_fc0f _ _ _ HG HB)].
    + eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU 0) (TU j)); [exact HU | apply E_refl, HU | apply eq_Ele; [exact HG1 | exact QB]] | cbn; lia].
    + eapply C_lam; [exact HU | apply eq_erre; [exact HG1 | exact QB]].
    + eapply C_lam; [exact HE0 |]. eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU 0) (TU j)); [apply T_unit, G2 | apply E_refl, T_unit, G2 |] | cbn; lia].
      apply eq_Elc; [exact G3 | exact QB3 | apply E_refl, Happ].
    + eapply C_lam; [exact HE0 |].
      eapply E_conv; [eapply C_lam; [apply T_unit, G2 | apply eq_errc; [exact G3 | exact QB3 | apply E_refl, Happ]] |].
      apply E_sym. eapply eq_beta_wk; [exact HG | exact HE0 | exact HF].
  - apply eq_mkG; [exact HG | | |].
    + apply (T_piU _ _ _ 0 j); [exact HU | apply ty_Elc; [exact HG1 | exact HB | apply T_tt, HG1] | lia | lia].
    + eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU 0) (TU j)); [exact HU | apply E_refl, HU |] | cbn; lia].
      apply eq_Elc; [exact HG1 | exact QB | apply E_refl, T_tt, HG1].
    + eapply C_lam; [exact HU | apply eq_errc; [exact HG1 | exact QB | apply E_refl, T_tt, HG1]].
  - apply E_refl, T_tt, HG.
Qed.

(** ** The contracted code *)

Section EqFallC.
  Context (Γ : list ttm) (i : nat) (EcA EcA' CA CA' EB CB CB' : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (GCodeTy i)) (HCA : tty Γ CA (tPi (tFst EcA) (tSort TS)))
    (QA : teq Γ EcA EcA' (GCodeTy i)) (QCA : teq Γ CA CA' (tPi (tFst EcA) (tSort TS))).

  Lemma eq_fallC_T j (HB : tty (tUnit :: Γ) EB (codeTy (kT j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kT j) (tren rgc EB)))
    (QCB : teq (tFst (twk EcA) :: tUnit :: Γ) CB CB' (PredTy (kT j) (tren rgc EB))) :
    teq Γ (fallC (kT j) EcA CA CB) (fallC (kT j) EcA' CA' CB') (PredTy (kpi (kG i) (kT j)) (fallE (kT j) EB)).
  Proof.
    pose proof (ty_E0f _ _ _ HG HB) as HE0. pose proof (ty_Fff _ _ _ HG HB) as HF.
    cbn [kpi fallE fallC lvl]. fold (Fff (kT j) EB) (E0f (kT j) EB).
    eapply E_conv; [| apply E_sym, PredTy_mkT; [exact HG | eapply ty_lift; [exact HE0 | cbn; lia] | exact (ty_e0f _ _ _ HG HB)
                                                | eapply ty_lift; [exact HF | cbn; lia] |]].
    2: { eapply (ty_code_c0 _ _ _ _ (TU j) (TU (max i j))); [exact HG | exact HE0 | eapply ty_lift; [exact HF | cbn; lia] | exact (ty_fc0f _ _ _ HG HB)]. }
    eapply C_lam; [exact HE0 |]. eapply C_lam; [exact HF |].
    assert (G1 : twf (tUnit :: Fff (kT j) EB :: E0f (kT j) EB :: Γ)) by (eapply f2_G2; eauto).
    assert (G3 : twf (tFst (tren (plus 3) EcA) :: tUnit :: Fff (kT j) EB :: E0f (kT j) EB :: Γ)) by (eapply f2_G3; eauto).
    assert (G5 : twf (tApp (tren (plus 4) CA) (tV 0) :: tFst (tren (plus 3) EcA) :: tUnit :: Fff (kT j) EB :: E0f (kT j) EB :: Γ))
      by (eapply f2_G4; eauto).
    apply (C_pi _ _ _ _ _ (TU 0) TS); [apply T_unit; eapply f2_G1; eauto | apply E_refl, T_unit; eapply f2_G1; eauto |].
    apply (C_pi _ _ _ _ _ (TU i) TS); [eapply f2_c2; eauto | |].
    { eapply C_fst'; [eapply eq_ren'; [exact G1 | | exact QA | reflexivity] | reflexivity]. unfold rok. cond0. }
    apply (C_pi _ _ _ _ _ TS TS); [eapply f2_v3; eauto | |].
    { eapply C_app'; [eapply eq_ren'; [exact G3 | | exact QCA | cbn; rn] | apply E_refl; eapply T_var'; [exact G3 | cbn; rn] | reflexivity].
      unfold rok. cond0. }
    apply (eq_Elv _ _ (tren (rC 5) (tren rgc EB))).
    - (eapply eq_ren'; [exact G5 | | exact QCB | apply PredTy_ren]; unfold rok; cond2).
    - apply E_refl. eapply (T_app' _ _ _ tUnit (Ele (kT j) (tren (upr (plus 5)) EB))).
      + eapply T_var'; [exact G5 | cbn; unfold E0f; rn].
      + eapply T_var'; [exact G5 | reflexivity].
      + unfold rC, rgc. sn.
    - apply E_refl. eapply (T_app' _ _ _ tUnit (Elc (kT j) (tren (upr (plus 4)) (tren (upr S) EB)) (tApp (tV 5) (tV 0)))).
      + eapply T_var'; [exact G5 | cbn; unfold Fff; rn].
      + eapply T_var'; [exact G5 | reflexivity].
      + unfold rC, rgc. sn.
  Qed.

  Lemma eq_fallC_G j (HB : tty (tUnit :: Γ) EB (codeTy (kG j)))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy (kG j) (tren rgc EB)))
    (QCB : teq (tFst (twk EcA) :: tUnit :: Γ) CB CB' (PredTy (kG j) (tren rgc EB))) :
    teq Γ (fallC (kG j) EcA CA CB) (fallC (kG j) EcA' CA' CB') (PredTy (kpi (kG i) (kG j)) (fallE (kG j) EB)).
  Proof.
    assert (HG0 : tty Γ (G0f (kG j) EB) (tSort (TU j))) by (eapply ty_G0f; eauto).
    pose proof (fe_G1 _ HG) as HG1.
    cbn [kpi fallE fallC PredTy lvl]. fold (G0f (kG j) EB).
    eapply E_conv; [| eapply (C_pi _ _ _ _ _ (TU (max i j)) (TU 0));
      [eapply ty_lift; [exact HG0 | cbn; lia] | apply E_sym; eapply eq_lift; [apply eq_fst_mkG; [exact HG | exact HG0 |] | lia] |
       apply E_refl, T_sortS; eapply twf_cons; [exact HG | eapply ty_lift; [exact HG0 | apply (Nat.le_max_r i j)]]]].
    2: { eapply T_lam; [apply T_unit, HG | apply ty_errc; [exact HG1 | exact HB | apply T_tt, HG1]]. }
    eapply C_lam; [exact HG0 |].
    assert (G1 : twf (tUnit :: G0f (kG j) EB :: Γ)) by (eapply fo_G2; eauto).
    assert (G3 : twf (tFst (tren (plus 2) EcA) :: tUnit :: G0f (kG j) EB :: Γ)) by (eapply fo_G3; eauto).
    assert (G4 : twf (tApp (tren (plus 3) CA) (tV 0) :: tFst (tren (plus 2) EcA) :: tUnit :: G0f (kG j) EB :: Γ))
      by (eapply fo_G4; eauto).
    apply (C_pi _ _ _ _ _ (TU 0) TS); [apply T_unit; eapply fo_G1; eauto | apply E_refl, T_unit; eapply fo_G1; eauto |].
    apply (C_pi _ _ _ _ _ (TU i) TS); [eapply fo_c2; eauto | |].
    { eapply C_fst'; [eapply eq_ren'; [exact G1 | | exact QA | reflexivity] | reflexivity]. unfold rok. cond0. }
    apply (C_pi _ _ _ _ _ TS TS); [eapply fo_v3; eauto | |].
    { eapply C_app'; [eapply eq_ren'; [exact G3 | | exact QCA | cbn; rn] | apply E_refl; eapply T_var'; [exact G3 | cbn; rn] | reflexivity].
      unfold rok. cond0. }
    apply (eq_Elv _ _ (tren (rC 4) (tren rgc EB))).
    - (eapply eq_ren'; [exact G4 | | exact QCB | apply PredTy_ren]; unfold rok; cond2).
    - apply E_refl, T_tt, G4.
    - apply E_refl. eapply (T_app' _ _ _ tUnit (Elc (kG j) (tren (upr (plus 4)) EB) tTt)).
      + eapply T_var'; [exact G4 | cbn; unfold G0f; rn].
      + eapply T_var'; [exact G4 | reflexivity].
      + unfold rC, rgc. unfold Elc. sn.
  Qed.

  Lemma eq_fallC_P (HB : tty (tUnit :: Γ) EB (codeTy kP))
    (HCB : tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy kP (tren rgc EB)))
    (QCB : teq (tFst (twk EcA) :: tUnit :: Γ) CB CB' (PredTy kP (tren rgc EB))) :
    teq Γ (fallC kP EcA CA CB) (fallC kP EcA' CA' CB') (PredTy (kpi (kG i) kP) (fallE kP EB)).
  Proof.
    cbn [kpi fallE fallC PredTy].
    assert (HU : tty Γ tUnit (tSort (TU 0))) by (apply T_unit, HG).
    assert (G2 : twf (tFst (twk EcA) :: tUnit :: Γ)) by (eapply fc_D2; eauto).
    assert (HV : tty (tFst (twk EcA) :: tUnit :: Γ) (tApp (tren (plus 2) CA) (tV 0)) (tSort TS)).
    { eapply T_appS; [| eapply T_var'; [exact G2 | reflexivity]].
      eapply ty_ren'; [exact G2 | | exact HCA | cbn; rn]. unfold rok. cond0. }
    apply (C_pi _ _ _ _ _ (TU 0) TS); [exact HU | apply E_refl, HU |].
    apply (C_pi _ _ _ _ _ (TU i) TS); [eapply T_fst'; [eapply T_wk'; [exact HA | exact HU | reflexivity] | reflexivity] | |].
    { eapply C_fst'; [eapply E_wk'; [exact QA | exact HU | reflexivity] | reflexivity]. }
    apply (C_pi _ _ _ _ _ TS TS); [exact HV | |].
    { eapply C_app'; [eapply eq_ren'; [exact G2 | | exact QCA | cbn; rn] | apply E_refl; eapply T_var'; [exact G2 | cbn; rn] | reflexivity].
      unfold rok. cond0. }
    change (teq (tApp (tren (plus 2) CA) (tV 0) :: tFst (twk EcA) :: tUnit :: Γ) (tren (rC 3) CB) (tren (rC 3) CB')
              (tren (rC 3) (PredTy kP (tren rgc EB)))).
    eapply eq_ren; [eapply twf_cons; [exact G2 | exact HV] | | exact QCB]. cond2.
  Qed.
End EqFallC.

Lemma eq_fallC Γ i kB EcA EcA' CA CA' EB CB CB' : twf Γ ->
  tty Γ EcA (GCodeTy i) -> tty Γ CA (tPi (tFst EcA) (tSort TS)) ->
  teq Γ EcA EcA' (GCodeTy i) -> teq Γ CA CA' (tPi (tFst EcA) (tSort TS)) ->
  tty (tUnit :: Γ) EB (codeTy kB) -> tty (tFst (twk EcA) :: tUnit :: Γ) CB (PredTy kB (tren rgc EB)) ->
  teq (tFst (twk EcA) :: tUnit :: Γ) CB CB' (PredTy kB (tren rgc EB)) ->
  teq Γ (fallC kB EcA CA CB) (fallC kB EcA' CA' CB') (PredTy (kpi (kG i) kB) (fallE kB EB)).
Proof. intros. destruct kB; [eapply eq_fallC_T | eapply eq_fallC_G | eapply eq_fallC_P]; eauto. Qed.

Lemma sr_cong_fall G A A' B B' i k :
  Ptmeq G A A' (tsort (kG i)) (usort (kG i)) -> Ptmeq (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  Ptmeq G (tfall i k A B) (tfall i k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros IHA IHB q Hq HW.
  destruct (IHA q Hq HW) as (_ & (EA1 & EA2 & EAe) & CAs).
  pose proof HW as (HwE & HwC & _).
  assert (HS : teq (ctxE G) (Ele (usort (kG i)) (E (Syntax.tsort (kG i)))) (codeTy (kG i)) (tSort (TU (lvl (usort (kG i))))))
    by (apply eq_Ele_sort, HwE).
  assert (EA : tty (ctxE G) (E A) (codeTy (kG i))) by (eapply T_conv; eauto).
  assert (EA' : tty (ctxE G) (E A') (codeTy (kG i))) by (eapply T_conv; eauto).
  assert (EAq : teq (ctxE G) (E A) (E A') (codeTy (kG i))) by (eapply E_conv; eauto).
  assert (CAp : 1 <= q -> tty (ctxC G) (C A) (PredTy (kG i) (Ec A)) /\ tty (ctxC G) (C A') (PredTy (kG i) (Ec A')) /\
                         teq (ctxC G) (C A) (C A') (PredTy (kG i) (Ec A))).
  { intros Hq1. specialize (HwC Hq1). destruct (CAs Hq1) as (C1 & C2 & C3).
    unfold Ec in C1 at 1, C2 at 1, C3 at 1. rewrite E_sort_ren in C1, C2, C3.
    split; [| split].
    - eapply T_conv; [exact C1 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply T_conv; [exact C2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply E_conv; [exact C3 | apply eq_Elc_sort; [auto | apply eC_code; auto]]. }
  assert (VA : Vty q G A (kG i)) by (split; [exact EA | intros; apply CAp; lia]).
  assert (VA' : Vty q G A' (kG i)) by (split; [exact EA' | intros; apply CAp; lia]).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Pwfq_ext _ _ _ _ HW VA') as HW1'.
  destruct (IHB q Hq HW1) as (_ & (EB1 & EB2 & EBe) & CBs).
  pose proof HW1 as (HwE1 & HwC1 & _). pose proof HW1' as (HwE1' & HwC1' & _).
  assert (EB : tty (ctxE (evar A (kG i) :: G)) (E B) (codeTy k)) by (eapply T_conv; [exact EB1 | apply eq_Ele_sort, HwE1]).
  assert (EB' : tty (ctxE (evar A (kG i) :: G)) (E B') (codeTy k)) by (eapply T_conv; [exact EB2 | apply eq_Ele_sort, HwE1]).
  assert (EBq : teq (ctxE (evar A (kG i) :: G)) (E B) (E B') (codeTy k)) by (eapply E_conv; [exact EBe | apply eq_Ele_sort, HwE1]).
  (* the erased context of the codomain does not depend on the domain *)
  assert (EB'' : tty (ctxE (evar A' (kG i) :: G)) (E B') (codeTy k)) by exact EB'.
  assert (EBu : tty (tUnit :: ctxE G) (E B) (codeTy k)) by exact EB.
  assert (EBu' : tty (tUnit :: ctxE G) (E B') (codeTy k)) by exact EB'.
  assert (EBqu : teq (tUnit :: ctxE G) (E B) (E B') (codeTy k)) by exact EBq.
  apply s_code_eq; [exact HW | cbn [E]; apply ty_fallE; auto | cbn [E]; apply ty_fallE; auto | cbn [E]; apply eq_fallE; auto |].
  intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1). specialize (HwC1' Hq1). destruct (CAp Hq1) as (CA & CA' & CAq).
  destruct (CBs Hq1) as (C1 & C2 & C3).
  assert (HSB : forall X, tty (ctxE (evar A (kG i) :: G)) (E X) (codeTy k) ->
            teq (ctxC (evar A (kG i) :: G)) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X)) (PredTy k (Ec X)) (tSort (TU (lvl (usort k))))).
  { intros X HX. unfold Ec at 1. rewrite E_sort_ren. apply eq_Elc_sort; [auto | apply (eC_code (evar A (kG i) :: G)); auto]. }
  assert (CB : tty (ctxC (evar A (kG i) :: G)) (C B) (PredTy k (Ec B))) by (eapply T_conv; [exact C1 | apply HSB, EB]).
  assert (CB' : tty (ctxC (evar A (kG i) :: G)) (C B') (PredTy k (Ec B'))) by (eapply T_conv; [exact C2 | apply HSB, EB']).
  assert (CBq : teq (ctxC (evar A (kG i) :: G)) (C B) (C B') (PredTy k (Ec B))) by (eapply E_conv; [exact C3 | apply HSB, EB]).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy (kG i))) by (apply eC_code; auto).
  assert (EcA' : tty (ctxC G) (Ec A') (codeTy (kG i))) by (apply eC_code; auto).
  assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy (kG i))) by (apply eC_eqcode; auto).
  assert (HwC1c : twf (ctxC (evar A (kG i) :: G))) by exact HwC1.
  assert (HwC1c' : twf (ctxC (evar A' (kG i) :: G))) by exact HwC1'.
  cbn [ctxC] in CB, CB', CBq, HwC1, HwC1'.
  assert (Hc0 : twf (Ele (kG i) (Ec A') :: ctxC G)) by (apply twf_extE; auto).
  assert (CB'' : tty (ctxC (evar A' (kG i) :: G)) (C B') (PredTy k (Ec B'))).
  { cbn [ctxC]. eapply ctx_conv2; [exact HwC1' | apply ty_Ele; [exact HwC | exact EcA'] | apply E_sym, eq_Ele; [exact HwC | exact EcAq] | | | exact CB'].
    - apply ty_Elc; [exact Hc0 | eapply ty_wkcode; [exact EcA' | apply ty_Ele; auto] | apply ty_v0E; auto].
    - apply eq_Elc; [exact Hc0 | eapply E_wk'; [apply E_sym, EcAq | apply ty_Ele; auto | apply codeTy_ren] |].
      apply E_refl, ty_v0E; auto. }
  assert (H1 : twf (Ele (kG i) (Ec A) :: ctxC G)) by (apply twf_extE; auto).
  split; [| split].
  - apply fallC_typed; [exact HwC1c | exact EA | exact EB | exact CA | exact CB].
  - apply fallC_typed; [exact HwC1c' | exact EA' | exact EB'' | exact CA' | exact CB''].
  - rewrite Ec_fall. cbn [C]. apply eq_fallC; [auto | exact EcA | exact CA | exact EcAq | exact CAq | | |].
    + exact (ty_EB_C G A (kG i) B k H1 EB).
    + rewrite <- Ec_rgc. exact CB.
    + rewrite <- Ec_rgc. exact CBq.
Qed.
