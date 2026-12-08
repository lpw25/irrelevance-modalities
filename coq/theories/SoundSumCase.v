(** * Soundness of case analysis on sums. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc SoundCongJ SoundSum.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Generic target tools *)

Lemma sc_ren Γ Δ r t T : twf Δ -> rok r Γ Δ -> tty Γ t T -> tty Δ (tren r t) (tren r T).
Proof. intros HD Hr H. eapply ty_ren; eauto. Qed.

Lemma sc_ren' Γ Δ r t T T' : twf Δ -> rok r Γ Δ -> tty Γ t T -> tren r T = T' -> tty Δ (tren r t) T'.
Proof. intros HD Hr H <-. eapply ty_ren; eauto. Qed.

Lemma sc_reneq Γ Δ r t u T : twf Δ -> rok r Γ Δ -> teq Γ t u T -> teq Δ (tren r t) (tren r u) (tren r T).
Proof. intros HD Hr H. eapply eq_ren; eauto. Qed.

Lemma sc_wk1 X Γ t T : twf (X :: Γ) -> tty Γ t T -> tty (X :: Γ) (twk t) (twk T).
Proof. intros HD H. exact (ty_ren _ _ S t T HD (rok_wk X Γ) H). Qed.

Lemma sc_wk1eq X Γ t u T : twf (X :: Γ) -> teq Γ t u T -> teq (X :: Γ) (twk t) (twk u) (twk T).
Proof. intros HD H. exact (eq_ren _ _ S t u T HD (rok_wk X Γ) H). Qed.

Lemma sc_p2 r X : tren (upr (upr r)) (tren (plus 2) X) = tren (plus 2) (tren r X). Proof. apply sh_p2. Qed.

Ltac scq1 := first
  [ reflexivity
  | unfold twk; rewrite ?tsubst_tren, ?tren_tren, ?tren_tsubst, ?tsubst_tsubst, ?tren_as_tsubst, ?tsubst_tsubst;
    first [ apply tsubst_ext; intros [|[|[|[|?]]]]; reflexivity
          | apply tsubst_id_ext; intros [|[|[|[|?]]]]; reflexivity
          | symmetry; apply tsubst_id_ext; intros [|[|[|[|?]]]]; reflexivity ] ].
Ltac scq := first [ scq1 | f_equal; first [ scq1 | f_equal; first [ scq1 | f_equal; first [ scq1 | f_equal; scq1 ] ] ] ].

Ltac scvv G := eapply T_var'; [exact G | cbn [tnth option_map]; unfold Elv, Elc, twk; cbn [tren tsubst sg3 scons]; f_equal; scq].

Ltac scv := eapply T_var'; [solve [auto] | first
  [ cbn; unfold twk; rewrite ?Ele_ren, ?Elc_ren, ?tren_tren; reflexivity
  | cbn [tnth option_map]; unfold twk; rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, ?tren_tren; cbn [tren upr]; reflexivity ]].

(** ** The code of a relevant sum *)

Section SumT.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i)).

  Lemma sc_cEA : tty Γ (cE EA) (tSort (TU i)). Proof. exact (ty_cE Γ i EA HA). Qed.
  Lemma sc_cEB : tty Γ (cE EB) (tSort (TU i)). Proof. exact (ty_cE Γ i EB HB). Qed.
  Lemma sc_S0 : tty Γ (tSum (cE EA) (cE EB)) (tSort (TU i)). Proof. apply T_sum; [exact sc_cEA | exact sc_cEB]. Qed.
  Lemma sc_G1 : twf (tSum (cE EA) (cE EB) :: Γ). Proof. eapply twf_cons; [exact HG | exact sc_S0]. Qed.

  Lemma sc_sumCF_body :
    tty (tSum (cE EA) (cE EB) :: Γ)
      (tCase (tSort (TU (lvl (kT i)))) (Elc (kT i) (tren (plus 2) EA) (tV 0)) (Elc (kT i) (tren (plus 2) EB) (tV 0)) (tV 0))
      (tSort (TU i)).
  Proof.
    pose proof sc_G1 as G1.
    assert (A1 : tty (tSum (cE EA) (cE EB) :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (tSum (cE EA) (cE EB) :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (cA1 : tty (tSum (cE EA) (cE EB) :: Γ) (cE (twk EA)) (tSort (TU i))) by (apply (ty_cE _ i); auto).
    assert (cB1 : tty (tSum (cE EA) (cE EB) :: Γ) (cE (twk EB)) (tSort (TU i))) by (apply (ty_cE _ i); auto).
    assert (GA : twf (cE (twk EA) :: tSum (cE EA) (cE EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GB : twf (cE (twk EB) :: tSum (cE EA) (cE EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GS : twf (tSum (cE (twk EA)) (cE (twk EB)) :: tSum (cE EA) (cE EB) :: Γ))
      by (eapply twf_cons; [exact G1 | apply T_sum; eauto]).
    change (tSort (TU i)) with (tinst (tSort (TU (lvl (kT i)))) (tV 0)).
    eapply (T_case _ (cE (twk EA)) (cE (twk EB)) _ _ _ _ (TU (S i)) i); [exact cA1 | exact cB1 | apply T_sortU; exact GS | | | scv].
    - cbn [tsubst lvl]. unfold Elc. apply (ty_appC _ i).
      + rewrite <- (twk_TCodeTy i), <- (twk_TCodeTy i) at 1. change (twk (twk (TCodeTy i))) with (tren (plus 2) (TCodeTy i)).
        eapply sc_ren; [exact GA | apply rok_plus2 | exact HA].
      + scv.
    - cbn [tsubst lvl]. unfold Elc. apply (ty_appC _ i).
      + change (TCodeTy i) with (tren (plus 2) (TCodeTy i)). eapply sc_ren; [exact GB | apply rok_plus2 | exact HB].
      + scv.
  Qed.

  Lemma sc_sumCF_ty : tty Γ (sumCF (kT i) EA EB) (tPi (tSum (cE EA) (cE EB)) (tSort (TU i))).
  Proof. eapply T_lam; [exact sc_S0 | exact sc_sumCF_body]. Qed.

  Lemma sc_sumCF_inl a : tty Γ a (cE EA) ->
    teq Γ (tApp (sumCF (kT i) EA EB) (tInl a)) (Elc (kT i) EA a) (tSort (TU i)).
  Proof.
    intros Ha. pose proof sc_G1 as G1.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact sc_cEA]).
    assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact sc_cEB]).
    assert (HA1 : tty (cE EA :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); [eapply twf_cons; [exact HG | exact sc_cEA] | exact HA]).
    assert (HB1 : tty (cE EB :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); [eapply twf_cons; [exact HG | exact sc_cEB] | exact HB]).
    unfold sumCF. eapply E_trans.
    - change (tSort (TU i)) with (tinst (tSort (TU i)) (tInl a)).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact sc_S0 | exact sc_sumCF_body | eapply T_inl; [exact Ha | exact sc_cEB]].
    - replace (tinst (tCase (tSort (TU (lvl (kT i)))) (Elc (kT i) (tren (plus 2) EA) (tV 0)) (Elc (kT i) (tren (plus 2) EB) (tV 0)) (tV 0)) (tInl a))
        with (tCase (tSort (TU i)) (Elc (kT i) (twk EA) (tV 0)) (Elc (kT i) (twk EB) (tV 0)) (tInl a)) by sn.
      rewrite <- (inst_Elc_wk (kT i) EA a). change (tSort (TU i)) with (tinst (tSort (TU i)) (tInl a)) at 2.
      eapply (E_case_inl _ (cE EA) (cE EB) _ _ _ _ (TU (S i)) i); [exact sc_cEA | apply T_sortU; exact G1 | | | exact Ha | exact sc_cEB].
      + cbn [tsubst]. apply ty_Elc; [eapply twf_cons; [exact HG | exact sc_cEA] | exact HA1 | scv].
      + cbn [tsubst]. apply ty_Elc; [eapply twf_cons; [exact HG | exact sc_cEB] | exact HB1 | scv].
  Qed.

  Lemma sc_sumCF_inr b : tty Γ b (cE EB) ->
    teq Γ (tApp (sumCF (kT i) EA EB) (tInr b)) (Elc (kT i) EB b) (tSort (TU i)).
  Proof.
    intros Hb. pose proof sc_G1 as G1.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact sc_cEA]).
    assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact sc_cEB]).
    assert (HA1 : tty (cE EA :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); [eapply twf_cons; [exact HG | exact sc_cEA] | exact HA]).
    assert (HB1 : tty (cE EB :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); [eapply twf_cons; [exact HG | exact sc_cEB] | exact HB]).
    unfold sumCF. eapply E_trans.
    - change (tSort (TU i)) with (tinst (tSort (TU i)) (tInr b)).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact sc_S0 | exact sc_sumCF_body | eapply T_inr; [exact Hb | exact sc_cEA]].
    - replace (tinst (tCase (tSort (TU (lvl (kT i)))) (Elc (kT i) (tren (plus 2) EA) (tV 0)) (Elc (kT i) (tren (plus 2) EB) (tV 0)) (tV 0)) (tInr b))
        with (tCase (tSort (TU i)) (Elc (kT i) (twk EA) (tV 0)) (Elc (kT i) (twk EB) (tV 0)) (tInr b)) by sn.
      rewrite <- (inst_Elc_wk (kT i) EB b). change (tSort (TU i)) with (tinst (tSort (TU i)) (tInr b)) at 2.
      eapply (E_case_inr _ (cE EA) (cE EB) _ _ _ _ (TU (S i)) i); [exact sc_cEB | apply T_sortU; exact G1 | | | exact Hb | exact sc_cEA].
      + cbn [tsubst]. apply ty_Elc; [eapply twf_cons; [exact HG | exact sc_cEA] | exact HA1 | scv].
      + cbn [tsubst]. apply ty_Elc; [eapply twf_cons; [exact HG | exact sc_cEB] | exact HB1 | scv].
  Qed.
End SumT.

Section SumT2.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i)).

  Lemma sc_sumc0_ty :
    tty Γ (tLam (tCase (tApp (tren (plus 2) (sumCF (kT i) EA EB)) (tV 0))
                       (errc (kT i) (tren (plus 2) EA) (tV 0)) (errc (kT i) (tren (plus 2) EB) (tV 0)) (tV 0)))
      (tPi (tSum (cE EA) (cE EB)) (tApp (twk (sumCF (kT i) EA EB)) (tV 0))).
  Proof.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1. pose proof (sc_S0 Γ i EA EB HA HB) as HS.
    assert (A1 : tty (tSum (cE EA) (cE EB) :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (tSum (cE EA) (cE EB) :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (cA1 : tty (tSum (cE EA) (cE EB) :: Γ) (cE (twk EA)) (tSort (TU i))) by (apply (ty_cE _ i); auto).
    assert (cB1 : tty (tSum (cE EA) (cE EB) :: Γ) (cE (twk EB)) (tSort (TU i))) by (apply (ty_cE _ i); auto).
    assert (GA : twf (cE (twk EA) :: tSum (cE EA) (cE EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GB : twf (cE (twk EB) :: tSum (cE EA) (cE EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GS : twf (tSum (cE (twk EA)) (cE (twk EB)) :: tSum (cE EA) (cE EB) :: Γ))
      by (eapply twf_cons; [exact G1 | apply T_sum; eauto]).
    assert (A2 : forall X, tty X (tren (plus 2) EA) (TCodeTy i) -> tty X (cE (tren (plus 2) EA)) (tSort (TU i))) by (intros; eapply ty_cE; eauto).
    assert (HCF := sc_sumCF_ty Γ i EA EB HG HA HB).
    assert (Hr : forall X Y, twf (X :: Y :: Γ) -> forall t T, tty Γ t T -> tty (X :: Y :: Γ) (tren (plus 2) t) (tren (plus 2) T))
      by (intros X Y HXY t T H; eapply sc_ren; [exact HXY | apply rok_plus2 | exact H]).
    eapply T_lam; [exact HS |].
    replace (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) with (tinst (tApp (tren (plus 2) (sumCF (kT i) EA EB)) (tV 0)) (tV 0)) by sn.
    eapply (T_case _ (cE (twk EA)) (cE (twk EB)) _ _ _ _ (TU i) i); [exact cA1 | exact cB1 | | | | scv].
    - eapply T_appU; [exact (Hr _ _ GS _ _ HCF) | scv | apply le_n].
    - cbn [tsubst]. replace (tsubst sinl (tren (plus 2) (sumCF (kT i) EA EB))) with (sumCF (kT i) (tren (plus 2) EA) (tren (plus 2) EB))
        by (rewrite <- sumCF_ren; sn).
      eapply T_conv; [apply ty_errc; [exact GA | exact (Hr _ _ GA _ _ HA) | scv] |].
      apply E_sym, (sc_sumCF_inl _ i); [exact GA | exact (Hr _ _ GA _ _ HA) | exact (Hr _ _ GA _ _ HB) | scv].
    - cbn [tsubst]. replace (tsubst sinr (tren (plus 2) (sumCF (kT i) EA EB))) with (sumCF (kT i) (tren (plus 2) EA) (tren (plus 2) EB))
        by (rewrite <- sumCF_ren; sn).
      eapply T_conv; [apply ty_errc; [exact GB | exact (Hr _ _ GB _ _ HB) | scv] |].
      apply E_sym, (sc_sumCF_inr _ i); [exact GB | exact (Hr _ _ GB _ _ HA) | exact (Hr _ _ GB _ _ HB) | scv].
  Qed.

  Lemma sc_sumE_parts :
    tty Γ (tSum (cE EA) (cE EB)) (tSort (TU i)) /\ tty Γ (tInl (erre (kT i) EA)) (tSum (cE EA) (cE EB)) /\
    tty Γ (sumCF (kT i) EA EB) (tPi (tSum (cE EA) (cE EB)) (tSort (TU i))) /\
    tty Γ (tLam (tCase (tApp (tren (plus 2) (sumCF (kT i) EA EB)) (tV 0))
                       (errc (kT i) (tren (plus 2) EA) (tV 0)) (errc (kT i) (tren (plus 2) EB) (tV 0)) (tV 0)))
      (tPi (tSum (cE EA) (cE EB)) (tApp (twk (sumCF (kT i) EA EB)) (tV 0))).
  Proof.
    split; [exact (sc_S0 Γ i EA EB HA HB) | split; [| split; [exact (sc_sumCF_ty Γ i EA EB HG HA HB) | exact sc_sumc0_ty]]].
    eapply T_inl; [apply (ty_erre _ (kT i)); [exact HG | exact HA] | exact (sc_cEB Γ i EB HB)].
  Qed.

  Lemma sc_sumE_ty : tty Γ (sumE (kT i) EA EB) (codeTy (kT i)).
  Proof. destruct sc_sumE_parts as (H1 & H2 & H3 & H4). unfold sumE. apply ty_mkT; auto. Qed.

  Lemma sc_Ele_sum : teq Γ (Ele (kT i) (sumE (kT i) EA EB)) (tSum (cE EA) (cE EB)) (tSort (TU i)).
  Proof. destruct sc_sumE_parts as (H1 & H2 & H3 & H4). unfold sumE, Ele. apply eq_cE_mkT; auto. Qed.

  Lemma sc_cC_sum : teq Γ (cC (sumE (kT i) EA EB)) (sumCF (kT i) EA EB) (tPi (tSum (cE EA) (cE EB)) (tSort (TU i))).
  Proof. destruct sc_sumE_parts as (H1 & H2 & H3 & H4). unfold sumE. apply eq_cC_mkT; auto. Qed.

  Lemma sc_Elc_sum x x' : teq Γ x x' (tSum (cE EA) (cE EB)) ->
    teq Γ (Elc (kT i) (sumE (kT i) EA EB) x) (tApp (sumCF (kT i) EA EB) x') (tSort (TU i)).
  Proof. intros Hx. unfold Elc. eapply C_app'; [exact sc_cC_sum | exact Hx | reflexivity]. Qed.
End SumT2.

(** ** Case analysis into a Π over the contracted family of a relevant sum *)

Lemma sc_sinl_twk X : tsubst sinl (twk X) = twk X.
Proof. unfold twk. rewrite tsubst_tren, tren_as_tsubst. reflexivity. Qed.
Lemma sc_sinr_twk X : tsubst sinr (twk X) = twk X.
Proof. unfold twk. rewrite tsubst_tren, tren_as_tsubst. reflexivity. Qed.

Section PCase.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i)) (s : tsrt) (Cod Lb Rb : ttm)
    (HCod : tty (tApp (twk (sumCF (kT i) EA EB)) (tV 0) :: tSum (cE EA) (cE EB) :: Γ) Cod (tSort s))
    (HL : tty (Elc (kT i) (twk EA) (tV 0) :: cE EA :: Γ) Lb (tsubst (ups sinl) Cod))
    (HR : tty (Elc (kT i) (twk EB) (tV 0) :: cE EB :: Γ) Rb (tsubst (ups sinr) Cod)).

  Lemma sc_pc_dom : tty (tSum (cE EA) (cE EB) :: Γ) (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tSort (TU i)).
  Proof.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1.
    eapply T_appU; [apply (sc_wk1 _ _ _ (tPi (tSum (cE EA) (cE EB)) (tSort (TU i)))); [exact G1 | exact (sc_sumCF_ty Γ i EA EB HG HA HB)] | scv | apply le_n].
  Qed.

  Lemma sc_pc_mot : tty (tSum (cE EA) (cE EB) :: Γ) (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tSort (pimax (TU i) s)).
  Proof. apply T_pi; [exact sc_pc_dom | exact HCod]. Qed.

  Lemma sc_twk_sumCF k X Y : twk (sumCF k X Y) = sumCF k (twk X) (twk Y).
  Proof. unfold twk. apply sumCF_ren. Qed.

  Lemma sc_pc_l : tty (cE EA :: Γ) (tLam Lb) (tsubst sinl (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod)).
  Proof.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    assert (A1 : tty (cE EA :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (cE EA :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (HD : tty (cE EA :: Γ) (Elc (kT i) (twk EA) (tV 0)) (tSort (TU i))) by (apply ty_Elc; [exact GA | exact A1 | scv]).
    cbn [tsubst]. rewrite sc_sinl_twk, sc_twk_sumCF.
    assert (HD' : tty (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInl (tV 0))) (tSort (TU i))).
    { eapply T_appU; [exact (sc_sumCF_ty _ i _ _ GA A1 B1) | eapply T_inl; [scv | exact (sc_cEB _ i _ B1)] | apply le_n]. }
    eapply T_lam; [exact HD' |].
    apply ctx_conv1 with (X := Elc (kT i) (twk EA) (tV 0)) (s := TU i); [eapply twf_cons; [exact GA | exact HD'] | exact HD' | | exact HL].
    apply (sc_sumCF_inl _ i); [exact GA | exact A1 | exact B1 | scv].
  Qed.

  Lemma sc_pc_r : tty (cE EB :: Γ) (tLam Rb) (tsubst sinr (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod)).
  Proof.
    assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    assert (A1 : tty (cE EB :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (cE EB :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (HD : tty (cE EB :: Γ) (Elc (kT i) (twk EB) (tV 0)) (tSort (TU i))) by (apply ty_Elc; [exact GB | exact B1 | scv]).
    cbn [tsubst]. rewrite sc_sinr_twk, sc_twk_sumCF.
    assert (HD' : tty (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInr (tV 0))) (tSort (TU i))).
    { eapply T_appU; [exact (sc_sumCF_ty _ i _ _ GB A1 B1) | eapply T_inr; [scv | exact (sc_cEA _ i _ A1)] | apply le_n]. }
    eapply T_lam; [exact HD' |].
    apply ctx_conv1 with (X := Elc (kT i) (twk EB) (tV 0)) (s := TU i); [eapply twf_cons; [exact GB | exact HD'] | exact HD' | | exact HR].
    apply (sc_sumCF_inr _ i); [exact GB | exact A1 | exact B1 | scv].
  Qed.

  Lemma sc_pc_ty x : tty Γ x (tSum (cE EA) (cE EB)) ->
    tty Γ (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tLam Lb) (tLam Rb) x)
          (tinst (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) x).
  Proof.
    intros Hx. eapply (T_case _ (cE EA) (cE EB) _ _ _ _ (pimax (TU i) s) i);
      [exact (sc_cEA Γ i EA HA) | exact (sc_cEB Γ i EB HB) | exact sc_pc_mot | exact sc_pc_l | exact sc_pc_r | exact Hx].
  Qed.

  Lemma sc_pc_inl a : tty Γ a (cE EA) ->
    teq Γ (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tLam Lb) (tLam Rb) (tInl a))
          (tinst (tLam Lb) a) (tinst (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tInl a)).
  Proof.
    intros Ha. eapply (E_case_inl _ (cE EA) (cE EB) _ _ _ _ (pimax (TU i) s) i);
      [exact (sc_cEA Γ i EA HA) | exact sc_pc_mot | exact sc_pc_l | exact sc_pc_r | exact Ha | exact (sc_cEB Γ i EB HB)].
  Qed.

  Lemma sc_pc_inr b : tty Γ b (cE EB) ->
    teq Γ (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tLam Lb) (tLam Rb) (tInr b))
          (tinst (tLam Rb) b) (tinst (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tInr b)).
  Proof.
    intros Hb. eapply (E_case_inr _ (cE EA) (cE EB) _ _ _ _ (pimax (TU i) s) i);
      [exact (sc_cEB Γ i EB HB) | exact sc_pc_mot | exact sc_pc_l | exact sc_pc_r | exact Hb | exact (sc_cEA Γ i EA HA)].
  Qed.
End PCase.

(** ** The validity predicate of a relevant sum *)

Section SumCT.
  Context (Γ : list ttm) (i : nat) (EA EB CA CB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i))
    (HCA : tty Γ CA (PredTy (kT i) EA)) (HCB : tty Γ CB (PredTy (kT i) EB)).

  Lemma sc_p3 X : tren (plus 3) X = twk (tren (plus 2) X).
  Proof. unfold twk. rewrite tren_tren. reflexivity. Qed.
  Lemma sc_p4 X : tren (plus 4) X = tren (plus 2) (tren (plus 2) X).
  Proof. rewrite tren_tren. reflexivity. Qed.

  Lemma sc_sumC_body :
    tty (tApp (twk (sumCF (kT i) EA EB)) (tV 0) :: tSum (cE EA) (cE EB) :: Γ)
      (tApp (tCase (tPi (tApp (tren (plus 3) (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 4) CA) (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 4) CB) (tV 1) (tV 0))) (tV 1)) (tV 0))
      (tSort TS).
  Proof.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1.
    pose proof (sc_pc_dom Γ i EA EB HG HA HB) as HD.
    set (Δ := tApp (twk (sumCF (kT i) EA EB)) (tV 0) :: tSum (cE EA) (cE EB) :: Γ).
    assert (GD : twf Δ) by (eapply twf_cons; [exact G1 | exact HD]).
    assert (Hr : forall t T, tty Γ t T -> tty Δ (tren (plus 2) t) (tren (plus 2) T))
      by (intros t T H; eapply sc_ren; [exact GD | apply rok_plus2 | exact H]).
    pose proof (Hr _ _ HA) as A2. pose proof (Hr _ _ HB) as B2. pose proof (Hr _ _ HCA) as CA2. pose proof (Hr _ _ HCB) as CB2.
    rewrite PredTy_ren in CA2, CB2. change (tren (plus 2) (TCodeTy i)) with (TCodeTy i) in A2, B2.
    rewrite sc_p3, sumCF_ren, !sc_p4.
    set (EA2 := tren (plus 2) EA) in *. set (EB2 := tren (plus 2) EB) in *.
    set (CA2' := tren (plus 2) CA) in *. set (CB2' := tren (plus 2) CB) in *.
    assert (GA : twf (Elc (kT i) (twk EA2) (tV 0) :: cE EA2 :: Δ)) by (apply twf_extC; [exact GD | exact A2]).
    assert (GB : twf (Elc (kT i) (twk EB2) (tV 0) :: cE EB2 :: Δ)) by (apply twf_extC; [exact GD | exact B2]).
    assert (Hc : tty Δ (tCase (tPi (tApp (twk (sumCF (kT i) EA2 EB2)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 2) CA2') (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 2) CB2') (tV 1) (tV 0))) (tV 1))
                   (tPi (tApp (sumCF (kT i) EA2 EB2) (tV 1)) (tSort TS))).
    { replace (tPi (tApp (sumCF (kT i) EA2 EB2) (tV 1)) (tSort TS))
        with (tinst (tPi (tApp (twk (sumCF (kT i) EA2 EB2)) (tV 0)) (tSort TS)) (tV 1)) by (unfold tinst; cbn [tsubst]; rewrite sc_wk; reflexivity).
      apply (sc_pc_ty Δ i _ _ GD A2 B2 (TU 0)).
      - apply T_sortS. eapply twf_cons; [eapply twf_cons; [exact GD | apply T_sum; apply (ty_cE _ i); assumption] |].
        apply (sc_pc_dom Δ i _ _ GD A2 B2).
      - cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EA2)); [exact GA | | | |].
        + eapply sc_ren'; [exact GA | apply rok_plus2 | exact A2 | reflexivity].
        + rewrite <- PredTy_ren. eapply sc_ren; [exact GA | apply rok_plus2 | exact CA2].
        + scv.
        + scv.
      - cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EB2)); [exact GB | | | |].
        + eapply sc_ren'; [exact GB | apply rok_plus2 | exact B2 | reflexivity].
        + rewrite <- PredTy_ren. eapply sc_ren; [exact GB | apply rok_plus2 | exact CB2].
        + scv.
        + scv.
      - eapply T_var'; [exact GD | cbn; subst EA2 EB2; unfold twk; rewrite !tren_tren; reflexivity]. }
    eapply T_app'; [exact Hc | | reflexivity].
    eapply T_var'; [exact GD |]. cbn [tnth option_map Δ]. subst EA2 EB2. unfold twk. cbn [tren]. rewrite tren_tren, !sumCF_ren. reflexivity.
  Qed.

  Lemma sc_sumC_lam : tty Γ (sumC (kT i) EA EB CA CB)
    (tPi (tSum (cE EA) (cE EB)) (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))).
  Proof.
    unfold sumC. eapply T_lam; [exact (sc_S0 Γ i EA EB HA HB) |].
    eapply T_lam; [exact (sc_pc_dom Γ i EA EB HG HA HB) | exact sc_sumC_body].
  Qed.

  Lemma sc_sumC_ty : tty Γ (sumC (kT i) EA EB CA CB) (PredTy (kT i) (sumE (kT i) EA EB)).
  Proof.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1. pose proof (sc_S0 Γ i EA EB HA HB) as HS.
    pose proof (sc_pc_dom Γ i EA EB HG HA HB) as HD.
    eapply T_conv; [exact sc_sumC_lam |]. cbn [PredTy].
    eapply (C_pi _ _ _ _ _ (TU i)); [exact HS | apply E_sym, (sc_Ele_sum Γ i EA EB HG HA HB) |].
    eapply (C_pi _ _ _ _ _ (TU i)); [exact HD | | apply E_refl, T_sortS; eapply twf_cons; [exact G1 | exact HD]].
    rewrite sc_twk_sumCF. apply E_sym. unfold twk at 1. rewrite sumE_ren. fold (twk EA) (twk EB).
    apply (sc_Elc_sum _ i); [exact G1 | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto |].
    apply E_refl. scv.
  Qed.

  Lemma sc_sumC_inl x c : tty Γ x (cE EA) -> tty Γ c (Elc (kT i) EA x) ->
    teq Γ (tApp2 (sumC (kT i) EA EB CA CB) (tInl x) c) (Elv (kT i) CA x c) (tSort TS).
  Proof.
    intros Hx Hc.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1. pose proof (sc_S0 Γ i EA EB HA HB) as HS.
    pose proof (sc_pc_dom Γ i EA EB HG HA HB) as HD.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    assert (Hx' : tty Γ (tInl x) (tSum (cE EA) (cE EB))) by (eapply T_inl; [exact Hx | exact (sc_cEB Γ i EB HB)]).
    pose proof (sc_sumCF_inl Γ i EA EB HG HA HB x Hx) as Hβ.
    assert (Hc' : tty Γ c (tinst (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tInl x))).
    { unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, Hβ]. }
    eapply E_trans; [exact (eq_beta2 Γ _ _ _ (tSort TS) (tInl x) c (TU i) (TU i) HG HS HD sc_sumC_body Hx' Hc') |].
    replace (tinst2 (tApp (tCase (tPi (tApp (tren (plus 3) (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 4) CA) (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 4) CB) (tV 1) (tV 0))) (tV 1)) (tV 0)) (tInl x) c)
      with (tApp (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 2) CA) (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 2) CB) (tV 1) (tV 0))) (tInl x)) c)
      .
    2:{ unfold tinst2; cbn [tsubst ups scons]; rewrite ?Elv_sub. scq. }
    assert (GXA : twf (Elc (kT i) (twk EA) (tV 0) :: cE EA :: Γ)) by (apply twf_extC; [exact HG | exact HA]).
    assert (GXB : twf (Elc (kT i) (twk EB) (tV 0) :: cE EB :: Γ)) by (apply twf_extC; [exact HG | exact HB]).
    pose proof (sc_pc_inl Γ i EA EB HG HA HB (TU 0) (tSort TS) (Elv (kT i) (tren (plus 2) CA) (tV 1) (tV 0))
                  (Elv (kT i) (tren (plus 2) CB) (tV 1) (tV 0))) as Hcase.
    assert (HElc : tty Γ (Elc (kT i) EA x) (tSort (TU i))) by (apply ty_Elc; [exact HG | exact HA | exact Hx]).
    eapply E_trans.
    - eapply (C_app' _ _ _ _ _ _ (tSort TS)); [| apply E_refl, Hc | reflexivity].
      eapply E_conv; [apply Hcase; [| | | exact Hx] |].
      + apply T_sortS. eapply twf_cons; [exact G1 | exact HD].
      + cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EA)); [exact GXA | eapply sc_ren'; [exact GXA | apply rok_plus2 | exact HA | reflexivity] | | scv | scv].
        rewrite <- PredTy_ren. eapply sc_ren; [exact GXA | apply rok_plus2 | exact HCA].
      + cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EB)); [exact GXB | eapply sc_ren'; [exact GXB | apply rok_plus2 | exact HB | reflexivity] | | scv | scv].
        rewrite <- PredTy_ren. eapply sc_ren; [exact GXB | apply rok_plus2 | exact HCB].
      + unfold tinst. cbn [tsubst]. rewrite sc_wk.
        eapply (C_pi _ _ _ _ _ (TU i)); [eapply T_appU; [exact (sc_sumCF_ty Γ i EA EB HG HA HB) | exact Hx' | apply le_n] | exact Hβ |].
        apply E_refl, T_sortS. eapply twf_cons; [exact HG | eapply T_appU; [exact (sc_sumCF_ty Γ i EA EB HG HA HB) | exact Hx' | apply le_n]].
    - replace (tinst (tLam (Elv (kT i) (tren (plus 2) CA) (tV 1) (tV 0))) x) with (tLam (Elv (kT i) (twk CA) (twk x) (tV 0))) by sn.
      replace (Elv (kT i) CA x c) with (tinst (Elv (kT i) (twk CA) (twk x) (tV 0)) c) by sn.
      change (tSort TS) with (tinst (tSort TS) c).
      assert (GE : twf (Elc (kT i) EA x :: Γ)) by (eapply twf_cons; [exact HG | exact HElc]).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact HElc | | exact Hc].
      apply (ty_Elv _ _ (twk EA)); [exact GE | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | | | ].
      + unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
      + unfold twk. rewrite <- Ele_ren. apply sc_wk1; auto.
      + eapply T_var'; [exact GE | cbn; unfold twk; rewrite Elc_ren; reflexivity].
  Qed.
  Lemma sc_sumC_inr x c : tty Γ x (cE EB) -> tty Γ c (Elc (kT i) EB x) ->
    teq Γ (tApp2 (sumC (kT i) EA EB CA CB) (tInr x) c) (Elv (kT i) CB x c) (tSort TS).
  Proof.
    intros Hx Hc.
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1. pose proof (sc_S0 Γ i EA EB HA HB) as HS.
    pose proof (sc_pc_dom Γ i EA EB HG HA HB) as HD.
    assert (GA : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    assert (Hx' : tty Γ (tInr x) (tSum (cE EA) (cE EB))) by (eapply T_inr; [exact Hx | exact (sc_cEA Γ i EA HA)]).
    pose proof (sc_sumCF_inr Γ i EA EB HG HA HB x Hx) as Hβ.
    assert (Hc' : tty Γ c (tinst (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tInr x))).
    { unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, Hβ]. }
    eapply E_trans; [exact (eq_beta2 Γ _ _ _ (tSort TS) (tInr x) c (TU i) (TU i) HG HS HD sc_sumC_body Hx' Hc') |].
    replace (tinst2 (tApp (tCase (tPi (tApp (tren (plus 3) (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 4) CA) (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 4) CB) (tV 1) (tV 0))) (tV 1)) (tV 0)) (tInr x) c)
      with (tApp (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tSort TS))
                   (tLam (Elv (kT i) (tren (plus 2) CA) (tV 1) (tV 0)))
                   (tLam (Elv (kT i) (tren (plus 2) CB) (tV 1) (tV 0))) (tInr x)) c)
      .
    2:{ unfold tinst2; cbn [tsubst ups scons]; rewrite ?Elv_sub. scq. }
    assert (GXA : twf (Elc (kT i) (twk EA) (tV 0) :: cE EA :: Γ)) by (apply twf_extC; [exact HG | exact HA]).
    assert (GXB : twf (Elc (kT i) (twk EB) (tV 0) :: cE EB :: Γ)) by (apply twf_extC; [exact HG | exact HB]).
    pose proof (sc_pc_inr Γ i EA EB HG HA HB (TU 0) (tSort TS) (Elv (kT i) (tren (plus 2) CA) (tV 1) (tV 0))
                  (Elv (kT i) (tren (plus 2) CB) (tV 1) (tV 0))) as Hcase.
    assert (HElc : tty Γ (Elc (kT i) EB x) (tSort (TU i))) by (apply ty_Elc; [exact HG | exact HB | exact Hx]).
    eapply E_trans.
    - eapply (C_app' _ _ _ _ _ _ (tSort TS)); [| apply E_refl, Hc | reflexivity].
      eapply E_conv; [apply Hcase; [| | | exact Hx] |].
      + apply T_sortS. eapply twf_cons; [exact G1 | exact HD].
      + cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EA)); [exact GXA | eapply sc_ren'; [exact GXA | apply rok_plus2 | exact HA | reflexivity] | | scv | scv].
        rewrite <- PredTy_ren. eapply sc_ren; [exact GXA | apply rok_plus2 | exact HCA].
      + cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EB)); [exact GXB | eapply sc_ren'; [exact GXB | apply rok_plus2 | exact HB | reflexivity] | | scv | scv].
        rewrite <- PredTy_ren. eapply sc_ren; [exact GXB | apply rok_plus2 | exact HCB].
      + unfold tinst. cbn [tsubst]. rewrite sc_wk.
        eapply (C_pi _ _ _ _ _ (TU i)); [eapply T_appU; [exact (sc_sumCF_ty Γ i EA EB HG HA HB) | exact Hx' | apply le_n] | exact Hβ |].
        apply E_refl, T_sortS. eapply twf_cons; [exact HG | eapply T_appU; [exact (sc_sumCF_ty Γ i EA EB HG HA HB) | exact Hx' | apply le_n]].
    - replace (tinst (tLam (Elv (kT i) (tren (plus 2) CB) (tV 1) (tV 0))) x) with (tLam (Elv (kT i) (twk CB) (twk x) (tV 0))) by sn.
      replace (Elv (kT i) CB x c) with (tinst (Elv (kT i) (twk CB) (twk x) (tV 0)) c) by sn.
      change (tSort TS) with (tinst (tSort TS) c).
      assert (GE : twf (Elc (kT i) EB x :: Γ)) by (eapply twf_cons; [exact HG | exact HElc]).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact HElc | | exact Hc].
      apply (ty_Elv _ _ (twk EB)); [exact GE | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | | | ].
      + unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
      + unfold twk. rewrite <- Ele_ren. apply sc_wk1; auto.
      + eapply T_var'; [exact GE | cbn; unfold twk; rewrite Elc_ren; reflexivity].
  Qed.
End SumCT.

(** ** The code and validity predicate of a ghost sum *)

Section SumG.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (GCodeTy i)) (HB : tty Γ EB (GCodeTy i)).

  Lemma sc_fA : tty Γ (tFst EA) (tSort (TU i)). Proof. eapply T_fst'; [exact HA | reflexivity]. Qed.
  Lemma sc_fB : tty Γ (tFst EB) (tSort (TU i)). Proof. eapply T_fst'; [exact HB | reflexivity]. Qed.
  Lemma sc_S0g : tty Γ (tSum (tFst EA) (tFst EB)) (tSort (TU i)). Proof. apply T_sum; [exact sc_fA | exact sc_fB]. Qed.

  Lemma sc_sumEG_parts : tty Γ (tSum (Elc (kG i) EA tTt) (Elc (kG i) EB tTt)) (tSort (TU i)) /\
    tty Γ (tInl (errc (kG i) EA tTt)) (tSum (Elc (kG i) EA tTt) (Elc (kG i) EB tTt)).
  Proof.
    split; [exact sc_S0g |]. eapply T_inl; [| exact sc_fB].
    apply (ty_errc _ (kG i)); [exact HG | exact HA | apply T_tt, HG].
  Qed.

  Lemma sc_sumEG_ty : tty Γ (sumE (kG i) EA EB) (codeTy (kG i)).
  Proof. destruct sc_sumEG_parts as [H1 H2]. unfold sumE. apply ty_mkG; auto. Qed.

  Lemma sc_fst_sumG : teq Γ (tFst (sumE (kG i) EA EB)) (tSum (tFst EA) (tFst EB)) (tSort (TU i)).
  Proof. destruct sc_sumEG_parts as [H1 H2]. unfold sumE. apply eq_fst_mkG; auto. Qed.

  Context (CA CB : ttm) (HCA : tty Γ CA (PredTy (kG i) EA)) (HCB : tty Γ CB (PredTy (kG i) EB)).

  Lemma sc_sumCG_body : tty (tSum (tFst EA) (tFst EB) :: Γ)
    (tCase (tSort TS) (Elv (kG i) (tren (plus 2) CA) tTt (tV 0)) (Elv (kG i) (tren (plus 2) CB) tTt (tV 0)) (tV 0)) (tSort TS).
  Proof.
    assert (G1 : twf (tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; [exact HG | exact sc_S0g]).
    assert (A1 : tty (tSum (tFst EA) (tFst EB) :: Γ) (tFst (twk EA)) (tSort (TU i)))
      by (eapply T_fst'; [apply (sc_wk1 _ _ _ (GCodeTy i)); auto | reflexivity]).
    assert (B1 : tty (tSum (tFst EA) (tFst EB) :: Γ) (tFst (twk EB)) (tSort (TU i)))
      by (eapply T_fst'; [apply (sc_wk1 _ _ _ (GCodeTy i)); auto | reflexivity]).
    assert (GA : twf (tFst (twk EA) :: tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GB : twf (tFst (twk EB) :: tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; eauto).
    assert (GS : twf (tSum (tFst (twk EA)) (tFst (twk EB)) :: tSum (tFst EA) (tFst EB) :: Γ))
      by (eapply twf_cons; [exact G1 | apply T_sum; eauto]).
    change (tSort TS) with (tinst (tSort TS) (tV 0)) at 2.
    eapply (T_case _ (tFst (twk EA)) (tFst (twk EB)) _ _ _ _ (TU 0) i); [exact A1 | exact B1 | apply T_sortS; exact GS | | | scv].
    - cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EA)); [exact GA | eapply sc_ren'; [exact GA | apply rok_plus2 | exact HA | reflexivity] | | apply T_tt, GA | scv].
      rewrite <- PredTy_ren. eapply sc_ren; [exact GA | apply rok_plus2 | exact HCA].
    - cbn [tsubst]. apply (ty_Elv _ _ (tren (plus 2) EB)); [exact GB | eapply sc_ren'; [exact GB | apply rok_plus2 | exact HB | reflexivity] | | apply T_tt, GB | scv].
      rewrite <- PredTy_ren. eapply sc_ren; [exact GB | apply rok_plus2 | exact HCB].
  Qed.

  Lemma sc_sumCG_ty : tty Γ (sumC (kG i) EA EB CA CB) (PredTy (kG i) (sumE (kG i) EA EB)).
  Proof.
    assert (G1 : twf (tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; [exact HG | exact sc_S0g]).
    eapply T_conv; [eapply T_lam; [exact sc_S0g | exact sc_sumCG_body] |]. cbn [PredTy].
    eapply (C_pi _ _ _ _ _ (TU i)); [exact sc_S0g | apply E_sym, sc_fst_sumG | apply E_refl, T_sortS, G1].
  Qed.

  Lemma sc_sumCG_inl c : tty Γ c (tFst EA) ->
    teq Γ (tApp (sumC (kG i) EA EB CA CB) (tInl c)) (Elv (kG i) CA tTt c) (tSort TS).
  Proof.
    intros Hc. assert (G1 : twf (tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; [exact HG | exact sc_S0g]).
    assert (GA : twf (tFst EA :: Γ)) by (eapply twf_cons; [exact HG | exact sc_fA]).
    assert (GB : twf (tFst EB :: Γ)) by (eapply twf_cons; [exact HG | exact sc_fB]).
    unfold sumC. eapply E_trans.
    - change (tSort TS) with (tinst (tSort TS) (tInl c)) at 2.
      eapply (E_beta _ _ _ _ _ (TU i)); [exact sc_S0g | exact sc_sumCG_body | eapply T_inl; [exact Hc | exact sc_fB]].
    - replace (tinst (tCase (tSort TS) (Elv (kG i) (tren (plus 2) CA) tTt (tV 0)) (Elv (kG i) (tren (plus 2) CB) tTt (tV 0)) (tV 0)) (tInl c))
        with (tCase (tSort TS) (Elv (kG i) (twk CA) tTt (tV 0)) (Elv (kG i) (twk CB) tTt (tV 0)) (tInl c))
        by (unfold tinst; cbn [tsubst]; rewrite !Elv_sub; scq).
      replace (Elv (kG i) CA tTt c) with (tinst (Elv (kG i) (twk CA) tTt (tV 0)) c) by (unfold tinst; rewrite Elv_sub; scq).
      change (tSort TS) with (tinst (tSort TS) (tInl c)) at 2.
      eapply (E_case_inl _ (tFst EA) (tFst EB) _ _ _ _ (TU 0) i); [exact sc_fA | apply T_sortS, G1 | | | exact Hc | exact sc_fB].
      + cbn [tsubst]. apply (ty_Elv _ _ (twk EA)); [exact GA | apply (sc_wk1 _ _ _ (GCodeTy i)); auto | | apply T_tt, GA | scv].
        unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
      + cbn [tsubst]. apply (ty_Elv _ _ (twk EB)); [exact GB | apply (sc_wk1 _ _ _ (GCodeTy i)); auto | | apply T_tt, GB | scv].
        unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
  Qed.

  Lemma sc_sumCG_inr c : tty Γ c (tFst EB) ->
    teq Γ (tApp (sumC (kG i) EA EB CA CB) (tInr c)) (Elv (kG i) CB tTt c) (tSort TS).
  Proof.
    intros Hc. assert (G1 : twf (tSum (tFst EA) (tFst EB) :: Γ)) by (eapply twf_cons; [exact HG | exact sc_S0g]).
    assert (GA : twf (tFst EA :: Γ)) by (eapply twf_cons; [exact HG | exact sc_fA]).
    assert (GB : twf (tFst EB :: Γ)) by (eapply twf_cons; [exact HG | exact sc_fB]).
    unfold sumC. eapply E_trans.
    - change (tSort TS) with (tinst (tSort TS) (tInr c)) at 2.
      eapply (E_beta _ _ _ _ _ (TU i)); [exact sc_S0g | exact sc_sumCG_body | eapply T_inr; [exact Hc | exact sc_fA]].
    - replace (tinst (tCase (tSort TS) (Elv (kG i) (tren (plus 2) CA) tTt (tV 0)) (Elv (kG i) (tren (plus 2) CB) tTt (tV 0)) (tV 0)) (tInr c))
        with (tCase (tSort TS) (Elv (kG i) (twk CA) tTt (tV 0)) (Elv (kG i) (twk CB) tTt (tV 0)) (tInr c))
        by (unfold tinst; cbn [tsubst]; rewrite !Elv_sub; scq).
      replace (Elv (kG i) CB tTt c) with (tinst (Elv (kG i) (twk CB) tTt (tV 0)) c) by (unfold tinst; rewrite Elv_sub; scq).
      change (tSort TS) with (tinst (tSort TS) (tInr c)) at 2.
      eapply (E_case_inr _ (tFst EA) (tFst EB) _ _ _ _ (TU 0) i); [exact sc_fB | apply T_sortS, G1 | | | exact Hc | exact sc_fA].
      + cbn [tsubst]. apply (ty_Elv _ _ (twk EA)); [exact GA | apply (sc_wk1 _ _ _ (GCodeTy i)); auto | | apply T_tt, GA | scv].
        unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
      + cbn [tsubst]. apply (ty_Elv _ _ (twk EB)); [exact GB | apply (sc_wk1 _ _ _ (GCodeTy i)); auto | | apply T_tt, GB | scv].
        unfold twk. rewrite <- PredTy_ren. apply sc_wk1; auto.
  Qed.
End SumG.

(** ** The erased layer of [case] *)

Lemma sc_sinl_ren r X : tren (upr r) (tsubst sinl X) = tsubst sinl (tren (upr r) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.
Lemma sc_sinr_ren r X : tren (upr r) (tsubst sinr X) = tsubst sinr (tren (upr r) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Definition sc_ED (Γ : list ttm) (i j : nat) (EA EB EC El Er : ttm) : Prop :=
  twf Γ /\ tty Γ EA (TCodeTy i) /\ tty Γ EB (TCodeTy i) /\
  tty (Ele (kT i) (sumE (kT i) EA EB) :: Γ) EC (codeTy (kT j)) /\
  tty (Ele (kT i) EA :: Γ) El (Ele (kT j) (tsubst sinl EC)) /\
  tty (Ele (kT i) EB :: Γ) Er (Ele (kT j) (tsubst sinr EC)).

Lemma sc_ED_ren Γ Δ r i j EA EB EC El Er : sc_ED Γ i j EA EB EC El Er -> twf Δ -> rok r Γ Δ ->
  sc_ED Δ i j (tren r EA) (tren r EB) (tren (upr r) EC) (tren (upr r) El) (tren (upr r) Er).
Proof.
  intros (HG & HA & HB & HC & Hl & Hr) HD Hrk.
  assert (HA' : tty Δ (tren r EA) (TCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HA | reflexivity]).
  assert (HB' : tty Δ (tren r EB) (TCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HB | reflexivity]).
  split; [exact HD | split; [exact HA' | split; [exact HB' | split; [| split]]]].
  - eapply sc_ren'; [apply twf_extE; [exact HD | apply (sc_sumE_ty _ i); auto] | apply rok_up'; [| exact Hrk] | exact HC | apply codeTy_ren].
    rewrite Ele_ren, sumE_ren. reflexivity.
  - eapply sc_ren'; [apply (twf_extE _ (kT i)); [exact HD | exact HA'] | apply rok_up'; [| exact Hrk] | exact Hl |].
    + rewrite Ele_ren. reflexivity.
    + rewrite Ele_ren, sc_sinl_ren. reflexivity.
  - eapply sc_ren'; [apply (twf_extE _ (kT i)); [exact HD | exact HB'] | apply rok_up'; [| exact Hrk] | exact Hr |].
    + rewrite Ele_ren. reflexivity.
    + rewrite Ele_ren, sc_sinr_ren. reflexivity.
Qed.

Section CaseE.
  Context (Γ : list ttm) (i j : nat) (EA EB EC El Er : ttm) (D : sc_ED Γ i j EA EB EC El Er).

  Lemma sc_ED_mot : tty (tSum (cE EA) (cE EB) :: Γ) (Ele (kT j) EC) (tSort (TU j)).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1.
    apply ty_Ele; [exact G1 |].
    eapply ctx_conv1; [exact G1 | exact (sc_S0 Γ i EA EB HA HB) | apply E_sym, (sc_Ele_sum Γ i EA EB HG HA HB) | exact HC].
  Qed.

  Lemma sc_case_E x : tty Γ x (Ele (kT i) (sumE (kT i) EA EB)) ->
    tty Γ (tCase (Ele (kT j) EC) El Er x) (Ele (kT j) (tinst EC x)).
  Proof.
    intros Hx. pose proof D as (HG & HA & HB & HC & Hl & Hr).
    unfold tinst. rewrite <- Ele_sub. fold (tinst (Ele (kT j) EC) x).
    eapply (T_case _ (cE EA) (cE EB) _ _ _ _ (TU j) i); [exact (sc_cEA Γ i EA HA) | exact (sc_cEB Γ i EB HB) | exact sc_ED_mot | | |].
    - rewrite Ele_sub. exact Hl.
    - rewrite Ele_sub. exact Hr.
    - eapply T_conv; [exact Hx | exact (sc_Ele_sum Γ i EA EB HG HA HB)].
  Qed.

  Lemma sc_case_E_inl a : tty Γ a (cE EA) ->
    teq Γ (tCase (Ele (kT j) EC) El Er (tInl a)) (tinst El a) (Ele (kT j) (tinst EC (tInl a))).
  Proof.
    intros Ha. pose proof D as (HG & HA & HB & HC & Hl & Hr).
    unfold tinst at 2. rewrite <- Ele_sub. fold (tinst (Ele (kT j) EC) (tInl a)).
    eapply (E_case_inl _ (cE EA) (cE EB) _ _ _ _ (TU j) i); [exact (sc_cEA Γ i EA HA) | exact sc_ED_mot | | | exact Ha | exact (sc_cEB Γ i EB HB)].
    - rewrite Ele_sub. exact Hl.
    - rewrite Ele_sub. exact Hr.
  Qed.

  Lemma sc_case_E_inr b : tty Γ b (cE EB) ->
    teq Γ (tCase (Ele (kT j) EC) El Er (tInr b)) (tinst Er b) (Ele (kT j) (tinst EC (tInr b))).
  Proof.
    intros Hb. pose proof D as (HG & HA & HB & HC & Hl & Hr).
    unfold tinst at 2. rewrite <- Ele_sub. fold (tinst (Ele (kT j) EC) (tInr b)).
    eapply (E_case_inr _ (cE EA) (cE EB) _ _ _ _ (TU j) i); [exact (sc_cEB Γ i EB HB) | exact sc_ED_mot | | | exact Hb | exact (sc_cEA Γ i EA HA)].
    - rewrite Ele_sub. exact Hl.
    - rewrite Ele_sub. exact Hr.
  Qed.

  Lemma sc_case_E_cong EC' El' Er' x x' :
    teq (Ele (kT i) (sumE (kT i) EA EB) :: Γ) EC EC' (codeTy (kT j)) ->
    teq (Ele (kT i) EA :: Γ) El El' (Ele (kT j) (tsubst sinl EC)) ->
    teq (Ele (kT i) EB :: Γ) Er Er' (Ele (kT j) (tsubst sinr EC)) ->
    teq Γ x x' (Ele (kT i) (sumE (kT i) EA EB)) ->
    teq Γ (tCase (Ele (kT j) EC) El Er x) (tCase (Ele (kT j) EC') El' Er' x') (Ele (kT j) (tinst EC x)).
  Proof.
    intros QC Ql Qr Qx. pose proof D as (HG & HA & HB & HC & Hl & Hr).
    pose proof (sc_G1 Γ i EA EB HG HA HB) as G1.
    unfold tinst. rewrite <- Ele_sub. fold (tinst (Ele (kT j) EC) x).
    eapply (C_case _ (cE EA) (cE EB) _ _ _ _ _ _ _ _ (TU j) i); [exact (sc_cEA Γ i EA HA) | exact (sc_cEB Γ i EB HB) | | | |].
    - apply eq_Ele; [exact G1 |].
      eapply ctx_conv1_eq; [exact G1 | exact (sc_S0 Γ i EA EB HA HB) | apply E_sym, (sc_Ele_sum Γ i EA EB HG HA HB) | exact QC].
    - rewrite Ele_sub. exact Ql.
    - rewrite Ele_sub. exact Qr.
    - eapply E_conv; [exact Qx | exact (sc_Ele_sum Γ i EA EB HG HA HB)].
  Qed.
End CaseE.

(** ** The contracted layer of [case] on a relevant sum *)

Lemma sc_upsinl_ren r X : tren (upr (upr r)) (tsubst (ups sinl) X) = tsubst (ups sinl) (tren (upr (upr r)) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.
Lemma sc_upsinr_ren r X : tren (upr (upr r)) (tsubst (ups sinr) X) = tsubst (ups sinr) (tren (upr (upr r)) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Definition sc_Gz (i : nat) (EcA EcB : ttm) (Γ : list ttm) : list ttm :=
  Elc (kT i) (twk (sumE (kT i) EcA EcB)) (tV 0) :: Ele (kT i) (sumE (kT i) EcA EcB) :: Γ.

Definition sc_CD (Γ : list ttm) (i : nat) (kC : kind) (EcA EcB EcC EcT0 Cl Cr : ttm) : Prop :=
  twf Γ /\ tty Γ EcA (TCodeTy i) /\ tty Γ EcB (TCodeTy i) /\
  tty (sc_Gz i EcA EcB Γ) EcC (codeTy kC) /\ tty (sc_Gz i EcA EcB Γ) EcT0 (Ele kC EcC) /\
  tty (Elc (kT i) (twk EcA) (tV 0) :: Ele (kT i) EcA :: Γ) Cl (Elc kC (tsubst (ups sinl) EcC) (tsubst (ups sinl) EcT0)) /\
  tty (Elc (kT i) (twk EcB) (tV 0) :: Ele (kT i) EcB :: Γ) Cr (Elc kC (tsubst (ups sinr) EcC) (tsubst (ups sinr) EcT0)).

Lemma sc_Gz_wf Γ i EcA EcB : twf Γ -> tty Γ EcA (TCodeTy i) -> tty Γ EcB (TCodeTy i) -> twf (sc_Gz i EcA EcB Γ).
Proof. intros. unfold sc_Gz. apply twf_extC; [auto | apply (sc_sumE_ty _ i); auto]. Qed.

Lemma sc_Gz_rok Γ Δ r i EcA EcB : rok r Γ Δ ->
  rok (upr (upr r)) (sc_Gz i EcA EcB Γ) (sc_Gz i (tren r EcA) (tren r EcB) Δ).
Proof.
  intros H. unfold sc_Gz. apply rok_up'; [| apply rok_up'; [| exact H]].
  - rewrite Elc_ren, sh_wk, sumE_ren. reflexivity.
  - rewrite Ele_ren, sumE_ren. reflexivity.
Qed.

Lemma sc_CD_ren Γ Δ r i kC EcA EcB EcC EcT0 Cl Cr : sc_CD Γ i kC EcA EcB EcC EcT0 Cl Cr -> twf Δ -> rok r Γ Δ ->
  sc_CD Δ i kC (tren r EcA) (tren r EcB) (tren (upr (upr r)) EcC) (tren (upr (upr r)) EcT0)
        (tren (upr (upr r)) Cl) (tren (upr (upr r)) Cr).
Proof.
  intros (HG & HA & HB & HC & HT & Hl & Hr) HD Hrk.
  assert (HA' : tty Δ (tren r EcA) (TCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HA | reflexivity]).
  assert (HB' : tty Δ (tren r EcB) (TCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HB | reflexivity]).
  pose proof (sc_Gz_wf Δ i _ _ HD HA' HB') as GZ.
  split; [exact HD | split; [exact HA' | split; [exact HB' | split; [| split; [| split]]]]].
  - eapply sc_ren'; [exact GZ | apply sc_Gz_rok, Hrk | exact HC | apply codeTy_ren].
  - eapply sc_ren'; [exact GZ | apply sc_Gz_rok, Hrk | exact HT | apply Ele_ren].
  - eapply sc_ren'; [apply (twf_extC _ (kT i)); [exact HD | exact HA'] | | exact Hl |].
    + apply rok_up'; [| apply rok_up'; [| exact Hrk]]; [rewrite Elc_ren, sh_wk; reflexivity | rewrite Ele_ren; reflexivity].
    + rewrite Elc_ren, !sc_upsinl_ren. reflexivity.
  - eapply sc_ren'; [apply (twf_extC _ (kT i)); [exact HD | exact HB'] | | exact Hr |].
    + apply rok_up'; [| apply rok_up'; [| exact Hrk]]; [rewrite Elc_ren, sh_wk; reflexivity | rewrite Ele_ren; reflexivity].
    + rewrite Elc_ren, !sc_upsinr_ren. reflexivity.
Qed.

(** Converting a judgement over [sc_Gz] to the context of the motive. *)
Lemma sc_Gz_conv Γ i EcA EcB t T : twf Γ -> tty Γ EcA (TCodeTy i) -> tty Γ EcB (TCodeTy i) ->
  tty (sc_Gz i EcA EcB Γ) t T ->
  tty (tApp (twk (sumCF (kT i) EcA EcB)) (tV 0) :: tSum (cE EcA) (cE EcB) :: Γ) t T.
Proof.
  intros HG HA HB H. pose proof (sc_G1 Γ i EcA EcB HG HA HB) as G1.
  pose proof (sc_pc_dom Γ i EcA EcB HG HA HB) as HD.
  eapply ctx_conv2; [eapply twf_cons; [exact G1 | exact HD] | exact (sc_S0 Γ i EcA EcB HA HB) |
    apply E_sym, (sc_Ele_sum Γ i EcA EcB HG HA HB) | exact HD | | exact H].
  rewrite sc_twk_sumCF. replace (twk (sumE (kT i) EcA EcB)) with (sumE (kT i) (twk EcA) (twk EcB)) by (unfold twk; rewrite sumE_ren; reflexivity).
  apply E_sym, (sc_Elc_sum _ i); [exact G1 | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply E_refl; scv].
Qed.

Section CaseC.
  Context (Γ : list ttm) (i : nat) (kC : kind) (EcA EcB EcC EcT0 Cl Cr : ttm) (D : sc_CD Γ i kC EcA EcB EcC EcT0 Cl Cr).

  Lemma sc_CD_cod : tty (tApp (twk (sumCF (kT i) EcA EcB)) (tV 0) :: tSum (cE EcA) (cE EcB) :: Γ)
    (Elc kC EcC EcT0) (tSort (TU (lvl kC))).
  Proof.
    destruct D as (HG & HA & HB & HC & HT & Hl & Hr). apply sc_Gz_conv; auto.
    apply ty_Elc; [apply sc_Gz_wf; auto | exact HC | exact HT].
  Qed.

  Lemma sc_CD_l : tty (Elc (kT i) (twk EcA) (tV 0) :: cE EcA :: Γ) Cl (tsubst (ups sinl) (Elc kC EcC EcT0)).
  Proof. destruct D as (HG & HA & HB & HC & HT & Hl & Hr). rewrite Elc_sub. exact Hl. Qed.
  Lemma sc_CD_r : tty (Elc (kT i) (twk EcB) (tV 0) :: cE EcB :: Γ) Cr (tsubst (ups sinr) (Elc kC EcC EcT0)).
  Proof. destruct D as (HG & HA & HB & HC & HT & Hl & Hr). rewrite Elc_sub. exact Hr. Qed.

  Lemma sc_case_C Ecs Cs : tty Γ Ecs (Ele (kT i) (sumE (kT i) EcA EcB)) -> tty Γ Cs (Elc (kT i) (sumE (kT i) EcA EcB) Ecs) ->
    tty Γ (caseCrel (kT i) kC EcA EcB EcC EcT0 Cl Cr Ecs Cs) (Elc kC (tinst2 EcC Ecs Cs) (tinst2 EcT0 Ecs Cs)).
  Proof.
    intros He Hc. pose proof D as (HG & HA & HB & _).
    assert (He' : tty Γ Ecs (tSum (cE EcA) (cE EcB))) by (eapply T_conv; [exact He | exact (sc_Ele_sum Γ i EcA EcB HG HA HB)]).
    pose proof (sc_pc_ty Γ i EcA EcB HG HA HB _ _ _ _ sc_CD_cod sc_CD_l sc_CD_r Ecs He') as H.
    unfold caseCrel. change (tren (plus 1) (sumCF (kT i) EcA EcB)) with (twk (sumCF (kT i) EcA EcB)).
    eapply T_app'; [exact H | |].
    - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc |].
      apply (sc_Elc_sum Γ i); auto. apply E_refl, He'.
    - unfold tinst. cbn [tsubst]. rewrite !Elc_sub. unfold tinst2. rewrite !tsubst_tsubst. f_equal; apply tsubst_ext; intros [|[|n]]; cbn; try reflexivity.
      all: unfold twk; rewrite tsubst_tren; cbn; apply tsubst_id.
  Qed.

  Lemma sc_case_C_inl a c : tty Γ a (cE EcA) -> tty Γ c (Elc (kT i) EcA a) ->
    teq Γ (caseCrel (kT i) kC EcA EcB EcC EcT0 Cl Cr (tInl a) c) (tinst2 Cl a c)
          (Elc kC (tinst2 EcC (tInl a) c) (tinst2 EcT0 (tInl a) c)).
  Proof.
    intros Ha Hc. pose proof D as (HG & HA & HB & HC & HT & Hl & Hr).
    pose proof (sc_pc_inl Γ i EcA EcB HG HA HB _ _ _ _ sc_CD_cod sc_CD_l sc_CD_r a Ha) as H.
    pose proof (sc_sumCF_inl Γ i EcA EcB HG HA HB a Ha) as Hβ.
    assert (HElc : tty Γ (Elc (kT i) EcA a) (tSort (TU i))) by (apply ty_Elc; [exact HG | exact HA | exact Ha]).
    unfold caseCrel. change (tren (plus 1) (sumCF (kT i) EcA EcB)) with (twk (sumCF (kT i) EcA EcB)).
    replace (Elc kC (tinst2 EcC (tInl a) c) (tinst2 EcT0 (tInl a) c))
      with (tinst (tsubst (ups (scons (tInl a) tV)) (Elc kC EcC EcT0)) c)
      by (rewrite tinst2_split; unfold tinst2; rewrite Elc_sub; reflexivity).
    eapply E_trans.
    - eapply C_app'; [exact H | apply E_refl | reflexivity].
      unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, Hβ].
    - change (tinst (tLam Cl) a) with (tLam (tsubst (ups (scons a tV)) Cl)).
      replace (tinst2 Cl a c) with (tinst (tsubst (ups (scons a tV)) Cl) c) by apply tinst2_split.
      replace (tinst (tsubst (ups (scons (tInl a) tV)) (Elc kC EcC EcT0)) c)
        with (tinst (tsubst (ups (scons a tV)) (tsubst (ups sinl) (Elc kC EcC EcT0))) c)
        by (rewrite !tinst2_split; unfold tinst2; rewrite !tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact HElc | | exact Hc].
      rewrite <- (inst_Elc_wk (kT i) EcA a).
      eapply (ty_sub_under _ _ _ _ _ _ (TU i)); [exact HG | exact Ha | rewrite inst_Elc_wk; exact HElc | exact sc_CD_l].
  Qed.

  Lemma sc_case_C_inr b c : tty Γ b (cE EcB) -> tty Γ c (Elc (kT i) EcB b) ->
    teq Γ (caseCrel (kT i) kC EcA EcB EcC EcT0 Cl Cr (tInr b) c) (tinst2 Cr b c)
          (Elc kC (tinst2 EcC (tInr b) c) (tinst2 EcT0 (tInr b) c)).
  Proof.
    intros Hb Hc. pose proof D as (HG & HA & HB & HC & HT & Hl & Hr).
    pose proof (sc_pc_inr Γ i EcA EcB HG HA HB _ _ _ _ sc_CD_cod sc_CD_l sc_CD_r b Hb) as H.
    pose proof (sc_sumCF_inr Γ i EcA EcB HG HA HB b Hb) as Hβ.
    assert (HElc : tty Γ (Elc (kT i) EcB b) (tSort (TU i))) by (apply ty_Elc; [exact HG | exact HB | exact Hb]).
    unfold caseCrel. change (tren (plus 1) (sumCF (kT i) EcA EcB)) with (twk (sumCF (kT i) EcA EcB)).
    replace (Elc kC (tinst2 EcC (tInr b) c) (tinst2 EcT0 (tInr b) c))
      with (tinst (tsubst (ups (scons (tInr b) tV)) (Elc kC EcC EcT0)) c)
      by (rewrite tinst2_split; unfold tinst2; rewrite Elc_sub; reflexivity).
    eapply E_trans.
    - eapply C_app'; [exact H | apply E_refl | reflexivity].
      unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, Hβ].
    - change (tinst (tLam Cr) b) with (tLam (tsubst (ups (scons b tV)) Cr)).
      replace (tinst2 Cr b c) with (tinst (tsubst (ups (scons b tV)) Cr) c) by apply tinst2_split.
      replace (tinst (tsubst (ups (scons (tInr b) tV)) (Elc kC EcC EcT0)) c)
        with (tinst (tsubst (ups (scons b tV)) (tsubst (ups sinr) (Elc kC EcC EcT0))) c)
        by (rewrite !tinst2_split; unfold tinst2; rewrite !tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity).
      eapply (E_beta _ _ _ _ _ (TU i)); [exact HElc | | exact Hc].
      rewrite <- (inst_Elc_wk (kT i) EcB b).
      eapply (ty_sub_under _ _ _ _ _ _ (TU i)); [exact HG | exact Hb | rewrite inst_Elc_wk; exact HElc | exact sc_CD_r].
  Qed.
End CaseC.

(** ** The contracted layer of [case] on a ghost sum *)

Definition sc_sgl : nat -> ttm := scons (tInl (tV 0)) (scons tTt (fun n => tV (S (S n)))).
Definition sc_sgr : nat -> ttm := scons (tInr (tV 0)) (scons tTt (fun n => tV (S (S n)))).

Definition sc_Gzg (i : nat) (EcA EcB : ttm) (Γ : list ttm) : list ttm :=
  Elc (kG i) (twk (sumE (kG i) EcA EcB)) (tV 0) :: Ele (kG i) (sumE (kG i) EcA EcB) :: Γ.

Definition sc_CDg (Γ : list ttm) (i j : nat) (EcA EcB EcC Cl Cr : ttm) : Prop :=
  twf Γ /\ tty Γ EcA (GCodeTy i) /\ tty Γ EcB (GCodeTy i) /\
  tty (sc_Gzg i EcA EcB Γ) EcC (codeTy (kG j)) /\
  tty (Elc (kG i) (twk EcA) (tV 0) :: Ele (kG i) EcA :: Γ) Cl (Elc (kG j) (tsubst sc_sgl EcC) tTt) /\
  tty (Elc (kG i) (twk EcB) (tV 0) :: Ele (kG i) EcB :: Γ) Cr (Elc (kG j) (tsubst sc_sgr EcC) tTt).

Lemma sc_sbs_sg1 Γ X Y : twf (X :: Γ) -> tty (X :: Γ) (tV 0) (tsubst sg1 (twk Y)) -> sbs sg1 (X :: Γ) (Y :: tUnit :: Γ).
Proof.
  intros HG H0 [|[|n]] B E'; cbn in E'.
  - injection E' as <-. exact H0.
  - injection E' as <-. cbn. apply T_tt, HG.
  - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
    replace (tsubst sg1 (twk (twk t))) with (twk t) by (unfold twk; rewrite !tsubst_tren, tren_as_tsubst; reflexivity).
    apply T_var; [exact HG | cbn; rewrite En; reflexivity].
Qed.

Lemma sc_sgl_ren r X : tren (upr (upr r)) (tsubst sc_sgl X) = tsubst sc_sgl (tren (upr (upr r)) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.
Lemma sc_sgr_ren r X : tren (upr (upr r)) (tsubst sc_sgr X) = tsubst sc_sgr (tren (upr (upr r)) X).
Proof. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sc_Gzg_wf Γ i EcA EcB : twf Γ -> tty Γ EcA (GCodeTy i) -> tty Γ EcB (GCodeTy i) -> twf (sc_Gzg i EcA EcB Γ).
Proof. intros. unfold sc_Gzg. apply twf_extC; [auto | apply (sc_sumEG_ty _ i); auto]. Qed.

Lemma sc_CDg_ren Γ Δ r i j EcA EcB EcC Cl Cr : sc_CDg Γ i j EcA EcB EcC Cl Cr -> twf Δ -> rok r Γ Δ ->
  sc_CDg Δ i j (tren r EcA) (tren r EcB) (tren (upr (upr r)) EcC) (tren (upr (upr r)) Cl) (tren (upr (upr r)) Cr).
Proof.
  intros (HG & HA & HB & HC & Hl & Hr) HD Hrk.
  assert (HA' : tty Δ (tren r EcA) (GCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HA | reflexivity]).
  assert (HB' : tty Δ (tren r EcB) (GCodeTy i)) by (eapply sc_ren'; [exact HD | exact Hrk | exact HB | reflexivity]).
  split; [exact HD | split; [exact HA' | split; [exact HB' | split; [| split]]]].
  - eapply sc_ren'; [apply sc_Gzg_wf; auto | | exact HC | apply codeTy_ren]. unfold sc_Gzg.
    apply rok_up'; [| apply rok_up'; [| exact Hrk]]; [rewrite Elc_ren, sh_wk, sumE_ren | rewrite Ele_ren, sumE_ren]; reflexivity.
  - eapply sc_ren'; [apply (twf_extC _ (kG i)); [exact HD | exact HA'] | | exact Hl |].
    + apply rok_up'; [| apply rok_up'; [| exact Hrk]]; [rewrite Elc_ren, sh_wk; reflexivity | rewrite Ele_ren; reflexivity].
    + rewrite Elc_ren, sc_sgl_ren. reflexivity.
  - eapply sc_ren'; [apply (twf_extC _ (kG i)); [exact HD | exact HB'] | | exact Hr |].
    + apply rok_up'; [| apply rok_up'; [| exact Hrk]]; [rewrite Elc_ren, sh_wk; reflexivity | rewrite Ele_ren; reflexivity].
    + rewrite Elc_ren, sc_sgr_ren. reflexivity.
Qed.

Section CaseCg.
  Context (Γ : list ttm) (i j : nat) (EcA EcB EcC Cl Cr : ttm) (D : sc_CDg Γ i j EcA EcB EcC Cl Cr).

  Lemma sc_CDg_mot : tty (tSum (tFst EcA) (tFst EcB) :: Γ) (tsubst sg1 (Elc (kG j) EcC tTt)) (tSort (TU j)).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (G1 : twf (tSum (tFst EcA) (tFst EcB) :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_S0g Γ i EcA EcB HA HB)]).
    change (tSort (TU j)) with (tsubst sg1 (tSort (TU j))).
    eapply subst_ty; [exact G1 | | apply ty_Elc; [apply sc_Gzg_wf; auto | exact HC | apply T_tt, sc_Gzg_wf; auto]].
    apply sc_sbs_sg1; [exact G1 |].
    eapply T_conv; [eapply T_var'; [exact G1 | reflexivity] |].
    assert (Heq : tsubst sg1 (twk (Elc (kG i) (twk (sumE (kG i) EcA EcB)) (tV 0))) = twk (tFst (sumE (kG i) EcA EcB))).
    { unfold Elc, twk. cbn [tren tsubst]. rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst. reflexivity. }
    rewrite Heq.
    apply E_sym. eapply E_wk'; [exact (sc_fst_sumG Γ i EcA EcB HG HA HB) | exact (sc_S0g Γ i EcA EcB HA HB) | reflexivity]. all: auto.
  Qed.

  Lemma sc_CDg_l : tty (tFst EcA :: Γ) (tsubst sg1 Cl) (tsubst sinl (tsubst sg1 (Elc (kG j) EcC tTt))).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (GA : twf (tFst EcA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fA Γ i EcA HA)]).
    replace (tsubst sinl (tsubst sg1 (Elc (kG j) EcC tTt))) with (tsubst sg1 (Elc (kG j) (tsubst sc_sgl EcC) tTt))
      by (unfold Elc; cbn [tsubst]; rewrite !tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    eapply subst_ty; [exact GA | | exact Hl]. apply sc_sbs_sg1; [exact GA |].
    eapply T_var'; [exact GA | unfold Elc, twk; cbn; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity].
  Qed.

  Lemma sc_CDg_r : tty (tFst EcB :: Γ) (tsubst sg1 Cr) (tsubst sinr (tsubst sg1 (Elc (kG j) EcC tTt))).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (GB : twf (tFst EcB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fB Γ i EcB HB)]).
    replace (tsubst sinr (tsubst sg1 (Elc (kG j) EcC tTt))) with (tsubst sg1 (Elc (kG j) (tsubst sc_sgr EcC) tTt))
      by (unfold Elc; cbn [tsubst]; rewrite !tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    eapply subst_ty; [exact GB | | exact Hr]. apply sc_sbs_sg1; [exact GB |].
    eapply T_var'; [exact GB | unfold Elc, twk; cbn; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity].
  Qed.

  Lemma sc_case_Cg Cs : tty Γ Cs (tFst (sumE (kG i) EcA EcB)) ->
    tty Γ (caseCghost (kG j) EcC Cl Cr Cs) (Elc (kG j) (tinst2 EcC tTt Cs) tTt).
  Proof.
    intros Hc. pose proof D as (HG & HA & HB & _).
    replace (Elc (kG j) (tinst2 EcC tTt Cs) tTt) with (tinst (tsubst sg1 (Elc (kG j) EcC tTt)) Cs)
      by (unfold Elc, tinst, tinst2; cbn [tsubst]; rewrite tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    eapply (T_case _ (tFst EcA) (tFst EcB) _ _ _ _ (TU j) i);
      [exact (sc_fA Γ i EcA HA) | exact (sc_fB Γ i EcB HB) | exact sc_CDg_mot | exact sc_CDg_l | exact sc_CDg_r |].
    eapply T_conv; [exact Hc | exact (sc_fst_sumG Γ i EcA EcB HG HA HB)].
  Qed.

  Lemma sc_case_Cg_inl c : tty Γ c (tFst EcA) ->
    teq Γ (caseCghost (kG j) EcC Cl Cr (tInl c)) (tinst2 Cl tTt c) (Elc (kG j) (tinst2 EcC tTt (tInl c)) tTt).
  Proof.
    intros Hc. pose proof D as (HG & HA & HB & _).
    replace (Elc (kG j) (tinst2 EcC tTt (tInl c)) tTt) with (tinst (tsubst sg1 (Elc (kG j) EcC tTt)) (tInl c))
      by (unfold Elc, tinst, tinst2; cbn [tsubst]; rewrite tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    replace (tinst2 Cl tTt c) with (tinst (tsubst sg1 Cl) c)
      by (unfold tinst, tinst2; rewrite tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity).
    eapply (E_case_inl _ (tFst EcA) (tFst EcB) _ _ _ _ (TU j) i);
      [exact (sc_fA Γ i EcA HA) | exact sc_CDg_mot | exact sc_CDg_l | exact sc_CDg_r | exact Hc | exact (sc_fB Γ i EcB HB)].
  Qed.

  Lemma sc_case_Cg_inr c : tty Γ c (tFst EcB) ->
    teq Γ (caseCghost (kG j) EcC Cl Cr (tInr c)) (tinst2 Cr tTt c) (Elc (kG j) (tinst2 EcC tTt (tInr c)) tTt).
  Proof.
    intros Hc. pose proof D as (HG & HA & HB & _).
    replace (Elc (kG j) (tinst2 EcC tTt (tInr c)) tTt) with (tinst (tsubst sg1 (Elc (kG j) EcC tTt)) (tInr c))
      by (unfold Elc, tinst, tinst2; cbn [tsubst]; rewrite tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    replace (tinst2 Cr tTt c) with (tinst (tsubst sg1 Cr) c)
      by (unfold tinst, tinst2; rewrite tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity).
    eapply (E_case_inr _ (tFst EcA) (tFst EcB) _ _ _ _ (TU j) i);
      [exact (sc_fB Γ i EcB HB) | exact sc_CDg_mot | exact sc_CDg_l | exact sc_CDg_r | exact Hc | exact (sc_fA Γ i EcA HA)].
  Qed.
End CaseCg.

(** ** The validity layer of [case] on a relevant sum *)

Lemma sc_p2tw X : tren (plus 2) X = twk (twk X).
Proof. unfold twk. rewrite tren_tren. reflexivity. Qed.

Lemma sc_ctx_conv3 G X0 X0' X1 X1' X2 s0 s1 t T : twf (X2 :: X1' :: X0' :: G) ->
  tty G X0' (tSort s0) -> teq G X0' X0 (tSort s0) ->
  tty (X0' :: G) X1' (tSort s1) -> teq (X0' :: G) X1' X1 (tSort s1) ->
  tty (X2 :: X1 :: X0 :: G) t T -> tty (X2 :: X1' :: X0' :: G) t T.
Proof.
  intros HG HX0 Q0 HX1 Q1. pose proof (twf_inv _ _ HG) as [HG1 [s2 HX2]].
  apply ctx_conv; [exact HG |]. intros [|[|[|n]]] Y E'; cbn in E' |- *.
  - injection E' as <-. eexists; split; [reflexivity | left; reflexivity].
  - injection E' as <-. eexists; split; [reflexivity | right; exists s1].
    eapply E_wk'; [eapply E_wk'; [exact Q1 | exact HX1 | reflexivity] | exact HX2 | reflexivity].
  - injection E' as <-. eexists; split; [reflexivity | right; exists s0].
    eapply E_wk'; [eapply E_wk'; [eapply E_wk'; [exact Q0 | exact HX0 | reflexivity] | exact HX1 | reflexivity] | exact HX2 | reflexivity].
  - destruct (tnth G n); cbn in *; [| discriminate]. eexists; split; [reflexivity | left; congruence].
Qed.

Definition sc_Gz3 (i : nat) (EvA EvB CvS : ttm) (Γ : list ttm) : list ttm :=
  Elv (kT i) (twk (twk CvS)) (tV 1) (tV 0) :: sc_Gz i EvA EvB Γ.

Definition sc_Gl3 (k : kind) (EvA CvA : ttm) (Γ : list ttm) : list ttm :=
  Elv k (twk (twk CvA)) (tV 1) (tV 0) :: Elc k (twk EvA) (tV 0) :: Ele k EvA :: Γ.

Definition sc_VD (Γ : list ttm) (i : nat) (EvA EvB CvA CvB TyT0 Vl Vr : ttm) : Prop :=
  twf Γ /\ tty Γ EvA (TCodeTy i) /\ tty Γ EvB (TCodeTy i) /\
  tty Γ CvA (PredTy (kT i) EvA) /\ tty Γ CvB (PredTy (kT i) EvB) /\
  tty (sc_Gz3 i EvA EvB (sumC (kT i) EvA EvB CvA CvB) Γ) TyT0 (tSort TS) /\
  tty (sc_Gl3 (kT i) EvA CvA Γ) Vl (tsubst (ups (ups sinl)) TyT0) /\
  tty (sc_Gl3 (kT i) EvB CvB Γ) Vr (tsubst (ups (ups sinr)) TyT0).

Section CaseV.
  Context (Γ : list ttm) (i : nat) (EvA EvB CvA CvB TyT0 Vl Vr : ttm) (D : sc_VD Γ i EvA EvB CvA CvB TyT0 Vl Vr).

  Local Notation CvS := (sumC (kT i) EvA EvB CvA CvB).

  Lemma sc_VD_cod : tty (tApp (twk (sumCF (kT i) EvA EvB)) (tV 0) :: tSum (cE EvA) (cE EvB) :: Γ)
    (tPi (tApp2 (tren (plus 2) CvS) (tV 1) (tV 0)) TyT0) (tSort TS).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    pose proof (sc_Gz_wf Γ i EvA EvB HG HA HB) as GZ.
    pose proof (sc_G1 Γ i EvA EvB HG HA HB) as G1.
    pose proof (sc_pc_dom Γ i EvA EvB HG HA HB) as HD.
    assert (GD : twf (tApp (twk (sumCF (kT i) EvA EvB)) (tV 0) :: tSum (cE EvA) (cE EvB) :: Γ)) by (eapply twf_cons; eauto).
    assert (HS : tty Γ CvS (PredTy (kT i) (sumE (kT i) EvA EvB))) by (apply sc_sumC_ty; auto).
    assert (HE : tty Γ (sumE (kT i) EvA EvB) (codeTy (kT i))) by (apply (sc_sumE_ty _ i); auto).
    assert (Hdom : tty (sc_Gz i EvA EvB Γ) (Elv (kT i) (twk (twk CvS)) (tV 1) (tV 0)) (tSort TS)).
    { unfold sc_Gz in GZ |- *. apply (ty_Elv _ _ (twk (twk (sumE (kT i) EvA EvB)))); [exact GZ | | | scv | scv].
      - apply (wk2_ty _ _ _ _ (codeTy (kT i))); [exact GZ | exact HE].
      - unfold twk. rewrite <- !PredTy_ren. fold (twk (PredTy (kT i) (sumE (kT i) EvA EvB))).
        fold (twk (twk (PredTy (kT i) (sumE (kT i) EvA EvB)))). apply wk2_ty; [exact GZ | exact HS]. }
    rewrite sc_p2tw. eapply T_piS; [apply sc_Gz_conv; [exact HG | exact HA | exact HB | exact Hdom] |].
    unfold sc_Gz3, sc_Gz in HT.
    eapply sc_ctx_conv3; [| | | | | exact HT].
    - eapply twf_cons; [exact GD | apply sc_Gz_conv; [exact HG | exact HA | exact HB | exact Hdom]].
    - exact (sc_S0 Γ i EvA EvB HA HB).
    - apply E_sym, (sc_Ele_sum Γ i EvA EvB HG HA HB).
    - exact HD.
    - rewrite sc_twk_sumCF. replace (twk (sumE (kT i) EvA EvB)) with (sumE (kT i) (twk EvA) (twk EvB)) by (unfold twk; rewrite sumE_ren; reflexivity).
      apply E_sym, (sc_Elc_sum _ i); [exact G1 | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply E_refl; scv].
  Qed.

  Lemma sc_VD_l : tty (Elc (kT i) (twk EvA) (tV 0) :: cE EvA :: Γ) (tLam Vl)
    (tsubst (ups sinl) (tPi (tApp2 (tren (plus 2) CvS) (tV 1) (tV 0)) TyT0)).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    set (Γl := Elc (kT i) (twk EvA) (tV 0) :: cE EvA :: Γ).
    assert (GL : twf Γl) by (apply (twf_extC _ (kT i)); auto).
    assert (Hr2 : forall t T, tty Γ t T -> tty Γl (tren (plus 2) t) (tren (plus 2) T))
      by (intros t T H; eapply sc_ren; [exact GL | apply rok_plus2 | exact H]).
    pose proof (Hr2 _ _ HA) as A2. pose proof (Hr2 _ _ HB) as B2. pose proof (Hr2 _ _ HCA) as CA2. pose proof (Hr2 _ _ HCB) as CB2.
    rewrite PredTy_ren in CA2, CB2. change (tren (plus 2) (TCodeTy i)) with (TCodeTy i) in A2, B2.
    assert (Hx : tty Γl (tV 1) (cE (tren (plus 2) EvA))) by (eapply T_var'; [exact GL | cbn; unfold twk; rewrite tren_tren; reflexivity]).
    assert (Hc : tty Γl (tV 0) (Elc (kT i) (tren (plus 2) EvA) (tV 1)))
      by (eapply T_var'; [exact GL | cbn [tnth option_map Γl]; unfold twk; rewrite Elc_ren, tren_tren; reflexivity]).
    pose proof (sc_sumC_inl Γl i _ _ _ _ GL A2 B2 CA2 CB2 _ _ Hx Hc) as Hβ.
    pose proof (sc_sumCF_inl Γl i _ _ GL A2 B2 _ Hx) as HβF.
    rewrite <- sumC_ren in Hβ.
    unfold tApp2. cbn [tsubst].
    replace (tsubst (ups sinl) (tren (plus 2) CvS)) with (tren (plus 2) CvS)
      by (rewrite tsubst_tren, tren_as_tsubst; reflexivity).
    cbn [ups sinl scons twk tren].
    assert (HDl : tty Γl (tApp (tApp (tren (plus 2) CvS) (tInl (tV 1))) (tV 0)) (tSort TS)).
    { eapply (T_app2 _ _ _ _ _ _ (tSort TS)); [rewrite sumC_ren; exact (sc_sumC_lam Γl i _ _ _ _ GL A2 B2 CA2 CB2) | | | reflexivity].
      - eapply T_inl; [exact Hx | exact (sc_cEB _ i _ B2)].
      - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, HβF]. }
    eapply T_lam; [exact HDl |].
    eapply ctx_conv1; [eapply twf_cons; [exact GL | exact HDl] | exact HDl | | exact Hl].
    rewrite <- !sc_p2tw. exact Hβ.
  Qed.

  Lemma sc_VD_r : tty (Elc (kT i) (twk EvB) (tV 0) :: cE EvB :: Γ) (tLam Vr)
    (tsubst (ups sinr) (tPi (tApp2 (tren (plus 2) CvS) (tV 1) (tV 0)) TyT0)).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    set (Γl := Elc (kT i) (twk EvB) (tV 0) :: cE EvB :: Γ).
    assert (GL : twf Γl) by (apply (twf_extC _ (kT i)); auto).
    assert (Hr2 : forall t T, tty Γ t T -> tty Γl (tren (plus 2) t) (tren (plus 2) T))
      by (intros t T H; eapply sc_ren; [exact GL | apply rok_plus2 | exact H]).
    pose proof (Hr2 _ _ HA) as A2. pose proof (Hr2 _ _ HB) as B2. pose proof (Hr2 _ _ HCA) as CA2. pose proof (Hr2 _ _ HCB) as CB2.
    rewrite PredTy_ren in CA2, CB2. change (tren (plus 2) (TCodeTy i)) with (TCodeTy i) in A2, B2.
    assert (Hx : tty Γl (tV 1) (cE (tren (plus 2) EvB))) by (eapply T_var'; [exact GL | cbn; unfold twk; rewrite tren_tren; reflexivity]).
    assert (Hc : tty Γl (tV 0) (Elc (kT i) (tren (plus 2) EvB) (tV 1)))
      by (eapply T_var'; [exact GL | cbn [tnth option_map Γl]; unfold twk; rewrite Elc_ren, tren_tren; reflexivity]).
    pose proof (sc_sumC_inr Γl i _ _ _ _ GL A2 B2 CA2 CB2 _ _ Hx Hc) as Hβ.
    pose proof (sc_sumCF_inr Γl i _ _ GL A2 B2 _ Hx) as HβF.
    rewrite <- sumC_ren in Hβ.
    unfold tApp2. cbn [tsubst].
    replace (tsubst (ups sinr) (tren (plus 2) CvS)) with (tren (plus 2) CvS)
      by (rewrite tsubst_tren, tren_as_tsubst; reflexivity).
    cbn [ups sinr scons twk tren].
    assert (HDl : tty Γl (tApp (tApp (tren (plus 2) CvS) (tInr (tV 1))) (tV 0)) (tSort TS)).
    { eapply (T_app2 _ _ _ _ _ _ (tSort TS)); [rewrite sumC_ren; exact (sc_sumC_lam Γl i _ _ _ _ GL A2 B2 CA2 CB2) | | | reflexivity].
      - eapply T_inr; [exact Hx | exact (sc_cEA _ i _ A2)].
      - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc | apply E_sym, HβF]. }
    eapply T_lam; [exact HDl |].
    eapply ctx_conv1; [eapply twf_cons; [exact GL | exact HDl] | exact HDl | | exact Hr].
    rewrite <- !sc_p2tw. exact Hβ.
  Qed.

  Lemma sc_case_V Evs Cvs Vs : tty Γ Evs (Ele (kT i) (sumE (kT i) EvA EvB)) ->
    tty Γ Cvs (Elc (kT i) (sumE (kT i) EvA EvB) Evs) -> tty Γ Vs (Elv (kT i) CvS Evs Cvs) ->
    tty Γ (caseVrel (kT i) EvA EvB CvS TyT0 Vl Vr Evs Cvs Vs) (tsubst (scons Vs (scons Cvs (scons Evs tV))) TyT0).
  Proof.
    intros He Hc Hv. pose proof D as (HG & HA & HB & _).
    assert (He' : tty Γ Evs (tSum (cE EvA) (cE EvB))) by (eapply T_conv; [exact He | exact (sc_Ele_sum Γ i EvA EvB HG HA HB)]).
    pose proof (sc_pc_ty Γ i EvA EvB HG HA HB _ _ _ _ sc_VD_cod sc_VD_l sc_VD_r Evs He') as H.
    unfold caseVrel. change (tren (plus 1) (sumCF (kT i) EvA EvB)) with (twk (sumCF (kT i) EvA EvB)).
    eapply T_app2; [exact H | | |].
    - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc |].
      apply (sc_Elc_sum Γ i); auto. apply E_refl, He'.
    - unfold tinst, tApp2. cbn [tsubst]. rewrite !tsubst_tsubst.
      match goal with |- tty _ _ (tApp (tApp ?f _) _) => replace f with CvS end.
      + cbn [ups scons tsubst]. unfold twk. rewrite ?tsubst_tren. cbn [scons]. rewrite ?tsubst_id. exact Hv.
      + rewrite tsubst_tren. symmetry. apply tsubst_id_ext. intros n. reflexivity.
    - unfold tinst2. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
      all: unfold twk; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren, ?tsubst_id; try reflexivity; apply tsubst_id_ext; reflexivity.
  Qed.
End CaseV.

(** ** The validity layer of [case] on a ghost sum *)

Definition sc_sgl3 : nat -> ttm := scons (tV 0) (scons (tInl (tV 1)) (scons tTt (fun n => tV (S (S (S n)))))).
Definition sc_sgr3 : nat -> ttm := scons (tV 0) (scons (tInr (tV 1)) (scons tTt (fun n => tV (S (S (S n)))))).

Definition sc_Gz3g (i : nat) (EvA EvB CvS : ttm) (Γ : list ttm) : list ttm :=
  Elv (kG i) (twk (twk CvS)) (tV 1) (tV 0) :: sc_Gzg i EvA EvB Γ.

Definition sc_VDg (Γ : list ttm) (i : nat) (EvA EvB CvA CvB TyT0 Vl Vr : ttm) : Prop :=
  twf Γ /\ tty Γ EvA (GCodeTy i) /\ tty Γ EvB (GCodeTy i) /\
  tty Γ CvA (PredTy (kG i) EvA) /\ tty Γ CvB (PredTy (kG i) EvB) /\
  tty (sc_Gz3g i EvA EvB (sumC (kG i) EvA EvB CvA CvB) Γ) TyT0 (tSort TS) /\
  tty (sc_Gl3 (kG i) EvA CvA Γ) Vl (tsubst sc_sgl3 TyT0) /\
  tty (sc_Gl3 (kG i) EvB CvB Γ) Vr (tsubst sc_sgr3 TyT0).

Lemma sc_sbs_sg3 Γ X Y Z W : twf (X :: Y :: Γ) -> tty (X :: Y :: Γ) (tV 0) (tsubst sg3 (twk Z)) ->
  tty (X :: Y :: Γ) (tV 1) (tsubst sg3 (twk (twk W))) -> sbs sg3 (X :: Y :: Γ) (Z :: W :: tUnit :: Γ).
Proof.
  intros HG H0 H1 [|[|[|n]]] B E'; cbn in E'.
  - injection E' as <-. exact H0.
  - injection E' as <-. exact H1.
  - injection E' as <-. cbn. apply T_tt, HG.
  - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
    replace (tsubst sg3 (twk (twk (twk t)))) with (twk (twk t)) by (unfold twk; rewrite !tsubst_tren, !tren_tren, tren_as_tsubst; reflexivity).
    apply T_var; [exact HG | cbn; rewrite En; reflexivity].
Qed.

Section CaseVg.
  Context (Γ : list ttm) (i : nat) (EvA EvB CvA CvB TyT0 Vl Vr : ttm) (D : sc_VDg Γ i EvA EvB CvA CvB TyT0 Vl Vr).

  Local Notation CvS := (sumC (kG i) EvA EvB CvA CvB).
  Local Notation S0g := (tSum (tFst EvA) (tFst EvB)).

  Lemma sc_VDg_mot : tty (S0g :: Γ) (tPi (tApp (twk CvS) (tV 0)) (tsubst sg3 TyT0)) (tSort TS).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    pose proof (sc_S0g Γ i EvA EvB HA HB) as HS0.
    assert (G1 : twf (S0g :: Γ)) by (eapply twf_cons; eauto).
    assert (HS : tty Γ CvS (PredTy (kG i) (sumE (kG i) EvA EvB))) by (apply sc_sumCG_ty; auto).
    pose proof (sc_fst_sumG Γ i EvA EvB HG HA HB) as Qf.
    assert (H0 : tty (S0g :: Γ) (tV 0) (twk (tFst (sumE (kG i) EvA EvB)))).
    { eapply T_conv; [eapply T_var'; [exact G1 | reflexivity] |]. apply E_sym. eapply E_wk'; [exact Qf | exact HS0 | reflexivity]. }
    assert (HD : tty (S0g :: Γ) (tApp (twk CvS) (tV 0)) (tSort TS)).
    { eapply T_appS; [| exact H0]. apply (sc_wk1 _ _ _ (PredTy (kG i) (sumE (kG i) EvA EvB))); [exact G1 | exact HS]. }
    assert (G2 : twf (tApp (twk CvS) (tV 0) :: S0g :: Γ)) by (eapply twf_cons; eauto).
    eapply T_piS; [exact HD |].
    change (tSort TS) with (tsubst sg3 (tSort TS)). eapply subst_ty; [exact G2 | | exact HT].
    apply sc_sbs_sg3; [exact G2 | |].
    - scvv G2.
    - eapply T_conv; [eapply T_var'; [exact G2 | reflexivity] |].
      replace (tsubst sg3 (twk (twk (Elc (kG i) (twk (sumE (kG i) EvA EvB)) (tV 0))))) with (twk (twk (tFst (sumE (kG i) EvA EvB))))
        by (unfold Elc, twk; cbn [tren tsubst]; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity).
      apply E_sym. eapply E_wk'; [eapply E_wk'; [exact Qf | exact HS0 | reflexivity] | exact HD | reflexivity].
  Qed.

  Lemma sc_VDg_l : tty (tFst EvA :: Γ) (tLam (tsubst sg3 Vl)) (tsubst sinl (tPi (tApp (twk CvS) (tV 0)) (tsubst sg3 TyT0))).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    assert (GA : twf (tFst EvA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fA Γ i EvA HA)]).
    assert (A1 : tty (tFst EvA :: Γ) (twk EvA) (GCodeTy i)) by (apply (sc_wk1 _ _ _ (GCodeTy i)); auto).
    assert (B1 : tty (tFst EvA :: Γ) (twk EvB) (GCodeTy i)) by (apply (sc_wk1 _ _ _ (GCodeTy i)); auto).
    assert (CA1 : tty (tFst EvA :: Γ) (twk CvA) (PredTy (kG i) (twk EvA))) by (unfold twk; rewrite <- PredTy_ren; apply sc_wk1; auto).
    assert (CB1 : tty (tFst EvA :: Γ) (twk CvB) (PredTy (kG i) (twk EvB))) by (unfold twk; rewrite <- PredTy_ren; apply sc_wk1; auto).
    assert (Hv : tty (tFst EvA :: Γ) (tV 0) (tFst (twk EvA))) by (eapply T_var'; [exact GA | reflexivity]).
    pose proof (sc_sumCG_inl _ i _ _ GA A1 B1 _ _ CA1 CB1 _ Hv) as Hβ.
    replace (sumC (kG i) (twk EvA) (twk EvB) (twk CvA) (twk CvB)) with (twk CvS) in Hβ by (unfold twk; rewrite sumC_ren; reflexivity).
    cbn [tsubst]. rewrite sc_sinl_twk. cbn [sinl scons].
    assert (HDl : tty (tFst EvA :: Γ) (tApp (twk CvS) (tInl (tV 0))) (tSort TS)).
    { eapply T_appS; [apply (sc_wk1 _ _ _ (PredTy (kG i) (sumE (kG i) EvA EvB))); [exact GA | apply sc_sumCG_ty; auto] |].
      cbn [PredTy]. eapply T_conv; [eapply T_inl; [exact Hv | exact (sc_fB _ i _ B1)] |].
      unfold twk at 1. rewrite sumE_ren. apply E_sym, (sc_fst_sumG _ i); auto. }
    assert (HDa : tty (tFst EvA :: Γ) (tApp (twk CvA) (tV 0)) (tSort TS)) by (eapply T_appS; [exact CA1 | exact Hv]).
    eapply T_lam; [exact HDl |].
    eapply ctx_conv1 with (X := tApp (twk CvA) (tV 0)); [eapply twf_cons; [exact GA | exact HDl] | exact HDl | exact Hβ |].
    assert (G2 : twf (tApp (twk CvA) (tV 0) :: tFst EvA :: Γ)) by (eapply twf_cons; eauto).
    replace (tsubst (ups sinl) (tsubst sg3 TyT0)) with (tsubst sg3 (tsubst sc_sgl3 TyT0))
      by (rewrite !tsubst_tsubst; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
    eapply subst_ty; [exact G2 | | exact Hl]. apply sc_sbs_sg3; [exact G2 | |].
    - scvv G2.
    - scvv G2.
  Qed.
  Lemma sc_VDg_r : tty (tFst EvB :: Γ) (tLam (tsubst sg3 Vr)) (tsubst sinr (tPi (tApp (twk CvS) (tV 0)) (tsubst sg3 TyT0))).
  Proof.
    destruct D as (HG & HA & HB & HCA & HCB & HT & Hl & Hr).
    assert (GA : twf (tFst EvB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fB Γ i EvB HB)]).
    assert (A1 : tty (tFst EvB :: Γ) (twk EvA) (GCodeTy i)) by (apply (sc_wk1 _ _ _ (GCodeTy i)); auto).
    assert (B1 : tty (tFst EvB :: Γ) (twk EvB) (GCodeTy i)) by (apply (sc_wk1 _ _ _ (GCodeTy i)); auto).
    assert (CA1 : tty (tFst EvB :: Γ) (twk CvA) (PredTy (kG i) (twk EvA))) by (unfold twk; rewrite <- PredTy_ren; apply sc_wk1; auto).
    assert (CB1 : tty (tFst EvB :: Γ) (twk CvB) (PredTy (kG i) (twk EvB))) by (unfold twk; rewrite <- PredTy_ren; apply sc_wk1; auto).
    assert (Hv : tty (tFst EvB :: Γ) (tV 0) (tFst (twk EvB))) by (eapply T_var'; [exact GA | reflexivity]).
    pose proof (sc_sumCG_inr _ i _ _ GA A1 B1 _ _ CA1 CB1 _ Hv) as Hβ.
    replace (sumC (kG i) (twk EvA) (twk EvB) (twk CvA) (twk CvB)) with (twk CvS) in Hβ by (unfold twk; rewrite sumC_ren; reflexivity).
    cbn [tsubst]. rewrite sc_sinr_twk. cbn [sinr scons].
    assert (HDl : tty (tFst EvB :: Γ) (tApp (twk CvS) (tInr (tV 0))) (tSort TS)).
    { eapply T_appS; [apply (sc_wk1 _ _ _ (PredTy (kG i) (sumE (kG i) EvA EvB))); [exact GA | apply sc_sumCG_ty; auto] |].
      cbn [PredTy]. eapply T_conv; [eapply T_inr; [exact Hv | exact (sc_fA _ i _ A1)] |].
      unfold twk at 1. rewrite sumE_ren. apply E_sym, (sc_fst_sumG _ i); auto. }
    assert (HDa : tty (tFst EvB :: Γ) (tApp (twk CvB) (tV 0)) (tSort TS)) by (eapply T_appS; [exact CB1 | exact Hv]).
    eapply T_lam; [exact HDl |].
    eapply ctx_conv1 with (X := tApp (twk CvB) (tV 0)); [eapply twf_cons; [exact GA | exact HDl] | exact HDl | exact Hβ |].
    assert (G2 : twf (tApp (twk CvB) (tV 0) :: tFst EvB :: Γ)) by (eapply twf_cons; eauto).
    replace (tsubst (ups sinr) (tsubst sg3 TyT0)) with (tsubst sg3 (tsubst sc_sgr3 TyT0))
      by (rewrite !tsubst_tsubst; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
    eapply subst_ty; [exact G2 | | exact Hr]. apply sc_sbs_sg3; [exact G2 | |].
    - scvv G2.
    - scvv G2.
  Qed.

  Lemma sc_case_Vg Cvs Vs : tty Γ Cvs (tFst (sumE (kG i) EvA EvB)) -> tty Γ Vs (tApp CvS Cvs) ->
    tty Γ (caseVghost CvS TyT0 Vl Vr Cvs Vs) (tsubst (scons Vs (scons Cvs (scons tTt tV))) TyT0).
  Proof.
    intros Hc Hv. pose proof D as (HG & HA & HB & _).
    unfold caseVghost. change (tren (plus 1) CvS) with (twk CvS).
    assert (H : tty Γ (tCase (tPi (tApp (twk CvS) (tV 0)) (tsubst sg3 TyT0)) (tLam (tsubst sg3 Vl)) (tLam (tsubst sg3 Vr)) Cvs)
                  (tinst (tPi (tApp (twk CvS) (tV 0)) (tsubst sg3 TyT0)) Cvs)).
    { eapply (T_case _ (tFst EvA) (tFst EvB) _ _ _ _ TS i); [exact (sc_fA Γ i EvA HA) | exact (sc_fB Γ i EvB HB) | exact sc_VDg_mot | exact sc_VDg_l | exact sc_VDg_r |].
      eapply T_conv; [exact Hc | exact (sc_fst_sumG Γ i EvA EvB HG HA HB)]. }
    eapply T_app'; [exact H | |].
    - unfold tinst. cbn [tsubst]. rewrite sc_wk. exact Hv.
    - unfold tinst. cbn [tsubst]. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
      all: unfold twk; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren, ?tsubst_id; try reflexivity; apply tsubst_id_ext; reflexivity.
  Qed.
End CaseVg.

(** ** Translation facts about [case] *)

Lemma sc_ren_subst t : forall r, ren r t = subst (fun n => tvar (r n)) t.
Proof.
  induction t; intros r; cbn; f_equal;
    try (match goal with IH : forall r, ren r ?u = _ |- ren _ ?u = _ =>
           rewrite IH; apply subst_ext; intros [|[|[|?]]]; reflexivity end).
  all: reflexivity.
Qed.

Lemma sc_subst_id t : forall s, (forall n, s n = tvar n) -> subst s t = t.
Proof.
  induction t; intros s Hs; cbn; f_equal; try apply Hs;
    try (match goal with IH : forall s, _ -> subst s ?u = ?u |- subst _ ?u = ?u =>
           apply IH; intros [|[|[|?]]]; cbn; rewrite ?Hs; reflexivity end).
  all: reflexivity.
Qed.

Lemma sc_T0_sinl k kC A B C' l r :
  subst (sinlI k) (caseT0 k kC A B C' l r) =
  tcase k kC (Syntax.wk A) (Syntax.wk B) (ren (Syntax.upr S) C') (ren (Syntax.upr S) l) (ren (Syntax.upr S) r) (tinl k (tvar 0)).
Proof.
  unfold caseT0, Syntax.wk. cbn [subst]. rewrite !subst_ren. f_equal; rewrite sc_ren_subst; apply subst_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma sc_T0_sinr k kC A B C' l r :
  subst (sinrI k) (caseT0 k kC A B C' l r) =
  tcase k kC (Syntax.wk A) (Syntax.wk B) (ren (Syntax.upr S) C') (ren (Syntax.upr S) l) (ren (Syntax.upr S) r) (tinr k (tvar 0)).
Proof.
  unfold caseT0, Syntax.wk. cbn [subst]. rewrite !subst_ren. f_equal; rewrite sc_ren_subst; apply subst_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma sc_T0_inst k kC A B C' l r s : inst1 (caseT0 k kC A B C' l r) s = tcase k kC A B C' l r s.
Proof.
  unfold inst1, caseT0, Syntax.wk. cbn [subst]. rewrite !subst_ren. f_equal; apply sc_subst_id; intros [|[|n]]; reflexivity.
Qed.

Lemma sc_E_sinl i X : E (subst (sinlI (kT i)) X) = tsubst sinl (E X).
Proof. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.
Lemma sc_E_sinr i X : E (subst (sinrI (kT i)) X) = tsubst sinr (E X).
Proof. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sc_Ec_sinl i X : Ec (subst (sinlI (kT i)) X) = tsubst (ups sinl) (Ec X).
Proof. rewrite Ec_subst. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |]. rewrite s2_SS. apply s2_shift. Qed.
Lemma sc_Ec_sinr i X : Ec (subst (sinrI (kT i)) X) = tsubst (ups sinr) (Ec X).
Proof. rewrite Ec_subst. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |]. rewrite s2_SS. apply s2_shift. Qed.
Lemma sc_Ec_sinlG i X : Ec (subst (sinlI (kG i)) X) = tsubst sc_sgl (Ec X).
Proof. rewrite Ec_subst. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |]. rewrite s2_SS. apply s2_shift. Qed.
Lemma sc_Ec_sinrG i X : Ec (subst (sinrI (kG i)) X) = tsubst sc_sgr (Ec X).
Proof. rewrite Ec_subst. apply tsubst_ext. intros [|[|n]]; [reflexivity | reflexivity |]. rewrite s2_SS. apply s2_shift. Qed.

Lemma sc_s3_sinl i n : s3 (sinlI (kT i)) n = ups (ups sinl) n.
Proof. destruct n as [|[|[|n]]]; [reflexivity .. |]. rewrite s3_SSS. apply s3_shift. Qed.
Lemma sc_s3_sinr i n : s3 (sinrI (kT i)) n = ups (ups sinr) n.
Proof. destruct n as [|[|[|n]]]; [reflexivity .. |]. rewrite s3_SSS. apply s3_shift. Qed.
Lemma sc_s3_sinlG i n : s3 (sinlI (kG i)) n = sc_sgl3 n.
Proof. destruct n as [|[|[|n]]]; [reflexivity .. |]. rewrite s3_SSS. apply s3_shift. Qed.
Lemma sc_s3_sinrG i n : s3 (sinrI (kG i)) n = sc_sgr3 n.
Proof. destruct n as [|[|[|n]]]; [reflexivity .. |]. rewrite s3_SSS. apply s3_shift. Qed.

Lemma sc_Ec_ren2 X : Ec (ren (Syntax.upr S) X) = tren (upr (upr (fun n => S (S n)))) (Ec X).
Proof. rewrite Ec_ren, tren_r2_upr. apply tren_ext. intros [|[|n]]; cbn; [reflexivity | reflexivity |]. rewrite r2_S. reflexivity. Qed.
Lemma sc_C_ren2 X : C (ren (Syntax.upr S) X) = tren (upr (upr (fun n => S (S n)))) (C X).
Proof. rewrite C_ren, tren_r2_upr. apply tren_ext. intros [|[|n]]; cbn; [reflexivity | reflexivity |]. rewrite r2_S. reflexivity. Qed.
Lemma sc_Ec_wk X : Ec (Syntax.wk X) = tren (fun n => S (S n)) (Ec X).
Proof. rewrite Ec_wk. unfold twk. rewrite tren_tren. reflexivity. Qed.

(** ** Assembly: a relevant sum *)

Lemma sc_kT_dec k : (exists j, k = kT j) \/ isT k = false.
Proof. destruct k; [left; eexists; reflexivity | right; reflexivity | right; reflexivity]. Qed.
Lemma sc_Ele_nT k a : isT k = false -> Ele k a = tUnit.
Proof. destruct k; [discriminate | reflexivity | reflexivity]. Qed.
Lemma sc_Elc_nT k a x y : isT k = false -> Elc k a x = Elc k a y.
Proof. destruct k; [discriminate | reflexivity | reflexivity]. Qed.
Lemma sc_kP_dec k : k = kP \/ isP k = false.
Proof. destruct k; [right | right | left]; reflexivity. Qed.
Lemma sc_Ec_renS X : Ec (ren S X) = tren (fun n => S (S n)) (Ec X).
Proof. exact (sc_Ec_wk X). Qed.
Lemma sc_inst2_r2 X : tinst2 (tren (upr (upr (fun n => S (S n)))) X) (tV 1) (tV 0) = X.
Proof. unfold tinst2. rewrite tsubst_tren. apply tsubst_id_ext. intros [|[|n]]; reflexivity. Qed.
Lemma sc_inst2_r2l X : tinst2 (tren (upr (upr (fun n => S (S n)))) X) (tInl (tV 1)) (tV 0) = tsubst (ups sinl) X.
Proof. unfold tinst2. rewrite tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.
Lemma sc_inst2_r2r X : tinst2 (tren (upr (upr (fun n => S (S n)))) X) (tInr (tV 1)) (tV 0) = tsubst (ups sinr) X.
Proof. unfold tinst2. rewrite tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sc_Cv_sinl i X : Cv (subst (sinlI (kT i)) X) = tsubst (ups (ups sinl)) (Cv X).
Proof. rewrite Cv_subst. apply tsubst_ext. apply sc_s3_sinl. Qed.
Lemma sc_Cv_sinr i X : Cv (subst (sinrI (kT i)) X) = tsubst (ups (ups sinr)) (Cv X).
Proof. rewrite Cv_subst. apply tsubst_ext. apply sc_s3_sinr. Qed.
Lemma sc_Ev_sinl i X : Ev (subst (sinlI (kT i)) X) = tsubst (ups (ups sinl)) (Ev X).
Proof. rewrite Ev_subst. apply tsubst_ext. apply sc_s3_sinl. Qed.
Lemma sc_Ev_sinr i X : Ev (subst (sinrI (kT i)) X) = tsubst (ups (ups sinr)) (Ev X).
Proof. rewrite Ev_subst. apply tsubst_ext. apply sc_s3_sinr. Qed.
Lemma sc_Cv_sinlG i X : Cv (subst (sinlI (kG i)) X) = tsubst sc_sgl3 (Cv X).
Proof. rewrite Cv_subst. apply tsubst_ext. apply sc_s3_sinlG. Qed.
Lemma sc_Cv_sinrG i X : Cv (subst (sinrI (kG i)) X) = tsubst sc_sgr3 (Cv X).
Proof. rewrite Cv_subst. apply tsubst_ext. apply sc_s3_sinrG. Qed.
Lemma sc_Ev_sinlG i X : Ev (subst (sinlI (kG i)) X) = tsubst sc_sgl3 (Ev X).
Proof. rewrite Ev_subst. apply tsubst_ext. apply sc_s3_sinlG. Qed.
Lemma sc_Ev_sinrG i X : Ev (subst (sinrI (kG i)) X) = tsubst sc_sgr3 (Ev X).
Proof. rewrite Ev_subst. apply tsubst_ext. apply sc_s3_sinrG. Qed.

Lemma sc_ctxC_z i A B G : ctxC (evar (tsum (kT i) A B) (kT i) :: G) = sc_Gz i (Ec A) (Ec B) (ctxC G).
Proof. cbn [ctxC]. rewrite su_Ec_sum. reflexivity. Qed.
Lemma sc_ctxC_zg i A B G : ctxC (evar (tsum (kG i) A B) (kG i) :: G) = sc_Gzg i (Ec A) (Ec B) (ctxC G).
Proof. cbn [ctxC]. rewrite su_Ec_sum. reflexivity. Qed.
Lemma sc_ctxV_z i A B G : ctxV (evar (tsum (kT i) A B) (kT i) :: G) =
  sc_Gz3 i (Ev A) (Ev B) (sumC (kT i) (Ev A) (Ev B) (Cv A) (Cv B)) (ctxV G).
Proof. cbn [ctxV]. rewrite su_Ev_sum, su_Cv_sum. reflexivity. Qed.
Lemma sc_ctxV_zg i A B G : ctxV (evar (tsum (kG i) A B) (kG i) :: G) =
  sc_Gz3g i (Ev A) (Ev B) (sumC (kG i) (Ev A) (Ev B) (Cv A) (Cv B)) (ctxV G).
Proof. cbn [ctxV]. rewrite su_Ev_sum, su_Cv_sum. reflexivity. Qed.

Section RelCase.
  Context (G : ctx) (A B C' l r : tm) (i : nat) (kC : kind) (q : nat)
    (HW : Pwfq q G) (VA : Vty q G A (kT i)) (VB : Vty q G B (kT i))
    (VC : Vty q (evar (tsum (kT i) A B) (kT i) :: G) C' kC)
    (Tl : Tbody q (evar A (kT i) :: G) l (subst (sinlI (kT i)) C') kC)
    (Tr : Tbody q (evar B (kT i) :: G) r (subst (sinrI (kT i)) C') kC).

  Local Notation k := (kT i).
  Local Notation SS := (tsum (kT i) A B).
  Local Notation T0 := (caseT0 (kT i) kC A B C' l r).

  Lemma sc_ra_VS : Vty q G SS k. Proof. apply su_Vty; [exact I | exact HW | exact VA | exact VB]. Qed.
  Lemma sc_ra_Wz : Pwfq q (evar SS k :: G). Proof. apply Pwfq_ext; [exact HW | exact sc_ra_VS]. Qed.
  Lemma sc_ra_Wa : Pwfq q (evar A k :: G). Proof. apply Pwfq_ext; [exact HW | exact VA]. Qed.
  Lemma sc_ra_Wb : Pwfq q (evar B k :: G). Proof. apply Pwfq_ext; [exact HW | exact VB]. Qed.

  Lemma sc_ra_ED j : kC = kT j -> sc_ED (ctxE G) i j (E A) (E B) (E C') (E l) (E r).
  Proof.
    intros ->. pose proof HW as (HwE & _). destruct VA as [EA _]. destruct VB as [EB _].
    destruct VC as [EC _]. destruct Tl as (_ & El & _). destruct Tr as (_ & Er & _).
    cbn [ctxE E] in EC, El, Er. rewrite sc_E_sinl in El. rewrite sc_E_sinr in Er.
    split; [exact HwE | split; [exact EA | split; [exact EB | split; [exact EC | split; [exact El | exact Er]]]]].
  Qed.

  Lemma sc_ra_ET0 : tty (ctxE (evar SS k :: G)) (E T0) (Ele kC (E C')).
  Proof.
    pose proof sc_ra_Wz as (HwZ & _). destruct (sc_kT_dec kC) as [[j EkC] | EkC].
    - pose proof (sc_ra_ED j EkC) as D0. rewrite EkC in *.
      pose proof (sc_ED_ren _ _ S _ _ _ _ _ _ _ D0 HwZ (rok_wk _ _)) as D1.
      unfold caseT0. cbn [E isT]. rewrite !E_ren.
      rewrite <- (sc_up_wk (E C')) at 2. change (tsubst (scons (tV 0) tV) (tren (upr S) (E C'))) with (tinst (tren (upr S) (E C')) (tV 0)).
      apply (sc_case_E _ i j _ _ _ _ _ D1). eapply T_var'; [exact HwZ | cbn [tnth option_map ctxE E]; unfold twk; rewrite Ele_ren, sumE_ren; reflexivity].
    - unfold caseT0. cbn [E]. rewrite EkC, sc_Ele_nT by exact EkC. apply T_tt, HwZ.
  Qed.

  Lemma sc_ra_Ebl j : kC = kT j ->
    teq (ctxE (evar A k :: G)) (E (subst (sinlI k) T0)) (E l) (Ele kC (E (subst (sinlI k) C'))).
  Proof.
    intros EkC. pose proof sc_ra_Wa as (HwA & _). pose proof (sc_ra_ED j EkC) as D0. rewrite EkC.
    pose proof (sc_ED_ren _ _ S _ _ _ _ _ _ _ D0 HwA (rok_wk _ _)) as D1.
    rewrite sc_T0_sinl. cbn [E isT]. rewrite !E_ren.
    rewrite <- (sc_up_wk (E l)) at 2. change (tsubst (scons (tV 0) tV) (tren (upr S) (E l))) with (tinst (tren (upr S) (E l)) (tV 0)).
    replace (E (subst (sinlI (kT i)) C')) with (tinst (tren (upr S) (E C')) (tInl (tV 0)))
      by (rewrite sc_E_sinl; unfold tinst; rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    apply (sc_case_E_inl _ i j _ _ _ _ _ D1). eapply T_var'; [exact HwA | cbn [tnth option_map ctxE E]; unfold twk; rewrite Ele_ren; reflexivity].
  Qed.

  Lemma sc_ra_Ebr j : kC = kT j ->
    teq (ctxE (evar B k :: G)) (E (subst (sinrI k) T0)) (E r) (Ele kC (E (subst (sinrI k) C'))).
  Proof.
    intros EkC. pose proof sc_ra_Wb as (HwB & _). pose proof (sc_ra_ED j EkC) as D0. rewrite EkC.
    pose proof (sc_ED_ren _ _ S _ _ _ _ _ _ _ D0 HwB (rok_wk _ _)) as D1.
    rewrite sc_T0_sinr. cbn [E isT]. rewrite !E_ren.
    rewrite <- (sc_up_wk (E r)) at 2. change (tsubst (scons (tV 0) tV) (tren (upr S) (E r))) with (tinst (tren (upr S) (E r)) (tV 0)).
    replace (E (subst (sinrI (kT i)) C')) with (tinst (tren (upr S) (E C')) (tInr (tV 0)))
      by (rewrite sc_E_sinr; unfold tinst; rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    apply (sc_case_E_inr _ i j _ _ _ _ _ D1). eapply T_var'; [exact HwB | cbn [tnth option_map ctxE E]; unfold twk; rewrite Ele_ren; reflexivity].
  Qed.

  Lemma sc_ra_CD : 1 <= q -> sc_CD (ctxC G) i kC (Ec A) (Ec B) (Ec C') (Ec T0) (C l) (C r).
  Proof.
    intros Hq1. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    pose proof sc_ra_Wz as (_ & HwZ & _). specialize (HwZ Hq1).
    pose proof sc_ra_Wa as (_ & HwA & _). specialize (HwA Hq1).
    pose proof sc_ra_Wb as (_ & HwB & _). specialize (HwB Hq1).
    pose proof (eC_code _ _ _ HwZ (proj1 VC)) as EcC. pose proof (eC_ty _ _ _ _ HwZ sc_ra_ET0) as EcT.
    rewrite sc_ctxC_z in EcC, EcT.
    destruct Tl as (VCl & _ & Cl & _). destruct Tr as (VCr & _ & Cr & _). specialize (Cl Hq1). specialize (Cr Hq1).
    split; [exact HwC | split; [apply (eC_code G A (kT i)); [exact HwC | exact (proj1 VA)] |
      split; [apply (eC_code G B (kT i)); [exact HwC | exact (proj1 VB)] | split; [exact EcC | split; [exact EcT | split]]]]].
    - rewrite <- !(sc_Ec_sinl i). cbn [ctxC] in HwA, Cl |- *. destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      + eapply T_conv; [exact Cl |]. apply eq_Elc; [exact HwA | apply E_refl, (eC_code (evar A (kT i) :: G)); [exact HwA | exact (proj1 VCl)] |].
        apply E_sym. apply (eC_eq (evar A (kT i) :: G)); [exact HwA |]. exact (sc_ra_Ebl j EkC).
      + rewrite (sc_Elc_nT kC _ _ (Ec l)) by exact EkC. exact Cl.
    - rewrite <- !(sc_Ec_sinr i). cbn [ctxC] in HwB, Cr |- *. destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      + eapply T_conv; [exact Cr |]. apply eq_Elc; [exact HwB | apply E_refl, (eC_code (evar B (kT i) :: G)); [exact HwB | exact (proj1 VCr)] |].
        apply E_sym. apply (eC_eq (evar B (kT i) :: G)); [exact HwB |]. exact (sc_ra_Ebr j EkC).
      + rewrite (sc_Elc_nT kC _ _ (Ec r)) by exact EkC. exact Cr.
  Qed.

  Lemma sc_ra_C s : Tbody q G s SS k -> 1 <= q ->
    tty (ctxC G) (C (tcase k kC A B C' l r s)) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A B C' l r s))).
  Proof.
    intros Ts Hq1. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    destruct Ts as (_ & Es & Cs & _). specialize (Cs Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - rewrite EkP. cbn [C isP]. unfold Elc. apply T_tt, HwC.
    - cbn [C]. rewrite EkP. cbn [isT].
      rewrite <- (sc_T0_inst k kC A B C' l r s). rewrite !Ec_inst1.
      apply (sc_case_C _ i kC _ _ _ _ _ _ (sc_ra_CD Hq1)).
      + rewrite <- su_Ec_sum. exact (eC_ty G s SS k HwC Es).
      + rewrite <- su_Ec_sum. exact Cs.
  Qed.

  Lemma sc_ra_CT0 : 1 <= q -> tty (ctxC (evar SS k :: G)) (C T0) (Elc kC (Ec C') (Ec T0)).
  Proof.
    intros Hq1. pose proof sc_ra_Wz as (_ & HwZ & _). specialize (HwZ Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - unfold caseT0 at 1. rewrite EkP. cbn [C isP]. unfold Elc. apply T_tt, HwZ.
    - unfold caseT0 at 1. cbn [C]. rewrite EkP. cbn [isT]. unfold Syntax.wk. rewrite caseT0_ren.
      rewrite !sc_Ec_ren2, !sc_C_ren2, !sc_Ec_renS. change (Ec (tvar 0)) with (tV 1). change (C (tvar 0)) with (tV 0).
      rewrite <- (sc_inst2_r2 (Ec C')) at 2. rewrite <- (sc_inst2_r2 (Ec T0)) at 2.
      rewrite sc_ctxC_z in HwZ |- *.
      pose proof (sc_CD_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ _ (sc_ra_CD Hq1) HwZ (rok_plus2 _ _ _)) as D1.
      apply (sc_case_C _ i kC _ _ _ _ _ _ D1).
      + eapply T_var'; [exact HwZ | unfold sc_Gz; cbn [tnth option_map]; unfold twk; rewrite !Ele_ren, !sumE_ren, !tren_tren; reflexivity].
      + eapply T_var'; [exact HwZ | unfold sc_Gz; cbn [tnth option_map]; unfold twk; rewrite !Elc_ren, !sumE_ren, !tren_tren; reflexivity].
  Qed.

  Lemma sc_ra_Cbl : 1 <= q -> isP kC = false ->
    teq (ctxC (evar A k :: G)) (C (subst (sinlI k) T0)) (C l) (Elc kC (tsubst (ups sinl) (Ec C')) (tsubst (ups sinl) (Ec T0))).
  Proof.
    intros Hq1 EkP. pose proof sc_ra_Wa as (_ & HwA & _). specialize (HwA Hq1). cbn [ctxC] in HwA |- *.
    rewrite sc_T0_sinl. cbn [C]. rewrite EkP. cbn [isT]. unfold Syntax.wk. rewrite caseT0_ren.
    rewrite !sc_Ec_ren2, !sc_C_ren2, !sc_Ec_renS. change (Ec (tinl (kT i) (tvar 0))) with (tInl (tV 1)). change (C (tinl (kT i) (tvar 0))) with (tV 0).
    rewrite <- (sc_inst2_r2 (C l)) at 2. rewrite <- !sc_inst2_r2l.
    pose proof (sc_CD_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ _ (sc_ra_CD Hq1) HwA (rok_plus2 _ _ _)) as D1.
    apply (sc_case_C_inl _ i kC _ _ _ _ _ _ D1).
    - eapply T_var'; [exact HwA | cbn [tnth option_map]; unfold twk; rewrite !Ele_ren, !tren_tren; reflexivity].
    - eapply T_var'; [exact HwA | cbn [tnth option_map]; unfold twk; rewrite !Elc_ren, !tren_tren; reflexivity].
  Qed.

  Lemma sc_ra_Cbr : 1 <= q -> isP kC = false ->
    teq (ctxC (evar B k :: G)) (C (subst (sinrI k) T0)) (C r) (Elc kC (tsubst (ups sinr) (Ec C')) (tsubst (ups sinr) (Ec T0))).
  Proof.
    intros Hq1 EkP. pose proof sc_ra_Wb as (_ & HwB & _). specialize (HwB Hq1). cbn [ctxC] in HwB |- *.
    rewrite sc_T0_sinr. cbn [C]. rewrite EkP. cbn [isT]. unfold Syntax.wk. rewrite caseT0_ren.
    rewrite !sc_Ec_ren2, !sc_C_ren2, !sc_Ec_renS. change (Ec (tinr (kT i) (tvar 0))) with (tInr (tV 1)). change (C (tinr (kT i) (tvar 0))) with (tV 0).
    rewrite <- (sc_inst2_r2 (C r)) at 2. rewrite <- !sc_inst2_r2r.
    pose proof (sc_CD_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ _ (sc_ra_CD Hq1) HwB (rok_plus2 _ _ _)) as D1.
    apply (sc_case_C_inr _ i kC _ _ _ _ _ _ D1).
    - eapply T_var'; [exact HwB | cbn [tnth option_map]; unfold twk; rewrite !Ele_ren, !tren_tren; reflexivity].
    - eapply T_var'; [exact HwB | cbn [tnth option_map]; unfold twk; rewrite !Elc_ren, !tren_tren; reflexivity].
  Qed.

  Lemma sc_ra_Vty0 : 2 <= q -> tty (ctxV (evar SS k :: G)) (Elv kC (Cv C') (Ev T0) (Cv T0)) (tSort TS).
  Proof.
    intros Hq2. pose proof sc_ra_Wz as (_ & _ & HwZ & _). specialize (HwZ Hq2).
    destruct VC as [EC CC].
    apply (ty_Elv _ _ (Ev C')); [exact HwZ | apply eV_code; auto | apply vC_pred; [exact HwZ | apply CC; exact Hq2] |
      apply eV_ty; [exact HwZ | exact sc_ra_ET0] | apply vC_ty; [exact HwZ | apply sc_ra_CT0; lia]].
  Qed.

  Lemma sc_ra_Vl : 2 <= q -> tty (ctxV (evar A k :: G)) (V l) (tsubst (ups (ups sinl)) (Elv kC (Cv C') (Ev T0) (Cv T0))).
  Proof.
    intros Hq2. pose proof sc_ra_Wa as (HwAE & HwAC & HwA & _). specialize (HwA Hq2). specialize (HwAC ltac:(lia)).
    rewrite Elv_sub, <- !(sc_Cv_sinl i), <- (sc_Ev_sinl i).
    destruct Tl as ([ECl CCl] & El & Cl & Vl). specialize (Vl Hq2). specialize (Cl ltac:(lia)).
    eapply (T_conv _ _ _ _ TS); [exact Vl |].
    apply (eq_Elv _ _ (Ev (subst (sinlI k) C'))).
    - apply E_refl, vC_pred; [exact HwA | apply CCl; exact Hq2].
    - destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      + apply eV_eq; [exact HwA |]. apply E_sym, (sc_ra_Ebl j EkC).
      + rewrite sc_Ele_nT by exact EkC. apply unit_eq.
        * rewrite <- (sc_Ele_nT kC (Ev (subst (sinlI k) C'))) by exact EkC. apply eV_ty; [exact HwA | exact El].
        * rewrite sc_T0_sinl. unfold Ev. cbn [E]. rewrite EkC. apply T_tt, HwA.
    - destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP. unfold Elc. apply unit_eq.
        * change tUnit with (Elc kP (Ev (subst (sinlI k) C')) (Ev l)). rewrite <- EkP. apply vC_ty; [exact HwA | exact Cl].
        * rewrite sc_T0_sinl. unfold Cv. cbn [C isP]. apply T_tt, HwA.
      + apply vC_eq; [exact HwA |]. apply E_sym.
        pose proof (sc_ra_Cbl ltac:(lia) EkP) as H. rewrite <- !(sc_Ec_sinl i) in H.
        eapply E_conv; [exact H |]. destruct (sc_kT_dec kC) as [[j EkC] | EkC].
        * apply eq_Elc; [exact HwAC | apply E_refl, (eC_code (evar A k :: G)); [exact HwAC | exact ECl] |].
          apply (eC_eq (evar A k :: G)); [exact HwAC |]. exact (sc_ra_Ebl j EkC).
        * rewrite (sc_Elc_nT kC _ (Ec (subst (sinlI k) T0)) (Ec l)) by exact EkC. apply E_refl.
          apply ty_Elc; [exact HwAC | apply (eC_code (evar A k :: G)); [exact HwAC | exact ECl] |].
          apply (eC_ty (evar A k :: G)); [exact HwAC | exact El].
  Qed.

  Lemma sc_ra_Vr : 2 <= q -> tty (ctxV (evar B k :: G)) (V r) (tsubst (ups (ups sinr)) (Elv kC (Cv C') (Ev T0) (Cv T0))).
  Proof.
    intros Hq2. pose proof sc_ra_Wb as (HwAE & HwAC & HwA & _). specialize (HwA Hq2). specialize (HwAC ltac:(lia)).
    rewrite Elv_sub, <- !(sc_Cv_sinr i), <- (sc_Ev_sinr i).
    destruct Tr as ([ECl CCl] & El & Cl & Vl). specialize (Vl Hq2). specialize (Cl ltac:(lia)).
    eapply (T_conv _ _ _ _ TS); [exact Vl |].
    apply (eq_Elv _ _ (Ev (subst (sinrI k) C'))).
    - apply E_refl, vC_pred; [exact HwA | apply CCl; exact Hq2].
    - destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      + apply eV_eq; [exact HwA |]. apply E_sym, (sc_ra_Ebr j EkC).
      + rewrite sc_Ele_nT by exact EkC. apply unit_eq.
        * rewrite <- (sc_Ele_nT kC (Ev (subst (sinrI k) C'))) by exact EkC. apply eV_ty; [exact HwA | exact El].
        * rewrite sc_T0_sinr. unfold Ev. cbn [E]. rewrite EkC. apply T_tt, HwA.
    - destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP. unfold Elc. apply unit_eq.
        * change tUnit with (Elc kP (Ev (subst (sinrI k) C')) (Ev r)). rewrite <- EkP. apply vC_ty; [exact HwA | exact Cl].
        * rewrite sc_T0_sinr. unfold Cv. cbn [C isP]. apply T_tt, HwA.
      + apply vC_eq; [exact HwA |]. apply E_sym.
        pose proof (sc_ra_Cbr ltac:(lia) EkP) as H. rewrite <- !(sc_Ec_sinr i) in H.
        eapply E_conv; [exact H |]. destruct (sc_kT_dec kC) as [[j EkC] | EkC].
        * apply eq_Elc; [exact HwAC | apply E_refl, (eC_code (evar B k :: G)); [exact HwAC | exact ECl] |].
          apply (eC_eq (evar B k :: G)); [exact HwAC |]. exact (sc_ra_Ebr j EkC).
        * rewrite (sc_Elc_nT kC _ (Ec (subst (sinrI k) T0)) (Ec r)) by exact EkC. apply E_refl.
          apply ty_Elc; [exact HwAC | apply (eC_code (evar B k :: G)); [exact HwAC | exact ECl] |].
          apply (eC_ty (evar B k :: G)); [exact HwAC | exact El].
  Qed.

  Lemma sc_ra_V s : Tbody q G s SS k -> 2 <= q ->
    tty (ctxV G) (V (tcase k kC A B C' l r s)) (Elv kC (Cv (inst1 C' s)) (Ev (tcase k kC A B C' l r s)) (Cv (tcase k kC A B C' l r s))).
  Proof.
    intros Ts Hq2. pose proof HW as (_ & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
    destruct Ts as (_ & Es & Cs & Vs). specialize (Vs Hq2). specialize (Cs ltac:(lia)).
    cbn [V isT]. rewrite su_Cv_sum. rewrite <- !(sc_T0_inst k kC A B C' l r s). rewrite Cv_inst1, !Ev_inst1, Cv_inst1.
    replace (Elv kC (tinst3 (Cv C') (Ev s) (Cv s) (V s)) (tinst3 (Ev T0) (Ev s) (Cv s) (V s)) (tinst3 (Cv T0) (Ev s) (Cv s) (V s)))
      with (tsubst (scons (V s) (scons (Cv s) (scons (Ev s) tV))) (Elv kC (Cv C') (Ev T0) (Cv T0))) by (rewrite Elv_sub; reflexivity).
    destruct VA as [EA CA]. destruct VB as [EB CB].
    apply (sc_case_V _ i).
    - split; [exact HwV | split; [apply (eV_code G A (kT i)); auto | split; [apply (eV_code G B (kT i)); auto | split; [apply vC_pred; [exact HwV | apply CA; exact Hq2] |
        split; [apply vC_pred; [exact HwV | apply CB; exact Hq2] | split; [| split]]]]]].
      + rewrite <- sc_ctxV_z. exact (sc_ra_Vty0 Hq2).
      + exact (sc_ra_Vl Hq2).
      + exact (sc_ra_Vr Hq2).
    - rewrite <- su_Ev_sum. apply eV_ty; [exact HwV | exact Es].
    - rewrite <- su_Ev_sum. apply vC_ty; [exact HwV | exact Cs].
    - rewrite <- su_Cv_sum. exact Vs.
  Qed.

  Lemma sc_ra_Cl_tyeq : 1 <= q ->
    teq (ctxC (evar A k :: G)) (Elc kC (Ec (subst (sinlI k) C')) (Ec l))
        (Elc kC (tsubst (ups sinl) (Ec C')) (tsubst (ups sinl) (Ec T0))) (tSort (TU (lvl kC))).
  Proof.
    intros Hq1. pose proof sc_ra_Wa as (_ & HwA & _). specialize (HwA Hq1).
    destruct Tl as (VCl & El & _). rewrite <- !(sc_Ec_sinl i).
    assert (HcC : tty (ctxC (evar A k :: G)) (Ec (subst (sinlI k) C')) (codeTy kC)) by (apply (eC_code (evar A k :: G)); [exact HwA | exact (proj1 VCl)]).
    destruct (sc_kT_dec kC) as [[j EkC] | EkC].
    - apply eq_Elc; [exact HwA | apply E_refl, HcC |].
      apply E_sym. apply (eC_eq (evar A k :: G)); [exact HwA |]. exact (sc_ra_Ebl j EkC).
    - rewrite (sc_Elc_nT kC _ (Ec (subst (sinlI k) T0)) (Ec l)) by exact EkC. apply E_refl.
      apply ty_Elc; [exact HwA | exact HcC | apply (eC_ty (evar A k :: G)); [exact HwA | exact El]].
  Qed.

  Lemma sc_ra_Cr_tyeq : 1 <= q ->
    teq (ctxC (evar B k :: G)) (Elc kC (Ec (subst (sinrI k) C')) (Ec r))
        (Elc kC (tsubst (ups sinr) (Ec C')) (tsubst (ups sinr) (Ec T0))) (tSort (TU (lvl kC))).
  Proof.
    intros Hq1. pose proof sc_ra_Wb as (_ & HwB & _). specialize (HwB Hq1).
    destruct Tr as (VCr & Er & _). rewrite <- !(sc_Ec_sinr i).
    assert (HcC : tty (ctxC (evar B k :: G)) (Ec (subst (sinrI k) C')) (codeTy kC)) by (apply (eC_code (evar B k :: G)); [exact HwB | exact (proj1 VCr)]).
    destruct (sc_kT_dec kC) as [[j EkC] | EkC].
    - apply eq_Elc; [exact HwB | apply E_refl, HcC |].
      apply E_sym. apply (eC_eq (evar B k :: G)); [exact HwB |]. exact (sc_ra_Ebr j EkC).
    - rewrite (sc_Elc_nT kC _ (Ec (subst (sinrI k) T0)) (Ec r)) by exact EkC. apply E_refl.
      apply ty_Elc; [exact HwB | exact HcC | apply (eC_ty (evar B k :: G)); [exact HwB | exact Er]].
  Qed.
End RelCase.

(** ** Assembly: a ghost sum *)

Lemma sc_kG_dec k : isT k = false -> isP k = false -> exists j, k = kG j.
Proof. destruct k; try discriminate. intros. eexists; reflexivity. Qed.

Definition sc_sg1' : nat -> ttm := scons (tV 0) (scons tTt (fun n => tV (S (S n)))).

(** The erased part of a ghost variable can be replaced by [tt]. *)
Lemma sc_unit1 Γ Y t T : twf (tFst (twk Y) :: tUnit :: Γ) -> tty (tFst (twk Y) :: tUnit :: Γ) t T ->
  teq (tFst (twk Y) :: tUnit :: Γ) (tsubst sc_sg1' t) t (tsubst sc_sg1' T).
Proof.
  intros HG H. pose proof (sbs_id _ HG) as Hid.
  assert (Hs : sbs sc_sg1' (tFst (twk Y) :: tUnit :: Γ) (tFst (twk Y) :: tUnit :: Γ)).
  { intros [|[|n]] B E'; cbn in E'.
    - injection E' as <-. eapply T_var'; [exact HG | cbn; f_equal; unfold twk; cbn [tren tsubst]; scq].
    - injection E' as <-. cbn. apply T_tt, HG.
    - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      replace (tsubst sc_sg1' (twk (twk t0))) with (twk (twk t0)) by (unfold twk; rewrite !tsubst_tren, tren_tren, tren_as_tsubst; reflexivity).
      apply T_var; [exact HG | cbn; rewrite En; reflexivity]. }
  assert (Hq : seqs sc_sg1' tV (tFst (twk Y) :: tUnit :: Γ) (tFst (twk Y) :: tUnit :: Γ)).
  { intros [|[|n]] B E'.
    - apply E_refl. apply (Hs 0 B E').
    - cbn in E'. injection E' as <-. cbn. apply unit_eq; [apply T_tt, HG | eapply T_var'; [exact HG | reflexivity]].
    - apply E_refl. apply (Hs (S (S n)) B E'). }
  pose proof (func_ty _ _ _ _ _ _ HG Hs Hid Hq H) as R. rewrite tsubst_id in R. exact R.
Qed.

Section GhostCase.
  Context (G : ctx) (A B C' l r : tm) (i : nat) (kC : kind) (q : nat) (HkC : isT kC = false)
    (HW : Pwfq q G) (VA : Vty q G A (kG i)) (VB : Vty q G B (kG i))
    (VC : Vty q (evar (tsum (kG i) A B) (kG i) :: G) C' kC)
    (Tl : Tbody q (evar A (kG i) :: G) l (subst (sinlI (kG i)) C') kC)
    (Tr : Tbody q (evar B (kG i) :: G) r (subst (sinrI (kG i)) C') kC).

  Local Notation k := (kG i).
  Local Notation SS := (tsum (kG i) A B).
  Local Notation T0 := (caseT0 (kG i) kC A B C' l r).

  Lemma sc_rg_VS : Vty q G SS k. Proof. apply su_Vty; [exact I | exact HW | exact VA | exact VB]. Qed.
  Lemma sc_rg_Wz : Pwfq q (evar SS k :: G). Proof. apply Pwfq_ext; [exact HW | exact sc_rg_VS]. Qed.
  Lemma sc_rg_Wa : Pwfq q (evar A k :: G). Proof. apply Pwfq_ext; [exact HW | exact VA]. Qed.
  Lemma sc_rg_Wb : Pwfq q (evar B k :: G). Proof. apply Pwfq_ext; [exact HW | exact VB]. Qed.

  Lemma sc_rg_CD j : kC = kG j -> 1 <= q -> sc_CDg (ctxC G) i j (Ec A) (Ec B) (Ec C') (C l) (C r).
  Proof.
    intros EkC Hq1. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    pose proof sc_rg_Wz as (_ & HwZ & _). specialize (HwZ Hq1).
    pose proof (eC_code _ _ _ HwZ (proj1 VC)) as EcC. rewrite sc_ctxC_zg in EcC. rewrite EkC in EcC.
    destruct Tl as (_ & _ & Cl & _). destruct Tr as (_ & _ & Cr & _). specialize (Cl Hq1). specialize (Cr Hq1).
    rewrite EkC in Cl, Cr. cbn [ctxC] in Cl, Cr. rewrite sc_Ec_sinlG in Cl. rewrite sc_Ec_sinrG in Cr.
    split; [exact HwC | split; [apply (eC_code G A (kG i)); [exact HwC | exact (proj1 VA)] |
      split; [apply (eC_code G B (kG i)); [exact HwC | exact (proj1 VB)] | split; [exact EcC | split]]]];
      [exact Cl | exact Cr].
  Qed.

  Lemma sc_rg_ET0 : tty (ctxE (evar SS k :: G)) (E T0) (Ele kC (E C')).
  Proof.
    pose proof sc_rg_Wz as (HwZ & _). unfold caseT0. cbn [E]. rewrite HkC, sc_Ele_nT by exact HkC. apply T_tt, HwZ.
  Qed.

  Lemma sc_rg_C s : Tbody q G s SS k -> 1 <= q ->
    tty (ctxC G) (C (tcase k kC A B C' l r s)) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A B C' l r s))).
  Proof.
    intros Ts Hq1. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    pose proof sc_rg_Wz as (_ & HwZ & _). specialize (HwZ Hq1). rewrite sc_ctxC_zg in HwZ.
    destruct Ts as (_ & Es & Cs & _). specialize (Cs Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - rewrite EkP. cbn [C isP]. unfold Elc. apply T_tt, HwC.
    - destruct (sc_kG_dec kC HkC EkP) as [j EkC]. rewrite EkC. cbn [C isP isT].
      pose proof (sc_rg_CD j EkC Hq1) as D. pose proof D as (_ & HA & HB & HC & _).
      rewrite su_Ec_sum in Cs. unfold Elc in Cs.
      eapply T_conv; [apply (sc_case_Cg _ i j _ _ _ _ _ D); exact Cs |].
      rewrite Ec_inst1. unfold Elc. eapply C_fst'; [| reflexivity].
      assert (He : tty (ctxC G) (Ec s) tUnit) by (change tUnit with (Ele k (Ec SS)); apply eC_ty; [exact HwC | exact Es]).
      unfold sc_Gzg in HC.
      eapply (func2 _ _ _ _ _ _ _ _ _ HwC HC); [apply T_tt, HwC | exact He | apply unit_eq; [apply T_tt, HwC | exact He] | | |].
      + rewrite inst_Elc_wk. exact Cs.
      + rewrite inst_Elc_wk. exact Cs.
      + rewrite inst_Elc_wk. apply E_refl. exact Cs.
  Qed.

  Lemma sc_rg_CT0 : 1 <= q -> tty (ctxC (evar SS k :: G)) (C T0) (Elc kC (Ec C') (Ec T0)).
  Proof.
    intros Hq1. pose proof sc_rg_Wz as (_ & HwZ & _). specialize (HwZ Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - unfold caseT0 at 1. rewrite EkP. cbn [C isP]. unfold Elc. apply T_tt, HwZ.
    - destruct (sc_kG_dec kC HkC EkP) as [j EkC].
      unfold caseT0 at 1. rewrite EkC. cbn [C isP isT]. rewrite !sc_Ec_ren2, !sc_C_ren2. change (C (tvar 0)) with (tV 0).
      rewrite sc_ctxC_zg in HwZ |- *.
      pose proof (sc_CDg_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ (sc_rg_CD j EkC Hq1) HwZ (rok_plus2 _ _ _)) as D1.
      pose proof (sc_rg_CD j EkC Hq1) as (_ & _ & _ & HC & _).
      eapply T_conv; [apply (sc_case_Cg _ i j _ _ _ _ _ D1) |].
      + change (tV (0 + 0)) with (tV 0). eapply T_var'; [exact HwZ | unfold sc_Gzg; cbn [tnth option_map]; unfold Elc, twk; cbn [tren]; rewrite !sumE_ren, !tren_tren; reflexivity].
      + unfold Elc. eapply (C_fst' _ _ _ (tSort (TU j)) (tV 0)); [| reflexivity].
        change (tV (0 + 0)) with (tV 0).
        replace (tinst2 (tren (upr (upr (fun n => S (S n)))) (Ec C')) tTt (tV 0)) with (tsubst sc_sg1' (Ec C'))
          by (unfold tinst2; rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
        change (GCodeTy j) with (tsubst sc_sg1' (codeTy (kG j))).
        exact (sc_unit1 (ctxC G) (sumE (kG i) (Ec A) (Ec B)) _ _ HwZ HC).
  Qed.

  Lemma sc_rg_Cbl j : kC = kG j -> 1 <= q ->
    teq (ctxC (evar A k :: G)) (C (subst (sinlI k) T0)) (C l) (Elc kC (Ec (subst (sinlI k) C')) (Ec l)).
  Proof.
    intros EkC Hq1. pose proof sc_rg_Wa as (_ & HwA & _). specialize (HwA Hq1). cbn [ctxC] in HwA |- *.
    pose proof (sc_rg_CD j EkC Hq1) as D0. pose proof Tl as (_ & _ & Cl & _). specialize (Cl Hq1). cbn [ctxC] in Cl.
    rewrite sc_T0_sinl. rewrite EkC in Cl |- *. cbn [C isP isT]. rewrite !sc_Ec_ren2, !sc_C_ren2.
    change (C (tinl (kG i) (tvar 0))) with (tInl (tV 0)).
    pose proof (sc_CDg_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ D0 HwA (rok_plus2 _ _ _)) as D1.
    assert (H1 := sc_case_Cg_inl _ i j _ _ _ _ _ D1 (tV 0)).
    replace (tinst2 (tren (upr (upr (fun n => S (S n)))) (C l)) tTt (tV 0)) with (tsubst sc_sg1' (C l)) in H1
      by (unfold tinst2; rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
    replace (tinst2 (tren (upr (upr (fun n => S (S n)))) (Ec C')) tTt (tInl (tV 0))) with (tsubst sc_sgl (Ec C')) in H1
      by (unfold tinst2; rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
    assert (H2 := sc_unit1 (ctxC G) (Ec A) _ _ HwA Cl).
    rewrite Elc_sub, sc_Ec_sinlG, tsubst_tsubst in H2. rewrite sc_Ec_sinlG.
    replace (tsubst (fun n => tsubst sc_sg1' (sc_sgl n)) (Ec C')) with (tsubst sc_sgl (Ec C')) in H2
      by (apply tsubst_ext; intros [|[|n]]; reflexivity).
    unfold Elc in H1, H2 |- *. eapply E_trans; [apply H1 | exact H2].
    eapply T_var'; [exact HwA | cbn [tnth option_map]; unfold Elc, twk; cbn [tren]; rewrite !tren_tren; reflexivity].
  Qed.
  Lemma sc_rg_Cbr j : kC = kG j -> 1 <= q ->
    teq (ctxC (evar B k :: G)) (C (subst (sinrI k) T0)) (C r) (Elc kC (Ec (subst (sinrI k) C')) (Ec r)).
  Proof.
    intros EkC Hq1. pose proof sc_rg_Wb as (_ & HwA & _). specialize (HwA Hq1). cbn [ctxC] in HwA |- *.
    pose proof (sc_rg_CD j EkC Hq1) as D0. pose proof Tr as (_ & _ & Cr & _). specialize (Cr Hq1). cbn [ctxC] in Cr.
    rewrite sc_T0_sinr. rewrite EkC in Cr |- *. cbn [C isP isT]. rewrite !sc_Ec_ren2, !sc_C_ren2.
    change (C (tinr (kG i) (tvar 0))) with (tInr (tV 0)).
    pose proof (sc_CDg_ren _ _ (fun n => S (S n)) _ _ _ _ _ _ _ D0 HwA (rok_plus2 _ _ _)) as D1.
    assert (H1 := sc_case_Cg_inr _ i j _ _ _ _ _ D1 (tV 0)).
    replace (tinst2 (tren (upr (upr (fun n => S (S n)))) (C r)) tTt (tV 0)) with (tsubst sc_sg1' (C r)) in H1
      by (unfold tinst2; rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
    replace (tinst2 (tren (upr (upr (fun n => S (S n)))) (Ec C')) tTt (tInr (tV 0))) with (tsubst sc_sgr (Ec C')) in H1
      by (unfold tinst2; rewrite tsubst_tren; apply tsubst_ext; intros [|[|n]]; reflexivity).
    assert (H2 := sc_unit1 (ctxC G) (Ec B) _ _ HwA Cr).
    rewrite Elc_sub, sc_Ec_sinrG, tsubst_tsubst in H2. rewrite sc_Ec_sinrG.
    replace (tsubst (fun n => tsubst sc_sg1' (sc_sgr n)) (Ec C')) with (tsubst sc_sgr (Ec C')) in H2
      by (apply tsubst_ext; intros [|[|n]]; reflexivity).
    unfold Elc in H1, H2 |- *. eapply E_trans; [apply H1 | exact H2].
    eapply T_var'; [exact HwA | cbn [tnth option_map]; unfold Elc, twk; cbn [tren]; rewrite !tren_tren; reflexivity].
  Qed.

  Lemma sc_rg_Vty0 : 2 <= q -> tty (ctxV (evar SS k :: G)) (Elv kC (Cv C') (Ev T0) (Cv T0)) (tSort TS).
  Proof.
    intros Hq2. pose proof sc_rg_Wz as (_ & _ & HwZ & _). specialize (HwZ Hq2).
    destruct VC as [EC CC].
    apply (ty_Elv _ _ (Ev C')); [exact HwZ | apply eV_code; auto | apply vC_pred; [exact HwZ | apply CC; exact Hq2] |
      apply eV_ty; [exact HwZ | exact sc_rg_ET0] | apply vC_ty; [exact HwZ | apply sc_rg_CT0; lia]].
  Qed.

  Lemma sc_rg_Vl : 2 <= q -> tty (ctxV (evar A k :: G)) (V l) (tsubst sc_sgl3 (Elv kC (Cv C') (Ev T0) (Cv T0))).
  Proof.
    intros Hq2. pose proof sc_rg_Wa as (HwAE & HwAC & HwA & _). specialize (HwA Hq2). specialize (HwAC ltac:(lia)).
    rewrite Elv_sub, <- !(sc_Cv_sinlG i), <- (sc_Ev_sinlG i).
    destruct Tl as ([ECl CCl] & El & Cl & Vl). specialize (Vl Hq2). specialize (Cl ltac:(lia)).
    eapply (T_conv _ _ _ _ TS); [exact Vl |].
    apply (eq_Elv _ _ (Ev (subst (sinlI k) C'))).
    - apply E_refl, vC_pred; [exact HwA | apply CCl; exact Hq2].
    - rewrite sc_Ele_nT by exact HkC. apply unit_eq.
      + rewrite <- (sc_Ele_nT kC (Ev (subst (sinlI k) C'))) by exact HkC. apply eV_ty; [exact HwA | exact El].
      + rewrite sc_T0_sinl. unfold Ev. cbn [E]. rewrite HkC. apply T_tt, HwA.
    - destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP. unfold Elc. apply unit_eq.
        * change tUnit with (Elc kP (Ev (subst (sinlI k) C')) (Ev l)). rewrite <- EkP. apply vC_ty; [exact HwA | exact Cl].
        * rewrite sc_T0_sinl. unfold Cv. cbn [C isP]. apply T_tt, HwA.
      + destruct (sc_kG_dec kC HkC EkP) as [j EkC].
        apply vC_eq; [exact HwA |]. apply E_sym. exact (sc_rg_Cbl j EkC ltac:(lia)).
  Qed.

  Lemma sc_rg_Vr : 2 <= q -> tty (ctxV (evar B k :: G)) (V r) (tsubst sc_sgr3 (Elv kC (Cv C') (Ev T0) (Cv T0))).
  Proof.
    intros Hq2. pose proof sc_rg_Wb as (HwAE & HwAC & HwA & _). specialize (HwA Hq2). specialize (HwAC ltac:(lia)).
    rewrite Elv_sub, <- !(sc_Cv_sinrG i), <- (sc_Ev_sinrG i).
    destruct Tr as ([ECl CCl] & El & Cl & Vl). specialize (Vl Hq2). specialize (Cl ltac:(lia)).
    eapply (T_conv _ _ _ _ TS); [exact Vl |].
    apply (eq_Elv _ _ (Ev (subst (sinrI k) C'))).
    - apply E_refl, vC_pred; [exact HwA | apply CCl; exact Hq2].
    - rewrite sc_Ele_nT by exact HkC. apply unit_eq.
      + rewrite <- (sc_Ele_nT kC (Ev (subst (sinrI k) C'))) by exact HkC. apply eV_ty; [exact HwA | exact El].
      + rewrite sc_T0_sinr. unfold Ev. cbn [E]. rewrite HkC. apply T_tt, HwA.
    - destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP. unfold Elc. apply unit_eq.
        * change tUnit with (Elc kP (Ev (subst (sinrI k) C')) (Ev r)). rewrite <- EkP. apply vC_ty; [exact HwA | exact Cl].
        * rewrite sc_T0_sinr. unfold Cv. cbn [C isP]. apply T_tt, HwA.
      + destruct (sc_kG_dec kC HkC EkP) as [j EkC].
        apply vC_eq; [exact HwA |]. apply E_sym. exact (sc_rg_Cbr j EkC ltac:(lia)).
  Qed.

  Lemma sc_rg_V s : Tbody q G s SS k -> 2 <= q ->
    tty (ctxV G) (V (tcase k kC A B C' l r s)) (Elv kC (Cv (inst1 C' s)) (Ev (tcase k kC A B C' l r s)) (Cv (tcase k kC A B C' l r s))).
  Proof.
    intros Ts Hq2. pose proof HW as (_ & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
    destruct Ts as (_ & Es & Cs & Vs). specialize (Vs Hq2). specialize (Cs ltac:(lia)).
    pose proof (eV_ty _ _ _ _ HwV Es) as Evs. pose proof (vC_ty _ _ _ _ HwV Cs) as Cvs.
    cbn [V isT]. rewrite su_Cv_sum. rewrite <- !(sc_T0_inst k kC A B C' l r s). rewrite Cv_inst1, !Ev_inst1, Cv_inst1.
    replace (Elv kC (tinst3 (Cv C') (Ev s) (Cv s) (V s)) (tinst3 (Ev T0) (Ev s) (Cv s) (V s)) (tinst3 (Cv T0) (Ev s) (Cv s) (V s)))
      with (tsubst (scons (V s) (scons (Cv s) (scons (Ev s) tV))) (Elv kC (Cv C') (Ev T0) (Cv T0))) by (rewrite Elv_sub; reflexivity).
    destruct VA as [EA CA]. destruct VB as [EB CB].
    assert (D : sc_VDg (ctxV G) i (Ev A) (Ev B) (Cv A) (Cv B) (Elv kC (Cv C') (Ev T0) (Cv T0)) (V l) (V r)).
    { split; [exact HwV | split; [apply (eV_code G A (kG i)); auto | split; [apply (eV_code G B (kG i)); auto | split; [apply vC_pred; [exact HwV | apply CA; exact Hq2] |
        split; [apply vC_pred; [exact HwV | apply CB; exact Hq2] | split; [| split]]]]]].
      - rewrite <- sc_ctxV_zg. exact (sc_rg_Vty0 Hq2).
      - exact (sc_rg_Vl Hq2).
      - exact (sc_rg_Vr Hq2). }
    rewrite su_Ev_sum in Evs, Cvs. rewrite su_Cv_sum in Vs.
    eapply (T_conv _ _ _ _ TS); [apply (sc_case_Vg _ i _ _ _ _ _ _ _ D); [exact Cvs | exact Vs] |].
    pose proof (sc_rg_Vty0 Hq2) as HT. rewrite sc_ctxV_zg in HT.
    change (tSort TS) with (tsubst (scons (V s) (scons (Cv s) (scons tTt tV))) (tSort TS)).
    assert (Hc : forall e, tty (ctxV G) (Cv s) (tsubst (scons e tV) (Elc k (twk (sumE k (Ev A) (Ev B))) (tV 0)))).
    { intros e. rewrite Elc_sub, sc_wk. exact Cvs. }
    assert (Hv : forall e, tty (ctxV G) (V s) (tsubst (scons (Cv s) (scons e tV)) (Elv k (twk (twk (sumC k (Ev A) (Ev B) (Cv A) (Cv B)))) (tV 1) (tV 0)))).
    { intros e. rewrite Elv_sub. unfold twk. rewrite !tsubst_tren. rewrite (tsubst_id_ext (fun n => _)) by reflexivity. exact Vs. }
    eapply func_ty; [exact HwV | | | | exact HT]; unfold sc_Gz3g, sc_Gzg.
    - apply sbs_scons; [exact HwV | apply sbs_scons; [exact HwV | apply sbs_scons; [exact HwV | apply sbs_id, HwV |] |] |].
      + unfold Ele. apply T_tt, HwV.
      + apply Hc.
      + apply Hv.
    - apply sbs_scons; [exact HwV | apply sbs_scons; [exact HwV | apply sbs_scons; [exact HwV | apply sbs_id, HwV |] |] |].
      + rewrite tsubst_id. exact Evs.
      + apply Hc.
      + apply Hv.
    - apply seqs_scons; [apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwV |] |] |].
      + rewrite tsubst_id. unfold Ele. apply unit_eq; [apply T_tt, HwV | exact Evs].
      + apply E_refl, Hc.
      + apply E_refl, Hv.
  Qed.
End GhostCase.

(** ** Typing of [case] *)

Lemma sc_elim_G i kC : elimok (kG i) kC -> isT kC = false.
Proof. destruct kC; cbn; tauto. Qed.

Lemma sr_case G A B C' l r s k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC ->
  Ptyp G s (tsum k A B) k -> Ptyp G (tcase k kC A B C' l r s) (inst1 C' s) kC.
Proof.
  intros Hk Hel IHA IHB IHC IHl IHr IHs q Hq HW.
  pose proof (IHs q Hq HW) as Ts. pose proof Ts as (VS & Es & Cs & _).
  pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq HW) as VB.
  pose proof (Pwfq_ext _ _ _ _ HW VS) as HWz. pose proof (IHC q Hq HWz) as VC.
  pose proof (IHl q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tl. pose proof (IHr q Hq (Pwfq_ext _ _ _ _ HW VB)) as Tr.
  pose proof HW as (HwE & _).
  split; [eapply Vty_inst1; [exact HW | exact VS | exact VC | exact Es | exact Cs] |].
  destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
  - split; [| split].
    + destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      * pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0. rewrite EkC in *.
        cbn [E isT]. rewrite E_inst1. apply (sc_case_E _ i j _ _ _ _ _ D0). exact Es.
      * cbn [E]. rewrite EkC, sc_Ele_nT by exact EkC. apply T_tt, HwE.
    + intros Hq1. exact (sc_ra_C G A B C' l r i kC q HW VA VB VC Tl Tr s Ts Hq1).
    + intros Hq2. exact (sc_ra_V G A B C' l r i kC q HW VA VB VC Tl Tr s Ts Hq2).
  - pose proof (sc_elim_G i kC Hel) as HkC. split; [| split].
    + cbn [E]. rewrite HkC, sc_Ele_nT by exact HkC. apply T_tt, HwE.
    + intros Hq1. exact (sc_rg_C G A B C' l r i kC q HkC HW VA VB VC Tl Tr s Ts Hq1).
    + intros Hq2. exact (sc_rg_V G A B C' l r i kC q HkC HW VA VB VC Tl Tr s Ts Hq2).
Qed.

(** ** Computation rules *)

Lemma sc_ups_subst s s' n : subst (Syntax.ups s) (Syntax.ups s' n) = Syntax.ups (fun m => subst s (s' m)) n.
Proof.
  destruct n as [|n]; [reflexivity |]. cbn. unfold Syntax.wk. rewrite subst_ren, ren_subst. reflexivity.
Qed.

Lemma sc_ups3_subst s s' n : subst (Syntax.ups (Syntax.ups (Syntax.ups s))) (Syntax.ups (Syntax.ups (Syntax.ups s')) n) =
  Syntax.ups (Syntax.ups (Syntax.ups (fun m => subst s (s' m)))) n.
Proof.
  rewrite sc_ups_subst. apply SyntaxLemmas.ups_ext. intros m. rewrite sc_ups_subst. apply SyntaxLemmas.ups_ext. intros m'. apply sc_ups_subst.
Qed.

Lemma sc_ups2_subst s s' n : subst (Syntax.ups (Syntax.ups s)) (Syntax.ups (Syntax.ups s') n) =
  Syntax.ups (Syntax.ups (fun m => subst s (s' m))) n.
Proof. rewrite sc_ups_subst. apply SyntaxLemmas.ups_ext. intros m. apply sc_ups_subst. Qed.

Lemma sc_subst_subst t : forall s s', subst s (subst s' t) = subst (fun n => subst s (s' n)) t.
Proof.
  induction t; intros s0 s1; cbn; f_equal;
    try (match goal with IH : forall s s', subst s (subst s' ?u) = _ |- subst _ (subst _ ?u) = _ =>
           rewrite IH; apply subst_ext; intros;
           first [apply sc_ups_subst | apply sc_ups2_subst | apply sc_ups3_subst | reflexivity] end).
  all: reflexivity.
Qed.

Lemma sc_inst_sinl k C' a : inst1 (subst (sinlI k) C') a = inst1 C' (tinl k a).
Proof. unfold inst1. rewrite sc_subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.
Lemma sc_inst_sinr k C' a : inst1 (subst (sinrI k) C') a = inst1 C' (tinr k a).
Proof. unfold inst1. rewrite sc_subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sc_tinst2_sgl X a c : tinst2 (tsubst sc_sgl X) a c = tinst2 X tTt (tInl c).
Proof. unfold tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.
Lemma sc_tinst2_sgr X a c : tinst2 (tsubst sc_sgr X) a c = tinst2 X tTt (tInr c).
Proof. unfold tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sr_sum_beta_inl G A B C' l r a k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC -> Ptyp G a A k ->
  Ptmeq G (tcase k kC A B C' l r (tinl k a)) (inst1 l a) (inst1 C' (tinl k a)) kC.
Proof.
  intros Hk Hel IHA IHB IHC IHl IHr IHa.
  pose proof (sr_inl G A B a k Hk IHB IHa) as IHs.
  pose proof (sr_case G A B C' l r (tinl k a) k kC Hk Hel IHA IHB IHC IHl IHr IHs) as TL.
  pose proof (sr_ty_subst G A k l (subst (sinlI k) C') kC a IHl IHa) as TR. rewrite sc_inst_sinl in TR.
  intros q Hq HW.
  destruct (TL q Hq HW) as (VT & EL & CL & _). destruct (TR q Hq HW) as (_ & ER & CR & _).
  pose proof (IHs q Hq HW) as (VS & _). pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq HW) as VB.
  pose proof (IHC q Hq (Pwfq_ext _ _ _ _ HW VS)) as VC.
  pose proof (IHl q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tl. pose proof (IHr q Hq (Pwfq_ext _ _ _ _ HW VB)) as Tr.
  pose proof (IHa q Hq HW) as (_ & Ea & Ca & _). pose proof HW as (HwE & HwC & _).
  split; [exact VT |]. split; [split; [exact EL | split; [exact ER |]] |].
  - destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
    + destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      * pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0. rewrite EkC in *.
        cbn [E isT]. rewrite !E_inst1. cbn [E isT]. apply (sc_case_E_inl _ i j _ _ _ _ _ D0). exact Ea.
      * cbn [E]. rewrite EkC. rewrite sc_Ele_nT in ER |- * by exact EkC. apply unit_eq; [apply T_tt, HwE | exact ER].
    + pose proof (sc_elim_G i kC Hel) as EkC.
      cbn [E]. rewrite EkC. rewrite sc_Ele_nT in ER |- * by exact EkC. apply unit_eq; [apply T_tt, HwE | exact ER].
  - intros Hq1. split; [exact (CL Hq1) | split; [exact (CR Hq1) |]].
    specialize (HwC Hq1). specialize (CR Hq1). specialize (Ca Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    { rewrite EkP in CR |- *. cbn [C isP]. unfold Elc in CR |- *. apply unit_eq; [apply T_tt, HwC | exact CR]. }
    destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
    + pose proof (sc_ra_CD G A B C' l r i kC q HW VA VB VC Tl Tr Hq1) as D.
      cbn [C]. rewrite EkP. cbn [isT].
      rewrite <- (sc_T0_inst (kT i) kC A B C' l r (tinl (kT i) a)). rewrite C_inst1, !Ec_inst1.
      change (Ec (tinl (kT i) a)) with (tInl (Ec a)). change (C (tinl (kT i) a)) with (C a).
      apply (sc_case_C_inl _ i kC _ _ _ _ _ _ D); [apply (eC_ty G a A (kT i)); auto | exact Ca].
    + pose proof (sc_elim_G i kC Hel) as HkC. destruct (sc_kG_dec kC HkC EkP) as [j EkC].
      pose proof (sc_rg_CD G A B C' l r i kC q HW VA VB VC Tl Tr j EkC Hq1) as D.
      cbn [C]. rewrite EkC. cbn [isP isT]. rewrite C_inst1, Ec_inst1.
      change (Ec (tinl (kG i) a)) with tTt. change (C (tinl (kG i) a)) with (tInl (C a)).
      assert (H1 := sc_case_Cg_inl _ i j _ _ _ _ _ D (C a) Ca).
      pose proof Tl as (_ & _ & Cl & _). specialize (Cl Hq1). cbn [ctxC] in Cl. rewrite EkC in Cl.
      assert (He : tty (ctxC G) (Ec a) (Ele (kG i) (Ec A))) by (apply eC_ty; auto).
      assert (H2 := func2 _ _ _ _ _ tTt (Ec a) (C a) (C a) HwC Cl).
      rewrite !inst_Elc_wk in H2. rewrite (sc_Elc_nT (kG i) (Ec A) tTt (Ec a)) in H2 by reflexivity.
      specialize (H2 ltac:(apply T_tt, HwC) He ltac:(apply unit_eq; [apply T_tt, HwC | exact He]) Ca Ca (E_refl _ _ _ Ca)).
      unfold tinst2 at 3 in H2. rewrite Elc_sub, sc_Ec_sinlG in H2. fold (tinst2 (tsubst sc_sgl (Ec C')) tTt (C a)) in H2.
      rewrite sc_tinst2_sgl in H2. unfold Elc in H1, H2 |- *. eapply E_trans; [exact H1 | exact H2].
Qed.

Lemma sr_sum_beta_inr G A B C' l r b k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC -> Ptyp G b B k ->
  Ptmeq G (tcase k kC A B C' l r (tinr k b)) (inst1 r b) (inst1 C' (tinr k b)) kC.
Proof.
  rename b into a.
  intros Hk Hel IHA IHB IHC IHl IHr IHa.
  pose proof (sr_inr G A B a k Hk IHA IHa) as IHs.
  pose proof (sr_case G A B C' l r (tinr k a) k kC Hk Hel IHA IHB IHC IHl IHr IHs) as TL.
  pose proof (sr_ty_subst G B k r (subst (sinrI k) C') kC a IHr IHa) as TR. rewrite sc_inst_sinr in TR.
  intros q Hq HW.
  destruct (TL q Hq HW) as (VT & EL & CL & _). destruct (TR q Hq HW) as (_ & ER & CR & _).
  pose proof (IHs q Hq HW) as (VS & _). pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq HW) as VB.
  pose proof (IHC q Hq (Pwfq_ext _ _ _ _ HW VS)) as VC.
  pose proof (IHl q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tl. pose proof (IHr q Hq (Pwfq_ext _ _ _ _ HW VB)) as Tr.
  pose proof (IHa q Hq HW) as (_ & Ea & Ca & _). pose proof HW as (HwE & HwC & _).
  split; [exact VT |]. split; [split; [exact EL | split; [exact ER |]] |].
  - destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
    + destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      * pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0. rewrite EkC in *.
        cbn [E isT]. rewrite !E_inst1. cbn [E isT]. apply (sc_case_E_inr _ i j _ _ _ _ _ D0). exact Ea.
      * cbn [E]. rewrite EkC. rewrite sc_Ele_nT in ER |- * by exact EkC. apply unit_eq; [apply T_tt, HwE | exact ER].
    + pose proof (sc_elim_G i kC Hel) as EkC.
      cbn [E]. rewrite EkC. rewrite sc_Ele_nT in ER |- * by exact EkC. apply unit_eq; [apply T_tt, HwE | exact ER].
  - intros Hq1. split; [exact (CL Hq1) | split; [exact (CR Hq1) |]].
    specialize (HwC Hq1). specialize (CR Hq1). specialize (Ca Hq1).
    destruct (sc_kP_dec kC) as [EkP | EkP].
    { rewrite EkP in CR |- *. cbn [C isP]. unfold Elc in CR |- *. apply unit_eq; [apply T_tt, HwC | exact CR]. }
    destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
    + pose proof (sc_ra_CD G A B C' l r i kC q HW VA VB VC Tl Tr Hq1) as D.
      cbn [C]. rewrite EkP. cbn [isT].
      rewrite <- (sc_T0_inst (kT i) kC A B C' l r (tinr (kT i) a)). rewrite C_inst1, !Ec_inst1.
      change (Ec (tinr (kT i) a)) with (tInr (Ec a)). change (C (tinr (kT i) a)) with (C a).
      apply (sc_case_C_inr _ i kC _ _ _ _ _ _ D); [apply (eC_ty G a B (kT i)); auto | exact Ca].
    + pose proof (sc_elim_G i kC Hel) as HkC. destruct (sc_kG_dec kC HkC EkP) as [j EkC].
      pose proof (sc_rg_CD G A B C' l r i kC q HW VA VB VC Tl Tr j EkC Hq1) as D.
      cbn [C]. rewrite EkC. cbn [isP isT]. rewrite C_inst1, Ec_inst1.
      change (Ec (tinr (kG i) a)) with tTt. change (C (tinr (kG i) a)) with (tInr (C a)).
      assert (H1 := sc_case_Cg_inr _ i j _ _ _ _ _ D (C a) Ca).
      pose proof Tr as (_ & _ & Cl & _). specialize (Cl Hq1). cbn [ctxC] in Cl. rewrite EkC in Cl.
      assert (He : tty (ctxC G) (Ec a) (Ele (kG i) (Ec B))) by (apply eC_ty; auto).
      assert (H2 := func2 _ _ _ _ _ tTt (Ec a) (C a) (C a) HwC Cl).
      rewrite !inst_Elc_wk in H2. rewrite (sc_Elc_nT (kG i) (Ec B) tTt (Ec a)) in H2 by reflexivity.
      specialize (H2 ltac:(apply T_tt, HwC) He ltac:(apply unit_eq; [apply T_tt, HwC | exact He]) Ca Ca (E_refl _ _ _ Ca)).
      unfold tinst2 at 3 in H2. rewrite Elc_sub, sc_Ec_sinrG in H2. fold (tinst2 (tsubst sc_sgr (Ec C')) tTt (C a)) in H2.
      rewrite sc_tinst2_sgr in H2. unfold Elc in H1, H2 |- *. eapply E_trans; [exact H1 | exact H2].
Qed.

(** ** Tools for the congruence rule *)

Section SinlSbs.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i)).

  Lemma sc_sbs_sinl : sbs sinl (Ele (kT i) EA :: Γ) (Ele (kT i) (sumE (kT i) EA EB) :: Γ).
  Proof.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    intros [|n] X E'; cbn [tnth option_map] in E'.
    - injection E' as <-. rewrite sc_sinl_twk. apply (T_conv _ _ (tSum (cE (twk EA)) (cE (twk EB))) _ (TU i)).
      { cbn [sinl scons]. eapply T_inl; [scv | exact (sc_cEB (cE EA :: Γ) i (twk EB) ltac:(apply (sc_wk1 _ _ _ (TCodeTy i)); auto))]. }
      assert (Hq : teq (cE EA :: Γ) (tSum (cE (twk EA)) (cE (twk EB))) (twk (Ele (kT i) (sumE (kT i) EA EB))) (tSort (TU i))).
      { apply E_sym. replace (twk (Ele (kT i) (sumE (kT i) EA EB))) with (Ele (kT i) (sumE (kT i) (twk EA) (twk EB)))
          by (unfold twk; rewrite Ele_ren, sumE_ren; reflexivity).
        apply (sc_Ele_sum _ i); [exact GA | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto]. }
      exact Hq.
    - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      rewrite sc_sinl_twk. apply T_var; [exact GA | cbn; rewrite En; reflexivity].
  Qed.

  Lemma sc_sbs_sinr : sbs sinr (Ele (kT i) EB :: Γ) (Ele (kT i) (sumE (kT i) EA EB) :: Γ).
  Proof.
    assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    intros [|n] X E'; cbn [tnth option_map] in E'.
    - injection E' as <-. rewrite sc_sinr_twk. apply (T_conv _ _ (tSum (cE (twk EA)) (cE (twk EB))) _ (TU i)).
      { cbn [sinr scons]. eapply T_inr; [scv | exact (sc_cEA (cE EB :: Γ) i (twk EA) ltac:(apply (sc_wk1 _ _ _ (TCodeTy i)); auto))]. }
      assert (Hq : teq (cE EB :: Γ) (tSum (cE (twk EA)) (cE (twk EB))) (twk (Ele (kT i) (sumE (kT i) EA EB))) (tSort (TU i))).
      { apply E_sym. replace (twk (Ele (kT i) (sumE (kT i) EA EB))) with (Ele (kT i) (sumE (kT i) (twk EA) (twk EB)))
          by (unfold twk; rewrite Ele_ren, sumE_ren; reflexivity).
        apply (sc_Ele_sum _ i); [exact GB | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto]. }
      exact Hq.
    - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      rewrite sc_sinr_twk. apply T_var; [exact GB | cbn; rewrite En; reflexivity].
  Qed.

  (** Substituting [inl] / [inr] into the contracted context of the scrutinee. *)
  Lemma sc_upsinl_ctx : twf (Elc (kT i) (twk EA) (tV 0) :: Ele (kT i) EA :: Γ) /\
    tty (cE EA :: Γ) (tsubst sinl (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i)) /\
    teq (cE EA :: Γ) (Elc (kT i) (twk EA) (tV 0)) (tsubst sinl (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i)) /\
    sbs (ups sinl) (tsubst sinl (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0)) :: cE EA :: Γ) (sc_Gz i EA EB Γ).
  Proof.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    assert (A1 : tty (cE EA :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (cE EA :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    pose proof (sc_Gz_wf Γ i EA EB HG HA HB) as GZ. pose proof GZ as GZ'. unfold sc_Gz in GZ'.
    pose proof (twf_inv _ _ GZ') as [GZ1 [s0 Hd]].
    assert (HS : tty (cE EA :: Γ) (tsubst sinl (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i))).
    { change (tSort (TU i)) with (tsubst sinl (tSort (TU (lvl (kT i))))). eapply subst_ty; [exact GA | exact sc_sbs_sinl |].
      apply ty_Elc; [exact GZ1 | | scv]. apply (sc_wk1 _ _ _ (codeTy (kT i))); [exact GZ1 | apply (sc_sumE_ty _ i); auto]. }
    assert (Q : teq (cE EA :: Γ) (Elc (kT i) (twk EA) (tV 0)) (tsubst sinl (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i))).
    { rewrite Elc_sub, sc_sinl_twk. cbn [tsubst sinl scons].
      replace (twk (sumE (kT i) EA EB)) with (sumE (kT i) (twk EA) (twk EB)) by (unfold twk; rewrite sumE_ren; reflexivity).
      eapply E_trans; [apply E_sym, (sc_sumCF_inl _ i); [exact GA | exact A1 | exact B1 | scv] |].
      apply E_sym, (sc_Elc_sum _ i); [exact GA | exact A1 | exact B1 |]. apply E_refl. eapply T_inl; [scv | exact (sc_cEB _ i _ B1)]. }
    split; [apply (twf_extC _ (kT i)); auto | split; [exact HS | split; [exact Q |]]].
    apply (sbs_up _ _ _ _ (TU i)); [exact GA | exact sc_sbs_sinl | exact HS].
  Qed.

  Lemma sc_upsinl_ty X T : tty (sc_Gz i EA EB Γ) X T ->
    tty (Elc (kT i) (twk EA) (tV 0) :: Ele (kT i) EA :: Γ) (tsubst (ups sinl) X) (tsubst (ups sinl) T).
  Proof.
    intros H. destruct sc_upsinl_ctx as (GL & HS & Q & Hs).
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    eapply ctx_conv1; [exact GL | | exact Q |]; [apply ty_Elc; [exact GA | apply (sc_wk1 _ _ _ (TCodeTy i)); [exact GA | exact HA] | scv] |].
    eapply subst_ty; [eapply twf_cons; [eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)] | exact HS] | exact Hs | exact H].
  Qed.

  Lemma sc_upsinl_eq X X' T : teq (sc_Gz i EA EB Γ) X X' T ->
    teq (Elc (kT i) (twk EA) (tV 0) :: Ele (kT i) EA :: Γ) (tsubst (ups sinl) X) (tsubst (ups sinl) X') (tsubst (ups sinl) T).
  Proof.
    intros H. destruct sc_upsinl_ctx as (GL & HS & Q & Hs).
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    eapply ctx_conv1_eq; [exact GL | | exact Q |]; [apply ty_Elc; [exact GA | apply (sc_wk1 _ _ _ (TCodeTy i)); [exact GA | exact HA] | scv] |].
    eapply subst_eq; [eapply twf_cons; [eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)] | exact HS] | exact Hs | exact H].
  Qed.
  
  Lemma sc_upsinr_ctx : twf (Elc (kT i) (twk EB) (tV 0) :: Ele (kT i) EB :: Γ) /\
    tty (cE EB :: Γ) (tsubst sinr (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i)) /\
    teq (cE EB :: Γ) (Elc (kT i) (twk EB) (tV 0)) (tsubst sinr (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i)) /\
    sbs (ups sinr) (tsubst sinr (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0)) :: cE EB :: Γ) (sc_Gz i EA EB Γ).
  Proof.
    assert (GA : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    assert (A1 : tty (cE EB :: Γ) (twk EA) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    assert (B1 : tty (cE EB :: Γ) (twk EB) (TCodeTy i)) by (apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    pose proof (sc_Gz_wf Γ i EA EB HG HA HB) as GZ. pose proof GZ as GZ'. unfold sc_Gz in GZ'.
    pose proof (twf_inv _ _ GZ') as [GZ1 [s0 Hd]].
    assert (HS : tty (cE EB :: Γ) (tsubst sinr (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i))).
    { change (tSort (TU i)) with (tsubst sinr (tSort (TU (lvl (kT i))))). eapply subst_ty; [exact GA | exact sc_sbs_sinr |].
      apply ty_Elc; [exact GZ1 | | scv]. apply (sc_wk1 _ _ _ (codeTy (kT i))); [exact GZ1 | apply (sc_sumE_ty _ i); auto]. }
    assert (Q : teq (cE EB :: Γ) (Elc (kT i) (twk EB) (tV 0)) (tsubst sinr (Elc (kT i) (twk (sumE (kT i) EA EB)) (tV 0))) (tSort (TU i))).
    { rewrite Elc_sub, sc_sinr_twk. cbn [tsubst sinr scons].
      replace (twk (sumE (kT i) EA EB)) with (sumE (kT i) (twk EA) (twk EB)) by (unfold twk; rewrite sumE_ren; reflexivity).
      eapply E_trans; [apply E_sym, (sc_sumCF_inr _ i); [exact GA | exact A1 | exact B1 | scv] |].
      apply E_sym, (sc_Elc_sum _ i); [exact GA | exact A1 | exact B1 |]. apply E_refl. eapply T_inr; [scv | exact (sc_cEA _ i _ A1)]. }
    split; [apply (twf_extC _ (kT i)); auto | split; [exact HS | split; [exact Q |]]].
    apply (sbs_up _ _ _ _ (TU i)); [exact GA | exact sc_sbs_sinr | exact HS].
  Qed.

  Lemma sc_upsinr_ty X T : tty (sc_Gz i EA EB Γ) X T ->
    tty (Elc (kT i) (twk EB) (tV 0) :: Ele (kT i) EB :: Γ) (tsubst (ups sinr) X) (tsubst (ups sinr) T).
  Proof.
    intros H. destruct sc_upsinr_ctx as (GL & HS & Q & Hs).
    assert (GA : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    eapply ctx_conv1; [exact GL | | exact Q |]; [apply ty_Elc; [exact GA | apply (sc_wk1 _ _ _ (TCodeTy i)); [exact GA | exact HB] | scv] |].
    eapply subst_ty; [eapply twf_cons; [eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)] | exact HS] | exact Hs | exact H].
  Qed.

  Lemma sc_upsinr_eq X X' T : teq (sc_Gz i EA EB Γ) X X' T ->
    teq (Elc (kT i) (twk EB) (tV 0) :: Ele (kT i) EB :: Γ) (tsubst (ups sinr) X) (tsubst (ups sinr) X') (tsubst (ups sinr) T).
  Proof.
    intros H. destruct sc_upsinr_ctx as (GL & HS & Q & Hs).
    assert (GA : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    eapply ctx_conv1_eq; [exact GL | | exact Q |]; [apply ty_Elc; [exact GA | apply (sc_wk1 _ _ _ (TCodeTy i)); [exact GA | exact HB] | scv] |].
    eapply subst_eq; [eapply twf_cons; [eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)] | exact HS] | exact Hs | exact H].
  Qed.
End SinlSbs.

Lemma sc_eq_sumCF Γ i X X' Y Y' : twf Γ -> tty Γ X (TCodeTy i) -> tty Γ X' (TCodeTy i) -> tty Γ Y (TCodeTy i) -> tty Γ Y' (TCodeTy i) ->
  teq Γ X X' (TCodeTy i) -> teq Γ Y Y' (TCodeTy i) ->
  teq Γ (sumCF (kT i) X Y) (sumCF (kT i) X' Y') (tPi (tSum (cE X) (cE Y)) (tSort (TU i))).
Proof.
  intros HG HX HX' HY HY' QX QY.
  assert (H1 : twf (TCodeTy i :: Γ)) by (eapply twf_cons; [exact HG | apply ty_TCodeTy, HG]).
  assert (H2 : twf (TCodeTy i :: TCodeTy i :: Γ)) by (eapply twf_cons; [exact H1 | apply ty_TCodeTy, H1]).
  assert (HM : tty (TCodeTy i :: TCodeTy i :: Γ) (sumCF (kT i) (tV 1) (tV 0)) (tPi (tSum (cE (tV 1)) (cE (tV 0))) (tSort (TU i)))).
  { apply sc_sumCF_ty; [exact H2 | eapply T_var'; [exact H2 | reflexivity] ..]. }
  pose proof (func2 Γ (TCodeTy i) (TCodeTy i) _ _ X X' Y Y' HG HM HX HX' QX HY HY' QY) as H.
  unfold tinst2 in H. rewrite !sumCF_sub in H. exact H.
Qed.

Lemma sc_ctx_conv2_eq G X0 X0' X1 X1' s0 s1 t u T : twf (X1' :: X0' :: G) ->
  tty G X0' (tSort s0) -> teq G X0' X0 (tSort s0) ->
  tty (X0' :: G) X1' (tSort s1) -> teq (X0' :: G) X1' X1 (tSort s1) ->
  teq (X1 :: X0 :: G) t u T -> teq (X1' :: X0' :: G) t u T.
Proof.
  intros HG HX0 Q0 HX1 Q1 H.
  assert (Hs : sbs tV (X1' :: X0' :: G) (X1 :: X0 :: G)).
  { intros [|[|n]] Y E'; cbn [tnth option_map] in E'; rewrite tsubst_id.
    - injection E' as <-. eapply T_conv; [apply T_var; [exact HG | reflexivity] | eapply E_wk'; [exact Q1 | exact HX1 | reflexivity]].
    - injection E' as <-. eapply T_conv; [apply T_var; [exact HG | reflexivity] |].
      eapply E_wk'; [eapply E_wk'; [exact Q0 | exact HX0 | reflexivity] | exact HX1 | reflexivity].
    - destruct (tnth G n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      apply T_var; [exact HG | cbn; rewrite En; reflexivity]. }
  pose proof (subst_eq _ _ _ _ _ _ HG Hs H) as H'. rewrite !tsubst_id in H'. exact H'.
Qed.

Section PCase2.
  Context (Γ : list ttm) (i : nat) (EA EB EA' EB' : ttm) (HG : twf Γ)
    (HA : tty Γ EA (TCodeTy i)) (HB : tty Γ EB (TCodeTy i))
    (HA' : tty Γ EA' (TCodeTy i)) (HB' : tty Γ EB' (TCodeTy i))
    (QA : teq Γ EA EA' (TCodeTy i)) (QB : teq Γ EB EB' (TCodeTy i))
    (s : tsrt) (Cod Lb Rb : ttm)
    (HCod : tty (tApp (twk (sumCF (kT i) EA EB)) (tV 0) :: tSum (cE EA) (cE EB) :: Γ) Cod (tSort s))
    (HL : tty (Elc (kT i) (twk EA) (tV 0) :: cE EA :: Γ) Lb (tsubst (ups sinl) Cod))
    (HR : tty (Elc (kT i) (twk EB) (tV 0) :: cE EB :: Γ) Rb (tsubst (ups sinr) Cod)).

  (** Weakening the code equalities past one variable. *)
  Lemma sc_pc2_wk X sX : tty Γ X (tSort sX) ->
    twf (X :: Γ) /\ tty (X :: Γ) (twk EA) (TCodeTy i) /\ tty (X :: Γ) (twk EB) (TCodeTy i) /\
    tty (X :: Γ) (twk EA') (TCodeTy i) /\ tty (X :: Γ) (twk EB') (TCodeTy i) /\
    teq (X :: Γ) (sumCF (kT i) (twk EA) (twk EB)) (sumCF (kT i) (twk EA') (twk EB')) (tPi (tSum (cE (twk EA)) (cE (twk EB))) (tSort (TU i))).
  Proof.
    intros HX. assert (G1 : twf (X :: Γ)) by (eapply twf_cons; eauto).
    assert (W : forall Y, tty Γ Y (TCodeTy i) -> tty (X :: Γ) (twk Y) (TCodeTy i)) by (intros; apply (sc_wk1 _ _ _ (TCodeTy i)); auto).
    split; [exact G1 | split; [auto | split; [auto | split; [auto | split; [auto |]]]]].
    apply sc_eq_sumCF; auto; (eapply E_wk'; [eassumption | exact HX | reflexivity]).
  Qed.

  Lemma sc_pc2_dom : teq (tSum (cE EA) (cE EB) :: Γ) (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) (tSort (TU i)).
  Proof.
    destruct (sc_pc2_wk _ _ (sc_S0 Γ i EA EB HA HB)) as (G1 & A1 & B1 & A1' & B1' & Q).
    rewrite !sc_twk_sumCF. eapply C_app'; [exact Q | apply E_refl; scv | reflexivity].
  Qed.

  Lemma sc_pc2_mot : tty (tSum (cE EA) (cE EB) :: Γ) (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod) (tSort (pimax (TU i) s)).
  Proof.
    pose proof (sc_pc_dom Γ i EA EB HG HA HB) as HD.
    destruct (sc_pc2_wk _ _ (sc_S0 Γ i EA EB HA HB)) as (G1 & A1 & B1 & A1' & B1' & Q).
    assert (HD' : tty (tSum (cE EA) (cE EB) :: Γ) (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) (tSort (TU i))).
    { rewrite sc_twk_sumCF. eapply T_appU; [exact (sc_sumCF_ty _ i _ _ G1 A1' B1') | | apply le_n].
      eapply T_conv; [scv | apply C_sum; (apply eq_cE; eapply E_wk'; [eassumption | exact (sc_S0 Γ i EA EB HA HB) | reflexivity])]. }
    apply T_pi; [exact HD' |].
    eapply ctx_conv1; [eapply twf_cons; [exact G1 | exact HD'] | exact HD' | apply E_sym, sc_pc2_dom | exact HCod].
  Qed.

  Lemma sc_pc2_ldom : tty (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInl (tV 0))) (tSort (TU i)) /\
    teq (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInl (tV 0))) (Elc (kT i) (twk EA) (tV 0)) (tSort (TU i)) /\
    teq (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInl (tV 0))) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInl (tV 0))) (tSort (TU i)).
  Proof.
    destruct (sc_pc2_wk _ _ (sc_cEA Γ i EA HA)) as (G1 & A1 & B1 & A1' & B1' & Q).
    assert (Hx : tty (cE EA :: Γ) (tInl (tV 0)) (tSum (cE (twk EA)) (cE (twk EB)))) by (eapply T_inl; [scv | exact (sc_cEB _ i _ B1)]).
    assert (Q2 : teq (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInl (tV 0))) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInl (tV 0))) (tSort (TU i)))
      by (eapply C_app'; [exact Q | apply E_refl, Hx | reflexivity]).
    split; [| split; [| exact Q2]].
    - eapply T_appU; [exact (sc_sumCF_ty _ i _ _ G1 A1' B1') | | apply le_n].
      eapply T_conv; [exact Hx | apply C_sum; (apply eq_cE; eapply E_wk'; [eassumption | exact (sc_cEA Γ i EA HA) | reflexivity])].
    - eapply E_trans; [apply E_sym, Q2 |]. apply (sc_sumCF_inl _ i); [exact G1 | exact A1 | exact B1 | scv].
  Qed.

  Lemma sc_pc2_rdom : tty (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInr (tV 0))) (tSort (TU i)) /\
    teq (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInr (tV 0))) (Elc (kT i) (twk EB) (tV 0)) (tSort (TU i)) /\
    teq (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInr (tV 0))) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInr (tV 0))) (tSort (TU i)).
  Proof.
    destruct (sc_pc2_wk _ _ (sc_cEB Γ i EB HB)) as (G1 & A1 & B1 & A1' & B1' & Q).
    assert (Hx : tty (cE EB :: Γ) (tInr (tV 0)) (tSum (cE (twk EA)) (cE (twk EB)))) by (eapply T_inr; [scv | exact (sc_cEA _ i _ A1)]).
    assert (Q2 : teq (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInr (tV 0))) (tApp (sumCF (kT i) (twk EA') (twk EB')) (tInr (tV 0))) (tSort (TU i)))
      by (eapply C_app'; [exact Q | apply E_refl, Hx | reflexivity]).
    split; [| split; [| exact Q2]].
    - eapply T_appU; [exact (sc_sumCF_ty _ i _ _ G1 A1' B1') | | apply le_n].
      eapply T_conv; [exact Hx | apply C_sum; (apply eq_cE; eapply E_wk'; [eassumption | exact (sc_cEB Γ i EB HB) | reflexivity])].
    - eapply E_trans; [apply E_sym, Q2 |]. apply (sc_sumCF_inr _ i); [exact G1 | exact A1 | exact B1 | scv].
  Qed.

  Lemma sc_pc2_l : tty (cE EA :: Γ) (tLam Lb) (tsubst sinl (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod)).
  Proof.
    destruct sc_pc2_ldom as (HD & Q & _). assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    cbn [tsubst]. rewrite sc_sinl_twk, sc_twk_sumCF. eapply T_lam; [exact HD |].
    eapply ctx_conv1; [eapply twf_cons; [exact GA | exact HD] | exact HD | exact Q | exact HL].
  Qed.

  Lemma sc_pc2_r : tty (cE EB :: Γ) (tLam Rb) (tsubst sinr (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod)).
  Proof.
    destruct sc_pc2_rdom as (HD & Q & _). assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    cbn [tsubst]. rewrite sc_sinr_twk, sc_twk_sumCF. eapply T_lam; [exact HD |].
    eapply ctx_conv1; [eapply twf_cons; [exact GB | exact HD] | exact HD | exact Q | exact HR].
  Qed.

  Lemma sc_pc2_ty x : tty Γ x (tSum (cE EA) (cE EB)) ->
    tty Γ (tCase (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod) (tLam Lb) (tLam Rb) x)
          (tinst (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod) x).
  Proof.
    intros Hx. eapply (T_case _ (cE EA) (cE EB) _ _ _ _ (pimax (TU i) s) i);
      [exact (sc_cEA Γ i EA HA) | exact (sc_cEB Γ i EB HB) | exact sc_pc2_mot | exact sc_pc2_l | exact sc_pc2_r | exact Hx].
  Qed.

  Lemma sc_pc2_cong Cod' Lb' Rb' x x' :
    teq (tApp (twk (sumCF (kT i) EA EB)) (tV 0) :: tSum (cE EA) (cE EB) :: Γ) Cod Cod' (tSort s) ->
    teq (Elc (kT i) (twk EA) (tV 0) :: cE EA :: Γ) Lb Lb' (tsubst (ups sinl) Cod) ->
    teq (Elc (kT i) (twk EB) (tV 0) :: cE EB :: Γ) Rb Rb' (tsubst (ups sinr) Cod) ->
    teq Γ x x' (tSum (cE EA) (cE EB)) ->
    teq Γ (tCase (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) (tLam Lb) (tLam Rb) x)
          (tCase (tPi (tApp (twk (sumCF (kT i) EA' EB')) (tV 0)) Cod') (tLam Lb') (tLam Rb') x')
          (tinst (tPi (tApp (twk (sumCF (kT i) EA EB)) (tV 0)) Cod) x).
  Proof.
    intros QC QL QR Qx.
    assert (GA : twf (cE EA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEA Γ i EA HA)]).
    assert (GB : twf (cE EB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_cEB Γ i EB HB)]).
    eapply (C_case _ (cE EA) (cE EB) _ _ _ _ _ _ _ _ (pimax (TU i) s) i); [exact (sc_cEA Γ i EA HA) | exact (sc_cEB Γ i EB HB) | | | | exact Qx].
    - apply C_pi; [exact (sc_pc_dom Γ i EA EB HG HA HB) | exact sc_pc2_dom | exact QC].
    - destruct (sc_pc2_wk _ _ (sc_cEA Γ i EA HA)) as (_ & A1 & B1 & _).
      cbn [tsubst]. rewrite sc_sinl_twk, sc_twk_sumCF.
      assert (HD : tty (cE EA :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInl (tV 0))) (tSort (TU i))).
      { eapply T_appU; [exact (sc_sumCF_ty _ i _ _ GA A1 B1) | eapply T_inl; [scv | exact (sc_cEB _ i _ B1)] | apply le_n]. }
      eapply C_lam; [exact HD |]. eapply ctx_conv1_eq; [eapply twf_cons; [exact GA | exact HD] | exact HD | | exact QL].
      apply (sc_sumCF_inl _ i); [exact GA | exact A1 | exact B1 | scv].
    - destruct (sc_pc2_wk _ _ (sc_cEB Γ i EB HB)) as (_ & A1 & B1 & _).
      cbn [tsubst]. rewrite sc_sinr_twk, sc_twk_sumCF.
      assert (HD : tty (cE EB :: Γ) (tApp (sumCF (kT i) (twk EA) (twk EB)) (tInr (tV 0))) (tSort (TU i))).
      { eapply T_appU; [exact (sc_sumCF_ty _ i _ _ GB A1 B1) | eapply T_inr; [scv | exact (sc_cEA _ i _ A1)] | apply le_n]. }
      eapply C_lam; [exact HD |]. eapply ctx_conv1_eq; [eapply twf_cons; [exact GB | exact HD] | exact HD | | exact QR].
      apply (sc_sumCF_inr _ i); [exact GB | exact A1 | exact B1 | scv].
  Qed.
End PCase2.

Section CaseC2.
  Context (Γ : list ttm) (i : nat) (kC : kind) (EcA EcB EcC EcT0 Cl Cr EcA' EcB' : ttm)
    (D : sc_CD Γ i kC EcA EcB EcC EcT0 Cl Cr)
    (HA' : tty Γ EcA' (TCodeTy i)) (HB' : tty Γ EcB' (TCodeTy i))
    (QA : teq Γ EcA EcA' (TCodeTy i)) (QB : teq Γ EcB EcB' (TCodeTy i)).

  Lemma sc_case_C2 Ecs Cs : tty Γ Ecs (Ele (kT i) (sumE (kT i) EcA EcB)) -> tty Γ Cs (Elc (kT i) (sumE (kT i) EcA EcB) Ecs) ->
    tty Γ (caseCrel (kT i) kC EcA' EcB' EcC EcT0 Cl Cr Ecs Cs) (Elc kC (tinst2 EcC Ecs Cs) (tinst2 EcT0 Ecs Cs)).
  Proof.
    intros He Hc. pose proof D as (HG & HA & HB & _).
    assert (He' : tty Γ Ecs (tSum (cE EcA) (cE EcB))) by (eapply T_conv; [exact He | exact (sc_Ele_sum Γ i EcA EcB HG HA HB)]).
    pose proof (sc_pc2_ty Γ i EcA EcB EcA' EcB' HG HA HB HA' HB' QA QB _ _ _ _
                  (sc_CD_cod _ _ _ _ _ _ _ _ _ D) (sc_CD_l _ _ _ _ _ _ _ _ _ D) (sc_CD_r _ _ _ _ _ _ _ _ _ D) Ecs He') as H.
    unfold caseCrel. change (tren (plus 1) (sumCF (kT i) EcA' EcB')) with (twk (sumCF (kT i) EcA' EcB')).
    eapply T_app'; [exact H | |].
    - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply T_conv; [exact Hc |].
      eapply E_trans; [apply (sc_Elc_sum Γ i); auto; apply E_refl, He' |].
      eapply C_app'; [apply sc_eq_sumCF; auto | apply E_refl, He' | reflexivity].
    - unfold tinst. cbn [tsubst]. rewrite !Elc_sub. unfold tinst2. rewrite !tsubst_tsubst. f_equal; apply tsubst_ext; intros [|[|n]]; cbn; try reflexivity.
      all: unfold twk; rewrite tsubst_tren; cbn; apply tsubst_id.
  Qed.

  Lemma sc_case_C_cong EcC' EcT0' Cl' Cr' Ecs Cs Ecs' Cs' :
    teq (sc_Gz i EcA EcB Γ) EcC EcC' (codeTy kC) -> teq (sc_Gz i EcA EcB Γ) EcT0 EcT0' (Ele kC EcC) ->
    teq (Elc (kT i) (twk EcA) (tV 0) :: Ele (kT i) EcA :: Γ) Cl Cl' (Elc kC (tsubst (ups sinl) EcC) (tsubst (ups sinl) EcT0)) ->
    teq (Elc (kT i) (twk EcB) (tV 0) :: Ele (kT i) EcB :: Γ) Cr Cr' (Elc kC (tsubst (ups sinr) EcC) (tsubst (ups sinr) EcT0)) ->
    tty Γ Ecs (Ele (kT i) (sumE (kT i) EcA EcB)) -> tty Γ Cs (Elc (kT i) (sumE (kT i) EcA EcB) Ecs) ->
    teq Γ Ecs Ecs' (Ele (kT i) (sumE (kT i) EcA EcB)) -> teq Γ Cs Cs' (Elc (kT i) (sumE (kT i) EcA EcB) Ecs) ->
    teq Γ (caseCrel (kT i) kC EcA EcB EcC EcT0 Cl Cr Ecs Cs) (caseCrel (kT i) kC EcA' EcB' EcC' EcT0' Cl' Cr' Ecs' Cs')
      (Elc kC (tinst2 EcC Ecs Cs) (tinst2 EcT0 Ecs Cs)).
  Proof.
    intros QC QT QL QR He Hc Qe Qc. pose proof D as (HG & HA & HB & HC & HT & _).
    assert (He' : tty Γ Ecs (tSum (cE EcA) (cE EcB))) by (eapply T_conv; [exact He | exact (sc_Ele_sum Γ i EcA EcB HG HA HB)]).
    assert (Qe' : teq Γ Ecs Ecs' (tSum (cE EcA) (cE EcB))) by (eapply E_conv; [exact Qe | exact (sc_Ele_sum Γ i EcA EcB HG HA HB)]).
    pose proof (sc_Gz_wf Γ i EcA EcB HG HA HB) as GZ.
    pose proof (sc_G1 Γ i EcA EcB HG HA HB) as G1. pose proof (sc_pc_dom Γ i EcA EcB HG HA HB) as HD.
    assert (QCod : teq (tApp (twk (sumCF (kT i) EcA EcB)) (tV 0) :: tSum (cE EcA) (cE EcB) :: Γ) (Elc kC EcC EcT0) (Elc kC EcC' EcT0') (tSort (TU (lvl kC)))).
    { unfold sc_Gz in GZ, QC, QT. eapply sc_ctx_conv2_eq; [eapply twf_cons; [exact G1 | exact HD] | exact (sc_S0 Γ i EcA EcB HA HB) |
        apply E_sym, (sc_Ele_sum Γ i EcA EcB HG HA HB) | exact HD | | apply eq_Elc; [exact GZ | exact QC | exact QT]].
      rewrite sc_twk_sumCF. replace (twk (sumE (kT i) EcA EcB)) with (sumE (kT i) (twk EcA) (twk EcB)) by (unfold twk; rewrite sumE_ren; reflexivity).
      apply E_sym, (sc_Elc_sum _ i); [exact G1 | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply (sc_wk1 _ _ _ (TCodeTy i)); auto | apply E_refl; scv]. }
    pose proof (sc_pc2_cong Γ i EcA EcB EcA' EcB' HG HA HB HA' HB' QA QB _ _ _ _ _ _ _ _ _ QCod ltac:(rewrite Elc_sub; exact QL) ltac:(rewrite Elc_sub; exact QR) Qe') as H.
    unfold caseCrel. change (tren (plus 1) (sumCF (kT i) EcA EcB)) with (twk (sumCF (kT i) EcA EcB)).
    change (tren (plus 1) (sumCF (kT i) EcA' EcB')) with (twk (sumCF (kT i) EcA' EcB')).
    eapply C_app'; [exact H | |].
    - unfold tinst. cbn [tsubst]. rewrite sc_wk. eapply E_conv; [exact Qc |].
      apply (sc_Elc_sum Γ i); auto. apply E_refl, He'.
    - unfold tinst. cbn [tsubst]. rewrite !Elc_sub. unfold tinst2. rewrite !tsubst_tsubst. f_equal; apply tsubst_ext; intros [|[|n]]; cbn; try reflexivity.
      all: unfold twk; rewrite tsubst_tren; cbn; apply tsubst_id.
  Qed.
End CaseC2.

Section CaseCgCong.
  Context (Γ : list ttm) (i j : nat) (EcA EcB EcC Cl Cr : ttm) (D : sc_CDg Γ i j EcA EcB EcC Cl Cr).

  Lemma sc_CDg_sbsz : sbs sg1 (tSum (tFst EcA) (tFst EcB) :: Γ) (sc_Gzg i EcA EcB Γ).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (G1 : twf (tSum (tFst EcA) (tFst EcB) :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_S0g Γ i EcA EcB HA HB)]).
    apply sc_sbs_sg1; [exact G1 |].
    eapply T_conv; [eapply T_var'; [exact G1 | reflexivity] |].
    assert (Heq : tsubst sg1 (twk (Elc (kG i) (twk (sumE (kG i) EcA EcB)) (tV 0))) = twk (tFst (sumE (kG i) EcA EcB))).
    { unfold Elc, twk. cbn [tren tsubst]. rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst. reflexivity. }
    rewrite Heq. apply E_sym. eapply E_wk'; [exact (sc_fst_sumG Γ i EcA EcB HG HA HB) | exact (sc_S0g Γ i EcA EcB HA HB) | reflexivity].
  Qed.

  Lemma sc_CDg_sbsl : sbs sg1 (tFst EcA :: Γ) (Elc (kG i) (twk EcA) (tV 0) :: Ele (kG i) EcA :: Γ).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (GA : twf (tFst EcA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fA Γ i EcA HA)]).
    apply sc_sbs_sg1; [exact GA |].
    eapply T_var'; [exact GA | unfold Elc, twk; cbn; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity].
  Qed.

  Lemma sc_CDg_sbsr : sbs sg1 (tFst EcB :: Γ) (Elc (kG i) (twk EcB) (tV 0) :: Ele (kG i) EcB :: Γ).
  Proof.
    destruct D as (HG & HA & HB & HC & Hl & Hr).
    assert (GB : twf (tFst EcB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fB Γ i EcB HB)]).
    apply sc_sbs_sg1; [exact GB |].
    eapply T_var'; [exact GB | unfold Elc, twk; cbn; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity].
  Qed.

  Lemma sc_case_Cg_cong EcC' Cl' Cr' Cs Cs' :
    teq (sc_Gzg i EcA EcB Γ) EcC EcC' (codeTy (kG j)) ->
    teq (Elc (kG i) (twk EcA) (tV 0) :: Ele (kG i) EcA :: Γ) Cl Cl' (Elc (kG j) (tsubst sc_sgl EcC) tTt) ->
    teq (Elc (kG i) (twk EcB) (tV 0) :: Ele (kG i) EcB :: Γ) Cr Cr' (Elc (kG j) (tsubst sc_sgr EcC) tTt) ->
    teq Γ Cs Cs' (tFst (sumE (kG i) EcA EcB)) ->
    teq Γ (caseCghost (kG j) EcC Cl Cr Cs) (caseCghost (kG j) EcC' Cl' Cr' Cs') (Elc (kG j) (tinst2 EcC tTt Cs) tTt).
  Proof.
    intros QC QL QR Qc. pose proof D as (HG & HA & HB & _).
    assert (G1 : twf (tSum (tFst EcA) (tFst EcB) :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_S0g Γ i EcA EcB HA HB)]).
    assert (GA : twf (tFst EcA :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fA Γ i EcA HA)]).
    assert (GB : twf (tFst EcB :: Γ)) by (eapply twf_cons; [exact HG | exact (sc_fB Γ i EcB HB)]).
    replace (Elc (kG j) (tinst2 EcC tTt Cs) tTt) with (tinst (tsubst sg1 (Elc (kG j) EcC tTt)) Cs)
      by (unfold Elc, tinst, tinst2; cbn [tsubst]; rewrite tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
    unfold caseCghost.
    eapply (C_case _ (tFst EcA) (tFst EcB) _ _ _ _ _ _ _ _ (TU j) i); [exact (sc_fA Γ i EcA HA) | exact (sc_fB Γ i EcB HB) | | | |].
    - change (tSort (TU j)) with (tsubst sg1 (tSort (TU j))). eapply subst_eq; [exact G1 | exact sc_CDg_sbsz |].
      unfold Elc. eapply (C_fst' _ _ _ (tSort (TU j)) (tV 0)); [exact QC | reflexivity].
    - replace (tsubst sinl (tsubst sg1 (Elc (kG j) EcC tTt))) with (tsubst sg1 (Elc (kG j) (tsubst sc_sgl EcC) tTt))
        by (unfold Elc; cbn [tsubst]; rewrite !tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
      eapply subst_eq; [exact GA | exact sc_CDg_sbsl | exact QL].
    - replace (tsubst sinr (tsubst sg1 (Elc (kG j) EcC tTt))) with (tsubst sg1 (Elc (kG j) (tsubst sc_sgr EcC) tTt))
        by (unfold Elc; cbn [tsubst]; rewrite !tsubst_tsubst; f_equal; apply tsubst_ext; intros [|[|n]]; reflexivity).
      eapply subst_eq; [exact GB | exact sc_CDg_sbsr | exact QR].
    - eapply E_conv; [exact Qc | exact (sc_fst_sumG Γ i EcA EcB HG HA HB)].
  Qed.
End CaseCgCong.

(** ** Assembly of the congruence rule *)

Lemma sc_inst2_code Γ X Y M M' kk a a' c c' : twf Γ ->
  tty (Y :: X :: Γ) M (codeTy kk) -> teq (Y :: X :: Γ) M M' (codeTy kk) ->
  tty Γ a X -> tty Γ a' X -> teq Γ a a' X ->
  tty Γ c (tinst Y a) -> tty Γ c' (tinst Y a') -> teq Γ c c' (tinst Y a) ->
  teq Γ (tinst2 M a c) (tinst2 M' a' c') (codeTy kk).
Proof.
  intros HG HM QM Ha Ha' Qa Hc Hc' Qc.
  pose proof (func2 Γ X Y M (codeTy kk) a a' c c' HG HM Ha Ha' Qa Hc Hc' Qc) as H1.
  unfold tinst2 in H1 at 3. rewrite codeTy_sub in H1.
  eapply E_trans; [exact H1 |].
  assert (Hs : sbs (scons c' (scons a' tV)) Γ (Y :: X :: Γ)) by (apply sbs2; auto).
  pose proof (subst_eq _ _ _ _ _ _ HG Hs QM) as H. rewrite codeTy_sub in H. exact H.
Qed.

Lemma sc_E_T0_AB k kC A B A' B' C' l r : E (caseT0 k kC A B C' l r) = E (caseT0 k kC A' B' C' l r).
Proof. reflexivity. Qed.

Lemma sc_E_cong_T0 Γ i j EA EB EC EC' El El' Er Er' : sc_ED Γ i j EA EB EC El Er ->
  teq (Ele (kT i) (sumE (kT i) EA EB) :: Γ) EC EC' (codeTy (kT j)) ->
  teq (Ele (kT i) EA :: Γ) El El' (Ele (kT j) (tsubst sinl EC)) ->
  teq (Ele (kT i) EB :: Γ) Er Er' (Ele (kT j) (tsubst sinr EC)) ->
  teq (Ele (kT i) (sumE (kT i) EA EB) :: Γ)
    (tCase (Ele (kT j) (tren (upr S) EC)) (tren (upr S) El) (tren (upr S) Er) (tV 0))
    (tCase (Ele (kT j) (tren (upr S) EC')) (tren (upr S) El') (tren (upr S) Er') (tV 0)) (Ele (kT j) EC).
Proof.
  intros D QC Ql Qr. pose proof D as (HG & HA & HB & _).
  assert (GZ : twf (Ele (kT i) (sumE (kT i) EA EB) :: Γ)) by (apply twf_extE; [exact HG | apply (sc_sumE_ty _ i); auto]).
  pose proof (sc_ED_ren _ _ S _ _ _ _ _ _ _ D GZ (rok_wk _ _)) as D1.
  pose proof D1 as (_ & HA1 & HB1 & _).
  rewrite <- (sc_up_wk EC) at 2. change (tsubst (scons (tV 0) tV) (tren (upr S) EC)) with (tinst (tren (upr S) EC) (tV 0)).
  apply (sc_case_E_cong _ i j _ _ _ _ _ D1).
  - eapply eq_ren'; [apply twf_extE; [exact GZ | apply (sc_sumE_ty _ i); auto] | apply rok_up'; [| apply rok_wk] | exact QC | apply codeTy_ren].
    rewrite Ele_ren, sumE_ren. reflexivity.
  - eapply eq_ren'; [apply (twf_extE _ (kT i)); [exact GZ | exact HA1] | apply rok_up'; [| apply rok_wk] | exact Ql |].
    + rewrite Ele_ren. reflexivity.
    + rewrite Ele_ren, sc_sinl_ren. reflexivity.
  - eapply eq_ren'; [apply (twf_extE _ (kT i)); [exact GZ | exact HB1] | apply rok_up'; [| apply rok_wk] | exact Qr |].
    + rewrite Ele_ren. reflexivity.
    + rewrite Ele_ren, sc_sinr_ren. reflexivity.
  - apply E_refl. eapply T_var'; [exact GZ | cbn [tnth option_map]; unfold twk; rewrite Ele_ren, sumE_ren; reflexivity].
Qed.

Section RelCong.
  Context (G : ctx) (A B A' B' C' C'' l l' r r' s s' : tm) (i : nat) (kC : kind) (q : nat) (Hq : q <= 1)
    (HW : Pwfq q G) (VA : Vty q G A (kT i)) (VB : Vty q G B (kT i))
    (VA' : Vty q G A' (kT i)) (VB' : Vty q G B' (kT i))
    (QA : teq (ctxE G) (E A) (E A') (codeTy (kT i))) (QB : teq (ctxE G) (E B) (E B') (codeTy (kT i)))
    (VC : Vty q (evar (tsum (kT i) A B) (kT i) :: G) C' kC) (VC2 : Vty q (evar (tsum (kT i) A B) (kT i) :: G) C'' kC)
    (QC : teq (ctxE (evar (tsum (kT i) A B) (kT i) :: G)) (E C') (E C'') (codeTy kC))
    (Tl : Tbody q (evar A (kT i) :: G) l (subst (sinlI (kT i)) C') kC)
    (Tl' : Tbody q (evar A (kT i) :: G) l' (subst (sinlI (kT i)) C') kC)
    (Ql : teq (ctxE (evar A (kT i) :: G)) (E l) (E l') (Ele kC (E (subst (sinlI (kT i)) C'))))
    (QlC : 1 <= q -> teq (ctxC (evar A (kT i) :: G)) (C l) (C l') (Elc kC (Ec (subst (sinlI (kT i)) C')) (Ec l)))
    (Tr : Tbody q (evar B (kT i) :: G) r (subst (sinrI (kT i)) C') kC)
    (Tr' : Tbody q (evar B (kT i) :: G) r' (subst (sinrI (kT i)) C') kC)
    (Qr : teq (ctxE (evar B (kT i) :: G)) (E r) (E r') (Ele kC (E (subst (sinrI (kT i)) C'))))
    (QrC : 1 <= q -> teq (ctxC (evar B (kT i) :: G)) (C r) (C r') (Elc kC (Ec (subst (sinrI (kT i)) C')) (Ec r)))
    (Ts : Tbody q G s (tsum (kT i) A B) (kT i)) (Ts' : Tbody q G s' (tsum (kT i) A B) (kT i))
    (Qs : teq (ctxE G) (E s) (E s') (Ele (kT i) (E (tsum (kT i) A B))))
    (QsC : 1 <= q -> teq (ctxC G) (C s) (C s') (Elc (kT i) (Ec (tsum (kT i) A B)) (Ec s))).

  Local Notation k := (kT i).
  Local Notation SS := (tsum (kT i) A B).

  Lemma sc_rc_QCc : 1 <= q -> teq (sc_Gz i (Ec A) (Ec B) (ctxC G)) (Ec C') (Ec C'') (codeTy kC).
  Proof.
    intros Hq1. pose proof (Pwfq_ext _ _ _ _ HW (sc_ra_VS G A B i q HW VA VB)) as (_ & HwZ & _). specialize (HwZ Hq1).
    rewrite <- sc_ctxC_z. apply eC_eqcode; [exact HwZ | exact QC].
  Qed.

  Lemma sc_rc_Tl2 : Tbody q (evar A k :: G) l' (subst (sinlI k) C'') kC.
  Proof.
    pose proof HW as (HwE & HwC & _). pose proof (Pwfq_ext _ _ _ _ HW VA) as (HwAE & HwAC & _).
    destruct Tl' as (_ & El' & Cl' & _). destruct VA as [EA _]. destruct VB as [EB _].
    assert (Hs : sbs sinl (ctxE (evar A k :: G)) (ctxE (evar SS k :: G)))
      by (cbn [ctxE E]; apply (sc_sbs_sinl (ctxE G) i (E A) (E B)); auto).
    split; [split | split; [| split]].
    - rewrite sc_E_sinl. rewrite <- (codeTy_sub sinl). eapply subst_ty; [exact HwAE | exact Hs | exact (proj1 VC2)].
    - intros; lia.
    - rewrite sc_E_sinl in El' |- *. eapply T_conv; [exact El' | apply eq_Ele; [exact HwAE |]].
      rewrite <- (codeTy_sub sinl). eapply subst_eq; [exact HwAE | exact Hs | exact QC].
    - intros Hq1. specialize (Cl' Hq1). specialize (HwAC Hq1). specialize (HwC Hq1).
      eapply T_conv; [exact Cl' | apply eq_Elc; [exact HwAC | | apply E_refl, (eC_ty (evar A k :: G)); [exact HwAC | exact El']]].
      rewrite !(sc_Ec_sinl i). rewrite <- (codeTy_sub (ups sinl)). cbn [ctxC].
      apply (sc_upsinl_eq (ctxC G) i (Ec A) (Ec B)); [exact HwC | apply (eC_code G A k); auto | apply (eC_code G B k); auto | exact (sc_rc_QCc Hq1)].
    - intros; lia.
  Qed.

  Lemma sc_rc_Tr2 : Tbody q (evar B k :: G) r' (subst (sinrI k) C'') kC.
  Proof.
    pose proof HW as (HwE & HwC & _). pose proof (Pwfq_ext _ _ _ _ HW VB) as (HwAE & HwAC & _).
    destruct Tr' as (_ & El' & Cl' & _). destruct VA as [EA _]. destruct VB as [EB _].
    assert (Hs : sbs sinr (ctxE (evar B k :: G)) (ctxE (evar SS k :: G)))
      by (cbn [ctxE E]; apply (sc_sbs_sinr (ctxE G) i (E A) (E B)); auto).
    split; [split | split; [| split]].
    - rewrite sc_E_sinr. rewrite <- (codeTy_sub sinr). eapply subst_ty; [exact HwAE | exact Hs | exact (proj1 VC2)].
    - intros; lia.
    - rewrite sc_E_sinr in El' |- *. eapply T_conv; [exact El' | apply eq_Ele; [exact HwAE |]].
      rewrite <- (codeTy_sub sinr). eapply subst_eq; [exact HwAE | exact Hs | exact QC].
    - intros Hq1. specialize (Cl' Hq1). specialize (HwAC Hq1). specialize (HwC Hq1).
      eapply T_conv; [exact Cl' | apply eq_Elc; [exact HwAC | | apply E_refl, (eC_ty (evar B k :: G)); [exact HwAC | exact El']]].
      rewrite !(sc_Ec_sinr i). rewrite <- (codeTy_sub (ups sinr)). cbn [ctxC].
      apply (sc_upsinr_eq (ctxC G) i (Ec A) (Ec B)); [exact HwC | apply (eC_code G A k); auto | apply (eC_code G B k); auto | exact (sc_rc_QCc Hq1)].
    - intros; lia.
  Qed.

  Lemma sc_rc_E : tty (ctxE G) (E (tcase k kC A' B' C'' l' r' s')) (Ele kC (E (inst1 C' s))) /\
    teq (ctxE G) (E (tcase k kC A B C' l r s)) (E (tcase k kC A' B' C'' l' r' s')) (Ele kC (E (inst1 C' s))).
  Proof.
    pose proof HW as (HwE & _). destruct Ts as (_ & Es & _). destruct Ts' as (_ & Es' & _).
    destruct (sc_kT_dec kC) as [[j EkC] | EkC].
    - pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0.
      pose proof (sc_ra_ED G A B C'' l' r' i kC q HW VA VB VC2 sc_rc_Tl2 sc_rc_Tr2 j EkC) as D2.
      pose proof D0 as (_ & HA & HB & HC & _). pose proof D2 as (_ & _ & _ & HC2 & _).
      pose proof QC as QC'. pose proof Ql as Ql'. pose proof Qr as Qr'.
      rewrite EkC in QC', Ql', Qr' |- *. rewrite sc_E_sinl in Ql'. rewrite sc_E_sinr in Qr'.
      cbn [ctxE E] in QC', Es, Es', Qs. cbn [E isT]. rewrite E_inst1.
      assert (HS : tty (ctxE G) (Ele k (sumE k (E A) (E B))) (tSort (TU i))) by (apply ty_Ele; [exact HwE | apply (sc_sumE_ty _ i); auto]).
      split.
      + eapply T_conv; [apply (sc_case_E _ i j _ _ _ _ _ D2); exact Es' | apply eq_Ele; [exact HwE |]].
        apply E_sym. eapply E_trans.
        * exact (TTyping.E_subst _ _ _ _ (codeTy (kT j)) (E s) (TU i) HS QC' Es).
        * exact (E_func _ _ _ (codeTy (kT j)) _ _ (TU i) HS HC2 Qs).
      + apply (sc_case_E_cong _ i j _ _ _ _ _ D0); assumption.
    - cbn [E]. rewrite EkC. rewrite sc_Ele_nT by exact EkC. split; [apply T_tt | apply E_refl, T_tt]; exact HwE.
  Qed.

  Lemma sc_rc_QT : 1 <= q -> teq (sc_Gz i (Ec A) (Ec B) (ctxC G)) (Ec (caseT0 k kC A B C' l r)) (Ec (caseT0 k kC A B C'' l' r')) (Ele kC (Ec C')).
  Proof.
    intros Hq1. pose proof (Pwfq_ext _ _ _ _ HW (sc_ra_VS G A B i q HW VA VB)) as (HwZE & HwZ & _). specialize (HwZ Hq1).
    rewrite <- sc_ctxC_z. apply (eC_eq (evar SS k :: G)); [exact HwZ |].
    destruct (sc_kT_dec kC) as [[j EkC] | EkC].
    - pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0.
      pose proof QC as QC'. pose proof Ql as Ql'. pose proof Qr as Qr'.
      rewrite EkC in QC', Ql', Qr' |- *. rewrite sc_E_sinl in Ql'. rewrite sc_E_sinr in Qr'. cbn [ctxE E] in QC' |- *.
      unfold caseT0. cbn [E isT]. rewrite !E_ren. exact (sc_E_cong_T0 _ i j _ _ _ _ _ _ _ _ D0 QC' Ql' Qr').
    - unfold caseT0. cbn [E]. rewrite EkC. rewrite sc_Ele_nT by exact EkC. apply E_refl, T_tt. exact HwZE.
  Qed.

  Lemma sc_rc_C : 1 <= q ->
    tty (ctxC G) (C (tcase k kC A' B' C'' l' r' s')) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A' B' C'' l' r' s'))) /\
    teq (ctxC G) (C (tcase k kC A B C' l r s)) (C (tcase k kC A' B' C'' l' r' s')) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A B C' l r s))).
  Proof.
    intros Hq1. pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
    destruct Ts as (_ & Es & Cs & _). destruct Ts' as (_ & Es' & Cs' & _). specialize (Cs Hq1). specialize (Cs' Hq1).
    pose proof (QsC Hq1) as Qcs.
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - rewrite EkP. cbn [C isP]. unfold Elc. split; [apply T_tt | apply E_refl, T_tt]; exact HwC.
    - pose proof (sc_ra_CD G A B C' l r i kC q HW VA VB VC Tl Tr Hq1) as D0.
      pose proof (sc_ra_CD G A B C'' l' r' i kC q HW VA VB VC2 sc_rc_Tl2 sc_rc_Tr2 Hq1) as D2.
      pose proof D0 as (_ & HcA & HcB & HcC & HcT & _). pose proof D2 as (_ & _ & _ & HcC2 & HcT2 & _).
      assert (HcA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; [exact HwC | exact (proj1 VA')]).
      assert (HcB' : tty (ctxC G) (Ec B') (codeTy k)) by (apply eC_code; [exact HwC | exact (proj1 VB')]).
      assert (QcA : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
      assert (QcB : teq (ctxC G) (Ec B) (Ec B') (codeTy k)) by (apply eC_eqcode; auto).
      pose proof (eC_ty G s SS k HwC Es) as Ecs. pose proof (eC_ty G s' SS k HwC Es') as Ecs'.
      pose proof (eC_eq G s s' SS k HwC Qs) as Qecs.
      rewrite su_Ec_sum in Ecs, Ecs', Qecs, Cs, Cs', Qcs.
      cbn [C]. rewrite EkP. cbn [isT].
      rewrite <- (sc_T0_inst k kC A B C' l r s), <- (sc_T0_inst k kC A' B' C'' l' r' s'), !Ec_inst1.
      replace (Ec (caseT0 k kC A' B' C'' l' r')) with (Ec (caseT0 k kC A B C'' l' r')) by reflexivity.
      split.
      + eapply T_conv; [apply (sc_case_C2 _ i kC _ _ _ _ _ _ (Ec A') (Ec B') D2 HcA' HcB' QcA QcB); [exact Ecs' | exact Cs'] |].
        apply eq_Elc; [exact HwC | |].
        * apply E_sym. unfold sc_Gz in HcC, HcC2.
          apply (sc_inst2_code _ _ _ _ _ _ _ _ _ _ HwC HcC (sc_rc_QCc Hq1) Ecs Ecs' Qecs); rewrite inst_Elc_wk; [exact Cs | exact Cs' | exact Qcs].
        * apply E_refl. replace (Ele kC (tinst2 (Ec C'') (Ec s') (C s'))) with (tinst2 (Ele kC (Ec C'')) (Ec s') (C s')) by (unfold tinst2; apply Ele_sub).
          eapply ty_subst2; [exact HwC | exact HcT2 | exact Ecs' | rewrite inst_Elc_wk; exact Cs'].
      + apply (sc_case_C_cong _ i kC _ _ _ _ _ _ (Ec A') (Ec B') D0 HcA' HcB' QcA QcB); [exact (sc_rc_QCc Hq1) | exact (sc_rc_QT Hq1) | | | exact Ecs | exact Cs | exact Qecs | exact Qcs].
        * cbn [ctxC] in QlC. eapply E_conv; [exact (QlC Hq1) | exact (sc_ra_Cl_tyeq G A B C' l r i kC q HW VA VB VC Tl Tr Hq1)].
        * cbn [ctxC] in QrC. eapply E_conv; [exact (QrC Hq1) | exact (sc_ra_Cr_tyeq G A B C' l r i kC q HW VA VB VC Tl Tr Hq1)].
  Qed.
End RelCong.

Section SglSbs.
  Context (Γ : list ttm) (i : nat) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (GCodeTy i)) (HB : tty Γ EB (GCodeTy i)).

  Lemma sc_sbs_sgl : sbs sc_sgl (Elc (kG i) (twk EA) (tV 0) :: Ele (kG i) EA :: Γ) (sc_Gzg i EA EB Γ).
  Proof.
    pose proof (twf_extC Γ (kG i) EA HG HA) as GL.
    assert (A2 : tty (Elc (kG i) (twk EA) (tV 0) :: Ele (kG i) EA :: Γ) (twk (twk EA)) (GCodeTy i)) by (apply (wk2_ty _ _ _ _ (GCodeTy i)); auto).
    assert (B2 : tty (Elc (kG i) (twk EA) (tV 0) :: Ele (kG i) EA :: Γ) (twk (twk EB)) (GCodeTy i)) by (apply (wk2_ty _ _ _ _ (GCodeTy i)); auto).
    intros [|[|n]] X E'; cbn [tnth option_map sc_Gzg] in E'.
    - injection E' as <-.
      assert (Hq : teq (Elc (kG i) (twk EA) (tV 0) :: Ele (kG i) EA :: Γ) (tSum (tFst (twk (twk EA))) (tFst (twk (twk EB))))
                     (tsubst sc_sgl (twk (Elc (kG i) (twk (sumE (kG i) EA EB)) (tV 0)))) (tSort (TU i))).
      { replace (tsubst sc_sgl (twk (Elc (kG i) (twk (sumE (kG i) EA EB)) (tV 0)))) with (tFst (sumE (kG i) (twk (twk EA)) (twk (twk EB))))
          by (unfold Elc, twk; cbn [tren tsubst]; rewrite <- !sumE_ren; f_equal; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity).
        apply E_sym, (sc_fst_sumG _ i); auto. }
      apply (T_conv _ _ (tSum (tFst (twk (twk EA))) (tFst (twk (twk EB)))) _ (TU i)); [| exact Hq].
      cbn [sc_sgl scons]. eapply T_inl; [| exact (sc_fB _ i _ B2)].
      eapply T_var'; [exact GL | cbn [tnth option_map]; unfold Elc, twk; cbn [tren]; rewrite tren_tren; reflexivity].
    - injection E' as <-. cbn. apply T_tt, GL.
    - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      replace (tsubst sc_sgl (twk (twk t))) with (twk (twk t)) by (unfold twk; rewrite !tsubst_tren, !tren_tren, tren_as_tsubst; reflexivity).
      eapply T_var; [exact GL | cbn; rewrite En; reflexivity].
  Qed.
  Lemma sc_sbs_sgr : sbs sc_sgr (Elc (kG i) (twk EB) (tV 0) :: Ele (kG i) EB :: Γ) (sc_Gzg i EA EB Γ).
  Proof.
    pose proof (twf_extC Γ (kG i) EB HG HB) as GL.
    assert (A2 : tty (Elc (kG i) (twk EB) (tV 0) :: Ele (kG i) EB :: Γ) (twk (twk EA)) (GCodeTy i)) by (apply (wk2_ty _ _ _ _ (GCodeTy i)); auto).
    assert (B2 : tty (Elc (kG i) (twk EB) (tV 0) :: Ele (kG i) EB :: Γ) (twk (twk EB)) (GCodeTy i)) by (apply (wk2_ty _ _ _ _ (GCodeTy i)); auto).
    intros [|[|n]] X E'; cbn [tnth option_map sc_Gzg] in E'.
    - injection E' as <-.
      assert (Hq : teq (Elc (kG i) (twk EB) (tV 0) :: Ele (kG i) EB :: Γ) (tSum (tFst (twk (twk EA))) (tFst (twk (twk EB))))
                     (tsubst sc_sgr (twk (Elc (kG i) (twk (sumE (kG i) EA EB)) (tV 0)))) (tSort (TU i))).
      { replace (tsubst sc_sgr (twk (Elc (kG i) (twk (sumE (kG i) EA EB)) (tV 0)))) with (tFst (sumE (kG i) (twk (twk EA)) (twk (twk EB))))
          by (unfold Elc, twk; cbn [tren tsubst]; rewrite <- !sumE_ren; f_equal; rewrite ?tsubst_tren, ?tren_tren, ?tren_as_tsubst; reflexivity).
        apply E_sym, (sc_fst_sumG _ i); auto. }
      apply (T_conv _ _ (tSum (tFst (twk (twk EA))) (tFst (twk (twk EB)))) _ (TU i)); [| exact Hq].
      cbn [sc_sgr scons]. eapply T_inr; [| exact (sc_fA _ i _ A2)].
      eapply T_var'; [exact GL | cbn [tnth option_map]; unfold Elc, twk; cbn [tren]; rewrite tren_tren; reflexivity].
    - injection E' as <-. cbn. apply T_tt, GL.
    - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      replace (tsubst sc_sgr (twk (twk t))) with (twk (twk t)) by (unfold twk; rewrite !tsubst_tren, !tren_tren, tren_as_tsubst; reflexivity).
      eapply T_var; [exact GL | cbn; rewrite En; reflexivity].
  Qed.
End SglSbs.

Definition sc_sg0 : nat -> ttm := scons tTt (fun n => tV (S n)).

Lemma sc_E_sinlG i X : E (subst (sinlI (kG i)) X) = tsubst sc_sg0 (E X).
Proof. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.
Lemma sc_E_sinrG i X : E (subst (sinrI (kG i)) X) = tsubst sc_sg0 (E X).
Proof. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sc_sbs_sg0 Γ i X Y : twf (Ele (kG i) X :: Γ) -> sbs sc_sg0 (Ele (kG i) X :: Γ) (Ele (kG i) Y :: Γ).
Proof.
  intros HG [|n] Z E'; cbn [tnth option_map] in E'.
  - injection E' as <-. cbn. apply T_tt, HG.
  - destruct (tnth Γ n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
    replace (tsubst sc_sg0 (twk t)) with (twk t) by (unfold twk; rewrite tsubst_tren, tren_as_tsubst; reflexivity).
    eapply T_var; [exact HG | cbn; rewrite En; reflexivity].
Qed.

Section GhostCong.
  Context (G : ctx) (A B A' B' C' C'' l l' r r' s s' : tm) (i : nat) (kC : kind) (q : nat) (Hq : q <= 1) (HkC : isT kC = false)
    (HW : Pwfq q G) (VA : Vty q G A (kG i)) (VB : Vty q G B (kG i))
    (VC : Vty q (evar (tsum (kG i) A B) (kG i) :: G) C' kC) (VC2 : Vty q (evar (tsum (kG i) A B) (kG i) :: G) C'' kC)
    (QC : teq (ctxE (evar (tsum (kG i) A B) (kG i) :: G)) (E C') (E C'') (codeTy kC))
    (Tl : Tbody q (evar A (kG i) :: G) l (subst (sinlI (kG i)) C') kC)
    (Tl' : Tbody q (evar A (kG i) :: G) l' (subst (sinlI (kG i)) C') kC)
    (QlC : 1 <= q -> teq (ctxC (evar A (kG i) :: G)) (C l) (C l') (Elc kC (Ec (subst (sinlI (kG i)) C')) (Ec l)))
    (Tr : Tbody q (evar B (kG i) :: G) r (subst (sinrI (kG i)) C') kC)
    (Tr' : Tbody q (evar B (kG i) :: G) r' (subst (sinrI (kG i)) C') kC)
    (QrC : 1 <= q -> teq (ctxC (evar B (kG i) :: G)) (C r) (C r') (Elc kC (Ec (subst (sinrI (kG i)) C')) (Ec r)))
    (Ts : Tbody q G s (tsum (kG i) A B) (kG i)) (Ts' : Tbody q G s' (tsum (kG i) A B) (kG i))
    (QsC : 1 <= q -> teq (ctxC G) (C s) (C s') (Elc (kG i) (Ec (tsum (kG i) A B)) (Ec s))).

  Local Notation k := (kG i).
  Local Notation SS := (tsum (kG i) A B).

  Lemma sc_rgc_QCc : 1 <= q -> teq (sc_Gzg i (Ec A) (Ec B) (ctxC G)) (Ec C') (Ec C'') (codeTy kC).
  Proof.
    intros Hq1. pose proof (Pwfq_ext _ _ _ _ HW (sc_rg_VS G A B i q HW VA VB)) as (_ & HwZ & _). specialize (HwZ Hq1).
    rewrite <- sc_ctxC_zg. apply eC_eqcode; [exact HwZ | exact QC].
  Qed.

  Lemma sc_rgc_Tl2 : Tbody q (evar A k :: G) l' (subst (sinlI k) C'') kC.
  Proof.
    pose proof HW as (HwE & HwC & _). pose proof (Pwfq_ext _ _ _ _ HW VA) as (HwAE & HwAC & _).
    destruct Tl' as (_ & El' & Cl' & _).
    split; [split | split; [| split]].
    - rewrite sc_E_sinlG. rewrite <- (codeTy_sub sc_sg0). eapply subst_ty; [exact HwAE | apply sc_sbs_sg0, HwAE | exact (proj1 VC2)].
    - intros; lia.
    - rewrite sc_Ele_nT in El' |- * by exact HkC. exact El'.
    - intros Hq1. specialize (Cl' Hq1). specialize (HwAC Hq1). specialize (HwC Hq1).
      destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP in Cl' |- *. exact Cl'.
      + destruct (sc_kG_dec kC HkC EkP) as [j EkC]. rewrite EkC in Cl' |- *.
        rewrite (sc_Ec_sinlG i) in Cl' |- *. unfold Elc in Cl' |- *.
        eapply T_conv; [exact Cl' |]. eapply (C_fst' _ _ _ (tSort (TU j)) (tV 0)); [| reflexivity].
        change (tSig (tSort (TU j)) (tV 0)) with (tsubst sc_sgl (codeTy (kG j))). cbn [ctxC] in HwAC |- *.
        eapply subst_eq; [exact HwAC | apply (sc_sbs_sgl _ i _ (Ec B)); [exact HwC | apply (eC_code G A k); [exact HwC | exact (proj1 VA)] | apply (eC_code G B k); [exact HwC | exact (proj1 VB)]] |].
        pose proof (sc_rgc_QCc Hq1) as H. rewrite EkC in H. exact H.
    - intros; lia.
  Qed.

  Lemma sc_rgc_Tr2 : Tbody q (evar B k :: G) r' (subst (sinrI k) C'') kC.
  Proof.
    pose proof HW as (HwE & HwC & _). pose proof (Pwfq_ext _ _ _ _ HW VB) as (HwAE & HwAC & _).
    destruct Tr' as (_ & El' & Cl' & _).
    split; [split | split; [| split]].
    - rewrite sc_E_sinrG. rewrite <- (codeTy_sub sc_sg0). eapply subst_ty; [exact HwAE | apply sc_sbs_sg0, HwAE | exact (proj1 VC2)].
    - intros; lia.
    - rewrite sc_Ele_nT in El' |- * by exact HkC. exact El'.
    - intros Hq1. specialize (Cl' Hq1). specialize (HwAC Hq1). specialize (HwC Hq1).
      destruct (sc_kP_dec kC) as [EkP | EkP].
      + rewrite EkP in Cl' |- *. exact Cl'.
      + destruct (sc_kG_dec kC HkC EkP) as [j EkC]. rewrite EkC in Cl' |- *.
        rewrite (sc_Ec_sinrG i) in Cl' |- *. unfold Elc in Cl' |- *.
        eapply T_conv; [exact Cl' |]. eapply (C_fst' _ _ _ (tSort (TU j)) (tV 0)); [| reflexivity].
        change (tSig (tSort (TU j)) (tV 0)) with (tsubst sc_sgr (codeTy (kG j))). cbn [ctxC] in HwAC |- *.
        eapply subst_eq; [exact HwAC | apply (sc_sbs_sgr _ i (Ec A) (Ec B)); [exact HwC | apply (eC_code G A k); [exact HwC | exact (proj1 VA)] | apply (eC_code G B k); [exact HwC | exact (proj1 VB)]] |].
        pose proof (sc_rgc_QCc Hq1) as H. rewrite EkC in H. exact H.
    - intros; lia.
  Qed.

  Lemma sc_rgc_E : tty (ctxE G) (E (tcase k kC A' B' C'' l' r' s')) (Ele kC (E (inst1 C' s))) /\
    teq (ctxE G) (E (tcase k kC A B C' l r s)) (E (tcase k kC A' B' C'' l' r' s')) (Ele kC (E (inst1 C' s))).
  Proof.
    pose proof HW as (HwE & _). cbn [E]. rewrite HkC, sc_Ele_nT by exact HkC.
    split; [apply T_tt | apply E_refl, T_tt]; exact HwE.
  Qed.

  Lemma sc_rgc_C : 1 <= q ->
    tty (ctxC G) (C (tcase k kC A' B' C'' l' r' s')) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A' B' C'' l' r' s'))) /\
    teq (ctxC G) (C (tcase k kC A B C' l r s)) (C (tcase k kC A' B' C'' l' r' s')) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A B C' l r s))).
  Proof.
    intros Hq1. pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
    destruct Ts as (_ & Es & Cs & _). destruct Ts' as (_ & Es' & Cs' & _). specialize (Cs Hq1). specialize (Cs' Hq1).
    pose proof (QsC Hq1) as Qcs.
    destruct (sc_kP_dec kC) as [EkP | EkP].
    - rewrite EkP. cbn [C isP]. unfold Elc. split; [apply T_tt | apply E_refl, T_tt]; exact HwC.
    - destruct (sc_kG_dec kC HkC EkP) as [j EkC].
      pose proof (sc_rg_CD G A B C' l r i kC q HW VA VB VC Tl Tr j EkC Hq1) as D0.
      pose proof (sc_rg_CD G A B C'' l' r' i kC q HW VA VB VC2 sc_rgc_Tl2 sc_rgc_Tr2 j EkC Hq1) as D2.
      pose proof D0 as (_ & HcA & HcB & HcC & _).
      pose proof (sc_rgc_QCc Hq1) as QCc. rewrite EkC in QCc.
      pose proof (eC_ty G s SS k HwC Es) as Ecs. unfold Ele in Ecs.
      rewrite su_Ec_sum in Cs, Cs', Qcs. unfold Elc in Cs, Cs', Qcs.
      rewrite EkC. cbn [C isP isT]. rewrite !Ec_inst1. unfold Elc.
      assert (Hcode : forall a a' c c', tty (ctxC G) a tUnit -> tty (ctxC G) a' tUnit ->
                tty (ctxC G) c (tFst (sumE k (Ec A) (Ec B))) -> tty (ctxC G) c' (tFst (sumE k (Ec A) (Ec B))) ->
                teq (ctxC G) c c' (tFst (sumE k (Ec A) (Ec B))) -> forall M M', tty (sc_Gzg i (Ec A) (Ec B) (ctxC G)) M (codeTy (kG j)) ->
                teq (sc_Gzg i (Ec A) (Ec B) (ctxC G)) M M' (codeTy (kG j)) ->
                teq (ctxC G) (tFst (tinst2 M a c)) (tFst (tinst2 M' a' c')) (tSort (TU j))).
      { intros a a' c c' Ha Ha' Hc Hc' Qc M M' HM QM. eapply (C_fst' _ _ _ (tSort (TU j)) (tV 0)); [| reflexivity].
        unfold sc_Gzg in HM, QM.
        apply (sc_inst2_code _ _ _ _ _ _ _ _ _ _ HwC HM QM); [exact Ha | exact Ha' | apply unit_eq; auto | rewrite inst_Elc_wk; exact Hc | rewrite inst_Elc_wk; exact Hc' | rewrite inst_Elc_wk; exact Qc]. }
      idtac.
      split.
      + eapply T_conv; [apply (sc_case_Cg _ i j _ _ _ _ _ D2); exact Cs' |]. unfold Elc.
        apply E_sym. apply Hcode; [exact Ecs | apply T_tt, HwC | exact Cs | exact Cs' | exact Qcs | exact HcC | exact QCc].
      + eapply E_conv; [apply (sc_case_Cg_cong _ i j _ _ _ _ _ D0); [exact QCc | | | exact Qcs] |].
        * cbn [ctxC] in QlC. eapply E_conv; [exact (QlC Hq1) |]. rewrite EkC, (sc_Ec_sinlG i). unfold Elc.
          apply E_refl. eapply T_fst'; [| reflexivity].
          pose proof D0 as (_ & _ & _ & _ & Hl & _). unfold Elc in Hl. pose proof Tl as ([ECl _] & _).
          pose proof (Pwfq_ext _ _ _ _ HW VA) as (_ & HwAC & _). specialize (HwAC Hq1).
          pose proof (eC_code (evar A k :: G) _ _ HwAC ECl) as H. rewrite EkC, (sc_Ec_sinlG i) in H. exact H.
        * cbn [ctxC] in QrC. eapply E_conv; [exact (QrC Hq1) |]. rewrite EkC, (sc_Ec_sinrG i). unfold Elc.
          apply E_refl. eapply T_fst'; [| reflexivity].
          pose proof Tr as ([ECr _] & _).
          pose proof (Pwfq_ext _ _ _ _ HW VB) as (_ & HwBC & _). specialize (HwBC Hq1).
          pose proof (eC_code (evar B k :: G) _ _ HwBC ECr) as H. rewrite EkC, (sc_Ec_sinrG i) in H. exact H.
        * unfold Elc. apply Hcode; [apply T_tt, HwC | exact Ecs | exact Cs | exact Cs | apply E_refl, Cs | exact HcC | apply E_refl, HcC].
  Qed.
End GhostCong.

(** The erased and contracted typings of [case] from bodies at a fixed phase. *)
Lemma sc_case_EC G A B C' l r s k kC q : sumsort k -> elimok k kC -> Pwfq q G -> Vty q G A k -> Vty q G B k ->
  Vty q (evar (tsum k A B) k :: G) C' kC ->
  Tbody q (evar A k :: G) l (subst (sinlI k) C') kC -> Tbody q (evar B k :: G) r (subst (sinrI k) C') kC ->
  Tbody q G s (tsum k A B) k ->
  tty (ctxE G) (E (tcase k kC A B C' l r s)) (Ele kC (E (inst1 C' s))) /\
  (1 <= q -> tty (ctxC G) (C (tcase k kC A B C' l r s)) (Elc kC (Ec (inst1 C' s)) (Ec (tcase k kC A B C' l r s)))).
Proof.
  intros Hk Hel HW VA VB VC Tl Tr Ts. pose proof Ts as (VS & Es & Cs & _). pose proof HW as (HwE & _).
  destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
  - split.
    + destruct (sc_kT_dec kC) as [[j EkC] | EkC].
      * pose proof (sc_ra_ED G A B C' l r i kC q HW VA VB VC Tl Tr j EkC) as D0. rewrite EkC in *.
        cbn [E isT]. rewrite E_inst1. apply (sc_case_E _ i j _ _ _ _ _ D0). exact Es.
      * cbn [E]. rewrite EkC, sc_Ele_nT by exact EkC. apply T_tt, HwE.
    + intros Hq1. exact (sc_ra_C G A B C' l r i kC q HW VA VB VC Tl Tr s Ts Hq1).
  - pose proof (sc_elim_G i kC Hel) as HkC. split.
    + cbn [E]. rewrite HkC, sc_Ele_nT by exact HkC. apply T_tt, HwE.
    + intros Hq1. exact (sc_rg_C G A B C' l r i kC q HkC HW VA VB VC Tl Tr s Ts Hq1).
Qed.

Lemma sr_cong_case G A A' B B' C' C'' l l' r r' s s' k kC : sumsort k -> elimok k kC -> Ptyeq G A A' k -> Ptyeq G B B' k ->
  Ptyeq (evar (tsum k A B) k :: G) C' C'' kC ->
  Ptmeq (evar A k :: G) l l' (subst (sinlI k) C') kC -> Ptmeq (evar B k :: G) r r' (subst (sinrI k) C') kC ->
  Ptmeq G s s' (tsum k A B) k ->
  Ptmeq G (tcase k kC A B C' l r s) (tcase k kC A' B' C'' l' r' s') (inst1 C' s) kC.
Proof.
  intros Hk Hel IHA IHB IHC IHl IHr IHs q Hq HW.
  (* the phase-[q] validity of the type *)
  destruct (IHA q Hq HW) as (VAq & _). destruct (IHB q Hq HW) as (VBq & _).
  destruct (IHs q Hq HW) as (VSq & (Esq & _) & Csq).
  destruct (IHC q Hq (Pwfq_ext _ _ _ _ HW VSq)) as (VCq & _).
  assert (VT : Vty q G (inst1 C' s) kC) by (eapply Vty_inst1; [exact HW | exact VSq | exact VCq | exact Esq | intros h; exact (proj1 (Csq h))]).
  (* everything else at phase [min q 1] *)
  set (q1 := Nat.min q 1).
  assert (Hq1 : q1 <= 1) by (unfold q1; lia). assert (Hq1' : q1 <= ph G) by (unfold q1; lia).
  assert (HW1 : Pwfq q1 G) by (eapply Pwfq_mono; [| exact HW]; unfold q1; lia).
  assert (Hqq : 1 <= q1 <-> 1 <= q) by (unfold q1; lia).
  destruct (IHA q1 Hq1' HW1) as (VA & VA' & QA & _). destruct (IHB q1 Hq1' HW1) as (VB & VB' & QB & _).
  destruct (IHs q1 Hq1' HW1) as (VS & (Es & Es' & Qs) & Cs).
  assert (Ts : Tbody q1 G s (tsum k A B) k) by (split; [exact VS | split; [exact Es | split; [intros h; exact (proj1 (Cs h)) | intros; lia]]]).
  assert (Ts' : Tbody q1 G s' (tsum k A B) k) by (split; [exact VS | split; [exact Es' | split; [intros h; exact (proj1 (proj2 (Cs h))) | intros; lia]]]).
  assert (QsC : 1 <= q1 -> teq (ctxC G) (C s) (C s') (Elc k (Ec (tsum k A B)) (Ec s))) by (intros h; exact (proj2 (proj2 (Cs h)))).
  destruct (IHC q1 Hq1' (Pwfq_ext _ _ _ _ HW1 VS)) as (VC & VC2 & QC & _).
  destruct (IHl q1 Hq1' (Pwfq_ext _ _ _ _ HW1 VA)) as (Vl & (El & El' & Ql) & Cl).
  destruct (IHr q1 Hq1' (Pwfq_ext _ _ _ _ HW1 VB)) as (Vr & (Er & Er' & Qr) & Cr).
  assert (Tl : Tbody q1 (evar A k :: G) l (subst (sinlI k) C') kC) by (split; [exact Vl | split; [exact El | split; [intros h; exact (proj1 (Cl h)) | intros; lia]]]).
  assert (Tl' : Tbody q1 (evar A k :: G) l' (subst (sinlI k) C') kC) by (split; [exact Vl | split; [exact El' | split; [intros h; exact (proj1 (proj2 (Cl h))) | intros; lia]]]).
  assert (QlC : 1 <= q1 -> teq (ctxC (evar A k :: G)) (C l) (C l') (Elc kC (Ec (subst (sinlI k) C')) (Ec l))) by (intros h; exact (proj2 (proj2 (Cl h)))).
  assert (Tr : Tbody q1 (evar B k :: G) r (subst (sinrI k) C') kC) by (split; [exact Vr | split; [exact Er | split; [intros h; exact (proj1 (Cr h)) | intros; lia]]]).
  assert (Tr' : Tbody q1 (evar B k :: G) r' (subst (sinrI k) C') kC) by (split; [exact Vr | split; [exact Er' | split; [intros h; exact (proj1 (proj2 (Cr h))) | intros; lia]]]).
  assert (QrC : 1 <= q1 -> teq (ctxC (evar B k :: G)) (C r) (C r') (Elc kC (Ec (subst (sinrI k) C')) (Ec r))) by (intros h; exact (proj2 (proj2 (Cr h)))).
  clear Cs Cl Cr Csq Esq VCq.
  destruct (sc_case_EC G A B C' l r s k kC q1 Hk Hel HW1 VA VB VC Tl Tr Ts) as [EL CL].
  split; [exact VT |].
  destruct k as [i|i|]; [| | destruct Hk].  (* DROPG-MANUAL *)
  - destruct (sc_rc_E G A B A' B' C' C'' l l' r r' s s' i kC q1) as [ER EQ]; try eassumption.
    split; [split; [exact EL | split; [exact ER | exact EQ]] |].
    intros h. assert (h1 : 1 <= q1) by (apply Hqq; exact h).
    destruct (sc_rc_C G A B A' B' C' C'' l l' r r' s s' i kC q1) as [CR CQ]; try eassumption.
    split; [exact (CL h1) | split; [exact CR | exact CQ]].
  - pose proof (sc_elim_G i kC Hel) as HkC.
    destruct (sc_rgc_E G A B A' B' C' C'' l l' r r' s s' i kC q1) as [ER EQ]; try eassumption.
    split; [split; [exact EL | split; [exact ER | exact EQ]] |].
    intros h. assert (h1 : 1 <= q1) by (apply Hqq; exact h).
    destruct (sc_rgc_C G A B A' B' C' C'' l l' r r' s s' i kC q1) as [CR CQ]; try eassumption.
    split; [exact (CL h1) | split; [exact CR | exact CQ]].
Qed.

(* degho-done *)
