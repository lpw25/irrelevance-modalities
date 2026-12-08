(** * Soundness of the relevant unit. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

(** The code of the relevant unit is the error code [errT 0]: carriers [𝟏]. *)
Section ErrT.
  Context (G : list ttm) (HG : twf G).
  Lemma errT_parts : twf (tUnit :: G) /\ tty G (tLam tUnit) (tPi tUnit (tSort (TU 0))) /\ tty G (tLam tTt) (tPi tUnit (tApp (twk (tLam tUnit)) (tV 0))).
  Proof.
    assert (HG1 : twf (tUnit :: G)) by (apply (twf_cons _ _ (TU 0)); [exact HG | apply T_unit, HG]).
    split; [exact HG1 | split].
    - eapply T_lam; [apply (T_unitU _ 0), HG | apply T_unitU, HG1].
    - apply (ty_code_c0 _ _ _ _ (TU 0) (TU 0)); [exact HG | apply T_unit, HG | apply T_unit, HG1 | apply T_tt, HG1].
  Qed.

  Lemma eq_Ele_errT : teq G (Ele (kT 0) (errT 0)) tUnit (tSort (TU 0)).
  Proof.
    destruct errT_parts as (HG1 & HC & Hc). unfold Ele, errT.
    apply (eq_cE_mkT G 0); [exact HG | apply T_unitU, HG | apply T_tt, HG | exact HC | exact Hc].
  Qed.

  Lemma eq_Elc_errT x : tty G x tUnit -> teq G (Elc (kT 0) (errT 0) x) tUnit (tSort (TU 0)).
  Proof.
    intros Hx. destruct errT_parts as (HG1 & HC & Hc). unfold Elc, errT.
    eapply E_trans; [eapply C_app'; [apply (eq_cC_mkT G 0); [exact HG | apply T_unitU, HG | apply T_tt, HG | exact HC | exact Hc] |
                                     apply E_refl, Hx | reflexivity] |].
    change (tSort (TU 0)) with (tinst (tSort (TU 0)) x). change tUnit with (tinst tUnit x) at 2.
    eapply (E_beta _ _ _ _ _ (TU 0)); [apply T_unitU, HG | apply T_unitU, HG1 | exact Hx].
  Qed.
End ErrT.

Lemma Vty_unitT q G : Pwfq q G -> Vty q G tunitT (kT 0).
Proof.
  intros HW. pose proof HW as (HwE & HwC & _). split; [cbn [E]; apply ty_errT, HwE |].
  intros Hq2. cbn [C]. change (tLam (tLam tTop)) with (truePred (kT 0)).
  apply ty_truePred; [apply HwC; lia | unfold Ec; cbn [E tren]; apply ty_errT, HwC; lia].
Qed.

Lemma sr_unitTform G : Pwf G -> Ptyp G tunitT (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros _ q Hq HW. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | cbn [E]; apply ty_errT, HwE | | reflexivity].
  intros Hq1. cbn [C]. change (tLam (tLam tTop)) with (truePred (kT 0)).
  apply ty_truePred; [apply HwC, Hq1 | unfold Ec; cbn [E tren]; apply ty_errT, HwC, Hq1].
Qed.

Lemma starT_body q G : Pwfq q G -> Tbody q G tstarT tunitT (kT 0).
Proof.
  intros HW. pose proof HW as (HwE & HwC & HwV & _).
  split; [apply Vty_unitT, HW | split; [| split]].
  - cbn [E]. eapply T_conv; [apply T_tt, HwE | apply E_sym, eq_Ele_errT, HwE].
  - intros Hq1. specialize (HwC Hq1). cbn [C]. unfold Ec; cbn [E tren].
    eapply T_conv; [apply T_tt, HwC | apply E_sym, eq_Elc_errT; [exact HwC | apply T_tt, HwC]].
  - intros Hq2. specialize (HwV Hq2). cbn [V]. unfold Cv, Ev; cbn [C E tren].
    change (tLam (tLam tTop)) with (truePred (kT 0)).
    eapply T_conv; [apply T_ttS, HwV | apply E_sym, (eq_Elv_true _ (kT 0) (errT 0)); [exact HwV | apply ty_errT, HwV | |]].
    + eapply T_conv; [apply T_tt, HwV | apply E_sym, eq_Ele_errT, HwV].
    + eapply T_conv; [apply T_tt, HwV | apply E_sym, eq_Elc_errT; [exact HwV | apply T_tt, HwV]].
Qed.

Lemma sr_starT G : Pwf G -> Ptyp G tstarT tunitT (kT 0).
Proof. intros _ q Hq HW. apply starT_body, HW. Qed.

Lemma sr_unitT_eta G a : Ptyp G a tunitT (kT 0) -> Ptmeq G a tstarT tunitT (kT 0).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VU & Ea & Ca & _). destruct (starT_body q G HW) as (_ & Es & Cs & _).
  pose proof HW as (HwE & HwC & _). cbn [E] in Ea, Es.
  split; [exact VU | split; [split; [exact Ea | split; [exact Es |]] |]].
  - eapply E_conv; [apply E_unit_eta; eapply T_conv; [exact Ea | apply eq_Ele_errT, HwE] | apply E_sym, eq_Ele_errT, HwE].
  - intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cs Hq1).
    unfold Ec in Ca, Cs |- *; cbn [E tren] in Ca, Cs |- *.
    assert (Hx : tty (ctxC G) (tren ece (E a)) tUnit).
    { eapply T_conv; [apply (eC_ty G a tunitT (kT 0) HwC Ea) | apply eq_Ele_errT, HwC]. }
    split; [exact Ca | split; [exact Cs |]].
    eapply E_conv; [apply E_unit_eta; eapply T_conv; [exact Ca | apply eq_Elc_errT; auto] | apply E_sym, eq_Elc_errT; auto].
Qed.

(* degho-done *)
