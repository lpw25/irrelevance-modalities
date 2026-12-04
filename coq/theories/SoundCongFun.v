(** * Soundness of the congruence rules for λ, Λ and ∀-instantiation. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundCongMisc.

(** ** λ *)

Lemma lam_E_eq G A b b' B kA kB : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (evar A kA :: G)) (E B) (codeTy kB) ->
  teq (ctxE (evar A kA :: G)) (E b) (E b') (Ele kB (E B)) ->
  teq (ctxE G) (E (tlam kB A b)) (E (tlam kB A b')) (Ele (kpi kA kB) (E (tpi kA kB A B))).
Proof.
  intros HwE EA EB Hbb. cbn [ctxE] in *. destruct kB as [j|j|]; cbn [E isT kpi].
  - eapply E_conv; [eapply C_lam; [apply ty_Ele; [exact HwE | exact EA] | exact Hbb] | apply E_sym, eq_Ele_piT; [exact HwE | exact EA | exact EB]].
  - unfold Ele. apply E_refl, T_tt; auto.
  - unfold Ele. apply E_refl, T_tt; auto.
Qed.

Lemma lam_C_eq G A b b' B kA kB q : 1 <= q -> Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  tty (ctxE (evar A kA :: G)) (E b) (Ele kB (E B)) ->
  teq (ctxC (evar A kA :: G)) (C b) (C b') (Elc kB (Ec B) (Ec b)) ->
  teq (ctxC G) (C (tlam kB A b)) (C (tlam kB A b')) (Elc (kpi kA kB) (Ec (tpi kA kB A B)) (Ec (tlam kB A b))).
Proof.
  intros Hq1 HW [EA CA] [EB _] Hb1 Hb2. pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as HW1.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & Hok).
  destruct HW1 as (HwE1 & HwC1 & _). cbn [ctxE ctxC] in *.
  specialize (HwC1 Hq1). specialize (HwC Hq1).
  pose proof (proj1 (twf_inv _ _ HwC1)) as HG1.
  assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (EB' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB)) by (apply ty_EB_C; auto).
  rewrite Ec_pi. destruct kB as [j|j|]; cbn [C isP].
  - rewrite Ec_lam_T.
    assert (Hx : tty (ctxC G) (tLam (tren (upr ece) (E b))) (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))).
    { eapply T_lam; [apply ty_Ele; auto | apply ty_Eb_C; auto]. }
    eapply E_conv; [| apply E_sym, eq_Elc_piT; auto].
    cbn in Hb2. rewrite (Ec_rgc B) in Hb2.
    set (Eb' := tren (upr ece) (E b)) in *. set (EB'' := tren (upr ece) (E B)) in *.
    assert (HAs : tty (ctxC G) (Ele kA (Ec A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
    assert (HA1 : tty (Ele kA (Ec A) :: ctxC G) (twk (Ec A)) (codeTy kA)) by (eapply ty_wkcode; eauto).
    assert (HAc : tty (Ele kA (Ec A) :: ctxC G) (Elc kA (twk (Ec A)) (tV 0)) (tSort (TU (lvl kA))))
      by (apply ty_Elc; [auto | exact HA1 | apply ty_v0E; auto]).
    assert (Hbeta : teq (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G)
                      (tApp (twk (twk (tLam Eb'))) (tV 1)) (Ec b) (Ele (kT j) (tren rgc EB''))).
    { replace (twk (twk (tLam Eb'))) with (tren (fun n => S (S n)) (tLam Eb')) by (unfold twk; rewrite tren_tren; reflexivity).
      replace (Ec b) with (tinst (tren (upr (fun n => S (S n))) Eb') (tV 1))
        by (subst Eb'; unfold Ec; unfold ece; sn).
      replace (Ele (kT j) (tren rgc EB'')) with (tinst (tren (upr (fun n => S (S n))) (Ele (kT j) EB'')) (tV 1))
        by (unfold rgc; sn).
      apply (eq_beta_ren (fun n => S (S n)) (ctxC G) _ (Ele kA (Ec A)) Eb' (Ele (kT j) EB'') 1 (TU (lvl kA)));
        [auto | | exact HAs | apply ty_Eb_C; auto |].
      - eapply (rok_comp S S); apply rok_wk.
      - eapply T_var'; [auto | cbn; rn]. }
    eapply E_conv; [eapply C_lam; [exact HAs |]; eapply C_lam; [exact HAc | exact Hb2] |].
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (max (lvl kA) j))); [exact HAs | apply E_refl, HAs |].
    eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU j)); [exact HAc | apply E_refl, HAc |] | cbn; lia].
    apply eq_Elc; [auto | apply E_refl; unfold EB''; rewrite <- Ec_rgc; apply (eC_code (evar A kA :: G)); [exact HwC1 | exact EB] | apply E_sym, Hbeta].
  - cbn [kpi]. eapply E_conv; [| apply E_sym, eq_Elc_piG; auto]. unfold G0.
    eapply C_lam; [apply ty_Ele; auto |]. eapply C_lam; [apply ty_Elc; [auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto] |].
    cbn in Hb2. rewrite (Ec_rgc B) in Hb2. unfold Elc in Hb2 |- *. exact Hb2.
  - cbn [kpi]. unfold Elc. apply E_refl, T_tt; auto.
Qed.

Lemma sr_cong_lam G A A' b b' B kA kB : Ptyeq G A A' kA -> Ptmeq (evar A kA :: G) b b' B kB ->
  Ptmeq G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Proof.
  intros IHA IHb.
  destruct (lowT [evar A kA] G b b' B kB IHb) as [Lb Lb'].
  pose proof (lowI [] G A kA (tyeq_isty1 _ _ _ _ IHA)) as LA.
  pose proof (s_lam (erestr Pc :: G) A b B kA kB LA Lb) as HL.
  pose proof (s_lam (erestr Pc :: G) A b' B kA kB LA Lb') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHA q Hq HW) as (VA & _).
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as (VB & _). apply pi_typed; auto.
  - intros q Hq HW. destruct (IHA q Hq HW) as ([EA _] & _).
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW (proj1 (IHA q Hq HW)))) as ([EB _] & (_ & _ & Ebb) & _).
    exact (lam_E_eq G A b b' B kA kB (proj1 HW) EA EB Ebb).
  - intros q Hq HW Hq1. destruct (IHA q Hq HW) as (VA & _).
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as (VB & (Eb & _ & _) & Cs).
    exact (lam_C_eq G A b b' B kA kB q Hq1 HW VA VB Eb (proj2 (proj2 (Cs Hq1)))).
Qed.

(** ** Λ *)

(** The error substitution for a ghost variable, with two convertible codes. *)
Lemma sbs_errsub Γ i EcA EcA' : twf Γ -> tty Γ EcA (GCodeTy i) -> tty Γ EcA' (GCodeTy i) ->
  teq Γ EcA' EcA (GCodeTy i) -> sbs (errsub EcA') (tUnit :: Γ) (tFst (twk EcA) :: tUnit :: Γ).
Proof.
  intros HG HA HA' HAA. pose proof (fe_G1 _ HG) as HG1.
  intros [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold errsub.
    apply (T_conv _ _ (tFst (twk EcA')) _ (TU i)).
    + eapply T_snd'; [eapply T_wk'; [exact HA' | apply T_unit, HG | reflexivity] |]. sn.
    + match goal with |- teq _ _ ?T _ => replace T with (tFst (twk EcA)) by sn end.
      eapply C_fst'; [eapply E_wk'; [exact HAA | apply T_unit, HG | reflexivity] | reflexivity].
  - injection E' as <-. cbn. eapply T_var'; [exact HG1 | reflexivity].
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold errsub. cbn. eapply T_var'; [exact HG1 | cbn; rewrite Hn; cbn; sn].
Qed.

Lemma seqs_errsub Γ i EcA EcA' : twf Γ -> tty Γ EcA (GCodeTy i) -> teq Γ EcA EcA' (GCodeTy i) ->
  seqs (errsub EcA) (errsub EcA') (tUnit :: Γ) (tFst (twk EcA) :: tUnit :: Γ).
Proof.
  intros HG HA HAA [|n] B E'.
  - cbn in E'. injection E' as <-. change (errsub EcA 0) with (tSnd (twk EcA)). change (errsub EcA' 0) with (tSnd (twk EcA')).
    eapply C_snd'; [eapply E_wk'; [exact HAA | apply T_unit, HG | reflexivity] |]. unfold errsub. sn.
  - apply E_refl. change (errsub EcA' (S n)) with (errsub EcA (S n)).
    apply (sbs_errsub Γ i EcA EcA HG HA HA (E_refl _ _ _ HA)). exact E'.
Qed.

Lemma errsub_Elc X k B b : tsubst (errsub X) (Elc k (Ec B) (Ec b)) = Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b)).
Proof. rewrite Elc_sub, !Ec_rgc, !errsub_rgc. reflexivity. Qed.

(** Decoding the contracted type of a Λ. *)
Lemma Lam_C_conv G A b B i k : twf (ctxC G) -> tty (ctxE (evar A (kG i) :: G)) (E B) (codeTy k) ->
  tty (ctxE (evar A (kG i) :: G)) (E b) (Ele k (E B)) -> isP k = false ->
  (forall x, tty (ctxC G) x (tPi tUnit (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b)))) ->
     tty (ctxC G) x (Elc (kpi (kG i) k) (Ec (tfall i k A B)) (Ec (Syntax.tLam k A b)))) /\
  (forall x y, teq (ctxC G) x y (tPi tUnit (Elc k (tren (upr ece) (E B)) (tren (upr ece) (E b)))) ->
     teq (ctxC G) x y (Elc (kpi (kG i) k) (Ec (tfall i k A B)) (Ec (Syntax.tLam k A b)))).
Proof.
  intros HwC EB Hb1 HkP. pose proof (fe_G1 _ HwC) as HG1.
  assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k)) by exact (ty_EB_C G A (kG i) B k HG1 EB).
  assert (Hb' : tty (tUnit :: ctxC G) (tren (upr ece) (E b)) (Ele k (tren (upr ece) (E B))))
    by exact (ty_Eb_C G A (kG i) b B k HG1 Hb1).
  rewrite Ec_fall. destruct k as [j|j|]; [| | discriminate].
  - change (Ec (Syntax.tLam (kT j) A b)) with (tLam (tren (upr ece) (E b))).
    assert (Hx : tty (ctxC G) (tLam (tren (upr ece) (E b))) (E0f (kT j) (tren (upr ece) (E B)))).
    { eapply T_lam; [apply T_unit; exact HwC | exact Hb']. }
    assert (H1 : teq (ctxC G) (tPi tUnit (Elc (kT j) (tren (upr ece) (E B)) (tren (upr ece) (E b))))
                   (tPi tUnit (Elc (kT j) (tren (upr ece) (E B)) (tApp (twk (tLam (tren (upr ece) (E b)))) (tV 0))))
                   (tSort (pimax (TU 0) (TU j)))).
    { apply C_pi; [apply T_unit; exact HwC | apply E_refl, T_unit; exact HwC |].
      apply eq_Elc; [exact HG1 | apply E_refl, EB' | apply E_sym].
      eapply eq_beta_wk; [exact HwC | apply T_unit; exact HwC | exact Hb']. }
    pose proof (E_sym _ _ _ _ (eq_Elc_fallT (ctxC G) i _ HwC j _ EB' Hx)) as H2.
    split; [intros x Hx'; eapply T_conv; [eapply T_conv; [exact Hx' | exact H1] | exact H2]
           | intros x y Hxy; eapply E_conv; [eapply E_conv; [exact Hxy | exact H1] | exact H2]].
  - pose proof (E_sym _ _ _ _ (eq_Elc_fallG (ctxC G) i _ HwC j (Ec (Syntax.tLam (kG j) A b)) EB')) as H2.
    split; [intros x Hx'; eapply T_conv; [exact Hx' | exact H2] | intros x y Hxy; eapply E_conv; [exact Hxy | exact H2]].
Qed.

Lemma Ptyp_low G t T k : (forall q, q <= ph G -> Pwfq q G -> Vty q G T k) ->
  (forall q, q <= ph G -> Pwfq q G -> tty (ctxE G) (E t) (Ele k (E T))) ->
  (forall q, q <= ph G -> Pwfq q G -> 1 <= q -> tty (ctxC G) (C t) (Elc k (Ec T) (Ec t))) ->
  Ptyp (erestr Pc :: G) t T k.
Proof.
  intros HV HE HC q Hq HW. cbn [ph] in Hq. apply Pwfq_restr in HW.
  assert (Hq' : q <= ph G) by lia.
  split; [exact (HV q Hq' HW) | split; [exact (HE q Hq' HW) | split; [exact (HC q Hq' HW) | intros; lia]]].
Qed.

Lemma sr_cong_Lam G A A' b b' B i k : Ptyeq G A A' (kG i) -> Ptmeq (evar A (kG i) :: G) b b' B k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b) (ren (upr S) b) (Syntax.wk B) k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b') (ren (upr S) b') (Syntax.wk B) k ->
  Ptmeq G (Syntax.tLam k A b) (Syntax.tLam k A' b') (tfall i k A B) (kpi (kG i) k).
Proof.
  intros IHA IHb IHi IHi'.
  destruct (lowT [evar A (kG i)] G b b' B k IHb) as [Lb Lb'].
  pose proof (lowI [] G A (kG i) (tyeq_isty1 _ _ _ _ IHA)) as LA.
  pose proof (lowE [erestr Pc; evar (Syntax.wk A) (kG i); evar A (kG i)] G _ _ _ _ IHi) as Li.
  pose proof (lowE [erestr Pc; evar (Syntax.wk A) (kG i); evar A (kG i)] G _ _ _ _ IHi') as Li'.
  pose proof (s_Lam (erestr Pc :: G) A b B i k LA Lb Li) as HL.
  pose proof (s_Lam (erestr Pc :: G) A b' B i k LA Lb' Li') as HR0.
  assert (HV : forall q, q <= ph G -> Pwfq q G -> Vty q G (tfall i k A B) (kpi (kG i) k)).
  { intros q Hq HW. destruct (IHA q Hq HW) as (VA & _).
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as (VB & _). apply fall_typed; auto. }
  assert (HR : Ptyp (erestr Pc :: G) (Syntax.tLam k A' b') (tfall i k A B) (kpi (kG i) k)).
  { apply Ptyp_low; [exact HV | intros q Hq HW; exact (proj1 (low_EC _ _ _ _ q Hq HW HR0)) |].
    intros q Hq HW Hq1.
    destruct (IHA q Hq HW) as (VA & [EA' _] & HAA & _). pose proof VA as [EA _].
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as ([EB _] & (Eb & Eb' & Ebb) & Cs).
    destruct (Cs Hq1) as (Cb & Cb' & Cbb).
    pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). pose proof (fe_G1 _ HwC) as HG1.
    assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by exact (eC_code G A (kG i) HwC EA).
    assert (EcA' : tty (ctxC G) (Ec A') (GCodeTy i)) by exact (eC_code G A' (kG i) HwC EA').
    assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (GCodeTy i)) by exact (eC_eqcode G A A' (kG i) HwC HAA).
    cbn [C]. destruct (isP k) eqn:HkP.
    - destruct k; try discriminate HkP. cbn [kpi]. unfold Elc. apply T_tt; exact HwC.
    - apply (proj1 (Lam_C_conv G A b' B i k HwC EB Eb' HkP)).
      eapply T_lam; [apply T_unit; exact HwC |].
      pose proof (subst_ty (tUnit :: ctxC G) (tFst (twk (Ec A)) :: tUnit :: ctxC G) (errsub (Ec A')) (C b') (Elc k (Ec B) (Ec b'))
                    HG1 (sbs_errsub _ i _ _ HwC EcA EcA' (E_sym _ _ _ _ EcAA)) Cb') as H.
      rewrite errsub_Elc in H. exact H. }
  apply mk_Ptmeq; [exact HV | exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHA q Hq HW) as (VA & _). pose proof VA as [EA _].
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as ([EB _] & (_ & _ & Ebb) & _).
    pose proof HW as (HwE & _). destruct k as [j|j|]; cbn [E isT].
    + eapply E_conv; [eapply C_lam; [apply T_unit; exact HwE | exact Ebb] | apply E_sym, eq_Ele_fallT; [exact HwE | exact EB]].
    + unfold Ele. apply E_refl, T_tt; exact HwE.
    + unfold Ele. apply E_refl, T_tt; exact HwE.
  - intros q Hq HW Hq1.
    destruct (IHA q Hq HW) as (VA & [EA' _] & HAA & _). pose proof VA as [EA _].
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as ([EB _] & (Eb & Eb' & Ebb) & Cs).
    destruct (Cs Hq1) as (Cb & Cb' & Cbb).
    pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). pose proof (fe_G1 _ HwC) as HG1.
    assert (EcA : tty (ctxC G) (Ec A) (GCodeTy i)) by exact (eC_code G A (kG i) HwC EA).
    assert (EcA' : tty (ctxC G) (Ec A') (GCodeTy i)) by exact (eC_code G A' (kG i) HwC EA').
    assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (GCodeTy i)) by exact (eC_eqcode G A A' (kG i) HwC HAA).
    cbn [C]. destruct (isP k) eqn:HkP.
    + destruct k; try discriminate HkP. cbn [kpi]. unfold Elc. apply E_refl, T_tt; exact HwC.
    + apply (proj2 (Lam_C_conv G A b B i k HwC EB Eb HkP)).
      eapply C_lam; [apply T_unit; exact HwC |].
      apply (E_trans _ _ (tsubst (errsub (Ec A')) (C b))).
      * pose proof (func_ty (tUnit :: ctxC G) (tFst (twk (Ec A)) :: tUnit :: ctxC G) (errsub (Ec A)) (errsub (Ec A')) (C b)
                      (Elc k (Ec B) (Ec b)) HG1 (sbs_errsub _ i _ _ HwC EcA EcA (E_refl _ _ _ EcA))
                      (sbs_errsub _ i _ _ HwC EcA EcA' (E_sym _ _ _ _ EcAA)) (seqs_errsub _ i _ _ HwC EcA EcAA) Cb) as H.
        rewrite errsub_Elc in H. exact H.
      * pose proof (subst_eq (tUnit :: ctxC G) (tFst (twk (Ec A)) :: tUnit :: ctxC G) (errsub (Ec A')) (C b) (C b')
                      (Elc k (Ec B) (Ec b)) HG1 (sbs_errsub _ i _ _ HwC EcA EcA' (E_sym _ _ _ _ EcAA)) Cbb) as H.
        rewrite errsub_Elc in H. exact H.
Qed.

Lemma sr_cong_inst G f f' a a' A B i k : Ptmeq G f f' (tfall i k A B) (kpi (kG i) k) -> Ptmeq G a a' A (kG i) ->
  Pisty (evar A (kG i) :: G) B k -> Ptmeq G (Syntax.tinst k f a) (Syntax.tinst k f' a') (inst1 B a) k.
Proof.
  intros IHf IHa IHB.
  destruct (lowT [] G f f' _ _ IHf) as [Lf Lf']. destruct (lowT [] G a a' _ _ IHa) as [La La'].
  pose proof (lowI [evar A (kG i)] G B k IHB) as LB.
  pose proof (s_inst (erestr Pc :: G) f a A B i k Lf La LB) as HL.
  pose proof (s_inst (erestr Pc :: G) f' a' A B i k Lf' La' LB) as HR.
  intros q Hq HW.
  destruct (low_EC _ _ _ _ q Hq HW HL) as [EL CL]. destruct (low_EC _ _ _ _ q Hq HW HR) as [ER CR].
  destruct (IHf q Hq HW) as (_ & (Ef & Ef' & Eff) & Cfs). destruct (IHa q Hq HW) as (VA & (Ea & Ea' & Eaa) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  split; [eapply Vty_inst1; eauto; intros Hq1; apply (Cas Hq1) |].
  assert (Hcode : teq (ctxE G) (E (inst1 B a')) (E (inst1 B a)) (codeTy k)) by (eapply eq_inst1_E; eauto; apply E_sym, Eaa).
  split; [split; [exact EL | split] |].
  - eapply T_conv; [exact ER | apply eq_Ele; [exact HwE | exact Hcode]].
  - destruct k as [j|j|]; cbn [E isT].
    + rewrite E_inst1. eapply C_app'; [eapply E_conv; [exact Eff | apply eq_Ele_fallT; [exact HwE | exact EB]] | exact Eaa |].
      unfold tinst. rewrite Ele_sub. reflexivity.
    + unfold Ele. apply E_refl, T_tt; auto.
    + unfold Ele. apply E_refl, T_tt; auto.
  - intros Hq1. destruct (Cfs Hq1) as (Cf & Cf' & Cff). specialize (HwC Hq1).
    split; [exact (CL Hq1) | split].
    + eapply T_conv; [exact (CR Hq1) | apply eq_Elc; [exact HwC | apply eC_eqcode; [exact HwC | exact Hcode] |]].
      apply E_refl, eC_ty; [exact HwC | exact ER].
    + assert (HwC1 : twf (ctxC (evar A (kG i) :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
      assert (EB' : tty (tUnit :: ctxC G) (tren (upr ece) (E B)) (codeTy k))
        by exact (ty_EB_C G A (kG i) B k (proj1 (twf_inv _ _ HwC1)) EB).
      assert (Ecaa : teq (ctxC G) (Ec a) (Ec a') tUnit) by exact (eC_eq G a a' A (kG i) HwC Eaa).
      assert (Ecf : tty (ctxC G) (Ec f) (Ele (kpi (kG i) k) (fallE k (tren (upr ece) (E B))))).
      { rewrite <- (Ec_fall i k A B). apply eC_ty; auto. }
      rewrite Ec_fall in Cff. destruct k as [j|j|]; cbn [C isP].
      * eapply C_app'; [eapply E_conv; [exact Cff | apply eq_Elc_fallT; [exact HwC | exact EB' |]] | exact Ecaa |].
        { eapply T_conv; [exact Ecf | apply eq_Ele_fallT; [exact HwC | exact EB']]. }
        rewrite Ec_inst_T, Ec_inst1'. sn.
      * eapply C_app'; [eapply E_conv; [exact Cff | apply eq_Elc_fallG; [exact HwC | exact EB']] | exact Ecaa |].
        rewrite Ec_inst1'. unfold G0f. unfold Elc. sn.
      * unfold Elc. apply E_refl, T_tt; auto.
Qed.
