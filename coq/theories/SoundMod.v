(** * Soundness: identity types (except [J]), modalities, extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound SoundPi.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Restricting the phase *)

Lemma Pwfq_restr0 q P G : Pwfq q G -> Pwfq 0 (erestr P :: G).
Proof. intros HW. apply Pwfq_restr. eapply Pwfq_mono; [| exact HW]. lia. Qed.

Lemma ph_restr_0 P G : 0 <= ph (erestr P :: G). Proof. lia. Qed.

Lemma Pwfq_restrc q G : 1 <= q -> Pwfq q G -> Pwfq 1 (erestr Pc :: G).
Proof. intros Hq HW. apply Pwfq_restr. eapply Pwfq_mono; [| exact HW]. lia. Qed.

Lemma ph_restrc G q : 1 <= q -> q <= ph G -> 1 <= ph (erestr Pc :: G).
Proof. intros. cbn. destruct (ph G); lia. Qed.

(** Typing of a code from the typing of a term of the universe. *)
Lemma code_of q G A k : Pwfq q G -> tty (ctxE G) (E A) (Ele (usort k) (E (Syntax.tsort k))) -> tty (ctxE G) (E A) (codeTy k).
Proof. intros HW H. destruct HW as (HwE & _). eapply T_conv; [exact H | apply eq_Ele_sort, HwE]. Qed.

Lemma pred_of q G A k : Pwfq q G -> 1 <= q -> tty (ctxE G) (E A) (codeTy k) ->
  tty (ctxC G) (C A) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec A)) -> tty (ctxC G) (C A) (PredTy k (Ec A)).
Proof.
  intros HW Hq HE H. destruct HW as (_ & HwC & _). specialize (HwC Hq). unfold Ec in H at 1. rewrite E_sort_ren in H.
  eapply T_conv; [exact H | apply eq_Elc_sort; [exact HwC | apply eC_code; auto]].
Qed.

(** ** The erased code of an erased open modality *)

Section DownE.
  Context (Γ : list ttm) (k : kind) (EA : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy k)).

  Lemma ty_downE : tty Γ (downE k EA) (codeTy k).
  Proof.
    destruct k as [i|i|]; cbn [downE codeTy] in *.
    - assert (HE : tty Γ (cE EA) (tSort (TU i))) by (eapply ty_cE; eauto).
      assert (HG1 : twf (cE EA :: Γ)) by (eapply twf_cons; eauto).
      apply ty_mkT; [exact HG | exact HE | eapply ty_ce0; eauto | eapply T_lam; [exact HE | apply T_unitU, HG1] |].
      eapply (ty_code_c0 _ _ _ _ (TU i) (TU 0)); [exact HG | exact HE | apply T_unit, HG1 | apply T_tt, HG1].
    - apply ty_mkG; [exact HG | apply T_unitU, HG | apply T_tt, HG].
    - apply T_tt, HG.
  Qed.

  Lemma eq_Ele_downE : teq Γ (Ele k (downE k EA)) (Ele k EA) (tSort (TU (lvl k))).
  Proof.
    destruct k as [i|i|]; cbn [downE codeTy lvl] in *; unfold Ele.
    - assert (HE : tty Γ (cE EA) (tSort (TU i))) by (eapply ty_cE; eauto).
      assert (HG1 : twf (cE EA :: Γ)) by (eapply twf_cons; eauto).
      apply eq_cE_mkT; [exact HG | exact HE | eapply ty_ce0; eauto | eapply T_lam; [exact HE | apply T_unitU, HG1] |].
      eapply (ty_code_c0 _ _ _ _ (TU i) (TU 0)); [exact HG | exact HE | apply T_unit, HG1 | apply T_tt, HG1].
    - apply E_refl, T_unitU, HG.
    - apply E_refl, T_unitU, HG.
  Qed.

  Lemma eq_Elc_downE x : tty Γ x (Ele k (downE k EA)) -> teq Γ (Elc k (downE k EA) x) tUnit (tSort (TU (lvl k))).
  Proof.
    intros Hx. destruct k as [i|i|]; cbn [downE codeTy lvl] in *; unfold Elc.
    - assert (HE : tty Γ (cE EA) (tSort (TU i))) by (eapply ty_cE; eauto).
      assert (HG1 : twf (cE EA :: Γ)) by (eapply twf_cons; eauto).
      assert (Hx' : tty Γ x (cE EA)).
      { eapply T_conv; [exact Hx |]. unfold Ele.
        apply eq_cE_mkT; [exact HG | exact HE | eapply ty_ce0; eauto | eapply T_lam; [exact HE | apply T_unitU, HG1] |].
        eapply (ty_code_c0 _ _ _ _ (TU i) (TU 0)); [exact HG | exact HE | apply T_unit, HG1 | apply T_tt, HG1]. }
      eapply E_trans.
      + eapply (C_app' _ _ _ _ _ (cE EA) (tSort (TU i))); [| apply E_refl, Hx' | reflexivity].
        apply eq_cC_mkT; [exact HG | exact HE | eapply ty_ce0; eauto | eapply T_lam; [exact HE | apply T_unitU, HG1] |].
        eapply (ty_code_c0 _ _ _ _ (TU i) (TU 0)); [exact HG | exact HE | apply T_unit, HG1 | apply T_tt, HG1].
      + change (tSort (TU i)) with (tinst (tSort (TU i)) x). change tUnit with (tinst tUnit x) at 2.
        eapply (E_beta _ _ _ _ _ (TU i)); [exact HE | apply T_unitU, HG1 | exact Hx'].
    - eapply eq_lift; [apply eq_fst_mkG; [exact HG | apply T_unit, HG | apply T_tt, HG] | lia].
    - apply E_refl, T_unitU, HG.
  Qed.
End DownE.

Lemma downE_ren k X r : tren r (downE k X) = downE k (tren r X). Proof. destruct k; reflexivity. Qed.

(** ** Open modalities *)

Lemma C_open P k A : C (topen P k A) = truePred k. Proof. destruct P; reflexivity. Qed.

Lemma E_open_ty q G P k A : Pwfq q G -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxE G) (E (topen P k A)) (codeTy k).
Proof. intros HW H. destruct P; cbn [E]; [exact H | apply ty_downE; [destruct HW; auto | exact H]]. Qed.

Lemma Vty_open q G P k A : Pwfq q G -> tty (ctxE G) (E A) (codeTy k) -> Vty q G (topen P k A) k.
Proof.
  intros HW H. split; [eapply E_open_ty; eauto |]. intros Hq2. rewrite C_open. apply ty_truePred.
  - destruct HW as (_ & H1 & _). apply H1; lia.
  - apply eC_code; [destruct HW as (_ & H1 & _); apply H1; lia | eapply E_open_ty; eauto].
Qed.

Lemma s_openform G P A k : Ptyp (erestr P :: G) A (Syntax.tsort k) (usort k) ->
  Ptyp G (topen P k A) (Syntax.tsort k) (usort k).
Proof.
  intros IH q Hq HW. destruct (IH 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & HA & _ & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as HW'. destruct HW' as (HwE & HwC & _).
  apply s_code; [exact HW | eapply E_open_ty; eauto | | destruct P; reflexivity].
  intros Hq1. rewrite C_open. apply ty_truePred; [auto | apply eC_code; [auto | eapply E_open_ty; eauto]].
Qed.

Lemma s_box G P a A k : Ptyp (erestr P :: G) a A k -> Ptyp G (tbox P a) (topen P k A) k.
Proof.
  intros IH q Hq HW. destruct (IH 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as ([EA _] & Ea & _ & _).
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (HEo : tty (ctxE G) (E (tbox P a)) (Ele k (E (topen P k A)))).
  { destruct P; cbn [E]; [exact Ea | eapply T_conv; [exact Ea | apply E_sym, eq_Ele_downE; auto]]. }
  assert (HCo : 1 <= q -> tty (ctxC G) (C (tbox P a)) (Elc k (Ec (topen P k A)) (Ec (tbox P a)))).
  { intros Hq1. destruct P; cbn [C].
    - destruct (IH 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Ca & _). exact (Ca (le_n 1)).
    - eapply T_conv; [apply T_tt; auto | apply E_sym]. unfold Ec at 1. cbn [E]. rewrite downE_ren.
      apply eq_Elc_downE; [auto | apply eC_code; auto |]. rewrite <- downE_ren. change (tren ece (downE k (E A))) with (Ec (topen Pe k A)).
      apply eC_ty; [auto | exact HEo]. }
  split; [apply Vty_open; auto | split; [exact HEo | split; [exact HCo |]]].
  intros Hq2. specialize (HwV Hq2). specialize (HCo ltac:(lia)).
  assert (Hcode : tty (ctxV G) (Ev (topen P k A)) (codeTy k)) by (apply eV_code; [auto | eapply E_open_ty; eauto]).
  change (V (tbox P a)) with tTtS. unfold Cv at 1. rewrite C_open, truePred_ren.
  eapply T_conv; [apply T_ttS, HwV | apply E_sym].
  eapply eq_Elv_true; [exact HwV | exact Hcode | apply eV_ty; [exact HwV | exact HEo] | apply vC_ty; [exact HwV | exact HCo]].
Qed.

Lemma s_unbox G P a A k : Ptyp G a (topen P k A) k -> haspred G P -> Pisty G A k -> Ptyp G (tunbox P a) A k.
Proof.
  intros IH Hp IHA q Hq HW. pose proof (ph_bound _ _ Hp) as Hph.
  destruct (IH q Hq HW) as (_ & Ea & Ca & _). pose proof (IHA q Hq HW) as VA.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  split; [exact VA | split; [| split]].
  - destruct P; cbn [E] in *; [exact Ea | eapply T_conv; [exact Ea | apply eq_Ele_downE; [auto | exact (proj1 VA)]]].
  - intros Hq1. destruct P; cbn in Hph; [| lia]. exact (Ca Hq1).
  - intros Hq2. destruct P; cbn in Hph; lia.
Qed.

Lemma s_open_beta G P a A k : Ptyp G a A k -> haspred G P -> Ptmeq G (tunbox P (tbox P a)) a A k.
Proof.
  intros IH Hp q Hq HW. pose proof (ph_bound _ _ Hp) as Hph.
  destruct (IH q Hq HW) as (VA & Ea & Ca & _).
  split; [exact VA | split; [split; [exact Ea | split; [exact Ea | apply E_refl, Ea]] |]].
  intros Hq1. destruct P; cbn in Hph; [| lia]. cbn [C]. specialize (Ca Hq1). split; [exact Ca | split; [exact Ca | apply E_refl, Ca]].
Qed.

Lemma s_open_eta G P a b A k : Ptyp G a (topen P k A) k -> Ptyp G b (topen P k A) k ->
  Ptmeq (erestr P :: G) (tunbox P a) (tunbox P b) A k -> Ptmeq G a b (topen P k A) k.
Proof.
  intros IHa IHb IHe q Hq HW. destruct (IHa q Hq HW) as (Vo & Ea & Ca & _). destruct (IHb q Hq HW) as (_ & Eb & Cb & _).
  destruct (IHe 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as ([EA _] & (_ & _ & Hab) & _).
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  split; [exact Vo | split; [split; [exact Ea | split; [exact Eb |]] |]].
  - destruct P; cbn [E] in *; [exact Hab | eapply E_conv; [exact Hab | apply E_sym, eq_Ele_downE; auto]].
  - intros Hq1. specialize (Ca Hq1). specialize (Cb Hq1). split; [exact Ca | split; [exact Cb |]].
    destruct P.
    + destruct (IHe 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Hc). destruct (Hc (le_n 1)) as (_ & _ & Hc').
      exact Hc'.
    + specialize (HwC Hq1). assert (Hcode : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
      unfold Ec in Ca, Cb |- * at 1. cbn [E] in Ca, Cb |- *. rewrite downE_ren in Ca, Cb |- *. fold (Ec A) in Ca, Cb |- *.
      assert (Hx : forall x, tty (ctxC G) x (Ele k (downE k (Ec A))) -> teq (ctxC G) (Elc k (downE k (Ec A)) x) tUnit (tSort (TU (lvl k)))).
      { intros x Hx. apply eq_Elc_downE; auto. }
      assert (Ecat : tty (ctxC G) (Ec a) (Ele k (downE k (Ec A)))).
      { replace (downE k (Ec A)) with (Ec (topen Pe k A)) by (unfold Ec; cbn [E]; rewrite downE_ren; reflexivity). apply eC_ty; auto. }
      assert (Ecbt : tty (ctxC G) (Ec b) (Ele k (downE k (Ec A)))).
      { replace (downE k (Ec A)) with (Ec (topen Pe k A)) by (unfold Ec; cbn [E]; rewrite downE_ren; reflexivity). apply eC_ty; auto. }
      eapply E_conv; [apply unit_eq; [eapply T_conv; [exact Ca | apply Hx, Ecat] | eapply T_conv; [exact Cb | apply Hx, Ecbt]] |].
      apply E_sym, Hx, Ecat.
Qed.

(** ** Closed modalities *)

Definition SigEC k EA := tSig (Ele k EA) (Elc k (twk EA) (tV 0)).
Definition closedE k EA := mkG (SigEC k EA) (tPair (erre k EA) (errc k EA (erre k EA))).
Definition closedCc k EcA CA := tSq (tSig (Ele k EcA) (tSig (Elc k (twk EcA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0)))).

Lemma E_closed_e k A : E (tclosed Pe k A) = closedE k (E A). Proof. reflexivity. Qed.
Lemma closedE_ren k X r : tren r (closedE k X) = closedE k (tren r X).
Proof. unfold closedE, SigEC, mkG. cbn [tren]. rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren, ?erre_ren, sh_wk. reflexivity. Qed.
Lemma Ec_closed_e k A : Ec (tclosed Pe k A) = closedE k (Ec A). Proof. unfold Ec. cbn [E]. apply closedE_ren. Qed.
Lemma Ev_closed_e k A : Ev (tclosed Pe k A) = closedE k (Ev A). Proof. unfold Ev. cbn [E]. apply closedE_ren. Qed.
Lemma closedCc_ren k X Y r : tren r (closedCc k X Y) = closedCc k (tren r X) (tren r Y).
Proof. unfold closedCc. cbn [tren]. rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, sh_wk, sh_p2. reflexivity. Qed.
Lemma Cv_closed_c k A : Cv (tclosed Pc k A) = closedCc k (Ev A) (Cv A).
Proof. unfold Cv. cbn [C]. fold (closedCc k (Ec A) (C A)). rewrite closedCc_ren, Cv_Ec. reflexivity. Qed.

Section Closed.
  Context (Γ : list ttm) (k : kind) (EA : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy k)).

  Lemma cl_G1 : twf (Ele k EA :: Γ). Proof. apply twf_extE; auto. Qed.
  Lemma ty_SigEC : tty Γ (SigEC k EA) (tSort (TU (lvl k))).
  Proof.
    unfold SigEC. apply (T_sigU _ _ _ (lvl k) (lvl k)); [apply ty_Ele; auto | | lia | lia].
    apply ty_Elc; [exact cl_G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
  Qed.

  Lemma ty_closedE : tty Γ (closedE k EA) (GCodeTy (lvl k)).
  Proof.
    unfold closedE. apply ty_mkG; [exact HG | exact ty_SigEC |]. unfold SigEC.
    eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | apply ty_erre; auto |].
    - apply ty_Elc; [exact cl_G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
    - rewrite inst_Elc_wk. apply ty_errc; [auto | auto | apply ty_erre; auto].
  Qed.

  Lemma eq_fst_closedE : teq Γ (tFst (closedE k EA)) (SigEC k EA) (tSort (TU (lvl k))).
  Proof.
    unfold closedE. apply eq_fst_mkG; [exact HG | exact ty_SigEC |].
    eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | apply ty_erre; auto |].
    - apply ty_Elc; [exact cl_G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
    - rewrite inst_Elc_wk. apply ty_errc; [auto | auto | apply ty_erre; auto].
  Qed.

  Section WithC.
    Context (CA : ttm) (HC : tty Γ CA (PredTy k EA)).

    Lemma ty_closedSig : tty Γ (tSig (Ele k EA) (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0)))) (tSort (TU (lvl k))).
    Proof.
      apply (T_sigU _ _ _ (lvl k) (lvl k)); [apply ty_Ele; auto | | lia | lia].
      pose proof (twf_extC _ _ _ HG HA) as HG2.
      eapply ty_lift; [apply (T_sigS _ _ _ (lvl k) (lvl k)); [| | lia] | lia].
      - apply ty_Elc; [exact cl_G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
      - apply (ty_Elv _ _ (tren (plus 2) EA)); [exact HG2 | | | |].
        + rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HA].
        + rewrite <- PredTy_ren. eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HC].
        + eapply T_var'; [exact HG2 | cbn; rn].
        + eapply T_var'; [exact HG2 | cbn; rn].
    Qed.

    Lemma ty_closedCc : tty Γ (closedCc k EA CA) (tSort TS).
    Proof. unfold closedCc. eapply T_sq. exact ty_closedSig. Qed.

    Lemma ty_closedCe_body : tty (SigEC k EA :: Γ) (Elv k (twk CA) (tFst (tV 0)) (tSnd (tV 0))) (tSort TS).
    Proof.
      pose proof ty_SigEC as HS. assert (HG1 : twf (SigEC k EA :: Γ)) by (eapply twf_cons; eauto).
      assert (Hv : tty (SigEC k EA :: Γ) (tV 0) (tSig (Ele k (twk EA)) (Elc k (twk (twk EA)) (tV 0)))).
      { eapply T_var'; [exact HG1 | cbn; unfold SigEC; rn]. }
      apply (ty_Elv _ _ (twk EA)); [exact HG1 | eapply ty_wkcode; [exact HA | exact HS] | | |].
      - eapply T_wk'; [exact HC | exact HS | unfold twk; rewrite PredTy_ren; reflexivity].
      - eapply T_fst'; [exact Hv | reflexivity].
      - eapply T_snd'; [exact Hv | sn].
    Qed.

    Lemma ty_closedCe : tty Γ (tLam (Elv k (twk CA) (tFst (tV 0)) (tSnd (tV 0)))) (PredTy (kG (lvl k)) (closedE k EA)).
    Proof.
      pose proof ty_SigEC as HS. assert (HG1 : twf (SigEC k EA :: Γ)) by (eapply twf_cons; eauto).
      cbn [PredTy]. eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU (lvl k)) (TU 0)); [exact HS | apply E_sym, eq_fst_closedE |
        apply E_refl, T_sortS, HG1]].
      eapply T_lam; [exact HS | exact ty_closedCe_body].
    Qed.
  End WithC.
End Closed.

Lemma closed_E_ty G P k A : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy k) ->
  tty (ctxE G) (E (tclosed P k A)) (codeTy (kpred P (lvl k))).
Proof. intros HG EA. destruct P; cbn [E kpred codeTy]; [apply T_tt, HG | fold (closedE k (E A)); apply ty_closedE; auto]. Qed.

Lemma closed_C_ty G P k A : twf (ctxC G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxC G) (C A) (PredTy k (Ec A)) ->
  tty (ctxC G) (C (tclosed P k A)) (PredTy (kpred P (lvl k)) (Ec (tclosed P k A))).
Proof.
  intros HG EA CA. destruct P.
  - cbn [C kpred PredTy]. fold (closedCc k (Ec A) (C A)). apply ty_closedCc; [auto | apply eC_code; auto | exact CA].
  - cbn [C kpred]. rewrite Ec_closed_e. apply ty_closedCe; [auto | apply eC_code; auto | exact CA].
Qed.

Lemma Vty_closed q G P k A : Pwfq q G -> Vty q G A k -> Vty q G (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros HW [EA CA]. pose proof HW as (HwE & HwC & _). split; [apply closed_E_ty; auto |].
  intros Hq2. apply closed_C_ty; [apply HwC; lia | exact EA | apply CA; lia].
Qed.

Lemma s_closedform G P A k : Ptyp G A (Syntax.tsort k) (usort k) ->
  Ptyp G (tclosed P k A) (Syntax.tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & HA & HC & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | apply closed_E_ty; auto | | destruct P; reflexivity].
  intros Hq1. apply closed_C_ty; [apply HwC; lia | exact EA | apply (pred_of q); auto].
Qed.

Lemma s_cbox G P a A k : Ptyp G a A k -> Ptyp G (tcbox P a) (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VA & Ea & Ca & Va). pose proof VA as [EA CA].
  pose proof HW as (HwE & HwC & HwV & _).
  split; [apply Vty_closed; auto | split; [| split]].
  - destruct P; cbn [E kpred]; unfold Ele; apply T_tt; auto.
  - intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). destruct P; cbn [C kpred].
    + unfold Elc. apply T_tt; auto.
    + rewrite Ec_closed_e. unfold Elc at 1. eapply T_conv; [| apply E_sym, eq_fst_closedE; [auto | apply eC_code; auto]].
      unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)).
      * apply ty_Ele; [auto | apply eC_code; auto].
      * apply ty_Elc; [apply twf_extE; [auto | apply eC_code; auto] | eapply ty_wkcode; [apply eC_code; auto | apply ty_Ele; [auto | apply eC_code; auto]] |
                       apply ty_v0E; [auto | apply eC_code; auto]].
      * apply eC_ty; auto.
      * rewrite inst_Elc_wk. exact Ca.
  - intros Hq2. specialize (HwV Hq2). specialize (Va Hq2). specialize (Ca ltac:(lia)). specialize (HwC ltac:(lia)).
    assert (EvA : tty (ctxV G) (Ev A) (codeTy k)) by (apply eV_code; auto).
    assert (Eva : tty (ctxV G) (Ev a) (Ele k (Ev A))) by (apply eV_ty; auto).
    assert (Cva : tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev a))) by (apply vC_ty; auto).
    assert (CvA : tty (ctxV G) (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto; apply CA; lia).
    destruct P; cbn [V kpred].
    + unfold Elv at 1. rewrite Cv_closed_c. unfold closedCc. eapply T_sqI with (i := lvl k).
      * eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | exact Eva |].
        -- pose proof (twf_extC _ _ _ HwV EvA) as HG2.
           eapply ty_lift; [apply (T_sigS _ _ _ (lvl k) (lvl k)); [| | lia] | lia].
           ++ apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EvA | apply ty_Ele; auto] | apply ty_v0E; auto].
           ++ apply (ty_Elv _ _ (tren (plus 2) (Ev A))); [exact HG2 | | | |].
              ** rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact EvA].
              ** rewrite <- PredTy_ren. eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact CvA].
              ** eapply T_var'; [exact HG2 | cbn; rn].
              ** eapply T_var'; [exact HG2 | cbn; rn].
        -- replace (tinst (tSig (Elc k (twk (Ev A)) (tV 0)) (Elv k (tren (plus 2) (Cv A)) (tV 1) (tV 0))) (Ev a))
             with (tSig (Elc k (Ev A) (Ev a)) (Elv k (twk (Cv A)) (twk (Ev a)) (tV 0))) by sn.
           eapply T_pair with (i := lvl k) (s := TS); [apply ty_Elc; auto | | exact Cva |].
           ++ pose proof (twf_cons _ _ _ HwV (ty_Elc _ _ _ _ HwV EvA Eva)) as HG1.
              apply (ty_Elv _ _ (twk (Ev A))); [exact HG1 | eapply ty_wkcode; [exact EvA | apply ty_Elc; auto] | | |].
              ** eapply T_wk'; [exact CvA | apply ty_Elc; auto | unfold twk; rewrite PredTy_ren; reflexivity].
              ** eapply T_wk'; [exact Eva | apply ty_Elc; auto | unfold twk; rewrite Ele_ren; reflexivity].
              ** eapply T_var'; [exact HG1 | cbn; rn].
           ++ replace (tinst (Elv k (twk (Cv A)) (twk (Ev a)) (tV 0)) (Cv a)) with (Elv k (Cv A) (Ev a) (Cv a)) by sn. exact Va.
      * apply ty_closedSig; auto.
    + unfold Elv at 1. replace (Cv (tclosed Pe k A)) with (tLam (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0)))).
      2: { unfold Cv. cbn [C]. cbn [tren]. rewrite Elv_ren, sh_wk. reflexivity. }
      replace (Cv (tcbox Pe a)) with (tPair (Ev a) (Cv a)) by (change (Cv (tcbox Pe a)) with (tPair (tren evc (Ec a)) (Cv a)); rewrite Cv_Ec; reflexivity).
      assert (HS : tty (ctxV G) (SigEC k (Ev A)) (tSort (TU (lvl k)))) by (apply ty_SigEC; auto).
      assert (Hp : tty (ctxV G) (tPair (Ev a) (Cv a)) (SigEC k (Ev A))).
      { unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; [exact HwV | exact EvA] | | exact Eva | rewrite inst_Elc_wk; exact Cva].
        apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EvA | apply ty_Ele; [exact HwV | exact EvA]] | apply ty_v0E; auto]. }
      eapply (T_conv _ _ _ _ TS); [exact Va | apply E_sym; eapply E_trans].
      * change (tSort TS) with (tinst (tSort TS) (tPair (Ev a) (Cv a))).
        eapply (E_beta _ _ _ _ _ (TU (lvl k))); [exact HS | apply ty_closedCe_body; auto | exact Hp].
      * replace (tinst (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0))) (tPair (Ev a) (Cv a)))
          with (Elv k (Cv A) (tFst (tPair (Ev a) (Cv a))) (tSnd (tPair (Ev a) (Cv a)))) by sn.
        assert (HB : tty (Ele k (Ev A) :: ctxV G) (Elc k (twk (Ev A)) (tV 0)) (tSort (TU (lvl k)))).
        { apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EvA | apply ty_Ele; [exact HwV | exact EvA]] | apply ty_v0E; auto]. }
        assert (Hf : teq (ctxV G) (tFst (tPair (Ev a) (Cv a))) (Ev a) (Ele k (Ev A))).
        { eapply (E_fst _ _ _ _ _ (lvl k) (TU (lvl k))); [apply ty_Ele; [exact HwV | exact EvA] | exact HB | exact Eva | rewrite inst_Elc_wk; exact Cva]. }
        eapply eq_Elv; [apply E_refl, CvA | exact Hf |].
        eapply E_conv; [eapply (E_snd _ _ _ _ _ (lvl k) (TU (lvl k))); [apply ty_Ele; [exact HwV | exact EvA] | exact HB | exact Eva | rewrite inst_Elc_wk; exact Cva] |].
        rewrite inst_Elc_wk. apply eq_Elc; [exact HwV | apply E_refl, EvA | apply E_sym, Hf].
Qed.

(** ** Extension types *)

Definition extE k EA Ea := mkG (Elc k EA Ea) (errc k EA Ea).
Definition extCe k CA Eca := tLam (Elv k (twk CA) (twk Eca) (tV 0)).

Lemma extE_ren k X Y r : tren r (extE k X Y) = extE k (tren r X) (tren r Y).
Proof. unfold extE, mkG. cbn [tren]. rewrite Elc_ren, errc_ren. reflexivity. Qed.
Lemma extCe_ren k X Y r : tren r (extCe k X Y) = extCe k (tren r X) (tren r Y).
Proof. unfold extCe. cbn [tren]. rewrite Elv_ren, !sh_wk. reflexivity. Qed.
Lemma Ec_ext_e k A a : Ec (text Pe k A a) = extE k (Ec A) (Ec a). Proof. unfold Ec. cbn [E]. apply extE_ren. Qed.
Lemma Ev_ext_e k A a : Ev (text Pe k A a) = extE k (Ev A) (Ev a). Proof. unfold Ev. cbn [E]. apply extE_ren. Qed.
Lemma Cv_ext_e k A a : Cv (text Pe k A a) = extCe k (Cv A) (Ev a).
Proof. unfold Cv. cbn [C]. fold (extCe k (C A) (Ec a)). rewrite extCe_ren, Cv_Ec. reflexivity. Qed.
Lemma Cv_ext_c k A a : Cv (text Pc k A a) = Elv k (Cv A) (Ev a) (Cv a).
Proof. unfold Cv at 1. cbn [C]. rewrite Elv_ren, Cv_Ec. reflexivity. Qed.

Section Ext.
  Context (Γ : list ttm) (k : kind) (EA Ea : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy k)) (Ha : tty Γ Ea (Ele k EA)).

  Lemma ty_extE : tty Γ (extE k EA Ea) (GCodeTy (lvl k)).
  Proof. unfold extE. apply ty_mkG; [exact HG | apply ty_Elc; auto | apply ty_errc; auto]. Qed.

  Lemma eq_fst_extE : teq Γ (tFst (extE k EA Ea)) (Elc k EA Ea) (tSort (TU (lvl k))).
  Proof. unfold extE. apply eq_fst_mkG; [exact HG | apply ty_Elc; auto | apply ty_errc; auto]. Qed.

  Lemma ty_extCe CA : tty Γ CA (PredTy k EA) -> tty Γ (extCe k CA Ea) (PredTy (kG (lvl k)) (extE k EA Ea)).
  Proof.
    intros HC. assert (HS : tty Γ (Elc k EA Ea) (tSort (TU (lvl k)))) by (apply ty_Elc; auto).
    assert (HG1 : twf (Elc k EA Ea :: Γ)) by (eapply twf_cons; eauto).
    cbn [PredTy]. eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU (lvl k)) (TU 0)); [exact HS | apply E_sym, eq_fst_extE |
      apply E_refl, T_sortS, HG1]].
    unfold extCe. eapply T_lam; [exact HS |].
    apply (ty_Elv _ _ (twk EA)); [exact HG1 | eapply ty_wkcode; [exact HA | exact HS] | | |].
    - eapply T_wk'; [exact HC | exact HS | unfold twk; rewrite PredTy_ren; reflexivity].
    - eapply T_wk'; [exact Ha | exact HS | unfold twk; rewrite Ele_ren; reflexivity].
    - eapply T_var'; [exact HG1 | cbn; rn].
  Qed.

  Lemma eq_ext_app CA y : tty Γ CA (PredTy k EA) -> tty Γ y (Elc k EA Ea) ->
    teq Γ (tApp (extCe k CA Ea) y) (Elv k CA Ea y) (tSort TS).
  Proof.
    intros HC Hy. assert (HS : tty Γ (Elc k EA Ea) (tSort (TU (lvl k)))) by (apply ty_Elc; auto).
    assert (HG1 : twf (Elc k EA Ea :: Γ)) by (eapply twf_cons; eauto).
    replace (Elv k CA Ea y) with (tinst (Elv k (twk CA) (twk Ea) (tV 0)) y) by sn.
    change (tSort TS) with (tinst (tSort TS) y). unfold extCe.
    eapply (E_beta _ _ _ _ _ (TU (lvl k))); [exact HS | | exact Hy].
    apply (ty_Elv _ _ (twk EA)); [exact HG1 | eapply ty_wkcode; [exact HA | exact HS] | | |].
    - eapply T_wk'; [exact HC | exact HS | unfold twk; rewrite PredTy_ren; reflexivity].
    - eapply T_wk'; [exact Ha | exact HS | unfold twk; rewrite Ele_ren; reflexivity].
    - eapply T_var'; [exact HG1 | cbn; rn].
  Qed.
End Ext.

Lemma ext_E_ty G P k A a : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxE G) (E a) (Ele k (E A)) ->
  tty (ctxE G) (E (text P k A a)) (codeTy (kpred P (lvl k))).
Proof. intros HG HA Ha. destruct P; cbn [E kpred codeTy]; [apply T_tt, HG | fold (extE k (E A) (E a)); apply ty_extE; auto]. Qed.

Lemma ext_C_ty G P k A a : twf (ctxC G) -> twf (ctxE G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxE G) (E a) (Ele k (E A)) ->
  tty (ctxC G) (C A) (PredTy k (Ec A)) -> (P = Pc -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a))) ->
  tty (ctxC G) (C (text P k A a)) (PredTy (kpred P (lvl k)) (Ec (text P k A a))).
Proof.
  intros HG HE EA Ea CA Ca. destruct P; cbn [C kpred PredTy].
  - apply (ty_Elv _ _ (Ec A)); [exact HG | apply eC_code; auto | exact CA | apply eC_ty; auto | apply Ca; reflexivity].
  - rewrite Ec_ext_e. fold (extCe k (C A) (Ec a)). apply ty_extCe; [exact HG | apply eC_code; auto | apply eC_ty; auto | exact CA].
Qed.

Lemma s_extform G P A a k : Ptyp G A (Syntax.tsort k) (usort k) -> Ptyp (erestr P :: G) a A k ->
  Ptyp G (text P k A a) (Syntax.tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA & HC & _).
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & Ea & _ & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | apply ext_E_ty; auto | | destruct P; reflexivity].
  intros Hq1. apply ext_C_ty; [apply HwC; lia | exact HwE | exact EA | exact Ea | apply (pred_of q); auto |].
  intros ->. destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Ca & _). exact (Ca (le_n 1)).
Qed.

Lemma s_dummy G B i : haspred G Pe -> Pisty G B (kG i) -> Ptyp G (tdummy B) B (kG i).
Proof.
  intros Hp IH q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  pose proof (IH q Hq HW) as VB. pose proof HW as (HwE & _).
  split; [exact VB | split; [cbn [E]; unfold Ele; apply T_tt, HwE | split; intros; lia]].
Qed.

Lemma Vty_ext q G P k A b : Pwfq q G -> Vty q G A k -> tty (ctxE G) (E b) (Ele k (E A)) ->
  (2 <= q -> P = Pc -> tty (ctxC G) (C b) (Elc k (Ec A) (Ec b))) -> Vty q G (text P k A b) (kpred P (lvl k)).
Proof.
  intros HW [EA CA] Eb Cb. pose proof HW as (HwE & HwC & _). split; [apply ext_E_ty; auto |].
  intros Hq2. apply ext_C_ty; [apply HwC; lia | exact HwE | exact EA | exact Eb | apply CA; lia | intros; apply Cb; auto].
Qed.

Lemma s_inS G P A a b k : Ptyp G a A k -> Ptmeq (erestr P :: G) a b A k -> Ptyp G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (VA & Ea & Ca & Va). pose proof VA as [EA CA].
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (_ & Eb & Eab) & _).
  pose proof HW as (HwE & HwC & HwV & _).
  assert (HCc : 1 <= q -> P = Pc -> teq (ctxC G) (C a) (C b) (Elc k (Ec A) (Ec a)) /\ tty (ctxC G) (C b) (Elc k (Ec A) (Ec b))).
  { intros Hq1 ->. destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Hc).
    destruct (Hc (le_n 1)) as (_ & Hb & Hab). split; [exact Hab | exact Hb]. }
  split; [apply Vty_ext; auto; intros Hq2 HP; apply (HCc ltac:(lia) HP) |].
  split; [destruct P; cbn [E kpred]; unfold Ele; apply T_tt, HwE | split].
  - intros Hq1. specialize (HwC Hq1). destruct P; cbn [C kpred].
    + unfold Elc. apply T_tt, HwC.
    + rewrite Ec_ext_e. unfold Elc at 1. eapply T_conv; [| apply E_sym, eq_fst_extE; [exact HwC | apply eC_code; auto | apply eC_ty; auto]].
      eapply T_conv; [exact (Ca Hq1) | eapply convC; eauto].
  - intros Hq2. specialize (HwV Hq2). specialize (Va Hq2). specialize (HwC ltac:(lia)).
    assert (Hev : teq (ctxV G) (Ev a) (Ev b) (Ele k (Ev A))) by (apply eV_eq; auto).
    assert (EvA : tty (ctxV G) (Ev A) (codeTy k)) by (apply eV_code; auto).
    assert (CvA : tty (ctxV G) (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto; apply CA; lia).
    assert (Cva : tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev a))) by (apply vC_ty; auto; apply Ca; lia).
    destruct P; cbn [V kpred].
    + unfold Elv at 1. rewrite Cv_ext_c. destruct (HCc ltac:(lia) eq_refl) as [Hab _].
      eapply T_conv; [exact Va | eapply eq_Elv; [apply E_refl, CvA | exact Hev | apply vC_eq; auto]].
    + unfold Elv at 1. rewrite Cv_ext_e. change (Cv (tinS Pe a)) with (Cv a).
      assert (Evb : tty (ctxV G) (Ev b) (Ele k (Ev A))) by (apply eV_ty; auto).
      eapply T_conv; [exact Va |]. eapply E_trans; [eapply eq_Elv; [apply E_refl, CvA | exact Hev | apply E_refl, Cva] |].
      apply E_sym; eapply eq_ext_app; [exact HwV | exact EvA | exact Evb | exact CvA |].
      eapply T_conv; [exact Cva | apply eq_Elc; [exact HwV | apply E_refl, EvA | exact Hev]].
Qed.

Lemma s_outS G P A a b k : Ptyp G a (text P k A b) (kpred P (lvl k)) -> Ptyp (erestr P :: G) b A k -> Pisty G A k ->
  Ptyp G (toutS P b a) A k.
Proof.
  intros IH1 IH2 IHA q Hq HW. destruct (IH1 q Hq HW) as (_ & _ & Ca & Va). pose proof (IHA q Hq HW) as VA. pose proof VA as [EA CA].
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & Eb & _ & _).
  pose proof HW as (HwE & HwC & HwV & _).
  split; [exact VA | split; [exact Eb | split]].
  - intros Hq1. specialize (HwC Hq1). destruct P; cbn [C].
    + destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Cb & _). exact (Cb (le_n 1)).
    + specialize (Ca Hq1). rewrite Ec_ext_e in Ca. unfold Elc in Ca at 1.
      eapply T_conv; [exact Ca | apply eq_fst_extE; [exact HwC | apply eC_code; auto | apply eC_ty; auto]].
  - intros Hq2. specialize (HwV Hq2). specialize (Va Hq2). specialize (HwC ltac:(lia)).
    destruct P; cbn [V].
    + unfold Elv in Va at 1. rewrite Cv_ext_c in Va. exact Va.
    + unfold Elv in Va at 1. rewrite Cv_ext_e in Va. change (Cv (toutS Pe b a)) with (Cv a). change (Ev (toutS Pe b a)) with (Ev b).
      specialize (Ca ltac:(lia)). rewrite Ec_ext_e in Ca. unfold Elc in Ca at 1.
      assert (EvA : tty (ctxV G) (Ev A) (codeTy k)) by (apply eV_code; auto).
      assert (Evb : tty (ctxV G) (Ev b) (Ele k (Ev A))) by (apply eV_ty; auto).
      assert (Cva : tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev b))).
      { replace (Elc k (Ev A) (Ev b)) with (tren evc (Elc k (Ec A) (Ec b))) by (rewrite Elc_ren, !Cv_Ec; reflexivity).
        apply (proj1 (embV G HwV)). eapply T_conv; [exact Ca | apply eq_fst_extE; [exact HwC | apply eC_code; auto | apply eC_ty; auto]]. }
      eapply T_conv; [exact Va | eapply eq_ext_app; [exact HwV | exact EvA | exact Evb | apply vC_pred; auto; apply CA; lia | exact Cva]].
Qed.

Lemma s_ext_beta G P A a b k : Ptyp G a A k -> Ptmeq (erestr P :: G) a b A k ->
  Ptyp G (tinS P a) (text P k A b) (kpred P (lvl k)) -> Ptmeq G (toutS P b (tinS P a)) a A k.
Proof.
  intros IH1 IH2 _ q Hq HW. destruct (IH1 q Hq HW) as (VA & Ea & Ca & _).
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (_ & Eb & Eab) & _).
  pose proof HW as (HwE & HwC & _).
  split; [exact VA | split; [split; [exact Eb | split; [exact Ea | apply E_sym, Eab]] |]].
  intros Hq1. specialize (Ca Hq1). destruct P; cbn [C].
  - destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Hc).
    destruct (Hc (le_n 1)) as (_ & Cb & Hab).
    split; [exact Cb | split; [exact Ca |]]. eapply E_conv; [apply E_sym, Hab | eapply convC; eauto].
  - split; [| split; [exact Ca | ]].
    + eapply T_conv; [exact Ca | eapply convC; eauto; apply E_sym, Eab].
    + apply E_refl. eapply T_conv; [exact Ca | eapply convC; eauto; apply E_sym, Eab].
Qed.

Lemma s_ext_eta G P A a b c k : Ptyp G a (text P k A c) (kpred P (lvl k)) -> Ptyp G b (text P k A c) (kpred P (lvl k)) ->
  Ptmeq G (toutS P c a) (toutS P c b) A k -> Ptmeq G a b (text P k A c) (kpred P (lvl k)).
Proof.
  intros IH1 IH2 IH3 q Hq HW. destruct (IH1 q Hq HW) as (Vt & Ea & Ca & _). destruct (IH2 q Hq HW) as (_ & Eb & Cb & _).
  destruct (IH3 q Hq HW) as (VA & (Ec' & _) & Hc). pose proof VA as [EA _]. pose proof HW as (HwE & HwC & _).
  split; [exact Vt | split; [split; [exact Ea | split; [exact Eb |]] |]].
  - destruct P; cbn [kpred]; (apply unit_eq; [exact Ea | exact Eb]).
  - intros Hq1. specialize (Ca Hq1). specialize (Cb Hq1). specialize (HwC Hq1). split; [exact Ca | split; [exact Cb |]].
    destruct P; cbn [kpred].
    + apply unit_eq; [exact Ca | exact Cb].
    + destruct (Hc Hq1) as (_ & _ & Hab). cbn [C] in Hab. rewrite Ec_ext_e. unfold Elc at 1.
      eapply E_conv; [exact Hab | apply E_sym, eq_fst_extE; [exact HwC | apply eC_code; auto | apply eC_ty; auto; exact Ec']].
Qed.

Lemma s_ext_irr G P A a b k : haspred G P -> Ptyp G a (text P k A b) (kpred P (lvl k)) -> Ptyp (erestr P :: G) b A k ->
  Ptmeq G (toutS P b a) b A k.
Proof.
  intros Hp IH1 IH2 q Hq HW. pose proof (ph_bound _ _ Hp) as Hph.
  destruct (IH2 q ltac:(rewrite ph_haspred; auto) HW) as (VA & Eb & Cb & _).
  split; [exact VA | split; [split; [exact Eb | split; [exact Eb | apply E_refl, Eb]] |]].
  intros Hq1. destruct P; cbn in Hph; [| lia]. cbn [C]. specialize (Cb Hq1). split; [exact Cb | split; [exact Cb | apply E_refl, Cb]].
Qed.

Lemma s_cong_outS G P A a a' b b' k : Ptmeq G a a' (text P k A b) (kpred P (lvl k)) -> Ptmeq (erestr P :: G) b b' A k ->
  Pisty G A k -> Ptmeq G (toutS P b a) (toutS P b' a') A k.
Proof.
  intros IH1 IH2 IHA q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof VA as [EA CA].
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (Eb & Eb' & Ebb) & _).
  pose proof HW as (HwE & HwC & _).
  split; [exact VA | split; [split; [exact Eb | split; [exact Eb' | exact Ebb]] |]].
  intros Hq1. specialize (HwC Hq1). destruct P; cbn [C].
  - destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Cb). exact (Cb (le_n 1)).
  - destruct (IH1 q Hq HW) as (_ & _ & Hc). destruct (Hc Hq1) as (Ca & Ca' & Haa).
    rewrite Ec_ext_e in Ca, Ca', Haa. unfold Elc in Ca, Ca', Haa at 1.
    assert (Hf : teq (ctxC G) (tFst (extE k (Ec A) (Ec b))) (Elc k (Ec A) (Ec b)) (tSort (TU (lvl k))))
      by (apply eq_fst_extE; [exact HwC | apply eC_code; auto | apply eC_ty; auto]).
    assert (Hf' : teq (ctxC G) (Elc k (Ec A) (Ec b)) (Elc k (Ec A) (Ec b')) (tSort (TU (lvl k))))
      by (apply eq_Elc; [exact HwC | apply E_refl, eC_code; auto | apply eC_eq; auto]).
    split; [eapply T_conv; [exact Ca | exact Hf] |
            split; [eapply T_conv; [exact Ca' | eapply E_trans; [exact Hf | exact Hf']] | eapply E_conv; [exact Haa | exact Hf]]].
Qed.
