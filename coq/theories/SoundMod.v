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
