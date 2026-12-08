(** * Soundness: congruence of the identity-type and Π-type formers. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId.

#[local] Hint Extern 1 (twf _) => tw : core.

Lemma sbs_id G : twf G -> sbs tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply T_var; [exact HG | exact E]. Qed.

Lemma seqs_id G : twf G -> seqs tV tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply E_refl, T_var; [exact HG | exact E]. Qed.

(** Building the conclusion of a congruence for codes from equalities of the
    code and of its validity predicate. *)
Lemma s_code_eq q G X X' k : Pwfq q G ->
  tty (ctxE G) (E X) (codeTy k) -> tty (ctxE G) (E X') (codeTy k) -> teq (ctxE G) (E X) (E X') (codeTy k) ->
  (1 <= q -> tty (ctxC G) (C X) (PredTy k (Ec X)) /\ tty (ctxC G) (C X') (PredTy k (Ec X')) /\
             teq (ctxC G) (C X) (C X') (PredTy k (Ec X))) ->
  Vty q G (Syntax.tsort k) (usort k) /\
  (tty (ctxE G) (E X) (Ele (usort k) (E (Syntax.tsort k))) /\ tty (ctxE G) (E X') (Ele (usort k) (E (Syntax.tsort k))) /\
   teq (ctxE G) (E X) (E X') (Ele (usort k) (E (Syntax.tsort k)))) /\
  (1 <= q -> tty (ctxC G) (C X) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X)) /\
             tty (ctxC G) (C X') (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X')) /\
             teq (ctxC G) (C X) (C X') (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X))).
Proof.
  intros HW HX HX' Heq HC. split; [apply Vty_sort, HW |]. pose proof HW as (HwE & HwC & _).
  assert (HS : teq (ctxE G) (codeTy k) (Ele (usort k) (E (Syntax.tsort k))) (tSort (TU (lvl (usort k)))))
    by (apply E_sym, eq_Ele_sort, HwE).
  split; [split; [eapply T_conv; eauto | split; [eapply T_conv; eauto | eapply E_conv; eauto]] |].
  intros Hq1. specialize (HwC Hq1). destruct (HC Hq1) as (C1 & C2 & C3).
  unfold Ec at 1 3 5. rewrite !E_sort_ren.
  split; [| split].
  - eapply T_conv; [exact C1 | apply E_sym, eq_Elc_sort; [auto | apply eC_code; auto]].
  - eapply T_conv; [exact C2 | apply E_sym, eq_Elc_sort; [auto | apply eC_code; auto]].
  - eapply E_conv; [exact C3 | apply E_sym, eq_Elc_sort; [auto | apply eC_code; auto]].
Qed.

(** ** Identity types *)

Lemma idE_sub kA X a b s : tsubst s (idE kA X a b) = idE kA (tsubst s X) (tsubst s a) (tsubst s b).
Proof. destruct kA; reflexivity. Qed.

Section Generic.
  Context (Γ : list ttm) (k : kind) (HG : twf Γ).

  Definition D3 := Ele k (tV 1) :: Ele k (tV 0) :: codeTy k :: Γ.
  Definition D5 := Elc k (tV 3) (tV 1) :: Elc k (tV 2) (tV 1) :: D3.

  Lemma G1 : twf (codeTy k :: Γ). Proof. eapply twf_cons; [exact HG | apply ty_codeTy, HG]. Qed.
  Lemma G2 : twf (Ele k (tV 0) :: codeTy k :: Γ).
  Proof. eapply twf_cons; [exact G1 | apply ty_Ele; [exact G1 | eapply T_var'; [exact G1 | cbn; rn]]]. Qed.
  Lemma G3 : twf D3.
  Proof. eapply twf_cons; [exact G2 | apply ty_Ele; [exact G2 | eapply T_var'; [exact G2 | cbn; rn]]]. Qed.
  Lemma G4 : twf (Elc k (tV 2) (tV 1) :: D3).
  Proof. eapply twf_cons; [exact G3 | apply ty_Elc; [exact G3 | eapply T_var'; [exact G3 | cbn; rn] | eapply T_var'; [exact G3 | cbn; rn]]]. Qed.
  Lemma G5 : twf D5.
  Proof. eapply twf_cons; [exact G4 | apply ty_Elc; [exact G4 | eapply T_var'; [exact G4 | cbn; rn] | eapply T_var'; [exact G4 | cbn; rn]]]. Qed.

  Lemma ty_idE_gen : tty D3 (idE k (tV 2) (tV 1) (tV 0)) (TCodeTy (lvl k)).
  Proof.
    pose proof G3 as H3. apply ty_idE; [exact H3 | eapply T_var'; [exact H3 | cbn; rn] | eapply T_var'; [exact H3 | cbn; rn] |
      eapply T_var'; [exact H3 | cbn; rn]].
  Qed.

  Lemma ty_idC_gen : tty D5 (idC k (tV 4) (tV 3) (tV 2) (tV 1) (tV 0)) (PredTy (kT (lvl k)) (idE k (tV 4) (tV 3) (tV 2))).
  Proof.
    pose proof G5 as H5. apply ty_idC_pred; [exact H5 | eapply T_var'; [exact H5 | cbn; rn] .. ].
  Qed.
End Generic.

Section IdEq.
  Context (Γ : list ttm) (k : kind) (HG : twf Γ) (EA EA' Ea Ea' Eb Eb' : ttm)
    (HA : tty Γ EA (codeTy k)) (HA' : tty Γ EA' (codeTy k)) (HAe : teq Γ EA EA' (codeTy k))
    (Ha : tty Γ Ea (Ele k EA)) (Ha' : tty Γ Ea' (Ele k EA')) (Hae : teq Γ Ea Ea' (Ele k EA))
    (Hb : tty Γ Eb (Ele k EA)) (Hb' : tty Γ Eb' (Ele k EA')) (Hbe : teq Γ Eb Eb' (Ele k EA)).

  Let σ := scons Eb (scons Ea (scons EA tV)).
  Let σ' := scons Eb' (scons Ea' (scons EA' tV)).

  Lemma sbs_σ3 : sbs σ Γ (D3 Γ k).
  Proof.
    apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG |] |] |]; sn; assumption.
  Qed.
  Lemma sbs_σ3' : sbs σ' Γ (D3 Γ k).
  Proof.
    apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG |] |] |]; sn; assumption.
  Qed.
  Lemma seqs_σ3 : seqs σ σ' Γ (D3 Γ k).
  Proof.
    apply seqs_scons; [apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG |] |] |]; sn; assumption.
  Qed.

  Lemma eq_idE : teq Γ (idE k EA Ea Eb) (idE k EA' Ea' Eb') (TCodeTy (lvl k)).
  Proof.
    pose proof (func_ty _ _ _ _ _ _ HG sbs_σ3 sbs_σ3' seqs_σ3 (ty_idE_gen Γ k HG)) as H.
    rewrite !idE_sub in H. exact H.
  Qed.

  Context (Ca Ca' Cb Cb' : ttm)
    (HCa : tty Γ Ca (Elc k EA Ea)) (HCa' : tty Γ Ca' (Elc k EA' Ea')) (HCae : teq Γ Ca Ca' (Elc k EA Ea))
    (HCb : tty Γ Cb (Elc k EA Eb)) (HCb' : tty Γ Cb' (Elc k EA' Eb')) (HCbe : teq Γ Cb Cb' (Elc k EA Eb)).

  Let τ := scons Cb (scons Ca σ).
  Let τ' := scons Cb' (scons Ca' σ').

  Lemma eq_idC : teq Γ (idC k EA Ea Eb Ca Cb) (idC k EA' Ea' Eb' Ca' Cb') (PredTy (kT (lvl k)) (idE k EA Ea Eb)).
  Proof.
    assert (S1 : sbs τ Γ (D5 Γ k)).
    { apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_σ3 |] |]; subst σ; sn; assumption. }
    assert (S2 : sbs τ' Γ (D5 Γ k)).
    { apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_σ3' |] |]; subst σ'; sn; assumption. }
    assert (S3 : seqs τ τ' Γ (D5 Γ k)).
    { apply seqs_scons; [apply seqs_scons; [apply seqs_σ3 |] |]; subst σ; sn; assumption. }
    pose proof (func_ty _ _ _ _ _ _ HG S1 S2 S3 (ty_idC_gen Γ k HG)) as H.
    rewrite !idC_sub, PredTy_sub, idE_sub in H. exact H.
  Qed.
End IdEq.

Lemma s_cong_id G A A' a a' b b' k : Ptmeq G A A' (Syntax.tsort k) (usort k) -> Ptmeq G a a' A k -> Ptmeq G b b' A k ->
  Ptmeq G (tid k A a b) (tid k A' a' b') (Syntax.tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros IHA IHa IHb q Hq HW.
  destruct (IHA q Hq HW) as (_ & (EA1 & EA2 & EAe) & CAs).
  destruct (IHa q Hq HW) as (VA & (Ea & Ea' & Eae) & Cas).
  destruct (IHb q Hq HW) as (_ & (Eb & Eb' & Ebe) & Cbs).
  pose proof HW as (HwE & HwC & _).
  assert (HS : teq (ctxE G) (Ele (usort k) (E (Syntax.tsort k))) (codeTy k) (tSort (TU (lvl (usort k)))))
    by (apply eq_Ele_sort, HwE).
  assert (EA : tty (ctxE G) (E A) (codeTy k)) by (eapply T_conv; eauto).
  assert (EA' : tty (ctxE G) (E A') (codeTy k)) by (eapply T_conv; eauto).
  assert (EAq : teq (ctxE G) (E A) (E A') (codeTy k)) by (eapply E_conv; eauto).
  assert (HEl : teq (ctxE G) (Ele k (E A)) (Ele k (E A')) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
  assert (Ea'' : tty (ctxE G) (E a') (Ele k (E A'))) by (eapply T_conv; eauto).
  assert (Eb'' : tty (ctxE G) (E b') (Ele k (E A'))) by (eapply T_conv; eauto).
  apply s_code_eq; [exact HW | rewrite E_id; apply ty_idE; auto | rewrite E_id; apply ty_idE; auto |
                    rewrite !E_id; apply eq_idE; auto |].
  intros Hq1. specialize (HwC Hq1). destruct (Cas Hq1) as (Ca & Ca' & Cae). destruct (Cbs Hq1) as (Cb & Cb' & Cbe).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (EcA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; auto).
  assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
  assert (HEc : teq (ctxC G) (Ele k (Ec A)) (Ele k (Ec A')) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Ecb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Eca' : tty (ctxC G) (Ec a') (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Ecb' : tty (ctxC G) (Ec b') (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Ecae : teq (ctxC G) (Ec a) (Ec a') (Ele k (Ec A))) by (apply eC_eq; auto).
  assert (Ecbe : teq (ctxC G) (Ec b) (Ec b') (Ele k (Ec A))) by (apply eC_eq; auto).
  assert (Ca'' : tty (ctxC G) (C a') (Elc k (Ec A') (Ec a'))).
  { eapply T_conv; [exact Ca' | apply eq_Elc; [auto | exact EcAq | apply E_refl, Eca']]. }
  assert (Cb'' : tty (ctxC G) (C b') (Elc k (Ec A') (Ec b'))).
  { eapply T_conv; [exact Cb' | apply eq_Elc; [auto | exact EcAq | apply E_refl, Ecb']]. }
  assert (Cae' : teq (ctxC G) (C a) (C a') (Elc k (Ec A) (Ec a))) by exact Cae.
  cbn [C]. rewrite !Ec_id. split; [| split].
  - apply ty_idC_pred; auto.
  - apply ty_idC_pred; auto; eapply T_conv; eauto.
  - apply eq_idC; auto; eapply T_conv; eauto.
Qed.

(** The type-level congruence. *)
Lemma s_tyeq_id G A A' a a' b b' k : Ptyeq G A A' k -> Ptmeq G a a' A k -> Ptmeq G b b' A k ->
  Pisty G (tid k A a b) (kT (lvl k)) -> Pisty G (tid k A' a' b') (kT (lvl k)) ->
  Ptyeq G (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros IHA IHa IHb P1 P2 q Hq HW.
  destruct (IHA q Hq HW) as ([EA CA] & [EA' CA'] & EAq & CAq).
  destruct (IHa q Hq HW) as (_ & (Ea & Ea' & Eae) & Cas).
  destruct (IHb q Hq HW) as (_ & (Eb & Eb' & Ebe) & Cbs).
  pose proof HW as (HwE & HwC & _).
  assert (HEl : teq (ctxE G) (Ele k (E A)) (Ele k (E A')) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
  split; [exact (P1 q Hq HW) | split; [exact (P2 q Hq HW) | split]].
  - rewrite !E_id. apply eq_idE; auto; eapply T_conv; eauto.
  - intros Hq2. specialize (HwC ltac:(lia)). destruct (Cas ltac:(lia)) as (Ca & Ca' & Cae). destruct (Cbs ltac:(lia)) as (Cb & Cb' & Cbe).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (EcA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; auto).
    assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
    assert (HEc : teq (ctxC G) (Ele k (Ec A)) (Ele k (Ec A')) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
    assert (Eca' : tty (ctxC G) (Ec a') (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (Ecb' : tty (ctxC G) (Ec b') (Ele k (Ec A))) by (apply eC_ty; auto).
    cbn [C]. rewrite !Ec_id.
    apply eq_idC; auto.
    + apply eC_ty; auto.
    + eapply T_conv; [exact Eca' | exact HEc].
    + apply eC_eq; auto.
    + apply eC_ty; auto.
    + eapply T_conv; [exact Ecb' | exact HEc].
    + apply eC_eq; auto.
    + eapply T_conv; [exact Ca' | apply eq_Elc; [auto | exact EcAq | apply E_refl, Eca']].
    + eapply T_conv; [exact Cb' | apply eq_Elc; [auto | exact EcAq | apply E_refl, Ecb']].
Qed.

(* degho-done *)
