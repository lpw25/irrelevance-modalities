(** * Soundness of dependent pairs. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

(** ** Shapes of a Σ *)

Lemma sg_shape kA kB :
  (exists n, ksig kA kB = kT n) \/
  (exists n, ksig kA kB = kG n /\ isT kA = false /\ isT kB = false) \/
  (ksig kA kB = kP /\ kA = kP /\ kB = kP).
Proof. destruct kA, kB; cbn; eauto 6. Qed.

Lemma sg_lvl kA kB : lvl (ksig kA kB) = max (lvl kA) (lvl kB).
Proof. destruct kA, kB; reflexivity. Qed.

Lemma sg_Ele_nT k X : isT k = false -> Ele k X = tUnit.
Proof. destruct k; cbn; intros H; [discriminate | reflexivity | reflexivity]. Qed.

(** Generic carriers: the contracted carrier and the validity of a pair. *)
Definition sg_SC (kA kB : kind) (EA EB a b : ttm) : ttm :=
  tSig (Elc kA EA a) (twk (Elc kB (tinst EB a) b)).
Definition sg_SV (kA kB : kind) (CA CB a1 a2 b1 b2 : ttm) : ttm :=
  tSig (Elv kA CA a1 a2) (twk (Elv kB (tinst2 CB a1 a2) b1 b2)).

Lemma sg_SC_sub kA kB EA EB a b s :
  tsubst s (sg_SC kA kB EA EB a b) = sg_SC kA kB (tsubst s EA) (tsubst (ups s) EB) (tsubst s a) (tsubst s b).
Proof. unfold sg_SC. cbn [tsubst]. rewrite Elc_sub, tsubst_twk, Elc_sub, tsubst_tinst. reflexivity. Qed.

Lemma sg_tren_tinst r t a : tren r (tinst t a) = tinst (tren (upr r) t) (tren r a).
Proof. unfold tinst. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sg_tren_tinst2 r t a b : tren r (tinst2 t a b) = tinst2 (tren (upr (upr r)) t) (tren r a) (tren r b).
Proof. unfold tinst2. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sg_SC_ren kA kB EA EB a b r :
  tren r (sg_SC kA kB EA EB a b) = sg_SC kA kB (tren r EA) (tren (upr r) EB) (tren r a) (tren r b).
Proof. unfold sg_SC. cbn [tren]. rewrite Elc_ren, sh_wk, Elc_ren, sg_tren_tinst. reflexivity. Qed.

Lemma sg_SV_sub kA kB CA CB a1 a2 b1 b2 s :
  tsubst s (sg_SV kA kB CA CB a1 a2 b1 b2) =
  sg_SV kA kB (tsubst s CA) (tsubst (ups (ups s)) CB) (tsubst s a1) (tsubst s a2) (tsubst s b1) (tsubst s b2).
Proof. unfold sg_SV. cbn [tsubst]. rewrite Elv_sub, tsubst_twk, Elv_sub, tsubst_tinst2. reflexivity. Qed.

Lemma sg_SV_ren kA kB CA CB a1 a2 b1 b2 r :
  tren r (sg_SV kA kB CA CB a1 a2 b1 b2) =
  sg_SV kA kB (tren r CA) (tren (upr (upr r)) CB) (tren r a1) (tren r a2) (tren r b1) (tren r b2).
Proof. unfold sg_SV. cbn [tren]. rewrite Elv_ren, sh_wk, Elv_ren, sg_tren_tinst2. reflexivity. Qed.

(** The codes, by shape. *)
Definition sg_SE (kA kB : kind) (EA EB : ttm) : ttm := tSig (Ele kA EA) (Ele kB EB).

Lemma sg_sigE_T kA kB EA EB n : ksig kA kB = kT n ->
  sigE kA kB EA EB =
  mkT (sg_SE kA kB EA EB) (tPair (erre kA EA) (erre kB (tinst EB (erre kA EA))))
      (tLam (sg_SC kA kB (twk EA) (tren (upr S) EB) (tFst (tV 0)) (tSnd (tV 0))))
      (tLam (tPair (errc kA (twk EA) (tFst (tV 0))) (errc kB (tinst (tren (upr S) EB) (tFst (tV 0))) (tSnd (tV 0))))).
Proof.
  intros Hk. unfold sigE. rewrite Hk. unfold sg_SC, sg_SE. sn.
Qed.

Lemma sg_sigE_G kA kB EA EB n : ksig kA kB = kG n ->
  sigE kA kB EA EB = mkG (sg_SC kA kB EA EB tTt tTt) (tPair (errc kA EA tTt) (errc kB (tinst EB tTt) tTt)).
Proof. intros Hk. unfold sigE. rewrite Hk. unfold sg_SC. sn. Qed.

Lemma sg_sigC_T kA kB CA CB n : ksig kA kB = kT n ->
  Translation.sigC kA kB CA CB = tLam (tLam (sg_SV kA kB (tren (plus 2) CA) (tren (upr (upr (plus 2))) CB)
                                     (tFst (tV 1)) (tFst (tV 0)) (tSnd (tV 1)) (tSnd (tV 0)))).
Proof. intros Hk. unfold Translation.sigC. rewrite Hk. unfold sg_SV. unfold Translation.plus. sn. Qed.

Lemma sg_sigC_G kA kB CA CB n : ksig kA kB = kG n ->
  Translation.sigC kA kB CA CB = tLam (sg_SV kA kB (twk CA) (tren (upr (upr S)) CB) tTt (tFst (tV 0)) tTt (tSnd (tV 0))).
Proof. intros Hk. unfold Translation.sigC. rewrite Hk. unfold sg_SV. unfold Translation.plus. sn. Qed.

Lemma sg_sigC_P CA CB : Translation.sigC kP kP CA CB = sg_SV kP kP CA CB tTt tTt tTt tTt.
Proof. unfold Translation.sigC, sg_SV. cbn [ksig]. sn. Qed.

Lemma sg_sigE_P EA EB : sigE kP kP EA EB = tTt.
Proof. reflexivity. Qed.

Lemma sg_inst2_rgc X a c : tinst2 (tren rgc X) a c = tinst X a.
Proof. unfold tinst2, tinst. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sg_fst_SC Γ kA kB EA EB a b z : tty Γ z (sg_SC kA kB EA EB a b) -> tty Γ (tFst z) (Elc kA EA a).
Proof. intros H. eapply T_fst'; [exact H | reflexivity]. Qed.

Lemma sg_snd_SC Γ kA kB EA EB a b z : tty Γ z (sg_SC kA kB EA EB a b) -> tty Γ (tSnd z) (Elc kB (tinst EB a) b).
Proof. intros H. eapply T_snd'; [exact H | apply tinst_twk]. Qed.

Lemma sg_fst_SV Γ kA kB CA CB a1 a2 b1 b2 z : tty Γ z (sg_SV kA kB CA CB a1 a2 b1 b2) -> tty Γ (tFst z) (Elv kA CA a1 a2).
Proof. intros H. eapply T_fst'; [exact H | reflexivity]. Qed.

Lemma sg_snd_SV Γ kA kB CA CB a1 a2 b1 b2 z : tty Γ z (sg_SV kA kB CA CB a1 a2 b1 b2) ->
  tty Γ (tSnd z) (Elv kB (tinst2 CB a1 a2) b1 b2).
Proof. intros H. eapply T_snd'; [exact H | apply tinst_twk]. Qed.

Lemma sg_fst_SE Γ kA kB EA EB z : tty Γ z (sg_SE kA kB EA EB) -> tty Γ (tFst z) (Ele kA EA).
Proof. intros H. eapply T_fst'; [exact H | reflexivity]. Qed.

Lemma sg_snd_SE Γ kA kB EA EB z : tty Γ z (sg_SE kA kB EA EB) -> tty Γ (tSnd z) (Ele kB (tinst EB (tFst z))).
Proof. intros H. eapply T_snd'; [exact H | unfold tinst; rewrite Ele_sub; reflexivity]. Qed.

Lemma sg_SE_ren kA kB EA EB r : tren r (sg_SE kA kB EA EB) = sg_SE kA kB (tren r EA) (tren (upr r) EB).
Proof. unfold sg_SE. cbn [tren]. rewrite !Ele_ren. reflexivity. Qed.

Section Gen.
  #[local] Set Default Proof Using "All".
  Context (Γ : list ttm) (kA kB : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB)).

  Lemma sg_HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA))). Proof. apply ty_Ele; auto. Qed.
  Lemma sg_HG1 : twf (Ele kA EA :: Γ). Proof. apply twf_extE; auto. Qed.

  Lemma sg_inst_code a : tty Γ a (Ele kA EA) -> tty Γ (tinst EB a) (codeTy kB).
  Proof.
    intros Ha. rewrite <- (codeTy_sub (scons a tV) kB). change (tsubst (scons a tV) (codeTy kB)) with (tinst (codeTy kB) a).
    eapply T_subst; [exact sg_HAs | exact HB | exact Ha].
  Qed.

  Lemma sg_inst_eq a a' : teq Γ a a' (Ele kA EA) -> teq Γ (tinst EB a) (tinst EB a') (codeTy kB).
  Proof.
    intros Q. rewrite <- (codeTy_sub (scons a tV) kB). change (tsubst (scons a tV) (codeTy kB)) with (tinst (codeTy kB) a).
    eapply func1; [exact sg_HAs | exact HB | exact Q].
  Qed.

  Lemma sg_ty_SC a b : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ (sg_SC kA kB EA EB a b) (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    intros Ha Hb. unfold sg_SC. apply (T_sigU _ _ _ (lvl kA) (lvl kB)); [apply ty_Elc; eauto | | lia | lia].
    eapply T_wk'; [apply ty_Elc; [auto | apply sg_inst_code; auto | auto] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Lemma sg_ty_pairC a b ca cb : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ ca (Elc kA EA a) -> tty Γ cb (Elc kB (tinst EB a) b) -> tty Γ (tPair ca cb) (sg_SC kA kB EA EB a b).
  Proof.
    intros Ha Hb Hca Hcb. unfold sg_SC. eapply (T_pair _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; eauto | | exact Hca | rewrite tinst_twk; exact Hcb].
    eapply T_wk'; [apply ty_Elc; [auto | apply sg_inst_code; auto | auto] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Lemma sg_eq_SC a a' b b' : tty Γ a (Ele kA EA) -> teq Γ a a' (Ele kA EA) ->
    tty Γ b (Ele kB (tinst EB a)) -> teq Γ b b' (Ele kB (tinst EB a)) ->
    teq Γ (sg_SC kA kB EA EB a b) (sg_SC kA kB EA EB a' b') (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    intros Ha Qa Hb Qb. unfold sg_SC. apply (C_sig _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; eauto | |].
    - apply eq_Elc; [auto | apply E_refl, HA | exact Qa].
    - eapply E_wk'; [apply eq_Elc; [auto | apply sg_inst_eq, Qa | exact Qb] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Lemma sg_eq_SC_code EA' EB' a b : teq Γ EA EA' (codeTy kA) -> teq (Ele kA EA :: Γ) EB EB' (codeTy kB) ->
    tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    teq Γ (sg_SC kA kB EA EB a b) (sg_SC kA kB EA' EB' a b) (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    intros QA QB Ha Hb. unfold sg_SC. apply (C_sig _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; eauto | |].
    - apply eq_Elc; [auto | exact QA | apply E_refl, Ha].
    - eapply E_wk'; [apply eq_Elc; [auto | | apply E_refl, Hb] | apply ty_Elc; eauto | reflexivity].
      rewrite <- (codeTy_sub (scons a tV) kB). change (tsubst (scons a tV) (codeTy kB)) with (tinst (codeTy kB) a).
      eapply TTyping.E_subst; [exact sg_HAs | exact QB | exact Ha].
  Qed.

  Lemma sg_eq_pairC a b ca ca' cb cb' : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    teq Γ ca ca' (Elc kA EA a) -> teq Γ cb cb' (Elc kB (tinst EB a) b) ->
    teq Γ (tPair ca cb) (tPair ca' cb') (sg_SC kA kB EA EB a b).
  Proof.
    intros Ha Hb Qca Qcb. unfold sg_SC. eapply (C_pair _ _ _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; eauto | | exact Qca | rewrite tinst_twk; exact Qcb].
    eapply T_wk'; [apply ty_Elc; [auto | apply sg_inst_code; auto | auto] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Section V.
    Context (CA CB : ttm) (HCA : tty Γ CA (PredTy kA EA))
      (HCB : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB (PredTy kB (tren rgc EB))).

    Lemma sg_sbs2 a1 a2 : tty Γ a1 (Ele kA EA) -> tty Γ a2 (Elc kA EA a1) ->
      sbs (scons a2 (scons a1 tV)) Γ (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ).
    Proof.
      intros H1 H2. apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact H1] |].
      change (tsubst (scons a1 tV) (Elc kA (twk EA) (tV 0))) with (tinst (Elc kA (twk EA) (tV 0)) a1).
      rewrite inst_Elc_wk. exact H2.
    Qed.

    Lemma sg_inst2_pred a1 a2 : tty Γ a1 (Ele kA EA) -> tty Γ a2 (Elc kA EA a1) ->
      tty Γ (tinst2 CB a1 a2) (PredTy kB (tinst EB a1)).
    Proof.
      intros H1 H2. pose proof (subst_ty _ _ _ _ _ HG (sg_sbs2 a1 a2 H1 H2) HCB) as H.
      rewrite PredTy_sub in H. fold (tinst2 (tren rgc EB) a1 a2) in H. rewrite sg_inst2_rgc in H. exact H.
    Qed.

    Lemma sg_eq_inst2 a1 a1' a2 a2' :
      tty Γ a1 (Ele kA EA) -> tty Γ a1' (Ele kA EA) -> teq Γ a1 a1' (Ele kA EA) ->
      tty Γ a2 (Elc kA EA a1) -> tty Γ a2' (Elc kA EA a1') -> teq Γ a2 a2' (Elc kA EA a1) ->
      teq Γ (tinst2 CB a1 a2) (tinst2 CB a1' a2') (PredTy kB (tinst EB a1)).
    Proof.
      intros H1 H1' Q1 H2 H2' Q2. pose proof (func2 _ _ _ _ _ a1 a1' a2 a2' HG HCB H1 H1' Q1) as H.
      rewrite !inst_Elc_wk in H. specialize (H H2 H2' Q2).
      unfold tinst2 at 3 in H. rewrite PredTy_sub in H. fold (tinst2 (tren rgc EB) a1 a2) in H. rewrite sg_inst2_rgc in H. exact H.
    Qed.

    Lemma sg_ty_SV a1 a2 b1 b2 : tty Γ a1 (Ele kA EA) -> tty Γ a2 (Elc kA EA a1) ->
      tty Γ b1 (Ele kB (tinst EB a1)) -> tty Γ b2 (Elc kB (tinst EB a1) b1) ->
      tty Γ (sg_SV kA kB CA CB a1 a2 b1 b2) (tSort TS).
    Proof.
      intros H1 H2 H3 H4. unfold sg_SV. apply TTyping.T_sigS; [apply (ty_Elv _ _ EA); auto |].
      eapply (T_wk' _ _ (tSort TS)); [| apply (ty_Elv _ _ EA); auto | reflexivity].
      apply (ty_Elv _ _ (tinst EB a1)); [auto | apply sg_inst_code; auto | apply sg_inst2_pred; auto | auto | auto].
    Qed.

    Lemma sg_ty_pairV a1 a2 b1 b2 v1 v2 : tty Γ a1 (Ele kA EA) -> tty Γ a2 (Elc kA EA a1) ->
      tty Γ b1 (Ele kB (tinst EB a1)) -> tty Γ b2 (Elc kB (tinst EB a1) b1) ->
      tty Γ v1 (Elv kA CA a1 a2) -> tty Γ v2 (Elv kB (tinst2 CB a1 a2) b1 b2) ->
      tty Γ (tPair v1 v2) (sg_SV kA kB CA CB a1 a2 b1 b2).
    Proof.
      intros H1 H2 H3 H4 H5 H6. unfold sg_SV. apply TTyping.T_pairS; [apply (ty_Elv _ _ EA); auto | | exact H5 | rewrite tinst_twk; exact H6].
      eapply (T_wk' _ _ (tSort TS)); [| apply (ty_Elv _ _ EA); auto | reflexivity].
      apply (ty_Elv _ _ (tinst EB a1)); [auto | apply sg_inst_code; auto | apply sg_inst2_pred; auto | auto | auto].
    Qed.

    Lemma sg_eq_SV a1 a1' a2 a2' b1 b1' b2 b2' :
      tty Γ a1 (Ele kA EA) -> tty Γ a1' (Ele kA EA) -> teq Γ a1 a1' (Ele kA EA) ->
      tty Γ a2 (Elc kA EA a1) -> tty Γ a2' (Elc kA EA a1') -> teq Γ a2 a2' (Elc kA EA a1) ->
      tty Γ b1 (Ele kB (tinst EB a1)) -> teq Γ b1 b1' (Ele kB (tinst EB a1)) ->
      tty Γ b2 (Elc kB (tinst EB a1) b1) -> teq Γ b2 b2' (Elc kB (tinst EB a1) b1) ->
      teq Γ (sg_SV kA kB CA CB a1 a2 b1 b2) (sg_SV kA kB CA CB a1' a2' b1' b2') (tSort TS).
    Proof.
      intros H1 H1' Q1 H2 H2' Q2 H3 Q3 H4 Q4. unfold sg_SV. apply C_sigS; [apply (ty_Elv _ _ EA); auto | eapply eq_Elv; [apply E_refl, HCA | exact Q1 | exact Q2] |].
      eapply (E_wk' _ _ _ (tSort TS)); [| apply (ty_Elv _ _ EA); auto | reflexivity].
      eapply eq_Elv; [| exact Q3 | exact Q4].
      pose proof (func2 _ _ _ _ _ a1 a1' a2 a2' HG HCB H1 H1' Q1) as H.
      rewrite !inst_Elc_wk in H. specialize (H H2 H2' Q2).
      unfold tinst2 at 3 in H. rewrite PredTy_sub in H. fold (tinst2 (tren rgc EB) a1 a2) in H. rewrite sg_inst2_rgc in H. exact H.
    Qed.

    Lemma sg_eq_SV_code CA' CB' a1 a2 b1 b2 : teq Γ CA CA' (PredTy kA EA) ->
      teq (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB CB' (PredTy kB (tren rgc EB)) ->
      tty Γ a1 (Ele kA EA) -> tty Γ a2 (Elc kA EA a1) ->
      tty Γ b1 (Ele kB (tinst EB a1)) -> tty Γ b2 (Elc kB (tinst EB a1) b1) ->
      teq Γ (sg_SV kA kB CA CB a1 a2 b1 b2) (sg_SV kA kB CA' CB' a1 a2 b1 b2) (tSort TS).
    Proof.
      intros QA QB H1 H2 H3 H4. unfold sg_SV. apply C_sigS; [apply (ty_Elv _ _ EA); auto | eapply eq_Elv; [exact QA | apply E_refl, H1 | apply E_refl, H2] |].
      eapply (E_wk' _ _ _ (tSort TS)); [| apply (ty_Elv _ _ EA); auto | reflexivity].
      eapply eq_Elv; [| apply E_refl, H3 | apply E_refl, H4].
      pose proof (subst_eq _ _ _ _ _ _ HG (sg_sbs2 a1 a2 H1 H2) QB) as H.
      rewrite PredTy_sub in H. fold (tinst2 (tren rgc EB) a1 a2) in H. rewrite sg_inst2_rgc in H. exact H.
    Qed.
  End V.
End Gen.

(** ** Shifting the hypotheses on the codes along a renaming *)

Lemma sg_shiftE r Γ Δ kA kB EA EB : twf Δ -> rok r Γ Δ ->
  tty Γ EA (codeTy kA) -> tty (Ele kA EA :: Γ) EB (codeTy kB) ->
  tty Δ (tren r EA) (codeTy kA) /\ tty (Ele kA (tren r EA) :: Δ) (tren (upr r) EB) (codeTy kB).
Proof.
  intros HD Hr HA HB. assert (HA' : tty Δ (tren r EA) (codeTy kA)) by (eapply ty_ren'; [exact HD | exact Hr | exact HA | apply codeTy_ren]).
  split; [exact HA' |]. eapply ty_ren'; [apply twf_extE; auto | apply rok_up'; [rewrite Ele_ren; reflexivity | exact Hr] | exact HB | apply codeTy_ren].
Qed.

Lemma sg_shiftV r Γ Δ kA kB EA EB CA CB : twf Δ -> rok r Γ Δ ->
  tty Γ EA (codeTy kA) -> tty Γ CA (PredTy kA EA) ->
  tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB (PredTy kB (tren rgc EB)) ->
  tty Δ (tren r CA) (PredTy kA (tren r EA)) /\
  tty (Elc kA (twk (tren r EA)) (tV 0) :: Ele kA (tren r EA) :: Δ) (tren (upr (upr r)) CB) (PredTy kB (tren rgc (tren (upr r) EB))).
Proof.
  intros HD Hr HA HCA HCB. assert (HA' : tty Δ (tren r EA) (codeTy kA)) by (eapply ty_ren'; [exact HD | exact Hr | exact HA | apply codeTy_ren]).
  split; [eapply ty_ren'; [exact HD | exact Hr | exact HCA | apply PredTy_ren] |].
  eapply ty_ren'; [apply twf_extC; auto | | exact HCB | rewrite PredTy_ren, sh_rgc; reflexivity].
  apply rok_up'; [rewrite Elc_ren, sh_wk; reflexivity | apply rok_up'; [rewrite Ele_ren; reflexivity | exact Hr]].
Qed.

Lemma sg_inst_F kA kB EA EB x :
  tinst (sg_SC kA kB (twk EA) (tren (upr S) EB) (tFst (tV 0)) (tSnd (tV 0))) x = sg_SC kA kB EA EB (tFst x) (tSnd x).
Proof.
  unfold tinst. rewrite sg_SC_sub. cbn [tsubst scons]. fold (tinst (twk EA) x). rewrite tinst_twk. f_equal.
  rewrite tsubst_tren. apply tsubst_id_ext. intros [|n]; reflexivity.
Qed.

Lemma sg_inst_bodyT kA kB CA CB x y :
  tinst2 (sg_SV kA kB (tren (plus 2) CA) (tren (upr (upr (plus 2))) CB) (tFst (tV 1)) (tFst (tV 0)) (tSnd (tV 1)) (tSnd (tV 0))) x y
  = sg_SV kA kB CA CB (tFst x) (tFst y) (tSnd x) (tSnd y).
Proof.
  unfold tinst2. rewrite sg_SV_sub. cbn [tsubst scons]. f_equal; rewrite tsubst_tren; apply tsubst_id_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma sg_inst_bodyG kA kB CA CB y :
  tinst (sg_SV kA kB (twk CA) (tren (upr (upr S)) CB) tTt (tFst (tV 0)) tTt (tSnd (tV 0))) y
  = sg_SV kA kB CA CB tTt (tFst y) tTt (tSnd y).
Proof.
  unfold tinst. rewrite sg_SV_sub. cbn [tsubst scons]. unfold twk. f_equal; rewrite tsubst_tren; apply tsubst_id_ext; intros [|[|n]]; reflexivity.
Qed.

Section Dec.
  #[local] Set Default Proof Using "All".
  Context (Γ : list ttm) (kA kB : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB)).

  Let l := max (lvl kA) (lvl kB).
  Let SE := sg_SE kA kB EA EB.
  Let F := sg_SC kA kB (twk EA) (tren (upr S) EB) (tFst (tV 0)) (tSnd (tV 0)).

  Lemma sg_ty_SE : tty Γ SE (tSort (TU l)).
  Proof. unfold SE, l, sg_SE. apply (T_sigU _ _ _ (lvl kA) (lvl kB)); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | lia | lia]. Qed.

  Lemma sg_G1 : twf (SE :: Γ). Proof. eapply twf_cons; [exact HG | exact sg_ty_SE]. Qed.

  Lemma sg_H1 : tty (SE :: Γ) (twk EA) (codeTy kA) /\ tty (Ele kA (twk EA) :: SE :: Γ) (tren (upr S) EB) (codeTy kB).
  Proof. eapply sg_shiftE; [exact sg_G1 | apply rok_wk | exact HA | exact HB]. Qed.

  Lemma sg_v0 : tty (SE :: Γ) (tV 0) (sg_SE kA kB (twk EA) (tren (upr S) EB)).
  Proof.
    replace (sg_SE kA kB (twk EA) (tren (upr S) EB)) with (twk SE); [eapply T_var'; [exact sg_G1 | reflexivity] |].
    unfold SE, twk. rewrite sg_SE_ren. reflexivity.
  Qed.

  Lemma sg_ty_F : tty (SE :: Γ) F (tSort (TU l)).
  Proof.
    destruct sg_H1 as [H1 H2]. unfold F, l. eapply sg_ty_SC; [exact sg_G1 | exact H1 | exact H2 | eapply sg_fst_SE, sg_v0 | eapply sg_snd_SE, sg_v0].
  Qed.

  Lemma sg_ty_e0 : tty Γ (tPair (erre kA EA) (erre kB (tinst EB (erre kA EA)))) SE.
  Proof.
    unfold SE, sg_SE. eapply (T_pair _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | apply ty_erre; auto |].
    replace (tinst (Ele kB EB) (erre kA EA)) with (Ele kB (tinst EB (erre kA EA))) by (unfold tinst; rewrite Ele_sub; reflexivity).
    apply ty_erre; [auto | eapply sg_inst_code; [exact HG | exact HA | exact HB | apply ty_erre; auto]].
  Qed.

  Lemma sg_ty_c0 : tty Γ (tLam (tPair (errc kA (twk EA) (tFst (tV 0))) (errc kB (tinst (tren (upr S) EB) (tFst (tV 0))) (tSnd (tV 0)))))
                     (tPi SE (tApp (twk (tLam F)) (tV 0))).
  Proof.
    destruct sg_H1 as [H1 H2]. pose proof (sg_fst_SE _ _ _ _ _ _ sg_v0) as Ha. pose proof (sg_snd_SE _ _ _ _ _ _ sg_v0) as Hb.
    eapply ty_code_c0; [exact HG | exact sg_ty_SE | exact sg_ty_F |]. unfold F.
    eapply sg_ty_pairC; [exact sg_G1 | exact H1 | exact H2 | exact Ha | exact Hb | apply ty_errc; [exact sg_G1 | exact H1 | exact Ha] |].
    apply ty_errc; [exact sg_G1 | eapply sg_inst_code; [exact sg_G1 | exact H1 | exact H2 | exact Ha] | exact Hb].
  Qed.

  Lemma sg_lvlT n : ksig kA kB = kT n -> n = l.
  Proof. intros Hk. pose proof (sg_lvl kA kB) as H. rewrite Hk in H. exact H. Qed.

  Lemma sg_ty_sigE_T n : ksig kA kB = kT n -> tty Γ (sigE kA kB EA EB) (codeTy (kT n)).
  Proof.
    intros Hk. pose proof (sg_lvlT n Hk) as ->. rewrite (sg_sigE_T _ _ _ _ _ Hk). cbn [codeTy].
    apply ty_mkT; [exact HG | exact sg_ty_SE | exact sg_ty_e0 | eapply T_lam; [exact sg_ty_SE | exact sg_ty_F] | exact sg_ty_c0].
  Qed.

  Lemma sg_D1 n : ksig kA kB = kT n -> teq Γ (Ele (kT n) (sigE kA kB EA EB)) SE (tSort (TU n)).
  Proof.
    intros Hk. pose proof (sg_lvlT n Hk) as ->. rewrite (sg_sigE_T _ _ _ _ _ Hk). unfold Ele.
    apply eq_cE_mkT; [exact HG | exact sg_ty_SE | exact sg_ty_e0 | eapply T_lam; [exact sg_ty_SE | exact sg_ty_F] | exact sg_ty_c0].
  Qed.

  Lemma sg_D2 n x : ksig kA kB = kT n -> tty Γ x SE ->
    teq Γ (Elc (kT n) (sigE kA kB EA EB) x) (sg_SC kA kB EA EB (tFst x) (tSnd x)) (tSort (TU n)).
  Proof.
    intros Hk Hx. pose proof (sg_lvlT n Hk) as ->. rewrite (sg_sigE_T _ _ _ _ _ Hk). unfold Elc.
    eapply E_trans; [eapply C_app'; [apply eq_cC_mkT; [exact HG | exact sg_ty_SE | exact sg_ty_e0 | eapply T_lam; [exact sg_ty_SE | exact sg_ty_F] | exact sg_ty_c0] | apply E_refl, Hx | reflexivity] |].
    rewrite <- (sg_inst_F kA kB EA EB x). apply (E_beta Γ SE F (tSort (TU l)) x (TU l)); [exact sg_ty_SE | exact sg_ty_F | exact Hx].
  Qed.

  Lemma sg_ty_sigE_G n : ksig kA kB = kG n -> isT kA = false -> isT kB = false -> tty Γ (sigE kA kB EA EB) (codeTy (kG n)).
  Proof.
    intros Hk HtA HtB. assert (Hn : n = l) by (pose proof (sg_lvl kA kB) as H; rewrite Hk in H; exact H). subst n.
    rewrite (sg_sigE_G _ _ _ _ _ Hk). cbn [codeTy].
    assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
    assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
    apply ty_mkG; [exact HG | eapply sg_ty_SC; eauto |].
    eapply sg_ty_pairC; eauto; apply ty_errc; eauto. eapply sg_inst_code; eauto.
  Qed.

  Lemma sg_D2G n x : ksig kA kB = kG n -> isT kA = false -> isT kB = false ->
    teq Γ (Elc (kG n) (sigE kA kB EA EB) x) (sg_SC kA kB EA EB tTt tTt) (tSort (TU n)).
  Proof.
    intros Hk HtA HtB. assert (Hn : n = l) by (pose proof (sg_lvl kA kB) as H; rewrite Hk in H; exact H). subst n.
    rewrite (sg_sigE_G _ _ _ _ _ Hk). unfold Elc.
    assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
    assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
    apply eq_fst_mkG; [exact HG | eapply sg_ty_SC; eauto |].
    eapply sg_ty_pairC; eauto; apply ty_errc; eauto. eapply sg_inst_code; eauto.
  Qed.

  Section DecV.
    Context (CA CB : ttm) (HCA : tty Γ CA (PredTy kA EA))
      (HCB : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB (PredTy kB (tren rgc EB))).

    Lemma sg_body_T : tty (F :: SE :: Γ)
      (sg_SV kA kB (tren (plus 2) CA) (tren (upr (upr (plus 2))) CB) (tFst (tV 1)) (tFst (tV 0)) (tSnd (tV 1)) (tSnd (tV 0))) (tSort TS).
    Proof.
      assert (G2 : twf (F :: SE :: Γ)) by (eapply twf_cons; [exact sg_G1 | exact sg_ty_F]).
      assert (Hr : rok (plus 2) Γ (F :: SE :: Γ)) by exact (rok_plus2 F SE Γ).
      destruct (sg_shiftE _ _ _ kA kB EA EB G2 Hr HA HB) as [H1 H2].
      destruct (sg_shiftV _ _ _ kA kB EA EB CA CB G2 Hr HA HCA HCB) as [H3 H4].
      assert (Hv1 : tty (F :: SE :: Γ) (tV 1) (sg_SE kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB))).
      { replace (sg_SE kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB)) with (twk (twk SE)); [eapply T_var'; [exact G2 | reflexivity] |].
        unfold SE, twk. rewrite !sg_SE_ren, !tren_tren. f_equal; apply tren_ext; intros [|n]; reflexivity. }
      assert (Hv0 : tty (F :: SE :: Γ) (tV 0) (sg_SC kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB) (tFst (tV 1)) (tSnd (tV 1)))).
      { replace (sg_SC kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB) (tFst (tV 1)) (tSnd (tV 1))) with (twk F); [eapply T_var'; [exact G2 | reflexivity] |].
        unfold F, twk. rewrite !sg_SC_ren, !tren_tren. f_equal; apply tren_ext; intros [|n]; reflexivity. }
      eapply sg_ty_SV; [exact G2 | exact H1 | exact H2 | exact H3 | exact H4 | eapply sg_fst_SE, Hv1 | eapply sg_fst_SC, Hv0 |
                        eapply sg_snd_SE, Hv1 | eapply sg_snd_SC, Hv0].
    Qed.

    Lemma sg_ty_sigC_T n : ksig kA kB = kT n -> tty Γ (Translation.sigC kA kB CA CB) (PredTy (kT n) (sigE kA kB EA EB)).
    Proof.
      intros Hk. pose proof (sg_lvlT n Hk) as ->. rewrite (sg_sigE_T _ _ _ _ _ Hk), (sg_sigC_T _ _ _ _ _ Hk).
      eapply T_conv; [| apply E_sym, PredTy_mkT; [exact HG | exact sg_ty_SE | exact sg_ty_e0 | exact sg_ty_F | exact sg_ty_c0]].
      eapply T_lam; [exact sg_ty_SE |]. eapply T_lam; [exact sg_ty_F | exact sg_body_T].
    Qed.

    Lemma sg_DV n x y : ksig kA kB = kT n -> tty Γ x SE -> tty Γ y (sg_SC kA kB EA EB (tFst x) (tSnd x)) ->
      teq Γ (Elv (kT n) (Translation.sigC kA kB CA CB) x y) (sg_SV kA kB CA CB (tFst x) (tFst y) (tSnd x) (tSnd y)) (tSort TS).
    Proof.
      intros Hk Hx Hy. pose proof (sg_lvlT n Hk) as ->. rewrite (sg_sigC_T _ _ _ _ _ Hk). unfold Elv.
      rewrite <- (sg_inst_bodyT kA kB CA CB x y). apply (eq_beta2 Γ SE F _ (tSort TS) x y (TU l) (TU l));
        [exact HG | exact sg_ty_SE | exact sg_ty_F | exact sg_body_T | exact Hx | unfold F; rewrite sg_inst_F; exact Hy].
    Qed.

    Lemma sg_body_G : isT kA = false -> isT kB = false ->
      tty (sg_SC kA kB EA EB tTt tTt :: Γ) (sg_SV kA kB (twk CA) (tren (upr (upr S)) CB) tTt (tFst (tV 0)) tTt (tSnd (tV 0))) (tSort TS).
    Proof.
      intros HtA HtB.
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      assert (HS : tty Γ (sg_SC kA kB EA EB tTt tTt) (tSort (TU l))) by (eapply sg_ty_SC; eauto).
      assert (G1 : twf (sg_SC kA kB EA EB tTt tTt :: Γ)) by (eapply twf_cons; eauto).
      destruct (sg_shiftE _ _ _ kA kB EA EB G1 (rok_wk _ _) HA HB) as [H1 H2].
      destruct (sg_shiftV _ _ _ kA kB EA EB CA CB G1 (rok_wk _ _) HA HCA HCB) as [H3 H4].
      assert (Hv0 : tty (sg_SC kA kB EA EB tTt tTt :: Γ) (tV 0) (sg_SC kA kB (twk EA) (tren (upr S) EB) tTt tTt)).
      { replace (sg_SC kA kB (twk EA) (tren (upr S) EB) tTt tTt) with (twk (sg_SC kA kB EA EB tTt tTt)); [eapply T_var'; [exact G1 | reflexivity] |].
        unfold twk. rewrite sg_SC_ren. reflexivity. }
      eapply sg_ty_SV; [exact G1 | exact H1 | exact H2 | exact H3 | exact H4 | | eapply sg_fst_SC, Hv0 | | eapply sg_snd_SC, Hv0].
      - rewrite sg_Ele_nT by exact HtA. apply T_tt, G1.
      - rewrite sg_Ele_nT by exact HtB. apply T_tt, G1.
    Qed.

    Lemma sg_ty_sigC_G n : ksig kA kB = kG n -> isT kA = false -> isT kB = false ->
      tty Γ (Translation.sigC kA kB CA CB) (PredTy (kG n) (sigE kA kB EA EB)).
    Proof.
      intros Hk HtA HtB. assert (Hn : n = l) by (pose proof (sg_lvl kA kB) as H; rewrite Hk in H; exact H). subst n.
      rewrite (sg_sigE_G _ _ _ _ _ Hk), (sg_sigC_G _ _ _ _ _ Hk). cbn [PredTy].
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      assert (HS : tty Γ (sg_SC kA kB EA EB tTt tTt) (tSort (TU l))) by (eapply sg_ty_SC; eauto).
      assert (Hc : tty Γ (tPair (errc kA EA tTt) (errc kB (tinst EB tTt) tTt)) (sg_SC kA kB EA EB tTt tTt)).
      { eapply sg_ty_pairC; eauto; apply ty_errc; eauto. eapply sg_inst_code; eauto. }
      eapply T_conv; [eapply T_lam; [exact HS | apply sg_body_G; auto] |].
      apply (C_pi _ _ _ _ _ (TU l) (TU 0)); [exact HS | apply E_sym, eq_fst_mkG; auto |].
      apply E_refl, T_sortS. eapply twf_cons; eauto.
    Qed.

    Lemma sg_DVG n x y : ksig kA kB = kG n -> isT kA = false -> isT kB = false ->
      tty Γ y (sg_SC kA kB EA EB tTt tTt) ->
      teq Γ (Elv (kG n) (Translation.sigC kA kB CA CB) x y) (sg_SV kA kB CA CB tTt (tFst y) tTt (tSnd y)) (tSort TS).
    Proof.
      intros Hk HtA HtB Hy. rewrite (sg_sigC_G _ _ _ _ _ Hk). unfold Elv.
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      assert (HS : tty Γ (sg_SC kA kB EA EB tTt tTt) (tSort (TU l))) by (eapply sg_ty_SC; eauto).
      rewrite <- (sg_inst_bodyG kA kB CA CB y). apply (E_beta Γ (sg_SC kA kB EA EB tTt tTt) (sg_SV kA kB (twk CA) (tren (upr (upr S)) CB) tTt (tFst (tV 0)) tTt (tSnd (tV 0))) (tSort TS) y (TU l)); [exact HS | apply sg_body_G; auto | exact Hy].
    Qed.
  End DecV.
End Dec.

(** ** Components of pairs, by sort *)

Definition sg_fE (k : kind) (x : ttm) : ttm := if isT k then tFst x else tTt.
Definition sg_sE (k : kind) (x : ttm) : ttm := if isT k then tSnd x else tTt.
Definition sg_fC (k : kind) (y : ttm) : ttm := if isP k then tTt else tFst y.
Definition sg_sC (k : kind) (y : ttm) : ttm := if isP k then tTt else tSnd y.
Definition sg_pE (k : kind) (a b : ttm) : ttm := if isT k then tPair a b else tTt.
Definition sg_pC (k : kind) (a b : ttm) : ttm := if isP k then tTt else tPair a b.

Lemma sg_isP_A kA kB : isP kA = false -> isP (ksig kA kB) = false. Proof. destruct kA, kB; cbn; congruence. Qed.
Lemma sg_isP_B kA kB : isP kB = false -> isP (ksig kA kB) = false. Proof. destruct kA, kB; cbn; congruence. Qed.
Lemma sg_isT_A kA kB : isT kA = true -> exists n, ksig kA kB = kT n. Proof. destruct kA, kB; cbn; try discriminate; eauto. Qed.
Lemma sg_isT_B kA kB : isT kB = true -> exists n, ksig kA kB = kT n. Proof. destruct kA, kB; cbn; try discriminate; eauto. Qed.
Lemma sg_isT_S kA kB : isT (ksig kA kB) = true -> exists n, ksig kA kB = kT n. Proof. destruct kA, kB; cbn; try discriminate; eauto. Qed.
Lemma sg_P_inv kA kB : isP (ksig kA kB) = true -> kA = kP /\ kB = kP. Proof. destruct kA, kB; cbn; try discriminate; auto. Qed.
Lemma sg_Elc_P k X a : isP k = true -> Elc k X a = tUnit. Proof. destruct k; cbn; try discriminate; auto. Qed.
Lemma sg_Elc_nT k X a b : isT k = false -> Elc k X a = Elc k X b. Proof. destruct k; cbn; try discriminate; auto. Qed.

Section Alg.
  #[local] Set Default Proof Using "All".
  Context (Γ : list ttm) (kA kB : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB)).

  Let ks := ksig kA kB.
  Let X := sigE kA kB EA EB.

  Lemma sg_ty_sigE : tty Γ X (codeTy ks).
  Proof.
    unfold X, ks. destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]]; rewrite Hk.
    - apply sg_ty_sigE_T; auto.
    - apply sg_ty_sigE_G; auto.
    - rewrite sg_sigE_P. apply T_tt, HG.
  Qed.

  Lemma sg_xT n x : ksig kA kB = kT n -> tty Γ x (Ele (kT n) X) -> tty Γ x (sg_SE kA kB EA EB).
  Proof. intros Hk Hx. eapply T_conv; [exact Hx | apply sg_D1; auto]. Qed.

  Lemma sg_fE_eqT x : tty Γ x (sg_SE kA kB EA EB) -> teq Γ (tFst x) (sg_fE kA x) (Ele kA EA).
  Proof.
    intros Hx. pose proof (sg_fst_SE _ _ _ _ _ _ Hx) as H. unfold sg_fE. destruct (isT kA) eqn:Ht; [apply E_refl, H |].
    rewrite sg_Ele_nT in * by exact Ht. apply unit_eq; [exact H | apply T_tt, HG].
  Qed.

  Lemma sg_sE_eqT x : tty Γ x (sg_SE kA kB EA EB) -> teq Γ (tSnd x) (sg_sE kB x) (Ele kB (tinst EB (tFst x))).
  Proof.
    intros Hx. pose proof (sg_snd_SE _ _ _ _ _ _ Hx) as H. unfold sg_sE. destruct (isT kB) eqn:Ht; [apply E_refl, H |].
    rewrite sg_Ele_nT in * by exact Ht. apply unit_eq; [exact H | apply T_tt, HG].
  Qed.

  Lemma sg_fC_eq y a b : tty Γ y (sg_SC kA kB EA EB a b) -> teq Γ (tFst y) (sg_fC kA y) (Elc kA EA a).
  Proof.
    intros Hy. pose proof (sg_fst_SC _ _ _ _ _ _ _ _ Hy) as H. unfold sg_fC. destruct (isP kA) eqn:Hp; [| apply E_refl, H].
    rewrite sg_Elc_P in * by exact Hp. apply unit_eq; [exact H | apply T_tt, HG].
  Qed.

  Lemma sg_sC_eq y a b : tty Γ y (sg_SC kA kB EA EB a b) -> teq Γ (tSnd y) (sg_sC kB y) (Elc kB (tinst EB a) b).
  Proof.
    intros Hy. pose proof (sg_snd_SC _ _ _ _ _ _ _ _ Hy) as H. unfold sg_sC. destruct (isP kB) eqn:Hp; [| apply E_refl, H].
    rewrite sg_Elc_P in * by exact Hp. apply unit_eq; [exact H | apply T_tt, HG].
  Qed.

  Lemma sg_ty_fE x : tty Γ x (Ele ks X) -> tty Γ (sg_fE kA x) (Ele kA EA).
  Proof.
    intros Hx. unfold sg_fE. destruct (isT kA) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply T_tt, HG].
    destruct (sg_isT_A kA kB Ht) as [n Hk]. unfold ks in Hx. rewrite Hk in Hx. eapply sg_fst_SE, sg_xT; eauto.
  Qed.

  Lemma sg_ty_sE x : tty Γ x (Ele ks X) -> tty Γ (sg_sE kB x) (Ele kB (tinst EB (sg_fE kA x))).
  Proof.
    intros Hx. unfold sg_sE at 1. destruct (isT kB) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply T_tt, HG].
    destruct (sg_isT_B kA kB Ht) as [n Hk]. unfold ks in Hx. rewrite Hk in Hx. pose proof (sg_xT _ _ Hk Hx) as Hx'.
    eapply T_conv; [eapply sg_snd_SE, Hx' | apply eq_Ele; [exact HG | eapply sg_inst_eq; eauto; apply sg_fE_eqT, Hx']].
  Qed.

  Lemma sg_genC x : isP ks = false -> tty Γ x (Ele ks X) -> exists a1 b1,
    tty Γ a1 (Ele kA EA) /\ tty Γ b1 (Ele kB (tinst EB a1)) /\ teq Γ a1 (sg_fE kA x) (Ele kA EA) /\
    teq Γ b1 (sg_sE kB x) (Ele kB (tinst EB a1)) /\
    teq Γ (Elc ks X x) (sg_SC kA kB EA EB a1 b1) (tSort (TU (lvl ks))).
  Proof.
    intros Hp Hx. unfold ks, X in *. destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]].
    - rewrite Hk in *. pose proof (sg_xT _ _ Hk Hx) as Hx'. exists (tFst x), (tSnd x).
      split; [eapply sg_fst_SE, Hx' | split; [eapply sg_snd_SE, Hx' | split; [apply sg_fE_eqT, Hx' | split; [apply sg_sE_eqT, Hx' |]]]].
      apply sg_D2; auto.
    - rewrite Hk in *. exists tTt, tTt.
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      unfold sg_fE, sg_sE. rewrite HtA, HtB.
      split; [exact Ha | split; [exact Hb | split; [apply E_refl, Ha | split; [apply E_refl, Hb |]]]].
      apply sg_D2G; auto.
    - cbn in Hp. discriminate.
  Qed.

  Lemma sg_ty_fC x y : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> tty Γ (sg_fC kA y) (Elc kA EA (sg_fE kA x)).
  Proof.
    intros Hx Hy. destruct (isP kA) eqn:Hp; [unfold sg_fC; rewrite Hp, sg_Elc_P by exact Hp; apply T_tt, HG |].
    destruct (sg_genC x (sg_isP_A _ _ Hp) Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    assert (Hy' : tty Γ y (sg_SC kA kB EA EB a1 b1)) by (eapply T_conv; [exact Hy | exact H5]).
    unfold sg_fC. rewrite Hp. eapply T_conv; [eapply sg_fst_SC, Hy' | apply eq_Elc; [exact HG | apply E_refl, HA | exact H3]].
  Qed.

  Lemma sg_ty_sC x y : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) ->
    tty Γ (sg_sC kB y) (Elc kB (tinst EB (sg_fE kA x)) (sg_sE kB x)).
  Proof.
    intros Hx Hy. destruct (isP kB) eqn:Hp; [unfold sg_sC; rewrite Hp, sg_Elc_P by exact Hp; apply T_tt, HG |].
    destruct (sg_genC x (sg_isP_B _ _ Hp) Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    assert (Hy' : tty Γ y (sg_SC kA kB EA EB a1 b1)) by (eapply T_conv; [exact Hy | exact H5]).
    unfold sg_sC. rewrite Hp. eapply T_conv; [eapply sg_snd_SC, Hy' | apply eq_Elc; [exact HG | eapply sg_inst_eq; eauto | exact H4]].
  Qed.

  Lemma sg_ty_pE a b : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) -> tty Γ (sg_pE ks a b) (Ele ks X).
  Proof.
    intros Ha Hb. unfold sg_pE. destruct (isT ks) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply T_tt, HG].
    destruct (sg_isT_S kA kB Ht) as [n Hk]. unfold ks. rewrite Hk.
    eapply T_conv; [| apply E_sym, sg_D1; auto]. unfold sg_SE.
    eapply (T_pair _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | exact Ha |].
    unfold tinst at 1. rewrite Ele_sub. exact Hb.
  Qed.

  Lemma sg_beta1E a b : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) -> teq Γ (sg_fE kA (sg_pE ks a b)) a (Ele kA EA).
  Proof.
    intros Ha Hb. unfold sg_fE. destruct (isT kA) eqn:Ht.
    - destruct (sg_isT_A kA kB Ht) as [n Hk]. unfold sg_pE, ks. rewrite Hk. cbn [isT].
      eapply (E_fst _ _ (Ele kB EB) _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | exact Ha |].
      unfold tinst at 1. rewrite Ele_sub. exact Hb.
    - rewrite sg_Ele_nT in * by exact Ht. apply unit_eq; [apply T_tt, HG | exact Ha].
  Qed.

  Lemma sg_beta2E a b : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    teq Γ (sg_sE kB (sg_pE ks a b)) b (Ele kB (tinst EB a)).
  Proof.
    intros Ha Hb. unfold sg_sE. destruct (isT kB) eqn:Ht.
    - destruct (sg_isT_B kA kB Ht) as [n Hk]. unfold sg_pE, ks. rewrite Hk. cbn [isT].
      replace (Ele kB (tinst EB a)) with (tinst (Ele kB EB) a) by (unfold tinst; rewrite Ele_sub; reflexivity).
      eapply (E_snd _ (Ele kA EA) (Ele kB EB) _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | exact Ha |].
      unfold tinst at 1. rewrite Ele_sub. exact Hb.
    - rewrite sg_Ele_nT in * by exact Ht. apply unit_eq; [apply T_tt, HG | exact Hb].
  Qed.

  (** The contracted carrier of a pair. *)
  Lemma sg_pC_conv a b : isP ks = false -> tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    teq Γ (sg_SC kA kB EA EB a b) (Elc ks X (sg_pE ks a b)) (tSort (TU (lvl ks))).
  Proof.
    intros Hp Ha Hb. pose proof (sg_ty_pE a b Ha Hb) as Hx.
    destruct (sg_genC _ Hp Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    pose proof (sg_beta1E a b Ha Hb) as B1. pose proof (sg_beta2E a b Ha Hb) as B2.
    assert (Q1 : teq Γ a a1 (Ele kA EA)) by (apply E_sym; eapply E_trans; [exact H3 | exact B1]).
    assert (Hc : teq Γ (Ele kB (tinst EB a)) (Ele kB (tinst EB a1)) (tSort (TU (lvl kB)))).
    { apply eq_Ele; [exact HG | eapply sg_inst_eq; eauto]. }
    assert (Q2 : teq Γ b b1 (Ele kB (tinst EB a))).
    { apply E_sym. eapply E_trans; [eapply E_conv; [exact H4 | apply E_sym, Hc] | exact B2]. }
    apply E_sym. eapply E_trans; [exact H5 |].
    replace (lvl ks) with (max (lvl kA) (lvl kB)) by (symmetry; apply sg_lvl).
    apply E_sym. eapply sg_eq_SC; eauto.
  Qed.

  Lemma sg_ty_pC a b ca cb : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ ca (Elc kA EA a) -> tty Γ cb (Elc kB (tinst EB a) b) ->
    tty Γ (sg_pC ks ca cb) (Elc ks X (sg_pE ks a b)).
  Proof.
    intros Ha Hb Hca Hcb. unfold sg_pC at 1. destruct (isP ks) eqn:Hp; [rewrite sg_Elc_P by exact Hp; apply T_tt, HG |].
    eapply T_conv; [eapply sg_ty_pairC; eauto | apply sg_pC_conv; auto].
  Qed.

  Lemma sg_beta1C a b ca cb : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ ca (Elc kA EA a) -> tty Γ cb (Elc kB (tinst EB a) b) ->
    teq Γ (sg_fC kA (sg_pC ks ca cb)) ca (Elc kA EA a).
  Proof.
    intros Ha Hb Hca Hcb. unfold sg_fC. destruct (isP kA) eqn:Hp.
    - rewrite sg_Elc_P in * by exact Hp. apply unit_eq; [apply T_tt, HG | exact Hca].
    - unfold sg_pC, ks. rewrite (sg_isP_A _ _ Hp).
      eapply (E_fst _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; auto | | exact Hca | rewrite tinst_twk; exact Hcb].
      eapply T_wk'; [apply ty_Elc; [auto | eapply sg_inst_code; eauto | auto] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Lemma sg_beta2C a b ca cb : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ ca (Elc kA EA a) -> tty Γ cb (Elc kB (tinst EB a) b) ->
    teq Γ (sg_sC kB (sg_pC ks ca cb)) cb (Elc kB (tinst EB a) b).
  Proof.
    intros Ha Hb Hca Hcb. unfold sg_sC. destruct (isP kB) eqn:Hp.
    - rewrite sg_Elc_P in * by exact Hp. apply unit_eq; [apply T_tt, HG | exact Hcb].
    - unfold sg_pC, ks. rewrite (sg_isP_B _ _ Hp).
      rewrite <- (tinst_twk (Elc kB (tinst EB a) b) ca).
      eapply (E_snd _ (Elc kA EA a) _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Elc; auto | | exact Hca | rewrite tinst_twk; exact Hcb].
      eapply T_wk'; [apply ty_Elc; [auto | eapply sg_inst_code; eauto | auto] | apply ty_Elc; eauto | reflexivity].
  Qed.

  Lemma sg_etaE x : tty Γ x (Ele ks X) -> teq Γ x (sg_pE ks (sg_fE kA x) (sg_sE kB x)) (Ele ks X).
  Proof.
    intros Hx. unfold sg_pE at 1. destruct (isT ks) eqn:Ht; [| rewrite sg_Ele_nT in * by exact Ht; apply unit_eq; [exact Hx | apply T_tt, HG]].
    destruct (sg_isT_S kA kB Ht) as [n Hk]. unfold ks in *. rewrite Hk in *. pose proof (sg_xT _ _ Hk Hx) as Hx'.
    eapply E_conv; [| apply E_sym, sg_D1; auto].
    eapply E_trans; [apply E_sig_eta, Hx' |]. unfold sg_SE.
    eapply (C_pair _ _ _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | apply sg_fE_eqT, Hx' |].
    unfold tinst at 1. rewrite Ele_sub. apply sg_sE_eqT, Hx'.
  Qed.

  Lemma sg_etaC x y : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) ->
    teq Γ y (sg_pC ks (sg_fC kA y) (sg_sC kB y)) (Elc ks X x).
  Proof.
    intros Hx Hy. unfold sg_pC at 1. destruct (isP ks) eqn:Hp; [rewrite sg_Elc_P in * by exact Hp; apply unit_eq; [exact Hy | apply T_tt, HG] |].
    destruct (sg_genC x Hp Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    assert (Hy' : tty Γ y (sg_SC kA kB EA EB a1 b1)) by (eapply T_conv; [exact Hy | exact H5]).
    eapply E_conv; [| apply E_sym, H5].
    eapply E_trans; [apply E_sig_eta, Hy' |].
    eapply sg_eq_pairC; [exact HG | exact HA | exact HB | exact H1 | exact H2 | eapply sg_fC_eq, Hy' | eapply sg_sC_eq, Hy'].
  Qed.

  Lemma sg_cong_fE x x' : tty Γ x (Ele ks X) -> teq Γ x x' (Ele ks X) -> teq Γ (sg_fE kA x) (sg_fE kA x') (Ele kA EA).
  Proof.
    intros Hx Q. unfold sg_fE. destruct (isT kA) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply E_refl, T_tt, HG].
    destruct (sg_isT_A kA kB Ht) as [n Hk]. unfold ks in *. rewrite Hk in *.
    eapply C_fst'; [eapply E_conv; [exact Q | apply sg_D1; auto] | reflexivity].
  Qed.

  Lemma sg_cong_sE x x' : tty Γ x (Ele ks X) -> teq Γ x x' (Ele ks X) ->
    teq Γ (sg_sE kB x) (sg_sE kB x') (Ele kB (tinst EB (sg_fE kA x))).
  Proof.
    intros Hx Q. unfold sg_sE. destruct (isT kB) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply E_refl, T_tt, HG].
    destruct (sg_isT_B kA kB Ht) as [n Hk]. unfold ks in *. rewrite Hk in *. pose proof (sg_xT _ _ Hk Hx) as Hx'.
    eapply E_conv; [eapply C_snd'; [eapply E_conv; [exact Q | apply sg_D1; auto] | reflexivity] |].
    unfold tinst at 1. rewrite Ele_sub. fold (tinst EB (tFst x)).
    apply eq_Ele; [exact HG | eapply sg_inst_eq; eauto; apply sg_fE_eqT, Hx'].
  Qed.

  Lemma sg_cong_fC x y y' : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> teq Γ y y' (Elc ks X x) ->
    teq Γ (sg_fC kA y) (sg_fC kA y') (Elc kA EA (sg_fE kA x)).
  Proof.
    intros Hx Hy Q. unfold sg_fC. destruct (isP kA) eqn:Hp; [rewrite sg_Elc_P by exact Hp; apply E_refl, T_tt, HG |].
    destruct (sg_genC x (sg_isP_A _ _ Hp) Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    eapply E_conv; [eapply C_fst'; [eapply E_conv; [exact Q | exact H5] | reflexivity] |].
    apply eq_Elc; [exact HG | apply E_refl, HA | exact H3].
  Qed.

  Lemma sg_cong_sC x y y' : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> teq Γ y y' (Elc ks X x) ->
    teq Γ (sg_sC kB y) (sg_sC kB y') (Elc kB (tinst EB (sg_fE kA x)) (sg_sE kB x)).
  Proof.
    intros Hx Hy Q. unfold sg_sC. destruct (isP kB) eqn:Hp; [rewrite sg_Elc_P by exact Hp; apply E_refl, T_tt, HG |].
    destruct (sg_genC x (sg_isP_B _ _ Hp) Hx) as (a1 & b1 & H1 & H2 & H3 & H4 & H5).
    eapply E_conv; [eapply C_snd'; [eapply E_conv; [exact Q | exact H5] | apply tinst_twk] |].
    apply eq_Elc; [exact HG | eapply sg_inst_eq; eauto | exact H4].
  Qed.

  Lemma sg_cong_pE a a' b b' : tty Γ a (Ele kA EA) -> teq Γ a a' (Ele kA EA) ->
    tty Γ b (Ele kB (tinst EB a)) -> teq Γ b b' (Ele kB (tinst EB a)) ->
    teq Γ (sg_pE ks a b) (sg_pE ks a' b') (Ele ks X).
  Proof.
    intros Ha Qa Hb Qb. unfold sg_pE. destruct (isT ks) eqn:Ht; [| rewrite sg_Ele_nT by exact Ht; apply E_refl, T_tt, HG].
    destruct (sg_isT_S kA kB Ht) as [n Hk]. unfold ks. rewrite Hk.
    eapply E_conv; [| apply E_sym, sg_D1; auto]. unfold sg_SE.
    eapply (C_pair _ _ _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | exact Qa |].
    unfold tinst at 1. rewrite Ele_sub. exact Qb.
  Qed.

  Lemma sg_cong_pC a b ca ca' cb cb' : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    teq Γ ca ca' (Elc kA EA a) -> teq Γ cb cb' (Elc kB (tinst EB a) b) ->
    teq Γ (sg_pC ks ca cb) (sg_pC ks ca' cb') (Elc ks X (sg_pE ks a b)).
  Proof.
    intros Ha Hb Qa Qb. unfold sg_pC. destruct (isP ks) eqn:Hp; [rewrite sg_Elc_P by exact Hp; apply E_refl, T_tt, HG |].
    eapply E_conv; [eapply sg_eq_pairC; eauto | apply sg_pC_conv; auto].
  Qed.
End Alg.

Section AlgV.
  #[local] Set Default Proof Using "All".
  Context (Γ : list ttm) (kA kB : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB))
    (CA CB : ttm) (HCA : tty Γ CA (PredTy kA EA))
    (HCB : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB (PredTy kB (tren rgc EB))).

  Let ks := ksig kA kB.
  Let X := sigE kA kB EA EB.
  Let Y := Translation.sigC kA kB CA CB.

  Lemma sg_ty_sigC : tty Γ Y (PredTy ks X).
  Proof.
    unfold X, Y, ks. destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]]; rewrite Hk.
    - apply sg_ty_sigC_T; auto.
    - apply sg_ty_sigC_G; auto.
    - rewrite sg_sigC_P. cbn [PredTy]. eapply sg_ty_SV; eauto; apply T_tt, HG.
  Qed.

  Lemma sg_genV x y : isP ks = false -> tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> exists a1 b1,
    tty Γ a1 (Ele kA EA) /\ tty Γ b1 (Ele kB (tinst EB a1)) /\ teq Γ a1 (sg_fE kA x) (Ele kA EA) /\
    teq Γ b1 (sg_sE kB x) (Ele kB (tinst EB a1)) /\ tty Γ y (sg_SC kA kB EA EB a1 b1) /\
    teq Γ (Elv ks Y x y) (sg_SV kA kB CA CB a1 (tFst y) b1 (tSnd y)) (tSort TS).
  Proof.
    intros Hp Hx Hy. unfold ks, X, Y in *. destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]].
    - rewrite Hk in *. pose proof (sg_xT _ _ _ _ _ HG HA HB _ _ Hk Hx) as Hx'. exists (tFst x), (tSnd x).
      assert (Hy' : tty Γ y (sg_SC kA kB EA EB (tFst x) (tSnd x))) by (eapply T_conv; [exact Hy | apply sg_D2; auto]).
      split; [eapply sg_fst_SE, Hx' | split; [eapply sg_snd_SE, Hx' | split; [eapply sg_fE_eqT; eauto | split; [eapply sg_sE_eqT; eauto | split; [exact Hy' |]]]]].
      eapply sg_DV; [exact HG | exact HA | exact HB | exact HCA | exact HCB | exact Hk | exact Hx' | exact Hy'].
    - rewrite Hk in *. exists tTt, tTt.
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      assert (Hy' : tty Γ y (sg_SC kA kB EA EB tTt tTt)) by (eapply T_conv; [exact Hy | apply sg_D2G; auto]).
      unfold sg_fE, sg_sE. rewrite HtA, HtB.
      split; [exact Ha | split; [exact Hb | split; [apply E_refl, Ha | split; [apply E_refl, Hb | split; [exact Hy' |]]]]].
      eapply sg_DVG; [exact HG | exact HA | exact HB | exact HCA | exact HCB | exact Hk | exact HtA | exact HtB | exact Hy'].
    - cbn in Hp. discriminate.
  Qed.

  Lemma sg_ty_fV x y v : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> tty Γ v (Elv ks Y x y) ->
    tty Γ (tFst v) (Elv kA CA (sg_fE kA x) (sg_fC kA y)).
  Proof.
    intros Hx Hy Hv. destruct (isP ks) eqn:Hp.
    - unfold ks, Y in *. destruct (sg_P_inv _ _ Hp) as [-> ->]. cbn [Elv ksig] in Hv. rewrite sg_sigC_P in Hv.
      cbn. eapply sg_fst_SV in Hv. exact Hv.
    - destruct (sg_genV x y Hp Hx Hy) as (a1 & b1 & H1 & H2 & H3 & H4 & Hy' & H5).
      eapply T_conv; [eapply sg_fst_SV; eapply T_conv; [exact Hv | exact H5] |].
      eapply eq_Elv; [apply E_refl, HCA | exact H3 | eapply sg_fC_eq; eauto].
  Qed.

  Lemma sg_ty_sV x y v : tty Γ x (Ele ks X) -> tty Γ y (Elc ks X x) -> tty Γ v (Elv ks Y x y) ->
    tty Γ (tSnd v) (Elv kB (tinst2 CB (sg_fE kA x) (sg_fC kA y)) (sg_sE kB x) (sg_sC kB y)).
  Proof.
    intros Hx Hy Hv. destruct (isP ks) eqn:Hp.
    - unfold ks, Y in *. destruct (sg_P_inv _ _ Hp) as [-> ->]. cbn [Elv ksig] in Hv. rewrite sg_sigC_P in Hv.
      cbn. eapply sg_snd_SV in Hv. exact Hv.
    - destruct (sg_genV x y Hp Hx Hy) as (a1 & b1 & H1 & H2 & H3 & H4 & Hy' & H5).
      eapply T_conv; [eapply sg_snd_SV; eapply T_conv; [exact Hv | exact H5] |].
      eapply eq_Elv; [| exact H4 | eapply sg_sC_eq; eauto].
      eapply sg_eq_inst2; eauto.
      + eapply sg_ty_fE; eauto.
      + eapply sg_fst_SC; eauto.
      + eapply sg_ty_fC; eauto.
      + eapply sg_fC_eq; eauto.
  Qed.

  Lemma sg_ab_eq a b a1 b1 : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) -> tty Γ a1 (Ele kA EA) ->
    teq Γ a1 (sg_fE kA (sg_pE ks a b)) (Ele kA EA) -> teq Γ b1 (sg_sE kB (sg_pE ks a b)) (Ele kB (tinst EB a1)) ->
    teq Γ a a1 (Ele kA EA) /\ teq Γ b b1 (Ele kB (tinst EB a)).
  Proof.
    intros Ha Hb Ha1 H3 H4.
    pose proof (sg_beta1E _ _ _ _ _ HG HA HB a b Ha Hb) as B1. pose proof (sg_beta2E _ _ _ _ _ HG HA HB a b Ha Hb) as B2.
    assert (Q1 : teq Γ a a1 (Ele kA EA)) by (apply E_sym; eapply E_trans; [exact H3 | exact B1]).
    split; [exact Q1 |].
    assert (Hc : teq Γ (Ele kB (tinst EB a)) (Ele kB (tinst EB a1)) (tSort (TU (lvl kB)))).
    { apply eq_Ele; [exact HG | eapply sg_inst_eq; eauto]. }
    apply E_sym. eapply E_trans; [eapply E_conv; [exact H4 | apply E_sym, Hc] | exact B2].
  Qed.

  Lemma sg_ty_pV a b ca cb va vb : tty Γ a (Ele kA EA) -> tty Γ b (Ele kB (tinst EB a)) ->
    tty Γ ca (Elc kA EA a) -> tty Γ cb (Elc kB (tinst EB a) b) ->
    tty Γ va (Elv kA CA a ca) -> tty Γ vb (Elv kB (tinst2 CB a ca) b cb) ->
    tty Γ (tPair va vb) (Elv ks Y (sg_pE ks a b) (sg_pC ks ca cb)).
  Proof.
    intros Ha Hb Hca Hcb Hva Hvb. pose proof (sg_ty_pairV _ _ _ _ _ HG HA HB _ _ HCA HCB _ _ _ _ _ _ Ha Hca Hb Hcb Hva Hvb) as HP.
    destruct (isP ks) eqn:Hp.
    - unfold ks, Y in *. destruct (sg_P_inv _ _ Hp) as [-> ->]. cbn [Elv ksig sg_pE sg_pC isT isP]. rewrite sg_sigC_P.
      cbn [Ele Elc] in *.
      eapply T_conv; [exact HP |].
      eapply sg_eq_SV; eauto; try (apply T_tt, HG); try (apply unit_eq; auto; apply T_tt, HG).
    - pose proof (sg_ty_pE _ _ _ _ _ HG HA HB a b Ha Hb) as Hx. pose proof (sg_ty_pC _ _ _ _ _ HG HA HB a b ca cb Ha Hb Hca Hcb) as Hy.
      fold ks X in Hx, Hy.
      destruct (sg_genV _ _ Hp Hx Hy) as (a1 & b1 & H1 & H2 & H3 & H4 & Hy' & H5).
      destruct (sg_ab_eq a b a1 b1 Ha Hb H1 H3 H4) as [Q1 Q2].
      eapply T_conv; [exact HP | apply E_sym; eapply E_trans; [exact H5 | apply E_sym]].
      unfold sg_pC in Hy' |- *. rewrite Hp in Hy' |- *.
      assert (HSab : tty Γ (Elc kA EA a) (tSort (TU (lvl kA)))) by (apply ty_Elc; auto).
      assert (HSb : tty (Elc kA EA a :: Γ) (twk (Elc kB (tinst EB a) b)) (tSort (TU (lvl kB)))).
      { eapply T_wk'; [apply ty_Elc; [auto | eapply sg_inst_code; eauto | auto] | exact HSab | reflexivity]. }
      eapply sg_eq_SV; eauto.
      + eapply sg_fst_SC; eauto.
      + apply E_sym. eapply (E_fst _ _ _ _ _ (lvl kA) (TU (lvl kB))); [exact HSab | exact HSb | exact Hca | rewrite tinst_twk; exact Hcb].
      + apply E_sym. rewrite <- (tinst_twk (Elc kB (tinst EB a) b) ca).
        eapply (E_snd _ (Elc kA EA a) _ _ _ (lvl kA) (TU (lvl kB))); [exact HSab | exact HSb | exact Hca | rewrite tinst_twk; exact Hcb].
  Qed.
End AlgV.

(** ** The layers of the Σ-constructs *)

Lemma sg_Ec_sig kA kB A B : Ec (tsig kA kB A B) = sigE kA kB (Ec A) (tren (upr ece) (E B)).
Proof. unfold Ec at 1. cbn [E]. apply sigE_ren. Qed.
Lemma sg_Ev_sig kA kB A B : Ev (tsig kA kB A B) = sigE kA kB (Ev A) (tren (upr eve) (E B)).
Proof. unfold Ev at 1. cbn [E]. apply sigE_ren. Qed.
Lemma sg_Cv_sig kA kB A B : Cv (tsig kA kB A B) = Translation.sigC kA kB (Cv A) (tren (upr (upr evc)) (C B)).
Proof. unfold Cv at 1. cbn [C]. apply sigC_ren. Qed.
Lemma sg_Ec_pair kA kB a b : Ec (tpair kA kB a b) = sg_pE (ksig kA kB) (Ec a) (Ec b).
Proof. unfold Ec, sg_pE. cbn [E]. destruct (isT (ksig kA kB)); reflexivity. Qed.
Lemma sg_Ev_pair kA kB a b : Ev (tpair kA kB a b) = sg_pE (ksig kA kB) (Ev a) (Ev b).
Proof. unfold Ev, sg_pE. cbn [E]. destruct (isT (ksig kA kB)); reflexivity. Qed.
Lemma sg_Cv_pair kA kB a b : Cv (tpair kA kB a b) = sg_pC (ksig kA kB) (Cv a) (Cv b).
Proof. unfold Cv, sg_pC. cbn [C]. destruct (isP (ksig kA kB)); reflexivity. Qed.
Lemma sg_Ec_fst kA kB p : Ec (tfst kA kB p) = sg_fE kA (Ec p).
Proof. unfold Ec, sg_fE. cbn [E]. destruct (isT kA); reflexivity. Qed.
Lemma sg_Ev_fst kA kB p : Ev (tfst kA kB p) = sg_fE kA (Ev p).
Proof. unfold Ev, sg_fE. cbn [E]. destruct (isT kA); reflexivity. Qed.
Lemma sg_Cv_fst kA kB p : Cv (tfst kA kB p) = sg_fC kA (Cv p).
Proof. unfold Cv, sg_fC. cbn [C]. destruct (isP kA); reflexivity. Qed.
Lemma sg_Ec_snd kA kB p : Ec (tsnd kA kB p) = sg_sE kB (Ec p).
Proof. unfold Ec, sg_sE. cbn [E]. destruct (isT kB); reflexivity. Qed.
Lemma sg_Ev_snd kA kB p : Ev (tsnd kA kB p) = sg_sE kB (Ev p).
Proof. unfold Ev, sg_sE. cbn [E]. destruct (isT kB); reflexivity. Qed.
Lemma sg_Cv_snd kA kB p : Cv (tsnd kA kB p) = sg_sC kB (Cv p).
Proof. unfold Cv, sg_sC. cbn [C]. destruct (isP kB); reflexivity. Qed.

Lemma sg_Ev_inst1 B a : Ev (inst1 B a) = tinst (tren (upr eve) (E B)) (Ev a).
Proof. unfold Ev at 1. rewrite E_inst1. unfold tinst. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sg_Cv_inst1 B a : Cv (inst1 B a) = tinst2 (tren (upr (upr evc)) (C B)) (Ev a) (Cv a).
Proof.
  unfold Cv at 1. rewrite C_inst1. unfold tinst2. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
  intros [|[|n]]; cbn; [reflexivity | apply Cv_Ec | reflexivity].
Qed.

(** ** The hypotheses of the target lemmas, in each layer *)

Lemma sg_layerC q G A B kA kB : 1 <= q -> Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  twf (ctxC G) /\ tty (ctxC G) (Ec A) (codeTy kA) /\ tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB).
Proof.
  intros Hq HW [EA _] [EB _]. destruct HW as (_ & HwC & _). specialize (HwC Hq).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  split; [exact HwC | split; [exact EcA | apply ty_EB_C; [apply twf_extE; auto | exact EB]]].
Qed.

Lemma sg_layerCP q G A B kA kB : 2 <= q -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  tty (ctxC G) (C A) (PredTy kA (Ec A)) /\
  tty (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G) (C B) (PredTy kB (tren rgc (tren (upr ece) (E B)))).
Proof.
  intros Hq [_ CA] [_ CB]. split; [apply CA, Hq |]. specialize (CB Hq). cbn [ctxC] in CB. rewrite <- Ec_rgc. exact CB.
Qed.

Lemma sg_layerV q G A B kA kB : 2 <= q -> Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  twf (ctxV G) /\ tty (ctxV G) (Ev A) (codeTy kA) /\ tty (Ele kA (Ev A) :: ctxV G) (tren (upr eve) (E B)) (codeTy kB) /\
  tty (ctxV G) (Cv A) (PredTy kA (Ev A)) /\
  tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (tren (upr (upr evc)) (C B)) (PredTy kB (tren rgc (tren (upr eve) (E B)))).
Proof.
  intros Hq HW [EA CA] [EB CB]. destruct HW as (_ & _ & HwV & _). specialize (HwV Hq).
  assert (EvA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
  split; [exact HwV | split; [exact EvA | split; [| split]]].
  - eapply ty_ren'; [apply twf_extE; auto | apply rok_E_bindV | exact EB | apply codeTy_ren].
  - apply vC_pred; [auto | apply CA; lia].
  - eapply ty_ren'; [apply twf_extC; auto | apply rok_V_bind | apply CB; lia |]. rewrite PredTy_ren, uuevc_Ec. reflexivity.
Qed.

(** ** Formation, pairs and projections at a phase *)

Lemma sg_sig_Vty q G A B kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  Vty q G (tsig kA kB A B) (ksig kA kB).
Proof.
  intros HW VA VB. split.
  - cbn [E]. eapply sg_ty_sigE; [destruct HW as (H & _); exact H | exact (proj1 VA) | exact (proj1 VB)].
  - intros Hq2. destruct (sg_layerC q G A B kA kB ltac:(lia) HW VA VB) as (HwC & EcA & EB').
    destruct (sg_layerCP q G A B kA kB Hq2 VA VB) as (CA & CB).
    rewrite sg_Ec_sig. cbn [C]. eapply sg_ty_sigC; eauto.
Qed.

Lemma sg_pair_body q G A B a b kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  Tbody q G a A kA -> Tbody q G b (inst1 B a) kB -> Tbody q G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros HW VA VB (_ & Ea & Ca & Va) (_ & Eb & Cb & Vb).
  split; [apply sg_sig_Vty; auto | split; [| split]].
  - change (E (tpair kA kB a b)) with (sg_pE (ksig kA kB) (E a) (E b)). change (E (tsig kA kB A B)) with (sigE kA kB (E A) (E B)).
    rewrite E_inst1 in Eb. eapply sg_ty_pE; [destruct HW as (H & _); exact H | exact (proj1 VA) | exact (proj1 VB) | exact Ea | exact Eb].
  - intros Hq1. destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    specialize (Ca Hq1). specialize (Cb Hq1). pose proof (eC_ty G a A kA HwC Ea) as Eca. pose proof (eC_ty G b _ kB HwC Eb) as Ecb.
    rewrite Ec_inst1' in Ecb, Cb.
    rewrite sg_Ec_sig, sg_Ec_pair. change (C (tpair kA kB a b)) with (sg_pC (ksig kA kB) (C a) (C b)).
    eapply sg_ty_pC; eauto.
  - intros Hq2. destruct (sg_layerV q G A B kA kB Hq2 HW VA VB) as (HwV & EvA & EB3 & CvA & CB3).
    specialize (Va Hq2). specialize (Vb Hq2). specialize (Ca ltac:(lia)). specialize (Cb ltac:(lia)).
    pose proof (eV_ty G a A kA HwV Ea) as Eva. pose proof (eV_ty G b _ kB HwV Eb) as Evb.
    pose proof (vC_ty G a A kA HwV Ca) as Cva. pose proof (vC_ty G b _ kB HwV Cb) as Cvb.
    rewrite sg_Ev_inst1 in Evb, Cvb. rewrite sg_Cv_inst1 in Vb.
    rewrite sg_Cv_sig, sg_Ev_pair, sg_Cv_pair. change (V (tpair kA kB a b)) with (tPair (V a) (V b)).
    eapply sg_ty_pV; eauto.
Qed.

Lemma sg_fst_body q G A B p kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  Tbody q G p (tsig kA kB A B) (ksig kA kB) -> Tbody q G (tfst kA kB p) A kA.
Proof.
  intros HW VA VB (_ & Ep & Cp & Vp). split; [exact VA | split; [| split]].
  - change (E (tfst kA kB p)) with (sg_fE kA (E p)).
    eapply sg_ty_fE; [destruct HW as (H & _); exact H | exact (proj1 VA) | exact (proj1 VB) | exact Ep].
  - intros Hq1. destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    specialize (Cp Hq1). pose proof (eC_ty G p _ _ HwC Ep) as Ecp. rewrite sg_Ec_sig in Ecp, Cp.
    rewrite sg_Ec_fst. change (C (tfst kA kB p)) with (sg_fC kA (C p)). eapply sg_ty_fC; eauto.
  - intros Hq2. destruct (sg_layerV q G A B kA kB Hq2 HW VA VB) as (HwV & EvA & EB3 & CvA & CB3).
    specialize (Vp Hq2). specialize (Cp ltac:(lia)).
    pose proof (eV_ty G p _ _ HwV Ep) as Evp. pose proof (vC_ty G p _ _ HwV Cp) as Cvp.
    rewrite sg_Ev_sig in Evp, Cvp. rewrite sg_Cv_sig in Vp.
    rewrite sg_Ev_fst, sg_Cv_fst. change (V (tfst kA kB p)) with (tFst (V p)). eapply sg_ty_fV; eauto.
Qed.

Lemma sg_snd_body q G A B p kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  Tbody q G p (tsig kA kB A B) (ksig kA kB) -> Tbody q G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Proof.
  intros HW VA VB Tp. pose proof (sg_fst_body q G A B p kA kB HW VA VB Tp) as (_ & Ef & Cf & _).
  destruct Tp as (_ & Ep & Cp & Vp). split; [eapply Vty_inst1; eauto | split; [| split]].
  - change (E (tsnd kA kB p)) with (sg_sE kB (E p)). rewrite E_inst1. change (E (tfst kA kB p)) with (sg_fE kA (E p)).
    eapply sg_ty_sE; [destruct HW as (H & _); exact H | exact (proj1 VA) | exact (proj1 VB) | exact Ep].
  - intros Hq1. destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    specialize (Cp Hq1). pose proof (eC_ty G p _ _ HwC Ep) as Ecp. rewrite sg_Ec_sig in Ecp, Cp.
    rewrite Ec_inst1', sg_Ec_fst, sg_Ec_snd. change (C (tsnd kA kB p)) with (sg_sC kB (C p)). eapply sg_ty_sC; eauto.
  - intros Hq2. destruct (sg_layerV q G A B kA kB Hq2 HW VA VB) as (HwV & EvA & EB3 & CvA & CB3).
    specialize (Vp Hq2). specialize (Cp ltac:(lia)).
    pose proof (eV_ty G p _ _ HwV Ep) as Evp. pose proof (vC_ty G p _ _ HwV Cp) as Cvp.
    rewrite sg_Ev_sig in Evp, Cvp. rewrite sg_Cv_sig in Vp.
    rewrite sg_Cv_inst1, sg_Ev_fst, sg_Cv_fst, sg_Ev_snd, sg_Cv_snd. change (V (tsnd kA kB p)) with (tSnd (V p)).
    eapply sg_ty_sV; eauto.
Qed.

Lemma sr_sigform G A B kA kB :
  Ptyp G A (tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (tsort kB) (usort kB) ->
  Ptyp G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _).
  assert (VA : Vty q G A kA) by (apply Vty_code; auto; intros; apply HA2; lia).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IH2 q Hq HW1) as (_ & HB1 & HB2 & _).
  assert (VB : Vty q (evar A kA :: G) B kB) by (apply Vty_code; auto; intros; apply HB2; lia).
  apply s_code; [exact HW | exact (proj1 (sg_sig_Vty q G A B kA kB HW VA VB)) | | reflexivity].
  intros Hq1. destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
  assert (CA : tty (ctxC G) (C A) (PredTy kA (Ec A))) by (eapply pred_of; [exact HW | exact Hq1 | exact (proj1 VA) | apply HA2, Hq1]).
  assert (CB : tty (ctxC (evar A kA :: G)) (C B) (PredTy kB (Ec B))) by (eapply pred_of; [exact HW1 | exact Hq1 | exact (proj1 VB) | apply HB2, Hq1]).
  cbn [ctxC] in CB. rewrite (Ec_rgc B) in CB.
  rewrite sg_Ec_sig. cbn [C]. eapply sg_ty_sigC; eauto.
Qed.

Lemma sr_pair G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptyp G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros IHA IHB IHa IHb q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  apply sg_pair_body; auto.
Qed.

Lemma sr_fst G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptyp G (tfst kA kB p) A kA.
Proof.
  intros IHp IHA IHB q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  eapply sg_fst_body; eauto.
Qed.

Lemma sr_snd G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptyp G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Proof.
  intros IHp IHA IHB q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  eapply sg_snd_body; eauto.
Qed.

Lemma sr_sig_beta1 G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptmeq G (tfst kA kB (tpair kA kB a b)) a A kA.
Proof.
  intros IHA IHB IHa IHb q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  pose proof (IHa q Hq HW) as Ta. pose proof (IHb q Hq HW) as Tb.
  pose proof (sg_fst_body q G A B _ kA kB HW VA VB (sg_pair_body q G A B a b kA kB HW VA VB Ta Tb)) as (_ & Ef & Cf & _).
  destruct Ta as (_ & Ea & Ca & _). destruct Tb as (_ & Eb & Cb & _).
  pose proof HW as (HwE & _). rewrite E_inst1 in Eb.
  assert (HE : teq (ctxE G) (E (tfst kA kB (tpair kA kB a b))) (E a) (Ele kA (E A))).
  { change (E (tfst kA kB (tpair kA kB a b))) with (sg_fE kA (sg_pE (ksig kA kB) (E a) (E b))).
    eapply sg_beta1E; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ea | exact Eb]. }
  split; [exact VA | split; [split; [exact Ef | split; [exact Ea | exact HE]] |]].
  intros Hq1. split; [apply Cf, Hq1 | split; [apply Ca, Hq1 |]].
  destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
  pose proof (eC_ty G a A kA HwC Ea) as Eca. pose proof (eC_ty G b (inst1 B a) kB HwC ltac:(rewrite E_inst1; exact Eb)) as Ecb.
  specialize (Cb Hq1). specialize (Ca Hq1).
  rewrite Ec_inst1' in Ecb, Cb.
  eapply E_conv; [| apply E_sym; eapply convC; [exact HW | exact Hq1 | exact VA | exact HE | exact Ef]].
  change (C (tfst kA kB (tpair kA kB a b))) with (sg_fC kA (sg_pC (ksig kA kB) (C a) (C b))).
  eapply sg_beta1C; eauto.
Qed.

Lemma sr_sig_beta2 G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptmeq G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB.
Proof.
  intros IHA IHB IHa IHb q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  pose proof (IHa q Hq HW) as Ta. pose proof (IHb q Hq HW) as Tb.
  pose proof (sg_snd_body q G A B _ kA kB HW VA VB (sg_pair_body q G A B a b kA kB HW VA VB Ta Tb)) as (_ & Es & Cs & _).
  destruct Ta as (_ & Ea & Ca & _). destruct Tb as (VBa & Eb0 & Cb & _).
  pose proof HW as (HwE & _). pose proof Eb0 as Eb. rewrite E_inst1 in Eb.
  set (l := tpair kA kB a b) in *.
  assert (HE1 : teq (ctxE G) (E (tfst kA kB l)) (E a) (Ele kA (E A))).
  { change (E (tfst kA kB l)) with (sg_fE kA (sg_pE (ksig kA kB) (E a) (E b))).
    eapply sg_beta1E; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ea | exact Eb]. }
  assert (HT : teq (ctxE G) (Ele kB (E (inst1 B (tfst kA kB l)))) (Ele kB (E (inst1 B a))) (tSort (TU (lvl kB)))).
  { apply eq_Ele; [exact HwE |]. rewrite !E_inst1. eapply sg_inst_eq; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact HE1]. }
  assert (Es' : tty (ctxE G) (E (tsnd kA kB l)) (Ele kB (E (inst1 B a)))) by (eapply T_conv; [exact Es | exact HT]).
  assert (HE : teq (ctxE G) (E (tsnd kA kB l)) (E b) (Ele kB (E (inst1 B a)))).
  { change (E (tsnd kA kB l)) with (sg_sE kB (sg_pE (ksig kA kB) (E a) (E b))). rewrite E_inst1.
    eapply sg_beta2E; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ea | exact Eb]. }
  split; [exact VBa | split; [split; [exact Es' | split; [exact Eb0 | exact HE]] |]].
  intros Hq1. destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
  pose proof (eC_ty G a A kA HwC Ea) as Eca. pose proof (eC_ty G b (inst1 B a) kB HwC Eb0) as Ecb.
  specialize (Cb Hq1). specialize (Ca Hq1). specialize (Cs Hq1).
  assert (HC1 : teq (ctxC G) (Ec (tfst kA kB l)) (Ec a) (Ele kA (Ec A))).
  { rewrite sg_Ec_fst. subst l. rewrite sg_Ec_pair. rewrite Ec_inst1' in Ecb.
    eapply sg_beta1E; [exact HwC | exact EcA | exact EB' | exact Eca | exact Ecb]. }
  split; [| split; [exact Cb |]].
  - eapply T_conv; [exact Cs |]. apply eq_Elc; [exact HwC | | apply E_refl; apply eC_ty; [exact HwC | exact Es]].
    rewrite !Ec_inst1'. eapply sg_inst_eq; [exact HwC | exact EcA | exact EB' | exact HC1].
  - eapply E_conv; [| apply E_sym; eapply convC; [exact HW | exact Hq1 | exact VBa | exact HE | exact Es']].
    change (C (tsnd kA kB l)) with (sg_sC kB (sg_pC (ksig kA kB) (C a) (C b))).
    rewrite Ec_inst1' in Ecb, Cb |- *. eapply sg_beta2C; eauto.
Qed.

Lemma sr_sig_eta G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptmeq G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros IHp IHA IHB q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
  pose proof (IHp q Hq HW) as Tp.
  pose proof (sg_pair_body q G A B _ _ kA kB HW VA VB (sg_fst_body q G A B p kA kB HW VA VB Tp) (sg_snd_body q G A B p kA kB HW VA VB Tp))
    as (_ & Er & Cr & _).
  destruct Tp as (Vs & Ep & Cp & _). pose proof HW as (HwE & _).
  split; [exact Vs | split; [split; [exact Ep | split; [exact Er |]] |]].
  - change (E (tpair kA kB (tfst kA kB p) (tsnd kA kB p))) with (sg_pE (ksig kA kB) (sg_fE kA (E p)) (sg_sE kB (E p))).
    change (E (tsig kA kB A B)) with (sigE kA kB (E A) (E B)).
    eapply sg_etaE; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ep].
  - intros Hq1. split; [apply Cp, Hq1 | split; [apply Cr, Hq1 |]].
    destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    pose proof (eC_ty G p _ _ HwC Ep) as Ecp. specialize (Cp Hq1). rewrite sg_Ec_sig in Ecp, Cp |- *.
    change (C (tpair kA kB (tfst kA kB p) (tsnd kA kB p))) with (sg_pC (ksig kA kB) (sg_fC kA (C p)) (sg_sC kB (C p))).
    eapply sg_etaC; eauto.
Qed.

(** ** Congruences *)

Lemma sg_tyeq_low G A B a a' kA kB : Pisty (evar A kA :: G) B kB -> Ptmeq G a a' A kA ->
  Ptyeq (erestr :: G) (inst1 B a) (inst1 B a') kB.
Proof.
  intros IHB IHa q Hq HW. cbn [ph] in Hq. apply (proj1 (Pwfq_restr q G)) in HW.
  assert (Hq' : q <= ph G) by lia.
  destruct (IHa q Hq' HW) as (VA & (Ea & Ea' & Eaa) & Cs).
  pose proof (IHB q Hq' (Pwfq_ext _ _ _ _ HW VA)) as VB. pose proof HW as (HwE & _).
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | exact VA | exact VB | exact Ea | intros Hq1; apply (Cs Hq1)].
  - eapply Vty_inst1; [exact HW | exact VA | exact VB | exact Ea' | intros Hq1; apply (Cs Hq1)].
  - cbn [ctxE]. eapply eq_inst1_E; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Eaa].
  - intros. lia.
Qed.

Lemma sr_cong_pair G A B a a' b b' kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptmeq G a a' A kA -> Ptmeq G b b' (inst1 B a) kB ->
  Ptmeq G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Proof.
  intros IHA IHB IHa IHb.
  destruct (lowT [] G a a' A kA IHa) as [La La']. destruct (lowT [] G b b' (inst1 B a) kB IHb) as [Lb Lb'].
  pose proof (lowI [] G A kA IHA) as LA. pose proof (lowI [evar A kA] G B kB IHB) as LB. cbn [app] in *.
  pose proof (s_conv _ _ _ _ _ Lb' (sg_tyeq_low G A B a a' kA kB IHB IHa)) as Lb''.
  apply mk_Ptmeq; [| exact (sr_pair _ _ _ _ _ _ _ LA LB La Lb) | exact (sr_pair _ _ _ _ _ _ _ LA LB La' Lb'') | |].
  - intros q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    apply sg_sig_Vty; auto.
  - intros q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHa q Hq HW) as (_ & (Ea & _ & Eaa) & _). destruct (IHb q Hq HW) as (_ & (Eb & _ & Ebb) & _).
    pose proof HW as (HwE & _). rewrite E_inst1 in Eb, Ebb.
    change (E (tpair kA kB a b)) with (sg_pE (ksig kA kB) (E a) (E b)). change (E (tpair kA kB a' b')) with (sg_pE (ksig kA kB) (E a') (E b')).
    change (E (tsig kA kB A B)) with (sigE kA kB (E A) (E B)).
    eapply sg_cong_pE; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ea | exact Eaa | exact Eb | exact Ebb].
  - intros q Hq HW Hq1. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHa q Hq HW) as (_ & (Ea & _ & _) & Cas). destruct (IHb q Hq HW) as (_ & (Eb & _ & _) & Cbs).
    destruct (Cas Hq1) as (_ & _ & Caa). destruct (Cbs Hq1) as (_ & _ & Cbb).
    destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    pose proof (eC_ty G a A kA HwC Ea) as Eca. pose proof (eC_ty G b _ kB HwC Eb) as Ecb.
    rewrite Ec_inst1' in Ecb, Cbb. rewrite sg_Ec_sig, sg_Ec_pair.
    change (C (tpair kA kB a b)) with (sg_pC (ksig kA kB) (C a) (C b)). change (C (tpair kA kB a' b')) with (sg_pC (ksig kA kB) (C a') (C b')).
    eapply sg_cong_pC; eauto.
Qed.

Lemma sr_cong_fst G A B p p' kA kB : Ptmeq G p p' (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA ->
  Pisty (evar A kA :: G) B kB -> Ptmeq G (tfst kA kB p) (tfst kA kB p') A kA.
Proof.
  intros IHp IHA IHB. destruct (lowT [] G p p' _ _ IHp) as [Lp Lp'].
  pose proof (lowI [] G A kA IHA) as LA. pose proof (lowI [evar A kA] G B kB IHB) as LB. cbn [app] in *.
  apply mk_Ptmeq; [| exact (sr_fst _ _ _ _ _ _ Lp LA LB) | exact (sr_fst _ _ _ _ _ _ Lp' LA LB) | |].
  - intros q Hq HW. exact (IHA q Hq HW).
  - intros q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHp q Hq HW) as (_ & (Ep & _ & Epp) & _). pose proof HW as (HwE & _).
    change (E (tfst kA kB p)) with (sg_fE kA (E p)). change (E (tfst kA kB p')) with (sg_fE kA (E p')).
    eapply sg_cong_fE; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ep | exact Epp].
  - intros q Hq HW Hq1. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHp q Hq HW) as (_ & (Ep & _ & _) & Cps). destruct (Cps Hq1) as (Cp & _ & Cpp).
    destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    pose proof (eC_ty G p _ _ HwC Ep) as Ecp. rewrite sg_Ec_sig in Ecp, Cp, Cpp.
    rewrite sg_Ec_fst. change (C (tfst kA kB p)) with (sg_fC kA (C p)). change (C (tfst kA kB p')) with (sg_fC kA (C p')).
    eapply sg_cong_fC; eauto.
Qed.

Lemma sr_cong_snd G A B p p' kA kB : Ptmeq G p p' (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA ->
  Pisty (evar A kA :: G) B kB -> Ptmeq G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB.
Proof.
  intros IHp IHA IHB. destruct (lowT [] G p p' _ _ IHp) as [Lp Lp'].
  pose proof (lowI [] G A kA IHA) as LA. pose proof (lowI [evar A kA] G B kB IHB) as LB. cbn [app] in *.
  pose proof (sr_fst _ _ _ _ _ _ Lp LA LB) as Lf.
  pose proof (s_eq_sym _ _ _ _ _ (sr_cong_fst G A B p p' kA kB IHp IHA IHB)) as Qf.
  pose proof (s_conv _ _ _ _ _ (sr_snd _ _ _ _ _ _ Lp' LA LB) (sg_tyeq_low G A B _ _ kA kB IHB Qf)) as HR.
  apply mk_Ptmeq; [| exact (sr_snd _ _ _ _ _ _ Lp LA LB) | exact HR | |].
  - intros q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (low_EC G _ _ _ q Hq HW Lf) as [Ef Cf]. eapply Vty_inst1; eauto.
  - intros q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHp q Hq HW) as (_ & (Ep & _ & Epp) & _). pose proof HW as (HwE & _).
    change (E (tsnd kA kB p)) with (sg_sE kB (E p)). change (E (tsnd kA kB p')) with (sg_sE kB (E p')).
    rewrite E_inst1. change (E (tfst kA kB p)) with (sg_fE kA (E p)).
    eapply sg_cong_sE; [exact HwE | exact (proj1 VA) | exact (proj1 VB) | exact Ep | exact Epp].
  - intros q Hq HW Hq1. pose proof (IHA q Hq HW) as VA. pose proof (IHB q Hq (Pwfq_ext _ _ _ _ HW VA)) as VB.
    destruct (IHp q Hq HW) as (_ & (Ep & _ & _) & Cps). destruct (Cps Hq1) as (Cp & _ & Cpp).
    destruct (sg_layerC q G A B kA kB Hq1 HW VA VB) as (HwC & EcA & EB').
    pose proof (eC_ty G p _ _ HwC Ep) as Ecp. rewrite sg_Ec_sig in Ecp, Cp, Cpp.
    rewrite Ec_inst1', sg_Ec_fst, sg_Ec_snd. change (C (tsnd kA kB p)) with (sg_sC kB (C p)). change (C (tsnd kA kB p')) with (sg_sC kB (C p')).
    eapply sg_cong_sC; eauto.
Qed.

(** ** Congruence of the codes *)

Lemma sg_shiftQ r Γ Δ kA kB EA EA' EB EB' : twf Δ -> rok r Γ Δ -> tty Γ EA (codeTy kA) ->
  teq Γ EA EA' (codeTy kA) -> teq (Ele kA EA :: Γ) EB EB' (codeTy kB) ->
  teq Δ (tren r EA) (tren r EA') (codeTy kA) /\ teq (Ele kA (tren r EA) :: Δ) (tren (upr r) EB) (tren (upr r) EB') (codeTy kB).
Proof.
  intros HD Hr HA QA QB. assert (HA' : tty Δ (tren r EA) (codeTy kA)) by (eapply ty_ren'; [exact HD | exact Hr | exact HA | apply codeTy_ren]).
  split; [eapply eq_ren'; [exact HD | exact Hr | exact QA | apply codeTy_ren] |].
  eapply eq_ren'; [apply twf_extE; auto | apply rok_up'; [rewrite Ele_ren; reflexivity | exact Hr] | exact QB | apply codeTy_ren].
Qed.

Lemma sg_shiftQV r Γ Δ kA kB EA EB CA CA' CB CB' : twf Δ -> rok r Γ Δ -> tty Γ EA (codeTy kA) ->
  teq Γ CA CA' (PredTy kA EA) -> teq (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB CB' (PredTy kB (tren rgc EB)) ->
  teq Δ (tren r CA) (tren r CA') (PredTy kA (tren r EA)) /\
  teq (Elc kA (twk (tren r EA)) (tV 0) :: Ele kA (tren r EA) :: Δ) (tren (upr (upr r)) CB) (tren (upr (upr r)) CB')
      (PredTy kB (tren rgc (tren (upr r) EB))).
Proof.
  intros HD Hr HA QA QB. assert (HA' : tty Δ (tren r EA) (codeTy kA)) by (eapply ty_ren'; [exact HD | exact Hr | exact HA | apply codeTy_ren]).
  split; [eapply eq_ren'; [exact HD | exact Hr | exact QA | apply PredTy_ren] |].
  eapply eq_ren'; [apply twf_extC; auto | | exact QB | rewrite PredTy_ren, sh_rgc; reflexivity].
  apply rok_up'; [rewrite Elc_ren, sh_wk; reflexivity | apply rok_up'; [rewrite Ele_ren; reflexivity | exact Hr]].
Qed.

Section EqCode.
  #[local] Set Default Proof Using "All".
  Context (Γ : list ttm) (kA kB : kind) (EA EA' EB EB' : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB)) (HB' : tty (Ele kA EA :: Γ) EB' (codeTy kB))
    (QA : teq Γ EA EA' (codeTy kA)) (QB : teq (Ele kA EA :: Γ) EB EB' (codeTy kB)).

  Let SE := sg_SE kA kB EA EB.
  Let l := max (lvl kA) (lvl kB).

  Lemma sg_inst_eq2 a a' : tty Γ a (Ele kA EA) -> teq Γ a a' (Ele kA EA) -> teq Γ (tinst EB a) (tinst EB' a') (codeTy kB).
  Proof.
    intros Ha Q. eapply E_trans; [| eapply sg_inst_eq; [exact HG | exact HA | exact HB' | exact Q]].
    rewrite <- (codeTy_sub (scons a tV) kB). change (tsubst (scons a tV) (codeTy kB)) with (tinst (codeTy kB) a).
    eapply (TTyping.E_subst _ (Ele kA EA)); [apply ty_Ele; auto | exact QB | exact Ha].
  Qed.

  Lemma sg_eq_sigE : teq Γ (sigE kA kB EA EB) (sigE kA kB EA' EB') (codeTy (ksig kA kB)).
  Proof.
    destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]].
    - pose proof (sg_lvlT _ _ _ _ _ HG HA HB n Hk) as ->. rewrite Hk, (sg_sigE_T _ _ _ _ _ Hk), (sg_sigE_T _ _ _ _ _ Hk). cbn [codeTy].
      pose proof (sg_G1 _ _ _ _ _ HG HA HB) as G1. pose proof (sg_ty_SE _ _ _ _ _ HG HA HB) as HSE. pose proof (sg_ty_F _ _ _ _ _ HG HA HB) as HF.
      destruct (sg_H1 _ _ _ _ _ HG HA HB) as [H1 H2]. pose proof (sg_v0 _ _ _ _ _ HG HA HB) as Hv0.
      destruct (sg_shiftQ _ _ _ kA kB EA EA' EB EB' G1 (rok_wk _ _) HA QA QB) as [Q1 Q2].
      pose proof (sg_fst_SE _ _ _ _ _ _ Hv0) as Ha0. pose proof (sg_snd_SE _ _ _ _ _ _ Hv0) as Hb0.
      apply eq_mkT; [exact HG | exact HSE | eapply sg_ty_e0; eauto | eapply T_lam; [exact HSE | exact HF] | eapply sg_ty_c0; eauto | | | |].
      + unfold sg_SE. apply (C_sig _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply eq_Ele; auto | apply eq_Ele; [apply twf_extE; auto | exact QB]].
      + unfold sg_SE. eapply (C_pair _ _ _ _ _ _ _ (lvl kA) (TU (lvl kB))); [apply ty_Ele; auto | apply ty_Ele; [apply twf_extE; auto | auto] | apply eq_erre; auto |].
        replace (tinst (Ele kB EB) (erre kA EA)) with (Ele kB (tinst EB (erre kA EA))) by (unfold tinst; rewrite Ele_sub; reflexivity).
        apply eq_erre; [exact HG |]. apply sg_inst_eq2; [apply ty_erre; auto | apply eq_erre; auto].
      + eapply C_lam; [exact HSE |]. eapply sg_eq_SC_code; eauto.
      + eapply C_lam; [exact HSE |]. eapply E_conv; [| apply E_sym; eapply eq_beta_wk; [exact HG | exact HSE | exact HF]].
        eapply sg_eq_pairC; [exact G1 | exact H1 | exact H2 | exact Ha0 | exact Hb0 | apply eq_errc; [exact G1 | exact Q1 | apply E_refl, Ha0] |].
        apply eq_errc; [exact G1 | | apply E_refl, Hb0].
        rewrite <- (codeTy_sub (scons (tFst (tV 0)) tV) kB). change (tsubst (scons (tFst (tV 0)) tV) (codeTy kB)) with (tinst (codeTy kB) (tFst (tV 0))).
        eapply (TTyping.E_subst _ (Ele kA (twk EA))); [apply ty_Ele; [exact G1 | exact H1] | exact Q2 | exact Ha0].
    - assert (Hn : n = l) by (pose proof (sg_lvl kA kB) as H; rewrite Hk in H; exact H). subst n.
      rewrite Hk, (sg_sigE_G _ _ _ _ _ Hk), (sg_sigE_G _ _ _ _ _ Hk). cbn [codeTy].
      assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
      assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
      apply eq_mkG; [exact HG | eapply sg_ty_SC; eauto | eapply sg_eq_SC_code; eauto |].
      eapply sg_eq_pairC; [exact HG | exact HA | exact HB | exact Ha | exact Hb | apply eq_errc; [exact HG | exact QA | apply E_refl, Ha] |].
      apply eq_errc; [exact HG | | apply E_refl, Hb].
      apply sg_inst_eq2; [exact Ha | apply E_refl, Ha].
    - cbn. apply E_refl, T_tt, HG.
  Qed.

  Section EqC.
    Context (CA CA' CB CB' : ttm) (HCA : tty Γ CA (PredTy kA EA))
      (HCB : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB (PredTy kB (tren rgc EB)))
      (QCA : teq Γ CA CA' (PredTy kA EA))
      (QCB : teq (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) CB CB' (PredTy kB (tren rgc EB))).

    Lemma sg_eq_sigC : teq Γ (Translation.sigC kA kB CA CB) (Translation.sigC kA kB CA' CB') (PredTy (ksig kA kB) (sigE kA kB EA EB)).
    Proof.
      destruct (sg_shape kA kB) as [[n Hk] | [[n [Hk [HtA HtB]]] | [Hk [-> ->]]]].
      - pose proof (sg_lvlT _ _ _ _ _ HG HA HB n Hk) as ->. rewrite Hk, (sg_sigE_T _ _ _ _ _ Hk), !(sg_sigC_T _ _ _ _ _ Hk).
        pose proof (sg_G1 _ _ _ _ _ HG HA HB) as G1. pose proof (sg_ty_SE _ _ _ _ _ HG HA HB) as HSE. pose proof (sg_ty_F _ _ _ _ _ HG HA HB) as HF.
        eapply E_conv; [| apply E_sym, PredTy_mkT; [exact HG | exact HSE | eapply sg_ty_e0; eauto | exact HF | eapply sg_ty_c0; eauto]].
        eapply C_lam; [exact HSE |]. eapply C_lam; [exact HF |].
        set (F := sg_SC kA kB (twk EA) (tren (upr S) EB) (tFst (tV 0)) (tSnd (tV 0))) in *.
        assert (G2 : twf (F :: SE :: Γ)) by (eapply twf_cons; [exact G1 | exact HF]).
        assert (Hr : rok (plus 2) Γ (F :: SE :: Γ)) by exact (rok_plus2 F SE Γ).
        destruct (sg_shiftE _ _ _ kA kB EA EB G2 Hr HA HB) as [H1 H2].
        destruct (sg_shiftV _ _ _ kA kB EA EB CA CB G2 Hr HA HCA HCB) as [H3 H4].
        destruct (sg_shiftQV _ _ _ kA kB EA EB CA CA' CB CB' G2 Hr HA QCA QCB) as [Q3 Q4].
        assert (Hv1 : tty (F :: SE :: Γ) (tV 1) (sg_SE kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB))).
        { replace (sg_SE kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB)) with (twk (twk SE)); [eapply T_var'; [exact G2 | reflexivity] |].
          unfold SE, twk. rewrite !sg_SE_ren, !tren_tren. f_equal; apply tren_ext; intros [|n]; reflexivity. }
        assert (Hv0 : tty (F :: SE :: Γ) (tV 0) (sg_SC kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB) (tFst (tV 1)) (tSnd (tV 1)))).
        { replace (sg_SC kA kB (tren (plus 2) EA) (tren (upr (plus 2)) EB) (tFst (tV 1)) (tSnd (tV 1))) with (twk F); [eapply T_var'; [exact G2 | reflexivity] |].
          unfold F, twk. rewrite !sg_SC_ren, !tren_tren. f_equal; apply tren_ext; intros [|n]; reflexivity. }
        eapply sg_eq_SV_code; [exact G2 | exact H1 | exact H2 | exact H3 | exact H4 | exact Q3 | exact Q4 | eapply sg_fst_SE, Hv1 | eapply sg_fst_SC, Hv0 |
                               eapply sg_snd_SE, Hv1 | eapply sg_snd_SC, Hv0].
      - assert (Hn : n = l) by (pose proof (sg_lvl kA kB) as H; rewrite Hk in H; exact H). subst n.
        rewrite Hk, (sg_sigE_G _ _ _ _ _ Hk), !(sg_sigC_G _ _ _ _ _ Hk). cbn [PredTy].
        assert (Ha : tty Γ tTt (Ele kA EA)) by (rewrite sg_Ele_nT by exact HtA; apply T_tt, HG).
        assert (Hb : tty Γ tTt (Ele kB (tinst EB tTt))) by (rewrite sg_Ele_nT by exact HtB; apply T_tt, HG).
        assert (HS : tty Γ (sg_SC kA kB EA EB tTt tTt) (tSort (TU l))) by (eapply sg_ty_SC; eauto).
        assert (Hc : tty Γ (tPair (errc kA EA tTt) (errc kB (tinst EB tTt) tTt)) (sg_SC kA kB EA EB tTt tTt)).
        { eapply sg_ty_pairC; eauto; apply ty_errc; eauto. eapply sg_inst_code; eauto. }
        assert (G1 : twf (sg_SC kA kB EA EB tTt tTt :: Γ)) by (eapply twf_cons; eauto).
        eapply E_conv; [| apply (C_pi _ (sg_SC kA kB EA EB tTt tTt) _ (tSort TS) (tSort TS) (TU l) (TU 0)); [exact HS | apply E_sym, eq_fst_mkG; auto | apply E_refl, T_sortS; exact G1]].
        eapply C_lam; [exact HS |].
        destruct (sg_shiftE _ _ _ kA kB EA EB G1 (rok_wk _ _) HA HB) as [H1 H2].
        destruct (sg_shiftV _ _ _ kA kB EA EB CA CB G1 (rok_wk _ _) HA HCA HCB) as [H3 H4].
        destruct (sg_shiftQV _ _ _ kA kB EA EB CA CA' CB CB' G1 (rok_wk _ _) HA QCA QCB) as [Q3 Q4].
        assert (Hv0 : tty (sg_SC kA kB EA EB tTt tTt :: Γ) (tV 0) (sg_SC kA kB (twk EA) (tren (upr S) EB) tTt tTt)).
        { replace (sg_SC kA kB (twk EA) (tren (upr S) EB) tTt tTt) with (twk (sg_SC kA kB EA EB tTt tTt)); [eapply T_var'; [exact G1 | reflexivity] |].
          unfold twk. rewrite sg_SC_ren. reflexivity. }
        eapply sg_eq_SV_code; [exact G1 | exact H1 | exact H2 | exact H3 | exact H4 | exact Q3 | exact Q4 | | eapply sg_fst_SC, Hv0 | | eapply sg_snd_SC, Hv0].
        + rewrite sg_Ele_nT by exact HtA. apply T_tt, G1.
        + rewrite sg_Ele_nT by exact HtB. apply T_tt, G1.
      - rewrite !sg_sigC_P. cbn [PredTy ksig].
        eapply sg_eq_SV_code; eauto; apply T_tt, HG.
    Qed.
  End EqC.
End EqCode.

Lemma sr_cong_sig G A A' B B' kA kB :
  Ptmeq G A A' (tsort kA) (usort kA) -> Ptmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  Ptmeq G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros IHA IHB q Hq HW.
  destruct (IHA q Hq HW) as (_ & (EA1 & EA2 & EAe) & CAs).
  pose proof HW as (HwE & HwC & _).
  assert (HS : forall k, teq (ctxE G) (Ele (usort k) (E (Syntax.tsort k))) (codeTy k) (tSort (TU (lvl (usort k)))))
    by (intros; apply eq_Ele_sort, HwE).
  assert (EA : tty (ctxE G) (E A) (codeTy kA)) by (eapply T_conv; eauto).
  assert (EA' : tty (ctxE G) (E A') (codeTy kA)) by (eapply T_conv; eauto).
  assert (EAq : teq (ctxE G) (E A) (E A') (codeTy kA)) by (eapply E_conv; eauto).
  assert (CAp : 1 <= q -> tty (ctxC G) (C A) (PredTy kA (Ec A)) /\ tty (ctxC G) (C A') (PredTy kA (Ec A')) /\
                         teq (ctxC G) (C A) (C A') (PredTy kA (Ec A))).
  { intros Hq1. specialize (HwC Hq1). destruct (CAs Hq1) as (C1 & C2 & C3).
    unfold Ec in C1 at 1, C2 at 1, C3 at 1. rewrite E_sort_ren in C1, C2, C3.
    split; [| split].
    - eapply T_conv; [exact C1 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply T_conv; [exact C2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
    - eapply E_conv; [exact C3 | apply eq_Elc_sort; [auto | apply eC_code; auto]]. }
  assert (VA : Vty q G A kA) by (split; [exact EA | intros; apply CAp; lia]).
  assert (VA' : Vty q G A' kA) by (split; [exact EA' | intros; apply CAp; lia]).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Pwfq_ext _ _ _ _ HW VA') as HW1'.
  destruct (IHB q Hq HW1) as (_ & (EB1 & EB2 & EBe) & CBs).
  pose proof HW1 as (HwE1 & HwC1 & _). pose proof HW1' as (HwE1' & HwC1' & _).
  assert (EB : tty (ctxE (evar A kA :: G)) (E B) (codeTy kB)) by (eapply T_conv; [exact EB1 | apply eq_Ele_sort, HwE1]).
  assert (EB' : tty (ctxE (evar A kA :: G)) (E B') (codeTy kB)) by (eapply T_conv; [exact EB2 | apply eq_Ele_sort, HwE1]).
  assert (EBq : teq (ctxE (evar A kA :: G)) (E B) (E B') (codeTy kB)) by (eapply E_conv; [exact EBe | apply eq_Ele_sort, HwE1]).
  cbn [ctxE] in EB, EB', EBq, HwE1, HwE1'.
  assert (EB'' : tty (Ele kA (E A') :: ctxE G) (E B') (codeTy kB)).
  { eapply ctx_conv1; [exact HwE1' | apply ty_Ele; [exact HwE | exact EA'] | apply E_sym, eq_Ele; [exact HwE | exact EAq] | exact EB']. }
  apply s_code_eq; [exact HW | cbn [E]; eapply sg_ty_sigE; eauto | cbn [E]; eapply sg_ty_sigE; eauto | cbn [E]; eapply sg_eq_sigE; eauto |].
  intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1). specialize (HwC1' Hq1). destruct (CAp Hq1) as (CA & CA' & CAq).
  destruct (CBs Hq1) as (C1 & C2 & C3).
  assert (HSB : forall X, tty (ctxE (evar A kA :: G)) (E X) (codeTy kB) ->
            teq (ctxC (evar A kA :: G)) (Elc (usort kB) (Ec (Syntax.tsort kB)) (Ec X)) (PredTy kB (Ec X)) (tSort (TU (lvl (usort kB))))).
  { intros X HX. unfold Ec at 1. rewrite E_sort_ren. apply eq_Elc_sort; [auto | apply (eC_code (evar A kA :: G)); auto]. }
  assert (CB : tty (ctxC (evar A kA :: G)) (C B) (PredTy kB (Ec B))) by (eapply T_conv; [exact C1 | apply HSB, EB]).
  assert (CB' : tty (ctxC (evar A kA :: G)) (C B') (PredTy kB (Ec B'))) by (eapply T_conv; [exact C2 | apply HSB, EB']).
  assert (CBq : teq (ctxC (evar A kA :: G)) (C B) (C B') (PredTy kB (Ec B))) by (eapply E_conv; [exact C3 | apply HSB, EB]).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (EcA' : tty (ctxC G) (Ec A') (codeTy kA)) by (apply eC_code; auto).
  assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
  cbn [ctxC] in CB, CB', CBq, HwC1, HwC1'.
  assert (Hc0 : twf (Ele kA (Ec A') :: ctxC G)) by (apply twf_extE; auto).
  assert (CB'' : tty (ctxC (evar A' kA :: G)) (C B') (PredTy kB (Ec B'))).
  { cbn [ctxC]. eapply ctx_conv2; [exact HwC1' | apply ty_Ele; [exact HwC | exact EcA'] | apply E_sym, eq_Ele; [exact HwC | exact EcAq] | | | exact CB'].
    - apply ty_Elc; [exact Hc0 | eapply ty_wkcode; [exact EcA' | apply ty_Ele; auto] | apply ty_v0E; auto].
    - apply eq_Elc; [exact Hc0 | eapply E_wk'; [apply E_sym, EcAq | apply ty_Ele; auto | apply codeTy_ren] |].
      apply E_refl, ty_v0E; auto. }
  assert (EBc : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB)) by (apply ty_EB_C; [apply twf_extE; auto | exact EB]).
  assert (EBc' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B')) (codeTy kB)) by (apply ty_EB_C; [apply twf_extE; auto | exact EB']).
  assert (EBc'' : tty (Ele kA (Ec A') :: ctxC G) (tren (upr ece) (E B')) (codeTy kB)) by (apply (ty_EB_C G A' kA B' kB); [exact Hc0 | exact EB'']).
  assert (EBcq : teq (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (tren (upr ece) (E B')) (codeTy kB))
    by (eapply eq_ren'; [apply twf_extE; auto | exact (upr_ece_cond G A kA) | exact EBq | apply codeTy_ren]).
  cbn [ctxC] in CB''. rewrite (Ec_rgc B) in CB, CBq. rewrite (Ec_rgc B') in CB''.
  rewrite !sg_Ec_sig. cbn [C].
  split; [| split].
  - eapply sg_ty_sigC; eauto.
  - eapply sg_ty_sigC; eauto.
  - eapply sg_eq_sigC; eauto.
Qed.

(* degho-done *)
