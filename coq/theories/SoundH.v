(** * Soundness: structural path induction [H], its β-rule and congruence.

    [H] is interpreted by the generic terms of [SoundHGen]: [J] over
    [♭○A] (whose erased and contracted components are those of [A]; the
    validity predicate of an identity code does not use that of the type),
    with the motive [⟦C⟧] at the fixed endpoint [a] and the base case [⟦d⟧]
    a single value at [a]. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundCongJ SoundHGen.

#[local] Hint Extern 1 (twf _) => tw : core.

Ltac sj_extra ::= unfold DHE, DHC, DHV, FH, UT, HUT, FvH, KuT, REFL, tApp6;
  rewrite ?EIdA_sub, ?EIdA_ren, ?HE_sub, ?HE_ren, ?HC_sub, ?HC_ren, ?REFLV_sub, ?REFLV_ren.

(** ** Translation facts about [H] *)

Lemma E_inst2 C' a b : E (inst2 C' a b) = tinst2 (E C') (E a) (E b).
Proof. unfold inst2. rewrite E_subst. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma Ec_inst2 C' a b : Ec (inst2 C' a b) = tinst2 (tren (upr (upr ece)) (E C')) (Ec a) (Ec b).
Proof.
  unfold Ec at 1. rewrite E_inst2. unfold tinst2. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
  intros [|[|n]]; reflexivity.
Qed.

Lemma E_Hid k A a b : E (Hid k A a b) = idE k (E A) (E a) (E b). Proof. reflexivity. Qed.
Lemma Ec_Hid k A a b : Ec (Hid k A a b) = idE k (Ec A) (Ec a) (Ec b). Proof. apply idE_ren. Qed.
Lemma Ev_Hid k A a b : Ev (Hid k A a b) = idE k (Ev A) (Ev a) (Ev b). Proof. apply idE_ren. Qed.
Lemma Cv_Hid k A a b : Cv (Hid k A a b) = idC k (Ev A) (Ev a) (Ev b) (Cv a) (Cv b).
Proof. exact (Cv_id k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))). Qed.

Lemma E_reflH k x : E (trefl k x) = tInl (REFL k). Proof. destruct k; reflexivity. Qed.
Lemma Ev_reflH k x : Ev (trefl k x) = tInl (REFL k). Proof. destruct k; reflexivity. Qed.
Lemma V_reflH k x : V (trefl k x) = REFLV k. Proof. destruct k; reflexivity. Qed.

(** The identity type of the motive context. *)
Definition IdH k A a := tid k (tflat k (topen k (Syntax.wk A))) (tfint (tbox (Syntax.wk a))) (tfint (tbox (tvar 0))).

Lemma E_IdH k A a : E (IdH k A a) = idE k (twk (E A)) (twk (E a)) (tV 0).
Proof. unfold IdH. rewrite E_id. cbn [E]. rewrite !E_wk. reflexivity. Qed.
Lemma Ec_IdH k A a : Ec (IdH k A a) = idE k (twk (twk (Ec A))) (twk (twk (Ec a))) (tV 1).
Proof. unfold IdH. rewrite Ec_id. change (Ec (tflat k (topen k (Syntax.wk A)))) with (Ec (Syntax.wk A)).
  change (Ec (tfint (tbox (Syntax.wk a)))) with (Ec (Syntax.wk a)). rewrite !Ec_wk. reflexivity. Qed.
Lemma Ev_IdH k A a : Ev (IdH k A a) = idE k (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2).
Proof. unfold IdH. rewrite Ev_id. change (Ev (tflat k (topen k (Syntax.wk A)))) with (Ev (Syntax.wk A)).
  change (Ev (tfint (tbox (Syntax.wk a)))) with (Ev (Syntax.wk a)). rewrite !Ev_wk. reflexivity. Qed.
Lemma Cv_IdH k A a : Cv (IdH k A a) =
  idC k (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2) (twk (twk (twk (Cv a)))) (tV 1).
Proof. unfold IdH. rewrite Cv_id. change (Ev (tflat k (topen k (Syntax.wk A)))) with (Ev (Syntax.wk A)).
  change (Ev (tfint (tbox (Syntax.wk a)))) with (Ev (Syntax.wk a)). change (Cv (tfint (tbox (Syntax.wk a)))) with (Cv (Syntax.wk a)).
  rewrite !Ev_wk, Cv_wk. reflexivity. Qed.

Lemma Hctx_IdH G A k a : Hctx G A k a = evar (IdH k A a) (kT (lvl k)) :: ecrisp A k :: G.
Proof. reflexivity. Qed.

Lemma ctxE_Hctx G A k a : ctxE (Hctx G A k a) =
  Ele (kT (lvl k)) (idE k (twk (E A)) (twk (E a)) (tV 0)) :: Ele k (E A) :: ctxE G.
Proof. rewrite Hctx_IdH. cbn [ctxE]. rewrite E_IdH. reflexivity. Qed.

Lemma ctxC_Hctx G A k a : ctxC (Hctx G A k a) =
  Elc (kT (lvl k)) (twk (idE k (twk (twk (Ec A))) (twk (twk (Ec a))) (tV 1))) (tV 0)
  :: Ele (kT (lvl k)) (idE k (twk (twk (Ec A))) (twk (twk (Ec a))) (tV 1))
  :: Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G.
Proof. rewrite Hctx_IdH. cbn [ctxC]. rewrite Ec_IdH. reflexivity. Qed.

Lemma ctxV_Hctx G A k a : ctxV (Hctx G A k a) =
  Elv (kT (lvl k)) (twk (twk (idC k (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2) (twk (twk (twk (Cv a)))) (tV 1)))) (tV 1) (tV 0)
  :: Elc (kT (lvl k)) (twk (idE k (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2))) (tV 0)
  :: Ele (kT (lvl k)) (idE k (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2))
  :: Elv k (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc k (twk (Ev A)) (tV 0) :: Ele k (Ev A) :: ctxV G.
Proof. rewrite Hctx_IdH. cbn [ctxV]. rewrite Ev_IdH, Cv_IdH. reflexivity. Qed.

Lemma E_H kA kC A C' d a b e :
  E (tH kA kC A C' d a b e) = HE kA kC (tLam (tLam (E C'))) (E d) (E a) (E b) (E e).
Proof. reflexivity. Qed.
Lemma C_H kA kC A C' d a b e :
  C (tH kA kC A C' d a b e) = HC kA kC (tren ece (tLam (tLam (E C')))) (Ec d) (Ec a) (Ec b) (Ec e) (C d).
Proof. reflexivity. Qed.
Lemma Ec_H kA kC A C' d a b e :
  Ec (tH kA kC A C' d a b e) = HE kA kC (tren ece (tLam (tLam (E C')))) (Ec d) (Ec a) (Ec b) (Ec e).
Proof. unfold Ec at 1. rewrite E_H, HE_ren. reflexivity. Qed.
Lemma Ev_H kA kC A C' d a b e :
  Ev (tH kA kC A C' d a b e) = HE kA kC (tren eve (tLam (tLam (E C')))) (Ev d) (Ev a) (Ev b) (Ev e).
Proof. unfold Ev at 1. rewrite E_H, HE_ren. reflexivity. Qed.
Lemma Cv_H kA kC A C' d a b e :
  Cv (tH kA kC A C' d a b e) = HC kA kC (tren eve (tLam (tLam (E C')))) (Ev d) (Ev a) (Ev b) (Ev e) (Cv d).
Proof. unfold Cv at 1. rewrite C_H, HC_ren, evc_ece_tren. unfold Ec. rewrite !evc_ece_tren. reflexivity. Qed.

(** ** The motive *)

Lemma inst_upr_wk r X y : tinst (tren (upr r) (twk X)) y = tren r X.
Proof.
  unfold tinst, twk. rewrite tren_tren, tsubst_tren, (tren_as_tsubst r X). apply tsubst_ext. intros; reflexivity.
Qed.

Section HMotive.
  Context (Γ : list ttm) (kA kB : kind) (EA Ea EC : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy kA))
    (Ha : tty Γ Ea (Ele kA EA))
    (HC : tty (Ele (kT (lvl kA)) (idE kA (twk EA) (twk Ea) (tV 0)) :: Ele kA EA :: Γ) EC (codeTy kB)).

  Lemma hm_G1 : twf (Ele kA EA :: Γ). Proof. apply twf_extE; auto. Qed.
  Lemma hm_A1 : tty (Ele kA EA :: Γ) (twk EA) (codeTy kA). Proof. eapply ty_wkcode; [exact HA | apply ty_Ele; auto]. Qed.
  Lemma hm_a1 : tty (Ele kA EA :: Γ) (twk Ea) (Ele kA (twk EA)).
  Proof. eapply T_wk'; [exact Ha | apply ty_Ele; auto | unfold twk; apply Ele_ren]. Qed.
  Lemma hm_y : tty (Ele kA EA :: Γ) (tV 0) (Ele kA (twk EA)). Proof. apply ty_v0E; auto. Qed.
  Lemma hm_Id : tty (Ele kA EA :: Γ) (EIdTy kA (twk EA) (twk Ea) (tV 0)) (tSort (TU (lvl kA))).
  Proof. apply ty_EIdTy; [exact hm_G1 | exact hm_A1 | exact hm_a1 | exact hm_y]. Qed.
  Lemma hm_G2 : twf (EIdTy kA (twk EA) (twk Ea) (tV 0) :: Ele kA EA :: Γ).
  Proof. eapply twf_cons; [exact hm_G1 | exact hm_Id]. Qed.

  Lemma hm_C : tty (EIdTy kA (twk EA) (twk Ea) (tV 0) :: Ele kA EA :: Γ) EC (codeTy kB).
  Proof.
    eapply ctx_conv1; [exact hm_G2 | exact hm_Id | | exact HC].
    apply E_sym, eq_Ele_idE; [exact hm_G1 | exact hm_A1 | exact hm_a1 | exact hm_y].
  Qed.

  Lemma hm_f : tty Γ (tLam (tLam EC)) (FH kA kB EA Ea).
  Proof. unfold FH. eapply T_lam; [apply ty_Ele; auto |]. eapply T_lam; [exact hm_Id | exact hm_C]. Qed.

  (** β for the motive, after a renaming. *)
  Lemma hm_beta r Δ y p : twf Δ -> rok r Γ Δ -> tty Δ y (Ele kA (tren r EA)) ->
    tty Δ p (EIdTy kA (tren r EA) (tren r Ea) y) ->
    teq Δ (tApp2 (tren r (tLam (tLam EC))) y p) (tinst2 (tren (upr (upr r)) EC) y p) (codeTy kB).
  Proof.
    intros HD Hr Hy Hp.
    assert (R1 := rok_up _ _ _ (Ele kA EA) Hr). assert (R2 := rok_up _ _ _ (EIdTy kA (twk EA) (twk Ea) (tV 0)) R1).
    assert (K1 : tty Δ (tren r (Ele kA EA)) (tSort (TU (lvl kA)))) by (eapply ty_ren'; [exact HD | exact Hr | apply ty_Ele; auto | reflexivity]).
    assert (D1 : twf (tren r (Ele kA EA) :: Δ)) by (eapply twf_cons; eauto).
    assert (K2 : tty (tren r (Ele kA EA) :: Δ) (tren (upr r) (EIdTy kA (twk EA) (twk Ea) (tV 0))) (tSort (TU (lvl kA))))
      by (eapply ty_ren'; [exact D1 | exact R1 | exact hm_Id | reflexivity]).
    assert (D2 : twf (tren (upr r) (EIdTy kA (twk EA) (twk Ea) (tV 0)) :: tren r (Ele kA EA) :: Δ)) by (eapply twf_cons; eauto).
    replace (codeTy kB) with (tinst2 (tren (upr (upr r)) (codeTy kB)) y p) by (unfold tinst2; rewrite codeTy_ren, codeTy_sub; reflexivity).
    cbn [tren]. eapply eq_beta2; [exact HD | exact K1 | exact K2 | eapply ty_ren'; [exact D2 | exact R2 | exact hm_C | reflexivity] | |].
    - rewrite Ele_ren. exact Hy.
    - replace (tinst (tren (upr r) (EIdTy kA (twk EA) (twk Ea) (tV 0))) y) with (EIdTy kA (tren r EA) (tren r Ea) y); [exact Hp |].
      rewrite EIdTy_ren. unfold tinst. rewrite EIdTy_sub. fold (tinst (tren (upr r) (twk EA)) y) (tinst (tren (upr r) (twk Ea)) y).
      rewrite !inst_upr_wk. reflexivity.
  Qed.

  Lemma hm_beta0 y p : tty Γ y (Ele kA EA) -> tty Γ p (EIdTy kA EA Ea y) ->
    teq Γ (tApp2 (tLam (tLam EC)) y p) (tinst2 EC y p) (codeTy kB).
  Proof.
    intros Hy Hp. pose proof (hm_beta (fun n => n) Γ y p HG (rok_id _)) as H.
    rewrite !tren_id' in H. replace (tren (upr (upr (fun n => n))) EC) with EC in H
      by (symmetry; rewrite <- (tren_id' EC) at 2; apply tren_ext; intros [|[|n]]; reflexivity).
    apply H; auto.
  Qed.
End HMotive.

(** ** Contexts and types *)

Lemma Pwfq_Hctx q G A k a : Pwfq q G -> Vty q G A k -> tty (ctxE G) (E a) (Ele k (E A)) ->
  (1 <= q -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a))) -> Pwfq q (Hctx G A k a).
Proof.
  intros HW VA Ea Ca.
  assert (W1 : Pwfq q (ecrisp A k :: G)) by (apply Pwfq_crisp, Pwfq_ext; assumption).
  pose proof VA as [EA _]. pose proof HW as (HwE & _). pose proof W1 as (HwE1 & HwC1 & _). cbn [ctxE ctxC] in HwE1, HwC1.
  rewrite Hctx_IdH. apply Pwfq_ext; [exact W1 |]. unfold IdH.
  apply Vty_id; [exact W1 | | | | |].
  - apply (Vty_open q (ecrisp A k :: G) k (Syntax.wk A) W1). cbn [ctxE]. rewrite E_wk. eapply ty_wkcode; [exact EA | apply ty_Ele; auto].
  - cbn [E ctxE]. rewrite !E_wk. eapply T_wk'; [exact Ea | apply ty_Ele; auto | unfold twk; apply Ele_ren].
  - cbn [E ctxE]. rewrite E_wk. apply ty_v0E; auto.
  - intros Hq2. specialize (HwC1 ltac:(lia)). cbn [ctxC].
    change (C (tfint (tbox (Syntax.wk a)))) with (C (Syntax.wk a)).
    change (Ec (tflat k (topen k (Syntax.wk A)))) with (Ec (Syntax.wk A)).
    change (Ec (tfint (tbox (Syntax.wk a)))) with (Ec (Syntax.wk a)).
    rewrite C_wk, !Ec_wk. pose proof (wk2_ty _ _ _ _ _ HwC1 (Ca ltac:(lia))) as H. unfold twk in H |- *. rewrite !Elc_ren in H. exact H.
  - intros Hq2. specialize (HwC1 ltac:(lia)). cbn [ctxC].
    change (C (tfint (tbox (tvar 0)))) with (tV 0).
    change (Ec (tflat k (topen k (Syntax.wk A)))) with (Ec (Syntax.wk A)).
    change (Ec (tfint (tbox (tvar 0)))) with (tV 1).
    rewrite Ec_wk. eapply T_var'; [exact HwC1 | sjy].
Qed.

Lemma Vty_inst2H q G A C' a b e k kC : Pwfq q G -> Pwfq q (Hctx G A k a) -> Vty q (Hctx G A k a) C' kC ->
  tty (ctxE G) (E b) (Ele k (E A)) -> tty (ctxE G) (E e) (Ele (kT (lvl k)) (E (Hid k A a b))) ->
  (1 <= q -> tty (ctxC G) (C b) (Elc k (Ec A) (Ec b))) ->
  (1 <= q -> tty (ctxC G) (C e) (Elc (kT (lvl k)) (Ec (Hid k A a b)) (Ec e))) ->
  Vty q G (inst2 C' b e) kC.
Proof.
  intros HW HWH [EC CC] Eb Ee Cb Ce. destruct HW as (HwE & HwC & _). destruct HWH as (_ & HwCH & _).
  rewrite E_Hid in Ee. split.
  - rewrite E_inst2. rewrite <- (codeTy_sub (scons (E e) (scons (E b) tV)) kC). unfold tinst2.
    eapply subst_ty; [exact HwE | | exact EC].
    rewrite ctxE_Hctx. repeat apply sbs_scons; try exact HwE; [apply sbs_id, HwE | ..].
    all: nrm; rewrite ?idE_sub; cbn [tsubst scons]; nrm.
    all: first [exact Eb | exact Ee].
  - intros Hq2. assert (Hq1 : 1 <= q) by lia. specialize (HwC Hq1). specialize (HwCH Hq1).
    specialize (Cb Hq1). specialize (Ce Hq1). rewrite Ec_Hid in Ce.
    assert (HEb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (HEe : tty (ctxC G) (Ec e) (Ele (kT (lvl k)) (idE k (Ec A) (Ec a) (Ec b)))).
    { rewrite <- Ec_Hid. apply eC_ty; auto. }
    unfold inst2. rewrite C_subst, Ec_subst, <- PredTy_sub.
    assert (Hs2 : forall X, tsubst (s2 (scons e (scons b tvar))) X =
      tsubst (scons (C e) (scons (Ec e) (scons (C b) (scons (Ec b) tV)))) X).
    { intros X. apply tsubst_ext. intros m. do 4 (destruct m as [|m]; [reflexivity |]). apply s2_tvar. }
    rewrite !Hs2.
    eapply subst_ty; [exact HwC | | exact (CC Hq2)].
    rewrite ctxC_Hctx. repeat apply sbs_scons; try exact HwC; [apply sbs_id, HwC | ..].
    all: nrm; rewrite ?idE_sub, ?idE_ren; cbn [tsubst tren scons]; nrm.
    all: first [exact HEb | exact Cb | exact HEe | exact Ce].
Qed.

(** ** The erased and contracted layers of [H] *)

Lemma hE_parts G A C' d a kA kC : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) -> tty (ctxE G) (E a) (Ele kA (E A)) ->
  tty (ctxE G) (tLam (tLam (E C'))) (FH kA kC (E A) (E a)) /\ tty (ctxE G) (E d) (UT kA kC (tLam (tLam (E C'))) (E a)).
Proof.
  intros HwE EA EC Ed Ea. rewrite ctxE_Hctx in EC. rewrite E_inst2, E_reflH in Ed.
  split; [exact (hm_f _ _ _ _ _ _ HwE EA Ea EC) |].
  eapply T_conv; [exact Ed |]. apply eq_Ele; [exact HwE |]. apply E_sym.
  apply (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC); [exact Ea | apply ty_refl_E; auto].
Qed.

Lemma H_E G A C' d a b e kA kC : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (Hid kA A a b))) ->
  tty (ctxE G) (E (tH kA kC A C' d a b e)) (Ele kC (E (inst2 C' b e))).
Proof.
  intros HwE EA EC Ed Ea Eb Ee. destruct (hE_parts G A C' d a kA kC HwE EA EC Ed Ea) as [Hf Hu].
  rewrite ctxE_Hctx in EC. rewrite E_Hid in Ee.
  assert (He : tty (ctxE G) (E e) (EIdTy kA (E A) (E a) (E b))) by (eapply T_conv; [exact Ee | apply eq_Ele_idE; auto]).
  rewrite E_H, E_inst2. eapply T_conv; [eapply ty_HE; eauto |]. apply eq_Ele; [exact HwE |].
  exact (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC _ _ Eb He).
Qed.

Lemma hC_parts G A C' d a kA kC : twf (ctxE G) -> twf (ctxC G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) -> tty (ctxE G) (E a) (Ele kA (E A)) ->
  tty (ctxC G) (C d) (Elc kC (Ec (inst2 C' a (trefl kA (tfint (tbox a))))) (Ec d)) ->
  tty (ctxC G) (tren ece (tLam (tLam (E C')))) (FH kA kC (Ec A) (Ec a)) /\
  tty (ctxC G) (Ec d) (UT kA kC (tren ece (tLam (tLam (E C')))) (Ec a)) /\
  tty (ctxC G) (C d) (HUT kA kC (tren ece (tLam (tLam (E C')))) (Ec d) (Ec a)).
Proof.
  intros HwE HwC EA EC Ed Ea Cd. destruct (hE_parts G A C' d a kA kC HwE EA EC Ed Ea) as [Hf Hu].
  rewrite ctxE_Hctx in EC.
  assert (Hcf : tty (ctxC G) (tren ece (tLam (tLam (E C')))) (FH kA kC (Ec A) (Ec a))).
  { unfold Ec. rewrite <- FH_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hf]. }
  assert (Hcu : tty (ctxC G) (Ec d) (UT kA kC (tren ece (tLam (tLam (E C')))) (Ec a))).
  { unfold Ec. rewrite <- UT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hu]. }
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcea : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  split; [exact Hcf | split; [exact Hcu |]].
  unfold HUT. eapply T_conv; [exact Cd |]. apply eq_Elc; [exact HwC | | apply E_refl, eC_ty; auto].
  rewrite Ec_inst2, Ec_refl. apply E_sym.
  exact (hm_beta _ _ _ _ _ _ HwE EA Ea EC ece (ctxC G) (Ec a) (tInl (REFL kA)) HwC (rok_ece G) Hcea (ty_refl_E _ kA (Ec A) (Ec a) HwC HcA Hcea)).
Qed.

Lemma H_C G A C' d a b e kA kC : twf (ctxE G) -> twf (ctxC G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) ->
  tty (ctxC G) (C d) (Elc kC (Ec (inst2 C' a (trefl kA (tfint (tbox a))))) (Ec d)) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (Hid kA A a b))) ->
  tty (ctxC G) (C (tH kA kC A C' d a b e)) (Elc kC (Ec (inst2 C' b e)) (Ec (tH kA kC A C' d a b e))).
Proof.
  intros HwE HwC EA EC Ed Cd Ea Eb Ee.
  destruct (hC_parts G A C' d a kA kC HwE HwC EA EC Ed Ea Cd) as (Hcf & Hcu & Hhu).
  rewrite ctxE_Hctx in EC.
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcea : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hceb : tty (ctxC G) (Ec b) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hcee : tty (ctxC G) (Ec e) (EIdTy kA (Ec A) (Ec a) (Ec b))).
  { eapply T_conv; [apply (eC_ty G e (Hid kA A a b) (kT (lvl kA))); auto |]. rewrite Ec_Hid. apply eq_Ele_idE; auto. }
  rewrite C_H, Ec_H, Ec_inst2.
  eapply T_conv; [eapply ty_HC; [exact HwC | exact HcA | exact Hcea | exact Hcf | exact Hcu | exact Hceb | exact Hhu | exact Hcee] |].
  apply eq_Elc; [exact HwC | | apply E_refl; eapply ty_HE; eauto].
  exact (hm_beta _ _ _ _ _ _ HwE EA Ea EC ece (ctxC G) (Ec b) (Ec e) HwC (rok_ece G) Hceb Hcee).
Qed.

(** ** The validity layer of [H] *)

(** β for a six-fold abstraction, instantiated by a substitution. *)
Lemma beta6 Γ6 Γ Δ σ t T : length Γ6 = 6 -> twf (Γ6 ++ Γ) -> tty (Γ6 ++ Γ) t T -> twf Δ -> sbs σ Δ (Γ6 ++ Γ) ->
  teq Δ (tApp6 (tsubst (fun n => σ (6 + n)) (lams 6 t)) (σ 5) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0))
        (tsubst σ t) (tsubst σ T).
Proof.
  intros Hl HG Ht HD Hs. pose proof (beta_vars Γ6 Γ t T HG Ht) as Hb. rewrite Hl in Hb.
  pose proof (subst_eq _ _ _ _ _ _ HD Hs Hb) as H. cbn [appv tsubst] in H. rewrite tsubst_tren in H. exact H.
Qed.

Lemma H_V_F G A C' a kA kC : twf (ctxE G) -> twf (ctxV (Hctx G A kA a)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE G) (E a) (Ele kA (E A)) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) -> tty (ctxV (Hctx G A kA a)) (Cv C') (PredTy kC (Ev C')) ->
  tty (ctxV G) (lams 6 (Cv C')) (FvH kA kC (Ev A) (Cv A) (Ev a) (Cv a) (tren eve (tLam (tLam (E C'))))).
Proof.
  intros HGE HJ HA Ha HC HCv. pose proof (eV_code (Hctx G A kA a) C' kC HJ HC) as HEvC.
  pose proof HC as HC'. rewrite ctxE_Hctx in HC'. rewrite ctxV_Hctx in HJ, HCv, HEvC.
  lazymatch type of HJ with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ctxV G) =>
    pose proof (lams_ty [e0; e1; e2; e3; e4; e5] (ctxV G) (Cv C') _ HJ HCv) as HL end.
  pose proof (twf_inv _ _ HJ) as [J1 [s0 T0]]. pose proof (twf_inv _ _ J1) as [J2 [s1 T1]].
  pose proof (twf_inv _ _ J2) as [J3 [s2 T2]]. pose proof (twf_inv _ _ J3) as [J4 [s3 T3]].
  pose proof (twf_inv _ _ J4) as [J5 [s4 T4]]. pose proof (twf_inv _ _ J5) as [J6 [s5 T5]].
  cbn [length pis] in HL. eapply T_conv; [exact HL |]. unfold FvH.
  eapply C_pi; [exact T5 | domeq |].
  eapply C_pi; [exact T4 | domeq |].
  eapply C_pi; [exact T3 | domeq |].
  (* the erased component of the path *)
  set (D3 := Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) in *.
  assert (X3 : tty D3 (tren (plus 3) (Ev A)) (codeTy kA)).
  { rewrite <- (codeTy_ren (plus 3)). eapply ty_ren; [exact J3 | subst D3; rokp | apply eV_code; [exact J6 | exact HA]]. }
  assert (A3 : tty D3 (tren (plus 3) (Ev a)) (Ele kA (tren (plus 3) (Ev A)))).
  { rewrite <- Ele_ren. eapply ty_ren; [exact J3 | subst D3; rokp | apply eV_ty; [exact J6 | exact Ha]]. }
  assert (Hy2 : tty D3 (tV 2) (Ele kA (tren (plus 3) (Ev A)))) by (eapply T_var'; [exact J3 | subst D3; sjy]).
  assert (Hev : idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2) = idE kA (tren (plus 3) (Ev A)) (tren (plus 3) (Ev a)) (tV 2)).
  { unfold twk. rewrite !tren_tren. reflexivity. }
  assert (HIdE : teq D3 (Ele (kT (lvl kA)) (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2)))
                   (EIdTy kA (tren (plus 3) (Ev A)) (tren (plus 3) (Ev a)) (tV 2)) (tSort (TU (lvl kA)))).
  { rewrite Hev. apply eq_Ele_idE; auto. }
  assert (HD2 : tty D3 (Ele (kT (lvl kA)) (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2))) (tSort (TU (lvl kA)))).
  { rewrite Hev. apply (ty_Ele _ (kT (lvl kA))); [exact J3 | apply ty_idE; auto]. }
  eapply (C_pi _ _ _ _ _ (TU (lvl kA))); [exact HD2 | exact HIdE |].
  (* the contracted component of the path *)
  set (D4 := Ele (kT (lvl kA)) (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2)) :: D3) in *.
  assert (X4 : tty D4 (tren S (tren (plus 3) (Ev A))) (codeTy kA)) by (eapply ty_wkcode; [exact X3 | exact HD2]).
  assert (A4 : tty D4 (tren S (tren (plus 3) (Ev a))) (Ele kA (tren S (tren (plus 3) (Ev A))))).
  { eapply T_wk'; [exact A3 | exact HD2 | unfold twk; rewrite Ele_ren; reflexivity]. }
  assert (Hy3 : tty D4 (tV 3) (Ele kA (tren S (tren (plus 3) (Ev A))))).
  { eapply T_var'; [exact J2 | subst D4 D3; sjy]. }
  assert (Hv0 : tty D4 (tV 0) (EIdTy kA (tren S (tren (plus 3) (Ev A))) (tren S (tren (plus 3) (Ev a))) (tV 3))).
  { eapply T_conv; [eapply T_var'; [exact J2 | reflexivity] |].
    replace (EIdTy kA (tren S (tren (plus 3) (Ev A))) (tren S (tren (plus 3) (Ev a))) (tV 3))
      with (twk (EIdTy kA (tren (plus 3) (Ev A)) (tren (plus 3) (Ev a)) (tV 2))) by (unfold twk; rewrite EIdTy_ren; reflexivity).
    eapply E_wk'; [exact HIdE | exact HD2 | reflexivity]. }
  assert (Hc1 : teq D4 (Elc (kT (lvl kA)) (twk (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2))) (tV 0)) tUnit (tSort (TU (lvl kA)))).
  { replace (twk (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2)))
      with (idE kA (tren S (tren (plus 3) (Ev A))) (tren S (tren (plus 3) (Ev a))) (tV 3)) by (rewrite Hev; unfold twk; rewrite idE_ren; reflexivity).
    apply eq_Elc_idE; first [exact J2 | exact X4 | exact A4 | exact Hy3 | exact Hv0]. }
  assert (HD1 : tty D4 (Elc (kT (lvl kA)) (twk (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2))) (tV 0)) (tSort (TU (lvl kA)))).
  { replace (twk (idE kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2)))
      with (idE kA (tren S (tren (plus 3) (Ev A))) (tren S (tren (plus 3) (Ev a))) (tV 3)) by (rewrite Hev; unfold twk; rewrite idE_ren; reflexivity).
    apply (ty_Elc _ (kT (lvl kA))); [exact J2 | apply ty_idE; [exact J2 | exact X4 | exact A4 | exact Hy3] |].
    eapply T_conv; [exact Hv0 | apply E_sym, eq_Ele_idE; first [exact J2 | exact X4 | exact A4 | exact Hy3]]. }
  eapply (C_pi _ _ _ _ _ (TU (lvl kA))); [exact HD1 | exact Hc1 |].
  (* the validity component *)
  eapply C_pi; [exact T0 | |].
  { replace (Elv (kT (lvl kA)) (idC kA (tren (plus 5) (Ev A)) (tren (plus 5) (Ev a)) (tV 4) (tren (plus 5) (Cv a)) (tV 3)) (tV 1) (tV 0))
      with (Elv (kT (lvl kA)) (twk (twk (idC kA (twk (twk (twk (Ev A)))) (twk (twk (twk (Ev a)))) (tV 2) (twk (twk (twk (Cv a)))) (tV 1)))) (tV 1) (tV 0));
      [apply E_refl, T0 |].
    unfold twk. rewrite !idC_ren. cbn [tren]. rewrite !tren_tren. reflexivity. }
  (* the codomain: the predicate of [C] is a β-reduct *)
  apply eq_PredTy; [exact HJ | exact HEvC |]. apply E_sym.
  assert (Hr : rok (fun n => plus 6 (eve n)) (ctxE G) (ctxV (Hctx G A kA a))).
  { rewrite ctxV_Hctx. exact (rok_comp eve (plus 6) _ _ _ (rok_eve G) ltac:(rokp)). }
  rewrite ctxV_Hctx in Hr.
  replace (tren (plus 6) (tren eve (tLam (tLam (E C'))))) with (tren (fun n => plus 6 (eve n)) (tLam (tLam (E C'))))
    by (rewrite tren_tren; reflexivity).
  replace (Ev C') with (tinst2 (tren (upr (upr (fun n => plus 6 (eve n)))) (E C')) (tV 5) (tV 2)).
  2: { unfold Ev, tinst2. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext.
       intros [|[|n]]; cbn; try reflexivity. unfold eve, plus. f_equal. lia. }
  apply (hm_beta (ctxE G) kA kC (E A) (E a) (E C') HGE HA Ha HC' (fun n => plus 6 (eve n)) _ (tV 5) (tV 2) HJ Hr).
  - subst D4 D3. eapply T_var'; [exact HJ | unfold Ev; sjy].
  - pose proof (E_wk' _ _ _ _ _ _ _ HIdE HD2 eq_refl) as W1.
    pose proof (E_wk' _ _ _ _ _ _ _ W1 HD1 eq_refl) as W2.
    pose proof (E_wk' _ _ _ _ _ _ _ W2 T0 eq_refl) as W3.
    eapply T_conv; [eapply T_var'; [exact HJ | reflexivity] |].
    replace (EIdTy kA (tren (fun n => plus 6 (eve n)) (E A)) (tren (fun n => plus 6 (eve n)) (E a)) (tV 5))
      with (twk (twk (twk (EIdTy kA (tren (plus 3) (Ev A)) (tren (plus 3) (Ev a)) (tV 2))))) by (unfold twk, Ev; rewrite !EIdTy_ren, !tren_tren; reflexivity).
    subst D4 D3. exact W3.
Qed.

(** The validity of the base case, at [a] with its components. *)
Definition rsigH kA a : nat -> ttm :=
  scons (REFLV kA) (scons tTt (scons (tInl (REFL kA)) (scons (V a) (scons (Cv a) (scons (Ev a) tV))))).

Lemma H_V_k G A C' d a kA kC : twf (ctxV G) -> twf (ctxV (Hctx G A kA a)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a)) ->
  tty (ctxV G) (V a) (Elv kA (Cv A) (Ev a) (Cv a)) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) ->
  tty (ctxC G) (C d) (Elc kC (Ec (inst2 C' a (trefl kA (tfint (tbox a))))) (Ec d)) ->
  tty (ctxV (Hctx G A kA a)) (Cv C') (PredTy kC (Ev C')) ->
  tty (ctxV G) (V d) (Elv kC (Cv (inst2 C' a (trefl kA (tfint (tbox a))))) (Ev d) (Cv d)) ->
  tty (ctxV G) (V d) (KuT kA kC (Ev a) (Cv a) (V a) (Ev d) (Cv d) (lams 6 (Cv C'))).
Proof.
  intros HGV HJ HA Ha Hca Hva Hd Hcd HCv HVd.
  assert (HEA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HEa : tty (ctxV G) (Ev a) (Ele kA (Ev A))) by (apply eV_ty; auto).
  assert (HCa : tty (ctxV G) (Cv a) (Elc kA (Ev A) (Ev a))) by (apply vC_ty; auto).
  eapply T_conv; [exact HVd |]. unfold KuT.
  apply (eq_Elv _ _ (Ev (inst2 C' a (trefl kA (tfint (tbox a)))))).
  - apply E_sym. rewrite ctxV_Hctx in HJ, HCv.
    lazymatch type of HJ with twf ?L =>
      assert (Hs : sbs (rsigH kA a) (ctxV G) L) end.
    { unfold rsigH. repeat apply sbs_scons; try exact HGV; [apply sbs_id, HGV | ..].
      all: nrm; rewrite ?idE_sub, ?idC_sub, ?idE_ren, ?idC_ren; cbn [tsubst tren scons]; nrm.
      all: first [exact HEa | exact HCa | exact Hva
        | eapply T_conv; [apply ty_refl_E; [exact HGV | exact HEA | exact HEa] | apply E_sym, (eq_Ele_idE _ _ _ _ _ HGV HEA HEa HEa)]
        | eapply T_conv; [apply T_tt, HGV | apply E_sym, (eq_Elc_idE _ _ _ _ _ HGV HEA HEa HEa); apply ty_refl_E; [exact HGV | exact HEA | exact HEa]]
        | apply ty_REFLV; [exact HGV | exact HEA | exact HEa | exact HCa] ]. }
    lazymatch type of HJ with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ctxV G) =>
      pose proof (beta6 [e0; e1; e2; e3; e4; e5] (ctxV G) (ctxV G) _ (Cv C') _ eq_refl HJ HCv HGV Hs) as H6 end.
    unfold rsigH in H6. cbn [scons Nat.add] in H6. rewrite (tsubst_id_ext _ (lams 6 (Cv C'))) in H6 by (intros; reflexivity).
    fold (rsigH kA a) in H6.
    replace (Cv (inst2 C' a (trefl kA (tfint (tbox a))))) with (tsubst (rsigH kA a) (Cv C')).
    + replace (PredTy kC (Ev (inst2 C' a (trefl kA (tfint (tbox a)))))) with (tsubst (rsigH kA a) (PredTy kC (Ev C'))); [exact H6 |].
      unfold inst2. rewrite PredTy_sub, Ev_subst. f_equal. apply tsubst_ext. intros m.
      do 6 (destruct m as [|m]; [destruct kA; reflexivity |]). symmetry. apply s3_tvar.
    + unfold inst2. rewrite Cv_subst. apply tsubst_ext. intros m.
      do 6 (destruct m as [|m]; [destruct kA; reflexivity |]). symmetry. apply s3_tvar.
  - apply E_refl. apply eV_ty; auto.
  - apply E_refl. apply vC_ty; auto.
Qed.

Lemma H_V G A C' d a b e kA kC :
  twf (ctxE G) -> twf (ctxC G) -> twf (ctxV G) -> twf (ctxV (Hctx G A kA a)) ->
  tty (ctxE G) (E A) (codeTy kA) -> tty (ctxC G) (C A) (PredTy kA (Ec A)) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) -> tty (ctxC (Hctx G A kA a)) (C C') (PredTy kC (Ec C')) ->
  tty (ctxE G) (E d) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) ->
  tty (ctxC G) (C d) (Elc kC (Ec (inst2 C' a (trefl kA (tfint (tbox a))))) (Ec d)) ->
  tty (ctxV G) (V d) (Elv kC (Cv (inst2 C' a (trefl kA (tfint (tbox a))))) (Ev d) (Cv d)) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (Hid kA A a b))) ->
  tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a)) -> tty (ctxC G) (C b) (Elc kA (Ec A) (Ec b)) ->
  tty (ctxC G) (C e) (Elc (kT (lvl kA)) (Ec (Hid kA A a b)) (Ec e)) ->
  tty (ctxV G) (V a) (Elv kA (Cv A) (Ev a) (Cv a)) -> tty (ctxV G) (V b) (Elv kA (Cv A) (Ev b) (Cv b)) ->
  tty (ctxV G) (V e) (Elv (kT (lvl kA)) (Cv (Hid kA A a b)) (Ev e) (Cv e)) ->
  tty (ctxV G) (V (tH kA kC A C' d a b e))
      (Elv kC (Cv (inst2 C' b e)) (Ev (tH kA kC A C' d a b e)) (Cv (tH kA kC A C' d a b e))).
Proof.
  intros HGE HGC HGV HJ HA HcA HC HcC Hd Hcd HVd Ha Hb He Hca Hcb Hce Hva Hvb Hve.
  pose proof (embV G HGV) as [EmV _].
  assert (HCvA : tty (ctxV G) (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HCvC : tty (ctxV (Hctx G A kA a)) (Cv C') (PredTy kC (Ev C'))) by (apply vC_pred; auto).
  assert (HEA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HEa : tty (ctxV G) (Ev a) (Ele kA (Ev A))) by (apply eV_ty; auto).
  assert (HEb : tty (ctxV G) (Ev b) (Ele kA (Ev A))) by (apply eV_ty; auto).
  assert (HEe0 : tty (ctxV G) (Ev e) (Ele (kT (lvl kA)) (idE kA (Ev A) (Ev a) (Ev b)))) by (rewrite <- Ev_Hid; apply eV_ty; auto).
  assert (HEe : tty (ctxV G) (Ev e) (EIdTy kA (Ev A) (Ev a) (Ev b))) by (eapply T_conv; [exact HEe0 | apply eq_Ele_idE; auto]).
  assert (HCa : tty (ctxV G) (Cv a) (Elc kA (Ev A) (Ev a))) by (apply vC_ty; auto).
  assert (HCb : tty (ctxV G) (Cv b) (Elc kA (Ev A) (Ev b))) by (apply vC_ty; auto).
  assert (HCe0 : tty (ctxV G) (Cv e) (Elc (kT (lvl kA)) (idE kA (Ev A) (Ev a) (Ev b)) (Ev e))).
  { rewrite <- Ev_Hid. apply vC_ty; auto. }
  assert (HCe : tty (ctxV G) (Cv e) tUnit) by (eapply T_conv; [exact HCe0 | apply eq_Elc_idE; auto]).
  pose proof Hve as Hve'. rewrite Cv_Hid in Hve'.
  destruct (hE_parts G A C' d a kA kC HGE HA HC Hd Ha) as [Hf0 Hu0].
  destruct (hC_parts G A C' d a kA kC HGE HGC HA HC Hd Ha Hcd) as (_ & _ & Hhu0).
  assert (Hf : tty (ctxV G) (tren eve (tLam (tLam (E C')))) (FH kA kC (Ev A) (Ev a)))
    by (unfold Ev; rewrite <- FH_ren; eapply ty_ren; [exact HGV | apply rok_eve | exact Hf0]).
  assert (Hu : tty (ctxV G) (Ev d) (UT kA kC (tren eve (tLam (tLam (E C')))) (Ev a)))
    by (unfold Ev; rewrite <- UT_ren; eapply ty_ren; [exact HGV | apply rok_eve | exact Hu0]).
  assert (Hhu : tty (ctxV G) (Cv d) (HUT kA kC (tren eve (tLam (tLam (E C')))) (Ev d) (Ev a))).
  { pose proof (EmV _ _ Hhu0) as H. rewrite HUT_ren, evc_ece_tren, !Cv_Ec in H. exact H. }
  pose proof (H_V_F G A C' a kA kC HGE HJ HA Ha HC HCvC) as HF.
  pose proof (H_V_k G A C' d a kA kC HGV HJ HA Ha Hca Hva Hd Hcd HCvC HVd) as Hk.
  pose proof (ty_HV kA kC (ctxV G) (Ev A) (Cv A) _ _ (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) _ (V a) (V b) (V e) _ _
                HGV HEA HCvA HEa Hf Hu HEb HEe HCa HCb HCe Hhu Hva Hvb Hve' HF Hk) as HHV.
  change (V (tH kA kC A C' d a b e)) with
    (HV kA kC (Ev A) (Cv A) (tren eve (tLam (tLam (E C')))) (Ev d) (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) (Cv d)
        (V a) (V b) (V e) (lams 6 (Cv C')) (V d)).
  eapply T_conv; [exact HHV |]. rewrite Ev_H, Cv_H.
  pose proof (H_E G A C' d a b e kA kC HGE HA HC Hd Ha Hb He) as HHE.
  pose proof (H_C G A C' d a b e kA kC HGE HGC HA HC Hd Hcd Ha Hb He) as HHC.
  apply (eq_Elv _ _ (Ev (inst2 C' b e))).
  - rewrite ctxV_Hctx in HJ, HCvC.
    assert (Hs : sbs (scons (V e) (scons (Cv e) (scons (Ev e) (scons (V b) (scons (Cv b) (scons (Ev b) tV))))))
                   (ctxV G) (ctxV (Hctx G A kA a))).
    { rewrite ctxV_Hctx. repeat apply sbs_scons; try exact HGV; [apply sbs_id, HGV | ..].
      all: nrm; rewrite ?idE_sub, ?idC_sub, ?idE_ren, ?idC_ren; cbn [tsubst tren scons]; nrm.
      all: first [exact HEb | exact HCb | exact Hvb | exact HEe0 | exact HCe0 | exact Hve']. }
    rewrite ctxV_Hctx in Hs.
    lazymatch type of HJ with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ctxV G) =>
      pose proof (beta6 [e0; e1; e2; e3; e4; e5] (ctxV G) (ctxV G) _ (Cv C') _ eq_refl HJ HCvC HGV Hs) as H6 end.
    cbn [scons Nat.add] in H6. rewrite (tsubst_id_ext _ (lams 6 (Cv C'))) in H6 by (intros; reflexivity).
    lazymatch type of H6 with teq _ _ (tsubst ?s _) _ =>
      replace (Cv (inst2 C' b e)) with (tsubst s (Cv C'));
      [replace (PredTy kC (Ev (inst2 C' b e))) with (tsubst s (PredTy kC (Ev C'))); [exact H6 |] |] end.
    + unfold inst2. rewrite PredTy_sub, Ev_subst. f_equal. apply tsubst_ext. intros m.
      do 6 (destruct m as [|m]; [reflexivity |]). symmetry. apply s3_tvar.
    + unfold inst2. rewrite Cv_subst. apply tsubst_ext. intros m.
      do 6 (destruct m as [|m]; [reflexivity |]). symmetry. apply s3_tvar.
  - apply E_refl. rewrite <- (Ev_H kA kC A C' d a b e). apply (eV_ty G (tH kA kC A C' d a b e) (inst2 C' b e) kC); [exact HGV | exact HHE].
  - apply E_refl. pose proof (EmV _ _ HHC) as H. rewrite Elc_ren, !Cv_Ec in H. rewrite <- (Ev_H kA kC A C' d a b e), <- (Cv_H kA kC A C' d a b e). exact H.
Qed.

(** ** The soundness cases for [H] *)

Lemma s_H G A C' d a b e k kC : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) a A k ->
  Ptyp (elock Mflat :: G) b A k -> Pisty (Hctx G A k a) C' kC ->
  Ptyp G d (inst2 C' a (trefl k (tfint (tbox a)))) kC -> Ptyp G e (Hid k A a b) (kT (lvl k)) ->
  Ptyp G (tH k kC A C' d a b e) (inst2 C' b e) kC.
Proof.
  intros IHA IHa IHb IHC IHd IHe q Hq HW.
  pose proof (IHA q Hq HW) as VA.
  destruct (IHa q Hq HW) as (_ & Ea & Ca & Va). destruct (IHb q Hq HW) as (_ & Eb & Cb & Vb).
  destruct (IHe q Hq HW) as (_ & Ee & Ce & Ve). destruct (IHd q Hq HW) as (_ & Ed & Cd & Vd).
  pose proof (Pwfq_Hctx q G A k a HW VA Ea Ca) as WH. pose proof (IHC q Hq WH) as VC.
  pose proof VA as [EA CA]. pose proof VC as [EC CC].
  pose proof HW as (HwE & HwC & HwV & _). pose proof WH as (_ & _ & HwVH & _).
  split; [eapply Vty_inst2H; eauto |]. split; [apply H_E; auto | split].
  - intros Hq1. apply H_C; auto.
  - intros Hq2. assert (Hq1 : 1 <= q) by lia. apply H_V; auto.
Qed.

(** ** β on a [refl] whose endpoints are equal *)

Lemma eq_EIdTy_b kA Γ X a y y' : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> teq Γ y y' (Ele kA X) ->
  teq Γ (EIdTy kA X a y) (EIdTy kA X a y') (tSort (TU (lvl kA))).
Proof.
  intros HG HX Ha Qy. destruct kA as [i|]; cbn [EIdTy lvl].
  - apply C_sum; [| apply E_refl, T_unitU, HG]. apply C_id; [apply E_refl, (ty_Ele _ (kT i)); auto | apply E_refl, Ha | exact Qy].
  - apply E_refl. apply T_sumU; apply T_unitU, HG.
Qed.

Lemma HE_beta_eq kA kB Γ X f u a b : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) ->
  tty Γ f (FH kA kB X a) -> tty Γ u (UT kA kB f a) -> teq Γ a b (Ele kA X) ->
  teq Γ (HE kA kB f u a b (tInl (REFL kA))) u (Ele kB (tApp2 f b (tInl (REFL kA)))).
Proof.
  intros HG HX Ha Hb Hf Hu Qab.
  assert (Hr : tty Γ (tInl (REFL kA)) (EIdTy kA X a a)) by (apply ty_refl_E; auto).
  assert (Hr' : tty Γ (tInl (REFL kA)) (EIdTy kA X a b)) by (eapply T_conv; [exact Hr | apply eq_EIdTy_b; auto]).
  assert (Hcode : teq Γ (tApp2 f a (tInl (REFL kA))) (tApp2 f b (tInl (REFL kA))) (codeTy kB))
    by (apply (eq_f2app kA kB _ X a); [exact Hf | exact Qab | apply E_refl, Hr]).
  eapply E_trans.
  - apply (HE_cong kA kB Γ X f f u u a a b a (tInl (REFL kA)) (tInl (REFL kA)) HG HX Ha Ha Hf Hf Hu Hu Hb Ha Hr' Hr
             (E_refl _ _ _ Ha) (E_refl _ _ _ Hf) (E_refl _ _ _ Hu) (E_sym _ _ _ _ Qab) (E_refl _ _ _ Hr')).
  - eapply E_conv; [exact (HE_beta kA kB Γ X f u a HG HX Ha Hf Hu) | apply eq_Ele; [exact HG | exact Hcode]].
Qed.

Lemma HC_beta_eq kA kB Γ X f u a b hu : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) ->
  tty Γ f (FH kA kB X a) -> tty Γ u (UT kA kB f a) -> tty Γ hu (HUT kA kB f u a) -> teq Γ a b (Ele kA X) ->
  teq Γ (HC kA kB f u a b (tInl (REFL kA)) hu) hu (Elc kB (tApp2 f b (tInl (REFL kA))) (HE kA kB f u a b (tInl (REFL kA)))).
Proof.
  intros HG HX Ha Hb Hf Hu Hhu Qab.
  assert (Hr : tty Γ (tInl (REFL kA)) (EIdTy kA X a a)) by (apply ty_refl_E; auto).
  assert (Hr' : tty Γ (tInl (REFL kA)) (EIdTy kA X a b)) by (eapply T_conv; [exact Hr | apply eq_EIdTy_b; auto]).
  assert (Hcode : teq Γ (tApp2 f a (tInl (REFL kA))) (tApp2 f b (tInl (REFL kA))) (codeTy kB))
    by (apply (eq_f2app kA kB _ X a); [exact Hf | exact Qab | apply E_refl, Hr]).
  pose proof (HE_cong kA kB Γ X f f u u a a b a (tInl (REFL kA)) (tInl (REFL kA)) HG HX Ha Ha Hf Hf Hu Hu Hb Ha Hr' Hr
             (E_refl _ _ _ Ha) (E_refl _ _ _ Hf) (E_refl _ _ _ Hu) (E_sym _ _ _ _ Qab) (E_refl _ _ _ Hr')) as HEq.
  eapply E_trans.
  - apply (HC_cong kA kB Γ X f f u u a a b a (tInl (REFL kA)) (tInl (REFL kA)) HG HX Ha Ha Hf Hf Hu Hu Hb Ha Hr' Hr
             (E_refl _ _ _ Ha) (E_refl _ _ _ Hf) (E_refl _ _ _ Hu) (E_sym _ _ _ _ Qab) (E_refl _ _ _ Hr') hu hu Hhu Hhu (E_refl _ _ _ Hhu)).
  - eapply E_conv; [exact (HC_beta kA kB Γ X f u a hu HG HX Ha Hf Hu Hhu) |].
    apply eq_Elc; [exact HG | exact Hcode |]. apply E_sym. eapply E_conv; [exact HEq | apply eq_Ele; [exact HG | apply E_sym, Hcode]].
Qed.

Lemma hE_ueq G A C' a kA kC : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Hctx G A kA a)) (E C') (codeTy kC) -> tty (ctxE G) (E a) (Ele kA (E A)) ->
  teq (ctxE G) (Ele kC (E (inst2 C' a (trefl kA (tfint (tbox a)))))) (UT kA kC (tLam (tLam (E C'))) (E a)) (tSort (TU (lvl kC))).
Proof.
  intros HwE EA EC Ea. rewrite ctxE_Hctx in EC. rewrite E_inst2, E_reflH.
  apply eq_Ele; [exact HwE |]. apply E_sym.
  apply (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC); [exact Ea | apply ty_refl_E; auto].
Qed.

Lemma s_H_beta G A C' d a b x k kC : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) a A k ->
  Ptyp (elock Mflat :: G) b A k -> Pisty (Hctx G A k a) C' kC ->
  Ptyp G d (inst2 C' a (trefl k (tfint (tbox a)))) kC -> Ptyp G (trefl k x) (Hid k A a b) (kT (lvl k)) ->
  Ptmeq (elock Mflat :: G) a b A k ->
  Ptmeq G (tH k kC A C' d a b (trefl k x)) d (inst2 C' b (trefl k x)) kC.
Proof.
  intros IHA IHa IHb IHC IHd IHx IHab q Hq HW.
  destruct (s_H G A C' d a b (trefl k x) k kC IHA IHa IHb IHC IHd IHx q Hq HW) as (VH & EH & CH & _).
  pose proof (IHA q Hq HW) as VA. destruct (IHa q Hq HW) as (_ & Ea & Ca & _). destruct (IHb q Hq HW) as (_ & Eb & _).
  destruct (IHd q Hq HW) as (_ & Ed & Cd & _). destruct (IHab q Hq HW) as (_ & (_ & _ & Eab) & _).
  pose proof (Pwfq_Hctx q G A k a HW VA Ea Ca) as WH. pose proof (IHC q Hq WH) as VC.
  pose proof VA as [EA _]. pose proof VC as [EC _]. pose proof HW as (HwE & HwC & _).
  destruct (hE_parts G A C' d a k kC HwE EA EC Ed Ea) as [Hf Hu].
  pose proof EC as EC'. rewrite ctxE_Hctx in EC'.
  assert (HrA : tty (ctxE G) (tInl (REFL k)) (EIdTy k (E A) (E a) (E a))) by (apply ty_refl_E; auto).
  assert (Hrb : tty (ctxE G) (tInl (REFL k)) (EIdTy k (E A) (E a) (E b))) by (eapply T_conv; [exact HrA | apply eq_EIdTy_b; auto]).
  assert (Qcode : teq (ctxE G) (E (inst2 C' a (trefl k (tfint (tbox a))))) (E (inst2 C' b (trefl k x))) (codeTy kC)).
  { rewrite !E_inst2, !E_reflH. eapply E_trans; [apply E_sym, (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC'); [exact Ea | exact HrA] |].
    eapply E_trans; [apply (eq_f2app k kC _ (E A) (E a)); [exact Hf | exact Eab | apply E_refl, HrA] |].
    apply (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC'); [exact Eb | exact Hrb]. }
  split; [exact VH | split; [split; [exact EH | split] |]].
  - eapply T_conv; [exact Ed | apply eq_Ele; [exact HwE | exact Qcode]].
  - rewrite E_H, E_reflH.
    eapply E_conv; [apply (HE_beta_eq k kC _ (E A)); [exact HwE | exact EA | exact Ea | exact Eb | exact Hf | exact Hu | exact Eab] |].
    apply eq_Ele; [exact HwE |]. rewrite E_inst2, E_reflH. exact (hm_beta0 _ _ _ _ _ _ HwE EA Ea EC' _ _ Eb Hrb).
  - intros Hq1. specialize (HwC Hq1). specialize (Cd Hq1).
    destruct (hC_parts G A C' d a k kC HwE HwC EA EC Ed Ea Cd) as (Hcf & Hcu & Hhu).
    assert (HcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (Hcea : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (Hceb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (Qceab : teq (ctxC G) (Ec a) (Ec b) (Ele k (Ec A))) by (apply eC_eq; auto).
    assert (HrcA : tty (ctxC G) (tInl (REFL k)) (EIdTy k (Ec A) (Ec a) (Ec a))) by (apply ty_refl_E; auto).
    assert (Hrcb : tty (ctxC G) (tInl (REFL k)) (EIdTy k (Ec A) (Ec a) (Ec b))) by (eapply T_conv; [exact HrcA | apply eq_EIdTy_b; auto]).
    split; [exact (CH Hq1) | split].
    + eapply T_conv; [exact Cd | apply eq_Elc; [exact HwC | apply eC_eqcode; auto | apply E_refl, eC_ty; auto]].
    + rewrite C_H, Ec_refl.
      eapply E_conv; [apply (HC_beta_eq k kC _ (Ec A)); [exact HwC | exact HcA | exact Hcea | exact Hceb | exact Hcf | exact Hcu | exact Hhu | exact Qceab] |].
      apply eq_Elc; [exact HwC | | rewrite Ec_H, Ec_refl; apply E_refl; eapply ty_HE; eauto].
      rewrite Ec_inst2, Ec_refl. exact (hm_beta _ _ _ _ _ _ HwE EA Ea EC' ece (ctxC G) (Ec b) (tInl (REFL k)) HwC (rok_ece G) Hceb Hrcb).
Qed.

(** ** The congruence rule *)

Lemma hm_f_eq Γ kA kB EA Ea EC EC' : twf Γ -> tty Γ EA (codeTy kA) -> tty Γ Ea (Ele kA EA) ->
  teq (Ele (kT (lvl kA)) (idE kA (twk EA) (twk Ea) (tV 0)) :: Ele kA EA :: Γ) EC EC' (codeTy kB) ->
  teq Γ (tLam (tLam EC)) (tLam (tLam EC')) (FH kA kB EA Ea).
Proof.
  intros HG HA Ha Q. unfold FH.
  assert (G1 : twf (Ele kA EA :: Γ)) by (apply twf_extE; auto).
  assert (A1 : tty (Ele kA EA :: Γ) (twk EA) (codeTy kA)) by (eapply ty_wkcode; [exact HA | apply ty_Ele; auto]).
  assert (a1 : tty (Ele kA EA :: Γ) (twk Ea) (Ele kA (twk EA))) by (eapply T_wk'; [exact Ha | apply ty_Ele; auto | unfold twk; apply Ele_ren]).
  assert (y1 : tty (Ele kA EA :: Γ) (tV 0) (Ele kA (twk EA))) by (apply ty_v0E; auto).
  assert (HI : tty (Ele kA EA :: Γ) (EIdTy kA (twk EA) (twk Ea) (tV 0)) (tSort (TU (lvl kA)))) by (apply ty_EIdTy; auto).
  eapply C_lam; [apply ty_Ele; auto |].
  eapply C_lam; [exact HI |].
  eapply ctx_conv1_eq; [eapply twf_cons; [exact G1 | exact HI] | exact HI | | exact Q].
  apply E_sym, eq_Ele_idE; auto.
Qed.

Lemma sr_cong_H G A A' C' C'' d d' a a' b b' e e' k kC :
  Ptyeq (elock Mflat :: G) A A' k -> Ptyeq (Hctx G A k a) C' C'' kC ->
  Ptmeq G d d' (inst2 C' a (trefl k (tfint (tbox a)))) kC ->
  Ptmeq (elock Mflat :: G) a a' A k -> Ptmeq (elock Mflat :: G) b b' A k ->
  Ptmeq G e e' (Hid k A a b) (kT (lvl k)) ->
  Ptmeq G (tH k kC A C' d a b e) (tH k kC A' C'' d' a' b' e') (inst2 C' b e) kC.
Proof.
  intros IHA IHC IHd IHa IHb IHe q Hq HW.
  destruct (IHA q Hq HW) as (VA & _ & _ & _).
  destruct (IHa q Hq HW) as (_ & (Ea & Ea' & Eae) & Cas).
  destruct (IHb q Hq HW) as (_ & (Eb & Eb' & Ebe) & Cbs).
  destruct (IHe q Hq HW) as (_ & (Ee0 & Ee0' & Eee0) & Ces).
  destruct (IHd q Hq HW) as (_ & (Ed & Ed' & Ede) & Cds).
  pose proof (Pwfq_Hctx q G A k a HW VA Ea (fun Hq1 => proj1 (Cas Hq1))) as WH.
  destruct (IHC q Hq WH) as (VC & VC' & ECe & _).
  pose proof VA as [EA _]. pose proof VC as [EC _]. pose proof VC' as [EC'' _].
  pose proof HW as (HwE & HwC & _).
  pose proof EC as ECh. rewrite ctxE_Hctx in ECh. pose proof EC'' as ECh'. rewrite ctxE_Hctx in ECh'.
  pose proof ECe as ECeh. rewrite ctxE_Hctx in ECeh.
  (* the erased components *)
  destruct (hE_parts G A C' d a k kC HwE EA EC Ed Ea) as [Hf Hu].
  destruct (hE_parts G A C' d' a k kC HwE EA EC Ed' Ea) as [_ Hu'0].
  pose proof (hm_f _ _ _ _ _ _ HwE EA Ea ECh') as Hf'0.
  pose proof (hm_f_eq _ _ _ _ _ _ _ HwE EA Ea ECeh) as Qf.
  assert (Hf' : tty (ctxE G) (tLam (tLam (E C''))) (FH k kC (E A) (E a'))) by exact (FH_conv k kC (ctxE G) (E A) (E a) (E a') _ HwE EA Ea Eae Hf'0).
  assert (HrA : tty (ctxE G) (tInl (REFL k)) (EIdTy k (E A) (E a) (E a))) by (apply ty_refl_E; auto).
  assert (Qcu : teq (ctxE G) (tApp2 (tLam (tLam (E C'))) (E a) (tInl (REFL k))) (tApp2 (tLam (tLam (E C''))) (E a') (tInl (REFL k))) (codeTy kC))
    by (apply (eq_f2app2 k kC _ (E A) (E a)); [exact Qf | exact Eae | apply E_refl, HrA]).
  assert (Hu' : tty (ctxE G) (E d') (UT k kC (tLam (tLam (E C''))) (E a'))) by (eapply T_conv; [exact Hu'0 | apply eq_Ele; [exact HwE | exact Qcu]]).
  assert (Qu : teq (ctxE G) (E d) (E d') (UT k kC (tLam (tLam (E C'))) (E a))) by (eapply E_conv; [exact Ede | apply (hE_ueq G A C' a k kC); auto]).
  pose proof Ee0 as Ee. rewrite E_Hid in Ee, Ee0', Eee0.
  assert (He : tty (ctxE G) (E e) (EIdTy k (E A) (E a) (E b))) by (eapply T_conv; [exact Ee | apply eq_Ele_idE; auto]).
  assert (Qe : teq (ctxE G) (E e) (E e') (EIdTy k (E A) (E a) (E b))) by (eapply E_conv; [exact Eee0 | apply eq_Ele_idE; auto]).
  assert (He' : tty (ctxE G) (E e') (EIdTy k (E A) (E a') (E b'))).
  { eapply T_conv; [exact Ee0' |]. eapply (E_trans _ _ (Ele (kT (lvl k)) (idE k (E A) (E a') (E b'))));
      [apply (eq_Ele _ (kT (lvl k))); [exact HwE |] | exact (eq_Ele_idE _ k _ _ _ HwE EA Ea' Eb')].
    apply (eq_idE _ k HwE (E A) (E A) (E a) (E a') (E b) (E b')); auto. apply E_refl; auto. }
  pose proof (HE_cong k kC (ctxE G) (E A) _ _ _ _ _ _ _ _ _ _ HwE EA Ea Ea' Hf Hf' Hu Hu' Eb Eb' He He' Eae Qf Qu Ebe Qe) as HEeq.
  assert (Hbeta : teq (ctxE G) (tApp2 (tLam (tLam (E C'))) (E b) (E e)) (E (inst2 C' b e)) (codeTy kC)).
  { rewrite E_inst2. exact (hm_beta0 _ _ _ _ _ _ HwE EA Ea ECh _ _ Eb He). }
  assert (Capp : teq (ctxE G) (tApp2 (tLam (tLam (E C'))) (E b) (E e)) (tApp2 (tLam (tLam (E C''))) (E b') (E e')) (codeTy kC))
    by (apply (eq_f2app2 k kC _ (E A) (E a)); [exact Qf | exact Ebe | exact Qe]).
  split; [apply (Vty_inst2H q G A C' a b e k kC HW WH VC Eb Ee0); intros Hq1; [exact (proj1 (Cbs Hq1)) | exact (proj1 (Ces Hq1))] |].
  split.
  { split; [| split].
    - apply H_E; auto.
    - rewrite E_H. eapply T_conv; [eapply ty_HE; [exact HwE | exact EA | exact Ea' | exact Hf' | exact Hu' | exact Eb' | exact He'] |].
      apply eq_Ele; [exact HwE |]. eapply E_trans; [apply E_sym, Capp | exact Hbeta].
    - rewrite !E_H. eapply E_conv; [exact HEeq | apply eq_Ele; [exact HwE | exact Hbeta]]. }
  (* the contracted layer *)
  intros Hq1. specialize (HwC Hq1).
  destruct (Cds Hq1) as (Cd & Cd' & Cde).
  destruct (hC_parts G A C' d a k kC HwE HwC EA EC Ed Ea Cd) as (Hcf & Hcu & Hhu).
  assert (HcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (Hcea : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Hcea' : tty (ctxC G) (Ec a') (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Hceb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Hceb' : tty (ctxC G) (Ec b') (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Qcea : teq (ctxC G) (Ec a) (Ec a') (Ele k (Ec A))) by (apply eC_eq; auto).
  assert (Qceb : teq (ctxC G) (Ec b) (Ec b') (Ele k (Ec A))) by (apply eC_eq; auto).
  assert (Hcee : tty (ctxC G) (Ec e) (EIdTy k (Ec A) (Ec a) (Ec b))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact He]. }
  assert (Hcee' : tty (ctxC G) (Ec e') (EIdTy k (Ec A) (Ec a') (Ec b'))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact He']. }
  assert (Qcee : teq (ctxC G) (Ec e) (Ec e') (EIdTy k (Ec A) (Ec a) (Ec b))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qe]. }
  assert (Hcf' : tty (ctxC G) (tren ece (tLam (tLam (E C'')))) (FH k kC (Ec A) (Ec a'))).
  { unfold Ec. rewrite <- FH_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hf']. }
  assert (Qcf : teq (ctxC G) (tren ece (tLam (tLam (E C')))) (tren ece (tLam (tLam (E C'')))) (FH k kC (Ec A) (Ec a))).
  { unfold Ec. rewrite <- FH_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qf]. }
  assert (Hcu' : tty (ctxC G) (Ec d') (UT k kC (tren ece (tLam (tLam (E C'')))) (Ec a'))).
  { unfold Ec. rewrite <- UT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hu']. }
  assert (Qcu' : teq (ctxC G) (Ec d) (Ec d') (UT k kC (tren ece (tLam (tLam (E C')))) (Ec a))).
  { unfold Ec. rewrite <- UT_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qu]. }
  assert (HrcA : tty (ctxC G) (tInl (REFL k)) (EIdTy k (Ec A) (Ec a) (Ec a))) by (apply ty_refl_E; auto).
  assert (Hbd : teq (ctxC G) (Ec (inst2 C' a (trefl k (tfint (tbox a))))) (tApp2 (tren ece (tLam (tLam (E C')))) (Ec a) (tInl (REFL k))) (codeTy kC)).
  { rewrite Ec_inst2, Ec_refl. apply E_sym.
    exact (hm_beta _ _ _ _ _ _ HwE EA Ea ECh ece (ctxC G) (Ec a) (tInl (REFL k)) HwC (rok_ece G) Hcea HrcA). }
  assert (Hhu' : tty (ctxC G) (C d') (HUT k kC (tren ece (tLam (tLam (E C'')))) (Ec d') (Ec a'))).
  { unfold HUT. eapply T_conv; [exact Cd' |]. apply eq_Elc; [exact HwC | | apply E_refl, eC_ty; auto].
    eapply E_trans; [exact Hbd |]. apply (eq_f2app2 k kC _ (Ec A) (Ec a)); [exact Qcf | exact Qcea | apply E_refl, HrcA]. }
  assert (Qhu : teq (ctxC G) (C d) (C d') (HUT k kC (tren ece (tLam (tLam (E C')))) (Ec d) (Ec a))).
  { unfold HUT. eapply E_conv; [exact Cde |]. apply eq_Elc; [exact HwC | exact Hbd | apply E_refl, eC_ty; auto]. }
  pose proof (HC_cong k kC (ctxC G) (Ec A) _ _ _ _ _ _ _ _ _ _ HwC HcA Hcea Hcea' Hcf Hcf' Hcu Hcu' Hceb Hceb' Hcee Hcee'
                Qcea Qcf Qcu' Qceb Qcee _ _ Hhu Hhu' Qhu) as HCeq.
  assert (Hbetac : teq (ctxC G) (tApp2 (tren ece (tLam (tLam (E C')))) (Ec b) (Ec e)) (Ec (inst2 C' b e)) (codeTy kC)).
  { rewrite Ec_inst2. exact (hm_beta _ _ _ _ _ _ HwE EA Ea ECh ece (ctxC G) (Ec b) (Ec e) HwC (rok_ece G) Hceb Hcee). }
  assert (Cappc : teq (ctxC G) (tApp2 (tren ece (tLam (tLam (E C')))) (Ec b) (Ec e))
                    (tApp2 (tren ece (tLam (tLam (E C'')))) (Ec b') (Ec e')) (codeTy kC))
    by (apply (eq_f2app2 k kC _ (Ec A) (Ec a)); [exact Qcf | exact Qceb | exact Qcee]).
  split; [| split].
  - apply H_C; auto.
  - rewrite C_H, Ec_H.
    eapply T_conv; [eapply ty_HC; [exact HwC | exact HcA | exact Hcea' | exact Hcf' | exact Hcu' | exact Hceb' | exact Hhu' | exact Hcee'] |].
    apply eq_Elc; [exact HwC | eapply E_trans; [apply E_sym, Cappc | exact Hbetac] |].
    apply E_refl. eapply ty_HE; [exact HwC | exact HcA | exact Hcea' | exact Hcf' | exact Hcu' | exact Hceb' | exact Hcee'].
  - rewrite !C_H, Ec_H. eapply E_conv; [exact HCeq |].
    apply eq_Elc; [exact HwC | exact Hbetac |].
    apply E_refl. eapply ty_HE; [exact HwC | exact HcA | exact Hcea | exact Hcf | exact Hcu | exact Hceb | exact Hcee].
Qed.
