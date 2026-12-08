(** * Soundness: [∀] as an intersection.

    [∀(x : A). B] is an intersection over a domain [A] of any sort. In the
    erased layer it is the code of [B] at the error point of [A]; [Λ] is
    its body at the error point, and instantiation is the function itself.
    The validity predicate of [∀(x : A). B] quantifies over every element
    of [A] (in all three layers), with the predicate of [B] at that point.

    Two judgemental equalities of the target make this typecheck. Both come
    from premises whose context has [♯] and [¶]; the translation ignores
    the lock, and the restriction lowers the phase to the erased and
    contracted layers, which is exactly what is needed:
    - the formation premise [B[x] ≡ B[y]] gives the equality of erased codes
      [B[x] ≡ B[err]], which retypes an element of [B[err]] at [B[x]];
    - the premise of [Λ], [b[x] ≡ b[y]], gives [b[x] ≡ b[err]] in the
      erased and contracted layers, which validates [β] and the validity
      of [Λ]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundCong SoundCongPi SoundSubst SoundCongMisc.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Sorts *)

Lemma Ele_kpi kA k a : Ele (kpi kA k) a = Ele k a. Proof. destruct k; reflexivity. Qed.
Lemma Elc_kpi kA k a x : Elc (kpi kA k) a x = Elc k a x. Proof. destruct k; reflexivity. Qed.
Lemma Elv_kpi kA k p x y : Elv (kpi kA k) p x y = Elv k p x y. Proof. destruct k; reflexivity. Qed.
Lemma PredTy_kpi kA k a : PredTy (kpi kA k) a = PredTy k a. Proof. destruct k; reflexivity. Qed.

Lemma sub_TCodeTy_le G i j : twf G -> i <= j -> tsub G (TCodeTy i) (TCodeTy j).
Proof.
  intros HG H. induction H.
  - apply (S_conv _ _ _ (TU (S i))). apply E_refl, ty_TCodeTy, HG.
  - eapply S_trans; [exact IHle | apply sub_TCodeTy, HG].
Qed.

Lemma sub_GCodeTy_le G i j : twf G -> i <= j -> tsub G (GCodeTy i) (GCodeTy j).
Proof.
  intros HG H. induction H.
  - apply (S_conv _ _ _ (TU (S i))). apply E_refl, ty_GCodeTy, HG.
  - eapply S_trans; [exact IHle | apply sub_GCodeTy, HG].
Qed.

Lemma sub_codeTy_kpi G kA k : twf G -> tsub G (codeTy k) (codeTy (kpi kA k)).
Proof.
  intros HG. destruct k as [j|j|]; cbn [kpi codeTy].
  - apply sub_TCodeTy_le; [exact HG | lia].
  - apply sub_GCodeTy_le; [exact HG | lia].
  - apply (S_conv _ _ _ (TU 0)). apply E_refl, T_unit, HG.
Qed.

(** ** The erased code *)

Lemma ty_fallE Γ kA k EA EB : twf Γ -> tty Γ EA (codeTy kA) -> tty (Ele kA EA :: Γ) EB (codeTy k) ->
  tty Γ (fallE kA EA EB) (codeTy k).
Proof.
  intros HG HA HB. unfold fallE. rewrite <- (codeTy_sub (scons (erre kA EA) tV) k).
  change (tsubst (scons (erre kA EA) tV) (codeTy k)) with (tinst (codeTy k) (erre kA EA)).
  eapply T_subst; [apply ty_Ele; [exact HG | exact HA] | exact HB | apply ty_erre; [exact HG | exact HA]].
Qed.

Lemma Ec_fall kA k A B : Ec (tfall kA k A B) = fallE kA (Ec A) (tren (upr ece) (E B)).
Proof. unfold Ec at 1. cbn [E]. apply fallE_ren'. Qed.

Lemma Cv_fall kA k A B : Cv (tfall kA k A B) = fallC kA k (Ev A) (Cv A) (tren (upr (upr evc)) (C B)).
Proof. unfold Cv at 1. cbn [C]. rewrite fallC_ren, Cv_Ec. reflexivity. Qed.

(** ** The second variable at the error point *)

Definition erE (kA : kind) (EA : ttm) : nat -> ttm := scons (erre kA (twk EA)) tV.
Definition erC (kA : kind) (EcA : ttm) : nat -> ttm :=
  scons (errc kA (twk (twk EcA)) (erre kA (twk (twk EcA)))) (scons (erre kA (twk (twk EcA))) tV).

Lemma erE_wk kA EA X : tsubst (erE kA EA) (twk X) = X. Proof. apply sc_wk. Qed.

Lemma erE_uprS kA EA X : tsubst (erE kA EA) (tren (upr S) X) = twk (fallE kA EA X).
Proof.
  unfold fallE, tinst, twk. rewrite tsubst_tren, tren_tsubst. apply tsubst_ext. intros [|n]; cbn; [|reflexivity].
  unfold erE, twk. cbn. rewrite erre_ren. reflexivity.
Qed.

Lemma erC_wk2 kA EcA X : tsubst (erC kA EcA) (twk (twk X)) = X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_id_ext. intros n; reflexivity. Qed.

Lemma r2_uprS' m : r2 (Syntax.upr S) m = upr (upr (fun n => S (S n))) m.
Proof. rewrite r2_upr. apply upr_ext. intros n. apply upr_ext. intros k. apply r2_S. Qed.

Lemma erC_r2 kA EcA X : tsubst (erC kA EcA) (tren (r2 (Syntax.upr S)) X) = twk (twk (tsubst (errsub kA EcA) X)).
Proof.
  unfold twk. rewrite tsubst_tren, !tren_tsubst. apply tsubst_ext. intros n. rewrite r2_uprS'.
  destruct n as [|[|n]]; cbn; unfold erC, errsub, twk; cbn; repeat (rewrite ?errc_ren, ?erre_ren); rewrite ?tren_tren;
    reflexivity.
Qed.

Lemma errsub_wk2 kA EcA X : tsubst (errsub kA EcA) (twk (twk X)) = X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_id_ext. intros n; reflexivity. Qed.

Lemma errsub_Ec kA A t : tsubst (errsub kA (Ec A)) (Ec t) = tren ece (fallE kA (E A) (E t)).
Proof.
  unfold Ec, fallE, tinst. rewrite tsubst_tren, tren_tsubst. apply tsubst_ext. intros [|n]; cbn.
  - unfold errsub. cbn. rewrite erre_ren. reflexivity.
  - unfold errsub, ece. cbn. replace (n + S n) with (S (n + n)) by lia. reflexivity.
Qed.

Lemma sbs_erE G A kA : twf (ctxE (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  sbs (erE kA (E A)) (ctxE (evar A kA :: G)) (ctxE (evar (Syntax.wk A) kA :: evar A kA :: G)).
Proof.
  intros HG HA. cbn [ctxE]. rewrite E_wk. cbn [ctxE] in HG.
  assert (HAs : tty (ctxE G) (Ele kA (E A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact (proj1 (twf_inv _ _ HG)) | exact HA]).
  apply sbs_scons; [exact HG | apply sbs_id, HG |]. rewrite tsubst_id.
  apply ty_erre; [exact HG | eapply ty_wkcode; [exact HA | exact HAs]].
Qed.

Lemma sbs_erC G A kA : twf (ctxC (evar A kA :: G)) -> tty (ctxC G) (Ec A) (codeTy kA) ->
  sbs (erC kA (Ec A)) (ctxC (evar A kA :: G)) (ctxC (evar (Syntax.wk A) kA :: evar A kA :: G)).
Proof.
  intros HG HA. cbn [ctxC]. rewrite Ec_wk. cbn [ctxC] in HG.
  pose proof (proj1 (twf_inv _ _ HG)) as HG1. pose proof (proj1 (twf_inv _ _ HG1)) as HG0.
  destruct (twf_inv _ _ HG) as [_ [s Hs]].
  assert (HAs : tty (ctxC G) (Ele kA (Ec A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact HG0 | exact HA]).
  assert (HA2 : tty (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G) (twk (twk (Ec A))) (codeTy kA)).
  { eapply ty_wkcode; [eapply ty_wkcode; [exact HA | exact HAs] | exact Hs]. }
  assert (He : tty (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G) (erre kA (twk (twk (Ec A)))) (Ele kA (twk (twk (Ec A)))))
    by (apply ty_erre; [exact HG | exact HA2]).
  apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact He] |].
  change (tsubst (scons (erre kA (twk (twk (Ec A)))) tV) (Elc kA (twk (twk (twk (Ec A)))) (tV 0)))
    with (tinst (Elc kA (twk (twk (twk (Ec A)))) (tV 0)) (erre kA (twk (twk (Ec A))))).
  rewrite inst_Elc_wk. apply ty_errc; [exact HG | exact HA2 | exact He].
Qed.

Lemma sbs_errsub G A kA : twf (ctxC G) -> tty (ctxC G) (Ec A) (codeTy kA) ->
  sbs (errsub kA (Ec A)) (ctxC G) (ctxC (evar A kA :: G)).
Proof.
  intros HG HA. cbn [ctxC].
  assert (He : tty (ctxC G) (erre kA (Ec A)) (Ele kA (Ec A))) by (apply ty_erre; [exact HG | exact HA]).
  apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact He] |].
  change (tsubst (scons (erre kA (Ec A)) tV) (Elc kA (twk (Ec A)) (tV 0))) with (tinst (Elc kA (twk (Ec A)) (tV 0)) (erre kA (Ec A))).
  rewrite inst_Elc_wk. apply ty_errc; [exact HG | exact HA | exact He].
Qed.

(** ** The premises at the error point *)

Definition fctx (G : ctx) (A : tm) (kA : kind) : ctx :=
  erestr :: elock Msharp :: evar (Syntax.wk A) kA :: evar A kA :: G.

Lemma Pwfq_fctx q G A kA : Pwfq q G -> Vty q G A kA -> Pwfq q (fctx G A kA).
Proof.
  intros HW VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. unfold fctx.
  apply (proj2 (Pwfq_restr _ _)), (proj2 (Pwfq_lock _ _ _)).
  apply Pwfq_ext; [exact HW1 | exact (Vty_wk _ _ _ _ _ _ HW1 VA)].
Qed.

Lemma ph_fctx G A kA : ph (fctx G A kA) = min 1 (ph G). Proof. reflexivity. Qed.

Lemma tren_ece_wk X : tren ece (twk X) = twk (twk (tren ece X)).
Proof. unfold twk. rewrite !tren_tren. apply tren_ext. intros n. unfold ece. lia. Qed.

Lemma tren_eve_wk X : tren eve (twk X) = twk (twk (twk (tren eve X))).
Proof. unfold twk. rewrite !tren_tren. apply tren_ext. intros n. unfold eve. lia. Qed.

Lemma tren_evc_wk2 X : tren evc (twk (twk X)) = twk (twk (twk (tren evc X))).
Proof. unfold twk. rewrite !tren_tren. apply tren_ext. intros n. apply evc_SS. Qed.

(** The formation premise: [B] equals its value at the error point. *)
Lemma cst_E q G A kA B k : Pwfq q G -> Vty q G A kA ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  teq (ctxE (evar A kA :: G)) (E B) (twk (fallE kA (E A) (E B))) (codeTy k).
Proof.
  intros HW VA H. pose proof (Pwfq_fctx _ _ _ _ HW VA) as HWf.
  destruct (H 0 (Nat.le_0_l _) (Pwfq_mono _ 0 _ (Nat.le_0_l _) HWf)) as (_ & _ & HE & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as (HwE1 & _).
  pose proof (subst_eq _ _ _ _ _ _ HwE1 (sbs_erE G A kA HwE1 (proj1 VA)) HE) as R.
  rewrite codeTy_sub, E_wk, erE_wk, E_ren, tren_Supr, erE_uprS in R. exact R.
Qed.

Lemma cst_C q G A kA B k : 1 <= q -> Pwfq q G -> Vty q G A kA ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  teq (ctxC (evar A kA :: G)) (Ec B) (twk (twk (Ec (tfall kA k A B)))) (codeTy k).
Proof.
  intros Hq HW VA H. pose proof (cst_E q G A kA B k HW VA H) as R.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as (_ & HwC1 & _).
  pose proof (proj2 (embC _ (HwC1 Hq)) _ _ _ R) as R'. rewrite codeTy_ren, tren_ece_wk in R'. exact R'.
Qed.

(** The premise of [Λ]: the body equals its value at the error point, in
    the erased and the contracted layer. *)
Lemma lam_E q G A kA b B k : Pwfq q G -> Vty q G A kA ->
  Ptmeq (fctx G A kA) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  tty (ctxE (evar A kA :: G)) (twk (fallE kA (E A) (E b))) (Ele k (E B)) /\
  teq (ctxE (evar A kA :: G)) (E b) (twk (fallE kA (E A) (E b))) (Ele k (E B)).
Proof.
  intros HW VA H. pose proof (Pwfq_fctx _ _ _ _ HW VA) as HWf.
  destruct (H 0 (Nat.le_0_l _) (Pwfq_mono _ 0 _ (Nat.le_0_l _) HWf)) as (_ & (_ & T2 & EQ) & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as (HwE1 & _).
  pose proof (sbs_erE G A kA HwE1 (proj1 VA)) as Hs.
  pose proof (subst_ty _ _ _ _ _ HwE1 Hs T2) as R1. pose proof (subst_eq _ _ _ _ _ _ HwE1 Hs EQ) as R2.
  rewrite ?Ele_sub, ?E_wk, ?erE_wk, ?E_ren, ?tren_Supr, ?erE_uprS in R1.
  rewrite ?Ele_sub, ?E_wk, ?erE_wk, ?E_ren, ?tren_Supr, ?erE_uprS in R2. split; [exact R1 | exact R2].
Qed.

Lemma lam_C q G A kA b B k : 1 <= q -> q <= ph G -> Pwfq q G -> Vty q G A kA ->
  Ptmeq (fctx G A kA) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  tty (ctxC (evar A kA :: G)) (twk (twk (C (Syntax.tLam kA k A b)))) (Elc k (Ec B) (twk (twk (Ec (Syntax.tLam kA k A b))))) /\
  teq (ctxC (evar A kA :: G)) (C b) (twk (twk (C (Syntax.tLam kA k A b)))) (Elc k (Ec B) (Ec b)).
Proof.
  intros Hq1 Hq HW VA H. pose proof (Pwfq_fctx _ _ _ _ HW VA) as HWf.
  assert (Hph : 1 <= ph (fctx G A kA)) by (rewrite ph_fctx; lia).
  destruct (H 1 Hph (Pwfq_mono _ 1 _ Hq1 HWf)) as (_ & _ & HC). destruct (HC (le_n 1)) as (_ & T2 & EQ).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as (_ & HwC1 & _). specialize (HwC1 Hq1).
  pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
  pose proof (sbs_erC G A kA HwC1 (eC_code G A kA HwC (proj1 VA))) as Hs.
  pose proof (subst_ty _ _ _ _ _ HwC1 Hs T2) as R1. pose proof (subst_eq _ _ _ _ _ _ HwC1 Hs EQ) as R2.
  rewrite ?Elc_sub, ?Ec_wk, ?C_wk, ?erC_wk2, ?Ec_ren, ?C_ren, ?erC_r2, ?errsub_Ec in R1.
  rewrite ?Elc_sub, ?Ec_wk, ?C_wk, ?erC_wk2, ?Ec_ren, ?C_ren, ?erC_r2, ?errsub_Ec in R2.
  split; [exact R1 | exact R2].
Qed.

(** ** The validity predicate *)

Section FallBody.
  Context (Γ : list ttm) (kA k : kind) (EcA CA F EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA)) (HF : tty Γ F (codeTy k))
    (HB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB))
    (Hc : teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k))
    (Δ : list ttm) (d : nat) (HD : twf Δ) (Hd : rok (plus d) Γ Δ).

  Local Notation Γx := (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ).
  Local Notation Γ3 := (Ele kA (tren (plus d) EcA) :: Δ).
  Local Notation Γ4 := (Elc kA (tren (plus (S d)) EcA) (tV 0) :: Γ3).
  Local Notation Γ5 := (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0) :: Γ4).

  Lemma fb_A0 : tty Δ (tren (plus d) EcA) (codeTy kA).
  Proof. eapply ty_ren'; [exact HD | exact Hd | exact HA | apply codeTy_ren]. Qed.
  Lemma fb_G3 : twf Γ3. Proof. apply twf_extE; [exact HD | exact fb_A0]. Qed.
  Lemma fb_r3 : rok (plus (S d)) Γ Γ3. Proof. exact (rok_comp _ _ _ _ _ Hd (rok_wk _ _)). Qed.
  Lemma fb_A1 : tty Γ3 (tren (plus (S d)) EcA) (codeTy kA).
  Proof. eapply ty_ren'; [exact fb_G3 | exact fb_r3 | exact HA | apply codeTy_ren]. Qed.
  Lemma fb_c3 : tty Γ3 (Elc kA (tren (plus (S d)) EcA) (tV 0)) (tSort (TU (lvl kA))).
  Proof.
    apply ty_Elc; [exact fb_G3 | exact fb_A1 |]. eapply T_var'; [exact fb_G3 |]. cbn. unfold twk.
    rewrite Ele_ren, tren_tren. reflexivity.
  Qed.
  Lemma fb_G4 : twf Γ4. Proof. eapply twf_cons; [exact fb_G3 | exact fb_c3]. Qed.
  Lemma fb_r4 : rok (plus (S (S d))) Γ Γ4. Proof. exact (rok_comp _ _ _ _ _ fb_r3 (rok_wk _ _)). Qed.
  Lemma fb_A2 : tty Γ4 (tren (plus (S (S d))) EcA) (codeTy kA).
  Proof. eapply ty_ren'; [exact fb_G4 | exact fb_r4 | exact HA | apply codeTy_ren]. Qed.
  Lemma fb_v4 : tty Γ4 (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (tSort TS).
  Proof.
    apply (ty_Elv _ _ (tren (plus (S (S d))) EcA)); [exact fb_G4 | exact fb_A2 | | |].
    - eapply ty_ren'; [exact fb_G4 | exact fb_r4 | exact HCA | apply PredTy_ren].
    - eapply T_var'; [exact fb_G4 |]. cbn. unfold twk. rewrite !Ele_ren, !tren_tren. reflexivity.
    - eapply T_var'; [exact fb_G4 |]. cbn. unfold twk. rewrite !Elc_ren, !tren_tren. reflexivity.
  Qed.
  Lemma fb_G5 : twf Γ5. Proof. eapply twf_cons; [exact fb_G4 | exact fb_v4]. Qed.
  Lemma fb_r5 : rok (plus (S (S (S d)))) Γ Γ5. Proof. exact (rok_comp _ _ _ _ _ fb_r4 (rok_wk _ _)). Qed.

  Lemma fb_rC : rok (rC (S (S (S d)))) Γx Γ5.
  Proof.
    intros [|[|n]] T E'; cbn in E'.
    - injection E' as <-. unfold rC. cbn. unfold twk. rewrite ?Elc_ren, ?tren_tren. reflexivity.
    - injection E' as <-. unfold rC. cbn. unfold twk. rewrite ?Ele_ren, ?tren_tren. reflexivity.
    - destruct (tnth Γ n) as [t|] eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
      unfold rC at 1. change (S (S (S d)) + n) with (plus (S (S (S d))) n). rewrite (fb_r5 n t Hn).
      f_equal. unfold twk. rewrite !tren_tren. apply tren_ext. intros m. reflexivity.
  Qed.

  Lemma fb_c5 : teq Γ5 (tren (rC (S (S (S d)))) EB) (tren (plus (S (S (S d)))) F) (codeTy k).
  Proof.
    pose proof (eq_ren _ _ _ _ _ _ fb_G5 fb_rC Hc) as R. rewrite codeTy_ren in R.
    replace (tren (plus (S (S (S d)))) F) with (tren (rC (S (S (S d)))) (twk (twk F))); [exact R |].
    unfold twk. rewrite !tren_tren. apply tren_ext. intros m. reflexivity.
  Qed.

  Lemma fb_body X Y :
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    tty Δ (tPi (Ele kA (tren (plus d) EcA)) (tPi (Elc kA (tren (plus (S d)) EcA) (tV 0))
            (tPi (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB) X Y))))
        (tSort TS).
  Proof.
    intros HX HY. specialize (HX fb_G5). specialize (HY fb_G5).
    eapply T_piS; [apply ty_Ele; [exact HD | exact fb_A0] |].
    eapply T_piS; [exact fb_c3 |].
    eapply T_piS; [exact fb_v4 |].
    apply (ty_Elv _ _ (tren (rC (S (S (S d)))) EB)); [exact fb_G5 | | | |].
    - eapply ty_ren'; [exact fb_G5 | exact fb_rC | exact HB | apply codeTy_ren].
    - eapply ty_ren'; [exact fb_G5 | exact fb_rC | exact HCB | apply PredTy_ren].
    - eapply T_conv; [exact HX | apply (eq_Ele _ _ _ _ fb_G5), E_sym, fb_c5].
    - eapply T_conv; [exact HY | apply eq_Elc; [exact fb_G5 | apply E_sym, fb_c5 | apply E_refl, HX]].
  Qed.
  Lemma fb_body_eq EcA' CA' CB' X Y :
    teq Γ EcA EcA' (codeTy kA) -> teq Γ CA CA' (PredTy kA EcA) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy k EB) ->
    (twf Γ5 -> tty Γ5 X (Ele k (tren (plus (S (S (S d)))) F))) ->
    (twf Γ5 -> tty Γ5 Y (Elc k (tren (plus (S (S (S d)))) F) X)) ->
    teq Δ (tPi (Ele kA (tren (plus d) EcA)) (tPi (Elc kA (tren (plus (S d)) EcA) (tV 0))
            (tPi (Elv kA (tren (plus (S (S d))) CA) (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB) X Y))))
          (tPi (Ele kA (tren (plus d) EcA')) (tPi (Elc kA (tren (plus (S d)) EcA') (tV 0))
            (tPi (Elv kA (tren (plus (S (S d))) CA') (tV 1) (tV 0)) (Elv k (tren (rC (S (S (S d)))) CB') X Y))))
          (tSort TS).
  Proof.
    intros QA QCA QCB HX HY. specialize (HX fb_G5). specialize (HY fb_G5).
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [apply ty_Ele; [exact HD | exact fb_A0] |
      apply eq_Ele; [exact HD | eapply eq_ren'; [exact HD | exact Hd | exact QA | apply codeTy_ren]] |].
    apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact fb_c3 | |].
    { apply eq_Elc; [exact fb_G3 | eapply eq_ren'; [exact fb_G3 | exact fb_r3 | exact QA | apply codeTy_ren] |].
      apply E_refl. eapply T_var'; [exact fb_G3 |]. cbn. unfold twk. rewrite Ele_ren, tren_tren. reflexivity. }
    apply (C_pi _ _ _ _ _ TS TS); [exact fb_v4 | |].
    { eapply (eq_Elv _ _ (tren (plus (S (S d))) EcA)).
      - eapply eq_ren'; [exact fb_G4 | exact fb_r4 | exact QCA | apply PredTy_ren].
      - apply E_refl. eapply T_var'; [exact fb_G4 |]. cbn. unfold twk. rewrite !Ele_ren, !tren_tren. reflexivity.
      - apply E_refl. eapply T_var'; [exact fb_G4 |]. cbn. unfold twk. rewrite !Elc_ren, !tren_tren. reflexivity. }
    eapply (eq_Elv _ _ (tren (rC (S (S (S d)))) EB)).
    - eapply eq_ren'; [exact fb_G5 | exact fb_rC | exact QCB | apply PredTy_ren].
    - apply E_refl. eapply T_conv; [exact HX | apply (eq_Ele _ _ _ _ fb_G5), E_sym, fb_c5].
    - apply E_refl. eapply T_conv; [exact HY | apply eq_Elc; [exact fb_G5 | apply E_sym, fb_c5 | apply E_refl, HX]].
  Qed.
End FallBody.

Lemma tren_plus0 X : tren (plus 0) X = X.
Proof. rewrite tren_as_tsubst. apply tsubst_id_ext. intros n; reflexivity. Qed.

Definition fallBodyT kA kB EcA CA CB :=
  tPi (Ele kA (tren (plus 2) EcA)) (tPi (Elc kA (tren (plus 3) EcA) (tV 0))
    (tPi (Elv kA (tren (plus 4) CA) (tV 1) (tV 0)) (Elv kB (tren (rC 5) CB) (tV 4) (tV 3)))).

Definition fallBodyG kA kB EcA CA CB :=
  tPi (Ele kA (twk EcA)) (tPi (Elc kA (tren (plus 2) EcA) (tV 0))
    (tPi (Elv kA (tren (plus 3) CA) (tV 1) (tV 0)) (Elv kB (tren (rC 4) CB) tTt (tV 3)))).

Section FallC.
  Context (Γ : list ttm) (kA : kind) (EcA CA F EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA)).

  Lemma ty_fallBodyT j :
    tty Γ F (codeTy (kT j)) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy (kT j)) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kT j) EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy (kT j)) ->
    tty (Elc (kT j) (twk F) (tV 0) :: Ele (kT j) F :: Γ) (fallBodyT kA (kT j) EcA CA CB) (tSort TS).
  Proof.
    intros HF HB HCB Hc.
    assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
    assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
    assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
    { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
    assert (HD : twf (tApp (cC (twk F)) (tV 0) :: cE F :: Γ)) by (eapply twf_cons; eauto).
    exact (fb_body Γ kA (kT j) EcA CA F EB CB HA HCA HB HCB Hc _ 2 HD (rok_plus2 _ _ _) (tV 4) (tV 3)
             (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))
             (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
  Qed.

  Lemma ty_fallBodyG j :
    tty Γ F (codeTy (kG j)) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy (kG j)) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kG j) EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy (kG j)) ->
    tty (tFst F :: Γ) (fallBodyG kA (kG j) EcA CA CB) (tSort TS).
  Proof.
    intros HF HB HCB Hc.
    assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
    assert (HD : twf (tFst F :: Γ)) by (eapply twf_cons; eauto).
    exact (fb_body Γ kA (kG j) EcA CA F EB CB HA HCA HB HCB Hc _ 1 HD (rok_wk _ _) tTt (tV 3)
             (fun H5 => T_tt _ H5)
             (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
  Qed.

  Lemma ty_fallC k :
    tty Γ F (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k) ->
    tty Γ (fallC kA k EcA CA CB) (PredTy k F).
  Proof.
    intros HF HB HCB Hc. destruct k as [j|j|]; cbn [fallC PredTy].
    - assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
      assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
      assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
      { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
      eapply T_lam; [exact HF1 |]. eapply T_lam; [exact HF2 |].
      exact (ty_fallBodyT j HF HB HCB Hc).
    - assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
      eapply T_lam; [exact HF1 |]. exact (ty_fallBodyG j HF HB HCB Hc).
    - pose proof (fb_body Γ kA kP EcA CA F EB CB HA HCA HB HCB Hc Γ 0 HG
                    (fun n T E' => ltac:(rewrite tren_plus0; exact E')) tTt tTt
                    (fun H5 => T_tt _ H5) (fun H5 => T_tt _ H5)) as H.
      rewrite !tren_plus0 in H. exact H.
  Qed.
  Lemma eq_fallC k EcA' CA' CB' :
    tty Γ F (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (codeTy k) ->
    tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy k EB) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) EB (twk (twk F)) (codeTy k) ->
    teq Γ EcA EcA' (codeTy kA) -> teq Γ CA CA' (PredTy kA EcA) ->
    teq (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB CB' (PredTy k EB) ->
    teq Γ (fallC kA k EcA CA CB) (fallC kA k EcA' CA' CB') (PredTy k F).
  Proof.
    intros HF HB HCB Hc QA QCA QCB. destruct k as [j|j|]; cbn [fallC PredTy].
    - assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
      assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
      assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
      { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
      assert (HD : twf (tApp (cC (twk F)) (tV 0) :: cE F :: Γ)) by (eapply twf_cons; eauto).
      eapply C_lam; [exact HF1 |]. eapply C_lam; [exact HF2 |].
      exact (fb_body_eq Γ kA (kT j) EcA CA F EB CB HA HCA Hc _ 2 HD (rok_plus2 _ _ _) EcA' CA' CB' (tV 4) (tV 3)
               QA QCA QCB
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
      assert (HD : twf (tFst F :: Γ)) by (eapply twf_cons; eauto).
      eapply C_lam; [exact HF1 |].
      exact (fb_body_eq Γ kA (kG j) EcA CA F EB CB HA HCA Hc _ 1 HD (rok_wk _ _) EcA' CA' CB' tTt (tV 3)
               QA QCA QCB (fun H5 => T_tt _ H5)
               (fun H5 => ltac:(eapply T_var'; [exact H5 | cbn; unfold twk; rn]))).
    - pose proof (fb_body_eq Γ kA kP EcA CA F EB CB HA HCA Hc Γ 0 HG
                    (fun n T E' => ltac:(rewrite tren_plus0; exact E')) EcA' CA' CB' tTt tTt QA QCA QCB
                    (fun H5 => T_tt _ H5) (fun H5 => T_tt _ H5)) as H.
      rewrite !tren_plus0 in H. exact H.
  Qed.
End FallC.

(** ** Formation *)

Lemma fallC_typed q G A B kA k : 1 <= q -> Pwfq q G -> Vty q G A kA ->
  tty (ctxE (evar A kA :: G)) (E B) (codeTy k) ->
  tty (ctxC G) (C A) (PredTy kA (Ec A)) -> tty (ctxC (evar A kA :: G)) (C B) (PredTy k (Ec B)) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  tty (ctxC G) (C (tfall kA k A B)) (PredTy (kpi kA k) (Ec (tfall kA k A B))).
Proof.
  intros Hq HW VA EB CA CB Hcst. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof HW as (HwE & HwC & _). pose proof HW1 as (_ & HwC1 & _). specialize (HwC Hq). specialize (HwC1 Hq).
  rewrite PredTy_kpi. cbn [C].
  apply (ty_fallC _ _ _ _ _ (Ec B)); [exact HwC | apply eC_code; [exact HwC | exact (proj1 VA)] | exact CA | | | exact CB |].
  - apply eC_code; [exact HwC |]. cbn [E]. apply ty_fallE; [exact HwE | exact (proj1 VA) | exact EB].
  - exact (eC_code (evar A kA :: G) B k HwC1 EB).
  - exact (cst_C q G A kA B k Hq HW VA Hcst).
Qed.

Lemma fall_typed q G A B kA k : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Vty q G (tfall kA k A B) (kpi kA k).
Proof.
  intros HW VA [EB CB] Hcst. pose proof HW as (HwE & _).
  split.
  - cbn [E]. eapply T_sub; [apply ty_fallE; [exact HwE | exact (proj1 VA) | exact EB] | apply sub_codeTy_kpi, HwE].
  - intros Hq2. apply (fallC_typed q); [lia | exact HW | exact VA | exact EB | apply (proj2 VA); lia | apply CB; lia | exact Hcst].
Qed.

Lemma s_fallform G A B kA k :
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G (tfall kA k A B) (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros IH1 IH2 IHc q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _).
  assert (VA : Vty q G A kA) by (apply Vty_code; auto; intros; apply HA2; lia).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IH2 q Hq HW1) as (_ & HB1 & HB2 & _).
  assert (VB : Vty q (evar A kA :: G) B k) by (apply Vty_code; auto; intros; apply HB2; lia).
  pose proof VA as [EA _]. pose proof VB as [EB _]. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | cbn [E]; eapply T_sub; [apply ty_fallE; [exact HwE | exact EA | exact EB] | apply sub_codeTy_kpi, HwE] | | reflexivity].
  intros Hq1. apply (fallC_typed q); [exact Hq1 | exact HW | exact VA | exact EB | | | exact IHc].
  - specialize (HA2 Hq1). unfold Ec in HA2 at 1. rewrite E_sort_ren in HA2.
    eapply T_conv; [exact HA2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
  - assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); auto).
    specialize (HB2 Hq1). unfold Ec in HB2 at 1. rewrite E_sort_ren in HB2.
    eapply T_conv; [exact HB2 | apply eq_Elc_sort; [auto | apply (eC_code (evar A kA :: G)); auto]].
Qed.

(** ** Decoding the validity of a ∀-type *)

Lemma fall_V_unfold q G A B kA k X Y : 2 <= q -> Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  tty (ctxV G) X (Ele k (Ev (tfall kA k A B))) -> tty (ctxV G) Y (Elc k (Ev (tfall kA k A B)) X) ->
  teq (ctxV G) (Elv k (Cv (tfall kA k A B)) X Y)
      (tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
         (Elv k (Cv B) (tren (fun n => S (S (S n))) X) (tren (fun n => S (S (S n))) Y))))) (tSort TS).
Proof.
  intros Hq2 HW VA VB Hcst HX HY. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  pose proof HW1 as (_ & HwC1 & _). specialize (HwC1 ltac:(lia)).
  pose proof VA as [EA CA]. specialize (CA Hq2). pose proof VB as [EB CB]. specialize (CB Hq2).
  set (Γ := ctxV G) in *.
  set (F := Ev (tfall kA k A B)) in *.
  set (CB3 := tren (upr (upr evc)) (C B)).
  set (EB3 := tren (upr (upr evc)) (Ec B)).
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HCvA : tty Γ (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HF : tty Γ F (codeTy k)) by (apply eV_code; [exact HwV | cbn [E]; apply ty_fallE; auto]).
  assert (HGx : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HB' : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) EB3 (codeTy k)).
  { eapply ty_ren'; [exact HGx | apply rok_V_bind | exact (eC_code (evar A kA :: G) B k HwC1 EB) | apply codeTy_ren]. }
  assert (HCB' : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) CB3 (PredTy k EB3)).
  { eapply ty_ren'; [exact HGx | apply rok_V_bind | exact CB | apply PredTy_ren]. }
  assert (Hc' : teq (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) EB3 (twk (twk F)) (codeTy k)).
  { pose proof (eq_ren _ _ _ _ _ _ HGx (rok_V_bind G A kA) (cst_C q G A kA B k ltac:(lia) HW VA Hcst)) as R.
    rewrite codeTy_ren, !sh_wk, Cv_Ec in R. exact R. }
  rewrite Cv_fall. fold CB3. destruct k as [j|j|].
  - change (Elv (kT j) (fallC kA (kT j) (Ev A) (Cv A) CB3) X Y)
      with (tApp2 (tLam (tLam (fallBodyT kA (kT j) (Ev A) (Cv A) CB3))) X Y).
    pose proof (ty_fallBodyT Γ kA (Ev A) (Cv A) F EB3 CB3 HwV HEvA HCvA j HF HB' HCB' Hc') as Hb.
    assert (HF1 : tty Γ (cE F) (tSort (TU j))) by (eapply ty_cE; exact HF).
    assert (HG1 : twf (cE F :: Γ)) by (eapply twf_cons; eauto).
    assert (HF2 : tty (cE F :: Γ) (tApp (cC (twk F)) (tV 0)) (tSort (TU j))).
    { apply (ty_appC _ j); [eapply T_wk'; [exact HF | exact HF1 | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
    assert (HY' : tty Γ Y (tinst (tApp (cC (twk F)) (tV 0)) X)) by (rewrite inst_cC; exact HY).
    pose proof (eq_beta2 Γ (cE F) (tApp (cC (twk F)) (tV 0)) _ (tSort TS) X Y (TU j) (TU j) HwV HF1 HF2 Hb HX HY') as Hbeta.
    pose proof (ty_subst2 Γ _ _ _ _ X Y HwV Hb HX HY') as Ht.
    assert (Heq : tinst2 (fallBodyT kA (kT j) (Ev A) (Cv A) CB3) X Y =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
         (Elv (kT j) (Cv B) (tren (fun n => S (S (S n))) X) (tren (fun n => S (S (S n))) Y))))).
    { clear. unfold fallBodyT, CB3, Cv. unfold rC. sn. }
    rewrite Heq in Hbeta, Ht. eapply E_trans; [exact Hbeta | apply E_refl; exact Ht].
  - change (Elv (kG j) (fallC kA (kG j) (Ev A) (Cv A) CB3) X Y)
      with (tApp (tLam (fallBodyG kA (kG j) (Ev A) (Cv A) CB3)) Y).
    pose proof (ty_fallBodyG Γ kA (Ev A) (Cv A) F EB3 CB3 HwV HEvA HCvA j HF HB' HCB' Hc') as Hb.
    assert (HF1 : tty Γ (tFst F) (tSort (TU j))) by (eapply T_fst'; [exact HF | reflexivity]).
    pose proof (E_beta Γ (tFst F) _ (tSort TS) Y (TU j) HF1 Hb HY) as Hbeta.
    pose proof (T_subst Γ (tFst F) _ (tSort TS) Y (TU j) HF1 Hb HY) as Ht.
    assert (Heq : tinst (fallBodyG kA (kG j) (Ev A) (Cv A) CB3) Y =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
         (Elv (kG j) (Cv B) tTt (tren (fun n => S (S (S n))) Y))))).
    { clear. unfold fallBodyG, CB3, Cv. unfold rC. sn. }
    change (Elv (kG j) (Cv B) (tren (fun n => S (S (S n))) X) (tren (fun n => S (S (S n))) Y))
      with (Elv (kG j) (Cv B) tTt (tren (fun n => S (S (S n))) Y)).
    rewrite Heq in Hbeta, Ht. eapply E_trans; [exact Hbeta | apply E_refl; exact Ht].
  - pose proof (ty_fallC Γ kA (Ev A) (Cv A) F EB3 CB3 HwV HEvA HCvA kP HF HB' HCB' Hc') as Ht.
    assert (Heq : fallC kA kP (Ev A) (Cv A) CB3 =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
         (Elv kP (Cv B) (tren (fun n => S (S (S n))) X) (tren (fun n => S (S (S n))) Y))))).
    { clear. cbn [fallC]. unfold CB3, Cv. unfold rC. sn. }
    change (Elv kP (fallC kA kP (Ev A) (Cv A) CB3) X Y) with (fallC kA kP (Ev A) (Cv A) CB3).
    rewrite Heq in Ht |- *. apply E_refl. exact Ht.
Qed.

(** ** ∀-introduction *)

Lemma s_Lam G A b B kA k : Pisty G A kA -> Ptyp (evar A kA :: G) b B k ->
  Ptmeq (fctx G A kA) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G (Syntax.tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof.
  intros IHA IHb IHl IHc q Hq HW. pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IHb q Hq HW1) as (VB & Eb & Cb & Vb).
  pose proof (fall_typed q G A B kA k HW VA VB IHc) as VF.
  pose proof HW as (HwE & HwC & HwV & _). pose proof HW1 as (HwE1 & HwC1 & HwV1 & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  assert (HE : tty (ctxE G) (E (Syntax.tLam kA k A b)) (Ele k (E (tfall kA k A B)))).
  { cbn [E]. unfold fallE.
    replace (Ele k (tinst (E B) (erre kA (E A)))) with (tinst (Ele k (E B)) (erre kA (E A)))
      by (unfold tinst; rewrite Ele_sub; reflexivity).
    eapply T_subst; [apply ty_Ele; [exact HwE | exact EA] | exact Eb | apply ty_erre; [exact HwE | exact EA]]. }
  assert (HC : 1 <= q -> tty (ctxC G) (C (Syntax.tLam kA k A b)) (Elc k (Ec (tfall kA k A B)) (Ec (Syntax.tLam kA k A b)))).
  { intros Hq1. cbn [C].
    pose proof (subst_ty _ _ _ _ _ (HwC Hq1) (sbs_errsub G A kA (HwC Hq1) (eC_code G A kA (HwC Hq1) EA)) (Cb Hq1)) as R.
    rewrite Elc_sub, !errsub_Ec in R. exact R. }
  split; [exact VF|]. rewrite Ele_kpi, Elc_kpi, Elv_kpi. split; [exact HE | split; [exact HC |]].
  intros Hq2. specialize (HwV Hq2). specialize (HwV1 Hq2). specialize (HC ltac:(lia)).
  pose proof (eV_ty G _ _ _ HwV HE) as Hx. pose proof (vC_ty G _ _ _ HwV HC) as Hy.
  eapply T_conv; [| apply E_sym, (fall_V_unfold q G A B kA k _ _ Hq2 HW VA VB IHc Hx Hy)].
  specialize (Vb Hq2). specialize (CA Hq2). specialize (CB Hq2).
  set (r3 := fun n => S (S (S n))).
  set (Γ := ctxV G) in *.
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HCvA : tty Γ (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; auto).
  assert (HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto]. }
  assert (HAv : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (tSort TS)).
  { apply (ty_Elv _ _ (twk (twk (Ev A)))); [exact HGc | | | |].
    - eapply ty_wkcode; [eapply ty_wkcode; [exact HEvA | exact HAs] | exact HAc].
    - eapply T_wk'; [eapply T_wk'; [exact HCvA | exact HAs | reflexivity] | exact HAc |].
      unfold twk. rewrite !PredTy_ren. reflexivity.
    - eapply T_var'; [exact HGc | cbn; rn].
    - eapply T_var'; [exact HGc | cbn; rn]. }
  (* the body agrees with its value at the error point *)
  destruct (lam_E q G A kA b B k HW VA IHl) as [_ LE].
  destruct (lam_C q G A kA b B k ltac:(lia) Hq HW VA IHl) as [_ LC].
  pose proof (proj2 (embVE _ HwV1) _ _ _ LE) as Hbx. rewrite Ele_ren, tren_eve_wk in Hbx.
  pose proof (proj2 (embV _ HwV1) _ _ _ LC) as Hby. rewrite Elc_ren, tren_evc_wk2, !Cv_Ec in Hby.
  fold (Ev b) (Ev B) in Hbx. fold (Cv b) in Hby.
  replace (twk (twk (twk (tren eve (fallE kA (E A) (E b)))))) with (tren r3 (Ev (Syntax.tLam kA k A b))) in Hbx
    by (unfold twk, r3, Ev; rewrite !tren_tren; reflexivity).
  replace (twk (twk (twk (tren evc (C (Syntax.tLam kA k A b)))))) with (tren r3 (Cv (Syntax.tLam kA k A b))) in Hby
    by (unfold twk, r3, Cv; rewrite !tren_tren; reflexivity).
  cbn [ctxV] in HwV1, Vb, Hbx, Hby.
  change (V (Syntax.tLam kA k A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_conv; [eapply T_lam; [exact HAs |]; eapply T_lam; [exact HAc |]; eapply T_lam; [exact HAv | exact Vb] |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAs | apply E_refl, HAs |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAc | apply E_refl, HAc |].
  apply (C_pi _ _ _ _ _ TS TS); [exact HAv | apply E_refl, HAv |].
  eapply eq_Elv; [apply E_refl; apply (vC_pred (evar A kA :: G)); [exact HwV1 | exact CB] | exact Hbx | exact Hby].
Qed.

(** ** ∀-elimination *)

Lemma tinst_codeTy k a : tinst (codeTy k) a = codeTy k. Proof. unfold tinst. apply codeTy_sub. Qed.
Lemma tinst_Ele k X a : tinst (Ele k X) a = Ele k (tinst X a). Proof. unfold tinst. apply Ele_sub. Qed.

Lemma inst_code q G A B kA k a : Pwfq q G -> Vty q G A kA ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  tty (ctxE G) (E a) (Ele kA (E A)) ->
  teq (ctxE G) (E (inst1 B a)) (E (tfall kA k A B)) (codeTy k).
Proof.
  intros HW VA Hcst Ea. pose proof (cst_E q G A kA B k HW VA Hcst) as R.
  pose proof HW as (HwE & _).
  pose proof (TTyping.E_subst _ _ _ _ _ _ _ (ty_Ele _ _ _ HwE (proj1 VA)) R Ea) as R'.
  rewrite tinst_twk, tinst_codeTy in R'. rewrite E_inst1. exact R'.
Qed.

Lemma s_inst_q G f a A B kA k q : q <= ph G -> Pwfq q G ->
  Tbody q G f (tfall kA k A B) (kpi kA k) -> Tbody q G a A kA -> Vty q (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Tbody q G (Syntax.tinst k f a) (inst1 B a) k.
Proof.
  intros Hq HW Tf Ta VB Hcst.
  destruct Tf as (_ & Ef & Cf & Vf). destruct Ta as (VA & Ea & Ca & Va).
  rewrite Ele_kpi in Ef. rewrite Elc_kpi in Cf. rewrite Elv_kpi in Vf.
  split; [eapply Vty_inst1; eauto |].
  pose proof HW as (HwE & HwC & HwV & _).
  pose proof (inst_code q G A B kA k a HW VA Hcst Ea) as Hcode.
  split; [|split].
  - cbn [E]. eapply T_conv; [exact Ef | apply (eq_Ele _ _ _ _ HwE), E_sym, Hcode].
  - intros Hq1. specialize (Cf Hq1). specialize (HwC Hq1). cbn [C].
    pose proof (proj2 (embC _ HwC) _ _ _ Hcode) as HcC. rewrite codeTy_ren in HcC.
    eapply T_conv; [exact Cf | apply eq_Elc; [exact HwC | apply E_sym, HcC | apply E_refl, eC_ty; [exact HwC | exact Ef]]].
  - intros Hq2. specialize (Vf Hq2). specialize (Va Hq2). pose proof (HwV Hq2) as HwV'.
    assert (Hq1 : 1 <= q) by lia. specialize (Cf Hq1). specialize (Ca Hq1). specialize (HwC Hq1).
    pose proof (eV_ty G _ _ _ HwV' Ef) as Hx. pose proof (vC_ty G _ _ _ HwV' Cf) as Hy.
    pose proof (T_conv _ _ _ _ _ Vf (fall_V_unfold q G A B kA k _ _ Hq2 HW VA VB Hcst Hx Hy)) as Vf'.
    cbn [V]. eapply T_app3; [exact Vf' | exact (eV_ty G _ _ _ HwV' Ea) | | |].
    + rewrite inst_Elc_wk. exact (vC_ty G _ _ _ HwV' Ca).
    + unfold tinst2. rewrite Elv_sub. cbn [tsubst scons].
      replace (tsubst (scons (Cv a) (scons (Ev a) tV)) (twk (twk (Cv A)))) with (Cv A)
        by (unfold twk; rewrite !tsubst_tren; symmetry; apply tsubst_id_ext; intros; reflexivity).
      exact Va.
    + rewrite Cv_inst1. unfold tinst3. rewrite Elv_sub. f_equal.
      * rewrite tsubst_tren. change (Ev (Syntax.tinst k f a)) with (Ev f). apply tsubst_id_ext. intros n; reflexivity.
      * rewrite tsubst_tren. change (Cv (Syntax.tinst k f a)) with (Cv f). apply tsubst_id_ext. intros n; reflexivity.
Qed.

Lemma s_inst G f a A B kA k : Ptyp G f (tfall kA k A B) (kpi kA k) -> Ptyp G a A kA ->
  Pisty (evar A kA :: G) B k -> Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G (Syntax.tinst k f a) (inst1 B a) k.
Proof.
  intros IHf IHa IHB IHc q Hq HW. pose proof (IHa q Hq HW) as Ta.
  apply (s_inst_q G f a A B kA k q); auto. apply IHB; [exact Hq | apply Pwfq_ext; [exact HW | exact (proj1 Ta)]].
Qed.

(** ** ∀-β *)

Lemma s_fall_beta G A b B a kA k : Pisty G A kA -> Ptyp (evar A kA :: G) b B k ->
  Ptmeq (fctx G A kA) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk B) k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G a A kA ->
  Ptmeq G (Syntax.tinst k (Syntax.tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros IHA IHb IHl IHc IHa q Hq HW. pose proof (IHa q Hq HW) as Ta. pose proof (IHA q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHb q Hq HW1) as Tb.
  pose proof (s_Lam G A b B kA k IHA IHb IHl IHc q Hq HW) as Tl.
  pose proof (s_inst_q G (Syntax.tLam kA k A b) a A B kA k q Hq HW Tl Ta (proj1 Tb) IHc) as Tp.
  destruct Tp as (VBa & Ep & Cp & _). destruct Ta as (_ & Ea & Ca & _). destruct Tb as (VB & Eb & Cb & _).
  pose proof VA as [EA CA]. pose proof HW as (HwE & HwC & HwV & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele k (E (inst1 B a)))) by (eapply ty_inst1_E; eauto).
  destruct (lam_E q G A kA b B k HW VA IHl) as [_ LE].
  assert (HEq : teq (ctxE G) (E (Syntax.tinst k (Syntax.tLam kA k A b) a)) (E (inst1 b a)) (Ele k (E (inst1 B a)))).
  { pose proof (TTyping.E_subst _ _ _ _ _ _ _ (ty_Ele _ _ _ HwE EA) LE Ea) as R.
    rewrite tinst_twk, tinst_Ele in R. rewrite !E_inst1.
    apply E_sym. exact R. }
  split; [exact VBa | split; [split; [exact Ep | split; [exact Er | exact HEq]] |]].
  intros Hq1. specialize (Cp Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (HwC Hq1).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc k (Ec (inst1 B a)) (Ec (inst1 b a)))).
  { eapply ty_inst1_C; [exact HwC | exact Cb | apply eC_ty; auto | exact Ca]. }
  split; [exact Cp | split; [exact Cr |]].
  destruct (lam_C q G A kA b B k Hq1 Hq HW VA IHl) as [_ LC].
  pose proof (sbs_sgC G A kA a HwC (eC_ty G _ _ _ HwC Ea) Ca) as Hs.
  pose proof (subst_eq _ _ _ _ _ _ HwC Hs LC) as R.
  rewrite Elc_sub, <- C_sgC, <- !Ec_sgC in R. unfold twk in R. rewrite !tsubst_tren in R.
  rewrite (tsubst_id_ext _ (C (Syntax.tLam kA k A b))) in R by (intros n; reflexivity).
  eapply E_conv; [apply E_sym; exact R |].
  apply (convC G q (inst1 B a)); [exact HW | exact Hq1 | exact VBa | exact (E_sym _ _ _ _ HEq) | exact Er].
Qed.

(** ** ∀-η *)

Lemma s_fall_eta G A B f g kA k : Pisty G A kA ->
  Ptyp G f (tfall kA k A B) (kpi kA k) -> Ptyp G g (tfall kA k A B) (kpi kA k) ->
  Ptmeq (evar A kA :: G) (Syntax.tinst k (Syntax.wk f) (tvar 0)) (Syntax.tinst k (Syntax.wk g) (tvar 0)) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptmeq G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros IHA IHf IHg IHe IHc q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IHf q Hq HW) as (Vp & Ef & Cf & _). destruct (IHg q Hq HW) as (_ & Eg & Cg & _).
  destruct (IHe q Hq HW1) as (VB & (_ & _ & He) & Hc).
  pose proof VA as [EA CA]. pose proof HW as (HwE & HwC & HwV & _).
  rewrite Ele_kpi in Ef, Eg |- *. rewrite Elc_kpi in Cf, Cg. rewrite !Elc_kpi.
  assert (HE : teq (ctxE G) (E f) (E g) (Ele k (E (tfall kA k A B)))).
  { cbn [E] in He. rewrite !E_wk in He.
    pose proof (TTyping.E_subst _ _ _ _ _ _ _ (ty_Ele _ _ _ HwE EA) He (ty_erre _ _ _ HwE EA)) as R.
    rewrite !tinst_twk, tinst_Ele in R. exact R. }
  split; [exact Vp | split; [split; [exact Ef | split; [exact Eg | exact HE]] |]].
  intros Hq1. specialize (Cf Hq1). specialize (Cg Hq1). specialize (Hc Hq1). specialize (HwC Hq1).
  destruct Hc as (_ & _ & Hc). split; [exact Cf | split; [exact Cg |]].
  cbn [C] in Hc. rewrite !C_wk in Hc. change (Ec (Syntax.tinst k (Syntax.wk f) (tvar 0))) with (Ec (Syntax.wk f)) in Hc.
  rewrite Ec_wk in Hc.
  pose proof (subst_eq _ _ _ _ _ _ HwC (sbs_errsub G A kA HwC (eC_code G A kA HwC EA)) Hc) as R.
  rewrite Elc_sub, !errsub_wk2, errsub_Ec in R. exact R.
Qed.

(** ** ∀-irrelevance *)

Lemma s_fall_irr G A B f a b kA k : haspred G ->
  Ptyp G f (tfall kA k A B) (kpi kA k) -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyp G a A kA -> Ptyp G b A kA ->
  Ptmeq G (Syntax.tinst k f a) (Syntax.tinst k f b) (inst1 B a) k.
Proof.
  intros Hp IHf IHB IHc IHa IHb q Hq HW.
  pose proof (IHf q Hq HW) as Tf. pose proof (IHa q Hq HW) as Ta.
  pose proof (Pwfq_ext _ _ _ _ HW (proj1 Ta)) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof (s_inst_q G f a A B kA k q Hq HW Tf Ta VB IHc) as (VBa & Ea' & Ca' & _).
  split; [exact VBa | split].
  - split; [exact Ea' | split; [exact Ea' | apply E_refl; exact Ea']].
  - intros Hq1. split; [exact (Ca' Hq1) | split; [exact (Ca' Hq1) | apply E_refl; exact (Ca' Hq1)]].
Qed.

(* degho-done *)
