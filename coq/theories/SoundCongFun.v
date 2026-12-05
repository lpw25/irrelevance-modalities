(** * Soundness of the congruence rules for λ, Λ and ∀-instantiation. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc SoundFall.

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

(** A typing at [Γ, ¶c] from its erased and contracted layers. *)
Lemma Ptyp_low G t T k : (forall q, q <= ph G -> Pwfq q G -> Vty q G T k) ->
  (forall q, q <= ph G -> Pwfq q G -> tty (ctxE G) (E t) (Ele k (E T))) ->
  (forall q, q <= ph G -> Pwfq q G -> 1 <= q -> tty (ctxC G) (C t) (Elc k (Ec T) (Ec t))) ->
  Ptyp (erestr Pc :: G) t T k.
Proof.
  intros HV HE HC q Hq HW. cbn [ph] in Hq. apply Pwfq_restr in HW.
  assert (Hq' : q <= ph G) by lia.
  split; [exact (HV q Hq' HW) | split; [exact (HE q Hq' HW) | split; [exact (HC q Hq' HW) | intros; lia]]].
Qed.

(** ** Λ *)

(** Instantiating the bound variable in a convertible way. *)
Lemma eq_tinst2 Γ X T t t' a a' s : tty Γ X (tSort s) -> tty (X :: Γ) t' T -> teq (X :: Γ) t t' T ->
  tty Γ a X -> teq Γ a a' X -> teq Γ (tinst t a) (tinst t' a') (tinst T a).
Proof.
  intros HX Ht' Q Ha Qa. eapply E_trans.
  - exact (TTyping.E_subst _ _ _ _ _ _ _ HX Q Ha).
  - exact (E_func _ _ _ _ _ _ _ HX Ht' Qa).
Qed.

(** The error substitution, for two convertible codes of the domain. *)
Lemma sbs_errsub2 G A A' kA : twf (ctxC G) -> tty (ctxC G) (Ec A') (codeTy kA) ->
  teq (ctxC G) (Ec A') (Ec A) (codeTy kA) -> sbs (errsub kA (Ec A')) (ctxC G) (ctxC (evar A kA :: G)).
Proof.
  intros HG HA' Q. cbn [ctxC].
  assert (He : tty (ctxC G) (erre kA (Ec A')) (Ele kA (Ec A))).
  { eapply T_conv; [apply ty_erre; [exact HG | exact HA'] | apply eq_Ele; [exact HG | exact Q]]. }
  apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact He] |].
  change (tsubst (scons (erre kA (Ec A')) tV) (Elc kA (twk (Ec A)) (tV 0))) with (tinst (Elc kA (twk (Ec A)) (tV 0)) (erre kA (Ec A'))).
  rewrite inst_Elc_wk. eapply T_conv; [apply ty_errc; [exact HG | exact HA' | apply ty_erre; [exact HG | exact HA']] |].
  apply eq_Elc; [exact HG | exact Q | apply E_refl, ty_erre; [exact HG | exact HA']].
Qed.

Lemma seqs_errsub2 G A A' kA : twf (ctxC G) -> tty (ctxC G) (Ec A) (codeTy kA) ->
  teq (ctxC G) (Ec A) (Ec A') (codeTy kA) ->
  seqs (errsub kA (Ec A)) (errsub kA (Ec A')) (ctxC G) (ctxC (evar A kA :: G)).
Proof.
  intros HG HA Q. cbn [ctxC]. unfold errsub.
  apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG | rewrite tsubst_id; apply eq_erre; [exact HG | exact Q]] |].
  change (tsubst (scons (erre kA (Ec A)) tV) (Elc kA (twk (Ec A)) (tV 0))) with (tinst (Elc kA (twk (Ec A)) (tV 0)) (erre kA (Ec A))).
  rewrite inst_Elc_wk. apply eq_errc; [exact HG | exact Q | apply eq_erre; [exact HG | exact Q]].
Qed.

Lemma sr_cong_Lam G A A' b b' B kA k : Ptyeq G A A' kA -> Ptmeq (evar A kA :: G) b b' B k ->
  Ptmeq (fctx G A kA) (Syntax.wk b) (ren (upr S) b) (Syntax.wk B) k ->
  Ptmeq (fctx G A kA) (Syntax.wk b') (ren (upr S) b') (Syntax.wk B) k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (upr S) B) k ->
  Ptmeq G (Syntax.tLam kA k A b) (Syntax.tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros IHA IHb IHl IHl' IHc.
  destruct (lowT [evar A kA] G b b' B k IHb) as [Lb Lb'].
  pose proof (lowI [] G A kA (tyeq_isty1 _ _ _ _ IHA)) as LA.
  pose proof (lowE [erestr Pc; elock Msharp; evar (Syntax.wk A) kA; evar A kA] G _ _ _ _ IHl) as Ll.
  pose proof (lowY [erestr Pc; elock Msharp; evar (Syntax.wk A) kA; evar A kA] G _ _ _ IHc) as Lc.
  pose proof (s_Lam (erestr Pc :: G) A b B kA k LA Lb Ll Lc) as HL.
  assert (HV : forall q, q <= ph G -> Pwfq q G -> Vty q G (tfall kA k A B) (kpi kA k)).
  { intros q Hq HW. destruct (IHA q Hq HW) as (VA & _).
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as (VB & _). apply fall_typed; auto. }
  (* the facts at a phase *)
  assert (Facts : forall q, q <= ph G -> Pwfq q G ->
    tty (ctxE G) (E (Syntax.tLam kA k A' b')) (Ele k (E (tfall kA k A B))) /\
    teq (ctxE G) (E (Syntax.tLam kA k A b)) (E (Syntax.tLam kA k A' b')) (Ele k (E (tfall kA k A B))) /\
    (1 <= q -> tty (ctxC G) (C (Syntax.tLam kA k A' b')) (Elc k (Ec (tfall kA k A B)) (Ec (Syntax.tLam kA k A' b'))) /\
               teq (ctxC G) (C (Syntax.tLam kA k A b)) (C (Syntax.tLam kA k A' b')) (Elc k (Ec (tfall kA k A B)) (Ec (Syntax.tLam kA k A b))))).
  { intros q Hq HW.
    destruct (IHA q Hq HW) as (VA & [EA' _] & HAA & _). pose proof VA as [EA _].
    destruct (IHb q Hq (Pwfq_ext _ _ _ _ HW VA)) as ([EB _] & (Eb & Eb' & Ebb) & Cs).
    pose proof HW as (HwE & HwC & _).
    assert (HAs : tty (ctxE G) (Ele kA (E A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
    assert (Qe : teq (ctxE G) (erre kA (E A)) (erre kA (E A')) (Ele kA (E A))) by (apply eq_erre; auto).
    assert (He' : tty (ctxE G) (erre kA (E A')) (Ele kA (E A))).
    { eapply T_conv; [apply ty_erre; [exact HwE | exact EA'] | apply eq_Ele; [exact HwE | apply E_sym, HAA]]. }
    assert (QF : teq (ctxE G) (fallE kA (E A) (E B)) (fallE kA (E A') (E B)) (codeTy k)).
    { unfold fallE. pose proof (E_func _ _ _ _ _ _ _ HAs EB Qe) as R. rewrite tinst_codeTy in R. exact R. }
    assert (QE : teq (ctxE G) (fallE kA (E A) (E b)) (fallE kA (E A') (E b')) (Ele k (fallE kA (E A) (E B)))).
    { unfold fallE. pose proof (eq_tinst2 _ _ _ _ _ _ _ _ HAs Eb' Ebb (ty_erre _ _ _ HwE EA) Qe) as R.
      rewrite tinst_Ele in R. exact R. }
    assert (TE : tty (ctxE G) (fallE kA (E A') (E b')) (Ele k (fallE kA (E A) (E B)))).
    { unfold fallE. pose proof (T_subst _ _ _ _ _ _ HAs Eb' He') as R. rewrite tinst_Ele in R.
      eapply T_conv; [exact R | apply eq_Ele; [exact HwE | apply E_sym; exact QF]]. }
    split; [exact TE | split; [exact QE |]].
    intros Hq1. specialize (HwC Hq1). destruct (Cs Hq1) as (Cb & Cb' & Cbb).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (EcA' : tty (ctxC G) (Ec A') (codeTy kA)) by (apply eC_code; auto).
    assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
    pose proof (proj2 (embC _ HwC) _ _ _ QF) as QFc. rewrite codeTy_ren in QFc.
    pose proof (proj2 (embC _ HwC) _ _ _ QE) as QEc. rewrite Ele_ren in QEc.
    pose proof (proj1 (embC _ HwC) _ _ TE) as TEc. rewrite Ele_ren in TEc.
    cbn [C]. split.
    - pose proof (subst_ty _ _ _ _ _ HwC (sbs_errsub2 G A A' kA HwC EcA' (E_sym _ _ _ _ EcAA)) Cb') as R.
      rewrite Elc_sub, !errsub_Ec in R.
      eapply T_conv; [exact R |]. apply eq_Elc; [exact HwC | apply E_sym; exact QFc |].
      apply E_refl. eapply T_conv; [exact TEc | apply eq_Ele; [exact HwC | exact QFc]].
    - eapply E_trans.
      + pose proof (func_ty _ _ _ _ (C b) (Elc k (Ec B) (Ec b)) HwC (sbs_errsub G A kA HwC EcA)
                      (sbs_errsub2 G A A' kA HwC EcA' (E_sym _ _ _ _ EcAA)) (seqs_errsub2 G A A' kA HwC EcA EcAA) Cb) as R.
        rewrite Elc_sub, !errsub_Ec in R. exact R.
      + pose proof (subst_eq _ _ _ _ _ _ HwC (sbs_errsub2 G A A' kA HwC EcA' (E_sym _ _ _ _ EcAA)) Cbb) as R.
        rewrite Elc_sub, !errsub_Ec in R.
        eapply E_conv; [exact R |]. apply eq_Elc; [exact HwC | apply E_sym; exact QFc |].
        (* the error points of the two domains give equal bodies *)
        pose proof (E_func _ _ _ _ _ _ _ HAs Eb Qe) as R2. unfold fallE in QEc |- *.
        pose proof (proj2 (embC _ HwC) _ _ _ R2) as R2c. rewrite tinst_Ele, Ele_ren in R2c.
        apply E_sym. eapply E_conv; [exact R2c | apply eq_Ele; [exact HwC | exact QFc]]. }
  apply mk_Ptmeq; [exact HV | exact HL |
                  | intros q Hq HW; rewrite Ele_kpi; exact (proj1 (proj2 (Facts q Hq HW)))
                  | intros q Hq HW Hq1; rewrite Elc_kpi; exact (proj2 (proj2 (proj2 (Facts q Hq HW)) Hq1))].
  apply Ptyp_low; [exact HV | intros q Hq HW; rewrite Ele_kpi; exact (proj1 (Facts q Hq HW)) |].
  intros q Hq HW Hq1. rewrite Elc_kpi. exact (proj1 (proj2 (proj2 (Facts q Hq HW)) Hq1)).
Qed.

(** ** ∀-instantiation *)

Lemma sr_cong_inst G f f' a a' A B kA k : Ptmeq G f f' (tfall kA k A B) (kpi kA k) -> Ptmeq G a a' A kA ->
  Pisty (evar A kA :: G) B k -> Ptyeq (fctx G A kA) (Syntax.wk B) (ren (upr S) B) k ->
  Ptmeq G (Syntax.tinst k f a) (Syntax.tinst k f' a') (inst1 B a) k.
Proof.
  intros IHf IHa IHB IHc q Hq HW.
  destruct (IHf q Hq HW) as (_ & (Ef & Ef' & Eff) & Cfs). destruct (IHa q Hq HW) as (VA & (Ea & _ & _) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof HW as (HwE & HwC & _).
  rewrite Ele_kpi in Ef, Ef', Eff.
  pose proof (inst_code q G A B kA k a HW VA IHc Ea) as Hcode.
  assert (QS : teq (ctxE G) (Ele k (E (tfall kA k A B))) (Ele k (E (inst1 B a))) (tSort (TU (lvl k))))
    by (apply eq_Ele; [exact HwE | apply E_sym, Hcode]).
  split; [eapply Vty_inst1; eauto; intros Hq1; apply (Cas Hq1) |].
  split; [split; [eapply T_conv; [exact Ef | exact QS] | split; [eapply T_conv; [exact Ef' | exact QS] | eapply E_conv; [exact Eff | exact QS]]] |].
  intros Hq1. destruct (Cfs Hq1) as (Cf & Cf' & Cff). specialize (HwC Hq1).
  rewrite Elc_kpi in Cf, Cf', Cff.
  pose proof (proj2 (embC _ HwC) _ _ _ Hcode) as HcC. rewrite codeTy_ren in HcC.
  assert (Q : forall x, tty (ctxE G) (E x) (Ele k (E (tfall kA k A B))) ->
            teq (ctxC G) (Elc k (Ec (tfall kA k A B)) (Ec x)) (Elc k (Ec (inst1 B a)) (Ec x)) (tSort (TU (lvl k)))).
  { intros x Hx. apply eq_Elc; [exact HwC | apply E_sym, HcC | apply E_refl, eC_ty; [exact HwC | exact Hx]]. }
  cbn [C]. change (Ec (Syntax.tinst k f a)) with (Ec f). change (Ec (Syntax.tinst k f' a')) with (Ec f').
  split; [eapply T_conv; [exact Cf | apply Q, Ef] |].
  split; [eapply T_conv; [exact Cf' | apply Q, Ef'] | eapply E_conv; [exact Cff | apply Q, Ef]].
Qed.
