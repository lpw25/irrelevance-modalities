(** * Soundness of the congruence rules for λ, Λ and ∀-instantiation, and of
    the rules for parameterised types. *)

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
  intros HwE EA EB Hbb. cbn [ctxE] in *. destruct kB as [j|]; cbn [E isT kpi].
  - eapply E_conv; [eapply C_lam; [apply ty_Ele; [exact HwE | exact EA] | exact Hbb] | apply E_sym, eq_Ele_piT; [exact HwE | exact EA | exact EB]].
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
  rewrite Ec_pi. destruct kB as [j|]; cbn [C isP].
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
  - cbn [kpi]. unfold Elc. apply E_refl, T_tt; auto.
Qed.

Lemma sr_cong_lam G A A' b b' B kA kB : Ptyeq G A A' kA -> Ptmeq (evar A kA :: G) b b' B kB ->
  Ptmeq G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Proof.
  intros IHA IHb.
  destruct (lowT [evar A kA] G b b' B kB IHb) as [Lb Lb'].
  pose proof (lowI [] G A kA (tyeq_isty1 _ _ _ _ IHA)) as LA.
  pose proof (s_lam (erestr :: G) A b B kA kB LA Lb) as HL.
  pose proof (s_lam (erestr :: G) A b' B kA kB LA Lb') as HR.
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

(** A typing at [Γ, ¶] from its erased and contracted layers. *)
Lemma Ptyp_low G t T k : (forall q, q <= ph G -> Pwfq q G -> Vty q G T k) ->
  (forall q, q <= ph G -> Pwfq q G -> tty (ctxE G) (E t) (Ele k (E T))) ->
  (forall q, q <= ph G -> Pwfq q G -> 1 <= q -> tty (ctxC G) (C t) (Elc k (Ec T) (Ec t))) ->
  Ptyp (erestr :: G) t T k.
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
  pose proof (lowE [erestr; elock Msharp; evar (Syntax.wk A) kA; evar A kA] G _ _ _ _ IHl) as Ll.
  pose proof (lowY [erestr; elock Msharp; evar (Syntax.wk A) kA; evar A kA] G _ _ _ IHc) as Lc.
  pose proof (s_Lam (erestr :: G) A b B kA k LA Lb Ll Lc) as HL.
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

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Parameterised types

    [Param(I)] is translated like [Π(z : ●ₑI). 𝒰]: its erased code is a
    single code (the shape of every member), and its contracted family is a
    family of validity predicates for that code over the erased and
    contracted components of the index. Its validity is trivial. [λᵖi.T] is
    [T] at the error point of [I] in the erased layer (like [Λ]), and the
    family [i ↦ T_c] in the contracted layer; application keeps the erased
    code and applies the family. *)

Lemma kpi_usort kI k : kpi kI (usort k) = kT (max (lvl kI) (lvl (usort k))).
Proof. destruct k; reflexivity. Qed.

(** The contracted family of [Param(I)], over a code [x]. *)
Definition pmF (kI k : kind) (EI : ttm) : ttm :=
  tPi (Ele kI (twk EI)) (tPi (Elc kI (tren (plus 2) EI) (tV 0)) (PredTy k (tV 2))).

Lemma paramE_mkT kI k EI :
  paramE kI k EI = mkT (codeTy k) (codeErr k) (tLam (pmF kI k EI)) (tLam (tLam (tLam (truePred k)))).
Proof. destruct k; reflexivity. Qed.

Lemma pmF_inst kI k EI x :
  tinst (pmF kI k EI) x = tPi (Ele kI EI) (tPi (Elc kI (twk EI) (tV 0)) (PredTy k (twk (twk x)))).
Proof. unfold pmF. sn. Qed.

Section PmCode.
  Context (Γ : list ttm) (kI k : kind) (EI : ttm) (HG : twf Γ) (HI : tty Γ EI (codeTy kI)).

  Let l := max (lvl kI) (lvl (usort k)).

  Lemma pm_E0 : tty Γ (codeTy k) (tSort (TU l)).
  Proof. eapply ty_lift; [apply ty_codeTy_u, HG | unfold l; lia]. Qed.

  Lemma pm_G1 : twf (codeTy k :: Γ). Proof. eapply twf_cons; [exact HG | apply ty_codeTy, HG]. Qed.
  Lemma pm_I1 : tty (codeTy k :: Γ) (twk EI) (codeTy kI). Proof. eapply ty_wkcode; [exact HI | apply ty_codeTy, HG]. Qed.
  Lemma pm_G2 : twf (Ele kI (twk EI) :: codeTy k :: Γ). Proof. apply twf_extE; [exact pm_G1 | exact pm_I1]. Qed.
  Lemma pm_I2 : tty (Ele kI (twk EI) :: codeTy k :: Γ) (tren (plus 2) EI) (codeTy kI).
  Proof.
    replace (tren (plus 2) EI) with (twk (twk EI)) by (unfold twk; rewrite tren_tren; reflexivity).
    eapply ty_wkcode; [exact pm_I1 | apply ty_Ele; [exact pm_G1 | exact pm_I1]].
  Qed.
  Lemma pm_c2 : tty (Ele kI (twk EI) :: codeTy k :: Γ) (Elc kI (tren (plus 2) EI) (tV 0)) (tSort (TU (lvl kI))).
  Proof. apply ty_Elc; [exact pm_G2 | exact pm_I2 | eapply T_var'; [exact pm_G2 | cbn; rn]]. Qed.
  Lemma pm_G3 : twf (Elc kI (tren (plus 2) EI) (tV 0) :: Ele kI (twk EI) :: codeTy k :: Γ).
  Proof. eapply twf_cons; [exact pm_G2 | exact pm_c2]. Qed.
  Lemma pm_v2 : tty (Elc kI (tren (plus 2) EI) (tV 0) :: Ele kI (twk EI) :: codeTy k :: Γ) (tV 2) (codeTy k).
  Proof. eapply T_var'; [exact pm_G3 | cbn; rn]. Qed.

  Lemma pm_F : tty (codeTy k :: Γ) (pmF kI k EI) (tSort (TU l)).
  Proof.
    unfold pmF. apply (T_piU _ _ _ (lvl kI) l); [apply ty_Ele; [exact pm_G1 | exact pm_I1] | | unfold l; lia | lia].
    apply (T_piU _ _ _ (lvl kI) l); [exact pm_c2 | | unfold l; lia | lia].
    eapply ty_lift; [apply ty_PredTy_u; [exact pm_G3 | exact pm_v2] | unfold l; lia].
  Qed.

  Lemma pm_c0 : tty Γ (tLam (tLam (tLam (truePred k)))) (tPi (codeTy k) (tApp (twk (tLam (pmF kI k EI))) (tV 0))).
  Proof.
    eapply ty_code_c0; [exact HG | exact pm_E0 | exact pm_F |].
    unfold pmF. eapply T_lam; [apply ty_Ele; [exact pm_G1 | exact pm_I1] |].
    eapply T_lam; [exact pm_c2 |]. apply ty_truePred; [exact pm_G3 | exact pm_v2].
  Qed.

  Lemma pm_C0 : tty Γ (tLam (pmF kI k EI)) (tPi (codeTy k) (tSort (TU l))).
  Proof. eapply T_lam; [exact pm_E0 | exact pm_F]. Qed.

  Lemma ty_paramE : tty Γ (paramE kI k EI) (codeTy (kpi kI (usort k))).
  Proof.
    rewrite paramE_mkT, kpi_usort. cbn [codeTy].
    apply ty_mkT; [exact HG | exact pm_E0 | apply ty_sort_e0, HG | exact pm_C0 | exact pm_c0].
  Qed.

  Lemma eq_Ele_param : teq Γ (Ele (kpi kI (usort k)) (paramE kI k EI)) (codeTy k) (tSort (TU l)).
  Proof.
    rewrite paramE_mkT, kpi_usort. unfold Ele.
    apply eq_cE_mkT; [exact HG | exact pm_E0 | apply ty_sort_e0, HG | exact pm_C0 | exact pm_c0].
  Qed.

  Lemma eq_Elc_param x : tty Γ x (codeTy k) ->
    teq Γ (Elc (kpi kI (usort k)) (paramE kI k EI) x)
          (tPi (Ele kI EI) (tPi (Elc kI (twk EI) (tV 0)) (PredTy k (twk (twk x))))) (tSort (TU l)).
  Proof.
    intros Hx. rewrite <- pmF_inst. rewrite paramE_mkT, kpi_usort. unfold Elc. eapply E_trans.
    - eapply (C_app' _ _ _ _ _ (codeTy k) (tSort (TU l))); [| apply E_refl, Hx | reflexivity].
      apply eq_cC_mkT; [exact HG | exact pm_E0 | apply ty_sort_e0, HG | exact pm_C0 | exact pm_c0].
    - change (tSort (TU l)) with (tinst (tSort (TU l)) x).
      eapply (E_beta _ _ _ _ _ (TU l)); [exact pm_E0 | exact pm_F | exact Hx].
  Qed.
End PmCode.

Lemma eq_paramE Γ kI k EI EI' : twf Γ -> teq Γ EI EI' (codeTy kI) ->
  teq Γ (paramE kI k EI) (paramE kI k EI') (codeTy (kpi kI (usort k))).
Proof.
  intros HG Q. destruct (gen_ctx1 Γ kI HG) as [H1 Hv].
  pose proof (func1 _ _ _ _ _ _ _ (ty_codeTy _ kI HG) (ty_paramE _ kI k (tV 0) H1 Hv) Q) as H.
  unfold tinst in H. rewrite !paramE_sub, codeTy_sub in H. exact H.
Qed.

Lemma Ec_param kI k I : Ec (tparam kI k I) = paramE kI k (Ec I).
Proof. unfold Ec. cbn [E]. apply paramE_ren. Qed.
Lemma Ev_param kI k I : Ev (tparam kI k I) = paramE kI k (Ev I).
Proof. unfold Ev. cbn [E]. apply paramE_ren. Qed.
Lemma C_param kI k I : C (tparam kI k I) = truePred (kpi kI (usort k)).
Proof. destruct k; reflexivity. Qed.
Lemma Cv_param kI k I : Cv (tparam kI k I) = truePred (kpi kI (usort k)).
Proof. unfold Cv. rewrite C_param, truePred_ren. reflexivity. Qed.

Lemma Vty_param q G I kI k : Pwfq q G -> tty (ctxE G) (E I) (codeTy kI) -> Vty q G (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros HW EI. pose proof HW as (HwE & HwC & _). split.
  - cbn [E]. apply ty_paramE; auto.
  - intros Hq2. specialize (HwC ltac:(lia)). rewrite C_param. apply ty_truePred; [exact HwC |].
    rewrite Ec_param. apply ty_paramE; [exact HwC | apply eC_code; auto].
Qed.

(** A term of a type with trivial validity predicate has trivial validity. *)
Lemma V_triv q G t T k : 2 <= q -> Pwfq q G -> Vty q G T k -> C T = truePred k ->
  tty (ctxE G) (E t) (Ele k (E T)) -> tty (ctxC G) (C t) (Elc k (Ec T) (Ec t)) ->
  tty (ctxV G) tTtS (Elv k (Cv T) (Ev t) (Cv t)).
Proof.
  intros Hq2 HW [ET _] HCT Et Ct. pose proof HW as (_ & HwC & HwV & _). specialize (HwV Hq2).
  specialize (HwC ltac:(lia)).
  assert (HCv : Cv T = truePred k) by (unfold Cv; rewrite HCT; apply truePred_ren).
  rewrite HCv. eapply T_conv; [apply T_ttS, HwV |]. apply E_sym.
  apply (eq_Elv_true _ k (Ev T)); [exact HwV | apply eV_code; auto | apply eV_ty; auto | apply vC_ty; auto].
Qed.

Lemma s_paramform G I kI k : Ptyp G I (Syntax.tsort kI) (usort kI) ->
  Ptyp G (tparam kI k I) (Syntax.tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & HI & _). pose proof (code_of q G I kI HW HI) as EI.
  pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | cbn [E]; apply ty_paramE; auto | | reflexivity].
  intros Hq1. specialize (HwC Hq1). rewrite C_param. apply ty_truePred; [exact HwC |].
  rewrite Ec_param. apply ty_paramE; [exact HwC | apply eC_code; auto].
Qed.

(** The contracted layer of [λᵖi.T]: the family of [T]'s predicates, which
    the constancy premise types over the shared code [X]. *)
Lemma plam_C_ty G I T kI k X : twf (ctxC G) -> tty (ctxC G) (Ec I) (codeTy kI) -> tty (ctxC G) X (codeTy k) ->
  tty (ctxC (evar I kI :: G)) (Ec T) (codeTy k) -> tty (ctxC (evar I kI :: G)) (C T) (PredTy k (Ec T)) ->
  teq (ctxC (evar I kI :: G)) (Ec T) (twk (twk X)) (codeTy k) ->
  tty (ctxC G) (tLam (tLam (C T))) (Elc (kpi kI (usort k)) (paramE kI k (Ec I)) X).
Proof.
  intros HG EcI HX ET CT Q. cbn [ctxC] in ET, CT, Q.
  assert (G1 : twf (Ele kI (Ec I) :: ctxC G)) by (apply twf_extE; auto).
  assert (I1 : tty (Ele kI (Ec I) :: ctxC G) (twk (Ec I)) (codeTy kI)) by (eapply ty_wkcode; [exact EcI | apply ty_Ele; auto]).
  assert (HC1 : tty (Ele kI (Ec I) :: ctxC G) (Elc kI (twk (Ec I)) (tV 0)) (tSort (TU (lvl kI))))
    by (apply ty_Elc; [exact G1 | exact I1 | apply ty_v0E; auto]).
  assert (G2 : twf (Elc kI (twk (Ec I)) (tV 0) :: Ele kI (Ec I) :: ctxC G)) by (eapply twf_cons; eauto).
  assert (HX2 : tty (Elc kI (twk (Ec I)) (tV 0) :: Ele kI (Ec I) :: ctxC G) (twk (twk X)) (codeTy k))
    by (eapply ty_wk2'; [exact G2 | exact HX | unfold twk; rewrite !codeTy_ren; reflexivity]).
  eapply T_conv; [| apply E_sym, eq_Elc_param; auto].
  eapply T_lam; [apply ty_Ele; auto |]. eapply T_lam; [exact HC1 |].
  eapply T_conv; [exact CT | apply eq_PredTy; [exact G2 | exact ET | exact Q]].
Qed.

Lemma plam_C_eq G I T T' kI k X : twf (ctxC G) -> tty (ctxC G) (Ec I) (codeTy kI) -> tty (ctxC G) X (codeTy k) ->
  tty (ctxC (evar I kI :: G)) (Ec T) (codeTy k) ->
  teq (ctxC (evar I kI :: G)) (C T) (C T') (PredTy k (Ec T)) ->
  teq (ctxC (evar I kI :: G)) (Ec T) (twk (twk X)) (codeTy k) ->
  teq (ctxC G) (tLam (tLam (C T))) (tLam (tLam (C T'))) (Elc (kpi kI (usort k)) (paramE kI k (Ec I)) X).
Proof.
  intros HG EcI HX ET QC Q. cbn [ctxC] in ET, QC, Q.
  assert (G1 : twf (Ele kI (Ec I) :: ctxC G)) by (apply twf_extE; auto).
  assert (I1 : tty (Ele kI (Ec I) :: ctxC G) (twk (Ec I)) (codeTy kI)) by (eapply ty_wkcode; [exact EcI | apply ty_Ele; auto]).
  assert (HC1 : tty (Ele kI (Ec I) :: ctxC G) (Elc kI (twk (Ec I)) (tV 0)) (tSort (TU (lvl kI))))
    by (apply ty_Elc; [exact G1 | exact I1 | apply ty_v0E; auto]).
  assert (G2 : twf (Elc kI (twk (Ec I)) (tV 0) :: Ele kI (Ec I) :: ctxC G)) by (eapply twf_cons; eauto).
  eapply E_conv; [| apply E_sym, eq_Elc_param; auto].
  eapply C_lam; [apply ty_Ele; auto |]. eapply C_lam; [exact HC1 |].
  eapply E_conv; [exact QC | apply eq_PredTy; [exact G2 | exact ET | exact Q]].
Qed.

Lemma tinst2_PredTy_wk2 k X a b : tinst2 (PredTy k (twk (twk X))) a b = PredTy k X.
Proof.
  unfold tinst2. rewrite PredTy_sub. f_equal. unfold twk. rewrite !tsubst_tren. apply tsubst_id_ext. intros n; reflexivity.
Qed.

Lemma plam_E q G I T kI k : Pwfq q G -> Vty q G I kI -> tty (ctxE (evar I kI :: G)) (E T) (codeTy k) ->
  tty (ctxE G) (E (tplam kI k I T)) (Ele (kpi kI (usort k)) (E (tparam kI k I))).
Proof.
  intros HW [EI _] ET. pose proof HW as (HwE & _). cbn [E]. cbn [ctxE] in ET.
  eapply T_conv; [apply ty_fallE; [exact HwE | exact EI | exact ET] | apply E_sym, eq_Ele_param; auto].
Qed.

Lemma plam_C q G I T kI k : 1 <= q -> Pwfq q G -> Vty q G I kI ->
  tty (ctxE (evar I kI :: G)) (E T) (codeTy k) ->
  tty (ctxC (evar I kI :: G)) (C T) (PredTy k (Ec T)) ->
  Ptyeq (fctx G I kI) (Syntax.wk T) (ren (Syntax.upr S) T) k ->
  tty (ctxC G) (C (tplam kI k I T)) (Elc (kpi kI (usort k)) (Ec (tparam kI k I)) (Ec (tplam kI k I T))).
Proof.
  intros Hq HW VI ET CT Hc. pose proof HW as (HwE & HwC & _). specialize (HwC Hq). pose proof VI as [EI _].
  pose proof (Pwfq_ext _ _ _ _ HW VI) as (_ & HwC1 & _). specialize (HwC1 Hq).
  rewrite Ec_param. change (Ec (tplam kI k I T)) with (Ec (tfall kI k I T)). cbn [C].
  apply plam_C_ty; [exact HwC | apply eC_code; auto | | apply (eC_code (evar I kI :: G)); auto | exact CT |
    exact (cst_C q G I kI T k Hq HW VI Hc)].
  apply eC_code; [exact HwC | cbn [E]; cbn [ctxE] in ET; apply ty_fallE; [exact HwE | exact EI | exact ET]].
Qed.

Lemma s_plam G I T kI k : Pisty G I kI -> Ptyp (evar I kI :: G) T (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G I kI) (Syntax.wk T) (ren (Syntax.upr S) T) k ->
  Ptyp G (tplam kI k I T) (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros IHI IHT Hc q Hq HW. pose proof (IHI q Hq HW) as VI. pose proof VI as [EI _].
  pose proof (Pwfq_ext _ _ _ _ HW VI) as HW1. destruct (IHT q Hq HW1) as (_ & ET0 & CT0 & _).
  pose proof (code_of q _ T k HW1 ET0) as ET.
  pose proof (plam_E q G I T kI k HW VI ET) as Et.
  assert (Ct : 1 <= q -> tty (ctxC G) (C (tplam kI k I T)) (Elc (kpi kI (usort k)) (Ec (tparam kI k I)) (Ec (tplam kI k I T)))).
  { intros Hq1. apply (plam_C q); auto. apply (pred_of q); auto. }
  pose proof (Vty_param q G I kI k HW EI) as VP.
  split; [exact VP | split; [exact Et | split; [exact Ct |]]].
  intros Hq2. apply (V_triv q G _ _ _ Hq2 HW VP (C_param kI k I) Et (Ct ltac:(lia))).
Qed.

Lemma papp_E q G I F a kI k : Pwfq q G -> Vty q G I kI ->
  tty (ctxE G) (E F) (Ele (kpi kI (usort k)) (E (tparam kI k I))) -> tty (ctxE G) (E (tpapp kI k F a)) (codeTy k).
Proof.
  intros HW [EI _] EF. pose proof HW as (HwE & _). cbn [E] in EF |- *.
  eapply T_conv; [exact EF | apply eq_Ele_param; auto].
Qed.

Lemma papp_C q G I F a kI k : 1 <= q -> Pwfq q G -> Vty q G I kI ->
  tty (ctxE G) (E F) (Ele (kpi kI (usort k)) (E (tparam kI k I))) ->
  tty (ctxC G) (C F) (Elc (kpi kI (usort k)) (Ec (tparam kI k I)) (Ec F)) ->
  tty (ctxE G) (E a) (Ele kI (E I)) -> tty (ctxC G) (C a) (Elc kI (Ec I) (Ec a)) ->
  tty (ctxC G) (C (tpapp kI k F a)) (PredTy k (Ec (tpapp kI k F a))).
Proof.
  intros Hq HW [EI _] EF CF Ea Ca. pose proof HW as (HwE & HwC & _). specialize (HwC Hq).
  assert (EcI : tty (ctxC G) (Ec I) (codeTy kI)) by (apply eC_code; auto).
  assert (EcF : tty (ctxC G) (Ec F) (codeTy k)).
  { pose proof (eC_ty G F (tparam kI k I) _ HwC EF) as H. rewrite Ec_param in H.
    eapply T_conv; [exact H | apply eq_Ele_param; auto]. }
  assert (CF' : tty (ctxC G) (C F) (tPi (Ele kI (Ec I)) (tPi (Elc kI (twk (Ec I)) (tV 0)) (PredTy k (twk (twk (Ec F))))))).
  { eapply T_conv; [exact CF |]. rewrite Ec_param. apply eq_Elc_param; auto. }
  cbn [C]. eapply T_app2; [exact CF' | apply (eC_ty G a I kI HwC Ea) | rewrite inst_Elc_wk; exact Ca |].
  apply tinst2_PredTy_wk2.
Qed.

Lemma s_papp G I F a kI k : Pisty G I kI -> Ptyp G F (tparam kI k I) (kpi kI (usort k)) -> Ptyp G a I kI ->
  Ptyp G (tpapp kI k F a) (Syntax.tsort k) (usort k).
Proof.
  intros IHI IHF IHa q Hq HW. pose proof (IHI q Hq HW) as VI.
  destruct (IHF q Hq HW) as (_ & EF & CF & _). destruct (IHa q Hq HW) as (_ & Ea & Ca & _).
  apply s_code; [exact HW | eapply papp_E; eauto | | reflexivity].
  intros Hq1. eapply papp_C; eauto.
Qed.

Lemma s_param_beta G I T a kI k : Pisty G I kI -> Ptyp (evar I kI :: G) T (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G I kI) (Syntax.wk T) (ren (Syntax.upr S) T) k -> Ptyp G a I kI ->
  Ptmeq G (tpapp kI k (tplam kI k I T) a) (inst1 T a) (Syntax.tsort k) (usort k).
Proof.
  intros IHI IHT Hc IHa q Hq HW.
  pose proof (s_papp G I (tplam kI k I T) a kI k IHI (s_plam G I T kI k IHI IHT Hc) IHa q Hq HW) as TL.
  pose proof (sr_ty_subst G I kI T (Syntax.tsort k) (usort k) a IHT IHa q Hq HW) as TR.
  change (inst1 (Syntax.tsort k) a) with (Syntax.tsort k) in TR.
  pose proof (IHI q Hq HW) as VI. destruct (IHa q Hq HW) as (_ & Ea & Ca & _).
  pose proof (Pwfq_ext _ _ _ _ HW VI) as HW1. destruct (IHT q Hq HW1) as (_ & ET0 & CT0 & _).
  destruct TL as (_ & EL & CL & _). destruct TR as (_ & ER & CR & _).
  pose proof HW as (HwE & HwC & _).
  pose proof (code_of q G _ k HW EL) as EL'. pose proof (code_of q G _ k HW ER) as ER'.
  pose proof (inst_code q G I T kI k a HW VI Hc Ea) as HE.
  apply s_code_eq; [exact HW | exact EL' | exact ER' | exact (E_sym _ _ _ _ HE) |].
  intros Hq1. specialize (HwC Hq1).
  pose proof (pred_of q G _ k HW Hq1 EL' (CL Hq1)) as CL'. pose proof (pred_of q G _ k HW Hq1 ER' (CR Hq1)) as CR'.
  split; [exact CL' | split; [exact CR' |]].
  pose proof HW1 as (_ & HwC1 & _). specialize (HwC1 Hq1).
  pose proof (pred_of q (evar I kI :: G) T k HW1 Hq1 (code_of q _ T k HW1 ET0) (CT0 Hq1)) as CT. cbn [ctxC] in CT.
  pose proof VI as [EI _].
  assert (EcI : tty (ctxC G) (Ec I) (codeTy kI)) by (apply eC_code; auto).
  assert (G1 : twf (Ele kI (Ec I) :: ctxC G)) by (apply twf_extE; auto).
  assert (HC1 : tty (Ele kI (Ec I) :: ctxC G) (Elc kI (twk (Ec I)) (tV 0)) (tSort (TU (lvl kI)))).
  { apply ty_Elc; [exact G1 | eapply ty_wkcode; [exact EcI | apply ty_Ele; auto] | apply ty_v0E; auto]. }
  assert (Ca' : tty (ctxC G) (C a) (tinst (Elc kI (twk (Ec I)) (tV 0)) (Ec a))) by (rewrite inst_Elc_wk; exact (Ca Hq1)).
  pose proof (eq_beta2 (ctxC G) (Ele kI (Ec I)) (Elc kI (twk (Ec I)) (tV 0)) (C T) (PredTy k (Ec T)) (Ec a) (C a) _ _
    HwC (ty_Ele _ _ _ HwC EcI) HC1 CT (eC_ty G a I kI HwC Ea) Ca') as R.
  replace (tinst2 (PredTy k (Ec T)) (Ec a) (C a)) with (PredTy k (Ec (inst1 T a))) in R
    by (rewrite Ec_inst1; unfold tinst2; rewrite PredTy_sub; reflexivity).
  rewrite <- C_inst1 in R.
  pose proof (proj2 (embC _ HwC) _ _ _ HE) as HEc. rewrite codeTy_ren in HEc.
  eapply E_conv; [exact R | apply eq_PredTy; [exact HwC | apply eC_code; [exact HwC | exact ER'] | exact HEc]].
Qed.

Lemma s_cong_param G I I' kI k : Ptmeq G I I' (Syntax.tsort kI) (usort kI) ->
  Ptmeq G (tparam kI k I) (tparam kI k I') (Syntax.tsort (kpi kI (usort k))) (usort (kpi kI (usort k))).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & (E1 & E2 & E3) & _). pose proof HW as (HwE & HwC & _).
  pose proof (code_of q G _ kI HW E1) as E1'. pose proof (code_of q G _ kI HW E2) as E2'.
  assert (E3' : teq (ctxE G) (E I) (E I') (codeTy kI)) by (eapply E_conv; [exact E3 | apply eq_Ele_sort, HwE]).
  apply s_code_eq; [exact HW | cbn [E]; apply ty_paramE; auto | cbn [E]; apply ty_paramE; auto | cbn [E]; apply eq_paramE; auto |].
  intros Hq1. specialize (HwC Hq1). rewrite !C_param, !Ec_param.
  assert (P1 : tty (ctxC G) (truePred (kpi kI (usort k))) (PredTy (kpi kI (usort k)) (paramE kI k (Ec I))))
    by (apply ty_truePred; [exact HwC | apply ty_paramE; [exact HwC | apply eC_code; auto]]).
  split; [exact P1 | split; [apply ty_truePred; [exact HwC | apply ty_paramE; [exact HwC | apply eC_code; auto]] | apply E_refl, P1]].
Qed.

Lemma s_cong_plam G I I' T T' kI k : Ptyeq G I I' kI -> Ptmeq (evar I kI :: G) T T' (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G I kI) (Syntax.wk T) (ren (Syntax.upr S) T) k ->
  Ptyeq (fctx G I kI) (Syntax.wk T') (ren (Syntax.upr S) T') k ->
  Ptmeq G (tplam kI k I T) (tplam kI k I' T') (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros IHI IHT Hc Hc' q Hq HW. destruct (IHI q Hq HW) as (VI & VI' & QI & _).
  pose proof VI as [EI _]. pose proof VI' as [EI' _]. pose proof HW as (HwE & HwC & _).
  pose proof (Pwfq_ext _ _ _ _ HW VI) as HW1. pose proof HW1 as (HwE1 & _).
  destruct (IHT q Hq HW1) as (_ & (ET0 & ET0' & QT0) & CT0).
  pose proof (code_of q _ T k HW1 ET0) as ET. pose proof (code_of q _ T' k HW1 ET0') as ET'.
  assert (QT : teq (ctxE (evar I kI :: G)) (E T) (E T') (codeTy k)) by (eapply E_conv; [exact QT0 | apply eq_Ele_sort, HwE1]).
  pose proof ET as ETx. pose proof ET' as ETx'. cbn [ctxE] in ETx, ETx', QT.
  assert (HEI : tty (ctxE G) (Ele kI (E I)) (tSort (TU (lvl kI)))) by (apply ty_Ele; auto).
  assert (Q1 : teq (ctxE G) (fallE kI (E I) (E T)) (fallE kI (E I) (E T')) (codeTy k)).
  { unfold fallE. rewrite <- (tinst_codeTy k (erre kI (E I))).
    eapply eq_tinst2; [exact HEI | exact ETx' | exact QT | apply ty_erre; auto | apply E_refl, ty_erre; auto]. }
  assert (Q2 : teq (ctxE G) (fallE kI (E I) (E T')) (fallE kI (E I') (E T')) (codeTy k)).
  { unfold fallE. rewrite <- (tinst_codeTy k (erre kI (E I))).
    eapply eq_tinst2; [exact HEI | exact ETx' | apply E_refl, ETx' | apply ty_erre; auto | apply eq_erre; auto]. }
  assert (T2 : tty (ctxE G) (fallE kI (E I') (E T')) (codeTy k)).
  { unfold fallE. rewrite <- (tinst_codeTy k (erre kI (E I'))). eapply T_subst; [exact HEI | exact ETx' |].
    eapply T_conv; [apply ty_erre; auto | apply E_sym, eq_Ele; auto]. }
  pose proof (Vty_param q G I kI k HW EI) as VP.
  pose proof (plam_E q G I T kI k HW VI ET) as EL.
  assert (HPE : teq (ctxE G) (codeTy k) (Ele (kpi kI (usort k)) (paramE kI k (E I))) (tSort (TU (max (lvl kI) (lvl (usort k)))))).
  { apply E_sym, eq_Ele_param; auto. }
  split; [exact VP | split].
  - split; [exact EL | split; cbn [E]].
    + eapply T_conv; [exact T2 | exact HPE].
    + eapply E_conv; [eapply E_trans; [exact Q1 | exact Q2] | exact HPE].
  - intros Hq1. specialize (HwC Hq1). destruct (CT0 Hq1) as (CT1 & CT1' & QC0).
    pose proof HW1 as (_ & HwC1 & _). specialize (HwC1 Hq1).
    assert (EcI : tty (ctxC G) (Ec I) (codeTy kI)) by (apply eC_code; auto).
    assert (ETc : tty (ctxC (evar I kI :: G)) (Ec T) (codeTy k)) by (apply (eC_code (evar I kI :: G)); auto).
    assert (ETc' : tty (ctxC (evar I kI :: G)) (Ec T') (codeTy k)) by (apply (eC_code (evar I kI :: G)); auto).
    pose proof (pred_of q _ T k HW1 Hq1 ET CT1) as CT.
    pose proof (pred_of q _ T' k HW1 Hq1 ET' CT1') as CT'.
    assert (QC : teq (ctxC (evar I kI :: G)) (C T) (C T') (PredTy k (Ec T))).
    { unfold Ec in QC0 at 1. rewrite E_sort_ren in QC0. eapply E_conv; [exact QC0 | apply eq_Elc_sort; auto]. }
    pose proof (plam_C q G I T kI k Hq1 HW VI ET CT Hc) as CL.
    assert (XT' : tty (ctxC G) (Ec (tfall kI k I T')) (codeTy k)).
    { apply eC_code; [exact HwC | cbn [E]; apply ty_fallE; [exact HwE | exact EI | exact ETx']]. }
    pose proof (plam_C_ty G I T' kI k (Ec (tfall kI k I T')) HwC EcI XT' ETc' CT' (cst_C q G I kI T' k Hq1 HW VI Hc')) as CR0.
    pose proof (proj2 (embC _ HwC) _ _ _ Q2) as Q2c. rewrite codeTy_ren in Q2c.
    assert (HPC : teq (ctxC G) (codeTy k) (Ele (kpi kI (usort k)) (paramE kI k (Ec I))) (tSort (TU (max (lvl kI) (lvl (usort k))))))
      by (apply E_sym, eq_Ele_param; auto).
    split; [exact CL | split; rewrite Ec_param].
    + eapply T_conv; [exact CR0 | apply eq_Elc; [exact HwC | apply E_refl, ty_paramE; auto |]].
      eapply E_conv; [exact Q2c | exact HPC].
    + change (C (tplam kI k I T)) with (tLam (tLam (C T))). change (C (tplam kI k I' T')) with (tLam (tLam (C T'))).
      change (Ec (tplam kI k I T)) with (Ec (tfall kI k I T)).
      apply (plam_C_eq G I T T' kI k); [exact HwC | exact EcI | | exact ETc | exact QC | exact (cst_C q G I kI T k Hq1 HW VI Hc)].
      apply eC_code; [exact HwC | cbn [E]; apply ty_fallE; [exact HwE | exact EI | exact ETx]].
Qed.

Lemma s_cong_papp G I F F' a a' kI k : Pisty G I kI -> Ptmeq G F F' (tparam kI k I) (kpi kI (usort k)) ->
  Ptmeq G a a' I kI -> Ptmeq G (tpapp kI k F a) (tpapp kI k F' a') (Syntax.tsort k) (usort k).
Proof.
  intros IHI IHF IHa q Hq HW. pose proof (IHI q Hq HW) as VI. pose proof VI as [EI _].
  destruct (IHF q Hq HW) as (_ & (EF & EF' & QF) & CF). destruct (IHa q Hq HW) as (_ & (Ea & Ea' & Qa) & Ca).
  pose proof HW as (HwE & HwC & _).
  assert (HPE : teq (ctxE G) (Ele (kpi kI (usort k)) (E (tparam kI k I))) (codeTy k) (tSort (TU (max (lvl kI) (lvl (usort k))))))
    by (cbn [E]; apply eq_Ele_param; auto).
  apply s_code_eq; [exact HW | eapply papp_E; eauto | eapply papp_E; eauto | cbn [E]; eapply E_conv; [exact QF | exact HPE] |].
  intros Hq1. destruct (CF Hq1) as (CF1 & CF2 & QCF). destruct (Ca Hq1) as (Ca1 & Ca2 & QCa).
  split; [eapply papp_C; eauto | split; [eapply papp_C; eauto |]].
  specialize (HwC Hq1).
  assert (EcI : tty (ctxC G) (Ec I) (codeTy kI)) by (apply eC_code; auto).
  assert (EcF : tty (ctxC G) (Ec F) (codeTy k)).
  { pose proof (eC_ty G F (tparam kI k I) _ HwC EF) as H. rewrite Ec_param in H.
    eapply T_conv; [exact H | apply eq_Ele_param; auto]. }
  assert (PF : teq (ctxC G) (Elc (kpi kI (usort k)) (Ec (tparam kI k I)) (Ec F))
                 (tPi (Ele kI (Ec I)) (tPi (Elc kI (twk (Ec I)) (tV 0)) (PredTy k (twk (twk (Ec F)))))) (tSort (TU (max (lvl kI) (lvl (usort k))))))
    by (rewrite Ec_param; apply eq_Elc_param; auto).
  pose proof (proj2 (embC _ HwC) _ _ _ Qa) as Qac. rewrite Ele_ren in Qac.
  cbn [C]. eapply C_app2; [eapply E_conv; [exact QCF | exact PF] | exact Qac | rewrite inst_Elc_wk; exact QCa |].
  apply tinst2_PredTy_wk2.
Qed.

Lemma s_tyeq_param G I I' kI k : Ptyeq G I I' kI -> Pisty G (tparam kI k I) (kpi kI (usort k)) ->
  Pisty G (tparam kI k I') (kpi kI (usort k)) -> Ptyeq G (tparam kI k I) (tparam kI k I') (kpi kI (usort k)).
Proof.
  intros IHI IH1 IH2 q Hq HW. destruct (IHI q Hq HW) as (_ & _ & QI & _). pose proof (IH1 q Hq HW) as V1.
  pose proof HW as (HwE & HwC & _).
  split; [exact V1 | split; [exact (IH2 q Hq HW) | split; [cbn [E]; apply eq_paramE; auto |]]].
  intros Hq2. pose proof (proj2 V1 Hq2) as H. rewrite C_param in H. rewrite !C_param. apply E_refl. exact H.
Qed.

Lemma s_tyeq_param_irr G I F a b kI k : haspred G -> Pisty G I kI ->
  Ptyp G F (tparam kI k I) (kpi kI (usort k)) -> Ptyp G a I kI -> Ptyp G b I kI ->
  Ptyeq G (tpapp kI k F a) (tpapp kI k F b) k.
Proof.
  intros Hp IHI IHF IHa IHb q Hq HW. pose proof (ph_bound G Hp) as Hb.
  pose proof (s_decode _ _ _ (s_papp G I F a kI k IHI IHF IHa) q Hq HW) as Va.
  pose proof (s_decode _ _ _ (s_papp G I F b kI k IHI IHF IHb) q Hq HW) as Vb.
  split; [exact Va | split; [exact Vb | split; [cbn [E]; apply E_refl; exact (proj1 Va) | intros; lia]]].
Qed.

(* degho-done *)
