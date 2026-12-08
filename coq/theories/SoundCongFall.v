(** * Soundness of the congruence rule for [∀]-codes. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc SoundFall.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** The erased code *)

Lemma eq_fallE Γ kA k EA EA' EB EB' : twf Γ -> tty Γ EA (codeTy kA) -> teq Γ EA EA' (codeTy kA) ->
  tty (Ele kA EA :: Γ) EB' (codeTy k) -> teq (Ele kA EA :: Γ) EB EB' (codeTy k) ->
  teq Γ (fallE kA EA EB) (fallE kA EA' EB') (codeTy k).
Proof.
  intros HG HA QA HB' QB. unfold fallE.
  assert (HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  eapply E_trans.
  - pose proof (TTyping.E_subst _ _ _ _ _ _ _ HAs QB (ty_erre _ _ _ HG HA)) as R. rewrite tinst_codeTy in R. exact R.
  - pose proof (E_func _ _ _ _ _ _ _ HAs HB' (eq_erre _ _ _ _ HG QA)) as R. rewrite tinst_codeTy in R. exact R.
Qed.

(** ** The congruence rule *)

Lemma sr_cong_fall G A A' B B' kA k :
  Ptmeq G A A' (tsort kA) (usort kA) -> Ptmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptyeq (fctx G A' kA) (Syntax.wk B') (ren (Syntax.upr S) B') k ->
  Ptmeq G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros IHA IHB IHc IHc' q Hq HW.
  destruct (IHA q Hq HW) as (_ & (EA1 & EA2 & EAe) & CAs).
  pose proof HW as (HwE & HwC & _).
  assert (HS : teq (ctxE G) (Ele (usort kA) (E (Syntax.tsort kA))) (codeTy kA) (tSort (TU (lvl (usort kA)))))
    by (apply eq_Ele_sort, HwE).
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
  assert (EB : tty (ctxE (evar A kA :: G)) (E B) (codeTy k)) by (eapply T_conv; [exact EB1 | apply eq_Ele_sort, HwE1]).
  assert (EB' : tty (ctxE (evar A kA :: G)) (E B') (codeTy k)) by (eapply T_conv; [exact EB2 | apply eq_Ele_sort, HwE1]).
  assert (EBq : teq (ctxE (evar A kA :: G)) (E B) (E B') (codeTy k)) by (eapply E_conv; [exact EBe | apply eq_Ele_sort, HwE1]).
  cbn [ctxE] in EB, EB', EBq, HwE1, HwE1'.
  assert (EB'' : tty (Ele kA (E A') :: ctxE G) (E B') (codeTy k)).
  { eapply ctx_conv1; [exact HwE1' | apply ty_Ele; [exact HwE | exact EA'] | apply E_sym, eq_Ele; [exact HwE | exact EAq] | exact EB']. }
  apply s_code_eq; [exact HW | | | |].
  - cbn [E]. eapply T_sub; [apply (ty_fallE _ kA k); auto | apply sub_codeTy_kpi, HwE].
  - cbn [E]. eapply T_sub; [apply (ty_fallE _ kA k); auto | apply sub_codeTy_kpi, HwE].
  - cbn [E]. eapply E_sub; [apply (eq_fallE _ kA k); auto | apply sub_codeTy_kpi, HwE].
  - intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1). specialize (HwC1' Hq1). destruct (CAp Hq1) as (CA & CA' & CAq).
    destruct (CBs Hq1) as (C1 & C2 & C3).
    assert (HSB : forall X, tty (ctxE (evar A kA :: G)) (E X) (codeTy k) ->
              teq (ctxC (evar A kA :: G)) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec X)) (PredTy k (Ec X)) (tSort (TU (lvl (usort k))))).
    { intros X HX. unfold Ec at 1. rewrite E_sort_ren. apply eq_Elc_sort; [auto | apply (eC_code (evar A kA :: G)); auto]. }
    assert (CB : tty (ctxC (evar A kA :: G)) (C B) (PredTy k (Ec B))) by (eapply T_conv; [exact C1 | apply HSB, EB]).
    assert (CB' : tty (ctxC (evar A kA :: G)) (C B') (PredTy k (Ec B'))) by (eapply T_conv; [exact C2 | apply HSB, EB']).
    assert (CBq : teq (ctxC (evar A kA :: G)) (C B) (C B') (PredTy k (Ec B))) by (eapply E_conv; [exact C3 | apply HSB, EB]).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (EcA' : tty (ctxC G) (Ec A') (codeTy kA)) by (apply eC_code; auto).
    assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
    assert (HwC1c : twf (ctxC (evar A kA :: G))) by exact HwC1.
    cbn [ctxC] in CB, CB', CBq, HwC1, HwC1'.
    assert (Hc0 : twf (Ele kA (Ec A') :: ctxC G)) by (apply twf_extE; auto).
    assert (CB'' : tty (ctxC (evar A' kA :: G)) (C B') (PredTy k (Ec B'))).
    { cbn [ctxC]. eapply ctx_conv2; [exact HwC1' | apply ty_Ele; [exact HwC | exact EcA'] | apply E_sym, eq_Ele; [exact HwC | exact EcAq] | | | exact CB'].
      - apply ty_Elc; [exact Hc0 | eapply ty_wkcode; [exact EcA' | apply ty_Ele; auto] | apply ty_v0E; auto].
      - apply eq_Elc; [exact Hc0 | eapply E_wk'; [apply E_sym, EcAq | apply ty_Ele; auto | apply codeTy_ren] |].
        apply E_refl, ty_v0E; auto. }
    split; [| split].
    + apply (fallC_typed q); auto.
    + apply (fallC_typed q); auto.
    + rewrite PredTy_kpi. cbn [C].
      apply (eq_fallC _ _ _ _ _ (Ec B)); [exact HwC | exact EcA | exact CA | | | exact CB | | exact EcAq | exact CAq | exact CBq].
      * apply eC_code; [exact HwC | cbn [E]; apply ty_fallE; auto].
      * exact (eC_code (evar A kA :: G) B k HwC1c EB).
      * exact (cst_C q G A kA B k Hq1 HW VA IHc).
Qed.

(** ** The type-level congruence

    At phase 2 the validity predicates must be equal, and the predicate
    [fallC] of [∀(x:A).B] is typed only through the constancy of [B] (the
    elements of the [∀]-type are read at the error point of [A]). The
    target has no inversion of typing, so the constancy cannot be recovered
    from the formation premise [Γ ⊢ ∀(x:A).B type]: this lemma takes it as
    a premise. *)

Lemma s_tyeq_fall_cst G A A' B B' kA k : Ptyeq G A A' kA -> Ptyeq (evar A kA :: G) B B' k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Pisty G (tfall kA k A B) (kpi kA k) -> Pisty G (tfall kA k A' B') (kpi kA k) ->
  Ptyeq G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).
Proof.
  intros IHA IHB IHc P1 P2 q Hq HW.
  destruct (IHA q Hq HW) as (VA & _ & EAq & CAq). pose proof VA as [EA CA].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IHB q Hq HW1) as ([EB CB] & [EB' _] & EBq & CBq).
  pose proof HW as (HwE & HwC & _). pose proof HW1 as (HwE1 & HwC1 & _).
  split; [exact (P1 q Hq HW) | split; [exact (P2 q Hq HW) | split]].
  - cbn [E]. cbn [ctxE] in EB, EB', EBq, HwE1.
    eapply E_sub; [apply (eq_fallE _ kA k); auto | apply sub_codeTy_kpi, HwE].
  - intros Hq2. specialize (HwC ltac:(lia)). specialize (HwC1 ltac:(lia)).
    specialize (CA Hq2). specialize (CAq Hq2). specialize (CB Hq2). specialize (CBq Hq2).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (EcAq : teq (ctxC G) (Ec A) (Ec A') (codeTy kA)) by (apply eC_eqcode; auto).
    assert (HwC1c : twf (ctxC (evar A kA :: G))) by exact HwC1.
    cbn [ctxC] in CB, CBq, HwC1.
    rewrite PredTy_kpi. cbn [C].
    apply (eq_fallC _ _ _ _ _ (Ec B)); [exact HwC | exact EcA | exact CA | | | exact CB | | exact EcAq | exact CAq | exact CBq].
    + apply eC_code; [exact HwC | cbn [E]; apply ty_fallE; auto].
    + exact (eC_code (evar A kA :: G) B k HwC1c EB).
    + exact (cst_C q G A kA B k ltac:(lia) HW VA IHc).
Qed.

(* degho-done *)
