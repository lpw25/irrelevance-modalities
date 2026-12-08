(** * Soundness: identity types (except [J]), modalities. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound SoundPi.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Restricting the phase *)

Lemma Pwfq_restr0 q G : Pwfq q G -> Pwfq 0 (erestr :: G).
Proof. intros HW. apply Pwfq_restr. eapply Pwfq_mono; [| exact HW]. lia. Qed.

Lemma ph_restr_0 G : 0 <= ph (erestr :: G). Proof. lia. Qed.

Lemma Pwfq_restrc q G : 1 <= q -> Pwfq q G -> Pwfq 1 (erestr :: G).
Proof. intros Hq HW. apply Pwfq_restr. eapply Pwfq_mono; [| exact HW]. lia. Qed.

Lemma ph_restrc G q : 1 <= q -> q <= ph G -> 1 <= ph (erestr :: G).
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

(** ** Open modalities *)

Lemma C_open k A : C (topen k A) = truePred k. Proof. reflexivity. Qed.

Lemma E_open_ty q G k A : Pwfq q G -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxE G) (E (topen k A)) (codeTy k).
Proof. intros HW H. exact H. Qed.

Lemma Vty_open q G k A : Pwfq q G -> tty (ctxE G) (E A) (codeTy k) -> Vty q G (topen k A) k.
Proof.
  intros HW H. split; [eapply E_open_ty; eauto |]. intros Hq2. rewrite C_open. apply ty_truePred.
  - destruct HW as (_ & H1 & _). apply H1; lia.
  - apply eC_code; [destruct HW as (_ & H1 & _); apply H1; lia | eapply E_open_ty; eauto].
Qed.

Lemma s_openform G A k : Ptyp (erestr :: G) A (Syntax.tsort k) (usort k) ->
  Ptyp G (topen k A) (Syntax.tsort k) (usort k).
Proof.
  intros IH q Hq HW. destruct (IH 0 (ph_restr_0 G) (Pwfq_restr0 q G HW)) as (_ & HA & _ & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as HW'. destruct HW' as (HwE & HwC & _).
  apply s_code; [exact HW | eapply E_open_ty; eauto | | reflexivity].
  intros Hq1. rewrite C_open. apply ty_truePred; [auto | apply eC_code; [auto | eapply E_open_ty; eauto]].
Qed.

Lemma s_box G a A k : Ptyp (erestr :: G) a A k -> Ptyp G (tbox a) (topen k A) k.
Proof.
  intros IH q Hq HW. destruct (IH 0 (ph_restr_0 G) (Pwfq_restr0 q G HW)) as ([EA _] & Ea & _ & _).
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (HEo : tty (ctxE G) (E (tbox a)) (Ele k (E (topen k A)))) by exact Ea.
  assert (HCo : 1 <= q -> tty (ctxC G) (C (tbox a)) (Elc k (Ec (topen k A)) (Ec (tbox a)))).
  { intros Hq1. cbn [C].
    destruct (IH 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Ca & _). exact (Ca (le_n 1)). }
  split; [apply Vty_open; auto | split; [exact HEo | split; [exact HCo |]]].
  intros Hq2. specialize (HwV Hq2). specialize (HCo ltac:(lia)).
  assert (Hcode : tty (ctxV G) (Ev (topen k A)) (codeTy k)) by (apply eV_code; [auto | eapply E_open_ty; eauto]).
  change (V (tbox a)) with tTtS. unfold Cv at 1. rewrite C_open, truePred_ren.
  eapply T_conv; [apply T_ttS, HwV | apply E_sym].
  eapply eq_Elv_true; [exact HwV | exact Hcode | apply eV_ty; [exact HwV | exact HEo] | apply vC_ty; [exact HwV | exact HCo]].
Qed.

Lemma s_unbox G a A k : Ptyp G a (topen k A) k -> haspred G -> Pisty G A k -> Ptyp G (tunbox a) A k.
Proof.
  intros IH Hp IHA q Hq HW. pose proof (ph_bound _ Hp) as Hph.
  destruct (IH q Hq HW) as (_ & Ea & Ca & _). pose proof (IHA q Hq HW) as VA.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  split; [exact VA | split; [| split]].
  - exact Ea.
  - intros Hq1. exact (Ca Hq1).
  - intros Hq2. lia.
Qed.

Lemma s_open_beta G a A k : Ptyp G a A k -> haspred G -> Ptmeq G (tunbox (tbox a)) a A k.
Proof.
  intros IH Hp q Hq HW. pose proof (ph_bound _ Hp) as Hph.
  destruct (IH q Hq HW) as (VA & Ea & Ca & _).
  split; [exact VA | split; [split; [exact Ea | split; [exact Ea | apply E_refl, Ea]] |]].
  intros Hq1. cbn [C]. specialize (Ca Hq1). split; [exact Ca | split; [exact Ca | apply E_refl, Ca]].
Qed.

Lemma s_open_eta G a b A k : Ptyp G a (topen k A) k -> Ptyp G b (topen k A) k ->
  Ptmeq (erestr :: G) (tunbox a) (tunbox b) A k -> Ptmeq G a b (topen k A) k.
Proof.
  intros IHa IHb IHe q Hq HW. destruct (IHa q Hq HW) as (Vo & Ea & Ca & _). destruct (IHb q Hq HW) as (_ & Eb & Cb & _).
  destruct (IHe 0 (ph_restr_0 G) (Pwfq_restr0 q G HW)) as ([EA _] & (_ & _ & Hab) & _).
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  split; [exact Vo | split; [split; [exact Ea | split; [exact Eb |]] |]].
  - exact Hab.
  - intros Hq1. specialize (Ca Hq1). specialize (Cb Hq1). split; [exact Ca | split; [exact Cb |]].
    destruct (IHe 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Hc). destruct (Hc (le_n 1)) as (_ & _ & Hc').
    exact Hc'.
Qed.

(** Code-level [○]-Cong: the code [○A] has the erased code of [A] and the
    trivial predicate, so only the erased codes, which the type equality
    under [¶] relates, need to agree. *)
Lemma s_cong_open G A A' k : Ptyp (erestr :: G) A (Syntax.tsort k) (usort k) ->
  Ptyp (erestr :: G) A' (Syntax.tsort k) (usort k) -> Ptyeq (erestr :: G) A A' k ->
  Ptmeq G (topen k A) (topen k A') (Syntax.tsort k) (usort k).
Proof.
  intros IH1 IH2 IHe q Hq HW.
  destruct (s_openform G A k IH1 q Hq HW) as (VS & E1 & C1 & _).
  destruct (s_openform G A' k IH2 q Hq HW) as (_ & E2 & C2 & _).
  destruct (IHe 0 (ph_restr_0 G) (Pwfq_restr0 q G HW)) as (_ & _ & HAA & _).
  pose proof HW as (HwE & HwC & _).
  split; [exact VS | split; [split; [exact E1 | split; [exact E2 |]] |]].
  - cbn [E]. eapply E_conv; [exact HAA | apply E_sym, eq_Ele_sort; auto].
  - intros Hq1. specialize (C1 Hq1). specialize (C2 Hq1). split; [exact C1 | split; [exact C2 |]].
    rewrite !C_open. apply E_refl. rewrite C_open in C1. exact C1.
Qed.

(** ** Closed modalities *)

Definition closedCc k EcA CA := tSq (tSig (Ele k EcA) (tSig (Elc k (twk EcA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0)))).

Lemma closedCc_ren k X Y r : tren r (closedCc k X Y) = closedCc k (tren r X) (tren r Y).
Proof. unfold closedCc. cbn [tren]. rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, sh_wk, sh_p2. reflexivity. Qed.
Lemma Cv_closed_c k A : Cv (tclosed k A) = closedCc k (Ev A) (Cv A).
Proof. unfold Cv. cbn [C]. fold (closedCc k (Ec A) (C A)). rewrite closedCc_ren, Cv_Ec. reflexivity. Qed.

Section Closed.
  Context (Γ : list ttm) (k : kind) (EA : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy k)).

  Lemma cl_G1 : twf (Ele k EA :: Γ). Proof. apply twf_extE; auto. Qed.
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

  End WithC.
End Closed.

Lemma closed_E_ty G k A : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy k) ->
  tty (ctxE G) (E (tclosed k A)) (codeTy kP).
Proof. intros HG EA. cbn [E codeTy]. apply T_tt, HG. Qed.

Lemma closed_C_ty G k A : twf (ctxC G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxC G) (C A) (PredTy k (Ec A)) ->
  tty (ctxC G) (C (tclosed k A)) (PredTy kP (Ec (tclosed k A))).
Proof.
  intros HG EA CA. cbn [C PredTy]. fold (closedCc k (Ec A) (C A)). apply ty_closedCc; [auto | apply eC_code; auto | exact CA].
Qed.

Lemma Vty_closed q G k A : Pwfq q G -> Vty q G A k -> Vty q G (tclosed k A) kP.
Proof.
  intros HW [EA CA]. pose proof HW as (HwE & HwC & _). split; [apply closed_E_ty; auto |].
  intros Hq2. apply closed_C_ty; [apply HwC; lia | exact EA | apply CA; lia].
Qed.

Lemma s_closedform G A k : Ptyp G A (Syntax.tsort k) (usort k) ->
  Ptyp G (tclosed k A) (Syntax.tsort kP) (usort kP).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & HA & HC & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | apply closed_E_ty; auto | | reflexivity].
  intros Hq1. apply closed_C_ty; [apply HwC; lia | exact EA | apply (pred_of q); auto].
Qed.

Lemma s_cbox G a A k : Ptyp G a A k -> Ptyp G (tcbox a) (tclosed k A) kP.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VA & Ea & Ca & Va). pose proof VA as [EA CA].
  pose proof HW as (HwE & HwC & HwV & _).
  split; [apply Vty_closed; auto | split; [| split]].
  - cbn [E]; unfold Ele; apply T_tt; auto.
  - intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). cbn [C].
    unfold Elc. apply T_tt; auto.
  - intros Hq2. specialize (HwV Hq2). specialize (Va Hq2). specialize (Ca ltac:(lia)). specialize (HwC ltac:(lia)).
    assert (EvA : tty (ctxV G) (Ev A) (codeTy k)) by (apply eV_code; auto).
    assert (Eva : tty (ctxV G) (Ev a) (Ele k (Ev A))) by (apply eV_ty; auto).
    assert (Cva : tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev a))) by (apply vC_ty; auto).
    assert (CvA : tty (ctxV G) (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto; apply CA; lia).
    cbn [V].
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
Qed.




(* degho-done *)
