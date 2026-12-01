(** * Soundness: elimination of closed modalities ([letbox]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Substitutions for three variables *)

Definition sig3 (e c v : ttm) (k : nat) : nat -> ttm := scons v (scons c (scons e (fun n => tV (k + n)))).

Lemma sbs3 Γ Γ0 k X Y Z e c v :
  twf Γ -> rok (plus k) Γ0 Γ ->
  tty Γ e (tren (plus k) X) -> tty Γ c (tsubst (scons e (fun n => tV (k + n))) Y) ->
  tty Γ v (tsubst (scons c (scons e (fun n => tV (k + n)))) Z) ->
  sbs (sig3 e c v k) Γ (Z :: Y :: X :: Γ0).
Proof.
  intros HG Hr He Hc Hv [|[|[|n]]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hv.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). exact He.
  - destruct (tnth Γ0 n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). apply T_var; [exact HG |]. apply Hr, Hn.
Qed.

Lemma seqs3 Γ Γ0 k X Y Z e c v e' c' v' :
  twf Γ -> rok (plus k) Γ0 Γ ->
  teq Γ e e' (tren (plus k) X) -> teq Γ c c' (tsubst (scons e (fun n => tV (k + n))) Y) ->
  teq Γ v v' (tsubst (scons c (scons e (fun n => tV (k + n)))) Z) ->
  seqs (sig3 e c v k) (sig3 e' c' v' k) Γ (Z :: Y :: X :: Γ0).
Proof.
  intros HG Hr He Hc Hv [|[|[|n]]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hv.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). exact He.
  - destruct (tnth Γ0 n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). apply E_refl, T_var; [exact HG |]. apply Hr, Hn.
Qed.

Lemma rok_plus0 Γ : rok (plus 0) Γ Γ.
Proof. intros n B E'. unfold plus. cbn. rewrite E'. f_equal. rewrite tren_as_tsubst. symmetry. apply tsubst_id_ext. reflexivity. Qed.

Lemma sbs2 Γ X Y e c : twf Γ -> tty Γ e X -> tty Γ c (tinst Y e) -> sbs (scons c (scons e tV)) Γ (Y :: X :: Γ).
Proof.
  intros HG He Hc [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact He.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply T_var; [exact HG | exact Hn].
Qed.

Lemma seqs2 Γ X Y e c e' c' : twf Γ -> teq Γ e e' X -> teq Γ c c' (tinst Y e) ->
  seqs (scons c (scons e tV)) (scons c' (scons e' tV)) Γ (Y :: X :: Γ).
Proof.
  intros HG He Hc [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact He.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply E_refl, T_var; [exact HG | exact Hn].
Qed.

Lemma s2_shift m : s2 (fun n => tvar (S n)) m = tV (S (S m)).
Proof.
  destruct (split2 m) as [n [-> | ->]]; [rewrite s2_even | rewrite s2_odd]; cbn.
  - f_equal. lia.
  - unfold Ec. cbn. unfold ece. f_equal. lia.
Qed.

Lemma Ec_boxinst_e B : Ec (boxinst Pe B) = tsubst (scons (tPair (tV 1) (tV 0)) (scons tTt (fun n => tV (S (S n))))) (Ec B).
Proof. unfold boxinst. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_shift. Qed.

Lemma s_letbox_C G P A B a b k i q : 1 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed P k A) (kpred P (lvl k)) -> Vty q (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  Tbody q (evar A k :: G) b (boxinst P B) (kpred P i) ->
  tty (ctxC G) (C (tletbox P B a b)) (Elc (kpred P i) (Ec (inst1 B a)) (Ec (tletbox P B a b))).
Proof.
  intros Hq1 Hq HW [EA CA] (_ & Ea & Ca & _) [EB _] (_ & _ & Cb & _).
  pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1).
  pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as (_ & HwC1 & _). specialize (HwC1 Hq1).
  destruct P; cbn [C kpred].
  - unfold Elc. apply T_tt, HwC.
  - assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    rewrite Ec_closed_e in Ca. unfold Elc in Ca at 1.
    assert (Ca' : tty (ctxC G) (C a) (SigEC k (Ec A))) by (eapply T_conv; [exact Ca | apply eq_fst_closedE; auto]).
    assert (Hf : tty (ctxC G) (tFst (C a)) (Ele k (Ec A))) by (eapply T_fst'; [exact Ca' | reflexivity]).
    assert (Hs : tty (ctxC G) (tSnd (C a)) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (C a)))) by (eapply T_snd'; [exact Ca' | reflexivity]).
    cbn [ctxC] in Cb. unfold lbC. fold (tinst2 (C b) (tFst (C a)) (tSnd (C a))).
    eapply T_conv; [eapply ty_subst2; [exact HwC | exact Cb | exact Hf | exact Hs] |].
    unfold tinst2 at 1. rewrite Elc_sub. unfold Elc. fold (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))).
    (* both codes are substitution instances of [Ec B] *)
    pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW (conj EA CA))) as (_ & HwCB & _). specialize (HwCB Hq1).
    cbn [ctxC kpred] in HwCB.
    assert (EcB : tty (ctxC (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Ec B) (codeTy (kG i))).
    { apply (eC_code (evar (tclosed Pe k A) (kG (lvl k)) :: G)); [exact HwCB | exact EB]. }
    cbn [ctxC] in EcB. rewrite Ec_closed_e in EcB, HwCB.
    set (σ := scons (tPair (tFst (C a)) (tSnd (C a))) (scons tTt tV)).
    set (σ' := scons (C a) (scons (Ec a) tV)).
    assert (Hcl : tty (ctxC G) (closedE k (Ec A)) (GCodeTy (lvl k))) by (apply ty_closedE; auto).
    assert (Heca : tty (ctxC G) (Ec a) tUnit).
    { change tUnit with (Ele (kG (lvl k)) (Ec (tclosed Pe k A))). apply eC_ty; auto. }
    assert (HCa'' : tty (ctxC G) (C a) (tinst (Elc (kG (lvl k)) (twk (closedE k (Ec A))) (tV 0)) (Ec a))).
    { rewrite inst_Elc_wk. exact Ca. }
    assert (Hpair : tty (ctxC G) (tPair (tFst (C a)) (tSnd (C a))) (SigEC k (Ec A))).
    { unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | exact Hf | exact Hs].
      apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
    assert (Heta : teq (ctxC G) (tPair (tFst (C a)) (tSnd (C a))) (C a) (SigEC k (Ec A))) by (apply E_sym, E_sig_eta, Ca').
    assert (HE : teq (ctxC G) (tsubst σ (Ec B)) (tsubst σ' (Ec B)) (codeTy (kG i))).
    { rewrite <- (codeTy_sub σ). eapply func_ty; [exact HwC | | | | exact EcB].
      - apply sbs2; [exact HwC | unfold Ele; apply T_tt, HwC |]. rewrite inst_Elc_wk. unfold Elc.
        eapply T_conv; [exact Hpair | apply E_sym, eq_fst_closedE; auto].
      - apply sbs2; [exact HwC | exact Heca | exact HCa''].
      - apply seqs2; [exact HwC | apply unit_eq; [apply T_tt, HwC | exact Heca] |]. rewrite inst_Elc_wk. unfold Elc.
        eapply E_conv; [exact Heta | apply E_sym, eq_fst_closedE; auto]. }
    replace (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))) with (tsubst σ (Ec B)).
    + rewrite Ec_inst1. fold σ'. unfold tinst2. fold σ'. eapply C_fst'; [exact HE | reflexivity].
    + rewrite Ec_boxinst_e. unfold tinst2. rewrite tsubst_tsubst. apply tsubst_ext. subst σ. intros [|[|n]]; reflexivity.
Qed.

Lemma s3_shift m : s3 (fun n => tvar (S n)) m = tV (S (S (S m))).
Proof.
  destruct (split3 m) as [n [-> | [-> | ->]]]; [rewrite s3_0 | rewrite s3_1 | rewrite s3_2]; cbn.
  - f_equal. lia.
  - unfold Cv. cbn. match goal with |- tV (evc ?x) = _ => replace x with (S n + S n) by lia end. rewrite evc_even. f_equal. lia.
  - unfold Ev. cbn. unfold eve. f_equal. lia.
Qed.

Lemma Cv_boxinst_c B : Cv (boxinst Pc B) =
  tsubst (scons (tSqI (tPair (tV 2) (tPair (tV 1) (tV 0)))) (scons tTt (scons tTt (fun n => tV (S (S (S n))))))) (Cv B).
Proof. unfold boxinst. rewrite Cv_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_shift. Qed.

Lemma Cv_boxinst_e B : Cv (boxinst Pe B) =
  tsubst (scons (tV 0) (scons (tPair (tV 2) (tV 1)) (scons tTt (fun n => tV (S (S (S n))))))) (Cv B).
Proof. unfold boxinst. rewrite Cv_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_shift. Qed.

Lemma tsub_sig3_twk e c v k X : tsubst (sig3 e c v k) (twk (twk (twk X))) = tren (plus k) X.
Proof. unfold twk. rewrite !tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros; reflexivity. Qed.

Lemma tren_plus0 X : tren (plus 0) X = X.
Proof. rewrite tren_as_tsubst. apply tsubst_id_ext. reflexivity. Qed.

Lemma tsub_sig3_twk2 e c v k X : tsubst (sig3 e c v k) (twk (twk X)) = tsubst (scons e (fun n => tV (k + n))) X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma tsub_sig3_twk1 e c v k X : tsubst (sig3 e c v k) (twk X) = tsubst (scons c (scons e (fun n => tV (k + n)))) X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma Cv_closed_e k A : Cv (tclosed Pe k A) = tLam (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0))).
Proof. unfold Cv. cbn [C tren]. rewrite Elv_ren, sh_wk. reflexivity. Qed.

Lemma s_letbox_V_e G A B a b k i q : 2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pe k A) (kG (lvl k)) -> Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B (kG i) ->
  Tbody q (evar A k :: G) b (boxinst Pe B) (kG i) ->
  tty (ctxV G) (V (tletbox Pe B a b)) (Elv (kG i) (Cv (inst1 B a)) (Ev (tletbox Pe B a b)) (Cv (tletbox Pe B a b))).
Proof.
  intros Hq2 Hq HW VA Ta VB Tb.
  pose proof (s_letbox_C G Pe A B a b k i q ltac:(lia) Hq HW VA Ta VB Tb) as HCl. cbn [kpred] in HCl.
  destruct VA as [EA CA]. destruct Ta as (_ & Ea & Ca & Va). destruct VB as [EB CB]. destruct Tb as (_ & _ & _ & Vb).
  specialize (CA Hq2). specialize (Ca ltac:(lia)). specialize (Va Hq2). specialize (CB Hq2). specialize (Vb Hq2).
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW (conj EA (fun _ => CA))) as (_ & _ & HwV1 & _). specialize (HwV1 Hq2).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW (conj EA (fun _ => CA)))) as (_ & _ & HwVB & _). specialize (HwVB Hq2).
  set (Γ := ctxV G) in *.
  assert (EvA : tty Γ (Ev A) (codeTy k)) by (apply eV_code; auto).
  assert (CvA : tty Γ (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto).
  assert (Cva : tty Γ (Cv a) (SigEC k (Ev A))).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact Ca] |]. rewrite Ev_closed_e. unfold Elc. apply eq_fst_closedE; auto. }
  assert (Eva : tty Γ (Ev a) tUnit).
  { change tUnit with (Ele (kG (lvl k)) (Ev (tclosed Pe k A))). apply eV_ty; auto. }
  assert (HS : tty Γ (SigEC k (Ev A)) (tSort (TU (lvl k)))) by (apply ty_SigEC; auto).
  assert (Hlam : teq Γ (tApp (Cv (tclosed Pe k A)) (Cv a)) (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) (tSort TS)).
  { rewrite Cv_closed_e. replace (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) with (tinst (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0))) (Cv a)) by sn.
    change (tSort TS) with (tinst (tSort TS) (Cv a)). eapply (E_beta _ _ _ _ _ (TU (lvl k))); [exact HS | apply ty_closedCe_body; auto | exact Cva]. }
  assert (Va' : tty Γ (V a) (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a)))).
  { eapply T_conv; [exact Va | exact Hlam]. }
  assert (Hf : tty Γ (tFst (Cv a)) (Ele k (Ev A))) by (eapply T_fst'; [exact Cva | reflexivity]).
  assert (Hs : tty Γ (tSnd (Cv a)) (Elc k (Ev A) (tFst (Cv a)))) by (eapply T_snd'; [exact Cva | apply inst_Elc_wk]).
  (* the substitution of the body *)
  set (σ := sig3 (tFst (Cv a)) (tSnd (Cv a)) (V a) 0).
  assert (Hσ : sbs σ Γ (ctxV (evar A k :: G))).
  { cbn [ctxV]. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; exact Hf | | ].
    - replace (tsubst (scons (tFst (Cv a)) (fun n => tV (0 + n))) (Elc k (twk (Ev A)) (tV 0))) with (Elc k (Ev A) (tFst (Cv a))) by sn. exact Hs.
    - replace (tsubst (scons (tSnd (Cv a)) (scons (tFst (Cv a)) (fun n => tV (0 + n)))) (Elv k (twk (twk (Cv A))) (tV 1) (tV 0)))
        with (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) by sn. exact Va'. }
  pose proof (subst_ty _ _ _ _ _ HwV Hσ Vb) as Hsub.
  change (V (tletbox Pe B a b)) with (lbVe (V b) (V a) (Cv a)).
  replace (lbVe (V b) (V a) (Cv a)) with (tsubst σ (V b)) by (unfold lbVe, σ, sig3; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply (T_conv _ _ _ _ TS); [exact Hsub |]. rewrite Elv_sub. unfold Elv.
  (* the contracted value *)
  replace (tsubst σ (Cv b)) with (Cv (tletbox Pe B a b)).
  2: { unfold Cv. cbn [C]. unfold lbC. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; cbn; try reflexivity. }
  (* the predicate, by functionality *)
  rewrite Cv_boxinst_e, tsubst_tsubst, Cv_inst1. unfold tinst3.
  set (σl := sig3 tTt (tPair (tFst (Cv a)) (tSnd (Cv a))) (V a) 0).
  set (σr := sig3 (Ev a) (Cv a) (V a) 0).
  replace (tsubst (fun n => tsubst σ (scons (tV 0) (scons (tPair (tV 2) (tV 1)) (scons tTt (fun n => tV (S (S (S n)))))) n)) (Cv B))
    with (tsubst σl (Cv B)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  replace (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Cv B)) with (tsubst σr (Cv B))
    by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  assert (Hcl : tty Γ (Cv (tclosed Pe k A)) (PredTy (kG (lvl k)) (Ev (tclosed Pe k A)))).
  { apply vC_pred; [exact HwV |]. exact (closed_C_ty G Pe k A HwC EA CA). }
  rewrite Ev_closed_e in Hcl.
  assert (Hpair : tty Γ (tPair (tFst (Cv a)) (tSnd (Cv a))) (SigEC k (Ev A))).
  { unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | exact Hf | rewrite inst_Elc_wk; exact Hs].
    apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EvA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
  assert (Heta : teq Γ (tPair (tFst (Cv a)) (tSnd (Cv a))) (Cv a) (SigEC k (Ev A))) by (apply E_sym, E_sig_eta, Cva).
  assert (HF : teq Γ (tFst (closedE k (Ev A))) (SigEC k (Ev A)) (tSort (TU (lvl k)))) by (apply eq_fst_closedE; auto).
  assert (Hv : forall x, tty Γ x (SigEC k (Ev A)) -> tty Γ (tApp (Cv (tclosed Pe k A)) x) (tSort TS)).
  { intros x Hx. eapply T_appS; [exact Hcl | eapply T_conv; [exact Hx | apply E_sym, HF]]. }
  cbn [ctxV] in HwVB. rewrite Ev_closed_e in HwVB.
  assert (Hl : sbs σl Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; apply T_tt, HwV | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply T_conv; [exact Hpair | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity.
      eapply T_conv; [exact Va |]. eapply C_app'; [apply E_refl, Hcl | | reflexivity].
      eapply E_conv; [apply E_sym, Heta | apply E_sym, HF]. }
  assert (Hr : sbs σr Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; exact Eva | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply T_conv; [exact Cva | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity. exact Va. }
  assert (Hq' : seqs σl σr Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply seqs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; apply unit_eq; [apply T_tt, HwV | exact Eva] | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply E_conv; [exact Heta | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity.
      apply E_refl. eapply T_conv; [exact Va |]. eapply C_app'; [apply E_refl, Hcl | | reflexivity].
      eapply E_conv; [apply E_sym, Heta | apply E_sym, HF]. }
  assert (CvB : tty (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Cv B) (PredTy (kG i) (Ev B))).
  { apply vC_pred; [cbn [ctxV]; rewrite Ev_closed_e; exact HwVB | exact CB]. }
  assert (EvB : tty (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Ev B) (codeTy (kG i))).
  { apply eV_code; [cbn [ctxV]; rewrite Ev_closed_e; exact HwVB | exact EB]. }
  pose proof (func_ty _ _ _ _ _ _ HwV Hl Hr Hq' CvB) as HFB. pose proof (func_ty _ _ _ _ _ _ HwV Hl Hr Hq' EvB) as HFE.
  rewrite PredTy_sub in HFB. cbn [PredTy codeTy tsubst] in HFB, HFE.
  eapply C_app'; [exact HFB | apply E_refl | reflexivity].
  pose proof (vC_ty G (tletbox Pe B a b) (inst1 B a) (kG i) HwV HCl) as Hc. unfold Elc in Hc.
  rewrite Ev_inst1 in Hc. unfold tinst3 in Hc.
  replace (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Ev B)) with (tsubst σr (Ev B)) in Hc
    by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply T_conv; [exact Hc | apply E_sym; eapply C_fst'; [exact HFE | reflexivity]].
Qed.
