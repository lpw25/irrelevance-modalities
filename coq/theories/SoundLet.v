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

Lemma ty_eta1 Γ w A B i s : tty Γ w (tSig A B) -> tty Γ A (tSort (TU i)) -> tty (A :: Γ) B (tSort s) ->
  tty Γ (tPair (tFst w) (tSnd w)) (tSig A B).
Proof. intros Hw HA HB. eapply T_pair; [exact HA | exact HB | eapply T_fst; exact Hw | eapply T_snd; exact Hw]. Qed.

(** The validity triple [Σ (a : |A|) (c : A_c a). A_v a c] and its η-expansion. *)
Definition Sig3 k EA CA := tSig (Ele k EA) (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))).

Lemma ty_Sig3_cod Γ k EA CA : twf Γ -> tty Γ EA (codeTy k) -> tty Γ CA (PredTy k EA) ->
  tty (Ele k EA :: Γ) (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))) (tSort (TU (lvl k))).
Proof.
  intros HG HA HC. pose proof (twf_extE _ _ _ HG HA) as HG1. pose proof (twf_extC _ _ _ HG HA) as HG2.
  eapply ty_lift; [apply (T_sigS _ _ _ (lvl k) (lvl k)); [| | lia] | lia].
  - apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
  - apply (ty_Elv _ _ (tren (plus 2) EA)); [exact HG2 | | | |].
    + rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HA].
    + rewrite <- PredTy_ren. eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HC].
    + eapply T_var'; [exact HG2 | cbn; rn].
    + eapply T_var'; [exact HG2 | cbn; rn].
Qed.

Lemma ty_eta3 Γ k EA CA w : twf Γ -> tty Γ EA (codeTy k) -> tty Γ CA (PredTy k EA) -> tty Γ w (Sig3 k EA CA) ->
  tty Γ (tPair (tFst w) (tPair (tFst (tSnd w)) (tSnd (tSnd w)))) (Sig3 k EA CA).
Proof.
  intros HG HA HC Hw. unfold Sig3 in *.
  eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | apply ty_Sig3_cod; auto | eapply T_fst; exact Hw |].
  assert (Hs : tty Γ (tSnd w) (tSig (Elc k EA (tFst w)) (Elv k (twk CA) (twk (tFst w)) (tV 0)))).
  { eapply T_snd'; [exact Hw | sn]. }
  replace (tinst (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))) (tFst w))
    with (tSig (Elc k EA (tFst w)) (Elv k (twk CA) (twk (tFst w)) (tV 0))) by sn.
  assert (Hf : tty Γ (tFst w) (Ele k EA)) by (eapply T_fst'; [exact Hw | reflexivity]).
  assert (HA' : tty Γ (Elc k EA (tFst w)) (tSort (TU (lvl k)))) by (apply ty_Elc; auto).
  assert (HG1 : twf (Elc k EA (tFst w) :: Γ)) by (eapply twf_cons; eauto).
  eapply ty_eta1; [exact Hs | exact HA' |].
  apply (ty_Elv _ _ (twk EA)); [exact HG1 | eapply ty_wkcode; [exact HA | exact HA'] | | |].
  - eapply T_wk'; [exact HC | exact HA' | unfold twk; rewrite PredTy_ren; reflexivity].
  - eapply T_wk'; [exact Hf | exact HA' | unfold twk; rewrite Ele_ren; reflexivity].
  - eapply T_var'; [exact HG1 | cbn; rn].
Qed.

Lemma s_letbox_V_c G A B a b k q : 2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pc k A) kP -> Vty q (evar (tclosed Pc k A) kP :: G) B kP ->
  Tbody q (evar A k :: G) b (boxinst Pc B) kP ->
  tty (ctxV G) (V (tletbox Pc B a b)) (Elv kP (Cv (inst1 B a)) (Ev (tletbox Pc B a b)) (Cv (tletbox Pc B a b))).
Proof.
  intros Hq2 Hq HW VA Ta VB Tb.
  pose proof (Vty_inst1 q G (tclosed Pc k A) B a kP kP HW (Vty_closed q G Pc k A HW VA) VB (proj1 (proj2 Ta))
    (proj1 (proj2 (proj2 Ta)))) as VBa.
  destruct VA as [EA CA]. destruct Ta as (_ & Ea & Ca & Va). destruct VB as [EB CB]. destruct Tb as (_ & _ & _ & Vb).
  specialize (CA Hq2). specialize (Ca ltac:(lia)). specialize (Va Hq2). specialize (CB Hq2). specialize (Vb Hq2).
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW (conj EA (fun _ => CA))) as (_ & _ & HwV1 & _). specialize (HwV1 Hq2).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pc k A HW (conj EA (fun _ => CA)))) as (_ & _ & HwVB & _). specialize (HwVB Hq2).
  set (Γ := ctxV G) in *.
  assert (EvA : tty Γ (Ev A) (codeTy k)) by (apply eV_code; auto).
  assert (CvA : tty Γ (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto).
  set (Σ := tSig (Ele k (Ev A)) (tSig (Elc k (twk (Ev A)) (tV 0)) (Elv k (tren (plus 2) (Cv A)) (tV 1) (tV 0)))).
  assert (HΣ : tty Γ Σ (tSort (TU (lvl k)))) by (apply ty_closedSig; auto).
  unfold Elv in Va at 1. rewrite Cv_closed_c in Va. unfold closedCc in Va. fold Σ in Va.
  assert (HP : tty Γ (Cv (inst1 B a)) (tSort TS)) by (exact (vC_pred G (inst1 B a) kP HwV (proj2 VBa Hq2))).
  change (V (tletbox Pc B a b)) with (lbVc (Cv B) (V a) (Cv a) (Ev a) (V b)). unfold lbVc. unfold Elv at 1.
  rewrite Cv_inst1. unfold tinst3. rewrite Cv_inst1 in HP. unfold tinst3 in HP.
  eapply T_sqE with (A := Σ) (i := lvl k); [exact HΣ | exact HP | | exact Va].
  assert (GΣ : twf (Σ :: Γ)) by (eapply twf_cons; eauto).
  assert (Hw : tty (Σ :: Γ) (tV 0) (tSig (Ele k (twk (Ev A))) (tSig (Elc k (twk (twk (Ev A))) (tV 0)) (Elv k (tren (plus 3) (Cv A)) (tV 1) (tV 0))))).
  { eapply T_var'; [exact GΣ | cbn; unfold Σ; rn]. }
  assert (He : tty (Σ :: Γ) (tFst (tV 0)) (Ele k (twk (Ev A)))) by (eapply T_fst'; [exact Hw | reflexivity]).
  assert (Hsn : tty (Σ :: Γ) (tSnd (tV 0)) (tSig (Elc k (twk (Ev A)) (tFst (tV 0))) (Elv k (tren (plus 2) (Cv A)) (twk (tFst (tV 0))) (tV 0)))).
  { eapply T_snd'; [exact Hw | sn]. }
  assert (Hc : tty (Σ :: Γ) (tFst (tSnd (tV 0))) (Elc k (twk (Ev A)) (tFst (tV 0)))) by (eapply T_fst'; [exact Hsn | reflexivity]).
  assert (Hv : tty (Σ :: Γ) (tSnd (tSnd (tV 0))) (Elv k (twk (Cv A)) (tFst (tV 0)) (tFst (tSnd (tV 0))))).
  { eapply T_snd'; [exact Hsn | sn]. }
  set (τ := sig3 (tFst (tV 0)) (tFst (tSnd (tV 0))) (tSnd (tSnd (tV 0))) 1).
  assert (Hr1 : rok (plus 1) Γ (Σ :: Γ)) by (unfold rok; cond0).
  assert (Hτ : sbs τ (Σ :: Γ) (ctxV (evar A k :: G))).
  { cbn [ctxV]. apply sbs3; [exact GΣ | exact Hr1 | rewrite Ele_ren; exact He | |].
    - replace (tsubst (scons (tFst (tV 0)) (fun n => tV (1 + n))) (Elc k (twk (Ev A)) (tV 0))) with (Elc k (twk (Ev A)) (tFst (tV 0))) by sn. exact Hc.
    - replace (tsubst (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (1 + n)))) (Elv k (twk (twk (Cv A))) (tV 1) (tV 0)))
        with (Elv k (twk (Cv A)) (tFst (tV 0)) (tFst (tSnd (tV 0)))) by sn. exact Hv. }
  pose proof (subst_ty _ _ _ _ _ GΣ Hτ Vb) as Hsub. unfold Elv in Hsub at 1.
  replace (tsubst (scons (tSnd (tSnd (tV 0))) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (S n))))) (V b))
    with (tsubst τ (V b)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply (T_conv _ _ _ _ TS); [exact Hsub |].
  rewrite Cv_boxinst_c, tsubst_tsubst.
  set (pr := tSqI (tPair (tFst (tV 0)) (tPair (tFst (tSnd (tV 0))) (tSnd (tSnd (tV 0)))))).
  set (σl := sig3 tTt tTt pr 1).
  set (σr := sig3 (twk (Ev a)) (twk (Cv a)) (twk (V a)) 1).
  replace (tsubst (fun n => tsubst τ (scons (tSqI (tPair (tV 2) (tPair (tV 1) (tV 0)))) (scons tTt (scons tTt (fun n => tV (S (S (S n)))))) n)) (Cv B))
    with (tsubst σl (Cv B)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  replace (twk (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Cv B))) with (tsubst σr (Cv B))
    by (unfold twk; rewrite tren_tsubst; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  assert (HCcl : tty Γ (Cv (tclosed Pc k A)) (tSort TS)) by (exact (vC_pred G (tclosed Pc k A) kP HwV (closed_C_ty G Pc k A HwC EA CA))).
  assert (Hpr : tty (Σ :: Γ) pr (tren (plus 1) (Cv (tclosed Pc k A)))).
  { rewrite Cv_closed_c. unfold closedCc. fold Σ. cbn [tren]. eapply T_sqI with (i := lvl k).
    - replace (tren (plus 1) Σ) with (Sig3 k (twk (Ev A)) (twk (Cv A))) by (unfold Σ, Sig3; rn).
      apply ty_eta3; [exact GΣ | eapply ty_wkcode; [exact EvA | exact HΣ] |
        eapply T_wk'; [exact CvA | exact HΣ | unfold twk; rewrite PredTy_ren; reflexivity] |].
      eapply T_var'; [exact GΣ | cbn; unfold Σ, Sig3; rn].
    - replace (tren (plus 1) Σ) with (twk Σ) by (unfold twk; apply tren_ext; reflexivity).
      eapply T_wk'; [exact HΣ | exact HΣ | reflexivity]. }
  assert (Hwk : forall t T, tty Γ t T -> tty (Σ :: Γ) (twk t) (twk T)) by (intros; eapply T_wk; eauto).
  assert (Eva : tty Γ (Ev a) tUnit) by (change tUnit with (Ele kP (Ev (tclosed Pc k A))); apply eV_ty; auto).
  assert (Cva : tty Γ (Cv a) tUnit) by (change tUnit with (Elc kP (Ev (tclosed Pc k A)) (Ev a)); apply vC_ty; auto).
  assert (HDV : ctxV (evar (tclosed Pc k A) kP :: G) = Elv kP (twk (twk (Cv (tclosed Pc k A)))) (tV 1) (tV 0) ::
                  Elc kP (twk (Ev (tclosed Pc k A))) (tV 0) :: Ele kP (Ev (tclosed Pc k A)) :: Γ) by reflexivity.
  assert (Hl : sbs σl (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply sbs3; [exact GΣ | exact Hr1 | unfold Ele; apply T_tt, GΣ | unfold Elc; apply T_tt, GΣ |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)). exact Hpr. }
  assert (Hr : sbs σr (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply sbs3; [exact GΣ | exact Hr1 | unfold Ele; apply (Hwk _ _ Eva) | unfold Elc; apply (Hwk _ _ Cva) |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)).
    change (tty (Σ :: Γ) (twk (V a)) (twk (Cv (tclosed Pc k A)))).
    apply Hwk. unfold Elv in Va. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (Hq' : seqs σl σr (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply seqs3; [exact GΣ | exact Hr1 | unfold Ele; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Eva)] |
      unfold Elc; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Cva)] |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)). apply E_irr; [| exact Hpr |].
    - eapply ty_ren'; [exact GΣ | exact Hr1 | exact HCcl | reflexivity].
    - change (tty (Σ :: Γ) (twk (V a)) (twk (Cv (tclosed Pc k A)))).
      apply Hwk. unfold Elv in Va. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (CvB : tty (ctxV (evar (tclosed Pc k A) kP :: G)) (Cv B) (tSort TS)).
  { change (tSort TS) with (PredTy kP (Ev B)). apply vC_pred; [exact HwVB | exact CB]. }
  exact (func_ty _ _ _ _ _ _ GΣ Hl Hr Hq' CvB).
Qed.

Lemma s_letbox G P A B a b k i : Pisty G A k -> Ptyp G a (tclosed P k A) (kpred P (lvl k)) ->
  Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  Ptyp (evar A k :: G) b (boxinst P B) (kpred P i) -> Ptyp G (tletbox P B a b) (inst1 B a) (kpred P i).
Proof.
  intros HA Ha HB Hb q Hq HW.
  pose proof (HA q Hq HW) as VA. pose proof (Ha q Hq HW) as Ta.
  pose proof (HB q Hq (Pwfq_ext _ _ _ _ HW (Vty_closed _ _ P k A HW VA))) as VB.
  pose proof (Hb q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tb.
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact (proj1 (proj2 Ta)) | exact (proj1 (proj2 (proj2 Ta)))].
  - destruct HW as (HwE & _). destruct P; cbn [E kpred]; unfold Ele; apply T_tt; exact HwE.
  - intros Hq1. exact (s_letbox_C G P A B a b k i q Hq1 Hq HW VA Ta VB Tb).
  - intros Hq2. destruct P.
    + exact (s_letbox_V_c G A B a b k q Hq2 Hq HW VA Ta VB Tb).
    + exact (s_letbox_V_e G A B a b k i q Hq2 Hq HW VA Ta VB Tb).
Qed.

(** ** The β-rule *)

Lemma Ec_boxinst_c B : Ec (boxinst Pc B) = tsubst (scons tTt (scons tTt (fun n => tV (S (S n))))) (Ec B).
Proof. unfold boxinst. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_shift. Qed.

Lemma Ec_inst1_box P B a : Ec (inst1 (boxinst P B) a) = Ec (inst1 B (tcbox P a)).
Proof.
  rewrite !Ec_inst1. destruct P; [rewrite Ec_boxinst_c | rewrite Ec_boxinst_e];
    unfold tinst2; rewrite tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity.
Qed.

Lemma s_closed_beta G P A B a b k i : Ptyp G a A k -> Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  Ptyp (evar A k :: G) b (boxinst P B) (kpred P i) ->
  Ptmeq G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) (kpred P i).
Proof.
  intros Ha HB Hb q Hq HW.
  assert (HA : Pisty G A k) by (intros q' Hq' HW'; exact (proj1 (Ha q' Hq' HW'))).
  pose proof (s_letbox G P A B (tcbox P a) b k i HA (s_cbox G P a A k Ha) HB Hb q Hq HW) as (VT & El & Cl & _).
  pose proof (Ha q Hq HW) as (VA & Ea & Ca & _). pose proof VA as [EA CA].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Hb q Hq HW1) as (_ & Eb & Cb & _).
  pose proof HW as (HwE & HwC & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele (kpred P i) (E (inst1 B (tcbox P a))))).
  { pose proof (ty_inst1_E G A k b (boxinst P B) (kpred P i) a HwE EA Eb Ea) as H. destruct P; exact H. }
  split; [exact VT | split; [split; [exact El | split; [exact Er |]] |]].
  { destruct P; apply unit_eq; [exact El | exact Er | exact El | exact Er]. }
  intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (Cl Hq1).
  assert (HwC1 : twf (ctxC (evar A k :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc (kpred P i) (Ec (inst1 B (tcbox P a))) (Ec (inst1 b a)))).
  { rewrite <- Ec_inst1_box. eapply ty_inst1_C; eauto. }
  split; [exact Cl | split; [exact Cr |]].
  destruct P; cbn [kpred] in *.
  - apply unit_eq; [exact Cl | exact Cr].
  - cbn [C]. unfold lbC.
    assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (HY : tty (Ele k (Ec A) :: ctxC G) (Elc k (twk (Ec A)) (tV 0)) (tSort (TU (lvl k)))).
    { apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
    assert (HCa' : tty (ctxC G) (C a) (tinst (Elc k (twk (Ec A)) (tV 0)) (Ec a))) by (rewrite inst_Elc_wk; exact Ca).
    assert (Hp : tty (ctxC G) (tPair (Ec a) (C a)) (tSig (Ele k (Ec A)) (Elc k (twk (Ec A)) (tV 0)))).
    { eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | exact HY | exact Eca | exact HCa']. }
    assert (Hf : tty (ctxC G) (tFst (tPair (Ec a) (C a))) (Ele k (Ec A))) by (eapply T_fst'; [exact Hp | reflexivity]).
    assert (Hs : tty (ctxC G) (tSnd (tPair (Ec a) (C a))) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (tPair (Ec a) (C a)))))
      by (eapply T_snd'; [exact Hp | reflexivity]).
    cbn [ctxC] in Cb.
    pose proof (func_ty _ _ _ _ _ _ HwC (sbs2 _ _ _ _ _ HwC Eca HCa') (sbs2 _ _ _ _ _ HwC Hf Hs)
      (seqs2 _ _ _ _ _ _ _ HwC (E_sym _ _ _ _ (E_fst _ _ _ _ _ _ _ (ty_Ele _ _ _ HwC EcA) HY Eca HCa'))
         (E_sym _ _ _ _ (E_snd _ _ _ _ _ _ _ (ty_Ele _ _ _ HwC EcA) HY Eca HCa'))) Cb) as H.
    apply E_sym. rewrite Elc_sub in H. unfold Elc in H |- *.
    replace (tsubst (scons (C a) (scons (Ec a) tV)) (Ec (boxinst Pe B))) with (Ec (inst1 B (tcbox Pe a))) in H.
    + rewrite C_inst1. exact H.
    + rewrite <- Ec_inst1_box, Ec_inst1. reflexivity.
Qed.
