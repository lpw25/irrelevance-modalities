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
