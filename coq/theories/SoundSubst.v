(** * Soundness of single substitution. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

(** ** The three layers of a single substitution, as target substitutions *)

Definition sgE (a : tm) : nat -> ttm := scons (E a) tV.
Definition sgC (a : tm) : nat -> ttm := scons (C a) (scons (Ec a) tV).
Definition sgV (a : tm) : nat -> ttm := scons (V a) (scons (Cv a) (scons (Ev a) tV)).

Lemma E_sgE t a : E (inst1 t a) = tsubst (sgE a) (E t).
Proof. rewrite E_inst1. reflexivity. Qed.

Lemma C_sgC t a : C (inst1 t a) = tsubst (sgC a) (C t).
Proof. rewrite C_inst1. reflexivity. Qed.

Lemma Ec_sgC t a : Ec (inst1 t a) = tsubst (sgC a) (Ec t).
Proof. rewrite Ec_inst1. reflexivity. Qed.

Lemma Cv_sgV t a : Cv (inst1 t a) = tsubst (sgV a) (Cv t).
Proof. rewrite Cv_inst1. reflexivity. Qed.

Lemma Ev_sgV t a : Ev (inst1 t a) = tsubst (sgV a) (Ev t).
Proof. rewrite Ev_inst1. reflexivity. Qed.

Lemma V_sgV t a : V (inst1 t a) = tsubst (sgV a) (V t).
Proof. unfold inst1. rewrite V_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_tvar. Qed.

Lemma sbs_sgE G A k a : twf (ctxE G) -> tty (ctxE G) (E a) (Ele k (E A)) ->
  sbs (sgE a) (ctxE G) (ctxE (evar A k :: G)).
Proof.
  intros HG Ha. cbn [ctxE]. apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Ha].
Qed.

Lemma sbs_sgC G A k a : twf (ctxC G) -> tty (ctxC G) (Ec a) (Ele k (Ec A)) -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a)) ->
  sbs (sgC a) (ctxC G) (ctxC (evar A k :: G)).
Proof.
  intros HG He Hc. cbn [ctxC]. apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact He] |].
  change (tsubst (scons (Ec a) tV) (Elc k (twk (Ec A)) (tV 0))) with (tinst (Elc k (twk (Ec A)) (tV 0)) (Ec a)).
  rewrite inst_Elc_wk. exact Hc.
Qed.

Lemma sbs_sgV G A k a : twf (ctxV G) -> tty (ctxV G) (Ev a) (Ele k (Ev A)) -> tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev a)) ->
  tty (ctxV G) (V a) (Elv k (Cv A) (Ev a) (Cv a)) ->
  sbs (sgV a) (ctxV G) (ctxV (evar A k :: G)).
Proof.
  intros HG He Hc Hv. cbn [ctxV]. apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact He] |] |].
  - change (tsubst (scons (Ev a) tV) (Elc k (twk (Ev A)) (tV 0))) with (tinst (Elc k (twk (Ev A)) (tV 0)) (Ev a)).
    rewrite inst_Elc_wk. exact Hc.
  - rewrite Elv_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Hv.
Qed.

(** The substitutions of all layers available at phase [q]. *)
Lemma sbs_layers q G A k a : Pwfq q G -> Tbody q G a A k ->
  Pwfq q (evar A k :: G) /\
  sbs (sgE a) (ctxE G) (ctxE (evar A k :: G)) /\
  (1 <= q -> sbs (sgC a) (ctxC G) (ctxC (evar A k :: G))) /\
  (2 <= q -> sbs (sgV a) (ctxV G) (ctxV (evar A k :: G))).
Proof.
  intros HW (VA & Ea & Ca & Va). pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _). destruct VA as [EA CA].
  split; [exact HW1 | split; [|split]].
  - apply sbs_sgE; auto.
  - intros Hq1. apply sbs_sgC; [auto | apply eC_ty; auto | auto].
  - intros Hq2. apply sbs_sgV; [auto | apply eV_ty; auto | apply vC_ty; [auto | apply Ca; lia] | auto].
Qed.

(** ** The four substitution rules *)

Lemma sr_isty_subst G A k B k' a : Pisty (evar A k :: G) B k' -> Ptyp G a A k -> Pisty G (inst1 B a) k'.
Proof.
  intros IHB IHa q Hq HW. destruct (IHa q Hq HW) as (VA & Ea & Ca & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  eapply Vty_inst1; [exact HW | exact VA | apply IHB; [exact Hq | exact HW1] | exact Ea | exact Ca].
Qed.

Lemma sr_ty_subst G A k t B k' a : Ptyp (evar A k :: G) t B k' -> Ptyp G a A k -> Ptyp G (inst1 t a) (inst1 B a) k'.
Proof.
  intros IHt IHa q Hq HW. pose proof (IHa q Hq HW) as Ta.
  destruct (sbs_layers _ _ _ _ _ HW Ta) as (HW1 & SE & SC & SV).
  destruct Ta as (VA & Ea & Ca & _).
  destruct (IHt q Hq HW1) as (VB & Et & Ct & Vt).
  split; [eapply Vty_inst1; eauto |]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _). split; [|split].
  - rewrite !E_sgE, <- Ele_sub. eapply subst_ty; [exact HwE | exact SE | exact Et].
  - intros Hq1. rewrite C_sgC, !Ec_sgC, <- Elc_sub. eapply subst_ty; [auto | apply SC, Hq1 | apply Ct, Hq1].
  - intros Hq2. rewrite V_sgV, Ev_sgV, !Cv_sgV, <- Elv_sub. eapply subst_ty; [auto | apply SV, Hq2 | apply Vt, Hq2].
Qed.

Lemma sr_tyeq_subst G A k B B' k' a : Ptyeq (evar A k :: G) B B' k' -> Ptyp G a A k -> Ptyeq G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros IHB IHa q Hq HW. pose proof (IHa q Hq HW) as Ta.
  destruct (sbs_layers _ _ _ _ _ HW Ta) as (HW1 & SE & SC & SV).
  destruct Ta as (VA & Ea & Ca & _).
  destruct (IHB q Hq HW1) as (VB & VB' & EBB & CBB).
  split; [eapply Vty_inst1; eauto |]. split; [eapply Vty_inst1; eauto |]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _). split.
  - rewrite !E_sgE, <- (codeTy_sub (sgE a)). eapply subst_eq; [exact HwE | exact SE | exact EBB].
  - intros Hq2. rewrite !C_sgC, Ec_sgC, <- PredTy_sub. eapply subst_eq; [apply HwC; lia | apply SC; lia | apply CBB, Hq2].
Qed.

Lemma sr_eq_subst G A k t u B k' a : Ptmeq (evar A k :: G) t u B k' -> Ptyp G a A k ->
  Ptmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros IHt IHa q Hq HW. pose proof (IHa q Hq HW) as Ta.
  destruct (sbs_layers _ _ _ _ _ HW Ta) as (HW1 & SE & SC & SV).
  destruct Ta as (VA & Ea & Ca & _).
  destruct (IHt q Hq HW1) as (VB & (Et & Eu & Etu) & Cs).
  split; [eapply Vty_inst1; eauto |]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _). split.
  - rewrite !E_sgE, <- Ele_sub. split; [|split].
    + eapply subst_ty; [exact HwE | exact SE | exact Et].
    + eapply subst_ty; [exact HwE | exact SE | exact Eu].
    + eapply subst_eq; [exact HwE | exact SE | exact Etu].
  - intros Hq1. destruct (Cs Hq1) as (Ct & Cu & Ctu). rewrite !C_sgC, !Ec_sgC, <- !Elc_sub. split; [|split].
    + eapply subst_ty; [auto | apply SC, Hq1 | exact Ct].
    + eapply subst_ty; [auto | apply SC, Hq1 | exact Cu].
    + eapply subst_eq; [auto | apply SC, Hq1 | exact Ctu].
Qed.

(* degho-done *)
