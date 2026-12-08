(** * Soundness of cumulativity.

    The translation never looks at universe levels except in the codes
    of the universes themselves: decoding, predicates and validity are
    the same at every level. So a code of level [i] is a code of level
    [i+1] by the target's cumulative subtyping of code records, and
    every other component is unchanged. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound.

(** The next level of a sort. *)
Definition kup (k : kind) : kind := match k with kT i => kT (S i) | kP => kP end.

Lemma sub_codeTy G k : twf G -> tsub G (codeTy k) (codeTy (kup k)).
Proof.
  intros HG. destruct k as [i|]; cbn [codeTy kup].
  - apply sub_TCodeTy, HG.
  - eapply (S_conv _ _ _ (TU 0)), E_refl, T_unit, HG.
Qed.

Lemma PredTy_up k a : PredTy (kup k) a = PredTy k a. Proof. destruct k; reflexivity. Qed.
Lemma Ele_up k a : Ele (kup k) a = Ele k a. Proof. destruct k; reflexivity. Qed.
Lemma Elc_up k a x : Elc (kup k) a x = Elc k a x. Proof. destruct k; reflexivity. Qed.
Lemma Elv_up k p x y : Elv (kup k) p x y = Elv k p x y. Proof. destruct k; reflexivity. Qed.
Lemma Cv_sort_up k : Cv (Syntax.tsort (kup k)) = Cv (Syntax.tsort k). Proof. destruct k; reflexivity. Qed.
Lemma usort_up k : Elv (usort (kup k)) = Elv (usort k). Proof. destruct k; reflexivity. Qed.

Lemma Vty_up q G A k : Pwfq q G -> Vty q G A k -> Vty q G A (kup k).
Proof.
  intros HW [HE HC]. hw. split.
  - eapply T_sub; [exact HE | apply sub_codeTy; auto].
  - intros Hq2. rewrite PredTy_up. auto.
Qed.

(** Lifting the recorded sort of a judgement. *)
Lemma s_lift G t A k : Ptyp G t A k -> Ptyp G t A (kup k).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VA & H1 & H2 & H3).
  split; [apply Vty_up; auto |]. rewrite !Ele_up, !Elc_up, !Elv_up. auto.
Qed.

Lemma s_eq_lift G a b A k : Ptmeq G a b A k -> Ptmeq G a b A (kup k).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VA & H1 & H2).
  split; [apply Vty_up; auto |]. rewrite !Ele_up, !Elc_up. split; [exact H1 | exact H2].
Qed.

(** Lifting the recorded sort of a type equality. *)
Lemma s_tyeq_lift G A B k : Ptyeq G A B k -> Ptyeq G A B (kup k).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (VA & VB & H1 & H2). pose proof HW as (HwE & _).
  split; [apply Vty_up; auto | split; [apply Vty_up; auto | split]].
  - eapply E_sub; [exact H1 | apply sub_codeTy, HwE].
  - intros Hq2. rewrite PredTy_up. auto.
Qed.

(** Codes: a code of sort [k] is a code of sort [kup k]. *)
Section Codes.
  Context (q : nat) (G : ctx) (k : kind) (HW : Pwfq q G).

  Lemma code_up_E X : tty (ctxE G) X (Ele (usort k) (E (Syntax.tsort k))) ->
    tty (ctxE G) X (Ele (usort (kup k)) (E (Syntax.tsort (kup k)))).
  Proof.
    intros H. pose proof HW as (HwE & _). eapply T_conv; [eapply T_sub; [eapply T_conv; [exact H |] |] |].
    - apply eq_Ele_sort, HwE.
    - apply sub_codeTy, HwE.
    - apply E_sym, eq_Ele_sort, HwE.
  Qed.

  Lemma code_up_E_eq X Y : teq (ctxE G) X Y (Ele (usort k) (E (Syntax.tsort k))) ->
    teq (ctxE G) X Y (Ele (usort (kup k)) (E (Syntax.tsort (kup k)))).
  Proof.
    intros H. pose proof HW as (HwE & _). eapply E_conv; [eapply E_sub; [eapply E_conv; [exact H |] |] |].
    - apply eq_Ele_sort, HwE.
    - apply sub_codeTy, HwE.
    - apply E_sym, eq_Ele_sort, HwE.
  Qed.

  Lemma code_up_C X x : 1 <= q -> tty (ctxC G) x (codeTy k) ->
    tty (ctxC G) X (Elc (usort k) (Ec (Syntax.tsort k)) x) ->
    tty (ctxC G) X (Elc (usort (kup k)) (Ec (Syntax.tsort (kup k))) x).
  Proof.
    intros Hq Hx H. pose proof HW as (_ & HwC & _). specialize (HwC Hq). unfold Ec in *. rewrite !E_sort_ren in *.
    eapply T_conv; [eapply T_conv; [exact H | apply eq_Elc_sort; auto] |].
    rewrite <- PredTy_up. apply E_sym, eq_Elc_sort; [exact HwC | eapply T_sub; [exact Hx | apply sub_codeTy, HwC]].
  Qed.

  Lemma code_up_C_eq X Y x : 1 <= q -> tty (ctxC G) x (codeTy k) ->
    teq (ctxC G) X Y (Elc (usort k) (Ec (Syntax.tsort k)) x) ->
    teq (ctxC G) X Y (Elc (usort (kup k)) (Ec (Syntax.tsort (kup k))) x).
  Proof.
    intros Hq Hx H. pose proof HW as (_ & HwC & _). specialize (HwC Hq). unfold Ec in *. rewrite !E_sort_ren in *.
    eapply E_conv; [eapply E_conv; [exact H | apply eq_Elc_sort; auto] |].
    rewrite <- PredTy_up. apply E_sym, eq_Elc_sort; [exact HwC | eapply T_sub; [exact Hx | apply sub_codeTy, HwC]].
  Qed.

  Lemma code_E X : tty (ctxE G) (E X) (Ele (usort k) (E (Syntax.tsort k))) -> tty (ctxE G) (E X) (codeTy k).
  Proof. intros H. pose proof HW as (HwE & _). eapply T_conv; [exact H | apply eq_Ele_sort, HwE]. Qed.
End Codes.

Lemma s_cumul G A k : Ptyp G A (Syntax.tsort k) (usort k) -> Ptyp G A (Syntax.tsort (kup k)) (usort (kup k)).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & H1 & H2 & H3).
  pose proof (code_E q G k HW A H1) as HEA. pose proof HW as (HwE & HwC & HwV & _).
  split; [apply Vty_sort; auto | split; [apply (code_up_E q G k HW); auto | split]].
  - intros Hq1. apply (code_up_C q G k HW); auto. apply eC_code; auto.
  - intros Hq2. rewrite usort_up, Cv_sort_up. auto.
Qed.

Lemma s_eq_cumul G A B k : Ptmeq G A B (Syntax.tsort k) (usort k) -> Ptmeq G A B (Syntax.tsort (kup k)) (usort (kup k)).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & (HA & HB & HAB) & HC).
  pose proof (code_E q G k HW A HA) as HEA. pose proof (code_E q G k HW B HB) as HEB.
  pose proof HW as (HwE & HwC & _).
  split; [apply Vty_sort; auto | split; [split; [|split]; [apply (code_up_E q G k HW) | apply (code_up_E q G k HW) | apply (code_up_E_eq q G k HW)]; auto |]].
  intros Hq1. destruct (HC Hq1) as (CA & CB & CAB). split; [|split].
  - apply (code_up_C q G k HW); auto. apply eC_code; auto.
  - apply (code_up_C q G k HW); auto. apply eC_code; auto.
  - apply (code_up_C_eq q G k HW); auto. apply eC_code; auto.
Qed.

(** Lowering the recorded sort, where the type has the lower sort. *)
Lemma s_lower G t A k : Ptyp G t A (kup k) -> Pisty G A k -> Ptyp G t A k.
Proof.
  intros IH HA q Hq HW. destruct (IH q Hq HW) as (_ & H1 & H2 & H3).
  rewrite !Ele_up, !Elc_up, !Elv_up in *. split; [exact (HA q Hq HW) | auto].
Qed.

Lemma s_eq_lower G a b A k : Ptmeq G a b A (kup k) -> Pisty G A k -> Ptmeq G a b A k.
Proof.
  intros IH HA q Hq HW. destruct (IH q Hq HW) as (_ & H1 & H2).
  rewrite !Ele_up, !Elc_up in *. split; [exact (HA q Hq HW) | split; [exact H1 | exact H2]].
Qed.

(* degho-done *)
