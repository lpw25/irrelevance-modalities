(** * Typing of the codes and decodings in the target. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax TSyntax TTyping TMeta TLemmas Translation.

Lemma ty_TCodeTy G i : twf G -> tty G (TCodeTy i) (tSort (TU (S i))).
Proof. intros. unfold TCodeTy. tcl. Qed.

Lemma ty_GCodeTy G i : twf G -> tty G (GCodeTy i) (tSort (TU (S i))).
Proof. intros. unfold GCodeTy. tcl. Qed.

(** ** Projections out of a relevant code *)

Lemma tsub_wk1 a X : tsubst (scons a tV) (twk X) = X.
Proof. apply tinst_twk. Qed.

Section TProj.
  Context (G : list ttm) (i : nat) (a : ttm) (HG : twf G) (Ha : tty G a (TCodeTy i)).

  Lemma ty_cE : tty G (cE a) (tSort (TU i)).
  Proof. unfold cE. eapply T_fst'; [exact Ha | reflexivity]. Qed.

  Lemma ty_ce0 : tty G (ce0 a) (cE a).
  Proof.
    unfold ce0, cE. eapply T_fst'; [eapply T_snd'; [exact Ha | reflexivity] | reflexivity].
  Qed.

  Lemma ty_cC : tty G (cC a) (tPi (cE a) (tSort (TU i))).
  Proof.
    unfold cC, cE. eapply T_fst'; [eapply T_snd'; [eapply T_snd'; [exact Ha | reflexivity] | reflexivity] |].
    cbn. unfold twk. rewrite ?tsubst_tren. rewrite (tsubst_id_ext _ a); reflexivity.
  Qed.

  Lemma ty_cc0 : tty G (cc0 a) (tPi (cE a) (tApp (cC (twk a)) (tV 0))).
  Proof.
    unfold cc0, cC, cE. eapply T_snd'; [eapply T_snd'; [eapply T_snd'; [exact Ha | reflexivity] | reflexivity] |].
    cbn. f_equal. f_equal. rewrite !tsubst_tren, tsubst_tsubst. apply tsubst_id_ext. intros; reflexivity.
  Qed.
End TProj.

Lemma inst_cC a x : tinst (tApp (cC (twk a)) (tV 0)) x = tApp (cC a) x.
Proof. pose proof (tinst_twk a x) as H. unfold tinst, cC in *. cbn [tsubst]. rewrite H. reflexivity. Qed.

Lemma ty_appC G i a x : tty G a (TCodeTy i) -> tty G x (cE a) -> tty G (tApp (cC a) x) (tSort (TU i)).
Proof. intros Ha Hx. eapply T_app'; [apply ty_cC; exact Ha | exact Hx | reflexivity]. Qed.

Lemma ty_appc0 G i a x : tty G a (TCodeTy i) -> tty G x (cE a) -> tty G (tApp (cc0 a) x) (tApp (cC a) x).
Proof.
  intros Ha Hx. eapply T_app'; [eapply ty_cc0; exact Ha | exact Hx |]. apply inst_cC.
Qed.

(** ** Decoding, by sort *)

Lemma twk_TCodeTy i : twk (TCodeTy i) = TCodeTy i. Proof. reflexivity. Qed.
Lemma twk_GCodeTy i : twk (GCodeTy i) = GCodeTy i. Proof. reflexivity. Qed.

Definition srt (k : kind) : nat := lvl k.

Lemma ty_codeTy G k : twf G -> tty G (codeTy k) (tSort (TU (S (lvl k)))).
Proof.
  intros HG. destruct k; cbn; [apply ty_TCodeTy | apply ty_GCodeTy | apply T_unitU]; auto.
Qed.

Lemma ty_Ele G k a : twf G -> tty G a (codeTy k) -> tty G (Ele k a) (tSort (TU (lvl k))).
Proof.
  intros HG Ha. destruct k; cbn in *.
  - eapply ty_cE; eauto.
  - apply T_unitU; auto.
  - apply T_unitU; auto.
Qed.

Lemma ty_Elc G k a x : twf G -> tty G a (codeTy k) -> tty G x (Ele k a) -> tty G (Elc k a x) (tSort (TU (lvl k))).
Proof.
  intros HG Ha Hx. destruct k; cbn in *.
  - eapply ty_appC; eauto.
  - unfold GCodeTy in Ha. eapply T_fst'; [exact Ha | reflexivity].
  - apply T_unitU; auto.
Qed.

Lemma ty_erre G k a : twf G -> tty G a (codeTy k) -> tty G (erre k a) (Ele k a).
Proof.
  intros HG Ha. destruct k; cbn in *.
  - eapply ty_ce0; eauto.
  - apply T_tt; auto.
  - apply T_tt; auto.
Qed.

Lemma ty_errc G k a x : twf G -> tty G a (codeTy k) -> tty G x (Ele k a) -> tty G (errc k a x) (Elc k a x).
Proof.
  intros HG Ha Hx. destruct k; cbn in *.
  - eapply ty_appc0; eauto.
  - unfold GCodeTy in Ha. eapply T_snd'; [exact Ha | reflexivity].
  - apply T_tt; auto.
Qed.

Lemma ty_PredTy G k a : twf G -> tty G a (codeTy k) -> tty G (PredTy k a) (tSort (TU (S (lvl k)))).
Proof.
  intros HG Ha. destruct k; cbn in *.
  - eapply B_piU; [exact HG | eapply ty_cE; eauto | lia |]. intros HG1.
    apply (B_piU _ _ _ i); [exact HG1 | | lia | ]; cycle 1.
    + intros HG2. eapply ty_lift; [apply T_sortS; exact HG2 | lia].
    + apply (ty_appC _ i); [eapply T_wk'; [exact Ha | eapply ty_cE; eauto | reflexivity] |].
      eapply T_var'; [exact HG1 | cbn; unfold cE, twk; reflexivity].
  - unfold GCodeTy in Ha. eapply B_piU; [exact HG | eapply T_fst'; [exact Ha | reflexivity] | lia |].
    intros HG1. eapply ty_lift; [apply T_sortS; exact HG1 | lia].
  - eapply ty_lift; [apply T_sortS; exact HG | lia].
Qed.

Lemma ty_Elv G k a p x y :
  twf G -> tty G a (codeTy k) -> tty G p (PredTy k a) -> tty G x (Ele k a) -> tty G y (Elc k a x) ->
  tty G (Elv k p x y) (tSort TS).
Proof.
  intros HG Ha Hp Hx Hy. destruct k; cbn in *.
  - unfold tApp2. eapply T_app'; [eapply (T_app' _ _ _ _ _ (tPi (tApp (cC a) x) (tSort TS))); [exact Hp | exact Hx |] | exact Hy | reflexivity].
    unfold tinst. cbn [tsubst]. f_equal. apply inst_cC.
  - eapply T_app'; [exact Hp | exact Hy | reflexivity].
  - exact Hp.
Qed.
