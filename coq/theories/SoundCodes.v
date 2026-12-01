(** * Typing of the codes and decodings in the target. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax TSyntax TTyping TMeta TLemmas Translation.

Lemma ty_TCodeTy G i : twf G -> tty G (TCodeTy i) (tSort (TU (S i))).
Proof. intros. unfold TCodeTy. tcl. Qed.

Lemma ty_GCodeTy G i : twf G -> tty G (GCodeTy i) (tSort (TU (S i))).
Proof. intros. unfold GCodeTy. tcl. Qed.

(** ** Cumulativity of codes *)

Lemma sub_TCodeTy G i : twf G -> tsub G (TCodeTy i) (TCodeTy (S i)).
Proof.
  intros HG. unfold TCodeTy.
  assert (G1 : twf (tSort (TU i) :: G)) by (eapply twf_cons; [exact HG | apply T_sortU, HG]).
  assert (G2 : twf (tV 0 :: tSort (TU i) :: G)) by (eapply twf_cons; [exact G1 | tcl]).
  assert (HP : tty (tV 0 :: tSort (TU i) :: G) (tPi (tV 1) (tSort (TU i))) (tSort (TU (S i)))) by tcl.
  assert (G3 : twf (tPi (tV 1) (tSort (TU i)) :: tV 0 :: tSort (TU i) :: G)) by (eapply twf_cons; [exact G2 | exact HP]).
  assert (G4 : twf (tV 1 :: tV 0 :: tSort (TU i) :: G)) by (eapply twf_cons; [exact G2 | tcl]).
  eapply S_sig; [apply T_sortU, HG | apply S_univ; [exact HG | lia] |].
  eapply S_sig; [tcl | eapply S_conv, E_refl; tcl |].
  eapply S_sig; [exact HP | eapply S_pi; [tcl | apply S_univ; [exact G4 | lia]] |].
  eapply (S_conv _ _ _ (TU i)), E_refl. tcl.
Qed.

Lemma sub_GCodeTy G i : twf G -> tsub G (GCodeTy i) (GCodeTy (S i)).
Proof.
  intros HG. unfold GCodeTy.
  assert (G1 : twf (tSort (TU i) :: G)) by (eapply twf_cons; [exact HG | apply T_sortU, HG]).
  eapply S_sig; [apply T_sortU, HG | apply S_univ; [exact HG | lia] |].
  eapply S_conv, E_refl. tcl.
Qed.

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

(** ** Code tuples *)

Lemma sc_wk a t : tsubst (scons a tV) (twk t) = t. Proof. apply tinst_twk. Qed.
Lemma sc_wk2 a t : tsubst (ups (scons a tV)) (twk (twk t)) = twk t.
Proof. rewrite tsubst_twk, sc_wk. reflexivity. Qed.

Section MkT.
  Context (G : list ttm) (i : nat) (E0 e0 C0 c0 : ttm) (HG : twf G)
    (HE : tty G E0 (tSort (TU i))) (He : tty G e0 E0) (HC : tty G C0 (tPi E0 (tSort (TU i))))
    (Hc : tty G c0 (tPi E0 (tApp (twk C0) (tV 0)))).

  Definition B3 := tPi (twk E0) (tApp (tV 1) (tV 0)).
  Definition B2 := tSig (tPi (twk E0) (tSort (TU i))) (tPi (twk (twk E0)) (tApp (tV 1) (tV 0))).

  Lemma HG1 : twf (E0 :: G). Proof. eapply twf_cons; eauto. Qed.
  Lemma HG2 : twf (tPi E0 (tSort (TU i)) :: G). Proof. apply (twf_cons _ _ (TU (S i))); [exact HG|]. tcl. Qed.

  Lemma ty_B3 : tty (tPi E0 (tSort (TU i)) :: G) B3 (tSort (TU i)).
  Proof.
    pose proof HG2. unfold B3. eapply B_piU; [assumption | | apply le_n | intro].
    - eapply (T_wk' _ _ _ _ (TU (S i))); [exact HE | tcl | reflexivity].
    - eapply T_appU; [eapply T_var'; [assumption | reflexivity] | eapply T_var'; [assumption | reflexivity] | apply le_n].
  Qed.

  Lemma ty_p3 : tty G (tPair C0 c0) (tSig (tPi E0 (tSort (TU i))) B3).
  Proof.
    eapply T_pair with (i := S i) (s := TU i); [tcl | exact ty_B3 | exact HC |].
    replace (tinst B3 C0) with (tPi E0 (tApp (twk C0) (tV 0))); [exact Hc|].
    unfold B3, tinst. cbn [tsubst ups scons]. rewrite sc_wk. reflexivity.
  Qed.

  Lemma ty_B2 : tty (E0 :: G) B2 (tSort (TU (S i))).
  Proof.
    pose proof HG1 as H1. unfold B2.
    eapply B_sigU; [assumption | | apply le_n | intro].
    - apply (B_piU _ _ _ i); [assumption | | lia | intro]; [eapply (T_wk' _ _ _ _ (TU i)); [exact HE | exact HE | reflexivity] | tcl].
    - apply (B_piU _ _ _ i); [assumption | | lia | intro].
      + assert (H2 : tty (E0 :: G) (twk E0) (tSort (TU i))) by (eapply (T_wk' _ _ _ _ (TU i)); [exact HE | exact HE | reflexivity]).
        eapply (T_wk' _ _ _ _ (TU (S i))); [exact H2 | | reflexivity].
        apply (B_piU _ _ _ i); [assumption | exact H2 | lia | intro]. tcl.
      + eapply T_appU; [eapply T_var'; [assumption | reflexivity] | eapply T_var'; [assumption | reflexivity] | lia].
  Qed.

  Lemma inst_B2 : tinst B2 e0 = tSig (tPi E0 (tSort (TU i))) B3.
  Proof. unfold B2, B3, tinst. cbn [tsubst ups scons]. rewrite sc_wk, sc_wk2. reflexivity. Qed.

  Lemma ty_p2 : tty G (tPair e0 (tPair C0 c0)) (tSig E0 B2).
  Proof.
    eapply T_pair with (i := i) (s := TU (S i)); [exact HE | exact ty_B2 | exact He |].
    rewrite inst_B2. exact ty_p3.
  Qed.

  Definition B1 := tSig (tV 0) (tSig (tPi (tV 1) (tSort (TU i))) (tPi (tV 2) (tApp (tV 1) (tV 0)))).

  Lemma TCodeTy_B1 : TCodeTy i = tSig (tSort (TU i)) B1. Proof. reflexivity. Qed.

  Lemma inst_B1 : tinst B1 E0 = tSig E0 B2.
  Proof. reflexivity. Qed.

  Lemma ty_B1 : tty (tSort (TU i) :: G) B1 (tSort (TU (S i))).
  Proof. assert (twf (tSort (TU i) :: G)) by (apply (twf_cons _ _ (TU (S i))); [exact HG | apply T_sortU; exact HG]). unfold B1. tcl. Qed.

  Lemma ty_mkT : tty G (mkT E0 e0 C0 c0) (TCodeTy i).
  Proof.
    unfold mkT. rewrite TCodeTy_B1.
    eapply T_pair with (i := S i) (s := TU (S i)); [tcl | exact ty_B1 | exact HE |].
    rewrite inst_B1. exact ty_p2.
  Qed.

  Lemma eq_cE_mkT : teq G (cE (mkT E0 e0 C0 c0)) E0 (tSort (TU i)).
  Proof.
    unfold cE, mkT. eapply (E_fst _ _ B1 _ _ (S i) (TU (S i))); [tcl | exact ty_B1 | exact HE |].
    rewrite inst_B1. exact ty_p2.
  Qed.

  Lemma eq_snd1 : teq G (tSnd (mkT E0 e0 C0 c0)) (tPair e0 (tPair C0 c0)) (tSig E0 B2).
  Proof.
    change (tSig E0 B2) with (tinst B1 E0). unfold mkT.
    apply (E_snd G (tSort (TU i)) B1 E0 (tPair e0 (tPair C0 c0)) (S i) (TU (S i))); [tcl | exact ty_B1 | exact HE | exact ty_p2].
  Qed.

  Lemma eq_ce0_mkT : teq G (ce0 (mkT E0 e0 C0 c0)) e0 E0.
  Proof.
    unfold ce0. eapply E_trans; [eapply C_fst; exact eq_snd1 |].
    eapply (E_fst _ _ B2 _ _ i (TU (S i))); [exact HE | exact ty_B2 | exact He |]. rewrite inst_B2. exact ty_p3.
  Qed.

  Lemma eq_snd2 : teq G (tSnd (tSnd (mkT E0 e0 C0 c0))) (tPair C0 c0) (tSig (tPi E0 (tSort (TU i))) B3).
  Proof.
    rewrite <- inst_B2 at 1. eapply E_trans.
    - eapply (E_conv _ _ _ _ _ (TU (S i))); [eapply C_snd; exact eq_snd1 |].
      exact (E_func G E0 B2 (tSort (TU (S i))) _ e0 (TU i) HE ty_B2 eq_ce0_mkT).
    - eapply (E_snd _ _ B2 _ _ i (TU (S i))); [exact HE | exact ty_B2 | exact He |]. rewrite inst_B2. exact ty_p3.
  Qed.

  Lemma eq_cC_mkT : teq G (cC (mkT E0 e0 C0 c0)) C0 (tPi E0 (tSort (TU i))).
  Proof.
    unfold cC. eapply E_trans; [eapply C_fst; exact eq_snd2 |].
    eapply (E_fst _ _ B3 _ _ (S i) (TU i)); [tcl | exact ty_B3 | exact HC |].
    replace (tinst B3 C0) with (tPi E0 (tApp (twk C0) (tV 0))); [exact Hc|].
    unfold B3, tinst. cbn [tsubst ups scons]. rewrite sc_wk. reflexivity.
  Qed.
End MkT.

Section MkG.
  Context (G : list ttm) (i : nat) (C0 c0 : ttm) (HG : twf G)
    (HC : tty G C0 (tSort (TU i))) (Hc : tty G c0 C0).

  Lemma ty_mkG : tty G (mkG C0 c0) (GCodeTy i).
  Proof.
    unfold mkG, GCodeTy. eapply T_pair with (i := S i) (s := TU i); [tcl | | exact HC | exact Hc].
    eapply T_var'; [apply (twf_cons _ _ (TU (S i))); [exact HG | tcl] | reflexivity].
  Qed.

  Lemma eq_fst_mkG : teq G (tFst (mkG C0 c0)) C0 (tSort (TU i)).
  Proof.
    unfold mkG. eapply (E_fst _ _ (tV 0) _ _ (S i) (TU i)); [tcl | | exact HC | exact Hc].
    eapply T_var'; [apply (twf_cons _ _ (TU (S i))); [exact HG | tcl] | reflexivity].
  Qed.
End MkG.

(** ** Congruence of the decodings *)

Lemma C_fst' G p p' A B T : teq G p p' (tSig A B) -> A = T -> teq G (tFst p) (tFst p') T.
Proof. intros H <-. eapply C_fst; eauto. Qed.

Lemma C_snd' G p p' A B T : teq G p p' (tSig A B) -> tinst B (tFst p) = T -> teq G (tSnd p) (tSnd p') T.
Proof. intros H <-. eapply C_snd; eauto. Qed.

Lemma C_app' G f f' a a' A B T : teq G f f' (tPi A B) -> teq G a a' A -> tinst B a = T -> teq G (tApp f a) (tApp f' a') T.
Proof. intros H1 H2 <-. eapply C_app; eauto. Qed.

Lemma eq_cE G i a a' : teq G a a' (TCodeTy i) -> teq G (cE a) (cE a') (tSort (TU i)).
Proof. intros H. eapply C_fst'; [exact H | reflexivity]. Qed.

Lemma eq_cC G i a a' : teq G a a' (TCodeTy i) -> teq G (cC a) (cC a') (tPi (cE a) (tSort (TU i))).
Proof.
  intros H. unfold cC, cE. eapply C_fst'; [eapply C_snd'; [eapply C_snd'; [exact H | reflexivity] | reflexivity] |].
  cbn. unfold twk. rewrite ?tsubst_tren. rewrite (tsubst_id_ext _ a); reflexivity.
Qed.

Lemma eq_Ele G k a a' : twf G -> teq G a a' (codeTy k) -> teq G (Ele k a) (Ele k a') (tSort (TU (lvl k))).
Proof.
  intros HG H. destruct k; cbn in *; [eapply eq_cE; exact H | |]; apply E_refl, T_unitU, HG.
Qed.

Lemma eq_Elc G k a a' x x' : twf G -> teq G a a' (codeTy k) -> teq G x x' (Ele k a) ->
  teq G (Elc k a x) (Elc k a' x') (tSort (TU (lvl k))).
Proof.
  intros HG H Hx. destruct k; cbn in *.
  - eapply C_app'; [eapply eq_cC; exact H | exact Hx | reflexivity].
  - eapply C_fst'; [exact H | reflexivity].
  - apply E_refl, T_unitU, HG.
Qed.

Lemma inst_PredT a x : tinst (tPi (tApp (cC (twk a)) (tV 0)) (tSort TS)) x = tPi (tApp (cC a) x) (tSort TS).
Proof. unfold tinst. cbn [tsubst]. f_equal. apply inst_cC. Qed.

Lemma eq_Elv G k a p p' x x' y y' :
  teq G p p' (PredTy k a) -> teq G x x' (Ele k a) -> teq G y y' (Elc k a x) ->
  teq G (Elv k p x y) (Elv k p' x' y') (tSort TS).
Proof.
  intros Hp Hx Hy. destruct k; cbn in *.
  - unfold tApp2. eapply C_app'; [eapply C_app'; [exact Hp | exact Hx | apply inst_PredT] | exact Hy | reflexivity].
  - eapply C_app'; [exact Hp | exact Hy | reflexivity].
  - exact Hp.
Qed.

(** ** The trivial predicate *)

Lemma ty_truePred G k a : twf G -> tty G a (codeTy k) -> tty G (truePred k) (PredTy k a).
Proof.
  intros HG Ha. destruct k; cbn in *.
  - eapply B_lamU; [exact HG | eapply ty_cE; exact Ha | intros HG1].
    eapply B_lamU; [exact HG1 | | intros HG2; apply T_top, HG2].
    apply (ty_appC _ i); [eapply T_wk'; [exact Ha | eapply ty_cE; exact Ha | reflexivity] |].
    eapply T_var'; [exact HG1 | reflexivity].
  - unfold GCodeTy in Ha. eapply B_lamU; [exact HG | eapply T_fst'; [exact Ha | reflexivity] | intros HG1].
    apply T_top, HG1.
  - apply T_top, HG.
Qed.

Lemma eq_Elv_true G k a x y :
  twf G -> tty G a (codeTy k) -> tty G x (Ele k a) -> tty G y (Elc k a x) ->
  teq G (Elv k (truePred k) x y) tTop (tSort TS).
Proof.
  intros HG Ha Hx Hy. destruct k; cbn in *.
  - unfold tApp2. eapply E_trans.
    + eapply (C_app' G _ _ y y (tApp (cC a) x) (tSort TS)); [| apply E_refl, Hy | reflexivity].
      rewrite <- inst_PredT. eapply (E_beta _ (cE a) (tLam tTop) (tPi (tApp (cC (twk a)) (tV 0)) (tSort TS)) x (TU i)).
      * eapply ty_cE; exact Ha.
      * eapply B_lamU; [eapply twf_cons; [exact HG | eapply ty_cE; exact Ha] | | intros HG2; apply T_top, HG2].
        apply (ty_appC _ i); [eapply T_wk'; [exact Ha | eapply ty_cE; exact Ha | reflexivity] |].
        eapply T_var'; [eapply twf_cons; [exact HG | eapply ty_cE; exact Ha] | reflexivity].
      * exact Hx.
    + apply (E_beta _ (tApp (cC a) x) tTop (tSort TS) y (TU i)); [eapply ty_appC; eauto | | exact Hy].
      apply T_top. eapply twf_cons; [exact HG | eapply ty_appC; eauto].
  - unfold GCodeTy in Ha. eapply (E_beta _ (tFst a) tTop (tSort TS) y (TU i)); [eapply T_fst'; [exact Ha | reflexivity] | | exact Hy].
    apply T_top. eapply twf_cons; [exact HG | eapply T_fst'; [exact Ha | reflexivity]].
  - apply E_refl, T_top, HG.
Qed.

(** ** Weakening under a binder and β at a variable *)

Lemma ty_wk_under G A t T s :
  twf G -> tty G A (tSort s) -> tty (A :: G) t T ->
  tty (twk A :: A :: G) (tren (upr S) t) (tren (upr S) T).
Proof.
  intros HG HA Ht. assert (HG2 : twf (twk A :: A :: G)).
  { eapply twf_cons; [eapply twf_cons; [exact HG | exact HA] |]. eapply T_wk'; [exact HA | exact HA | reflexivity]. }
  apply (emb (A :: G)); [exact HG2 | | exact Ht].
  intros [|n] B E; cbn in E |- *.
  - injection E as <-. unfold twk. rewrite !tren_tren. reflexivity.
  - destruct (tnth G n) eqn:E'; cbn in E; [|discriminate]. injection E as <-.
    cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma sc_up_wk t : tsubst (scons (tV 0) tV) (tren (upr S) t) = t.
Proof. rewrite tsubst_tren. apply tsubst_id_ext. intros [|n]; reflexivity. Qed.

(** β-reduction of a weakened λ applied to the variable it was weakened past. *)
Lemma eq_beta_wk G A b B s :
  twf G -> tty G A (tSort s) -> tty (A :: G) b B -> teq (A :: G) (tApp (twk (tLam b)) (tV 0)) b B.
Proof.
  intros HG HA Hb. change (twk (tLam b)) with (tLam (tren (upr S) b)).
  rewrite <- (sc_up_wk b) at 2. rewrite <- (sc_up_wk B).
  eapply (E_beta _ (twk A) _ _ _ s).
  - eapply T_wk'; [exact HA | exact HA | reflexivity].
  - eapply ty_wk_under; eauto.
  - eapply T_var'; [eapply twf_cons; eauto | reflexivity].
Qed.



Lemma PredTy_inst k x : tsubst (scons x tV) (PredTy k (tV 0)) = PredTy k x.
Proof. destruct k; reflexivity. Qed.

Lemma PredTy_wk k : tren (upr S) (PredTy k (tV 0)) = PredTy k (tV 0).
Proof. destruct k; reflexivity. Qed.

Lemma E_sort_ren k r : tren r (E (Syntax.tsort k)) = E (Syntax.tsort k).
Proof. destruct k; reflexivity. Qed.

(** The error-point component of a code, whose type mentions the weakened
    contracted family. *)
Lemma ty_code_c0 G A F c s s' :
  twf G -> tty G A (tSort s) -> tty (A :: G) F (tSort s') -> tty (A :: G) c F ->
  tty G (tLam c) (tPi A (tApp (twk (tLam F)) (tV 0))).
Proof.
  intros HG HA HF Hc. apply (T_conv _ _ (tPi A F) _ (pimax s s')).
  - eapply T_lam; eauto.
  - apply C_pi; [exact HA | apply E_refl, HA | apply E_sym; eapply eq_beta_wk; eauto].
Qed.

Lemma ty_errT G i : twf G -> tty G (errT i) (TCodeTy i).
Proof.
  intros HG. assert (HG1 : twf (tUnit :: G)) by (apply (twf_cons _ _ (TU 0)); [exact HG | apply T_unit, HG]).
  apply ty_mkT; [exact HG | apply T_unitU, HG | apply T_tt, HG | |].
  - eapply T_lam; [apply (T_unitU _ 0), HG | apply T_unitU, HG1].
  - apply (ty_code_c0 _ _ _ _ (TU 0) (TU 0)); [exact HG | apply T_unit, HG | apply T_unit, HG1 | apply T_tt, HG1].
Qed.

Section SortCode.
  Context (G : list ttm) (HG : twf G).

  Lemma ty_sortC0 k : tty G (tLam (PredTy k (tV 0))) (tPi (codeTy k) (tSort (TU (S (lvl k))))).
  Proof.
    assert (HG1 : twf (codeTy k :: G)) by (eapply twf_cons; [exact HG | apply ty_codeTy, HG]).
    eapply T_lam; [apply ty_codeTy, HG |]. apply ty_PredTy; [exact HG1 |].
    eapply T_var'; [exact HG1 | destruct k; reflexivity].
  Qed.

  Lemma ty_sortc0 k : tty G (tLam (truePred k)) (tPi (codeTy k) (tApp (twk (tLam (PredTy k (tV 0)))) (tV 0))).
  Proof.
    assert (HG1 : twf (codeTy k :: G)) by (eapply twf_cons; [exact HG | apply ty_codeTy, HG]).
    assert (Hv : tty (codeTy k :: G) (tV 0) (codeTy k)) by (eapply T_var'; [exact HG1 | destruct k; reflexivity]).
    eapply ty_code_c0; [exact HG | apply ty_codeTy, HG | apply ty_PredTy; [exact HG1 | exact Hv] |].
    apply ty_truePred; [exact HG1 | exact Hv].
  Qed.

  Lemma ty_sort_e0 k : tty G (match k with kT i => errT i | kG _ => mkG tUnit tTt | kP => tTt end) (codeTy k).
  Proof.
    destruct k; cbn.
    - apply ty_errT, HG.
    - apply ty_mkG; [exact HG | apply T_unitU, HG | apply T_tt, HG].
    - apply T_tt, HG.
  Qed.

  Lemma E_sort_T i : E (Syntax.tsort (kT i)) = mkT (codeTy (kT i)) (errT i) (tLam (PredTy (kT i) (tV 0))) (tLam (truePred (kT i))).
  Proof. reflexivity. Qed.
  Lemma E_sort_G i : E (Syntax.tsort (kG i)) = mkT (codeTy (kG i)) (mkG tUnit tTt) (tLam (PredTy (kG i) (tV 0))) (tLam (truePred (kG i))).
  Proof. reflexivity. Qed.

  Lemma ty_Esort k : tty G (E (Syntax.tsort k)) (codeTy (usort k)).
  Proof.
    destruct k as [i|i|].
    - rewrite E_sort_T. apply ty_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kT i)) | apply ty_sortC0 | apply ty_sortc0].
    - rewrite E_sort_G. apply ty_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kG i)) | apply ty_sortC0 | apply ty_sortc0].
    - apply ty_mkG; [exact HG | apply T_sortS, HG | apply T_top, HG].
  Qed.

  Lemma eq_Ele_sort k : teq G (Ele (usort k) (E (Syntax.tsort k))) (codeTy k) (tSort (TU (lvl (usort k)))).
  Proof.
    destruct k as [i|i|].
    - rewrite E_sort_T. apply eq_cE_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kT i)) | apply ty_sortC0 | apply ty_sortc0].
    - rewrite E_sort_G. apply eq_cE_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kG i)) | apply ty_sortC0 | apply ty_sortc0].
    - apply E_refl, T_unitU, HG.
  Qed.

  Lemma eq_Elc_sort k x : tty G x (codeTy k) ->
    teq G (Elc (usort k) (E (Syntax.tsort k)) x) (PredTy k x) (tSort (TU (lvl (usort k)))).
  Proof.
    intros Hx. assert (HG1 : twf (codeTy k :: G)) by (eapply twf_cons; [exact HG | apply ty_codeTy, HG]).
    assert (Hv : tty (codeTy k :: G) (tV 0) (codeTy k)) by (eapply T_var'; [exact HG1 | destruct k; reflexivity]).
    assert (Hb : forall j, j = S (lvl k) -> teq G (tApp (tLam (PredTy k (tV 0))) x) (PredTy k x) (tSort (TU j))).
    { intros j ->. rewrite <- (PredTy_inst k x). change (tSort (TU (S (lvl k)))) with (tinst (tSort (TU (S (lvl k)))) x).
      eapply E_beta; [apply ty_codeTy, HG | apply ty_PredTy; [exact HG1 | exact Hv] | exact Hx]. }
    destruct k as [i|i|]; cbn [Elc usort lvl].
    - rewrite E_sort_T. eapply E_trans; [| apply Hb; reflexivity].
      eapply C_app'; [apply eq_cC_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kT i)) | apply ty_sortC0 | apply ty_sortc0] | apply E_refl, Hx | reflexivity].
    - rewrite E_sort_G. eapply E_trans; [| apply Hb; reflexivity].
      eapply C_app'; [apply eq_cC_mkT; [exact HG | apply ty_codeTy, HG | apply (ty_sort_e0 (kG i)) | apply ty_sortC0 | apply ty_sortc0] | apply E_refl, Hx | reflexivity].
    - apply eq_fst_mkG; [exact HG | apply T_sortS, HG | apply T_top, HG].
  Qed.
End SortCode.

Lemma E_wk' G t u A X s T : teq G t u A -> tty G X (tSort s) -> twk A = T -> teq (X :: G) (twk t) (twk u) T.
Proof. intros H1 H2 <-. eapply E_wk; eauto. Qed.

Lemma eq_PredTy G k a a' : twf G -> tty G a (codeTy k) -> teq G a a' (codeTy k) ->
  teq G (PredTy k a) (PredTy k a') (tSort (TU (S (lvl k)))).
Proof.
  intros HG Ha H. destruct k as [i|i|]; cbn in *.
  - assert (HA : tty G (cE a) (tSort (TU i))) by (eapply ty_cE; eauto).
    assert (HG1 : twf (cE a :: G)) by (eapply twf_cons; eauto).
    eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU i) (TU (max i 0))); [exact HA | eapply eq_cE; exact H |] | cbn; lia].
    assert (Hw : teq (cE a :: G) (twk a) (twk a') (TCodeTy i)) by (eapply E_wk'; [exact H | exact HA | reflexivity]).
    assert (HB : tty (cE a :: G) (tApp (cC (twk a)) (tV 0)) (tSort (TU i))).
    { apply (ty_appC _ i); [eapply T_wk'; [exact Ha | exact HA | reflexivity] | eapply T_var'; [exact HG1 | reflexivity]]. }
    apply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HB | |].
    + eapply C_app'; [eapply eq_cC; exact Hw | apply E_refl; eapply T_var'; [exact HG1 | reflexivity] | reflexivity].
    + apply E_refl, T_sortS. eapply twf_cons; eauto.
  - unfold GCodeTy in *. assert (HA : tty G (tFst a) (tSort (TU i))) by (eapply T_fst'; [exact Ha | reflexivity]).
    eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HA | eapply C_fst'; [exact H | reflexivity] |] | cbn; lia].
    apply E_refl, T_sortS. eapply twf_cons; eauto.
  - apply E_refl. eapply ty_lift; [apply T_sortS, HG | lia].
Qed.
