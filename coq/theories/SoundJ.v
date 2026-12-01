(** * Soundness: [J] and its β-rule.

    Each layer of [J] is an instance of a generic term (see
    [Translation]). Here we type the generic terms once, in closed
    contexts of variables, and instantiate. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundCong SoundCongPi.

#[local] Hint Extern 1 (twf _) => tw : core.


(** ** Tools *)

Ltac sj_extra := idtac.
Ltac sj :=
  repeat progress (unfold tinst, tinst2, tinst3, tApp2, tApp3, tApp9, twk, sinl, sinr in *; sj_extra;
    cbn [tnth option_map tsubst tren ups upr scons sl isT];
    rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub, ?EIdTy_sub,
            ?JE_sub, ?JC_sub, ?idC_sub, ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren,
            ?codeTy_ren, ?EIdTy_ren, ?JE_ren, ?JC_ren, ?idC_ren);
  try reflexivity.

Lemma T_case' G A B P l r x s i T :
  tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> tty (tSum A B :: G) P (tSort s) ->
  tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) ->
  tty G x (tSum A B) -> tinst P x = T -> tty G (tCase P l r x) T.
Proof. intros H1 H2 H3 H4 H5 H6 <-. exact (T_case G A B P l r x s i H1 H2 H3 H4 H5 H6). Qed.

Lemma eq_app3 G f a a' b b' c c' A B C' D T : tty G f (tPi A (tPi B (tPi C' D))) ->
  teq G a a' A -> teq G b b' (tinst B a) -> teq G c c' (tinst2 C' a b) -> tinst3 D a b c = T ->
  teq G (tApp3 f a b c) (tApp3 f a' b' c') T.
Proof.
  intros Hf Ha Hb Hc <-. unfold tApp3, tApp2.
  eapply C_app'; [eapply C_app'; [eapply C_app'; [apply E_refl, Hf | exact Ha | reflexivity] | exact Hb | reflexivity] | |].
  { match goal with |- teq _ _ _ ?T => replace T with (tinst2 C' a b); [exact Hc |] end.
    unfold tinst, tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity |].
    unfold twk. rewrite tsubst_tren. cbn. symmetry. apply tsubst_id. }
  unfold tinst2, tinst3. cbn [tsubst]. unfold tinst. rewrite !tsubst_tsubst. apply tsubst_ext.
  intros [|[|[|n]]]; cbn; try reflexivity; unfold twk; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren; cbn;
    rewrite ?tsubst_id; reflexivity.
Qed.

Definition REFL kA := if isT kA then tRefl else tTt.

(** ** The erased layer *)

Section GenE.
  Context (kA kB : kind).

  Definition fT := tPi (Ele kA (tV 0)) (tPi (Ele kA (tV 1)) (tPi (EIdTy kA (tV 2) (tV 1) (tV 0)) (codeTy kB))).
  Definition gT := tPi (Ele kA (tV 1)) (Ele kB (tApp3 (tV 1) (tV 0) (tV 0) (tInl (REFL kA)))).
  Definition DE := [EIdTy kA (tV 4) (tV 1) (tV 0); Ele kA (tV 3); Ele kA (tV 2); gT; fT; codeTy kA].

  Ltac sj_extra ::= unfold DE, fT, gT, REFL in *.

  Lemma wfE0 : twf [codeTy kA]. Proof. exact (twf_cons [] (codeTy kA) _ twf_nil (ty_codeTy [] kA twf_nil)). Qed.

  Lemma ty_fT : exists s, tty [codeTy kA] fT (tSort s).
  Proof.
    pose proof wfE0 as H0. assert (HX : tty [codeTy kA] (tV 0) (codeTy kA)) by (eapply T_var'; [exact H0 | sj]).
    assert (H1 : twf [Ele kA (tV 0); codeTy kA]) by (apply twf_extE; auto).
    assert (H2 : twf [Ele kA (tV 1); Ele kA (tV 0); codeTy kA]).
    { eapply twf_cons; [exact H1 | apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]]]. }
    assert (H3 : tty [Ele kA (tV 1); Ele kA (tV 0); codeTy kA] (EIdTy kA (tV 2) (tV 1) (tV 0)) (tSort (TU (lvl kA)))).
    { apply ty_EIdTy; [exact H2 | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj]]. }
    eexists. unfold fT. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]] |].
    eapply T_pi; [exact H3 | apply ty_codeTy; eapply twf_cons; eauto].
  Qed.

  Lemma wfE1 : twf [fT; codeTy kA]. Proof. destruct ty_fT as [s H]. eapply twf_cons; [exact wfE0 | exact H]. Qed.

  Lemma ty_gT : exists s, tty [fT; codeTy kA] gT (tSort s).
  Proof.
    pose proof wfE1 as H1.
    assert (H2 : twf [Ele kA (tV 1); fT; codeTy kA]).
    { eapply twf_cons; [exact H1 | apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]]]. }
    eexists. unfold gT. eapply T_pi; [apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]] |].
    apply ty_Ele; [exact H2 |]. eapply T_app3.
    - eapply T_var'; [exact H2 | unfold fT; sj].
    - eapply T_var'; [exact H2 | sj].
    - eapply T_var'; [exact H2 | sj].
    - sj. apply ty_refl_E; [exact H2 | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj]].
    - sj.
  Qed.

  Lemma wfE2 : twf [gT; fT; codeTy kA]. Proof. destruct ty_gT as [s H]. eapply twf_cons; [exact wfE1 | exact H]. Qed.
  Lemma wfE3 : twf [Ele kA (tV 2); gT; fT; codeTy kA].
  Proof. pose proof wfE2. eapply twf_cons; [eassumption | apply ty_Ele; [eassumption | eapply T_var'; [eassumption | sj]]]. Qed.
  Lemma wfE4 : twf [Ele kA (tV 3); Ele kA (tV 2); gT; fT; codeTy kA].
  Proof. pose proof wfE3. eapply twf_cons; [eassumption | apply ty_Ele; [eassumption | eapply T_var'; [eassumption | sj]]]. Qed.
  Lemma wfDE : twf DE.
  Proof.
    pose proof wfE4 as H4. eapply twf_cons; [exact H4 |].
    apply ty_EIdTy; [exact H4 | eapply T_var'; [exact H4 | sj] | eapply T_var'; [exact H4 | sj] | eapply T_var'; [exact H4 | sj]].
  Qed.
  (** The motive [Ele kB (f a b z)] over [z]. *)
  Lemma ty_motE G n X m l z : twf G ->
    tnth G n = Some (tPi (Ele kA X) (tPi (Ele kA (twk X)) (tPi (EIdTy kA (twk (twk X)) (tV 1) (tV 0)) (codeTy kB)))) ->
    tty G m (Ele kA X) -> tty G l (Ele kA X) -> tty G z (EIdTy kA X m l) ->
    tty G (tApp3 (tV n) m l z) (codeTy kB).
  Proof.
    intros HG Hn Hm Hl Hz. eapply T_app3; [eapply T_var'; [exact HG | exact Hn] | exact Hm | | |].
    - replace (tinst (Ele kA (twk X)) m) with (Ele kA X); [exact Hl |]. unfold tinst at 1. rewrite Ele_sub. f_equal. symmetry. apply tinst_twk.
    - unfold tinst2. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Hz.
    - unfold tinst3. apply codeTy_sub.
  Qed.

End GenE.

Ltac sj_extra ::= unfold DE, fT, gT, REFL in *.

Lemma ty_JEgen kA kB : tty (DE kA kB) (JEgen kA kB) (Ele kB (tApp3 (tV 4) (tV 2) (tV 1) (tV 0))).
  Proof.
    pose proof (wfDE kA kB) as H6.
    assert (HX : tty (DE kA kB) (tV 5) (codeTy kA)) by (eapply T_var'; [exact H6 | sj]).
    unfold JEgen. destruct kA as [i|i|] ; cbn [isT].
    - (* relevant [A] *)
      set (IdT := tId (Ele (kT i) (tV 5)) (tV 2) (tV 1)).
      assert (HIdT : tty (DE (kT i) kB) IdT (tSort (TU i))).
      { eapply T_id; [apply (ty_Ele _ (kT i)); [exact H6 | exact HX] | eapply T_var'; [exact H6 | sj] | eapply T_var'; [exact H6 | sj]]. }
      assert (G7 : twf (tSum IdT tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; [exact HIdT | apply T_unitU, H6]]).
      assert (GL : twf (IdT ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | exact HIdT]).
      assert (GR : twf (tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      eapply T_case' with (A := IdT) (B := tUnit) (i := i) (s := TU (lvl kB)).
      + exact HIdT.
      + apply T_unitU, H6.
      + apply ty_Ele; [exact G7 |]. eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj] |
          eapply T_var'; [exact G7 | sj]].
      + (* the inl branch: J on the erased path *)
        assert (HA1 : tty (IdT ::  DE (kT i) kB) (Ele (kT i) (tV 6)) (tSort (TU i))).
        { apply (ty_Ele _ (kT i)); [exact GL | eapply T_var'; [exact GL | sj]]. }
        assert (Ha1 : tty (IdT ::  DE (kT i) kB) (tV 3) (Ele (kT i) (tV 6))) by (eapply T_var'; [exact GL | sj]).
        assert (GJ1 : twf (Ele (kT i) (tV 6) :: IdT ::  DE (kT i) kB)) by (eapply twf_cons; [exact GL | exact HA1]).
        assert (GJ : twf (tId (twk (Ele (kT i) (tV 6))) (twk (tV 3)) (tV 0) :: Ele (kT i) (tV 6) :: IdT ::  DE (kT i) kB)).
        { eapply twf_cons; [exact GJ1 |]. eapply T_id; [eapply T_wk'; [exact HA1 | exact HA1 | reflexivity] |
            eapply T_wk'; [exact Ha1 | exact HA1 | reflexivity] | eapply T_var'; [exact GJ1 | sj]]. }
        eapply T_J' with (A := Ele (kT i) (tV 6)) (a := tV 3) (b := tV 2) (s := TU (lvl kB)) (i := i).
        * exact HA1.
        * exact Ha1.
        * apply ty_Ele; [exact GJ |]. eapply (ty_motE _ _ _ _ (tV 8)); [exact GJ | sj | eapply T_var'; [exact GJ | sj] | eapply T_var'; [exact GJ | sj] |]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact GJ | sj] | apply T_unitU, GJ].
        * eapply T_app'; [eapply T_var'; [exact GL | unfold gT; sj] | eapply T_var'; [exact GL | sj] | unfold REFL; sj].
        * eapply T_var'; [exact GL | sj].
        * sj.
      + replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj.
        apply ty_erre; [exact GR |]. eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] |]. eapply (T_inr _ _ _ _ i); [eapply T_var'; [exact GR | sj] | exact (TTyping.T_wk _ _ _ _ _ HIdT (T_unit _ H6))].
      + eapply T_var'; [exact H6 | sj].
      + sj.
    - (* ghost or propositional [A]: the erased identity is [unit + unit] *)
      all: assert (G7 : twf (tSum tUnit tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; apply T_unitU, H6]).
      all: assert (GR : twf (tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      all: eapply T_case' with (A := tUnit) (B := tUnit) (i := 0) (s := TU (lvl kB));
        [apply T_unit, H6 | apply T_unit, H6 | | | | eapply T_var'; [exact H6 | sj] | sj].
      all: try (apply ty_Ele; [exact G7 |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] |
                 eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj]]).
      all: try (replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj;
        apply ty_erre; [exact GR |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] |
          eapply T_var'; [exact GR | sj] | eapply (T_inr _ _ _ _ 0); [eapply T_var'; [exact GR | sj] | apply T_unit, GR]]).
      all: sj; eapply T_conv; [eapply T_app'; [eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] | sj] |].
      all: apply eq_Ele; [exact GR |]; eapply eq_app3; [eapply T_var'; [exact GR | sj] | apply E_refl; eapply T_var'; [exact GR | sj] | | | sj].
      all: sj.
      all: try (unfold Ele at 1; apply unit_eq; (eapply T_var'; [exact GR | sj])).
      all: try (eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GR | eapply T_var'; [exact GR | sj]] | apply T_unit, GR]).
    - (* propositional [A] *)
      all: assert (G7 : twf (tSum tUnit tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; apply T_unitU, H6]).
      all: assert (GR : twf (tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      all: eapply T_case' with (A := tUnit) (B := tUnit) (i := 0) (s := TU (lvl kB));
        [apply T_unit, H6 | apply T_unit, H6 | | | | eapply T_var'; [exact H6 | sj] | sj].
      all: try (apply ty_Ele; [exact G7 |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] |
                 eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj]]).
      all: try (replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj;
        apply ty_erre; [exact GR |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] |
          eapply T_var'; [exact GR | sj] | eapply (T_inr _ _ _ _ 0); [eapply T_var'; [exact GR | sj] | apply T_unit, GR]]).
      all: sj; eapply T_conv; [eapply T_app'; [eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] | sj] |].
      all: apply eq_Ele; [exact GR |]; eapply eq_app3; [eapply T_var'; [exact GR | sj] | apply E_refl; eapply T_var'; [exact GR | sj] | | | sj].
      all: sj.
      all: try (unfold Ele at 1; apply unit_eq; (eapply T_var'; [exact GR | sj])).
      all: try (eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GR | eapply T_var'; [exact GR | sj]] | apply T_unit, GR]).
  Unshelve. all: exact 0.
  Qed.

