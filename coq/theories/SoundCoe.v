(** * Soundness: [coe], transport that moves only validity.

    [coe] is the identity in the erased and contracted layers: the family
    [P] is constant under the ♯-lock and [¶] (its premise), so its erased
    codes at the two endpoints agree, and [v] has the same erased and
    contracted type at both. In the validity layer, [v]'s validity is
    transported along the validity of [e] (the erased path, and the
    truncated path of contracted parts), by [J] in the target. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundCong SoundCongPi SoundSubst SoundCongMisc SoundFall SoundJ.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** The generic validity term *)

(** The type of the family of validity propositions over an index. *)
Definition FT1 (kA : kind) (X : ttm) : ttm := tPi (Ele kA X) (tPi (Elc kA (twk X) (tV 0)) (tSort TS)).

(** The generic context of [COEgen]: [w, ve, ce, ee, yc, ye, xc, xe, F, X]. *)
Definition D10 (kA : kind) : list ttm :=
  [tApp2 (tV 7) (tV 6) (tV 5); Elv (kT (lvl kA)) (idC kA (tV 7) (tV 5) (tV 3) (tV 4) (tV 2)) (tV 1) (tV 0); tUnit;
   EIdTy kA (tV 5) (tV 3) (tV 1); Elc kA (tV 4) (tV 0); Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1);
   FT1 kA (tV 0); codeTy kA].

Ltac sj_extra ::= unfold D10, FT1, Translation.plus; cbn [Nat.add]; rewrite ?EIdA_sub, ?EIdA_ren.

Lemma ty_FT1 Γ kA X : twf Γ -> tty Γ X (codeTy kA) -> tty Γ (FT1 kA X) (tSort (TU (lvl kA))).
Proof.
  intros HG HX. unfold FT1.
  assert (HAs : tty Γ (Ele kA X) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (G1 : twf (Ele kA X :: Γ)) by (eapply twf_cons; eauto).
  assert (HAc : tty (Ele kA X :: Γ) (Elc kA (twk X) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact G1 | eapply ty_wkcode; [exact HX | exact HAs] | apply ty_v0E; auto]. }
  assert (G2 : twf (Elc kA (twk X) (tV 0) :: Ele kA X :: Γ)) by (eapply twf_cons; eauto).
  pose proof (T_pi _ _ _ _ _ HAc (T_sortS _ G2)) as H1.
  pose proof (T_pi _ _ _ _ _ HAs H1) as H2.
  eapply ty_lift; [exact H2 | cbn; lia].
Qed.

Lemma ty_F2 Γ kA X F a c : tty Γ F (FT1 kA X) -> tty Γ a (Ele kA X) -> tty Γ c (Elc kA X a) ->
  tty Γ (tApp2 F a c) (tSort TS).
Proof. intros HF Ha Hc. eapply T_app2; [exact HF | exact Ha | rewrite inst_Elc_wk; exact Hc | reflexivity]. Qed.

Lemma eq_F2 Γ kA X F a a' c c' : tty Γ F (FT1 kA X) -> teq Γ a a' (Ele kA X) -> teq Γ c c' (Elc kA X a) ->
  teq Γ (tApp2 F a c) (tApp2 F a' c') (tSort TS).
Proof.
  intros HF Ha Hc. unfold tApp2.
  assert (E1 : teq Γ (tApp F a) (tApp F a') (tPi (Elc kA X a) (tSort TS))).
  { eapply C_app'; [apply E_refl, HF | exact Ha |].
    change (tPi (tinst (Elc kA (twk X) (tV 0)) a) (tSort TS) = tPi (Elc kA X a) (tSort TS)).
    rewrite inst_Elc_wk. reflexivity. }
  eapply C_app'; [exact E1 | exact Hc | reflexivity].
Qed.

Lemma wfD10 kA : twf (D10 kA).
Proof.
  assert (H0 : twf [codeTy kA]) by (exact (twf_cons [] (codeTy kA) _ twf_nil (ty_codeTy [] kA twf_nil))).
  assert (H1 : twf [FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H0 |]. apply ty_FT1; [exact H0 | vt H0]. }
  assert (H2 : twf [Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H1 |]. apply ty_Ele; [exact H1 | vt H1]. }
  assert (H3 : twf [Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H2 |]. apply ty_Elc; [exact H2 | vt H2 | vt H2]. }
  assert (H4 : twf [Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H3 |]. apply ty_Ele; [exact H3 | vt H3]. }
  assert (H5 : twf [Elc kA (tV 4) (tV 0); Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H4 |]. apply ty_Elc; [exact H4 | vt H4 | vt H4]. }
  assert (H6 : twf [EIdTy kA (tV 5) (tV 3) (tV 1); Elc kA (tV 4) (tV 0); Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H5 |]. apply ty_EIdTy; [exact H5 | vt H5 | vt H5 | vt H5]. }
  assert (H7 : twf [tUnit; EIdTy kA (tV 5) (tV 3) (tV 1); Elc kA (tV 4) (tV 0); Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H6 |]. apply T_unit, H6. }
  assert (H8 : twf [Elv (kT (lvl kA)) (idC kA (tV 7) (tV 5) (tV 3) (tV 4) (tV 2)) (tV 1) (tV 0); tUnit; EIdTy kA (tV 5) (tV 3) (tV 1); Elc kA (tV 4) (tV 0); Ele kA (tV 3); Elc kA (tV 2) (tV 0); Ele kA (tV 1); FT1 kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H7 |]. apply ty_idV; [exact H7 | vt H7 ..]. }
  eapply twf_cons; [exact H8 |]. apply (ty_F2 _ kA (tV 8)); vt H8.
Qed.

Tactic Notation "ext" constr(H) ident(G) := match goal with |- context [tty (?A :: ?Γ) _ _] =>
  assert (G : twf (A :: Γ)) by (eapply twf_cons; [exact H | eassumption]) end.

(** The motive of the case on the erased path. *)
Definition CM (kA : kind) : ttm :=
  tPi (Elv (kT (lvl kA)) (idC kA (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tV 0) (tV 3)) (tApp2 (tV 10) (tV 7) (tV 6)).

Lemma COEgen_eq kA : kA <> kP ->
  COEgen kA = tApp (tCase (CM kA) (tLam (coeL kA (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 0)))
                         (tLam (tBotE (tApp2 (tV 10) (tV 7) (tV 6)) (tV 0))) (tV 3)) (tV 1).
Proof. destruct kA; [reflexivity | reflexivity | congruence]. Qed.

Lemma ty_CM kA : tty (EIdTy kA (tV 9) (tV 7) (tV 5) :: D10 kA) (CM kA) (tSort TS).
Proof.
  pose proof (wfD10 kA) as H10.
  assert (G1 : twf (EIdTy kA (tV 9) (tV 7) (tV 5) :: D10 kA))
    by (eapply twf_cons; [exact H10 | apply ty_EIdTy; [exact H10 | vt H10 ..]]).
  assert (HD : tty (EIdTy kA (tV 9) (tV 7) (tV 5) :: D10 kA)
                 (Elv (kT (lvl kA)) (idC kA (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tV 0) (tV 3)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 ..]. }
  unfold CM. eapply T_piS; [exact HD |]. ext G1 G2.
  apply (ty_F2 _ kA (tV 11)); vt G2.
Qed.

Lemma ty_CR kA : tty (tUnit :: D10 kA) (tLam (tBotE (tApp2 (tV 10) (tV 7) (tV 6)) (tV 0))) (tsubst sinr (CM kA)).
Proof.
  pose proof (wfD10 kA) as H10. assert (G1 : twf (tUnit :: D10 kA)) by (eapply twf_cons; [exact H10 | apply T_unit, H10]).
  assert (HD : tty (tUnit :: D10 kA) (Elv (kT (lvl kA)) (idC kA (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInr (tV 0)) (tV 3)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | | vt G1]. rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt G1 | apply ty_EIdA; [exact G1 | vt G1 ..]]. }
  unfold CM. sj. eapply T_lam; [exact HD |]. ext G1 G2.
  apply T_botE with (s := TS); [apply (ty_F2 _ kA (tV 11)); vt G2 |].
  eapply T_conv; [vt G2 |]. sj.
  apply (idC_inr _ kA (tV 11) (tV 9) (tV 7) (tV 8) (tV 6) (tV 4)); [exact G2 | vt G2 ..].
Qed.

Lemma CM_inl kA : tsubst sinl (CM kA) =
  tPi (Elv (kT (lvl kA)) (idC kA (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)) (tApp2 (tV 10) (tV 7) (tV 6)).
Proof. unfold CM. sj. Qed.

Lemma wf_coeL kA : twf (EIdA kA (tV 9) (tV 7) (tV 5) :: D10 kA) /\
  tty (EIdA kA (tV 9) (tV 7) (tV 5) :: D10 kA)
    (Elv (kT (lvl kA)) (idC kA (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)) (tSort TS).
Proof.
  pose proof (wfD10 kA) as H10.
  assert (HA : tty (D10 kA) (EIdA kA (tV 9) (tV 7) (tV 5)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H10 | vt H10 ..]).
  assert (G1 : twf (EIdA kA (tV 9) (tV 7) (tV 5) :: D10 kA)) by (eapply twf_cons; eauto).
  split; [exact G1 |]. apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | | vt G1].
  rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [vt G1 | apply T_unitU, G1].
Qed.

Lemma coeL_G i : coeL (kG i) (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 0) =
  tSqE (tApp2 (tV 10) (tV 7) (tV 6)) (tJ (tApp2 (tV 13) (tV 10) (tV 1)) (tV 3) (tV 0)) (tV 0).
Proof. reflexivity. Qed.

Lemma ty_coeL_G i : tty (EIdA (kG i) (tV 9) (tV 7) (tV 5) :: D10 (kG i))
  (tLam (coeL (kG i) (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 0))) (tsubst sinl (CM (kG i))).
Proof.
  destruct (wf_coeL (kG i)) as [G1 HD]. rewrite CM_inl, coeL_G.
  eapply T_lam; [exact HD |]. ext G1 G2.
  set (Asq := tId (Elc (kG i) (tV 11) tTt) (tV 8) (tV 6)).
  assert (HAt : tty (Elv (kT (lvl (kG i))) (idC (kG i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kG i) (tV 9) (tV 7) (tV 5) :: D10 (kG i)) Asq (tSort (TU i))).
  { eapply T_id; [apply (ty_Elc _ (kG i)); [exact G2 | vt G2 | apply T_tt, G2] | vt G2 | vt G2]. }
  assert (Hpv : tty (Elv (kT (lvl (kG i))) (idC (kG i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kG i) (tV 9) (tV 7) (tV 5) :: D10 (kG i)) (tV 0) (tSq Asq)).
  { eapply T_conv; [vt G2 |]. sj. change (tSq Asq) with (okI (kG i) (tV 11) (tV 7) (tV 8) (tV 6) (tV 1)).
    apply (idC_inl _ (kG i) (tV 11) (tV 9) (tV 7) (tV 8) (tV 6) (tV 4)); [exact G2 | vt G2 ..]. }
  eapply T_sqE with (A := Asq) (i := i); [exact HAt | apply (ty_F2 _ (kG i) (tV 11)); vt G2 | | exact Hpv].
  ext G2 G3. sj.
  assert (HAJ : tty (Asq :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kG i) (tV 9) (tV 7) (tV 5) :: D10 (kG i)) (Elc (kG i) (tV 12) tTt) (tSort (TU i))).
  { apply (ty_Elc _ (kG i)); [exact G3 | vt G3 | apply T_tt, G3]. }
  eapply T_J' with (A := Elc (kG i) (tV 12) tTt) (a := tV 9) (b := tV 7) (s := TS) (i := i);
    [exact HAJ | vt G3 | | | unfold Asq; vt G3 | sj].
  - pose proof (twf_cons _ _ _ G3 HAJ) as G4. assert (HId : tty (Elc (kG i) (tV 12) tTt :: Asq :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kG i) (tV 9) (tV 7) (tV 5) :: D10 (kG i)) (tId (twk (Elc (kG i) (tV 12) tTt)) (twk (tV 9)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [eapply T_wk'; [exact HAJ | exact HAJ | reflexivity] | eapply T_wk'; [vt G3 | exact HAJ | reflexivity] | vt G4]. }
    ext G4 G5. apply (ty_F2 _ (kG i) (tV 14)); vt G5.
  - sj. eapply T_conv; [vt G3 |]. apply (eq_F2 _ (kG i) (tV 12)); [vt G3 | apply unit_eq; vt G3 | apply E_refl; vt G3].
Qed.

Lemma coeL_T i : coeL (kT i) (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 0) =
  tSqE (tApp2 (tV 10) (tV 7) (tV 6))
    (tApp2 (tJ (tPi (Elc (kT i) (tV 14) (tV 1))
                  (tPi (tId (Elc (kT i) (tV 15) (tV 2)) (transp (Elc (kT i) (tV 16) (tV 0)) (tV 1) (tV 12)) (tV 0))
                     (tApp2 (tV 15) (tV 3) (tV 1))))
               (tLam (tLam (tJ (tApp2 (tV 15) (tV 14) (tV 1)) (tV 5) (tV 0))))
               (tV 2))
           (tV 7) (tV 0))
    (tV 0).
Proof. reflexivity. Qed.

Lemma ty_coeL_T i : tty (EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i))
  (tLam (coeL (kT i) (tV 9) (tV 8) (tV 7) (tV 6) (tV 5) (tV 4) (tV 0))) (tsubst sinl (CM (kT i))).
Proof.
  destruct (wf_coeL (kT i)) as [G1 HD]. rewrite CM_inl, coeL_T.
  eapply T_lam; [exact HD |]. ext G1 G2.
  set (Asq := tId (Elc (kT i) (tV 11) (tV 7)) (transp (Elc (kT i) (tV 12) (tV 0)) (tV 1) (tV 8)) (tV 6)).
  assert (HAt : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) Asq (tSort (TU i))).
  { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G2 | vt G2 | vt G2] | | vt G2].
    apply (ty_transp _ (kT i) (tV 11) (tV 9)); [exact G2 | vt G2 ..]. }
  assert (Hpv : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (tV 0) (tSq Asq)).
  { eapply T_conv; [vt G2 |]. sj. change (tSq Asq) with (okI (kT i) (tV 11) (tV 7) (tV 8) (tV 6) (tV 1)).
    apply (idC_inl _ (kT i) (tV 11) (tV 9) (tV 7) (tV 8) (tV 6) (tV 4)); [exact G2 | vt G2 ..]. }
  eapply T_sqE with (A := Asq) (i := i); [exact HAt | apply (ty_F2 _ (kT i) (tV 11)); vt G2 | | exact Hpv].
  ext G2 G3. sj.
  assert (HAJ : tty (Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (Ele (kT i) (tV 12)) (tSort (TU i))).
  { apply (ty_Ele _ (kT i)); [exact G3 | vt G3]. }
  eapply T_app2 with (A := Elc (kT i) (tV 12) (tV 8))
    (B := tId (Elc (kT i) (tV 13) (tV 9)) (transp (Elc (kT i) (tV 14) (tV 0)) (tV 3) (tV 10)) (tV 0))
    (C' := tApp2 (tV 13) (tV 10) (tV 1)); [| vt G3 | | sj].
  2: { sj. unfold Asq. vt G3. }
  eapply T_J' with (A := Ele (kT i) (tV 12)) (a := tV 10) (b := tV 8) (s := TS) (i := i);
    [exact HAJ | vt G3 | | | vt G3 | sj].
  - (* the motive *)
    pose proof (twf_cons _ _ _ G3 HAJ) as G4.
    assert (HId : tty (Ele (kT i) (tV 12) :: Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (tId (twk (Ele (kT i) (tV 12))) (twk (tV 10)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [eapply T_wk'; [exact HAJ | exact HAJ | reflexivity] | eapply T_wk'; [vt G3 | exact HAJ | reflexivity] | vt G4]. }
    ext G4 G5.
    assert (HC : tty (tId (twk (Ele (kT i) (tV 12))) (twk (tV 10)) (tV 0) :: Ele (kT i) (tV 12) :: Asq
                     :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (Elc (kT i) (tV 14) (tV 1)) (tSort (TU i))).
    { apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]. }
    eapply T_piS; [exact HC |]. ext G5 G6.
    assert (HI : tty (Elc (kT i) (tV 14) (tV 1) :: tId (twk (Ele (kT i) (tV 12))) (twk (tV 10)) (tV 0) :: Ele (kT i) (tV 12) :: Asq
                     :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i))
                 (tId (Elc (kT i) (tV 15) (tV 2)) (transp (Elc (kT i) (tV 16) (tV 0)) (tV 1) (tV 12)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G6 | vt G6 | vt G6] | | vt G6].
      apply (ty_transp _ (kT i) (tV 15) (tV 13)); [exact G6 | vt G6 ..]. }
    eapply T_piS; [exact HI |]. ext G6 G7.
    apply (ty_F2 _ (kT i) (tV 16)); vt G7.
  - (* the base case: J on the contracted path *)
    sj.
    assert (HC : tty (Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (Elc (kT i) (tV 12) (tV 10)) (tSort (TU i))).
    { apply (ty_Elc _ (kT i)); [exact G3 | vt G3 | vt G3]. }
    eapply T_lam; [exact HC |]. ext G3 G4.
    assert (HI : tty (Elc (kT i) (tV 12) (tV 10) :: Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i))
                 (tId (Elc (kT i) (tV 13) (tV 11)) (transp (Elc (kT i) (tV 14) (tV 0)) tRefl (tV 10)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G4 | vt G4 | vt G4] | | vt G4].
      apply (ty_transp _ (kT i) (tV 13) (tV 11)); [exact G4 | vt G4 | vt G4 | vt G4 | | vt G4].
      eapply T_refl. vt G4. }
    eapply T_lam; [exact HI |]. ext G4 G5.
    assert (HA5 : tty (tId (Elc (kT i) (tV 13) (tV 11)) (transp (Elc (kT i) (tV 14) (tV 0)) tRefl (tV 10)) (tV 0)
                     :: Elc (kT i) (tV 12) (tV 10) :: Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (Elc (kT i) (tV 14) (tV 12)) (tSort (TU i))).
    { apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]. }
    assert (Ht5 : tty (tId (Elc (kT i) (tV 13) (tV 11)) (transp (Elc (kT i) (tV 14) (tV 0)) tRefl (tV 10)) (tV 0)
                     :: Elc (kT i) (tV 12) (tV 10) :: Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i)) (transp (Elc (kT i) (tV 15) (tV 0)) tRefl (tV 11)) (Elc (kT i) (tV 14) (tV 12))).
    { apply (ty_transp _ (kT i) (tV 14) (tV 12)); [exact G5 | vt G5 | vt G5 | vt G5 | | vt G5]. eapply T_refl. vt G5. }
    eapply T_J' with (A := Elc (kT i) (tV 14) (tV 12)) (a := transp (Elc (kT i) (tV 15) (tV 0)) tRefl (tV 11)) (b := tV 1)
      (s := TS) (i := i); [exact HA5 | exact Ht5 | | | vt G5 | sj].
    + pose proof (twf_cons _ _ _ G5 HA5) as G6.
      assert (HId : tty (Elc (kT i) (tV 14) (tV 12) :: tId (Elc (kT i) (tV 13) (tV 11)) (transp (Elc (kT i) (tV 14) (tV 0)) tRefl (tV 10)) (tV 0)
                     :: Elc (kT i) (tV 12) (tV 10) :: Asq :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 10) (tV 8) (tV 6) (tV 7) (tV 5)) (tInl (tV 0)) (tV 3)
                     :: EIdA (kT i) (tV 9) (tV 7) (tV 5) :: D10 (kT i))
                  (tId (twk (Elc (kT i) (tV 14) (tV 12))) (twk (transp (Elc (kT i) (tV 15) (tV 0)) tRefl (tV 11))) (tV 0)) (tSort (TU i))).
      { eapply T_id; [eapply T_wk'; [exact HA5 | exact HA5 | reflexivity] | eapply T_wk'; [exact Ht5 | exact HA5 | reflexivity] | vt G6]. }
      ext G6 G7. apply (ty_F2 _ (kT i) (tV 16)); vt G7.
    + sj. eapply T_conv; [vt G5 |].
      apply (eq_F2 _ (kT i) (tV 14)); [vt G5 | apply E_refl; vt G5 |].
      apply E_sym. apply (transp_refl _ (kT i) (tV 14) (tV 12) (tV 11)); [exact G5 | vt G5 ..].
Qed.

Lemma ty_COEgen kA : tty (D10 kA) (COEgen kA) (tApp2 (tV 8) (tV 5) (tV 4)).
Proof.
  pose proof (wfD10 kA) as H10.
  destruct kA as [i|i|].  (* DROPG-MANUAL *)
  1-2: rewrite COEgen_eq by congruence;
    eapply T_app' with (A := Elv (kT (lvl _)) (idC _ (tV 9) (tV 7) (tV 5) (tV 6) (tV 4)) (tV 3) (tV 2))
                       (B := tApp2 (tV 9) (tV 6) (tV 5)); [| vt H10 | sj];
    (eapply T_case' with (A := EIdA _ (tV 9) (tV 7) (tV 5)) (B := tUnit) (s := TS) (i := lvl _);
      [ apply ty_EIdA; [exact H10 | vt H10 ..] | apply T_unitU, H10 | rewrite <- EIdTy_A; apply ty_CM | | apply ty_CR
      | rewrite <- EIdTy_A; vt H10 | unfold CM; sj ]).
  - apply ty_coeL_T.
  - apply ty_coeL_G.
  - cbn [COEgen coeV]. eapply T_conv; [vt H10 |].
    apply (eq_F2 _ kP (tV 9)); [vt H10 | apply unit_eq; vt H10 | apply unit_eq; vt H10].
Qed.

Section InstCoe.
  Context (kA : kind) (Γ : list ttm) (X F xe xc ye yc ee ce ve w : ttm) (HG : twf Γ)
    (HX : tty Γ X (codeTy kA)) (HF : tty Γ F (FT1 kA X))
    (Hxe : tty Γ xe (Ele kA X)) (Hye : tty Γ ye (Ele kA X)) (Hxc : tty Γ xc (Elc kA X xe)) (Hyc : tty Γ yc (Elc kA X ye))
    (Hee : tty Γ ee (EIdTy kA X xe ye)) (Hce : tty Γ ce tUnit)
    (Hve : tty Γ ve (Elv (kT (lvl kA)) (idC kA X xe ye xc yc) ee ce)) (Hw : tty Γ w (tApp2 F xe xc)).

  Lemma sbs_D10 : sbs (sl [w; ve; ce; ee; yc; ye; xc; xe; F; X]) Γ (D10 kA).
  Proof.
    unfold D10. repeat apply sbs_scons; try apply sbs_nil; try exact HG.
    all: lazymatch goal with |- tty _ ?t _ =>
      first [ constr_eq t X; sj; exact HX | constr_eq t F; revert HF; unfold FT1; sj; auto
            | constr_eq t xe; sj; exact Hxe | constr_eq t ye; sj; exact Hye
            | constr_eq t xc; sj; exact Hxc | constr_eq t yc; sj; exact Hyc
            | constr_eq t ee; sj; exact Hee | constr_eq t ce; sj; exact Hce
            | constr_eq t ve; sj; exact Hve | constr_eq t w; sj; exact Hw ] end.
  Qed.

  Lemma ty_COE : tty Γ (tsubst (sl [w; ve; ce; ee; yc; ye; xc; xe; F; X]) (COEgen kA)) (tApp2 F ye yc).
  Proof. pose proof (subst_ty _ _ _ _ _ HG sbs_D10 (ty_COEgen kA)) as H. revert H. sj. auto. Qed.
End InstCoe.

(** ** The family of validity propositions of [v] along [P] *)

Lemma coeF_inst k T a b e c vv :
  tinst2 (Elv k (tren (upr (upr evc)) T) (tren (plus 2) a) (tren (plus 2) b)) e c = Elv k (tinst3 (tren evc T) e c vv) a b.
Proof.
  unfold tinst2, tinst3. rewrite Elv_sub. f_equal.
  - rewrite !tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity.
  - rewrite tsubst_tren. apply tsubst_id_ext. intros; reflexivity.
  - rewrite tsubst_tren. apply tsubst_id_ext. intros; reflexivity.
Qed.

Lemma twk2_plus2 T : twk (twk T) = tren (plus 2) T.
Proof. unfold twk. rewrite tren_tren. reflexivity. Qed.

(** The constancy premise relates the erased codes of [P] at any two points. *)
Lemma coe_code q G A P x y kA k : Pwfq q G -> Vty q G A kA ->
  Ptyeq (fctx G A kA) (Syntax.wk P) (ren (Syntax.upr S) P) k ->
  tty (ctxE G) (E x) (Ele kA (E A)) -> tty (ctxE G) (E y) (Ele kA (E A)) ->
  teq (ctxE G) (E (inst1 P x)) (E (inst1 P y)) (codeTy k).
Proof.
  intros HW VA Hc Ex Ey. eapply E_trans; [exact (inst_code q G A P kA k x HW VA Hc Ex) |].
  apply E_sym. exact (inst_code q G A P kA k y HW VA Hc Ey).
Qed.

Section CoeF.
  Context (q : nat) (G : ctx) (A P x v : tm) (kA k : kind) (Hq2 : 2 <= q) (HW : Pwfq q G) (VA : Vty q G A kA)
    (VP : Vty q (evar A kA :: G) P k) (Hcst : Ptyeq (fctx G A kA) (Syntax.wk P) (ren (Syntax.upr S) P) k)
    (Ex : tty (ctxE G) (E x) (Ele kA (E A)))
    (Ev0 : tty (ctxE G) (E v) (Ele k (E (inst1 P x))))
    (Cv0 : tty (ctxC G) (C v) (Elc k (Ec (inst1 P x)) (Ec v))).

  Let Γ := ctxV G.
  Let Γx := Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ.
  Let body := Elv k (tren (upr (upr evc)) (C P)) (tren (plus 2) (Ev v)) (tren (plus 2) (Cv v)).

  Lemma cf_wf : twf Γ. Proof. destruct HW as (_ & _ & H & _). exact (H Hq2). Qed.
  Lemma cf_C : twf (ctxC G). Proof. destruct HW as (_ & H & _). apply H. lia. Qed.
  Lemma cf_EA : tty Γ (Ev A) (codeTy kA). Proof. apply eV_code; [exact cf_wf | exact (proj1 VA)]. Qed.
  Lemma cf_Gx : twf Γx. Proof. apply twf_extC; [exact cf_wf | exact cf_EA]. Qed.

  Lemma ty_coeF_body : tty Γx body (tSort TS).
  Proof.
    pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof HW1 as (_ & HwC1 & _). specialize (HwC1 ltac:(lia)).
    pose proof VP as [EP CP]. specialize (CP Hq2).
    set (EB3 := tren (upr (upr evc)) (Ec P)).
    assert (HB' : tty Γx EB3 (codeTy k)).
    { eapply ty_ren'; [exact cf_Gx | apply rok_V_bind | exact (eC_code (evar A kA :: G) P k HwC1 EP) | apply codeTy_ren]. }
    assert (HCB' : tty Γx (tren (upr (upr evc)) (C P)) (PredTy k EB3)).
    { eapply ty_ren'; [exact cf_Gx | apply rok_V_bind | exact CP | apply PredTy_ren]. }
    assert (Hc' : teq Γx EB3 (twk (twk (Ev (tfall kA k A P)))) (codeTy k)).
    { pose proof (eq_ren _ _ _ _ _ _ cf_Gx (rok_V_bind G A kA) (cst_C q G A kA P k ltac:(lia) HW VA Hcst)) as R.
      rewrite codeTy_ren, !sh_wk, Cv_Ec in R. exact R. }
    pose proof (inst_code q G A P kA k x HW VA Hcst Ex) as Hcode.
    pose proof (proj2 (embVE _ cf_wf) _ _ _ Hcode) as HcodeV. rewrite codeTy_ren in HcodeV. fold (Ev (inst1 P x)) (Ev (tfall kA k A P)) in HcodeV.
    pose proof (eq_ren _ _ _ _ _ _ cf_Gx (rok_plus2 _ _ _) HcodeV) as HcodeV2. rewrite codeTy_ren in HcodeV2.
    assert (E2 : teq Γx EB3 (tren (plus 2) (Ev (inst1 P x))) (codeTy k)).
    { eapply E_trans; [exact Hc' |]. rewrite twk2_plus2. apply E_sym. exact HcodeV2. }
    pose proof (eV_ty G _ _ _ cf_wf Ev0) as HEv. pose proof (vC_ty G _ _ _ cf_wf Cv0) as HCv.
    assert (X2 : tty Γx (tren (plus 2) (Ev v)) (Ele k (tren (plus 2) (Ev (inst1 P x))))).
    { eapply ty_ren'; [exact cf_Gx | apply rok_plus2 | exact HEv | apply Ele_ren]. }
    assert (Y2 : tty Γx (tren (plus 2) (Cv v)) (Elc k (tren (plus 2) (Ev (inst1 P x))) (tren (plus 2) (Ev v)))).
    { eapply ty_ren'; [exact cf_Gx | apply rok_plus2 | exact HCv | apply Elc_ren]. }
    apply (ty_Elv _ _ EB3); [exact cf_Gx | exact HB' | exact HCB' | |].
    - eapply T_conv; [exact X2 | apply (eq_Ele _ _ _ _ cf_Gx), E_sym, E2].
    - eapply T_conv; [exact Y2 | apply eq_Elc; [exact cf_Gx | apply E_sym, E2 | apply E_refl, X2]].
  Qed.

  Lemma ty_coeF : tty Γ (coeF k (tren (upr (upr evc)) (C P)) (Ev v) (Cv v)) (FT1 kA (Ev A)).
  Proof.
    unfold coeF, FT1. pose proof cf_EA as HEA.
    assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact cf_wf | exact HEA]).
    assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; [exact cf_wf | exact HEA]).
    assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
    { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEA | exact HAs] | apply ty_v0E; [exact cf_wf | exact HEA]]. }
    eapply T_lam; [exact HAs |]. eapply T_lam; [exact HAc |]. exact ty_coeF_body.
  Qed.

  Lemma coeF_beta a c : tty Γ a (Ele kA (Ev A)) -> tty Γ c (Elc kA (Ev A) a) ->
    teq Γ (tApp2 (coeF k (tren (upr (upr evc)) (C P)) (Ev v) (Cv v)) a c)
          (Elv k (tinst3 (Cv P) a c tTt) (Ev v) (Cv v)) (tSort TS).
  Proof.
    intros Ha Hc. pose proof cf_EA as HEA.
    assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact cf_wf | exact HEA]).
    assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; [exact cf_wf | exact HEA]).
    assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
    { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEA | exact HAs] | apply ty_v0E; [exact cf_wf | exact HEA]]. }
    pose proof (eq_beta2 Γ _ _ _ (tSort TS) a c _ _ cf_wf HAs HAc ty_coeF_body Ha ltac:(rewrite inst_Elc_wk; exact Hc)) as H.
    unfold coeF. unfold body in H. rewrite (coeF_inst _ _ _ _ _ _ tTt) in H. exact H.
  Qed.
End CoeF.

Lemma tinst3_V T a c vv vv' : tinst3 (Cv T) a c vv = tinst3 (Cv T) a c vv'.
Proof. unfold tinst3, Cv. rewrite !tsubst_tren. apply tsubst_ext. intros n. destruct n as [|[|n]]; reflexivity. Qed.

(** ** The three layers of [coe] *)

Lemma coe_body q G A P x y e v kA k : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) P k ->
  Ptyeq (fctx G A kA) (Syntax.wk P) (ren (Syntax.upr S) P) k ->
  Tbody q G x A kA -> Tbody q G y A kA -> Tbody q G e (tid kA A x y) (kT (lvl kA)) -> Tbody q G v (inst1 P x) k ->
  Tbody q G (tcoe kA k A P x y e v) (inst1 P y) k.
Proof.
  intros HW VA VP Hcst (_ & Ex & Cx & Vx) (_ & Ey & Cy & Vy) (_ & Ee & Ce & Ve) (_ & Ev0 & Cv0 & Vv).
  pose proof HW as (HwE & HwC & HwV & _).
  pose proof (coe_code q G A P x y kA k HW VA Hcst Ex Ey) as Hxy.
  split; [eapply Vty_inst1; eauto |]. cbn [E C].
  split; [eapply T_conv; [exact Ev0 | apply (eq_Ele _ _ _ _ HwE), Hxy] | split].
  - intros Hq1. specialize (Cv0 Hq1). specialize (HwC Hq1).
    pose proof (proj2 (embC _ HwC) _ _ _ Hxy) as HcC. rewrite codeTy_ren in HcC.
    eapply T_conv; [exact Cv0 | apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Ev0]]].
  - intros Hq2. assert (Hq1 : 1 <= q) by lia. specialize (HwV Hq2). specialize (HwC Hq1).
    specialize (Cx Hq1). specialize (Cy Hq1). specialize (Ce Hq1). specialize (Cv0 Hq1). specialize (Ve Hq2). specialize (Vv Hq2).
    pose proof VA as [EA CA]. specialize (CA Hq2).
    pose proof (embV G HwV) as [EmV _].
    assert (HEA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
    assert (HEx : tty (ctxV G) (Ev x) (Ele kA (Ev A))) by (apply eV_ty; auto).
    assert (HEy : tty (ctxV G) (Ev y) (Ele kA (Ev A))) by (apply eV_ty; auto).
    assert (HEe0 : tty (ctxV G) (Ev e) (Ele (kT (lvl kA)) (idE kA (Ev A) (Ev x) (Ev y)))) by (rewrite <- Ev_id; apply eV_ty; auto).
    assert (HEe : tty (ctxV G) (Ev e) (EIdTy kA (Ev A) (Ev x) (Ev y))) by (eapply T_conv; [exact HEe0 | apply eq_Ele_idE; auto]).
    assert (HCx : tty (ctxV G) (Cv x) (Elc kA (Ev A) (Ev x))) by (pose proof (EmV _ _ Cx) as H; rewrite Elc_ren, !Cv_Ec in H; exact H).
    assert (HCy : tty (ctxV G) (Cv y) (Elc kA (Ev A) (Ev y))) by (pose proof (EmV _ _ Cy) as H; rewrite Elc_ren, !Cv_Ec in H; exact H).
    assert (HCe0 : tty (ctxV G) (Cv e) (Elc (kT (lvl kA)) (idE kA (Ev A) (Ev x) (Ev y)) (Ev e)))
      by (pose proof (EmV _ _ Ce) as H; rewrite Elc_ren, !Cv_Ec, Ev_id in H; exact H).
    assert (HCe : tty (ctxV G) (Cv e) tUnit) by (eapply T_conv; [exact HCe0 | apply eq_Elc_idE; auto]).
    pose proof Ve as Ve'. rewrite Cv_id in Ve'.
    pose proof (ty_coeF q G A P x v kA k Hq2 HW VA VP Hcst Ex Ev0 Cv0) as HF.
    assert (Hw : tty (ctxV G) (V v) (tApp2 (coeF k (tren (upr (upr evc)) (C P)) (Ev v) (Cv v)) (Ev x) (Cv x))).
    { eapply T_conv; [exact Vv |]. rewrite Cv_inst1. apply E_sym.
      rewrite (tinst3_V _ _ _ (V x) tTt).
      exact (coeF_beta q G A P x v kA k Hq2 HW VA VP Hcst Ex Ev0 Cv0 _ _ HEx HCx). }
    pose proof (ty_COE kA (ctxV G) _ _ _ _ _ _ _ _ _ _ HwV HEA HF HEx HEy HCx HCy HEe HCe Ve' Hw) as H.
    cbn [V]. eapply T_conv; [exact H |].
    change (Ev (tcoe kA k A P x y e v)) with (Ev v). change (Cv (tcoe kA k A P x y e v)) with (Cv v).
    rewrite Cv_inst1, (tinst3_V _ _ _ (V y) tTt).
    exact (coeF_beta q G A P x v kA k Hq2 HW VA VP Hcst Ex Ev0 Cv0 _ _ HEy HCy).
Qed.

Lemma s_coe G A P x y e v kA k :
  Pisty G A kA -> Pisty (evar A kA :: G) P k ->
  Ptyeq (erestr :: elock Msharp :: evar (Syntax.wk A) kA :: evar A kA :: G) (Syntax.wk P) (ren (Syntax.upr S) P) k ->
  Ptyp G x A kA -> Ptyp G y A kA -> Ptyp G e (tid kA A x y) (kT (lvl kA)) -> Ptyp G v (inst1 P x) k ->
  Ptyp G (tcoe kA k A P x y e v) (inst1 P y) k.
Proof.
  intros IHA IHP IHc IHx IHy IHe IHv q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (IHP q Hq (Pwfq_ext _ _ _ _ HW VA)) as VP.
  apply coe_body; auto.
Qed.

Lemma s_coe_irr G A P x y e v kA k :
  Pisty (erestr :: elock Msharp :: G) A kA -> Pisty (evar A kA :: erestr :: elock Msharp :: G) P k ->
  Ptyeq (erestr :: elock Msharp :: evar (Syntax.wk A) kA :: evar A kA :: erestr :: elock Msharp :: G)
    (Syntax.wk P) (ren (Syntax.upr S) P) k ->
  Ptyp (erestr :: elock Msharp :: G) x A kA -> Ptyp (erestr :: elock Msharp :: G) y A kA ->
  Ptyp (erestr :: elock Msharp :: G) e (tid kA A x y) (kT (lvl kA)) ->
  Ptyp (erestr :: elock Msharp :: G) v (inst1 P x) k ->
  Ptmeq (erestr :: elock Msharp :: G) (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros IHA IHP IHc IHx IHy IHe IHv q Hq HW.
  destruct (s_coe _ _ _ _ _ _ _ _ _ IHA IHP IHc IHx IHy IHe IHv q Hq HW) as (VPy & E1 & C1 & _).
  cbn [E C] in E1, C1.
  split; [exact VPy | split; [split; [exact E1 | split; [exact E1 | apply E_refl, E1]] |]].
  intros Hq1. split; [exact (C1 Hq1) | split; [exact (C1 Hq1) | apply E_refl, (C1 Hq1)]].
Qed.

Lemma s_cong_coe G A A' P P' x x' y y' e e' v v' kA k :
  Ptyeq G A A' kA -> Ptyeq (evar A kA :: G) P P' k ->
  Ptyeq (erestr :: elock Msharp :: evar (Syntax.wk A) kA :: evar A kA :: G) (Syntax.wk P) (ren (Syntax.upr S) P) k ->
  Ptyeq (erestr :: elock Msharp :: evar (Syntax.wk A') kA :: evar A' kA :: G) (Syntax.wk P') (ren (Syntax.upr S) P') k ->
  Ptmeq G x x' A kA -> Ptmeq G y y' A kA -> Ptmeq G e e' (tid kA A x y) (kT (lvl kA)) ->
  Ptmeq G v v' (inst1 P x) k ->
  Ptmeq G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k.
Proof.
  intros IHA IHP IHc IHc' IHx IHy IHe IHv q Hq HW.
  destruct (IHA q Hq HW) as (VA & _).
  destruct (IHP q Hq (Pwfq_ext _ _ _ _ HW VA)) as (VP & _).
  destruct (IHx q Hq HW) as (_ & (Ex & _) & Cx). destruct (IHy q Hq HW) as (_ & (Ey & _) & Cy).
  destruct (IHv q Hq HW) as (_ & (Ev1 & Ev2 & Evq) & Cv).
  pose proof HW as (HwE & HwC & _).
  pose proof (coe_code q G A P x y kA k HW VA IHc Ex Ey) as Hxy.
  pose proof (eq_Ele _ _ _ _ HwE Hxy) as HxyE.
  split; [eapply Vty_inst1; [exact HW | exact VA | exact VP | exact Ey | intros Hq1; exact (proj1 (Cy Hq1))] |].
  cbn [E C]. split; [split; [eapply T_conv; [exact Ev1 | exact HxyE] | split; [eapply T_conv; [exact Ev2 | exact HxyE] | eapply E_conv; [exact Evq | exact HxyE]]] |].
  intros Hq1. destruct (Cv Hq1) as (C1 & C2 & Cq). specialize (HwC Hq1).
  pose proof (proj2 (embC _ HwC) _ _ _ Hxy) as HcC. rewrite codeTy_ren in HcC.
  assert (Hc1 : teq (ctxC G) (Elc k (Ec (inst1 P x)) (Ec v)) (Elc k (Ec (inst1 P y)) (Ec v)) (tSort (TU (lvl k))))
    by (apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Ev1]]).
  assert (Hc2 : teq (ctxC G) (Elc k (Ec (inst1 P x)) (Ec v')) (Elc k (Ec (inst1 P y)) (Ec v')) (tSort (TU (lvl k))))
    by (apply eq_Elc; [exact HwC | exact HcC | apply E_refl, eC_ty; [exact HwC | exact Ev2]]).
  split; [eapply T_conv; [exact C1 | exact Hc1] | split; [eapply T_conv; [exact C2 | exact Hc2] | eapply E_conv; [exact Cq | exact Hc1]]].
Qed.

(* degho-done *)
