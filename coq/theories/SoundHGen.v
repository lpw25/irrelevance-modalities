(** * Soundness of [H]: the generic terms.

    [H] is interpreted as [J] over [♭○A] (whose erased and contracted
    components are those of [A], and whose identity codes do not use the
    validity predicate of the type), with the motive at the fixed endpoint
    [a] only and the base case a single value at [a]: the target [J] is
    based. As for [J] (see [SoundJ]), each layer is an instance of a generic
    term (see [Translation]), typed once here in a closed context of
    variables:
    - erased: [e, b, u, f, a, X], with the motive [f] over [y] and a path
      from [a] to [y], and the base case [u : f a refl];
    - contracted: [hu, e, b, u, f, a, X], with [hu] the contracted part of
      the base case;
    - validity: [ku, F, ve, vb, va, hu, ce, cb, ca, e, b, u, f, a, PA, X],
      with [F] the family of validity predicates of the motive over the
      three components of [y] and of the path, and [ku] the validity of the
      base case. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundCongJ.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** The erased layer *)

(** The type of the motive at [a], and of the base case. *)
Definition FH kA kB X a := tPi (Ele kA X) (tPi (EIdTy kA (twk X) (twk a) (tV 0)) (codeTy kB)).
Definition UT kA kB f a := Ele kB (tApp2 f a (tInl (REFL kA))).

Definition DHE kA kB := [EIdTy kA (tV 4) (tV 3) (tV 0); Ele kA (tV 3); UT kA kB (tV 0) (tV 1); FH kA kB (tV 1) (tV 0);
                         Ele kA (tV 0); codeTy kA].

Ltac sj_extra ::= unfold DHE, FH, UT, REFL; rewrite ?EIdA_sub, ?EIdA_ren, ?HE_sub, ?HE_ren, ?HC_sub, ?HC_ren.

Lemma FH_ren kA kB X a r : tren r (FH kA kB X a) = FH kA kB (tren r X) (tren r a).
Proof. unfold FH. cbn [tren]. rewrite Ele_ren, EIdTy_ren, codeTy_ren. cbn [tren]. rewrite !sh_wk. reflexivity. Qed.
Lemma FH_sub kA kB X a s : tsubst s (FH kA kB X a) = FH kA kB (tsubst s X) (tsubst s a).
Proof. unfold FH. cbn [tsubst]. rewrite Ele_sub, EIdTy_sub, codeTy_sub. cbn [tsubst]. rewrite !ss_wk. reflexivity. Qed.
Lemma UT_ren kA kB f a r : tren r (UT kA kB f a) = UT kA kB (tren r f) (tren r a).
Proof. unfold UT, REFL. rewrite Ele_ren. unfold tApp2. cbn [tren]. rewrite ifT_ren. reflexivity. Qed.
Lemma UT_sub kA kB f a s : tsubst s (UT kA kB f a) = UT kA kB (tsubst s f) (tsubst s a).
Proof. unfold UT, REFL. rewrite Ele_sub. unfold tApp2. cbn [tsubst]. rewrite ifT_sub. reflexivity. Qed.

Lemma ty_f2app kA kB Γ X a f y p : tty Γ f (FH kA kB X a) -> tty Γ y (Ele kA X) -> tty Γ p (EIdTy kA X a y) ->
  tty Γ (tApp2 f y p) (codeTy kB).
Proof.
  intros Hf Hy Hp. eapply T_app2; [exact Hf | exact Hy | | unfold tinst2; apply codeTy_sub].
  unfold tinst. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite !tsubst_id. exact Hp.
Qed.

Lemma eq_f2app kA kB Γ X a f y y' p p' : tty Γ f (FH kA kB X a) -> teq Γ y y' (Ele kA X) -> teq Γ p p' (EIdTy kA X a y) ->
  teq Γ (tApp2 f y p) (tApp2 f y' p') (codeTy kB).
Proof.
  intros Hf Hy Hp. unfold FH in Hf. unfold tApp2. eapply C_app'; [eapply C_app'; [apply E_refl, Hf | exact Hy | reflexivity] | |].
  - unfold tinst. cbn [tsubst]. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite !tsubst_id. exact Hp.
  - unfold tinst. rewrite !codeTy_sub. reflexivity.
Qed.

Lemma ty_FH kA kB Γ X a : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> exists s, tty Γ (FH kA kB X a) (tSort s).
Proof.
  intros HG HX Ha. assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
  assert (X1 : tty (Ele kA X :: Γ) (twk X) (codeTy kA)) by (eapply ty_wkcode; [exact HX | apply ty_Ele; auto]).
  assert (a1 : tty (Ele kA X :: Γ) (twk a) (Ele kA (twk X))) by (eapply T_wk'; [exact Ha | apply ty_Ele; auto | unfold twk; apply Ele_ren]).
  assert (HI : tty (Ele kA X :: Γ) (EIdTy kA (twk X) (twk a) (tV 0)) (tSort (TU (lvl kA))))
    by (apply ty_EIdTy; [exact G1 | exact X1 | exact a1 | apply ty_v0E; auto]).
  eexists. unfold FH. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [exact HI |].
  apply ty_codeTy. eapply twf_cons; [exact G1 | exact HI].
Qed.

Lemma ty_UT kA kB Γ X a f : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ f (FH kA kB X a) ->
  tty Γ (UT kA kB f a) (tSort (TU (lvl kB))).
Proof.
  intros HG HX Ha Hf. unfold UT. apply ty_Ele; [exact HG |]. eapply ty_f2app; [exact Hf | exact Ha |].
  apply ty_refl_E; auto.
Qed.

Lemma wfDHE kA kB : twf (DHE kA kB).
Proof.
  pose proof (wfE0 kA) as H0.
  assert (H1 : twf [Ele kA (tV 0); codeTy kA]) by (apply twf_extE; [exact H0 | eapply T_var'; [exact H0 | sj]]).
  assert (H2 : twf [FH kA kB (tV 1) (tV 0); Ele kA (tV 0); codeTy kA]).
  { destruct (ty_FH kA kB _ (tV 1) (tV 0) H1 ltac:(eapply T_var'; [exact H1 | sj]) ltac:(eapply T_var'; [exact H1 | sj])) as [s Hs].
    eapply twf_cons; [exact H1 | exact Hs]. }
  assert (H3 : twf [UT kA kB (tV 0) (tV 1); FH kA kB (tV 1) (tV 0); Ele kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H2 |]. apply (ty_UT kA kB _ (tV 2)); [exact H2 | eapply T_var'; [exact H2 | sj] ..]. }
  assert (H4 : twf [Ele kA (tV 3); UT kA kB (tV 0) (tV 1); FH kA kB (tV 1) (tV 0); Ele kA (tV 0); codeTy kA]).
  { apply twf_extE; [exact H3 | eapply T_var'; [exact H3 | sj]]. }
  eapply twf_cons; [exact H4 |]. apply ty_EIdTy; [exact H4 | eapply T_var'; [exact H4 | sj] ..].
Qed.

Definition HEP kB := Ele kB (tApp2 (tV 4) (tV 2) (tV 0)).
Definition HEL kA kB := if isT kA then tJ (Ele kB (tApp2 (tV 6) (tV 1) (tInl (tV 0)))) (tV 3) (tV 0) else tV 3.
Definition HER kB := erre kB (tApp2 (tV 4) (tV 2) (tInr (tV 0))).
Lemma HEgen_eq kA kB : HEgen kA kB = tCase (HEP kB) (HEL kA kB) (HER kB) (tV 0). Proof. reflexivity. Qed.

Ltac vt G := eapply T_var'; [exact G | sj].

(** The components of the case of [HEgen]. *)
Lemma ty_HE_parts kA kB :
  tty (DHE kA kB) (EIdA kA (tV 5) (tV 4) (tV 1)) (tSort (TU (lvl kA))) /\
  tty (tSum (EIdA kA (tV 5) (tV 4) (tV 1)) tUnit :: DHE kA kB) (HEP kB) (tSort (TU (lvl kB))) /\
  tty (EIdA kA (tV 5) (tV 4) (tV 1) :: DHE kA kB) (HEL kA kB) (tsubst sinl (HEP kB)) /\
  tty (tUnit :: DHE kA kB) (HER kB) (tsubst sinr (HEP kB)).
Proof.
  pose proof (wfDHE kA kB) as H6.
  assert (HA : tty (DHE kA kB) (EIdA kA (tV 5) (tV 4) (tV 1)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H6 | vt H6 ..]).
  assert (G7 : twf (tSum (EIdA kA (tV 5) (tV 4) (tV 1)) tUnit :: DHE kA kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; [exact HA | apply T_unitU, H6]]).
  assert (GL : twf (EIdA kA (tV 5) (tV 4) (tV 1) :: DHE kA kB)) by (eapply twf_cons; [exact H6 | exact HA]).
  assert (GR : twf (tUnit :: DHE kA kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
  split; [exact HA | split; [| split]].
  - unfold HEP. apply ty_Ele; [exact G7 |].
    apply (ty_f2app kA kB _ (tV 6) (tV 5)); [vt G7 | vt G7 |]. rewrite EIdTy_A. vt G7.
  - unfold HEL, HEP. destruct kA as [i|]; cbn [isT EIdA] in *.
    + (* relevant [A]: J on the erased path *)
      assert (HA1 : tty (tId (Ele (kT i) (tV 5)) (tV 4) (tV 1) :: DHE (kT i) kB) (Ele (kT i) (tV 6)) (tSort (TU i))).
      { apply (ty_Ele _ (kT i)); [exact GL | vt GL]. }
      assert (Ha1 : tty (tId (Ele (kT i) (tV 5)) (tV 4) (tV 1) :: DHE (kT i) kB) (tV 5) (Ele (kT i) (tV 6))) by vt GL.
      assert (GJ1 : twf (Ele (kT i) (tV 6) :: tId (Ele (kT i) (tV 5)) (tV 4) (tV 1) :: DHE (kT i) kB)) by (eapply twf_cons; [exact GL | exact HA1]).
      assert (GJ : twf (tId (twk (Ele (kT i) (tV 6))) (twk (tV 5)) (tV 0) :: Ele (kT i) (tV 6) :: tId (Ele (kT i) (tV 5)) (tV 4) (tV 1) :: DHE (kT i) kB)).
      { eapply twf_cons; [exact GJ1 |]. eapply T_id; [eapply T_wk'; [exact HA1 | exact HA1 | reflexivity] |
          eapply T_wk'; [exact Ha1 | exact HA1 | reflexivity] | vt GJ1]. }
      eapply T_J' with (A := Ele (kT i) (tV 6)) (a := tV 5) (b := tV 2) (s := TU (lvl kB)) (i := i).
      * exact HA1.
      * exact Ha1.
      * apply ty_Ele; [exact GJ |]. apply (ty_f2app (kT i) kB _ (tV 8) (tV 7)); [vt GJ | vt GJ |].
        cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [vt GJ | apply T_unitU, GJ].
      * vt GL.
      * vt GL.
      * sj.
    + (* propositional [A]: the endpoints agree by unit-η *)
      sj. assert (Hu : tty (tUnit :: DHE kP kB) (tV 0) tUnit) by vt GL.
      eapply T_conv; [vt GL |]. apply eq_Ele; [exact GL |].
      apply (eq_f2app kP kB _ (tV 6) (tV 5)); [vt GL | cbn [Ele]; apply unit_eq; vt GL |].
      cbn [EIdTy]. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GL | exact Hu] | apply T_unit, GL].
  - replace (tsubst sinr (HEP kB)) with (Ele kB (tApp2 (tV 4) (tV 2) (tInr (tV 0)))) by (unfold HEP; sj).
    unfold HER. apply ty_erre; [exact GR |]. apply (ty_f2app kA kB _ (tV 6) (tV 5)); [vt GR | vt GR |].
    rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt GR |]. apply ty_EIdA; [exact GR | vt GR ..].
Qed.

Lemma ty_HEgen kA kB : tty (DHE kA kB) (HEgen kA kB) (Ele kB (tApp2 (tV 3) (tV 1) (tV 0))).
Proof.
  destruct (ty_HE_parts kA kB) as (H1 & H2 & H3 & H4). pose proof (wfDHE kA kB) as H6.
  rewrite HEgen_eq. eapply T_case'; [exact H1 | apply T_unitU, H6 | exact H2 | exact H3 | exact H4 | | unfold HEP; sj].
  rewrite <- EIdTy_A. vt H6.
Qed.

(** ** Instances of the erased layer *)

Section InstHE.
  Context (kA kB : kind) (Γ : list ttm) (X f u a b : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Ha : tty Γ a (Ele kA X)) (Hf : tty Γ f (FH kA kB X a)) (Hu : tty Γ u (UT kA kB f a)) (Hb : tty Γ b (Ele kA X)).

  Lemma sbs_DHE e : tty Γ e (EIdTy kA X a b) -> sbs (sl [e; b; u; f; a; X]) Γ (DHE kA kB).
  Proof.
    intros He. unfold DHE, FH, UT in *.
    repeat apply sbs_scons; try apply sbs_nil; try exact HG; sj; assumption.
  Qed.

  Lemma HE_sl e : HE kA kB f u a b e = tsubst (sl [e; b; u; f; a; X]) (HEgen kA kB).
  Proof. unfold HE. eapply clb_subst; [apply clb_HEgen |]. intros [|[|[|[|[|n]]]]] Hn; try reflexivity; lia. Qed.

  Lemma ty_HE e : tty Γ e (EIdTy kA X a b) -> tty Γ (HE kA kB f u a b e) (Ele kB (tApp2 f b e)).
  Proof.
    intros He. rewrite HE_sl. pose proof (subst_ty _ _ _ _ _ HG (sbs_DHE e He) (ty_HEgen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Lemma HE_inl c : tty Γ c (EIdA kA X a b) ->
    teq Γ (HE kA kB f u a b (tInl c)) (tinst (tsubst (ups (sl [tInl c; b; u; f; a; X])) (HEL kA kB)) c)
          (Ele kB (tApp2 f b (tInl c))).
  Proof.
    intros Hc.
    assert (He : tty Γ (tInl c) (EIdTy kA X a b)).
    { rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [exact Hc | apply T_unitU, HG]. }
    pose proof (sbs_DHE _ He) as Hs.
    destruct (ty_HE_parts kA kB) as (H1 & H2 & H3 & H4).
    rewrite HE_sl, HEgen_eq. cbn [tsubst sl scons].
    replace (Ele kB (tApp2 f b (tInl c))) with (tinst (tsubst (ups (sl [tInl c; b; u; f; a; X])) (HEP kB)) (tInl c))
      by (unfold HEP; sj).
    eapply case_inl_inst; [exact HG | exact Hs | exact H1 | apply T_unitU, (wfDHE kA kB) | exact H2 | exact H3 | exact H4 |].
    rewrite EIdA_sub. sj. exact Hc.
  Qed.
End InstHE.

Lemma HE_beta kA kB Γ X f u a : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ f (FH kA kB X a) ->
  tty Γ u (UT kA kB f a) -> teq Γ (HE kA kB f u a a (tInl (REFL kA))) u (Ele kB (tApp2 f a (tInl (REFL kA)))).
Proof.
  intros HG HX Ha Hf Hu.
  eapply E_trans; [eapply HE_inl; [exact HG | exact HX | exact Ha | exact Hf | exact Hu | exact Ha |] |].
  { destruct kA; cbn [EIdA REFL isT]; [apply T_refl, Ha | apply T_tt, HG]. }
  destruct kA as [i|]; unfold HEL; cbn [isT REFL]; sjx; [| apply E_refl, Hu].
  assert (HA : tty Γ (Ele (kT i) X) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); auto).
  assert (G1 : twf (Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HId : tty (Ele (kT i) X :: Γ) (tId (twk (Ele (kT i) X)) (twk a) (tV 0)) (tSort (TU i))).
  { eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity] | eapply T_wk'; [exact Ha | exact HA | reflexivity] |
      eapply T_var'; [exact G1 | reflexivity]]. }
  assert (G2 : twf (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (Hf2 := wk2_ty _ _ _ _ _ G2 Hf). unfold twk in Hf2. rewrite !FH_ren in Hf2.
  eapply E_conv; [eapply E_J_beta with (A := Ele (kT i) X) (a := a) (s := TU (lvl kB)) (i := i) |].
  - exact HA.
  - exact Ha.
  - apply ty_Ele; [exact G2 |]. apply (ty_f2app (kT i) kB _ (tren S (tren S X)) (tren S (tren S a))); [exact Hf2 | eapply T_var'; [exact G2 | sjy] |].
    cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact G2 | sjy] | apply T_unitU, G2].
  - sjx. exact Hu.
  - sjx. apply E_refl, (ty_UT (kT i) kB _ X); auto.
Qed.

(** ** The contracted layer *)

Definition HUT kA kB f u a := Elc kB (tApp2 f a (tInl (REFL kA))) u.
Definition DHC kA kB := HUT kA kB (tV 3) (tV 2) (tV 4) :: DHE kA kB.

Ltac sj_extra ::= unfold DHE, DHC, FH, UT, HUT, REFL; rewrite ?EIdA_sub, ?EIdA_ren, ?HE_sub, ?HE_ren, ?HC_sub, ?HC_ren.

Lemma HUT_ren kA kB f u a r : tren r (HUT kA kB f u a) = HUT kA kB (tren r f) (tren r u) (tren r a).
Proof. unfold HUT, REFL. rewrite Elc_ren. unfold tApp2. cbn [tren]. rewrite ifT_ren. reflexivity. Qed.
Lemma HUT_sub kA kB f u a s : tsubst s (HUT kA kB f u a) = HUT kA kB (tsubst s f) (tsubst s u) (tsubst s a).
Proof. unfold HUT, REFL. rewrite Elc_sub. unfold tApp2. cbn [tsubst]. rewrite ifT_sub. reflexivity. Qed.

Lemma ty_HUT kA kB Γ X a f u : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ f (FH kA kB X a) ->
  tty Γ u (UT kA kB f a) -> tty Γ (HUT kA kB f u a) (tSort (TU (lvl kB))).
Proof.
  intros HG HX Ha Hf Hu. unfold HUT. apply ty_Elc; [exact HG | | exact Hu].
  eapply ty_f2app; [exact Hf | exact Ha |]. apply ty_refl_E; auto.
Qed.

Lemma wfDHC kA kB : twf (DHC kA kB).
Proof.
  pose proof (wfDHE kA kB) as H6. eapply twf_cons; [exact H6 |].
  apply (ty_HUT kA kB _ (tV 5)); [exact H6 | vt H6 ..].
Qed.

Definition HCP kA kB := Elc kB (tApp2 (tV 5) (tV 3) (tV 0)) (HE kA kB (tV 5) (tV 4) (tV 6) (tV 3) (tV 0)).
Definition HCL kA kB :=
  if isT kA then
    tJ (Elc kB (tApp2 (tV 7) (tV 1) (tInl (tV 0))) (HE kA kB (tV 7) (tV 6) (tV 8) (tV 1) (tInl (tV 0)))) (tV 1) (tV 0)
  else tV 1.
Definition HCR kA kB := errc kB (tApp2 (tV 5) (tV 3) (tInr (tV 0))) (HE kA kB (tV 5) (tV 4) (tV 6) (tV 3) (tInr (tV 0))).
Lemma HCgen_eq kA kB : HCgen kA kB = tCase (HCP kA kB) (HCL kA kB) (HCR kA kB) (tV 1). Proof. reflexivity. Qed.

Lemma ty_HC_parts kA kB :
  tty (DHC kA kB) (EIdA kA (tV 6) (tV 5) (tV 2)) (tSort (TU (lvl kA))) /\
  tty (tSum (EIdA kA (tV 6) (tV 5) (tV 2)) tUnit :: DHC kA kB) (HCP kA kB) (tSort (TU (lvl kB))) /\
  tty (EIdA kA (tV 6) (tV 5) (tV 2) :: DHC kA kB) (HCL kA kB) (tsubst sinl (HCP kA kB)) /\
  tty (tUnit :: DHC kA kB) (HCR kA kB) (tsubst sinr (HCP kA kB)).
Proof.
  pose proof (wfDHC kA kB) as H8.
  assert (HA : tty (DHC kA kB) (EIdA kA (tV 6) (tV 5) (tV 2)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H8 | vt H8 ..]).
  assert (G9 : twf (tSum (EIdA kA (tV 6) (tV 5) (tV 2)) tUnit :: DHC kA kB)) by (eapply twf_cons; [exact H8 | apply T_sumU; [exact HA | apply T_unitU, H8]]).
  assert (GL : twf (EIdA kA (tV 6) (tV 5) (tV 2) :: DHC kA kB)) by (eapply twf_cons; [exact H8 | exact HA]).
  assert (GR : twf (tUnit :: DHC kA kB)) by (eapply twf_cons; [exact H8 | apply T_unit, H8]).
  (* the variables X, a, f, u, b one binder down *)
  assert (V1 : forall Z, twf (Z :: DHC kA kB) ->
      tty (Z :: DHC kA kB) (tV 7) (codeTy kA) /\ tty (Z :: DHC kA kB) (tV 6) (Ele kA (tV 7)) /\
      tty (Z :: DHC kA kB) (tV 5) (FH kA kB (tV 7) (tV 6)) /\ tty (Z :: DHC kA kB) (tV 4) (UT kA kB (tV 5) (tV 6)) /\
      tty (Z :: DHC kA kB) (tV 3) (Ele kA (tV 7))).
  { intros Z HZ. repeat split; vt HZ. }
  split; [exact HA | split; [| split]].
  - destruct (V1 _ G9) as (HX & Ha & Hf & Hu & Hb).
    assert (Hz : tty (tSum (EIdA kA (tV 6) (tV 5) (tV 2)) tUnit :: DHC kA kB) (tV 0) (EIdTy kA (tV 7) (tV 6) (tV 3))).
    { rewrite EIdTy_A. vt G9. }
    unfold HCP. apply ty_Elc; [exact G9 | eapply ty_f2app; eauto | eapply ty_HE; eauto].
  - destruct (V1 _ GL) as (HX & Ha & Hf & Hu & Hb).
    assert (Hh : tty (EIdA kA (tV 6) (tV 5) (tV 2) :: DHC kA kB) (tV 1) (Elc kB (tApp2 (tV 5) (tV 6) (tInl (REFL kA))) (tV 4)))
      by vt GL.
    unfold HCL, HCP. destruct kA as [i|]; cbn [isT REFL] in *.
    + (* relevant [A]: J on the erased path *)
      assert (HA1 : tty (EIdA (kT i) (tV 6) (tV 5) (tV 2) :: DHC (kT i) kB) (Ele (kT i) (tV 7)) (tSort (TU i))).
      { apply (ty_Ele _ (kT i)); [exact GL | exact HX]. }
      assert (GJ1 : twf (Ele (kT i) (tV 7) :: EIdA (kT i) (tV 6) (tV 5) (tV 2) :: DHC (kT i) kB)) by (eapply twf_cons; [exact GL | exact HA1]).
      assert (GJ : twf (tId (twk (Ele (kT i) (tV 7))) (twk (tV 6)) (tV 0) :: Ele (kT i) (tV 7) :: EIdA (kT i) (tV 6) (tV 5) (tV 2) :: DHC (kT i) kB)).
      { eapply twf_cons; [exact GJ1 |]. eapply T_id; [eapply T_wk'; [exact HA1 | exact HA1 | reflexivity] |
          eapply T_wk'; [exact Ha | exact HA1 | reflexivity] | vt GJ1]. }
      eapply T_J' with (A := Ele (kT i) (tV 7)) (a := tV 6) (b := tV 3) (s := TU (lvl kB)) (i := i).
      * exact HA1.
      * exact Ha.
      * assert (Hq : tty (tId (twk (Ele (kT i) (tV 7))) (twk (tV 6)) (tV 0) :: Ele (kT i) (tV 7) :: EIdA (kT i) (tV 6) (tV 5) (tV 2) :: DHC (kT i) kB)
                       (tInl (tV 0)) (EIdTy (kT i) (tV 9) (tV 8) (tV 1))).
        { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [vt GJ | apply T_unitU, GJ]. }
        apply ty_Elc; [exact GJ | eapply ty_f2app | eapply ty_HE]; try exact Hq; try exact GJ; vt GJ.
      * sj. eapply T_conv; [exact Hh |]. apply eq_Elc; [exact GL | apply E_refl; eapply ty_f2app; [exact Hf | exact Ha |] |].
        { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [apply T_refl, Ha | apply T_unitU, GL]. }
        apply E_sym. exact (HE_beta (kT i) kB _ _ _ _ _ GL HX Ha Hf Hu).
      * vt GL.
      * sj.
    + sj. eapply T_conv; [exact Hh |].
      assert (Hq : tty (EIdA _ (tV 6) (tV 5) (tV 2) :: DHC _ kB) (tV 0) tUnit) by vt GL.
      lazymatch type of Hq with tty ?G0 _ _ =>
        assert (Hc : teq G0 (tApp2 (tV 5) (tV 6) (tInl tTt)) (tApp2 (tV 5) (tV 3) (tInl (tV 0))) (codeTy kB)) end.
      { apply (eq_f2app kP kB _ (tV 7) (tV 6)); [exact Hf | cbn [Ele]; apply unit_eq; [exact Ha | exact Hb] |].
        cbn [EIdTy]. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GL | exact Hq] | apply T_unit, GL]. }
      apply eq_Elc; [exact GL | exact Hc |].
      pose proof (HE_inl _ kB _ _ _ _ _ _ GL HX Ha Hf Hu Hb (tV 0) Hq) as Hi. unfold HEL in Hi. cbn [isT] in Hi. revert Hi. sjx. intros Hi.
      apply E_sym. eapply E_conv; [exact Hi | apply E_sym, eq_Ele; [exact GL | exact Hc]].
  - destruct (V1 _ GR) as (HX & Ha & Hf & Hu & Hb).
    assert (Hz : tty (tUnit :: DHC kA kB) (tInr (tV 0)) (EIdTy kA (tV 7) (tV 6) (tV 3))).
    { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt GR |]. apply ty_EIdA; [exact GR | vt GR ..]. }
    unfold HCR. replace (tsubst sinr (HCP kA kB)) with (Elc kB (tApp2 (tV 5) (tV 3) (tInr (tV 0))) (HE kA kB (tV 5) (tV 4) (tV 6) (tV 3) (tInr (tV 0))))
      by (unfold HCP; sj).
    apply ty_errc; [exact GR | eapply ty_f2app; eauto | eapply ty_HE; eauto].
Qed.

Lemma ty_HCgen kA kB : tty (DHC kA kB) (HCgen kA kB)
  (Elc kB (tApp2 (tV 4) (tV 2) (tV 1)) (HE kA kB (tV 4) (tV 3) (tV 5) (tV 2) (tV 1))).
Proof.
  destruct (ty_HC_parts kA kB) as (H1 & H2 & H3 & H4). pose proof (wfDHC kA kB) as H8.
  rewrite HCgen_eq. eapply T_case'; [exact H1 | apply T_unitU, H8 | exact H2 | exact H3 | exact H4 | | unfold HCP; sj].
  rewrite <- EIdTy_A. vt H8.
Qed.

Section InstHC.
  Context (kA kB : kind) (Γ : list ttm) (X f u a b hu : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Ha : tty Γ a (Ele kA X)) (Hf : tty Γ f (FH kA kB X a)) (Hu : tty Γ u (UT kA kB f a)) (Hb : tty Γ b (Ele kA X))
    (Hhu : tty Γ hu (HUT kA kB f u a)).

  Lemma sbs_DHC e : tty Γ e (EIdTy kA X a b) -> sbs (sl [hu; e; b; u; f; a; X]) Γ (DHC kA kB).
  Proof.
    intros He. pose proof (sbs_DHE kA kB Γ X f u a b HG HX Ha Hf Hu Hb e He) as Hs.
    unfold DHC. apply sbs_scons; [exact HG | exact Hs |]. unfold HUT in *. sj. exact Hhu.
  Qed.

  Lemma HC_sl e : HC kA kB f u a b e hu = tsubst (sl [hu; e; b; u; f; a; X]) (HCgen kA kB).
  Proof. unfold HC. eapply clb_subst; [apply clb_HCgen |]. intros n Hn. do 6 (destruct n as [|n]; [reflexivity |]). lia. Qed.

  Lemma ty_HC e : tty Γ e (EIdTy kA X a b) ->
    tty Γ (HC kA kB f u a b e hu) (Elc kB (tApp2 f b e) (HE kA kB f u a b e)).
  Proof.
    intros He. rewrite HC_sl. pose proof (subst_ty _ _ _ _ _ HG (sbs_DHC e He) (ty_HCgen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Lemma HC_inl c : tty Γ c (EIdA kA X a b) ->
    teq Γ (HC kA kB f u a b (tInl c) hu) (tinst (tsubst (ups (sl [hu; tInl c; b; u; f; a; X])) (HCL kA kB)) c)
          (Elc kB (tApp2 f b (tInl c)) (HE kA kB f u a b (tInl c))).
  Proof.
    intros Hc.
    assert (He : tty Γ (tInl c) (EIdTy kA X a b)).
    { rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [exact Hc | apply T_unitU, HG]. }
    pose proof (sbs_DHC _ He) as Hs.
    destruct (ty_HC_parts kA kB) as (H1 & H2 & H3 & H4).
    rewrite HC_sl, HCgen_eq. cbn [tsubst sl scons].
    replace (Elc kB (tApp2 f b (tInl c)) (HE kA kB f u a b (tInl c)))
      with (tinst (tsubst (ups (sl [hu; tInl c; b; u; f; a; X])) (HCP kA kB)) (tInl c)) by (unfold HCP; sj).
    eapply case_inl_inst; [exact HG | exact Hs | exact H1 | apply T_unitU, (wfDHC kA kB) | exact H2 | exact H3 | exact H4 |].
    rewrite EIdA_sub. sj. exact Hc.
  Qed.
End InstHC.

Lemma HC_beta kA kB Γ X f u a hu : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ f (FH kA kB X a) ->
  tty Γ u (UT kA kB f a) -> tty Γ hu (HUT kA kB f u a) ->
  teq Γ (HC kA kB f u a a (tInl (REFL kA)) hu) hu
        (Elc kB (tApp2 f a (tInl (REFL kA))) (HE kA kB f u a a (tInl (REFL kA)))).
Proof.
  intros HG HX Ha Hf Hu Hhu.
  assert (Hcode : tty Γ (tApp2 f a (tInl (REFL kA))) (codeTy kB)) by (eapply ty_f2app; [exact Hf | exact Ha | apply ty_refl_E; auto]).
  assert (Hd : tty Γ hu (Elc kB (tApp2 f a (tInl (REFL kA))) (HE kA kB f u a a (tInl (REFL kA))))).
  { eapply T_conv; [exact Hhu | apply eq_Elc; [exact HG | apply E_refl, Hcode | apply E_sym, (HE_beta kA kB Γ X f u a HG HX Ha Hf Hu)]]. }
  eapply E_trans; [eapply HC_inl; [exact HG | exact HX | exact Ha | exact Hf | exact Hu | exact Ha | exact Hhu |] |].
  { destruct kA; cbn [EIdA REFL isT]; [apply T_refl, Ha | apply T_tt, HG]. }
  destruct kA as [i|]; unfold HCL; cbn [isT REFL] in *; sjx; [| apply E_refl, Hd].
  assert (HA : tty Γ (Ele (kT i) X) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); auto).
  assert (G1 : twf (Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HId : tty (Ele (kT i) X :: Γ) (tId (twk (Ele (kT i) X)) (twk a) (tV 0)) (tSort (TU i))).
  { eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity] | eapply T_wk'; [exact Ha | exact HA | reflexivity] |
      eapply T_var'; [exact G1 | reflexivity]]. }
  assert (G2 : twf (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HX2 := wk2_ty _ _ _ _ _ G2 HX). assert (Hf2 := wk2_ty _ _ _ _ _ G2 Hf). assert (Hu2 := wk2_ty _ _ _ _ _ G2 Hu).
  assert (Ha2 := wk2_ty _ _ _ _ _ G2 Ha).
  unfold twk in HX2, Hf2, Hu2, Ha2. rewrite !FH_ren in Hf2. rewrite !UT_ren in Hu2. rewrite !Ele_ren in Ha2. rewrite !codeTy_ren in HX2.
  assert (Hy : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (tV 1) (Ele (kT i) (tren S (tren S X))))
    by (eapply T_var'; [exact G2 | sjy]).
  assert (Hq : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (tInl (tV 0))
                 (EIdTy (kT i) (tren S (tren S X)) (tren S (tren S a)) (tV 1))).
  { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact G2 | sjy] | apply T_unitU, G2]. }
  eapply E_conv; [eapply E_J_beta with (A := Ele (kT i) X) (a := a) (s := TU (lvl kB)) (i := i) |].
  - exact HA.
  - exact Ha.
  - apply ty_Elc; [exact G2 | eapply ty_f2app | eapply ty_HE]; eauto.
  - sjx. exact Hd.
  - sjx. apply E_refl, ty_Elc; [exact HG | exact Hcode | eapply ty_HE; eauto]. exact (ty_refl_E Γ (kT i) X a HG HX Ha).
Qed.

(** ** The validity layer *)

(** The family of validity predicates of the motive, over the three
    components of [y] and of the path from [a] to [y]. *)
Definition FvH kA kB X PA a ca f :=
  tPi (Ele kA X) (tPi (Elc kA (tren (plus 1) X) (tV 0)) (tPi (Elv kA (tren (plus 2) PA) (tV 1) (tV 0))
  (tPi (EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2)) (tPi tUnit
  (tPi (Elv (kT (lvl kA)) (idC kA (tren (plus 5) X) (tren (plus 5) a) (tV 4) (tren (plus 5) ca) (tV 3)) (tV 1) (tV 0))
       (PredTy kB (tApp2 (tren (plus 6) f) (tV 5) (tV 2)))))))).

(** The type of the validity of the base case. *)
Definition KuT kA kB a ca va u hu F := Elv kB (tApp6 F a ca va (tInl (REFL kA)) tTt (REFLV kA)) u hu.

Lemma FvH_ren kA kB X PA a ca f r : tren r (FvH kA kB X PA a ca f) = FvH kA kB (tren r X) (tren r PA) (tren r a) (tren r ca) (tren r f).
Proof. unfold FvH. sjy. Qed.
Lemma KuT_ren kA kB a ca va u hu F r :
  tren r (KuT kA kB a ca va u hu F) = KuT kA kB (tren r a) (tren r ca) (tren r va) (tren r u) (tren r hu) (tren r F).
Proof. unfold KuT, REFL, REFLV. rewrite Elv_ren. unfold tApp6. cbn [tren]. destruct kA; reflexivity. Qed.

Lemma ty_F6app Γ kA kB X PA a ca f F ye yc yv pe pc pv : tty Γ F (FvH kA kB X PA a ca f) ->
  tty Γ ye (Ele kA X) -> tty Γ yc (Elc kA X ye) -> tty Γ yv (Elv kA PA ye yc) ->
  tty Γ pe (EIdTy kA X a ye) -> tty Γ pc tUnit -> tty Γ pv (Elv (kT (lvl kA)) (idC kA X a ye ca yc) pe pc) ->
  tty Γ (tApp6 F ye yc yv pe pc pv) (PredTy kB (tApp2 f ye pe)).
Proof.
  intros HF H1 H2 H3 H4 H5 H6. unfold tApp6.
  do 5 (eapply T_app'; [| shelve | shelve]). eapply T_app'; [exact HF | exact H1 | reflexivity].
  Unshelve.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: unfold FvH; nrm; unfold Translation.plus; cbn [Nat.add]; nrm; try assumption.
Qed.

Lemma eq_F6app Γ kA kB X PA a ca f F ye yc yv pe pc pv ye' yc' yv' pe' pc' pv' : tty Γ F (FvH kA kB X PA a ca f) ->
  teq Γ ye ye' (Ele kA X) -> teq Γ yc yc' (Elc kA X ye) -> teq Γ yv yv' (Elv kA PA ye yc) ->
  teq Γ pe pe' (EIdTy kA X a ye) -> teq Γ pc pc' tUnit -> teq Γ pv pv' (Elv (kT (lvl kA)) (idC kA X a ye ca yc) pe pc) ->
  teq Γ (tApp6 F ye yc yv pe pc pv) (tApp6 F ye' yc' yv' pe' pc' pv') (PredTy kB (tApp2 f ye pe)).
Proof.
  intros HF H1 H2 H3 H4 H5 H6. unfold tApp6.
  do 5 (eapply C_app'; [| shelve | shelve]). eapply C_app'; [apply E_refl, HF | exact H1 | reflexivity].
  Unshelve.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: unfold FvH; nrm; unfold Translation.plus; cbn [Nat.add]; nrm; try assumption.
Qed.

Lemma twf_cons' A Γ : twf Γ -> (twf Γ -> exists s, tty Γ A (tSort s)) -> twf (A :: Γ).
Proof. intros HG H. destruct (H HG) as [s Hs]. eapply twf_cons; [exact HG | exact Hs]. Qed.

Lemma ty_FvH kA kB Γ X PA a ca f : twf Γ -> tty Γ X (codeTy kA) -> tty Γ PA (PredTy kA X) -> tty Γ a (Ele kA X) ->
  tty Γ ca (Elc kA X a) -> tty Γ f (FH kA kB X a) -> exists s, tty Γ (FvH kA kB X PA a ca f) (tSort s).
Proof.
  intros HG HX HP Ha Hca Hf.
  assert (Xn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) X) (codeTy kA))
    by (intros n Δ HD Hr; rewrite <- (codeTy_ren (plus n)); eapply ty_ren; eauto).
  assert (Pn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) PA) (PredTy kA (tren (plus n) X)))
    by (intros n Δ HD Hr; rewrite <- PredTy_ren; eapply ty_ren; eauto).
  assert (An : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) a) (Ele kA (tren (plus n) X)))
    by (intros n Δ HD Hr; rewrite <- Ele_ren; eapply ty_ren; eauto).
  assert (Cn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) ca) (Elc kA (tren (plus n) X) (tren (plus n) a)))
    by (intros n Δ HD Hr; rewrite <- Elc_ren; eapply ty_ren; eauto).
  assert (Fn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) f) (FH kA kB (tren (plus n) X) (tren (plus n) a)))
    by (intros n Δ HD Hr; rewrite <- FH_ren; eapply ty_ren; eauto).
  assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
  assert (G2 : twf (Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)).
  { eapply twf_cons; [exact G1 | apply ty_Elc; [exact G1 | apply Xn; [exact G1 | rokp] | eapply T_var'; [exact G1 | sjy]]]. }
  assert (G3 : twf (Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)).
  { eapply twf_cons; [exact G2 | apply (ty_Elv _ _ (tren (plus 2) X)); [exact G2 | apply Xn; [exact G2 | rokp] | apply Pn; [exact G2 | rokp] |
      eapply T_var'; [exact G2 | sjy] | eapply T_var'; [exact G2 | sjy]]]. }
  assert (HI : tty (Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)
                 (EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2)) (tSort (TU (lvl kA)))).
  { apply ty_EIdTy; [exact G3 | apply Xn; [exact G3 | rokp] | apply An; [exact G3 | rokp] | eapply T_var'; [exact G3 | sjy]]. }
  assert (G4 : twf (EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2) :: Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ))
    by (eapply twf_cons; eauto).
  assert (G5 : twf (tUnit :: EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2) :: Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ))
    by (eapply twf_cons; [exact G4 | apply T_unit, G4]).
  assert (HV : tty (tUnit :: EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2) :: Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)
                 (Elv (kT (lvl kA)) (idC kA (tren (plus 5) X) (tren (plus 5) a) (tV 4) (tren (plus 5) ca) (tV 3)) (tV 1) (tV 0)) (tSort TS)).
  { apply ty_idV; [exact G5 | apply Xn; [exact G5 | rokp] | apply An; [exact G5 | rokp] | eapply T_var'; [exact G5 | sjy] |
      apply Cn; [exact G5 | rokp] | eapply T_var'; [exact G5 | sjy] .. ]. }
  assert (G6 : twf (Elv (kT (lvl kA)) (idC kA (tren (plus 5) X) (tren (plus 5) a) (tV 4) (tren (plus 5) ca) (tV 3)) (tV 1) (tV 0) :: tUnit :: EIdTy kA (tren (plus 3) X) (tren (plus 3) a) (tV 2) :: Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ))
    by (eapply twf_cons; eauto).
  eexists. unfold FvH. eapply T_pi; [apply ty_Ele; auto |].
  eapply T_pi; [apply ty_Elc; [exact G1 | apply Xn; [exact G1 | rokp] | eapply T_var'; [exact G1 | sjy]] |].
  eapply T_pi; [apply (ty_Elv _ _ (tren (plus 2) X)); [exact G2 | apply Xn; [exact G2 | rokp] | apply Pn; [exact G2 | rokp] |
      eapply T_var'; [exact G2 | sjy] | eapply T_var'; [exact G2 | sjy]] |].
  eapply T_pi; [exact HI |]. eapply T_pi; [apply T_unit, G4 |]. eapply T_pi; [exact HV |].
  apply ty_PredTy; [exact G6 |]. eapply ty_f2app; [apply Fn; [exact G6 | rokp] | eapply T_var'; [exact G6 | sjy] |].
  eapply T_var'; [exact G6 | sjy].
Qed.

Lemma ty_KuT kA kB Γ X PA a ca va f u hu F : twf Γ -> tty Γ X (codeTy kA) -> tty Γ PA (PredTy kA X) ->
  tty Γ a (Ele kA X) -> tty Γ ca (Elc kA X a) -> tty Γ va (Elv kA PA a ca) -> tty Γ f (FH kA kB X a) ->
  tty Γ u (UT kA kB f a) -> tty Γ hu (HUT kA kB f u a) -> tty Γ F (FvH kA kB X PA a ca f) ->
  tty Γ (KuT kA kB a ca va u hu F) (tSort TS).
Proof.
  intros HG HX HP Ha Hca Hva Hf Hu Hhu HF. unfold KuT.
  apply (ty_Elv _ _ (tApp2 f a (tInl (REFL kA)))); [exact HG | eapply ty_f2app; [exact Hf | exact Ha | apply ty_refl_E; auto] | | exact Hu | exact Hhu].
  eapply ty_F6app; [exact HF | exact Ha | exact Hca | exact Hva | apply ty_refl_E; auto | apply T_tt, HG |].
  apply ty_REFLV; auto.
Qed.

Definition DHV kA kB :=
  [KuT kA kB (tV 12) (tV 7) (tV 3) (tV 10) (tV 4) (tV 0);
   FvH kA kB (tV 13) (tV 12) (tV 11) (tV 6) (tV 10);
   Elv (kT (lvl kA)) (idC kA (tV 12) (tV 10) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3);
   Elv kA (tV 10) (tV 6) (tV 3);
   Elv kA (tV 9) (tV 8) (tV 3);
   HUT kA kB (tV 6) (tV 5) (tV 7);
   tUnit;
   Elc kA (tV 7) (tV 2);
   Elc kA (tV 6) (tV 4);
   EIdTy kA (tV 5) (tV 3) (tV 0);
   Ele kA (tV 4);
   UT kA kB (tV 0) (tV 1);
   FH kA kB (tV 2) (tV 0);
   Ele kA (tV 1);
   PredTy kA (tV 0);
   codeTy kA].

Lemma REFLV_ren kA r : tren r (REFLV kA) = REFLV kA. Proof. destruct kA; reflexivity. Qed.

Ltac sj_extra ::= unfold DHE, DHC, DHV, FH, UT, HUT, FvH, KuT, REFL, tApp6;
  rewrite ?EIdA_sub, ?EIdA_ren, ?HE_sub, ?HE_ren, ?HC_sub, ?HC_ren, ?REFLV_sub, ?REFLV_ren.

Lemma wfDHV kA kB : twf (DHV kA kB).
Proof.
  unfold DHV. repeat (apply twf_cons'; [| intros HD]); [apply twf_nil | ..].
  - eexists. apply ty_codeTy, HD.
  - eexists. apply ty_PredTy; [exact HD | eapply T_var'; [exact HD | sjy]].
  - eexists. apply ty_Ele; [exact HD | eapply T_var'; [exact HD | sjy]].
  - apply ty_FH; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply (ty_UT _ _ _ (tV 3)); [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply ty_Ele; [exact HD | eapply T_var'; [exact HD | sjy]].
  - eexists. apply ty_EIdTy; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply ty_Elc; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply ty_Elc; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply T_unit, HD.
  - eexists. apply (ty_HUT _ _ _ (tV 9)); [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply (ty_Elv _ _ (tV 10)); [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply (ty_Elv _ _ (tV 11)); [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply ty_idV; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - apply ty_FvH; [exact HD | eapply T_var'; [exact HD | sjy] ..].
  - eexists. apply (ty_KuT _ _ _ (tV 14) (tV 13) (tV 12) (tV 7) (tV 3) (tV 11) (tV 10) (tV 4) (tV 0)); [exact HD | eapply T_var'; [exact HD | sjy] ..].
Qed.

(** ** The generic validity term, in parts *)

Definition HVM (kA kB : kind) : ttm :=
  tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7))
      (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tV 1) (tV 8) (tV 0))
              (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tV 1))
              (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tV 1) (tV 7))).
Definition HVL (kA kB : kind) : ttm :=
  match kA with
  | kT _ =>
    tLam (tSqE
      (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
              (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)))
              (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)) (tV 7)))
      (tApp3
         (tJ (tPi (Elc kA (tV 20) (tV 1))
               (tPi (tId (Elc kA (tV 21) (tV 2)) (transp (Elc kA (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0))
                 (tPi (Elv kA (tV 21) (tV 3) (tV 1))
                   (Elv kB (tApp6 (tV 9) (tV 4) (tV 2) (tV 0) (tInl (tV 3)) (tV 14) (tSqI (tV 1)))
                           (HE kA kB (tV 20) (tV 19) (tV 21) (tV 4) (tInl (tV 3)))
                           (HC kA kB (tV 20) (tV 19) (tV 21) (tV 4) (tInl (tV 3)) (tV 13))))))
             (tLam (tLam (tJ
                (tPi (Elv kA (tV 21) (tV 20) (tV 1))
                   (Elv kB (tApp6 (tV 9) (tV 21) (tV 2) (tV 0) (tInl tRefl) (tV 14) (tSqI (tV 1)))
                           (HE kA kB (tV 20) (tV 19) (tV 21) (tV 21) (tInl tRefl))
                           (HC kA kB (tV 20) (tV 19) (tV 21) (tV 21) (tInl tRefl) (tV 13))))
                (tLam (tV 6))
                (tV 0))))
             (tV 2))
         (tV 10) (tV 0) (tV 6))
      (tV 0))
  | kP => tLam (tV 2)
  end.
Definition HVR (kA kB : kind) : ttm :=
  tLam (tBotE
    (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
            (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)))
            (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)) (tV 7)))
    (tV 0)).
Lemma HVgen_eq kA kB : HVgen kA kB = tApp (tCase (HVM kA kB) (HVL kA kB) (HVR kA kB) (tV 9)) (tV 2).
Proof. reflexivity. Qed.

Lemma ty_HVM kA kB : tty (tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB) (HVM kA kB) (tSort TS).
Proof.
  pose proof (wfDHV kA kB) as H16.
  assert (HA : tty (DHV kA kB) (EIdA kA (tV 15) (tV 13) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  assert (G1 : twf (tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB))
    by (eapply twf_cons; [exact H16 | apply T_sumU; [exact HA | apply T_unitU, H16]]).
  assert (Hz : tty (tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB) (tV 0) (EIdTy kA (tV 16) (tV 14) (tV 11))).
  { rewrite EIdTy_A. vt G1. }
  assert (HD : tty (tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB)
                 (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | exact Hz | vt G1]. }
  assert (G2 : twf (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)
                    :: tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB)) by (eapply twf_cons; eauto).
  assert (Hz2 : tty (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)
                    :: tSum (EIdA kA (tV 15) (tV 13) (tV 10)) tUnit :: DHV kA kB) (tV 1) (EIdTy kA (tV 17) (tV 15) (tV 12))).
  { rewrite EIdTy_A. vt G2. }
  unfold HVM. eapply T_piS; [exact HD |].
  apply (ty_Elv _ _ (tApp2 (tV 14) (tV 12) (tV 1))).
  - exact G2.
  - apply (ty_f2app kA kB _ (tV 17) (tV 15)); [vt G2 | vt G2 | exact Hz2].
  - apply (ty_F6app _ kA kB (tV 17) (tV 16) (tV 15) (tV 10) (tV 14)); [vt G2 | vt G2 | vt G2 | vt G2 | exact Hz2 | vt G2 | vt G2].
  - apply (ty_HE kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
  - apply (ty_HC kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
Qed.

Lemma ty_HVR kA kB : tty (tUnit :: DHV kA kB) (HVR kA kB) (tsubst sinr (HVM kA kB)).
Proof.
  pose proof (wfDHV kA kB) as H16.
  assert (G1 : twf (tUnit :: DHV kA kB)) by (eapply twf_cons; [exact H16 | apply T_unit, H16]).
  assert (HA : tty (tUnit :: DHV kA kB) (EIdA kA (tV 16) (tV 14) (tV 11)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact G1 | vt G1 ..]).
  assert (Hz : tty (tUnit :: DHV kA kB) (tInr (tV 0)) (EIdTy kA (tV 16) (tV 14) (tV 11))).
  { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt G1 | exact HA]. }
  assert (HD : tty (tUnit :: DHV kA kB) (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | exact Hz | vt G1]. }
  assert (G2 : twf ((Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) :: tUnit :: DHV kA kB)) by (eapply twf_cons; eauto).
  assert (Hz2 : tty ((Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) :: tUnit :: DHV kA kB) (tInr (tV 1)) (EIdTy kA (tV 17) (tV 15) (tV 12))).
  { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt G2 |]. apply ty_EIdA; [exact G2 | vt G2 ..]. }
  replace (tsubst sinr (HVM kA kB)) with (tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7))
     (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
             (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)))
             (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInr (tV 1)) (tV 7)))) by (unfold HVM; sj).
  unfold HVR. eapply T_lam; [exact HD |]. eapply T_botE.
  - apply (ty_Elv _ _ (tApp2 (tV 14) (tV 12) (tInr (tV 1)))).
    + exact G2.
    + apply (ty_f2app kA kB _ (tV 17) (tV 15)); [vt G2 | vt G2 | exact Hz2].
    + apply (ty_F6app _ kA kB (tV 17) (tV 16) (tV 15) (tV 10) (tV 14)); [vt G2 | vt G2 | vt G2 | vt G2 | exact Hz2 | vt G2 | vt G2].
    + apply (ty_HE kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
    + apply (ty_HC kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
  - eapply T_conv; [vt G2 |]. sj.
    apply (idC_inr _ kA (tV 17) (tV 15) (tV 12) (tV 10) (tV 9) (tV 8)); [exact G2 | vt G2 .. ].
Qed.

(** ** Propositional domains: the endpoints and paths agree by unit-η *)

Lemma ntH_Ele kA X : isT kA = false -> Ele kA X = tUnit. Proof. destruct kA; [discriminate | reflexivity]. Qed.
Lemma ntH_EIdA kA X a b : isT kA = false -> EIdA kA X a b = tUnit. Proof. destruct kA; [discriminate | reflexivity]. Qed.
Lemma ntH_EIdTy kA X a b : isT kA = false -> EIdTy kA X a b = tSum tUnit tUnit. Proof. destruct kA; [discriminate | reflexivity]. Qed.

Section NonTH.
  Context (kA kB : kind) (HnT : isT kA = false) (Γ : list ttm) (X f u a b q : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Ha : tty Γ a (Ele kA X)) (Hf : tty Γ f (FH kA kB X a)) (Hu : tty Γ u (UT kA kB f a)) (Hb : tty Γ b (Ele kA X))
    (Hq : tty Γ q tUnit).

  Lemma nth_code : teq Γ (tApp2 f a (tInl tTt)) (tApp2 f b (tInl q)) (codeTy kB).
  Proof.
    assert (Hab : teq Γ a b (Ele kA X)) by (rewrite (ntH_Ele kA X HnT); apply unit_eq; rewrite <- (ntH_Ele kA X HnT); assumption).
    apply (eq_f2app kA kB _ X a); [exact Hf | exact Hab |].
    rewrite (ntH_EIdTy kA X a a HnT). eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, HG | exact Hq] | apply T_unit, HG].
  Qed.

  Lemma nth_ty_q : tty Γ q (EIdA kA X a b). Proof. rewrite (ntH_EIdA kA X a b HnT). exact Hq. Qed.

  Lemma nth_HE : teq Γ u (HE kA kB f u a b (tInl q)) (Ele kB (tApp2 f a (tInl tTt))).
  Proof.
    pose proof (HE_inl kA kB Γ X f u a b HG HX Ha Hf Hu Hb q nth_ty_q) as H.
    replace (tinst (tsubst (ups (sl [tInl q; b; u; f; a; X])) (HEL kA kB)) q) with u in H
      by (unfold HEL; rewrite HnT; nrm).
    apply E_sym. eapply E_conv; [exact H | apply E_sym, eq_Ele; [exact HG | exact nth_code]].
  Qed.

  Context (hu : ttm) (Hhu : tty Γ hu (HUT kA kB f u a)).

  Lemma nth_HC : teq Γ hu (HC kA kB f u a b (tInl q) hu) (Elc kB (tApp2 f a (tInl tTt)) u).
  Proof.
    pose proof (HC_inl kA kB Γ X f u a b hu HG HX Ha Hf Hu Hb Hhu q nth_ty_q) as H.
    replace (tinst (tsubst (ups (sl [hu; tInl q; b; u; f; a; X])) (HCL kA kB)) q) with hu in H
      by (unfold HCL; rewrite HnT; nrm).
    apply E_sym. eapply E_conv; [exact H |]. apply E_sym, eq_Elc; [exact HG | exact nth_code | exact nth_HE].
  Qed.
End NonTH.

Lemma kP_branchH kB Γ X PA a ca f u hu F ku b cb ce va vb q pv : twf Γ -> tty Γ X (codeTy kP) -> tty Γ PA (PredTy kP X) ->
  tty Γ a (Ele kP X) -> tty Γ ca (Elc kP X a) -> tty Γ f (FH kP kB X a) -> tty Γ u (UT kP kB f a) ->
  tty Γ hu (HUT kP kB f u a) -> tty Γ F (FvH kP kB X PA a ca f) -> tty Γ ku (KuT kP kB a ca va u hu F) ->
  tty Γ b (Ele kP X) -> tty Γ cb (Elc kP X b) -> tty Γ ce tUnit -> tty Γ va (Elv kP PA a ca) -> tty Γ vb (Elv kP PA b cb) ->
  tty Γ q tUnit -> tty Γ pv (Elv (kT (lvl kP)) (idC kP X a b ca cb) (tInl q) ce) ->
  tty Γ ku (Elv kB (tApp6 F b cb vb (tInl q) ce pv) (HE kP kB f u a b (tInl q)) (HC kP kB f u a b (tInl q) hu)).
Proof.
  intros HG HX HP Ha Hca Hf Hu Hhu HF Hku Hb Hcb Hce Hva Hvb Hq Hpv.
  eapply T_conv; [exact Hku |]. unfold KuT.
  apply (eq_Elv _ _ (tApp2 f a (tInl tTt))).
  - apply (eq_F6app _ kP kB X PA a ca f F); [exact HF | | | | | | ].
    + apply unit_eq; auto.
    + apply unit_eq; auto.
    + apply E_irr; [exact HP | exact Hva | exact Hvb].
    + cbn. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, HG | exact Hq] | apply T_unit, HG].
    + apply unit_eq; [apply T_tt, HG | exact Hce].
    + apply E_irr; [apply ty_idV; auto; [exact (ty_refl_E Γ kP X a HG HX Ha) | apply T_tt, HG] | apply (ty_REFLV kP); auto |].
      eapply T_conv; [exact Hpv |]. eapply E_trans; [apply idC_inl; auto |].
      apply E_sym. apply (idC_inl Γ kP X a a ca ca tTt); auto; apply T_tt, HG.
  - eapply nth_HE with (Γ := Γ) (X := X); auto.
  - eapply nth_HC with (Γ := Γ) (X := X); auto.
Qed.

Lemma HVM_inl kA kB : tsubst sinl (HVM kA kB) =
  tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7))
    (Elv kB (tApp6 (tV 3) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
            (HE kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)))
            (HC kA kB (tV 14) (tV 13) (tV 15) (tV 12) (tInl (tV 1)) (tV 7))).
Proof. unfold HVM. sj. Qed.

Lemma wf_inlH kA kB : twf (EIdA kA (tV 15) (tV 13) (tV 10) :: DHV kA kB) /\
  tty (EIdA kA (tV 15) (tV 13) (tV 10) :: DHV kA kB) (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)) (tSort TS).
Proof.
  pose proof (wfDHV kA kB) as H16.
  assert (HA : tty (DHV kA kB) (EIdA kA (tV 15) (tV 13) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  assert (G1 : twf (EIdA kA (tV 15) (tV 13) (tV 10) :: DHV kA kB)) by (eapply twf_cons; eauto).
  split; [exact G1 |]. apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | | vt G1].
  rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [vt G1 | apply T_unitU, G1].
Qed.

Lemma ty_HVL_P kB : tty (EIdA kP (tV 15) (tV 13) (tV 10) :: DHV kP kB) (HVL kP kB) (tsubst sinl (HVM kP kB)).
Proof.
  destruct (wf_inlH kP kB) as [G1 HD]. rewrite HVM_inl. unfold HVL.
  eapply T_lam; [exact HD |].
  assert (G2 : twf (Elv (kT (lvl kP)) (idC kP (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                    :: EIdA kP (tV 15) (tV 13) (tV 10) :: DHV kP kB)) by (eapply twf_cons; eauto).
  apply (kP_branchH kB _ (tV 17) (tV 16) (tV 15) (tV 10) (tV 14) (tV 13) (tV 7) (tV 3) (tV 2) (tV 12) (tV 9) (tV 8) (tV 6) (tV 5) (tV 1) (tV 0));
    [exact G2 | vt G2 ..].
Qed.

(** The contexts of the relevant [inl] branch: the erased path [q], the
    validity [pv] of the identity proof, the path [r] of contracted parts;
    then the motive of [J] on [q] (over [y], [p], [yc], [r'], [yv]), or its
    base case (over [yc'], [r'']) with the motive of [J] on [r''] (over
    [yc''], [s], [yv]) or its base case (over [yv]). *)
Local Notation QT i := (EIdA (kT i) (tV 15) (tV 13) (tV 10)).
Local Notation PVT i := (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 14) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)).
Local Notation RT i := (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9)).
Local Notation C2 i kB := (PVT i :: QT i :: DHV (kT i) kB).
Local Notation C3 i kB := (RT i :: C2 i kB).
Local Notation C4 i kB := (Ele (kT i) (tV 18) :: C3 i kB).
Local Notation C5 i kB := (tId (twk (Ele (kT i) (tV 18))) (twk (tV 16)) (tV 0) :: C4 i kB).
Local Notation C6 i kB := (Elc (kT i) (tV 20) (tV 1) :: C5 i kB).
Local Notation C7 i kB := (tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: C6 i kB).
Local Notation C8 i kB := (Elv (kT i) (tV 21) (tV 3) (tV 1) :: C7 i kB).
Local Notation B4 i kB := (Elc (kT i) (tV 18) (tV 16) :: C3 i kB).
Local Notation B5 i kB := (tId (Elc (kT i) (tV 19) (tV 17)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: B4 i kB).
Local Notation B6 i kB := (Elc (kT i) (tV 20) (tV 18) :: B5 i kB).
Local Notation B7 i kB := (tId (twk (Elc (kT i) (tV 20) (tV 18))) (twk (tV 13)) (tV 0) :: B6 i kB).
Local Notation B8 i kB := (Elv (kT i) (tV 21) (tV 20) (tV 1) :: B7 i kB).
Local Notation B6' i kB := (Elv (kT i) (tV 19) (tV 18) (tV 13) :: B5 i kB).

Lemma ty_HVL_T i kB : tty (QT i :: DHV (kT i) kB) (HVL (kT i) kB) (tsubst sinl (HVM (kT i) kB)).
Proof.
  destruct (wf_inlH (kT i) kB) as [G1 HD]. rewrite HVM_inl. unfold HVL.
  eapply T_lam; [exact HD |].
  assert (G2 : twf (C2 i kB)) by (eapply twf_cons; [exact G1 | exact HD]).
  assert (Hq : tty (C2 i kB) (tV 1) (tId (Ele (kT i) (tV 17)) (tV 15) (tV 12))) by vt G2.
  assert (Hq' : tty (C2 i kB) (tV 1) (EIdA (kT i) (tV 17) (tV 15) (tV 12))) by exact Hq.
  assert (HAt : tty (C2 i kB) (RT i) (tSort (TU i))).
  { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G2 | vt G2 | vt G2] | | vt G2].
    apply (ty_transp _ (kT i) (tV 17) (tV 15) (tV 12) (tV 1) (tV 10)); [exact G2 | vt G2 | vt G2 | vt G2 | exact Hq | vt G2]. }
  assert (Hpv : tty (C2 i kB) (tV 0) (tSq (RT i))).
  { eapply T_conv; [vt G2 |]. sj. change (tSq (RT i)) with (okI (kT i) (tV 17) (tV 12) (tV 10) (tV 9) (tV 1)).
    apply (idC_inl _ (kT i) (tV 17) (tV 15) (tV 12) (tV 10) (tV 9) (tV 8)); [exact G2 | vt G2 .. | exact Hq']. }
  assert (HinlC1 : tty (C2 i kB) (tInl (tV 1)) (EIdTy (kT i) (tV 17) (tV 15) (tV 12))).
  { cbn. eapply (T_inl _ _ _ _ i); [exact Hq | apply T_unitU, G2]. }
  eapply T_sqE with (A := RT i) (i := i); [exact HAt | | | exact Hpv].
  { apply (ty_Elv _ _ (tApp2 (tV 14) (tV 12) (tInl (tV 1)))); [exact G2 | | | |].
    - apply (ty_f2app (kT i) kB _ (tV 17) (tV 15)); [vt G2 | vt G2 | exact HinlC1].
    - apply (ty_F6app _ (kT i) kB (tV 17) (tV 16) (tV 15) (tV 10) (tV 14)); [vt G2 .. | exact HinlC1 | vt G2 | vt G2].
    - apply (ty_HE (kT i) kB _ (tV 17)); [exact G2 | vt G2 .. | exact HinlC1].
    - apply (ty_HC (kT i) kB _ (tV 17)); [exact G2 | vt G2 .. | exact HinlC1]. }
  assert (G3 : twf (C3 i kB)) by (eapply twf_cons; [exact G2 | exact HAt]).
  assert (Hinl3 : tty (C3 i kB) (tInl (tV 2)) (EIdTy (kT i) (tV 18) (tV 16) (tV 13))).
  { cbn. eapply (T_inl _ _ _ _ i); [vt G3 | apply T_unitU, G3]. }
  eapply T_conv with (A := Elv kB (tApp6 (tV 4) (tV 13) (tV 10) (tV 6) (tInl (tV 2)) (tV 9) (tSqI (tV 0)))
                         (HE (kT i) kB (tV 15) (tV 14) (tV 16) (tV 13) (tInl (tV 2)))
                         (HC (kT i) kB (tV 15) (tV 14) (tV 16) (tV 13) (tInl (tV 2)) (tV 8))) (s := TS).
  2: { sj. apply (eq_Elv _ _ (tApp2 (tV 15) (tV 13) (tInl (tV 2)))).
       - apply (eq_F6app _ (kT i) kB (tV 18) (tV 17) (tV 16) (tV 11) (tV 15)); [vt G3 | apply E_refl; vt G3 .. | apply E_refl, Hinl3 | apply E_refl; vt G3 |].
         apply E_irr; [apply ty_idV; [exact G3 | vt G3 .. | exact Hinl3 | vt G3] | | vt G3].
         eapply T_conv; [eapply T_sqI with (i := i); [vt G3 | eapply T_id; [apply (ty_Elc _ (kT i)); [exact G3 | vt G3 | vt G3] |
           apply (ty_transp _ (kT i) (tV 18) (tV 16) (tV 13) (tV 2) (tV 11)); [exact G3 | vt G3 ..] | vt G3]] |].
         apply E_sym. sj.
         change (tSq (tId (Elc (kT i) (tV 18) (tV 13)) (transp (Elc (kT i) (tV 19) (tV 0)) (tV 2) (tV 11)) (tV 10)))
           with (okI (kT i) (tV 18) (tV 13) (tV 11) (tV 10) (tV 2)).
         apply (idC_inl _ (kT i) (tV 18) (tV 16) (tV 13) (tV 11) (tV 10) (tV 9)); [exact G3 | vt G3 ..].
       - apply E_refl. apply (ty_HE (kT i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hinl3].
       - apply E_refl. apply (ty_HC (kT i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hinl3]. }
  eapply T_app3 with (A := Elc (kT i) (tV 18) (tV 13))
    (B := tId (Elc (kT i) (tV 19) (tV 14)) (transp (Elc (kT i) (tV 20) (tV 0)) (tV 3) (tV 12)) (tV 0))
    (C' := Elv (kT i) (tV 19) (tV 15) (tV 1))
    (D := Elv kB (tApp6 (tV 7) (tV 16) (tV 2) (tV 0) (tInl (tV 5)) (tV 12) (tSqI (tV 1)))
                 (HE (kT i) kB (tV 18) (tV 17) (tV 19) (tV 16) (tInl (tV 5)))
                 (HC (kT i) kB (tV 18) (tV 17) (tV 19) (tV 16) (tInl (tV 5)) (tV 11)));
    [| vt G3 | sj; vt G3 | sj; vt G3 | sj].
  eapply T_J' with (A := Ele (kT i) (tV 18)) (a := tV 16) (b := tV 13) (s := TS) (i := i);
    [apply (ty_Ele _ (kT i)); [exact G3 | vt G3] | vt G3 | | | vt G3 | sj].
  - (* the motive *)
    assert (HA3 : tty (C3 i kB) (Ele (kT i) (tV 18)) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); [exact G3 | vt G3]).
    assert (G4 : twf (C4 i kB)) by (eapply twf_cons; [exact G3 | exact HA3]).
    assert (Ha3 : tty (C3 i kB) (tV 16) (Ele (kT i) (tV 18))) by vt G3.
    assert (HI4 : tty (C4 i kB) (tId (twk (Ele (kT i) (tV 18))) (twk (tV 16)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [eapply T_wk'; [exact HA3 | exact HA3 | reflexivity] | eapply T_wk'; [exact Ha3 | exact HA3 | reflexivity] | vt G4]. }
    assert (G5 : twf (C5 i kB)) by (eapply twf_cons; [exact G4 | exact HI4]).
    assert (HDY : tty (C5 i kB) (Elc (kT i) (tV 20) (tV 1)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]).
    eapply T_piS; [exact HDY |].
    assert (G6 : twf (C6 i kB)) by (eapply twf_cons; [exact G5 | exact HDY]).
    assert (Hq6 : tty (C6 i kB) (tV 1) (tId (Ele (kT i) (tV 21)) (tV 19) (tV 2))) by vt G6.
    assert (HDR : tty (C6 i kB) (tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G6 | vt G6 | vt G6] | | vt G6].
      apply (ty_transp _ (kT i) (tV 21) (tV 19) (tV 2) (tV 1) (tV 14)); [exact G6 | vt G6 | vt G6 | vt G6 | exact Hq6 | vt G6]. }
    eapply T_piS; [exact HDR |].
    assert (G7 : twf (C7 i kB)) by (eapply twf_cons; [exact G6 | exact HDR]).
    assert (HDV : tty (C7 i kB) (Elv (kT i) (tV 21) (tV 3) (tV 1)) (tSort TS)) by (apply (ty_Elv _ _ (tV 22)); [exact G7 | vt G7 ..]).
    eapply T_piS; [exact HDV |].
    assert (G8 : twf (C8 i kB)) by (eapply twf_cons; [exact G7 | exact HDV]).
    assert (Hq8 : tty (C8 i kB) (tV 3) (tId (Ele (kT i) (tV 23)) (tV 21) (tV 4))) by vt G8.
    assert (Hinl8 : tty (C8 i kB) (tInl (tV 3)) (EIdTy (kT i) (tV 23) (tV 21) (tV 4))).
    { cbn. eapply (T_inl _ _ _ _ i); [exact Hq8 | apply T_unitU, G8]. }
    apply (ty_Elv _ _ (tApp2 (tV 20) (tV 4) (tInl (tV 3)))); [exact G8 | | | |].
    + apply (ty_f2app (kT i) kB _ (tV 23) (tV 21)); [vt G8 | vt G8 | exact Hinl8].
    + apply (ty_F6app _ (kT i) kB (tV 23) (tV 22) (tV 21) (tV 16) (tV 20)); [vt G8 .. | exact Hinl8 | vt G8 |].
      eapply T_conv; [eapply T_sqI with (i := i); [vt G8 | eapply T_id; [apply (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] |
          apply (ty_transp _ (kT i) (tV 23) (tV 21) (tV 4) (tV 3) (tV 16)); [exact G8 | vt G8 | vt G8 | vt G8 | exact Hq8 | vt G8] | vt G8]] |].
      apply E_sym. change (tSq (tId (Elc (kT i) (tV 23) (tV 4)) (transp (Elc (kT i) (tV 24) (tV 0)) (tV 3) (tV 16)) (tV 2)))
        with (okI (kT i) (tV 23) (tV 4) (tV 16) (tV 2) (tV 3)).
      apply (idC_inl _ (kT i) (tV 23) (tV 21) (tV 4) (tV 16) (tV 2) (tV 14)); [exact G8 | vt G8 .. | exact Hq8].
    + apply (ty_HE (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hinl8].
    + apply (ty_HC (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hinl8].
  - (* the base case: J on the contracted path *)
    sj. assert (HY : tty (C3 i kB) (Elc (kT i) (tV 18) (tV 16)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G3 | vt G3 | vt G3]).
    eapply T_lam; [exact HY |].
    assert (G4 : twf (B4 i kB)) by (eapply twf_cons; [exact G3 | exact HY]).
    assert (HR : tty (B4 i kB) (tId (Elc (kT i) (tV 19) (tV 17)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G4 | vt G4 | vt G4] | | vt G4].
      apply (ty_transp _ (kT i) (tV 19) (tV 17) (tV 17) tRefl (tV 12)); [exact G4 | vt G4 | vt G4 | vt G4 | apply T_refl; vt G4 | vt G4]. }
    eapply T_lam; [exact HR |].
    assert (G5 : twf (B5 i kB)) by (eapply twf_cons; [exact G4 | exact HR]).
    assert (HA2 : tty (B5 i kB) (Elc (kT i) (tV 20) (tV 18)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]).
    assert (Hca5 : tty (B5 i kB) (tV 13) (Elc (kT i) (tV 20) (tV 18))) by vt G5.
    assert (Htr5 : teq (B5 i kB) (transp (Elc (kT i) (tV 21) (tV 0)) tRefl (tV 13)) (tV 13) (Elc (kT i) (tV 20) (tV 18)))
      by (apply (transp_refl _ (kT i) (tV 20) (tV 18) (tV 13)); [exact G5 | vt G5 ..]).
    eapply T_J' with (A := Elc (kT i) (tV 20) (tV 18)) (a := tV 13) (b := tV 1) (s := TS) (i := i); [exact HA2 | exact Hca5 | | | | sj].
    + (* the inner motive *)
      assert (G6 : twf (B6 i kB)) by (eapply twf_cons; [exact G5 | exact HA2]).
      assert (HI6 : tty (B6 i kB) (tId (twk (Elc (kT i) (tV 20) (tV 18))) (twk (tV 13)) (tV 0)) (tSort (TU i))).
      { eapply T_id; [eapply T_wk'; [exact HA2 | exact HA2 | reflexivity] | eapply T_wk'; [exact Hca5 | exact HA2 | reflexivity] | vt G6]. }
      assert (G7 : twf (B7 i kB)) by (eapply twf_cons; [exact G6 | exact HI6]).
      assert (HD7 : tty (B7 i kB) (Elv (kT i) (tV 21) (tV 20) (tV 1)) (tSort TS)) by (apply (ty_Elv _ _ (tV 22)); [exact G7 | vt G7 ..]).
      eapply T_piS; [exact HD7 |].
      assert (G8 : twf (B8 i kB)) by (eapply twf_cons; [exact G7 | exact HD7]).
      assert (Hrefl8 : tty (B8 i kB) (tInl tRefl) (EIdTy (kT i) (tV 23) (tV 21) (tV 21))).
      { exact (ty_refl_E _ (kT i) (tV 23) (tV 21) G8 ltac:(vt G8) ltac:(vt G8)). }
      apply (ty_Elv _ _ (tApp2 (tV 20) (tV 21) (tInl tRefl))); [exact G8 | | | |].
      * apply (ty_f2app (kT i) kB _ (tV 23) (tV 21)); [vt G8 | vt G8 | exact Hrefl8].
      * apply (ty_F6app _ (kT i) kB (tV 23) (tV 22) (tV 21) (tV 16) (tV 20)); [vt G8 .. | exact Hrefl8 | vt G8 |].
        assert (HI8 : tty (B8 i kB) (tId (Elc (kT i) (tV 23) (tV 21)) (tV 16) (tV 2)) (tSort (TU i))).
        { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] | vt G8 | vt G8]. }
        eapply T_conv; [eapply T_sqI with (i := i); [vt G8 | exact HI8] |].
        eapply E_trans with (u := tSq (tId (Elc (kT i) (tV 23) (tV 21)) (transp (Elc (kT i) (tV 24) (tV 0)) tRefl (tV 16)) (tV 2)));
          [apply (C_sq _ _ _ i); apply (C_id _ _ _ _ _ _ _ i);
          [apply E_refl, (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] | apply E_sym | apply E_refl; vt G8] |].
        { apply (transp_refl _ (kT i) (tV 23) (tV 21) (tV 16)); [exact G8 | vt G8 ..]. }
        apply E_sym. change (tSq (tId (Elc (kT i) (tV 23) (tV 21)) (transp (Elc (kT i) (tV 24) (tV 0)) tRefl (tV 16)) (tV 2)))
          with (okI (kT i) (tV 23) (tV 21) (tV 16) (tV 2) tRefl).
        apply (idC_inl _ (kT i) (tV 23) (tV 21) (tV 21) (tV 16) (tV 2) (tV 14)); [exact G8 | vt G8 .. | apply T_refl; vt G8].
      * apply (ty_HE (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hrefl8].
      * apply (ty_HC (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hrefl8].
    + (* the inner base case: the validity of the base case, at any validity of [a] *)
      sj. assert (HD5 : tty (B5 i kB) (Elv (kT i) (tV 19) (tV 18) (tV 13)) (tSort TS)) by (apply (ty_Elv _ _ (tV 20)); [exact G5 | vt G5 ..]).
      eapply T_lam; [exact HD5 |].
      assert (G6 : twf (B6' i kB)) by (eapply twf_cons; [exact G5 | exact HD5]).
      assert (Hrefl6 : tty (B6' i kB) (tInl tRefl) (EIdTy (kT i) (tV 21) (tV 19) (tV 19))).
      { exact (ty_refl_E _ (kT i) (tV 21) (tV 19) G6 ltac:(vt G6) ltac:(vt G6)). }
      assert (Hcode : tty (B6' i kB) (tApp2 (tV 18) (tV 19) (tInl tRefl)) (codeTy kB))
        by (apply (ty_f2app (kT i) kB _ (tV 21) (tV 19)); [vt G6 | vt G6 | exact Hrefl6]).
      assert (HEb : teq (B6' i kB) (HE (kT i) kB (tV 18) (tV 17) (tV 19) (tV 19) (tInl tRefl)) (tV 17)
                      (Ele kB (tApp2 (tV 18) (tV 19) (tInl tRefl)))).
      { exact (HE_beta (kT i) kB _ (tV 21) (tV 18) (tV 17) (tV 19) G6 ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6)). }
      eapply T_conv; [vt G6 |].
      apply (eq_Elv _ _ (tApp2 (tV 18) (tV 19) (tInl tRefl))).
      * apply (eq_F6app _ (kT i) kB (tV 21) (tV 20) (tV 19) (tV 14) (tV 18)); [vt G6 | apply E_refl; vt G6 | apply E_refl; vt G6 | |
          apply E_refl, Hrefl6 | | ].
        -- apply E_irr; [apply (ty_Elv _ _ (tV 21)); [exact G6 | vt G6 ..] | vt G6 | vt G6].
        -- apply unit_eq; [apply T_tt, G6 | vt G6].
        -- apply E_refl. refine (ty_REFLV (kT i) _ (tV 21) (tV 19) (tV 14) G6 _ _ _); vt G6.
      * apply E_sym, HEb.
      * apply E_sym. eapply E_conv;
          [exact (HC_beta (kT i) kB _ (tV 21) (tV 18) (tV 17) (tV 19) (tV 11) G6 ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6)) |].
        apply eq_Elc; [exact G6 | apply E_refl, Hcode | exact HEb].
    + (* the contracted path, up to transport along refl *)
      eapply T_conv; [vt G5 | apply (C_id _ _ _ _ _ _ _ i); [apply E_refl, HA2 | exact Htr5 | apply E_refl; vt G5]].
Qed.

Lemma ty_HVL kA kB : tty (EIdA kA (tV 15) (tV 13) (tV 10) :: DHV kA kB) (HVL kA kB) (tsubst sinl (HVM kA kB)).
Proof. destruct kA as [i|]; [apply ty_HVL_T | apply ty_HVL_P]. Qed.

Lemma ty_HVgen kA kB : tty (DHV kA kB) (HVgen kA kB)
  (Elv kB (tApp6 (tV 1) (tV 10) (tV 7) (tV 3) (tV 9) (tV 6) (tV 2))
          (HE kA kB (tV 12) (tV 11) (tV 13) (tV 10) (tV 9)) (HC kA kB (tV 12) (tV 11) (tV 13) (tV 10) (tV 9) (tV 5))).
Proof.
  pose proof (wfDHV kA kB) as H16.
  assert (HA : tty (DHV kA kB) (EIdA kA (tV 15) (tV 13) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  rewrite HVgen_eq. eapply T_app'.
  - eapply T_case' with (i := lvl kA) (s := TS); [exact HA | apply T_unitU, H16 | apply ty_HVM | apply ty_HVL | apply ty_HVR | | reflexivity].
    rewrite <- EIdTy_A. vt H16.
  - vt H16.
  - unfold HVM. sj.
Qed.

(** ** Instances of the validity layer *)

Section InstHV.
  Context (kA kB : kind) (Γ : list ttm) (X PA f u a b e ca cb ce hu va vb ve F ku : ttm) (HG : twf Γ)
    (HX : tty Γ X (codeTy kA)) (HP : tty Γ PA (PredTy kA X)) (Ha : tty Γ a (Ele kA X))
    (Hf : tty Γ f (FH kA kB X a)) (Hu : tty Γ u (UT kA kB f a))
    (Hb : tty Γ b (Ele kA X)) (He : tty Γ e (EIdTy kA X a b))
    (Hca : tty Γ ca (Elc kA X a)) (Hcb : tty Γ cb (Elc kA X b)) (Hce : tty Γ ce tUnit) (Hhu : tty Γ hu (HUT kA kB f u a))
    (Hva : tty Γ va (Elv kA PA a ca)) (Hvb : tty Γ vb (Elv kA PA b cb))
    (Hve : tty Γ ve (Elv (kT (lvl kA)) (idC kA X a b ca cb) e ce))
    (HF : tty Γ F (FvH kA kB X PA a ca f)) (Hku : tty Γ ku (KuT kA kB a ca va u hu F)).

  Lemma sbs_DHV : sbs (sl [ku; F; ve; vb; va; hu; ce; cb; ca; e; b; u; f; a; PA; X]) Γ (DHV kA kB).
  Proof.
    unfold DHV. repeat apply sbs_scons; try apply sbs_nil; try exact HG.
    all: lazymatch goal with |- tty _ ?t _ =>
      first [ constr_eq t X; sj; exact HX | constr_eq t PA; sj; exact HP | constr_eq t a; sj; exact Ha
            | constr_eq t f; revert Hf; unfold FH; sj; auto | constr_eq t u; revert Hu; unfold UT; sj; auto
            | constr_eq t b; sj; exact Hb | constr_eq t e; sj; exact He | constr_eq t ca; sj; exact Hca
            | constr_eq t cb; sj; exact Hcb | constr_eq t ce; sj; exact Hce | constr_eq t hu; revert Hhu; unfold HUT; sj; auto
            | constr_eq t va; sj; exact Hva | constr_eq t vb; sj; exact Hvb | constr_eq t ve; sj; exact Hve
            | constr_eq t F; unfold FvH in *; nrm; unfold Translation.plus; cbn [Nat.add]; nrm; exact HF
            | constr_eq t ku; unfold KuT, tApp6 in *; nrm; rewrite ?REFL_sub, ?REFLV_sub; exact Hku ] end.
  Qed.

  Lemma ty_HV : tty Γ (HV kA kB X PA f u a b e ca cb ce hu va vb ve F ku)
    (Elv kB (tApp6 F b cb vb e ce ve) (HE kA kB f u a b e) (HC kA kB f u a b e hu)).
  Proof.
    unfold HV. pose proof (subst_ty _ _ _ _ _ HG sbs_DHV (ty_HVgen kA kB)) as H. revert H. sj. auto.
  Qed.
End InstHV.

(** ** Congruence of the generic instances *)

Lemma eq_f2app2 kA kB Γ X a f f' y y' p p' : teq Γ f f' (FH kA kB X a) -> teq Γ y y' (Ele kA X) ->
  teq Γ p p' (EIdTy kA X a y) -> teq Γ (tApp2 f y p) (tApp2 f' y' p') (codeTy kB).
Proof.
  intros Qf Hy Hp. unfold FH in Qf. unfold tApp2. eapply C_app'; [eapply C_app'; [exact Qf | exact Hy | reflexivity] | |].
  - unfold tinst. cbn [tsubst]. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite !tsubst_id. exact Hp.
  - unfold tinst. rewrite !codeTy_sub. reflexivity.
Qed.

Lemma eq_EIdTy_a kA Γ X a a' y : twf Γ -> tty Γ X (codeTy kA) -> teq Γ a a' (Ele kA X) -> tty Γ y (Ele kA X) ->
  teq Γ (EIdTy kA X a y) (EIdTy kA X a' y) (tSort (TU (lvl kA))).
Proof.
  intros HG HX Qa Hy. destruct kA as [i|]; cbn [EIdTy lvl].
  - apply C_sum; [| apply E_refl, T_unitU, HG]. apply C_id; [apply E_refl, (ty_Ele _ (kT i)); auto | exact Qa | apply E_refl, Hy].
  - apply E_refl. apply T_sumU; apply T_unitU, HG.
Qed.

(** The type of the motive depends on [a] only up to conversion. *)
Lemma FH_conv kA kB Γ X a a' f : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> teq Γ a a' (Ele kA X) ->
  tty Γ f (FH kA kB X a) -> tty Γ f (FH kA kB X a').
Proof.
  intros HG HX Ha Qa Hf. eapply T_conv; [exact Hf |]. unfold FH.
  assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
  assert (X1 : tty (Ele kA X :: Γ) (twk X) (codeTy kA)) by (eapply ty_wkcode; [exact HX | apply ty_Ele; auto]).
  assert (a1 : tty (Ele kA X :: Γ) (twk a) (Ele kA (twk X))) by (eapply T_wk'; [exact Ha | apply ty_Ele; auto | unfold twk; apply Ele_ren]).
  assert (HI : tty (Ele kA X :: Γ) (EIdTy kA (twk X) (twk a) (tV 0)) (tSort (TU (lvl kA))))
    by (apply ty_EIdTy; [exact G1 | exact X1 | exact a1 | apply ty_v0E; auto]).
  eapply C_pi; [apply ty_Ele; auto | apply E_refl, ty_Ele; auto |].
  eapply C_pi; [exact HI | | apply E_refl, ty_codeTy; eapply twf_cons; [exact G1 | exact HI]].
  apply eq_EIdTy_a; [exact G1 | exact X1 | | apply ty_v0E; auto].
  eapply E_wk'; [exact Qa | apply ty_Ele; auto | unfold twk; apply Ele_ren].
Qed.

Section HCong.
  Context (kA kB : kind) (Γ : list ttm) (X f f' u u' a a' b b' e e' : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Ha : tty Γ a (Ele kA X)) (Ha' : tty Γ a' (Ele kA X))
    (Hf : tty Γ f (FH kA kB X a)) (Hf' : tty Γ f' (FH kA kB X a'))
    (Hu : tty Γ u (UT kA kB f a)) (Hu' : tty Γ u' (UT kA kB f' a'))
    (Hb : tty Γ b (Ele kA X)) (Hb' : tty Γ b' (Ele kA X))
    (He : tty Γ e (EIdTy kA X a b)) (He' : tty Γ e' (EIdTy kA X a' b'))
    (Qa : teq Γ a a' (Ele kA X)) (Qf : teq Γ f f' (FH kA kB X a)) (Qu : teq Γ u u' (UT kA kB f a))
    (Qb : teq Γ b b' (Ele kA X)) (Qe : teq Γ e e' (EIdTy kA X a b)).

  Lemma seqs_DHE : seqs (sl [e; b; u; f; a; X]) (sl [e'; b'; u'; f'; a'; X]) Γ (DHE kA kB).
  Proof.
    unfold DHE, FH, UT in *. repeat apply seqs_scons; try apply seqs_nil; sj; first [assumption | apply E_refl; assumption].
  Qed.

  Lemma HE_cong : teq Γ (HE kA kB f u a b e) (HE kA kB f' u' a' b' e') (Ele kB (tApp2 f b e)).
  Proof.
    rewrite (HE_sl kA kB X f u a b e), (HE_sl kA kB X f' u' a' b' e').
    pose proof (func_ty _ _ _ _ _ _ HG (sbs_DHE kA kB Γ X f u a b HG HX Ha Hf Hu Hb e He)
                  (sbs_DHE kA kB Γ X f' u' a' b' HG HX Ha' Hf' Hu' Hb' e' He') seqs_DHE (ty_HEgen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Context (hu hu' : ttm) (Hhu : tty Γ hu (HUT kA kB f u a)) (Hhu' : tty Γ hu' (HUT kA kB f' u' a'))
    (Qhu : teq Γ hu hu' (HUT kA kB f u a)).

  Lemma seqs_DHC : seqs (sl [hu; e; b; u; f; a; X]) (sl [hu'; e'; b'; u'; f'; a'; X]) Γ (DHC kA kB).
  Proof.
    unfold DHC. apply seqs_scons; [exact seqs_DHE |]. unfold HUT in *. sj. exact Qhu.
  Qed.

  Lemma HC_cong : teq Γ (HC kA kB f u a b e hu) (HC kA kB f' u' a' b' e' hu') (Elc kB (tApp2 f b e) (HE kA kB f u a b e)).
  Proof.
    rewrite (HC_sl kA kB X f u a b hu e), (HC_sl kA kB X f' u' a' b' hu' e').
    pose proof (func_ty _ _ _ _ _ _ HG (sbs_DHC kA kB Γ X f u a b hu HG HX Ha Hf Hu Hb Hhu e He)
                  (sbs_DHC kA kB Γ X f' u' a' b' hu' HG HX Ha' Hf' Hu' Hb' Hhu' e' He') seqs_DHC (ty_HCgen kA kB)) as H.
    revert H. sj. auto.
  Qed.
End HCong.
