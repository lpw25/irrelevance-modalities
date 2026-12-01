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

Lemma ifT_sub kA s : tsubst s (if isT kA then tRefl else tTt) = if isT kA then tRefl else tTt.
Proof. destruct kA; reflexivity. Qed.
Lemma ifT_ren kA r : tren r (if isT kA then tRefl else tTt) = if isT kA then tRefl else tTt.
Proof. destruct kA; reflexivity. Qed.

Lemma scons_trenS c s t : tsubst (scons c s) (tren S t) = tsubst s t.
Proof. rewrite tsubst_tren. apply tsubst_ext. intros; reflexivity. Qed.

Lemma ups_trenS s t : tsubst (ups s) (tren S t) = tren S (tsubst s t).
Proof. apply tsubst_twk. Qed.

Ltac sj_extra := idtac.
Ltac sj :=
  repeat progress (unfold tinst, tinst2, tinst3, tApp2, tApp3, tApp9, twk, sinl, sinr in *; sj_extra;
    cbn [tnth option_map tsubst tren ups upr scons sl isT];
    rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub, ?EIdTy_sub,
            ?JE_sub, ?JC_sub, ?idC_sub, ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren,
            ?codeTy_ren, ?EIdTy_ren, ?JE_ren, ?JC_ren, ?idC_ren, ?ifT_sub, ?ifT_ren, ?scons_trenS, ?tsubst_id);
  try reflexivity.

(** A variant also pushing substitutions under binders through weakenings;
    only for goals without existential variables. *)
Ltac sjx := repeat progress (sj; rewrite ?ups_trenS); try reflexivity.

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

Definition EIdA kA X a b := match kA with kT _ => tId (Ele kA X) a b | _ => tUnit end.
Lemma EIdTy_A kA X a b : EIdTy kA X a b = tSum (EIdA kA X a b) tUnit. Proof. destruct kA; reflexivity. Qed.
Lemma EIdA_sub kA X a b s : tsubst s (EIdA kA X a b) = EIdA kA (tsubst s X) (tsubst s a) (tsubst s b).
Proof. destruct kA; reflexivity. Qed.

Definition JEP kB := Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)).
Definition JEL kA kB := if isT kA then tJ (Ele kB (tApp3 (tV 7) (tV 5) (tV 1) (tInl (tV 0)))) (tApp (tV 4) (tV 3)) (tV 0)
                        else tApp (tV 4) (tV 3).
Definition JER kB := erre kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0))).
Lemma JEgen_eq kA kB : JEgen kA kB = tCase (JEP kB) (JEL kA kB) (JER kB) (tV 0). Proof. reflexivity. Qed.

(** The components of the case of [JEgen]. *)
Lemma ty_JE_parts kA kB :
  tty (DE kA kB) (EIdA kA (tV 5) (tV 2) (tV 1)) (tSort (TU (lvl kA))) /\
  tty (tSum (EIdA kA (tV 5) (tV 2) (tV 1)) tUnit :: DE kA kB) (JEP kB) (tSort (TU (lvl kB))) /\
  tty (EIdA kA (tV 5) (tV 2) (tV 1) :: DE kA kB) (JEL kA kB) (tsubst sinl (JEP kB)) /\
  tty (tUnit :: DE kA kB) (JER kB) (tsubst sinr (JEP kB)).
  Proof.
    pose proof (wfDE kA kB) as H6.
    assert (HX : tty (DE kA kB) (tV 5) (codeTy kA)) by (eapply T_var'; [exact H6 | sj]).
    unfold JEP, JEL, JER. destruct kA as [i|i|] ; cbn [isT EIdA].
    - (* relevant [A] *)
      set (IdT := tId (Ele (kT i) (tV 5)) (tV 2) (tV 1)).
      assert (HIdT : tty (DE (kT i) kB) IdT (tSort (TU i))).
      { eapply T_id; [apply (ty_Ele _ (kT i)); [exact H6 | exact HX] | eapply T_var'; [exact H6 | sj] | eapply T_var'; [exact H6 | sj]]. }
      assert (G7 : twf (tSum IdT tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; [exact HIdT | apply T_unitU, H6]]).
      assert (GL : twf (IdT ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | exact HIdT]).
      assert (GR : twf (tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      split; [exact HIdT | split; [| split]].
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
    - (* ghost or propositional [A]: the erased identity is [unit + unit] *)
      all: assert (G7 : twf (tSum tUnit tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; apply T_unitU, H6]).
      all: assert (GR : twf (tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      all: split; [apply T_unitU, H6 | split; [| split]].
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
      all: split; [apply T_unitU, H6 | split; [| split]].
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

Lemma ty_JEgen kA kB : tty (DE kA kB) (JEgen kA kB) (Ele kB (tApp3 (tV 4) (tV 2) (tV 1) (tV 0))).
Proof.
  destruct (ty_JE_parts kA kB) as (H1 & H2 & H3 & H4). pose proof (wfDE kA kB) as H6.
  rewrite JEgen_eq. eapply T_case'; [exact H1 | apply T_unitU, H6 | exact H2 | exact H3 | exact H4 | | unfold JEP; sj].
  rewrite <- EIdTy_A. eapply T_var'; [exact H6 | sj].
Qed.


(** ** Instances of the erased layer *)

Definition FT kA kB X := tPi (Ele kA X) (tPi (Ele kA (twk X)) (tPi (EIdTy kA (twk (twk X)) (tV 1) (tV 0)) (codeTy kB))).
Definition GT kA kB X f := tPi (Ele kA X) (Ele kB (tApp3 (twk f) (tV 0) (tV 0) (tInl (REFL kA)))).
Ltac sj_extra ::= unfold DE, fT, gT, FT, GT, REFL in *.

Lemma sbs_nil Γ : sbs (fun _ => tTt) Γ [].
Proof. intros [|n] A E'; discriminate. Qed.

Lemma ty_fapp kA kB Γ X f m l z : tty Γ f (FT kA kB X) -> tty Γ m (Ele kA X) -> tty Γ l (Ele kA X) ->
  tty Γ z (EIdTy kA X m l) -> tty Γ (tApp3 f m l z) (codeTy kB).
Proof.
  intros Hf Hm Hl Hz. eapply T_app3; [exact Hf | exact Hm | | |].
  - replace (tinst (Ele kA (twk X)) m) with (Ele kA X); [exact Hl |]. unfold tinst at 1. rewrite Ele_sub. f_equal. symmetry. apply tinst_twk.
  - unfold tinst2. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Hz.
  - unfold tinst3. apply codeTy_sub.
Qed.

Section InstE.
  Context (kA kB : kind) (Γ : list ttm) (X f g a b : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Hf : tty Γ f (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f)) (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X)).

  Lemma sbs_DE e : tty Γ e (EIdTy kA X a b) -> sbs (sl [e; b; a; g; f; X]) Γ (DE kA kB).
  Proof.
    intros He. unfold DE, FT, GT in *.
    repeat apply sbs_scons; try apply sbs_nil; try exact HG; sj; assumption.
  Qed.

  Lemma JE_sl e : JE kA kB f g a b e = tsubst (sl [e; b; a; g; f; X]) (JEgen kA kB).
  Proof. unfold JE. eapply clb_subst; [apply clb_JEgen |]. intros [|[|[|[|[|n]]]]] Hn; try reflexivity; lia. Qed.

  Lemma ty_JE e : tty Γ e (EIdTy kA X a b) -> tty Γ (JE kA kB f g a b e) (Ele kB (tApp3 f a b e)).
  Proof.
    intros He. rewrite JE_sl. pose proof (subst_ty _ _ _ _ _ HG (sbs_DE e He) (ty_JEgen kA kB)) as H.
    revert H. sj. auto.
  Qed.
End InstE.

(** Case-β for a substitution instance of a typed case. *)
Lemma case_inl_inst D Γ σ A B P l r s i c :
  twf Γ -> sbs σ Γ D -> tty D A (tSort (TU i)) -> tty D B (tSort (TU i)) -> tty (tSum A B :: D) P (tSort s) ->
  tty (A :: D) l (tsubst sinl P) -> tty (B :: D) r (tsubst sinr P) -> tty Γ c (tsubst σ A) ->
  teq Γ (tCase (tsubst (ups σ) P) (tsubst (ups σ) l) (tsubst (ups σ) r) (tInl c))
        (tinst (tsubst (ups σ) l) c) (tinst (tsubst (ups σ) P) (tInl c)).
Proof.
  intros HG Hs HA HB HP Hl Hr Hc.
  pose proof (subst_ty _ _ _ _ _ HG Hs HA) as HA'. pose proof (subst_ty _ _ _ _ _ HG Hs HB) as HB'. cbn in HA', HB'.
  assert (HS : tty Γ (tsubst σ (tSum A B)) (tSort (TU i))) by (cbn; apply T_sumU; auto).
  assert (G1 : twf (tsubst σ (tSum A B) :: Γ)) by (eapply twf_cons; eauto).
  assert (GA : twf (tsubst σ A :: Γ)) by (eapply twf_cons; eauto).
  assert (GB : twf (tsubst σ B :: Γ)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ G1 (sbs_up _ _ _ _ _ HG Hs HS) HP) as HP'.
  pose proof (subst_ty _ _ _ _ _ GA (sbs_up _ _ _ _ _ HG Hs HA') Hl) as Hl'.
  pose proof (subst_ty _ _ _ _ _ GB (sbs_up _ _ _ _ _ HG Hs HB') Hr) as Hr'.
  rewrite tsubst_sinl in Hl'. rewrite tsubst_sinr in Hr'. cbn in HP'.
  eapply E_case_inl; [exact HA' | exact HP' | exact Hl' | exact Hr' | exact Hc | exact HB'].
Qed.

Lemma JE_inl kA kB Γ X f g a b c : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
  tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) -> tty Γ c (EIdA kA X a b) ->
  teq Γ (JE kA kB f g a b (tInl c)) (tinst (tsubst (ups (sl [tInl c; b; a; g; f; X])) (JEL kA kB)) c)
        (Ele kB (tApp3 f a b (tInl c))).
Proof.
  intros HG HX Hf Hg Ha Hb Hc.
  assert (He : tty Γ (tInl c) (EIdTy kA X a b)).
  { rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [exact Hc | apply T_unitU, HG]. }
  pose proof (sbs_DE kA kB Γ X f g a b HG HX Hf Hg Ha Hb _ He) as Hs.
  destruct (ty_JE_parts kA kB) as (H1 & H2 & H3 & H4).
  rewrite (JE_sl kA kB X), JEgen_eq. cbn [tsubst sl scons].
  replace (Ele kB (tApp3 f a b (tInl c))) with (tinst (tsubst (ups (sl [tInl c; b; a; g; f; X])) (JEP kB)) (tInl c)).
  2: { unfold JEP. sj. }
  eapply case_inl_inst; [exact HG | exact Hs | exact H1 | apply T_unitU, (wfDE kA kB) | exact H2 | exact H3 | exact H4 |].
  rewrite EIdA_sub. sj. exact Hc.
Qed.

Lemma JE_beta kA kB Γ X f g a : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
  tty Γ a (Ele kA X) -> teq Γ (JE kA kB f g a a (tInl (REFL kA))) (tApp g a) (Ele kB (tApp3 f a a (tInl (REFL kA)))).
Proof.
  intros HG HX Hf Hg Ha.
  assert (Hd : tty Γ (tApp g a) (Ele kB (tApp3 f a a (tInl (REFL kA))))).
  { eapply T_app'; [exact Hg | exact Ha | sjx]. }
  eapply E_trans; [eapply JE_inl; [exact HG | exact HX | exact Hf | exact Hg | exact Ha | exact Ha |] |].
  { destruct kA; cbn [EIdA REFL isT]; [apply T_refl, Ha | apply T_tt, HG | apply T_tt, HG]. }
  destruct kA as [i|i|]; unfold JEL; cbn [isT REFL]; sjx; [| apply E_refl, Hd | apply E_refl, Hd].
  assert (HA : tty Γ (Ele (kT i) X) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); auto).
  assert (G1 : twf (Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HId : tty (Ele (kT i) X :: Γ) (tId (twk (Ele (kT i) X)) (twk a) (tV 0)) (tSort (TU i))).
  { eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity] | eapply T_wk'; [exact Ha | exact HA | reflexivity] |
      eapply T_var'; [exact G1 | reflexivity]]. }
  assert (G2 : twf (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  eapply E_conv; [eapply E_J_beta with (A := Ele (kT i) X) (a := a) (s := TU (lvl kB)) (i := i) |].
  - exact HA.
  - exact Ha.
  - apply ty_Ele; [exact G2 |]. eapply ty_fapp.
    + eapply T_wk'; [eapply T_wk'; [exact Hf | exact HA | reflexivity] | exact HId |]. unfold FT. sjx.
    + eapply T_wk'; [eapply T_wk'; [exact Ha | exact HA | reflexivity] | exact HId |]. sjx.
    + eapply T_var'; [exact G2 | sjx].
    + sjx. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact G2 | sjx] | apply T_unitU, G2].
  - sjx. exact Hd.
  - sjx. apply E_refl, ty_Ele; [exact HG |]. eapply ty_fapp; [exact Hf | exact Ha | exact Ha |].
    eapply (T_inl _ _ _ _ i); [apply T_refl, Ha | apply T_unitU, HG].
Qed.
