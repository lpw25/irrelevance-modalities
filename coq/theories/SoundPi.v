(** * Soundness: dependent products. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound.

(** ** Renamings used by the codes *)

Ltac tdec := first
  [ reflexivity
  | apply tren_ext; intros [|[|[|[|[|[|[|?]]]]]]]; reflexivity
  | apply f_equal; tdec
  | apply f_equal2; tdec
  | apply f_equal3; tdec ].

Ltac rn := unfold twk;
  repeat (rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren, ?codeTy_ren, ?tren_tren; cbn [tren upr]);
  try solve [tdec].

Ltac sdec := first
  [ reflexivity
  | apply tsubst_ext; intros [|[|[|[|[|[|[|?]]]]]]]; reflexivity
  | apply f_equal; sdec
  | apply f_equal2; sdec
  | apply f_equal3; sdec ].

Ltac sn := unfold tinst, tinst2, twk;
  rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub,
          ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren, ?codeTy_ren;
  cbn [tsubst tren ups upr scons];
  rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub,
          ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren, ?codeTy_ren;
  rewrite ?tren_as_tsubst, ?tsubst_tsubst; cbn [tsubst ups scons]; try solve [sdec].

Lemma T_app2 Γ f a b A B C' T : tty Γ f (tPi A (tPi B C')) -> tty Γ a A -> tty Γ b (tinst B a) ->
  tinst2 C' a b = T -> tty Γ (tApp2 f a b) T.
Proof.
  intros Hf Ha Hb <-. unfold tApp2. eapply T_app'; [eapply T_app'; [exact Hf | exact Ha | reflexivity] | exact Hb |].
  unfold tinst, tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity |].
  unfold twk. rewrite tsubst_tren. cbn. apply tsubst_id.
Qed.

Lemma rfac_cond Γ W X Y Z : Y = twk W ->
  forall n B, tnth (W :: Γ) n = Some B -> tnth (Z :: Y :: X :: Γ) (rfac n) = Some (tren rfac B).
Proof.
  intros ->. unfold rfac. intros [|n] B E; cbn in E |- *.
  - injection E as <-. f_equal. rn.
  - destruct (tnth Γ n); cbn in E |- *; [|discriminate]. injection E as <-. f_equal. rn.
Qed.

Lemma rgc_cond Γ W Y Z : Y = W ->
  forall n B, tnth (W :: Γ) n = Some B -> tnth (Z :: Y :: Γ) (rgc n) = Some (tren rgc B).
Proof.
  intros ->. unfold rgc. intros [|n] B E; cbn in E |- *.
  - injection E as <-. f_equal. rn.
  - destruct (tnth Γ n); cbn in E |- *; [|discriminate]. injection E as <-. f_equal. rn.
Qed.

Lemma ty_ren D Γ r t T : twf Γ -> (forall n B, tnth D n = Some B -> tnth Γ (r n) = Some (tren r B)) ->
  tty D t T -> tty Γ (tren r t) (tren r T).
Proof. intros. eapply wk_emb; eauto. Qed.

Lemma eq_ren D Γ r t u T : twf Γ -> (forall n B, tnth D n = Some B -> tnth Γ (r n) = Some (tren r B)) ->
  teq D t u T -> teq Γ (tren r t) (tren r u) (tren r T).
Proof. intros HG Hn. exact (proj2 (emb D Γ r HG Hn) t u T). Qed.

Lemma ty_wk2' X Y Γ t T T' : twf (X :: Y :: Γ) -> tty Γ t T -> twk (twk T) = T' -> tty (X :: Y :: Γ) (twk (twk t)) T'.
Proof.
  intros HG H <-. unfold twk. rewrite !tren_tren. eapply wk_emb; [exact HG | | exact H].
  intros n B E. cbn. rewrite E. cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

(** ** The erased code of a Π-type *)

Section PiE.
  Context (Γ : list ttm) (kA kB : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)) (HB : tty (Ele kA EA :: Γ) EB (codeTy kB)).

  Lemma pE_HG1 : twf (Ele kA EA :: Γ). Proof. apply twf_extE; auto. Qed.
  #[local] Hint Resolve pE_HG1 : core.
  Lemma pE_HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA))). Proof. apply ty_Ele; auto. Qed.
  #[local] Hint Resolve pE_HAs : core.
  Lemma pE_HBs : tty (Ele kA EA :: Γ) (Ele kB EB) (tSort (TU (lvl kB))). Proof. apply ty_Ele; auto. Qed.
  #[local] Hint Resolve pE_HBs : core.

  Definition E0 := tPi (Ele kA EA) (Ele kB EB).

  Lemma ty_E0 : tty Γ E0 (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof. unfold E0. eapply T_piU; [exact pE_HAs | exact pE_HBs | lia | lia]. Qed.
  #[local] Hint Resolve ty_E0 : core.

  Lemma pE_HG2 : twf (E0 :: Γ). Proof. eapply twf_cons; [exact HG | exact ty_E0]. Qed.
  #[local] Hint Resolve pE_HG2 : core.

  Lemma ty_e0 : tty Γ (tLam (erre kB EB)) E0.
  Proof. eapply T_lam; [exact pE_HAs | apply ty_erre; auto]. Qed.

  (** The context of the contracted family: [f : E0, a : |A|, c : A_c a]. *)
  Definition Ff := tPi (Ele kA (twk EA)) (tPi (Elc kA (tren (plus 2) EA) (tV 0))
                    (Elc kB (tren rfac EB) (tApp (tV 2) (tV 1)))).

  Lemma pE_HA1 : tty (E0 :: Γ) (twk EA) (codeTy kA). Proof. eapply ty_wkcode; [exact HA | exact ty_E0]. Qed.
  #[local] Hint Resolve pE_HA1 : core.
  Lemma pE_HG3 : twf (Ele kA (twk EA) :: E0 :: Γ). Proof. apply twf_extE; auto. Qed.
  #[local] Hint Resolve pE_HG3 : core.
  Lemma pE_HA2 : tty (Ele kA (twk EA) :: E0 :: Γ) (tren (plus 2) EA) (codeTy kA).
  Proof.
    replace (tren (plus 2) EA) with (twk (twk EA)) by (unfold twk; rewrite tren_tren; reflexivity).
    eapply ty_wkcode; [exact pE_HA1 | apply ty_Ele; auto].
  Qed.
  #[local] Hint Resolve pE_HA2 : core.
  Lemma pE_Hv0 : tty (Ele kA (twk EA) :: E0 :: Γ) (tV 0) (Ele kA (tren (plus 2) EA)).
  Proof. eapply T_var'; [exact pE_HG3 | cbn; rn]. Qed.
  #[local] Hint Resolve pE_Hv0 : core.
  Lemma pE_HAc : tty (Ele kA (twk EA) :: E0 :: Γ) (Elc kA (tren (plus 2) EA) (tV 0)) (tSort (TU (lvl kA))).
  Proof. apply ty_Elc; auto. Qed.
  #[local] Hint Resolve pE_HAc : core.
  Lemma pE_HG4 : twf (Elc kA (tren (plus 2) EA) (tV 0) :: Ele kA (twk EA) :: E0 :: Γ).
  Proof. eapply twf_cons; [exact pE_HG3 | exact pE_HAc]. Qed.
  #[local] Hint Resolve pE_HG4 : core.

  Local Notation Δ := (Elc kA (tren (plus 2) EA) (tV 0) :: Ele kA (twk EA) :: E0 :: Γ).

  Lemma ty_EBf : tty Δ (tren rfac EB) (codeTy kB).
  Proof. rewrite <- (codeTy_ren rfac). eapply ty_ren; [exact pE_HG4 | apply rfac_cond; unfold twk; rewrite Ele_ren; reflexivity | exact HB]. Qed.

  Lemma ty_app21 : tty Δ (tApp (tV 2) (tV 1)) (Ele kB (tren rfac EB)).
  Proof.
    eapply (T_app' _ _ _ (Ele kA (tren (plus 3) EA)) (Ele kB (tren (upr (plus 3)) EB))).
    - eapply T_var'; [exact pE_HG4 | cbn; unfold E0; rn].
    - eapply T_var'; [exact pE_HG4 | cbn; rn].
    - unfold tinst. rewrite Ele_sub. f_equal. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext.
      unfold rfac. intros [|n]; reflexivity.
  Qed.

  Lemma ty_Ff : tty (E0 :: Γ) Ff (tSort (TU (max (lvl kA) (lvl kB)))).
  Proof.
    unfold Ff. eapply T_piU; [apply ty_Ele; auto | | lia | apply le_n].
    eapply T_piU; [exact pE_HAc | apply ty_Elc; [exact pE_HG4 | exact ty_EBf | exact ty_app21] | lia | lia].
  Qed.

  Lemma ty_fc0 : tty (E0 :: Γ) (tLam (tLam (errc kB (tren rfac EB) (tApp (tV 2) (tV 1))))) Ff.
  Proof.
    unfold Ff. eapply T_lam; [apply ty_Ele; auto |]. eapply T_lam; [exact pE_HAc |].
    apply ty_errc; [exact pE_HG4 | exact ty_EBf | exact ty_app21].
  Qed.
End PiE.

Lemma ty_piE Γ kA kB EA EB : twf Γ -> tty Γ EA (codeTy kA) -> tty (Ele kA EA :: Γ) EB (codeTy kB) ->
  tty Γ (piE kA kB EA EB) (codeTy (kpi kA kB)).
Proof.
  intros HG HA HB. pose proof (twf_extE _ _ _ HG HA) as HG1.
  destruct kB as [j|j|]; cbn [piE kpi codeTy].
  - apply ty_mkT; [exact HG | exact (ty_E0 Γ kA (kT j) EA EB HG HA HB) | exact (ty_e0 Γ kA (kT j) EA EB HG HA HB) | |].
    + eapply T_lam; [exact (ty_E0 Γ kA (kT j) EA EB HG HA HB) | exact (ty_Ff Γ kA (kT j) EA EB HG HA HB)].
    + eapply ty_code_c0; [exact HG | exact (ty_E0 Γ kA (kT j) EA EB HG HA HB) | exact (ty_Ff Γ kA (kT j) EA EB HG HA HB) |].
      exact (ty_fc0 Γ kA (kT j) EA EB HG HA HB).
  - assert (HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
    assert (HA1 : tty (Ele kA EA :: Γ) (twk EA) (codeTy kA)) by (eapply ty_wkcode; eauto).
    assert (HAc : tty (Ele kA EA :: Γ) (Elc kA (twk EA) (tV 0)) (tSort (TU (lvl kA))))
      by (apply ty_Elc; [exact HG1 | exact HA1 | apply ty_v0E; auto]).
    assert (HG2 : twf (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ)) by (eapply twf_cons; eauto).
    assert (HBg : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) (tren rgc EB) (codeTy (kG j))).
    { rewrite <- (codeTy_ren rgc). eapply ty_ren; [exact HG2 | apply rgc_cond; reflexivity | exact HB]. }
    apply ty_mkG; [exact HG | |].
    + apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [exact HAs | | lia | lia].
      apply (T_piU _ _ _ (lvl kA) j); [exact HAc | | lia | lia].
      apply ty_Elc; [exact HG2 | exact HBg | apply T_tt; exact HG2].
    + eapply T_lam; [exact HAs |]. eapply T_lam; [exact HAc |].
      apply ty_errc; [exact HG2 | exact HBg | apply T_tt; exact HG2].
  - apply T_tt, HG.
Qed.

Lemma piE_ren kA kB EA EB r : tren r (piE kA kB EA EB) = piE kA kB (tren r EA) (tren (upr r) EB).
Proof.
  destruct kB; cbn [piE]; unfold mkT, mkG; cbn [tren];
    rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren; cbn [tren];
    rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren; cbn [tren]; rewrite ?Elc_ren, ?errc_ren;
    rewrite ?sh_wk, ?sh_p2, ?sh_rfac, ?sh_rgc; reflexivity.
Qed.

(** The type of validity predicates of a relevant code tuple. *)
Lemma PredTy_mkT G i E0 e0 F c0 :
  twf G -> tty G E0 (tSort (TU i)) -> tty G e0 E0 -> tty (E0 :: G) F (tSort (TU i)) ->
  tty G c0 (tPi E0 (tApp (twk (tLam F)) (tV 0))) ->
  teq G (PredTy (kT i) (mkT E0 e0 (tLam F) c0)) (tPi E0 (tPi F (tSort TS))) (tSort (TU (S i))).
Proof.
  intros HG HE He HF Hc. assert (HG1 : twf (E0 :: G)) by (eapply twf_cons; eauto).
  assert (HC : tty G (tLam F) (tPi E0 (tSort (TU i)))) by (eapply T_lam; eauto).
  apply E_sym. eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU i) (TU (max i 0))); [exact HE | apply E_sym, eq_cE_mkT; auto |] | cbn; lia].
  apply (C_pi _ _ _ _ _ (TU i) (TU 0)); [exact HF | | apply E_refl, T_sortS; eapply twf_cons; eauto].
  eapply E_trans; [apply E_sym; eapply eq_beta_wk; eauto |].
  eapply (C_app' _ _ _ _ _ (twk E0) (tSort (TU i))); [| apply E_refl; eapply T_var'; [exact HG1 | reflexivity] | reflexivity].
  apply E_sym. change (twk (mkT E0 e0 (tLam F) c0)) with (mkT (twk E0) (twk e0) (twk (tLam F)) (twk c0)).
  apply eq_cC_mkT; [exact HG1 | | | |].
  - eapply T_wk'; [exact HE | exact HE | reflexivity].
  - eapply T_wk'; [exact He | exact HE | reflexivity].
  - eapply T_wk'; [exact HC | exact HE | reflexivity].
  - eapply T_wk'; [exact Hc | exact HE | cbn; rn].
Qed.

(** ** Renaming conditions *)

Ltac cond_tail := match goal with
  | E : context [tnth ?Γ ?n] |- _ =>
      let Hn := fresh "Hn" in let t0 := fresh "t0" in
      destruct (tnth Γ n) as [t0|] eqn:Hn; cbn in E; [injection E as <-; cbn; rewrite ?Hn; cbn; f_equal; rn | discriminate]
  end.
Ltac cond_head := match goal with E : Some _ = Some _ |- _ => injection E as <-; cbn; f_equal; rn end.
Ltac cond0 := unfold rC, rfac, rgc, plus; let n := fresh "n" in let B := fresh "B" in let E := fresh "E" in
  intros n B E; cond_tail.
Ltac cond1 := unfold rC, rfac, rgc, plus; let n := fresh "n" in let B := fresh "B" in let E := fresh "E" in
  intros [|n] B E; cbn in E; [cond_head | cond_tail].
Ltac cond2 := unfold rC, rfac, rgc, plus; let n := fresh "n" in let B := fresh "B" in let E := fresh "E" in
  intros [|[|n]] B E; cbn in E; [cond_head | cond_head | cond_tail].

(** ** The contracted code of a Π-type with relevant codomain *)

Section PiCT.
  Context (Γ : list ttm) (kA : kind) (j : nat) (EcA CA EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA))
    (HB : tty (Ele kA EcA :: Γ) EB (codeTy (kT j)))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kT j) (tren rgc EB))).

  Local Notation kB := (kT j).
  Local Notation E0' := (E0 kA kB EcA EB).
  Local Notation Ff' := (Ff kA kB EcA EB).
  Local Notation m := (max (lvl kA) j).

  Lemma pc_G1 : twf (E0' :: Γ). Proof. eapply twf_cons; [exact HG | apply ty_E0; auto]. Qed.
  Lemma pc_G2 : twf (Ff' :: E0' :: Γ). Proof. eapply twf_cons; [exact pc_G1 | apply ty_Ff; auto]. Qed.
  Local Notation Γ2 := (Ff' :: E0' :: Γ).

  Lemma pc_A2 : tty Γ2 (tren (plus 2) EcA) (codeTy kA).
  Proof. rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact pc_G2 | cond0 | exact HA]. Qed.
  Lemma pc_G3 : twf (Ele kA (tren (plus 2) EcA) :: Γ2). Proof. apply twf_extE; [exact pc_G2 | exact pc_A2]. Qed.
  Local Notation Γ3 := (Ele kA (tren (plus 2) EcA) :: Γ2).

  Lemma pc_A3 : tty Γ3 (tren (plus 3) EcA) (codeTy kA).
  Proof. rewrite <- (codeTy_ren (plus 3)). eapply ty_ren; [exact pc_G3 | cond0 | exact HA]. Qed.
  Lemma pc_c3 : tty Γ3 (Elc kA (tren (plus 3) EcA) (tV 0)) (tSort (TU (lvl kA))).
  Proof. apply ty_Elc; [exact pc_G3 | exact pc_A3 | eapply T_var'; [exact pc_G3 | cbn; rn]]. Qed.
  Lemma pc_G4 : twf (Elc kA (tren (plus 3) EcA) (tV 0) :: Γ3). Proof. eapply twf_cons; [exact pc_G3 | exact pc_c3]. Qed.
  Local Notation Γ4 := (Elc kA (tren (plus 3) EcA) (tV 0) :: Γ3).

  Lemma pc_A4 : tty Γ4 (tren (plus 4) EcA) (codeTy kA).
  Proof. rewrite <- (codeTy_ren (plus 4)). eapply ty_ren; [exact pc_G4 | cond0 | exact HA]. Qed.
  Lemma pc_CA4 : tty Γ4 (tren (plus 4) CA) (PredTy kA (tren (plus 4) EcA)).
  Proof. rewrite <- PredTy_ren. eapply ty_ren; [exact pc_G4 | cond0 | exact HCA]. Qed.
  Lemma pc_v4 : tty Γ4 (Elv kA (tren (plus 4) CA) (tV 1) (tV 0)) (tSort TS).
  Proof.
    apply (ty_Elv _ _ (tren (plus 4) EcA)); [exact pc_G4 | exact pc_A4 | exact pc_CA4 | |].
    - eapply T_var'; [exact pc_G4 | cbn; rn].
    - eapply T_var'; [exact pc_G4 | cbn; rn].
  Qed.
  Lemma pc_G5 : twf (Elv kA (tren (plus 4) CA) (tV 1) (tV 0) :: Γ4). Proof. eapply twf_cons; [exact pc_G4 | exact pc_v4]. Qed.
  Local Notation Γ5 := (Elv kA (tren (plus 4) CA) (tV 1) (tV 0) :: Γ4).

  Lemma pc_G1' : twf (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ).
  Proof. apply twf_extC; auto. Qed.

  Lemma pc_EB2 : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) (tren rgc EB) (codeTy kB).
  Proof. rewrite <- (codeTy_ren rgc). eapply ty_ren; [exact pc_G1' | apply rgc_cond; reflexivity | exact HB]. Qed.

  Lemma pc_rC5 : forall n B, tnth (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) n = Some B -> tnth Γ5 (rC 5 n) = Some (tren (rC 5) B).
  Proof. cond2. Qed.

  Lemma pc_EB5 : tty Γ5 (tren (rC 5) (tren rgc EB)) (codeTy kB).
  Proof. rewrite <- (codeTy_ren (rC 5)). eapply ty_ren; [exact pc_G5 | exact pc_rC5 | exact pc_EB2]. Qed.

  Lemma pc_CB5 : tty Γ5 (tren (rC 5) CB) (PredTy kB (tren (rC 5) (tren rgc EB))).
  Proof. rewrite <- PredTy_ren. eapply ty_ren; [exact pc_G5 | exact pc_rC5 | exact HCB]. Qed.
End PiCT.

Section PiCT2.
  Context (Γ : list ttm) (kA : kind) (j : nat) (EcA CA EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA))
    (HB : tty (Ele kA EcA :: Γ) EB (codeTy (kT j)))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kT j) (tren rgc EB))).

  Local Notation kB := (kT j).
  Local Notation E0' := (E0 kA kB EcA EB).
  Local Notation Ff' := (Ff kA kB EcA EB).
  Local Notation Γ2 := (Ff' :: E0' :: Γ).
  Local Notation Γ3 := (Ele kA (tren (plus 2) EcA) :: Γ2).
  Local Notation Γ4 := (Elc kA (tren (plus 3) EcA) (tV 0) :: Γ3).
  Local Notation Γ5 := (Elv kA (tren (plus 4) CA) (tV 1) (tV 0) :: Γ4).
  Let G5 := pc_G5 Γ kA j EcA CA EB HG HA HCA HB.

  Lemma pc_f2 : tty Γ5 (tApp (tV 4) (tV 2)) (Ele kB (tren (rC 5) (tren rgc EB))).
  Proof.
    eapply (T_app' _ _ _ (Ele kA (tren (plus 5) EcA)) (Ele kB (tren (upr (plus 5)) EB))).
    - eapply T_var'; [exact G5 | cbn; unfold E0; rn].
    - eapply T_var'; [exact G5 | cbn; rn].
    - unfold rC, rgc. sn.
  Qed.

  Lemma pc_cf : tty Γ5 (tApp2 (tV 3) (tV 2) (tV 1)) (Elc kB (tren (rC 5) (tren rgc EB)) (tApp (tV 4) (tV 2))).
  Proof.
    eapply (T_app2 _ _ _ _ (Ele kA (tren (plus 5) EcA)) (Elc kA (tren (plus 6) EcA) (tV 0))
                           (Elc kB (tren (upr (upr (plus 4))) (tren rfac EB)) (tApp (tV 6) (tV 1)))).
    - eapply T_var'; [exact G5 | cbn; unfold Ff; rn].
    - eapply T_var'; [exact G5 | cbn; rn].
    - eapply T_var'; [exact G5 | cbn; sn].
    - unfold rC, rgc, rfac. sn.
  Qed.
End PiCT2.
