(** * Soundness: dependent products. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound.

#[local] Hint Extern 1 (twf _) => tw : core.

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

Ltac pwq := first [ reflexivity | cbn; f_equal; lia ].
Ltac sdec := first
  [ reflexivity
  | apply tsubst_ext; intros [|[|[|[|[|[|[|?]]]]]]]; pwq
  | apply tsubst_id_ext; intros [|[|[|[|[|[|[|?]]]]]]]; pwq
  | symmetry; apply tsubst_id_ext; intros [|[|[|[|[|[|[|?]]]]]]]; pwq
  | apply f_equal; sdec
  | apply f_equal2; sdec
  | apply f_equal3; sdec ].

Ltac sn := unfold tinst, tinst2, twk, tApp2, tApp3;
  rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub,
          ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren, ?codeTy_ren;
  cbn [tsubst tren ups upr scons];
  rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub,
          ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren, ?codeTy_ren;
  unfold twk; cbn [tren]; rewrite ?tren_as_tsubst, ?tsubst_tsubst; cbn [tsubst ups scons];
  unfold twk; cbn [tren]; rewrite ?tren_as_tsubst, ?tsubst_tsubst; cbn [tsubst ups scons]; try solve [sdec].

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

Definition body5 kA kB EcA CA CB :=
  tPi (Ele kA (tren (plus 2) EcA)) (tPi (Elc kA (tren (plus 3) EcA) (tV 0))
    (tPi (Elv kA (tren (plus 4) CA) (tV 1) (tV 0))
      (Elv kB (tren (rC 5) CB) (tApp (tV 4) (tV 2)) (tApp2 (tV 3) (tV 2) (tV 1))))).

Lemma ty_body5 Γ kA j EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy (kT j)) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kT j) (tren rgc EB)) ->
  tty (Ff kA (kT j) EcA EB :: E0 kA (kT j) EcA EB :: Γ) (body5 kA (kT j) EcA CA CB) (tSort TS).
Proof.
  intros HG HA HCA HB HCB.
  pose proof (pc_G5 Γ kA j EcA CA EB HG HA HCA HB) as G5.
  pose proof (pc_G2 Γ kA j EcA EB HG HA HB) as G2.
  assert (Hbody : tty (Elv kA (tren (plus 4) CA) (tV 1) (tV 0) :: Elc kA (tren (plus 3) EcA) (tV 0) ::
                       Ele kA (tren (plus 2) EcA) :: Ff kA (kT j) EcA EB :: E0 kA (kT j) EcA EB :: Γ)
                  (Elv (kT j) (tren (rC 5) CB) (tApp (tV 4) (tV 2)) (tApp2 (tV 3) (tV 2) (tV 1))) (tSort TS)).
  { apply (ty_Elv _ _ (tren (rC 5) (tren rgc EB))); [exact G5 | eapply pc_EB5; eauto | eapply pc_CB5; eauto | |].
    - eapply pc_f2; eauto.
    - eapply pc_cf; eauto. }
  unfold body5.
  eapply T_piS; [apply ty_Ele; [exact G2 | eapply pc_A2; eauto] |].
  eapply T_piS; [exact (pc_c3 Γ kA j EcA EB HG HA HB) |].
  eapply T_piS; [exact (pc_v4 Γ kA j EcA CA EB HG HA HCA HB) | exact Hbody].
Qed.

Lemma ty_piC_T Γ kA j EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy (kT j)) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kT j) (tren rgc EB)) ->
  tty Γ (piC kA (kT j) EcA CA CB) (PredTy (kpi kA (kT j)) (piE kA (kT j) EcA EB)).
Proof.
  intros HG HA HCA HB HCB.
  cbn [kpi piE piC].
  eapply T_conv; [| apply E_sym, PredTy_mkT;
     [exact HG | exact (ty_E0 Γ kA (kT j) EcA EB HG HA HB) | exact (ty_e0 Γ kA (kT j) EcA EB HG HA HB)
     | exact (ty_Ff Γ kA (kT j) EcA EB HG HA HB) |]].
  - eapply T_lam; [exact (ty_E0 Γ kA (kT j) EcA EB HG HA HB) |].
    eapply T_lam; [exact (ty_Ff Γ kA (kT j) EcA EB HG HA HB) |].
    exact (ty_body5 Γ kA j EcA CA EB CB HG HA HCA HB HCB).
  - eapply ty_code_c0; [exact HG | exact (ty_E0 Γ kA (kT j) EcA EB HG HA HB) | exact (ty_Ff Γ kA (kT j) EcA EB HG HA HB) |].
    exact (ty_fc0 Γ kA (kT j) EcA EB HG HA HB).
Qed.

Section PiCG.
  Context (Γ : list ttm) (kA kB : kind) (EcA CA EB CB : ttm) (HG : twf Γ)
    (HA : tty Γ EcA (codeTy kA)) (HCA : tty Γ CA (PredTy kA EcA))
    (HB : tty (Ele kA EcA :: Γ) EB (codeTy kB))
    (HCB : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy kB (tren rgc EB))).

  Lemma pg_D2 : twf (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ). Proof. apply twf_extC; auto. Qed.
  Lemma pg_EB2 : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) (tren rgc EB) (codeTy kB).
  Proof. rewrite <- (codeTy_ren rgc). eapply ty_ren; [exact pg_D2 | apply rgc_cond; reflexivity | exact HB]. Qed.
  Lemma pg_As : tty Γ (Ele kA EcA) (tSort (TU (lvl kA))). Proof. apply ty_Ele; auto. Qed.

  (** A context [x : X, a : |A|, c : A_c a, v : A_v a c], used for the Π
      over [X] of the validity of the codomain. *)
  Section Over.
    Context (X : ttm) (s : tsrt) (HX : tty Γ X (tSort s)).
    Lemma pg_G1 : twf (X :: Γ). Proof. eapply twf_cons; eauto. Qed.
    Lemma pg_A1 : tty (X :: Γ) (twk EcA) (codeTy kA). Proof. eapply ty_wkcode; eauto. Qed.
    Lemma pg_G2 : twf (Ele kA (twk EcA) :: X :: Γ). Proof. apply twf_extE; [exact pg_G1 | exact pg_A1]. Qed.
    Lemma pg_A2 : tty (Ele kA (twk EcA) :: X :: Γ) (tren (plus 2) EcA) (codeTy kA).
    Proof. rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact pg_G2 | cond0 | exact HA]. Qed.
    Lemma pg_c2 : tty (Ele kA (twk EcA) :: X :: Γ) (Elc kA (tren (plus 2) EcA) (tV 0)) (tSort (TU (lvl kA))).
    Proof. apply ty_Elc; [exact pg_G2 | exact pg_A2 | eapply T_var'; [exact pg_G2 | cbn; rn]]. Qed.
    Local Notation Γ3 := (Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: X :: Γ).
    Lemma pg_G3 : twf Γ3. Proof. eapply twf_cons; [exact pg_G2 | exact pg_c2]. Qed.
    Lemma pg_A3 : tty Γ3 (tren (plus 3) EcA) (codeTy kA).
    Proof. rewrite <- (codeTy_ren (plus 3)). eapply ty_ren; [exact pg_G3 | cond0 | exact HA]. Qed.
    Lemma pg_v3 : tty Γ3 (Elv kA (tren (plus 3) CA) (tV 1) (tV 0)) (tSort TS).
    Proof.
      apply (ty_Elv _ _ (tren (plus 3) EcA)); [exact pg_G3 | exact pg_A3 | | |].
      - rewrite <- PredTy_ren. eapply ty_ren; [exact pg_G3 | cond0 | exact HCA].
      - eapply T_var'; [exact pg_G3 | cbn; rn].
      - eapply T_var'; [exact pg_G3 | cbn; rn].
    Qed.
    Local Notation Γ4 := (Elv kA (tren (plus 3) CA) (tV 1) (tV 0) :: Γ3).
    Lemma pg_G4 : twf Γ4. Proof. eapply twf_cons; [exact pg_G3 | exact pg_v3]. Qed.
    Lemma pg_rC4 : forall n B, tnth (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) n = Some B ->
      tnth Γ4 (rC 4 n) = Some (tren (rC 4) B).
    Proof. cond2. Qed.
    Lemma pg_EB4 : tty Γ4 (tren (rC 4) (tren rgc EB)) (codeTy kB).
    Proof. rewrite <- (codeTy_ren (rC 4)). eapply ty_ren; [exact pg_G4 | exact pg_rC4 | exact pg_EB2]. Qed.
    Lemma pg_CB4 : tty Γ4 (tren (rC 4) CB) (PredTy kB (tren (rC 4) (tren rgc EB))).
    Proof. rewrite <- PredTy_ren. eapply ty_ren; [exact pg_G4 | exact pg_rC4 | exact HCB]. Qed.
  End Over.
End PiCG.

Lemma ty_piC_G Γ kA j EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy (kG j)) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kG j) (tren rgc EB)) ->
  tty Γ (piC kA (kG j) EcA CA CB) (PredTy (kpi kA (kG j)) (piE kA (kG j) EcA EB)).
Proof.
  intros HG HA HCA HB HCB.
  set (G0 := tPi (Ele kA EcA) (tPi (Elc kA (twk EcA) (tV 0)) (Elc (kG j) (tren rgc EB) tTt))).
  assert (HG0 : tty Γ G0 (tSort (TU (max (lvl kA) j)))).
  { apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [eapply pg_As; eauto | | lia | lia].
    apply (T_piU _ _ _ (lvl kA) j); [| | lia | lia].
    - apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact HA | eapply pg_As; eauto] | apply ty_v0E; auto].
    - apply ty_Elc; [eapply pg_D2; eauto | eapply pg_EB2; eauto | apply T_tt; eapply pg_D2; eauto]. }
  assert (Hg0 : tty Γ (tLam (tLam (errc (kG j) (tren rgc EB) tTt))) G0).
  { eapply T_lam; [eapply pg_As; eauto |]. eapply T_lam; [apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact HA | eapply pg_As; eauto] | apply ty_v0E; auto] |].
    apply ty_errc; [eapply pg_D2; eauto | eapply pg_EB2; eauto | apply T_tt; eapply pg_D2; eauto]. }
  cbn [kpi piE piC PredTy].
  eapply T_conv; [| eapply (C_pi _ _ _ _ _ (TU (max (lvl kA) j)) (TU 0));
     [exact HG0 | apply E_sym, eq_fst_mkG; eauto | apply E_refl, T_sortS; eapply twf_cons; eauto]].
  assert (G4 : twf (Elv kA (tren (plus 3) CA) (tV 1) (tV 0) :: Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: G0 :: Γ))
    by (eapply pg_G4; eauto).
  eapply T_lam; [exact HG0 |].
  eapply T_piS; [apply ty_Ele; [eapply pg_G1; eauto | eapply pg_A1; eauto] |].
  eapply T_piS; [eapply pg_c2; eauto |].
  eapply T_piS; [eapply pg_v3; eauto |].
  apply (ty_Elv _ _ (tren (rC 4) (tren rgc EB))); [exact G4 | eapply pg_EB4; eauto | eapply pg_CB4; eauto | apply T_tt, G4 |].
  eapply (T_app2 _ _ _ _ (Ele kA (tren (plus 4) EcA)) (Elc kA (tren (plus 5) EcA) (tV 0))
                         (Elc (kG j) (tren (upr (upr (plus 4))) (tren rgc EB)) tTt)).
  - eapply T_var'; [exact G4 | cbn; subst G0; rn].
  - eapply T_var'; [exact G4 | cbn; rn].
  - eapply T_var'; [exact G4 | cbn; sn].
  - unfold rC, rgc. sn.
Qed.

Lemma ty_piC_P Γ kA EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy kP) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy kP (tren rgc EB)) ->
  tty Γ (piC kA kP EcA CA CB) (PredTy (kpi kA kP) (piE kA kP EcA EB)).
Proof.
  intros HG HA HCA HB HCB. cbn [kpi piE piC PredTy].
  assert (HX : tty Γ (tUnit) (tSort (TU 0))) by (apply T_unit, HG).
  assert (HD2 : twf (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ)) by (eapply pg_D2; eauto).
  assert (HA1 : tty (Ele kA EcA :: Γ) (twk EcA) (codeTy kA)) by (eapply ty_wkcode; [exact HA | eapply pg_As; eauto]).
  assert (HV : tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) (Elv kA (tren (plus 2) CA) (tV 1) (tV 0)) (tSort TS)).
  { apply (ty_Elv _ _ (tren (plus 2) EcA)); [exact HD2 | | | |].
    - rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HD2 | cond0 | exact HA].
    - rewrite <- PredTy_ren. eapply ty_ren; [exact HD2 | cond0 | exact HCA].
    - eapply T_var'; [exact HD2 | cbn; rn].
    - eapply T_var'; [exact HD2 | cbn; rn]. }
  assert (HD3 : twf (Elv kA (tren (plus 2) CA) (tV 1) (tV 0) :: Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ))
    by (eapply twf_cons; eauto).
  eapply T_piS; [eapply pg_As; eauto |].
  eapply T_piS; [apply ty_Elc; [apply twf_extE; auto | exact HA1 | apply ty_v0E; auto] |].
  eapply T_piS; [exact HV |].
  change (tty (Elv kA (tren (plus 2) CA) (tV 1) (tV 0) :: Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ)
    (tren (rC 3) CB) (tren (rC 3) (PredTy kP (tren rgc EB)))).
  eapply ty_ren; [exact HD3 | | exact HCB].
  cond2.
Qed.

Lemma ty_piC Γ kA kB EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy kB) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy kB (tren rgc EB)) ->
  tty Γ (piC kA kB EcA CA CB) (PredTy (kpi kA kB) (piE kA kB EcA EB)).
Proof. destruct kB; [apply ty_piC_T | apply ty_piC_G | apply ty_piC_P]. Qed.

(** ** Moving the erased code of a binder body into the contracted layer *)

Lemma upr_ece_cond G A kA :
  forall n B, tnth (Ele kA (E A) :: ctxE G) n = Some B ->
  tnth (Ele kA (Ec A) :: ctxC G) (upr ece n) = Some (tren (upr ece) B).
Proof.
  intros [|n] B E'; cbn in E' |- *.
  - injection E' as <-. f_equal. unfold Ec. rewrite sh_wk, Ele_ren. reflexivity.
  - rewrite nthC_ece. destruct (tnth (ctxE G) n); cbn in E' |- *; [|discriminate].
    injection E' as <-. f_equal. rewrite sh_wk. reflexivity.
Qed.

Lemma Ec_rgc t : Ec t = tren rgc (tren (upr ece) (E t)).
Proof. unfold Ec. rewrite tren_tren. apply tren_ext. unfold rgc, ece. intros [|n]; cbn; lia. Qed.

Lemma ty_EB_C G A kA B kB : twf (Ele kA (Ec A) :: ctxC G) ->
  tty (Ele kA (E A) :: ctxE G) (E B) (codeTy kB) ->
  tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB).
Proof. intros HG H. rewrite <- (codeTy_ren (upr ece)). eapply ty_ren; [exact HG | apply upr_ece_cond | exact H]. Qed.

Lemma Ec_pi kA kB A B : Ec (tpi kA kB A B) = piE kA kB (Ec A) (tren (upr ece) (E B)).
Proof. unfold Ec at 1. cbn [E]. apply piE_ren. Qed.

(** ** Π-formation *)

Lemma piC_typed G A B kA kB :
  twf (ctxC (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) -> tty (ctxE (evar A kA :: G)) (E B) (codeTy kB) ->
  tty (ctxC G) (C A) (PredTy kA (Ec A)) -> tty (ctxC (evar A kA :: G)) (C B) (PredTy kB (Ec B)) ->
  tty (ctxC G) (C (tpi kA kB A B)) (PredTy (kpi kA kB) (Ec (tpi kA kB A B))).
Proof.
  intros HwC1 EA EB CA CB. pose proof (proj1 (twf_inv _ _ HwC1)) as H1. pose proof (proj1 (twf_inv _ _ H1)) as H0.
  rewrite Ec_pi. cbn [C]. apply ty_piC; [exact H0 | apply eC_code; auto | exact CA | |].
  - apply ty_EB_C; [exact H1 | exact EB].
  - rewrite <- Ec_rgc. exact CB.
Qed.

Lemma pi_typed q G A B kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB -> Vty q G (tpi kA kB A B) (kpi kA kB).
Proof.
  intros HW [EA CA] [EB CB]. pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as HW1.
  split; [cbn [E]; apply ty_piE; [destruct HW as (H0 & _); exact H0 | exact EA | exact EB] |].
  intros Hq2. apply piC_typed; auto. destruct HW1 as (_ & H & _). apply H; lia.
Qed.

(** ** Π-formation *)

Lemma s_piform G A B kA kB :
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort kB) (usort kB) ->
  Ptyp G (tpi kA kB A B) (Syntax.tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA1 & HA2 & _).
  assert (VA : Vty q G A kA) by (apply Vty_code; auto; intros; apply HA2; lia).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IH2 q Hq HW1) as (_ & HB1 & HB2 & _).
  assert (VB : Vty q (evar A kA :: G) B kB) by (apply Vty_code; auto; intros; apply HB2; lia).
  destruct VA as [EA _]. destruct VB as [EB _].
  apply s_code; [exact HW | cbn [E]; apply ty_piE; [destruct HW as (H0 & _); exact H0 | exact EA | exact EB] | | reflexivity].
  intros Hq1. destruct HW as (HwE & HwC & HwV & Hok).
  assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); auto).
  apply piC_typed; [exact HwC1 | exact EA | exact EB | |].
  - specialize (HA2 Hq1). unfold Ec in HA2 at 1. rewrite E_sort_ren in HA2.
    eapply T_conv; [exact HA2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
  - specialize (HB2 Hq1). unfold Ec in HB2 at 1. rewrite E_sort_ren in HB2.
    eapply T_conv; [exact HB2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
Qed.

(** ** β-reduction helpers *)

Lemma ty_sub_under Γ A B b T x s :
  twf Γ -> tty Γ x A -> tty Γ (tinst B x) (tSort s) -> tty (B :: A :: Γ) b T ->
  tty (tinst B x :: Γ) (tsubst (ups (scons x tV)) b) (tsubst (ups (scons x tV)) T).
Proof.
  intros HG Hx HB Hb. destruct subst_lemma as [_ [H _]]. eapply H; [exact Hb | |].
  - eapply twf_cons; eauto.
  - apply (sbs_up _ _ _ _ s); [exact HG | | exact HB].
    intros [|n] C' E'; cbn in E' |- *.
    + injection E' as <-. rewrite sc_wk. exact Hx.
    + destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-. rewrite sc_wk.
      apply T_var; [exact HG | exact Hn].
Qed.

Lemma tinst2_split b x y : tinst (tsubst (ups (scons x tV)) b) y = tinst2 b x y.
Proof.
  unfold tinst, tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity |].
  unfold twk. rewrite tsubst_tren. cbn. apply tsubst_id.
Qed.

Lemma eq_beta2 Γ A B b T x y s1 s2 :
  twf Γ -> tty Γ A (tSort s1) -> tty (A :: Γ) B (tSort s2) -> tty (B :: A :: Γ) b T ->
  tty Γ x A -> tty Γ y (tinst B x) ->
  teq Γ (tApp2 (tLam (tLam b)) x y) (tinst2 b x y) (tinst2 T x y).
Proof.
  intros HG HA HB Hb Hx Hy.
  assert (HBx : tty Γ (tinst B x) (tSort s2)) by (change (tSort s2) with (tinst (tSort s2) x); eapply T_subst; eauto).
  unfold tApp2. eapply E_trans.
  - eapply C_app'; [| apply E_refl, Hy |].
    + apply (E_beta Γ A (tLam b) (tPi B T) x s1); [exact HA | eapply T_lam; eauto | exact Hx].
    + cbn [tinst]. unfold tinst at 1. cbn [tsubst]. rewrite <- tinst2_split. reflexivity.
  - cbn [tinst]. unfold tinst at 1. cbn [tsubst]. rewrite <- !tinst2_split.
    apply (E_beta Γ (tinst B x) (tsubst (ups (scons x tV)) b) (tsubst (ups (scons x tV)) T) y s2);
      [exact HBx | eapply ty_sub_under; eauto | exact Hy].
Qed.

(** ** Renamings as context morphisms *)

Definition rok (r : nat -> nat) (Γ Δ : list ttm) : Prop :=
  forall n B, tnth Γ n = Some B -> tnth Δ (r n) = Some (tren r B).

Lemma rok_up r Γ Δ A : rok r Γ Δ -> rok (upr r) (A :: Γ) (tren r A :: Δ).
Proof.
  intros H [|n] B E'; cbn in E' |- *.
  - injection E' as <-. f_equal. symmetry. apply sh_wk.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    rewrite (H n t Hn). cbn. f_equal. symmetry. apply sh_wk.
Qed.

Lemma rok_wk X Γ : rok S Γ (X :: Γ).
Proof. intros n B E'. cbn. rewrite E'. reflexivity. Qed.

Lemma rok_comp r r' Γ Δ Θ : rok r Γ Δ -> rok r' Δ Θ -> rok (fun n => r' (r n)) Γ Θ.
Proof. intros H1 H2 n B E'. rewrite (H2 _ _ (H1 _ _ E')). f_equal. apply tren_tren. Qed.

Lemma eq_beta_ren r Γ Δ A b B k s : twf Δ -> rok r Γ Δ -> tty Γ A (tSort s) -> tty (A :: Γ) b B ->
  tty Δ (tV k) (tren r A) ->
  teq Δ (tApp (tren r (tLam b)) (tV k)) (tinst (tren (upr r) b) (tV k)) (tinst (tren (upr r) B) (tV k)).
Proof.
  intros HD Hr HA Hb Hk. cbn [tren].
  assert (HA' : tty Δ (tren r A) (tSort s)) by (change (tSort s) with (tren r (tSort s)); eapply ty_ren; eauto).
  apply (E_beta _ (tren r A) _ _ _ s); [exact HA' | | exact Hk].
  eapply ty_ren; [eapply twf_cons; eauto | apply rok_up; exact Hr | exact Hb].
Qed.

(** ** Decoding a Π-code *)

Section PiDec.
  Context (Γ : list ttm) (kA : kind) (EA EB : ttm) (HG : twf Γ)
    (HA : tty Γ EA (codeTy kA)).

  Lemma eq_Ele_piT j (HB : tty (Ele kA EA :: Γ) EB (codeTy (kT j))) :
    teq Γ (Ele (kpi kA (kT j)) (piE kA (kT j) EA EB)) (E0 kA (kT j) EA EB) (tSort (TU (max (lvl kA) j))).
  Proof.
    cbn [kpi piE]. unfold Ele at 1. apply eq_cE_mkT; [exact HG | exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_e0 _ _ _ _ _ HG HA HB) | |].
    - eapply T_lam; [exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_Ff _ _ _ _ _ HG HA HB)].
    - eapply ty_code_c0; [exact HG | exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_Ff _ _ _ _ _ HG HA HB) | exact (ty_fc0 _ _ _ _ _ HG HA HB)].
  Qed.

  Lemma inst_Ff kB x : tinst (Ff kA kB EA EB) x =
    tPi (Ele kA EA) (tPi (Elc kA (twk EA) (tV 0)) (Elc kB (tren rgc EB) (tApp (twk (twk x)) (tV 1)))).
  Proof. unfold Ff. unfold rfac, rgc. sn. Qed.

  Lemma eq_Elc_piT j x (HB : tty (Ele kA EA :: Γ) EB (codeTy (kT j))) (Hx : tty Γ x (E0 kA (kT j) EA EB)) :
    teq Γ (Elc (kpi kA (kT j)) (piE kA (kT j) EA EB) x)
      (tPi (Ele kA EA) (tPi (Elc kA (twk EA) (tV 0)) (Elc (kT j) (tren rgc EB) (tApp (twk (twk x)) (tV 1)))))
      (tSort (TU (max (lvl kA) j))).
  Proof.
    rewrite <- inst_Ff. cbn [kpi piE]. unfold Elc at 1. eapply E_trans.
    - eapply (C_app' _ _ _ _ _ (E0 kA (kT j) EA EB) (tSort (TU (max (lvl kA) j)))); [| apply E_refl, Hx | reflexivity].
      apply eq_cC_mkT; [exact HG | exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_e0 _ _ _ _ _ HG HA HB) | |].
      + eapply T_lam; [exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_Ff _ _ _ _ _ HG HA HB)].
      + eapply ty_code_c0; [exact HG | exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_Ff _ _ _ _ _ HG HA HB) | exact (ty_fc0 _ _ _ _ _ HG HA HB)].
    - change (tSort (TU (max (lvl kA) j))) with (tinst (tSort (TU (max (lvl kA) j))) x).
      eapply (E_beta _ _ _ _ _ (TU (max (lvl kA) j))); [exact (ty_E0 _ _ _ _ _ HG HA HB) | exact (ty_Ff _ _ _ _ _ HG HA HB) | exact Hx].
  Qed.

  Definition G0 kB := tPi (Ele kA EA) (tPi (Elc kA (twk EA) (tV 0)) (Elc kB (tren rgc EB) tTt)).

  Lemma eq_Elc_piG j x (HB : tty (Ele kA EA :: Γ) EB (codeTy (kG j))) :
    teq Γ (Elc (kpi kA (kG j)) (piE kA (kG j) EA EB) x) (G0 (kG j)) (tSort (TU (max (lvl kA) j))).
  Proof.
    pose proof (twf_extE _ _ _ HG HA) as HG1.
    assert (HAs : tty Γ (Ele kA EA) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
    assert (HA1 : tty (Ele kA EA :: Γ) (twk EA) (codeTy kA)) by (eapply ty_wkcode; eauto).
    assert (HAc : tty (Ele kA EA :: Γ) (Elc kA (twk EA) (tV 0)) (tSort (TU (lvl kA))))
      by (apply ty_Elc; [exact HG1 | exact HA1 | apply ty_v0E; auto]).
    assert (HG2 : twf (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ)) by (eapply twf_cons; eauto).
    assert (HBg : tty (Elc kA (twk EA) (tV 0) :: Ele kA EA :: Γ) (tren rgc EB) (codeTy (kG j))).
    { rewrite <- (codeTy_ren rgc). eapply ty_ren; [exact HG2 | apply rgc_cond; reflexivity | exact HB]. }
    cbn [kpi piE]. unfold Elc at 1. apply eq_fst_mkG; [exact HG | |].
    + apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [exact HAs | | lia | lia].
      apply (T_piU _ _ _ (lvl kA) j); [exact HAc | | lia | lia].
      apply ty_Elc; [exact HG2 | exact HBg | apply T_tt; exact HG2].
    + eapply T_lam; [exact HAs |]. eapply T_lam; [exact HAc |].
      apply ty_errc; [exact HG2 | exact HBg | apply T_tt; exact HG2].
  Qed.
End PiDec.

(** ** λ *)

Lemma ty_Eb_C G A kA b B kB : twf (Ele kA (Ec A) :: ctxC G) ->
  tty (Ele kA (E A) :: ctxE G) (E b) (Ele kB (E B)) ->
  tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E b)) (Ele kB (tren (upr ece) (E B))).
Proof. intros HG H. rewrite <- Ele_ren. eapply ty_ren; [exact HG | apply upr_ece_cond | exact H]. Qed.

Lemma Ec_lam_T j A b : Ec (tlam (kT j) A b) = tLam (tren (upr ece) (E b)). Proof. reflexivity. Qed.

Lemma s_lam_EC G A b B kA kB q : q <= ph G -> Pwfq q G -> Vty q G A kA ->
  Tbody q (evar A kA :: G) b B kB ->
  tty (ctxE G) (E (tlam kB A b)) (Ele (kpi kA kB) (E (tpi kA kB A B))) /\
  (1 <= q -> tty (ctxC G) (C (tlam kB A b)) (Elc (kpi kA kB) (Ec (tpi kA kB A B)) (Ec (tlam kB A b)))).
Proof.
  intros Hq HW [EA CA] (VB & Hb1 & Hb2 & _). pose proof (Pwfq_ext _ _ _ _ HW (conj EA CA)) as HW1.
  destruct VB as [EB _]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & Hok).
  destruct HW1 as (HwE1 & HwC1 & _). cbn [ctxE ctxC] in *. split.
  - destruct kB as [j|j|]; cbn [E isT kpi].
    + eapply T_conv; [eapply T_lam; [apply ty_Ele; [exact HwE | exact EA] | exact Hb1] | apply E_sym, eq_Ele_piT; [exact HwE | exact EA | exact EB]].
    + unfold Ele. apply T_tt; auto.
    + unfold Ele. apply T_tt; auto.
  - intros Hq1. specialize (Hb2 Hq1). specialize (HwC1 Hq1).
    pose proof (proj1 (twf_inv _ _ HwC1)) as HG1.
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (EB' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB)) by (apply ty_EB_C; auto).
    rewrite Ec_pi. destruct kB as [j|j|]; cbn [C isP].
    + rewrite Ec_lam_T.
      assert (Hx : tty (ctxC G) (tLam (tren (upr ece) (E b))) (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))).
      { eapply T_lam; [apply ty_Ele; auto | apply ty_Eb_C; auto]. }
      eapply T_conv; [| apply E_sym, eq_Elc_piT; auto].
      cbn in Hb2. rewrite (Ec_rgc B) in Hb2.
      set (Eb' := tren (upr ece) (E b)) in *. set (EB'' := tren (upr ece) (E B)) in *.
      assert (HAs : tty (ctxC G) (Ele kA (Ec A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
      assert (HA1 : tty (Ele kA (Ec A) :: ctxC G) (twk (Ec A)) (codeTy kA)) by (eapply ty_wkcode; eauto).
      assert (HAc : tty (Ele kA (Ec A) :: ctxC G) (Elc kA (twk (Ec A)) (tV 0)) (tSort (TU (lvl kA))))
        by (apply ty_Elc; [auto | exact HA1 | apply ty_v0E; auto]).
      assert (Hbeta : teq (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G)
                        (tApp (twk (twk (tLam Eb'))) (tV 1)) (Ec b) (Ele (kT j) (tren rgc EB''))).
      { replace (twk (twk (tLam Eb'))) with (tren (fun n => S (S n)) (tLam Eb')) by (unfold twk; rewrite tren_tren; reflexivity).
        replace (Ec b) with (tinst (tren (upr (fun n => S (S n))) Eb') (tV 1))
          by (subst Eb'; unfold Ec; unfold ece; sn).
        replace (Ele (kT j) (tren rgc EB'')) with (tinst (tren (upr (fun n => S (S n))) (Ele (kT j) EB'')) (tV 1))
          by (unfold rgc; sn).
        apply (eq_beta_ren (fun n => S (S n)) (ctxC G) _ (Ele kA (Ec A)) Eb' (Ele (kT j) EB'') 1 (TU (lvl kA)));
          [auto | | exact HAs | apply ty_Eb_C; auto |].
        - eapply (rok_comp S S); apply rok_wk.
        - eapply T_var'; [auto | cbn; rn]. }
      eapply T_conv; [eapply T_lam; [exact HAs |]; eapply T_lam; [exact HAc | exact Hb2] |].
      apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU (max (lvl kA) j))); [exact HAs | apply E_refl, HAs |].
      eapply eq_lift; [apply (C_pi _ _ _ _ _ (TU (lvl kA)) (TU j)); [exact HAc | apply E_refl, HAc |] | cbn; lia].
      apply eq_Elc; [auto | apply E_refl; unfold EB''; rewrite <- Ec_rgc; apply (eC_code (evar A kA :: G)); [exact HwC1 | exact EB] | apply E_sym, Hbeta].
    + cbn [kpi]. eapply T_conv; [| apply E_sym, eq_Elc_piG; auto]. unfold G0.
      eapply T_lam; [apply ty_Ele; auto |]. eapply T_lam; [apply ty_Elc; [auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto] |].
      cbn in Hb2. rewrite (Ec_rgc B) in Hb2. unfold Elc in Hb2 |- *. exact Hb2.
    + cbn [kpi]. unfold Elc. apply T_tt; auto.
Qed.

(** ** The layers as context morphisms *)

Lemma rok_up' r Γ Δ A A' : A' = tren r A -> rok r Γ Δ -> rok (upr r) (A :: Γ) (A' :: Δ).
Proof. intros ->. apply rok_up. Qed.

Lemma rok_eve G : rok eve (ctxE G) (ctxV G).
Proof. intros n B E'. rewrite nthV_eve, E'. reflexivity. Qed.

Lemma rok_evc G : rok evc (ctxC G) (ctxV G).
Proof. intros n B E'. rewrite nthV_evc, E'. reflexivity. Qed.

Lemma rok_ece G : rok ece (ctxE G) (ctxC G).
Proof. intros n B E'. rewrite nthC_ece, E'. reflexivity. Qed.

Lemma rok_V_bind G A kA :
  rok (upr (upr evc)) (ctxC (evar A kA :: G)) (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G).
Proof.
  cbn [ctxC]. apply rok_up'; [| apply rok_up'; [| apply rok_evc]].
  - rewrite Elc_ren, sh_wk, Cv_Ec. reflexivity.
  - rewrite Ele_ren, Cv_Ec. reflexivity.
Qed.

Lemma rok_E_bindV G A kA : rok (upr eve) (Ele kA (E A) :: ctxE G) (Ele kA (Ev A) :: ctxV G).
Proof. apply rok_up'; [rewrite Ele_ren; reflexivity | apply rok_eve]. Qed.

Lemma rok_plus3 X Y Z Γ : rok (fun n => S (S (S n))) Γ (X :: Y :: Z :: Γ).
Proof. eapply (rok_comp (fun n => S (S n)) S); [eapply (rok_comp S S); apply rok_wk | apply rok_wk]. Qed.

Lemma rok_plus2 X Y Γ : rok (fun n => S (S n)) Γ (X :: Y :: Γ).
Proof. eapply (rok_comp S S); apply rok_wk. Qed.

Lemma Cv_pi kA kB A B : Cv (tpi kA kB A B) = piC kA kB (Ev A) (Cv A) (tren (upr (upr evc)) (C B)).
Proof. unfold Cv at 1. cbn [C]. rewrite piC_ren, Cv_Ec. reflexivity. Qed.

Lemma Ev_pi kA kB A B : Ev (tpi kA kB A B) = piE kA kB (Ev A) (tren (upr eve) (E B)).
Proof. unfold Ev at 1. cbn [E]. apply piE_ren. Qed.

Lemma uuevc_Ec B : tren (upr (upr evc)) (Ec B) = tren rgc (tren (upr eve) (E B)).
Proof. unfold Ec. rewrite !tren_tren. apply tren_ext. unfold rgc, ece, eve. intros [|n]; cbn; [reflexivity |].
  replace (n + S n) with (S (n + n)) by lia. rewrite evc_odd. lia.
Qed.

Lemma ty_ren' D Γ r t T T' : twf Γ -> rok r D Γ -> tty D t T -> tren r T = T' -> tty Γ (tren r t) T'.
Proof. intros HG Hr H <-. eapply ty_ren; eauto. Qed.

Lemma s_lam_V_T G A b B kA j q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A kA -> Tbody q (evar A kA :: G) b B (kT j) ->
  tty (ctxV G) (V (tlam (kT j) A b))
      (Elv (kpi kA (kT j)) (Cv (tpi kA (kT j) A B)) (Ev (tlam (kT j) A b)) (Cv (tlam (kT j) A b))).
Proof.
  intros Hq2 Hq HW VA Tb.
  destruct (s_lam_EC G A b B kA (kT j) q Hq HW VA Tb) as [HE HC]. specialize (HC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (CB Hq2). specialize (Hb2 ltac:(lia)). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  destruct HW1 as (_ & HwC1 & HwV1 & _). specialize (HwV1 Hq2). specialize (HwC1 ltac:(lia)).
  set (Γ := ctxV G) in *.
  set (EB3 := tren (upr eve) (E B)). set (CB3 := tren (upr (upr evc)) (C B)).
  set (x := Ev (tlam (kT j) A b)). set (y := Cv (tlam (kT j) A b)).
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HCvA : tty Γ (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; auto).
  assert (HEB3 : tty (Ele kA (Ev A) :: Γ) EB3 (codeTy (kT j))).
  { eapply ty_ren'; [exact HG1 | apply rok_E_bindV | exact EB | apply codeTy_ren]. }
  assert (HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HCB3 : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) CB3 (PredTy (kT j) (tren rgc EB3))).
  { eapply ty_ren'; [exact HGc | apply rok_V_bind | exact CB |]. rewrite PredTy_ren, uuevc_Ec. reflexivity. }
  assert (Hx : tty Γ x (E0 kA (kT j) (Ev A) EB3)).
  { eapply T_conv; [apply eV_ty; [exact HwV | exact HE] |]. rewrite Ev_pi. apply eq_Ele_piT; auto. }
  assert (Hy : tty Γ y (tinst (Ff kA (kT j) (Ev A) EB3) x)).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact HC] |]. rewrite Ev_pi, inst_Ff. apply eq_Elc_piT; auto. }
  rewrite Cv_pi. fold CB3. unfold Elv. cbn [kpi piC]. fold (body5 kA (kT j) (Ev A) (Cv A) CB3).
  eapply T_conv; [| apply E_sym; exact (eq_beta2 Γ _ _ _ (tSort TS) x y _ _ HwV (ty_E0 _ _ _ _ _ HwV HEvA HEB3)
      (ty_Ff _ _ _ _ _ HwV HEvA HEB3) (ty_body5 _ _ _ _ _ _ _ HwV HEvA HCvA HEB3 HCB3) Hx Hy)].
  set (r3 := fun n => S (S (S n))).
  assert (Heq : tinst2 (body5 kA (kT j) (Ev A) (Cv A) CB3) x y =
    tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
      (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp2 (tren r3 y) (tV 2) (tV 1)))))).
  { clearbody x y. unfold body5, CB3, Cv, r3. unfold rC. sn. }
  rewrite Heq. clear Heq.
  cbn [ctxV] in HwV1, Hb3.
  set (Δ3 := Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) in *.
  assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto]. }
  assert (HwV1' : twf Δ3) by exact HwV1.
  assert (HAv : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (tSort TS)).
  { destruct (proj2 (twf_inv _ _ HwV1')) as [s0 Hs0].
    apply (ty_Elv _ _ (twk (twk (Ev A)))); [exact HGc | | | |].
    - eapply ty_wkcode; [eapply ty_wkcode; [exact HEvA | exact HAs] | exact HAc].
    - eapply T_wk'; [eapply T_wk'; [exact HCvA | exact HAs | reflexivity] | exact HAc |].
      unfold twk. rewrite !PredTy_ren. reflexivity.
    - eapply T_var'; [exact HGc | cbn; rn].
    - eapply T_var'; [exact HGc | cbn; rn]. }
  (* β for the erased part *)
  assert (Hbx : teq Δ3 (tApp (tren r3 x) (tV 2)) (Ev b) (Ele (kT j) (Ev B))).
  { subst x. change (Ev (tlam (kT j) A b)) with (tren eve (tLam (E b))).
    replace (Ev b) with (tinst (tren (upr r3) (tren (upr eve) (E b))) (tV 2)) by (unfold Ev, r3, eve; sn).
    replace (Ele (kT j) (Ev B)) with (tinst (tren (upr r3) (Ele (kT j) EB3)) (tV 2)) by (unfold Ev, EB3, r3, eve; sn).
    apply (eq_beta_ren r3 Γ Δ3 (Ele kA (Ev A)) _ _ 2 (TU (lvl kA))); [exact HwV1' | apply rok_plus3 | exact HAs | |].
    - eapply ty_ren'; [exact HG1 | apply rok_E_bindV | exact Hb1 | rewrite Ele_ren; reflexivity].
    - eapply T_var'; [exact HwV1' | cbn; subst r3; rn]. }
  (* β for the contracted part *)
  assert (HCb3 : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (tren (upr (upr evc)) (C b))
                   (Elc (kT j) (tren rgc EB3) (tren rgc (tren (upr eve) (E b))))).
  { eapply ty_ren'; [exact HGc | apply rok_V_bind | exact Hb2 |]. rewrite Elc_ren, !uuevc_Ec. reflexivity. }
  assert (Hby : teq Δ3 (tApp2 (tren r3 y) (tV 2) (tV 1)) (Cv b) (Elc (kT j) (Ev B) (Ev b))).
  { subst y. change (Cv (tlam (kT j) A b)) with (tren evc (tLam (tLam (C b)))). cbn [tren].
    assert (Hr : rok r3 Γ Δ3) by apply rok_plus3.
    replace (Cv b) with (tinst2 (tren (upr (upr r3)) (tren (upr (upr evc)) (C b))) (tV 2) (tV 1))
      by (unfold Cv, r3; sn).
    replace (Elc (kT j) (Ev B) (Ev b)) with
      (tinst2 (tren (upr (upr r3)) (Elc (kT j) (tren rgc EB3) (tren rgc (tren (upr eve) (E b))))) (tV 2) (tV 1))
      by (unfold Ev, EB3, r3, rgc, eve; sn).
    assert (HA1' : tty Δ3 (tren r3 (Ele kA (Ev A))) (tSort (TU (lvl kA))))
      by (eapply ty_ren'; [exact HwV1' | exact Hr | exact HAs | reflexivity]).
    assert (HB1' : tty (tren r3 (Ele kA (Ev A)) :: Δ3) (tren (upr r3) (Elc kA (twk (Ev A)) (tV 0))) (tSort (TU (lvl kA))))
      by (eapply ty_ren'; [eapply twf_cons; [exact HwV1' | exact HA1'] | apply rok_up; exact Hr | exact HAc | reflexivity]).
    apply (eq_beta2 Δ3 (tren r3 (Ele kA (Ev A))) (tren (upr r3) (Elc kA (twk (Ev A)) (tV 0))) _ _ _ _ (TU (lvl kA)) (TU (lvl kA)));
      [exact HwV1' | | | | |].
    - exact HA1'.
    - exact HB1'.
    - eapply ty_ren; [| apply rok_up, rok_up; exact Hr | exact HCb3].
      eapply twf_cons; [eapply twf_cons; [exact HwV1' | exact HA1'] | exact HB1'].
    - eapply T_var'; [exact HwV1' | cbn; subst r3; rn].
    - eapply T_var'; [exact HwV1' | cbn; subst r3; sn]. }
  change (V (tlam (kT j) A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_conv; [eapply T_lam; [exact HAs |]; eapply T_lam; [exact HAc |]; eapply T_lam; [exact HAv | exact Hb3] |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAs | apply E_refl, HAs |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAc | apply E_refl, HAc |].
  apply (C_pi _ _ _ _ _ TS TS); [exact HAv | apply E_refl, HAv |].
  eapply eq_Elv; [apply E_refl; apply (vC_pred (evar A kA :: G)); [exact HwV1' | exact CB] | apply E_sym, Hbx | apply E_sym, Hby].
Qed.

(** β for the contracted part of a λ, seen from the validity layer. *)
Lemma beta_Cv_lam G A kA b B kB :
  twf (ctxV G) -> twf (ctxV (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxC (evar A kA :: G)) (C b) (Elc kB (Ec B) (Ec b)) ->
  teq (ctxV (evar A kA :: G)) (tApp2 (tren (fun n => S (S (S n))) (tren evc (tLam (tLam (C b))))) (tV 2) (tV 1))
      (Cv b) (Elc kB (Ev B) (Ev b)).
Proof.
  intros HwV HwV1 EA Hb2. cbn [ctxV] in HwV1 |- *.
  set (Γ := ctxV G) in *. set (r3 := fun n => S (S (S n))).
  set (Δ3 := Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) in *.
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; auto).
  assert (HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto]. }
  assert (HCb3 : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (tren (upr (upr evc)) (C b))
                   (Elc kB (tren rgc (tren (upr eve) (E B))) (tren rgc (tren (upr eve) (E b))))).
  { eapply ty_ren'; [exact HGc | apply rok_V_bind | exact Hb2 |]. rewrite Elc_ren, !uuevc_Ec. reflexivity. }
  cbn [tren].
  assert (Hr : rok r3 Γ Δ3) by apply rok_plus3.
  replace (Cv b) with (tinst2 (tren (upr (upr r3)) (tren (upr (upr evc)) (C b))) (tV 2) (tV 1))
    by (unfold Cv, r3; sn).
  replace (Elc kB (Ev B) (Ev b)) with
    (tinst2 (tren (upr (upr r3)) (Elc kB (tren rgc (tren (upr eve) (E B))) (tren rgc (tren (upr eve) (E b))))) (tV 2) (tV 1))
    by (unfold Ev, r3, rgc, eve; sn).
  assert (HA1' : tty Δ3 (tren r3 (Ele kA (Ev A))) (tSort (TU (lvl kA))))
    by (eapply ty_ren'; [exact HwV1 | exact Hr | exact HAs | reflexivity]).
  assert (HB1' : tty (tren r3 (Ele kA (Ev A)) :: Δ3) (tren (upr r3) (Elc kA (twk (Ev A)) (tV 0))) (tSort (TU (lvl kA))))
    by (eapply ty_ren'; [eapply twf_cons; [exact HwV1 | exact HA1'] | apply rok_up; exact Hr | exact HAc | reflexivity]).
  apply (eq_beta2 Δ3 (tren r3 (Ele kA (Ev A))) (tren (upr r3) (Elc kA (twk (Ev A)) (tV 0))) _ _ _ _ (TU (lvl kA)) (TU (lvl kA)));
    [exact HwV1 | exact HA1' | exact HB1' | | |].
  - eapply ty_ren; [| apply rok_up, rok_up; exact Hr | exact HCb3].
    eapply twf_cons; [eapply twf_cons; [exact HwV1 | exact HA1'] | exact HB1'].
  - eapply T_var'; [exact HwV1 | cbn; subst r3; rn].
  - eapply T_var'; [exact HwV1 | cbn; subst r3; sn].
Qed.

Definition body4 kA kB EcA CA CB :=
  tPi (Ele kA (twk EcA)) (tPi (Elc kA (tren (plus 2) EcA) (tV 0))
    (tPi (Elv kA (tren (plus 3) CA) (tV 1) (tV 0)) (Elv kB (tren (rC 4) CB) tTt (tApp2 (tV 3) (tV 2) (tV 1))))).

Lemma ty_body4 Γ kA j EcA CA EB CB : twf Γ ->
  tty Γ EcA (codeTy kA) -> tty Γ CA (PredTy kA EcA) -> tty (Ele kA EcA :: Γ) EB (codeTy (kG j)) ->
  tty (Elc kA (twk EcA) (tV 0) :: Ele kA EcA :: Γ) CB (PredTy (kG j) (tren rgc EB)) ->
  tty (G0 kA EcA EB (kG j) :: Γ) (body4 kA (kG j) EcA CA CB) (tSort TS).
Proof.
  intros HG HA HCA HB HCB.
  assert (HG0 : tty Γ (G0 kA EcA EB (kG j)) (tSort (TU (max (lvl kA) j)))).
  { unfold G0. apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [eapply pg_As; eauto | | lia | lia].
    apply (T_piU _ _ _ (lvl kA) j); [| | lia | lia].
    - apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact HA | eapply pg_As; eauto] | apply ty_v0E; auto].
    - apply ty_Elc; [eapply pg_D2; eauto | eapply pg_EB2; eauto | apply T_tt; eapply pg_D2; eauto]. }
  assert (G4 : twf (Elv kA (tren (plus 3) CA) (tV 1) (tV 0) :: Elc kA (tren (plus 2) EcA) (tV 0) :: Ele kA (twk EcA) :: G0 kA EcA EB (kG j) :: Γ))
    by (eapply pg_G4; eauto).
  unfold body4.
  eapply T_piS; [apply ty_Ele; [eapply pg_G1; eauto | eapply pg_A1; eauto] |].
  eapply T_piS; [eapply pg_c2; eauto |].
  eapply T_piS; [eapply pg_v3; eauto |].
  apply (ty_Elv _ _ (tren (rC 4) (tren rgc EB))); [exact G4 | eapply pg_EB4; eauto | eapply pg_CB4; eauto | apply T_tt, G4 |].
  eapply (T_app2 _ _ _ _ (Ele kA (tren (plus 4) EcA)) (Elc kA (tren (plus 5) EcA) (tV 0))
                         (Elc (kG j) (tren (upr (upr (plus 4))) (tren rgc EB)) tTt)).
  - eapply T_var'; [exact G4 | cbn; unfold G0; rn].
  - eapply T_var'; [exact G4 | cbn; rn].
  - eapply T_var'; [exact G4 | cbn; sn].
  - unfold rC, rgc. sn.
Qed.

Lemma s_lam_V_G G A b B kA j q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A kA -> Tbody q (evar A kA :: G) b B (kG j) ->
  tty (ctxV G) (V (tlam (kG j) A b))
      (Elv (kpi kA (kG j)) (Cv (tpi kA (kG j) A B)) (Ev (tlam (kG j) A b)) (Cv (tlam (kG j) A b))).
Proof.
  intros Hq2 Hq HW VA Tb.
  destruct (s_lam_EC G A b B kA (kG j) q Hq HW VA Tb) as [HE HC]. specialize (HC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (CB Hq2). specialize (Hb2 ltac:(lia)). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  destruct HW1 as (_ & HwC1 & HwV1 & _). specialize (HwV1 Hq2). specialize (HwC1 ltac:(lia)).
  pose proof (beta_Cv_lam G A kA b B (kG j) HwV HwV1 EA Hb2) as Hby.
  set (Γ := ctxV G) in *.
  set (EB3 := tren (upr eve) (E B)). set (CB3 := tren (upr (upr evc)) (C B)).
  set (y := Cv (tlam (kG j) A b)).
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HCvA : tty Γ (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; auto).
  assert (HEB3 : tty (Ele kA (Ev A) :: Γ) EB3 (codeTy (kG j))).
  { eapply ty_ren'; [exact HG1 | apply rok_E_bindV | exact EB | apply codeTy_ren]. }
  assert (HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HCB3 : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) CB3 (PredTy (kG j) (tren rgc EB3))).
  { eapply ty_ren'; [exact HGc | apply rok_V_bind | exact CB |]. rewrite PredTy_ren, uuevc_Ec. reflexivity. }
  assert (Hy : tty Γ y (G0 kA (Ev A) EB3 (kG j))).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact HC] |]. rewrite Ev_pi. apply eq_Elc_piG; auto. }
  assert (HG0 : tty Γ (G0 kA (Ev A) EB3 (kG j)) (tSort (TU (max (lvl kA) j)))).
  { unfold G0. apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [exact HAs | | lia | lia].
    apply (T_piU _ _ _ (lvl kA) j); [| | lia | lia].
    - apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto].
    - apply ty_Elc; [exact HGc | | apply T_tt; exact HGc].
      eapply ty_ren'; [exact HGc | unfold rok; apply rgc_cond; reflexivity | exact HEB3 | apply codeTy_ren]. }
  rewrite Cv_pi. fold CB3. unfold Elv at 1. cbn [kpi piC]. fold (body4 kA (kG j) (Ev A) (Cv A) CB3).
  eapply T_conv; [| apply E_sym;
    exact (E_beta Γ _ _ (tSort TS) y (TU (max (lvl kA) j)) HG0 (ty_body4 _ _ _ _ _ _ _ HwV HEvA HCvA HEB3 HCB3) Hy)].
  set (r3 := fun n => S (S (S n))).
  assert (Heq : tinst (body4 kA (kG j) (Ev A) (Cv A) CB3) y =
    tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
      (Elv (kG j) (Cv B) tTt (tApp2 (tren r3 y) (tV 2) (tV 1)))))).
  { clearbody y. unfold body4, CB3, Cv, r3. unfold rC. sn. }
  rewrite Heq. clear Heq.
  cbn [ctxV] in HwV1, Hb3, Hby.
  set (Δ3 := Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) in *.
  assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto]. }
  assert (HAv : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (tSort TS)).
  { apply (ty_Elv _ _ (twk (twk (Ev A)))); [exact HGc | | | |].
    - eapply ty_wkcode; [eapply ty_wkcode; [exact HEvA | exact HAs] | exact HAc].
    - eapply T_wk'; [eapply T_wk'; [exact HCvA | exact HAs | reflexivity] | exact HAc |].
      unfold twk. rewrite !PredTy_ren. reflexivity.
    - eapply T_var'; [exact HGc | cbn; rn].
    - eapply T_var'; [exact HGc | cbn; rn]. }
  change (V (tlam (kG j) A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_conv; [eapply T_lam; [exact HAs |]; eapply T_lam; [exact HAc |]; eapply T_lam; [exact HAv | exact Hb3] |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAs | apply E_refl, HAs |].
  apply (C_pi _ _ _ _ _ (TU (lvl kA)) TS); [exact HAc | apply E_refl, HAc |].
  apply (C_pi _ _ _ _ _ TS TS); [exact HAv | apply E_refl, HAv |].
  eapply eq_Elv; [apply E_refl; apply (vC_pred (evar A kA :: G)); [exact HwV1 | exact CB] | | apply E_sym, Hby].
  apply unit_eq; [| apply T_tt; exact HwV1].
  change tUnit with (Ele (kG j) (Ev B)). apply (eV_ty (evar A kA :: G)); [exact HwV1 | exact Hb1].
Qed.

Lemma s_lam_V_P G A b B kA q :
  2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A kA -> Tbody q (evar A kA :: G) b B kP ->
  tty (ctxV G) (V (tlam kP A b))
      (Elv (kpi kA kP) (Cv (tpi kA kP A B)) (Ev (tlam kP A b)) (Cv (tlam kP A b))).
Proof.
  intros Hq2 Hq HW VA Tb.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct VA as [EA CA]. specialize (CA Hq2).
  destruct Tb as ([EB CB] & Hb1 & Hb2 & Hb3). specialize (Hb3 Hq2).
  destruct HW as (HwE & HwC & HwV & _). specialize (HwV Hq2).
  destruct HW1 as (_ & _ & HwV1 & _). specialize (HwV1 Hq2).
  set (Γ := ctxV G) in *.
  assert (HEvA : tty Γ (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HCvA : tty Γ (Cv A) (PredTy kA (Ev A))) by (apply vC_pred; auto).
  assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (HG1 : twf (Ele kA (Ev A) :: Γ)) by (apply twf_extE; auto).
  assert (HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ)) by (apply twf_extC; auto).
  assert (HAc : tty (Ele kA (Ev A) :: Γ) (Elc kA (twk (Ev A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HEvA | exact HAs] | apply ty_v0E; auto]. }
  assert (HAv : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (tSort TS)).
  { apply (ty_Elv _ _ (twk (twk (Ev A)))); [exact HGc | | | |].
    - eapply ty_wkcode; [eapply ty_wkcode; [exact HEvA | exact HAs] | exact HAc].
    - eapply T_wk'; [eapply T_wk'; [exact HCvA | exact HAs | reflexivity] | exact HAc |].
      unfold twk. rewrite !PredTy_ren. reflexivity.
    - eapply T_var'; [exact HGc | cbn; rn].
    - eapply T_var'; [exact HGc | cbn; rn]. }
  cbn [ctxV] in Hb3.
  replace (Elv (kpi kA kP) (Cv (tpi kA kP A B)) (Ev (tlam kP A b)) (Cv (tlam kP A b))) with
    (tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
      (Elv kP (Cv B) (Ev b) (Cv b))))).
  2: { rewrite Cv_pi. unfold Elv. cbn [kpi piC]. unfold Cv, rC. sn. }
  change (V (tlam kP A b)) with (tLam (tLam (tLam (V b)))).
  eapply T_lam; [exact HAs |]. eapply T_lam; [exact HAc |]. eapply T_lam; [exact HAv | exact Hb3].
Qed.

Lemma s_lam_q G A b B kA kB q : q <= ph G -> Pwfq q G -> Vty q G A kA -> Tbody q (evar A kA :: G) b B kB ->
  Tbody q G (tlam kB A b) (tpi kA kB A B) (kpi kA kB).
Proof.
  intros Hq HW VA Tb.
  destruct (s_lam_EC G A b B kA kB q Hq HW VA Tb) as [HE HC].
  split; [apply pi_typed; [exact HW | exact VA | exact (proj1 Tb)] |].
  split; [exact HE | split; [exact HC |]].
  intros Hq2. destruct kB as [j|j|].
  - apply (s_lam_V_T G A b B kA j q); auto.
  - apply (s_lam_V_G G A b B kA j q); auto.
  - apply (s_lam_V_P G A b B kA q); auto.
Qed.

Lemma s_lam G A b B kA kB : Pisty G A kA -> Ptyp (evar A kA :: G) b B kB ->
  Ptyp G (tlam kB A b) (tpi kA kB A B) (kpi kA kB).
Proof.
  intros IH1 IH2 q Hq HW. pose proof (IH1 q Hq HW) as VA.
  apply s_lam_q; auto. apply IH2; [exact Hq | apply Pwfq_ext; auto].
Qed.

(** ** Single substitution in the three layers *)

Lemma s2_tvar m : s2 tvar m = tV m.
Proof.
  destruct (split2 m) as [n [-> | ->]]; [rewrite s2_even | rewrite s2_odd]; cbn; [reflexivity |].
  unfold Ec. cbn. reflexivity.
Qed.

Lemma s3_tvar m : s3 tvar m = tV m.
Proof.
  destruct (split3 m) as [n [-> | [-> | ->]]]; [rewrite s3_0 | rewrite s3_1 | rewrite s3_2]; cbn; [reflexivity | |].
  - unfold Cv. cbn. rewrite evc_even. reflexivity.
  - unfold Ev. cbn. reflexivity.
Qed.

Lemma E_inst1 B a : E (inst1 B a) = tinst (E B) (E a).
Proof. unfold inst1, tinst. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma C_inst1 B a : C (inst1 B a) = tinst2 (C B) (Ec a) (C a).
Proof. unfold inst1, tinst2. rewrite C_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_tvar. Qed.

Lemma Ec_inst1 B a : Ec (inst1 B a) = tinst2 (Ec B) (Ec a) (C a).
Proof. unfold inst1, tinst2. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_tvar. Qed.

Lemma Ec_inst1' B a : Ec (inst1 B a) = tinst (tren (upr ece) (E B)) (Ec a).
Proof. unfold Ec at 1. rewrite E_inst1. unfold tinst. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Definition tinst3 (t a b c : ttm) : ttm := tsubst (scons c (scons b (scons a tV))) t.

Lemma Cv_inst1 B a : Cv (inst1 B a) = tinst3 (Cv B) (Ev a) (Cv a) (V a).
Proof. unfold inst1, tinst3. rewrite Cv_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_tvar. Qed.

Lemma Ev_inst1 B a : Ev (inst1 B a) = tinst3 (Ev B) (Ev a) (Cv a) (V a).
Proof. unfold inst1, tinst3. rewrite Ev_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_tvar. Qed.

Lemma ty_subst2 Γ X0 X1 t T a c :
  twf Γ -> tty (X1 :: X0 :: Γ) t T -> tty Γ a X0 -> tty Γ c (tinst X1 a) -> tty Γ (tinst2 t a c) (tinst2 T a c).
Proof.
  intros HG Ht Ha Hc. destruct subst_lemma as [_ [H _]]. unfold tinst2. eapply H; [exact Ht | exact HG |].
  intros [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Ha.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply T_var; [exact HG | exact Hn].
Qed.

Lemma T_app3 Γ f a b c A B C' D T : tty Γ f (tPi A (tPi B (tPi C' D))) -> tty Γ a A -> tty Γ b (tinst B a) ->
  tty Γ c (tinst2 C' a b) -> tinst3 D a b c = T -> tty Γ (tApp3 f a b c) T.
Proof.
  intros Hf Ha Hb Hc <-. unfold tApp3. eapply T_app'; [eapply T_app2; [exact Hf | exact Ha | exact Hb | reflexivity] | exact Hc |].
  unfold tinst2, tinst3. cbn [tsubst]. unfold tinst. rewrite !tsubst_tsubst. apply tsubst_ext.
  intros [|[|[|n]]]; cbn; try reflexivity; unfold twk; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren; cbn;
    rewrite ?tsubst_id; reflexivity.
Qed.

(** ** Decoding the validity of a Π-type *)

Section PiV.
  Context (G : ctx) (A B : tm) (kA : kind) (q : nat) (Hq2 : 2 <= q) (HW : Pwfq q G)
    (VA : Vty q G A kA).

  Let Γ := ctxV G.
  Let EB3 := tren (upr eve) (E B).
  Let r3 := fun n => S (S (S n)).

  Lemma pv_wf : twf Γ. Proof. destruct HW as (_ & _ & H & _). apply H; lia. Qed.
  Lemma pv_EvA : tty Γ (Ev A) (codeTy kA). Proof. apply eV_code; [exact pv_wf | exact (proj1 VA)]. Qed.
  Lemma pv_CvA : tty Γ (Cv A) (PredTy kA (Ev A)).
  Proof. apply vC_pred; [exact pv_wf | apply (proj2 VA); lia]. Qed.
  Lemma pv_HG1 : twf (Ele kA (Ev A) :: Γ). Proof. apply twf_extE; [exact pv_wf | exact pv_EvA]. Qed.
  Lemma pv_HGc : twf (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ). Proof. apply twf_extC; [exact pv_wf | exact pv_EvA]. Qed.

  Section WithB.
    Context (kB : kind) (VB : Vty q (evar A kA :: G) B kB).

    Lemma pv_EB3 : tty (Ele kA (Ev A) :: Γ) EB3 (codeTy kB).
    Proof. eapply ty_ren'; [exact pv_HG1 | apply rok_E_bindV | exact (proj1 VB) | apply codeTy_ren]. Qed.

    Lemma pv_CB3 : tty (Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: Γ) (tren (upr (upr evc)) (C B)) (PredTy kB (tren rgc EB3)).
    Proof.
      eapply ty_ren'; [exact pv_HGc | apply rok_V_bind | apply (proj2 VB); lia |].
      rewrite PredTy_ren, uuevc_Ec. reflexivity.
    Qed.
  End WithB.

  Lemma eq_Elv_piT j x y (VB : Vty q (evar A kA :: G) B (kT j)) :
    tty Γ x (E0 kA (kT j) (Ev A) EB3) -> tty Γ y (tinst (Ff kA (kT j) (Ev A) EB3) x) ->
    teq Γ (Elv (kpi kA (kT j)) (Cv (tpi kA (kT j) A B)) x y)
      (tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
        (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp2 (tren r3 y) (tV 2) (tV 1)))))) (tSort TS).
  Proof.
    intros Hx Hy. rewrite Cv_pi. unfold Elv at 1. cbn [kpi piC].
    fold (body5 kA (kT j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))).
    eapply E_trans; [exact (eq_beta2 Γ _ _ _ (tSort TS) x y _ _ pv_wf (ty_E0 _ _ _ _ _ pv_wf pv_EvA (pv_EB3 _ VB))
      (ty_Ff _ _ _ _ _ pv_wf pv_EvA (pv_EB3 _ VB)) (ty_body5 _ _ _ _ _ _ _ pv_wf pv_EvA pv_CvA (pv_EB3 _ VB) (pv_CB3 _ VB)) Hx Hy) |].
    assert (Heq : tinst2 (body5 kA (kT j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))) x y =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
        (Elv (kT j) (Cv B) (tApp (tren r3 x) (tV 2)) (tApp2 (tren r3 y) (tV 2) (tV 1)))))).
    { clear Hx Hy. unfold body5, Cv, r3. unfold rC. sn. }
    rewrite <- Heq. apply E_refl. change (tSort TS) with (tinst2 (tSort TS) x y).
    eapply ty_subst2; [exact pv_wf | | exact Hx | exact Hy].
    exact (ty_body5 _ _ _ _ _ _ _ pv_wf pv_EvA pv_CvA (pv_EB3 _ VB) (pv_CB3 _ VB)).
  Qed.

  Lemma eq_Elv_piG j y (VB : Vty q (evar A kA :: G) B (kG j)) :
    tty Γ y (G0 kA (Ev A) EB3 (kG j)) ->
    teq Γ (Elv (kpi kA (kG j)) (Cv (tpi kA (kG j) A B)) tTt y)
      (tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
        (Elv (kG j) (Cv B) tTt (tApp2 (tren r3 y) (tV 2) (tV 1)))))) (tSort TS).
  Proof.
    intros Hy.
    assert (HG0 : tty Γ (G0 kA (Ev A) EB3 (kG j)) (tSort (TU (max (lvl kA) j)))).
    { assert (HAs : tty Γ (Ele kA (Ev A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact pv_wf | exact pv_EvA]).
      unfold G0. apply (T_piU _ _ _ (lvl kA) (max (lvl kA) j)); [exact HAs | | lia | lia].
      apply (T_piU _ _ _ (lvl kA) j); [| | lia | lia].
      - apply ty_Elc; [exact pv_HG1 | eapply ty_wkcode; [exact pv_EvA | exact HAs] | apply ty_v0E; [exact pv_wf | exact pv_EvA]].
      - apply ty_Elc; [exact pv_HGc | | apply T_tt; exact pv_HGc].
        eapply ty_ren'; [exact pv_HGc | unfold rok; apply rgc_cond; reflexivity | exact (pv_EB3 _ VB) | apply codeTy_ren]. }
    rewrite Cv_pi. unfold Elv at 1. cbn [kpi piC].
    fold (body4 kA (kG j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))).
    pose proof (ty_body4 _ _ _ _ _ _ _ pv_wf pv_EvA pv_CvA (pv_EB3 _ VB) (pv_CB3 _ VB)) as Hb4.
    eapply E_trans; [exact (E_beta Γ _ _ (tSort TS) y _ HG0 Hb4 Hy) |].
    assert (Heq : tinst (body4 kA (kG j) (Ev A) (Cv A) (tren (upr (upr evc)) (C B))) y =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
        (Elv (kG j) (Cv B) tTt (tApp2 (tren r3 y) (tV 2) (tV 1)))))).
    { clear Hy Hb4 HG0. unfold body4, Cv, r3. unfold rC. sn. }
    rewrite <- Heq. apply E_refl. change (tSort TS) with (tinst (tSort TS) y). eapply T_subst; [exact HG0 | exact Hb4 | exact Hy].
  Qed.

  Lemma eq_Elv_piP x y :
    Elv (kpi kA kP) (Cv (tpi kA kP A B)) x y =
      tPi (Ele kA (Ev A)) (tPi (Elc kA (twk (Ev A)) (tV 0)) (tPi (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0))
        (Elv kP (Cv B) tTt tTt))).
  Proof. rewrite Cv_pi. unfold Elv. cbn [kpi piC]. unfold Cv, rC. sn. Qed.
End PiV.

(** ** Application *)

Lemma inst_Elc_wk kA X a : tinst (Elc kA (twk X) (tV 0)) a = Elc kA X a.
Proof. unfold tinst. rewrite Elc_sub. cbn. rewrite sc_wk. reflexivity. Qed.

Lemma Vty_inst1 q G A B a kA kB : Pwfq q G -> Vty q G A kA -> Vty q (evar A kA :: G) B kB ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> (1 <= q -> tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a))) ->
  Vty q G (inst1 B a) kB.
Proof.
  intros HW VA [EB CB] Ea Ca. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct HW as (HwE & HwC & HwV & _). destruct HW1 as (_ & HwC1 & _). split.
  - rewrite E_inst1. rewrite <- (codeTy_sub (scons (E a) tV) kB). change (tsubst (scons (E a) tV) (codeTy kB)) with (tinst (codeTy kB) (E a)).
    eapply T_subst; [apply ty_Ele; [exact HwE | exact (proj1 VA)] | exact EB | exact Ea].
  - intros Hq2. rewrite C_inst1, Ec_inst1. unfold tinst2. rewrite <- PredTy_sub. fold (tinst2 (PredTy kB (Ec B)) (Ec a) (C a)).
    eapply ty_subst2; [apply HwC; lia | apply CB; lia | apply eC_ty; [apply HwC; lia | exact Ea] |].
    rewrite inst_Elc_wk. apply Ca; lia.
Qed.

Lemma Ec_app_T j f a : Ec (tapp (kT j) f a) = tApp (Ec f) (Ec a). Proof. reflexivity. Qed.
Lemma Ev_app_T j f a : Ev (tapp (kT j) f a) = tApp (Ev f) (Ev a). Proof. reflexivity. Qed.
Lemma Cv_app_nP kB f a : isP kB = false -> Cv (tapp kB f a) = tApp2 (Cv f) (Ev a) (Cv a).
Proof. intros H. unfold Cv. cbn [C]. rewrite H. unfold tApp2. cbn [tren]. fold (Cv f) (Cv a). rewrite Cv_Ec. reflexivity. Qed.

Lemma s_app_q G f a A B kA kB q : q <= ph G -> Pwfq q G ->
  Tbody q G f (tpi kA kB A B) (kpi kA kB) -> Tbody q G a A kA -> Vty q (evar A kA :: G) B kB ->
  Tbody q G (tapp kB f a) (inst1 B a) kB.
Proof.
  intros Hq HW Tf Ta VB.
  destruct Tf as (_ & Ef & Cf & Vf). destruct Ta as (VA & Ea & Ca & Va).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  split; [eapply Vty_inst1; eauto |].
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  split; [|split].
  - (* erased *)
    destruct kB as [j|j|]; cbn [E isT].
    + rewrite E_inst1. eapply T_app'; [eapply T_conv; [exact Ef | apply eq_Ele_piT; auto] | exact Ea |].
      unfold tinst. rewrite Ele_sub. reflexivity.
    + unfold Ele. apply T_tt; auto.
    + unfold Ele. apply T_tt; auto.
  - (* contracted *)
    intros Hq1. specialize (Cf Hq1). specialize (Ca Hq1). specialize (HwC Hq1).
    assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
    assert (EB' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB))
      by (apply ty_EB_C; [exact (proj1 (twf_inv _ _ HwC1)) | exact EB]).
    assert (Eca : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
    assert (Ecf : tty (ctxC G) (Ec f) (Ele (kpi kA kB) (piE kA kB (Ec A) (tren (upr ece) (E B))))).
    { rewrite <- Ec_pi. apply eC_ty; auto. }
    rewrite Ec_pi in Cf. destruct kB as [j|j|]; cbn [C isP].
    + eapply T_app2; [eapply T_conv; [exact Cf | apply eq_Elc_piT; auto] | exact Eca | rewrite inst_Elc_wk; exact Ca |].
      { eapply T_conv; [exact Ecf | apply eq_Ele_piT; auto]. }
      rewrite Ec_app_T, Ec_inst1'. unfold rgc. sn.
    + eapply T_app2; [eapply T_conv; [exact Cf | apply eq_Elc_piG; auto] | exact Eca | rewrite inst_Elc_wk; exact Ca |].
      rewrite Ec_inst1'. unfold rgc. unfold Elc. sn.
    + unfold Elc. apply T_tt; auto.
  - (* validity *)
    intros Hq2. specialize (Vf Hq2). specialize (Va Hq2). specialize (HwV Hq2).
    assert (Hq1 : 1 <= q) by lia. specialize (Cf Hq1). specialize (Ca Hq1). specialize (HwC Hq1).
    assert (HwV1 : twf (ctxV (evar A kA :: G))) by (destruct HW1 as (_ & _ & H & _); apply H; lia).
    assert (EvA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
    assert (Eva : tty (ctxV G) (Ev a) (Ele kA (Ev A))) by (apply eV_ty; auto).
    assert (Cva : tty (ctxV G) (Cv a) (Elc kA (Ev A) (Ev a))) by (apply vC_ty; auto).
    assert (EB3 : tty (Ele kA (Ev A) :: ctxV G) (tren (upr eve) (E B)) (codeTy kB))
      by (eapply ty_ren'; [apply twf_extE; auto | apply rok_E_bindV | exact EB | apply codeTy_ren]).
    assert (Evf : tty (ctxV G) (Ev f) (Ele (kpi kA kB) (piE kA kB (Ev A) (tren (upr eve) (E B))))).
    { rewrite <- Ev_pi. apply eV_ty; auto. }
    assert (Cvf : tty (ctxV G) (Cv f) (Elc (kpi kA kB) (piE kA kB (Ev A) (tren (upr eve) (E B))) (Ev f))).
    { rewrite <- Ev_pi. apply vC_ty; auto. }
    unfold tinst3 in *. rewrite Cv_inst1. destruct kB as [j|j|].
    + assert (Hx : tty (ctxV G) (Ev f) (E0 kA (kT j) (Ev A) (tren (upr eve) (E B))))
        by (eapply T_conv; [exact Evf | apply eq_Ele_piT; auto]).
      assert (Hy : tty (ctxV G) (Cv f) (tinst (Ff kA (kT j) (Ev A) (tren (upr eve) (E B))) (Ev f))).
      { eapply T_conv; [exact Cvf |]. rewrite inst_Ff. apply eq_Elc_piT; auto. }
      cbn [V]. eapply T_app3; [eapply T_conv; [exact Vf | eapply eq_Elv_piT; eauto] | exact Eva | | |].
      * rewrite inst_Elc_wk. exact Cva.
      * replace (tinst2 (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (Ev a) (Cv a)) with (Elv kA (Cv A) (Ev a) (Cv a))
          by (unfold Cv; sn). exact Va.
      * rewrite Ev_app_T, Cv_app_nP by reflexivity. unfold tinst3. sn.
    + assert (Hy : tty (ctxV G) (Cv f) (G0 kA (Ev A) (tren (upr eve) (E B)) (kG j))).
      { eapply T_conv; [exact Cvf | apply eq_Elc_piG; auto]. }
      change (Elv (kpi kA (kG j)) (Cv (tpi kA (kG j) A B)) (Ev f) (Cv f))
        with (Elv (kpi kA (kG j)) (Cv (tpi kA (kG j) A B)) tTt (Cv f)) in Vf.
      cbn [V]. eapply T_app3; [eapply T_conv; [exact Vf |] | exact Eva | | |].
      * eapply eq_Elv_piG; eauto.
      * rewrite inst_Elc_wk. exact Cva.
      * replace (tinst2 (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (Ev a) (Cv a)) with (Elv kA (Cv A) (Ev a) (Cv a))
          by (unfold Cv; sn). exact Va.
      * rewrite Cv_app_nP by reflexivity. unfold tinst3. unfold Elv. sn.
    + cbn [V]. eapply T_app3; [rewrite eq_Elv_piP in Vf; exact Vf | exact Eva | | |].
      * rewrite inst_Elc_wk. exact Cva.
      * replace (tinst2 (Elv kA (twk (twk (Cv A))) (tV 1) (tV 0)) (Ev a) (Cv a)) with (Elv kA (Cv A) (Ev a) (Cv a))
          by (unfold Cv; sn). exact Va.
      * unfold tinst3. unfold Elv. sn.
Qed.

Lemma s_app G f a A B kA kB : Ptyp G f (tpi kA kB A B) (kpi kA kB) -> Ptyp G a A kA -> Pisty (evar A kA :: G) B kB ->
  Ptyp G (tapp kB f a) (inst1 B a) kB.
Proof.
  intros IHf IHa IHB q Hq HW. pose proof (IHa q Hq HW) as Ta.
  apply (s_app_q G f a A B kA kB q); auto. apply IHB; [exact Hq | apply Pwfq_ext; [exact HW | exact (proj1 Ta)]].
Qed.

(** ** β and η *)

Lemma ty_inst1_E G A kA b B kB a : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (evar A kA :: G)) (E b) (Ele kB (E B)) -> tty (ctxE G) (E a) (Ele kA (E A)) ->
  tty (ctxE G) (E (inst1 b a)) (Ele kB (E (inst1 B a))).
Proof.
  intros HG HA Hb Ha. rewrite !E_inst1. unfold tinst at 2. rewrite <- Ele_sub. fold (tinst (Ele kB (E B)) (E a)).
  eapply T_subst; [apply ty_Ele; [exact HG | exact HA] | exact Hb | exact Ha].
Qed.

Lemma ty_inst1_C G A kA b B kB a : twf (ctxC G) ->
  tty (ctxC (evar A kA :: G)) (C b) (Elc kB (Ec B) (Ec b)) -> tty (ctxC G) (Ec a) (Ele kA (Ec A)) ->
  tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a)) ->
  tty (ctxC G) (C (inst1 b a)) (Elc kB (Ec (inst1 B a)) (Ec (inst1 b a))).
Proof.
  intros HG Hb Hea Hca. rewrite C_inst1, !Ec_inst1. unfold tinst2 at 2 3. rewrite <- Elc_sub.
  fold (tinst2 (Elc kB (Ec B) (Ec b)) (Ec a) (C a)).
  eapply ty_subst2; [exact HG | exact Hb | exact Hea | rewrite inst_Elc_wk; exact Hca].
Qed.

Lemma s_pi_beta G A b B a kA kB : Ptyp (evar A kA :: G) b B kB -> Ptyp G a A kA ->
  Ptmeq G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB.
Proof.
  intros IHb IHa q Hq HW. pose proof (IHa q Hq HW) as Ta. pose proof (proj1 Ta) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHb q Hq HW1) as Tb.
  pose proof (s_lam_q G A b B kA kB q Hq HW VA Tb) as Tl.
  pose proof (s_app_q G (tlam kB A b) a A B kA kB q Hq HW Tl Ta (proj1 Tb)) as Tp.
  destruct Tp as (VBa & Ep & Cp & _). destruct Ta as (_ & Ea & Ca & _). destruct Tb as (VB & Eb & Cb & _).
  destruct VA as [EA CA]. pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele kB (E (inst1 B a)))) by (eapply ty_inst1_E; eauto).
  assert (HEq : teq (ctxE G) (E (tapp kB (tlam kB A b) a)) (E (inst1 b a)) (Ele kB (E (inst1 B a)))).
  { destruct kB as [j|j|]; cbn [E isT].
    - rewrite !E_inst1. replace (Ele (kT j) (tinst (E B) (E a))) with (tinst (Ele (kT j) (E B)) (E a))
        by (unfold tinst; rewrite Ele_sub; reflexivity).
      eapply E_beta; [apply ty_Ele; [exact HwE | exact EA] | exact Eb | exact Ea].
    - apply unit_eq; [unfold Ele; apply T_tt; auto | exact Er].
    - apply unit_eq; [unfold Ele; apply T_tt; auto | exact Er]. }
  split; [exact VBa | split; [split; [exact Ep | split; [exact Er | exact HEq]] |]].
  intros Hq1. specialize (Cp Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (HwC Hq1).
  assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (Eca : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc kB (Ec (inst1 B a)) (Ec (inst1 b a)))) by (eapply ty_inst1_C; eauto).
  split; [exact Cp | split; [exact Cr |]].
  cbn [ctxC] in Cb. destruct kB as [j|j|]; cbn [C isP].
  - eapply E_conv; [| apply E_sym; eapply convC; eauto].
    rewrite C_inst1. replace (Elc (kT j) (Ec (inst1 B a)) (Ec (inst1 b a))) with
      (tinst2 (Elc (kT j) (Ec B) (Ec b)) (Ec a) (C a)) by (rewrite !Ec_inst1; unfold tinst2; rewrite Elc_sub; reflexivity).
    eapply eq_beta2; [exact HwC | apply ty_Ele; [exact HwC | apply eC_code; [exact HwC | exact EA]] | | exact Cb | exact Eca |].
    + apply ty_Elc; [apply twf_extE; [exact HwC | apply eC_code; [exact HwC | exact EA]] | eapply ty_wkcode; [apply eC_code; [exact HwC | exact EA] | apply ty_Ele; [exact HwC | apply eC_code; [exact HwC | exact EA]]] | apply ty_v0E; [exact HwC | apply eC_code; [exact HwC | exact EA]]].
    + rewrite inst_Elc_wk. exact Ca.
  - eapply E_conv; [| apply E_sym; eapply convC; eauto].
    rewrite C_inst1. replace (Elc (kG j) (Ec (inst1 B a)) (Ec (inst1 b a))) with
      (tinst2 (Elc (kG j) (Ec B) (Ec b)) (Ec a) (C a)) by (rewrite !Ec_inst1; unfold tinst2; rewrite Elc_sub; reflexivity).
    eapply eq_beta2; [exact HwC | apply ty_Ele; [exact HwC | apply eC_code; [exact HwC | exact EA]] | | exact Cb | exact Eca |].
    + apply ty_Elc; [apply twf_extE; [exact HwC | apply eC_code; [exact HwC | exact EA]] | eapply ty_wkcode; [apply eC_code; [exact HwC | exact EA] | apply ty_Ele; [exact HwC | apply eC_code; [exact HwC | exact EA]]] | apply ty_v0E; [exact HwC | apply eC_code; [exact HwC | exact EA]]].
    + rewrite inst_Elc_wk. exact Ca.
  - apply unit_eq; [unfold Elc; apply T_tt; auto | exact Cr].
Qed.

Lemma ty_app_wk0 Γ f X Y s : twf Γ -> tty Γ X (tSort s) -> tty Γ f (tPi X Y) -> tty (X :: Γ) (tApp (twk f) (tV 0)) Y.
Proof.
  intros HG HX Hf. eapply T_app'; [eapply T_wk'; [exact Hf | exact HX | reflexivity] | eapply T_var'; [eapply twf_cons; eauto | reflexivity] |].
  apply sc_up_wk.
Qed.

Lemma eq_eta1 Γ X Y f g s : twf Γ -> tty Γ X (tSort s) -> tty Γ f (tPi X Y) -> tty Γ g (tPi X Y) ->
  teq (X :: Γ) (tApp (twk f) (tV 0)) (tApp (twk g) (tV 0)) Y -> teq Γ f g (tPi X Y).
Proof.
  intros HG HX Hf Hg H. eapply E_trans; [apply E_eta, Hf |]. eapply E_trans; [| apply E_sym, E_eta, Hg].
  eapply C_lam; [exact HX | exact H].
Qed.

Lemma eq_eta2 Γ X Y Z f g sX sY : twf Γ -> tty Γ X (tSort sX) -> tty (X :: Γ) Y (tSort sY) ->
  tty Γ f (tPi X (tPi Y Z)) -> tty Γ g (tPi X (tPi Y Z)) ->
  teq (Y :: X :: Γ) (tApp2 (twk (twk f)) (tV 1) (tV 0)) (tApp2 (twk (twk g)) (tV 1) (tV 0)) Z ->
  teq Γ f g (tPi X (tPi Y Z)).
Proof.
  intros HG HX HY Hf Hg H. assert (HG1 : twf (X :: Γ)) by (eapply twf_cons; eauto).
  apply (eq_eta1 _ _ _ _ _ sX); [exact HG | exact HX | exact Hf | exact Hg |].
  apply (eq_eta1 _ _ _ _ _ sY); [exact HG1 | exact HY | eapply ty_app_wk0; eauto | eapply ty_app_wk0; eauto | exact H].
Qed.

Lemma s_pi_eta G A B f g kA kB : Pisty G A kA ->
  Ptyp G f (tpi kA kB A B) (kpi kA kB) -> Ptyp G g (tpi kA kB A B) (kpi kA kB) ->
  Ptmeq (evar A kA :: G) (tapp kB (Syntax.wk f) (tvar 0)) (tapp kB (Syntax.wk g) (tvar 0)) B kB ->
  Ptmeq G f g (tpi kA kB A B) (kpi kA kB).
Proof.
  intros IHA IHf IHg IHe q Hq HW. pose proof (IHA q Hq HW) as VA.
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  destruct (IHf q Hq HW) as (Vp & Ef & Cf & _). destruct (IHg q Hq HW) as (_ & Eg & Cg & _).
  destruct (IHe q Hq HW1) as (VB & (_ & _ & He) & Hc).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  assert (HE : teq (ctxE G) (E f) (E g) (Ele (kpi kA kB) (E (tpi kA kB A B)))).
  { destruct kB as [j|j|].
    - eapply E_conv; [| apply E_sym, eq_Ele_piT; auto]. cbn [ctxE] in He.
      apply (eq_eta1 _ _ _ _ _ (TU (lvl kA))); [exact HwE | apply ty_Ele; auto | | |].
      + eapply T_conv; [exact Ef | apply eq_Ele_piT; eassumption].
      + eapply T_conv; [exact Eg | apply eq_Ele_piT; eassumption].
      + cbn [E isT] in He. rewrite !E_wk in He. exact He.
    - apply unit_eq; [exact Ef | exact Eg].
    - apply unit_eq; [exact Ef | exact Eg]. }
  split; [exact Vp | split; [split; [exact Ef | split; [exact Eg | exact HE]] |]].
  intros Hq1. specialize (Cf Hq1). specialize (Cg Hq1). specialize (Hc Hq1). specialize (HwC Hq1).
  destruct Hc as (_ & _ & Hc).
  assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; [exact HwC | exact EA]).
  assert (EB' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB))
    by (apply ty_EB_C; [exact (proj1 (twf_inv _ _ HwC1)) | exact EB]).
  assert (HAs : tty (ctxC G) (Ele kA (Ec A)) (tSort (TU (lvl kA)))) by (apply ty_Ele; [exact HwC | exact EcA]).
  assert (HAc : tty (Ele kA (Ec A) :: ctxC G) (Elc kA (twk (Ec A)) (tV 0)) (tSort (TU (lvl kA)))).
  { apply ty_Elc; [apply twf_extE; [exact HwC | exact EcA] | eapply ty_wkcode; [exact EcA | exact HAs] | apply ty_v0E; [exact HwC | exact EcA]]. }
  assert (Cg' : tty (ctxC G) (C g) (Elc (kpi kA kB) (Ec (tpi kA kB A B)) (Ec f))).
  { eapply T_conv; [exact Cg |]. apply E_sym. eapply (convC G q (tpi kA kB A B)); eauto. }
  split; [exact Cf | split; [exact Cg |]].
  cbn [ctxC] in Hc. rewrite Ec_pi in Cf, Cg' |- *. destruct kB as [j|j|].
  - assert (Ecf : tty (ctxC G) (Ec f) (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))).
    { eapply T_conv; [| apply eq_Ele_piT; eassumption]. rewrite <- Ec_pi. apply eC_ty; [exact HwC | exact Ef]. }
    eapply E_conv; [| apply E_sym, eq_Elc_piT; auto].
    apply (eq_eta2 _ _ _ _ _ _ (TU (lvl kA)) (TU (lvl kA))); [exact HwC | exact HAs | exact HAc | | |].
    + eapply T_conv; [exact Cf | apply eq_Elc_piT; eassumption].
    + eapply T_conv; [exact Cg' | apply eq_Elc_piT; eassumption].
    + cbn [C isP] in Hc. rewrite !C_wk in Hc. change (Ec (tvar 0)) with (tV 1) in Hc. change (tV (0 + 0)) with (tV 0) in Hc.
      change (Ec (tapp (kT j) (wk f) (tvar 0))) with (tApp (Ec (wk f)) (Ec (tvar 0))) in Hc.
      rewrite Ec_wk, (Ec_rgc B) in Hc. exact Hc.
  - eapply E_conv; [| apply E_sym, eq_Elc_piG; auto].
    apply (eq_eta2 _ _ _ _ _ _ (TU (lvl kA)) (TU (lvl kA))); [exact HwC | exact HAs | exact HAc | | |].
    + eapply T_conv; [exact Cf | apply eq_Elc_piG; eassumption].
    + eapply T_conv; [exact Cg' | apply eq_Elc_piG; eassumption].
    + cbn [C isP] in Hc. rewrite !C_wk in Hc. change (Ec (tvar 0)) with (tV 1) in Hc. change (tV (0 + 0)) with (tV 0) in Hc.
      rewrite (Ec_rgc B) in Hc. unfold Elc in Hc |- *. exact Hc.
  - apply unit_eq; [exact Cf | exact Cg'].
Qed.

(** ** Congruence of application *)

Lemma C_app2 Γ f f' a a' b b' A B C' T : teq Γ f f' (tPi A (tPi B C')) -> teq Γ a a' A -> teq Γ b b' (tinst B a) ->
  tinst2 C' a b = T -> teq Γ (tApp2 f a b) (tApp2 f' a' b') T.
Proof.
  intros Hf Ha Hb <-. unfold tApp2. eapply C_app'; [eapply C_app'; [exact Hf | exact Ha | reflexivity] | exact Hb |].
  unfold tinst, tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity |].
  unfold twk. rewrite tsubst_tren. cbn. apply tsubst_id.
Qed.

Lemma eq_inst1_E G A kA B kB a a' : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (evar A kA :: G)) (E B) (codeTy kB) -> teq (ctxE G) (E a) (E a') (Ele kA (E A)) ->
  teq (ctxE G) (E (inst1 B a)) (E (inst1 B a')) (codeTy kB).
Proof.
  intros HG HA HB Ha. rewrite !E_inst1. rewrite <- (codeTy_sub (scons (E a) tV) kB).
  change (tsubst (scons (E a) tV) (codeTy kB)) with (tinst (codeTy kB) (E a)).
  eapply E_func; [apply ty_Ele; [exact HG | exact HA] | exact HB | exact Ha].
Qed.

Lemma s_cong_app G f f' a a' A B kA kB :
  Ptmeq G f f' (tpi kA kB A B) (kpi kA kB) -> Ptmeq G a a' A kA -> Pisty (evar A kA :: G) B kB ->
  Ptmeq G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB.
Proof.
  intros IHf IHa IHB q Hq HW.
  destruct (IHf q Hq HW) as (_ & (Ef & Ef' & Eff) & Cfs). destruct (IHa q Hq HW) as (VA & (Ea & Ea' & Eaa) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (IHB q Hq HW1) as VB.
  pose proof HW as HW'. destruct HW' as (HwE & HwC & HwV & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  split; [eapply Vty_inst1; eauto; intros Hq1; apply (Cas Hq1) |].
  assert (Hcode : teq (ctxE G) (Ele kB (E (inst1 B a'))) (Ele kB (E (inst1 B a))) (tSort (TU (lvl kB)))).
  { apply eq_Ele; [exact HwE | eapply eq_inst1_E; eauto; apply E_sym, Eaa]. }
  split.
  - destruct kB as [j|j|]; cbn [E isT].
    + assert (Hf : teq (ctxE G) (E f) (E f') (E0 kA (kT j) (E A) (E B))).
      { eapply E_conv; [exact Eff | apply eq_Ele_piT; eassumption]. }
      assert (Hft : forall h, tty (ctxE G) (E h) (Ele (kpi kA (kT j)) (E (tpi kA (kT j) A B))) ->
                  tty (ctxE G) (E h) (E0 kA (kT j) (E A) (E B))).
      { intros h Hh. eapply T_conv; [exact Hh | apply eq_Ele_piT; eassumption]. }
      rewrite !E_inst1 in *. split; [|split].
      * eapply T_app'; [exact (Hft _ Ef) | exact Ea |]. unfold tinst. rewrite Ele_sub. reflexivity.
      * eapply T_conv; [eapply T_app'; [exact (Hft _ Ef') | exact Ea' | reflexivity] |].
        unfold tinst at 1. rewrite Ele_sub. fold (tinst (E B) (E a')). exact Hcode.
      * eapply C_app'; [exact Hf | exact Eaa |]. unfold tinst. rewrite Ele_sub. reflexivity.
    + split; [|split]; unfold Ele; [apply T_tt; auto | apply T_tt; auto | apply E_refl, T_tt; auto].
    + split; [|split]; unfold Ele; [apply T_tt; auto | apply T_tt; auto | apply E_refl, T_tt; auto].
  - intros Hq1. destruct (Cfs Hq1) as (Cf & Cf' & Cff). destruct (Cas Hq1) as (Ca & Ca' & Caa). specialize (HwC Hq1).
    assert (HwC1 : twf (ctxC (evar A kA :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; [exact HwC | exact EA]).
    assert (EB' : tty (Ele kA (Ec A) :: ctxC G) (tren (upr ece) (E B)) (codeTy kB))
      by (apply ty_EB_C; [exact (proj1 (twf_inv _ _ HwC1)) | exact EB]).
    assert (Eca : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; [exact HwC | exact Ea]).
    assert (Eca' : tty (ctxC G) (Ec a') (Ele kA (Ec A))) by (apply eC_ty; [exact HwC | exact Ea']).
    assert (Ecaa : teq (ctxC G) (Ec a) (Ec a') (Ele kA (Ec A))) by (apply eC_eq; [exact HwC | exact Eaa]).
    assert (Hcode' : forall x, tty (ctxC G) x (Ele kB (Ec (inst1 B a'))) ->
               teq (ctxC G) (Elc kB (Ec (inst1 B a')) x) (Elc kB (Ec (inst1 B a)) x) (tSort (TU (lvl kB)))).
    { intros x Hx. apply eq_Elc; [exact HwC | | apply E_refl, Hx]. unfold Ec. rewrite <- (codeTy_ren ece).
      apply (proj2 (embC G HwC)). eapply eq_inst1_E; eauto. apply E_sym, Eaa. }
    rewrite Ec_pi in Cf, Cf', Cff. destruct kB as [j|j|]; cbn [C isP].
    + assert (Hft : forall h, tty (ctxC G) (Ec h) (Ele (kpi kA (kT j)) (Ec (tpi kA (kT j) A B))) ->
                tty (ctxC G) (Ec h) (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))).
      { intros h Hh. rewrite Ec_pi in Hh. eapply T_conv; [exact Hh | apply eq_Ele_piT; eassumption]. }
      assert (Ecf : tty (ctxC G) (Ec f) (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))) by (apply Hft; apply eC_ty; auto).
      assert (Ecf' : tty (ctxC G) (Ec f') (E0 kA (kT j) (Ec A) (tren (upr ece) (E B)))) by (apply Hft; apply eC_ty; auto).
      split; [|split].
      * eapply T_app2; [eapply T_conv; [exact Cf | apply eq_Elc_piT; eassumption] | exact Eca | rewrite inst_Elc_wk; exact Ca |].
        rewrite Ec_app_T, Ec_inst1'. unfold rgc. sn.
      * eapply T_conv; [| apply Hcode'].
        -- eapply T_app2; [eapply T_conv; [exact Cf' | apply eq_Elc_piT; eassumption] | exact Eca' | rewrite inst_Elc_wk; exact Ca' |].
           rewrite Ec_app_T, Ec_inst1'. unfold rgc. sn.
        -- rewrite Ec_app_T, Ec_inst1'. eapply T_app'; [exact Ecf' | exact Eca' |]. unfold tinst. rewrite Ele_sub. reflexivity.
      * eapply C_app2; [eapply E_conv; [exact Cff | apply eq_Elc_piT; eassumption] | exact Ecaa | rewrite inst_Elc_wk; exact Caa |].
        rewrite Ec_app_T, Ec_inst1'. unfold rgc. sn.
    + split; [|split].
      * eapply T_app2; [eapply T_conv; [exact Cf | apply eq_Elc_piG; eassumption] | exact Eca | rewrite inst_Elc_wk; exact Ca |].
        rewrite Ec_inst1'. unfold rgc. unfold Elc. sn.
      * eapply T_conv; [| apply Hcode'; unfold Ele; apply T_tt; exact HwC].
        eapply T_app2; [eapply T_conv; [exact Cf' | apply eq_Elc_piG; eassumption] | exact Eca' | rewrite inst_Elc_wk; exact Ca' |].
        rewrite Ec_inst1'. unfold rgc. unfold Elc. sn.
      * eapply C_app2; [eapply E_conv; [exact Cff | apply eq_Elc_piG; eassumption] | exact Ecaa | rewrite inst_Elc_wk; exact Caa |].
        rewrite Ec_inst1'. unfold rgc. unfold Elc. sn.
    + unfold Elc. split; [|split]; [apply T_tt; auto | apply T_tt; auto | apply E_refl, T_tt; auto].
Qed.

(* degho-done *)
