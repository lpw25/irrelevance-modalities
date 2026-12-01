(** * Soundness: identity types and the rules [H] (without [J]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes Sound SoundPi SoundMod.

#[local] Hint Extern 1 (twf _) => tw : core.

Lemma T_J' G A a b P d e s i T :
  tty G A (tSort (TU i)) -> tty G a A -> tty (tId (twk A) (twk a) (tV 0) :: A :: G) P (tSort s) ->
  tty G d (tinst2 P a tRefl) -> tty G e (tId A a b) -> tinst2 P b e = T -> tty G (tJ P d e) T.
Proof. intros H1 H2 H3 H4 H5 <-. eapply T_J; eauto. Qed.

Definition okC (kA : kind) (EcA Ecb Ca Cb : ttm) : ttm :=
  match kA with
  | kT _ =>
      tSq (tId (Elc kA (tren (plus 3) EcA) (tren (plus 3) Ecb))
               (transp (Elc kA (tren (plus 4) EcA) (tV 0)) (tV 0) (tren (plus 3) Ca))
               (tren (plus 3) Cb))
  | kG _ => tSq (tId (Elc kA (tren (plus 3) EcA) tTt) (tren (plus 3) Ca) (tren (plus 3) Cb))
  | kP => tTop
  end.

Lemma idC_okC kA EcA Eca Ecb Ca Cb : idC kA EcA Eca Ecb Ca Cb = tLam (tLam (tCase (tSort TS) (okC kA EcA Ecb Ca Cb) tBot (tV 1))).
Proof. destruct kA; reflexivity. Qed.

Definition idE kA EA Ea Eb := mkT (EIdTy kA EA Ea Eb) (tInr tTt) (tLam tUnit) (tLam tTt).

Lemma E_id kA A a b : E (tid kA A a b) = idE kA (E A) (E a) (E b). Proof. reflexivity. Qed.
Lemma idE_ren kA X a b r : tren r (idE kA X a b) = idE kA (tren r X) (tren r a) (tren r b).
Proof. destruct kA; reflexivity. Qed.
Lemma Ec_id kA A a b : Ec (tid kA A a b) = idE kA (Ec A) (Ec a) (Ec b). Proof. apply idE_ren. Qed.
Lemma Ev_id kA A a b : Ev (tid kA A a b) = idE kA (Ev A) (Ev a) (Ev b). Proof. apply idE_ren. Qed.
Lemma Cv_id kA A a b : Cv (tid kA A a b) = idC kA (Ev A) (Ev a) (Ev b) (Cv a) (Cv b).
Proof. unfold Cv. cbn [C]. rewrite idC_ren, !Cv_Ec. reflexivity. Qed.

Section IdE.
  Context (Γ : list ttm) (kA : kind) (EA Ea Eb : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy kA))
    (Ha : tty Γ Ea (Ele kA EA)) (Hb : tty Γ Eb (Ele kA EA)).

  Lemma ty_EIdTy : tty Γ (EIdTy kA EA Ea Eb) (tSort (TU (lvl kA))).
  Proof.
    destruct kA; cbn [EIdTy lvl]; apply T_sumU; try (apply T_unitU, HG).
    eapply T_id; [apply ty_Ele; auto | exact Ha | exact Hb].
  Qed.

  Lemma id_G1 : twf (EIdTy kA EA Ea Eb :: Γ). Proof. eapply twf_cons; [exact HG | exact ty_EIdTy]. Qed.

  Lemma ty_idE_parts :
    tty Γ (tInr tTt) (EIdTy kA EA Ea Eb) /\ tty Γ (tLam tUnit) (tPi (EIdTy kA EA Ea Eb) (tSort (TU (lvl kA)))) /\
    tty Γ (tLam tTt) (tPi (EIdTy kA EA Ea Eb) (tApp (twk (tLam tUnit)) (tV 0))).
  Proof.
    split; [| split].
    - destruct kA as [i|i|]; cbn [EIdTy].
      + eapply (T_inr _ _ _ _ i); [apply T_tt, HG |]. eapply T_id; [apply ty_Ele; auto | exact Ha | exact Hb].
      + eapply (T_inr _ _ _ _ 0); [apply T_tt, HG | apply T_unit, HG].
      + eapply (T_inr _ _ _ _ 0); [apply T_tt, HG | apply T_unit, HG].
    - eapply T_lam; [exact ty_EIdTy | apply T_unitU, id_G1].
    - eapply (ty_code_c0 _ _ _ _ (TU (lvl kA)) (TU 0)); [exact HG | exact ty_EIdTy | apply T_unit, id_G1 | apply T_tt, id_G1].
  Qed.

  Lemma ty_idE : tty Γ (idE kA EA Ea Eb) (TCodeTy (lvl kA)).
  Proof. destruct ty_idE_parts as (H1 & H2 & H3). apply ty_mkT; auto. exact ty_EIdTy. Qed.

  Lemma eq_Ele_idE : teq Γ (Ele (kT (lvl kA)) (idE kA EA Ea Eb)) (EIdTy kA EA Ea Eb) (tSort (TU (lvl kA))).
  Proof. destruct ty_idE_parts as (H1 & H2 & H3). unfold Ele. apply eq_cE_mkT; auto. exact ty_EIdTy. Qed.

  Lemma eq_Elc_idE x : tty Γ x (EIdTy kA EA Ea Eb) -> teq Γ (Elc (kT (lvl kA)) (idE kA EA Ea Eb) x) tUnit (tSort (TU (lvl kA))).
  Proof.
    intros Hx. destruct ty_idE_parts as (H1 & H2 & H3). unfold Elc, idE. eapply E_trans.
    - eapply (C_app' _ _ _ _ _ (EIdTy kA EA Ea Eb) (tSort (TU (lvl kA)))); [| apply E_refl, Hx | reflexivity].
      apply eq_cC_mkT; auto. exact ty_EIdTy.
    - change (tSort (TU (lvl kA))) with (tinst (tSort (TU (lvl kA))) x). change tUnit with (tinst tUnit x) at 2.
      eapply (E_beta _ _ _ _ _ (TU (lvl kA))); [exact ty_EIdTy | apply T_unitU, id_G1 | exact Hx].
  Qed.

  Lemma eq_PredTy_idE : teq Γ (PredTy (kT (lvl kA)) (idE kA EA Ea Eb)) (tPi (EIdTy kA EA Ea Eb) (tPi tUnit (tSort TS)))
                          (tSort (TU (S (lvl kA)))).
  Proof. destruct ty_idE_parts as (H1 & H2 & H3). unfold idE. apply PredTy_mkT; auto; [exact ty_EIdTy | apply T_unitU, id_G1]. Qed.
End IdE.

Section IdC.
  Context (i : nat).
  Local Notation kA := (kT i).
  Context (Γ : list ttm) (EcA Eca Ecb Ca Cb : ttm) (HG : twf Γ) (HA : tty Γ EcA (codeTy kA))
    (Ha : tty Γ Eca (Ele kA EcA)) (Hb : tty Γ Ecb (Ele kA EcA))
    (HCa : tty Γ Ca (Elc kA EcA Eca)) (HCb : tty Γ Cb (Elc kA EcA Ecb)).

  Let Γ2 := tUnit :: EIdTy kA EcA Eca Ecb :: Γ.
  Lemma ic_G2 : twf Γ2.
  Proof. eapply twf_cons; [exact (id_G1 Γ kA EcA Eca Ecb HG HA Ha Hb) | apply T_unit, (id_G1 Γ kA EcA Eca Ecb HG HA Ha Hb)]. Qed.

  Lemma ic_ren2 : rok (plus 2) Γ Γ2. Proof. unfold rok. cond0. Qed.
  Lemma ic_A2 : tty Γ2 (tren (plus 2) EcA) (codeTy kA). Proof. eapply ty_ren'; [exact ic_G2 | exact ic_ren2 | exact HA | apply codeTy_ren]. Qed.
  Lemma ic_a2 : tty Γ2 (tren (plus 2) Eca) (Ele kA (tren (plus 2) EcA)). Proof. eapply ty_ren'; [exact ic_G2 | exact ic_ren2 | exact Ha | apply Ele_ren]. Qed.
  Lemma ic_b2 : tty Γ2 (tren (plus 2) Ecb) (Ele kA (tren (plus 2) EcA)). Proof. eapply ty_ren'; [exact ic_G2 | exact ic_ren2 | exact Hb | apply Ele_ren]. Qed.

  Lemma ty_idC_body_T : tty (tUnit :: EIdTy kA EcA Eca Ecb :: Γ)
    (tCase (tSort TS) (okC kA EcA Ecb Ca Cb) tBot (tV 1)) (tSort TS).
  Proof.
    pose proof (id_G1 Γ (kT i) EcA Eca Ecb HG HA Ha Hb) as G1. pose proof ic_G2 as G2.
    set (Q := tId (Ele (kT i) (tren (plus 2) EcA)) (tren (plus 2) Eca) (tren (plus 2) Ecb)).
    assert (HQ : tty Γ2 Q (tSort (TU i))) by (eapply T_id; [apply ty_Ele; [exact G2 | exact ic_A2] | exact ic_a2 | exact ic_b2]).
    assert (G3 : twf (Q :: Γ2)) by (eapply twf_cons; [exact G2 | exact HQ]).
    assert (Hr3 : rok (plus 3) Γ (Q :: Γ2)) by (unfold rok; cond0).
    assert (A3 : tty (Q :: Γ2) (tren (plus 3) EcA) (codeTy (kT i))) by (eapply ty_ren'; [exact G3 | exact Hr3 | exact HA | apply codeTy_ren]).
    assert (a3 : tty (Q :: Γ2) (tren (plus 3) Eca) (Ele (kT i) (tren (plus 3) EcA))) by (eapply ty_ren'; [exact G3 | exact Hr3 | exact Ha | apply Ele_ren]).
    assert (b3 : tty (Q :: Γ2) (tren (plus 3) Ecb) (Ele (kT i) (tren (plus 3) EcA))) by (eapply ty_ren'; [exact G3 | exact Hr3 | exact Hb | apply Ele_ren]).
    assert (Ca3 : tty (Q :: Γ2) (tren (plus 3) Ca) (Elc (kT i) (tren (plus 3) EcA) (tren (plus 3) Eca))) by (eapply ty_ren'; [exact G3 | exact Hr3 | exact HCa | apply Elc_ren]).
    assert (Cb3 : tty (Q :: Γ2) (tren (plus 3) Cb) (Elc (kT i) (tren (plus 3) EcA) (tren (plus 3) Ecb))) by (eapply ty_ren'; [exact G3 | exact Hr3 | exact HCb | apply Elc_ren]).
    assert (HAs3 : tty (Q :: Γ2) (Ele (kT i) (tren (plus 3) EcA)) (tSort (TU i))) by (apply ty_Ele; [exact G3 | exact A3]).
    assert (Htr : tty (Q :: Γ2) (transp (Elc (kT i) (tren (plus 4) EcA) (tV 0)) (tV 0) (tren (plus 3) Ca))
                    (Elc (kT i) (tren (plus 3) EcA) (tren (plus 3) Ecb))).
    { unfold transp. set (X := Ele (kT i) (tren (plus 3) EcA)).
      set (D := tId (twk X) (twk (tren (plus 3) Eca)) (tV 0) :: X :: Q :: Γ2).
      assert (GX : twf (X :: Q :: Γ2)) by (eapply twf_cons; [exact G3 | exact HAs3]).
      assert (GD : twf D).
      { eapply twf_cons; [exact GX |]. eapply T_id; [eapply T_wk'; [exact HAs3 | exact HAs3 | reflexivity] |
          eapply T_wk'; [exact a3 | exact HAs3 | reflexivity] | eapply T_var'; [exact GX | reflexivity]]. }
      eapply T_J' with (A := X) (a := tren (plus 3) Eca) (b := tren (plus 3) Ecb) (s := TU i) (i := i).
      - exact HAs3.
      - exact a3.
      - rewrite Elc_ren. cbn [tren]. apply ty_Elc; [exact GD | | eapply T_var'; [exact GD | cbn; unfold X; rn]].
        rewrite tren_tren. eapply ty_ren'; [exact GD | | exact HA | apply codeTy_ren]. unfold rok. cond0.
      - replace (tinst2 (tren (fun n => match n with 0 => 1 | S n => S (S n) end) (Elc (kT i) (tren (plus 4) EcA) (tV 0))) (tren (plus 3) Eca) tRefl)
          with (Elc (kT i) (tren (plus 3) EcA) (tren (plus 3) Eca)) by sn. exact Ca3.
      - eapply T_var'; [exact G3 | cbn; unfold Q; rn].
      - sn. }
    change (tSort TS) with (tinst (tSort TS) (tV 1)).
    eapply T_case with (A := Q) (B := tUnit) (s := TU 0) (i := i).
    - exact HQ.
    - apply T_unitU, G2.
    - apply T_sortS. eapply twf_cons; [exact G2 | apply T_sumU; [exact HQ | apply T_unitU, G2]].
    - cbn. eapply T_sq with (i := i). eapply T_id; [apply ty_Elc; [exact G3 | exact A3 | exact b3] | exact Htr | exact Cb3].
    - cbn. apply T_bot. eapply twf_cons; [exact G2 | apply T_unit, G2].
    - eapply T_var'; [exact G2 | cbn; unfold Q; rn].
  Qed.
End IdC.

Lemma ty_idC_body Γ kA EcA Eca Ecb Ca Cb : twf Γ -> tty Γ EcA (codeTy kA) ->
  tty Γ Eca (Ele kA EcA) -> tty Γ Ecb (Ele kA EcA) -> tty Γ Ca (Elc kA EcA Eca) -> tty Γ Cb (Elc kA EcA Ecb) ->
  tty (tUnit :: EIdTy kA EcA Eca Ecb :: Γ) (tCase (tSort TS) (okC kA EcA Ecb Ca Cb) tBot (tV 1)) (tSort TS).
Proof.
  intros HG HA Ha Hb HCa HCb. destruct kA as [i|i|]; [apply ty_idC_body_T; auto | |].
  all: pose proof (id_G1 Γ _ EcA Eca Ecb HG HA Ha Hb) as G1.
  all: assert (G2 : twf (tUnit :: EIdTy _ EcA Eca Ecb :: Γ)) by (eapply twf_cons; [exact G1 | apply T_unit, G1]).
  all: change (tSort TS) with (tinst (tSort TS) (tV 1)).
  all: eapply T_case with (A := tUnit) (B := tUnit) (s := TU 0) (i := 0);
         [apply T_unit, G2 | apply T_unit, G2 | apply T_sortS; eapply twf_cons; [exact G2 | apply T_sumU; apply T_unit, G2] | |
          cbn; apply T_bot; eapply twf_cons; [exact G2 | apply T_unit, G2] | eapply T_var'; [exact G2 | reflexivity]].
  - cbn. assert (G3 : twf (tUnit :: tUnit :: EIdTy (kG i) EcA Eca Ecb :: Γ)) by (eapply twf_cons; [exact G2 | apply T_unit, G2]).
    assert (Hr3 : rok (plus 3) Γ (tUnit :: tUnit :: EIdTy (kG i) EcA Eca Ecb :: Γ)) by (unfold rok; cond0).
    eapply T_sq with (i := i). eapply T_id.
    + apply ty_Elc; [exact G3 | eapply ty_ren'; [exact G3 | exact Hr3 | exact HA | apply codeTy_ren] | apply T_tt, G3].
    + eapply ty_ren'; [exact G3 | exact Hr3 | exact HCa | rewrite Elc_ren; unfold Elc; reflexivity].
    + eapply ty_ren'; [exact G3 | exact Hr3 | exact HCb | rewrite Elc_ren; unfold Elc; reflexivity].
  - cbn. apply T_top. eapply twf_cons; [exact G2 | apply T_unit, G2].
Qed.

Lemma ty_idC Γ kA EcA Eca Ecb Ca Cb : twf Γ -> tty Γ EcA (codeTy kA) ->
  tty Γ Eca (Ele kA EcA) -> tty Γ Ecb (Ele kA EcA) -> tty Γ Ca (Elc kA EcA Eca) -> tty Γ Cb (Elc kA EcA Ecb) ->
  tty Γ (idC kA EcA Eca Ecb Ca Cb) (tPi (EIdTy kA EcA Eca Ecb) (tPi tUnit (tSort TS))).
Proof.
  intros HG HA Ha Hb HCa HCb. pose proof (id_G1 Γ _ EcA Eca Ecb HG HA Ha Hb) as G1.
  rewrite idC_okC. eapply T_lam; [exact (ty_EIdTy Γ _ EcA Eca Ecb HG HA Ha Hb) |]. eapply T_lam; [apply T_unit, G1 |].
  apply ty_idC_body; auto.
Qed.

Lemma ty_idC_pred Γ kA EcA Eca Ecb Ca Cb : twf Γ -> tty Γ EcA (codeTy kA) ->
  tty Γ Eca (Ele kA EcA) -> tty Γ Ecb (Ele kA EcA) -> tty Γ Ca (Elc kA EcA Eca) -> tty Γ Cb (Elc kA EcA Ecb) ->
  tty Γ (idC kA EcA Eca Ecb Ca Cb) (PredTy (kT (lvl kA)) (idE kA EcA Eca Ecb)).
Proof.
  intros. eapply T_conv; [apply ty_idC; eauto | apply E_sym; eapply eq_PredTy_idE; eauto].
Qed.

Lemma Vty_id q G k A a b : Pwfq q G -> Vty q G A k -> tty (ctxE G) (E a) (Ele k (E A)) -> tty (ctxE G) (E b) (Ele k (E A)) ->
  (2 <= q -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a))) -> (2 <= q -> tty (ctxC G) (C b) (Elc k (Ec A) (Ec b))) ->
  Vty q G (tid k A a b) (kT (lvl k)).
Proof.
  intros HW [EA CA] Ea Eb Ca Cb. pose proof HW as (HwE & HwC & _). split.
  - rewrite E_id. apply ty_idE; auto.
  - intros Hq2. specialize (HwC ltac:(lia)). cbn [C]. rewrite Ec_id.
    apply ty_idC_pred; [exact HwC | apply eC_code; auto | apply eC_ty; auto | apply eC_ty; auto | apply Ca; lia | apply Cb; lia].
Qed.

Lemma s_idform G A a b k : Ptyp G A (Syntax.tsort k) (usort k) -> Ptyp G a A k -> Ptyp G b A k ->
  Ptyp G (tid k A a b) (Syntax.tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros IH1 IH2 IH3 q Hq HW. destruct (IH1 q Hq HW) as (_ & HA & _ & _).
  destruct (IH2 q Hq HW) as (_ & Ea & Ca & _). destruct (IH3 q Hq HW) as (_ & Eb & Cb & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof HW as (HwE & HwC & _).
  apply s_code; [exact HW | rewrite E_id; apply ty_idE; auto | | reflexivity].
  intros Hq1. specialize (HwC Hq1). cbn [C]. rewrite Ec_id.
  apply ty_idC_pred; [exact HwC | apply eC_code; auto | apply eC_ty; auto | apply eC_ty; auto | apply Ca; lia | apply Cb; lia].
Qed.
