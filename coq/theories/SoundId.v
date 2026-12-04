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

(** ** Reflexivity *)

Lemma E_refl_k k a : E (trefl k a) = tInl (if isT k then tRefl else tTt). Proof. reflexivity. Qed.

Lemma ty_refl_E Γ k EA Ea : twf Γ -> tty Γ EA (codeTy k) -> tty Γ Ea (Ele k EA) ->
  tty Γ (tInl (if isT k then tRefl else tTt)) (EIdTy k EA Ea Ea).
Proof.
  intros HG HA Ha. destruct k as [i|i|]; cbn [isT EIdTy].
  - eapply (T_inl _ _ _ _ i); [apply T_refl, Ha | apply T_unitU, HG].
  - eapply (T_inl _ _ _ _ 0); [apply T_tt, HG | apply T_unit, HG].
  - eapply (T_inl _ _ _ _ 0); [apply T_tt, HG | apply T_unit, HG].
Qed.

Lemma s_refl G A a k : Pisty G A k -> Ptyp G a A k -> Ptyp G (trefl k a) (tid k A a a) (kT (lvl k)).
Proof.
  intros IHA IHa q Hq HW. pose proof (IHA q Hq HW) as VA. destruct (IHa q Hq HW) as (_ & Ea & Ca & Va).
  pose proof VA as [EA CA]. pose proof HW as (HwE & HwC & HwV & _).
  split; [apply Vty_id; try assumption; intros; apply Ca; lia |].
  assert (Er : tty (ctxE G) (E (trefl k a)) (Ele (kT (lvl k)) (E (tid k A a a)))).
  { rewrite E_id, E_refl_k. eapply T_conv; [apply ty_refl_E; [exact HwE | exact EA | exact Ea] |].
    apply E_sym, (eq_Ele_idE (ctxE G) k (E A) (E a) (E a)); [exact HwE | exact EA | exact Ea | exact Ea]. }
  split; [exact Er | split].
  - intros Hq1. specialize (HwC Hq1). cbn [C]. rewrite Ec_id.
    assert (Hx : tty (ctxC G) (Ec (trefl k a)) (EIdTy k (Ec A) (Ec a) (Ec a))).
    { eapply T_conv; [| apply (eq_Ele_idE (ctxC G) k (Ec A) (Ec a) (Ec a)); [auto | apply eC_code; auto | apply eC_ty; auto | apply eC_ty; auto]].
      rewrite <- Ec_id. apply eC_ty; auto. }
    eapply T_conv; [apply T_tt, HwC | apply E_sym].
    apply (eq_Elc_idE (ctxC G) k (Ec A) (Ec a) (Ec a)); [auto | apply eC_code; auto | apply eC_ty; auto | apply eC_ty; auto | exact Hx].
  - intros Hq2. specialize (HwV Hq2). specialize (Va Hq2). specialize (HwC ltac:(lia)). specialize (Ca ltac:(lia)).
    assert (EvA : tty (ctxV G) (Ev A) (codeTy k)) by (apply eV_code; auto).
    assert (Eva : tty (ctxV G) (Ev a) (Ele k (Ev A))) by (apply eV_ty; auto).
    assert (Cva : tty (ctxV G) (Cv a) (Elc k (Ev A) (Ev a))) by (apply vC_ty; auto).
    rewrite Cv_id, idC_okC. unfold Elv. change (Cv (trefl k a)) with tTt.
    replace (Ev (trefl k a)) with (tInl (if isT k then tRefl else tTt)) by (destruct k; reflexivity).
    pose proof (ty_idC_body _ _ _ _ _ _ _ HwV EvA Eva Eva Cva Cva) as Hbody.
    pose proof (ty_refl_E _ _ _ _ HwV EvA Eva) as Hx.
    assert (HE : tty (ctxV G) (EIdTy k (Ev A) (Ev a) (Ev a)) (tSort (TU (lvl k)))) by (apply ty_EIdTy; auto).
    eapply T_conv; [| apply E_sym; exact (eq_beta2 _ _ _ _ (tSort TS) _ tTt _ (TU 0) HwV HE
      (T_unit _ (id_G1 _ _ _ _ _ HwV EvA Eva Eva)) Hbody Hx (T_tt _ HwV))].
    cbn [tinst2 tsubst ups scons]. cbn [tsubst].
    assert (HQ : forall i, k = kT i -> tty (ctxV G) (tId (Ele k (Ev A)) (Ev a) (Ev a)) (tSort (TU i))).
    { intros i ->. eapply T_id; [apply ty_Ele; auto | exact Eva | exact Eva]. }
    destruct k as [i|i|]; cbn [isT okC].
    + (* relevant: case-β, then J-β *)
      set (Q := tId (Ele (kT i) (Ev A)) (Ev a) (Ev a)). specialize (HQ i eq_refl).
      assert (GQ : twf (Q :: ctxV G)) by (eapply twf_cons; eauto).
      set (l := tsubst (ups (scons tTt (scons (tInl tRefl) tV)))
                 (tSq (tId (Elc (kT i) (tren (plus 3) (Ev A)) (tren (plus 3) (Ev a)))
                    (transp (Elc (kT i) (tren (plus 4) (Ev A)) (tV 0)) (tV 0) (tren (plus 3) (Cv a))) (tren (plus 3) (Cv a))))).
      assert (Hl : l = tSq (tId (Elc (kT i) (twk (Ev A)) (twk (Ev a)))
                    (tJ (Elc (kT i) (tren (plus 3) (Ev A)) (tV 1)) (twk (Cv a)) (tV 0)) (twk (Cv a)))).
      { subst l. unfold transp. sn. }
      assert (Hr1 : rok S (ctxV G) (Q :: ctxV G)) by apply rok_wk.
      assert (A1 : tty (Q :: ctxV G) (twk (Ev A)) (codeTy (kT i))) by (eapply ty_ren'; [exact GQ | exact Hr1 | exact EvA | apply codeTy_ren]).
      assert (a1 : tty (Q :: ctxV G) (twk (Ev a)) (Ele (kT i) (twk (Ev A)))) by (eapply ty_ren'; [exact GQ | exact Hr1 | exact Eva | apply Ele_ren]).
      assert (Ca1 : tty (Q :: ctxV G) (twk (Cv a)) (Elc (kT i) (twk (Ev A)) (twk (Ev a)))) by (eapply ty_ren'; [exact GQ | exact Hr1 | exact Cva | apply Elc_ren]).
      assert (HAs1 : tty (Q :: ctxV G) (Ele (kT i) (twk (Ev A))) (tSort (TU i))) by (apply ty_Ele; auto).
      set (X := Ele (kT i) (twk (Ev A))).
      assert (GX : twf (X :: Q :: ctxV G)) by (eapply twf_cons; eauto).
      assert (GD : twf (tId (twk X) (twk (twk (Ev a))) (tV 0) :: X :: Q :: ctxV G)).
      { eapply twf_cons; [exact GX |]. eapply T_id; [eapply T_wk'; [exact HAs1 | exact HAs1 | reflexivity] |
          eapply T_wk'; [exact a1 | exact HAs1 | reflexivity] | eapply T_var'; [exact GX | reflexivity]]. }
      assert (HP : tty (tId (twk X) (twk (twk (Ev a))) (tV 0) :: X :: Q :: ctxV G) (Elc (kT i) (tren (plus 3) (Ev A)) (tV 1)) (tSort (TU i))).
      { apply ty_Elc; [exact GD | | eapply T_var'; [exact GD | cbn; unfold X; rn]].
        eapply ty_ren'; [exact GD | | exact EvA | apply codeTy_ren]. unfold rok. cond0. }
      assert (Hl' : tty (Q :: ctxV G) l (tSort TS)).
      { rewrite Hl. eapply T_sq with (i := i). eapply T_id; [apply ty_Elc; auto | | exact Ca1].
        eapply T_J' with (A := X) (a := twk (Ev a)) (b := twk (Ev a)) (s := TU i) (i := i); [exact HAs1 | exact a1 | exact HP | | |].
        - replace (tinst2 (Elc (kT i) (tren (plus 3) (Ev A)) (tV 1)) (twk (Ev a)) tRefl) with (Elc (kT i) (twk (Ev A)) (twk (Ev a))) by sn. exact Ca1.
        - eapply T_var'; [exact GQ | cbn; unfold Q; rn].
        - sn. }
      assert (GU : twf (tUnit :: ctxV G)) by (eapply twf_cons; [exact HwV | apply T_unit, HwV]).
      eapply (T_conv _ _ _ _ TS); [| apply E_sym; change (tSort TS) with (tinst (tSort TS) (tInl tRefl));
        eapply E_case_inl with (A := Q) (B := tUnit) (s := TU 0) (i := i)].
      * change (tinst l tRefl) with (tsubst (scons tRefl tV) l). rewrite Hl.
        replace (tsubst (scons tRefl tV) (tSq (tId (Elc (kT i) (twk (Ev A)) (twk (Ev a))) (tJ (Elc (kT i) (tren (plus 3) (Ev A)) (tV 1)) (twk (Cv a)) (tV 0)) (twk (Cv a)))))
          with (tSq (tId (Elc (kT i) (Ev A) (Ev a)) (tJ (Elc (kT i) (tren (plus 2) (Ev A)) (tV 1)) (Cv a) tRefl) (Cv a))) by sn.
        eapply T_conv; [eapply T_sqI with (i := i); [apply T_refl, Cva | eapply T_id; [apply ty_Elc; auto | exact Cva | exact Cva]] |].
        eapply C_sq. eapply C_id; [apply E_refl, ty_Elc; auto | | apply E_refl, Cva].
        apply E_sym. replace (Elc (kT i) (Ev A) (Ev a)) with (tinst2 (Elc (kT i) (tren (plus 2) (Ev A)) (tV 1)) (Ev a) tRefl) by sn.
        eapply E_J_beta with (A := Ele (kT i) (Ev A)) (s := TU i) (i := i); [apply ty_Ele; auto | exact Eva | |
          replace (tinst2 (Elc (kT i) (tren (plus 2) (Ev A)) (tV 1)) (Ev a) tRefl) with (Elc (kT i) (Ev A) (Ev a)) by sn; exact Cva].
        assert (GX0 : twf (Ele (kT i) (Ev A) :: ctxV G)) by (eapply twf_cons; [exact HwV | apply ty_Ele; auto]).
        assert (GD0 : twf (tId (twk (Ele (kT i) (Ev A))) (twk (Ev a)) (tV 0) :: Ele (kT i) (Ev A) :: ctxV G)).
        { eapply twf_cons; [exact GX0 |]. eapply T_id; [eapply T_wk'; [apply ty_Ele; auto | apply ty_Ele; auto | reflexivity] |
            eapply T_wk'; [exact Eva | apply ty_Ele; auto | reflexivity] | eapply T_var'; [exact GX0 | reflexivity]]. }
        apply ty_Elc; [exact GD0 | | eapply T_var'; [exact GD0 | cbn; rn]].
        eapply ty_ren'; [exact GD0 | | exact EvA | apply codeTy_ren]. unfold rok. cond0.
      * exact HQ.
      * apply T_sortS. eapply twf_cons; [exact HwV | apply T_sumU; [exact HQ | apply T_unitU, HwV]].
      * exact Hl'.
      * cbn. apply T_bot, GU.
      * apply T_refl, Eva.
      * apply T_unitU, HwV.
    + (* ghost *)
      assert (GU : twf (tUnit :: ctxV G)) by (eapply twf_cons; [exact HwV | apply T_unit, HwV]).
      assert (Hr1 : rok S (ctxV G) (tUnit :: ctxV G)) by apply rok_wk.
      eapply (T_conv _ _ _ _ TS); [| apply E_sym; change (tSort TS) with (tinst (tSort TS) (tInl tTt));
        eapply E_case_inl with (A := tUnit) (B := tUnit) (s := TU 0) (i := 0)].
      * replace (tinst (tsubst (ups (scons tTt (scons (tInl tTt) tV))) (tSq (tId (Elc (kG i) (tren (plus 3) (Ev A)) tTt) (tren (plus 3) (Cv a)) (tren (plus 3) (Cv a))))) tTt)
          with (tSq (tId (Elc (kG i) (Ev A) tTt) (Cv a) (Cv a))) by sn.
        eapply T_sqI with (i := i); [apply T_refl; exact Cva | eapply T_id; [apply ty_Elc; [auto | auto | apply T_tt, HwV] | exact Cva | exact Cva]].
      * apply T_unit, HwV.
      * apply T_sortS. eapply twf_cons; [exact HwV | apply T_sumU; apply T_unit, HwV].
      * replace (tsubst (ups (scons tTt (scons (tInl tTt) tV))) (tSq (tId (Elc (kG i) (tren (plus 3) (Ev A)) tTt) (tren (plus 3) (Cv a)) (tren (plus 3) (Cv a)))))
          with (tSq (tId (Elc (kG i) (twk (Ev A)) tTt) (twk (Cv a)) (twk (Cv a)))) by sn.
        cbn. eapply T_sq with (i := i). eapply T_id.
        -- apply ty_Elc; [exact GU | eapply ty_ren'; [exact GU | apply rok_wk | exact EvA | apply codeTy_ren] | apply T_tt, GU].
        -- eapply ty_ren'; [exact GU | apply rok_wk | exact Cva | unfold Elc; reflexivity].
        -- eapply ty_ren'; [exact GU | apply rok_wk | exact Cva | unfold Elc; reflexivity].
      * cbn. apply T_bot, GU.
      * apply T_tt, HwV.
      * apply T_unit, HwV.
    + (* proposition *)
      assert (GU : twf (tUnit :: ctxV G)) by (eapply twf_cons; [exact HwV | apply T_unit, HwV]).
      eapply (T_conv _ _ _ _ TS); [| apply E_sym; change (tSort TS) with (tinst (tSort TS) (tInl tTt));
        eapply E_case_inl with (A := tUnit) (B := tUnit) (s := TU 0) (i := 0)].
      * cbn. apply T_ttS, HwV.
      * apply T_unit, HwV.
      * apply T_sortS. eapply twf_cons; [exact HwV | apply T_sumU; apply T_unit, HwV].
      * cbn. apply T_top, GU.
      * cbn. apply T_bot, GU.
      * apply T_tt, HwV.
      * apply T_unit, HwV.
Qed.

(** ** The rules [H] *)

Lemma s_Hc G A a b e k : Ptyp G a A k -> Ptyp G b A k ->
  Ptyp G e (tid k (topen Pc k A) (tbox Pc a) (tbox Pc b)) (kT (lvl k)) ->
  Ptyp G (tH Pc k a e) (tid k A a b) (kT (lvl k)).
Proof. intros _ _ IH q Hq HW. exact (IH q Hq HW). Qed.

Lemma s_He G A a b e k : haspred G Pc -> Ptyp G a A k -> Ptyp G b A k ->
  Ptyp G e (tid k (topen Pe k A) (tbox Pe a) (tbox Pe b)) (kT (lvl k)) ->
  Ptyp G (tH Pe k a e) (tid k A a b) (kT (lvl k)).
Proof.
  intros Hp IHa IHb IHe q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  destruct (IHa q Hq HW) as (VA & Ea & Ca & _). destruct (IHb q Hq HW) as (_ & Eb & Cb & _).
  destruct (IHe q Hq HW) as (_ & Ee & Ce & _). pose proof VA as [EA _]. pose proof HW as (HwE & HwC & _).
  assert (HdA : tty (ctxE G) (downE k (E A)) (codeTy k)) by (apply ty_downE; auto).
  assert (Hd : forall Γ X x y, twf Γ -> tty Γ X (codeTy k) -> tty Γ x (Ele k X) -> tty Γ y (Ele k X) ->
            teq Γ (EIdTy k (downE k X) x y) (EIdTy k X x y) (tSort (TU (lvl k)))).
  { intros Γ X x y HG HX Hx Hy. destruct k as [i|i|]; cbn [EIdTy].
    - apply C_sum; [| apply E_refl, T_unitU, HG]. apply C_id; [exact (eq_Ele_downE Γ (kT i) X HG HX) | |].
      + apply E_refl. eapply T_conv; [exact Hx | apply E_sym; exact (eq_Ele_downE Γ (kT i) X HG HX)].
      + apply E_refl. eapply T_conv; [exact Hy | apply E_sym; exact (eq_Ele_downE Γ (kT i) X HG HX)].
    - apply E_refl. apply T_sumU; apply T_unitU, HG.
    - apply E_refl. apply T_sumU; apply T_unitU, HG. }
  split; [apply Vty_id; auto; intros; lia | split; [| split; [| intros; lia]]].
  - cbn [E]. rewrite E_id in *. cbn [E] in Ee.
    assert (Ea' : tty (ctxE G) (E a) (Ele k (downE k (E A)))) by (eapply T_conv; [exact Ea | apply E_sym, eq_Ele_downE; auto]).
    assert (Eb' : tty (ctxE G) (E b) (Ele k (downE k (E A)))) by (eapply T_conv; [exact Eb | apply E_sym, eq_Ele_downE; auto]).
    eapply T_conv; [exact Ee |]. eapply E_trans; [apply (eq_Ele_idE (ctxE G) k (downE k (E A)) (E a) (E b)); auto |].
    eapply E_trans; [apply Hd; auto | apply E_sym, (eq_Ele_idE (ctxE G) k (E A) (E a) (E b)); auto].
  - intros Hq1. specialize (HwC Hq1). specialize (Ce Hq1). cbn [C]. rewrite Ec_id in *. cbn [E] in Ce.
    change (Ec (tbox Pe a)) with (Ec a) in Ce. change (Ec (tbox Pe b)) with (Ec b) in Ce.
    replace (Ec (topen Pe k A)) with (downE k (Ec A)) in Ce by (unfold Ec; cbn [E]; rewrite downE_ren; reflexivity).
    assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (Ecb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (HdcA : tty (ctxC G) (downE k (Ec A)) (codeTy k)) by (apply ty_downE; auto).
    assert (Eca' : tty (ctxC G) (Ec a) (Ele k (downE k (Ec A)))) by (eapply T_conv; [exact Eca | apply E_sym, eq_Ele_downE; auto]).
    assert (Ecb' : tty (ctxC G) (Ec b) (Ele k (downE k (Ec A)))) by (eapply T_conv; [exact Ecb | apply E_sym, eq_Ele_downE; auto]).
    assert (Ece : tty (ctxC G) (Ec e) (EIdTy k (downE k (Ec A)) (Ec a) (Ec b))).
    { eapply T_conv; [| apply (eq_Ele_idE (ctxC G) k (downE k (Ec A)) (Ec a) (Ec b)); auto].
      replace (idE k (downE k (Ec A)) (Ec a) (Ec b)) with (Ec (tid k (topen Pe k A) (tbox Pe a) (tbox Pe b)))
        by (rewrite Ec_id; unfold Ec at 1; cbn [E]; rewrite downE_ren; reflexivity).
      apply eC_ty; auto. }
    eapply T_conv; [exact Ce |]. eapply E_trans; [apply (eq_Elc_idE (ctxC G) k (downE k (Ec A)) (Ec a) (Ec b)); auto |].
    apply E_sym, (eq_Elc_idE (ctxC G) k (Ec A) (Ec a) (Ec b)); auto.
    eapply T_conv; [exact Ece | apply Hd; auto].
Qed.

Lemma s_H_beta G P A a k : Ptyp G a A k -> Ptyp G (tH P k a (trefl k (tbox P a))) (tid k A a a) (kT (lvl k)) ->
  Ptmeq G (tH P k a (trefl k (tbox P a))) (trefl k a) (tid k A a a) (kT (lvl k)).
Proof.
  intros _ IH q Hq HW. destruct (IH q Hq HW) as (V0 & E0' & C0' & _).
  split; [exact V0 | split; [split; [exact E0' | split; [exact E0' | apply E_refl, E0']] |]].
  intros Hq1. specialize (C0' Hq1). split; [exact C0' | split; [exact C0' | apply E_refl, C0']].
Qed.

(** [H] on a [refl] whose endpoints agree only at [¶e]: the
    interpretations of [refl] ignore the argument. *)
Lemma s_H_beta_refl G P A a b x k : Ptyp G a A k -> Ptyp G (tH P k a (trefl k x)) (tid k A a b) (kT (lvl k)) ->
  Ptyp G (trefl k a) (tid k A a b) (kT (lvl k)) ->
  Ptmeq G (tH P k a (trefl k x)) (trefl k a) (tid k A a b) (kT (lvl k)).
Proof.
  intros _ IH _ q Hq HW. destruct (IH q Hq HW) as (V0 & E0' & C0' & _).
  split; [exact V0 | split; [split; [exact E0' | split; [exact E0' | apply E_refl, E0']] |]].
  intros Hq1. specialize (C0' Hq1). split; [exact C0' | split; [exact C0' | apply E_refl, C0']].
Qed.
