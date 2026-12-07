(** * Soundness: elimination of closed modalities ([letbox]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Substitutions for three variables *)

Definition sig3 (e c v : ttm) (k : nat) : nat -> ttm := scons v (scons c (scons e (fun n => tV (k + n)))).

Lemma sbs3 Γ Γ0 k X Y Z e c v :
  twf Γ -> rok (plus k) Γ0 Γ ->
  tty Γ e (tren (plus k) X) -> tty Γ c (tsubst (scons e (fun n => tV (k + n))) Y) ->
  tty Γ v (tsubst (scons c (scons e (fun n => tV (k + n)))) Z) ->
  sbs (sig3 e c v k) Γ (Z :: Y :: X :: Γ0).
Proof.
  intros HG Hr He Hc Hv [|[|[|n]]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hv.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). exact He.
  - destruct (tnth Γ0 n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). apply T_var; [exact HG |]. apply Hr, Hn.
Qed.

Lemma seqs3 Γ Γ0 k X Y Z e c v e' c' v' :
  twf Γ -> rok (plus k) Γ0 Γ ->
  teq Γ e e' (tren (plus k) X) -> teq Γ c c' (tsubst (scons e (fun n => tV (k + n))) Y) ->
  teq Γ v v' (tsubst (scons c (scons e (fun n => tV (k + n)))) Z) ->
  seqs (sig3 e c v k) (sig3 e' c' v' k) Γ (Z :: Y :: X :: Γ0).
Proof.
  intros HG Hr He Hc Hv [|[|[|n]]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hv.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). exact He.
  - destruct (tnth Γ0 n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite <- (tren_as_tsubst (fun n => k + n)). apply E_refl, T_var; [exact HG |]. apply Hr, Hn.
Qed.

Lemma rok_plus0 Γ : rok (plus 0) Γ Γ.
Proof. intros n B E'. unfold plus. cbn. rewrite E'. f_equal. rewrite tren_as_tsubst. symmetry. apply tsubst_id_ext. reflexivity. Qed.

Lemma sbs2 Γ X Y e c : twf Γ -> tty Γ e X -> tty Γ c (tinst Y e) -> sbs (scons c (scons e tV)) Γ (Y :: X :: Γ).
Proof.
  intros HG He Hc [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact He.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply T_var; [exact HG | exact Hn].
Qed.

Lemma seqs2 Γ X Y e c e' c' : twf Γ -> teq Γ e e' X -> teq Γ c c' (tinst Y e) ->
  seqs (scons c (scons e tV)) (scons c' (scons e' tV)) Γ (Y :: X :: Γ).
Proof.
  intros HG He Hc [|[|n]] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. exact Hc.
  - injection E' as <-. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact He.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. apply E_refl, T_var; [exact HG | exact Hn].
Qed.

Lemma s2_shift m : s2 (fun n => tvar (S n)) m = tV (S (S m)).
Proof.
  destruct (split2 m) as [n [-> | ->]]; [rewrite s2_even | rewrite s2_odd]; cbn.
  - f_equal. lia.
  - unfold Ec. cbn. unfold ece. f_equal. lia.
Qed.

Lemma Ec_boxinst_e B : Ec (boxinst Pe B) = tsubst (scons (tPair (tV 1) (tV 0)) (scons tTt (fun n => tV (S (S n))))) (Ec B).
Proof. unfold boxinst. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_shift. Qed.

(** ** The constancy premise of the erased [letbox]

    [Γ, i : A, j : A, 🔒♯, ¶ₑ ⊢ b ≡ b[j/i]] is an equation of the erased
    layer only. It makes the erased component of the body independent of
    the erased component of the bound variable: at any point [ea] of the
    erased layer of [A], it equals the body at the error point. *)

Definition lctx (P : pred) (G : ctx) (A : tm) (k : kind) : ctx :=
  erestr P :: elock Msharp :: evar (Syntax.wk A) k :: evar A k :: G.

Lemma Pwfq_lctx q P G A k : Pwfq q G -> Vty q G A k -> Pwfq q (lctx P G A k).
Proof.
  intros HW VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. unfold lctx.
  apply (proj2 (Pwfq_restr _ _ _)), (proj2 (Pwfq_lock _ _ _)).
  apply Pwfq_ext; [exact HW1 | exact (Vty_wk _ _ _ _ _ _ HW1 VA)].
Qed.

Lemma sbs_tren r Γ Δ : twf Δ -> rok r Γ Δ -> sbs (fun n => tV (r n)) Δ Γ.
Proof. intros HD Hr n B E'. rewrite <- tren_as_tsubst. apply T_var; [exact HD | apply Hr, E']. Qed.

Lemma sbs_idL Γ : twf Γ -> sbs tV Γ Γ.
Proof. intros HG n B E'. rewrite tsubst_id. apply T_var; [exact HG | exact E']. Qed.

Lemma sbs1 Γ X x : twf Γ -> tty Γ x X -> sbs (scons x tV) Γ (X :: Γ).
Proof. intros HG Hx. apply sbs_scons; [exact HG | apply sbs_idL, HG | rewrite tsubst_id; exact Hx]. Qed.

Lemma seqs1 Γ X x x' : twf Γ -> teq Γ x x' X -> seqs (scons x tV) (scons x' tV) Γ (X :: Γ).
Proof.
  intros HG Hx [|n] B E'; cbn in E' |- *.
  - injection E' as <-. unfold twk. rewrite tsubst_tren. cbn. rewrite tsubst_id. exact Hx.
  - destruct (tnth Γ n) eqn:Hn; cbn in E'; [|discriminate]. injection E' as <-.
    unfold twk. rewrite tsubst_tren. cbn. rewrite tsubst_id. apply E_refl, T_var; [exact HG | exact Hn].
Qed.

Lemma rok_ece G : rok ece (ctxE G) (ctxC G).
Proof. intros n B E'. rewrite nthC_ece, E'. reflexivity. Qed.

Lemma rok_eve G : rok eve (ctxE G) (ctxV G).
Proof. intros n B E'. rewrite nthV_eve, E'. reflexivity. Qed.

Section LbCst.
  Context (q : nat) (G : ctx) (A B b : tm) (k kC : kind) (P : pred) (HW : Pwfq q G) (VA : Vty q G A k)
    (Hcst : Ptmeq (lctx P G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst P B)) kC).

  Lemma lbcst Δ ρ ea : twf Δ -> sbs ρ Δ (ctxE G) -> tty Δ ea (Ele k (tsubst ρ (E A))) ->
    teq Δ (tsubst (scons ea ρ) (E b)) (tsubst (scons (erre k (tsubst ρ (E A))) ρ) (E b))
          (Ele kC (tsubst (scons ea ρ) (E (boxinst P B)))).
  Proof.
    intros HD Hρ Hea.
    pose proof (Pwfq_lctx q P G A k HW VA) as HWl.
    destruct (Hcst 0 (Nat.le_0_l _) (Pwfq_mono _ 0 _ (Nat.le_0_l _) HWl)) as (_ & (_ & _ & EQ) & _).
    assert (HEA : tty Δ (tsubst ρ (E A)) (codeTy k)) by (rewrite <- (codeTy_sub ρ); exact (subst_ty _ _ _ _ _ HD Hρ (proj1 VA))).
    set (err := erre k (tsubst ρ (E A))).
    assert (Hs : sbs (scons err (scons ea ρ)) Δ (ctxE (lctx P G A k))).
    { cbn [ctxE lctx]. apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | exact Hρ |] |].
      - rewrite Ele_sub. exact Hea.
      - rewrite E_wk, Ele_sub. unfold twk. rewrite tsubst_tren. apply ty_erre; [exact HD | exact HEA]. }
    pose proof (subst_eq _ _ _ _ _ _ HD Hs EQ) as R.
    unfold Syntax.wk in R. rewrite !E_ren, Ele_sub in R.
    assert (X1 : forall Z, tsubst (scons err (scons ea ρ)) (tren S Z) = tsubst (scons ea ρ) Z)
      by (intros Z; rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    assert (X2 : tsubst (scons err (scons ea ρ)) (tren (Syntax.upr S) (E b)) = tsubst (scons err ρ) (E b))
      by (rewrite tsubst_tren; apply tsubst_ext; intros [|n]; reflexivity).
    rewrite X1, X2, X1 in R. exact R.
  Qed.
End LbCst.

(** Under [🔒♯, ¶] the premise is also an equation of the contracted layer:
    the contracted component of the body does not depend on the bound
    variable's erased and contracted components. *)
Section LbCstC.
  Context (q : nat) (G : ctx) (A B b : tm) (k kC : kind) (HW : Pwfq q G) (Hq1 : 1 <= q) (Hq : q <= ph G)
    (VA : Vty q G A k)
    (Hcst : Ptmeq (lctx Pc G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pc B)) kC).

  Lemma lbcst_C Δ ρ ea ca : twf Δ -> sbs ρ Δ (ctxC G) ->
    tty Δ ea (Ele k (tsubst ρ (Ec A))) -> tty Δ ca (Elc k (tsubst ρ (Ec A)) ea) ->
    let erc := erre k (tsubst ρ (Ec A)) in let crc := errc k (tsubst ρ (Ec A)) erc in
    teq Δ (tsubst (scons ca (scons ea ρ)) (C b)) (tsubst (scons crc (scons erc ρ)) (C b))
          (Elc kC (tsubst (scons ca (scons ea ρ)) (Ec (boxinst Pc B))) (tsubst (scons ca (scons ea ρ)) (Ec b))).
  Proof.
    intros HD Hρ Hea Hca erc crc.
    pose proof (Pwfq_lctx q Pc G A k HW VA) as HWl.
    assert (Hph : 1 <= ph (lctx Pc G A k)) by (unfold lctx; cbn [ph]; lia).
    destruct (Hcst 1 Hph (Pwfq_mono _ 1 _ Hq1 HWl)) as (_ & _ & HC). destruct (HC (le_n 1)) as (_ & _ & EQ).
    pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
    assert (HEA : tty Δ (tsubst ρ (Ec A)) (codeTy k))
      by (rewrite <- (codeTy_sub ρ); exact (subst_ty _ _ _ _ _ HD Hρ (eC_code _ _ _ HwC (proj1 VA)))).
    assert (Herc : tty Δ erc (Ele k (tsubst ρ (Ec A)))) by (apply ty_erre; [exact HD | exact HEA]).
    assert (Hs : sbs (scons crc (scons erc (scons ca (scons ea ρ)))) Δ (ctxC (lctx Pc G A k))).
    { cbn [ctxC lctx]. rewrite !Ec_wk.
      apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | apply sbs_scons; [exact HD | exact Hρ |] |] |] |].
      - rewrite Ele_sub. exact Hea.
      - rewrite Elc_sub. unfold twk. rewrite tsubst_tren. exact Hca.
      - rewrite Ele_sub. unfold twk. rewrite !tsubst_tren. exact Herc.
      - rewrite Elc_sub. unfold twk. rewrite !tsubst_tren. apply ty_errc; [exact HD | exact HEA | exact Herc]. }
    pose proof (subst_eq _ _ _ _ _ _ HD Hs EQ) as R.
    unfold Syntax.wk in R. rewrite !C_ren, !Ec_ren, Elc_sub in R.
    assert (X1 : forall Z, tsubst (scons crc (scons erc (scons ca (scons ea ρ)))) (tren (r2 S) Z) = tsubst (scons ca (scons ea ρ)) Z)
      by (intros Z; rewrite tsubst_tren; apply tsubst_ext; intros m; rewrite r2_S; reflexivity).
    assert (X2 : tsubst (scons crc (scons erc (scons ca (scons ea ρ)))) (tren (r2 (Syntax.upr S)) (C b))
                 = tsubst (scons crc (scons erc ρ)) (C b)).
    { rewrite tsubst_tren. apply tsubst_ext. intros m. rewrite r2_upr.
      destruct m as [|[|m]]; cbn [TSyntax.upr]; [reflexivity | reflexivity | rewrite r2_S; reflexivity]. }
    rewrite X1, X2, X1, X1 in R. exact R.
  Qed.
End LbCstC.

Lemma tinst2_Ec_E X a c : tinst2 (tren ece X) a c = tsubst (scons a (fun n => tV (ece n))) X.
Proof. unfold tinst2. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |]. rewrite ece_S. reflexivity. Qed.

Lemma Ec_letbox P k kC A B a b :
  Ec (tletbox P k kC A B a b) = tsubst (scons (erre k (tren ece (E A))) (fun n => tV (ece n))) (E b).
Proof.
  unfold Ec at 1. cbn [E]. rewrite tren_tsubst. apply tsubst_ext. intros [|n]; cbn; [| reflexivity].
  rewrite erre_ren. reflexivity.
Qed.


(** The code of the body's type at the box's components is the code of the result. *)
Lemma lbC_code G A B a k kC q : 1 <= q -> Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
  tty (ctxC G) (C a) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec a)) ->
  Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  teq (ctxC G) (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))) (Ec (inst1 B a)) (codeTy kC).
Proof.
  intros Hq1 HW [EA CA] Ea Ca [EB _].
  pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  rewrite Ec_closed_e in Ca. unfold Elc in Ca at 1.
  assert (Ca' : tty (ctxC G) (C a) (SigEC k (Ec A))) by (eapply T_conv; [exact Ca | apply eq_fst_closedE; auto]).
  assert (Hf : tty (ctxC G) (tFst (C a)) (Ele k (Ec A))) by (eapply T_fst'; [exact Ca' | reflexivity]).
  assert (Hs : tty (ctxC G) (tSnd (C a)) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (C a)))) by (eapply T_snd'; [exact Ca' | reflexivity]).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW (conj EA CA))) as (_ & HwCB & _). specialize (HwCB Hq1).
  cbn [ctxC kpred] in HwCB.
  assert (EcB : tty (ctxC (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Ec B) (codeTy kC)).
  { apply (eC_code (evar (tclosed Pe k A) (kG (lvl k)) :: G)); [exact HwCB | exact EB]. }
  cbn [ctxC] in EcB. rewrite Ec_closed_e in EcB, HwCB.
  set (σ := scons (tPair (tFst (C a)) (tSnd (C a))) (scons tTt tV)).
  set (σ' := scons (C a) (scons (Ec a) tV)).
  assert (Heca : tty (ctxC G) (Ec a) tUnit).
  { change tUnit with (Ele (kG (lvl k)) (Ec (tclosed Pe k A))). apply eC_ty; auto. }
  assert (HCa'' : tty (ctxC G) (C a) (tinst (Elc (kG (lvl k)) (twk (closedE k (Ec A))) (tV 0)) (Ec a))).
  { rewrite inst_Elc_wk. exact Ca. }
  assert (Hpair : tty (ctxC G) (tPair (tFst (C a)) (tSnd (C a))) (SigEC k (Ec A))).
  { unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | exact Hf | exact Hs].
    apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
  assert (Heta : teq (ctxC G) (tPair (tFst (C a)) (tSnd (C a))) (C a) (SigEC k (Ec A))) by (apply E_sym, E_sig_eta, Ca').
  assert (HE : teq (ctxC G) (tsubst σ (Ec B)) (tsubst σ' (Ec B)) (codeTy kC)).
  { rewrite <- (codeTy_sub σ). eapply func_ty; [exact HwC | | | | exact EcB].
    - apply sbs2; [exact HwC | unfold Ele; apply T_tt, HwC |]. rewrite inst_Elc_wk. unfold Elc.
      eapply T_conv; [exact Hpair | apply E_sym, eq_fst_closedE; auto].
    - apply sbs2; [exact HwC | exact Heca | exact HCa''].
    - apply seqs2; [exact HwC | apply unit_eq; [apply T_tt, HwC | exact Heca] |]. rewrite inst_Elc_wk. unfold Elc.
      eapply E_conv; [exact Heta | apply E_sym, eq_fst_closedE; auto]. }
  assert (Hbx : tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a)) = tsubst σ (Ec B)).
  { rewrite Ec_boxinst_e. unfold tinst2. rewrite tsubst_tsubst. apply tsubst_ext. subst σ. intros [|[|n]]; reflexivity. }
  rewrite Hbx, Ec_inst1. exact HE.
Qed.

(** The erased value of the body at the box's components is that of the
    erased [letbox], by the constancy premise. *)
Lemma lbC_val G A B a b k kC q x y : 1 <= q -> Pwfq q G -> Vty q G A k ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  tty (ctxC G) x (Ele k (Ec A)) ->
  teq (ctxC G) (tinst2 (Ec b) x y) (Ec (tletbox Pe k kC A B a b)) (Ele kC (tinst2 (Ec (boxinst Pe B)) x y)).
Proof.
  intros Hq1 HW VA Hcst Hx. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
  pose proof (lbcst q G A B b k kC Pe HW VA Hcst (ctxC G) (fun n => tV (ece n)) x HwC
                (sbs_tren _ _ _ HwC (rok_ece G))) as L.
  rewrite <- !tren_as_tsubst in L. specialize (L Hx).
  rewrite Ec_letbox. unfold Ec. rewrite !tinst2_Ec_E. exact L.
Qed.

Lemma s_letboxE_C G A B a b k kC q : 1 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pe k A) (kG (lvl k)) -> Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  tty (ctxC G) (C (tletbox Pe k kC A B a b)) (Elc kC (Ec (inst1 B a)) (Ec (tletbox Pe k kC A B a b))).
Proof.
  intros Hq1 Hq HW VA (_ & Ea & Ca & _) VB (_ & _ & Cb & _) Hcst.
  pose proof (lbC_code G A B a k kC q Hq1 HW VA Ea (Ca Hq1) VB) as HE.
  pose proof VA as [EA CA].
  pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  rewrite Ec_closed_e in Ca. unfold Elc in Ca at 1.
  assert (Ca' : tty (ctxC G) (C a) (SigEC k (Ec A))) by (eapply T_conv; [exact Ca | apply eq_fst_closedE; auto]).
  assert (Hf : tty (ctxC G) (tFst (C a)) (Ele k (Ec A))) by (eapply T_fst'; [exact Ca' | reflexivity]).
  assert (Hs : tty (ctxC G) (tSnd (C a)) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (C a)))) by (eapply T_snd'; [exact Ca' | reflexivity]).
  cbn [ctxC] in Cb. cbn [C]. unfold lbC. fold (tinst2 (C b) (tFst (C a)) (tSnd (C a))).
  eapply T_conv; [eapply ty_subst2; [exact HwC | exact Cb | exact Hf | exact Hs] |].
  unfold tinst2 at 1. rewrite Elc_sub.
  fold (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))). fold (tinst2 (Ec b) (tFst (C a)) (tSnd (C a))).
  apply eq_Elc; [exact HwC | exact HE |].
  exact (lbC_val G A B a b k kC q _ _ Hq1 HW VA Hcst Hf).
Qed.

Lemma s3_shift m : s3 (fun n => tvar (S n)) m = tV (S (S (S m))).
Proof.
  destruct (split3 m) as [n [-> | [-> | ->]]]; [rewrite s3_0 | rewrite s3_1 | rewrite s3_2]; cbn.
  - f_equal. lia.
  - unfold Cv. cbn. match goal with |- tV (evc ?x) = _ => replace x with (S n + S n) by lia end. rewrite evc_even. f_equal. lia.
  - unfold Ev. cbn. unfold eve. f_equal. lia.
Qed.

Lemma Cv_boxinst_c B : Cv (boxinst Pc B) =
  tsubst (scons (tSqI (tPair (tV 2) (tPair (tV 1) (tV 0)))) (scons tTt (scons tTt (fun n => tV (S (S (S n))))))) (Cv B).
Proof. unfold boxinst. rewrite Cv_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_shift. Qed.

Lemma Cv_boxinst_e B : Cv (boxinst Pe B) =
  tsubst (scons (tV 0) (scons (tPair (tV 2) (tV 1)) (scons tTt (fun n => tV (S (S (S n))))))) (Cv B).
Proof. unfold boxinst. rewrite Cv_subst. apply tsubst_ext. intros [|[|[|m]]]; try reflexivity. apply s3_shift. Qed.

Lemma tsub_sig3_twk e c v k X : tsubst (sig3 e c v k) (twk (twk (twk X))) = tren (plus k) X.
Proof. unfold twk. rewrite !tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros; reflexivity. Qed.

Lemma tren_plus0 X : tren (plus 0) X = X.
Proof. rewrite tren_as_tsubst. apply tsubst_id_ext. reflexivity. Qed.

Lemma tsub_sig3_twk2 e c v k X : tsubst (sig3 e c v k) (twk (twk X)) = tsubst (scons e (fun n => tV (k + n))) X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma tsub_sig3_twk1 e c v k X : tsubst (sig3 e c v k) (twk X) = tsubst (scons c (scons e (fun n => tV (k + n)))) X.
Proof. unfold twk. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma Cv_closed_e k A : Cv (tclosed Pe k A) = tLam (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0))).
Proof. unfold Cv. cbn [C tren]. rewrite Elv_ren, sh_wk. reflexivity. Qed.

Lemma E_boxinst_e B : E (boxinst Pe B) = tsubst (scons tTt (fun n => tV (S n))) (E B).
Proof. unfold boxinst. rewrite E_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma Ev_letboxE k kC A B a b :
  Ev (tletbox Pe k kC A B a b) = tsubst (scons (erre k (tren eve (E A))) (fun n => tV (eve n))) (E b).
Proof.
  unfold Ev at 1. cbn [E]. rewrite tren_tsubst. apply tsubst_ext. intros [|n]; cbn; [| reflexivity].
  rewrite erre_ren. reflexivity.
Qed.

Lemma s_letboxE_V G A B a b k kC q : 2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pe k A) (kG (lvl k)) -> Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  tty (ctxV G) (V (tletbox Pe k kC A B a b)) (Elv kC (Cv (inst1 B a)) (Ev (tletbox Pe k kC A B a b)) (Cv (tletbox Pe k kC A B a b))).
Proof.
  intros Hq2 Hq HW VA Ta VB Tb Hcst.
  pose proof (s_letboxE_C G A B a b k kC q ltac:(lia) Hq HW VA Ta VB Tb Hcst) as HCl.
  pose proof VA as VA0.
  destruct VA as [EA CA]. destruct Ta as (_ & Ea & Ca & Va). destruct VB as [EB CB]. destruct Tb as (_ & _ & _ & Vb).
  specialize (CA Hq2). specialize (Ca ltac:(lia)). specialize (Va Hq2). specialize (CB Hq2). specialize (Vb Hq2).
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW (conj EA (fun _ => CA))) as (_ & _ & HwV1 & _). specialize (HwV1 Hq2).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW (conj EA (fun _ => CA)))) as (_ & _ & HwVB & _). specialize (HwVB Hq2).
  set (Γ := ctxV G) in *.
  assert (EvA : tty Γ (Ev A) (codeTy k)) by (apply eV_code; auto).
  assert (CvA : tty Γ (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto).
  assert (Cva : tty Γ (Cv a) (SigEC k (Ev A))).
  { eapply T_conv; [apply vC_ty; [exact HwV | exact Ca] |]. rewrite Ev_closed_e. unfold Elc. apply eq_fst_closedE; auto. }
  assert (Eva : tty Γ (Ev a) tUnit).
  { change tUnit with (Ele (kG (lvl k)) (Ev (tclosed Pe k A))). apply eV_ty; auto. }
  assert (HS : tty Γ (SigEC k (Ev A)) (tSort (TU (lvl k)))) by (apply ty_SigEC; auto).
  assert (Hlam : teq Γ (tApp (Cv (tclosed Pe k A)) (Cv a)) (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) (tSort TS)).
  { rewrite Cv_closed_e. replace (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) with (tinst (Elv k (twk (Cv A)) (tFst (tV 0)) (tSnd (tV 0))) (Cv a)) by sn.
    change (tSort TS) with (tinst (tSort TS) (Cv a)). eapply (E_beta _ _ _ _ _ (TU (lvl k))); [exact HS | apply ty_closedCe_body; auto | exact Cva]. }
  assert (Va' : tty Γ (V a) (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a)))).
  { eapply T_conv; [exact Va | exact Hlam]. }
  assert (Hf : tty Γ (tFst (Cv a)) (Ele k (Ev A))) by (eapply T_fst'; [exact Cva | reflexivity]).
  assert (Hs : tty Γ (tSnd (Cv a)) (Elc k (Ev A) (tFst (Cv a)))) by (eapply T_snd'; [exact Cva | apply inst_Elc_wk]).
  (* the substitution of the body *)
  set (σ := sig3 (tFst (Cv a)) (tSnd (Cv a)) (V a) 0).
  assert (Hσ : sbs σ Γ (ctxV (evar A k :: G))).
  { cbn [ctxV]. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; exact Hf | | ].
    - replace (tsubst (scons (tFst (Cv a)) (fun n => tV (0 + n))) (Elc k (twk (Ev A)) (tV 0))) with (Elc k (Ev A) (tFst (Cv a))) by sn. exact Hs.
    - replace (tsubst (scons (tSnd (Cv a)) (scons (tFst (Cv a)) (fun n => tV (0 + n)))) (Elv k (twk (twk (Cv A))) (tV 1) (tV 0)))
        with (Elv k (Cv A) (tFst (Cv a)) (tSnd (Cv a))) by sn. exact Va'. }
  pose proof (subst_ty _ _ _ _ _ HwV Hσ Vb) as Hsub.
  change (V (tletbox Pe k kC A B a b)) with (lbVe (V b) (V a) (Cv a)).
  replace (lbVe (V b) (V a) (Cv a)) with (tsubst σ (V b)) by (unfold lbVe, σ, sig3; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply (T_conv _ _ _ _ TS); [exact Hsub |]. rewrite Elv_sub.
  (* the contracted value *)
  replace (tsubst σ (Cv b)) with (Cv (tletbox Pe k kC A B a b)).
  2: { unfold Cv. cbn [C]. unfold lbC. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; cbn; try reflexivity. }
  (* the erased value, by the constancy premise *)
  assert (HEb : tsubst σ (Ev b) = tsubst (scons (tFst (Cv a)) (fun n => tV (eve n))) (E b)).
  { unfold Ev. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |]. rewrite eve_S. reflexivity. }
  assert (HEB : tsubst (scons (tFst (Cv a)) (fun n => tV (eve n))) (E (boxinst Pe B)) =
                tsubst (sig3 tTt (tPair (tFst (Cv a)) (tSnd (Cv a))) (V a) 0) (Ev B)).
  { rewrite E_boxinst_e, tsubst_tsubst. unfold Ev. rewrite tsubst_tren. apply tsubst_ext.
    intros [|n]; [reflexivity |]. rewrite eve_S. reflexivity. }
  pose proof (lbcst q G A B b k kC Pe HW VA0 Hcst Γ (fun n => tV (eve n)) (tFst (Cv a)) HwV
                (sbs_tren _ _ _ HwV (rok_eve G))) as L.
  rewrite <- !tren_as_tsubst in L. specialize (L Hf).
  rewrite <- HEb, HEB in L. rewrite <- (Ev_letboxE k kC A B a b) in L.
  (* the predicate, by functionality *)
  rewrite Cv_boxinst_e, tsubst_tsubst, Cv_inst1. unfold tinst3.
  set (σl := sig3 tTt (tPair (tFst (Cv a)) (tSnd (Cv a))) (V a) 0) in *.
  set (σr := sig3 (Ev a) (Cv a) (V a) 0).
  replace (tsubst (fun n => tsubst σ (scons (tV 0) (scons (tPair (tV 2) (tV 1)) (scons tTt (fun n => tV (S (S (S n)))))) n)) (Cv B))
    with (tsubst σl (Cv B)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  replace (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Cv B)) with (tsubst σr (Cv B))
    by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  assert (Hcl : tty Γ (Cv (tclosed Pe k A)) (PredTy (kG (lvl k)) (Ev (tclosed Pe k A)))).
  { apply vC_pred; [exact HwV |]. exact (closed_C_ty G Pe k A HwC EA CA). }
  rewrite Ev_closed_e in Hcl.
  assert (Hpair : tty Γ (tPair (tFst (Cv a)) (tSnd (Cv a))) (SigEC k (Ev A))).
  { unfold SigEC. eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | | exact Hf | rewrite inst_Elc_wk; exact Hs].
    apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EvA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
  assert (Heta : teq Γ (tPair (tFst (Cv a)) (tSnd (Cv a))) (Cv a) (SigEC k (Ev A))) by (apply E_sym, E_sig_eta, Cva).
  assert (HF : teq Γ (tFst (closedE k (Ev A))) (SigEC k (Ev A)) (tSort (TU (lvl k)))) by (apply eq_fst_closedE; auto).
  cbn [ctxV] in HwVB. rewrite Ev_closed_e in HwVB.
  assert (Hl : sbs σl Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; apply T_tt, HwV | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply T_conv; [exact Hpair | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity.
      eapply T_conv; [exact Va |]. eapply C_app'; [apply E_refl, Hcl | | reflexivity].
      eapply E_conv; [apply E_sym, Heta | apply E_sym, HF]. }
  assert (Hr : sbs σr Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply sbs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; exact Eva | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply T_conv; [exact Cva | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity. exact Va. }
  assert (Hq' : seqs σl σr Γ (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G))).
  { cbn [ctxV]. rewrite Ev_closed_e. apply seqs3; [exact HwV | apply rok_plus0 | rewrite tren_plus0; unfold Ele; apply unit_eq; [apply T_tt, HwV | exact Eva] | |].
    - unfold Elc. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (closedE k (Ev A))) by reflexivity.
      eapply E_conv; [exact Heta | apply E_sym, HF].
    - unfold Elv. sn. rewrite (tsubst_id_ext (fun n : nat => tV (0 + n)) (Cv (tclosed Pe k A))) by reflexivity.
      apply E_refl. eapply T_conv; [exact Va |]. eapply C_app'; [apply E_refl, Hcl | | reflexivity].
      eapply E_conv; [apply E_sym, Heta | apply E_sym, HF]. }
  assert (CvB : tty (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Cv B) (PredTy kC (Ev B))).
  { apply vC_pred; [cbn [ctxV]; rewrite Ev_closed_e; exact HwVB | exact CB]. }
  assert (EvB : tty (ctxV (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Ev B) (codeTy kC)).
  { apply eV_code; [cbn [ctxV]; rewrite Ev_closed_e; exact HwVB | exact EB]. }
  pose proof (func_ty _ _ _ _ _ _ HwV Hl Hr Hq' CvB) as HFB. pose proof (func_ty _ _ _ _ _ _ HwV Hl Hr Hq' EvB) as HFE.
  rewrite PredTy_sub in HFB. rewrite codeTy_sub in HFE.
  pose proof (vC_ty G (tletbox Pe k kC A B a b) (inst1 B a) kC HwV HCl) as Hc.
  rewrite Ev_inst1 in Hc. unfold tinst3 in Hc.
  replace (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Ev B)) with (tsubst σr (Ev B)) in Hc
    by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  apply (eq_Elv _ _ (tsubst σl (Ev B))); [exact HFB | exact L |].
  apply E_refl. eapply T_conv; [exact Hc |]. apply E_sym. apply eq_Elc; [exact HwV | exact HFE | exact L].
Qed.

Lemma ty_eta1 Γ w A B i s : tty Γ w (tSig A B) -> tty Γ A (tSort (TU i)) -> tty (A :: Γ) B (tSort s) ->
  tty Γ (tPair (tFst w) (tSnd w)) (tSig A B).
Proof. intros Hw HA HB. eapply T_pair; [exact HA | exact HB | eapply T_fst; exact Hw | eapply T_snd; exact Hw]. Qed.

(** The validity triple [Σ (a : |A|) (c : A_c a). A_v a c] and its η-expansion. *)
Definition Sig3 k EA CA := tSig (Ele k EA) (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))).

Lemma ty_Sig3_cod Γ k EA CA : twf Γ -> tty Γ EA (codeTy k) -> tty Γ CA (PredTy k EA) ->
  tty (Ele k EA :: Γ) (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))) (tSort (TU (lvl k))).
Proof.
  intros HG HA HC. pose proof (twf_extE _ _ _ HG HA) as HG1. pose proof (twf_extC _ _ _ HG HA) as HG2.
  eapply ty_lift; [apply (T_sigS _ _ _ (lvl k) (lvl k)); [| | lia] | lia].
  - apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | apply ty_v0E; auto].
  - apply (ty_Elv _ _ (tren (plus 2) EA)); [exact HG2 | | | |].
    + rewrite <- (codeTy_ren (plus 2)). eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HA].
    + rewrite <- PredTy_ren. eapply ty_ren; [exact HG2 | unfold rok; cond0 | exact HC].
    + eapply T_var'; [exact HG2 | cbn; rn].
    + eapply T_var'; [exact HG2 | cbn; rn].
Qed.

Lemma ty_eta3 Γ k EA CA w : twf Γ -> tty Γ EA (codeTy k) -> tty Γ CA (PredTy k EA) -> tty Γ w (Sig3 k EA CA) ->
  tty Γ (tPair (tFst w) (tPair (tFst (tSnd w)) (tSnd (tSnd w)))) (Sig3 k EA CA).
Proof.
  intros HG HA HC Hw. unfold Sig3 in *.
  eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | apply ty_Sig3_cod; auto | eapply T_fst; exact Hw |].
  assert (Hs : tty Γ (tSnd w) (tSig (Elc k EA (tFst w)) (Elv k (twk CA) (twk (tFst w)) (tV 0)))).
  { eapply T_snd'; [exact Hw | sn]. }
  replace (tinst (tSig (Elc k (twk EA) (tV 0)) (Elv k (tren (plus 2) CA) (tV 1) (tV 0))) (tFst w))
    with (tSig (Elc k EA (tFst w)) (Elv k (twk CA) (twk (tFst w)) (tV 0))) by sn.
  assert (Hf : tty Γ (tFst w) (Ele k EA)) by (eapply T_fst'; [exact Hw | reflexivity]).
  assert (HA' : tty Γ (Elc k EA (tFst w)) (tSort (TU (lvl k)))) by (apply ty_Elc; auto).
  assert (HG1 : twf (Elc k EA (tFst w) :: Γ)) by (eapply twf_cons; eauto).
  eapply ty_eta1; [exact Hs | exact HA' |].
  apply (ty_Elv _ _ (twk EA)); [exact HG1 | eapply ty_wkcode; [exact HA | exact HA'] | | |].
  - eapply T_wk'; [exact HC | exact HA' | unfold twk; rewrite PredTy_ren; reflexivity].
  - eapply T_wk'; [exact Hf | exact HA' | unfold twk; rewrite Ele_ren; reflexivity].
  - eapply T_var'; [exact HG1 | cbn; rn].
Qed.

(** ** The erased layer of [letbox] *)

Lemma E_boxinst P B : E (boxinst P B) = tsubst (scons tTt (fun n => tV (S n))) (E B).
Proof. unfold boxinst. rewrite E_subst. apply tsubst_ext. intros [|n]; destruct P; reflexivity. Qed.

Lemma E_inst1_box P B a : E (inst1 (boxinst P B) a) = E (inst1 B (tcbox P a)).
Proof.
  rewrite !E_inst1, E_boxinst. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; destruct P; reflexivity.
Qed.

(** The type of the body at any erased point is the type of the result. *)
Lemma lbE_code G P A B a k kC q e : Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kpred P (lvl k)) (E (tclosed P k A))) ->
  Vty q (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  teq (ctxE G) (tsubst (scons e tV) (E (boxinst P B))) (E (inst1 B a)) (codeTy kC).
Proof.
  intros HW [EA _] Ea [EB _]. pose proof HW as (HwE & _).
  assert (Ea' : tty (ctxE G) (E a) tUnit) by (destruct P; exact Ea).
  assert (EB' : tty (tUnit :: ctxE G) (E B) (codeTy kC)) by (destruct P; exact EB).
  rewrite E_boxinst, tsubst_tsubst, E_inst1. unfold tinst.
  replace (tsubst (fun n => tsubst (scons e tV) (scons tTt (fun n => tV (S n)) n)) (E B)) with (tsubst (scons tTt tV) (E B))
    by (apply tsubst_ext; intros [|n]; reflexivity).
  rewrite <- (codeTy_sub (scons tTt tV) kC).
  eapply func_ty; [exact HwE | apply sbs1; [exact HwE | apply T_tt, HwE] | apply sbs1; [exact HwE | exact Ea'] |
                   apply seqs1; [exact HwE | apply unit_eq; [apply T_tt, HwE | exact Ea']] | exact EB'].
Qed.

Lemma lbE_ty G P A B a k kC q eb e : Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kpred P (lvl k)) (E (tclosed P k A))) ->
  Vty q (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  tty (Ele k (E A) :: ctxE G) eb (Ele kC (E (boxinst P B))) -> tty (ctxE G) e (Ele k (E A)) ->
  tty (ctxE G) (tsubst (scons e tV) eb) (Ele kC (E (inst1 B a))).
Proof.
  intros HW VA Ea VB Hb He. pose proof HW as (HwE & _).
  pose proof (T_subst _ _ _ _ _ _ (ty_Ele _ _ _ HwE (proj1 VA)) Hb He) as R.
  unfold tinst in R. rewrite Ele_sub in R.
  eapply T_conv; [exact R |]. apply eq_Ele; [exact HwE |]. exact (lbE_code G P A B a k kC q e HW VA Ea VB).
Qed.

Lemma s_letbox_E G P A B a b k kC q : Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed P k A) (kpred P (lvl k)) -> Vty q (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst P B) kC ->
  tty (ctxE G) (E (tletbox P k kC A B a b)) (Ele kC (E (inst1 B a))).
Proof.
  intros HW VA (_ & Ea & _) VB (_ & Eb & _). pose proof HW as (HwE & _).
  cbn [E]. apply (lbE_ty G P A B a k kC q); [exact HW | exact VA | exact Ea | exact VB | exact Eb |].
  apply ty_erre; [exact HwE | exact (proj1 VA)].
Qed.

(** ** [letbox] on [●]: the contracted and validity layers

    The contracted layer of [letbox_c] is its body at the error point of
    [A]. Its validity eliminates the truncated witness [⟨a_e, a_c, a_v⟩]
    of the scrutinee and uses the body's validity at the witness, which
    the constancy premise (in its erased and contracted layers) retypes at
    the error point. *)

Lemma Ec_boxinst_c B : Ec (boxinst Pc B) = tsubst (scons tTt (scons tTt (fun n => tV (S (S n))))) (Ec B).
Proof. unfold boxinst. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_shift. Qed.

Lemma Ec_letboxc k kC A B a b : Ec (tletbox Pc k kC A B a b) = tsubst (errsub k (Ec A)) (Ec b).
Proof.
  rewrite Ec_letbox. unfold Ec, errsub. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
  unfold ece. replace (S n + S n) with (S (S (n + n))) by lia. reflexivity.
Qed.

Lemma s_letboxc_C G A B a b k kC q : 1 <= q -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pc k A) kP -> Vty q (evar (tclosed Pc k A) kP :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pc B) kC ->
  tty (ctxE G) (E (tletbox Pc k kC A B a b)) (Ele kC (E (inst1 B a))) ->
  tty (ctxC G) (C (tletbox Pc k kC A B a b)) (Elc kC (Ec (inst1 B a)) (Ec (tletbox Pc k kC A B a b))).
Proof.
  intros Hq1 HW VA (_ & Ea & Ca & _) VB (_ & _ & Cb & _) HLE.
  pose proof VA as [EA CA].
  pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  pose proof (ty_erre _ _ _ HwC EcA) as Herc.
  pose proof (ty_errc _ _ _ _ HwC EcA Herc) as Hcrc.
  cbn [ctxC] in Cb.
  pose proof (ty_subst2 _ _ _ _ _ _ _ HwC Cb Herc ltac:(rewrite inst_Elc_wk; exact Hcrc)) as R.
  replace (C (tletbox Pc k kC A B a b)) with (tinst2 (C b) (erre k (Ec A)) (errc k (Ec A) (erre k (Ec A)))) by reflexivity.
  eapply T_conv; [exact R |].
  unfold tinst2 at 1. rewrite Elc_sub. fold (tinst2 (Ec b) (erre k (Ec A)) (errc k (Ec A) (erre k (Ec A)))).
  replace (tinst2 (Ec b) (erre k (Ec A)) (errc k (Ec A) (erre k (Ec A)))) with (Ec (tletbox Pc k kC A B a b))
    by (rewrite Ec_letboxc; reflexivity).
  (* the code of the body's type at the error point is that of the result *)
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pc k A HW VA)) as (_ & HwCB & _). specialize (HwCB Hq1).
  assert (EcB : tty (tUnit :: tUnit :: ctxC G) (Ec B) (codeTy kC)) by exact (eC_code _ _ _ HwCB (proj1 VB)).
  assert (Eca : tty (ctxC G) (Ec a) tUnit) by exact (eC_ty G a (tclosed Pc k A) kP HwC Ea).
  assert (Ca' : tty (ctxC G) (C a) tUnit) by exact Ca.
  assert (HE : teq (ctxC G) (tinst2 (Ec (boxinst Pc B)) (erre k (Ec A)) (errc k (Ec A) (erre k (Ec A)))) (Ec (inst1 B a)) (codeTy kC)).
  { rewrite Ec_boxinst_c, Ec_inst1. unfold tinst2. rewrite tsubst_tsubst.
    replace (tsubst (fun n => tsubst (scons (errc k (Ec A) (erre k (Ec A))) (scons (erre k (Ec A)) tV))
                                     (scons tTt (scons tTt (fun n => tV (S (S n)))) n)) (Ec B))
      with (tsubst (scons tTt (scons tTt tV)) (Ec B)) by (apply tsubst_ext; intros [|[|n]]; reflexivity).
    rewrite <- (codeTy_sub (scons tTt (scons tTt tV)) kC).
    eapply func_ty; [exact HwC | apply (sbs2 _ tUnit tUnit); [exact HwC | apply T_tt, HwC | apply T_tt, HwC] |
                     apply (sbs2 _ tUnit tUnit); [exact HwC | exact Eca | exact Ca'] |
                     apply (seqs2 _ tUnit tUnit); [exact HwC | apply unit_eq; [apply T_tt, HwC | exact Eca] | apply unit_eq; [apply T_tt, HwC | exact Ca']] |
                     exact EcB]. }
  apply eq_Elc; [exact HwC | exact HE |]. apply E_refl.
  eapply T_conv; [apply eC_ty; [exact HwC | exact HLE] | apply eq_Ele; [exact HwC | apply E_sym, HE]].
Qed.

Lemma lb_I3 X : tsubst (fun n => tV (S (eve n))) X = twk (tren eve X).
Proof. unfold twk. rewrite tren_tren, tren_as_tsubst. reflexivity. Qed.

Lemma lb_I7 X : tsubst (fun n => tV (S (evc n))) (Ec X) = twk (Ev X).
Proof.
  unfold Ec, Ev, twk. rewrite tsubst_tren, tren_tren, tren_as_tsubst. apply tsubst_ext. intros n. rewrite evc_ece. reflexivity.
Qed.

Lemma lb_eve_S n : eve (S n) = S (S (S (eve n))). Proof. unfold eve. lia. Qed.
Lemma lb_ece_S n : ece (S n) = S (S (ece n)). Proof. unfold ece. lia. Qed.

Lemma s_letboxc_V G A B a b k kC q : 2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pc k A) kP -> Vty q (evar (tclosed Pc k A) kP :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pc B) kC ->
  Ptmeq (lctx Pc G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pc B)) kC ->
  tty (ctxE G) (E (tletbox Pc k kC A B a b)) (Ele kC (E (inst1 B a))) ->
  tty (ctxC G) (C (tletbox Pc k kC A B a b)) (Elc kC (Ec (inst1 B a)) (Ec (tletbox Pc k kC A B a b))) ->
  tty (ctxV G) (V (tletbox Pc k kC A B a b))
    (Elv kC (Cv (inst1 B a)) (Ev (tletbox Pc k kC A B a b)) (Cv (tletbox Pc k kC A B a b))).
Proof.
  intros Hq2 Hq HW VA Ta VB Tb Hcst HLE HLC.
  assert (Hq1 : 1 <= q) by lia.
  pose proof (Vty_inst1 q G (tclosed Pc k A) B a kP kC HW (Vty_closed q G Pc k A HW VA) VB (proj1 (proj2 Ta))
    (proj1 (proj2 (proj2 Ta)))) as VBa.
  pose proof VA as VA0.
  destruct VA as [EA CA]. destruct Ta as (_ & Ea & Ca & Va). destruct VB as [EB CB]. destruct Tb as (_ & _ & _ & Vb).
  specialize (CA Hq2). specialize (Ca Hq1). specialize (Va Hq2). specialize (CB Hq2). specialize (Vb Hq2).
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC Hq1).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pc k A HW (conj EA (fun _ => CA)))) as (_ & _ & HwVB & _). specialize (HwVB Hq2).
  set (L := tletbox Pc k kC A B a b) in *.
  set (Γ := ctxV G) in *.
  assert (EvA : tty Γ (Ev A) (codeTy k)) by (apply eV_code; auto).
  assert (CvA : tty Γ (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto).
  set (Σ := tSig (Ele k (Ev A)) (tSig (Elc k (twk (Ev A)) (tV 0)) (Elv k (tren (plus 2) (Cv A)) (tV 1) (tV 0)))).
  assert (HΣ : tty Γ Σ (tSort (TU (lvl k)))) by (apply ty_closedSig; auto).
  unfold Elv in Va at 1. rewrite Cv_closed_c in Va. unfold closedCc in Va. fold Σ in Va.
  (* the result type *)
  assert (HEB : tty Γ (Ev (inst1 B a)) (codeTy kC)) by (apply eV_code; [exact HwV | exact (proj1 VBa)]).
  assert (HCB : tty Γ (Cv (inst1 B a)) (PredTy kC (Ev (inst1 B a)))) by (apply vC_pred; [exact HwV | exact (proj2 VBa Hq2)]).
  assert (HEL : tty Γ (Ev L) (Ele kC (Ev (inst1 B a)))) by (apply eV_ty; [exact HwV | exact HLE]).
  assert (HCL : tty Γ (Cv L) (Elc kC (Ev (inst1 B a)) (Ev L))) by (apply vC_ty; [exact HwV | exact HLC]).
  assert (HP : tty Γ (Elv kC (Cv (inst1 B a)) (Ev L) (Cv L)) (tSort TS)) by (apply (ty_Elv _ _ (Ev (inst1 B a))); auto).
  unfold L at 1. rewrite V_letboxc. fold L.
  eapply T_sqE with (A := Σ) (i := lvl k); [exact HΣ | exact HP | | exact Va].
  (* the body, at the witness *)
  assert (GΣ : twf (Σ :: Γ)) by (eapply twf_cons; eauto).
  assert (Hw : tty (Σ :: Γ) (tV 0) (tSig (Ele k (twk (Ev A))) (tSig (Elc k (twk (twk (Ev A))) (tV 0)) (Elv k (tren (plus 3) (Cv A)) (tV 1) (tV 0))))).
  { eapply T_var'; [exact GΣ | cbn; unfold Σ; rn]. }
  assert (He : tty (Σ :: Γ) (tFst (tV 0)) (Ele k (twk (Ev A)))) by (eapply T_fst'; [exact Hw | reflexivity]).
  assert (Hsn : tty (Σ :: Γ) (tSnd (tV 0)) (tSig (Elc k (twk (Ev A)) (tFst (tV 0))) (Elv k (tren (plus 2) (Cv A)) (twk (tFst (tV 0))) (tV 0)))).
  { eapply T_snd'; [exact Hw | sn]. }
  assert (Hc : tty (Σ :: Γ) (tFst (tSnd (tV 0))) (Elc k (twk (Ev A)) (tFst (tV 0)))) by (eapply T_fst'; [exact Hsn | reflexivity]).
  assert (Hv : tty (Σ :: Γ) (tSnd (tSnd (tV 0))) (Elv k (twk (Cv A)) (tFst (tV 0)) (tFst (tSnd (tV 0))))).
  { eapply T_snd'; [exact Hsn | sn]. }
  set (τ := sig3 (tFst (tV 0)) (tFst (tSnd (tV 0))) (tSnd (tSnd (tV 0))) 1).
  assert (Hr1 : rok (plus 1) Γ (Σ :: Γ)) by (unfold rok; cond0).
  assert (Hτ : sbs τ (Σ :: Γ) (ctxV (evar A k :: G))).
  { cbn [ctxV]. apply sbs3; [exact GΣ | exact Hr1 | rewrite Ele_ren; exact He | |].
    - replace (tsubst (scons (tFst (tV 0)) (fun n => tV (1 + n))) (Elc k (twk (Ev A)) (tV 0))) with (Elc k (twk (Ev A)) (tFst (tV 0))) by sn. exact Hc.
    - replace (tsubst (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (1 + n)))) (Elv k (twk (twk (Cv A))) (tV 1) (tV 0)))
        with (Elv k (twk (Cv A)) (tFst (tV 0)) (tFst (tSnd (tV 0)))) by sn. exact Hv. }
  pose proof (subst_ty _ _ _ _ _ GΣ Hτ Vb) as Hsub.
  replace (tsubst lbVsub (V b)) with (tsubst τ (V b)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply (T_conv _ _ _ _ TS); [exact Hsub |].
  rewrite Elv_sub.
  match goal with |- teq _ _ (twk ?T) _ => change (twk T) with (tren S T) end. rewrite Elv_ren.
  change (tren S (Ev L)) with (twk (Ev L)). change (tren S (Cv L)) with (twk (Cv L)).
  (* the predicate, by functionality: the box's validity is irrelevant *)
  rewrite Cv_inst1. unfold tinst3. rewrite Cv_boxinst_c, tsubst_tsubst.
  set (pr := tSqI (tPair (tFst (tV 0)) (tPair (tFst (tSnd (tV 0))) (tSnd (tSnd (tV 0)))))).
  set (σl := sig3 tTt tTt pr 1).
  set (σr := sig3 (twk (Ev a)) (twk (Cv a)) (twk (V a)) 1).
  replace (tsubst (fun n => tsubst τ (scons (tSqI (tPair (tV 2) (tPair (tV 1) (tV 0)))) (scons tTt (scons tTt (fun n => tV (S (S (S n)))))) n)) (Cv B))
    with (tsubst σl (Cv B)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  replace (tren S (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Cv B))) with (tsubst σr (Cv B))
    by (rewrite tren_tsubst; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  assert (HCcl : tty Γ (Cv (tclosed Pc k A)) (tSort TS)) by (exact (vC_pred G (tclosed Pc k A) kP HwV (closed_C_ty G Pc k A HwC EA CA))).
  assert (Hpr : tty (Σ :: Γ) pr (tren (plus 1) (Cv (tclosed Pc k A)))).
  { rewrite Cv_closed_c. unfold closedCc. fold Σ. cbn [tren]. eapply T_sqI with (i := lvl k).
    - replace (tren (plus 1) Σ) with (Sig3 k (twk (Ev A)) (twk (Cv A))) by (unfold Σ, Sig3; rn).
      apply ty_eta3; [exact GΣ | eapply ty_wkcode; [exact EvA | exact HΣ] |
        eapply T_wk'; [exact CvA | exact HΣ | unfold twk; rewrite PredTy_ren; reflexivity] |].
      eapply T_var'; [exact GΣ | cbn; unfold Σ, Sig3; rn].
    - replace (tren (plus 1) Σ) with (twk Σ) by (unfold twk; apply tren_ext; reflexivity).
      eapply T_wk'; [exact HΣ | exact HΣ | reflexivity]. }
  assert (Hwk : forall t T, tty Γ t T -> tty (Σ :: Γ) (twk t) (twk T)) by (intros; eapply T_wk; eauto).
  assert (Eva : tty Γ (Ev a) tUnit) by (change tUnit with (Ele kP (Ev (tclosed Pc k A))); apply eV_ty; auto).
  assert (Cva : tty Γ (Cv a) tUnit) by (change tUnit with (Elc kP (Ev (tclosed Pc k A)) (Ev a)); apply vC_ty; auto).
  assert (HDV : ctxV (evar (tclosed Pc k A) kP :: G) = Elv kP (twk (twk (Cv (tclosed Pc k A)))) (tV 1) (tV 0) ::
                  Elc kP (twk (Ev (tclosed Pc k A))) (tV 0) :: Ele kP (Ev (tclosed Pc k A)) :: Γ) by reflexivity.
  assert (Hl : sbs σl (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply sbs3; [exact GΣ | exact Hr1 | unfold Ele; apply T_tt, GΣ | unfold Elc; apply T_tt, GΣ |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)). exact Hpr. }
  assert (Hr : sbs σr (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply sbs3; [exact GΣ | exact Hr1 | unfold Ele; apply (Hwk _ _ Eva) | unfold Elc; apply (Hwk _ _ Cva) |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)).
    change (tty (Σ :: Γ) (twk (V a)) (twk (Cv (tclosed Pc k A)))).
    apply Hwk. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (Hq' : seqs σl σr (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply seqs3; [exact GΣ | exact Hr1 | unfold Ele; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Eva)] |
      unfold Elc; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Cva)] |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)). apply E_irr; [| exact Hpr |].
    - eapply ty_ren'; [exact GΣ | exact Hr1 | exact HCcl | reflexivity].
    - change (tty (Σ :: Γ) (twk (V a)) (twk (Cv (tclosed Pc k A)))).
      apply Hwk. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (CvB : tty (ctxV (evar (tclosed Pc k A) kP :: G)) (Cv B) (PredTy kC (Ev B))) by (apply vC_pred; [exact HwVB | exact CB]).
  pose proof (func_ty _ _ _ _ _ _ GΣ Hl Hr Hq' CvB) as HFB. rewrite PredTy_sub in HFB.
  (* the erased value, by the constancy premise *)
  set (ρE := fun n => tV (S (eve n))). set (ρC := fun n => tV (S (evc n))).
  assert (HρE : sbs ρE (Σ :: Γ) (ctxE G))
    by (apply (sbs_tren (fun n => S (eve n))); [exact GΣ | exact (rok_comp _ _ _ _ _ (rok_eve G) (rok_wk _ _))]).
  assert (HρC : sbs ρC (Σ :: Γ) (ctxC G))
    by (apply (sbs_tren (fun n => S (evc n))); [exact GΣ | exact (rok_comp _ _ _ _ _ (rok_evc G) (rok_wk _ _))]).
  assert (He0 : tty (Σ :: Γ) (tFst (tV 0)) (Ele k (tsubst ρE (E A)))) by (unfold ρE; rewrite lb_I3; exact He).
  pose proof (lbcst q G A B b k kC Pc HW VA0 Hcst (Σ :: Γ) ρE (tFst (tV 0)) GΣ HρE He0) as LE.
  assert (E1 : tsubst τ (Ev b) = tsubst (scons (tFst (tV 0)) ρE) (E b)).
  { unfold Ev. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |]. rewrite lb_eve_S. reflexivity. }
  assert (E2 : twk (Ev L) = tsubst (scons (erre k (tsubst ρE (E A))) ρE) (E b)).
  { unfold L, Ev at 1. cbn [E]. unfold twk. rewrite tren_tsubst, tren_tsubst. apply tsubst_ext. intros [|n]; cbn [scons].
    - rewrite !erre_ren. unfold ρE. rewrite <- tren_as_tsubst, tren_tren. reflexivity.
    - reflexivity. }
  assert (E3 : tsubst (scons (tFst (tV 0)) ρE) (E (boxinst Pc B)) = tsubst σl (Ev B)).
  { rewrite E_boxinst, tsubst_tsubst. unfold Ev. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
    rewrite lb_eve_S. reflexivity. }
  rewrite <- E1, <- E2, E3 in LE.
  (* the contracted value, by the constancy premise *)
  assert (Hc' : tty (Σ :: Γ) (tFst (tSnd (tV 0))) (Elc k (tsubst ρC (Ec A)) (tFst (tV 0)))) by (unfold ρC; rewrite lb_I7; exact Hc).
  assert (He' : tty (Σ :: Γ) (tFst (tV 0)) (Ele k (tsubst ρC (Ec A)))) by (unfold ρC; rewrite lb_I7; exact He).
  pose proof (lbcst_C q G A B b k kC HW Hq1 Hq VA0 Hcst (Σ :: Γ) ρC (tFst (tV 0)) (tFst (tSnd (tV 0))) GΣ HρC He' Hc') as LC.
  cbv zeta in LC.
  assert (C1 : tsubst τ (Cv b) = tsubst (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) ρC)) (C b)).
  { unfold Cv. rewrite tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. }
  assert (C2 : twk (Cv L) = tsubst (scons (errc k (tsubst ρC (Ec A)) (erre k (tsubst ρC (Ec A))))
                                     (scons (erre k (tsubst ρC (Ec A))) ρC)) (C b)).
  { unfold L, Cv at 1. cbn [C]. unfold twk. rewrite tren_tsubst, tren_tsubst. apply tsubst_ext. intros [|[|n]]; cbn [scons errsub].
    - rewrite !errc_ren, !erre_ren. unfold ρC. rewrite <- tren_as_tsubst, tren_tren. reflexivity.
    - rewrite !erre_ren. unfold ρC. rewrite <- tren_as_tsubst, tren_tren. reflexivity.
    - reflexivity. }
  assert (C3 : tsubst (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) ρC)) (Ec (boxinst Pc B)) = tsubst σl (Ev B)).
  { rewrite Ec_boxinst_c, tsubst_tsubst. unfold Ec, Ev. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
    rewrite lb_ece_S, lb_eve_S. unfold σl, ρC, sig3. cbn [scons tsubst Nat.add]. rewrite evc_ece. reflexivity. }
  assert (C4 : tsubst (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) ρC)) (Ec b) = tsubst τ (Ev b)).
  { unfold Ec, Ev. rewrite !tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |].
    rewrite lb_ece_S, lb_eve_S. unfold τ, ρC, sig3. cbn [scons tsubst Nat.add]. rewrite evc_ece. reflexivity. }
  rewrite <- C1, <- C2, C3, C4 in LC.
  apply (eq_Elv _ _ (tsubst σl (Ev B))); [exact HFB | exact LE | exact LC].
Qed.

Lemma s_letboxc G A B a b k kC : Pisty G A k -> Ptyp G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
  Pisty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pc B) kC ->
  Ptmeq (lctx Pc G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pc B)) kC ->
  Ptyp G (tletbox Pc k kC A B a b) (inst1 B a) kC.
Proof.
  intros HA Ha HB Hb Hcst q Hq HW.
  pose proof (HA q Hq HW) as VA. pose proof (Ha q Hq HW) as Ta.
  pose proof (HB q Hq (Pwfq_ext _ _ _ _ HW (Vty_closed _ _ Pc k A HW VA))) as VB.
  pose proof (Hb q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tb.
  pose proof (s_letbox_E G Pc A B a b k kC q HW VA Ta VB Tb) as HLE.
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact (proj1 (proj2 Ta)) | exact (proj1 (proj2 (proj2 Ta)))].
  - exact HLE.
  - intros Hq1. exact (s_letboxc_C G A B a b k kC q Hq1 HW VA Ta VB Tb HLE).
  - intros Hq2. exact (s_letboxc_V G A B a b k kC q Hq2 Hq HW VA Ta VB Tb Hcst HLE
                         (s_letboxc_C G A B a b k kC q ltac:(lia) HW VA Ta VB Tb HLE)).
Qed.

Lemma s_letboxE G A B a b k kC : Pisty G A k -> Ptyp G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  Pisty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  Ptyp G (tletbox Pe k kC A B a b) (inst1 B a) kC.
Proof.
  intros HA Ha HB Hb Hcst q Hq HW.
  pose proof (HA q Hq HW) as VA. pose proof (Ha q Hq HW) as Ta.
  pose proof (HB q Hq (Pwfq_ext _ _ _ _ HW (Vty_closed _ _ Pe k A HW VA))) as VB.
  pose proof (Hb q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tb.
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact (proj1 (proj2 Ta)) | exact (proj1 (proj2 (proj2 Ta)))].
  - exact (s_letbox_E G Pe A B a b k kC q HW VA Ta VB Tb).
  - intros Hq1. exact (s_letboxE_C G A B a b k kC q Hq1 Hq HW VA Ta VB Tb Hcst).
  - intros Hq2. exact (s_letboxE_V G A B a b k kC q Hq2 Hq HW VA Ta VB Tb Hcst).
Qed.

Lemma s_letbox G P A B a b k kC : Pisty G A k -> Ptyp G a (tclosed P k A) (kpred P (lvl k)) ->
  Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst P B) kC ->
  Ptmeq (lctx P G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst P B)) kC ->
  Ptyp G (tletbox P k kC A B a b) (inst1 B a) kC.
Proof. destruct P; [exact (s_letboxc G A B a b k kC) | exact (s_letboxE G A B a b k kC)]. Qed.

(** ** The β-rules *)

Lemma Ec_inst1_box P B a : Ec (inst1 (boxinst P B) a) = Ec (inst1 B (tcbox P a)).
Proof. unfold Ec. rewrite E_inst1_box. reflexivity. Qed.

Lemma s_closed_betac G A B a b k kC : Ptyp G a A k -> Pisty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pc B) kC ->
  Ptmeq (lctx Pc G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pc B)) kC ->
  Ptmeq G (tletbox Pc k kC A B (tcbox Pc a) b) (inst1 b a) (inst1 B (tcbox Pc a)) kC.
Proof.
  intros Ha HB Hb Hcst q Hq HW.
  assert (HA : Pisty G A k) by (intros q' Hq' HW'; exact (proj1 (Ha q' Hq' HW'))).
  pose proof (s_letboxc G A B (tcbox Pc a) b k kC HA (s_cbox G Pc a A k Ha) HB Hb Hcst q Hq HW) as (VT & El & Cl & _).
  pose proof (Ha q Hq HW) as (VA & Ea & Ca & _). pose proof VA as [EA CA].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Hb q Hq HW1) as (_ & Eb & Cb & _).
  pose proof HW as (HwE & HwC & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele kC (E (inst1 B (tcbox Pc a))))).
  { pose proof (ty_inst1_E G A k b (boxinst Pc B) kC a HwE EA Eb Ea) as H. rewrite E_inst1_box in H. exact H. }
  (* the erased layers, by the constancy premise *)
  assert (EE : teq (ctxE G) (E (tletbox Pc k kC A B (tcbox Pc a) b)) (E (inst1 b a)) (Ele kC (E (inst1 B (tcbox Pc a))))).
  { pose proof (lbcst q G A B b k kC Pc HW VA Hcst (ctxE G) tV (E a) HwE (sbs_idL _ HwE)) as L.
    rewrite tsubst_id in L. specialize (L Ea).
    rewrite <- (E_inst1_box Pc B a), !E_inst1. unfold tinst. cbn [E]. apply E_sym. exact L. }
  split; [exact VT | split; [split; [exact El | split; [exact Er | exact EE]] |]].
  intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (Cl Hq1).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc kC (Ec (inst1 B (tcbox Pc a))) (Ec (inst1 b a)))).
  { rewrite <- Ec_inst1_box. eapply ty_inst1_C; eauto. }
  split; [exact Cl | split; [exact Cr |]].
  (* the contracted layers, by the constancy premise *)
  assert (Eca' : tty (ctxC G) (Ec a) (Ele k (tsubst tV (Ec A)))) by (rewrite tsubst_id; exact Eca).
  assert (Ca' : tty (ctxC G) (C a) (Elc k (tsubst tV (Ec A)) (Ec a))) by (rewrite tsubst_id; exact Ca).
  pose proof (lbcst_C q G A B b k kC HW Hq1 Hq VA Hcst (ctxC G) tV (Ec a) (C a) HwC (sbs_idL _ HwC) Eca' Ca') as L.
  cbv zeta in L. rewrite !tsubst_id in L.
  assert (EcT : tty (ctxC G) (Ec (inst1 B (tcbox Pc a))) (codeTy kC)) by (apply eC_code; [exact HwC | exact (proj1 VT)]).
  assert (Q : teq (ctxC G) (Elc kC (Ec (inst1 B (tcbox Pc a))) (Ec (inst1 b a)))
                (Elc kC (Ec (inst1 B (tcbox Pc a))) (Ec (tletbox Pc k kC A B (tcbox Pc a) b))) (tSort (TU (lvl kC)))).
  { apply eq_Elc; [exact HwC | apply E_refl, EcT | apply E_sym, eC_eq; [exact HwC | exact EE]]. }
  replace (tsubst (scons (C a) (scons (Ec a) tV)) (C b)) with (C (inst1 b a)) in L by (rewrite C_inst1; reflexivity).
  replace (tsubst (scons (C a) (scons (Ec a) tV)) (Ec b)) with (Ec (inst1 b a)) in L by (rewrite Ec_inst1; reflexivity).
  replace (tsubst (scons (C a) (scons (Ec a) tV)) (Ec (boxinst Pc B))) with (Ec (inst1 B (tcbox Pc a))) in L
    by (rewrite <- Ec_inst1_box, Ec_inst1; reflexivity).
  replace (tsubst (scons (errc k (Ec A) (erre k (Ec A))) (scons (erre k (Ec A)) tV)) (C b))
    with (C (tletbox Pc k kC A B (tcbox Pc a) b)) in L by reflexivity.
  eapply E_conv; [apply E_sym; exact L | exact Q].
Qed.

Lemma s_closed_betaE G A B a b k kC : Ptyp G a A k -> Pisty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  Ptmeq G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC.
Proof.
  intros Ha HB Hb Hcst q Hq HW.
  assert (HA : Pisty G A k) by (intros q' Hq' HW'; exact (proj1 (Ha q' Hq' HW'))).
  pose proof (s_letboxE G A B (tcbox Pe a) b k kC HA (s_cbox G Pe a A k Ha) HB Hb Hcst q Hq HW) as (VT & El & Cl & _).
  pose proof (Ha q Hq HW) as (VA & Ea & Ca & _). pose proof VA as [EA CA].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Hb q Hq HW1) as (_ & Eb & Cb & _).
  pose proof HW as (HwE & HwC & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele kC (E (inst1 B (tcbox Pe a))))).
  { pose proof (ty_inst1_E G A k b (boxinst Pe B) kC a HwE EA Eb Ea) as H. rewrite E_inst1_box in H. exact H. }
  (* the erased layers, by the constancy premise *)
  assert (EE : teq (ctxE G) (E (tletbox Pe k kC A B (tcbox Pe a) b)) (E (inst1 b a)) (Ele kC (E (inst1 B (tcbox Pe a))))).
  { pose proof (lbcst q G A B b k kC Pe HW VA Hcst (ctxE G) tV (E a) HwE (sbs_idL _ HwE)) as L.
    rewrite tsubst_id in L. specialize (L Ea).
    rewrite <- (E_inst1_box Pe B a), !E_inst1. unfold tinst. cbn [E]. apply E_sym. exact L. }
  split; [exact VT | split; [split; [exact El | split; [exact Er | exact EE]] |]].
  intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (Cl Hq1).
  assert (HwC1 : twf (ctxC (evar A k :: G))) by (destruct HW1 as (_ & H & _); apply H; lia).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc kC (Ec (inst1 B (tcbox Pe a))) (Ec (inst1 b a)))).
  { rewrite <- Ec_inst1_box. eapply ty_inst1_C; eauto. }
  split; [exact Cl | split; [exact Cr |]].
  assert (EcT : tty (ctxC G) (Ec (inst1 B (tcbox Pe a))) (codeTy kC)) by (apply eC_code; [exact HwC | exact (proj1 VT)]).
  assert (Q : teq (ctxC G) (Elc kC (Ec (inst1 B (tcbox Pe a))) (Ec (inst1 b a)))
                (Elc kC (Ec (inst1 B (tcbox Pe a))) (Ec (tletbox Pe k kC A B (tcbox Pe a) b))) (tSort (TU (lvl kC)))).
  { apply eq_Elc; [exact HwC | apply E_refl, EcT | apply E_sym, eC_eq; [exact HwC | exact EE]]. }
  cbn [C]. unfold lbC.
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (HY : tty (Ele k (Ec A) :: ctxC G) (Elc k (twk (Ec A)) (tV 0)) (tSort (TU (lvl k)))).
  { apply ty_Elc; [apply twf_extE; auto | eapply ty_wkcode; [exact EcA | apply ty_Ele; auto] | apply ty_v0E; auto]. }
  assert (HCa' : tty (ctxC G) (C a) (tinst (Elc k (twk (Ec A)) (tV 0)) (Ec a))) by (rewrite inst_Elc_wk; exact Ca).
  assert (Hp : tty (ctxC G) (tPair (Ec a) (C a)) (tSig (Ele k (Ec A)) (Elc k (twk (Ec A)) (tV 0)))).
  { eapply T_pair with (i := lvl k) (s := TU (lvl k)); [apply ty_Ele; auto | exact HY | exact Eca | exact HCa']. }
  assert (Hf : tty (ctxC G) (tFst (tPair (Ec a) (C a))) (Ele k (Ec A))) by (eapply T_fst'; [exact Hp | reflexivity]).
  assert (Hs : tty (ctxC G) (tSnd (tPair (Ec a) (C a))) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (tPair (Ec a) (C a)))))
    by (eapply T_snd'; [exact Hp | reflexivity]).
  cbn [ctxC] in Cb.
  pose proof (func_ty _ _ _ _ _ _ HwC (sbs2 _ _ _ _ _ HwC Eca HCa') (sbs2 _ _ _ _ _ HwC Hf Hs)
    (seqs2 _ _ _ _ _ _ _ HwC (E_sym _ _ _ _ (E_fst _ _ _ _ _ _ _ (ty_Ele _ _ _ HwC EcA) HY Eca HCa'))
       (E_sym _ _ _ _ (E_snd _ _ _ _ _ _ _ (ty_Ele _ _ _ HwC EcA) HY Eca HCa'))) Cb) as H.
  rewrite Elc_sub in H.
  replace (tsubst (scons (C a) (scons (Ec a) tV)) (Ec (boxinst Pe B))) with (Ec (inst1 B (tcbox Pe a))) in H.
  2: { rewrite <- Ec_inst1_box, Ec_inst1. reflexivity. }
  replace (tsubst (scons (C a) (scons (Ec a) tV)) (Ec b)) with (Ec (inst1 b a)) in H.
  2: { rewrite Ec_inst1. reflexivity. }
  fold (tinst2 (C b) (Ec a) (C a)) in H. rewrite <- C_inst1 in H.
  eapply E_conv; [apply E_sym; exact H | exact Q].
Qed.

Lemma s_closed_beta G P A B a b k kC : Ptyp G a A k -> Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst P B) kC ->
  Ptmeq (lctx P G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst P B)) kC ->
  Ptmeq G (tletbox P k kC A B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) kC.
Proof. destruct P; [exact (s_closed_betac G A B a b k kC) | exact (s_closed_betaE G A B a b k kC)]. Qed.
