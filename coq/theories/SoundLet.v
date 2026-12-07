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

Definition lctx (G : ctx) (A : tm) (k : kind) : ctx :=
  erestr Pe :: elock Msharp :: evar (Syntax.wk A) k :: evar A k :: G.

Lemma Pwfq_lctx q G A k : Pwfq q G -> Vty q G A k -> Pwfq q (lctx G A k).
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
  Context (q : nat) (G : ctx) (A B b : tm) (k kC : kind) (HW : Pwfq q G) (VA : Vty q G A k)
    (Hcst : Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC).

  Lemma lbcst Δ ρ ea : twf Δ -> sbs ρ Δ (ctxE G) -> tty Δ ea (Ele k (tsubst ρ (E A))) ->
    teq Δ (tsubst (scons ea ρ) (E b)) (tsubst (scons (erre k (tsubst ρ (E A))) ρ) (E b))
          (Ele kC (tsubst (scons ea ρ) (E (boxinst Pe B)))).
  Proof.
    intros HD Hρ Hea.
    pose proof (Pwfq_lctx q G A k HW VA) as HWl.
    destruct (Hcst 0 (Nat.le_0_l _) (Pwfq_mono _ 0 _ (Nat.le_0_l _) HWl)) as (_ & (_ & _ & EQ) & _).
    assert (HEA : tty Δ (tsubst ρ (E A)) (codeTy k)) by (rewrite <- (codeTy_sub ρ); exact (subst_ty _ _ _ _ _ HD Hρ (proj1 VA))).
    set (err := erre k (tsubst ρ (E A))).
    assert (Hs : sbs (scons err (scons ea ρ)) Δ (ctxE (lctx G A k))).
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

Lemma tinst2_Ec_E X a c : tinst2 (tren ece X) a c = tsubst (scons a (fun n => tV (ece n))) X.
Proof. unfold tinst2. rewrite tsubst_tren. apply tsubst_ext. intros [|n]; [reflexivity |]. rewrite ece_S. reflexivity. Qed.

Lemma Ec_letboxE k kC A B a b :
  Ec (tletbox Pe k kC A B a b) = tsubst (scons (erre k (tren ece (E A))) (fun n => tV (ece n))) (E b).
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
  Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  tty (ctxC G) x (Ele k (Ec A)) ->
  teq (ctxC G) (tinst2 (Ec b) x y) (Ec (tletbox Pe k kC A B a b)) (Ele kC (tinst2 (Ec (boxinst Pe B)) x y)).
Proof.
  intros Hq1 HW VA Hcst Hx. pose proof HW as (_ & HwC & _). specialize (HwC Hq1).
  pose proof (lbcst q G A B b k kC HW VA Hcst (ctxC G) (fun n => tV (ece n)) x HwC
                (sbs_tren _ _ _ HwC (rok_ece G))) as L.
  rewrite <- !tren_as_tsubst in L. specialize (L Hx).
  rewrite Ec_letboxE. unfold Ec. rewrite !tinst2_Ec_E. exact L.
Qed.

Lemma s_letboxE_C G A B a b k kC q : 1 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pe k A) (kG (lvl k)) -> Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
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
  Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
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
  pose proof (lbcst q G A B b k kC HW VA0 Hcst Γ (fun n => tV (eve n)) (tFst (Cv a)) HwV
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

Lemma s_letbox_V_c G A B a b k q : 2 <= q -> q <= ph G -> Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pc k A) kP -> Vty q (evar (tclosed Pc k A) kP :: G) B kP ->
  Tbody q (evar A k :: G) b (boxinst Pc B) kP ->
  tty (ctxV G) (V (tletbox Pc k kP A B a b)) (Elv kP (Cv (inst1 B a)) (Ev (tletbox Pc k kP A B a b)) (Cv (tletbox Pc k kP A B a b))).
Proof.
  intros Hq2 Hq HW VA Ta VB Tb.
  pose proof (Vty_inst1 q G (tclosed Pc k A) B a kP kP HW (Vty_closed q G Pc k A HW VA) VB (proj1 (proj2 Ta))
    (proj1 (proj2 (proj2 Ta)))) as VBa.
  destruct VA as [EA CA]. destruct Ta as (_ & Ea & Ca & Va). destruct VB as [EB CB]. destruct Tb as (_ & _ & _ & Vb).
  specialize (CA Hq2). specialize (Ca ltac:(lia)). specialize (Va Hq2). specialize (CB Hq2). specialize (Vb Hq2).
  pose proof HW as (HwE & HwC & HwV & _). specialize (HwV Hq2). specialize (HwC ltac:(lia)).
  pose proof (Pwfq_ext _ _ _ _ HW (conj EA (fun _ => CA))) as (_ & _ & HwV1 & _). specialize (HwV1 Hq2).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pc k A HW (conj EA (fun _ => CA)))) as (_ & _ & HwVB & _). specialize (HwVB Hq2).
  set (Γ := ctxV G) in *.
  assert (EvA : tty Γ (Ev A) (codeTy k)) by (apply eV_code; auto).
  assert (CvA : tty Γ (Cv A) (PredTy k (Ev A))) by (apply vC_pred; auto).
  set (Σ := tSig (Ele k (Ev A)) (tSig (Elc k (twk (Ev A)) (tV 0)) (Elv k (tren (plus 2) (Cv A)) (tV 1) (tV 0)))).
  assert (HΣ : tty Γ Σ (tSort (TU (lvl k)))) by (apply ty_closedSig; auto).
  unfold Elv in Va at 1. rewrite Cv_closed_c in Va. unfold closedCc in Va. fold Σ in Va.
  assert (HP : tty Γ (Cv (inst1 B a)) (tSort TS)) by (exact (vC_pred G (inst1 B a) kP HwV (proj2 VBa Hq2))).
  change (V (tletbox Pc k kP A B a b)) with (lbVc (Cv B) (V a) (Cv a) (Ev a) (V b)). unfold lbVc. unfold Elv at 1.
  rewrite Cv_inst1. unfold tinst3. rewrite Cv_inst1 in HP. unfold tinst3 in HP.
  eapply T_sqE with (A := Σ) (i := lvl k); [exact HΣ | exact HP | | exact Va].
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
  pose proof (subst_ty _ _ _ _ _ GΣ Hτ Vb) as Hsub. unfold Elv in Hsub at 1.
  replace (tsubst (scons (tSnd (tSnd (tV 0))) (scons (tFst (tSnd (tV 0))) (scons (tFst (tV 0)) (fun n => tV (S n))))) (V b))
    with (tsubst τ (V b)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  eapply (T_conv _ _ _ _ TS); [exact Hsub |].
  rewrite Cv_boxinst_c, tsubst_tsubst.
  set (pr := tSqI (tPair (tFst (tV 0)) (tPair (tFst (tSnd (tV 0))) (tSnd (tSnd (tV 0)))))).
  set (σl := sig3 tTt tTt pr 1).
  set (σr := sig3 (twk (Ev a)) (twk (Cv a)) (twk (V a)) 1).
  replace (tsubst (fun n => tsubst τ (scons (tSqI (tPair (tV 2) (tPair (tV 1) (tV 0)))) (scons tTt (scons tTt (fun n => tV (S (S (S n)))))) n)) (Cv B))
    with (tsubst σl (Cv B)) by (apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
  replace (twk (tsubst (scons (V a) (scons (Cv a) (scons (Ev a) tV))) (Cv B))) with (tsubst σr (Cv B))
    by (unfold twk; rewrite tren_tsubst; apply tsubst_ext; intros [|[|[|n]]]; reflexivity).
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
    apply Hwk. unfold Elv in Va. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (Hq' : seqs σl σr (Σ :: Γ) (ctxV (evar (tclosed Pc k A) kP :: G))).
  { rewrite HDV. apply seqs3; [exact GΣ | exact Hr1 | unfold Ele; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Eva)] |
      unfold Elc; apply unit_eq; [apply T_tt, GΣ | apply (Hwk _ _ Cva)] |].
    unfold Elv. sn. rewrite <- !(tren_as_tsubst (fun n => 1 + n)). apply E_irr; [| exact Hpr |].
    - eapply ty_ren'; [exact GΣ | exact Hr1 | exact HCcl | reflexivity].
    - change (tty (Σ :: Γ) (twk (V a)) (twk (Cv (tclosed Pc k A)))).
      apply Hwk. unfold Elv in Va. rewrite Cv_closed_c. unfold closedCc. fold Σ. exact Va. }
  assert (CvB : tty (ctxV (evar (tclosed Pc k A) kP :: G)) (Cv B) (tSort TS)).
  { change (tSort TS) with (PredTy kP (Ev B)). apply vC_pred; [exact HwVB | exact CB]. }
  exact (func_ty _ _ _ _ _ _ GΣ Hl Hr Hq' CvB).
Qed.
(** ** The erased layer of the erased [letbox] *)

Lemma E_boxinst P B : E (boxinst P B) = tsubst (scons tTt (fun n => tV (S n))) (E B).
Proof. unfold boxinst. rewrite E_subst. apply tsubst_ext. intros [|n]; destruct P; reflexivity. Qed.

Lemma E_inst1_box P B a : E (inst1 (boxinst P B) a) = E (inst1 B (tcbox P a)).
Proof.
  rewrite !E_inst1, E_boxinst. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; destruct P; reflexivity.
Qed.

(** The type of the body at any erased point is the type of the result. *)
Lemma lbE_code G A B a k kC q e : Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
  Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  teq (ctxE G) (tsubst (scons e tV) (E (boxinst Pe B))) (E (inst1 B a)) (codeTy kC).
Proof.
  intros HW [EA _] Ea [EB _]. pose proof HW as (HwE & _).
  rewrite E_boxinst_e, tsubst_tsubst, E_inst1. unfold tinst.
  replace (tsubst (fun n => tsubst (scons e tV) (scons tTt (fun n => tV (S n)) n)) (E B)) with (tsubst (scons tTt tV) (E B))
    by (apply tsubst_ext; intros [|n]; reflexivity).
  rewrite <- (codeTy_sub (scons tTt tV) kC). cbn [ctxE] in EB.
  eapply func_ty; [exact HwE | apply sbs1; [exact HwE | unfold Ele; apply T_tt, HwE] | apply sbs1; [exact HwE | exact Ea] |
                   apply seqs1; [exact HwE | apply unit_eq; [apply T_tt, HwE | exact Ea]] | exact EB].
Qed.

Lemma lbE_ty G A B a k kC q eb e : Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
  Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  tty (Ele k (E A) :: ctxE G) eb (Ele kC (E (boxinst Pe B))) -> tty (ctxE G) e (Ele k (E A)) ->
  tty (ctxE G) (tsubst (scons e tV) eb) (Ele kC (E (inst1 B a))).
Proof.
  intros HW VA Ea VB Hb He. pose proof HW as (HwE & _).
  pose proof (T_subst _ _ _ _ _ _ (ty_Ele _ _ _ HwE (proj1 VA)) Hb He) as R.
  unfold tinst in R. rewrite Ele_sub in R.
  eapply T_conv; [exact R |]. apply eq_Ele; [exact HwE |]. exact (lbE_code G A B a k kC q e HW VA Ea VB).
Qed.

Lemma s_letboxE_E G A B a b k kC q : Pwfq q G -> Vty q G A k ->
  Tbody q G a (tclosed Pe k A) (kG (lvl k)) -> Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B kC ->
  Tbody q (evar A k :: G) b (boxinst Pe B) kC ->
  tty (ctxE G) (E (tletbox Pe k kC A B a b)) (Ele kC (E (inst1 B a))).
Proof.
  intros HW VA (_ & Ea & _) VB (_ & Eb & _). pose proof HW as (HwE & _).
  cbn [E]. apply (lbE_ty G A B a k kC q); [exact HW | exact VA | exact Ea | exact VB | exact Eb |].
  apply ty_erre; [exact HwE | exact (proj1 VA)].
Qed.

Lemma s_letbox G A B a b k : Pisty G A k -> Ptyp G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
  Pisty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
  Ptyp (evar A k :: G) b (boxinst Pc B) kP -> Ptyp G (tletbox Pc k kP A B a b) (inst1 B a) kP.
Proof.
  intros HA Ha HB Hb q Hq HW.
  pose proof (HA q Hq HW) as VA. pose proof (Ha q Hq HW) as Ta.
  pose proof (HB q Hq (Pwfq_ext _ _ _ _ HW (Vty_closed _ _ Pc k A HW VA))) as VB.
  pose proof (Hb q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tb.
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact (proj1 (proj2 Ta)) | exact (proj1 (proj2 (proj2 Ta)))].
  - destruct HW as (HwE & _). cbn [E]. unfold Ele; apply T_tt; exact HwE.
  - intros Hq1. destruct HW as (_ & HwC & _). cbn [C]. unfold Elc. apply T_tt, HwC, Hq1.
  - intros Hq2. exact (s_letbox_V_c G A B a b k q Hq2 Hq HW VA Ta VB Tb).
Qed.

Lemma s_letboxE G A B a b k kC : Pisty G A k -> Ptyp G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  Pisty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  Ptyp G (tletbox Pe k kC A B a b) (inst1 B a) kC.
Proof.
  intros HA Ha HB Hb Hcst q Hq HW.
  pose proof (HA q Hq HW) as VA. pose proof (Ha q Hq HW) as Ta.
  pose proof (HB q Hq (Pwfq_ext _ _ _ _ HW (Vty_closed _ _ Pe k A HW VA))) as VB.
  pose proof (Hb q Hq (Pwfq_ext _ _ _ _ HW VA)) as Tb.
  split; [| split; [| split]].
  - eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact (proj1 (proj2 Ta)) | exact (proj1 (proj2 (proj2 Ta)))].
  - exact (s_letboxE_E G A B a b k kC q HW VA Ta VB Tb).
  - intros Hq1. exact (s_letboxE_C G A B a b k kC q Hq1 Hq HW VA Ta VB Tb Hcst).
  - intros Hq2. exact (s_letboxE_V G A B a b k kC q Hq2 Hq HW VA Ta VB Tb Hcst).
Qed.

(** ** The β-rules *)

Lemma Ec_boxinst_c B : Ec (boxinst Pc B) = tsubst (scons tTt (scons tTt (fun n => tV (S (S n))))) (Ec B).
Proof. unfold boxinst. rewrite Ec_subst. apply tsubst_ext. intros [|[|m]]; [reflexivity | reflexivity |]. apply s2_shift. Qed.

Lemma Ec_inst1_box P B a : Ec (inst1 (boxinst P B) a) = Ec (inst1 B (tcbox P a)).
Proof. unfold Ec. rewrite E_inst1_box. reflexivity. Qed.

Lemma s_closed_beta G A B a b k : Ptyp G a A k -> Pisty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
  Ptyp (evar A k :: G) b (boxinst Pc B) kP ->
  Ptmeq G (tletbox Pc k kP A B (tcbox Pc a) b) (inst1 b a) (inst1 B (tcbox Pc a)) kP.
Proof.
  intros Ha HB Hb q Hq HW.
  assert (HA : Pisty G A k) by (intros q' Hq' HW'; exact (proj1 (Ha q' Hq' HW'))).
  pose proof (s_letbox G A B (tcbox Pc a) b k HA (s_cbox G Pc a A k Ha) HB Hb q Hq HW) as (VT & El & Cl & _).
  pose proof (Ha q Hq HW) as (VA & Ea & Ca & _). pose proof VA as [EA CA].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1. pose proof (Hb q Hq HW1) as (_ & Eb & Cb & _).
  pose proof HW as (HwE & HwC & _).
  assert (Er : tty (ctxE G) (E (inst1 b a)) (Ele kP (E (inst1 B (tcbox Pc a))))).
  { pose proof (ty_inst1_E G A k b (boxinst Pc B) kP a HwE EA Eb Ea) as H. exact H. }
  split; [exact VT | split; [split; [exact El | split; [exact Er |]] |]].
  { apply unit_eq; [exact El | exact Er]. }
  intros Hq1. specialize (HwC Hq1). specialize (Ca Hq1). specialize (Cb Hq1). specialize (Cl Hq1).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Cr : tty (ctxC G) (C (inst1 b a)) (Elc kP (Ec (inst1 B (tcbox Pc a))) (Ec (inst1 b a)))).
  { rewrite <- Ec_inst1_box. eapply ty_inst1_C; eauto. }
  split; [exact Cl | split; [exact Cr |]].
  apply unit_eq; [exact Cl | exact Cr].
Qed.

Lemma s_closed_betaE G A B a b k kC : Ptyp G a A k -> Pisty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  Ptyp (evar A k :: G) b (boxinst Pe B) kC ->
  Ptmeq (lctx G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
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
  { pose proof (lbcst q G A B b k kC HW VA Hcst (ctxE G) tV (E a) HwE (sbs_idL _ HwE)) as L.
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
