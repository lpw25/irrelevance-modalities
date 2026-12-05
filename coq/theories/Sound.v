(** * Soundness of the translation of SepTT into MLTT + SProp + unit-η.

    For a context [Γ] of phase [ph Γ], and any [q ≤ ph Γ], the translation
    of a judgement is derivable in the layers that phase [q] provides:
    the erased layer always, the contracted layer when [q ≥ 1], and the
    validity layer when [q = 2]. Quantifying over [q] lets a judgement be
    used in a context of lower phase (weakening by a restriction). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes.


(** ** The statement *)

(** Validity of a type at phase [q]: its code, and in phase 2 its
    validity predicate. *)
Definition Vty (q : nat) (G : ctx) (A : tm) (k : kind) : Prop :=
  tty (ctxE G) (E A) (codeTy k) /\ (2 <= q -> tty (ctxC G) (C A) (PredTy k (Ec A))).

Fixpoint Gok (q : nat) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => Gok q G /\ Vty q G A k
  | ecrisp A k :: G => Gok q G /\ Vty q G A k
  | erestr _ :: G => Gok q G
  | elock _ :: G => Gok q G
  end.

Definition Pwfq (q : nat) (G : ctx) : Prop :=
  twf (ctxE G) /\ (1 <= q -> twf (ctxC G)) /\ (2 <= q -> twf (ctxV G)) /\ Gok q G.

Definition Pwf G := Pwfq (ph G) G.

Definition Pisty G A k : Prop := forall q, q <= ph G -> Pwfq q G -> Vty q G A k.

Definition Tbody q G t A k : Prop :=
  Vty q G A k /\
  tty (ctxE G) (E t) (Ele k (E A)) /\
  (1 <= q -> tty (ctxC G) (C t) (Elc k (Ec A) (Ec t))) /\
  (2 <= q -> tty (ctxV G) (V t) (Elv k (Cv A) (Ev t) (Cv t))).

Definition Ptyp G t A k : Prop := forall q, q <= ph G -> Pwfq q G -> Tbody q G t A k.

Definition Ptyeq G A B k : Prop := forall q, q <= ph G -> Pwfq q G ->
  Vty q G A k /\ Vty q G B k /\ teq (ctxE G) (E A) (E B) (codeTy k) /\
  (2 <= q -> teq (ctxC G) (C A) (C B) (PredTy k (Ec A))).

Definition Ptmeq G a b A k : Prop := forall q, q <= ph G -> Pwfq q G ->
  Vty q G A k /\
  (tty (ctxE G) (E a) (Ele k (E A)) /\ tty (ctxE G) (E b) (Ele k (E A)) /\
   teq (ctxE G) (E a) (E b) (Ele k (E A))) /\
  (1 <= q -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a)) /\ tty (ctxC G) (C b) (Elc k (Ec A) (Ec b)) /\
             teq (ctxC G) (C a) (C b) (Elc k (Ec A) (Ec a))).

(** ** Contexts *)

Lemma twf_inv A G : twf (A :: G) -> twf G /\ exists s, tty G A (tSort s).
Proof. intros H. inversion H; subst. split; eauto. Qed.

Lemma Pwfq_tail q A k G : Pwfq q (evar A k :: G) -> Pwfq q G.
Proof.
  intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
  - exact (proj1 (twf_inv _ _ H1)).
  - intros Hq. exact (proj1 (twf_inv _ _ (proj1 (twf_inv _ _ (H2 Hq))))).
  - intros Hq. exact (proj1 (twf_inv _ _ (proj1 (twf_inv _ _ (proj1 (twf_inv _ _ (H3 Hq))))))).
  - exact (proj1 H4).
Qed.

Lemma Pwfq_restr q P G : Pwfq q (erestr P :: G) <-> Pwfq q G.
Proof. reflexivity. Qed.

Lemma Vty_mono q q' G A k : q' <= q -> Vty q G A k -> Vty q' G A k.
Proof. intros Hle [H1 H2]. split; [exact H1 | intros; apply H2; lia]. Qed.

Lemma Gok_mono q q' G : q' <= q -> Gok q G -> Gok q' G.
Proof.
  intros Hle. induction G as [|[A k|P|A k|m] G IH]; cbn; auto;
  intros [H1 H2]; split; [auto | eapply Vty_mono; eauto | auto | eapply Vty_mono; eauto].
Qed.

Lemma Pwfq_mono q q' G : q' <= q -> Pwfq q G -> Pwfq q' G.
Proof.
  intros Hle (H1 & H2 & H3 & H4). split; [exact H1 | split; [|split]]; [intros; apply H2; lia | intros; apply H3; lia |].
  eapply Gok_mono; eauto.
Qed.

Lemma ph_var A k G : ph (evar A k :: G) = ph G. Proof. reflexivity. Qed.

Lemma codeTy_ren r k : tren r (codeTy k) = codeTy k. Proof. destruct k; reflexivity. Qed.
Lemma codeTy_sub s k : tsubst s (codeTy k) = codeTy k. Proof. destruct k; reflexivity. Qed.

Lemma PredTy_ren r k a : tren r (PredTy k a) = PredTy k (tren r a).
Proof. destruct k; cbn; try reflexivity. unfold cC. rewrite sh_wk. reflexivity. Qed.

Lemma PredTy_sub s k a : tsubst s (PredTy k a) = PredTy k (tsubst s a).
Proof. destruct k; cbn; try reflexivity. unfold cC. rewrite ss_wk. reflexivity. Qed.

(** ** Embedding the lower layers *)

Section Emb.
  Context (G : ctx).

  Lemma eC_code A k : twf (ctxC G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxC G) (Ec A) (codeTy k).
  Proof. intros HG H. rewrite <- (codeTy_ren ece). apply (proj1 (embC G HG)), H. Qed.

  Lemma eC_ty t A k : twf (ctxC G) -> tty (ctxE G) (E t) (Ele k (E A)) -> tty (ctxC G) (Ec t) (Ele k (Ec A)).
  Proof. intros HG H. unfold Ec. rewrite <- Ele_ren. apply (proj1 (embC G HG)), H. Qed.

  Lemma eC_eqcode A B k : twf (ctxC G) -> teq (ctxE G) (E A) (E B) (codeTy k) -> teq (ctxC G) (Ec A) (Ec B) (codeTy k).
  Proof. intros HG H. rewrite <- (codeTy_ren ece). apply (proj2 (embC G HG)), H. Qed.

  Lemma eC_eq t u A k : twf (ctxC G) -> teq (ctxE G) (E t) (E u) (Ele k (E A)) -> teq (ctxC G) (Ec t) (Ec u) (Ele k (Ec A)).
  Proof. intros HG H. unfold Ec. rewrite <- Ele_ren. apply (proj2 (embC G HG)), H. Qed.

  Lemma eV_code A k : twf (ctxV G) -> tty (ctxE G) (E A) (codeTy k) -> tty (ctxV G) (Ev A) (codeTy k).
  Proof. intros HG H. rewrite <- (codeTy_ren eve). apply (proj1 (embVE G HG)), H. Qed.

  Lemma eV_ty t A k : twf (ctxV G) -> tty (ctxE G) (E t) (Ele k (E A)) -> tty (ctxV G) (Ev t) (Ele k (Ev A)).
  Proof. intros HG H. unfold Ev. rewrite <- Ele_ren. apply (proj1 (embVE G HG)), H. Qed.

  Lemma eV_eqcode A B k : twf (ctxV G) -> teq (ctxE G) (E A) (E B) (codeTy k) -> teq (ctxV G) (Ev A) (Ev B) (codeTy k).
  Proof. intros HG H. rewrite <- (codeTy_ren eve). apply (proj2 (embVE G HG)), H. Qed.

  Lemma eV_eq t u A k : twf (ctxV G) -> teq (ctxE G) (E t) (E u) (Ele k (E A)) -> teq (ctxV G) (Ev t) (Ev u) (Ele k (Ev A)).
  Proof. intros HG H. unfold Ev. rewrite <- Ele_ren. apply (proj2 (embVE G HG)), H. Qed.

  Lemma vC_pred A k : twf (ctxV G) -> tty (ctxC G) (C A) (PredTy k (Ec A)) -> tty (ctxV G) (Cv A) (PredTy k (Ev A)).
  Proof. intros HG H. rewrite <- Cv_Ec, <- PredTy_ren. apply (proj1 (embV G HG)), H. Qed.

  Lemma vC_eqpred A B k : twf (ctxV G) -> teq (ctxC G) (C A) (C B) (PredTy k (Ec A)) -> teq (ctxV G) (Cv A) (Cv B) (PredTy k (Ev A)).
  Proof. intros HG H. rewrite <- Cv_Ec, <- PredTy_ren. apply (proj2 (embV G HG)), H. Qed.

  Lemma vC_ty t A k : twf (ctxV G) -> tty (ctxC G) (C t) (Elc k (Ec A) (Ec t)) -> tty (ctxV G) (Cv t) (Elc k (Ev A) (Ev t)).
  Proof. intros HG H. rewrite <- !Cv_Ec, <- Elc_ren. apply (proj1 (embV G HG)), H. Qed.

  Lemma vC_eq t u A k : twf (ctxV G) -> teq (ctxC G) (C t) (C u) (Elc k (Ec A) (Ec t)) -> teq (ctxV G) (Cv t) (Cv u) (Elc k (Ev A) (Ev t)).
  Proof. intros HG H. rewrite <- !Cv_Ec, <- Elc_ren. apply (proj2 (embV G HG)), H. Qed.
End Emb.

(** ** Extending a context *)

Lemma twf_extE Γ k a : twf Γ -> tty Γ a (codeTy k) -> twf (Ele k a :: Γ).
Proof. intros HG Ha. eapply twf_cons; [exact HG | apply ty_Ele; eauto]. Qed.

Lemma ty_v0E Γ k a : twf Γ -> tty Γ a (codeTy k) -> tty (Ele k a :: Γ) (tV 0) (Ele k (twk a)).
Proof. intros HG Ha. eapply T_var'; [apply twf_extE; eauto | cbn; unfold twk; rewrite Ele_ren; reflexivity]. Qed.

Lemma ty_wkcode Γ X s k a : tty Γ a (codeTy k) -> tty Γ X (tSort s) -> tty (X :: Γ) (twk a) (codeTy k).
Proof. intros Ha HX. eapply T_wk'; [exact Ha | exact HX | apply codeTy_ren]. Qed.

Lemma twf_extC Γ k a : twf Γ -> tty Γ a (codeTy k) -> twf (Elc k (twk a) (tV 0) :: Ele k a :: Γ).
Proof.
  intros HG Ha. pose proof (twf_extE _ _ _ HG Ha) as H1.
  eapply twf_cons; [exact H1 | apply ty_Elc; [exact H1 | | apply ty_v0E; auto]].
  eapply ty_wkcode; [exact Ha | apply ty_Ele; eauto].
Qed.

Lemma twf_extV Γ k a p : twf Γ -> tty Γ a (codeTy k) -> tty Γ p (PredTy k a) ->
  twf (Elv k (twk (twk p)) (tV 1) (tV 0) :: Elc k (twk a) (tV 0) :: Ele k a :: Γ).
Proof.
  intros HG Ha Hp. pose proof (twf_extE _ _ _ HG Ha) as H1. pose proof (twf_extC _ _ _ HG Ha) as H2.
  assert (Ha1 : tty (Ele k a :: Γ) (twk a) (codeTy k)) by (eapply ty_wkcode; [exact Ha | apply ty_Ele; eauto]).
  assert (HX : tty (Ele k a :: Γ) (Elc k (twk a) (tV 0)) (tSort (TU (lvl k))))
    by (apply ty_Elc; [exact H1 | exact Ha1 | apply ty_v0E; auto]).
  assert (Ha2 : tty (Elc k (twk a) (tV 0) :: Ele k a :: Γ) (twk (twk a)) (codeTy k)) by (eapply ty_wkcode; eauto).
  eapply twf_cons; [exact H2 | apply ty_Elv with (a := twk (twk a)); [exact H2 | exact Ha2 | | |]].
  - eapply T_wk'; [eapply T_wk'; [exact Hp | apply ty_Ele; eauto | reflexivity] | exact HX |].
    unfold twk. rewrite !PredTy_ren. reflexivity.
  - eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !Ele_ren, !tren_tren; reflexivity].
  - eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !Elc_ren, !tren_tren; reflexivity].
Qed.

Lemma Pwfq_ext q G A k : Pwfq q G -> Vty q G A k -> Pwfq q (evar A k :: G).
Proof.
  intros (H1 & H2 & H3 & H4) [HE HC]. split; [|split; [|split]]; cbn.
  - apply twf_extE; auto.
  - intros Hq. apply twf_extC; [auto | apply eC_code; auto].
  - intros Hq. unfold Ec. apply twf_extV; [auto | apply eV_code; auto | apply vC_pred; auto].
  - split; [exact H4 | split; auto].
Qed.

(** ** Weakening in the target *)

Lemma wk_emb (Γ D : list ttm) r :
  twf Γ -> (forall n B, tnth D n = Some B -> tnth Γ (r n) = Some (tren r B)) ->
  forall t T, tty D t T -> tty Γ (tren r t) (tren r T).
Proof. intros HG Hn. exact (proj1 (emb D Γ r HG Hn)). Qed.

Lemma wk2_ty X Y Γ t T : twf (X :: Y :: Γ) -> tty Γ t T -> tty (X :: Y :: Γ) (twk (twk t)) (twk (twk T)).
Proof.
  intros HG H. unfold twk. rewrite !tren_tren. eapply wk_emb; [exact HG | | exact H].
  intros n B E. cbn. rewrite E. cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma wk3_ty X Y Z Γ t T : twf (X :: Y :: Z :: Γ) -> tty Γ t T ->
  tty (X :: Y :: Z :: Γ) (twk (twk (twk t))) (twk (twk (twk T))).
Proof.
  intros HG H. unfold twk. rewrite !tren_tren. eapply wk_emb; [exact HG | | exact H].
  intros n B E. cbn. rewrite E. cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma V_wk u : V (Syntax.wk u) = twk (twk (twk (V u))).
Proof. unfold Syntax.wk. rewrite V_ren. apply shift3. Qed.

Lemma ty_Ele' Γ k a : twf Γ -> tty Γ a (codeTy k) -> tty Γ (Ele k a) (tSort (TU (lvl k))).
Proof. apply ty_Ele. Qed.

Ltac tw := first [ assumption | match goal with H : _ <= _ -> twf _ |- twf _ => apply H; lia end ].

#[local] Hint Extern 1 (twf _) => tw : core.

Ltac hw := match goal with H : Pwfq _ _ |- _ =>
  let a := fresh "HwE" in let b := fresh "HwC" in let c := fresh "HwV" in let d := fresh "Hok" in
  destruct H as (a & b & c & d) end.

(** Weakening a valid type past a new variable. *)
Lemma Vty_wk q G A k B k' : Pwfq q (evar B k' :: G) -> Vty q G A k -> Vty q (evar B k' :: G) (Syntax.wk A) k.
Proof.
  intros HW [H1 H2]. pose proof (Pwfq_tail _ _ _ _ HW) as HW'. destruct HW as (HwE & HwC & HwV & Hok).
  destruct HW' as (HwE' & HwC' & HwV' & Hok'). destruct Hok as [_ [HB _]]. split.
  - cbn. rewrite E_wk. eapply ty_wkcode; [exact H1 | apply ty_Ele; auto].
  - intros Hq2. rewrite C_wk, Ec_wk.
    replace (PredTy k (twk (twk (Ec A)))) with (twk (twk (PredTy k (Ec A)))) by (unfold twk; rewrite !PredTy_ren; reflexivity).
    apply wk2_ty; [exact (HwC ltac:(lia)) | auto].
Qed.

(** Crisp variables and locks are invisible to the translation. *)
Lemma Pwfq_crisp q A k G : Pwfq q (ecrisp A k :: G) <-> Pwfq q (evar A k :: G).
Proof. reflexivity. Qed.
Lemma Vty_crisp q A k G X kX : Vty q (ecrisp A k :: G) X kX <-> Vty q (evar A k :: G) X kX.
Proof. reflexivity. Qed.
Lemma Pwfq_lock q m G : Pwfq q (elock m :: G) <-> Pwfq q G.
Proof. reflexivity. Qed.
Lemma Vty_lock q m G X kX : Vty q (elock m :: G) X kX <-> Vty q G X kX.
Proof. reflexivity. Qed.

Lemma Vty_wkc q G A k B k' : Pwfq q (ecrisp B k' :: G) -> Vty q G A k -> Vty q (ecrisp B k' :: G) (Syntax.wk A) k.
Proof. exact (Vty_wk q G A k B k'). Qed.
Lemma Pwfq_tailc q A k G : Pwfq q (ecrisp A k :: G) -> Pwfq q G.
Proof. exact (Pwfq_tail q A k G). Qed.

Lemma look_valid_mut q :
  (forall G n A k, lookup G n A k -> Pwfq q G -> Vty q G A k) /\
  (forall G n A k, clookup G n A k -> Pwfq q G -> Vty q G A k).
Proof.
  apply look_mut; intros;
  solve [ auto
        | (apply Vty_wk || apply Vty_wkc); [assumption|];
          first [ match goal with HW : Pwfq _ (_ :: _) |- _ =>
                    let HH := fresh in destruct HW as (_ & _ & _ & [_ HH]); exact HH end
                | match goal with IH : Pwfq _ _ -> _ |- _ =>
                    apply IH; first [eapply Pwfq_tail | eapply Pwfq_tailc]; eassumption end ] ].
Qed.

Lemma look_valid G n A k q : lookup G n A k -> Pwfq q G -> Vty q G A k.
Proof. intros. eapply (proj1 (look_valid_mut q)); eauto. Qed.

(** ** Structural cases *)

Lemma s_wf_nil : Pwf [].
Proof. repeat split; constructor. Qed.

Lemma s_wf_var G A k : Pwf G -> Pisty G A k -> Pwf (evar A k :: G).
Proof. intros HW HA. unfold Pwf. rewrite ph_var. apply Pwfq_ext; auto. Qed.

Lemma s_wf_restr G P : Pwf G -> Pwf (erestr P :: G).
Proof. intros HW. unfold Pwf. apply Pwfq_restr. eapply Pwfq_mono; [apply ph_restr_le | exact HW]. Qed.

(** Validity of a type from the typing of a code. *)
Lemma Vty_code q G A k :
  Pwfq q G -> tty (ctxE G) (E A) (Ele (usort k) (E (Syntax.tsort k))) ->
  (2 <= q -> tty (ctxC G) (C A) (Elc (usort k) (Ec (Syntax.tsort k)) (Ec A))) -> Vty q G A k.
Proof.
  intros HW H1 H2. hw.
  assert (HA : tty (ctxE G) (E A) (codeTy k)) by (eapply T_conv; [exact H1 | apply eq_Ele_sort, HwE]).
  split; [exact HA|]. intros Hq2. specialize (H2 Hq2). unfold Ec in H2 at 1. rewrite E_sort_ren in H2.
  eapply T_conv; [exact H2 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
Qed.

Lemma s_decode G A k : Ptyp G A (Syntax.tsort k) (usort k) -> Pisty G A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & H1 & H2 & _). apply Vty_code; auto. intros; apply H2; lia.
Qed.

Lemma s_decode_erased G A k : haspred G Pc -> Ptyp (erestr Pe :: G) A (Syntax.tsort k) (usort k) -> Pisty G A k.
Proof.
  intros Hp IH q Hq HW. pose proof (ph_bound _ _ Hp). cbn in H.
  destruct (IH 0 ltac:(cbn; lia) (Pwfq_mono q 0 _ (Nat.le_0_l q) HW)) as (_ & H1 & _ & _).
  apply Vty_code; auto; intros; lia.
Qed.

Lemma s_var G n A k : lookup G n A k -> Ptyp G (tvar n) A k.
Proof.
  intros Hl q Hq HW. split; [eapply look_valid; eauto|]. hw. split; [|split].
  - eapply T_var'; [auto | apply lookE; auto].
  - intros Hq1. change (Ec (tvar n)) with (tV (ece n)). unfold ece. eapply T_var'; [auto | apply lookC_c; auto].
  - intros Hq2. change (Ev (tvar n)) with (tV (eve n)). change (Cv (tvar n)) with (tV (evc (n + n))).
    rewrite evc_even. unfold eve. eapply T_var'; [auto | apply lookV_v; auto].
Qed.

Lemma s_conv G a A B k : Ptyp G a A k -> Ptyeq G A B k -> Ptyp G a B k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & H1 & H2 & H3).
  destruct (IH2 q Hq HW) as (_ & HB & HAB & H4). hw. split; [exact HB | split; [|split]].
  - eapply T_conv; [exact H1 | apply eq_Ele; auto].
  - intros Hq1. eapply T_conv; [exact (H2 Hq1) | eapply eq_Elc; [auto | apply eC_eqcode; auto |]].
    apply E_refl, eC_ty; auto.
  - intros Hq2. eapply T_conv; [exact (H3 Hq2) | eapply eq_Elv; [apply vC_eqpred; auto | |]].
    + apply E_refl, eV_ty; auto.
    + apply E_refl, vC_ty; [auto | apply H2; lia].
Qed.

Lemma s_wk G t A k B k' : Ptyp G t A k -> Pisty G B k' -> Ptyp (evar B k' :: G) (Syntax.wk t) (Syntax.wk A) k.
Proof.
  intros IH1 IH2 q Hq HW. rewrite ph_var in Hq. pose proof (Pwfq_tail _ _ _ _ HW) as HW'.
  destruct (IH1 q Hq HW') as (HA & H1 & H2 & H3). destruct (IH2 q Hq HW') as (HB1 & HB2).
  split; [apply Vty_wk; auto|].
  destruct HW as (HwE & HwC & HwV & _). destruct HW' as (HwE' & HwC' & HwV' & _). split; [|split].
  - cbn. rewrite !E_wk. unfold twk at 2. rewrite <- Ele_ren. eapply T_wk'; [exact H1 | apply ty_Ele; auto | reflexivity].
  - intros Hq1. rewrite C_wk, !Ec_wk.
    replace (Elc k (twk (twk (Ec A))) (twk (twk (Ec t)))) with (twk (twk (Elc k (Ec A) (Ec t))))
      by (unfold twk; rewrite !Elc_ren; reflexivity).
    apply wk2_ty; [exact (HwC Hq1) | apply H2; lia].
  - intros Hq2. rewrite V_wk, !Ev_wk, !Cv_wk.
    replace (Elv k (twk (twk (twk (Cv A)))) (twk (twk (twk (Ev t)))) (twk (twk (twk (Cv t)))))
      with (twk (twk (twk (Elv k (Cv A) (Ev t) (Cv t))))) by (unfold twk; rewrite !Elv_ren; reflexivity).
    apply wk3_ty; [exact (HwV Hq2) | apply H3; lia].
Qed.

Lemma s_wkr G P t A k : Ptyp G t A k -> Ptyp (erestr P :: G) t A k.
Proof. intros IH q Hq HW. apply IH; [pose proof (ph_restr_le P G); lia | exact HW]. Qed.

Lemma s_discharge G P t A k : haspred G P -> Ptyp (erestr P :: G) t A k -> Ptyp G t A k.
Proof. intros Hp IH q Hq HW. apply IH; [rewrite ph_haspred; auto | exact HW]. Qed.

Lemma wk2_eq X Y Γ t u T : twf (X :: Y :: Γ) -> teq Γ t u T -> teq (X :: Y :: Γ) (twk (twk t)) (twk (twk u)) (twk (twk T)).
Proof.
  intros HG H. unfold twk. rewrite !tren_tren. refine (proj2 (emb Γ _ _ HG _) _ _ _ H).
  intros n B E. cbn. rewrite E. cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma s_isty_wkr G P A k : Pisty G A k -> Pisty (erestr P :: G) A k.
Proof. intros IH q Hq HW. apply IH; [pose proof (ph_restr_le P G); lia | exact HW]. Qed.

(** *** Type equality *)

Lemma s_tyeq_decode G A B k : Ptmeq G A B (Syntax.tsort k) (usort k) -> Ptyeq G A B k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & (H1 & H2 & H3) & H4).
  split; [apply Vty_code; auto; intros; apply H4; lia|].
  split; [apply Vty_code; auto; intros; apply H4; lia|]. hw.
  assert (HS : teq (ctxE G) (Ele (usort k) (E (Syntax.tsort k))) (codeTy k) (tSort (TU (lvl (usort k)))))
    by (apply eq_Ele_sort; auto).
  split; [eapply E_conv; eauto |].
  intros Hq2. destruct (H4 ltac:(lia)) as (H5 & H6 & H7). unfold Ec in H7 at 1. rewrite E_sort_ren in H7.
  eapply E_conv; [exact H7 | apply eq_Elc_sort; [auto | apply eC_code; auto]].
  eapply T_conv; eauto.
Qed.

Lemma s_tyeq_decode_erased G A B k : haspred G Pc -> Ptmeq (erestr Pe :: G) A B (Syntax.tsort k) (usort k) -> Ptyeq G A B k.
Proof.
  intros Hp IH q Hq HW. pose proof (ph_bound _ _ Hp). cbn in H.
  destruct (IH 0 ltac:(cbn; lia) (Pwfq_mono q 0 _ (Nat.le_0_l q) HW)) as (_ & (H1 & H2 & H3) & _).
  split; [apply Vty_code; auto; intros; lia|]. split; [apply Vty_code; auto; intros; lia|]. hw.
  split; [eapply E_conv; [exact H3 | apply eq_Ele_sort; auto] | intros; lia].
Qed.

Lemma s_tyeq_refl G A k : Pisty G A k -> Ptyeq G A A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (H1 & H2).
  split; [split; auto | split; [split; auto | split; [apply E_refl; auto | intros; apply E_refl; auto]]].
Qed.

Lemma s_tyeq_sym G A B k : Ptyeq G A B k -> Ptyeq G B A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as ((HA1 & HA2) & (HB1 & HB2) & H3 & H4). hw.
  split; [split; auto | split; [split; auto | split; [apply E_sym; auto |]]].
  intros Hq2. eapply E_conv; [apply E_sym, H4; lia | apply eq_PredTy; [auto | apply eC_code; auto | apply eC_eqcode; auto]].
Qed.

Lemma s_tyeq_trans G A B C' k : Ptyeq G A B k -> Ptyeq G B C' k -> Ptyeq G A C' k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (HA & (HB1 & HB2) & H3 & H4).
  destruct (IH2 q Hq HW) as (_ & HC & H3' & H4'). hw.
  split; [auto | split; [auto | split; [eapply E_trans; eauto |]]].
  intros Hq2. eapply E_trans; [apply H4; lia |].
  eapply E_conv; [apply H4'; lia | apply E_sym, eq_PredTy; [auto | apply eC_code; auto; apply HA | apply eC_eqcode; auto]].
Qed.

Lemma s_tyeq_wkr G P A B k : Ptyeq G A B k -> Ptyeq (erestr P :: G) A B k.
Proof. intros IH q Hq HW. apply IH; [pose proof (ph_restr_le P G); lia | exact HW]. Qed.

Lemma s_tyeq_discharge G P A B k : haspred G P -> Ptyeq (erestr P :: G) A B k -> Ptyeq G A B k.
Proof. intros Hp IH q Hq HW. apply IH; [rewrite ph_haspred; auto | exact HW]. Qed.

(** *** Term equality: structural rules *)

(** Conversion of the contracted type along an erased equality. *)
Lemma convC G q A t u k : Pwfq q G -> 1 <= q -> Vty q G A k ->
  teq (ctxE G) (E t) (E u) (Ele k (E A)) -> tty (ctxE G) (E t) (Ele k (E A)) ->
  teq (ctxC G) (Elc k (Ec A) (Ec t)) (Elc k (Ec A) (Ec u)) (tSort (TU (lvl k))).
Proof.
  intros HW Hq [HA _] H Ht. hw. eapply eq_Elc; [auto | apply E_refl, eC_code; auto | apply eC_eq; auto].
Qed.

Lemma s_eq_refl G a A k : Ptyp G a A k -> Ptmeq G a a A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (HA & H1 & H2 & _).
  split; [auto | split; [split; [|split]; auto; apply E_refl; auto |]].
  intros Hq1. specialize (H2 Hq1). split; [|split]; auto. apply E_refl; auto.
Qed.

Lemma s_eq_sym G a b A k : Ptmeq G a b A k -> Ptmeq G b a A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (HA & (H1 & H2 & H3) & H4).
  split; [auto | split; [split; [|split]; auto; apply E_sym; auto |]].
  intros Hq1. destruct (H4 Hq1) as (H5 & H6 & H7). split; [|split]; auto.
  eapply E_conv; [apply E_sym, H7 | eapply convC; eauto].
Qed.

Lemma s_eq_trans G a b c A k : Ptmeq G a b A k -> Ptmeq G b c A k -> Ptmeq G a c A k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (HA & (H1 & H2 & H3) & H4).
  destruct (IH2 q Hq HW) as (_ & (H1' & H2' & H3') & H4').
  split; [auto | split; [split; [|split]; auto; eapply E_trans; eauto |]].
  intros Hq1. destruct (H4 Hq1) as (H5 & H6 & H7). destruct (H4' Hq1) as (H5' & H6' & H7').
  split; [|split]; auto. eapply E_trans; [exact H7 |].
  eapply E_conv; [exact H7' | apply E_sym; eapply convC; eauto].
Qed.

Lemma s_eq_conv G a b A B k : Ptmeq G a b A k -> Ptyeq G A B k -> Ptmeq G a b B k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (HA & (H1 & H2 & H3) & H4).
  destruct (IH2 q Hq HW) as (_ & HB & HAB & _). hw.
  assert (HE : teq (ctxE G) (Ele k (E A)) (Ele k (E B)) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
  split; [auto | split; [split; [|split]; eapply T_conv || eapply E_conv; eauto |]].
  intros Hq1. destruct (H4 Hq1) as (H5 & H6 & H7).
  assert (HC : forall x, tty (ctxE G) (E x) (Ele k (E A)) ->
             teq (ctxC G) (Elc k (Ec A) (Ec x)) (Elc k (Ec B) (Ec x)) (tSort (TU (lvl k)))).
  { intros x Hx. eapply eq_Elc; [auto | apply eC_eqcode; auto | apply E_refl, eC_ty; auto]. }
  split; [|split]; [eapply T_conv | eapply T_conv | eapply E_conv]; eauto.
Qed.

(** Conversion needs only the erased equation of the types. *)
Lemma s_eq_convE G a b A B k : Ptmeq G a b A k ->
  (forall q, q <= ph G -> Pwfq q G -> Vty q G B k /\ teq (ctxE G) (E A) (E B) (codeTy k)) -> Ptmeq G a b B k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (HA & (H1 & H2 & H3) & H4).
  destruct (IH2 q Hq HW) as (HB & HAB). hw.
  assert (HE : teq (ctxE G) (Ele k (E A)) (Ele k (E B)) (tSort (TU (lvl k)))) by (apply eq_Ele; auto).
  split; [auto | split; [split; [|split]; eapply T_conv || eapply E_conv; eauto |]].
  intros Hq1. destruct (H4 Hq1) as (H5 & H6 & H7).
  assert (HC : forall x, tty (ctxE G) (E x) (Ele k (E A)) ->
             teq (ctxC G) (Elc k (Ec A) (Ec x)) (Elc k (Ec B) (Ec x)) (tSort (TU (lvl k)))).
  { intros x Hx. eapply eq_Elc; [auto | apply eC_eqcode; auto | apply E_refl, eC_ty; auto]. }
  split; [|split]; [eapply T_conv | eapply T_conv | eapply E_conv]; eauto.
Qed.

Lemma s_eq_wk G a b A k B k' : Ptmeq G a b A k -> Pisty G B k' ->
  Ptmeq (evar B k' :: G) (Syntax.wk a) (Syntax.wk b) (Syntax.wk A) k.
Proof.
  intros IH1 IH2 q Hq HW. rewrite ph_var in Hq. pose proof (Pwfq_tail _ _ _ _ HW) as HW'.
  destruct (IH1 q Hq HW') as (HA & (H1 & H2 & H3) & H4). destruct (IH2 q Hq HW') as (HB1 & HB2).
  split; [apply Vty_wk; auto|].
  destruct HW as (HwE & HwC & HwV & _). destruct HW' as (HwE' & HwC' & HwV' & _).
  assert (HX : tty (ctxE G) (Ele k' (E B)) (tSort (TU (lvl k')))) by (apply ty_Ele; auto).
  split.
  - cbn. rewrite !E_wk. replace (Ele k (twk (E A))) with (twk (Ele k (E A))) by (unfold twk; apply Ele_ren). split; [|split].
    + eapply T_wk'; [exact H1 | exact HX | reflexivity].
    + eapply T_wk'; [exact H2 | exact HX | reflexivity].
    + eapply E_wk'; [exact H3 | exact HX | reflexivity].
  - intros Hq1. destruct (H4 Hq1) as (H5 & H6 & H7). rewrite !C_wk, !Ec_wk.
    assert (Hr : forall x, Elc k (twk (twk (Ec A))) (twk (twk (Ec x))) = twk (twk (Elc k (Ec A) (Ec x))))
      by (intros; unfold twk; rewrite !Elc_ren; reflexivity).
    rewrite !Hr. split; [|split]; [apply wk2_ty | apply wk2_ty | apply wk2_eq]; auto; exact (HwC Hq1).
Qed.

Lemma s_eq_wkr G P a b A k : Ptmeq G a b A k -> Ptmeq (erestr P :: G) a b A k.
Proof. intros IH q Hq HW. apply IH; [pose proof (ph_restr_le P G); lia | exact HW]. Qed.

Lemma s_eq_discharge G P a b A k : haspred G P -> Ptmeq (erestr P :: G) a b A k -> Ptmeq G a b A k.
Proof. intros Hp IH q Hq HW. apply IH; [rewrite ph_haspred; auto | exact HW]. Qed.

Lemma s_eq_contracted G a b A k : Ptyp G a A k -> Ptyp G b A k -> Ptmeq (erestr Pc :: G) a b A k -> Ptmeq G a b A k.
Proof.
  intros IH1 IH2 IH3 q Hq HW. destruct (IH1 q Hq HW) as (HA & H1 & H2 & _). destruct (IH2 q Hq HW) as (_ & H1' & H2' & _).
  destruct (IH3 (min 1 q) ltac:(cbn [ph]; apply Nat.min_le_compat_l; exact Hq) (Pwfq_mono q (min 1 q) G (Nat.le_min_r 1 q) HW))
    as (_ & (_ & _ & H3) & H4).
  split; [auto | split; [split; [|split]; auto |]].
  intros Hq1. destruct (H4 ltac:(destruct q; [lia | cbn; lia])) as (_ & _ & H7). split; [|split]; auto.
Qed.

(** Irrelevance: the erased and contracted parts are [unit]. *)
Lemma unit_eq Γ x y : tty Γ x tUnit -> tty Γ y tUnit -> teq Γ x y tUnit.
Proof. intros. eapply E_trans; [apply E_unit_eta; eauto | apply E_sym, E_unit_eta; eauto]. Qed.

Lemma s_prop_irr G a b A : haspred G Pc -> Pisty G A kP -> Ptyp G a A kP -> Ptyp G b A kP -> Ptmeq G a b A kP.
Proof.
  intros Hp IH0 IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (HA & H1 & H2 & _). destruct (IH2 q Hq HW) as (_ & H1' & H2' & _).
  split; [auto | split; [split; [|split]; auto; apply unit_eq; auto |]].
  intros Hq1. specialize (H2 Hq1). specialize (H2' Hq1). split; [|split]; auto. apply unit_eq; auto.
Qed.

Lemma s_ghost_irr G a b A i : haspred G Pe -> Pisty G A (kG i) -> Ptyp G a A (kG i) -> Ptyp G b A (kG i) ->
  Ptmeq G a b A (kG i).
Proof.
  intros Hp IH0 IH1 IH2 q Hq HW. pose proof (ph_bound _ _ Hp). cbn in H.
  destruct (IH1 q Hq HW) as (HA & H1 & _ & _). destruct (IH2 q Hq HW) as (_ & H1' & _ & _).
  split; [auto | split; [split; [|split]; auto; apply unit_eq; auto | intros; lia]].
Qed.

(** ** Universes, unit and empty *)

Lemma C_sort k : C (Syntax.tsort k) = truePred (usort k). Proof. destruct k; reflexivity. Qed.

Lemma Vty_sort q G k : Pwfq q G -> Vty q G (Syntax.tsort k) (usort k).
Proof.
  intros HW. hw. split; [apply ty_Esort; auto |]. intros Hq2. rewrite C_sort. apply ty_truePred; [auto |].
  unfold Ec. rewrite E_sort_ren. apply ty_Esort; auto.
Qed.

(** A code of sort [k] is a term of the universe [tsort k]. *)
Lemma s_code q G X k : Pwfq q G -> tty (ctxE G) (E X) (codeTy k) ->
  (1 <= q -> tty (ctxC G) (C X) (PredTy k (Ec X))) -> V X = tTtS ->
  Tbody q G X (Syntax.tsort k) (usort k).
Proof.
  intros HW HE HC HV. split; [apply Vty_sort; auto |]. hw.
  assert (HS : teq (ctxE G) (Ele (usort k) (E (Syntax.tsort k))) (codeTy k) (tSort (TU (lvl (usort k)))))
    by (apply eq_Ele_sort; auto).
  split; [|split].
  - eapply T_conv; [exact HE | apply E_sym, HS].
  - intros Hq1. unfold Ec at 1. rewrite E_sort_ren. eapply T_conv; [apply HC, Hq1 |].
    apply E_sym, eq_Elc_sort; [auto | apply eC_code; auto].
  - intros Hq2. rewrite HV. replace (Cv (Syntax.tsort k)) with (truePred (usort k)) by (unfold Cv; rewrite C_sort, truePred_ren; reflexivity).
    assert (HVX : tty (ctxV G) (Ev X) (Ele (usort k) (E (Syntax.tsort k)))).
    { eapply T_conv; [apply eV_code; [auto | exact HE] | apply E_sym, eq_Ele_sort; auto]. }
    eapply T_conv; [apply T_ttS; auto |]. apply E_sym. eapply eq_Elv_true; [auto | apply ty_Esort; auto | exact HVX |].
    eapply T_conv; [apply vC_pred; [auto | apply HC; lia] | apply E_sym, eq_Elc_sort; [auto | apply eV_code; auto]].
Qed.

Lemma s_sortform G k : Pwf G -> Ptyp G (Syntax.tsort k) (Syntax.tsort (usort k)) (usort (usort k)).
Proof.
  intros _ q Hq HW. apply s_code; [auto | apply ty_Esort; hw; auto | | reflexivity].
  intros Hq1. rewrite C_sort. apply ty_truePred; [hw; auto |]. unfold Ec. rewrite E_sort_ren. apply ty_Esort; hw; auto.
Qed.

Lemma s_unitform G : Pwf G -> Ptyp G tunit (Syntax.tsort kP) (usort kP).
Proof. intros _ q Hq HW. hw. apply s_code; [repeat split; auto | apply T_tt; auto | intros; apply T_top; auto | reflexivity]. Qed.

Lemma s_emptyform G : Pwf G -> Ptyp G tempty (Syntax.tsort kP) (usort kP).
Proof. intros _ q Hq HW. hw. apply s_code; [repeat split; auto | apply T_tt; auto | intros; apply T_bot; auto | reflexivity]. Qed.

Lemma s_star G : Pwf G -> Ptyp G tstar tunit kP.
Proof.
  intros _ q Hq HW. hw. split; [split; [apply T_tt; auto | intros; apply T_top; auto] |].
  split; [apply T_tt; auto | split; intros; [apply T_tt; auto | apply T_ttS; auto]].
Qed.

Lemma s_exfalso G a B k : Ptyp G a tempty kP -> Pisty G B k -> Ptyp G (texfalso k B a) B k.
Proof.
  intros IH1 IH2 q Hq HW. destruct (IH1 q Hq HW) as (_ & _ & _ & Ha). destruct (IH2 q Hq HW) as [HB1 HB2].
  split; [split; auto |]. hw. split; [|split].
  - cbn. apply ty_erre; auto.
  - intros Hq1. cbn. unfold Ec at 2. cbn. rewrite erre_ren. apply ty_errc; [auto | apply eC_code; auto | apply ty_erre; [auto | apply eC_code; auto]].
  - intros Hq2. cbn [V]. replace (Ev (texfalso k B a)) with (erre k (Ev B)) by (unfold Ev; cbn; rewrite erre_ren; reflexivity).
    replace (Cv (texfalso k B a)) with (errc k (Ev B) (erre k (Ev B)))
      by (unfold Cv; cbn; rewrite errc_ren, erre_ren; fold (Ec B); rewrite Cv_Ec; reflexivity).
    assert (HBv : tty (ctxV G) (Ev B) (codeTy k)) by (apply eV_code; auto).
    eapply T_botE; [apply (ty_Elv _ _ (Ev B)); [auto | exact HBv | apply vC_pred; auto | apply ty_erre; auto | apply ty_errc; auto; apply ty_erre; auto] |].
    exact (Ha Hq2).
Qed.
