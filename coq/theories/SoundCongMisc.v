(** * Soundness of the remaining structural and congruence rules. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

(** ** Lowering to phase 1

    Restricting a context by [¶] at its base leaves the erased and
    contracted layers unchanged and makes the validity layer vacuous. A
    congruence premise [a ≡ a'] carries the erased and contracted typings
    of both sides, which is all a typing premise needs below phase 2. So
    the typing cases give the two sides' typings for free. *)

Lemma ctxE_low D G : ctxE (D ++ erestr Pc :: G) = ctxE (D ++ G).
Proof. induction D as [|[A k|P|A k|m] D IH]; cbn; congruence. Qed.
Lemma ctxC_low D G : ctxC (D ++ erestr Pc :: G) = ctxC (D ++ G).
Proof. induction D as [|[A k|P|A k|m] D IH]; cbn; congruence. Qed.
Lemma ctxV_low D G : ctxV (D ++ erestr Pc :: G) = ctxV (D ++ G).
Proof. induction D as [|[A k|P|A k|m] D IH]; cbn; congruence. Qed.
Lemma ph_low D G : ph (D ++ erestr Pc :: G) = min 1 (ph (D ++ G)).
Proof. induction D as [|[A k|P|A k|m] D IH]; cbn; [reflexivity | exact IH | destruct P; [rewrite IH; destruct (ph (D ++ G)) as [|[|n]]; reflexivity | reflexivity] | exact IH | exact IH]. Qed.
Lemma Vty_low q D G A k : Vty q (D ++ erestr Pc :: G) A k <-> Vty q (D ++ G) A k.
Proof. unfold Vty. rewrite ctxE_low, ctxC_low. reflexivity. Qed.
Lemma Gok_low q D G : Gok q (D ++ erestr Pc :: G) <-> Gok q (D ++ G).
Proof.
  induction D as [|[A k|P|A k|m] D IH]; cbn [app Gok]; [reflexivity | | exact IH | | exact IH];
  rewrite IH, (Vty_low q D G A k); reflexivity.
Qed.
Lemma Pwfq_low q D G : Pwfq q (D ++ erestr Pc :: G) -> Pwfq q (D ++ G).
Proof. unfold Pwfq. rewrite ctxE_low, ctxC_low, ctxV_low, Gok_low. auto. Qed.

Lemma lowT D G a b A k : Ptmeq (D ++ G) a b A k ->
  Ptyp (D ++ erestr Pc :: G) a A k /\ Ptyp (D ++ erestr Pc :: G) b A k.
Proof.
  intros IH. split; intros q Hq HW; rewrite ph_low in Hq; apply Pwfq_low in HW;
    destruct (IH q ltac:(lia) HW) as (VA & (Ea & Eb & _) & Cs);
    unfold Tbody; rewrite Vty_low, ctxE_low, ctxC_low; (split; [exact VA | split; [assumption | split; [intros Hq1; apply Cs, Hq1 | intros; lia]]]).
Qed.

Lemma lowE D G a b A k : Ptmeq (D ++ G) a b A k -> Ptmeq (D ++ erestr Pc :: G) a b A k.
Proof.
  intros IH q Hq HW. rewrite ph_low in Hq. apply Pwfq_low in HW. destruct (IH q ltac:(lia) HW) as (VA & HE & HC).
  rewrite Vty_low, ctxE_low, ctxC_low. auto.
Qed.

Lemma lowI D G A k : Pisty (D ++ G) A k -> Pisty (D ++ erestr Pc :: G) A k.
Proof. intros IH q Hq HW. rewrite ph_low in Hq. apply Pwfq_low in HW. rewrite Vty_low. apply IH; [lia | exact HW]. Qed.

Lemma lowY D G A B k : Ptyeq (D ++ G) A B k -> Ptyeq (D ++ erestr Pc :: G) A B k.
Proof.
  intros IH q Hq HW. rewrite ph_low in Hq. apply Pwfq_low in HW. destruct (IH q ltac:(lia) HW) as (VA & VB & HE & HC).
  rewrite !Vty_low, ctxE_low, ctxC_low. auto.
Qed.

Lemma tyeq_isty1 G A B k : Ptyeq G A B k -> Pisty G A k.
Proof. intros IH q Hq HW. apply (IH q Hq HW). Qed.
Lemma tyeq_isty2 G A B k : Ptyeq G A B k -> Pisty G B k.
Proof. intros IH q Hq HW. apply (IH q Hq HW). Qed.

(** Reading off the erased and contracted typings of a lowered judgement. *)
Lemma low_EC G t T k q : q <= ph G -> Pwfq q G -> Ptyp (erestr Pc :: G) t T k ->
  tty (ctxE G) (E t) (Ele k (E T)) /\ (1 <= q -> tty (ctxC G) (C t) (Elc k (Ec T) (Ec t))).
Proof.
  intros Hq HW H. assert (HW' : Pwfq (min q 1) (erestr Pc :: G)) by (apply Pwfq_restr; eapply Pwfq_mono; [| exact HW]; lia).
  destruct (H (min q 1) ltac:(cbn [ph]; lia) HW') as (_ & E1 & C1 & _). split; [exact E1 | intros; apply C1; lia].
Qed.

(** Assembling a congruence case. *)
Lemma mk_Ptmeq G a b T k :
  (forall q, q <= ph G -> Pwfq q G -> Vty q G T k) -> Ptyp (erestr Pc :: G) a T k -> Ptyp (erestr Pc :: G) b T k ->
  (forall q, q <= ph G -> Pwfq q G -> teq (ctxE G) (E a) (E b) (Ele k (E T))) ->
  (forall q, q <= ph G -> Pwfq q G -> 1 <= q -> teq (ctxC G) (C a) (C b) (Elc k (Ec T) (Ec a))) ->
  Ptmeq G a b T k.
Proof.
  intros HV Ha Hb HE HC q Hq HW. destruct (low_EC G a T k q Hq HW Ha) as (Ea & Ca). destruct (low_EC G b T k q Hq HW Hb) as (Eb & Cb).
  split; [exact (HV q Hq HW) | split; [split; [exact Ea | split; [exact Eb | exact (HE q Hq HW)]] |]].
  intros Hq1. split; [exact (Ca Hq1) | split; [exact (Cb Hq1) | exact (HC q Hq HW Hq1)]].
Qed.

(** ** Functionality in one and two arguments *)

Lemma func1 Γ A M T X X' s : tty Γ A (tSort s) -> tty (A :: Γ) M T -> teq Γ X X' A ->
  teq Γ (tinst M X) (tinst M X') (tinst T X).
Proof. intros HA HM HX. eapply E_func; eauto. Qed.

Lemma func2 Γ A B M T x x' y y' : twf Γ -> tty (B :: A :: Γ) M T ->
  tty Γ x A -> tty Γ x' A -> teq Γ x x' A ->
  tty Γ y (tinst B x) -> tty Γ y' (tinst B x') -> teq Γ y y' (tinst B x) ->
  teq Γ (tinst2 M x y) (tinst2 M x' y') (tinst2 T x y).
Proof.
  intros HG HM Hx Hx' Hxx Hy Hy' Hyy. unfold tinst2.
  apply (func_ty Γ (B :: A :: Γ)); [exact HG | | | | exact HM].
  - apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Hx] | exact Hy].
  - apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Hx'] | exact Hy'].
  - apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG | rewrite tsubst_id; exact Hxx] | exact Hyy].
Qed.

(** Generic contexts for code-level functionality. *)
Lemma gen_ctx1 Γ k : twf Γ -> twf (codeTy k :: Γ) /\ tty (codeTy k :: Γ) (tV 0) (codeTy k).
Proof.
  intros HG. assert (H1 : twf (codeTy k :: Γ)) by (eapply twf_cons; [exact HG | apply ty_codeTy, HG]).
  split; [exact H1 | eapply T_var'; [exact H1 | cbn; unfold twk; rewrite codeTy_ren; reflexivity]].
Qed.

Lemma gen_ctx2 Γ k : twf Γ -> twf (PredTy k (tV 0) :: codeTy k :: Γ) /\
  tty (PredTy k (tV 0) :: codeTy k :: Γ) (tV 1) (codeTy k) /\
  tty (PredTy k (tV 0) :: codeTy k :: Γ) (tV 0) (PredTy k (tV 1)).
Proof.
  intros HG. destruct (gen_ctx1 Γ k HG) as [H1 Hv].
  assert (H2 : twf (PredTy k (tV 0) :: codeTy k :: Γ)) by (eapply twf_cons; [exact H1 | apply ty_PredTy; [exact H1 | exact Hv]]).
  split; [exact H2 | split].
  - eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !codeTy_ren; reflexivity].
  - eapply T_var'; [exact H2 | cbn; unfold twk; rewrite PredTy_ren; reflexivity].
Qed.

(** The two layers of a code equality, read at [codeTy] and [PredTy]. *)
Lemma code_eqs q G A A' k : q <= ph G -> Pwfq q G -> Ptmeq G A A' (tsort k) (usort k) ->
  tty (ctxE G) (E A) (codeTy k) /\ tty (ctxE G) (E A') (codeTy k) /\ teq (ctxE G) (E A) (E A') (codeTy k) /\
  (1 <= q -> tty (ctxC G) (C A) (PredTy k (Ec A)) /\ tty (ctxC G) (C A') (PredTy k (Ec A')) /\
             teq (ctxC G) (C A) (C A') (PredTy k (Ec A))).
Proof.
  intros Hq HW IH. destruct (IH q Hq HW) as (_ & (HA & HA' & HAA) & HC).
  pose proof (code_of q G A k HW HA) as EA. pose proof (code_of q G A' k HW HA') as EA'.
  pose proof HW as (HwE & HwC & _).
  split; [exact EA | split; [exact EA' | split; [eapply E_conv; [exact HAA | apply eq_Ele_sort, HwE] |]]].
  intros Hq1. destruct (HC Hq1) as (CA & CA' & CAA). specialize (HwC Hq1).
  split; [apply (pred_of q); auto | split; [apply (pred_of q); auto |]].
  unfold Ec in CAA at 1. rewrite E_sort_ren in CAA. eapply E_conv; [exact CAA | apply eq_Elc_sort; [exact HwC | apply eC_code; auto]].
Qed.

Lemma closedCc_inst k x y : tinst2 (closedCc k (tV 1) (tV 0)) x y = closedCc k x y.
Proof.
  unfold closedCc, tinst2. cbn [tsubst ups scons]. rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub. cbn [tsubst ups scons].
  unfold twk. rewrite ?tsubst_tren. do 4 f_equal. unfold Translation.plus. cbn. unfold twk. rewrite tren_tren. reflexivity.
Qed.

Lemma sr_isty_wk G A k B k' : Pisty G A k -> Pisty G B k' -> Pisty (evar B k' :: G) (Syntax.wk A) k.
Proof.
  intros IH1 IH2 q Hq HW. rewrite ph_var in Hq. pose proof (Pwfq_tail _ _ _ _ HW) as HW'.
  apply Vty_wk; [exact HW | apply IH1; auto].
Qed.

Lemma sr_isty_discharge G P A k : haspred G P -> Pisty (erestr P :: G) A k -> Pisty G A k.
Proof. intros Hp IH q Hq HW. apply IH; [rewrite ph_haspred; auto | exact HW]. Qed.

Lemma sr_tyeq_wk G A B k C' k' : Ptyeq G A B k -> Pisty G C' k' -> Ptyeq (evar C' k' :: G) (Syntax.wk A) (Syntax.wk B) k.
Proof.
  intros IH1 IH2 q Hq HW. rewrite ph_var in Hq. pose proof (Pwfq_tail _ _ _ _ HW) as HW'.
  destruct (IH1 q Hq HW') as (VA & VB & HE & HC). destruct (IH2 q Hq HW') as (HB1 & HB2).
  split; [apply Vty_wk; auto | split; [apply Vty_wk; auto |]].
  destruct HW as (HwE & HwC & HwV & _). destruct HW' as (HwE' & HwC' & HwV' & _).
  split.
  - cbn [ctxE]. rewrite !E_wk. eapply E_wk'; [exact HE | apply ty_Ele; auto | apply codeTy_ren].
  - intros Hq2. rewrite !C_wk, !Ec_wk.
    replace (PredTy k (twk (twk (Ec A)))) with (twk (twk (PredTy k (Ec A)))) by (unfold twk; rewrite !PredTy_ren; reflexivity).
    apply wk2_eq; [exact (HwC ltac:(lia)) | apply HC, Hq2].
Qed.

Lemma sr_cong_exfalso G B B' a a' k : Ptyeq G B B' k -> Ptmeq G a a' tempty kP ->
  Ptmeq G (texfalso k B a) (texfalso k B' a') B k.
Proof.
  intros IHB IHa. destruct (lowT [] G a a' tempty kP IHa) as [La La'].
  pose proof (s_exfalso (erestr Pc :: G) a B k La (lowI [] G B k (tyeq_isty1 _ _ _ _ IHB))) as HL.
  pose proof (s_exfalso (erestr Pc :: G) a' B' k La' (lowI [] G B' k (tyeq_isty2 _ _ _ _ IHB))) as HR0.
  pose proof (s_conv _ _ _ _ _ HR0 (s_tyeq_sym _ _ _ _ (lowY [] G B B' k IHB))) as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. apply (IHB q Hq HW).
  - intros q Hq HW. destruct (IHB q Hq HW) as ([EB _] & [EB' _] & EBB & _). pose proof HW as (HwE & _).
    cbn [E]. destruct (gen_ctx1 _ k HwE) as [H1 Hv].
    pose proof (func1 _ _ _ _ _ _ _ (ty_codeTy _ k HwE) (ty_erre _ k (tV 0) H1 Hv) EBB) as H.
    replace (tinst (Ele k (tV 0)) (E B)) with (Ele k (E B)) in H by (unfold tinst; rewrite Ele_sub; reflexivity).
    replace (tinst (erre k (tV 0)) (E B)) with (erre k (E B)) in H by (destruct k; reflexivity).
    replace (tinst (erre k (tV 0)) (E B')) with (erre k (E B')) in H by (destruct k; reflexivity). exact H.
  - intros q Hq HW Hq1. destruct (IHB q Hq HW) as ([EB _] & [EB' _] & EBB & _). pose proof HW as (HwE & HwC & _).
    specialize (HwC Hq1). cbn [C]. replace (Ec (texfalso k B a)) with (erre k (Ec B)) by (unfold Ec; cbn [E]; destruct k; reflexivity).
    destruct (gen_ctx1 _ k HwC) as [H1 Hv].
    assert (HM : tty (codeTy k :: ctxC G) (errc k (tV 0) (erre k (tV 0))) (Elc k (tV 0) (erre k (tV 0))))
      by (apply ty_errc; [exact H1 | exact Hv | apply ty_erre; auto]).
    pose proof (func1 _ _ _ _ _ _ _ (ty_codeTy _ k HwC) HM (eC_eqcode G B B' k HwC EBB)) as H.
    replace (tinst (Elc k (tV 0) (erre k (tV 0))) (Ec B)) with (Elc k (Ec B) (erre k (Ec B))) in H by (destruct k; reflexivity).
    replace (tinst (errc k (tV 0) (erre k (tV 0))) (Ec B)) with (errc k (Ec B) (erre k (Ec B))) in H by (destruct k; reflexivity).
    replace (tinst (errc k (tV 0) (erre k (tV 0))) (Ec B')) with (errc k (Ec B') (erre k (Ec B'))) in H by (destruct k; reflexivity).
    exact H.
Qed.

Lemma sr_cong_refl G A a a' k : Pisty G A k -> Ptmeq G a a' A k -> Ptmeq G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Proof.
  intros IHA IHa. destruct (lowT [] G a a' A k IHa) as [La La'].
  pose proof (s_refl (erestr Pc :: G) A a k (lowI [] G A k IHA) La) as HL.
  apply mk_Ptmeq; [| exact HL | exact HL | |].
  - intros q Hq HW. destruct (IHa q Hq HW) as (VA & (Ea & _ & _) & Cs).
    apply Vty_id; auto; intros Hq2; apply Cs; lia.
  - intros q Hq HW. destruct (low_EC _ _ _ _ q Hq HW HL) as [H1 _]. apply E_refl, H1.
  - intros q Hq HW Hq1. destruct (low_EC _ _ _ _ q Hq HW HL) as [_ H1]. apply E_refl, H1, Hq1.
Qed.

Lemma sr_cong_Hc G A a a' b e e' k : Ptyp G a A k -> Ptyp G b A k -> Ptmeq G a a' A k ->
  Ptmeq G e e' (tid k (topen Pc k A) (tbox Pc a) (tbox Pc b)) (kT (lvl k)) ->
  Ptmeq G (tH Pc k a e) (tH Pc k a' e') (tid k A a b) (kT (lvl k)).
Proof. intros _ _ _ IH q Hq HW. exact (IH q Hq HW). Qed.

Lemma eq_EIdTy_downE Γ k X x y : twf Γ -> tty Γ X (codeTy k) -> tty Γ x (Ele k X) -> tty Γ y (Ele k X) ->
  teq Γ (EIdTy k (downE k X) x y) (EIdTy k X x y) (tSort (TU (lvl k))).
Proof.
  intros HG HX Hx Hy. destruct k as [i|i|]; cbn [EIdTy].
  - apply C_sum; [| apply E_refl, T_unitU, HG]. apply C_id; [exact (eq_Ele_downE Γ (kT i) X HG HX) | |].
    + apply E_refl. eapply T_conv; [exact Hx | apply E_sym; exact (eq_Ele_downE Γ (kT i) X HG HX)].
    + apply E_refl. eapply T_conv; [exact Hy | apply E_sym; exact (eq_Ele_downE Γ (kT i) X HG HX)].
  - apply E_refl. apply T_sumU; apply T_unitU, HG.
  - apply E_refl. apply T_sumU; apply T_unitU, HG.
Qed.

(** The type of an [H_e] argument and of its result agree in the erased layer. *)
Lemma eq_He_ty Γ k X x y : twf Γ -> tty Γ X (codeTy k) -> tty Γ x (Ele k X) -> tty Γ y (Ele k X) ->
  teq Γ (Ele (kT (lvl k)) (idE k (downE k X) x y)) (Ele (kT (lvl k)) (idE k X x y)) (tSort (TU (lvl k))).
Proof.
  intros HG HX Hx Hy. pose proof (ty_downE Γ k X HG HX) as HdX.
  assert (Hx' : tty Γ x (Ele k (downE k X))) by (eapply T_conv; [exact Hx | apply E_sym, eq_Ele_downE; auto]).
  assert (Hy' : tty Γ y (Ele k (downE k X))) by (eapply T_conv; [exact Hy | apply E_sym, eq_Ele_downE; auto]).
  eapply E_trans; [apply (eq_Ele_idE Γ k (downE k X) x y); auto |].
  eapply E_trans; [apply eq_EIdTy_downE; auto | apply E_sym, (eq_Ele_idE Γ k X x y); auto].
Qed.

Lemma sr_cong_He G A a a' b e e' k : haspred G Pc -> Ptyp G a A k -> Ptyp G b A k -> Ptmeq G a a' A k ->
  Ptmeq G e e' (tid k (topen Pe k A) (tbox Pe a) (tbox Pe b)) (kT (lvl k)) ->
  Ptmeq G (tH Pe k a e) (tH Pe k a' e') (tid k A a b) (kT (lvl k)).
Proof.
  intros Hp IHa IHb _ IHe. destruct (lowT [] G e e' _ _ IHe) as [Le Le'].
  pose proof (s_He (erestr Pc :: G) A a b e k (hp_restr _ _ _ Hp) (s_wkr _ _ _ _ _ IHa) (s_wkr _ _ _ _ _ IHb) Le) as HL.
  pose proof (s_He (erestr Pc :: G) A a b e' k (hp_restr _ _ _ Hp) (s_wkr _ _ _ _ _ IHa) (s_wkr _ _ _ _ _ IHb) Le') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHa q Hq HW) as (VA & Ea & Ca & _). destruct (IHb q Hq HW) as (_ & Eb & Cb & _).
    apply Vty_id; auto; intros; [apply Ca | apply Cb]; lia.
  - intros q Hq HW. destruct (IHa q Hq HW) as ([EA _] & Ea & _). destruct (IHb q Hq HW) as (_ & Eb & _).
    destruct (IHe q Hq HW) as (_ & (_ & _ & Eee) & _). pose proof HW as (HwE & _).
    change (E (tH Pe k a e)) with (E e). change (E (tH Pe k a' e')) with (E e'). rewrite E_id. rewrite E_id in Eee. cbn [E] in Eee.
    eapply E_conv; [exact Eee | apply eq_He_ty; auto].
  - intros q Hq HW Hq1. destruct (IHa q Hq HW) as ([EA _] & Ea & _). destruct (IHb q Hq HW) as (_ & Eb & _).
    destruct (IHe q Hq HW) as (_ & (Ee & _ & _) & HC). destruct (HC Hq1) as (_ & _ & Cee).
    pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). cbn [C]. rewrite Ec_id in *.
    replace (Ec (topen Pe k A)) with (downE k (Ec A)) in Cee by (unfold Ec; cbn [E]; rewrite downE_ren; reflexivity).
    change (Ec (tbox Pe a)) with (Ec a) in Cee. change (Ec (tbox Pe b)) with (Ec b) in Cee.
    assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (Ecb : tty (ctxC G) (Ec b) (Ele k (Ec A))) by (apply eC_ty; auto).
    assert (HdA : tty (ctxC G) (downE k (Ec A)) (codeTy k)) by (apply ty_downE; auto).
    assert (Eca' : tty (ctxC G) (Ec a) (Ele k (downE k (Ec A)))) by (eapply T_conv; [exact Eca | apply E_sym, eq_Ele_downE; auto]).
    assert (Ecb' : tty (ctxC G) (Ec b) (Ele k (downE k (Ec A)))) by (eapply T_conv; [exact Ecb | apply E_sym, eq_Ele_downE; auto]).
    assert (Ece : tty (ctxC G) (Ec e) (EIdTy k (downE k (Ec A)) (Ec a) (Ec b))).
    { eapply T_conv; [| apply (eq_Ele_idE (ctxC G) k (downE k (Ec A)) (Ec a) (Ec b)); auto].
      replace (idE k (downE k (Ec A)) (Ec a) (Ec b)) with (Ec (tid k (topen Pe k A) (tbox Pe a) (tbox Pe b)))
        by (rewrite Ec_id; unfold Ec at 1; cbn [E]; rewrite downE_ren; reflexivity).
      apply eC_ty; auto. }
    eapply E_conv; [exact Cee |]. eapply E_trans; [apply (eq_Elc_idE (ctxC G) k (downE k (Ec A)) (Ec a) (Ec b)); auto |].
    apply E_sym, (eq_Elc_idE (ctxC G) k (Ec A) (Ec a) (Ec b)); auto.
    eapply T_conv; [exact Ece | apply eq_EIdTy_downE; auto].
Qed.

Lemma sr_cong_open G P A A' k : Ptmeq (erestr P :: G) A A' (tsort k) (usort k) ->
  Ptmeq G (topen P k A) (topen P k A') (tsort k) (usort k).
Proof.
  intros IH q Hq HW.
  destruct (IH 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (HA & HA' & HAA) & _).
  pose proof (code_of q G A k HW HA) as EA. pose proof (code_of q G A' k HW HA') as EA'.
  pose proof HW as (HwE & HwC & _).
  assert (HAA' : teq (ctxE G) (E A) (E A') (codeTy k)) by (eapply E_conv; [exact HAA | apply eq_Ele_sort, HwE]).
  apply s_code_eq; [exact HW | eapply E_open_ty; eauto | eapply E_open_ty; eauto | |].
  - destruct P; cbn [E]; [exact HAA' |].
    assert (HG1 : twf (codeTy k :: ctxE G)) by (eapply twf_cons; [exact HwE | apply ty_codeTy, HwE]).
    assert (HM : tty (codeTy k :: ctxE G) (downE k (tV 0)) (codeTy k)).
    { apply ty_downE; [exact HG1 | eapply T_var'; [exact HG1 | cbn; unfold twk; rewrite codeTy_ren; reflexivity]]. }
    pose proof (func1 _ _ _ _ _ _ _ (ty_codeTy _ k HwE) HM HAA') as H.
    replace (tinst (codeTy k) (E A)) with (codeTy k) in H by (unfold tinst; rewrite codeTy_sub; reflexivity).
    destruct k; exact H.
  - intros Hq1. specialize (HwC Hq1). rewrite !C_open.
    assert (H1 : forall X, tty (ctxE G) (E X) (codeTy k) -> tty (ctxC G) (truePred k) (PredTy k (Ec (topen P k X)))).
    { intros X HX. apply ty_truePred; [exact HwC | apply eC_code; [exact HwC | eapply E_open_ty; eauto]]. }
    split; [apply H1, EA | split; [apply H1, EA' | apply E_refl, H1, EA]].
Qed.

Lemma sr_cong_box G P a a' A k : Ptmeq (erestr P :: G) a a' A k -> Ptmeq G (tbox P a) (tbox P a') (topen P k A) k.
Proof.
  intros IH. destruct (lowT [erestr P] G a a' A k IH) as [La La'].
  pose proof (s_box (erestr Pc :: G) P a A k La) as HL. pose proof (s_box (erestr Pc :: G) P a' A k La') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IH 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as ([EA _] & _).
    apply Vty_open; auto.
  - intros q Hq HW. destruct (IH 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as ([EA _] & (_ & _ & Eaa) & _).
    pose proof HW as (HwE & _). destruct P; cbn [E]; [exact Eaa | eapply E_conv; [exact Eaa | apply E_sym, eq_Ele_downE; auto]].
  - intros q Hq HW Hq1. destruct P; cbn [C].
    + destruct (IH 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Cs). apply (Cs (le_n 1)).
    + destruct (low_EC _ _ _ _ q Hq HW HL) as [_ H1]. apply E_refl, H1, Hq1.
Qed.

Lemma sr_cong_unbox G P a a' A k : Ptmeq G a a' (topen P k A) k -> haspred G P -> Pisty G A k ->
  Ptmeq G (tunbox P a) (tunbox P a') A k.
Proof.
  intros IH Hp IHA q Hq HW. pose proof (ph_bound _ _ Hp) as Hph.
  destruct (IH q Hq HW) as (_ & (Ea & Ea' & Eaa) & Cs). pose proof (IHA q Hq HW) as VA.
  pose proof HW as (HwE & HwC & HwV & _).
  assert (HT : teq (ctxE G) (Ele k (E (topen P k A))) (Ele k (E A)) (tSort (TU (lvl k)))).
  { destruct P; cbn [E]; [apply E_refl, ty_Ele; [exact HwE | exact (proj1 VA)] | apply eq_Ele_downE; [auto | exact (proj1 VA)]]. }
  split; [exact VA | split; [cbn [E]; split; [|split] | ]].
  - destruct P; eapply T_conv; [exact Ea | exact HT | exact Ea | exact HT].
  - destruct P; eapply T_conv; [exact Ea' | exact HT | exact Ea' | exact HT].
  - destruct P; eapply E_conv; [exact Eaa | exact HT | exact Eaa | exact HT].
  - intros Hq1. destruct P; cbn in Hph; [| lia]. exact (Cs Hq1).
Qed.

Lemma sr_cong_closed G P A A' k : Ptmeq G A A' (tsort k) (usort k) ->
  Ptmeq G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros IH q Hq HW. destruct (code_eqs q G A A' k Hq HW IH) as (EA & EA' & EAA & HC).
  pose proof HW as (HwE & HwC & _).
  apply s_code_eq; [exact HW | apply closed_E_ty; auto | apply closed_E_ty; auto | |].
  - destruct P; cbn [E kpred codeTy]; [apply E_refl, T_tt, HwE |]. fold (closedE k (E A)) (closedE k (E A')).
    destruct (gen_ctx1 _ k HwE) as [H1 Hv].
    pose proof (func1 _ _ _ _ _ _ _ (ty_codeTy _ k HwE) (ty_closedE _ k (tV 0) H1 Hv) EAA) as H.
    replace (tinst (GCodeTy (lvl k)) (E A)) with (GCodeTy (lvl k)) in H by reflexivity.
    replace (tinst (closedE k (tV 0)) (E A)) with (closedE k (E A)) in H by (destruct k; reflexivity).
    replace (tinst (closedE k (tV 0)) (E A')) with (closedE k (E A')) in H by (destruct k; reflexivity). exact H.
  - intros Hq1. destruct (HC Hq1) as (CA & CA' & CAA). specialize (HwC Hq1).
    split; [apply closed_C_ty; auto | split; [apply closed_C_ty; auto |]].
    assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
    assert (EcA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; auto).
    assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
    destruct (gen_ctx2 _ k HwC) as (H2 & Hv1 & Hv0).
    assert (Hy : forall x y, tty (ctxC G) y (PredTy k x) -> tty (ctxC G) y (tinst (PredTy k (tV 0)) x))
      by (intros x y Hy; unfold tinst; rewrite PredTy_inst; exact Hy).
    assert (Hyy : teq (ctxC G) (C A) (C A') (tinst (PredTy k (tV 0)) (Ec A))) by (unfold tinst; rewrite PredTy_inst; exact CAA).
    destruct P; cbn [C kpred PredTy].
    + pose proof (func2 _ _ _ _ _ _ _ _ _ HwC (ty_closedCc _ k (tV 1) H2 Hv1 (tV 0) Hv0) EcA EcA' EcAA (Hy _ _ CA) (Hy _ _ CA') Hyy) as H.
      fold (closedCc k (Ec A) (C A)) (closedCc k (Ec A') (C A')).
      rewrite !closedCc_inst in H. exact H.
    + rewrite Ec_closed_e.
      pose proof (func2 _ _ _ _ _ _ _ _ _ HwC (ty_closedCe _ k (tV 1) H2 Hv1 (tV 0) Hv0) EcA EcA' EcAA (Hy _ _ CA) (Hy _ _ CA') Hyy) as H.
      replace (tinst2 (PredTy (kG (lvl k)) (closedE k (tV 1))) (Ec A) (C A)) with (PredTy (kG (lvl k)) (closedE k (Ec A))) in H
        by (destruct k; reflexivity).
      replace (tinst2 (tLam (Elv k (twk (tV 0)) (tFst (tV 0)) (tSnd (tV 0)))) (Ec A) (C A))
        with (tLam (Elv k (twk (C A)) (tFst (tV 0)) (tSnd (tV 0)))) in H by (destruct k; reflexivity).
      replace (tinst2 (tLam (Elv k (twk (tV 0)) (tFst (tV 0)) (tSnd (tV 0)))) (Ec A') (C A'))
        with (tLam (Elv k (twk (C A')) (tFst (tV 0)) (tSnd (tV 0)))) in H by (destruct k; reflexivity).
      exact H.
Qed.

Lemma sr_cong_cbox G P a a' A k : Ptmeq G a a' A k -> Ptmeq G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros IH. destruct (lowT [] G a a' A k IH) as [La La'].
  pose proof (s_cbox (erestr Pc :: G) P a A k La) as HL. pose proof (s_cbox (erestr Pc :: G) P a' A k La') as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IH q Hq HW) as (VA & _). apply Vty_closed; auto.
  - intros q Hq HW. pose proof HW as (HwE & _). destruct P; cbn [E kpred]; unfold Ele; apply E_refl, T_tt, HwE.
  - intros q Hq HW Hq1. pose proof HW as (HwE & HwC & _). specialize (HwC Hq1). destruct P; cbn [C kpred].
    + unfold Elc. apply E_refl, T_tt, HwC.
    + destruct (IH q Hq HW) as ([EA _] & (Ea & Ea' & Eaa) & Cs). destruct (Cs Hq1) as (Ca & Ca' & Caa).
      rewrite Ec_closed_e. unfold Elc at 1. eapply E_conv; [| apply E_sym, eq_fst_closedE; [auto | apply eC_code; auto]].
      unfold SigEC. eapply C_pair with (i := lvl k) (s := TU (lvl k)).
      * apply ty_Ele; [auto | apply eC_code; auto].
      * apply ty_Elc; [apply twf_extE; [auto | apply eC_code; auto] | eapply ty_wkcode; [apply eC_code; auto | apply ty_Ele; [auto | apply eC_code; auto]] |
                       apply ty_v0E; [auto | apply eC_code; auto]].
      * apply eC_eq; auto.
      * rewrite inst_Elc_wk. exact Caa.
Qed.

(** [letbox] on [●]: both sides are their bodies at the error points of
    the two annotations, in the erased and the contracted layers. *)
Lemma sr_cong_letboxc G A A' B B' a a' b b' k kC : Ptyeq G A A' k ->
  Ptyeq (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B B' kC ->
  Ptmeq G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
  Ptmeq (evar A k :: G) b b' (boxinst Pc B) kC ->
  Ptmeq (lctx Pc G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pc B)) kC ->
  Ptmeq (lctx Pc G A k) (Syntax.wk b') (ren (Syntax.upr S) b') (Syntax.wk (boxinst Pc B)) kC ->
  Ptmeq G (tletbox Pc k kC A B a b) (tletbox Pc k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros IHA IHB IHa IHb Hc1 Hc2 q Hq HW.
  destruct (IHA q Hq HW) as (VA & VA' & QA & _).
  pose proof VA as [EA CA].
  destruct (IHa q Hq HW) as (Vcl & (Ea & Ea' & Eaa) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pc k A HW VA)) as HWB.
  destruct (IHB q Hq HWB) as (VB & _ & _). pose proof VB as [EB _].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HWb.
  destruct (IHb q Hq HWb) as (Vbx & (Eb & Eb' & Ebb) & Cbs).
  pose proof HW as (HwE & HwC & _).
  set (er := erre k (E A)). set (er' := erre k (E A')).
  assert (Her : tty (ctxE G) er (Ele k (E A))) by (apply ty_erre; auto).
  assert (Qer : teq (ctxE G) er er' (Ele k (E A))) by (apply eq_erre; auto).
  assert (Her' : tty (ctxE G) er' (Ele k (E A))).
  { eapply T_conv; [apply ty_erre; [exact HwE | exact (proj1 VA')] | apply eq_Ele; [exact HwE | apply E_sym, QA]]. }
  (* the erased layers *)
  assert (Qc : forall x, tty (ctxE G) (E x) (Ele (kpred Pc (lvl k)) (E (tclosed Pc k A))) -> forall e,
             teq (ctxE G) (tsubst (scons e tV) (Ele kC (E (boxinst Pc B)))) (Ele kC (E (inst1 B x))) (tSort (TU (lvl kC)))).
  { intros x Ex e. rewrite Ele_sub. apply eq_Ele; [exact HwE | exact (lbE_code G Pc A B x k kC q e HW VA Ex VB)]. }
  pose proof (lbE_ty G Pc A B a k kC q (E b) er HW VA Ea VB Eb Her) as El.
  pose proof (lbE_ty G Pc A B a k kC q (E b') er' HW VA Ea VB Eb' Her') as Er.
  pose proof (lbE_ty G Pc A B a k kC q (E b') er HW VA Ea VB Eb' Her) as Em.
  assert (EE1 : teq (ctxE G) (tsubst (scons er tV) (E b)) (tsubst (scons er tV) (E b')) (Ele kC (E (inst1 B a)))).
  { eapply E_conv; [exact (subst_eq _ _ _ _ _ _ HwE (sbs1 _ _ _ HwE Her) Ebb) | apply (Qc a Ea)]. }
  assert (EE2 : teq (ctxE G) (tsubst (scons er tV) (E b')) (tsubst (scons er' tV) (E b')) (Ele kC (E (inst1 B a)))).
  { eapply E_conv; [exact (func_ty _ _ _ _ _ _ HwE (sbs1 _ _ _ HwE Her) (sbs1 _ _ _ HwE Her') (seqs1 _ _ _ _ HwE Qer) Eb') |].
    apply (Qc a Ea). }
  split; [eapply Vty_inst1; [exact HW | exact (Vty_closed q G Pc k A HW VA) | exact VB | exact Ea | intros Hq1; apply (Cas Hq1)] |].
  split.
  { cbn [E]. split; [exact El | split; [exact Er | exact (E_trans _ _ _ _ _ EE1 EE2)]]. }
  intros Hq1. specialize (HwC Hq1).
  destruct (Cas Hq1) as (Ca & Ca' & Caa). destruct (Cbs Hq1) as (Cb & Cb' & Cbb).
  assert (HEA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (HEA' : tty (ctxC G) (Ec A') (codeTy k)) by (apply eC_code; [auto | exact (proj1 VA')]).
  assert (HEAq : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
  set (erc := erre k (Ec A)). set (crc := errc k (Ec A) erc).
  set (erc' := erre k (Ec A')). set (crc' := errc k (Ec A') erc').
  assert (Herc : tty (ctxC G) erc (Ele k (Ec A))) by (apply ty_erre; auto).
  assert (Hcrc : tty (ctxC G) crc (Elc k (Ec A) erc)) by (apply ty_errc; auto).
  assert (Herq : teq (ctxC G) erc erc' (Ele k (Ec A))) by (apply eq_erre; auto).
  assert (Hcrq : teq (ctxC G) crc crc' (Elc k (Ec A) erc)) by (apply eq_errc; auto).
  assert (Herc' : tty (ctxC G) erc' (Ele k (Ec A)))
    by (eapply T_conv; [apply ty_erre; [exact HwC | exact HEA'] | apply (eq_Ele _ _ _ _ HwC), E_sym, HEAq]).
  assert (Hcrc' : tty (ctxC G) crc' (Elc k (Ec A) erc')).
  { eapply T_conv; [apply ty_errc; [exact HwC | exact HEA' | apply ty_erre; auto] |].
    apply eq_Elc; [exact HwC | apply E_sym, HEAq | apply E_refl, ty_erre; auto]. }
  cbn [ctxC] in Cb, Cb', Cbb.
  assert (Hs : sbs (scons crc (scons erc tV)) (ctxC G) (Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G))
    by (apply sbs2; [exact HwC | exact Herc | rewrite inst_Elc_wk; exact Hcrc]).
  assert (Hs' : sbs (scons crc' (scons erc' tV)) (ctxC G) (Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G))
    by (apply sbs2; [exact HwC | exact Herc' | rewrite inst_Elc_wk; exact Hcrc']).
  assert (Hq' : seqs (scons crc (scons erc tV)) (scons crc' (scons erc' tV)) (ctxC G) (Elc k (twk (Ec A)) (tV 0) :: Ele k (Ec A) :: ctxC G))
    by (apply seqs2; [exact HwC | exact Herq | rewrite inst_Elc_wk; exact Hcrq]).
  pose proof (subst_ty _ _ _ _ _ HwC Hs Cb) as R1.
  pose proof (subst_ty _ _ _ _ _ HwC Hs' Cb') as R2.
  pose proof (subst_eq _ _ _ _ _ _ HwC Hs Cbb) as F1.
  pose proof (func_ty _ _ _ _ _ _ HwC Hs Hs' Hq' Cb') as F2.
  rewrite Elc_sub in R1, R2, F1, F2.
  set (T0 := tsubst (scons tTt (scons tTt tV)) (Ec B)).
  assert (HEc : forall e c, tsubst (scons c (scons e tV)) (Ec (boxinst Pc B)) = T0)
    by (intros e c; rewrite Ec_boxinst_c, tsubst_tsubst; apply tsubst_ext; intros [|[|n]]; reflexivity).
  rewrite !HEc in R1, R2, F1, F2.
  (* the code of the type *)
  pose proof HWB as (_ & HwCB & _). specialize (HwCB Hq1).
  assert (EcB : tty (tUnit :: tUnit :: ctxC G) (Ec B) (codeTy kC)) by exact (eC_code _ _ _ HwCB EB).
  assert (Eca : tty (ctxC G) (Ec a) tUnit) by exact (eC_ty G a (tclosed Pc k A) kP HwC Ea).
  assert (Ca0 : tty (ctxC G) (C a) tUnit) by exact Ca.
  assert (QB : teq (ctxC G) T0 (Ec (inst1 B a)) (codeTy kC)).
  { unfold T0. rewrite Ec_inst1. unfold tinst2.
    rewrite <- (codeTy_sub (scons tTt (scons tTt tV)) kC).
    eapply func_ty; [exact HwC | apply (sbs2 _ tUnit tUnit); [exact HwC | apply T_tt, HwC | apply T_tt, HwC] |
                     apply (sbs2 _ tUnit tUnit); [exact HwC | exact Eca | exact Ca0] |
                     apply (seqs2 _ tUnit tUnit); [exact HwC | apply unit_eq; [apply T_tt, HwC | exact Eca] |
                                                   apply unit_eq; [apply T_tt, HwC | exact Ca0]] |
                     exact EcB]. }
  assert (HT0 : tty (ctxC G) T0 (codeTy kC)).
  { unfold T0. rewrite <- (codeTy_sub (scons tTt (scons tTt tV)) kC).
    exact (subst_ty _ _ _ _ _ HwC (sbs2 _ tUnit tUnit _ _ HwC (T_tt _ HwC) (T_tt _ HwC)) EcB). }
  (* the erased values in the contracted layer *)
  set (L := tletbox Pc k kC A B a b). set (L' := tletbox Pc k kC A' B' a' b'). set (L'' := tletbox Pc k kC A B a b').
  assert (X1 : tsubst (scons crc (scons erc tV)) (Ec b) = Ec L) by (unfold L; rewrite Ec_letboxc; reflexivity).
  assert (X2 : tsubst (scons crc' (scons erc' tV)) (Ec b') = Ec L') by (unfold L'; rewrite Ec_letboxc; reflexivity).
  assert (X3 : tsubst (scons crc (scons erc tV)) (Ec b') = Ec L'') by (unfold L''; rewrite Ec_letboxc; reflexivity).
  rewrite X1 in R1, F1. rewrite X2 in R2. rewrite X3 in F2.
  change (tsubst (scons crc (scons erc tV)) (C b)) with (C L) in R1, F1.
  change (tsubst (scons crc' (scons erc' tV)) (C b')) with (C L') in R2, F2.
  assert (QE : forall t, tty (ctxE G) (E t) (Ele kC (E (inst1 B a))) -> tty (ctxC G) (Ec t) (Ele kC T0)).
  { intros t Ht. eapply T_conv; [apply eC_ty; [exact HwC | exact Ht] | apply eq_Ele; [exact HwC | apply E_sym, QB]]. }
  assert (QT : forall x, tty (ctxC G) x (Ele kC T0) ->
             teq (ctxC G) (Elc kC T0 x) (Elc kC (Ec (inst1 B a)) x) (tSort (TU (lvl kC)))).
  { intros x Hx. apply eq_Elc; [exact HwC | exact QB | apply E_refl, Hx]. }
  assert (EL1 : teq (ctxC G) (Ec L'') (Ec L) (Ele kC T0)).
  { eapply E_conv; [apply eC_eq; [exact HwC | apply E_sym; exact EE1] | apply eq_Ele; [exact HwC | apply E_sym, QB]]. }
  split; [eapply T_conv; [exact R1 | apply QT, QE; exact El] |].
  split; [eapply T_conv; [exact R2 | apply QT, QE; exact Er] |].
  eapply E_conv; [| apply QT, QE; exact El].
  eapply E_trans; [exact F1 |].
  eapply E_conv; [exact F2 | apply eq_Elc; [exact HwC | apply E_refl; exact HT0 | exact EL1]].
Qed.

Lemma sr_cong_letboxE G A A' B B' a a' b b' k kC : Ptyeq G A A' k ->
  Ptyeq (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
  Ptmeq G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
  Ptmeq (evar A k :: G) b b' (boxinst Pe B) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst Pe B)) kC ->
  Ptmeq (lctx Pe G A k) (Syntax.wk b') (ren (Syntax.upr S) b') (Syntax.wk (boxinst Pe B)) kC ->
  Ptmeq G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros IHA IHB IHa IHb Hc1 Hc2 q Hq HW.
  destruct (IHA q Hq HW) as (VA & VA' & QA & _).
  pose proof VA as [EA CA].
  destruct (IHa q Hq HW) as (Vcl & (Ea & Ea' & Eaa) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW VA)) as HWB.
  destruct (IHB q Hq HWB) as (VB & _ & _). pose proof VB as [EB _].
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HWb.
  destruct (IHb q Hq HWb) as (Vbx & (Eb & Eb' & Ebb) & Cbs).
  pose proof HW as (HwE & HwC & _).
  set (er := erre k (E A)). set (er' := erre k (E A')).
  assert (Her : tty (ctxE G) er (Ele k (E A))) by (apply ty_erre; auto).
  assert (Qer : teq (ctxE G) er er' (Ele k (E A))) by (apply eq_erre; auto).
  assert (Her' : tty (ctxE G) er' (Ele k (E A))).
  { eapply T_conv; [apply ty_erre; [exact HwE | exact (proj1 VA')] | apply eq_Ele; [exact HwE | apply E_sym, QA]]. }
  (* the erased layers *)
  assert (Qc : forall x, tty (ctxE G) (E x) (Ele (kG (lvl k)) (E (tclosed Pe k A))) -> forall e,
             teq (ctxE G) (tsubst (scons e tV) (Ele kC (E (boxinst Pe B)))) (Ele kC (E (inst1 B x))) (tSort (TU (lvl kC)))).
  { intros x Ex e. rewrite Ele_sub. apply eq_Ele; [exact HwE | exact (lbE_code G Pe A B x k kC q e HW VA Ex VB)]. }
  pose proof (lbE_ty G Pe A B a k kC q (E b) er HW VA Ea VB Eb Her) as El.
  pose proof (lbE_ty G Pe A B a k kC q (E b') er' HW VA Ea VB Eb' Her') as Er.
  assert (EE1 : teq (ctxE G) (tsubst (scons er tV) (E b)) (tsubst (scons er tV) (E b')) (Ele kC (E (inst1 B a)))).
  { eapply E_conv; [exact (subst_eq _ _ _ _ _ _ HwE (sbs1 _ _ _ HwE Her) Ebb) | apply (Qc a Ea)]. }
  assert (EE2 : forall x, tty (ctxE G) (E x) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
             teq (ctxE G) (tsubst (scons er tV) (E b')) (tsubst (scons er' tV) (E b')) (Ele kC (E (inst1 B x)))).
  { intros x Ex. eapply E_conv; [exact (func_ty _ _ _ _ _ _ HwE (sbs1 _ _ _ HwE Her) (sbs1 _ _ _ HwE Her') (seqs1 _ _ _ _ HwE Qer) Eb') |].
    apply (Qc x Ex). }
  split; [eapply Vty_inst1; [exact HW | exact (Vty_closed q G Pe k A HW VA) | exact VB | exact Ea | intros Hq1; apply (Cas Hq1)] |].
  split.
  { cbn [E]. split; [exact El | split; [exact Er | exact (E_trans _ _ _ _ _ EE1 (EE2 a Ea))]]. }
  intros Hq1. specialize (HwC Hq1).
  destruct (Cas Hq1) as (Ca & Ca' & Caa). destruct (Cbs Hq1) as (Cb & Cb' & Cbb).
  assert (HW1 : Pwfq 1 G) by (eapply Pwfq_mono; [exact Hq1 | exact HW]).
  assert (Hph : 1 <= ph G) by lia.
  pose proof (Vty_mono q 1 G A k Hq1 VA) as VA1.
  pose proof (Vty_mono q 1 _ B _ Hq1 VB) as VB1.
  assert (TBa : forall x, tty (ctxE G) (E x) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
                tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) -> Tbody 1 G x (tclosed Pe k A) (kG (lvl k))).
  { intros x Hx Cx. split; [apply (Vty_mono q 1); auto | split; [exact Hx | split; [intros; exact Cx | intros; lia]]]. }
  assert (TBb : forall y, tty (ctxE (evar A k :: G)) (E y) (Ele kC (E (boxinst Pe B))) ->
                tty (ctxC (evar A k :: G)) (C y) (Elc kC (Ec (boxinst Pe B)) (Ec y)) -> Tbody 1 (evar A k :: G) y (boxinst Pe B) kC).
  { intros y Hy Cy. split; [apply (Vty_mono q 1); auto | split; [exact Hy | split; [intros; exact Cy | intros; lia]]]. }
  pose proof (s_letboxE_C G A B a b k kC 1 (le_n 1) Hph HW1 VA1 (TBa a Ea Ca) VB1 (TBb b Eb Cb) Hc1) as HL.
  pose proof (s_letboxE_C G A B a' b' k kC 1 (le_n 1) Hph HW1 VA1 (TBa a' Ea' Ca') VB1 (TBb b' Eb' Cb') Hc2) as HR.
  change (C (tletbox Pe k kC A B a' b')) with (C (tletbox Pe k kC A' B' a' b')) in HR.
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (HS : forall x, tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) -> tty (ctxC G) (C x) (SigEC k (Ec A))).
  { intros x Cx. rewrite Ec_closed_e in Cx. unfold Elc in Cx at 1. eapply T_conv; [exact Cx | apply eq_fst_closedE; auto]. }
  assert (Hfa : forall x, tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) -> tty (ctxC G) (tFst (C x)) (Ele k (Ec A))).
  { intros x Cx. eapply T_fst'; [apply HS, Cx | reflexivity]. }
  (* the type of the right-hand side *)
  assert (QT : teq (ctxC G) (Elc kC (Ec (inst1 B a')) (Ec (tletbox Pe k kC A B a' b')))
                 (Elc kC (Ec (inst1 B a)) (Ec (tletbox Pe k kC A' B' a' b'))) (tSort (TU (lvl kC)))).
  { apply eq_Elc; [exact HwC | |].
    - apply eC_eqcode; [exact HwC |]. rewrite !E_inst1. unfold tinst. rewrite <- (codeTy_sub (scons (E a') tV) kC).
      cbn [ctxE] in EB.
      eapply func_ty; [exact HwE | apply sbs1; [exact HwE | exact Ea'] | apply sbs1; [exact HwE | exact Ea] |
                       apply seqs1; [exact HwE | apply unit_eq; [exact Ea' | exact Ea]] | exact EB].
    - apply eC_eq; [exact HwC |]. cbn [E]. exact (EE2 a' Ea'). }
  assert (HR' : tty (ctxC G) (C (tletbox Pe k kC A' B' a' b')) (Elc kC (Ec (inst1 B a)) (Ec (tletbox Pe k kC A' B' a' b'))))
    by (eapply T_conv; [exact HR | exact QT]).
  (* the substitutions extracting the box's components *)
  assert (Hsbs : forall x, tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) ->
                 sbs (scons (tSnd (C x)) (scons (tFst (C x)) tV)) (ctxC G) (ctxC (evar A k :: G))).
  { intros x Cx. cbn [ctxC]. apply sbs2; [exact HwC | eapply T_fst'; [apply HS, Cx | reflexivity] | eapply T_snd'; [apply HS, Cx | reflexivity]]. }
  assert (Caa' : teq (ctxC G) (C a) (C a') (SigEC k (Ec A))).
  { rewrite Ec_closed_e in Caa. unfold Elc in Caa at 1. eapply E_conv; [exact Caa | apply eq_fst_closedE; auto]. }
  assert (Hseqs : seqs (scons (tSnd (C a)) (scons (tFst (C a)) tV)) (scons (tSnd (C a')) (scons (tFst (C a')) tV))
                    (ctxC G) (ctxC (evar A k :: G))).
  { cbn [ctxC]. apply seqs2; [exact HwC | eapply C_fst'; [exact Caa' | reflexivity] | eapply C_snd'; [exact Caa' | reflexivity]]. }
  pose proof (lbC_code G A B a k kC q Hq1 HW VA Ea Ca VB) as LC.
  pose proof (lbC_val G A B a b k kC q (tFst (C a)) (tSnd (C a)) Hq1 HW VA Hc1 (Hfa a Ca)) as V1.
  pose proof (lbC_val G A B a b' k kC q (tFst (C a)) (tSnd (C a)) Hq1 HW VA Hc2 (Hfa a Ca)) as V2.
  assert (V3 : teq (ctxC G) (Ec (tletbox Pe k kC A B a b')) (Ec (tletbox Pe k kC A B a b)) (Ele kC (Ec (inst1 B a)))).
  { apply eC_eq; [exact HwC |]. cbn [E]. apply E_sym. exact EE1. }
  assert (QL : teq (ctxC G) (Ele kC (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a)))) (Ele kC (Ec (inst1 B a))) (tSort (TU (lvl kC))))
    by (apply eq_Ele; [exact HwC | exact LC]).
  pose proof (subst_eq _ _ _ _ _ _ HwC (Hsbs a Ca) Cbb) as H1.
  pose proof (func_ty _ _ _ _ _ _ HwC (Hsbs a Ca) (Hsbs a' Ca') Hseqs Cb') as H2.
  rewrite Elc_sub in H1, H2.
  fold (tinst2 (C b) (tFst (C a)) (tSnd (C a))) (tinst2 (C b') (tFst (C a)) (tSnd (C a))) (tinst2 (C b') (tFst (C a')) (tSnd (C a'))) in H1, H2.
  fold (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))) (tinst2 (Ec b) (tFst (C a)) (tSnd (C a)))
       (tinst2 (Ec b') (tFst (C a)) (tSnd (C a))) in H1, H2.
  split; [exact HL | split; [exact HR' |]].
  cbn [C]. unfold lbC.
  fold (tinst2 (C b) (tFst (C a)) (tSnd (C a))) (tinst2 (C b') (tFst (C a')) (tSnd (C a'))).
  eapply E_trans.
  - eapply E_conv; [exact H1 | apply eq_Elc; [exact HwC | exact LC | exact V1]].
  - eapply E_conv; [exact H2 | apply eq_Elc; [exact HwC | exact LC |]].
    eapply E_conv; [eapply E_trans; [eapply E_conv; [exact V2 | exact QL] | exact V3] | apply E_sym, QL].
Qed.

Lemma sr_cong_letbox G P A A' B B' a a' b b' k kC : Ptyeq G A A' k ->
  Ptyeq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' kC ->
  Ptmeq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  Ptmeq (evar A k :: G) b b' (boxinst P B) kC ->
  Ptmeq (lctx P G A k) (Syntax.wk b) (ren (Syntax.upr S) b) (Syntax.wk (boxinst P B)) kC ->
  Ptmeq (lctx P G A k) (Syntax.wk b') (ren (Syntax.upr S) b') (Syntax.wk (boxinst P B)) kC ->
  Ptmeq G (tletbox P k kC A B a b) (tletbox P k kC A' B' a' b') (inst1 B a) kC.
Proof.
  destruct P; [exact (sr_cong_letboxc G A A' B B' a a' b b' k kC) | exact (sr_cong_letboxE G A A' B B' a a' b b' k kC)].
Qed.

Lemma sr_cong_dummy G B B' i : haspred G Pe -> Ptyeq G B B' (kG i) -> Ptmeq G (tdummy B) (tdummy B') B (kG i).
Proof.
  intros Hp IH q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  destruct (IH q Hq HW) as (VB & _). pose proof HW as (HwE & _).
  split; [exact VB | split; [| intros; lia]]. cbn [E]. unfold Ele.
  split; [apply T_tt, HwE | split; [apply T_tt, HwE | apply E_refl, T_tt, HwE]].
Qed.

