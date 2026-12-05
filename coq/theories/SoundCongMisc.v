(** * Soundness of the remaining structural and congruence rules. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

(** ** Lowering to phase 1

    Restricting a context by [¶_c] at its base leaves the erased and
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

(** The code of the result of an erased [letbox], read off its body's type. *)
Lemma lb_ty_eq G A B a k i q : 1 <= q -> Pwfq q G -> Vty q G A k ->
  tty (ctxE G) (E a) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
  tty (ctxC G) (C a) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec a)) ->
  Vty q (evar (tclosed Pe k A) (kG (lvl k)) :: G) B (kG i) ->
  teq (ctxC G) (tinst2 (Elc (kG i) (Ec (boxinst Pe B)) tTt) (tFst (C a)) (tSnd (C a))) (Elc (kG i) (Ec (inst1 B a)) tTt) (tSort (TU i)).
Proof.
  intros Hq1 HW [EA CA] Ea Ca [EB _].
  pose proof HW as (HwE & HwC & _). specialize (HwC Hq1).
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  rewrite Ec_closed_e in Ca. unfold Elc in Ca at 1.
  assert (Ca' : tty (ctxC G) (C a) (SigEC k (Ec A))) by (eapply T_conv; [exact Ca | apply eq_fst_closedE; auto]).
  assert (Hf : tty (ctxC G) (tFst (C a)) (Ele k (Ec A))) by (eapply T_fst'; [exact Ca' | reflexivity]).
  assert (Hs : tty (ctxC G) (tSnd (C a)) (tinst (Elc k (twk (Ec A)) (tV 0)) (tFst (C a)))) by (eapply T_snd'; [exact Ca' | reflexivity]).
  unfold tinst2 at 1. rewrite Elc_sub. unfold Elc. fold (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G Pe k A HW (conj EA CA))) as (_ & HwCB & _). specialize (HwCB Hq1).
  cbn [ctxC kpred] in HwCB.
  assert (EcB : tty (ctxC (evar (tclosed Pe k A) (kG (lvl k)) :: G)) (Ec B) (codeTy (kG i))).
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
  assert (HE : teq (ctxC G) (tsubst σ (Ec B)) (tsubst σ' (Ec B)) (codeTy (kG i))).
  { rewrite <- (codeTy_sub σ). eapply func_ty; [exact HwC | | | | exact EcB].
    - apply sbs2; [exact HwC | unfold Ele; apply T_tt, HwC |]. rewrite inst_Elc_wk. unfold Elc.
      eapply T_conv; [exact Hpair | apply E_sym, eq_fst_closedE; auto].
    - apply sbs2; [exact HwC | exact Heca | exact HCa''].
    - apply seqs2; [exact HwC | apply unit_eq; [apply T_tt, HwC | exact Heca] |]. rewrite inst_Elc_wk. unfold Elc.
      eapply E_conv; [exact Heta | apply E_sym, eq_fst_closedE; auto]. }
  replace (tinst2 (Ec (boxinst Pe B)) (tFst (C a)) (tSnd (C a))) with (tsubst σ (Ec B)).
  + rewrite Ec_inst1. fold σ'. unfold tinst2. fold σ'. eapply C_fst'; [exact HE | reflexivity].
  + rewrite Ec_boxinst_e. unfold tinst2. rewrite tsubst_tsubst. apply tsubst_ext. subst σ. intros [|[|n]]; reflexivity.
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

Lemma sr_cong_letbox G P A B B' a a' b b' k i : Pisty G A k ->
  Ptyeq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' (kpred P i) ->
  Ptmeq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  Ptmeq (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  Ptmeq G (tletbox P B a b) (tletbox P B' a' b') (inst1 B a) (kpred P i).
Proof.
  intros IHA IHB IHa IHb q Hq HW.
  pose proof (IHA q Hq HW) as VA. pose proof VA as [EA CA].
  destruct (IHa q Hq HW) as (Vcl & (Ea & Ea' & Eaa) & Cas).
  pose proof (Pwfq_ext _ _ _ _ HW (Vty_closed q G P k A HW VA)) as HWB.
  destruct (IHB q Hq HWB) as (VB & _ & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as HWb.
  destruct (IHb q Hq HWb) as (Vbx & (Eb & Eb' & Ebb) & Cbs).
  pose proof HW as (HwE & HwC & _).
  split; [eapply Vty_inst1; [exact HW | apply Vty_closed; auto | exact VB | exact Ea | intros Hq1; apply (Cas Hq1)] |].
  split.
  { cbn [E]. destruct P; cbn [kpred]; unfold Ele; (split; [apply T_tt, HwE | split; [apply T_tt, HwE | apply E_refl, T_tt, HwE]]). }
  intros Hq1. specialize (HwC Hq1). destruct P; cbn [kpred].
  { cbn [C]. unfold Elc. split; [apply T_tt, HwC | split; [apply T_tt, HwC | apply E_refl, T_tt, HwC]]. }
  destruct (Cas Hq1) as (Ca & Ca' & Caa). destruct (Cbs Hq1) as (Cb & Cb' & Cbb).
  assert (HW1 : Pwfq 1 G) by (eapply Pwfq_mono; [exact Hq1 | exact HW]).
  assert (Hph : 1 <= ph G) by lia.
  pose proof (Vty_mono q 1 G A k Hq1 VA) as VA1.
  pose proof (Vty_mono q 1 _ B _ Hq1 VB) as VB1.
  assert (TBa : forall x, tty (ctxE G) (E x) (Ele (kG (lvl k)) (E (tclosed Pe k A))) ->
                tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) -> Tbody 1 G x (tclosed Pe k A) (kG (lvl k))).
  { intros x Hx Cx. split; [apply (Vty_mono q 1); auto | split; [exact Hx | split; [intros; exact Cx | intros; lia]]]. }
  assert (TBb : forall y, tty (ctxE (evar A k :: G)) (E y) (Ele (kG i) (E (boxinst Pe B))) ->
                tty (ctxC (evar A k :: G)) (C y) (Elc (kG i) (Ec (boxinst Pe B)) (Ec y)) -> Tbody 1 (evar A k :: G) y (boxinst Pe B) (kG i)).
  { intros y Hy Cy. split; [apply (Vty_mono q 1); auto | split; [exact Hy | split; [intros; exact Cy | intros; lia]]]. }
  pose proof (s_letbox_C G Pe A B a b k i 1 (le_n 1) Hph HW1 VA1 (TBa a Ea Ca) VB1 (TBb b Eb Cb)) as HL.
  pose proof (s_letbox_C G Pe A B a' b' k i 1 (le_n 1) Hph HW1 VA1 (TBa a' Ea' Ca') VB1 (TBb b' Eb' Cb')) as HR.
  (* the substitutions extracting the box's components *)
  assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
  assert (HS : forall x, tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) -> tty (ctxC G) (C x) (SigEC k (Ec A))).
  { intros x Cx. rewrite Ec_closed_e in Cx. unfold Elc in Cx at 1. eapply T_conv; [exact Cx | apply eq_fst_closedE; auto]. }
  assert (Hsbs : forall x, tty (ctxC G) (C x) (Elc (kG (lvl k)) (Ec (tclosed Pe k A)) (Ec x)) ->
                 sbs (scons (tSnd (C x)) (scons (tFst (C x)) tV)) (ctxC G) (ctxC (evar A k :: G))).
  { intros x Cx. cbn [ctxC]. apply sbs2; [exact HwC | eapply T_fst'; [apply HS, Cx | reflexivity] | eapply T_snd'; [apply HS, Cx | reflexivity]]. }
  assert (Caa' : teq (ctxC G) (C a) (C a') (SigEC k (Ec A))).
  { rewrite Ec_closed_e in Caa. unfold Elc in Caa at 1. eapply E_conv; [exact Caa | apply eq_fst_closedE; auto]. }
  assert (Hseqs : seqs (scons (tSnd (C a)) (scons (tFst (C a)) tV)) (scons (tSnd (C a')) (scons (tFst (C a')) tV))
                    (ctxC G) (ctxC (evar A k :: G))).
  { cbn [ctxC]. apply seqs2; [exact HwC | eapply C_fst'; [exact Caa' | reflexivity] | eapply C_snd'; [exact Caa' | reflexivity]]. }
  pose proof (Pwfq_ext _ _ _ _ HW VA) as (_ & HwC1 & _). specialize (HwC1 Hq1).
  (* the code of the body's type, as a function of the box *)
  assert (HM : tty (ctxC (evar A k :: G)) (Elc (kG i) (Ec (boxinst Pe B)) tTt) (tSort (TU i))).
  { assert (H0 : tty (ctxC (evar A k :: G)) (Ec (boxinst Pe B)) (codeTy (kG i))) by (apply (eC_code (evar A k :: G)); [exact HwC1 | exact (proj1 Vbx)]).
    unfold Elc. eapply T_fst'; [exact H0 | reflexivity]. }
  pose proof (func_ty _ _ _ _ _ _ HwC (Hsbs a Ca) (Hsbs a' Ca') Hseqs HM) as Hfun. cbn [tsubst] in Hfun.
  pose proof (lb_ty_eq G A B a k i q Hq1 HW VA Ea Ca VB) as La.
  pose proof (lb_ty_eq G A B a' k i q Hq1 HW VA Ea' Ca' VB) as La'.
  split; [exact HL | split].
  - eapply T_conv; [exact HR |]. eapply E_trans; [apply E_sym, La' |]. eapply E_trans; [apply E_sym, Hfun | exact La].
  - cbn [C]. unfold lbC. fold (tinst2 (C b) (tFst (C a)) (tSnd (C a))) (tinst2 (C b') (tFst (C a')) (tSnd (C a'))).
    eapply E_conv; [| exact La]. eapply E_trans.
    + exact (subst_eq _ _ _ _ _ _ HwC (Hsbs a Ca) Cbb).
    + exact (func_ty _ _ _ _ _ _ HwC (Hsbs a Ca) (Hsbs a' Ca') Hseqs Cb').
Qed.

Lemma sr_cong_ext G P A A' a a' k : Ptmeq G A A' (tsort k) (usort k) -> Ptmeq (erestr P :: G) a a' A k ->
  Ptmeq G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof.
  intros IH1 IH2 q Hq HW. destruct (code_eqs q G A A' k Hq HW IH1) as (EA & EA' & EAA & HC).
  destruct (IH2 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (Ea & Ea' & Eaa) & _).
  pose proof HW as (HwE & HwC & _).
  assert (Ea'2 : tty (ctxE G) (E a') (Ele k (E A'))) by (eapply T_conv; [exact Ea' | apply eq_Ele; auto]).
  assert (HCa : 1 <= q -> P = Pc -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a)) /\ tty (ctxC G) (C a') (Elc k (Ec A) (Ec a')) /\
                                     teq (ctxC G) (C a) (C a') (Elc k (Ec A) (Ec a))).
  { intros Hq1 ->. destruct (IH2 1 (ph_restrc G q Hq1 Hq) (Pwfq_restrc q G Hq1 HW)) as (_ & _ & Cs). exact (Cs (le_n 1)). }
  apply s_code_eq; [exact HW | apply ext_E_ty; auto | apply ext_E_ty; auto | |].
  - destruct P; cbn [E kpred codeTy]; [apply E_refl, T_tt, HwE |]. fold (extE k (E A) (E a)) (extE k (E A') (E a')).
    destruct (gen_ctx1 _ k HwE) as [H1 Hv].
    assert (H2 : twf (Ele k (tV 0) :: codeTy k :: ctxE G)) by (apply twf_extE; auto).
    assert (Hv1 : tty (Ele k (tV 0) :: codeTy k :: ctxE G) (tV 1) (codeTy k))
      by (eapply T_var'; [exact H2 | cbn; unfold twk; rewrite !codeTy_ren; reflexivity]).
    assert (Hv0 : tty (Ele k (tV 0) :: codeTy k :: ctxE G) (tV 0) (Ele k (tV 1)))
      by (eapply T_var'; [exact H2 | cbn; unfold twk; rewrite Ele_ren; reflexivity]).
    assert (Hi : forall x y, tty (ctxE G) y (Ele k x) -> tty (ctxE G) y (tinst (Ele k (tV 0)) x))
      by (intros x y Hy; unfold tinst; rewrite Ele_sub; exact Hy).
    pose proof (func2 _ _ _ _ _ _ _ _ _ HwE (ty_extE _ k (tV 1) (tV 0) H2 Hv1 Hv0) EA EA' EAA (Hi _ _ Ea) (Hi _ _ Ea'2)
                  ltac:(unfold tinst; rewrite Ele_sub; exact Eaa)) as H.
    replace (tinst2 (extE k (tV 1) (tV 0)) (E A) (E a)) with (extE k (E A) (E a)) in H by (destruct k; reflexivity).
    replace (tinst2 (extE k (tV 1) (tV 0)) (E A') (E a')) with (extE k (E A') (E a')) in H by (destruct k; reflexivity).
    exact H.
  - intros Hq1. destruct (HC Hq1) as (CA & CA' & CAA). specialize (HwC Hq1).
    assert (EcAA : teq (ctxC G) (Ec A) (Ec A') (codeTy k)) by (apply eC_eqcode; auto).
    split; [apply ext_C_ty; auto; intros HP; apply (HCa Hq1 HP) |].
    split.
    { apply ext_C_ty; auto. intros HP. destruct (HCa Hq1 HP) as (_ & Ca' & _).
      eapply T_conv; [exact Ca' | apply eq_Elc; [exact HwC | exact EcAA | apply E_refl, eC_ty; auto]]. }
    destruct P; cbn [C kpred PredTy].
    + destruct (HCa Hq1 eq_refl) as (_ & _ & Caa). eapply (eq_Elv _ _ (Ec A)); [exact CAA | apply eC_eq; auto | exact Caa].
    + rewrite Ec_ext_e. cbn [PredTy].
      assert (EcA : tty (ctxC G) (Ec A) (codeTy k)) by (apply eC_code; auto).
      assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
      assert (HF : tty (ctxC G) (tFst (extE k (Ec A) (Ec a))) (tSort (TU (lvl k)))).
      { eapply T_fst'; [apply ty_extE; auto | reflexivity]. }
      apply (C_lam _ _ _ _ _ (TU (lvl k))); [exact HF |].
      assert (HG1 : twf (tFst (extE k (Ec A) (Ec a)) :: ctxC G)) by (eapply twf_cons; [exact HwC | exact HF]).
      eapply (eq_Elv _ _ (twk (Ec A))).
      * eapply E_wk'; [exact CAA | exact HF | unfold twk; rewrite PredTy_ren; reflexivity].
      * eapply E_wk'; [apply eC_eq; [exact HwC | exact Eaa] | exact HF | unfold twk; rewrite Ele_ren; reflexivity].
      * apply E_refl. eapply T_conv; [eapply T_var'; [exact HG1 | reflexivity] |].
        replace (Elc k (twk (Ec A)) (twk (Ec a))) with (twk (Elc k (Ec A) (Ec a))) by (unfold twk; rewrite Elc_ren; reflexivity).
        eapply E_wk'; [apply eq_fst_extE; auto | exact HF | reflexivity].
Qed.

Lemma sr_cong_inS G P A a a' b k : Ptmeq G a a' A k -> Ptmeq (erestr P :: G) a b A k ->
  Ptmeq G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Proof.
  intros IHaa IHab.
  pose proof (s_eq_trans _ _ _ _ _ _ (s_eq_sym _ _ _ _ _ (s_eq_wkr _ P _ _ _ _ IHaa)) IHab) as IHa'b.
  destruct (lowT [] G a a' A k IHaa) as [La La'].
  pose proof (s_inS (erestr Pc :: G) P A a b k La (lowE [erestr P] G a b A k IHab)) as HL.
  pose proof (s_inS (erestr Pc :: G) P A a' b k La' (lowE [erestr P] G a' b A k IHa'b)) as HR.
  apply mk_Ptmeq; [| exact HL | exact HR | |].
  - intros q Hq HW. destruct (IHaa q Hq HW) as (VA & _).
    destruct (IHab 0 (ph_restr_0 P G) (Pwfq_restr0 q P G HW)) as (_ & (_ & Eb & _) & _).
    apply Vty_ext; auto. intros Hq2 HP. subst P.
    destruct (IHab 1 (ph_restrc G q ltac:(lia) Hq) (Pwfq_restrc q G ltac:(lia) HW)) as (_ & _ & Cs).
    destruct (Cs (le_n 1)) as (_ & Cb & _). exact Cb.
  - intros q Hq HW. pose proof HW as (HwE & _). destruct P; cbn [E kpred]; unfold Ele; apply E_refl, T_tt, HwE.
  - intros q Hq HW Hq1. pose proof HW as (HwE & HwC & _). destruct P; cbn [C kpred]; [unfold Elc; apply E_refl, T_tt, HwC; exact Hq1 |].
    destruct (IHaa q Hq HW) as (VA & (Ea & _ & _) & Cs). destruct (Cs Hq1) as (_ & _ & Caa). pose proof VA as [EA _].
    destruct (IHab 0 (ph_restr_0 Pe G) (Pwfq_restr0 q Pe G HW)) as (_ & (_ & Eb & Eab) & _).
    specialize (HwC Hq1).
    rewrite Ec_ext_e. unfold Elc at 1. eapply E_conv; [| apply E_sym, eq_fst_extE; [auto | apply eC_code; auto | apply eC_ty; auto]].
    eapply E_conv; [exact Caa | eapply convC; eauto].
Qed.

Lemma sr_cong_dummy G B B' i : haspred G Pe -> Ptyeq G B B' (kG i) -> Ptmeq G (tdummy B) (tdummy B') B (kG i).
Proof.
  intros Hp IH q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  destruct (IH q Hq HW) as (VB & _). pose proof HW as (HwE & _).
  split; [exact VB | split; [| intros; lia]]. cbn [E]. unfold Ele.
  split; [apply T_tt, HwE | split; [apply T_tt, HwE | apply E_refl, T_tt, HwE]].
Qed.

