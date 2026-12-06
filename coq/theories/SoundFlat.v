(** * Soundness: the cohesive modalities ♭ and ♯. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NSubst TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongFall SoundCongJ SoundCongMisc SoundCongFun SoundUnit SoundSig SoundSum SoundSumCase SoundCoe SoundExists.

(** ** Soundness of ♭ and ♯

    The translation is the structural model: ♭ and ♯ are the identity in
    every layer, locks are erased from translated contexts, crisp
    variables translate like ordinary ones, and [let u♭ ≔ M in N] is the
    substitution [N[M/u]]. So most cases are the existing ones up to
    conversion of the translations. *)

(** *** Translation-equal terms *)

Lemma Ptyp_tr G t t' A A' k : E t = E t' -> C t = C t' -> V t = V t' -> E A = E A' -> C A = C A' ->
  Ptyp G t A k -> Ptyp G t' A' k.
Proof.
  intros e1 c1 v1 e2 c2 H. unfold Ptyp, Tbody, Vty, Ec, Ev, Cv in *.
  rewrite <- e1, <- c1, <- v1, <- e2, <- c2. exact H.
Qed.

Lemma Ptmeq_tr G t u t' u' A A' k : E t = E t' -> C t = C t' -> E u = E u' -> C u = C u' ->
  E A = E A' -> C A = C A' -> Ptmeq G t u A k -> Ptmeq G t' u' A' k.
Proof.
  intros e1 c1 e2 c2 e3 c3 H. unfold Ptmeq, Vty, Ec in *.
  rewrite <- e1, <- c1, <- e2, <- c2, <- e3, <- c3. exact H.
Qed.

Lemma Pisty_tr G A A' k : E A = E A' -> C A = C A' -> Pisty G A k -> Pisty G A' k.
Proof. intros e c H. unfold Pisty, Vty, Ec in *. rewrite <- e, <- c. exact H. Qed.

(** [let] is substitution. *)
Lemma E_flet kC k A X M N : E (tflet kC k A X M N) = E (inst1 N M). Proof. rewrite E_sgE. reflexivity. Qed.
Lemma C_flet kC k A X M N : C (tflet kC k A X M N) = C (inst1 N M). Proof. rewrite C_sgC. reflexivity. Qed.
Lemma V_flet kC k A X M N : V (tflet kC k A X M N) = V (inst1 N M). Proof. rewrite V_sgV. reflexivity. Qed.

(** Substituting [a♭] or [a] is the same. *)
Lemma E_inst_fint X a : E (inst1 X (tfint a)) = E (inst1 X a). Proof. rewrite !E_sgE. reflexivity. Qed.
Lemma C_inst_fint X a : C (inst1 X (tfint a)) = C (inst1 X a). Proof. rewrite !C_sgC. reflexivity. Qed.
Lemma V_inst_fint X a : V (inst1 X (tfint a)) = V (inst1 X a). Proof. rewrite !V_sgV. reflexivity. Qed.

(** The motive at [u♭] is the motive. *)
Lemma E_flatinst X : E (flatinst X) = E X.
Proof.
  unfold flatinst. rewrite E_subst. apply tsubst_id_ext. intros [|n]; reflexivity.
Qed.

Lemma s2_flat m : s2 (scons (tfint (tvar 0)) (fun n => tvar (S n))) m = tV m.
Proof.
  destruct (split2 m) as [n [-> | ->]].
  - rewrite s2_even. destruct n; cbn; reflexivity.
  - rewrite s2_odd. destruct n; cbn; reflexivity.
Qed.

Lemma C_flatinst X : C (flatinst X) = C X.
Proof. unfold flatinst. rewrite C_subst. apply tsubst_id_ext. apply s2_flat. Qed.

(** *** Two-sided substitution of equal terms *)

Lemma sr_subst2 G A k t t' T kT a a' : Pisty G A k -> Pisty (evar A k :: G) T kT ->
  Ptmeq (evar A k :: G) t t' T kT -> Ptmeq G a a' A k ->
  Ptmeq G (inst1 t a) (inst1 t' a') (inst1 T a) kT.
Proof.
  intros IHA IHT IHt IHa q Hq HW.
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as HW1.
  pose proof (IHT q Hq HW1) as VT.
  destruct (IHt q Hq HW1) as (_ & (Et & Et' & Ett) & Cts).
  destruct (IHa q Hq HW) as (_ & (Ea & Ea' & Eaa) & Cas).
  pose proof HW as (HwE & HwC & _).
  pose proof VA as [EA CA]. pose proof VT as [ET CT].
  split; [eapply Vty_inst1; eauto; intros Hq1; apply (Cas Hq1) |].
  (* erased layer *)
  pose proof (sbs_sgE G A k a HwE Ea) as Sa. pose proof (sbs_sgE G A k a' HwE Ea') as Sa'.
  assert (Qaa : seqs (sgE a) (sgE a') (ctxE G) (ctxE (evar A k :: G))).
  { cbn [ctxE]. apply seqs_scons; [apply seqs_id, HwE | rewrite tsubst_id; exact Eaa]. }
  assert (HTa : teq (ctxE G) (Ele kT (E (inst1 T a'))) (Ele kT (E (inst1 T a))) (tSort (TU (lvl kT)))).
  { apply eq_Ele; [exact HwE | eapply eq_inst1_E; eauto; apply E_sym, Eaa]. }
  split.
  { rewrite !E_sgE. split; [|split].
    - rewrite <- Ele_sub. exact (subst_ty _ _ _ _ _ HwE Sa Et).
    - rewrite <- !E_sgE. eapply T_conv; [| exact HTa]. rewrite !E_sgE, <- Ele_sub. exact (subst_ty _ _ _ _ _ HwE Sa' Et').
    - rewrite <- Ele_sub. eapply E_trans; [exact (subst_eq _ _ _ _ _ _ HwE Sa Ett) |].
      exact (func_ty _ _ _ _ _ _ HwE Sa Sa' Qaa Et'). }
  (* contracted layer *)
  intros Hq1. specialize (HwC Hq1). destruct (Cts Hq1) as (Ct & Ct' & Ctt). destruct (Cas Hq1) as (Ca & Ca' & Caa).
  assert (Eca : tty (ctxC G) (Ec a) (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Eca' : tty (ctxC G) (Ec a') (Ele k (Ec A))) by (apply eC_ty; auto).
  assert (Ecaa : teq (ctxC G) (Ec a) (Ec a') (Ele k (Ec A))) by (apply eC_eq; auto).
  pose proof (sbs_sgC G A k a HwC Eca Ca) as SCa. pose proof (sbs_sgC G A k a' HwC Eca' Ca') as SCa'.
  assert (QCa : seqs (sgC a) (sgC a') (ctxC G) (ctxC (evar A k :: G))).
  { cbn [ctxC]. apply seqs_scons; [apply seqs_scons; [apply seqs_id, HwC | rewrite tsubst_id; exact Ecaa] |].
    change (tsubst (scons (Ec a) tV) (Elc k (twk (Ec A)) (tV 0))) with (tinst (Elc k (twk (Ec A)) (tV 0)) (Ec a)).
    rewrite inst_Elc_wk. exact Caa. }
  (* the erased layer of [t[a]], [t'[a]] and [t'[a']], embedded *)
  assert (EcT : teq (ctxC G) (Ec (inst1 T a')) (Ec (inst1 T a)) (codeTy kT)).
  { unfold Ec. rewrite <- (codeTy_ren ece). apply (proj2 (embC G HwC)). eapply eq_inst1_E; eauto. apply E_sym, Eaa. }
  assert (Ett1 : teq (ctxC G) (Ec (inst1 t a)) (Ec (inst1 t' a')) (Ele kT (Ec (inst1 T a)))).
  { apply eC_eq; [exact HwC |]. rewrite !E_sgE, <- Ele_sub. eapply E_trans; [exact (subst_eq _ _ _ _ _ _ HwE Sa Ett) |].
    exact (func_ty _ _ _ _ _ _ HwE Sa Sa' Qaa Et'). }
  assert (Ett2 : teq (ctxC G) (Ec (inst1 t a)) (Ec (inst1 t' a)) (Ele kT (Ec (inst1 T a)))).
  { apply eC_eq; [exact HwC |]. rewrite !E_sgE, <- Ele_sub. exact (subst_eq _ _ _ _ _ _ HwE Sa Ett). }
  assert (Ett3 : tty (ctxC G) (Ec (inst1 t' a')) (Ele kT (Ec (inst1 T a')))).
  { apply eC_ty; [exact HwC |]. rewrite !E_sgE, <- Ele_sub. exact (subst_ty _ _ _ _ _ HwE Sa' Et'). }
  split; [|split].
  - rewrite C_sgC, !Ec_sgC, <- Elc_sub. exact (subst_ty _ _ _ _ _ HwC SCa Ct).
  - eapply T_conv; [| apply eq_Elc; [exact HwC | exact EcT | apply E_refl, Ett3]].
    rewrite C_sgC, !Ec_sgC, <- Elc_sub. exact (subst_ty _ _ _ _ _ HwC SCa' Ct').
  - eapply E_trans.
    + rewrite !C_sgC, !Ec_sgC, <- Elc_sub. exact (subst_eq _ _ _ _ _ _ HwC SCa Ctt).
    + eapply E_conv; [| apply eq_Elc; [exact HwC | apply E_refl, eC_code; [exact HwC | ] | apply E_sym, Ett2]].
      * rewrite !C_sgC. rewrite !Ec_sgC, <- Elc_sub. exact (func_ty _ _ _ _ _ _ HwC SCa SCa' QCa Ct').
      * rewrite E_sgE. rewrite <- (codeTy_sub (sgE a) kT). exact (subst_ty _ _ _ _ _ HwE Sa ET).
Qed.

(** *** Contexts *)

Lemma s_wf_crisp G A k : Pwf G -> Pisty (elock Mflat :: G) A k -> Pwf (ecrisp A k :: G).
Proof. exact (s_wf_var G A k). Qed.

Lemma s_wf_lock G m : Pwf G -> Pwf (elock m :: G).
Proof. exact (fun H => H). Qed.

(** *** Crisp substitution *)

Lemma sr_isty_csubst G A k B k' a : Pisty (ecrisp A k :: G) B k' -> Ptyp (elock Mflat :: G) a A k -> Pisty G (inst1 B a) k'.
Proof. exact (sr_isty_subst G A k B k' a). Qed.
Lemma sr_ty_csubst G A k t B k' a : Ptyp (ecrisp A k :: G) t B k' -> Ptyp (elock Mflat :: G) a A k ->
  Ptyp G (inst1 t a) (inst1 B a) k'.
Proof. exact (sr_ty_subst G A k t B k' a). Qed.
Lemma sr_tyeq_csubst G A k B B' k' a : Ptyeq (ecrisp A k :: G) B B' k' -> Ptyp (elock Mflat :: G) a A k ->
  Ptyeq G (inst1 B a) (inst1 B' a) k'.
Proof. exact (sr_tyeq_subst G A k B B' k' a). Qed.
Lemma sr_eq_csubst G A k t u B k' a : Ptmeq (ecrisp A k :: G) t u B k' -> Ptyp (elock Mflat :: G) a A k ->
  Ptmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof. exact (sr_eq_subst G A k t u B k' a). Qed.

(** *** Formers *)

Lemma s_flatform G A k : Ptyp (elock Mflat :: G) A (Syntax.tsort k) (usort k) ->
  Ptyp G (tflat k A) (Syntax.tsort k) (usort k).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & HA & HC & _). pose proof (code_of q G A k HW HA) as EA.
  apply s_code; [exact HW | exact EA | intros Hq1; exact (pred_of q G A k HW Hq1 EA (HC Hq1)) | reflexivity].
Qed.

Lemma s_sharpform G A k : Ptyp G A (Syntax.tsort k) (usort k) -> Ptyp G (tsharp k A) (Syntax.tsort k) (usort k).
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (_ & HA & HC & _). pose proof (code_of q G A k HW HA) as EA.
  apply s_code; [exact HW | exact EA | intros Hq1; exact (pred_of q G A k HW Hq1 EA (HC Hq1)) | reflexivity].
Qed.

Lemma s_fint G A a k : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) a A k -> Ptyp G (tfint a) (tflat k A) k.
Proof. intros _ H. exact H. Qed.

Lemma s_sint G A a k : Pisty G A k -> Ptyp (elock Msharp :: G) a A k -> Ptyp G (tsint a) (tsharp k A) k.
Proof. intros _ H. exact H. Qed.

Lemma s_sel G A M k : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) M (tsharp k A) k -> Ptyp G (tsel M) A k.
Proof. intros _ H. exact H. Qed.

Lemma s_flet G A C0 M N k kC : Pisty (elock Mflat :: G) A k -> Pisty (evar (tflat k A) k :: G) C0 kC ->
  Ptyp G M (tflat k A) k -> Ptyp (ecrisp A k :: G) N (flatinst C0) kC ->
  Ptyp G (tflet kC k A C0 M N) (inst1 C0 M) kC.
Proof.
  intros _ _ HM HN. pose proof (sr_ty_subst G A k N (flatinst C0) kC M HN HM) as H.
  rewrite inst1_flatinst in H.
  exact (Ptyp_tr _ _ _ _ _ _ (Logic.eq_sym (E_flet kC k A C0 M N)) (Logic.eq_sym (C_flet kC k A C0 M N)) (Logic.eq_sym (V_flet kC k A C0 M N))
           (E_inst_fint C0 M) (C_inst_fint C0 M) H).
Qed.

(** *** Computation *)

Lemma s_flat_beta G A C0 a N k kC : Pisty (elock Mflat :: G) A k -> Pisty (evar (tflat k A) k :: G) C0 kC ->
  Ptyp (elock Mflat :: G) a A k -> Ptyp (ecrisp A k :: G) N (flatinst C0) kC ->
  Ptmeq G (tflet kC k A C0 (tfint a) N) (inst1 N a) (inst1 C0 (tfint a)) kC.
Proof.
  intros _ _ Ha HN. pose proof (sr_ty_subst G A k N (flatinst C0) kC a HN Ha) as H.
  rewrite inst1_flatinst in H. pose proof (s_eq_refl _ _ _ _ H) as R.
  refine (Ptmeq_tr _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl R).
  - rewrite E_flet, E_inst_fint. reflexivity.
  - rewrite C_flet, C_inst_fint. reflexivity.
Qed.

Lemma s_sharp_beta G A a k : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) a A k ->
  Ptmeq G (tsel (tsint a)) a A k.
Proof. intros _ H. exact (s_eq_refl G a A k H). Qed.

Lemma s_sharp_eta G A M k : Pisty G A k -> Ptyp G M (tsharp k A) k -> Ptmeq G M (tsint (tsel M)) (tsharp k A) k.
Proof. intros _ H. exact (s_eq_refl G M (tsharp k A) k H). Qed.

(** *** Congruences *)

Lemma sr_cong_flat G A A' k : Ptmeq (elock Mflat :: G) A A' (Syntax.tsort k) (usort k) ->
  Ptmeq G (tflat k A) (tflat k A') (Syntax.tsort k) (usort k).
Proof. exact (fun H => H). Qed.

Lemma sr_cong_sharp G A A' k : Ptmeq G A A' (Syntax.tsort k) (usort k) ->
  Ptmeq G (tsharp k A) (tsharp k A') (Syntax.tsort k) (usort k).
Proof. exact (fun H => H). Qed.

Lemma sr_cong_fint G A a a' k : Pisty (elock Mflat :: G) A k -> Ptmeq (elock Mflat :: G) a a' A k ->
  Ptmeq G (tfint a) (tfint a') (tflat k A) k.
Proof. intros _ H. exact H. Qed.

Lemma sr_cong_sint G A a a' k : Pisty G A k -> Ptmeq (elock Msharp :: G) a a' A k ->
  Ptmeq G (tsint a) (tsint a') (tsharp k A) k.
Proof. intros _ H. exact H. Qed.

Lemma sr_cong_sel G A M M' k : Pisty (elock Mflat :: G) A k -> Ptmeq (elock Mflat :: G) M M' (tsharp k A) k ->
  Ptmeq G (tsel M) (tsel M') A k.
Proof. intros _ H. exact H. Qed.

Lemma sr_cong_flet G A A' C0 C' M M' N N' k kC : Pisty (elock Mflat :: G) A k ->
  Ptyeq (elock Mflat :: G) A A' k -> Ptyeq (evar (tflat k A) k :: G) C0 C' kC -> Ptmeq G M M' (tflat k A) k ->
  Ptmeq (ecrisp A k :: G) N N' (flatinst C0) kC ->
  Ptmeq G (tflet kC k A C0 M N) (tflet kC k A' C' M' N') (inst1 C0 M) kC.
Proof.
  intros IHA _ IHC IHM IHN.
  assert (IHT : Pisty (evar A k :: G) (flatinst C0) kC).
  { apply (Pisty_tr _ C0); [symmetry; apply E_flatinst | symmetry; apply C_flatinst |].
    exact (tyeq_isty1 _ _ _ _ IHC). }
  pose proof (sr_subst2 G A k N N' (flatinst C0) kC M M' IHA IHT IHN IHM) as H.
  rewrite inst1_flatinst in H.
  refine (Ptmeq_tr _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - symmetry. apply E_flet.
  - symmetry. apply C_flet.
  - symmetry. apply E_flet.
  - symmetry. apply C_flet.
  - apply E_inst_fint.
  - apply C_inst_fint.
Qed.

(** *** Rules restricted to crisp data: instances of the old ones *)

Lemma s_Hc_flat G A a b e k : Pisty (elock Mflat :: G) A k ->
  Ptyp (elock Mflat :: G) a A k -> Ptyp (elock Mflat :: G) b A k ->
  Ptyp G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  Ptyp G (tH Pc k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ Ha Hb He. exact (s_Hc G A a b e k Ha Hb He). Qed.

Lemma s_He_flat G A a b e k : haspred G Pc -> Pisty (elock Mflat :: G) A k ->
  Ptyp (elock Mflat :: G) a A k -> Ptyp (elock Mflat :: G) b A k ->
  Ptyp G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  Ptyp G (tH Pe k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Hp _ Ha Hb He. exact (s_He G A a b e k Hp Ha Hb He). Qed.

Lemma sr_cong_Hc_flat G A a a' b e e' k : Pisty (elock Mflat :: G) A k ->
  Ptyp (elock Mflat :: G) a A k -> Ptyp (elock Mflat :: G) b A k -> Ptmeq (elock Mflat :: G) a a' A k ->
  Ptmeq G e e' (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  Ptmeq G (tH Pc k a e) (tH Pc k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ Ha Hb Haa He. exact (sr_cong_Hc G A a a' b e e' k Ha Hb Haa He). Qed.

Lemma sr_cong_He_flat G A a a' b e e' k : haspred G Pc -> Pisty (elock Mflat :: G) A k ->
  Ptyp (elock Mflat :: G) a A k -> Ptyp (elock Mflat :: G) b A k -> Ptmeq (elock Mflat :: G) a a' A k ->
  Ptmeq G e e' (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  Ptmeq G (tH Pe k a e) (tH Pe k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Hp _ Ha Hb Haa He. exact (sr_cong_He G A a a' b e e' k Hp Ha Hb Haa He). Qed.

Lemma s_H_beta_flat G P A a k : Ptyp (elock Mflat :: G) a A k ->
  Ptyp G (tH P k a (trefl k (tfint (tbox P a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
  Ptmeq G (tH P k a (trefl k (tfint (tbox P a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)).
Proof. intros Ha H. exact (s_H_beta G P A a k Ha H). Qed.

Lemma s_H_beta_refl_flat G P A a b x k : Ptyp (elock Mflat :: G) a A k ->
  Ptyp G (tH P k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  Ptyp G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  Ptmeq G (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Ha H1 H2. exact (s_H_beta_refl G P A a b x k Ha H1 H2). Qed.

