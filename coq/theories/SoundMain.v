(** * The soundness theorem: assembly of the cases. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NSubst TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongFall SoundCongJ SoundCongMisc SoundCongFun SoundUnit SoundSig SoundSum SoundSumCase.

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

Lemma s_extform_flat G P A a k : Ptyp (elock Mflat :: G) A (Syntax.tsort k) (usort k) ->
  Ptyp (erestr P :: elock Mflat :: G) a A k ->
  Ptyp G (text P k A a) (Syntax.tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. intros H1 H2. exact (s_extform G P A a k H1 H2). Qed.

Lemma s_inS_flat G P A a b k : Ptyp G a A k -> Ptmeq (erestr P :: G) a b A k ->
  Pisty (elock Mflat :: G) A k -> Ptyp (erestr P :: elock Mflat :: G) b A k ->
  Ptyp G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof. intros H1 H2 _ _. exact (s_inS G P A a b k H1 H2). Qed.

Lemma sr_cong_ext_flat G P A A' a a' k : Ptmeq (elock Mflat :: G) A A' (tsort k) (usort k) ->
  Ptmeq (erestr P :: elock Mflat :: G) a a' A k ->
  Ptmeq G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Proof. intros H1 H2. exact (sr_cong_ext G P A A' a a' k H1 H2). Qed.

Lemma sr_cong_inS_flat G P A a a' b k : Ptmeq G a a' A k -> Ptmeq (erestr P :: G) a b A k ->
  Pisty (elock Mflat :: G) A k -> Ptyp (erestr P :: elock Mflat :: G) b A k ->
  Ptmeq G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Proof. intros H1 H2 _ _. exact (sr_cong_inS G P A a a' b k H1 H2). Qed.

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

(** ** The theorem *)

Theorem soundness :
  (forall G, wf G -> Pwf G) /\
  (forall G A k, isty G A k -> Pisty G A k) /\
  (forall G t A k, typ G t A k -> Ptyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ptyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ptmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  (* wf *)
  - apply s_wf_nil.
  - eapply s_wf_var; eassumption.
  - eapply s_wf_restr; eassumption.
  - eapply s_wf_crisp; eassumption.
  - eapply s_wf_lock; eassumption.
  (* isty *)
  - eapply s_decode; eassumption.
  - eapply s_decode_erased; eassumption.
  - eapply sr_isty_wk; eassumption.
  - eapply s_isty_wkr; eassumption.
  - eapply sr_isty_discharge; eassumption.
  - eapply sr_isty_subst; eassumption.
  - eapply sr_isty_csubst; eassumption.
  (* typ *)
  - eapply s_var; eassumption.
  - eapply s_conv; eassumption.
  - eapply s_wk; eassumption.
  - eapply s_wkr; eassumption.
  - eapply s_discharge; eassumption.
  - apply (s_sortform G (kT i)); assumption.
  - apply (s_sortform G (kG i)); assumption.
  - apply (s_sortform G kP); assumption.
  - exact (s_cumul G A (kT i) H).
  - exact (s_cumul G A (kG i) H).
  - exact (s_lift G t A (kT i) H).
  - exact (s_lift G t A (kG i) H).
  - exact (s_lower G t A (kT i) H H0).
  - exact (s_lower G t A (kG i) H H0).
  - eapply s_piform; eassumption.
  - eapply s_lam; eassumption.
  - eapply s_app; eassumption.
  - eapply s_unitform; eassumption.
  - eapply s_star; eassumption.
  - eapply s_emptyform; eassumption.
  - eapply s_exfalso; eassumption.
  - eapply s_idform; eassumption.
  - eapply s_refl; eassumption.
  - eapply s_J; eassumption.
  - eapply s_Hc_flat; eassumption.
  - eapply s_He_flat; eassumption.
  - eapply s_openform; eassumption.
  - eapply s_box; eassumption.
  - eapply s_unbox; eassumption.
  - eapply s_closedform; eassumption.
  - eapply s_cbox; eassumption.
  - eapply s_letbox; eassumption.
  - eapply s_extform_flat; eassumption.
  - eapply s_inS_flat; eassumption.
  - eapply s_outS; eassumption.
  - eapply s_dummy; eassumption.
  - eapply s_fallform; eassumption.
  - eapply s_Lam; eassumption.
  - eapply s_inst; eassumption.
  - eapply sr_unitTform; eassumption.
  - eapply sr_starT; eassumption.
  - eapply sr_sigform; eassumption.
  - eapply sr_pair; eassumption.
  - eapply sr_fst; eassumption.
  - eapply sr_snd; eassumption.
  - eapply sr_sumform; eassumption.
  - eapply sr_inl; eassumption.
  - eapply sr_inr; eassumption.
  - eapply sr_case; eassumption.
  - eapply s_flatform; eassumption.
  - eapply s_fint; eassumption.
  - eapply s_flet; eassumption.
  - eapply s_sharpform; eassumption.
  - eapply s_sint; eassumption.
  - eapply s_sel; eassumption.
  - eapply sr_ty_subst; eassumption.
  - eapply sr_ty_csubst; eassumption.
  (* tyeq *)
  - eapply s_tyeq_decode; eassumption.
  - eapply s_tyeq_decode_erased; eassumption.
  - eapply s_tyeq_refl; eassumption.
  - eapply s_tyeq_sym; eassumption.
  - eapply s_tyeq_trans; eassumption.
  - eapply s_tyeq_wkr; eassumption.
  - eapply s_tyeq_discharge; eassumption.
  - eapply sr_tyeq_wk; eassumption.
  - eapply sr_tyeq_subst; eassumption.
  - eapply sr_tyeq_csubst; eassumption.
  - eapply s_eq_refl; eassumption.
  - eapply s_eq_sym; eassumption.
  - eapply s_eq_trans; eassumption.
  - eapply s_eq_conv; eassumption.
  - eapply s_eq_wk; eassumption.
  - eapply s_eq_wkr; eassumption.
  - eapply s_eq_discharge; eassumption.
  - exact (s_eq_cumul G A B (kT i) H).
  - exact (s_eq_cumul G A B (kG i) H).
  - exact (s_eq_lift G a b A (kT i) H).
  - exact (s_eq_lift G a b A (kG i) H).
  - exact (s_eq_lower G a b A (kT i) H H0).
  - exact (s_eq_lower G a b A (kG i) H H0).
  - (* eq_structural *) match goal with H : Ptmeq (elock Msharp :: _) _ _ _ _ |- _ => exact H end.
  - (* eq_contracted_sharp *) eapply s_eq_contracted; eassumption.
  - eapply s_prop_irr; eassumption.
  - eapply s_ghost_irr; eassumption.
  - eapply s_pi_beta; eassumption.
  - eapply s_pi_eta; eassumption.
  - eapply s_J_beta; eassumption.
  - eapply s_H_beta_flat; eassumption.
  - eapply s_J_beta_refl; eassumption.
  - eapply s_H_beta_refl_flat; eassumption.
  - eapply s_open_beta; eassumption.
  - eapply s_open_eta; eassumption.
  - eapply s_closed_beta; eassumption.
  - eapply s_ext_beta; eassumption.
  - eapply s_ext_eta; eassumption.
  - eapply s_ext_irr; eassumption.
  - eapply s_fall_beta; eassumption.
  - eapply s_fall_eta; eassumption.
  - eapply s_fall_irr; [apply hp_here | eassumption ..].
  - eapply s_cong_pi; eassumption.
  - eapply s_cong_app; eassumption.
  - eapply s_cong_id; eassumption.
  - eapply s_cong_outS; eassumption.
  - eapply sr_cong_lam; eassumption.
  - eapply sr_cong_exfalso; eassumption.
  - eapply sr_cong_refl; eassumption.
  - eapply sr_cong_J; eassumption.
  - eapply sr_cong_Hc_flat; eassumption.
  - eapply sr_cong_He_flat; eassumption.
  - eapply sr_cong_open; eassumption.
  - eapply sr_cong_box; eassumption.
  - eapply sr_cong_unbox; eassumption.
  - eapply sr_cong_closed; eassumption.
  - eapply sr_cong_cbox; eassumption.
  - eapply sr_cong_letbox; eassumption.
  - eapply sr_cong_ext_flat; eassumption.
  - eapply sr_cong_inS_flat; eassumption.
  - eapply sr_cong_dummy; eassumption.
  - eapply sr_cong_fall; eassumption.
  - eapply sr_cong_Lam; eassumption.
  - eapply sr_cong_inst; eassumption.
  - eapply sr_unitT_eta; eassumption.
  - eapply sr_sig_beta1; eassumption.
  - eapply sr_sig_beta2; eassumption.
  - eapply sr_sig_eta; eassumption.
  - eapply sr_sum_beta_inl; eassumption.
  - eapply sr_sum_beta_inr; eassumption.
  - eapply sr_cong_sig; eassumption.
  - eapply sr_cong_pair; eassumption.
  - eapply sr_cong_fst; eassumption.
  - eapply sr_cong_snd; eassumption.
  - eapply sr_cong_sum; eassumption.
  - eapply sr_cong_inl; eassumption.
  - eapply sr_cong_inr; eassumption.
  - eapply sr_cong_case; eassumption.
  - eapply s_flat_beta; eassumption.
  - eapply s_sharp_beta; eassumption.
  - eapply s_sharp_eta; eassumption.
  - eapply sr_cong_flat; eassumption.
  - eapply sr_cong_fint; eassumption.
  - eapply sr_cong_flet; eassumption.
  - eapply sr_cong_sharp; eassumption.
  - eapply sr_cong_sint; eassumption.
  - eapply sr_cong_sel; eassumption.
  - eapply sr_eq_subst; eassumption.
  - eapply sr_eq_csubst; eassumption.
Qed.

Print Assumptions soundness.

(** ** Relative consistency

    A closed SepTT proof of [𝟎] translates to a closed target term of
    type [⊥] (the validity layer of [𝟎] is the empty proposition). So
    SepTT is consistent if MLTT + SProp + unit-η is. *)
Corollary relative_consistency t : typ [] t tempty kP -> tty [] (V t) tBot.
Proof.
  intros H. destruct soundness as (_ & _ & S & _).
  destruct (S _ _ _ _ H 2 (le_n _) s_wf_nil) as (_ & _ & _ & HV).
  exact (HV (le_n 2)).
Qed.

Print Assumptions relative_consistency.
