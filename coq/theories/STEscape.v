(** * What escapes the lock (paper, Section "What escapes the lock"; note
      [shape-transparency.md] §1.4)

    Equations that shape transparency proves under [¶], between terms typed
    in [Γ] at a common type, hold in [Γ] itself by Eq-Contracted
    ([eq_contracted_adm]). Each rule below is first proved in a context
    proving [¶] (the [_c] version) and then moved out:
    - full [♭]-η with commuting conversions ([flat_eta]);
    - full [∃]-η with commuting conversions ([exists_eta_full]);
    - [∀]-η from a single instance ([fall_eta_one]), and the matching
      congruence for [Λ] ([Lam_cong_one]);
    - [∀]-β at a moved index ([fall_beta_moved]);
    - [○ₑ] depends only on shape ([openE_shape] and its instances).

    For the contracted open modality [○ = ○_¶] the type-level congruence
    [tyeq_open] needs a context proving [¶] (see [TyCong.v]), so
    [○○A ≅ ○A] is not derived here in a context without [¶]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode NLift NRed ShapeTransparency TyCong.

(** ** Moving premises from [Γ] to [Γ, ¶] *)

Lemma pc_bind G A kA : isty G A kA -> wren (evar A kA :: erestr Pc :: G) (upr (fun n => n)) (evar A kA :: G).
Proof.
  intros HA. pose proof (wren_wkr _ Pc (isty_wf _ _ _ HA)) as W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA0.
  pose proof (wren_up_isty _ _ _ _ _ HA0 W0) as W1. rewrite ren_id in W1. exact W1.
Qed.

Lemma pc_isty1 G X kX B k : isty (evar X kX :: G) B k -> isty (evar X kX :: erestr Pc :: G) B k.
Proof.
  intros H. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ H)) as [_ HX].
  pose proof (ren_isty _ _ _ _ _ H (pc_bind _ _ _ HX)) as R. rewrite ren_upr_id0 in R. exact R.
Qed.

Lemma pc_typ1 G X kX t B k : typ (evar X kX :: G) t B k -> typ (evar X kX :: erestr Pc :: G) t B k.
Proof.
  intros H. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ H)) as [_ HX].
  pose proof (ren_typ _ _ _ _ _ _ H (pc_bind _ _ _ HX)) as R. rewrite !ren_upr_id0 in R. exact R.
Qed.

Lemma pc_lock_isty G m A k : isty (elock m :: G) A k -> isty (elock m :: erestr Pc :: G) A k.
Proof.
  intros H. pose proof (wren_lock m _ _ _ (wren_wkr _ Pc (wf_inv_lock _ _ (isty_wf _ _ _ H)))) as W.
  pose proof (ren_isty _ _ _ _ _ H W) as R. rewrite ren_id in R. exact R.
Qed.

(** The constancy premise. *)
Lemma pc_cst G A B kA k : isty G A kA ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: G) (wk B) (ren (upr S) B) k.
Proof.
  intros HA Hc. pose proof (cst_ren_st _ _ _ _ _ _ _ (wren_wkr _ Pc (isty_wf _ _ _ HA)) HA Hc) as R.
  rewrite ren_upr_id0, ren_id in R. exact R.
Qed.

(** The irrelevance premise of [Λ]. *)
Lemma pc_irr G A B b kA k : isty G A kA ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: G) (wk b) (ren (upr S) b) (wk B) k.
Proof.
  intros HA H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_cst _ _ _ _ _ (wren_wkr _ Pc (isty_wf _ _ _ HA)) HA)) as R.
  rewrite !ren_upr2_id0, ren_id in R. exact R.
Qed.

(** ** Substituting equal terms into a term, under [¶] *)

Lemma tm_inst_cong_c G X k N C kC e e' : haspred G Pc -> isty G X k -> isty (evar X k :: G) C kC ->
  typ (evar X k :: G) N C kC -> tmeq G e e' X k -> typ G e X k -> typ G e' X k ->
  tmeq G (inst1 N e) (inst1 N e') (inst1 C e) kC.
Proof.
  intros Hp HX HC HN E He He'.
  pose proof (ty_lam _ _ _ _ _ _ HX HN) as TL.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ TL) E HC) as E1.
  pose proof (pi_beta _ _ _ _ _ _ _ HN He) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ HN He') as B2.
  pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HX HC E He He') as T.
  refine (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ E1 _)).
  exact (eq_conv _ _ _ _ _ _ B2 (tyeq_sym _ _ _ _ T)).
Qed.

(** ** Full [♭]-η, with commuting conversions (note §1.4, item 2)

    For [Γ ⊢ M : ♭A] and [Γ, x : ♭A ⊢ N : C]:
    [Γ ⊢ let u♭ ≔ M in N[u♭/x] ≡ N[M/x] : C[M/x]]. *)

(** [N[u♭/x]], for a crisp [u]. *)
Lemma flatinst_typ G A C N k kC : isty (elock Mflat :: G) A k ->
  typ (evar (tflat k A) k :: G) N C kC -> typ (ecrisp A k :: G) (flatinst N) (flatinst C) kC.
Proof.
  intros HA HN.
  destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ HN)) as [Hw HF].
  assert (Hwc : wf (ecrisp A k :: G)) by (constructor; assumption).
  pose proof (wren_wkc _ _ _ Hwc) as W.
  pose proof (ren_isty _ _ _ _ _ HF W) as HF1.
  pose proof (wren_up_isty _ _ _ _ _ HF1 W) as W1.
  pose proof (ren_typ _ _ _ _ _ _ HN W1) as HN1.
  assert (Ta : typ (ecrisp A k :: G) (tfint (tvar 0)) (ren S (tflat k A)) k).
  { cbn [ren]. apply ty_fint.
    - exact (ren_isty _ _ _ _ _ HA (wren_lock Mflat _ _ _ W)).
    - apply ty_var; [constructor; exact Hwc |]. apply look_flat. exact (cl_here A k G). }
  pose proof (ty_subst _ _ _ _ _ _ _ HN1 Ta) as T.
  unfold flatinst. rewrite !inst1_ren_upr in T. exact T.
Qed.

Lemma flat_eta_c G A C M N k kC : haspred G Pc -> isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (evar (tflat k A) k :: G) N C kC ->
  tmeq G (tflet kC k A C M (flatinst N)) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC HM HN. pose proof (isty_flat_out _ _ _ HA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (flatinst_typ _ _ _ _ _ _ HA HN) as HN'.
  pose proof (flet_st _ _ _ _ _ _ _ Hp HA HC HM HN') as E1.
  rewrite inst1_flatinst in E1.
  pose proof (ty_conv _ _ _ _ _ HM (tyeq_st_flat _ _ _ Hp HA0)) as TM.
  pose proof (typ_flat_in_phase _ _ _ _ Hp TM) as TMf.
  pose proof (st_fint_gen _ _ _ _ Hp HA TMf) as E2.
  pose proof (ty_fint _ _ _ _ HA TMf) as TfM.
  pose proof (tm_inst_cong_c _ _ _ _ _ _ _ _ Hp HF HC HN E2 TfM HM) as E3.
  pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HF HC E2 TfM HM) as T.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E3 T)).
Qed.

Theorem flat_eta G A C M N k kC : isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (evar (tflat k A) k :: G) N C kC ->
  tmeq G (tflet kC k A C M (flatinst N)) (inst1 N M) (inst1 C M) kC.
Proof.
  intros HA HC HM HN.
  pose proof (flat_eta_c _ _ _ _ _ _ _ (hp_here _ _) (pc_lock_isty _ _ _ _ HA) (pc_isty1 _ _ _ _ _ HC)
                (ty_wkr _ Pc _ _ _ HM) (pc_typ1 _ _ _ _ _ _ HN)) as E.
  apply eq_contracted_adm; [| | exact E].
  - exact (ty_flet _ _ _ _ _ _ _ HA HC HM (flatinst_typ _ _ _ _ _ _ HA HN)).
  - exact (ty_subst _ _ _ _ _ _ _ HN HM).
Qed.

(** The simple instance: [let u♭ ≔ M in u♭ ≡ M]. *)
Corollary flat_eta_var G A M k : isty (elock Mflat :: G) A k -> isty G (tflat k A) k -> typ G M (tflat k A) k ->
  tmeq G (tflet k k A (wk (tflat k A)) M (tfint (tvar 0))) M (tflat k A) k.
Proof.
  intros HA HF HM.
  assert (Hw : wf (evar (tflat k A) k :: G)) by (constructor; [exact (isty_wf _ _ _ HF) | exact HF]).
  assert (T0 : typ (evar (tflat k A) k :: G) (tvar 0) (wk (tflat k A)) k) by (apply ty_var; [exact Hw | apply look_here]).
  pose proof (flat_eta _ _ _ _ _ _ _ HA (isty_wk _ _ _ _ _ HF HF) HM T0) as E.
  rewrite inst1_wk in E. exact E.
Qed.

(** ** [∀]-η from a single instance (note §1.4, item 3)

    From [Γ ⊢ a : I] and [Γ ⊢ g • a ≡ h • a : T[a/i]] infer
    [Γ ⊢ g ≡ h : ∀(i:I).T]. Under [¶], [g ≡ g • a ≡ h • a ≡ h]. *)

Lemma fall_eta_one_c G A B g h a kA k : haspred G Pc -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G h (tfall kA k A B) (kpi kA k) -> typ G a A kA ->
  tmeq G (tinst k g a) (tinst k h a) (inst1 B a) k -> tmeq G g h (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp HB Hc Hg Hh Ha E.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp Hg Ha HB Hc) as Eg.
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp Hh Ha HB Hc) as Eh.
  pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eg) (eq_trans _ _ _ _ _ _ E Eh)) as E'.
  apply (eq_conv _ _ _ (inst1 B a)); [| exact (tyeq_sym _ _ _ _ (tyeq_st_fall _ _ _ _ _ _ Hp HA HB Hc Ha))].
  apply (tmeq_kleq _ _ _ _ k); [apply kleq_kpi | exact E'].
Qed.

Theorem fall_eta_one G A B g h a kA k : isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G h (tfall kA k A B) (kpi kA k) -> typ G a A kA ->
  tmeq G (tinst k g a) (tinst k h a) (inst1 B a) k -> tmeq G g h (tfall kA k A B) (kpi kA k).
Proof.
  intros HB Hc Hg Hh Ha E.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  apply eq_contracted_adm; [exact Hg | exact Hh |].
  exact (fall_eta_one_c _ _ _ _ _ _ _ _ (hp_here _ _) (pc_isty1 _ _ _ _ _ HB) (pc_cst _ _ _ _ _ HA Hc)
           (ty_wkr _ Pc _ _ _ Hg) (ty_wkr _ Pc _ _ _ Hh) (ty_wkr _ Pc _ _ _ Ha) (eq_wkr _ Pc _ _ _ _ E)).
Qed.

(** Likewise [Λi.u ≡ Λi.u'] from [u[a/i] ≡ u'[a/i]]. *)
Corollary Lam_cong_one G A B b b' a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k -> typ (evar A kA :: G) b' B k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tmeq G (inst1 b a) (inst1 b' a) (inst1 B a) k ->
  tmeq G (tLam kA k A b) (tLam kA k A b') (tfall kA k A B) (kpi kA k).
Proof.
  intros HA HB Hb Hb' Hbc Hbc' Hc Ha E.
  apply (fall_eta_one _ _ _ _ _ a _ _ HB Hc); [exact (ty_Lam _ _ _ _ _ _ HA Hb Hbc Hc) |
    exact (ty_Lam _ _ _ _ _ _ HA Hb' Hbc' Hc) | exact Ha |].
  refine (eq_trans _ _ _ _ _ _ (fall_beta _ _ _ _ _ _ _ HA Hb Hbc Hc Ha) (eq_trans _ _ _ _ _ _ E _)).
  exact (eq_sym _ _ _ _ _ (fall_beta _ _ _ _ _ _ _ HA Hb' Hbc' Hc Ha)).
Qed.

(** ** [∀]-β at a moved index (note §1.4, item 4)

    [(Λi.u) • a ≡ u[b/i]] whenever [T[a/i] ≅ T[b/i]] in [Γ]. Under [¶],
    [(Λi.u) • a ≡ u[a/i] ≡ Λi.u ≡ u[b/i]]. *)

Lemma fall_beta_moved_c G A b B a a' kA k : haspred G Pc -> isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G a' A kA ->
  tmeq G (tinst k (tLam kA k A b) a) (inst1 b a') (inst1 B a) k.
Proof.
  intros Hp HA HB Hb Hbc Hc Ha Ha'.
  pose proof (fall_beta _ _ _ _ _ _ _ HA Hb Hbc Hc Ha) as E1.
  pose proof (Lam_st _ _ _ _ _ _ _ Hp HA HB Hb Hbc Hc Ha) as E2.
  pose proof (Lam_st _ _ _ _ _ _ _ Hp HA HB Hb Hbc Hc Ha') as E3.
  pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E2) E3) as E4.
  pose proof (eq_conv _ _ _ _ _ _ E4 (tyeq_st_fall _ _ _ _ _ _ Hp HA HB Hc Ha)) as E5.
  refine (eq_trans _ _ _ _ _ _ E1 _).
  exact (tmeq_lower _ _ _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Ha) E5).
Qed.

Theorem fall_beta_moved G A b B a a' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G a' A kA -> tyeq G (inst1 B a) (inst1 B a') k ->
  tmeq G (tinst k (tLam kA k A b) a) (inst1 b a') (inst1 B a) k.
Proof.
  intros HA HB Hb Hbc Hc Ha Ha' Hty.
  apply eq_contracted_adm.
  - exact (ty_inst _ _ _ _ _ _ _ (ty_Lam _ _ _ _ _ _ HA Hb Hbc Hc) Ha HB Hc).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Hb Ha') (tyeq_sym _ _ _ _ Hty)).
  - exact (fall_beta_moved_c _ _ _ _ _ _ _ _ (hp_here _ _) (isty_wkr _ Pc _ _ HA) (pc_isty1 _ _ _ _ _ HB)
             (pc_typ1 _ _ _ _ _ _ Hb) (pc_irr _ _ _ _ _ _ HA Hbc) (pc_cst _ _ _ _ _ HA Hc)
             (ty_wkr _ Pc _ _ _ Ha) (ty_wkr _ Pc _ _ _ Ha')).
Qed.

(** ** Full [∃]-η, with commuting conversions (note §1.4, item 1; §2.1)

    For [Γ ⊢ s : ∃(i:A).B] and [Γ, z : ∃(i:A).B ⊢ d : C]:
    [Γ ⊢ unpack s as [i]x in d[[i]x/z] ≡ d[s/z] : C[s/z]]. The body
    [d[[i]x/z]] is [subst (packI kA k) d]. *)

Lemma packI_inst kA k X : inst1 (ren (upr (fun n => S (S n))) X) (tpack kA k (tvar 1) (tvar 0)) = subst (packI kA k) X.
Proof. rewrite inst1_ren_upr. unfold packI. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_uprS kA k X :
  ren (upr S) (subst (packI kA k) X) = inst1 (ren (upr (fun n => S (S (S n)))) X) (tpack kA k (tvar 2) (tvar 0)).
Proof. rewrite inst1_ren_upr, ren_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_uprS2 kA k X :
  ren (upr (upr S)) (subst (packI kA k) X) = inst1 (ren (upr (fun n => S (S (S n)))) X) (tpack kA k (tvar 1) (tvar 0)).
Proof. rewrite inst1_ren_upr, ren_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** The body [d[[i]x/z]] is typed. *)
Lemma exists_body_typ D A B C d kA k kC : isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  typ (evar (texists kA k A B) (kpi kA k) :: D) d C kC ->
  typ (evar B k :: evar A kA :: D) (subst (packI kA k) d) (subst (packI kA k) C) kC.
Proof.
  intros HA HB Hc Hd. pose proof (isty_wf _ _ _ HB) as Hw1.
  destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Hd)) as [_ HX].
  assert (Hw2 : wf (evar B k :: evar A kA :: D)) by (constructor; assumption).
  pose proof (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)) as w. cbn beta in w.
  pose proof (ren_isty _ _ _ _ _ HX w) as HX2.
  pose proof (ren_typ _ _ _ _ _ _ Hd (wren_up_isty _ _ _ _ _ HX2 w)) as Hd2.
  pose proof (eta_body_typ _ _ _ _ _ HA HB Hc) as Tp. rewrite st_packI_wk in Tp.
  pose proof (ty_subst _ _ _ _ _ _ _ Hd2 Tp) as T. rewrite !packI_inst in T. exact T.
Qed.

(** Its body premise: [d[[i]x/z] ≡ d[[j]x/z]] under [🔒♯, ¶], by [∃-Irr]
    and functionality. *)
Lemma exists_body_cst D A B C d kA k kC : isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ (evar (texists kA k A B) (kpi kA k) :: D) d C kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D)
    (ren (upr S) (subst (packI kA k) d)) (ren (upr (upr S)) (subst (packI kA k) d))
    (ren (upr S) (subst (packI kA k) C)) kC.
Proof.
  intros HA HB Hc HC Hd. pose proof (isty_wf _ _ _ HB) as Hw1.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HX].
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  assert (Hw2 : wf (evar (wk A) kA :: evar A kA :: D)) by (constructor; assumption).
  assert (Hw3 : wf (evar (wk B) k :: evar (wk A) kA :: evar A kA :: D))
    by (constructor; [exact Hw2 | exact (isty_wk _ _ _ _ _ HB HA1)]).
  pose proof (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw3) (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)))
    as w3'. cbn beta in w3'.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Pc (wf_lock _ _ Hw3)) (wren_sharp_in _ Hw3)) as W0. cbn beta in W0.
  pose proof (wren_comp _ _ _ _ _ W0 w3') as w. cbn beta in w.
  pose proof (wren_wf _ _ _ w) as Hw.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA3.
  pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HA3 w)) as HB3.
  pose proof (cst_ren_st _ _ _ _ _ _ _ w HA Hc) as Hc3.
  pose proof (ren_isty _ _ _ _ _ HX w) as HX3.
  pose proof (wren_up_isty _ _ _ _ _ HX3 w) as wX.
  pose proof (ren_isty _ _ _ _ _ HC wX) as HC3.
  pose proof (ren_typ _ _ _ _ _ _ Hd wX) as Hd3.
  cbn [ren] in HX3, HC3, Hd3.
  assert (T2 : typ (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 2)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_there, look_here]. }
  assert (T1 : typ (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 1)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_here]. }
  assert (T0 : typ (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 0)
                 (inst1 (ren (upr (fun n => S (S (S n)))) B) (tvar 2)) k).
  { rewrite <- st_inst_r3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_here]. }
  pose proof (cst_inst _ _ _ _ _ _ _ (hp_here _ _) (tyeq_phase_unsharp _ _ _ _ _ Hc3) T2 T1) as E21.
  pose proof (ty_pack _ _ _ _ _ _ _ HA3 HB3 Hc3 T2 T0) as Tp2.
  pose proof (ty_pack _ _ _ _ _ _ _ HA3 HB3 Hc3 T1 (ty_conv _ _ _ _ _ T0 E21)) as Tp1.
  pose proof (exists_irr_adm _ _ _ _ _ _ _ _ (hp_here _ _) HA3 HB3 Hc3 T2 T1 T0) as E.
  pose proof (tm_inst_cong_c _ _ _ _ _ _ _ _ (hp_here _ _) HX3 HC3 Hd3 E Tp2 Tp1) as R.
  rewrite !packI_uprS2, !packI_uprS. exact R.
Qed.

Lemma exists_eta_full_c G A B C d s kA k kC : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar (texists kA k A B) (kpi kA k) :: G) d C kC -> typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C (subst (packI kA k) d) s) (inst1 d s) (inst1 C s) kC.
Proof.
  intros Hp HA HB Hc HC Hd Hs.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HX].
  pose proof (exists_body_typ _ _ _ _ _ _ _ _ HA HB Hc Hd) as Hcc.
  pose proof (exists_body_cst _ _ _ _ _ _ _ _ HA HB Hc HC Hd) as Hci.
  pose proof (unpack_st _ _ _ _ _ _ _ _ _ Hp HA HB Hc HC Hcc Hci Hs) as E1.
  rewrite inst2_packI in E1.
  pose proof (errt_typ_c _ _ _ Hp HA) as Te.
  pose proof (typ_lower _ _ _ k (kpi kA k) (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Te)
                (ty_conv _ _ _ _ _ Hs (tyeq_st_exists _ _ _ _ _ _ Hp HA HB Hc Te))) as Ts.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Te Ts) as E2.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Te Ts) as Tp.
  pose proof (tm_inst_cong_c _ _ _ _ _ _ _ _ Hp HX HC Hd E2 Tp Hs) as E3.
  pose proof (inst_cong_c _ _ _ _ _ _ _ Hp HX HC E2 Tp Hs) as T.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E3 T)).
Qed.

Theorem exists_eta_full G A B C d s kA k kC :
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar (texists kA k A B) (kpi kA k) :: G) d C kC -> typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C (subst (packI kA k) d) s) (inst1 d s) (inst1 C s) kC.
Proof.
  intros HA HB Hc HC Hd Hs.
  apply eq_contracted_adm.
  - exact (ty_unpack _ _ _ _ _ _ _ _ _ HA HB Hc HC (exists_body_typ _ _ _ _ _ _ _ _ HA HB Hc Hd)
             (exists_body_cst _ _ _ _ _ _ _ _ HA HB Hc HC Hd) Hs).
  - exact (ty_subst _ _ _ _ _ _ _ Hd Hs).
  - exact (exists_eta_full_c _ _ _ _ _ _ _ _ _ (hp_here _ _) (isty_wkr _ Pc _ _ HA) (pc_isty1 _ _ _ _ _ HB)
             (pc_cst _ _ _ _ _ HA Hc) (pc_isty1 _ _ _ _ _ HC) (pc_typ1 _ _ _ _ _ _ Hd) (ty_wkr _ Pc _ _ _ Hs)).
Qed.

(** ** [○ₑ] depends only on shape (note §1.4, item 5, ghost extension)

    [tyeq_openE] has its premise under [¶ₑ], and every type equality under
    [¶] holds under [¶ₑ]; so [○ₑA ≅ ○ₑB] in any [Γ] whenever
    [Γ, ¶ ⊢ A ≅ B]. With ST-Ty under [¶] this gives [○ₑ○A ≅ ○ₑA],
    [○ₑ♭A ≅ ○ₑA], [○ₑ♯A ≅ ○ₑA], [○ₑ(∀(i:I).T) ≅ ○ₑ(T[a/i])] and
    [○ₑ(∃(i:I).T) ≅ ○ₑ(T[a/i])], in any context.

    For the contracted [○ = ○_¶] the same holds in a context proving [¶]
    ([tyeq_open_phase]), where it is trivial. In a context without [¶] the
    type-level congruence of [○_¶] is not available: the only primitive
    congruence is the code-level [cong_open] (premise
    [Γ, ¶ ⊢ A ≡ A' : 𝒰], a code equality under [¶]), and ST holds under [¶]
    only as a type equality. So [Γ ⊢ ○○A ≅ ○A] and [Γ ⊢ box a ≡ a : ○B] are
    not derived for [Γ] without [¶]. *)

Lemma pc_to_pe G A B k : tyeq (erestr Pc :: G) A B k -> tyeq (erestr Pe :: G) A B k.
Proof.
  intros H. pose proof (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H)) as Hw.
  pose proof (wren_restr_r Pc _ _ _ (wren_wkr _ Pe Hw) (hp_erase _ (hp_here _ _))) as W.
  pose proof (ren_tyeq _ _ _ _ _ _ H W) as R. rewrite !ren_id in R. exact R.
Qed.

Theorem openE_shape G A B k : tyeq (erestr Pc :: G) A B k -> tyeq G (topen Pe k A) (topen Pe k B) k.
Proof. intros H. apply tyeq_openE, pc_to_pe, H. Qed.

Corollary openE_open G A k : isty (erestr Pc :: G) A k -> tyeq G (topen Pe k (topen Pc k A)) (topen Pe k A) k.
Proof. intros HA. apply openE_shape, tyeq_st_open; [apply hp_here | exact HA]. Qed.

Corollary openE_flat G A k : isty (erestr Pc :: G) A k -> tyeq G (topen Pe k (tflat k A)) (topen Pe k A) k.
Proof. intros HA. apply openE_shape, tyeq_st_flat; [apply hp_here | exact HA]. Qed.

Corollary openE_sharp G A k : isty (erestr Pc :: G) A k -> tyeq G (topen Pe k (tsharp k A)) (topen Pe k A) k.
Proof. intros HA. apply openE_shape, tyeq_st_sharp; [apply hp_here | exact HA]. Qed.

Corollary openE_fall G A B a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (topen Pe (kpi kA k) (tfall kA k A B)) (topen Pe (kpi kA k) (inst1 B a)) (kpi kA k).
Proof.
  intros HA HB Hc Ha. apply openE_shape.
  exact (tyeq_st_fall _ _ _ _ _ _ (hp_here _ _) (isty_wkr _ Pc _ _ HA) (pc_isty1 _ _ _ _ _ HB)
           (pc_cst _ _ _ _ _ HA Hc) (ty_wkr _ Pc _ _ _ Ha)).
Qed.

Corollary openE_exists G A B a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (topen Pe (kpi kA k) (texists kA k A B)) (topen Pe (kpi kA k) (inst1 B a)) (kpi kA k).
Proof.
  intros HA HB Hc Ha. apply openE_shape.
  exact (tyeq_st_exists _ _ _ _ _ _ (hp_here _ _) (isty_wkr _ Pc _ _ HA) (pc_isty1 _ _ _ _ _ HB)
           (pc_cst _ _ _ _ _ HA Hc) (ty_wkr _ Pc _ _ _ Ha)).
Qed.

(** At the level of codes: [boxₑ⌜○A⌝ ≡ boxₑ⌜A⌝ : ○ₑ𝒰], by ST-Code under [¶ₑ]. *)
Lemma boxE_code_open G A k : typ (erestr Pe :: G) A (tsort k) (usort k) ->
  tmeq G (tbox Pe (topen Pc k A)) (tbox Pe A) (topen Pe (usort k) (tsort k)) (usort k).
Proof. intros HA. apply cong_box, st_open; [apply hp_here | exact HA]. Qed.
