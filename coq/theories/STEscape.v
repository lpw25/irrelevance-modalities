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
    - [∀]-β at a moved index ([fall_beta_moved]).

    Type equations under [¶] escape through [○] instead: the code [○A]
    depends only on the type [A] under [¶] ([cong_open], [tyeq_open]), so
    shape transparency gives [○○A ≅ ○A], [○♭A ≅ ○A], [○♯A ≅ ○A],
    [○(∀(i:I).T) ≅ ○(T[a/i])] and [○(∃(i:I).T) ≅ ○(T[a/i])] in any
    context. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NLift NRed ShapeTransparency DeclAdm
  Functionality.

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

Lemma flat_eta_c G A C M N k kC : haspred G -> isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (evar (tflat k A) k :: G) N C kC ->
  tmeq G (tflet kC k A C M (flatinst N)) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC HM HN. pose proof (isty_flat_out _ _ _ HA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (flatinst_typ _ _ _ _ _ _ HA HN) as HN'.
  pose proof (flet_st _ _ _ _ _ _ _ Hp HA HC HM HN') as E1.
  rewrite inst1_flatinst in E1.
  pose proof (ty_conv _ _ _ _ _ HM (st_flat_ty _ _ _ Hp HA0)) as TM.
  pose proof (typ_flat_in_phase _ _ _ _ Hp TM) as TMf.
  pose proof (st_fint_gen _ _ _ _ Hp HA TMf) as E2.
  pose proof (ty_fint _ _ _ _ HA TMf) as TfM.
  pose proof (functionality_tm _ _ _ _ _ _ _ _ TfM HM E2 HC HN) as E3.
  pose proof (inst_cong _ _ _ _ _ _ _ HF HC TfM HM E2) as T.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E3 T)).
Qed.

Theorem flat_eta G A C M N k kC : isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (evar (tflat k A) k :: G) N C kC ->
  tmeq G (tflet kC k A C M (flatinst N)) (inst1 N M) (inst1 C M) kC.
Proof.
  intros HA HC HM HN.
  pose proof (flat_eta_c _ _ _ _ _ _ _ (hp_here _) (isty_restr_below_lock _ _ _ _ HA) (isty_restr_below _ _ _ _ _ HC)
                (ty_wkr _ _ _ _ HM) (typ_restr_below _ _ _ _ _ _ HN)) as E.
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

Lemma fall_eta_one_c G A B g h a kA k : haspred G -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G h (tfall kA k A B) (kpi kA k) -> typ G a A kA ->
  tmeq G (tinst k g a) (tinst k h a) (inst1 B a) k -> tmeq G g h (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp HB Hc Hg Hh Ha E.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp Hg Ha HB Hc) as Eg.
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp Hh Ha HB Hc) as Eh.
  pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Eg) (eq_trans _ _ _ _ _ _ E Eh)) as E'.
  apply (eq_conv _ _ _ (inst1 B a)); [| exact (tyeq_sym _ _ _ _ (st_fall_ty _ _ _ _ _ _ Hp HA HB Hc Ha))].
  apply (tmeq_kleq _ _ _ _ k); [apply kleq_kpi | exact E'].
Qed.

Theorem fall_eta_one G A B g h a kA k : isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G h (tfall kA k A B) (kpi kA k) -> typ G a A kA ->
  tmeq G (tinst k g a) (tinst k h a) (inst1 B a) k -> tmeq G g h (tfall kA k A B) (kpi kA k).
Proof.
  intros HB Hc Hg Hh Ha E.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  apply eq_contracted_adm; [exact Hg | exact Hh |].
  exact (fall_eta_one_c _ _ _ _ _ _ _ _ (hp_here _) (isty_restr_below _ _ _ _ _ HB) (cst_restr_below _ _ _ _ _ HA Hc)
           (ty_wkr _ _ _ _ Hg) (ty_wkr _ _ _ _ Hh) (ty_wkr _ _ _ _ Ha) (eq_wkr _ _ _ _ _ E)).
Qed.

(** Likewise [Λi.u ≡ Λi.u'] from [u[a/i] ≡ u'[a/i]]. *)
Corollary Lam_cong_one G A B b b' a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k -> typ (evar A kA :: G) b' B k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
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

Lemma fall_beta_moved_c G A b B a a' kA k : haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G a' A kA ->
  tmeq G (tinst k (tLam kA k A b) a) (inst1 b a') (inst1 B a) k.
Proof.
  intros Hp HA HB Hb Hbc Hc Ha Ha'.
  pose proof (fall_beta _ _ _ _ _ _ _ HA Hb Hbc Hc Ha) as E1.
  pose proof (Lam_st _ _ _ _ _ _ _ Hp HA HB Hb Hbc Hc Ha) as E2.
  pose proof (Lam_st _ _ _ _ _ _ _ Hp HA HB Hb Hbc Hc Ha') as E3.
  pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E2) E3) as E4.
  pose proof (eq_conv _ _ _ _ _ _ E4 (st_fall_ty _ _ _ _ _ _ Hp HA HB Hc Ha)) as E5.
  refine (eq_trans _ _ _ _ _ _ E1 _).
  exact (tmeq_lower _ _ _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Ha) E5).
Qed.

Theorem fall_beta_moved G A b B a a' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  typ (evar A kA :: G) b B k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G a' A kA -> tyeq G (inst1 B a) (inst1 B a') k ->
  tmeq G (tinst k (tLam kA k A b) a) (inst1 b a') (inst1 B a) k.
Proof.
  intros HA HB Hb Hbc Hc Ha Ha' Hty.
  apply eq_contracted_adm.
  - exact (ty_inst _ _ _ _ _ _ _ (ty_Lam _ _ _ _ _ _ HA Hb Hbc Hc) Ha HB Hc).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Hb Ha') (tyeq_sym _ _ _ _ Hty)).
  - exact (fall_beta_moved_c _ _ _ _ _ _ _ _ (hp_here _) (isty_wkr _ _ _ HA) (isty_restr_below _ _ _ _ _ HB)
             (typ_restr_below _ _ _ _ _ _ Hb) (irr_restr_below _ _ _ _ _ _ HA Hbc) (cst_restr_below _ _ _ _ _ HA Hc)
             (ty_wkr _ _ _ _ Ha) (ty_wkr _ _ _ _ Ha')).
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
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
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
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ (evar (texists kA k A B) (kpi kA k) :: D) d C kC ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D)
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
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ (wf_lock _ _ Hw3)) (wren_sharp_in _ Hw3)) as W0. cbn beta in W0.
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
  assert (T2 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 2)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_there, look_here]. }
  assert (T1 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 1)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_here]. }
  assert (T0 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 0)
                 (inst1 (ren (upr (fun n => S (S (S n)))) B) (tvar 2)) k).
  { rewrite <- st_inst_r3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_here]. }
  pose proof (cst_inst _ _ _ _ _ _ _ (hp_here _) (tyeq_phase_unsharp _ _ _ _ Hc3) T2 T1) as E21.
  pose proof (ty_pack _ _ _ _ _ _ _ HA3 HB3 Hc3 T2 T0) as Tp2.
  pose proof (ty_pack _ _ _ _ _ _ _ HA3 HB3 Hc3 T1 (ty_conv _ _ _ _ _ T0 E21)) as Tp1.
  pose proof (exists_irr_adm _ _ _ _ _ _ _ _ (hp_here _) HA3 HB3 Hc3 T2 T1 T0) as E.
  pose proof (functionality_tm _ _ _ _ _ _ _ _ Tp2 Tp1 E HC3 Hd3) as R.
  rewrite !packI_uprS2, !packI_uprS. exact R.
Qed.

Lemma exists_eta_full_c G A B C d s kA k kC : haspred G ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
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
                (ty_conv _ _ _ _ _ Hs (st_exists_ty _ _ _ _ _ _ Hp HA HB Hc Te))) as Ts.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Te Ts) as E2.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Te Ts) as Tp.
  pose proof (functionality_tm _ _ _ _ _ _ _ _ Tp Hs E2 HC Hd) as E3.
  pose proof (inst_cong _ _ _ _ _ _ _ HX HC Tp Hs E2) as T.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E3 T)).
Qed.

Theorem exists_eta_full G A B C d s kA k kC :
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar (texists kA k A B) (kpi kA k) :: G) d C kC -> typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C (subst (packI kA k) d) s) (inst1 d s) (inst1 C s) kC.
Proof.
  intros HA HB Hc HC Hd Hs.
  apply eq_contracted_adm.
  - exact (ty_unpack _ _ _ _ _ _ _ _ _ HA HB Hc HC (exists_body_typ _ _ _ _ _ _ _ _ HA HB Hc Hd)
             (exists_body_cst _ _ _ _ _ _ _ _ HA HB Hc HC Hd) Hs).
  - exact (ty_subst _ _ _ _ _ _ _ Hd Hs).
  - exact (exists_eta_full_c _ _ _ _ _ _ _ _ _ (hp_here _) (isty_wkr _ _ _ HA) (isty_restr_below _ _ _ _ _ HB)
             (cst_restr_below _ _ _ _ _ HA Hc) (isty_restr_below _ _ _ _ _ HC) (typ_restr_below _ _ _ _ _ _ Hd) (ty_wkr _ _ _ _ Hs)).
Qed.

(** ** [○] depends only on shape (note §1.4)

    An equation of types under [¶] gives one of their [○] in any context
    ([tyeq_open]). With ST-Ty under [¶] this gives the following, in any
    [Γ]. *)

Corollary open_open G A k : isty (erestr :: G) A k -> tyeq G (topen k (topen k A)) (topen k A) k.
Proof.
  intros HA. apply tyeq_open; [| exact HA | exact (st_open_ty _ _ _ (hp_here _) HA)].
  apply decode, ty_openform, ty_wkr, isty_code, HA.
Qed.

Corollary open_flat G A k : isty (erestr :: G) A k -> tyeq G (topen k (tflat k A)) (topen k A) k.
Proof.
  intros HA. apply tyeq_open; [| exact HA | exact (st_flat_ty _ _ _ (hp_here _) HA)].
  apply decode, ty_flatform, isty_code, isty_flat_in_phase; [apply hp_here | exact HA].
Qed.

Corollary open_sharp G A k : isty (erestr :: G) A k -> tyeq G (topen k (tsharp k A)) (topen k A) k.
Proof.
  intros HA. apply tyeq_open; [| exact HA | exact (st_sharp_ty _ _ _ (hp_here _) HA)].
  apply decode, ty_sharpform, isty_code, HA.
Qed.

Corollary open_fall G A B a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (topen (kpi kA k) (tfall kA k A B)) (topen (kpi kA k) (inst1 B a)) (kpi kA k).
Proof.
  intros HA HB Hc Ha.
  pose proof (isty_wkr _ _ _ HA) as HA0. pose proof (isty_restr_below _ _ _ _ _ HB) as HB0.
  pose proof (cst_restr_below _ _ _ _ _ HA Hc) as Hc0. pose proof (ty_wkr _ _ _ _ Ha) as Ha0.
  apply tyeq_open.
  - apply decode, ty_fallform; [apply isty_code, HA0 | apply isty_code, HB0 | exact Hc0].
  - exact (isty_kleq _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB0 Ha0)).
  - exact (st_fall_ty _ _ _ _ _ _ (hp_here _) HA0 HB0 Hc0 Ha0).
Qed.

Corollary open_exists G A B a kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (topen (kpi kA k) (texists kA k A B)) (topen (kpi kA k) (inst1 B a)) (kpi kA k).
Proof.
  intros HA HB Hc Ha.
  pose proof (isty_wkr _ _ _ HA) as HA0. pose proof (isty_restr_below _ _ _ _ _ HB) as HB0.
  pose proof (cst_restr_below _ _ _ _ _ HA Hc) as Hc0. pose proof (ty_wkr _ _ _ _ Ha) as Ha0.
  apply tyeq_open.
  - apply decode, ty_existsform; [apply isty_code, HA0 | apply isty_code, HB0 | exact Hc0].
  - exact (isty_kleq _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB0 Ha0)).
  - exact (st_exists_ty _ _ _ _ _ _ (hp_here _) HA0 HB0 Hc0 Ha0).
Qed.
