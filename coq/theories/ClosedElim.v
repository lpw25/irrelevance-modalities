(** * Eliminators of the closed modalities: derived rules.

    The primitive eliminator of [●ₑ] ([ty_letboxE], [closed_betaE],
    [cong_letboxE]) has a motive of any sort, with the constancy premise
    [Γ, i : A, j : A, 🔒♯, ¶ₑ ⊢ u ≡ u[j/i] : C[boxₑ i/y]]. This file shows:

    + the earlier rule, with a ghost or proposition motive and no
      constancy premise, is derivable: under [¶ₑ] the two boxes are equal
      ([Ghost-Irr]), so the two instances of the motive are equal
      ([Functionality]) and so are the two instances of the body
      ([Ghost-Irr], resp. [Prop-Irr]);
    + [●] keeps its primitive eliminator, into a proposition. Its general
      eliminator is derived through [∃(a : A). ⊤]: [●A] maps into it by
      [letbox], and [∃] eliminates into a motive of any sort, with the
      constancy premise under [🔒♯, ¶];
    + the payoff of the general [●ₑ] eliminator: a family of types [T] over
      [i : I] that is constant under [🔒♯, ¶ₑ] descends to a family [T']
      over [z : ●ₑ I] with [T'[boxₑ i/z] ≅ T]. The premise is an equation
      of types; it becomes an equation of codes by the converse of
      [Decode-Eq-Erased] ([tyeq_code_pc]). *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode NNfEAux CNfAux NFund1
  Functionality TyCong ShapeTransparency LocksPhase.

(** ** Syntactic facts *)

Lemma ce_wk_boxinst B : wk (boxinst Pe B) = inst1 (ren (upr (fun n => S (S n))) B) (tcbox Pe (tvar 1)).
Proof. unfold boxinst, inst1, wk. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma ce_uprS_boxinst B : ren (upr S) (boxinst Pe B) = inst1 (ren (upr (fun n => S (S n))) B) (tcbox Pe (tvar 0)).
Proof. unfold boxinst, inst1. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma ce_boxinst_wk P X : boxinst P (wk X) = wk X.
Proof. unfold boxinst, wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n; reflexivity. Qed.

Lemma ce_uprS_wk t : ren (upr S) (wk t) = wk (wk t).
Proof. unfold wk. rewrite !ren_ren. reflexivity. Qed.

Lemma ce_inst2_wk t a b : inst2 (wk t) a b = inst1 t a.
Proof. unfold inst2, inst1, wk. rewrite subst_ren. apply subst_ext. intros n; reflexivity. Qed.

Lemma ce_packI_wk3 k X : ren (upr S) (subst (packI k kP) (wk X)) = wk (wk (wk X)).
Proof. rewrite st_packI_wk. unfold wk. rewrite !ren_ren. reflexivity. Qed.

Lemma ce_inst_uprS T : inst1 (ren (upr S) T) (tvar 0) = T.
Proof. unfold inst1. rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity. Qed.

(** ** Formation of closed and indexed-join types from a type *)

Lemma isty_closed G P A k : isty G A k -> isty G (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros HA. destruct (NDecl.isty_code _ _ _ HA) as [TA | [Hp TA]].
  - apply decode, ty_closedform, TA.
  - apply decode_erased; [exact Hp | apply ty_closedform, TA].
Qed.

(** [∃(a : A). ⊤], a proposition. *)
Lemma ce_unit_cst G A k : isty G A k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk tunit) (ren (upr S) tunit) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw.
  apply tyeq_refl, decode, ty_unitform.
  apply wf_restr, wf_lock, wf_var; [apply wf_var; [exact Hw | exact HA] | exact (isty_wk _ _ _ _ _ HA HA)].
Qed.

Lemma isty_exunit G A k : isty G A k -> isty G (texists k kP A tunit) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw. destruct (NDecl.isty_code _ _ _ HA) as [TA | [Hp TA]].
  - apply decode. apply ty_existsform; [exact TA | apply ty_unitform, wf_var; [exact Hw | exact HA] |].
    exact (ce_unit_cst _ _ _ HA).
  - apply decode_erased; [exact Hp|]. pose proof (decode _ _ _ TA) as HA'.
    apply ty_existsform; [exact TA | apply ty_unitform, wf_var; [exact (wf_restr _ _ Hw) | exact HA'] |].
    exact (ce_unit_cst _ _ _ HA').
Qed.

(** ** The earlier rule for [●ₑ]: ghost and proposition motives *)

Definition irrk (k : kind) : Prop := k = kP \/ exists i, k = kG i.

(** The constancy premise holds for an irrelevant motive. *)
Lemma lb_cst_irr G A B b k kC : irrk kC -> isty G A k ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pe B) kC ->
  tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC.
Proof.
  intros HkC HA HB Tb.
  pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (wf_restr _ Pe Hw2) as HwL.
  assert (HpL : haspred (erestr Pe :: evar (wk A) k :: evar A k :: G) Pe) by apply hp_here.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Pe Hw2) (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)))
    as w0. cbn beta in w0.
  pose proof (ren_isty _ _ _ _ _ (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) w0) as HCs. cbn [ren] in HCs.
  pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty G (tclosed Pe k A) _ _ _ HCs w0)) as HC.
  assert (Tv0 : typ (erestr Pe :: evar (wk A) k :: evar A k :: G) (tvar 0) (ren (fun n => S (S n)) A) k).
  { rewrite <- st_wk2. apply ty_var; [exact HwL | apply look_restr, look_here]. }
  assert (Tv1 : typ (erestr Pe :: evar (wk A) k :: evar A k :: G) (tvar 1) (ren (fun n => S (S n)) A) k).
  { rewrite <- st_wk2. apply ty_var; [exact HwL | apply look_restr, look_there, look_here]. }
  pose proof (ghost_irr _ _ _ _ _ HpL HCs (ty_cbox _ Pe _ _ _ Tv0) (ty_cbox _ Pe _ _ _ Tv1)) as Ea.
  pose proof (functionality_ty_e _ _ _ _ _ _ _ HpL Ea HC) as EC.
  pose proof (ty_wkr _ Pe _ _ _ (ren_typ _ _ _ _ _ _ Tb (wren_wk1 _ _ _ Hw2))) as T1.
  pose proof (ty_wkr _ Pe _ _ _ (ren_typ _ _ _ _ _ _ Tb (wren_up_isty G A k _ S HA1 (wren_wk1 _ _ _ Hw1)))) as T2.
  change (ren S b) with (wk b) in T1. change (ren S (boxinst Pe B)) with (wk (boxinst Pe B)) in T1.
  rewrite ce_wk_boxinst in T1 |- *. rewrite ce_uprS_boxinst in T2.
  pose proof (ty_conv _ _ _ _ _ T2 EC) as T2'.
  pose proof (e_typ_isty _ _ _ _ HpL T1) as HT.
  apply tmeq_phase_sharp.
  destruct HkC as [-> | [i ->]].
  - exact (prop_irr _ _ _ _ (hp_erase _ HpL) HT T1 T2').
  - exact (ghost_irr _ _ _ _ _ HpL HT T1 T2').
Qed.

Lemma ty_letbox_irr G A B a b k kC : irrk kC -> isty G A k ->
  typ G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pe B) kC -> typ G (tletbox Pe k kC A B a b) (inst1 B a) kC.
Proof. intros Hk HA Ta HB Tb. exact (ty_letboxE _ _ _ _ _ _ _ HA Ta HB Tb (lb_cst_irr _ _ _ _ _ _ Hk HA HB Tb)). Qed.

Lemma closed_beta_irr G A B a b k kC : irrk kC -> typ G a A k ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  typ (evar A k :: G) b (boxinst Pe B) kC ->
  tmeq G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC.
Proof.
  intros Hk Ta HB Tb. pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))) as HA.
  exact (closed_betaE _ _ _ _ _ _ _ Ta HB Tb (lb_cst_irr _ _ _ _ _ _ Hk HA HB Tb)).
Qed.

(** The congruence takes the typing of the two bodies, which the Coq rules
    do not derive from the equation in a context without a phase. *)
Lemma cong_letbox_irr G A A' B B' a a' b b' k kC : irrk kC -> tyeq G A A' k ->
  tyeq (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
  isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
  tmeq G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
  typ (evar A k :: G) b (boxinst Pe B) kC -> typ (evar A k :: G) b' (boxinst Pe B) kC ->
  tmeq (evar A k :: G) b b' (boxinst Pe B) kC ->
  tmeq G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros Hk EA EB HB Ea Tb Tb' Eb. pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))) as HA.
  exact (cong_letboxE _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb (lb_cst_irr _ _ _ _ _ _ Hk HA HB Tb)
           (lb_cst_irr _ _ _ _ _ _ Hk HA HB Tb')).
Qed.

(** ** The general eliminator of [●], through [∃(a : A). ⊤] *)

(** The map [●A → ∃(a : A). ⊤], by the primitive [letbox] into a
    proposition: [s ↦ letbox s as box i in pack(i, ⋆)]. *)
Definition cex (k : kind) (A s : tm) : tm :=
  tletbox Pc k kP A (wk (texists k kP A tunit)) s (tpack k kP (tvar 0) tstar).

Lemma ty_cex G A s k : isty G A k -> typ G s (tclosed Pc k A) kP -> typ G (cex k A s) (texists k kP A tunit) kP.
Proof.
  intros HA Ts. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ Pc _ _ HA) as HC.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  assert (Tb : typ (evar A k :: G) (tpack k kP (tvar 0) tstar) (boxinst Pc (wk (texists k kP A tunit))) kP).
  { rewrite ce_boxinst_wk. change (wk (texists k kP A tunit)) with (texists k kP (wk A) tunit).
    apply (ty_pack _ _ _ _ _ k kP HA1); [apply decode, ty_unitform, wf_var; [exact Hw1 | exact HA1]
                                        | exact (ce_unit_cst _ _ _ HA1) | apply ty_var; [exact Hw1 | apply look_here]
                                        | apply ty_star, Hw1]. }
  pose proof (ty_letbox _ _ _ _ _ _ HA Ts (isty_wk _ _ _ _ _ HE HC) Tb) as T.
  unfold cex. rewrite inst1_wk in T. exact T.
Qed.

Lemma cex_beta G A a k : isty G A k -> typ G a A k ->
  tmeq G (cex k A (tcbox Pc a)) (tpack k kP a tstar) (texists k kP A tunit) kP.
Proof.
  intros HA Ta. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ Pc _ _ HA) as HC.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  assert (Tb : typ (evar A k :: G) (tpack k kP (tvar 0) tstar) (boxinst Pc (wk (texists k kP A tunit))) kP).
  { rewrite ce_boxinst_wk. change (wk (texists k kP A tunit)) with (texists k kP (wk A) tunit).
    apply (ty_pack _ _ _ _ _ k kP HA1); [apply decode, ty_unitform, wf_var; [exact Hw1 | exact HA1]
                                        | exact (ce_unit_cst _ _ _ HA1) | apply ty_var; [exact Hw1 | apply look_here]
                                        | apply ty_star, Hw1]. }
  pose proof (closed_beta _ _ _ _ _ _ Ta (isty_wk _ _ _ _ _ HE HC) Tb) as E.
  unfold cex. rewrite inst1_wk in E. exact E.
Qed.

(** The general eliminator: [letbox_c z.C (i.c) s := unpack (cex s) as (i, _) in c],
    into a motive [C] of any sort over [z : ∃(a : A). ⊤], with the
    constancy premise of [∃] under [🔒♯, ¶]. *)
Definition letboxc (k kC : kind) (A C c s : tm) : tm := tunpack k kP kC A tunit C c (cex k A s).

Lemma ty_letboxc G A C c s k kC : isty G A k ->
  isty (evar (texists k kP A tunit) kP :: G) C kC ->
  typ (evar tunit kP :: evar A k :: G) c (subst (packI k kP) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk tunit) kP :: evar (wk A) k :: evar A k :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI k kP) C)) kC ->
  typ G s (tclosed Pc k A) kP ->
  typ G (letboxc k kC A C c s) (inst1 C (cex k A s)) kC.
Proof.
  intros HA HC Tc Hc Ts. pose proof (isty_wf _ _ _ HA) as Hw.
  exact (ty_unpack _ _ _ _ _ _ _ _ _ HA (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) (ce_unit_cst _ _ _ HA)
           HC Tc Hc (ty_cex _ _ _ _ HA Ts)).
Qed.

Lemma letboxc_beta G A C c a k kC : isty G A k ->
  isty (evar (texists k kP A tunit) kP :: G) C kC ->
  typ (evar tunit kP :: evar A k :: G) c (subst (packI k kP) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk tunit) kP :: evar (wk A) k :: evar A k :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI k kP) C)) kC ->
  typ G a A k ->
  tmeq G (letboxc k kC A C c (tcbox Pc a)) (inst2 c a tstar) (inst1 C (cex k A (tcbox Pc a))) kC.
Proof.
  intros HA HC Tc Hc Ta. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) as HU.
  pose proof (ce_unit_cst _ _ _ HA) as HUc.
  pose proof (cex_beta _ _ _ _ HA Ta) as Ex.
  pose proof (ty_cex _ _ _ _ HA (ty_cbox _ Pc _ _ _ Ta)) as Tx.
  assert (Tp : typ G (tpack k kP a tstar) (texists k kP A tunit) kP).
  { apply (ty_pack _ _ _ _ _ k kP HA HU HUc Ta). apply ty_star, Hw. }
  pose proof (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HU) HUc HUc
                (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tc) Hc Hc Ex) as E1.
  pose proof (exists_beta _ _ _ _ _ _ _ _ _ _ HA HU HUc HC Tc Hc Ta (ty_star _ Hw)) as E2.
  pose proof (functionality_ty _ _ _ _ _ _ _ Tx Tp Ex HC) as EC.
  unfold letboxc. eapply eq_trans; [exact E1|]. eapply eq_conv; [exact E2 | apply tyeq_sym; exact EC].
Qed.

(** With a motive [C] that does not depend on the scrutinee, the premises
    are the ones of the general [●ₑ] eliminator, with [🔒♯, ¶] for
    [🔒♯, ¶ₑ]: [Γ, i : A ⊢ u : C] and [Γ, i : A, j : A, 🔒♯, ¶ ⊢ u ≡ u[j/i] : C]. *)
Definition letboxc_nd (k kC : kind) (A C u s : tm) : tm := letboxc k kC A (wk C) (wk u) s.

Lemma ce_cst_nd G A C u k kC : isty G A k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk u) (ren (upr S) u) (wk (wk C)) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk tunit) kP :: evar (wk A) k :: evar A k :: G)
    (ren (upr S) (wk u)) (ren (upr (upr S)) (wk u)) (ren (upr S) (subst (packI k kP) (wk C))) kC.
Proof.
  intros HA Hc. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (wf_restr _ Pc (wf_lock _ Msharp (wf_var _ _ _ (wf_var _ _ _ Hw HA) HA1))) as HwL.
  pose proof (decode _ _ _ (ty_unitform _ HwL)) as HU.
  pose proof (eq_wk _ _ _ _ _ _ _ Hc HU) as H1.
  pose proof (wf_var _ _ _ (wf_var _ _ _ Hw HA) HA1) as Hw2.
  pose proof (wf_restr _ Pc (wf_lock _ Msharp (wf_var _ _ _ Hw2 (decode _ _ _ (ty_unitform _ Hw2))))) as HwM.
  pose proof (ren_tmeq _ _ _ _ _ _ _ H1 (wren_move_out _ _ _ HwM)) as H2.
  rewrite !ren_id in H2.
  rewrite ce_uprS_wk, <- wk_ren, ce_packI_wk3. exact H2.
Qed.

Lemma ty_letboxc_nd G A C u s k kC : isty G A k -> isty G C kC ->
  typ (evar A k :: G) u (wk C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk u) (ren (upr S) u) (wk (wk C)) kC ->
  typ G s (tclosed Pc k A) kP ->
  typ G (letboxc_nd k kC A C u s) C kC.
Proof.
  intros HA HC Tu Hc Ts. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) as HU.
  assert (Tc : typ (evar tunit kP :: evar A k :: G) (wk u) (subst (packI k kP) (wk C)) kC).
  { rewrite st_packI_wk, <- st_wk2. exact (ty_wk _ _ _ _ _ _ Tu HU). }
  pose proof (ty_letboxc _ _ _ _ _ _ _ HA (isty_wk _ _ _ _ _ HC (isty_exunit _ _ _ HA)) Tc (ce_cst_nd _ _ _ _ _ _ HA Hc) Ts)
    as T.
  rewrite inst1_wk in T. exact T.
Qed.

Lemma letboxc_nd_beta G A C u a k kC : isty G A k -> isty G C kC ->
  typ (evar A k :: G) u (wk C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk u) (ren (upr S) u) (wk (wk C)) kC ->
  typ G a A k ->
  tmeq G (letboxc_nd k kC A C u (tcbox Pc a)) (inst1 u a) C kC.
Proof.
  intros HA HC Tu Hc Ta. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) as HU.
  assert (Tc : typ (evar tunit kP :: evar A k :: G) (wk u) (subst (packI k kP) (wk C)) kC).
  { rewrite st_packI_wk, <- st_wk2. exact (ty_wk _ _ _ _ _ _ Tu HU). }
  pose proof (letboxc_beta _ _ _ _ _ _ _ HA (isty_wk _ _ _ _ _ HC (isty_exunit _ _ _ HA)) Tc (ce_cst_nd _ _ _ _ _ _ HA Hc) Ta)
    as E.
  rewrite inst1_wk, ce_inst2_wk in E. exact E.
Qed.

(** ** Families over [●ₑ I] *)

(** A family of codes over [i : I], constant under [🔒♯, ¶ₑ], over a
    context extended by any [x : X]. *)
Lemma fam_body G I T kI k X kX : isty G I kI -> isty G X kX ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (erestr Pe :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
  typ (evar (wk I) kI :: evar X kX :: G) (ren (upr S) T) (tsort k) (usort k) /\
  tmeq (erestr Pe :: elock Msharp :: evar (wk (wk I)) kI :: evar (wk I) kI :: evar X kX :: G)
    (wk (ren (upr S) T)) (ren (upr S) (ren (upr S) T)) (tsort k) (usort k).
Proof.
  intros HI HX TT Hc. pose proof (isty_wf _ _ _ HI) as Hw. pose proof (wf_var _ _ _ Hw HX) as HwX.
  pose proof (wren_wk1 _ _ _ HwX) as w. pose proof (isty_wk _ _ _ _ _ HI HX) as HI1.
  split.
  - exact (ren_typ _ _ _ _ _ _ TT (wren_up_isty G I kI _ S HI1 w)).
  - (* the constancy premise, weakened past [x], as an equation of codes *)
    assert (wc : wren (erestr Pe :: elock Msharp :: evar (wk (wk I)) kI :: evar (wk I) kI :: evar X kX :: G)
                   (upr (upr S)) (erestr Pe :: elock Msharp :: evar (wk I) kI :: evar I kI :: G)).
    { pose proof (wren_up_isty G I kI _ S HI1 w) as w1.
      pose proof (ren_isty _ _ _ _ _ (isty_wk _ _ _ _ _ HI HI) w1) as HI2.
      pose proof (wren_up_isty _ _ _ _ _ HI2 w1) as w2.
      pose proof (wren_restr Pe _ _ _ (wren_lock Msharp _ _ _ w2)) as w4.
      rewrite !ren_wk in w4. exact w4. }
    pose proof (ren_tyeq _ _ _ _ _ _ Hc wc) as Hc1.
    rewrite <- wk_ren, <- ren_uprS_ren in Hc1.
    apply (proj1 (tyeq_code_pc _ _ _ _ (hp_erase _ (hp_here _ _)))) in Hc1.
    exact (eq_discharge _ _ _ _ _ _ (hp_here _ _) Hc1).
Qed.

(** [T' := letbox_ₑ z as boxₑ i in T], over [z : ●ₑ I]. *)
Definition descend (kI k : kind) (I T : tm) : tm :=
  tletbox Pe kI (usort k) (wk I) (tsort k) (tvar 0) (ren (upr S) T).

Lemma boxinst_descend kI k I T :
  boxinst Pe (descend kI k I T) = tletbox Pe kI (usort k) (wk I) (tsort k) (tcbox Pe (tvar 0)) (ren (upr S) T).
Proof.
  unfold boxinst, descend. cbn [subst]. f_equal.
  - unfold wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n; reflexivity.
  - rewrite subst_ren, ren_as_subst. apply subst_ext. intros [|n]; reflexivity.
Qed.

Theorem closedE_descend G I T kI k : isty G I kI ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (erestr Pe :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
  isty (evar (tclosed Pe kI I) (kG (lvl kI)) :: G) (descend kI k I T) k /\
  tyeq (evar I kI :: G) (boxinst Pe (descend kI k I T)) T k.
Proof.
  intros HI TT Hc. pose proof (isty_wf _ _ _ HI) as Hw.
  pose proof (isty_closed _ Pe _ _ HI) as HC. cbn [kpred] in HC.
  split.
  - destruct (fam_body _ _ _ _ _ _ _ HI HC TT Hc) as [Tb Hb].
    pose proof (wf_var _ _ _ Hw HC) as Hw1.
    pose proof (isty_wk _ _ _ _ _ HI HC) as HI1.
    assert (Tz : typ (evar (tclosed Pe kI I) (kG (lvl kI)) :: G) (tvar 0) (tclosed Pe kI (wk I)) (kpred Pe (lvl kI))).
    { apply ty_var; [exact Hw1 | apply look_here]. }
    apply decode.
    exact (ty_letboxE _ _ _ _ _ _ _ HI1 Tz (isty_sort _ _ (wf_var _ _ _ Hw1 (isty_closed _ Pe _ _ HI1))) Tb Hb).
  - destruct (fam_body _ _ _ _ _ _ _ HI HI TT Hc) as [Tb Hb].
    pose proof (wf_var _ _ _ Hw HI) as Hw1.
    pose proof (isty_wk _ _ _ _ _ HI HI) as HI1.
    assert (Ti : typ (evar I kI :: G) (tvar 0) (wk I) kI) by (apply ty_var; [exact Hw1 | apply look_here]).
    pose proof (closed_betaE _ _ _ _ _ _ _ Ti (isty_sort _ _ (wf_var _ _ _ Hw1 (isty_closed _ Pe _ _ HI1))) Tb Hb) as E.
    rewrite ce_inst_uprS in E. rewrite boxinst_descend. exact (tyeq_decode _ _ _ _ E).
Qed.
