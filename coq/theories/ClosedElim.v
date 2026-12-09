(** * The eliminator of the closed modality: derived rules.

    The primitive eliminator of [●] ([ty_letbox], [closed_beta],
    [cong_letbox]) has a motive of any sort, with the constancy premise
    [Γ, i : A, j : A, 🔒♯, ¶ ⊢ u ≡ u[j/i] : C[box i/y]]. This file shows:

    + with a proposition motive the constancy premise holds, so the rules
      without it are derivable. Under [¶] the two boxes are equal
      (Prop-Irr), so the two instances of the motive are equal
      (functionality), and so are the two instances of the body
      (Prop-Irr);
    + [●A] and [∃(a : A). ⊤] are logically equivalent, both ways by the
      primitive eliminators: [●A → ∃(a : A). ⊤] by [letbox] into a
      proposition, [∃(a : A). ⊤ → ●A] by [unpack] into a proposition;
    + the payoff of a relevant motive: a family of codes [T] over [i : I]
      that is constant under [🔒♯, ¶] descends to a family [T'] over
      [z : ● I] with [T'[box i/z] ≅ T]. *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl ShapeTransparency Presup DeclAdm.

(** ** Syntactic facts *)

Lemma ce_wk_boxinst B : wk (boxinst B) = inst1 (ren (upr (fun n => S (S n))) B) (tcbox (tvar 1)).
Proof. unfold boxinst, inst1, wk. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma ce_uprS_boxinst B : ren (upr S) (boxinst B) = inst1 (ren (upr (fun n => S (S n))) B) (tcbox (tvar 0)).
Proof. unfold boxinst, inst1. rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma ce_boxinst_wk X : boxinst (wk X) = wk X.
Proof. unfold boxinst, wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n; reflexivity. Qed.

Lemma ce_inst_uprS T : inst1 (ren (upr S) T) (tvar 0) = T.
Proof. unfold inst1. rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity. Qed.

(** ** [∃(a : A). ⊤], a proposition *)

Lemma ce_unit_cst G A k : isty G A k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk tunit) (ren (upr S) tunit) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw.
  apply tyeq_refl, decode, ty_unitform.
  apply wf_restr, wf_lock, wf_var; [apply wf_var; [exact Hw | exact HA] | exact (isty_wk _ _ _ _ _ HA HA)].
Qed.

Lemma isty_exunit G A k : isty G A k -> isty G (texists k kP A tunit) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw.
  apply decode. apply ty_existsform; [exact (isty_code _ _ _ HA) | apply ty_unitform, wf_var; [exact Hw | exact HA] |].
  exact (ce_unit_cst _ _ _ HA).
Qed.

(** ** A proposition motive *)

(** The constancy premise holds for a proposition motive. *)
Lemma lb_cst_prop G A B b k : isty G A k ->
  isty (evar (tclosed k A) kP :: G) B kP ->
  typ (evar A k :: G) b (boxinst B) kP ->
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kP.
Proof.
  intros HA HB Tb.
  pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (wf_restr _ Hw2) as HwL.
  assert (HpL : haspred (erestr :: evar (wk A) k :: evar A k :: G)) by apply hp_here.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ Hw2) (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)))
    as w0. cbn beta in w0.
  pose proof (ren_isty _ _ _ _ _ (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) w0) as HCs. cbn [ren] in HCs.
  pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty G (tclosed k A) _ _ _ HCs w0)) as HC.
  assert (Tv0 : typ (erestr :: evar (wk A) k :: evar A k :: G) (tvar 0) (ren (fun n => S (S n)) A) k).
  { rewrite <- st_wk2. apply ty_var; [exact HwL | apply look_restr, look_here]. }
  assert (Tv1 : typ (erestr :: evar (wk A) k :: evar A k :: G) (tvar 1) (ren (fun n => S (S n)) A) k).
  { rewrite <- st_wk2. apply ty_var; [exact HwL | apply look_restr, look_there, look_here]. }
  pose proof (ty_cbox _ _ _ _ Tv0) as Tb0. pose proof (ty_cbox _ _ _ _ Tv1) as Tb1.
  pose proof (prop_irr _ _ _ _ HpL HCs Tb0 Tb1) as Ea.
  pose proof (inst_cong _ _ _ _ _ _ _ HCs HC Tb0 Tb1 Ea) as EC.
  pose proof (ty_wkr _ _ _ _ (ren_typ _ _ _ _ _ _ Tb (wren_wk1 _ _ _ Hw2))) as T1.
  pose proof (ty_wkr _ _ _ _ (ren_typ _ _ _ _ _ _ Tb (wren_up_isty G A k _ S HA1 (wren_wk1 _ _ _ Hw1)))) as T2.
  change (ren S b) with (wk b) in T1. change (ren S (boxinst B)) with (wk (boxinst B)) in T1.
  rewrite ce_wk_boxinst in T1 |- *. rewrite ce_uprS_boxinst in T2.
  pose proof (ty_conv _ _ _ _ _ T2 EC) as T2'.
  pose proof (isty_subst _ _ _ _ _ _ HC Tb1) as HT.
  apply tmeq_phase_sharp.
  exact (prop_irr _ _ _ _ HpL HT T1 T2').
Qed.

Lemma ty_letbox_prop G A B a b k : isty G A k ->
  typ G a (tclosed k A) kP ->
  isty (evar (tclosed k A) kP :: G) B kP ->
  typ (evar A k :: G) b (boxinst B) kP -> typ G (tletbox k kP A B a b) (inst1 B a) kP.
Proof. intros HA Ta HB Tb. exact (ty_letbox _ _ _ _ _ _ _ HA Ta HB Tb (lb_cst_prop _ _ _ _ _ HA HB Tb)). Qed.

Lemma closed_beta_prop G A B a b k : typ G a A k ->
  isty (evar (tclosed k A) kP :: G) B kP ->
  typ (evar A k :: G) b (boxinst B) kP ->
  tmeq G (tletbox k kP A B (tcbox a) b) (inst1 b a) (inst1 B (tcbox a)) kP.
Proof.
  intros Ta HB Tb. pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Tb))) as HA.
  exact (closed_beta _ _ _ _ _ _ _ Ta HB Tb (lb_cst_prop _ _ _ _ _ HA HB Tb)).
Qed.

(** The congruence takes the typing of the two bodies, which the Coq rules
    do not derive from their equation. *)
Lemma cong_letbox_prop G A A' B B' a a' b b' k : tyeq G A A' k ->
  tyeq (evar (tclosed k A) kP :: G) B B' kP ->
  tmeq G a a' (tclosed k A) kP ->
  tmeq (evar A k :: G) b b' (boxinst B) kP ->
  tmeq G (tletbox k kP A B a b) (tletbox k kP A' B' a' b') (inst1 B a) kP.
Proof.
  intros EA EB Ea Eb. pose proof (tyeq_isty_l _ _ _ _ EB) as HB.
  pose proof (tmeq_typ_l _ _ _ _ _ Eb) as Tb. pose proof (tmeq_typ_r _ _ _ _ _ Eb) as Tb'.
  pose proof (tyeq_isty_l _ _ _ _ EA) as HA.
  exact (cong_letbox _ _ _ _ _ _ _ _ _ _ _ EA EB Ea Eb (lb_cst_prop _ _ _ _ _ HA HB Tb)
           (lb_cst_prop _ _ _ _ _ HA HB Tb')).
Qed.

(** ** [●A] and [∃(a : A). ⊤] *)

(** [●A → ∃(a : A). ⊤], by [letbox] into a proposition:
    [s ↦ letbox s as box i in pack(i, ⋆)]. *)
Definition cex (k : kind) (A s : tm) : tm :=
  tletbox k kP A (wk (texists k kP A tunit)) s (tpack k kP (tvar 0) tstar).

Lemma ce_pack_typ G A k : isty G A k ->
  typ (evar A k :: G) (tpack k kP (tvar 0) tstar) (boxinst (wk (texists k kP A tunit))) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  rewrite ce_boxinst_wk. change (wk (texists k kP A tunit)) with (texists k kP (wk A) tunit).
  apply (ty_pack _ _ _ _ _ k kP HA1); [apply decode, ty_unitform, wf_var; [exact Hw1 | exact HA1]
                                      | exact (ce_unit_cst _ _ _ HA1) | apply ty_var; [exact Hw1 | apply look_here]
                                      | apply ty_star, Hw1].
Qed.

Lemma ty_cex G A s k : isty G A k -> typ G s (tclosed k A) kP -> typ G (cex k A s) (texists k kP A tunit) kP.
Proof.
  intros HA Ts.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ _ _ HA) as HC.
  pose proof (ty_letbox_prop _ _ _ _ _ _ HA Ts (isty_wk _ _ _ _ _ HE HC) (ce_pack_typ _ _ _ HA)) as T.
  unfold cex. rewrite inst1_wk in T. exact T.
Qed.

Lemma cex_beta G A a k : typ G a A k ->
  tmeq G (cex k A (tcbox a)) (tpack k kP a tstar) (texists k kP A tunit) kP.
Proof.
  intros Ta. pose proof (typ_isty _ _ _ _ Ta) as HA.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ _ _ HA) as HC.
  pose proof (closed_beta_prop _ _ _ _ _ _ Ta (isty_wk _ _ _ _ _ HE HC) (ce_pack_typ _ _ _ HA)) as E.
  unfold cex. rewrite inst1_wk in E. exact E.
Qed.

(** [∃(a : A). ⊤ → ●A], by [unpack] into a proposition:
    [s ↦ unpack s as (i, _) in box i]. *)
Definition xce (k : kind) (A s : tm) : tm :=
  tunpack k kP kP A tunit (wk (tclosed k A)) (tcbox (tvar 1)) s.

Lemma ce_box_typ G A k : isty G A k ->
  typ (evar tunit kP :: evar A k :: G) (tcbox (tvar 1)) (subst (packI k kP) (wk (tclosed k A))) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (decode _ _ _ (ty_unitform _ Hw1)) as HU. pose proof (wf_var _ _ _ Hw1 HU) as Hw2.
  rewrite st_packI_wk. cbn [ren]. rewrite <- st_wk2.
  apply (ty_cbox _ _ _ k). apply ty_var; [exact Hw2 | apply look_there, look_here].
Qed.

(** The body premise of [unpack]: the motive is a proposition. *)
Lemma ce_box_cst G A k : isty G A k ->
  tmeq (erestr :: elock Msharp :: evar (wk tunit) kP :: evar (wk A) k :: evar A k :: G)
    (ren (upr S) (tcbox (tvar 1))) (ren (upr (upr S)) (tcbox (tvar 1)))
    (ren (upr S) (subst (packI k kP) (wk (tclosed k A)))) kP.
Proof.
  intros HA. pose proof (isty_wf _ _ _ HA) as Hw. pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1. pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (isty_wk _ _ _ _ _ HA1 HA1) as HA2.
  assert (HU : isty (evar (wk A) k :: evar A k :: G) (wk tunit) kP) by exact (decode _ _ _ (ty_unitform _ Hw2)).
  pose proof (wf_var _ _ _ Hw2 HU) as Hw3.
  pose proof (isty_wkr _ _ _ (isty_closed _ _ _ (isty_wk _ _ _ _ _ HA2 HU))) as HC3.
  pose proof (wf_restr _ Hw3) as HwL.
  rewrite st_packI_wk. cbn [ren upr].
  replace (ren (upr S) (ren (fun n => S (S n)) A)) with (wk (wk (wk A))) by (unfold wk; rewrite !ren_ren; reflexivity).
  apply tmeq_phase_sharp.
  apply prop_irr; [apply hp_here | exact HC3 | |].
  - apply (ty_cbox _ _ _ k). apply ty_var; [exact HwL | apply look_restr, look_there, look_there, look_here].
  - apply (ty_cbox _ _ _ k). apply ty_var; [exact HwL | apply look_restr, look_there, look_here].
Qed.

Lemma ty_xce G A s k : isty G A k -> typ G s (texists k kP A tunit) kP -> typ G (xce k A s) (tclosed k A) kP.
Proof.
  intros HA Ts. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ _ _ HA) as HC.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HA (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) (ce_unit_cst _ _ _ HA)
                (isty_wk _ _ _ _ _ HC HE) (ce_box_typ _ _ _ HA) (ce_box_cst _ _ _ HA) Ts) as T.
  unfold xce. rewrite inst1_wk in T. exact T.
Qed.

Lemma xce_beta G A a k : typ G a A k ->
  tmeq G (xce k A (tpack k kP a tstar)) (tcbox a) (tclosed k A) kP.
Proof.
  intros Ta. pose proof (typ_isty _ _ _ _ Ta) as HA. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (isty_exunit _ _ _ HA) as HE. pose proof (isty_closed _ _ _ HA) as HC.
  pose proof (exists_beta _ _ _ _ _ _ _ _ _ _ HA (decode _ _ _ (ty_unitform _ (wf_var _ _ _ Hw HA))) (ce_unit_cst _ _ _ HA)
                (isty_wk _ _ _ _ _ HC HE) (ce_box_typ _ _ _ HA) (ce_box_cst _ _ _ HA) Ta (ty_star _ Hw)) as E.
  unfold xce. rewrite inst1_wk in E. exact E.
Qed.

(** ** Families over [● I] *)

(** A family of codes over [i : I], constant under [🔒♯, ¶], over a
    context extended by any [x : X]. *)
Lemma fam_body G I T kI k X kX : isty G I kI -> isty G X kX ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tmeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) (tsort k) (usort k) ->
  typ (evar (wk I) kI :: evar X kX :: G) (ren (upr S) T) (tsort k) (usort k) /\
  tmeq (erestr :: elock Msharp :: evar (wk (wk I)) kI :: evar (wk I) kI :: evar X kX :: G)
    (wk (ren (upr S) T)) (ren (upr S) (ren (upr S) T)) (tsort k) (usort k).
Proof.
  intros HI HX TT Hc. pose proof (isty_wf _ _ _ HI) as Hw. pose proof (wf_var _ _ _ Hw HX) as HwX.
  pose proof (wren_wk1 _ _ _ HwX) as w. pose proof (isty_wk _ _ _ _ _ HI HX) as HI1.
  split.
  - exact (ren_typ _ _ _ _ _ _ TT (wren_up_isty G I kI _ S HI1 w)).
  - pose proof (ren_tmeq _ _ _ _ _ _ _ Hc (wren_cst _ _ _ _ _ w HI)) as Hc1.
    rewrite ren_wk, ren_uprS_wk_ren in Hc1. exact Hc1.
Qed.

(** [T' := letbox z as box i in T], over [z : ● I]. *)
Definition descend (kI k : kind) (I T : tm) : tm :=
  tletbox kI (usort k) (wk I) (tsort k) (tvar 0) (ren (upr S) T).

Lemma boxinst_descend kI k I T :
  boxinst (descend kI k I T) = tletbox kI (usort k) (wk I) (tsort k) (tcbox (tvar 0)) (ren (upr S) T).
Proof.
  unfold boxinst, descend. cbn [subst]. f_equal.
  - unfold wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n; reflexivity.
  - rewrite subst_ren, ren_as_subst. apply subst_ext. intros [|n]; reflexivity.
Qed.

Theorem closed_descend G I T kI k : isty G I kI ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tmeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) (tsort k) (usort k) ->
  isty (evar (tclosed kI I) kP :: G) (descend kI k I T) k /\
  tyeq (evar I kI :: G) (boxinst (descend kI k I T)) T k.
Proof.
  intros HI TT Hc. pose proof (isty_wf _ _ _ HI) as Hw.
  pose proof (isty_closed _ _ _ HI) as HC.
  split.
  - destruct (fam_body _ _ _ _ _ _ _ HI HC TT Hc) as [Tb Hb].
    pose proof (wf_var _ _ _ Hw HC) as Hw1.
    pose proof (isty_wk _ _ _ _ _ HI HC) as HI1.
    assert (Tz : typ (evar (tclosed kI I) kP :: G) (tvar 0) (tclosed kI (wk I)) kP).
    { apply ty_var; [exact Hw1 | apply look_here]. }
    apply decode.
    exact (ty_letbox _ _ _ _ _ _ _ HI1 Tz (isty_univ _ _ (wf_var _ _ _ Hw1 (isty_closed _ _ _ HI1))) Tb Hb).
  - destruct (fam_body _ _ _ _ _ _ _ HI HI TT Hc) as [Tb Hb].
    pose proof (wf_var _ _ _ Hw HI) as Hw1.
    pose proof (isty_wk _ _ _ _ _ HI HI) as HI1.
    assert (Ti : typ (evar I kI :: G) (tvar 0) (wk I) kI) by (apply ty_var; [exact Hw1 | apply look_here]).
    pose proof (closed_beta _ _ _ _ _ _ _ Ti (isty_univ _ _ (wf_var _ _ _ Hw1 (isty_closed _ _ _ HI1))) Tb Hb) as E.
    rewrite ce_inst_uprS in E. rewrite boxinst_descend. exact (tyeq_decode _ _ _ _ E).
Qed.
