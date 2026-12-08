(** * Parameterised types.

    SepTT has a type former [Param(I)] of families of codes over [I] whose
    types all have one shape (paper, Section "Parameterised types";
    notes/param-types.md):

    - Param-Intro: [λi. T : Param(I)] for [i : I ⊢ T : 𝕂], with the
      constancy premise of ∀-formation, [Γ, i, j : I, 🔒♯, ¶ ⊢ T ≅ T[j/i]];
    - Param-Elim: [F a : 𝕂] for [a : I], an ordinary code;
    - Param-β: [(λi. T) a ≡ T[a/i]];
    - Param-Irr: [Γ, i, j : I, ¶ ⊢ El(F i) ≅ El(F j)].

    The mechanised rule set is a superset of SepTT. It also has the ghost
    sorts and the erased phase [¶ₑ] of an earlier design, which SepTT no
    longer has. In it [Param] is definable as [Π(z : ●ₑI). 𝕂], with
    application at [boxₑ a] and the abstraction through [letbox_ₑ]. This
    file proves the four rules there. So every rule of SepTT is a rule, or
    an admissible rule, of the mechanised system, and the soundness of the
    mechanised translation ([SoundMain.soundness]) covers SepTT. *)

From Coq Require Import List Arith.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode NNfEAux CNfAux NFund1
  Functionality TyCong ShapeTransparency LocksPhase ClosedElim.

(** ** The encoding *)

Definition param (kI k : kind) (I : tm) : tm :=
  tpi (kG (lvl kI)) (usort k) (tclosed Pe kI I) (tsort k).

Definition psort (kI k : kind) : kind := kpi (kG (lvl kI)) (usort k).

Definition plam (kI k : kind) (I T : tm) : tm :=
  tlam (usort k) (tclosed Pe kI I) (descend kI k I T).

Definition papp (k : kind) (F a : tm) : tm := tapp (usort k) F (tcbox Pe a).

(** ** The constancy premise moves from [¶] to [¶ₑ] *)

Lemma tyeq_pc_pe D A B k : tyeq (erestr Pc :: elock Msharp :: D) A B k -> tyeq (erestr Pe :: elock Msharp :: D) A B k.
Proof.
  intros H. pose proof (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H)) as Hw.
  assert (w : wren (erestr Pe :: elock Msharp :: D) (fun n => n) (erestr Pc :: elock Msharp :: D)).
  { apply wren_restr_r; [exact (wren_wkr _ Pe Hw) | exact (hp_erase _ (hp_here _ _))]. }
  pose proof (ren_tyeq _ _ _ _ _ _ H w) as H'. rewrite !ren_id in H'. exact H'.
Qed.

(** ** Param-Form *)

Lemma ty_sort G k : wf G -> typ G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros Hw. destruct k; cbn; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma ty_param_code G I kI k : typ G I (tsort kI) (usort kI) ->
  typ G (param kI k I) (tsort (psort kI k)) (usort (psort kI k)).
Proof.
  intros TI. pose proof (ty_closedform _ Pe _ _ TI) as TC. cbn [kpred] in TC.
  unfold param, psort. apply ty_piform; [exact TC|].
  apply ty_sort. exact (wf_var _ _ _ (typ_wf _ _ _ _ TI) (decode _ _ _ TC)).
Qed.

Lemma isty_param G I kI k : isty G I kI -> isty G (param kI k I) (psort kI k).
Proof.
  intros HI. destruct (NDecl.isty_code _ _ _ HI) as [TI | [Hp TI]].
  - apply decode. exact (ty_param_code _ _ _ _ TI).
  - apply decode_erased; [exact Hp|]. exact (ty_param_code _ _ _ _ TI).
Qed.

(** ** The body of the abstraction *)

Lemma ty_descend G I T kI k : isty G I kI ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
  typ (evar (tclosed Pe kI I) (kG (lvl kI)) :: G) (descend kI k I T) (tsort k) (usort k).
Proof.
  intros HI TT Hc. apply tyeq_pc_pe in Hc. pose proof (isty_wf _ _ _ HI) as Hw.
  pose proof (isty_closed _ Pe _ _ HI) as HC. cbn [kpred] in HC.
  destruct (fam_body _ _ _ _ _ _ _ HI HC TT Hc) as [Tb Hb].
  pose proof (wf_var _ _ _ Hw HC) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HI HC) as HI1.
  assert (Tz : typ (evar (tclosed Pe kI I) (kG (lvl kI)) :: G) (tvar 0) (tclosed Pe kI (wk I)) (kpred Pe (lvl kI))).
  { apply ty_var; [exact Hw1 | apply look_here]. }
  exact (ty_letbox _ _ _ _ _ _ _ _ HI1 Tz (isty_sort _ _ (wf_var _ _ _ Hw1 (isty_closed _ Pe _ _ HI1))) Tb Hb).
Qed.

(** ** Param-Intro *)

Theorem ty_plam G I T kI k : isty G I kI ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
  typ G (plam kI k I T) (param kI k I) (psort kI k).
Proof.
  intros HI TT Hc. pose proof (isty_closed _ Pe _ _ HI) as HC. cbn [kpred] in HC.
  unfold plam, param, psort. apply ty_lam; [exact HC|]. exact (ty_descend _ _ _ _ _ HI TT Hc).
Qed.

(** ** Param-Elim *)

Theorem ty_papp G I F a kI k : isty G I kI ->
  typ G F (param kI k I) (psort kI k) -> typ G a I kI ->
  typ G (papp k F a) (tsort k) (usort k).
Proof.
  intros HI TF Ta. pose proof (isty_wf _ _ _ HI) as Hw. pose proof (isty_closed _ Pe _ _ HI) as HC. cbn [kpred] in HC.
  unfold papp. change (tsort k) with (inst1 (tsort k) (tcbox Pe a)).
  apply ty_app with (A := tclosed Pe kI I) (kA := kG (lvl kI)); [exact TF | exact (ty_cbox _ Pe _ _ _ Ta) |].
  exact (isty_sort _ _ (wf_var _ _ _ Hw HC)).
Qed.

(** ** Param-β *)

Lemma inst_descend kI k I T a :
  inst1 (descend kI k I T) (tcbox Pe a) = tletbox Pe kI (usort k) I (tsort k) (tcbox Pe a) T.
Proof.
  unfold descend, inst1. cbn [subst]. f_equal.
  - unfold wk. rewrite subst_ren. apply subst_var_id. intros n; reflexivity.
  - rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity.
Qed.

Theorem param_beta G I T a kI k : isty G I kI ->
  typ (evar I kI :: G) T (tsort k) (usort k) ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
  typ G a I kI ->
  tmeq G (papp k (plam kI k I T) a) (inst1 T a) (tsort k) (usort k).
Proof.
  intros HI TT Hc Ta. pose proof (isty_wf _ _ _ HI) as Hw.
  pose proof (isty_closed _ Pe _ _ HI) as HC. cbn [kpred] in HC.
  pose proof (ty_descend _ _ _ _ _ HI TT Hc) as TD.
  pose proof (pi_beta _ _ _ _ _ _ _ TD (ty_cbox _ Pe _ _ _ Ta)) as E1.
  rewrite inst_descend in E1. cbn [inst1 subst] in E1.
  unfold papp, plam. eapply eq_trans; [exact E1|].
  apply tyeq_pc_pe in Hc.
  (* the constancy premise of the eliminator, as an equation of codes *)
  assert (Hb0 : tmeq (erestr Pe :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T)
                  (wk (boxinst Pe (tsort k))) (usort k)).
  { cbn. apply (proj1 (tyeq_code_pc _ _ _ _ (hp_erase _ (hp_here _ _)))) in Hc.
    exact (eq_discharge _ _ _ _ _ _ (hp_here _ _) Hc). }
  exact (closed_beta _ _ _ _ _ _ _ _ Ta (isty_sort _ _ (wf_var _ _ _ Hw HC)) TT Hb0).
Qed.

(** ** Param-Irr *)

Lemma wk_param kI k I : wk (param kI k I) = param kI k (wk I).
Proof. reflexivity. Qed.

Theorem param_irr G I F kI k : isty G I kI -> typ G F (param kI k I) (psort kI k) ->
  tyeq (erestr Pc :: evar (wk I) kI :: evar I kI :: G)
    (papp k (wk (wk F)) (tvar 1)) (papp k (wk (wk F)) (tvar 0)) k.
Proof.
  intros HI TF. pose proof (isty_wf _ _ _ HI) as Hw.
  pose proof (wf_var _ _ _ Hw HI) as Hw1. pose proof (isty_wk _ _ _ _ _ HI HI) as HI1.
  pose proof (wf_var _ _ _ Hw1 HI1) as Hw2.
  pose proof (isty_wk _ _ _ _ _ HI1 HI1) as HI2.
  set (D := erestr Pe :: erestr Pc :: evar (wk I) kI :: evar I kI :: G).
  assert (HwD : wf D) by (apply wf_restr, wf_restr, Hw2).
  assert (HID : isty D (wk (wk I)) kI) by (apply isty_wkr, isty_wkr, HI2).
  assert (T0 : typ D (tvar 0) (wk (wk I)) kI) by (apply ty_var; [exact HwD | apply look_restr, look_restr, look_here]).
  assert (T1 : typ D (tvar 1) (wk (wk I)) kI)
    by (apply ty_var; [exact HwD | apply look_restr, look_restr, look_there, look_here]).
  assert (TF2 : typ D (wk (wk F)) (param kI k (wk (wk I))) (psort kI k)).
  { apply ty_wkr, ty_wkr. rewrite <- !wk_param. apply ty_wk; [|exact HI1]. apply ty_wk; [exact TF | exact HI]. }
  pose proof (isty_closed _ Pe _ _ HID) as HCD. cbn [kpred] in HCD.
  apply tyeq_decode_erased; [apply hp_here|].
  unfold papp.
  pose proof (cong_app _ _ _ _ _ _ (tsort k) _ _ (eq_refl' _ _ _ _ TF2)
                (ghost_irr _ _ _ _ _ (hp_here _ _) HCD (ty_cbox _ Pe _ _ _ T1) (ty_cbox _ Pe _ _ _ T0))
                (isty_sort _ _ (wf_var _ _ _ HwD HCD))) as E.
  exact E.
Qed.

(** Param-Irr in any context that proves [¶], for any two arguments. The
    form above is the instance at two fresh variables. *)
Theorem param_irr_gen G I F a b kI k : haspred G Pc -> isty G I kI ->
  typ G F (param kI k I) (psort kI k) -> typ G a I kI -> typ G b I kI ->
  tyeq G (papp k F a) (papp k F b) k.
Proof.
  intros Hp HI TF Ta Tb. pose proof (isty_wf _ _ _ HI) as Hw.
  set (D := erestr Pe :: G).
  assert (HwD : wf D) by (apply wf_restr, Hw).
  assert (HCD : isty D (tclosed Pe kI I) (kG (lvl kI))) by (apply isty_wkr; exact (isty_closed _ Pe _ _ HI)).
  apply tyeq_decode_erased; [exact Hp|]. unfold papp.
  pose proof (cong_app _ _ _ _ _ _ (tsort k) _ _ (eq_refl' _ _ _ _ (ty_wkr _ Pe _ _ _ TF))
                (ghost_irr _ _ _ _ _ (hp_here _ _) HCD (ty_cbox _ Pe _ _ _ (ty_wkr _ Pe _ _ _ Ta))
                   (ty_cbox _ Pe _ _ _ (ty_wkr _ Pe _ _ _ Tb)))
                (isty_sort _ _ (wf_var _ _ _ HwD HCD))) as E.
  exact E.
Qed.
