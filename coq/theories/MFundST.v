(** * Fundamental lemma, layer e: shape transparency (second pass).

    At [¶ₑ] the validity-only formers compute away: the codes [○_c A],
    [♭A] and [♯A] reduce to [A], and [∀(i:A).B], [∃(i:A).B] to [B] at
    the error point of [A]; the introductions and eliminations of these
    types reduce to their content ([NRed.v]). Every rule about them is
    therefore valid by anti-reduction ([f_red2]), from the validity of
    the reduct. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift ShapeTransparency NLRe
  NLReReflect MLRe NNfE NNfEAux NNfERen NNfESound MNf MNfHead MLReProps MLReWk MLReRefl MLReConv MLReReflect MLReAnti
  MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5 MFund6 MFund7 MFund8 MFund9 MFundSig MFundSum
  MFund10 MFundCoe.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Anti-reduction at the level of validity *)

Definition RedAt2 G t t' A k : Prop := forall D s s', wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  redTm D (subst s t) (subst s t') (subst s A) k.

Lemma f_red2 G t t' A k : RedAt2 G t t' A k -> VTm2 G t' A k -> VTmEq2 G t t' A k.
Proof.
  intros R Vt. vstart2. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  exists P. splits2; [exact X | exact E |].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H) as [h _].
  destruct (LRl_antired2 _ _ _ _ _ X _ _ (R D s s' Hw Hp V) h) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X H1 H).
Qed.

Lemma f_red_tm2 G t t' A k : RedAt2 G t t' A k -> VTm2 G t' A k -> VTm2 G t A k.
Proof. intros R Vt. exact (VTmEq_refl_l2 _ _ _ _ _ (f_red2 _ _ _ _ _ R Vt)). Qed.

(** Two terms that reduce to equal terms are equal. *)
Lemma f_red_both2 G t t' u u' A k : RedAt2 G t t' A k -> RedAt2 G u u' A k -> VTmEq2 G t' u' A k -> VTmEq2 G t u A k.
Proof.
  intros R1 R2 E.
  exact (f_eq_trans2 _ _ _ _ _ _ (f_red2 _ _ _ _ _ R1 (VTmEq_refl_l2 _ _ _ _ _ E))
           (f_eq_trans2 _ _ _ _ _ _ E (f_eq_sym2 _ _ _ _ _ (f_red2 _ _ _ _ _ R2 (VTmEq_refl_r2 _ _ _ _ _ E))))).
Qed.

Lemma red12 D t t' A k : red phe t t' -> typ D t A k -> typ D t' A k -> tmeq D t t' A k -> redTm D t t' A k.
Proof. intros R T1 T2 E. repeat split; [apply reds_one, R | assumption ..]. Qed.

Lemma Vesc2 G t A k D s s' : VTm2 G t A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G -> typ D (subst s t) (subst s A) k.
Proof. intros Vt Hw Hp V. exact (proj1 (VTm_esc2 _ _ _ _ _ _ _ _ Vt Hw Hp V)). Qed.

Lemma Vesc_ty2 G A k D s s' : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G -> isty D (subst s A) k.
Proof. intros VA Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))). Qed.

Lemma VTy_unrestr2 G P A k : VTy2 (erestr P :: G) A k -> VTy2 G A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_restr2 _ _ _ _ P Hp V)). Qed.
Lemma VTm_unrestr2 G P t A k : VTm2 (erestr P :: G) t A k -> VTm2 G t A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_restr2 _ _ _ _ P Hp V)). Qed.
Lemma VTmEq_unrestr2 G P t u A k : VTmEq2 (erestr P :: G) t u A k -> VTmEq2 G t u A k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_restr2 _ _ _ _ P Hp V)). Qed.
Lemma VTyEq_unrestr2 G P A B k : VTyEq2 (erestr P :: G) A B k -> VTyEq2 G A B k.
Proof. intros VA. vstart2. exact (VA D s s' Hw Hp (VSubEq_restr2 _ _ _ _ P Hp V)). Qed.

(** Equal terms related by a type equality (a chain through the content). *)
Lemma f_chain2 G t t' u u' A A' k : VTmEq2 G t t' A k -> VTmEq2 G u u' A k -> VTmEq2 G t' u' A' k -> VTyEq2 G A' A k ->
  VTmEq2 G t u A k.
Proof.
  intros E1 E2 E VAA. exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ (f_eq_conv2 _ _ _ _ _ _ E VAA) (f_eq_sym2 _ _ _ _ _ E2))).
Qed.

(** ** Kinds *)

Lemma kle_kpi2 kA k : kle k (kpi kA k).
Proof. destruct k; cbn; [lia | lia | exact I]. Qed.

Lemma f_eq_cumulT_n2 G A B i n : VTmEq2 G A B (tsort (kT i)) (usort (kT i)) ->
  VTmEq2 G A B (tsort (kT (n + i))) (usort (kT (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply f_eq_cumulT2, IH, H]. Qed.

Lemma f_eq_cumulG_n2 G A B i n : VTmEq2 G A B (tsort (kG i)) (usort (kG i)) ->
  VTmEq2 G A B (tsort (kG (n + i))) (usort (kG (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply f_eq_cumulG2, IH, H]. Qed.

Lemma f_eq_cumul_kpi2 G A B kA k : VTmEq2 G A B (tsort k) (usort k) ->
  VTmEq2 G A B (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros H. destruct k as [i|i|]; cbn [kpi]; [| | exact H].
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply f_eq_cumulT_n2, H.
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply f_eq_cumulG_n2, H.
Qed.

(** ** The error point *)

Lemma f_star_empty2 G : VTm2 G tstar tempty kP.
Proof.
  vstart2. cbn [subst]. assert (Hi : isty D tempty kP) by (apply decode, ty_emptyform, Hw).
  pose proof (prop_star_c _ _ (hp_erase _ Hp) Hi) as T.
  exists (propPack D tempty kP). split; [apply LRl_prop2; assumption |]. split; [cbn; split; [exact Hi | apply tyeq_refl', Hi] |].
  cbn. unfold irrTmEq. splits2; [exact T | exact T | apply eq_refl', T].
Qed.

Lemma f_errt2 G A k : VTy2 G A k -> VTm2 G (errt k A) A k.
Proof. intros VA. unfold errt. exact (f_exfalso2 _ _ _ _ (f_star_empty2 G) VA). Qed.

Lemma errt_typ2 D X k : haspred D Pe -> isty D X k -> typ D (errt k X) X k.
Proof. intros Hp HX. exact (errt_typ_c _ _ _ (hp_erase _ Hp) HX). Qed.

(** ** [○_c] *)

Lemma f_st_open2 G A k : VTm2 G A (tsort k) (usort k) -> VTmEq2 G (topen Pc k A) A (tsort k) (usort k).
Proof.
  intros VA. apply f_red2; [| exact VA]. vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ VA Hw Hp V) as TA. cbn [subst] in TA |- *.
  apply red12; [apply r_open_st, holds_e2 | apply ty_openform, ty_wkr, TA | exact TA | apply st_open; assumption].
Qed.

Lemma VTyEq_open_st2 G A k : VTy2 G A k -> VTyEq2 G (topen Pc k A) A k.
Proof. intros VA. exact (f_tyeq_decode2 _ _ _ _ (f_st_open2 _ _ _ (VTy_code2 _ _ _ VA))). Qed.

Lemma f_openform2 G P A k : VTm2 (erestr P :: G) A (tsort k) (usort k) -> VTm2 G (topen P k A) (tsort k) (usort k).
Proof.
  destruct P; intros VA; [| exact (f_openform_e2 _ _ _ VA)].
  exact (VTmEq_refl_l2 _ _ _ _ _ (f_st_open2 _ _ _ (VTm_unrestr2 _ _ _ _ _ VA))).
Qed.

Lemma f_cong_open2 G P A A' k : VTmEq2 (erestr P :: G) A A' (tsort k) (usort k) ->
  VTmEq2 G (topen P k A) (topen P k A') (tsort k) (usort k).
Proof.
  destruct P; intros VA; [| exact (f_cong_open_e2 _ _ _ _ VA)].
  pose proof (VTmEq_unrestr2 _ _ _ _ _ _ VA) as VA'.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_st_open2 _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VA')) (f_st_open2 _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VA'))
           VA' (f_tyeq_refl2 _ _ _ (VTm_VTy2 _ _ _ _ _ VA'))).
Qed.

Lemma f_box_st2 G a A k : VTm2 G a A k -> VTmEq2 G (tbox Pc a) a (topen Pc k A) k.
Proof.
  intros Va. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. apply f_red2.
  2: exact (f_ty_conv2 _ _ _ _ _ Va (f_tyeq_sym2 _ _ _ _ (VTyEq_open_st2 _ _ _ VA))).
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof (hp_erase _ Hp) as Hpc. cbn [subst].
  apply red12; [apply r_box_st, holds_e2 | apply ty_box, ty_wkr, Ta |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (tyeq_st_open _ _ _ Hpc HiA))) | exact (box_st _ _ _ _ Hpc HiA Ta)].
Qed.

Lemma f_unbox_st2 G a A k : VTm2 G a (topen Pc k A) k -> VTy2 G A k -> VTmEq2 G (tunbox Pc a) a A k.
Proof.
  intros Va VA. pose proof (f_ty_conv2 _ _ _ _ _ Va (VTyEq_open_st2 _ _ _ VA)) as Va'. apply f_red2; [| exact Va'].
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc2 _ _ _ _ _ _ _ Va' Hw Hp V) as Ta'.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA. pose proof (hp_erase _ Hp) as Hpc. cbn [subst] in Ta |- *.
  apply red12; [apply r_unbox_st, holds_e2 | exact (ty_unbox _ _ _ _ _ Ta Hpc HiA) | exact Ta' |
    exact (st_unbox_gen _ _ _ _ Hpc HiA Ta)].
Qed.

Lemma f_box2 G P a A k : VTm2 (erestr P :: G) a A k -> VTm2 G (tbox P a) (topen P k A) k.
Proof.
  destruct P; intros Va; [| exact (f_box_e2 _ _ _ _ Va)].
  exact (VTmEq_refl_l2 _ _ _ _ _ (f_box_st2 _ _ _ _ (VTm_unrestr2 _ _ _ _ _ Va))).
Qed.

Lemma f_cong_box2 G P a a' A k : VTmEq2 (erestr P :: G) a a' A k -> VTmEq2 G (tbox P a) (tbox P a') (topen P k A) k.
Proof.
  destruct P; intros Va; [| exact (f_cong_box_e2 _ _ _ _ _ Va)].
  pose proof (VTmEq_unrestr2 _ _ _ _ _ _ Va) as Va'. pose proof (VTm_VTy2 _ _ _ _ _ Va') as VA.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_box_st2 _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ Va')) (f_box_st2 _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Va'))
           Va' (f_tyeq_sym2 _ _ _ _ (VTyEq_open_st2 _ _ _ VA))).
Qed.

Lemma f_unbox2 G P a A k : VTm2 G a (topen P k A) k -> haspred G P -> VTy2 G A k -> VTm2 G (tunbox P a) A k.
Proof.
  destruct P; intros Va _ VA; [| exact (f_unbox_e2 _ _ _ _ Va VA)].
  exact (VTmEq_refl_l2 _ _ _ _ _ (f_unbox_st2 _ _ _ _ Va VA)).
Qed.

Lemma f_cong_unbox2 G P a a' A k : VTmEq2 G a a' (topen P k A) k -> haspred G P -> VTy2 G A k ->
  VTmEq2 G (tunbox P a) (tunbox P a') A k.
Proof.
  destruct P; intros Va _ VA; [| exact (f_cong_unbox_e2 _ _ _ _ _ Va VA)].
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_unbox_st2 _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ Va) VA)
           (f_unbox_st2 _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Va) VA) Va (VTyEq_open_st2 _ _ _ VA)).
Qed.

Lemma f_open_beta2 G P a A k : VTm2 G a A k -> haspred G P -> VTmEq2 G (tunbox P (tbox P a)) a A k.
Proof.
  destruct P; intros Va _; [| exact (f_open_beta_e2 _ _ _ _ Va)].
  pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA. pose proof (f_box_st2 _ _ _ _ Va) as E.
  exact (f_eq_trans2 _ _ _ _ _ _ (f_unbox_st2 _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ E) VA)
           (f_eq_conv2 _ _ _ _ _ _ E (VTyEq_open_st2 _ _ _ VA))).
Qed.

Lemma f_open_eta2 G P a b A k : VTm2 G a (topen P k A) k -> VTm2 G b (topen P k A) k ->
  VTmEq2 (erestr P :: G) (tunbox P a) (tunbox P b) A k -> VTmEq2 G a b (topen P k A) k.
Proof.
  destruct P; intros Va Vb Ve; [| exact (f_open_eta_e2 _ _ _ _ _ Va Vb Ve)].
  pose proof (VTmEq_unrestr2 _ _ _ _ _ _ Ve) as Ve'. pose proof (VTm_VTy2 _ _ _ _ _ Ve') as VA.
  pose proof (f_unbox_st2 _ _ _ _ Va VA) as Ea. pose proof (f_unbox_st2 _ _ _ _ Vb VA) as Eb.
  apply (f_eq_conv2 _ _ _ A); [| exact (f_tyeq_sym2 _ _ _ _ (VTyEq_open_st2 _ _ _ VA))].
  exact (f_eq_trans2 _ _ _ _ _ _ (f_eq_sym2 _ _ _ _ _ Ea) (f_eq_trans2 _ _ _ _ _ _ Ve' Eb)).
Qed.

(** ** [♭] *)

Lemma f_st_flat2 G A k : VTm2 G A (tsort k) (usort k) -> VTmEq2 G (tflat k A) A (tsort k) (usort k).
Proof.
  intros VA. apply f_red2; [| exact VA]. vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ VA Hw Hp V) as TA. cbn [subst] in TA |- *.
  apply red12; [apply r_flat_st, holds_e2 | apply ty_flatform, typ_flat_in_phase, TA; apply hp_erase, Hp | exact TA |
    apply st_flat; assumption].
Qed.

Lemma VTyEq_flat_st2 G A k : VTy2 G A k -> VTyEq2 G (tflat k A) A k.
Proof. intros VA. exact (f_tyeq_decode2 _ _ _ _ (f_st_flat2 _ _ _ (VTy_code2 _ _ _ VA))). Qed.

Lemma f_flatform2 G A k : VTm2 (elock Mflat :: G) A (tsort k) (usort k) -> VTm2 G (tflat k A) (tsort k) (usort k).
Proof. intros VA. exact (VTmEq_refl_l2 _ _ _ _ _ (f_st_flat2 _ _ _ (VTm_unlock2 _ _ _ _ _ VA))). Qed.

Lemma f_cong_flat2 G A A' k : VTmEq2 (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEq2 G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof.
  intros VA. pose proof (VTmEq_unlock2 _ _ _ _ _ _ VA) as VA'.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_st_flat2 _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VA')) (f_st_flat2 _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VA'))
           VA' (f_tyeq_refl2 _ _ _ (VTm_VTy2 _ _ _ _ _ VA'))).
Qed.

Lemma f_fint_st2 G a A k : VTy2 G A k -> VTm2 G a A k -> VTmEq2 G (tfint a) a (tflat k A) k.
Proof.
  intros VA Va. apply f_red2.
  2: exact (f_ty_conv2 _ _ _ _ _ Va (f_tyeq_sym2 _ _ _ _ (VTyEq_flat_st2 _ _ _ VA))).
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof (hp_erase _ Hp) as Hpc. cbn [subst].
  pose proof (isty_flat_in_phase _ _ _ Hpc HiA) as HiAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc Ta) as Taf.
  apply red12; [apply r_fint_st, holds_e2 | exact (ty_fint _ _ _ _ HiAf Taf) |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (tyeq_st_flat _ _ _ Hpc HiA))) | exact (st_fint_gen _ _ _ _ Hpc HiAf Taf)].
Qed.

Lemma f_cong_fint2 G A a a' k : VTy2 (elock Mflat :: G) A k -> VTmEq2 (elock Mflat :: G) a a' A k ->
  VTmEq2 G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros VA Va. pose proof (VTy_unlock2 _ _ _ _ VA) as VA'. pose proof (VTmEq_unlock2 _ _ _ _ _ _ Va) as Va'.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_fint_st2 _ _ _ _ VA' (VTmEq_refl_l2 _ _ _ _ _ Va'))
           (f_fint_st2 _ _ _ _ VA' (VTmEq_refl_r2 _ _ _ _ _ Va')) Va' (f_tyeq_sym2 _ _ _ _ (VTyEq_flat_st2 _ _ _ VA'))).
Qed.

Lemma f_fint2 G A a k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) a A k -> VTm2 G (tfint a) (tflat k A) k.
Proof. apply f_cong_fint2. Qed.

(** ** [♯] *)

Lemma f_st_sharp2 G A k : VTm2 G A (tsort k) (usort k) -> VTmEq2 G (tsharp k A) A (tsort k) (usort k).
Proof.
  intros VA. apply f_red2; [| exact VA]. vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ VA Hw Hp V) as TA. cbn [subst] in TA |- *.
  apply red12; [apply r_sharp_st, holds_e2 | apply ty_sharpform, TA | exact TA | apply st_sharp; assumption].
Qed.

Lemma VTyEq_sharp_st2 G A k : VTy2 G A k -> VTyEq2 G (tsharp k A) A k.
Proof. intros VA. exact (f_tyeq_decode2 _ _ _ _ (f_st_sharp2 _ _ _ (VTy_code2 _ _ _ VA))). Qed.

Lemma f_sharpform2 G A k : VTm2 G A (tsort k) (usort k) -> VTm2 G (tsharp k A) (tsort k) (usort k).
Proof. intros VA. exact (VTmEq_refl_l2 _ _ _ _ _ (f_st_sharp2 _ _ _ VA)). Qed.

Lemma f_cong_sharp2 G A A' k : VTmEq2 G A A' (tsort k) (usort k) ->
  VTmEq2 G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof.
  intros VA.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_st_sharp2 _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VA)) (f_st_sharp2 _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VA))
           VA (f_tyeq_refl2 _ _ _ (VTm_VTy2 _ _ _ _ _ VA))).
Qed.

Lemma f_sint_st2 G a A k : VTy2 G A k -> VTm2 G a A k -> VTmEq2 G (tsint a) a (tsharp k A) k.
Proof.
  intros VA Va. apply f_red2.
  2: exact (f_ty_conv2 _ _ _ _ _ Va (f_tyeq_sym2 _ _ _ _ (VTyEq_sharp_st2 _ _ _ VA))).
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof (hp_erase _ Hp) as Hpc. cbn [subst].
  apply red12; [apply r_sint_st, holds_e2 | exact (ty_sint _ _ _ _ HiA (typ_sharp_in _ _ _ _ Ta)) |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (tyeq_st_sharp _ _ _ Hpc HiA))) |
    exact (sint_st _ _ _ _ Hpc HiA (typ_sharp_in _ _ _ _ Ta))].
Qed.

Lemma f_sel_st2 G M A k : VTy2 G A k -> VTm2 G M (tsharp k A) k -> VTmEq2 G (tsel M) M A k.
Proof.
  intros VA VM. pose proof (f_ty_conv2 _ _ _ _ _ VM (VTyEq_sharp_st2 _ _ _ VA)) as VM'. apply f_red2; [| exact VM'].
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ VM Hw Hp V) as TM. pose proof (Vesc2 _ _ _ _ _ _ _ VM' Hw Hp V) as TM'.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA. pose proof (hp_erase _ Hp) as Hpc. cbn [subst] in TM |- *.
  pose proof (isty_flat_in_phase _ _ _ Hpc HiA) as HiAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc TM) as TMf.
  apply red12; [apply r_sel_st, holds_e2 | exact (ty_sel _ _ _ _ HiAf TMf) | exact TM' | exact (st_sel_gen _ _ _ _ Hpc HiAf TMf)].
Qed.

Lemma f_cong_sint2 G A a a' k : VTy2 G A k -> VTmEq2 (elock Msharp :: G) a a' A k ->
  VTmEq2 G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros VA Va. pose proof (VTmEq_unlock2 _ _ _ _ _ _ Va) as Va'.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_sint_st2 _ _ _ _ VA (VTmEq_refl_l2 _ _ _ _ _ Va'))
           (f_sint_st2 _ _ _ _ VA (VTmEq_refl_r2 _ _ _ _ _ Va')) Va' (f_tyeq_sym2 _ _ _ _ (VTyEq_sharp_st2 _ _ _ VA))).
Qed.

Lemma f_sint2 G A a k : VTy2 G A k -> VTm2 (elock Msharp :: G) a A k -> VTm2 G (tsint a) (tsharp k A) k.
Proof. apply f_cong_sint2. Qed.

Lemma f_cong_sel2 G A M M' k : VTy2 (elock Mflat :: G) A k -> VTmEq2 (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEq2 G (tsel M) (tsel M') A k.
Proof.
  intros VA VM. pose proof (VTy_unlock2 _ _ _ _ VA) as VA'. pose proof (VTmEq_unlock2 _ _ _ _ _ _ VM) as VM'.
  exact (f_chain2 _ _ _ _ _ _ _ _ (f_sel_st2 _ _ _ _ VA' (VTmEq_refl_l2 _ _ _ _ _ VM'))
           (f_sel_st2 _ _ _ _ VA' (VTmEq_refl_r2 _ _ _ _ _ VM')) VM' (VTyEq_sharp_st2 _ _ _ VA')).
Qed.

Lemma f_sel2 G A M k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) M (tsharp k A) k -> VTm2 G (tsel M) A k.
Proof. apply f_cong_sel2. Qed.

Lemma f_sharp_beta2 G A a k : VTy2 (elock Mflat :: G) A k -> VTm2 (elock Mflat :: G) a A k ->
  VTmEq2 G (tsel (tsint a)) a A k.
Proof.
  intros VA Va. pose proof (VTy_unlock2 _ _ _ _ VA) as VA'. pose proof (VTm_unlock2 _ _ _ _ _ Va) as Va'.
  pose proof (f_sint_st2 _ _ _ _ VA' Va') as E.
  exact (f_eq_trans2 _ _ _ _ _ _ (f_sel_st2 _ _ _ _ VA' (VTmEq_refl_l2 _ _ _ _ _ E)) (f_eq_conv2 _ _ _ _ _ _ E (VTyEq_sharp_st2 _ _ _ VA'))).
Qed.

Lemma f_sharp_eta2 G A M k : VTy2 G A k -> VTm2 G M (tsharp k A) k -> VTmEq2 G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros VA VM. pose proof (f_sel_st2 _ _ _ _ VA VM) as E.
  pose proof (f_sint_st2 _ _ _ _ VA (VTmEq_refl_l2 _ _ _ _ _ E)) as E2.
  apply f_eq_sym2. refine (f_eq_trans2 _ _ _ _ _ _ E2 _).
  exact (f_eq_conv2 _ _ _ _ _ _ E (f_tyeq_sym2 _ _ _ _ (VTyEq_sharp_st2 _ _ _ VA))).
Qed.

(** ** Binders: [∀] and [∃] *)

Lemma subst_errt2 s k A : subst s (errt k A) = errt k (subst s A).
Proof. reflexivity. Qed.

(** The syntactic premises of a binder at a substitution. *)
Lemma binder_esc2 G A B kA k D s s' : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (erestr Pc :: elock Msharp :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
    (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VB VC Hw Hp V. pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  splits2; [exact HiA | exact (Vesc_ty2 _ _ _ _ _ _ VB Hw1 Hp1 W) |].
  exact (tyeq_phase_sharp _ _ _ _ _ (VCst_esc2 _ _ _ _ _ D s VA VC Hw Hp (VSubEq_refl_l2 _ _ _ _ V))).
Qed.

Lemma code_esc2 G A k D s s' : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G -> typ D (subst s A) (tsort k) (usort k).
Proof. intros VA Hw Hp V. exact (isty_code_e _ _ _ Hp (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V)). Qed.

Lemma code_esc12 G A B kA k D s s' : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  typ (evar (subst s A) kA :: D) (subst (ups s) B) (tsort k) (usort k).
Proof.
  intros VA VB Hw Hp V. pose proof (Vesc_ty2 _ _ _ _ _ _ VA Hw Hp V) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  exact (code_esc2 _ _ _ _ _ _ VB Hw1 Hp1 (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA))).
Qed.

Lemma f_st_fall_err2 G A B kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTmEq2 G (tfall kA k A B) (inst1 B (errt kA A)) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC. pose proof (f_errt2 _ _ _ VA) as Ve.
  apply f_red2; [| exact (f_eq_cumul_kpi2 _ _ _ _ _ (f_ty_subst2 _ _ _ _ _ _ _ (VTy_code2 _ _ _ VB) Ve))].
  vstart2. destruct (binder_esc2 _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (code_esc2 _ _ _ _ _ _ VA Hw Hp V) as TA. pose proof (code_esc12 _ _ _ _ _ _ _ _ VA VB Hw Hp V) as TB.
  pose proof (errt_typ2 _ _ _ Hp HiA) as Te.
  rewrite subst_inst1, subst_errt2. cbn [subst].
  apply red12; [apply r_fall_st, holds_e2 | exact (ty_fallform _ _ _ _ _ TA TB Cs) |
    exact (typ_cumul_kpi _ _ _ _ (ty_subst _ _ _ _ _ _ _ TB Te)) | exact (st_fall _ _ _ _ _ _ Hp TA TB Cs Te)].
Qed.

Lemma f_st_exists_err2 G A B kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k ->
  VTmEq2 G (texists kA k A B) (inst1 B (errt kA A)) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC. pose proof (f_errt2 _ _ _ VA) as Ve.
  apply f_red2; [| exact (f_eq_cumul_kpi2 _ _ _ _ _ (f_ty_subst2 _ _ _ _ _ _ _ (VTy_code2 _ _ _ VB) Ve))].
  vstart2. destruct (binder_esc2 _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (code_esc2 _ _ _ _ _ _ VA Hw Hp V) as TA. pose proof (code_esc12 _ _ _ _ _ _ _ _ VA VB Hw Hp V) as TB.
  pose proof (errt_typ2 _ _ _ Hp HiA) as Te.
  rewrite subst_inst1, subst_errt2. cbn [subst].
  apply red12; [apply r_exists_st, holds_e2 | exact (ty_existsform _ _ _ _ _ TA TB Cs) |
    exact (typ_cumul_kpi _ _ _ _ (ty_subst _ _ _ _ _ _ _ TB Te)) | exact (st_exists _ _ _ _ _ _ Hp TA TB Cs Te)].
Qed.

(** The binder at the error point is the binder at any point. *)
Lemma f_err_any2 G A B a kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G a A kA ->
  VTmEq2 G (inst1 B (errt kA A)) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC Va.
  exact (f_eq_cumul_kpi2 _ _ _ _ _ (VTyEq_code2 _ _ _ _ (f_cst_inst2 _ _ _ _ _ _ _ VA VC (f_errt2 _ _ _ VA) Va VB))).
Qed.

Lemma f_st_fall2 G A B a kA k : VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) ->
  VCst2 G A B kA k -> VTm2 G a A kA -> VTmEq2 G (tfall kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC Va. pose proof (f_decode2 _ _ _ VA) as VA'. pose proof (f_decode2 _ _ _ VB) as VB'.
  exact (f_eq_trans2 _ _ _ _ _ _ (f_st_fall_err2 _ _ _ _ _ VA' VB' VC) (f_err_any2 _ _ _ _ _ _ VA' VB' VC Va)).
Qed.

Lemma f_st_exists2 G A B a kA k : VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) ->
  VCst2 G A B kA k -> VTm2 G a A kA -> VTmEq2 G (texists kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC Va. pose proof (f_decode2 _ _ _ VA) as VA'. pose proof (f_decode2 _ _ _ VB) as VB'.
  exact (f_eq_trans2 _ _ _ _ _ _ (f_st_exists_err2 _ _ _ _ _ VA' VB' VC) (f_err_any2 _ _ _ _ _ _ VA' VB' VC Va)).
Qed.

Lemma VTyEq_fall_st2 G A B a kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G a A kA ->
  VTyEq2 G (tfall kA k A B) (inst1 B a) (kpi kA k).
Proof.
  intros VA VB VC Va. exact (f_tyeq_decode2 _ _ _ _ (f_st_fall2 _ _ _ _ _ _ (VTy_code2 _ _ _ VA) (VTy_code2 _ _ _ VB) VC Va)).
Qed.

Lemma VTyEq_exists_st2 G A B a kA k : VTy2 G A kA -> VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G a A kA ->
  VTyEq2 G (texists kA k A B) (inst1 B a) (kpi kA k).
Proof.
  intros VA VB VC Va. exact (f_tyeq_decode2 _ _ _ _ (f_st_exists2 _ _ _ _ _ _ (VTy_code2 _ _ _ VA) (VTy_code2 _ _ _ VB) VC Va)).
Qed.

Lemma f_fallform2 G A B kA k :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) -> VCst2 G A B kA k ->
  VTm2 G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC. exact (VTmEq_refl_l2 _ _ _ _ _ (f_st_fall_err2 _ _ _ _ _ (f_decode2 _ _ _ VA) (f_decode2 _ _ _ VB) VC)).
Qed.

Lemma f_existsform2 G A B kA k :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort k) (usort k) -> VCst2 G A B kA k ->
  VTm2 G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VA VB VC. exact (VTmEq_refl_l2 _ _ _ _ _ (f_st_exists_err2 _ _ _ _ _ (f_decode2 _ _ _ VA) (f_decode2 _ _ _ VB) VC)).
Qed.

(** Congruence: both sides at the error point of the left domain. *)
Lemma binder_cong2 G A A' B B' kA k : VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort k) (usort k) ->
  VTy2 G A kA * VTy2 G A' kA * VTy2 (evar A kA :: G) B k * VTy2 (evar A' kA :: G) B' k * VTyEq2 G A A' kA *
  VTm2 G (errt kA A) A' kA * VTmEq2 G (inst1 B (errt kA A)) (inst1 B' (errt kA A)) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VAA VBB. pose proof (f_tyeq_decode2 _ _ _ _ VAA) as VE.
  pose proof (VTyEq_VTy2 _ _ _ _ VE) as VA. pose proof (VTyEq_VTy_r2 _ _ _ _ VE) as VA'.
  pose proof (f_errt2 _ _ _ VA) as Ve.
  repeat split; try assumption.
  - exact (f_decode2 _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VBB)).
  - exact (f_ctxconv_ty2 _ _ _ _ _ _ (f_decode2 _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VBB)) VE).
  - exact (f_ty_conv2 _ _ _ _ _ Ve VE).
  - exact (f_eq_cumul_kpi2 _ _ _ _ _ (f_eq_subst2 _ _ _ _ _ _ _ _ VBB Ve)).
Qed.

Lemma VCst_ctxconv2 G A A' B kA k : VCst2 G A' B kA k -> VTyEq2 G A A' kA -> VCst2 G A B kA k.
Proof.
  intros VC VE. unfold VCst2 in *. vstart2. apply VC; try assumption.
  destruct V as [[[V0 E0] E1] Hq]. split; [|exact Hq].
  pose proof (VSubEq_ctxconv2 _ _ _ _ _ _ _ (f_tyeq_sym2 _ _ _ _ VE) Hw Hp (conj V0 E0)) as V1.
  exact (VSubEq_ctxconv2 _ _ _ _ _ _ _ (f_tyeq_wk2 _ _ _ _ A' kA (f_tyeq_sym2 _ _ _ _ VE)) Hw Hp (conj V1 E1)).
Qed.

Lemma f_cong_fall2 G A A' B B' kA k :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k ->
  VTmEq2 G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VAA VBB VC VC'. destruct (binder_cong2 _ _ _ _ _ _ _ VAA VBB) as [[[[[[VA VA'] VB] VB'] VE] Ve'] Emid].
  pose proof (f_st_fall_err2 _ _ _ _ _ VA VB VC) as E1.
  pose proof (f_eq_trans2 _ _ _ _ _ _ (f_st_fall_err2 _ _ _ _ _ VA' VB' VC') (f_err_any2 _ _ _ _ _ _ VA' VB' VC' Ve')) as E2.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ Emid (f_eq_sym2 _ _ _ _ _ E2))).
Qed.

Lemma f_cong_exists2 G A A' B B' kA k :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort k) (usort k) ->
  VCst2 G A B kA k -> VCst2 G A' B' kA k ->
  VTmEq2 G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros VAA VBB VC VC'. destruct (binder_cong2 _ _ _ _ _ _ _ VAA VBB) as [[[[[[VA VA'] VB] VB'] VE] Ve'] Emid].
  pose proof (f_st_exists_err2 _ _ _ _ _ VA VB VC) as E1.
  pose proof (f_eq_trans2 _ _ _ _ _ _ (f_st_exists_err2 _ _ _ _ _ VA' VB' VC') (f_err_any2 _ _ _ _ _ _ VA' VB' VC' Ve')) as E2.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ Emid (f_eq_sym2 _ _ _ _ _ E2))).
Qed.

(** ** [∀]-elimination *)

Lemma f_inst_st2 G f a A B kA k : VTm2 G f (tfall kA k A B) (kpi kA k) -> VTm2 G a A kA ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTmEq2 G (tinst k f a) f (inst1 B a) k.
Proof.
  intros Vf Va VB VC. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_eq_lower2 _ _ _ _ _ _ (kle_kpi2 kA k) (f_ty_conv2 _ _ _ _ _ Vf (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Va))
                (f_isty_subst2 _ _ _ _ _ _ VB Va)) as Vf'.
  apply f_red2; [| exact Vf'].
  vstart2. destruct (binder_esc2 _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (Vesc2 _ _ _ _ _ _ _ Vf Hw Hp V) as Tf. pose proof (Vesc2 _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (Vesc2 _ _ _ _ _ _ _ Vf' Hw Hp V) as Tf'. cbn [subst] in Tf.
  rewrite subst_inst1 in Tf' |- *. cbn [subst].
  apply red12; [apply r_inst_st, holds_e2 | exact (ty_inst _ _ _ _ _ _ _ Tf Ta HiB Cs) | exact Tf' |
    exact (st_inst_gen _ _ _ _ _ _ _ (hp_erase _ Hp) Tf Ta HiB Cs)].
Qed.

Lemma f_inst2 G f a A B kA k : VTm2 G f (tfall kA k A B) (kpi kA k) -> VTm2 G a A kA ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G (tinst k f a) (inst1 B a) k.
Proof. intros Vf Va VB VC. exact (VTmEq_refl_l2 _ _ _ _ _ (f_inst_st2 _ _ _ _ _ _ _ Vf Va VB VC)). Qed.

Lemma f_cong_inst2 G f f' a a' A B kA k : VTmEq2 G f f' (tfall kA k A B) (kpi kA k) -> VTmEq2 G a a' A kA ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTmEq2 G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va VB VC. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (VTmEq_refl_l2 _ _ _ _ _ Va) as Va1. pose proof (VTmEq_refl_r2 _ _ _ _ _ Va) as Va2.
  pose proof (f_inst_st2 _ _ _ _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ Vf) Va1 VB VC) as E1.
  pose proof (f_eq_conv2 _ _ _ _ _ _ (f_inst_st2 _ _ _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vf) Va2 VB VC)
                (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VB) (f_eq_sym2 _ _ _ _ _ Va))) as E2.
  pose proof (f_eq_lower2 _ _ _ _ _ _ (kle_kpi2 kA k) (f_eq_conv2 _ _ _ _ _ _ Vf (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Va1))
                (f_isty_subst2 _ _ _ _ _ _ VB Va1)) as Em.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ Em (f_eq_sym2 _ _ _ _ _ E2))).
Qed.

Lemma f_fall_irr2 G A B f a b kA k : haspred G Pc -> VTm2 G f (tfall kA k A B) (kpi kA k) ->
  VTy2 (evar A kA :: G) B k -> VCst2 G A B kA k -> VTm2 G a A kA -> VTm2 G b A kA ->
  VTmEq2 G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof.
  intros _ Vf VB VC Va Vb. pose proof (VTm_VTy2 _ _ _ _ _ Va) as VA.
  pose proof (f_inst_st2 _ _ _ _ _ _ _ Vf Va VB VC) as E1.
  pose proof (f_eq_conv2 _ _ _ _ _ _ (f_inst_st2 _ _ _ _ _ _ _ Vf Vb VB VC) (f_cst_inst2 _ _ _ _ _ _ _ VA VC Vb Va VB)) as E2.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_sym2 _ _ _ _ _ E2)).
Qed.

(** ** [Λ] *)

(** The irrelevance premise at two points. *)
Lemma f_irr_inst2 G A b B kA k x y : VIrr2 G A b B kA k -> VTm2 G x A kA -> VTm2 G y A kA ->
  VTmEq2 G (inst1 b x) (inst1 b y) (inst1 B x) k.
Proof.
  intros Vi Vx Vy. vstart2.
  pose proof (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V Vx) as V1.
  pose proof (VSubEq_inst2 _ _ _ _ _ _ _ Hw Hp V1 (f_ty_wk2 _ _ _ _ A kA Vy)) as V2.
  destruct (Vi D _ _ Hw Hp (conj V2 (hp_erase _ Hp))) as [P (X & E & H)].
  rewrite !subst_scons2_uprS2 in H. rewrite !subst_wk12, !shift_scons2 in X, E, H. rewrite (subst_wk12 (scons (subst s' x) s') y), shift_scons2 in H.
  rewrite !subst_inst1'2. exists P. split; [exact X|]. split; [exact E|]. exact H.
Qed.

Lemma VIrr_ctxconv2 G A A' b B kA k : VIrr2 G A' b B kA k -> VTyEq2 G A A' kA -> VIrr2 G A b B kA k.
Proof.
  intros VC VE. unfold VIrr2 in *. vstart2. apply VC; try assumption.
  destruct V as [[[V0 E0] E1] Hq]. split; [|exact Hq].
  pose proof (VSubEq_ctxconv2 _ _ _ _ _ _ _ (f_tyeq_sym2 _ _ _ _ VE) Hw Hp (conj V0 E0)) as V1.
  exact (VSubEq_ctxconv2 _ _ _ _ _ _ _ (f_tyeq_wk2 _ _ _ _ A' kA (f_tyeq_sym2 _ _ _ _ VE)) Hw Hp (conj V1 E1)).
Qed.

Lemma f_Lam_err2 G A b B kA k : VTy2 G A kA -> VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k -> VCst2 G A B kA k ->
  VTmEq2 G (tLam kA k A b) (inst1 b (errt kA A)) (tfall kA k A B) (kpi kA k).
Proof.
  intros VA Vb Vi VC. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB. pose proof (f_errt2 _ _ _ VA) as Ve.
  apply f_red2.
  2: { exact (f_ty_conv2 _ _ _ _ _ (f_eq_lift2 _ _ _ _ _ _ (kle_kpi2 kA k) (f_ty_subst2 _ _ _ _ _ _ _ Vb Ve))
                (f_tyeq_sym2 _ _ _ _ (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Ve))). }
  vstart2. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (binder_esc2 _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  destruct (Lam_syn2 _ _ _ _ _ _ D s s _ VA VB Vb Vi VC Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Tb & _ & Ti & _).
  pose proof (tmeq_phase_sharp _ _ _ _ _ _ Ti) as Ti'.
  pose proof (errt_typ2 _ _ _ Hp HiA) as Te. pose proof (hp_erase _ Hp) as Hpc.
  rewrite subst_inst1, subst_errt2. cbn [subst].
  apply red12; [apply r_Lam_st, holds_e2 | exact (ty_Lam _ _ _ _ _ _ HiA Tb Ti' Cs) |
    exact (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) (ty_subst _ _ _ _ _ _ _ Tb Te))
             (tyeq_sym _ _ _ _ (tyeq_st_fall _ _ _ _ _ _ Hpc HiA HiB Cs Te))) |
    exact (Lam_st _ _ _ _ _ _ _ Hpc HiA HiB Tb Ti' Cs Te)].
Qed.

Lemma f_Lam2 G A b B kA k : VTy2 G A kA -> VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k -> VCst2 G A B kA k ->
  VTm2 G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof. intros VA Vb Vi VC. exact (VTmEq_refl_l2 _ _ _ _ _ (f_Lam_err2 _ _ _ _ _ _ VA Vb Vi VC)). Qed.

Lemma f_cong_Lam2 G A A' b b' B kA k : VTyEq2 G A A' kA -> VTmEq2 (evar A kA :: G) b b' B k ->
  VIrr2 G A b B kA k -> VIrr2 G A b' B kA k -> VCst2 G A B kA k ->
  VTmEq2 G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros VE Vbb Vi Vi' VC.
  pose proof (VTyEq_VTy2 _ _ _ _ VE) as VA. pose proof (VTyEq_VTy_r2 _ _ _ _ VE) as VA'.
  pose proof (VTm_VTy2 _ _ _ _ _ Vbb) as VB. pose proof (f_errt2 _ _ _ VA) as Ve.
  pose proof (f_ctxconv_ty2 _ _ _ _ _ _ VB VE) as VB'.
  pose proof (f_ctxconv_tm2 _ _ _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ Vbb) VE) as Vb'.
  pose proof (VIrr_ctxconv2 _ _ _ _ _ _ _ Vi' (f_tyeq_sym2 _ _ _ _ VE)) as Vi''.
  pose proof (VCst_ctxconv2 _ _ _ _ _ _ VC (f_tyeq_sym2 _ _ _ _ VE)) as VC'.
  pose proof (f_Lam_err2 _ _ _ _ _ _ VA (VTmEq_refl_l2 _ _ _ _ _ Vbb) Vi VC) as E1.
  pose proof (f_Lam_err2 _ _ _ _ _ _ VA' Vb' Vi'' VC') as E2.
  assert (Eall : VTyEq2 G (tfall kA k A' B) (tfall kA k A B) (kpi kA k)).
  { apply f_tyeq_decode2, f_cong_fall2; try assumption.
    - exact (VTyEq_code2 _ _ _ _ (f_tyeq_sym2 _ _ _ _ VE)).
    - exact (VTm_VTmEq2 _ _ _ _ (VTy_code2 _ _ _ VB')). }
  pose proof (f_ty_conv2 _ _ _ _ _ (f_errt2 _ _ _ VA') (f_tyeq_sym2 _ _ _ _ VE)) as Ve'.
  assert (Em : VTmEq2 G (inst1 b (errt kA A)) (inst1 b' (errt kA A')) (inst1 B (errt kA A)) k).
  { exact (f_eq_trans2 _ _ _ _ _ _ (f_eq_subst2 _ _ _ _ _ _ _ _ Vbb Ve) (f_irr_inst2 _ _ _ _ _ _ _ _ Vi' Ve Ve')). }
  pose proof (f_eq_conv2 _ _ _ _ _ _ (f_eq_lift2 _ _ _ _ _ _ (kle_kpi2 kA k) Em)
                (f_tyeq_sym2 _ _ _ _ (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Ve))) as Em'.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ Em' (f_eq_sym2 _ _ _ _ _ (f_eq_conv2 _ _ _ _ _ _ E2 Eall)))).
Qed.

Lemma f_fall_beta2 G A b B a kA k : VTy2 G A kA -> VTm2 (evar A kA :: G) b B k -> VIrr2 G A b B kA k ->
  VCst2 G A B kA k -> VTm2 G a A kA -> VTmEq2 G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros VA Vb Vi VC Va. pose proof (VTm_VTy2 _ _ _ _ _ Vb) as VB. pose proof (f_errt2 _ _ _ VA) as Ve.
  pose proof (f_Lam_err2 _ _ _ _ _ _ VA Vb Vi VC) as EL.
  pose proof (f_inst_st2 _ _ _ _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ EL) Va VB VC) as E1.
  pose proof (f_eq_lower2 _ _ _ _ _ _ (kle_kpi2 kA k) (f_eq_conv2 _ _ _ _ _ _ EL (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Va))
                (f_isty_subst2 _ _ _ _ _ _ VB Va)) as E2.
  pose proof (f_irr_inst2 _ _ _ _ _ _ _ _ Vi Va Ve) as E3.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ E2 (f_eq_sym2 _ _ _ _ _ E3))).
Qed.

Lemma f_fall_eta2 G A B f g kA k : VTy2 G A kA -> VTm2 G f (tfall kA k A B) (kpi kA k) ->
  VTm2 G g (tfall kA k A B) (kpi kA k) ->
  VTmEq2 (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k -> VCst2 G A B kA k ->
  VTmEq2 G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros VA Vf Vg Ve VC. pose proof (VTm_VTy2 _ _ _ _ _ Ve) as VB. pose proof (f_errt2 _ _ _ VA) as Vr.
  pose proof (f_eq_subst2 _ _ _ _ _ _ _ _ Ve Vr) as E. unfold inst1 in E. cbn [subst] in E.
  fold (inst1 (wk f) (errt kA A)) (inst1 (wk g) (errt kA A)) in E. rewrite !inst1_wk in E. fold (inst1 B (errt kA A)) in E.
  pose proof (f_inst_st2 _ _ _ _ _ _ _ Vf Vr VB VC) as Ef. pose proof (f_inst_st2 _ _ _ _ _ _ _ Vg Vr VB VC) as Eg.
  pose proof (f_eq_trans2 _ _ _ _ _ _ (f_eq_sym2 _ _ _ _ _ Ef) (f_eq_trans2 _ _ _ _ _ _ E Eg)) as Efg.
  exact (f_eq_conv2 _ _ _ _ _ _ (f_eq_lift2 _ _ _ _ _ _ (kle_kpi2 kA k) Efg)
           (f_tyeq_sym2 _ _ _ _ (VTyEq_fall_st2 _ _ _ _ _ _ VA VB VC Vr))).
Qed.

(** ** Substitution of equal arguments *)

Lemma f_eq_subst22 G A kA t u B k a a' : VTmEq2 (evar A kA :: G) t u B k -> VTmEq2 G a a' A kA ->
  VTmEq2 G (inst1 t a) (inst1 u a') (inst1 B a) k.
Proof.
  intros Vt Va. pose proof (VTm_VTy2 _ _ _ _ _ Vt) as VB. pose proof (VTmEq_refl_l2 _ _ _ _ _ Va) as Va1.
  vstart2. rewrite !subst_inst1'2.
  destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTmEq_refl_r2 _ _ _ _ _ Va D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [P' (X' & _ & _)].
  destruct (Vt D _ _ Hw Hp (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V X X' E H)) as [Q (Y & _ & HQ)].
  destruct (Va1 D s s' Hw Hp V) as [P1 (X1 & E1 & H1)].
  destruct (Va1 D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [P1' (X1' & _ & _)].
  destruct (VB D _ _ Hw Hp (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V X1 X1' E1 H1)) as [Q1 (Y1 & EQ1)].
  exists Q. splits2; [exact Y | exact (pEq_irr2 _ _ _ _ _ _ _ Y1 Y EQ1) | exact HQ].
Qed.

(** ** Packs of reducing types *)

Lemma LR_red_equiv2 L D X Y k P : LRl2 L D X k P -> redTy D Y X k ->
  exists Q, LRl2 L D Y k Q /\ pEq P Y /\ pEq Q X /\ (forall C, pEq P C <-> pEq Q C) /\
    (forall t u, pTmEq P t u <-> pTmEq Q t u).
Proof.
  intros XP R. destruct (LRl_antired_ty2 _ _ _ _ _ XP _ R) as [Q (XQ & EPY)].
  destruct (LRl_conv_hyp2 _ _ _ _ _ XP _ _ XQ EPY) as [EQX HC].
  exists Q. splits2; try assumption. intros t u; split; intros H.
  - exact (pTmEq_conv2 _ _ _ _ _ _ _ _ _ XP XQ EPY H).
  - exact (pTmEq_conv2 _ _ _ _ _ _ _ _ _ XQ XP EQX H).
Qed.

Lemma flat_redTy2 D A k : haspred D Pe -> isty D A k -> redTy D (tflat k A) A k.
Proof.
  intros Hp HA. pose proof (hp_erase _ Hp) as Hpc. unfold redTy. splits2.
  - apply reds_one, r_flat_st, holds_e2.
  - exact (flat_isty2 _ _ _ Hp (isty_flat_in_phase _ _ _ Hpc HA)).
  - exact HA.
  - exact (tyeq_st_flat _ _ _ Hpc HA).
Qed.

Lemma fint_redTm2 D a A k : haspred D Pe -> isty D A k -> typ D a A k -> redTm D (tfint a) a (tflat k A) k.
Proof.
  intros Hp HA Ha. pose proof (hp_erase _ Hp) as Hpc.
  pose proof (isty_flat_in_phase _ _ _ Hpc HA) as HAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc Ha) as Haf.
  apply red12; [apply r_fint_st, holds_e2 | exact (ty_fint _ _ _ _ HAf Haf) |
    exact (ty_conv _ _ _ _ _ Ha (tyeq_sym _ _ _ _ (tyeq_st_flat _ _ _ Hpc HA))) | exact (st_fint_gen _ _ _ _ Hpc HAf Haf)].
Qed.

(** The pack of [♭A] at [¶ₑ] is that of [A]; [u♭] is [u]. *)
Lemma flat_LR2 L D A k PA : haspred D Pe -> LRl2 L D A k PA ->
  exists PF, LRl2 L D (tflat k A) k PF /\ pEq PA (tflat k A) /\ pEq PF A /\ (forall C, pEq PA C <-> pEq PF C) /\
    (forall t u, pTmEq PA t u <-> pTmEq PF t u) /\ (forall t u, pTmEq PA t u -> pTmEq PF (tfint t) (tfint u)).
Proof.
  intros Hp XA. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (LR_red_equiv2 _ _ _ _ _ _ XA (flat_redTy2 _ _ _ Hp HiA)) as [PF (XF & E1 & E2 & HC & HT)].
  exists PF. splits2; try assumption.
  intros t u H. destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA H) as [ht hu].
  pose proof (proj1 (HT _ _) H) as H'.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XF H') as [ht' hu'].
  destruct (LRl_antired2 _ _ _ _ _ XF _ _ (fint_redTm2 _ _ _ _ Hp HiA (LRl_escTm2 _ _ _ _ _ _ XA ht)) ht') as [_ H1].
  destruct (LRl_antired2 _ _ _ _ _ XF _ _ (fint_redTm2 _ _ _ _ Hp HiA (LRl_escTm2 _ _ _ _ _ _ XA hu)) hu') as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XF H1 (LRl_tmtrans2 _ _ _ _ _ _ _ _ XF H' (LRl_tmsym2 _ _ _ _ _ _ _ XF H2))).
Qed.

(** ** [♭]-elimination *)

Lemma flat_inst_eq2 G A k C C' kC : VTyEq2 (evar (tflat k A) k :: G) C C' kC ->
  VTyEq2 (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros VC. vstart2. rewrite !subst_flatinst_any2.
  destruct V as [V0 (P & P' & X & X' & E & H)].
  destruct (flat_LR2 _ _ _ _ _ Hp X) as [PF (XF & _ & _ & HC & _ & HF)].
  destruct (flat_LR2 _ _ _ _ _ Hp X') as [PF' (XF' & EF' & _)].
  assert (Vs : VSubEq2 D (scons (tfint (s 0)) (shift2 s)) (scons (tfint (s' 0)) (shift2 s')) (evar (tflat k A) k :: G)).
  { split; [exact V0|]. exists PF, PF'. cbn [subst]. splits2; [exact XF | exact XF' | | exact (HF _ _ H)].
    apply HC. destruct (LRl_conv_hyp2 _ _ _ _ _ X _ _ X' E) as [_ HC']. apply HC'. exact EF'. }
  exact (VC D _ _ Hw Hp Vs).
Qed.

Lemma VTm_crisp2 G A k t B k' : VTm2 (ecrisp A k :: G) t B k' -> VTm2 (evar A k :: G) t B k'.
Proof. intros H. exact H. Qed.
Lemma VTm_uncrisp2 G A k t B k' : VTm2 (evar A k :: G) t B k' -> VTm2 (ecrisp A k :: G) t B k'.
Proof. intros H. exact H. Qed.
Lemma VTmEq_crisp2 G A k t u B k' : VTmEq2 (ecrisp A k :: G) t u B k' -> VTmEq2 (evar A k :: G) t u B k'.
Proof. intros H. exact H. Qed.

Lemma f_flet_red2 G A C M N k kC :
  VTy2 (elock Mflat :: G) A k -> VTy2 (evar (tflat k A) k :: G) C kC ->
  VTm2 G M (tflat k A) k -> VTm2 (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEq2 G (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros VA VC VM VN. pose proof (VTy_unlock2 _ _ _ _ VA) as VA'.
  pose proof (f_ty_conv2 _ _ _ _ _ VM (VTyEq_flat_st2 _ _ _ VA')) as VM'.
  pose proof (f_ty_subst2 _ _ _ _ _ _ _ (VTm_crisp2 _ _ _ _ _ _ VN) VM') as VNM. rewrite inst1_flatinst in VNM.
  pose proof (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VC) (f_fint_st2 _ _ _ _ VA' VM')) as EC.
  pose proof (f_ty_conv2 _ _ _ _ _ VNM EC) as VR.
  apply f_red2; [| exact VR].
  vstart2. pose proof (Vesc2 _ _ _ _ _ _ _ VM Hw Hp V) as TM. cbn [subst] in TM.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VA (wf_flat2 _ Hw) (hp_flat2 _ Hp) (VSubEq_flat2 _ _ _ _ Hw Hp V)) as HiA.
  pose proof (VTyEq_VTy2 _ _ _ _ (VTyEq_flat_st2 _ _ _ VA')) as VF.
  pose proof (Vesc_ty2 _ _ _ _ _ _ VF Hw Hp V) as HiF. cbn [subst] in HiF.
  destruct (ext_ok2 D _ _ Hw Hp HiF) as [Hw1 Hp1].
  pose proof (Vesc_ty2 _ _ _ _ _ _ VC Hw1 Hp1 (VSubEq_up2 _ _ _ _ _ _ _ VF Hw Hp V HiF (tyeq_refl _ _ _ HiF))) as HiC.
  pose proof (wf_crisp _ _ _ Hw HiA) as Hw2. pose proof (hp_crisp (subst s A) k _ _ Hp) as Hp2.
  pose proof (VSubEq_cup2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ (isty_flat_out _ _ _ HiA))) as W2.
  pose proof (Vesc2 _ _ _ _ _ _ _ VN Hw2 Hp2 W2) as TN. rewrite subst_flatinst in TN.
  pose proof (Vesc2 _ _ _ _ _ _ _ VR Hw Hp V) as Tr.
  rewrite !subst_inst1 in Tr |- *. cbn [subst].
  apply red12; [apply r_flet_st, holds_e2 | exact (ty_flet _ _ _ _ _ _ _ HiA HiC TM TN) | exact Tr |
    exact (flet_st _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiC TM TN)].
Qed.

Lemma f_flet2 G A C M N k kC :
  VTy2 (elock Mflat :: G) A k -> VTy2 (evar (tflat k A) k :: G) C kC ->
  VTm2 G M (tflat k A) k -> VTm2 (ecrisp A k :: G) N (flatinst C) kC -> VTm2 G (tflet kC k A C M N) (inst1 C M) kC.
Proof. intros VA VC VM VN. exact (VTmEq_refl_l2 _ _ _ _ _ (f_flet_red2 _ _ _ _ _ _ _ VA VC VM VN)). Qed.

Lemma f_flat_beta2 G A C a N k kC : VTy2 (elock Mflat :: G) A k -> VTy2 (evar (tflat k A) k :: G) C kC ->
  VTm2 (elock Mflat :: G) a A k -> VTm2 (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEq2 G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros VA VC Va VN. pose proof (VTy_unlock2 _ _ _ _ VA) as VA'. pose proof (VTm_unlock2 _ _ _ _ _ Va) as Va'.
  pose proof (f_fint2 _ _ _ _ VA Va) as Vf.
  pose proof (f_flet_red2 _ _ _ _ _ _ _ VA VC Vf VN) as E1.
  pose proof (f_ty_conv2 _ _ _ _ _ Vf (VTyEq_flat_st2 _ _ _ VA')) as Vf'.
  pose proof (f_eq_conv2 _ _ _ _ _ _ (f_fint_st2 _ _ _ _ VA' Va') (VTyEq_flat_st2 _ _ _ VA')) as Efa.
  pose proof (f_eq_subst22 _ _ _ _ _ _ _ _ _ (VTm_crisp2 _ _ _ _ _ _ VN) Efa) as E2. rewrite inst1_flatinst in E2.
  pose proof (f_fint_st2 _ _ _ _ VA' Vf') as Eff.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_conv2 _ _ _ _ _ _ E2 (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VC) Eff))).
Qed.

Lemma f_cong_flet2 G A A' C C' M M' N N' k kC :
  VTy2 (elock Mflat :: G) A k -> VTyEq2 (elock Mflat :: G) A A' k -> VTyEq2 (evar (tflat k A) k :: G) C C' kC ->
  VTmEq2 G M M' (tflat k A) k -> VTmEq2 (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEq2 G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros VA VAA0 VCC VMM VNN. pose proof (VTy_unlock2 _ _ _ _ VA) as VA0.
  pose proof (VTyEq_unlock2 _ _ _ _ _ VAA0) as VAA.
  pose proof (f_tyeq_decode2 _ _ _ _ (f_cong_flat2 _ _ _ _ (VTyEq_code2 _ _ _ _ VAA0))) as VFF.
  pose proof (VTyEq_VTy_r2 _ _ _ _ VAA0) as VA'.
  pose proof (VTyEq_VTy2 _ _ _ _ VCC) as VC.
  pose proof (f_ctxconv_ty2 _ _ _ _ _ _ (VTyEq_VTy_r2 _ _ _ _ VCC) VFF) as VC'.
  pose proof (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VMM) VFF) as VM'.
  pose proof (VTm_uncrisp2 _ _ _ _ _ _ (f_ctxconv_tm2 _ _ _ _ _ _ _
                (VTm_crisp2 _ _ _ _ _ _ (f_ty_conv2 _ _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VNN) (flat_inst_eq2 _ _ _ _ _ _ VCC))) VAA))
    as VN'.
  pose proof (f_flet_red2 _ _ _ _ _ _ _ VA VC (VTmEq_refl_l2 _ _ _ _ _ VMM) (VTmEq_refl_l2 _ _ _ _ _ VNN)) as E1.
  pose proof (f_eq_conv2 _ _ _ _ _ _ (f_flet_red2 _ _ _ _ _ _ _ VA' VC' VM' VN')
                (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_sym2 _ _ _ _ VCC) (f_eq_sym2 _ _ _ _ _ VMM))) as E2.
  pose proof (f_eq_conv2 _ _ _ _ _ _ VMM (VTyEq_flat_st2 _ _ _ VA0)) as VMMa.
  pose proof (f_eq_subst22 _ _ _ _ _ _ _ _ _ (VTmEq_crisp2 _ _ _ _ _ _ _ VNN) VMMa) as Em. rewrite inst1_flatinst in Em.
  pose proof (f_fint_st2 _ _ _ _ VA0 (VTmEq_refl_l2 _ _ _ _ _ VMMa)) as Ef.
  pose proof (f_eq_conv2 _ _ _ _ _ _ Em (f_tyeq_subst22 _ _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VC) Ef)) as Em'.
  exact (f_eq_trans2 _ _ _ _ _ _ E1 (f_eq_trans2 _ _ _ _ _ _ Em' (f_eq_sym2 _ _ _ _ _ E2))).
Qed.

(** ** [○] at [¶ₑ]: the endpoints of boxed paths *)

Lemma open_redTy2 D A k : haspred D Pe -> isty D A k -> redTy D (topen Pc k A) A k.
Proof.
  intros Hp HA. pose proof (hp_erase _ Hp) as Hpc. unfold redTy. splits2.
  - apply reds_one, r_open_st, holds_e2.
  - apply decode, ty_openform, ty_wkr, isty_code_e; assumption.
  - exact HA.
  - exact (tyeq_st_open _ _ _ Hpc HA).
Qed.

Lemma box_redTm2 D a A k : haspred D Pe -> isty D A k -> typ D a A k -> redTm D (tbox Pc a) a A k.
Proof.
  intros Hp HA Ha. pose proof (hp_erase _ Hp) as Hpc. pose proof (tyeq_st_open _ _ _ Hpc HA) as E.
  apply red12; [apply r_box_st, holds_e2 | exact (ty_conv _ _ _ _ _ (ty_box _ _ _ _ _ (ty_wkr _ Pc _ _ _ Ha)) E) | exact Ha |
    exact (eq_conv _ _ _ _ _ _ (box_st _ _ _ _ Hpc HA Ha) E)].
Qed.

Lemma open_endpoints2 D P k A PA PO a b : wf D -> haspred D Pe -> rel k -> LRl2 (rank k) D A k PA ->
  LRl2 (rank k) D (topen P k A) k PO -> pTm PA a -> pTm PA b -> pTmEq PO (tbox P a) (tbox P b) -> pTmEq PA a b.
Proof.
  intros Hw Hp Hr XA XO ha hb H. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  pose proof (LRl_escTm2 _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm2 _ _ _ _ _ _ XA hb) as Tb.
  pose proof (LRl_antired2 _ _ _ _ _ XA) as AR. destruct P.
  - destruct (LR_red_equiv2 _ _ _ _ _ _ XA (open_redTy2 _ _ _ Hp HiA)) as [PO' (XO' & _ & _ & _ & HT)].
    pose proof (proj2 (HT _ _) (pTmEq_irr2 _ _ _ _ _ _ _ _ XO XO' H)) as H'.
    destruct (AR _ _ (box_redTm2 _ _ _ _ Hp HiA Ta) ha) as [_ H1].
    destruct (AR _ _ (box_redTm2 _ _ _ _ Hp HiA Tb) hb) as [_ H2].
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA (LRl_tmsym2 _ _ _ _ _ _ _ XA H1)
             (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA H' H2)).
  - pose proof (open_LR2 D k _ _ (rel_notP2 _ Hr) Hw Hp XA) as OP.
    pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ XO OP H) as H'. cbn in H'.
    destruct H' as (_ & _ & _ & Hr'). destruct (Hr' Hr) as (_ & _ & Hu).
    destruct (AR _ _ (unbox_box_red2 _ _ _ _ Hp Ta HiA) ha) as [_ H1].
    destruct (AR _ _ (unbox_box_red2 _ _ _ _ Hp Tb HiA) hb) as [_ H2].
    exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA (LRl_tmsym2 _ _ _ _ _ _ _ XA H1)
             (LRl_tmtrans2 _ _ _ _ _ _ _ _ XA Hu H2)).
Qed.

(** The endpoints of a path between [(box a)♭] and [(box b)♭]. *)
Lemma fint_box_endpoints2 D P k A PA PO PFO a b : wf D -> haspred D Pe -> rel k -> LRl2 (rank k) D A k PA ->
  LRl2 (rank k) D (topen P k A) k PO -> LRl2 (rank k) D (tflat k (topen P k A)) k PFO ->
  (forall t u, pTmEq PO t u <-> pTmEq PFO t u) -> pTm PA a -> pTm PA b ->
  pTmEq PO (tbox P a) (tbox P a) -> pTmEq PO (tbox P b) (tbox P b) ->
  pTmEq PFO (tfint (tbox P a)) (tfint (tbox P b)) -> pTmEq PA a b.
Proof.
  intros Hw Hp Hr XA XO XFO HT ha hb Hba Hbb H. apply (open_endpoints2 D P k A PA PO a b Hw Hp Hr XA XO ha hb).
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XO))) as HiO.
  pose proof (LRl_antired2 _ _ _ _ _ XFO) as AR.
  pose proof (proj1 (HT _ _) Hba) as Hba'. pose proof (proj1 (HT _ _) Hbb) as Hbb'.
  destruct (AR _ _ (fint_redTm2 _ _ _ _ Hp HiO (proj1 (elem_at2 _ _ _ _ _ _ _ XO Hba))) (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XFO Hba')))
    as [_ H1].
  destruct (AR _ _ (fint_redTm2 _ _ _ _ Hp HiO (proj1 (elem_at2 _ _ _ _ _ _ _ XO Hbb))) (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XFO Hbb')))
    as [_ H2].
  apply (proj2 (HT _ _)).
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ XFO (LRl_tmsym2 _ _ _ _ _ _ _ XFO H1) (LRl_tmtrans2 _ _ _ _ _ _ _ _ XFO H H2)).
Qed.
