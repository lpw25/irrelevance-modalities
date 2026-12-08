(** * Fundamental lemma, layer S: shape transparency.

    At a [¶]-world the validity-only formers compute away under shape
    reduction: the types [○A], [♭A] and [♯A] reduce to [A], and
    [∀(i:A).B], [∃(i:A).B] to [B] at the error point of [A]; the
    introductions and eliminations of these types reduce to their
    content under term reduction ([NRed.v]). Rules about types are
    therefore valid by expansion of types ([f_tyeq_red], [f_tyeq_step]),
    rules about terms by anti-reduction ([f_red]). Their codes do not
    reduce: a code is valid when it is valid as a type and its syntactic
    premises hold ([code_of_ty]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift ShapeTransparency NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4
  NFund5 NFund6 NFund7 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Anti-reduction at the level of validity *)

Definition RedAt G t t' A k : Prop := forall D s s', wf D -> haspred D -> VSubEq D s s' G ->
  redTm D (subst s t) (subst s t') (subst s A) k.

Lemma f_red G t t' A k : RedAt G t t' A k -> VTm G t' A k -> VTmEq G t t' A k.
Proof.
  intros R Vt. vstart. destruct (Vt D s s' Hw Hp V) as [P (X & E & H)].
  exists P. splits; [exact X | exact E |].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [h _].
  destruct (LRl_antired _ _ _ _ _ X _ _ (R D s s' Hw Hp V) h) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X H1 H).
Qed.

Lemma f_red_tm G t t' A k : RedAt G t t' A k -> VTm G t' A k -> VTm G t A k.
Proof. intros R Vt. exact (VTmEq_refl_l _ _ _ _ _ (f_red _ _ _ _ _ R Vt)). Qed.

(** Two terms that reduce to equal terms are equal. *)
Lemma f_red_both G t t' u u' A k : RedAt G t t' A k -> RedAt G u u' A k -> VTmEq G t' u' A k -> VTmEq G t u A k.
Proof.
  intros R1 R2 E.
  exact (f_eq_trans _ _ _ _ _ _ (f_red _ _ _ _ _ R1 (VTmEq_refl_l _ _ _ _ _ E))
           (f_eq_trans _ _ _ _ _ _ E (f_eq_sym _ _ _ _ _ (f_red _ _ _ _ _ R2 (VTmEq_refl_r _ _ _ _ _ E))))).
Qed.

Lemma red1 D t t' A k : red phc t t' -> typ D t A k -> typ D t' A k -> tmeq D t t' A k -> redTm D t t' A k.
Proof. intros R T1 T2 E. repeat split; [apply reds_one, R | assumption ..]. Qed.

Lemma Vesc G t A k D s s' : VTm G t A k -> wf D -> haspred D -> VSubEq D s s' G -> typ D (subst s t) (subst s A) k.
Proof. intros Vt Hw Hp V. exact (proj1 (VTm_esc _ _ _ _ _ _ _ _ Vt Hw Hp V)). Qed.

Lemma Vesc_ty G A k D s s' : VTy G A k -> wf D -> haspred D -> VSubEq D s s' G -> isty D (subst s A) k.
Proof. intros VA Hw Hp V. destruct (VA D s s' Hw Hp V) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))). Qed.

Lemma VTy_unrestr G A k : VTy (erestr :: G) A k -> VTy G A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_restr _ _ _ _ Hp V)). Qed.
Lemma VTm_unrestr G t A k : VTm (erestr :: G) t A k -> VTm G t A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_restr _ _ _ _ Hp V)). Qed.
Lemma VTmEq_unrestr G t u A k : VTmEq (erestr :: G) t u A k -> VTmEq G t u A k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_restr _ _ _ _ Hp V)). Qed.
Lemma VTyEq_unrestr G A B k : VTyEq (erestr :: G) A B k -> VTyEq G A B k.
Proof. intros VA. vstart. exact (VA D s s' Hw Hp (VSubEq_restr _ _ _ _ Hp V)). Qed.

(** Equal terms related by a type equality (a chain through the content). *)
Lemma f_chain G t t' u u' A A' k : VTmEq G t t' A k -> VTmEq G u u' A k -> VTmEq G t' u' A' k -> VTyEq G A' A k ->
  VTmEq G t u A k.
Proof.
  intros E1 E2 E VAA. exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ (f_eq_conv _ _ _ _ _ _ E VAA) (f_eq_sym _ _ _ _ _ E2))).
Qed.

(** ** Kinds *)

Lemma kle_kpi kA k : kle k (kpi kA k).
Proof. destruct k; cbn; [lia | exact I]. Qed.

(** ** The error point *)

Lemma f_star_empty G : VTm G tstar tempty kP.
Proof.
  vstart. cbn [subst]. assert (Hi : isty D tempty kP) by (apply decode, ty_emptyform, Hw).
  pose proof (prop_star _ _ Hp Hi) as T.
  exists (propPack D tempty kP). split; [apply LRl_prop; assumption |]. split; [cbn; split; [exact Hi | apply tyeq_refl', Hi] |].
  cbn. unfold irrTmEq. splits; [exact T | exact T | apply eq_refl', T].
Qed.

Lemma f_errt G A k : VTy G A k -> VTm G (errt k A) A k.
Proof. intros VA. unfold errt. exact (f_exfalso _ _ _ _ (f_star_empty G) VA). Qed.

Lemma errt_typ D X k : haspred D -> isty D X k -> typ D (errt k X) X k.
Proof. intros Hp HX. exact (errt_typ_c _ _ _ Hp HX). Qed.

(** ** Equality of types by one step of shape reduction

    Every reducible type of a relevant sort reduces to a weak-head
    normal form; reduction being deterministic, a reducible type is
    equal to any reducible type it reduces to. *)

Lemma LR_whnf_red l rec G A k P : LR l rec G A k P -> notP k -> exists W, redTy G A W k /\ whnf phs W.
Proof.
  intros H; induction H; intros Hn.
  - destruct Hn.
  - exists (tsort k'). split; [exact r | apply canonical_whnf; exact I].
  - exists N. split; [exact r | exact (proj1 n0)].
  - exists tunitT. split; [exact r | apply canonical_whnf; exact I].
  - exists (tpi kA kB F Gc). split; [exact r | apply canonical_whnf; exact I].
  - exists (tsig kA kB F Gc). split; [exact r | apply canonical_whnf; exact I].
  - exists (tsum k0 A1 A2). split; [exact r | apply canonical_whnf; exact I].
  - exists (tid kA A0 a b). split; [exact r | apply canonical_whnf; exact I].
  - exists (tparam kI k' I). split; [exact r | apply canonical_whnf; exact Logic.I].
  - exact (IHLR Hn).
Qed.

Lemma LRl_whnf_red l G A k P : LRl l G A k P -> notP k -> exists W, redTy G A W k /\ whnf phs W.
Proof. intros X; destruct l; cbn in X; eapply LR_whnf_red; exact X. Qed.

Lemma reds_first ph t u w : red ph t u -> reds ph t w -> whnf ph w -> reds ph u w.
Proof.
  intros R H Hw. destruct H as [t|t u' v R' H'].
  - exfalso. exact (whnf_no_red _ _ _ R Hw).
  - rewrite (red_det _ _ _ _ R R'). exact H'.
Qed.

Lemma tyeq_step D X X' k P P' : LRl (rank k) D X k P -> LRl (rank k) D X' k P' -> red phs X X' -> tyeq D X X' k.
Proof.
  intros XP XP' R. destruct (LRl_wf _ _ _ _ _ XP) as (_ & Hp & HX). destruct (LRl_wf _ _ _ _ _ XP') as (_ & _ & HX').
  destruct k as [i|]; [| apply tyeq_prop_collapse; assumption].
  destruct (LRl_whnf_red _ _ _ _ _ XP I) as [W ((R1 & _ & _ & E1) & HW)].
  destruct (LRl_whnf_red _ _ _ _ _ XP' I) as [W' ((R2 & _ & _ & E2) & HW')].
  pose proof (reds_whnf_det _ _ _ _ (reds_first _ _ _ _ R R1 HW) HW R2 HW') as ->.
  exact (tyeq_trans _ _ _ _ _ E1 (tyeq_sym _ _ _ _ E2)).
Qed.

Definition StepAt (X X' : tm) : Prop := forall s, red phs (subst s X) (subst s X').

Lemma f_tyeq_step G X X' k : StepAt X X' -> VTy G X k -> VTy G X' k -> VTyEq G X X' k.
Proof.
  intros R VX VX'. apply f_tyeq_red; [| exact VX']. vstart.
  destruct (VX D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [P (XP & _)].
  destruct (VX' D s s Hw Hp (VSubEq_refl_l _ _ _ _ V)) as [P' (XP' & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XP))) as HX. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XP'))) as HX'.
  unfold redTy; splits; [apply reds_one, R | exact HX | exact HX' | exact (tyeq_step _ _ _ _ _ _ XP XP' (R s))].
Qed.

(** ** Packs of reducing types *)

Lemma LR_red_equiv L D X Y k P : LRl L D X k P -> redTy D Y X k ->
  exists Q, LRl L D Y k Q /\ pEq P Y /\ pEq Q X /\ (forall C, pEq P C <-> pEq Q C) /\
    (forall t u, pTmEq P t u <-> pTmEq Q t u).
Proof.
  intros XP R. destruct (LRl_antired_ty _ _ _ _ _ XP _ R) as [Q (XQ & EPY)].
  destruct (LRl_conv_hyp _ _ _ _ _ XP _ _ XQ EPY) as [EQX HC].
  exists Q. splits; try assumption. intros t u; split; intros H.
  - exact (pTmEq_conv _ _ _ _ _ _ _ _ _ XP XQ EPY H).
  - exact (pTmEq_conv _ _ _ _ _ _ _ _ _ XQ XP EQX H).
Qed.

Lemma flat_redTy D A k : haspred D -> isty D A k -> redTy D (tflat k A) A k.
Proof.
  intros Hp HA. pose proof Hp as Hpc. unfold redTy. splits.
  - apply reds_one, r_flat_st, eq_refl.
  - exact (flat_isty _ _ _ Hp (isty_flat_in_phase _ _ _ Hpc HA)).
  - exact HA.
  - exact (st_flat_ty _ _ _ Hpc HA).
Qed.

Lemma fint_redTm D a A k : haspred D -> isty D A k -> typ D a A k -> redTm D (tfint a) a (tflat k A) k.
Proof.
  intros Hp HA Ha. pose proof Hp as Hpc.
  pose proof (isty_flat_in_phase _ _ _ Hpc HA) as HAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc Ha) as Haf.
  apply red1; [apply r_fint_st, eq_refl | exact (ty_fint _ _ _ _ HAf Haf) |
    exact (ty_conv _ _ _ _ _ Ha (tyeq_sym _ _ _ _ (st_flat_ty _ _ _ Hpc HA))) | exact (st_fint_gen _ _ _ _ Hpc HAf Haf)].
Qed.

(** The pack of [♭A] at [¶ₑ] is that of [A]; [u♭] is [u]. *)
Lemma flat_LR L D A k PA : haspred D -> LRl L D A k PA ->
  exists PF, LRl L D (tflat k A) k PF /\ pEq PA (tflat k A) /\ pEq PF A /\ (forall C, pEq PA C <-> pEq PF C) /\
    (forall t u, pTmEq PA t u <-> pTmEq PF t u) /\ (forall t u, pTmEq PA t u -> pTmEq PF (tfint t) (tfint u)).
Proof.
  intros Hp XA. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (LR_red_equiv _ _ _ _ _ _ XA (flat_redTy _ _ _ Hp HiA)) as [PF (XF & E1 & E2 & HC & HT)].
  exists PF. splits; try assumption.
  intros t u H. destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA H) as [ht hu].
  pose proof (proj1 (HT _ _) H) as H'.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XF H') as [ht' hu'].
  destruct (LRl_antired _ _ _ _ _ XF _ _ (fint_redTm _ _ _ _ Hp HiA (LRl_escTm _ _ _ _ _ _ XA ht)) ht') as [_ H1].
  destruct (LRl_antired _ _ _ _ _ XF _ _ (fint_redTm _ _ _ _ Hp HiA (LRl_escTm _ _ _ _ _ _ XA hu)) hu') as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XF H1 (LRl_tmtrans _ _ _ _ _ _ _ _ XF H' (LRl_tmsym _ _ _ _ _ _ _ XF H2))).
Qed.

(** ** [○] *)

Lemma open_redTy D A k : haspred D -> isty D A k -> redTy D (topen k A) A k.
Proof.
  intros Hp HA. unfold redTy. splits.
  - apply reds_one, r_open_st. reflexivity.
  - apply decode, ty_openform, ty_wkr, isty_code; assumption.
  - exact HA.
  - exact (st_open_ty _ _ _ Hp HA).
Qed.

Lemma box_redTm D a A k : haspred D -> isty D A k -> typ D a A k -> redTm D (tbox a) a A k.
Proof.
  intros Hp HA Ha. pose proof (st_open_ty _ _ _ Hp HA) as E.
  apply red1; [apply r_box_st; reflexivity | exact (ty_conv _ _ _ _ _ (ty_box _ _ _ _ (ty_wkr _ _ _ _ Ha)) E) | exact Ha |
    exact (eq_conv _ _ _ _ _ _ (box_st _ _ _ _ Hp HA Ha) E)].
Qed.

Lemma VTyEq_open_st G A k : VTy G A k -> VTyEq G (topen k A) A k.
Proof.
  intros VA. apply f_tyeq_red; [| exact VA]. vstart. cbn [subst].
  exact (open_redTy _ _ _ Hp (Vesc_ty _ _ _ _ _ _ VA Hw Hp V)).
Qed.

Lemma f_box_st G a A k : VTm G a A k -> VTmEq G (tbox a) a (topen k A) k.
Proof.
  intros Va. pose proof (VTm_VTy _ _ _ _ _ Va) as VA. apply f_red.
  2: exact (f_ty_conv _ _ _ _ _ Va (f_tyeq_sym _ _ _ _ (VTyEq_open_st _ _ _ VA))).
  vstart. pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof Hp as Hpc. cbn [subst].
  apply red1; [apply r_box_st, eq_refl | apply ty_box, ty_wkr, Ta |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (st_open_ty _ _ _ Hpc HiA))) | exact (box_st _ _ _ _ Hpc HiA Ta)].
Qed.

Lemma f_unbox_st G a A k : VTm G a (topen k A) k -> VTy G A k -> VTmEq G (tunbox a) a A k.
Proof.
  intros Va VA. pose proof (f_ty_conv _ _ _ _ _ Va (VTyEq_open_st _ _ _ VA)) as Va'. apply f_red; [| exact Va'].
  vstart. pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc _ _ _ _ _ _ _ Va' Hw Hp V) as Ta'.
  pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA. pose proof Hp as Hpc. cbn [subst] in Ta |- *.
  apply red1; [apply r_unbox_st, eq_refl | exact (ty_unbox _ _ _ _ Ta Hpc HiA) | exact Ta' |
    exact (st_unbox_gen _ _ _ _ Hpc HiA Ta)].
Qed.

Lemma f_box G a A k : VTm (erestr :: G) a A k -> VTm G (tbox a) (topen k A) k.
Proof.
  intros Va.
  exact (VTmEq_refl_l _ _ _ _ _ (f_box_st _ _ _ _ (VTm_unrestr _ _ _ _ Va))).
Qed.

Lemma f_cong_box G a a' A k : VTmEq (erestr :: G) a a' A k -> VTmEq G (tbox a) (tbox a') (topen k A) k.
Proof.
  intros Va.
  pose proof (VTmEq_unrestr _ _ _ _ _ Va) as Va'. pose proof (VTm_VTy _ _ _ _ _ Va') as VA.
  exact (f_chain _ _ _ _ _ _ _ _ (f_box_st _ _ _ _ (VTmEq_refl_l _ _ _ _ _ Va')) (f_box_st _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Va'))
           Va' (f_tyeq_sym _ _ _ _ (VTyEq_open_st _ _ _ VA))).
Qed.

Lemma f_unbox G a A k : VTm G a (topen k A) k -> haspred G -> VTy G A k -> VTm G (tunbox a) A k.
Proof.
  intros Va _ VA.
  exact (VTmEq_refl_l _ _ _ _ _ (f_unbox_st _ _ _ _ Va VA)).
Qed.

Lemma f_cong_unbox G a a' A k : VTmEq G a a' (topen k A) k -> haspred G -> VTy G A k ->
  VTmEq G (tunbox a) (tunbox a') A k.
Proof.
  intros Va _ VA.
  exact (f_chain _ _ _ _ _ _ _ _ (f_unbox_st _ _ _ _ (VTmEq_refl_l _ _ _ _ _ Va) VA)
           (f_unbox_st _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Va) VA) Va (VTyEq_open_st _ _ _ VA)).
Qed.

Lemma f_open_beta G a A k : VTm G a A k -> haspred G -> VTmEq G (tunbox (tbox a)) a A k.
Proof.
  intros Va _.
  pose proof (VTm_VTy _ _ _ _ _ Va) as VA. pose proof (f_box_st _ _ _ _ Va) as E.
  exact (f_eq_trans _ _ _ _ _ _ (f_unbox_st _ _ _ _ (VTmEq_refl_l _ _ _ _ _ E) VA)
           (f_eq_conv _ _ _ _ _ _ E (VTyEq_open_st _ _ _ VA))).
Qed.

Lemma f_open_eta G a b A k : VTm G a (topen k A) k -> VTm G b (topen k A) k ->
  VTmEq (erestr :: G) (tunbox a) (tunbox b) A k -> VTmEq G a b (topen k A) k.
Proof.
  intros Va Vb Ve.
  pose proof (VTmEq_unrestr _ _ _ _ _ Ve) as Ve'. pose proof (VTm_VTy _ _ _ _ _ Ve') as VA.
  pose proof (f_unbox_st _ _ _ _ Va VA) as Ea. pose proof (f_unbox_st _ _ _ _ Vb VA) as Eb.
  apply (f_eq_conv _ _ _ A); [| exact (f_tyeq_sym _ _ _ _ (VTyEq_open_st _ _ _ VA))].
  exact (f_eq_trans _ _ _ _ _ _ (f_eq_sym _ _ _ _ _ Ea) (f_eq_trans _ _ _ _ _ _ Ve' Eb)).
Qed.

(** ** [♭] *)

Lemma VTyEq_flat_st G A k : VTy G A k -> VTyEq G (tflat k A) A k.
Proof.
  intros VA. apply f_tyeq_red; [| exact VA]. vstart. cbn [subst].
  exact (flat_redTy _ _ _ Hp (Vesc_ty _ _ _ _ _ _ VA Hw Hp V)).
Qed.

Lemma f_tyeq_flat G A A' k : VTyEq (elock Mflat :: G) A A' k -> VTyEq G (tflat k A) (tflat k A') k.
Proof.
  intros VAA. pose proof (VTyEq_unlock _ _ _ _ _ VAA) as VE.
  exact (f_tyeq_trans _ _ _ _ _ (VTyEq_flat_st _ _ _ (VTyEq_VTy _ _ _ _ VE))
           (f_tyeq_trans _ _ _ _ _ VE (f_tyeq_sym _ _ _ _ (VTyEq_flat_st _ _ _ (VTyEq_VTy_r _ _ _ _ VE))))).
Qed.

Lemma f_cong_flat G A A' k : VTmEq (elock Mflat :: G) A A' (tsort k) (usort k) ->
  VTmEq G (tflat k A) (tflat k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_of_ty; [exact (f_tyeq_flat _ _ _ _ (f_tyeq_decode _ _ _ _ VA)) |].
  vstart. destruct (VTm_esc _ _ _ _ _ _ _ _ VA (wf_flat _ Hw) (hp_flat _ Hp) (VSubEq_flat _ _ _ _ Hw Hp V)) as (T1 & T2 & T3).
  cbn [subst] in *. splits; [apply ty_flatform, T1 | apply ty_flatform, T2 | apply cong_flat, T3].
Qed.

Lemma f_flatform G A k : VTm (elock Mflat :: G) A (tsort k) (usort k) -> VTm G (tflat k A) (tsort k) (usort k).
Proof. apply f_cong_flat. Qed.

Lemma f_fint_st G a A k : VTy G A k -> VTm G a A k -> VTmEq G (tfint a) a (tflat k A) k.
Proof.
  intros VA Va. apply f_red.
  2: exact (f_ty_conv _ _ _ _ _ Va (f_tyeq_sym _ _ _ _ (VTyEq_flat_st _ _ _ VA))).
  vstart. pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof Hp as Hpc. cbn [subst].
  pose proof (isty_flat_in_phase _ _ _ Hpc HiA) as HiAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc Ta) as Taf.
  apply red1; [apply r_fint_st, eq_refl | exact (ty_fint _ _ _ _ HiAf Taf) |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (st_flat_ty _ _ _ Hpc HiA))) | exact (st_fint_gen _ _ _ _ Hpc HiAf Taf)].
Qed.

Lemma f_cong_fint G A a a' k : VTy (elock Mflat :: G) A k -> VTmEq (elock Mflat :: G) a a' A k ->
  VTmEq G (tfint a) (tfint a') (tflat k A) k.
Proof.
  intros VA Va. pose proof (VTy_unlock _ _ _ _ VA) as VA'. pose proof (VTmEq_unlock _ _ _ _ _ _ Va) as Va'.
  exact (f_chain _ _ _ _ _ _ _ _ (f_fint_st _ _ _ _ VA' (VTmEq_refl_l _ _ _ _ _ Va'))
           (f_fint_st _ _ _ _ VA' (VTmEq_refl_r _ _ _ _ _ Va')) Va' (f_tyeq_sym _ _ _ _ (VTyEq_flat_st _ _ _ VA'))).
Qed.

Lemma f_fint G A a k : VTy (elock Mflat :: G) A k -> VTm (elock Mflat :: G) a A k -> VTm G (tfint a) (tflat k A) k.
Proof. apply f_cong_fint. Qed.

(** ** [♯] *)

Lemma sharp_redTy D A k : haspred D -> isty D A k -> redTy D (tsharp k A) A k.
Proof.
  intros Hp HA. unfold redTy. splits.
  - apply reds_one, r_sharp_st. reflexivity.
  - exact (sharp_isty _ _ _ Hp HA).
  - exact HA.
  - exact (st_sharp_ty _ _ _ Hp HA).
Qed.

Lemma VTyEq_sharp_st G A k : VTy G A k -> VTyEq G (tsharp k A) A k.
Proof.
  intros VA. apply f_tyeq_red; [| exact VA]. vstart. cbn [subst].
  exact (sharp_redTy _ _ _ Hp (Vesc_ty _ _ _ _ _ _ VA Hw Hp V)).
Qed.

Lemma f_tyeq_sharp G A A' k : VTyEq G A A' k -> VTyEq G (tsharp k A) (tsharp k A') k.
Proof.
  intros VE.
  exact (f_tyeq_trans _ _ _ _ _ (VTyEq_sharp_st _ _ _ (VTyEq_VTy _ _ _ _ VE))
           (f_tyeq_trans _ _ _ _ _ VE (f_tyeq_sym _ _ _ _ (VTyEq_sharp_st _ _ _ (VTyEq_VTy_r _ _ _ _ VE))))).
Qed.

Lemma f_cong_sharp G A A' k : VTmEq G A A' (tsort k) (usort k) ->
  VTmEq G (tsharp k A) (tsharp k A') (tsort k) (usort k).
Proof.
  intros VA. apply code_of_ty; [exact (f_tyeq_sharp _ _ _ _ (f_tyeq_decode _ _ _ _ VA)) |].
  vstart. destruct (VTm_esc _ _ _ _ _ _ _ _ VA Hw Hp V) as (T1 & T2 & T3).
  cbn [subst] in *. splits; [apply ty_sharpform, T1 | apply ty_sharpform, T2 | apply cong_sharp, T3].
Qed.

Lemma f_sharpform G A k : VTm G A (tsort k) (usort k) -> VTm G (tsharp k A) (tsort k) (usort k).
Proof. apply f_cong_sharp. Qed.

Lemma f_sint_st G a A k : VTy G A k -> VTm G a A k -> VTmEq G (tsint a) a (tsharp k A) k.
Proof.
  intros VA Va. apply f_red.
  2: exact (f_ty_conv _ _ _ _ _ Va (f_tyeq_sym _ _ _ _ (VTyEq_sharp_st _ _ _ VA))).
  vstart. pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA.
  pose proof Hp as Hpc. cbn [subst].
  apply red1; [apply r_sint_st, eq_refl | exact (ty_sint _ _ _ _ HiA (typ_sharp_in _ _ _ _ Ta)) |
    exact (ty_conv _ _ _ _ _ Ta (tyeq_sym _ _ _ _ (st_sharp_ty _ _ _ Hpc HiA))) |
    exact (sint_st _ _ _ _ Hpc HiA (typ_sharp_in _ _ _ _ Ta))].
Qed.

Lemma f_sel_st G M A k : VTy G A k -> VTm G M (tsharp k A) k -> VTmEq G (tsel M) M A k.
Proof.
  intros VA VM. pose proof (f_ty_conv _ _ _ _ _ VM (VTyEq_sharp_st _ _ _ VA)) as VM'. apply f_red; [| exact VM'].
  vstart. pose proof (Vesc _ _ _ _ _ _ _ VM Hw Hp V) as TM. pose proof (Vesc _ _ _ _ _ _ _ VM' Hw Hp V) as TM'.
  pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA. pose proof Hp as Hpc. cbn [subst] in TM |- *.
  pose proof (isty_flat_in_phase _ _ _ Hpc HiA) as HiAf. pose proof (typ_flat_in_phase _ _ _ _ Hpc TM) as TMf.
  apply red1; [apply r_sel_st, eq_refl | exact (ty_sel _ _ _ _ HiAf TMf) | exact TM' | exact (st_sel_gen _ _ _ _ Hpc HiAf TMf)].
Qed.

Lemma f_cong_sint G A a a' k : VTy G A k -> VTmEq (elock Msharp :: G) a a' A k ->
  VTmEq G (tsint a) (tsint a') (tsharp k A) k.
Proof.
  intros VA Va. pose proof (VTmEq_unlock _ _ _ _ _ _ Va) as Va'.
  exact (f_chain _ _ _ _ _ _ _ _ (f_sint_st _ _ _ _ VA (VTmEq_refl_l _ _ _ _ _ Va'))
           (f_sint_st _ _ _ _ VA (VTmEq_refl_r _ _ _ _ _ Va')) Va' (f_tyeq_sym _ _ _ _ (VTyEq_sharp_st _ _ _ VA))).
Qed.

Lemma f_sint G A a k : VTy G A k -> VTm (elock Msharp :: G) a A k -> VTm G (tsint a) (tsharp k A) k.
Proof. apply f_cong_sint. Qed.

Lemma f_cong_sel G A M M' k : VTy (elock Mflat :: G) A k -> VTmEq (elock Mflat :: G) M M' (tsharp k A) k ->
  VTmEq G (tsel M) (tsel M') A k.
Proof.
  intros VA VM. pose proof (VTy_unlock _ _ _ _ VA) as VA'. pose proof (VTmEq_unlock _ _ _ _ _ _ VM) as VM'.
  exact (f_chain _ _ _ _ _ _ _ _ (f_sel_st _ _ _ _ VA' (VTmEq_refl_l _ _ _ _ _ VM'))
           (f_sel_st _ _ _ _ VA' (VTmEq_refl_r _ _ _ _ _ VM')) VM' (VTyEq_sharp_st _ _ _ VA')).
Qed.

Lemma f_sel G A M k : VTy (elock Mflat :: G) A k -> VTm (elock Mflat :: G) M (tsharp k A) k -> VTm G (tsel M) A k.
Proof. apply f_cong_sel. Qed.

Lemma f_sharp_beta G A a k : VTy (elock Mflat :: G) A k -> VTm (elock Mflat :: G) a A k ->
  VTmEq G (tsel (tsint a)) a A k.
Proof.
  intros VA Va. pose proof (VTy_unlock _ _ _ _ VA) as VA'. pose proof (VTm_unlock _ _ _ _ _ Va) as Va'.
  pose proof (f_sint_st _ _ _ _ VA' Va') as E.
  exact (f_eq_trans _ _ _ _ _ _ (f_sel_st _ _ _ _ VA' (VTmEq_refl_l _ _ _ _ _ E)) (f_eq_conv _ _ _ _ _ _ E (VTyEq_sharp_st _ _ _ VA'))).
Qed.

Lemma f_sharp_eta G A M k : VTy G A k -> VTm G M (tsharp k A) k -> VTmEq G M (tsint (tsel M)) (tsharp k A) k.
Proof.
  intros VA VM. pose proof (f_sel_st _ _ _ _ VA VM) as E.
  pose proof (f_sint_st _ _ _ _ VA (VTmEq_refl_l _ _ _ _ _ E)) as E2.
  apply f_eq_sym. refine (f_eq_trans _ _ _ _ _ _ E2 _).
  exact (f_eq_conv _ _ _ _ _ _ E (f_tyeq_sym _ _ _ _ (VTyEq_sharp_st _ _ _ VA))).
Qed.

(** ** Binders: [∀] and [∃] *)

Lemma subst_errt s k A : subst s (errt k A) = errt k (subst s A).
Proof. reflexivity. Qed.

(** The syntactic premises of a binder at a substitution. *)
Lemma binder_esc G A B kA k D s s' : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D -> VSubEq D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (erestr :: elock Msharp :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
    (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VB VC Hw Hp V. pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  splits; [exact HiA | exact (Vesc_ty _ _ _ _ _ _ VB Hw1 Hp1 W) |].
  exact (tyeq_phase_sharp _ _ _ _ (VCst_esc _ _ _ _ _ D s VA VC Hw Hp (VSubEq_refl_l _ _ _ _ V))).
Qed.

Lemma code_esc G A k D s s' : VTy G A k -> wf D -> haspred D -> VSubEq D s s' G -> typ D (subst s A) (tsort k) (usort k).
Proof. intros VA Hw Hp V. exact (isty_code _ _ _ (Vesc_ty _ _ _ _ _ _ VA Hw Hp V)). Qed.

Lemma code_esc1 G A B kA k D s s' : VTy G A kA -> VTy (evar A kA :: G) B k -> wf D -> haspred D -> VSubEq D s s' G ->
  typ (evar (subst s A) kA :: D) (subst (ups s) B) (tsort k) (usort k).
Proof.
  intros VA VB Hw Hp V. pose proof (Vesc_ty _ _ _ _ _ _ VA Hw Hp V) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  exact (code_esc _ _ _ _ _ _ VB Hw1 Hp1 (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA))).
Qed.

Section Binder.
  Variable mk : kind -> kind -> tm -> tm -> tm.
  Hypothesis Hred : forall ph kA k A B, strips ph = true -> red ph (mk kA k A B) (inst1 B (errt kA A)).
  Hypothesis Hsubst : forall s kA k A B, subst s (mk kA k A B) = mk kA k (subst s A) (subst (ups s) B).
  Hypothesis Hform : forall G A B kA k, typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (mk kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Hypothesis Hst : forall G A B a kA k, haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> tyeq G (mk kA k A B) (inst1 B a) (kpi kA k).

  Lemma binder_redTy D A B kA k : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
    redTy D (mk kA k A B) (inst1 B (errt kA A)) (kpi kA k).
  Proof using All.
    intros Hp HA HB Cs. pose proof (errt_typ_c _ _ _ Hp HA) as Te. unfold redTy. splits.
    - apply reds_one, Hred. reflexivity.
    - apply decode, Hform; [apply isty_code; exact HA | apply isty_code; exact HB | exact Cs].
    - exact (isty_kleq _ _ _ _ (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Te)).
    - exact (Hst _ _ _ _ _ _ Hp HA HB Cs Te).
  Qed.

  Lemma VTyEq_binder_err G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
    VTyEq G (mk kA k A B) (inst1 B (errt kA A)) (kpi kA k).
  Proof using All.
    intros VA VB VC. apply f_tyeq_red.
    2: exact (f_isty_lift _ _ _ _ (kle_kpi kA k) (f_isty_subst _ _ _ _ _ _ VB (f_errt _ _ _ VA))).
    vstart. destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
    rewrite subst_inst1, subst_errt, Hsubst. exact (binder_redTy _ _ _ _ _ Hp HiA HiB Cs).
  Qed.

  Lemma VTyEq_binder_st G A B a kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTm G a A kA ->
    VTyEq G (mk kA k A B) (inst1 B a) (kpi kA k).
  Proof using All.
    intros VA VB VC Va. refine (f_tyeq_trans _ _ _ _ _ (VTyEq_binder_err _ _ _ _ _ VA VB VC) _).
    exact (f_tyeq_lift _ _ _ _ _ (kle_kpi kA k) (f_cst_inst _ _ _ _ _ _ _ VA VC (f_errt _ _ _ VA) Va VB)).
  Qed.

  Lemma VTy_binder G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
    VTy G (mk kA k A B) (kpi kA k).
  Proof using All. intros VA VB VC. exact (VTyEq_VTy _ _ _ _ (VTyEq_binder_err _ _ _ _ _ VA VB VC)). Qed.

  (** Type-level congruence, from the well-formedness of both sides. *)
  Lemma f_tyeq_binder G A A' B B' kA k : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k ->
    VTy G (mk kA k A B) (kpi kA k) -> VTy G (mk kA k A' B') (kpi kA k) ->
    VTyEq G (mk kA k A B) (mk kA k A' B') (kpi kA k).
  Proof using All.
    intros VAA VBB VX VX'. pose proof (VTyEq_VTy _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VAA) as VA'.
    pose proof (VTyEq_VTy _ _ _ _ VBB) as VB. pose proof (VTyEq_VTy_r _ _ _ _ VBB) as VB'.
    pose proof (f_ctxconv_ty _ _ _ _ _ _ VB' VAA) as VB'1.
    pose proof (f_errt _ _ _ VA) as Ve. pose proof (f_errt _ _ _ VA') as Ve'.
    assert (Eee : VTmEq G (errt kA A) (errt kA A') A kA).
    { unfold errt. apply f_cong_exfalso; [exact VAA | exact (f_star_empty G)]. }
    assert (E1 : VTyEq G (mk kA k A B) (inst1 B (errt kA A)) (kpi kA k)).
    { apply f_tyeq_step; [| exact VX | exact (f_isty_lift _ _ _ _ (kle_kpi kA k) (f_isty_subst _ _ _ _ _ _ VB Ve))].
      intros s. rewrite subst_inst1, subst_errt, Hsubst. apply Hred. reflexivity. }
    assert (E2 : VTyEq G (mk kA k A' B') (inst1 B' (errt kA A')) (kpi kA k)).
    { apply f_tyeq_step; [| exact VX' | exact (f_isty_lift _ _ _ _ (kle_kpi kA k) (f_isty_subst _ _ _ _ _ _ VB'1 Ve'))].
      intros s. rewrite subst_inst1, subst_errt, Hsubst. apply Hred. reflexivity. }
    pose proof (f_tyeq_lift _ _ _ _ _ (kle_kpi kA k) (f_tyeq_subst2 _ _ _ _ _ _ _ _ VBB Eee)) as Em.
    exact (f_tyeq_trans _ _ _ _ _ E1 (f_tyeq_trans _ _ _ _ _ Em (f_tyeq_sym _ _ _ _ E2))).
  Qed.

  (** Code-level congruence. *)
  Lemma f_cong_binder G A A' B B' kA k :
    VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort k) (usort k) ->
    VCst G A B kA k -> VCst G A' B' kA k ->
    (forall D A A' B B', tmeq D A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: D) B B' (tsort k) (usort k) ->
       tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
       tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: D) (wk B') (ren (upr S) B') k ->
       tmeq D (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))) ->
    VTmEq G (mk kA k A B) (mk kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof using All.
    intros VAA VBB VC VC' Hcong. pose proof (f_tyeq_decode _ _ _ _ VAA) as VE.
    pose proof (VTyEq_VTy _ _ _ _ VE) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VE) as VA'.
    pose proof (f_decode _ _ _ (VTmEq_refl_l _ _ _ _ _ VBB)) as VB.
    pose proof (f_ctxconv_ty _ _ _ _ _ _ (f_decode _ _ _ (VTmEq_refl_r _ _ _ _ _ VBB)) VE) as VB'.
    apply code_of_ty.
    - apply f_tyeq_binder; [exact VE | exact (f_tyeq_decode _ _ _ _ VBB) | exact (VTy_binder _ _ _ _ _ VA VB VC) |
        exact (VTy_binder _ _ _ _ _ VA' VB' VC')].
    - vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
      destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
      destruct (binder_esc _ _ _ _ _ _ _ _ VA' VB' VC' Hw Hp Vr) as (HiA' & HiB' & Cs').
      destruct (VTm_esc _ _ _ _ _ _ _ _ VAA Hw Hp V) as (TA & TA' & EA). cbn [subst] in TA, TA', EA.
      pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
      destruct ext_ok with (1 := Hw) (2 := Hp) (3 := HiA) as [Hw1 Hp1].
      destruct (VTm_esc _ _ _ _ _ _ _ _ VBB Hw1 Hp1 W) as (TB & TB' & EB). cbn [subst] in TB, TB', EB.
      rewrite !Hsubst. splits.
      + exact (Hform _ _ _ _ _ TA (isty_code _ _ _ HiB) Cs).
      + exact (Hform _ _ _ _ _ TA' (isty_code _ _ _ HiB') Cs').
      + exact (Hcong _ _ _ _ _ EA EB Cs Cs').
  Qed.
End Binder.

Section Instances.
  Let Hs_fall s kA k A B : subst s (tfall kA k A B) = tfall kA k (subst s A) (subst (ups s) B). Proof. reflexivity. Defined.
  Let Hs_exists s kA k A B : subst s (texists kA k A B) = texists kA k (subst s A) (subst (ups s) B). Proof. reflexivity. Defined.

  Lemma VTyEq_fall_err G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
    VTyEq G (tfall kA k A B) (inst1 B (errt kA A)) (kpi kA k).
  Proof. exact (VTyEq_binder_err tfall r_fall_st Hs_fall ty_fallform st_fall_ty G A B kA k). Qed.
  Lemma VTyEq_fall_st G A B a kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTm G a A kA ->
    VTyEq G (tfall kA k A B) (inst1 B a) (kpi kA k).
  Proof. exact (VTyEq_binder_st tfall r_fall_st Hs_fall ty_fallform st_fall_ty G A B a kA k). Qed.
  Lemma VTy_fall G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTy G (tfall kA k A B) (kpi kA k).
  Proof. exact (VTy_binder tfall r_fall_st Hs_fall ty_fallform st_fall_ty G A B kA k). Qed.
  Lemma f_tyeq_fall G A A' B B' kA k : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k ->
    VTy G (tfall kA k A B) (kpi kA k) -> VTy G (tfall kA k A' B') (kpi kA k) ->
    VTyEq G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).
  Proof. exact (f_tyeq_binder tfall r_fall_st Hs_fall ty_fallform st_fall_ty G A A' B B' kA k). Qed.
  Lemma f_cong_fall G A A' B B' kA k :
    VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort k) (usort k) ->
    VCst G A B kA k -> VCst G A' B' kA k ->
    VTmEq G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof.
    intros VAA VBB VC VC'. exact (f_cong_binder tfall r_fall_st Hs_fall ty_fallform st_fall_ty G A A' B B' kA k VAA VBB VC VC'
      (fun D A A' B B' => cong_fall D A A' B B' kA k)).
  Qed.

  Lemma VTyEq_exists_err G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
    VTyEq G (texists kA k A B) (inst1 B (errt kA A)) (kpi kA k).
  Proof. exact (VTyEq_binder_err texists r_exists_st Hs_exists ty_existsform st_exists_ty G A B kA k). Qed.
  Lemma VTyEq_exists_st G A B a kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTm G a A kA ->
    VTyEq G (texists kA k A B) (inst1 B a) (kpi kA k).
  Proof. exact (VTyEq_binder_st texists r_exists_st Hs_exists ty_existsform st_exists_ty G A B a kA k). Qed.
  Lemma VTy_exists G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
    VTy G (texists kA k A B) (kpi kA k).
  Proof. exact (VTy_binder texists r_exists_st Hs_exists ty_existsform st_exists_ty G A B kA k). Qed.
  Lemma f_tyeq_exists G A A' B B' kA k : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k ->
    VTy G (texists kA k A B) (kpi kA k) -> VTy G (texists kA k A' B') (kpi kA k) ->
    VTyEq G (texists kA k A B) (texists kA k A' B') (kpi kA k).
  Proof. exact (f_tyeq_binder texists r_exists_st Hs_exists ty_existsform st_exists_ty G A A' B B' kA k). Qed.
  Lemma f_cong_exists G A A' B B' kA k :
    VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort k) (usort k) ->
    VCst G A B kA k -> VCst G A' B' kA k ->
    VTmEq G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof.
    intros VAA VBB VC VC'.
    exact (f_cong_binder texists r_exists_st Hs_exists ty_existsform st_exists_ty G A A' B B' kA k VAA VBB VC VC'
      (fun D A A' B B' => cong_exists D A A' B B' kA k)).
  Qed.
End Instances.

Lemma f_fallform G A B kA k :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort k) (usort k) -> VCst G A B kA k ->
  VTm G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. exact (f_cong_fall _ _ _ _ _ _ _ VA VB VC VC). Qed.

Lemma f_existsform G A B kA k :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort k) (usort k) -> VCst G A B kA k ->
  VTm G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
Proof. intros VA VB VC. exact (f_cong_exists _ _ _ _ _ _ _ VA VB VC VC). Qed.

Lemma VCst_ctxconv G A A' B kA k : VCst G A' B kA k -> VTyEq G A A' kA -> VCst G A B kA k.
Proof.
  intros VC VE. unfold VCst in *. vstart. apply VC; try assumption.
  destruct V as [[[V0 E0] E1] Hq]. split; [|exact Hq].
  pose proof (VSubEq_ctxconv _ _ _ _ _ _ _ (f_tyeq_sym _ _ _ _ VE) Hw Hp (conj V0 E0)) as V1.
  exact (VSubEq_ctxconv _ _ _ _ _ _ _ (f_tyeq_wk _ _ _ _ A' kA (f_tyeq_sym _ _ _ _ VE)) Hw Hp (conj V1 E1)).
Qed.

(** ** [∀]-elimination *)

Lemma f_inst_st G f a A B kA k : VTm G f (tfall kA k A B) (kpi kA k) -> VTm G a A kA ->
  VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTmEq G (tinst k f a) f (inst1 B a) k.
Proof.
  intros Vf Va VB VC. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_ty_conv _ _ _ _ _ Vf (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Va))
                (f_isty_subst _ _ _ _ _ _ VB Va)) as Vf'.
  apply f_red; [| exact Vf'].
  vstart. destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (Vesc _ _ _ _ _ _ _ Vf Hw Hp V) as Tf. pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta.
  pose proof (Vesc _ _ _ _ _ _ _ Vf' Hw Hp V) as Tf'. cbn [subst] in Tf.
  rewrite subst_inst1 in Tf' |- *. cbn [subst].
  apply red1; [apply r_inst_st, eq_refl | exact (ty_inst _ _ _ _ _ _ _ Tf Ta HiB Cs) | exact Tf' |
    exact (st_inst_gen _ _ _ _ _ _ _ Hp Tf Ta HiB Cs)].
Qed.

Lemma f_inst G f a A B kA k : VTm G f (tfall kA k A B) (kpi kA k) -> VTm G a A kA ->
  VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTm G (tinst k f a) (inst1 B a) k.
Proof. intros Vf Va VB VC. exact (VTmEq_refl_l _ _ _ _ _ (f_inst_st _ _ _ _ _ _ _ Vf Va VB VC)). Qed.

Lemma f_cong_inst G f f' a a' A B kA k : VTmEq G f f' (tfall kA k A B) (kpi kA k) -> VTmEq G a a' A kA ->
  VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTmEq G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va VB VC. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  pose proof (VTmEq_refl_l _ _ _ _ _ Va) as Va1. pose proof (VTmEq_refl_r _ _ _ _ _ Va) as Va2.
  pose proof (f_inst_st _ _ _ _ _ _ _ (VTmEq_refl_l _ _ _ _ _ Vf) Va1 VB VC) as E1.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_inst_st _ _ _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vf) Va2 VB VC)
                (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VB) (f_eq_sym _ _ _ _ _ Va))) as E2.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_eq_conv _ _ _ _ _ _ Vf (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Va1))
                (f_isty_subst _ _ _ _ _ _ VB Va1)) as Em.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ Em (f_eq_sym _ _ _ _ _ E2))).
Qed.

Lemma f_fall_irr G A B f a b kA k : haspred G -> VTm G f (tfall kA k A B) (kpi kA k) ->
  VTy (evar A kA :: G) B k -> VCst G A B kA k -> VTm G a A kA -> VTm G b A kA ->
  VTmEq G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof.
  intros _ Vf VB VC Va Vb. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  pose proof (f_inst_st _ _ _ _ _ _ _ Vf Va VB VC) as E1.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_inst_st _ _ _ _ _ _ _ Vf Vb VB VC) (f_cst_inst _ _ _ _ _ _ _ VA VC Vb Va VB)) as E2.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_sym _ _ _ _ _ E2)).
Qed.

(** ** [Λ] *)

(** The irrelevance premise at two points. *)
Lemma f_irr_inst G A b B kA k x y : VIrr G A b B kA k -> VTm G x A kA -> VTm G y A kA ->
  VTmEq G (inst1 b x) (inst1 b y) (inst1 B x) k.
Proof.
  intros Vi Vx Vy. vstart.
  pose proof (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V Vx) as V1.
  pose proof (VSubEq_inst _ _ _ _ _ _ _ Hw Hp V1 (f_ty_wk _ _ _ _ A kA Vy)) as V2.
  destruct (Vi D _ _ Hw Hp (conj V2 Hp)) as [P (X & E & H)].
  rewrite !subst_scons2_uprS in H. rewrite !subst_wk1, !shift_scons in X, E, H. rewrite (subst_wk1 (scons (subst s' x) s') y), shift_scons in H.
  rewrite !subst_inst1'. exists P. split; [exact X|]. split; [exact E|]. exact H.
Qed.

Lemma VIrr_ctxconv G A A' b B kA k : VIrr G A' b B kA k -> VTyEq G A A' kA -> VIrr G A b B kA k.
Proof.
  intros VC VE. unfold VIrr in *. vstart. apply VC; try assumption.
  destruct V as [[[V0 E0] E1] Hq]. split; [|exact Hq].
  pose proof (VSubEq_ctxconv _ _ _ _ _ _ _ (f_tyeq_sym _ _ _ _ VE) Hw Hp (conj V0 E0)) as V1.
  exact (VSubEq_ctxconv _ _ _ _ _ _ _ (f_tyeq_wk _ _ _ _ A' kA (f_tyeq_sym _ _ _ _ VE)) Hw Hp (conj V1 E1)).
Qed.

Lemma f_Lam_err G A b B kA k : VTy G A kA -> VTm (evar A kA :: G) b B k -> VIrr G A b B kA k -> VCst G A B kA k ->
  VTmEq G (tLam kA k A b) (inst1 b (errt kA A)) (tfall kA k A B) (kpi kA k).
Proof.
  intros VA Vb Vi VC. pose proof (VTm_VTy _ _ _ _ _ Vb) as VB. pose proof (f_errt _ _ _ VA) as Ve.
  apply f_red.
  2: { exact (f_ty_conv _ _ _ _ _ (f_eq_lift _ _ _ _ _ _ (kle_kpi kA k) (f_ty_subst _ _ _ _ _ _ _ Vb Ve))
                (f_tyeq_sym _ _ _ _ (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Ve))). }
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  destruct (Lam_syn _ _ _ _ _ _ D s s _ VA VB Vb Vi VC Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Tb & _ & Ti & _).
  pose proof (tmeq_phase_sharp _ _ _ _ _ Ti) as Ti'.
  pose proof (errt_typ _ _ _ Hp HiA) as Te. pose proof Hp as Hpc.
  rewrite subst_inst1, subst_errt. cbn [subst].
  apply red1; [apply r_Lam_st, eq_refl | exact (ty_Lam _ _ _ _ _ _ HiA Tb Ti' Cs) |
    exact (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) (ty_subst _ _ _ _ _ _ _ Tb Te))
             (tyeq_sym _ _ _ _ (st_fall_ty _ _ _ _ _ _ Hpc HiA HiB Cs Te))) |
    exact (Lam_st _ _ _ _ _ _ _ Hpc HiA HiB Tb Ti' Cs Te)].
Qed.

Lemma f_Lam G A b B kA k : VTy G A kA -> VTm (evar A kA :: G) b B k -> VIrr G A b B kA k -> VCst G A B kA k ->
  VTm G (tLam kA k A b) (tfall kA k A B) (kpi kA k).
Proof. intros VA Vb Vi VC. exact (VTmEq_refl_l _ _ _ _ _ (f_Lam_err _ _ _ _ _ _ VA Vb Vi VC)). Qed.

Lemma f_cong_Lam G A A' b b' B kA k : VTyEq G A A' kA -> VTmEq (evar A kA :: G) b b' B k ->
  VIrr G A b B kA k -> VIrr G A b' B kA k -> VCst G A B kA k ->
  VTmEq G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros VE Vbb Vi Vi' VC.
  pose proof (VTyEq_VTy _ _ _ _ VE) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VE) as VA'.
  pose proof (VTm_VTy _ _ _ _ _ Vbb) as VB. pose proof (f_errt _ _ _ VA) as Ve.
  pose proof (f_ctxconv_ty _ _ _ _ _ _ VB VE) as VB'.
  pose proof (f_ctxconv_tm _ _ _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vbb) VE) as Vb'.
  pose proof (VIrr_ctxconv _ _ _ _ _ _ _ Vi' (f_tyeq_sym _ _ _ _ VE)) as Vi''.
  pose proof (VCst_ctxconv _ _ _ _ _ _ VC (f_tyeq_sym _ _ _ _ VE)) as VC'.
  pose proof (f_Lam_err _ _ _ _ _ _ VA (VTmEq_refl_l _ _ _ _ _ Vbb) Vi VC) as E1.
  pose proof (f_Lam_err _ _ _ _ _ _ VA' Vb' Vi'' VC') as E2.
  assert (Eall : VTyEq G (tfall kA k A' B) (tfall kA k A B) (kpi kA k)).
  { apply f_tyeq_fall; [exact (f_tyeq_sym _ _ _ _ VE) | exact (f_tyeq_refl _ _ _ VB') |
      exact (VTy_fall _ _ _ _ _ VA' VB' VC') | exact (VTy_fall _ _ _ _ _ VA VB VC)]. }
  pose proof (f_ty_conv _ _ _ _ _ (f_errt _ _ _ VA') (f_tyeq_sym _ _ _ _ VE)) as Ve'.
  assert (Em : VTmEq G (inst1 b (errt kA A)) (inst1 b' (errt kA A')) (inst1 B (errt kA A)) k).
  { exact (f_eq_trans _ _ _ _ _ _ (f_eq_subst _ _ _ _ _ _ _ _ Vbb Ve) (f_irr_inst _ _ _ _ _ _ _ _ Vi' Ve Ve')). }
  pose proof (f_eq_conv _ _ _ _ _ _ (f_eq_lift _ _ _ _ _ _ (kle_kpi kA k) Em)
                (f_tyeq_sym _ _ _ _ (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Ve))) as Em'.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ Em' (f_eq_sym _ _ _ _ _ (f_eq_conv _ _ _ _ _ _ E2 Eall)))).
Qed.

Lemma f_fall_beta G A b B a kA k : VTy G A kA -> VTm (evar A kA :: G) b B k -> VIrr G A b B kA k ->
  VCst G A B kA k -> VTm G a A kA -> VTmEq G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros VA Vb Vi VC Va. pose proof (VTm_VTy _ _ _ _ _ Vb) as VB. pose proof (f_errt _ _ _ VA) as Ve.
  pose proof (f_Lam_err _ _ _ _ _ _ VA Vb Vi VC) as EL.
  pose proof (f_inst_st _ _ _ _ _ _ _ (VTmEq_refl_l _ _ _ _ _ EL) Va VB VC) as E1.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_eq_conv _ _ _ _ _ _ EL (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Va))
                (f_isty_subst _ _ _ _ _ _ VB Va)) as E2.
  pose proof (f_irr_inst _ _ _ _ _ _ _ _ Vi Va Ve) as E3.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ E2 (f_eq_sym _ _ _ _ _ E3))).
Qed.

Lemma f_fall_eta G A B f g kA k : VTy G A kA -> VTm G f (tfall kA k A B) (kpi kA k) ->
  VTm G g (tfall kA k A B) (kpi kA k) ->
  VTmEq (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k -> VCst G A B kA k ->
  VTmEq G f g (tfall kA k A B) (kpi kA k).
Proof.
  intros VA Vf Vg Ve VC. pose proof (VTm_VTy _ _ _ _ _ Ve) as VB. pose proof (f_errt _ _ _ VA) as Vr.
  pose proof (f_eq_subst _ _ _ _ _ _ _ _ Ve Vr) as E. unfold inst1 in E. cbn [subst] in E.
  fold (inst1 (wk f) (errt kA A)) (inst1 (wk g) (errt kA A)) in E. rewrite !inst1_wk in E. fold (inst1 B (errt kA A)) in E.
  pose proof (f_inst_st _ _ _ _ _ _ _ Vf Vr VB VC) as Ef. pose proof (f_inst_st _ _ _ _ _ _ _ Vg Vr VB VC) as Eg.
  pose proof (f_eq_trans _ _ _ _ _ _ (f_eq_sym _ _ _ _ _ Ef) (f_eq_trans _ _ _ _ _ _ E Eg)) as Efg.
  exact (f_eq_conv _ _ _ _ _ _ (f_eq_lift _ _ _ _ _ _ (kle_kpi kA k) Efg)
           (f_tyeq_sym _ _ _ _ (VTyEq_fall_st _ _ _ _ _ _ VA VB VC Vr))).
Qed.

(** ** Substitution of equal arguments *)

Lemma f_eq_subst2 G A kA t u B k a a' : VTmEq (evar A kA :: G) t u B k -> VTmEq G a a' A kA ->
  VTmEq G (inst1 t a) (inst1 u a') (inst1 B a) k.
Proof.
  intros Vt Va. pose proof (VTm_VTy _ _ _ _ _ Vt) as VB. pose proof (VTmEq_refl_l _ _ _ _ _ Va) as Va1.
  vstart. rewrite !subst_inst1'.
  destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  destruct (VTmEq_refl_r _ _ _ _ _ Va D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P' (X' & _ & _)].
  destruct (Vt D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X X' E H)) as [Q (Y & _ & HQ)].
  destruct (Va1 D s s' Hw Hp V) as [P1 (X1 & E1 & H1)].
  destruct (Va1 D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P1' (X1' & _ & _)].
  destruct (VB D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X1 X1' E1 H1)) as [Q1 (Y1 & EQ1)].
  exists Q. splits; [exact Y | exact (pEq_irr _ _ _ _ _ _ _ Y1 Y EQ1) | exact HQ].
Qed.

(** ** [♭]-elimination *)

Lemma flat_inst_eq G A k C C' kC : VTyEq (evar (tflat k A) k :: G) C C' kC ->
  VTyEq (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros VC. vstart. rewrite !subst_flatinst_any.
  destruct V as [V0 (P & P' & X & X' & E & H)].
  destruct (flat_LR _ _ _ _ _ Hp X) as [PF (XF & _ & _ & HC & _ & HF)].
  destruct (flat_LR _ _ _ _ _ Hp X') as [PF' (XF' & EF' & _)].
  assert (Vs : VSubEq D (scons (tfint (s 0)) (shift s)) (scons (tfint (s' 0)) (shift s')) (evar (tflat k A) k :: G)).
  { split; [exact V0|]. exists PF, PF'. cbn [subst]. splits; [exact XF | exact XF' | | exact (HF _ _ H)].
    apply HC. destruct (LRl_conv_hyp _ _ _ _ _ X _ _ X' E) as [_ HC']. apply HC'. exact EF'. }
  exact (VC D _ _ Hw Hp Vs).
Qed.

Lemma VTm_crisp G A k t B k' : VTm (ecrisp A k :: G) t B k' -> VTm (evar A k :: G) t B k'.
Proof. intros H. exact H. Qed.
Lemma VTm_uncrisp G A k t B k' : VTm (evar A k :: G) t B k' -> VTm (ecrisp A k :: G) t B k'.
Proof. intros H. exact H. Qed.
Lemma VTmEq_crisp G A k t u B k' : VTmEq (ecrisp A k :: G) t u B k' -> VTmEq (evar A k :: G) t u B k'.
Proof. intros H. exact H. Qed.

Lemma f_flet_red G A C M N k kC :
  VTy (elock Mflat :: G) A k -> VTy (evar (tflat k A) k :: G) C kC ->
  VTm G M (tflat k A) k -> VTm (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEq G (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros VA VC VM VN. pose proof (VTy_unlock _ _ _ _ VA) as VA'.
  pose proof (f_ty_conv _ _ _ _ _ VM (VTyEq_flat_st _ _ _ VA')) as VM'.
  pose proof (f_ty_subst _ _ _ _ _ _ _ (VTm_crisp _ _ _ _ _ _ VN) VM') as VNM. rewrite inst1_flatinst in VNM.
  pose proof (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VC) (f_fint_st _ _ _ _ VA' VM')) as EC.
  pose proof (f_ty_conv _ _ _ _ _ VNM EC) as VR.
  apply f_red; [| exact VR].
  vstart. pose proof (Vesc _ _ _ _ _ _ _ VM Hw Hp V) as TM. cbn [subst] in TM.
  pose proof (Vesc_ty _ _ _ _ _ _ VA (wf_flat _ Hw) (hp_flat _ Hp) (VSubEq_flat _ _ _ _ Hw Hp V)) as HiA.
  pose proof (VTyEq_VTy _ _ _ _ (VTyEq_flat_st _ _ _ VA')) as VF.
  pose proof (Vesc_ty _ _ _ _ _ _ VF Hw Hp V) as HiF. cbn [subst] in HiF.
  destruct (ext_ok D _ _ Hw Hp HiF) as [Hw1 Hp1].
  pose proof (Vesc_ty _ _ _ _ _ _ VC Hw1 Hp1 (VSubEq_up _ _ _ _ _ _ _ VF Hw Hp V HiF (tyeq_refl _ _ _ HiF))) as HiC.
  pose proof (wf_crisp _ _ _ Hw HiA) as Hw2. pose proof (hp_crisp (subst s A) k _ Hp) as Hp2.
  pose proof (VSubEq_cup _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ (isty_flat_out _ _ _ HiA))) as W2.
  pose proof (Vesc _ _ _ _ _ _ _ VN Hw2 Hp2 W2) as TN. rewrite subst_flatinst in TN.
  pose proof (Vesc _ _ _ _ _ _ _ VR Hw Hp V) as Tr.
  rewrite !subst_inst1 in Tr |- *. cbn [subst].
  apply red1; [apply r_flet_st, eq_refl | exact (ty_flet _ _ _ _ _ _ _ HiA HiC TM TN) | exact Tr |
    exact (flet_st _ _ _ _ _ _ _ Hp HiA HiC TM TN)].
Qed.

Lemma f_flet G A C M N k kC :
  VTy (elock Mflat :: G) A k -> VTy (evar (tflat k A) k :: G) C kC ->
  VTm G M (tflat k A) k -> VTm (ecrisp A k :: G) N (flatinst C) kC -> VTm G (tflet kC k A C M N) (inst1 C M) kC.
Proof. intros VA VC VM VN. exact (VTmEq_refl_l _ _ _ _ _ (f_flet_red _ _ _ _ _ _ _ VA VC VM VN)). Qed.

Lemma f_flat_beta G A C a N k kC : VTy (elock Mflat :: G) A k -> VTy (evar (tflat k A) k :: G) C kC ->
  VTm (elock Mflat :: G) a A k -> VTm (ecrisp A k :: G) N (flatinst C) kC ->
  VTmEq G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC.
Proof.
  intros VA VC Va VN. pose proof (VTy_unlock _ _ _ _ VA) as VA'. pose proof (VTm_unlock _ _ _ _ _ Va) as Va'.
  pose proof (f_fint _ _ _ _ VA Va) as Vf.
  pose proof (f_flet_red _ _ _ _ _ _ _ VA VC Vf VN) as E1.
  pose proof (f_ty_conv _ _ _ _ _ Vf (VTyEq_flat_st _ _ _ VA')) as Vf'.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_fint_st _ _ _ _ VA' Va') (VTyEq_flat_st _ _ _ VA')) as Efa.
  pose proof (f_eq_subst2 _ _ _ _ _ _ _ _ _ (VTm_crisp _ _ _ _ _ _ VN) Efa) as E2. rewrite inst1_flatinst in E2.
  pose proof (f_fint_st _ _ _ _ VA' Vf') as Eff.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_conv _ _ _ _ _ _ E2 (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VC) Eff))).
Qed.

Lemma f_cong_flet G A A' C C' M M' N N' k kC :
  VTy (elock Mflat :: G) A k -> VTyEq (elock Mflat :: G) A A' k -> VTyEq (evar (tflat k A) k :: G) C C' kC ->
  VTmEq G M M' (tflat k A) k -> VTmEq (ecrisp A k :: G) N N' (flatinst C) kC ->
  VTmEq G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros VA VAA0 VCC VMM VNN. pose proof (VTy_unlock _ _ _ _ VA) as VA0.
  pose proof (VTyEq_unlock _ _ _ _ _ VAA0) as VAA.
  pose proof (f_tyeq_flat _ _ _ _ VAA0) as VFF.
  pose proof (VTyEq_VTy_r _ _ _ _ VAA0) as VA'.
  pose proof (VTyEq_VTy _ _ _ _ VCC) as VC.
  pose proof (f_ctxconv_ty _ _ _ _ _ _ (VTyEq_VTy_r _ _ _ _ VCC) VFF) as VC'.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ VMM) VFF) as VM'.
  pose proof (VTm_uncrisp _ _ _ _ _ _ (f_ctxconv_tm _ _ _ _ _ _ _
                (VTm_crisp _ _ _ _ _ _ (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ VNN) (flat_inst_eq _ _ _ _ _ _ VCC))) VAA))
    as VN'.
  pose proof (f_flet_red _ _ _ _ _ _ _ VA VC (VTmEq_refl_l _ _ _ _ _ VMM) (VTmEq_refl_l _ _ _ _ _ VNN)) as E1.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_flet_red _ _ _ _ _ _ _ VA' VC' VM' VN')
                (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_sym _ _ _ _ VCC) (f_eq_sym _ _ _ _ _ VMM))) as E2.
  pose proof (f_eq_conv _ _ _ _ _ _ VMM (VTyEq_flat_st _ _ _ VA0)) as VMMa.
  pose proof (f_eq_subst2 _ _ _ _ _ _ _ _ _ (VTmEq_crisp _ _ _ _ _ _ _ VNN) VMMa) as Em. rewrite inst1_flatinst in Em.
  pose proof (f_fint_st _ _ _ _ VA0 (VTmEq_refl_l _ _ _ _ _ VMMa)) as Ef.
  pose proof (f_eq_conv _ _ _ _ _ _ Em (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VC) Ef)) as Em'.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ Em' (f_eq_sym _ _ _ _ _ E2))).
Qed.

(** ** [○]: the endpoints of boxed paths *)

Lemma open_endpoints D k A PA PO a b : wf D -> haspred D -> LRl (rank k) D A k PA ->
  LRl (rank k) D (topen k A) k PO -> pTm PA a -> pTm PA b -> pTmEq PO (tbox a) (tbox b) -> pTmEq PA a b.
Proof.
  intros Hw Hp XA XO ha hb H. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  pose proof (LRl_escTm _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm _ _ _ _ _ _ XA hb) as Tb.
  pose proof (LRl_antired _ _ _ _ _ XA) as AR.
  destruct (LR_red_equiv _ _ _ _ _ _ XA (open_redTy _ _ _ Hp HiA)) as [PO' (XO' & _ & _ & _ & HT)].
  pose proof (proj2 (HT _ _) (pTmEq_irr _ _ _ _ _ _ _ _ XO XO' H)) as H'.
  destruct (AR _ _ (box_redTm _ _ _ _ Hp HiA Ta) ha) as [_ H1].
  destruct (AR _ _ (box_redTm _ _ _ _ Hp HiA Tb) hb) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA (LRl_tmsym _ _ _ _ _ _ _ XA H1) (LRl_tmtrans _ _ _ _ _ _ _ _ XA H' H2)).
Qed.

(** The endpoints of a path between [(box a)♭] and [(box b)♭]. *)
Lemma fint_box_endpoints D k A PA PO PFO a b : wf D -> haspred D -> LRl (rank k) D A k PA ->
  LRl (rank k) D (topen k A) k PO -> LRl (rank k) D (tflat k (topen k A)) k PFO ->
  (forall t u, pTmEq PO t u <-> pTmEq PFO t u) -> pTm PA a -> pTm PA b ->
  pTmEq PO (tbox a) (tbox a) -> pTmEq PO (tbox b) (tbox b) ->
  pTmEq PFO (tfint (tbox a)) (tfint (tbox b)) -> pTmEq PA a b.
Proof.
  intros Hw Hp XA XO XFO HT ha hb Hba Hbb H. apply (open_endpoints D k A PA PO a b Hw Hp XA XO ha hb).
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XO))) as HiO.
  pose proof (LRl_antired _ _ _ _ _ XFO) as AR.
  pose proof (proj1 (HT _ _) Hba) as Hba'. pose proof (proj1 (HT _ _) Hbb) as Hbb'.
  destruct (AR _ _ (fint_redTm _ _ _ _ Hp HiO (proj1 (elem_at _ _ _ _ _ _ _ XO Hba))) (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XFO Hba')))
    as [_ H1].
  destruct (AR _ _ (fint_redTm _ _ _ _ Hp HiO (proj1 (elem_at _ _ _ _ _ _ _ XO Hbb))) (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XFO Hbb')))
    as [_ H2].
  apply (proj2 (HT _ _)).
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XFO (LRl_tmsym _ _ _ _ _ _ _ XFO H1) (LRl_tmtrans _ _ _ _ _ _ _ _ XFO H H2)).
Qed.

(* degho-done *)
