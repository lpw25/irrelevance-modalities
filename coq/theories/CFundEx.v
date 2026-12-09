(** * Layer C, fundamental lemma: [∃].

    At a [¶]-world the type [∃(i:A).B] reduces to [B] at the error point
    of [A] (the type-level results are those of [CFundFall], at [∃]),
    [pack a t] reduces to [t], and [unpack s as [i]x in c] to [c] at the
    error point and [s]. The irrelevance premise of [unpack] relates the
    body at two points of [A]; it gives [∃]-β. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST CFundFall.

(** ** The type [∃] *)

Section Exists.
  Let Hs s kA k A B : subst s (texists kA k A B) = texists kA k (subst s A) (subst (ups s) B). Proof. reflexivity. Defined.
  Let Hr r kA k A B : ren r (texists kA k A B) = texists kA k (ren r A) (ren (upr r) B). Proof. reflexivity. Defined.

  Lemma f_tyeq_existsC G A A' B B' kA k : isty G A kA -> tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> VTyEqC G A A' kA -> VTyEqC (evar A kA :: G) B B' k ->
    VTyEqC G (texists kA k A B) (texists kA k A' B') (kpi kA k).
  Proof.
    exact (f_tyeq_binderC texists r_exists_st Hs Hr ty_existsform st_exists_ty cong_exists nfcC_exists G A A' B B' kA k).
  Qed.

  Lemma f_tyeq_st_existsC G A B a kA k : isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTyC G A kA -> VCstC G A B kA k -> VTmC G a A kA -> VTyEqC G (texists kA k A B) (inst1 B a) (kpi kA k).
  Proof.
    exact (f_tyeq_st_binderC texists r_exists_st Hs Hr ty_existsform st_exists_ty cong_exists nfcC_exists G A B a kA k).
  Qed.

  Lemma f_cong_existsC G A A' B B' kA k : tmeq G A A' (tsort kA) (usort kA) ->
    tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (cctx G A' kA) (wk B') (ren (upr S) B') k ->
    VTmEqC G A A' (tsort kA) (usort kA) -> VTmEqC (evar A kA :: G) B B' (tsort k) (usort k) ->
    VTmEqC G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof.
    exact (f_cong_binderC texists r_exists_st Hs Hr ty_existsform st_exists_ty cong_exists nfcC_exists G A A' B B' kA k).
  Qed.

  Lemma f_existsformC G A B kA k : typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    VTmC G A (tsort kA) (usort kA) -> VTmC (evar A kA :: G) B (tsort k) (usort k) ->
    VTmC G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k)).
  Proof.
    exact (f_binderformC texists r_exists_st Hs Hr ty_existsform st_exists_ty cong_exists nfcC_exists G A B kA k).
  Qed.

  (** Elements of [∃(i:A).B] are those of [B[a]], at every [¶]-world. *)
  Lemma VTmEqC_exists_in G t t' a A B kA k : isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
    (forall D s s', wf D -> haspred D -> VSubC D s s' G -> typ D (subst s a) (subst s A) kA) ->
    VTmEqC G t t' (inst1 B a) k -> VTmEqC G t t' (texists kA k A B) (kpi kA k).
  Proof. exact (VTmEqC_binder_in texists Hs ty_existsform st_exists_ty G t t' a A B kA k). Qed.

  Lemma VTmEqC_exists_err G s s' A B kA k : isty (evar A kA :: G) B k ->
    tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> VTyC G A kA ->
    VTmEqC G s s' (texists kA k A B) (kpi kA k) -> VTmEqC G s s' (inst1 B (errt kA A)) k.
  Proof.
    intros HB C VA Vs. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
    pose proof (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA)) as Ve.
    apply (VTmEqC_binder_out texists Hs st_exists_ty _ _ _ _ _ _ _ _ HB C); [| exact Vs].
    intros D s0 s0' Hw Hp V. split; [exact (VTmEqC_typ_l _ _ _ _ _ _ _ _ Ve Hw Hp V)|].
    rewrite !subst_inst1. refine (inst_tyeq_c _ _ _ _ _ _ _ _ Hp _ (VTmEqC_tmeq _ _ _ _ _ _ _ _ Ve Hw Hp V)).
    exact (proj2 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ HB
                    (VSubC_up _ _ _ _ _ _ HA Hw Hp V))).
  Qed.
End Exists.

(** ** [pack] *)

Lemma pack_redC D A B a t kA k : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> typ D a A kA -> typ D t (inst1 B a) k ->
  redTmC D (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB C Ta Tt. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_pack_st; reflexivity|].
  exact (st_pack_gen _ _ _ _ _ _ _ Hp HA HB C Ta Tt).
Qed.

Lemma f_cong_packC G A B a a' t t' kA k : isty (evar A kA :: G) B k ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tmeq G a a' A kA -> tmeq G t t' (inst1 B a) k ->
  VTmEqC G t t' (inst1 B a) k -> VTmEqC G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros HB C Ea Et Vt. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  assert (Hat : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            typ D (subst s a) (subst s A) kA /\ typ D (subst s a') (subst s A) kA).
  { intros D s s' Hw Hp V. exact (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ea (VSubC_refl_l _ _ _ _ V))). }
  assert (Htt : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            typ D (subst s t) (subst s (inst1 B a)) k /\ typ D (subst s t') (subst s (inst1 B a)) k).
  { intros D s s' Hw Hp V. exact (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Et (VSubC_refl_l _ _ _ _ V))). }
  apply (VTmEqC_red2 _ _ t _ t').
  - intros D s s' Hw Hp V. destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
    destruct (Htt D s s' Hw Hp V) as [Tt _]. rewrite subst_inst1 in Tt.
    exact (pack_redC _ _ _ _ _ _ _ Hp HAs HBs (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) (proj1 (Hat D s s' Hw Hp V)) Tt).
  - intros D s s' Hw Hp V. destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
    destruct (Hat D s s' Hw Hp V) as [Ta Ta']. destruct (Htt D s s' Hw Hp V) as [_ Tt']. rewrite subst_inst1 in Tt'.
    pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    exact (pack_redC _ _ _ _ _ _ _ Hp HAs HBs Cs Ta' (ty_conv _ _ _ _ _ Tt' (cst_inst_c _ _ _ _ _ _ _ Hp Cs Ta Ta'))).
  - apply (VTmEqC_exists_in _ _ _ a _ _ _ _ HB C); [| exact Vt].
    intros D s s' Hw Hp V. exact (proj1 (Hat D s s' Hw Hp V)).
Qed.

Lemma f_packC G A B a t kA k : isty (evar A kA :: G) B k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G t (inst1 B a) k -> VTmC G t (inst1 B a) k ->
  VTmC G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof. intros HB C Ta Tt Vt. exact (f_cong_packC _ _ _ _ _ _ _ _ _ HB C (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tt) Vt). Qed.

Lemma f_st_packC G A B a t kA k : tmeq G (tpack kA k a t) t (texists kA k A B) (kpi kA k) ->
  VTmC G t (texists kA k A B) (kpi kA k) -> VTmEqC G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros E Vt. apply (VTmEqC_red_l _ _ t); [| exact Vt].
  apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_pack_st; reflexivity | exact E].
Qed.

Lemma f_exists_irrC G A B a b t kA k : haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> typ G a A kA -> typ G b A kA -> typ G t (inst1 B a) k ->
  VTmC G t (inst1 B a) k -> VTmEqC G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB C Ta Tb Tt Vt.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB C Ta Tt) as E1.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB C Tb (ty_conv _ _ _ _ _ Tt (cst_inst_c _ _ _ _ _ _ _ Hp C Ta Tb))) as E2.
  apply (VTmEqC_red2 _ _ t _ t);
    [apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_pack_st; reflexivity | exact E1]
    |apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_pack_st; reflexivity | exact E2] |].
  apply (VTmEqC_exists_in _ _ _ a _ _ _ _ HB C); [| exact Vt].
  intros D s s' Hw Hp' V. exact (proj1 (subst_typ_c _ _ _ Hw Hp' _ _ _ _ Ta V)).
Qed.

(** ** Substitutions for [unpack] *)

Lemma subst_inst2' s c a t : subst s (inst2 c a t) = subst (scons (subst s t) (scons (subst s a) s)) c.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma subst_scons2_packI t a s kA k C : subst (scons t (scons a s)) (subst (packI kA k) C) = inst1 (subst (ups s) C) (tpack kA k a t).
Proof. rewrite <- subst_scons, subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma subst_scons3_uprS t b a s X : subst (scons t (scons b (scons a s))) (ren (upr S) X) = subst (scons t (scons a s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma subst_scons3_uprS2 t b a s X : subst (scons t (scons b (scons a s))) (ren (upr (upr S)) X) = subst (scons t (scons b s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma ren_uprS2_subst s t : ren (upr (upr S)) (subst (ups (ups s)) t) = subst (ups (ups (ups s))) (ren (upr (upr S)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

(** Two related arguments for the binders of [unpack]. *)
Lemma VSubC_ext2 G A B kA k a a' t t' D s s' : isty (evar A kA :: G) B k -> wf D -> haspred D -> VSubC D s s' G ->
  VTmEqC G a a' A kA -> VTmEqC G t t' (inst1 B a) k ->
  VSubC D (scons (subst s t) (scons (subst s a) s)) (scons (subst s' t') (scons (subst s' a') s')) (evar B k :: evar A kA :: G).
Proof.
  intros HB Hw Hp V Va Vt. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  destruct (Va D s s' Hw Hp V) as [PA (XA & EA & Ha)].
  destruct (Vt D s s' Hw Hp V) as [Q (X & _ & H)]. rewrite subst_inst1' in X.
  pose proof (proj2 (subst_isty_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ HB
                       (VSubC_up _ _ _ _ _ _ HA Hw Hp V))) as EB.
  pose proof (inst_tyeq_c _ _ _ _ _ _ _ _ Hp EB (LRC_pTmEq _ _ _ _ _ _ XA Ha)) as EBa.
  rewrite <- !subst_scons in EBa.
  exact (VSubC_ext _ _ _ _ _ _ _ _ _ (VSubC_ext _ _ _ _ _ _ _ _ _ V XA EA Ha) X (LRC_pEq_complete _ _ _ _ X _ EBa) H).
Qed.

Lemma f_eq_subst3C G A B kA k c c' T kC a a' t t' : isty (evar A kA :: G) B k ->
  VTmEqC (evar B k :: evar A kA :: G) c c' T kC -> VTmEqC G a a' A kA -> VTmEqC G t t' (inst1 B a) k ->
  VTmEqC G (inst2 c a t) (inst2 c' a' t') (inst2 T a t) kC.
Proof.
  intros HB Vc Va Vt. vstartC. rewrite !subst_inst2'.
  destruct (Vc D _ _ Hw Hp (VSubC_ext2 _ _ _ _ _ _ _ _ _ _ _ _ HB Hw Hp V Va Vt)) as [Q (Y & _ & HY)].
  destruct (Vc D _ _ Hw Hp (VSubC_ext2 _ _ _ _ _ _ _ _ _ _ _ _ HB Hw Hp V (VTmEqC_refl_l _ _ _ _ _ Va)
                              (VTmEqC_refl_l _ _ _ _ _ Vt))) as [Q' (Y' & EY' & _)].
  exists Q'. split; [exact Y'|]. split; [exact EY'|]. exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Y _ Y') HY).
Qed.

(** ** [unpack] *)

(** The context of the irrelevance premise of [unpack]. *)
Definition ictx (G : ctx) (A B : tm) (kA k : kind) : ctx :=
  erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G.

Lemma ictx_sub G A B kA k D s s' : isty (evar A kA :: G) B k -> wf D -> haspred D -> VSubC D s s' G ->
  wf (evar (wk (subst (ups s) B)) k :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D) /\
  VSubC (evar (wk (subst (ups s) B)) k :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
    (ups (ups (ups s))) (ups (ups (ups s'))) (ictx G A B kA k).
Proof.
  intros HB Hw Hp V. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  pose proof (VSubC_up _ _ _ _ _ _ HA Hw Hp V) as V1. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  pose proof (VSubC_up _ _ _ _ _ _ HA1 Hw1 Hp1 V1) as V2. pose proof (wf_extC _ _ _ _ _ _ HA1 Hw1 Hp1 V1) as Hw2.
  rewrite subst_wk in V2, Hw2.
  pose proof (hp_var (wk (subst s A)) kA _ Hp1) as Hp2.
  pose proof (isty_wk _ _ _ _ _ HB HA1) as HB1.
  pose proof (VSubC_up _ _ _ _ _ _ HB1 Hw2 Hp2 V2) as V3. pose proof (wf_extC _ _ _ _ _ _ HB1 Hw2 Hp2 V2) as Hw3.
  rewrite subst_wk in V3, Hw3.
  split; [exact Hw3 | split; [exact (VSubC_lock Msharp _ _ _ _ V3) | exact (hp_var _ _ _ Hp2)]].
Qed.

(** The irrelevance premise at a world. *)
Lemma irrEx_at G A B C c kA k kC D s s' : isty (evar A kA :: G) B k ->
  tmeq (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  wf D -> haspred D -> VSubC D s s' G ->
  tmeq (ictx D (subst s A) (subst (ups s) B) kA k) (ren (upr S) (subst (ups (ups s)) c))
    (ren (upr (upr S)) (subst (ups (ups s)) c)) (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros HB I Hw Hp V. destruct (ictx_sub _ _ _ _ _ _ _ _ HB Hw Hp V) as [Hw3 V3].
  pose proof (subst_tmeq_c _ _ _ Hw3 (hp_var _ _ _ (hp_var _ _ _ (hp_var _ _ _ Hp))) _ _ _ _ _ I (VSubC_refl_l _ _ _ _ V3)) as T.
  rewrite <- !ren_uprS_subst, <- ren_uprS2_subst, subst_packI in T. apply tmeq_phase_sharp, eq_wkr. exact T.
Qed.

(** The premises of [unpack] at a world. *)
Lemma unpack_at G A B C C' c c' kA k kC D s s' : isty (evar A kA :: G) B k ->
  tyeq (cctx G A kA) (wk B) (ren (upr S) B) k -> tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  tmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  tmeq (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  wf D -> haspred D -> VSubC D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (cctx D (subst s A) kA) (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k /\
  isty (evar (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k) :: D) (subst (ups s) C) kC /\
  typ (evar (subst (ups s) B) k :: evar (subst s A) kA :: D) (subst (ups (ups s)) c) (subst (packI kA k) (subst (ups s) C)) kC /\
  tmeq (ictx D (subst s A) (subst (ups s) B) kA k) (ren (upr S) (subst (ups (ups s)) c))
    (ren (upr (upr S)) (subst (ups (ups s)) c)) (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros HB Cst EC Ec Ic Hw Hp V. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
  pose proof (isty_exists_c _ _ _ _ _ HA HB Cst) as HX.
  pose proof (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HX Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ EC
                (VSubC_up _ _ _ _ _ _ HX Hw Hp V)) as ECs.
  pose proof (VSubC_up _ _ _ _ _ _ HA Hw Hp V) as V1. pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (hp_var (subst s A) kA _ Hp) as Hp1.
  pose proof (subst_tmeq_c _ _ _ (wf_extC _ _ _ _ _ _ HB Hw1 Hp1 V1) (hp_var _ _ _ Hp1) _ _ _ _ _ Ec
                (VSubC_up _ _ _ _ _ _ HB Hw1 Hp1 V1)) as Ecs.
  rewrite subst_packI in Ecs.
  split; [exact HAs|]. split; [exact HBs|]. split; [exact (cst_at _ _ _ _ _ _ _ _ HA Cst Hw Hp V)|].
  split; [exact (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp) ECs))|].
  split; [exact (proj1 (c_tmeq_typ _ _ _ _ _ (hp_var _ _ _ Hp1) Ecs))|].
  exact (irrEx_at _ _ _ _ _ _ _ _ _ _ _ HB Ic Hw Hp V).
Qed.

Lemma unpack_redC D A B C c s kA k kC : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ (evar B k :: evar A kA :: D) c (subst (packI kA k) C) kC ->
  tmeq (ictx D A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ D s (texists kA k A B) (kpi kA k) ->
  redTmC D (tunpack kA k kC A B C c s) (inst2 c (errt kA A) s) (inst1 C s) kC.
Proof.
  intros Hp HA HB Cst HC Tc Ic Ts. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_unpack_st; reflexivity|].
  exact (unpack_st _ _ _ _ _ _ _ _ _ Hp HA HB Cst HC Tc Ic Ts).
Qed.

(** [C[pack a t] ≡ C[t]] at a [¶]-world. *)
Lemma pack_inst_tyeq D A B C a t kA k kC : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (cctx D A kA) (wk B) (ren (upr S) B) k -> isty (evar (texists kA k A B) (kpi kA k) :: D) C kC ->
  typ D a A kA -> typ D t (inst1 B a) k -> tyeq D (inst1 C (tpack kA k a t)) (inst1 C t) kC.
Proof.
  intros Hp HA HB Cst HC Ta Tt. pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Cst Ta Tt) as E.
  destruct (c_tmeq_typ _ _ _ _ _ Hp E) as [T1 T2].
  exact (inst_cong _ _ _ _ _ _ _ (isty_exists_c _ _ _ _ _ HA HB Cst) HC T1 T2 E).
Qed.

Lemma f_cong_unpackC G A A' B B' C C' c c' s s' kA k kC :
  tmeq G (tunpack kA k kC A B C c s) (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC ->
  tyeq G A A' kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  tmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  tmeq (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTyEqC G A A' kA -> VTmEqC (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VTmEqC G s s' (texists kA k A B) (kpi kA k) ->
  VTmEqC G (tunpack kA k kC A B C c s) (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC.
Proof.
  intros E0 EA Cst EC Ec Ic VA Vc Vs.
  destruct (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Ec)) as [_ HB].
  pose proof (f_errtC _ _ _ _ VA EA) as Ve.
  pose proof (VTmEqC_exists_err _ _ _ _ _ _ _ HB Cst (VTyEqC_refl_l _ _ _ _ VA) Vs) as Vs0.
  assert (W : forall D s0 s0', wf D -> haspred D -> VSubC D s0 s0' G ->
            redTmC D (subst s0 (tunpack kA k kC A B C c s)) (subst s0 (inst2 c (errt kA A) s)) (subst s0 (inst1 C s)) kC /\
            tyeq D (subst s0 (inst1 C (tpack kA k (errt kA A) s))) (subst s0 (inst1 C s)) kC).
  { intros D s0 s0' Hw Hp V.
    destruct (unpack_at _ _ _ _ _ _ _ _ _ _ _ _ _ HB Cst EC Ec Ic Hw Hp V) as (HAs & HBs & Cs & HCs & Tc & Ics).
    pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vs Hw Hp V) as Ts.
    pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vs0 Hw Hp V) as TsB. rewrite subst_inst1 in TsB.
    rewrite subst_inst2, !subst_inst1. cbn [subst]. split.
    - exact (unpack_redC _ _ _ _ _ _ _ _ _ Hp HAs HBs Cs HCs Tc Ics Ts).
    - exact (pack_inst_tyeq _ _ _ _ _ _ _ _ _ Hp HAs HBs Cs HCs (errt_typ_c _ _ _ Hp HAs) TsB). }
  apply (VTmEqC_red2 _ _ (inst2 c (errt kA A) s) _ (inst2 c' (errt kA A') s')).
  - intros D s0 s0' Hw Hp V. exact (proj1 (W D s0 s0' Hw Hp V)).
  - intros D s0 s0' Hw Hp V. destruct (W D s0 s0' Hw Hp V) as [(_ & _ & _ & R) EP].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E0 (VSubC_refl_l _ _ _ _ V)) as E0s.
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ec
                  (VSubC_ext2 _ _ _ _ _ _ _ _ _ _ _ _ HB Hw Hp (VSubC_refl_l _ _ _ _ V) Ve Vs0)) as Ecs.
    rewrite <- !subst_inst2', inst2_packI in Ecs.
    apply (redTmC_of_eq _ _ _ _ _ Hp); [rewrite subst_inst2; cbn [subst]; apply reds_one, r_unpack_st; reflexivity|].
    exact (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ E0s) (Typing.eq_trans _ _ _ _ _ _ R (eq_conv _ _ _ _ _ _ Ecs EP))).
  - pose proof (f_eq_subst3C _ _ _ _ _ _ _ _ _ _ _ _ _ HB Vc Ve Vs0) as Vm. rewrite inst2_packI in Vm.
    apply (VTmEqC_conv_at _ _ _ _ _ _ Vm). intros D s0 s0' Hw Hp V _ _.
    split; [exact (tyeq_sym _ _ _ _ (proj2 (W D s0 s0' Hw Hp V))) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.

Lemma f_unpackC G A B C c s kA k kC : typ G (tunpack kA k kC A B C c s) (inst1 C s) kC ->
  isty G A kA -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC -> typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  tmeq (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTyC G A kA -> VTmC (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmC G s (texists kA k A B) (kpi kA k) -> VTmC G (tunpack kA k kC A B C c s) (inst1 C s) kC.
Proof.
  intros T HA Cst HC Tc Ic VA Vc Vs.
  exact (f_cong_unpackC _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ T) (tyeq_refl _ _ _ HA) Cst (tyeq_refl _ _ _ HC)
           (eq_refl' _ _ _ _ Tc) Ic VA Vc Vs).
Qed.

(** The irrelevance premise relates the body at two points of [A]. *)
Lemma VIrrExC_inst G A B C c kA k kC a b t : isty (evar A kA :: G) B k ->
  VTmEqC (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G a A kA -> VTmC G b A kA -> VTmC G t (inst1 B a) k ->
  VTmEqC G (inst2 c a t) (inst2 c b t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros HB VI Va Vb Vt. vstartC.
  destruct (Va D s s' Hw Hp V) as [PA (XA & EA & Ha)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ Vb Hw Hp V XA) as Hb.
  destruct (Vt D s s' Hw Hp V) as [Q (X & E & H)]. rewrite subst_inst1' in X, E.
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V XA EA Ha) as V1.
  assert (XA' : LRC D (subst (scons (subst s a) s) (wk A)) kA PA) by (rewrite subst_wk1; exact XA).
  assert (EA' : pEq PA (subst (scons (subst s' a) s') (wk A))) by (rewrite subst_wk1; exact EA).
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V1 XA' EA' Hb) as V2.
  assert (X' : LRC D (subst (scons (subst s b) (scons (subst s a) s)) (wk B)) k Q) by (rewrite subst_wk1; exact X).
  assert (E' : pEq Q (subst (scons (subst s' b) (scons (subst s' a) s')) (wk B))) by (rewrite subst_wk1; exact E).
  pose proof (VSubC_ext _ _ _ _ _ _ _ _ _ V2 X' E' H) as V3.
  destruct (VI D _ _ Hw Hp (conj (VSubC_lock Msharp _ _ _ _ V3) Hp)) as [P (Y & EY & HY)].
  rewrite subst_scons3_uprS in Y, EY. rewrite subst_scons3_uprS, subst_scons3_uprS2 in HY.
  rewrite subst_scons2_packI in Y, EY.
  exists P. rewrite !subst_inst1, !subst_inst2'. cbn [subst].
  split; [exact Y|]. split; [exact EY | exact HY].
Qed.

Lemma f_exists_betaC G A B C c a t kA k kC :
  tmeq G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC ->
  isty (evar A kA :: G) B k -> tyeq (cctx G A kA) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC -> typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  tmeq (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ G a A kA -> typ G t (inst1 B a) k ->
  VTyC G A kA -> VTmC (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  VTmEqC (ictx G A B kA k) (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  VTmC G a A kA -> VTmC G t (inst1 B a) k ->
  VTmEqC G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros E0 HB Cst HC Tc Ic Ta Tt VA Vc VI Va Vt. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  pose proof (VTmEqC_refl_l _ _ _ _ _ (f_errtC _ _ _ _ VA (tyeq_refl _ _ _ HA))) as Ve.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Cst Ta Tt) as Tp.
  (* [pack a t] and [t] are related elements of [B] at the error point *)
  assert (Vpt : VTmEqC G (tpack kA k a t) t (inst1 B (errt kA A)) k).
  { apply (VTmEqC_exists_err _ _ _ _ _ _ _ HB Cst VA). apply (VTmEqC_red_l _ _ t).
    - intros D s s' Hw Hp V. destruct (fam_isty_at _ _ _ _ _ _ _ _ HB Hw Hp V) as [HAs HBs].
      pose proof (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Tt V)) as Tts. rewrite subst_inst1 in Tts.
      exact (pack_redC _ _ _ _ _ _ _ Hp HAs HBs (cst_at _ _ _ _ _ _ _ _ HA Cst Hw Hp V)
               (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta V)) Tts).
    - apply (VTmEqC_exists_in _ _ _ a _ _ _ _ HB Cst); [| exact Vt].
      intros D s s' Hw Hp V. exact (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta V)). }
  apply (VTmEqC_red_l _ _ (inst2 c (errt kA A) (tpack kA k a t))).
  - intros D s s' Hw Hp V.
    destruct (unpack_at _ _ _ _ _ _ _ _ _ _ _ _ _ HB Cst (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tc) Ic Hw Hp V)
      as (HAs & HBs & Cs & HCs & Tcs & Ics).
    pose proof (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Tp V)) as Tps.
    rewrite subst_inst2, subst_inst1. cbn [subst] in Tps |- *.
    exact (unpack_redC _ _ _ _ _ _ _ _ _ Hp HAs HBs Cs HCs Tcs Ics Tps).
  - pose proof (f_eq_subst3C _ _ _ _ _ _ _ _ _ _ _ _ _ HB Vc Ve Vpt) as V1. rewrite inst2_packI in V1.
    pose proof (VIrrExC_inst _ _ _ _ _ _ _ _ _ _ _ HB VI Va (VTmEqC_refl_l _ _ _ _ _ Ve) Vt) as V2.
    apply (VTmEqC_trans _ _ (inst2 c (errt kA A) t)); [| exact (VTmEqC_sym _ _ _ _ _ V2)].
    apply (VTmEqC_conv_at _ _ _ _ _ _ V1). intros D s s' Hw Hp V _ _.
    split; [| exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
    destruct (unpack_at _ _ _ _ _ _ _ _ _ _ _ _ _ HB Cst (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tc) Ic Hw Hp V)
      as (HAs & HBs & Cs & HCs & _ & _).
    pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Vpt Hw Hp V) as Tps. rewrite subst_inst1 in Tps.
    rewrite !subst_inst1. cbn [subst].
    exact (tyeq_sym _ _ _ _ (pack_inst_tyeq _ _ _ _ _ _ _ _ _ Hp HAs HBs Cs HCs (errt_typ_c _ _ _ Hp HAs) Tps)).
Qed.
