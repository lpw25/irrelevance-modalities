(** * Fundamental lemma, layer S: [H], structural path induction.

    At a world that proves [¶], [♭○A] and [♭A] are both [A] (shape
    transparency), and [(box a)♭] is [a]. So the path of [H] lives in an
    identity type equal to [Id(A, a, b)], and [H] is reducible exactly as
    based path induction is: on a [refl] it computes to its base case, and
    on a neutral path it is neutral. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund5
  NFund6 NFund7 NFund4 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe ShapeTransparency NFundST NFundId.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** The path entry of an [H] motive *)

Definition HidE (k : kind) (A a : tm) : tm :=
  tid k (tflat k (topen k (wk A))) (tfint (tbox (wk a))) (tfint (tbox (tvar 0))).

Lemma Hctx_HidE G A k a : Hctx G A k a = evar (HidE k A a) (kT (lvl k)) :: ecrisp A k :: G.
Proof. reflexivity. Qed.

Lemma subst_HidE_scons b s k A a : subst (scons b s) (HidE k A a) = Hid k (subst s A) (subst s a) b.
Proof. unfold HidE, Hid. cbn [subst]. rewrite !subst_wk1, !shift_scons. reflexivity. Qed.

Lemma subst_HidE_ups s k A a : subst (ups s) (HidE k A a) = HidE k (subst s A) (subst s a).
Proof. unfold HidE. cbn [subst]. rewrite !subst_wk. reflexivity. Qed.

(** ** Substitution identities *)

Lemma idh_inst2 s C b e : subst s (inst2 C b e) = subst (scons (subst s e) (scons (subst s b) s)) C.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma idh_inst2g s C b e : inst2 (subst (ups_n 2 s) C) b e = subst (scons e (scons b s)) C.
Proof.
  unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; try reflexivity.
  cbn [ups_n ups]. unfold wk. rewrite !subst_ren. apply subst_var_id. intros; reflexivity.
Qed.

Lemma idh_reds_H k kC A C d a b e e' : reds phc e e' ->
  reds phc (tH k kC A C d a b e) (tH k kC A C d a b e').
Proof. induction 1; [constructor | econstructor; [apply r_H; eassumption | assumption]]. Qed.

Lemma idh_ne_H k kC A C d a b w : neutral phc w -> neutral phc (tH k kC A C d a b w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn [whnf]. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

(** ** Crisp weakening *)

Lemma f_isty_cwk G A k B k' : VTy G A k -> VTy (ecrisp B k' :: G) (wk A) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_ty_cwk G t A k B k' : VTm G t A k -> VTm (ecrisp B k' :: G) (wk t) (wk A) k.
Proof. intros VA. vstart. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.

(** ** The path type is [Id(A, a, b)] at [¶]-worlds *)

Lemma idh_box_st G X z k : VTy G X k -> VTm G z X k -> VTmEq G (tfint (tbox z)) z (tflat k (topen k X)) k.
Proof.
  intros VX Vz.
  pose proof (VTyEq_open_st _ _ _ VX) as EO. pose proof (VTyEq_VTy _ _ _ _ EO) as VO.
  pose proof (VTyEq_flat_st _ _ _ VO) as EF.
  pose proof (f_box_st _ _ _ k Vz) as Bz. pose proof (VTmEq_refl_l _ _ _ _ _ Bz) as Vbz.
  pose proof (f_fint_st _ _ _ _ VO Vbz) as Fz.
  exact (f_eq_trans _ _ _ _ _ _ Fz (f_eq_conv _ _ _ _ _ _ Bz (f_tyeq_sym _ _ _ _ EF))).
Qed.

Lemma idh_hid_eq G X x y k : VTy G X k -> VTm G x X k -> VTm G y X k ->
  VTyEq G (tid k (tflat k (topen k X)) (tfint (tbox x)) (tfint (tbox y))) (tid k X x y) (kT (lvl k)).
Proof.
  intros VX Vx Vy.
  pose proof (VTyEq_open_st _ _ _ VX) as EO. pose proof (VTyEq_VTy _ _ _ _ EO) as VO.
  pose proof (VTyEq_flat_st _ _ _ VO) as EF.
  exact (f_tyeq_id _ _ _ _ _ _ _ _ (f_tyeq_trans _ _ _ _ _ EF EO) (idh_box_st _ _ _ _ VX Vx) (idh_box_st _ _ _ _ VX Vy)).
Qed.

Lemma VHid G A a b k : VTy G A k -> VTm G a A k -> VTm G b A k -> VTyEq G (Hid k A a b) (tid k A a b) (kT (lvl k)).
Proof. exact (idh_hid_eq G A a b k). Qed.

Lemma idh_entry_eq G A a k : VTy G A k -> VTm G a A k ->
  VTyEq (ecrisp A k :: G) (HidE k A a) (tid k (wk A) (wk a) (tvar 0)) (kT (lvl k)).
Proof.
  intros VA Va. apply idh_hid_eq; [exact (f_isty_cwk _ _ _ A k VA) | exact (f_ty_cwk _ _ _ _ A k Va) |].
  apply f_var. constructor.
Qed.

(** ** Substitutions into the motive context of [H] *)

Lemma idh_sub2 G A k a D s1 s2 b1 b2 e1 e2 : VTy G A k -> VTm G a A k -> wf D -> haspred D -> VSubEq D s1 s2 G ->
  (forall P, LRl (rank k) D (subst s1 A) k P -> pTmEq P b1 b2) ->
  (forall Q, LRl (rank (kT (lvl k))) D (tid k (subst s1 A) (subst s1 a) b1) (kT (lvl k)) Q -> pTmEq Q e1 e2) ->
  VSubEq D (scons e1 (scons b1 s1)) (scons e2 (scons b2 s2)) (Hctx G A k a).
Proof.
  intros VA Va Hw Hp V Hb He.
  destruct (VA D s1 s2 Hw Hp V) as [P1 (X1 & E1)].
  destruct (VA D s2 s2 Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P2 (X2 & _)].
  pose proof (Hb P1 X1) as Hb1.
  assert (V1 : VSubEq D (scons b1 s1) (scons b2 s2) (ecrisp A k :: G))
    by exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X1 X2 E1 Hb1).
  pose proof (idh_entry_eq _ _ _ _ VA Va) as VE.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 Hb1) as [hb1 _].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l _ _ _ _ V) (le_n _) X1) as Ha1.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 Ha1) as [ha1 _].
  destruct (idj_id_LR _ _ _ _ _ _ X1 ha1 hb1) as [Q1 (_ & Y1 & _)].
  pose proof (He _ Y1) as He1.
  assert (Y1' : LRl (rank (kT (lvl k))) D (subst (scons b1 s1) (tid k (wk A) (wk a) (tvar 0))) (kT (lvl k))
                  (idPack D (tid k (subst s1 A) (subst s1 a) b1) (kT (lvl k)) Q1 k (subst s1 A) (subst s1 a) b1))
    by (cbn [subst scons]; rewrite !subst_wk1, !shift_scons; exact Y1).
  destruct (VTyEq_conv _ _ _ _ _ _ _ (f_tyeq_sym _ _ _ _ VE) Hw Hp V1 _ Y1') as [Q1h (Z1 & PQ & EQ)].
  destruct (VTyEq_VTy _ _ _ _ VE D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V1)) as [Q2h (Z2 & _)].
  cbn [VSubEq]. split; [exact V1|].
  exists Q1h, Q2h. splits; [exact Z1 | exact Z2 | exact EQ |].
  exact (PE_tmeq1 _ _ _ _ PQ He1).
Qed.

(** ** Typing at [¶]-worlds *)

Section Phase.
  Context (D : ctx) (Hw : wf D) (Hp : haspred D).
  Let W := wren_flat_in_phase D Hw Hp.
  Lemma fl_isty A k : isty D A k -> isty (elock Mflat :: D) A k.
  Proof. intros H. exact (isty_wren_id _ _ _ _ H W). Qed.
  Lemma fl_typ t A k : typ D t A k -> typ (elock Mflat :: D) t A k.
  Proof. intros H. exact (typ_wren_id _ _ _ _ _ H W). Qed.
  Lemma fl_tyeq A B k : tyeq D A B k -> tyeq (elock Mflat :: D) A B k.
  Proof. intros H. exact (tyeq_wren_id _ _ _ _ _ H W). Qed.
  Lemma fl_tmeq a b A k : tmeq D a b A k -> tmeq (elock Mflat :: D) a b A k.
  Proof. intros H. exact (tmeq_wren_id _ _ _ _ _ _ H W). Qed.

  (** [♭○X ≅ X] and [(box x)♭ ≡ x] *)
  Lemma st_flat_open X k : isty D X k -> tyeq D (tflat k (topen k X)) X k.
  Proof.
    intros HX. pose proof (idj_open_ty _ _ _ Hp HX) as HO.
    eapply tyeq_trans; [apply tyeq_st_flat; [exact Hp | apply isty_code, fl_isty, HO | apply isty_code, HO] |].
    apply tyeq_st_open; [exact Hp | apply isty_code, HX].
  Qed.

  Lemma hid_ty X x y k : isty D X k -> typ D x X k -> typ D y X k ->
    typ D (tid k (tflat k (topen k X)) (tfint (tbox x)) (tfint (tbox y))) (tsort (kT (lvl k))) (usort (kT (lvl k))).
  Proof.
    intros HX Tx Ty. pose proof (idj_open_ty _ _ _ Hp HX) as HO.
    pose proof (flat_isty _ _ _ Hp (fl_isty _ _ HO)) as HFO.
    apply ty_idform; [apply isty_code, HFO | |];
      apply ty_fint; [apply fl_isty, HO | apply fl_typ, idj_box_ty; assumption | apply fl_isty, HO | apply fl_typ, idj_box_ty; assumption].
  Qed.

  Lemma fint_box_ty X x k : isty D X k -> typ D x X k -> typ D (tfint (tbox x)) (tflat k (topen k X)) k.
  Proof.
    intros HX Tx. pose proof (idj_open_ty _ _ _ Hp HX) as HO.
    apply ty_fint; [apply fl_isty, HO | apply fl_typ, idj_box_ty, Tx].
  Qed.

  Lemma fint_box_eq X x x' k : isty D X k -> tmeq D x x' X k ->
    tmeq D (tfint (tbox x)) (tfint (tbox x')) (tflat k (topen k X)) k.
  Proof.
    intros HX E. pose proof (idj_open_ty _ _ _ Hp HX) as HO.
    apply cong_fint; [apply fl_isty, HO | apply fl_tmeq, cong_box, eq_wkr, E].
  Qed.

  Lemma hid_tyeq X X' x x' y y' k : isty D X k -> isty D X' k -> tyeq D X X' k ->
    typ D x X k -> typ D x' X k -> typ D y X k -> typ D y' X k -> tmeq D x x' X k -> tmeq D y y' X k ->
    tyeq D (tid k (tflat k (topen k X)) (tfint (tbox x)) (tfint (tbox y)))
           (tid k (tflat k (topen k X')) (tfint (tbox x')) (tfint (tbox y'))) (kT (lvl k)).
  Proof.
    intros HX HX' E Tx Tx' Ty Ty' Ex Ey.
    apply tyeq_id.
    - eapply tyeq_trans; [exact (st_flat_open _ _ HX)|]. eapply tyeq_trans; [exact E|].
      apply tyeq_sym, st_flat_open, HX'.
    - exact (fint_box_eq _ _ _ _ HX Ex).
    - exact (fint_box_eq _ _ _ _ HX Ey).
    - apply decode, hid_ty; assumption.
    - apply decode, hid_ty; [exact HX' | exact (ty_conv _ _ _ _ _ Tx' E) | exact (ty_conv _ _ _ _ _ Ty' E)].
  Qed.
End Phase.

(** ** Extending a valid substitution under the motive context of [H] *)

Lemma idh_up2 G A k a D s s' F f : VTy G A k -> VTm G a A k -> wf D -> haspred D -> VSubEq D s s' G ->
  isty D F k -> tyeq D (subst s A) F k -> typ D f F k -> tmeq D (subst s a) f F k ->
  wf (Hctx D F k f) /\ haspred (Hctx D F k f) /\ VSubEq (Hctx D F k f) (ups_n 2 s) (ups_n 2 s') (Hctx G A k a).
Proof.
  intros VA Va Hw Hp V HF HAF Tf Eaf.
  (* the crisp endpoint *)
  assert (Hw1 : wf (ecrisp F k :: D)) by (apply wf_crisp; [exact Hw | exact (fl_isty _ Hw Hp _ _ HF)]).
  assert (w : wren (ecrisp F k :: D) S D) by (apply wren_wkc; exact Hw1).
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as V1'.
  pose proof (wren_haspred _ _ _ w Hp) as Hp1.
  destruct (VA _ _ _ Hw1 Hp1 V1') as [P (X & E)].
  destruct (VA _ _ _ Hw1 Hp1 (VSubEq_refl_r _ _ _ _ V1')) as [P' (X' & _)].
  pose proof (ren_isty _ _ _ _ _ HF w) as HF1.
  assert (Ht : typ (ecrisp F k :: D) (tvar 0) (subst (fun n => ren S (s n)) A) k).
  { rewrite <- ren_subst. apply ty_conv with (A := wk F).
    - apply ty_var; [exact Hw1 | constructor].
    - exact (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ HAF) w). }
  destruct (LRl_reflect _ _ _ _ _ X) as [_ R].
  assert (H0 : pTmEq P (tvar 0) (tvar 0)) by (apply R; try assumption; try apply ne_var; apply eq_refl'; exact Ht).
  assert (V1 : VSubEq (ecrisp F k :: D) (ups s) (ups s') (ecrisp A k :: G))
    by exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1' X X' E H0).
  (* the path *)
  pose proof (idh_entry_eq _ _ _ _ VA Va) as VE. pose proof (VTyEq_VTy _ _ _ _ VE) as VHE.
  pose proof (ren_typ _ _ _ _ _ _ Tf w) as Tf1.
  assert (T01 : typ (ecrisp F k :: D) (tvar 0) (wk F) k) by (apply ty_var; [exact Hw1 | constructor]).
  pose proof (hid_ty _ Hw1 Hp1 _ _ _ _ HF1 Tf1 T01) as THE.
  pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp (VSubEq_refl_l _ _ _ _ V)) as Ta.
  pose proof (ren_typ _ _ _ _ _ _ Ta w) as Ta1. pose proof (ren_isty _ _ _ _ _ (Vesc_ty _ _ _ _ _ _ VA Hw Hp (VSubEq_refl_l _ _ _ _ V)) w) as HA1.
  pose proof (ren_tyeq _ _ _ _ _ _ HAF w) as HAF1.
  pose proof (ren_tmeq _ _ _ _ _ _ _ Eaf w) as Eaf1.
  assert (EE : tyeq (ecrisp F k :: D) (subst (ups s) (HidE k A a)) (HidE k F f) (kT (lvl k))).
  { rewrite subst_HidE_ups. unfold HidE.
    pose proof (ty_conv _ _ _ _ _ T01 (tyeq_sym _ _ _ _ HAF1)) as T0A.
    pose proof (ty_conv _ _ _ _ _ Tf1 (tyeq_sym _ _ _ _ HAF1)) as TfA.
    apply (hid_tyeq _ Hw1 Hp1); [exact HA1 | exact HF1 | exact HAF1 | exact Ta1 | exact TfA | exact T0A | exact T0A
      | exact (eq_conv _ _ _ _ _ _ Eaf1 (tyeq_sym _ _ _ _ HAF1)) | apply eq_refl'; exact T0A]. }
  pose proof (VSubEq_up _ _ _ _ _ _ _ VHE Hw1 Hp1 V1 (decode _ _ _ THE) EE) as V2.
  destruct (ext_ok _ _ _ Hw1 Hp1 (decode _ _ _ THE)) as [Hw2 Hp2].
  splits; [exact Hw2 | exact Hp2 | exact V2].
Qed.

(** ** [(box x)♭] reduces to [x] at [¶]-worlds *)

Lemma fbx_red D F x k : haspred D -> isty D F k -> typ D x F k -> redTm D (tfint (tbox x)) x F k.
Proof.
  intros Hp HF Tx. pose proof (isty_wf _ _ _ HF) as Hw.
  pose proof (idj_open_ty _ _ _ Hp HF) as HO.
  pose proof (st_flat_open _ Hw Hp _ _ HF) as EFO.
  pose proof (st_open_ty _ _ _ Hp HF) as EO.
  pose proof (idj_box_ty _ _ _ _ Tx) as Tb.
  apply (redTm_trans _ _ (tbox x) _ _ _).
  - apply red1; [apply r_fint_st; reflexivity | exact (ty_conv _ _ _ _ _ (fint_box_ty _ Hw Hp _ _ _ HF Tx) EFO) |
      exact (ty_conv _ _ _ _ _ Tb EO) |].
    eapply eq_conv; [apply (st_fint_gen D (topen k F) (tbox x) k Hp); [apply (fl_isty _ Hw Hp), HO | apply (fl_typ _ Hw Hp), Tb] | exact EFO].
  - exact (box_redTm _ _ _ _ Hp HF Tx).
Qed.

Lemma fbx_rel l D F k PF x y : LRl l D F k PF -> pTmEq PF x y -> pTmEq PF (tfint (tbox x)) y.
Proof.
  intros XF H. destruct (LRl_wf _ _ _ _ _ XF) as (Hw & Hp & HF).
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XF H) as [hx _].
  destruct (LRl_antired _ _ _ _ _ XF _ _ (fbx_red _ _ _ _ Hp HF (LRl_escTm _ _ _ _ _ _ XF hx)) hx) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ XF H1 H).
Qed.

Lemma hid_plain D X x y k : wf D -> haspred D -> isty D X k -> typ D x X k -> typ D y X k ->
  tyeq D (Hid k X x y) (tid k X x y) (kT (lvl k)).
Proof.
  intros Hw Hp HX Tx Ty. unfold Hid.
  pose proof (st_flat_open _ Hw Hp _ _ HX) as EFO.
  assert (Ez : forall z, typ D z X k -> tmeq D (tfint (tbox z)) z (tflat k (topen k X)) k).
  { intros z Tz. destruct (fbx_red _ _ _ _ Hp HX Tz) as (_ & _ & _ & E). exact (eq_conv _ _ _ _ _ _ E (tyeq_sym _ _ _ _ EFO)). }
  apply tyeq_id; [exact EFO | exact (Ez _ Tx) | exact (Ez _ Ty) | apply decode, hid_ty; assumption |
    apply decode, ty_idform; [apply isty_code, HX | exact Tx | exact Ty]].
Qed.

(** A refl of [(box x)♭] relates to a refl of [(box y)♭], in [Id(F, x, x)]. *)
Lemma idh_refl_sem D k F x y PF : LRl (rank k) D F k PF -> pTmEq PF x y ->
  forall Q, LRl (rank (kT (lvl k))) D (tid k F x x) (kT (lvl k)) Q ->
    pTmEq Q (trefl k (tfint (tbox x))) (trefl k (tfint (tbox y))).
Proof.
  intros X Hxy Q Y. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  destruct (elem_at _ _ _ _ _ _ _ X Hxy) as (tx & ty & txy & hx & hy).
  destruct (idj_id_LR _ _ _ _ _ _ X hx hx) as [Q0 (Z0 & Y0 & E0)].
  apply (pTmEq_irr _ _ _ _ _ _ _ _ Y0 Y).
  pose proof (isty_code _ _ _ Hi) as TF.
  pose proof (fbx_rel _ _ _ _ _ _ _ X (LRl_tmrefl _ _ _ _ _ _ X hx)) as Hbx.
  pose proof (fbx_rel _ _ _ _ _ _ _ X (LRl_tmsym _ _ _ _ _ _ _ X Hxy)) as Hby.
  destruct (elem_at _ _ _ _ _ _ _ X Hbx) as (tbx & _ & tbxx & hbx & _).
  destruct (elem_at _ _ _ _ _ _ _ X Hby) as (tby & _ & tbyx & hby & _).
  assert (T1 : typ D (trefl k (tfint (tbox x))) (tid k F x x) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ Hi tbx)|].
    apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TF | exact tbxx | exact tbxx]. }
  assert (T2 : typ D (trefl k (tfint (tbox y))) (tid k F x x) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ Hi tby)|].
    apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TF | exact tbyx | exact tbyx]. }
  assert (Ebxy : tmeq D (tfint (tbox x)) (tfint (tbox y)) F k)
    by (eapply Typing.eq_trans; [exact tbxx | apply Typing.eq_sym; exact tbyx]).
  cbn [pTmEq idPack]. splits; [exact T1 | exact T2 |
    exact (eq_conv _ _ _ _ _ _ (cong_refl _ _ _ _ _ Hi Ebxy)
             (tyeq_decode _ _ _ _ (cong_id _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ TF) tbxx tbxx))) |].
  intros _. exists (trefl k (tfint (tbox x))), (trefl k (tfint (tbox y))).
  splits; [apply redTm_refl; exact T1 | apply redTm_refl; exact T2 |].
  left. exists (tfint (tbox x)), (tfint (tbox y)). splits; try reflexivity; apply (PE_tmeq1 _ _ _ _ E0).
  - exact (LRl_tmtrans _ _ _ _ _ _ _ _ X Hbx (LRl_tmsym _ _ _ _ _ _ _ X Hby)).
  - exact (LRl_tmsym _ _ _ _ _ _ _ X Hbx).
  - exact (LRl_tmsym _ _ _ _ _ _ _ X Hbx).
  - exact (LRl_tmsym _ _ _ _ _ _ _ X Hby).
  - exact (LRl_tmsym _ _ _ _ _ _ _ X Hby).
Qed.

(** ** [H] *)

Lemma f_cong_H G A A' C C' d d' a a' b b' e e' k kC :
  VTyEq (elock Mflat :: G) A A' k -> VTyEq (Hctx G A k a) C C' kC ->
  VTmEq G d d' (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTmEq (elock Mflat :: G) a a' A k -> VTmEq (elock Mflat :: G) b b' A k -> VTmEq G e e' (Hid k A a b) (kT (lvl k)) ->
  VTmEq G (tH k kC A C d a b e) (tH k kC A' C' d' a' b' e') (inst2 C b e) kC.
Proof.
  intros VAe0 VCe Vd Va1 Vb1 Ve0.
  pose proof (VTyEq_unlock _ _ _ _ _ VAe0) as VAe.
  pose proof (VTmEq_unlock _ _ _ _ _ _ Va1) as Va.
  pose proof (VTmEq_unlock _ _ _ _ _ _ Vb1) as Vb.
  pose proof (VTyEq_VTy _ _ _ _ VAe) as VA.
  pose proof (VTyEq_VTy _ _ _ _ VCe) as VC.
  pose proof (VTyEq_VTy_r _ _ _ _ VCe) as VC'.
  pose proof (VTmEq_refl_l _ _ _ _ _ Va) as Va0.
  pose proof (VTmEq_refl_l _ _ _ _ _ Vb) as Vb0.
  pose proof (f_eq_conv _ _ _ _ _ _ Ve0 (VHid _ _ _ _ _ VA Va0 Vb0)) as Ve.
  pose proof (VTmEq_refl_l _ _ _ _ _ Ve) as Ve00.
  vstart. rewrite !idh_inst2.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  (* the domain *)
  destruct (VTyEq_at _ _ _ _ _ _ _ VAe Hw Hp V) as [PA (XA & _ & EA & HiA & HiA' & HAA')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VAe Hw Hp Vr) as [PAr (XAr & _ & _ & _ & _ & HAs')].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) XA) as Hbb.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (Ta & Ta' & Taa' & ha & ha').
  destruct (elem_at _ _ _ _ _ _ _ XA Hbb) as (Tb & Tb' & Tbb' & hb & hb').
  destruct (idj_id_LR _ _ _ _ _ _ XA ha hb) as [QA (ZA & Yid & EQA)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) Yid) as Hee.
  destruct (elem_at _ _ _ _ _ _ _ Yid Hee) as (Te & Te' & Tee' & he & he').
  assert (Sb : forall P, LRl (rank k) D (subst s A) k P -> pTmEq P (subst s b) (subst s b))
    by (intros P X; exact (pTmEq_irr _ _ _ _ _ _ _ _ XA X (LRl_tmrefl _ _ _ _ _ _ XA hb))).
  pose proof (ty_conv _ _ _ _ _ Ta' HAA') as Ta2. pose proof (ty_conv _ _ _ _ _ Tb' HAA') as Tb2.
  (* identity types, in both forms *)
  pose proof (hid_plain _ _ _ _ _ Hw Hp HiA Ta Tb) as EH.
  pose proof (hid_plain _ _ _ _ _ Hw Hp HiA' Ta2 Tb2) as EH'.
  assert (EId : tyeq D (tid k (subst s A) (subst s a) (subst s b)) (tid k (subst s' A') (subst s' a') (subst s' b'))
                  (kT (lvl k))).
  { apply tyeq_id; [exact HAA' | exact Taa' | exact Tbb' | apply decode, ty_idform; [exact (isty_code _ _ _ HiA) | exact Ta | exact Tb] |].
    apply decode, ty_idform; [exact (isty_code _ _ _ HiA') | exact Ta2 | exact Tb2]. }
  assert (EIdH : tyeq D (Hid k (subst s A) (subst s a) (subst s b)) (Hid k (subst s' A') (subst s' a') (subst s' b'))
                   (kT (lvl k)))
    by (eapply tyeq_trans; [exact EH | eapply tyeq_trans; [exact EId | exact (tyeq_sym _ _ _ _ EH')]]).
  pose proof (fun w (Tw : typ D w (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k))) =>
                ty_conv _ _ _ _ _ Tw (tyeq_sym _ _ _ _ EH)) as toH.
  pose proof (fun w w' (Tw : tmeq D w w' (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k))) =>
                eq_conv _ _ _ _ _ _ Tw (tyeq_sym _ _ _ _ EH)) as toHe.
  (* the target pack *)
  pose proof (idh_sub2 G A k a D s s' _ _ _ _ VA Va0 Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb0 Hw Hp V (le_n _) X)
                (fun Q Y => VTm_in _ _ _ _ _ _ _ _ _ _ Ve00 Hw Hp V (le_n _) Y)) as Vsig.
  destruct (VC D _ _ Hw Hp Vsig) as [P0 (X0 & E0)].
  exists P0. splits; [exact X0 | exact E0 |].
  (* the motive and the base case *)
  destruct (idh_up2 _ _ _ _ _ _ _ _ _ VA Va0 Hw Hp V HiA (tyeq_refl _ _ _ HiA) Ta (eq_refl' _ _ _ _ Ta)) as (Hw3 & Hp3 & W3).
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vr (le_n _) XAr) as Har.
  destruct (elem_at _ _ _ _ _ _ _ XAr Har) as (_ & _ & Tar & _).
  destruct (idh_up2 _ _ _ _ _ _ _ _ _ VA Va0 Hw Hp Vr HiA' HAs' Ta2 (eq_conv _ _ _ _ _ _ Tar HAs')) as (Hw3r & Hp3r & W3r).
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw3 Hp3 W3) as [PB (_ & _ & _ & HiB & _ & HCC')].
  destruct (VC' _ _ _ Hw3r Hp3r W3r) as [PB2 (XB2 & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB2))) as HiB2.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vd Hw Hp V) as (Td & Td' & Tdd').
  rewrite idh_inst2 in Td, Td', Tdd'. cbn [subst] in Td, Td', Tdd'. rewrite <- idh_inst2g in Td, Td', Tdd'.
  (* the base case on the right, at its own motive *)
  pose proof (idh_sub2 G A k a D s s' _ _ _ _ VA Va0 Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) X)
                (fun Q Y => idh_refl_sem _ _ _ _ _ _ XA Haa Q Y)) as Vsd.
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw Hp Vsd) as [Pd (_ & _ & _ & _ & _ & Ed)].
  rewrite <- !idh_inst2g in Ed.
  pose proof (ty_conv _ _ _ _ _ Td' Ed) as Td2'.
  (* typing of both sides *)
  pose proof (fl_isty _ Hw Hp _ _ HiA) as HiAf. pose proof (fl_isty _ Hw Hp _ _ HiA') as HiAf'.
  pose proof (fl_typ _ Hw Hp _ _ _ Ta) as Taf. pose proof (fl_typ _ Hw Hp _ _ _ Tb) as Tbf.
  pose proof (fl_typ _ Hw Hp _ _ _ Ta2) as Taf2. pose proof (fl_typ _ Hw Hp _ _ _ Tb2) as Tbf2.
  pose proof (ty_H _ _ _ _ _ _ _ _ _ HiAf Taf Tbf HiB Td (toH _ Te)) as TL.
  rewrite idh_inst2g in TL.
  pose proof (idh_sub2 G A k a D s s' _ _ _ _ VA Va0 Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) X)
                (fun Q Y => VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) Y)) as Vsig2.
  destruct (VCe D _ _ Hw Hp Vsig2) as [P2 [Q2 (X2 & _ & E2)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ X2 X0 E2)) as ET2.
  pose proof (ty_H _ _ _ _ _ _ _ _ _ HiAf' Taf2 Tbf2 HiB2 Td2' (ty_conv _ _ _ _ _ (toH _ Te') EIdH)) as TR0.
  rewrite idh_inst2g in TR0.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ ET2)) as TR.
  pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fl_tyeq _ Hw Hp _ _ _ HAA') HCC' Tdd'
                (fl_tmeq _ Hw Hp _ _ _ _ Taa') (fl_tmeq _ Hw Hp _ _ _ _ Tbb') (toHe _ _ Tee')) as TLR.
  rewrite idh_inst2g in TLR.
  destruct (rel_dec kC) as [Hr|Hr].
  2: exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 TL TR TLR).
  pose proof (LRl_antired _ _ _ _ _ X0) as AR0. pose proof (LRl_antired _ _ _ _ _ Yid) as AR1.
  pose proof Hee as Hee'. cbn [pTmEq idPack] in Hee'. destruct Hee' as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (Rp & Rq & [Hrf | [Np Nq]])]].
  2: {
    destruct Rp as (Sp & _ & Twp & Tewp). destruct Rq as (Sq & _ & Twq & Tewq).
    assert (hwp : pTm (idPack D (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k)) QA k
                        (subst s A) (subst s a) (subst s b)) wp).
    { cbn [pTm idPack]. split; [exact Twp|]. intros _. exists wp. split; [apply redTm_refl; exact Twp | right; exact Np]. }
    assert (hwq : pTm (idPack D (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k)) QA k
                        (subst s A) (subst s a) (subst s b)) wq).
    { cbn [pTm idPack]. split; [exact Twq|]. intros _. exists wq. split; [apply redTm_refl; exact Twq | right; exact Nq]. }
    pose proof (proj2 (AR1 _ _ (conj Sp (conj Te (conj Twp Tewp))) hwp)) as Hep.
    pose proof (proj2 (AR1 _ _ (conj Sq (conj Te' (conj Twq Tewq))) hwq)) as Heq.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ Yid Hee Heq) as Hewq.
    pose proof (idh_sub2 G A k a D s s _ _ _ _ VA Va0 Hw Hp Vl Sb
                  (fun Q Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y Hep)) as Vp.
    destruct (VC D _ _ Hw Hp Vp) as [Pp (Xp & Ep)].
    pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xp X0 Ep)) as ETp.
    pose proof (idh_sub2 G A k a D s s' _ _ _ _ VA Va0 Hw Hp V
                  (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) X)
                  (fun Q Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y Hewq)) as Vq.
    destruct (VCe D _ _ Hw Hp Vq) as [Pq [_ (Xq & _ & Eq)]].
    pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xq X0 Eq)) as ETq.
    pose proof (ty_H _ _ _ _ _ _ _ _ _ HiAf Taf Tbf HiB Td (toH _ Twp)) as TLp0. rewrite idh_inst2g in TLp0.
    pose proof (ty_conv _ _ _ _ _ TLp0 (tyeq_sym _ _ _ _ ETp)) as TLp.
    pose proof (ty_H _ _ _ _ _ _ _ _ _ HiAf' Taf2 Tbf2 HiB2 Td2' (ty_conv _ _ _ _ _ (toH _ Twq) EIdH)) as TRq0.
    rewrite idh_inst2g in TRq0.
    pose proof (ty_conv _ _ _ _ _ TRq0 (tyeq_sym _ _ _ _ ETq)) as TRq.
    pose proof (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Tewp) (Typing.eq_trans _ _ _ _ _ _ Tee' Tewq)) as Ewpq.
    pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fl_tyeq _ Hw Hp _ _ _ HAA') HCC' Tdd'
                  (fl_tmeq _ Hw Hp _ _ _ _ Taa') (fl_tmeq _ Hw Hp _ _ _ _ Tbb') (toHe _ _ Ewpq)) as TLRn0.
    rewrite idh_inst2g in TLRn0.
    pose proof (eq_conv _ _ _ _ _ _ TLRn0 (tyeq_sym _ _ _ _ ETp)) as TLRn.
    pose proof (refl_ne _ _ _ _ _ _ _ X0 TLp TRq (idh_ne_H _ _ _ _ _ _ _ _ Np) (idh_ne_H _ _ _ _ _ _ _ _ Nq) TLRn) as Hn.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hn) as [hn1 hn2].
    assert (redL : redTm D (tH k kC (subst s A) (subst (ups_n 2 s) C) (subst s d) (subst s a) (subst s b) (subst s e))
                     (tH k kC (subst s A) (subst (ups_n 2 s) C) (subst s d) (subst s a) (subst s b) wp)
                     (subst (scons (subst s e) (scons (subst s b) s)) C) kC).
    { unfold redTm. splits; [apply idh_reds_H; exact Sp | exact TL | exact TLp |].
      pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiAf) (tyeq_refl _ _ _ HiB) (eq_refl' _ _ _ _ Td)
                    (eq_refl' _ _ _ _ Taf) (eq_refl' _ _ _ _ Tbf) (toHe _ _ Tewp)) as H. rewrite idh_inst2g in H. exact H. }
    assert (redR : redTm D (tH k kC (subst s' A') (subst (ups_n 2 s') C') (subst s' d') (subst s' a') (subst s' b') (subst s' e'))
                     (tH k kC (subst s' A') (subst (ups_n 2 s') C') (subst s' d') (subst s' a') (subst s' b') wq)
                     (subst (scons (subst s e) (scons (subst s b) s)) C) kC).
    { unfold redTm. splits; [apply idh_reds_H; exact Sq | exact TR | exact TRq |].
      pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiAf') (tyeq_refl _ _ _ HiB2) (eq_refl' _ _ _ _ Td2')
                    (eq_refl' _ _ _ _ Taf2) (eq_refl' _ _ _ _ Tbf2) (eq_conv _ _ _ _ _ _ (toHe _ _ Tewq) EIdH)) as H.
      rewrite idh_inst2g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ET2)). }
    destruct (AR0 _ _ redL hn1) as [_ H1]. destruct (AR0 _ _ redR hn2) as [_ H2].
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym _ _ _ _ _ _ _ X0 H2))). }
  destruct Hrf as [x [y (-> & -> & Hxy & Hax & Hbx & Hay & Hby)]].
  destruct Rp as (Sp & _ & Twp & Tewp). destruct Rq as (Sq & _ & Twq & Tewq).
  pose proof (PE_tmeq2 _ _ _ _ EQA Hax) as Hax'. pose proof (PE_tmeq2 _ _ _ _ EQA Hbx) as Hbx'.
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hbx' (LRl_tmsym _ _ _ _ _ _ _ XA Hax')) as Hba.
  destruct (elem_at _ _ _ _ _ _ _ XA Hax') as (_ & _ & tax & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Hbx') as (_ & _ & tbx & _).
  pose proof (isty_code _ _ _ HiA) as TA.
  assert (Hez : forall z, pTmEq PA (subst s a) z ->
    pTmEq (idPack D (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k)) QA k (subst s A) (subst s a) (subst s b))
      (subst s e) (trefl k z)).
  { intros z Haz.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hba Haz) as Hbz.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA (LRl_tmsym _ _ _ _ _ _ _ XA Hax') Haz) as Hxz.
    destruct (elem_at _ _ _ _ _ _ _ XA Haz) as (_ & tz & taz & _).
    destruct (elem_at _ _ _ _ _ _ _ XA Hbz) as (_ & _ & tbz & _).
    destruct (elem_at _ _ _ _ _ _ _ XA Hxz) as (_ & _ & txz & _).
    assert (Tz : typ D (trefl k z) (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiA tz)|]. apply tyeq_decode.
      apply cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact taz | apply Typing.eq_sym; exact tbz]. }
    assert (Ez : tmeq D (subst s e) (trefl k z) (tid k (subst s A) (subst s a) (subst s b)) (kT (lvl k))).
    { eapply Typing.eq_trans; [exact Tewp|]. eapply eq_conv; [exact (cong_refl _ _ _ _ _ HiA txz)|].
      apply tyeq_decode.
      apply cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact tax | apply Typing.eq_sym; exact tbx]. }
    cbn [pTmEq idPack]. splits; [exact Te | exact Tz | exact Ez |]. intros _.
    exists (trefl k x), (trefl k z).
    splits; [exact (conj Sp (conj Te (conj Twp Tewp))) | apply redTm_refl; exact Tz |].
    left. exists x, z. splits; try reflexivity; apply (PE_tmeq1 _ _ _ _ EQA); assumption. }
  (* the boxed endpoints *)
  pose proof (LRl_tmsym _ _ _ _ _ _ _ XA (fbx_rel _ _ _ _ _ _ _ XA (LRl_tmrefl _ _ _ _ _ _ XA ha))) as Hafa.
  pose proof (LRl_tmrefl _ _ _ _ _ _ XA (PE_tm1 _ _ _ (LRl_conv _ _ _ _ _ _ _ XA XA (pEq_irr _ _ _ _ _ _ _ XA XA
                (LRl_tyrefl _ _ _ _ _ XA))) ha')) as Ha'a'.
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA Haa (LRl_tmsym _ _ _ _ _ _ _ XA (fbx_rel _ _ _ _ _ _ _ XA Ha'a'))) as Hafa'.
  (* the base case *)
  destruct (Vd D _ _ Hw Hp V) as [Q (XQ & _ & HQ)].
  rewrite idh_inst2 in XQ. cbn [subst] in XQ.
  pose proof (idh_sub2 G A k a D s s _ _ _ _ VA Va0 Hw Hp Vl
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X Hba)
                (fun Q' Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y (Hez _ Hafa))) as Vr1.
  destruct (VC D _ _ Hw Hp Vr1) as [Pr (Xr & Er)].
  pose proof (pEq_irr _ _ _ _ _ _ _ Xr X0 Er) as Er0.
  pose proof (LRl_conv _ _ _ _ _ _ _ X0 XQ Er0) as PQ.
  pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ'.
  pose proof (LRl_escEq _ _ _ _ _ _ X0 Er0) as ETr.
  pose proof (idh_sub2 G A k a D s s' _ _ _ _ VA Va0 Hw Hp V
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hba Haa))
                (fun Q' Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y (Hez _ Hafa'))) as Vr2.
  destruct (VCe D _ _ Hw Hp Vr2) as [Pr2 [_ (Xr2 & _ & Er2)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xr2 X0 Er2)) as ETr2.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ') as [hq1 hq2].
  destruct (elem_at _ _ _ _ _ _ _ XA Hba) as (_ & _ & tba & _).
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ Yid (Hez _ Hafa)) as Eea.
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ Yid (Hez _ Hafa')) as Eea'.
  (* a refl of a boxed endpoint, at its own type *)
  assert (Trf : forall X0 x0, isty D X0 k -> typ D x0 X0 k ->
            typ D (trefl k (tfint (tbox x0))) (Hid k X0 x0 x0) (kT (lvl k))).
  { intros X1 x1 HX1 Tx1. unfold Hid. apply ty_refl; [| exact (fint_box_ty _ Hw Hp _ _ _ HX1 Tx1)].
    apply flat_isty; [exact Hp | apply (fl_isty _ Hw Hp), idj_open_ty; assumption]. }
  assert (redL : redTm D (tH k kC (subst s A) (subst (ups_n 2 s) C) (subst s d) (subst s a) (subst s b) (subst s e))
                   (subst s d) (subst (scons (subst s e) (scons (subst s b) s)) C) kC).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idh_reds_H; exact Sp | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
    - exact TL.
    - exact (LRl_escTm _ _ _ _ _ _ X0 hq1).
    - eapply Typing.eq_trans.
      + pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiAf) (tyeq_refl _ _ _ HiB)
                      (eq_refl' _ _ _ _ Td) (eq_refl' _ _ _ _ Taf) (fl_tmeq _ Hw Hp _ _ _ _ tba) (toHe _ _ Eea)) as H.
        rewrite idh_inst2g in H. exact H.
      + pose proof (H_beta _ _ _ _ _ _ _ _ _ HiAf Taf Taf HiB Td (Trf _ _ HiA Ta) (eq_refl' _ _ _ _ Taf)) as H.
        rewrite idh_inst2g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ETr)). }
  assert (tb'a' : tmeq D (subst s' b') (subst s' a') (subst s' A') k).
  { eapply eq_conv; [|exact HAA'].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact Tbb' | eapply Typing.eq_trans; [exact tba | exact Taa']]. }
  assert (te'a' : tmeq D (subst s' e') (trefl k (tfint (tbox (subst s' a')))) (Hid k (subst s' A') (subst s' a') (subst s' b'))
                    (kT (lvl k))).
  { eapply eq_conv; [|exact EIdH]. apply toHe. eapply Typing.eq_trans; [apply Typing.eq_sym; exact Tee' | exact Eea']. }
  assert (redR : redTm D (tH k kC (subst s' A') (subst (ups_n 2 s') C') (subst s' d') (subst s' a') (subst s' b') (subst s' e'))
                   (subst s' d') (subst (scons (subst s e) (scons (subst s b) s)) C) kC).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idh_reds_H; exact Sq | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
    - exact TR.
    - exact (LRl_escTm _ _ _ _ _ _ X0 hq2).
    - eapply Typing.eq_trans.
      + pose proof (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiAf') (tyeq_refl _ _ _ HiB2)
                      (eq_refl' _ _ _ _ Td2') (eq_refl' _ _ _ _ Taf2) (fl_tmeq _ Hw Hp _ _ _ _ tb'a') te'a') as H.
        rewrite idh_inst2g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ET2)).
      + pose proof (H_beta _ _ _ _ _ _ _ _ _ HiAf' Taf2 Taf2 HiB2 Td2' (Trf _ _ HiA' Ta2) (eq_refl' _ _ _ _ Taf2)) as H.
        rewrite idh_inst2g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ETr2)). }
  destruct (AR0 _ _ redL hq1) as [_ H1]. destruct (AR0 _ _ redR hq2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 HQ' (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
Qed.

Lemma f_H G A C d a b e k kC :
  VTy (elock Mflat :: G) A k -> VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k ->
  VTy (Hctx G A k a) C kC -> VTm G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTm G e (Hid k A a b) (kT (lvl k)) -> VTm G (tH k kC A C d a b e) (inst2 C b e) kC.
Proof.
  intros VA Va Vb VC Vd Ve.
  exact (f_cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VC) Vd Va Vb Ve).
Qed.

(** A refl of anything related to [x] relates to a refl of anything related to [x], in [Id(F, x, x)]. *)
Lemma idh_refl_gen D k F x u v PF : LRl (rank k) D F k PF -> pTmEq PF x u -> pTmEq PF x v ->
  forall Q, LRl (rank (kT (lvl k))) D (tid k F x x) (kT (lvl k)) Q -> pTmEq Q (trefl k u) (trefl k v).
Proof.
  intros X Hxu Hxv Q Y. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  destruct (elem_at _ _ _ _ _ _ _ X Hxu) as (tx & tu & txu & hx & hu).
  destruct (elem_at _ _ _ _ _ _ _ X Hxv) as (_ & tv & txv & _ & hv).
  destruct (idj_id_LR _ _ _ _ _ _ X hx hx) as [Q0 (Z0 & Y0 & E0)].
  apply (pTmEq_irr _ _ _ _ _ _ _ _ Y0 Y).
  pose proof (isty_code _ _ _ Hi) as TF.
  assert (EI : tyeq D (tid k F u u) (tid k F x x) (kT (lvl k))).
  { apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym; exact txu |
      apply Typing.eq_sym; exact txu]. }
  assert (T1 : typ D (trefl k u) (tid k F x x) (kT (lvl k))) by exact (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ Hi tu) EI).
  assert (T2 : typ D (trefl k v) (tid k F x x) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ Hi tv)|].
    apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym; exact txv |
      apply Typing.eq_sym; exact txv]. }
  assert (Euv : tmeq D u v F k) by (eapply Typing.eq_trans; [apply Typing.eq_sym; exact txu | exact txv]).
  cbn [pTmEq idPack]. splits; [exact T1 | exact T2 | exact (eq_conv _ _ _ _ _ _ (cong_refl _ _ _ _ _ Hi Euv) EI) |].
  intros _. exists (trefl k u), (trefl k v).
  splits; [apply redTm_refl; exact T1 | apply redTm_refl; exact T2 |].
  left. exists u, v. splits; try reflexivity; apply (PE_tmeq1 _ _ _ _ E0); try assumption.
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X (LRl_tmsym _ _ _ _ _ _ _ X Hxu) Hxv).
Qed.

Lemma f_H_beta G A C d a b x k kC :
  VTy (elock Mflat :: G) A k -> VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k ->
  VTy (Hctx G A k a) C kC -> VTm G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  VTm G (trefl k x) (Hid k A a b) (kT (lvl k)) -> VTmEq (elock Mflat :: G) a b A k ->
  VTmEq G (tH k kC A C d a b (trefl k x)) d (inst2 C b (trefl k x)) kC.
Proof.
  intros VA1 Va1 Vb1 VC Vd Vx Vab1.
  pose proof (f_H _ _ _ _ _ _ _ _ _ VA1 Va1 Vb1 VC Vd Vx) as VH.
  pose proof (VTyEq_VTy _ _ _ _ (VTyEq_unlock _ _ _ _ _ (f_tyeq_refl _ _ _ VA1))) as VA.
  pose proof (VTmEq_unlock _ _ _ _ _ _ Va1) as Va.
  pose proof (VTmEq_unlock _ _ _ _ _ _ Vb1) as Vb.
  pose proof (VTmEq_unlock _ _ _ _ _ _ Vab1) as Vab.
  pose proof (f_eq_conv _ _ _ _ _ _ Vx (VHid _ _ _ _ _ VA Va Vb)) as Vx'.
  vstart.
  destruct (VH D s s' Hw Hp V) as [P0 (X0 & E0 & HJ)].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA) as Haa.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vab Hw Hp Vl (le_n _) XA) as Hab.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & _ & _ & ha & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Hab) as (_ & tb & tab & _ & hb).
  destruct (idj_id_LR _ _ _ _ _ _ XA ha hb) as [QA (ZA & Yid & EQA)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vx' Hw Hp Vl (le_n _) Yid) as Hxx. cbn [subst] in Hxx.
  destruct (elem_at _ _ _ _ _ _ _ Yid Hxx) as (Trx & _).
  cbn [pTmEq idPack] in Hxx. destruct Hxx as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (Rp & _ & [Hrf | [Np _]])]].
  2: { destruct Rp as (Sp & _). rewrite (idj_reds_refl _ _ _ _ Sp) in Np.
       destruct Np as [_ Hc]. exfalso. apply Hc. exact I. }
  destruct Hrf as [x0 [y0 (-> & _ & _ & Hax0 & _)]].
  destruct Rp as (Sp & _). apply idj_reds_refl in Sp. injection Sp as ->.
  pose proof (PE_tmeq2 _ _ _ _ EQA Hax0) as Hax.
  pose proof (LRl_tmsym _ _ _ _ _ _ _ XA (fbx_rel _ _ _ _ _ _ _ XA (LRl_tmrefl _ _ _ _ _ _ XA ha))) as Hafa.
  pose proof (idh_sub2 G A k a D s s _ _ _ _ VA Va Hw Hp Vl
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X Hab)
                (fun Q Y => idh_refl_gen _ _ _ _ _ _ _ XA Hafa Hax Q Y)) as Vsig.
  destruct (VC D _ _ Hw Hp Vsig) as [Pr (Xr & Er)].
  destruct (Vd D s s' Hw Hp V) as [P1 (X1 & _ & HR)].
  rewrite idh_inst2 in X1. cbn [subst] in X1.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 Xr HR) as HR1.
  assert (Er' : pEq Pr (subst s (inst2 C b (trefl k x)))) by (rewrite idh_inst2; exact Er).
  pose proof (PE_tmeq1 _ _ _ _ (LRl_conv _ _ _ _ _ _ _ Xr X0 Er') HR1) as HR0.
  exists P0. splits; [exact X0 | exact E0 |].
  destruct (idh_up2 _ _ _ _ _ _ _ _ _ VA Va Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) ta (eq_refl' _ _ _ _ ta)) as (Hw3 & Hp3 & W3).
  destruct (VC _ _ _ Hw3 Hp3 W3) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vd Hw Hp Vl) as (Td & _).
  rewrite idh_inst2 in Td. cbn [subst] in Td. rewrite <- idh_inst2g in Td.
  destruct (elem_at _ _ _ _ _ _ _ X0 HJ) as (TJ & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HR0) as (TR & _).
  pose proof (hid_plain _ _ _ _ _ Hw Hp HiA ta tb) as EH.
  assert (red : redTm D (subst s (tH k kC A C d a b (trefl k x))) (subst s d)
                  (subst s (inst2 C b (trefl k x))) kC).
  { unfold redTm. splits.
    - cbn [subst]. eapply reds_step; [apply r_Hbeta | apply reds_refl].
    - exact TJ.
    - exact TR.
    - rewrite idh_inst2. cbn [subst].
      pose proof (H_beta _ _ _ _ _ _ _ _ _ (fl_isty _ Hw Hp _ _ HiA) (fl_typ _ Hw Hp _ _ _ ta) (fl_typ _ Hw Hp _ _ _ tb)
                    HiB Td (ty_conv _ _ _ _ _ Trx (tyeq_sym _ _ _ _ EH)) (fl_tmeq _ Hw Hp _ _ _ _ tab)) as H.
      rewrite idh_inst2g in H. exact H. }
  destruct (LRl_antired _ _ _ _ _ X0 _ _ red (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HR0))) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 HR0).
Qed.
