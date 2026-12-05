(** * Fundamental lemma, layer e: [refl]; substitution identities for [J]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund5
  NFund6 NFund7 NFund10.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Substitution identities for [J] *)

Lemma idj_inst3 s B a b e :
  subst s (inst3 B a b e) = subst (scons (subst s e) (scons (subst s b) (scons (subst s a) s))) B.
Proof.
  unfold inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma idj_reflinst x t kA B :
  subst (scons x t) (reflinst kA B) = subst (scons (trefl kA x) (scons x (scons x t))) B.
Proof.
  unfold reflinst. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma idj_inst3g s B a b e :
  inst3 (subst (ups_n 3 s) B) a b e = subst (scons e (scons b (scons a s))) B.
Proof.
  unfold inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; try reflexivity.
  cbn [ups_n ups]. unfold wk. rewrite !subst_ren. apply subst_var_id. intros; reflexivity.
Qed.

Lemma idj_reflinst_s s kA B :
  subst s (reflinst kA B) = subst (scons (trefl kA (s 0)) (scons (s 0) (scons (s 0) (shift s)))) B.
Proof. unfold reflinst. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Lemma idj_reds_J ph kA kB A B d a b e e' : reds ph e e' ->
  reds ph (tJ kA kB A B d a b e) (tJ kA kB A B d a b e').
Proof. induction 1; [constructor | econstructor; [apply r_J; eassumption | assumption]]. Qed.

Lemma idj_ne_J kA kB A B d a b w : neutral phe w -> neutral phe (tJ kA kB A B d a b w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

(** ** Identity packs from a domain pack *)

Lemma idj_id_LR D k F a b PF : LRl (rank k) D F k PF -> pTm PF a -> pTm PF b ->
  exists Q, LRl (rank (kT (lvl k))) D F k Q /\
    LRl (rank (kT (lvl k))) D (tid k F a b) (kT (lvl k)) (idPack D (tid k F a b) (kT (lvl k)) Q k F a b) /\
    PackEq PF Q.
Proof.
  intros X ha hb. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  destruct (LRl_mono _ _ _ _ _ _ (rank_lvl k) X) as [Q (Y & E)].
  pose proof (ty_idform _ _ _ _ _ (isty_code_e _ _ _ Hp Hi) (LRl_escTm _ _ _ _ _ _ X ha) (LRl_escTm _ _ _ _ _ _ X hb)) as Tid.
  exists Q. splits; [exact Y | | exact E].
  exact (LRl_id _ D (tid k F a b) (kT (lvl k)) k F a b Q Hw Hp I (redTy_refl _ _ _ (decode _ _ _ Tid)) (kle_refl _) Y
           (PE_tm1 _ _ _ E ha) (PE_tm1 _ _ _ E hb)).
Qed.

Lemma idj_id_eq D k F F' a b a' b' PF PF' Q : LRl (rank k) D F k PF -> LRl (rank k) D F' k PF' -> pEq PF F' ->
  pTmEq PF a a' -> pTmEq PF b b' -> PackEq PF Q ->
  pEq (idPack D (tid k F a b) (kT (lvl k)) Q k F a b) (tid k F' a' b').
Proof.
  intros X X' E Ha Hb EQ. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ X'))) as Hi'.
  pose proof (LRl_escEq _ _ _ _ _ _ X E) as EF.
  destruct (elem_at _ _ _ _ _ _ _ X Ha) as (ta & ta' & taa & _).
  destruct (elem_at _ _ _ _ _ _ _ X Hb) as (tb & tb' & tbb & _).
  cbn [pEq idPack]. split.
  - apply tyeq_decode. apply cong_id; [exact (tyeq_code_e _ _ _ _ Hp EF) | exact taa | exact tbb].
  - exists F', a', b'. splits.
    + apply redTy_refl, decode. apply ty_idform;
        [exact (isty_code_e _ _ _ Hp Hi') | exact (ty_conv _ _ _ _ _ ta' EF) | exact (ty_conv _ _ _ _ _ tb' EF)].
    + exact (PE_eq1 _ _ _ EQ E).
    + exact (PE_tmeq1 _ _ _ _ EQ Ha).
    + exact (PE_tmeq1 _ _ _ _ EQ Hb).
Qed.

(** ** Substitutions into the motive context of [J] *)

Lemma idj_sub3 G A kA D s1 s2 a1 a2 b1 b2 e1 e2 : VTy G A kA -> wf D -> haspred D Pe -> VSubEq D s1 s2 G ->
  (forall P, LRl (rank kA) D (subst s1 A) kA P -> pTmEq P a1 a2) ->
  (forall P, LRl (rank kA) D (subst s1 A) kA P -> pTmEq P b1 b2) ->
  (forall Q, LRl (rank (kT (lvl kA))) D (tid kA (subst s1 A) a1 b1) (kT (lvl kA)) Q -> pTmEq Q e1 e2) ->
  VSubEq D (scons e1 (scons b1 (scons a1 s1))) (scons e2 (scons b2 (scons a2 s2))) (Jctx G A kA).
Proof.
  intros VA Hw Hp V Ha Hb He.
  destruct (VA D s1 s2 Hw Hp V) as [P1 (X1 & E1)].
  destruct (VA D s2 s2 Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [P2 (X2 & _)].
  pose proof (Ha P1 X1) as Ha1. pose proof (Hb P1 X1) as Hb1.
  pose proof (LRl_conv _ _ _ _ _ _ _ X1 X2 E1) as E12.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 Ha1) as [ha1 ha2].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X1 Hb1) as [hb1 hb2].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V X1 X2 E1 Ha1) as V1.
  assert (X1' : LRl (rank kA) D (subst (scons a1 s1) (wk A)) kA P1) by (rewrite subst_wk1, shift_scons; exact X1).
  assert (X2' : LRl (rank kA) D (subst (scons a2 s2) (wk A)) kA P2) by (rewrite subst_wk1, shift_scons; exact X2).
  assert (E1' : pEq P1 (subst (scons a2 s2) (wk A))) by (rewrite subst_wk1, shift_scons; exact E1).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 X1' X2' E1' Hb1) as V2.
  destruct (idj_id_LR _ _ _ _ _ _ X1 ha1 hb1) as [Q1 (_ & Y1 & EQ1)].
  destruct (idj_id_LR _ _ _ _ _ _ X2 (PE_tm1 _ _ _ E12 ha2) (PE_tm1 _ _ _ E12 hb2)) as [Q2 (_ & Y2 & _)].
  pose proof (idj_id_eq _ _ _ _ _ _ _ _ _ _ _ X1 X2 E1 Ha1 Hb1 EQ1) as EY.
  assert (Y1' : LRl (rank (kT (lvl kA))) D (subst (scons b1 (scons a1 s1)) (tid kA (wk (wk A)) (tvar 1) (tvar 0)))
                  (kT (lvl kA)) (idPack D (tid kA (subst s1 A) a1 b1) (kT (lvl kA)) Q1 kA (subst s1 A) a1 b1))
    by (cbn [subst scons]; rewrite !subst_wk1, !shift_scons; exact Y1).
  assert (Y2' : LRl (rank (kT (lvl kA))) D (subst (scons b2 (scons a2 s2)) (tid kA (wk (wk A)) (tvar 1) (tvar 0)))
                  (kT (lvl kA)) (idPack D (tid kA (subst s2 A) a2 b2) (kT (lvl kA)) Q2 kA (subst s2 A) a2 b2))
    by (cbn [subst scons]; rewrite !subst_wk1, !shift_scons; exact Y2).
  assert (EY' : pEq (idPack D (tid kA (subst s1 A) a1 b1) (kT (lvl kA)) Q1 kA (subst s1 A) a1 b1)
                  (subst (scons b2 (scons a2 s2)) (tid kA (wk (wk A)) (tvar 1) (tvar 0))))
    by (cbn [subst scons]; rewrite !subst_wk1, !shift_scons; exact EY).
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V2 Y1' Y2' EY' (He _ Y1)).
Qed.

(** A refl relates to a refl. *)
Lemma idj_refl_sem D k F x y PF : LRl (rank k) D F k PF -> pTmEq PF x y ->
  forall Q, LRl (rank (kT (lvl k))) D (tid k F x x) (kT (lvl k)) Q -> pTmEq Q (trefl k x) (trefl k y).
Proof.
  intros X Hxy Q Y. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  destruct (elem_at _ _ _ _ _ _ _ X Hxy) as (tx & ty & txy & hx & hy).
  destruct (idj_id_LR _ _ _ _ _ _ X hx hx) as [Q0 (Z0 & Y0 & E0)].
  apply (pTmEq_irr _ _ _ _ _ _ _ _ Y0 Y).
  pose proof (isty_code_e _ _ _ Hp Hi) as TF.
  pose proof (ty_refl _ _ _ _ Hi tx) as T1.
  assert (T2 : typ D (trefl k y) (tid k F x x) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ Hi ty)|].
    apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym; exact txy |
      apply Typing.eq_sym; exact txy]. }
  pose proof (PE_tmeq1 _ _ _ _ E0 Hxy) as Hxy0.
  pose proof (LRl_tmrefl _ _ _ _ _ _ Z0 (PE_tm1 _ _ _ E0 hx)) as Hxx0.
  cbn [pTmEq idPack]. splits; [exact T1 | exact T2 | apply cong_refl; assumption |].
  intros _. exists (trefl k x), (trefl k y).
  splits; [apply redTm_refl; exact T1 | apply redTm_refl; exact T2 |].
  left. exists x, y. splits; try reflexivity; assumption.
Qed.

(** Extending a valid substitution under the motive context of [J]. *)
Lemma idj_up3 G A kA D s s' F : VTy G A kA -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D F kA -> tyeq D (subst s A) F kA ->
  wf (Jctx D F kA) /\ haspred (Jctx D F kA) Pe /\ VSubEq (Jctx D F kA) (ups_n 3 s) (ups_n 3 s') (Jctx G A kA).
Proof.
  intros VA Hw Hp V HF HAF.
  destruct (ext_ok D F kA Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HF HAF) as V1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HF1.
  destruct (ext_ok _ _ _ Hw1 Hp1 HF1) as [Hw2 Hp2].
  pose proof (f_isty_wk _ _ _ A kA VA) as VwA.
  pose proof (tyeq_wk _ _ _ _ _ _ HAF HF) as HAF1'.
  assert (HAF1 : tyeq (evar F kA :: D) (subst (ups s) (wk A)) (wk F) kA) by (rewrite subst_wk; exact HAF1').
  pose proof (VSubEq_up _ _ _ _ _ _ _ VwA Hw1 Hp1 V1 HF1 HAF1) as V2.
  pose proof (isty_wk _ _ _ _ _ HF1 HF1) as HF2.
  assert (T1 : typ (evar (wk F) kA :: evar F kA :: D) (tvar 1) (wk (wk F)) kA)
    by (apply ty_var; [exact Hw2 | constructor; constructor]).
  assert (T0 : typ (evar (wk F) kA :: evar F kA :: D) (tvar 0) (wk (wk F)) kA)
    by (apply ty_var; [exact Hw2 | constructor]).
  pose proof (ty_idform _ _ _ _ _ (isty_code_e _ _ _ Hp2 HF2) T1 T0) as Tid.
  pose proof (decode _ _ _ Tid) as HF3.
  destruct (ext_ok _ _ _ Hw2 Hp2 HF3) as [Hw3 Hp3].
  assert (VId : VTy (evar (wk A) kA :: evar A kA :: G) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl kA))).
  { apply f_decode, f_idform.
    - apply VTy_code, f_isty_wk, VwA.
    - apply f_var. constructor; constructor.
    - apply f_var. constructor. }
  pose proof (tyeq_wk _ _ _ _ _ _ HAF1' HF1) as E2.
  assert (HAF2 : tyeq (evar (wk F) kA :: evar F kA :: D) (subst (ups (ups s)) (tid kA (wk (wk A)) (tvar 1) (tvar 0)))
                   (tid kA (wk (wk F)) (tvar 1) (tvar 0)) (kT (lvl kA))).
  { cbn [subst]. rewrite !subst_wk. apply tyeq_decode. apply cong_id.
    - exact (tyeq_code_e _ _ _ _ Hp2 E2).
    - apply eq_refl'. exact (ty_conv _ _ _ _ _ T1 (tyeq_sym _ _ _ _ E2)).
    - apply eq_refl'. exact (ty_conv _ _ _ _ _ T0 (tyeq_sym _ _ _ _ E2)). }
  pose proof (VSubEq_up _ _ _ _ _ _ _ VId Hw2 Hp2 V2 HF3 HAF2) as V3.
  split; [exact Hw3|]. split; [exact Hp3 | exact V3].
Qed.

(** ** [refl] *)

Lemma f_cong_refl G A a a' k : VTy G A k -> VTmEq G a a' A k ->
  VTmEq G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Proof.
  intros VA Va. pose proof (VTmEq_refl_l _ _ _ _ _ Va) as Va0.
  pose proof (f_tyeq_decode _ _ _ _ (f_cong_id _ _ _ _ _ _ _ _ (VTyEq_code _ _ _ _ (f_tyeq_refl _ _ _ VA)) Va0 Va0))
    as VId.
  vstart. cbn [subst].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (LRl_mono _ _ _ _ _ _ (rank_lvl k) XA) as [QA (YA & _)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (rank_lvl k) YA) as Haa.
  destruct (elem_at _ _ _ _ _ _ _ YA Haa) as (ta & ta' & taa & ha & _).
  pose proof (LRl_tmrefl _ _ _ _ _ _ YA ha) as Haa0.
  pose proof (isty_code_e _ _ _ Hp HiA) as TA.
  pose proof (ty_idform _ _ _ _ _ TA ta ta) as Tid.
  pose proof (LRl_id _ D (tid k (subst s A) (subst s a) (subst s a)) (kT (lvl k)) k _ _ _ QA Hw Hp I
                (redTy_refl _ _ _ (decode _ _ _ Tid)) (kle_refl _) YA ha ha) as X.
  destruct (VTyEq_at _ _ _ _ _ _ _ VId Hw Hp V) as [P (XP & EP & _)]. cbn [subst] in XP, EP.
  exists (idPack D (tid k (subst s A) (subst s a) (subst s a)) (kT (lvl k)) QA k (subst s A) (subst s a) (subst s a)).
  splits; [exact X | exact (pEq_irr _ _ _ _ _ _ _ XP X EP) |].
  pose proof (ty_refl _ _ _ _ HiA ta) as T1.
  assert (T2 : typ D (trefl k (subst s' a')) (tid k (subst s A) (subst s a) (subst s a)) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ HiA ta')|].
    apply tyeq_decode. apply cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact taa |
      apply Typing.eq_sym; exact taa]. }
  cbn [pTmEq idPack]. splits; [exact T1 | exact T2 | apply cong_refl; assumption |].
  intros _. exists (trefl k (subst s a)), (trefl k (subst s' a')).
  splits; [apply redTm_refl; exact T1 | apply redTm_refl; exact T2 |].
  left. exists (subst s a), (subst s' a'). splits; try reflexivity; assumption.
Qed.

Lemma f_refl G A a k : VTy G A k -> VTm G a A k -> VTm G (trefl k a) (tid k A a a) (kT (lvl k)).
Proof. apply f_cong_refl. Qed.

(** ** [J] *)

Lemma idj_reflinst_eq G A kA B B' kB : VTy G A kA -> VTyEq (Jctx G A kA) B B' kB ->
  VTyEq (evar A kA :: G) (reflinst kA B) (reflinst kA B') kB.
Proof.
  intros VA VB. vstart. rewrite !idj_reflinst_s.
  destruct V as [V0 [P [P' (X & X' & E & H)]]].
  apply (VB D _ _ Hw Hp).
  apply (idj_sub3 G A kA D (shift s) (shift s') (s 0) (s' 0) (s 0) (s' 0) (trefl kA (s 0)) (trefl kA (s' 0))
           VA Hw Hp V0).
  - intros P0 X0. exact (pTmEq_irr _ _ _ _ _ _ _ _ X X0 H).
  - intros P0 X0. exact (pTmEq_irr _ _ _ _ _ _ _ _ X X0 H).
  - intros Q Y. exact (idj_refl_sem _ _ _ _ _ _ X H Q Y).
Qed.

Lemma idj_inst1_reflinst k X a : inst1 (reflinst k X) a = inst3 X a a (trefl k a).
Proof. unfold inst1, reflinst, inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Lemma f_cong_J G A A' B B' d d' a a' b b' e e' kA kB :
  VTyEq G A A' kA -> VTyEq (Jctx G A kA) B B' kB -> VTmEq (evar A kA :: G) d d' (reflinst kA B) kB ->
  VTmEq G a a' A kA -> VTmEq G b b' A kA -> VTmEq G e e' (tid kA A a b) (kT (lvl kA)) ->
  VTmEq G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros VAe VBe Vd Va Vb Ve.
  pose proof (VTyEq_VTy _ _ _ _ VAe) as VA.
  pose proof (VTyEq_VTy _ _ _ _ VBe) as VB.
  pose proof (VTyEq_VTy_r _ _ _ _ VBe) as VB'.
  pose proof (idj_reflinst_eq _ _ _ _ _ _ VA VBe) as VRB.
  pose proof (VTmEq_refl_l _ _ _ _ _ Va) as Va0.
  pose proof (VTmEq_refl_l _ _ _ _ _ Vb) as Vb0.
  pose proof (VTmEq_refl_l _ _ _ _ _ Ve) as Ve0.
  vstart. rewrite !idj_inst3. cbn [subst].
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
  assert (Sa : forall P, LRl (rank kA) D (subst s A) kA P -> pTmEq P (subst s a) (subst s a))
    by (intros P X; exact (pTmEq_irr _ _ _ _ _ _ _ _ XA X (LRl_tmrefl _ _ _ _ _ _ XA ha))).
  assert (Sb : forall P, LRl (rank kA) D (subst s A) kA P -> pTmEq P (subst s b) (subst s b))
    by (intros P X; exact (pTmEq_irr _ _ _ _ _ _ _ _ XA X (LRl_tmrefl _ _ _ _ _ _ XA hb))).
  (* the target pack *)
  pose proof (idj_sub3 G A kA D s s' _ _ _ _ _ _ VA Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Va0 Hw Hp V (le_n _) X)
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb0 Hw Hp V (le_n _) X)
                (fun Q Y => VTm_in _ _ _ _ _ _ _ _ _ _ Ve0 Hw Hp V (le_n _) Y)) as Vsig.
  destruct (VB D _ _ Hw Hp Vsig) as [P0 (X0 & E0)].
  exists P0. splits; [exact X0 | exact E0 |].
  (* the motive and the branch *)
  destruct (idj_up3 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as (Hw3 & Hp3 & W3).
  destruct (idj_up3 _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HAs') as (Hw3r & Hp3r & W3r).
  destruct (VTyEq_at _ _ _ _ _ _ _ VBe Hw3 Hp3 W3) as [PB (_ & _ & _ & HiB & _ & HBB')].
  destruct (VB' _ _ _ Hw3r Hp3r W3r) as [PB2 (XB2 & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB2))) as HiB2.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA') as [Hw1r Hp1r].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HAs') as W1r.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vd Hw1 Hp1 W1) as (Td & _ & Tdd'). rewrite subst_reflinst in Td, Tdd'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vd) Hw1r Hp1r W1r) as (Td2 & _).
  rewrite subst_reflinst in Td2.
  destruct (VTyEq_at _ _ _ _ _ _ _ VRB Hw1r Hp1r W1r) as [PR (_ & _ & _ & _ & _ & ERB)].
  rewrite !subst_reflinst in ERB.
  pose proof (ty_conv _ _ _ _ _ Td2 ERB) as Td2'.
  (* identity types *)
  pose proof (isty_code_e _ _ _ Hp HiA) as TA.
  assert (EId : tyeq D (tid kA (subst s A) (subst s a) (subst s b)) (tid kA (subst s' A') (subst s' a') (subst s' b'))
                  (kT (lvl kA))) by (apply tyeq_decode, cong_id; [exact (tyeq_code_e _ _ _ _ Hp HAA') | exact Taa' | exact Tbb']).
  pose proof (ty_conv _ _ _ _ _ Ta' HAA') as Ta2. pose proof (ty_conv _ _ _ _ _ Tb' HAA') as Tb2.
  (* typing of both sides *)
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HiA HiB Td Ta Tb Te) as TL. rewrite idj_inst3g in TL.
  pose proof (idj_sub3 G A kA D s s' _ _ _ _ _ _ VA Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) X)
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) X)
                (fun Q Y => VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) Y)) as Vsig2.
  destruct (VBe D _ _ Hw Hp Vsig2) as [P2 [Q2 (X2 & _ & E2)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ X2 X0 E2)) as ET2.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ HiA' HiB2 Td2' Ta2 Tb2 (ty_conv _ _ _ _ _ Te' EId)) as TR0.
  rewrite idj_inst3g in TR0.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ ET2)) as TR.
  pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Tdd' Taa' Tbb' Tee') as TLR.
  rewrite idj_inst3g in TLR.
  destruct (rel_dec kB) as [Hr|Hr].
  2: exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr X0 TL TR TLR).
  pose proof (LRl_antired _ _ _ _ _ X0) as AR0. pose proof (LRl_antired _ _ _ _ _ Yid) as AR1.
  pose proof Hee as Hee'. cbn [pTmEq idPack] in Hee'. destruct Hee' as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (Rp & Rq & [Hrf | [Np Nq]])]].
  2: {
    destruct Rp as (Sp & _ & Twp & Tewp). destruct Rq as (Sq & _ & Twq & Tewq).
    assert (hwp : pTm (idPack D (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA)) QA kA
                        (subst s A) (subst s a) (subst s b)) wp).
    { cbn [pTm idPack]. split; [exact Twp|]. intros _. exists wp. split; [apply redTm_refl; exact Twp | right; exact Np]. }
    assert (hwq : pTm (idPack D (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA)) QA kA
                        (subst s A) (subst s a) (subst s b)) wq).
    { cbn [pTm idPack]. split; [exact Twq|]. intros _. exists wq. split; [apply redTm_refl; exact Twq | right; exact Nq]. }
    pose proof (proj2 (AR1 _ _ (conj Sp (conj Te (conj Twp Tewp))) hwp)) as Hep.
    pose proof (proj2 (AR1 _ _ (conj Sq (conj Te' (conj Twq Tewq))) hwq)) as Heq.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ Yid Hee Heq) as Hewq.
    pose proof (idj_sub3 G A kA D s s _ _ _ _ _ _ VA Hw Hp Vl Sa Sb
                  (fun Q Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y Hep)) as Vp.
    destruct (VB D _ _ Hw Hp Vp) as [Pp (Xp & Ep)].
    pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xp X0 Ep)) as ETp.
    pose proof (idj_sub3 G A kA D s s' _ _ _ _ _ _ VA Hw Hp V
                  (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) X)
                  (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hw Hp V (le_n _) X)
                  (fun Q Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y Hewq)) as Vq.
    destruct (VBe D _ _ Hw Hp Vq) as [Pq [_ (Xq & _ & Eq)]].
    pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xq X0 Eq)) as ETq.
    pose proof (ty_J _ _ _ _ _ _ _ _ _ HiA HiB Td Ta Tb Twp) as TLp0. rewrite idj_inst3g in TLp0.
    pose proof (ty_conv _ _ _ _ _ TLp0 (tyeq_sym _ _ _ _ ETp)) as TLp.
    pose proof (ty_J _ _ _ _ _ _ _ _ _ HiA' HiB2 Td2' Ta2 Tb2 (ty_conv _ _ _ _ _ Twq EId)) as TRq0.
    rewrite idj_inst3g in TRq0.
    pose proof (ty_conv _ _ _ _ _ TRq0 (tyeq_sym _ _ _ _ ETq)) as TRq.
    pose proof (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Tewp) (Typing.eq_trans _ _ _ _ _ _ Tee' Tewq)) as Ewpq.
    pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Tdd' Taa' Tbb' Ewpq) as TLRn0.
    rewrite idj_inst3g in TLRn0.
    pose proof (eq_conv _ _ _ _ _ _ TLRn0 (tyeq_sym _ _ _ _ ETp)) as TLRn.
    pose proof (refl_ne _ _ _ _ _ _ _ X0 TLp TRq (idj_ne_J _ _ _ _ _ _ _ _ Np) (idj_ne_J _ _ _ _ _ _ _ _ Nq) TLRn) as Hn.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hn) as [hn1 hn2].
    assert (redL : redTm D (tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (subst s e))
                     (tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) wp)
                     (subst (scons (subst s e) (scons (subst s b) (scons (subst s a) s))) B) kB).
    { unfold redTm. splits; [apply idj_reds_J; exact Sp | exact TL | exact TLp |].
      pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiB) (eq_refl' _ _ _ _ Td)
                    (eq_refl' _ _ _ _ Ta) (eq_refl' _ _ _ _ Tb) Tewp) as H. rewrite idj_inst3g in H. exact H. }
    assert (redR : redTm D (tJ kA kB (subst s' A') (subst (ups_n 3 s') B') (subst (ups s') d') (subst s' a') (subst s' b') (subst s' e'))
                     (tJ kA kB (subst s' A') (subst (ups_n 3 s') B') (subst (ups s') d') (subst s' a') (subst s' b') wq)
                     (subst (scons (subst s e) (scons (subst s b) (scons (subst s a) s))) B) kB).
    { unfold redTm. splits; [apply idj_reds_J; exact Sq | exact TR | exact TRq |].
      pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA') (tyeq_refl _ _ _ HiB2) (eq_refl' _ _ _ _ Td2')
                    (eq_refl' _ _ _ _ Ta2) (eq_refl' _ _ _ _ Tb2) (eq_conv _ _ _ _ _ _ Tewq EId)) as H.
      rewrite idj_inst3g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ET2)). }
    destruct (AR0 _ _ redL hn1) as [_ H1]. destruct (AR0 _ _ redR hn2) as [_ H2].
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hn (LRl_tmsym _ _ _ _ _ _ _ X0 H2))). }
  destruct Hrf as [x [y (-> & -> & Hxy & Hax & Hbx & Hay & Hby)]].
  destruct Rp as (Sp & _ & Twp & Tewp). destruct Rq as (Sq & _ & Twq & Tewq).
  pose proof (PE_tmeq2 _ _ _ _ EQA Hax) as Hax'. pose proof (PE_tmeq2 _ _ _ _ EQA Hbx) as Hbx'.
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hbx' (LRl_tmsym _ _ _ _ _ _ _ XA Hax')) as Hba.
  destruct (elem_at _ _ _ _ _ _ _ XA Hax') as (_ & _ & tax & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Hbx') as (_ & _ & tbx & _).
  assert (Hez : forall z, pTmEq PA (subst s a) z ->
    pTmEq (idPack D (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA)) QA kA (subst s A) (subst s a) (subst s b))
      (subst s e) (trefl kA z)).
  { intros z Haz.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hba Haz) as Hbz.
    pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XA (LRl_tmsym _ _ _ _ _ _ _ XA Hax') Haz) as Hxz.
    destruct (elem_at _ _ _ _ _ _ _ XA Haz) as (_ & tz & taz & _).
    destruct (elem_at _ _ _ _ _ _ _ XA Hbz) as (_ & _ & tbz & _).
    destruct (elem_at _ _ _ _ _ _ _ XA Hxz) as (_ & _ & txz & _).
    assert (Tz : typ D (trefl kA z) (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA))).
    { eapply ty_conv; [exact (ty_refl _ _ _ _ HiA tz)|]. apply tyeq_decode.
      apply cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact taz | apply Typing.eq_sym; exact tbz]. }
    assert (Ez : tmeq D (subst s e) (trefl kA z) (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA))).
    { eapply Typing.eq_trans; [exact Tewp|]. eapply eq_conv; [exact (cong_refl _ _ _ _ _ HiA txz)|].
      apply tyeq_decode.
      apply cong_id; [apply eq_refl'; exact TA | apply Typing.eq_sym; exact tax | apply Typing.eq_sym; exact tbx]. }
    cbn [pTmEq idPack]. splits; [exact Te | exact Tz | exact Ez |]. intros _.
    exists (trefl kA x), (trefl kA z).
    splits; [exact (conj Sp (conj Te (conj Twp Tewp))) | apply redTm_refl; exact Tz |].
    left. exists x, z. splits; try reflexivity; apply (PE_tmeq1 _ _ _ _ EQA); assumption. }
  (* the branch *)
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA XAr EA Haa) as Vda.
  destruct (Vd D _ _ Hw Hp Vda) as [Q (XQ & _ & HQ)].
  rewrite idj_reflinst in XQ. rewrite !subst_scons in HQ.
  pose proof (idj_sub3 G A kA D s s _ _ _ _ _ _ VA Hw Hp Vl Sa
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X Hba)
                (fun Q' Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y (Hez _ (LRl_tmrefl _ _ _ _ _ _ XA ha)))) as Vr1.
  destruct (VB D _ _ Hw Hp Vr1) as [Pr (Xr & Er)].
  pose proof (pEq_irr _ _ _ _ _ _ _ Xr X0 Er) as Er0.
  pose proof (LRl_conv _ _ _ _ _ _ _ X0 XQ Er0) as PQ.
  pose proof (PE_tmeq2 _ _ _ _ PQ HQ) as HQ'.
  pose proof (LRl_escEq _ _ _ _ _ _ X0 Er0) as ETr.
  pose proof (idj_sub3 G A kA D s s' _ _ _ _ _ _ VA Hw Hp V
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) X)
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hba Haa))
                (fun Q' Y => pTmEq_irr _ _ _ _ _ _ _ _ Yid Y (Hez _ Haa))) as Vr2.
  destruct (VBe D _ _ Hw Hp Vr2) as [Pr2 [_ (Xr2 & _ & Er2)]].
  pose proof (LRl_escEq _ _ _ _ _ _ X0 (pEq_irr _ _ _ _ _ _ _ Xr2 X0 Er2)) as ETr2.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HQ') as [hq1 hq2].
  destruct (elem_at _ _ _ _ _ _ _ XA Hba) as (_ & _ & tba & _).
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ Yid (Hez _ (LRl_tmrefl _ _ _ _ _ _ XA ha))) as Eea.
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ Yid (Hez _ Haa)) as Eea'.
  assert (redL : redTm D (tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (subst s e))
                   (inst1 (subst (ups s) d) (subst s a))
                   (subst (scons (subst s e) (scons (subst s b) (scons (subst s a) s))) B) kB).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idj_reds_J; exact Sp | eapply reds_step; [apply r_Jbeta | apply reds_refl]].
    - exact TL.
    - exact (LRl_escTm _ _ _ _ _ _ X0 hq1).
    - eapply Typing.eq_trans.
      + pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiB)
                      (eq_refl' _ _ _ _ Td) (eq_refl' _ _ _ _ Ta) tba Eea) as H.
        rewrite idj_inst3g in H. exact H.
      + pose proof (J_beta _ _ _ _ _ _ _ HiA HiB Td Ta) as H. rewrite idj_inst3g in H.
        exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ETr)). }
  assert (tb'a' : tmeq D (subst s' b') (subst s' a') (subst s' A') kA).
  { eapply eq_conv; [|exact HAA'].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact Tbb' | eapply Typing.eq_trans; [exact tba | exact Taa']]. }
  assert (te'a' : tmeq D (subst s' e') (trefl kA (subst s' a')) (tid kA (subst s' A') (subst s' a') (subst s' b'))
                    (kT (lvl kA))).
  { eapply eq_conv; [|exact EId]. eapply Typing.eq_trans; [apply Typing.eq_sym; exact Tee' | exact Eea']. }
  assert (redR : redTm D (tJ kA kB (subst s' A') (subst (ups_n 3 s') B') (subst (ups s') d') (subst s' a') (subst s' b') (subst s' e'))
                   (inst1 (subst (ups s') d') (subst s' a'))
                   (subst (scons (subst s e) (scons (subst s b) (scons (subst s a) s))) B) kB).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idj_reds_J; exact Sq | eapply reds_step; [apply r_Jbeta | apply reds_refl]].
    - exact TR.
    - exact (LRl_escTm _ _ _ _ _ _ X0 hq2).
    - eapply Typing.eq_trans.
      + pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl _ _ _ HiA') (tyeq_refl _ _ _ HiB2)
                      (eq_refl' _ _ _ _ Td2') (eq_refl' _ _ _ _ Ta2) tb'a' te'a') as H.
        rewrite idj_inst3g in H. exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ET2)).
      + pose proof (J_beta _ _ _ _ _ _ _ HiA' HiB2 Td2' Ta2) as H. rewrite idj_inst3g in H.
        exact (eq_conv _ _ _ _ _ _ H (tyeq_sym _ _ _ _ ETr2)). }
  destruct (AR0 _ _ redL hq1) as [_ H1]. destruct (AR0 _ _ redR hq2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 HQ' (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
Qed.

Lemma f_J G A B d a b e kA kB : VTy G A kA -> VTy (Jctx G A kA) B kB ->
  VTm (evar A kA :: G) d (reflinst kA B) kB -> VTm G a A kA -> VTm G b A kA ->
  VTm G e (tid kA A a b) (kT (lvl kA)) -> VTm G (tJ kA kB A B d a b e) (inst3 B a b e) kB.
Proof. intros VA VB. apply f_cong_J; apply f_tyeq_refl; assumption. Qed.

Lemma f_J_beta G A B d a kA kB : VTy G A kA -> VTy (Jctx G A kA) B kB ->
  VTm (evar A kA :: G) d (reflinst kA B) kB -> VTm G a A kA ->
  VTmEq G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Proof.
  intros VA VB Vd Va.
  pose proof (f_J _ _ _ _ _ _ _ _ _ VA VB Vd Va Va (f_refl _ _ _ _ VA Va)) as VJ.
  pose proof (f_ty_subst _ _ _ _ _ _ _ Vd Va) as Vred. rewrite idj_inst1_reflinst in Vred.
  vstart.
  destruct (VJ D s s' Hw Hp V) as [P0 (X0 & E0 & HJ)].
  destruct (Vred D s s' Hw Hp V) as [P1 (X1 & _ & HR)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 X0 HR) as HR0.
  exists P0. splits; [exact X0 | exact E0 |].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (idj_up3 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Hw3 & Hp3 & W3).
  destruct (VB _ _ _ Hw3 Hp3 W3) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W1.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vd Hw1 Hp1 W1) as (Td & _). rewrite subst_reflinst in Td.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HJ) as (TJ & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HR0) as (TR & _).
  assert (red : redTm D (subst s (tJ kA kB A B d a a (trefl kA a))) (subst s (inst1 d a))
                  (subst s (inst3 B a a (trefl kA a))) kB).
  { unfold redTm. splits.
    - cbn [subst]. rewrite subst_inst1. eapply reds_step; [apply r_Jbeta | apply reds_refl].
    - exact TJ.
    - exact TR.
    - rewrite subst_inst1, subst_inst3. cbn [subst]. exact (J_beta _ _ _ _ _ _ _ HiA HiB Td Ta). }
  destruct (LRl_antired _ _ _ _ _ X0 _ _ red (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HR0))) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 HR0).
Qed.

Lemma idj_reds_refl ph k x w : reds ph (trefl k x) w -> w = trefl k x.
Proof.
  intros H. inversion H; subst; [reflexivity | match goal with H : red _ _ _ |- _ => inversion H end].
Qed.

(** [J] on a [refl] whose endpoints agree only at [¶e]. *)
Lemma f_J_beta_refl G A B d a b x kA kB : VTy G A kA -> VTy (Jctx G A kA) B kB ->
  VTm (evar A kA :: G) d (reflinst kA B) kB -> VTm G a A kA -> VTm G b A kA ->
  VTm G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> VTmEq (erestr Pe :: G) a b A kA ->
  VTmEq G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB.
Proof.
  intros VA VB Vd Va Vb Vx Vab.
  pose proof (f_J _ _ _ _ _ _ _ _ _ VA VB Vd Va Vb Vx) as VJ.
  pose proof (f_ty_subst _ _ _ _ _ _ _ Vd Va) as Vred. rewrite idj_inst1_reflinst in Vred.
  vstart.
  destruct (VJ D s s' Hw Hp V) as [P0 (X0 & E0 & HJ)].
  destruct (Vred D s s' Hw Hp V) as [P1 (X1 & _ & HR)].
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  assert (Vle : VSubEq D s s (erestr Pe :: G)) by (cbn; split; assumption).
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA) as Haa.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vab Hw Hp Vle (le_n _) XA) as Hab.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & _ & _ & ha & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Hab) as (_ & tb & tab & _ & hb).
  destruct (idj_id_LR _ _ _ _ _ _ XA ha hb) as [QA (ZA & Yid & EQA)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vx Hw Hp Vl (le_n _) Yid) as Hxx. cbn [subst] in Hxx.
  destruct (elem_at _ _ _ _ _ _ _ Yid Hxx) as (Trx & _).
  cbn [pTmEq idPack] in Hxx. destruct Hxx as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq (Rp & _ & [Hrf | [Np _]])]].
  2: { destruct Rp as (Sp & _). rewrite (idj_reds_refl _ _ _ _ Sp) in Np.
       destruct Np as [_ Hc]. exfalso. apply Hc. exact I. }
  destruct Hrf as [x0 [y0 (-> & _ & _ & Hax0 & _)]].
  destruct Rp as (Sp & _). apply idj_reds_refl in Sp. injection Sp as ->.
  pose proof (PE_tmeq2 _ _ _ _ EQA Hax0) as Hax.
  pose proof (idj_sub3 G A kA D s s _ _ _ _ _ _ VA Hw Hp Vl
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X Haa)
                (fun P X => pTmEq_irr _ _ _ _ _ _ _ _ XA X Hab)
                (fun Q Y => idj_refl_sem _ _ _ _ _ _ XA Hax Q Y)) as Vsig.
  destruct (VB D _ _ Hw Hp Vsig) as [Pr (Xr & Er)].
  rewrite idj_inst3 in X1. cbn [subst] in X1.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 Xr HR) as HR1.
  assert (Er' : pEq Pr (subst s (inst3 B a b (trefl kA x)))) by (rewrite idj_inst3; exact Er).
  pose proof (PE_tmeq1 _ _ _ _ (LRl_conv _ _ _ _ _ _ _ Xr X0 Er') HR1) as HR0.
  exists P0. splits; [exact X0 | exact E0 |].
  destruct (idj_up3 _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as (Hw3 & Hp3 & W3).
  destruct (VB _ _ _ Hw3 Hp3 W3) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vl HiA (tyeq_refl _ _ _ HiA)) as W1.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vd Hw1 Hp1 W1) as (Td & _). rewrite subst_reflinst in Td.
  destruct (elem_at _ _ _ _ _ _ _ X0 HJ) as (TJ & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HR0) as (TR & _).
  pose proof (ren_tmeq _ _ _ _ _ _ _ tab (wren_wkr D Pe Hw)) as tab'. rewrite !ren_id in tab'.
  assert (red : redTm D (subst s (tJ kA kB A B d a b (trefl kA x))) (subst s (inst1 d a))
                  (subst s (inst3 B a b (trefl kA x))) kB).
  { unfold redTm. splits.
    - cbn [subst]. rewrite subst_inst1. eapply reds_step; [apply r_Jbeta | apply reds_refl].
    - exact TJ.
    - exact TR.
    - rewrite subst_inst1, subst_inst3. cbn [subst].
      exact (J_beta_refl _ _ _ _ _ _ _ _ _ HiA HiB Td ta tb Trx tab'). }
  destruct (LRl_antired _ _ _ _ _ X0 _ _ red (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HR0))) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 HR0).
Qed.

(** ** [H] *)

Lemma idj_holds P : holds phe P = true.
Proof. destruct P; reflexivity. Qed.

Lemma idj_reds_H ph P k a e e' : reds ph e e' -> reds ph (tH P k a e) (tH P k a e').
Proof. induction 1; [constructor | econstructor; [apply r_H; eassumption | assumption]]. Qed.

Lemma idj_ne_H P k a w : neutral phe w -> neutral phe (tH P k a w).
Proof.
  intros [Hw Hc]. split; [|intros []]. cbn [whnf]. split; [exact Hw|].
  destruct w; cbn in Hc |- *; try exact I; apply Hc; exact I.
Qed.

Lemma idj_ty_H D P A a b e k : haspred D Pe -> isty (elock Mflat :: D) A k ->
  typ (elock Mflat :: D) a A k -> typ (elock Mflat :: D) b A k ->
  typ D e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  typ D (tH P k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Hp. destruct P; [apply ty_Hc | apply ty_He; apply hp_erase; exact Hp]. Qed.

Lemma idj_cong_H D P A a a' b e e' k : haspred D Pe -> isty (elock Mflat :: D) A k ->
  typ (elock Mflat :: D) a A k -> typ (elock Mflat :: D) b A k -> tmeq (elock Mflat :: D) a a' A k ->
  tmeq D e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  tmeq D (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros Hp. destruct P; [apply cong_Hc | apply cong_He; apply hp_erase; exact Hp]. Qed.

Lemma idj_open_ty D P F k : haspred D Pe -> isty D F k -> isty D (topen P k F) k.
Proof. intros Hp Hi. apply decode, ty_openform, ty_wkr, isty_code_e; assumption. Qed.

Lemma idj_box_ty D P F a k : typ D a F k -> typ D (tbox P a) (topen P k F) k.
Proof. intros H. apply ty_box, ty_wkr, H. Qed.

Lemma idj_unbox_ty D P F x k : haspred D Pe -> isty D F k -> typ D x (topen P k F) k -> typ D (tunbox P x) F k.
Proof. intros Hp Hi Hx. exact (ty_unbox _ _ _ _ _ Hx (haspred_any _ P Hp) Hi). Qed.

Lemma idj_unbox_box D P F k PA a : LRl (rank k) D F k PA -> pTm PA a -> pTmEq PA (tunbox P (tbox P a)) a.
Proof.
  intros X ha. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi). pose proof (LRl_escTm _ _ _ _ _ _ X ha) as ta.
  assert (red : redTm D (tunbox P (tbox P a)) a F k).
  { unfold redTm. splits.
    - eapply reds_step; [apply r_unboxbeta | apply reds_refl].
    - exact (idj_unbox_ty _ _ _ _ _ Hp Hi (idj_box_ty _ _ _ _ _ ta)).
    - exact ta.
    - exact (open_beta _ _ _ _ _ ta (haspred_any _ P Hp)). }
  exact (proj2 (LRl_antired _ _ _ _ _ X _ _ red ha)).
Qed.

Lemma idj_open_LR D P k F PA : LRl (rank k) D F k PA ->
  exists PO, LRl (rank k) D (topen P k F) k PO /\ (rel k -> PO = openPack D (topen P k F) k PA k P F).
Proof.
  intros X. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & Hi). pose proof (idj_open_ty _ P _ _ Hp Hi) as Hio.
  destruct (notP_dec k) as [Hk|Hk].
  - exists (openPack D (topen P k F) k PA k P F). split; [|reflexivity].
    exact (LRl_open _ D (topen P k F) k P k F PA Hw Hp Hk (redTy_refl _ _ _ Hio) (kle_refl _) X).
  - subst k. exists (propPack D (topen P kP F) kP). split; [apply LRl_prop; assumption | intros []].
Qed.

Lemma idj_unbox_rel D P k F PA PO x y : LRl (rank k) D F k PA -> LRl (rank k) D (topen P k F) k PO ->
  pTmEq PO x y -> pTmEq PA (tunbox P x) (tunbox P y).
Proof.
  intros XA XO H. destruct (LRl_wf _ _ _ _ _ XA) as (Hw & Hp & Hi).
  destruct (rel_dec k) as [Hr|Hr].
  - destruct (idj_open_LR D P k F PA XA) as [PO' (XO' & EPO)]. specialize (EPO Hr). subst PO'.
    pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XO XO' H) as H'. cbn [pTmEq openPack] in H'.
    destruct H' as (_ & _ & _ & Hr'). destruct (Hr' Hr) as (_ & _ & Hu). exact Hu.
  - destruct (elem_at _ _ _ _ _ _ _ XO H) as (tx & ty & txy & _).
    apply (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr XA (idj_unbox_ty _ _ _ _ _ Hp Hi tx) (idj_unbox_ty _ _ _ _ _ Hp Hi ty)).
    exact (cong_unbox _ _ _ _ _ _ txy (haspred_any _ P Hp) Hi).
Qed.

Lemma idj_box_in D P k F PA PO a : LRl (rank k) D F k PA -> LRl (rank k) D (topen P k F) k PO ->
  pTm PA a -> pTmEq PO (tbox P a) (tbox P a).
Proof.
  intros XA XO ha. pose proof (LRl_escTm _ _ _ _ _ _ XA ha) as ta. pose proof (idj_box_ty _ P _ _ _ ta) as Tb.
  destruct (rel_dec k) as [Hr|Hr].
  - destruct (idj_open_LR D P k F PA XA) as [PO' (XO' & EPO)]. specialize (EPO Hr). subst PO'.
    apply (pTmEq_irr _ _ _ _ _ _ _ _ XO' XO). cbn [pTmEq openPack].
    splits; [exact Tb | exact Tb | apply eq_refl'; exact Tb |]. intros _.
    splits; [exact (wnf_whnf _ _ _ _ _ (redTm_refl _ _ _ _ Tb) I) | exact (wnf_whnf _ _ _ _ _ (redTm_refl _ _ _ _ Tb) I) |].
    pose proof (idj_unbox_box _ P _ _ _ _ XA ha) as Hu.
    exact (LRl_tmrefl _ _ _ _ _ _ XA (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Hu))).
  - exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr XO Tb Tb (eq_refl' _ _ _ _ Tb)).
Qed.

(** [H] on a reflexivity: a derived conversion. *)
Lemma idj_H_red D P A a b x k : haspred D Pe -> isty (elock Mflat :: D) A k ->
  typ (elock Mflat :: D) a A k -> typ (elock Mflat :: D) b A k ->
  typ D x (tflat k (topen P k A)) k ->
  tmeq D (tfint (tbox P a)) x (tflat k (topen P k A)) k -> tmeq D (tfint (tbox P b)) x (tflat k (topen P k A)) k ->
  tmeq D (tfint a) (tfint b) (tflat k A) k ->
  tmeq D (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Hp HiA ta tb tx Hax Hbx Eab.
  pose proof (flat_isty _ _ _ Hp HiA) as HiF.
  pose proof (flat_isty _ _ _ Hp (idj_open_ty _ P _ _ (hp_flat _ Hp) HiA)) as HiFO.
  pose proof (isty_code_e _ _ _ Hp HiF) as TF. pose proof (isty_code_e _ _ _ Hp HiFO) as TFO.
  pose proof (ty_fint _ _ _ _ HiA ta) as tfa.
  assert (Tr : typ D (trefl k x) (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k))).
  { eapply ty_conv; [exact (ty_refl _ _ _ _ HiFO tx)|]. apply tyeq_decode, cong_id;
      [apply eq_refl'; exact TFO | apply Typing.eq_sym; exact Hax | apply Typing.eq_sym; exact Hbx]. }
  apply H_beta_refl; [exact ta | exact (idj_ty_H _ _ _ _ _ _ _ Hp HiA ta tb Tr) |].
  eapply ty_conv; [exact (ty_refl _ _ _ _ HiF tfa)|]. apply tyeq_decode, cong_id;
    [apply eq_refl'; exact TF | apply eq_refl'; exact tfa | exact Eab].
Qed.

(** The endpoints of a path between boxed endpoints are reducibly equal. *)
Lemma idj_fint_endpoints D P k A PA PF PO PFO a b : wf D -> haspred D Pe ->
  LRl (rank k) (elock Mflat :: D) A k PA -> LRl (rank k) D (tflat k A) k PF ->
  LRl (rank k) (elock Mflat :: D) (topen P k A) k PO -> LRl (rank k) D (tflat k (topen P k A)) k PFO ->
  pTm PA a -> pTm PA b -> pTmEq PFO (tfint (tbox P a)) (tfint (tbox P b)) -> pTmEq PF (tfint a) (tfint b).
Proof.
  intros Hw Hp XA XF XO XFO ha hb H.
  destruct (rel_dec k) as [Hr|Hr].
  - apply (fint_in _ _ _ _ _ _ _ Hw Hp XA XF).
    pose proof (fint_out _ _ _ _ _ _ _ Hr Hw Hp XO XFO H) as Hbox.
    pose proof (idj_unbox_rel _ _ _ _ _ _ _ _ XA XO Hbox) as Hu.
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ XA (LRl_tmsym _ _ _ _ _ _ _ XA (idj_unbox_box _ P _ _ _ _ XA ha))
             (LRl_tmtrans _ _ _ _ _ _ _ _ XA Hu (idj_unbox_box _ P _ _ _ _ XA hb))).
  - pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
    pose proof (ty_fint _ _ _ _ HiA (LRl_escTm _ _ _ _ _ _ XA ha)) as T1.
    pose proof (ty_fint _ _ _ _ HiA (LRl_escTm _ _ _ _ _ _ XA hb)) as T2.
    exact (LRl_nonrel_tmeq _ _ _ _ _ _ _ Hr XF T1 T2 (nonrel_irr _ _ _ _ _ Hr Hp (flat_isty _ _ _ Hp HiA) T1 T2)).
Qed.

Lemma idj_cong_H_core G P A a a' b e e' k : VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k ->
  VTmEq (elock Mflat :: G) a a' A k ->
  VTmEq G e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  VTmEq G (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va Vb Vaa Ve. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  vstart. cbn [subst].
  pose proof (wf_flat _ Hw) as Hwf. pose proof (hp_flat _ Hp) as Hpf.
  pose proof (VSubEq_flat _ _ _ _ Hw Hp V) as Vf. pose proof (VSubEq_refl_r _ _ _ _ Vf) as Vfr.
  destruct (VA _ s s' Hwf Hpf Vf) as [PA (XA & EA)].
  destruct (VA _ s' s' Hwf Hpf Vfr) as [PAr (XAr & _)].
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hwf Hpf Vf (le_n _) XA) as Haa.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vb Hwf Hpf Vf (le_n _) XA) as Hbb.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Vaa Hwf Hpf Vf (le_n _) XA) as Haa'.
  destruct (elem_at _ _ _ _ _ _ _ XA Haa) as (ta & _ & _ & ha & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Hbb) as (tb & _ & _ & hb & _).
  destruct (elem_at _ _ _ _ _ _ _ XA Haa') as (_ & ta' & taa' & _ & ha').
  (* the flat pack of the result *)
  destruct (flat_LR_any _ _ _ _ Hw Hp XA) as [PF XF].
  destruct (flat_LR_any _ _ _ _ Hw Hp XAr) as [PFr XFr].
  pose proof (flat_eq _ _ _ _ _ _ _ Hw Hp XA XAr EA XF) as EF.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XA XF Haa) as HFa.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XA XF Hbb) as HFb.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XA XF Haa') as HFaa'.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XA XF (LRl_tmrefl _ _ _ _ _ _ XA ha)) as HFa0.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XA XF (LRl_tmrefl _ _ _ _ _ _ XA hb)) as HFb0.
  destruct (idj_id_LR _ _ _ _ _ _ XF (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XF HFa0))
              (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XF HFb0))) as [Qa (Za & Yt & EQa)].
  exists (idPack D (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)) Qa k
            (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))).
  splits; [exact Yt | exact (idj_id_eq _ _ _ _ _ _ _ _ _ _ _ XF XFr EF HFa HFb EQa) |].
  (* the pack of the path *)
  destruct (idj_open_LR _ P k (subst s A) PA XA) as [PO (XO & _)].
  destruct (flat_LR_any _ _ _ _ Hw Hp XO) as [PFO XFO].
  pose proof (idj_box_in _ P _ _ _ _ _ XA XO ha) as hba. pose proof (idj_box_in _ P _ _ _ _ _ XA XO hb) as hbb.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XO XFO hba) as hfba.
  pose proof (fint_in _ _ _ _ _ _ _ Hw Hp XO XFO hbb) as hfbb.
  destruct (idj_id_LR _ _ _ _ _ _ XFO (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XFO hfba))
              (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ XFO hfbb))) as [QO (ZO & YO & EQO)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Ve Hw Hp V (le_n _) YO) as Hee.
  destruct (elem_at _ _ _ _ _ _ _ YO Hee) as (Te & Te' & Tee' & _).
  pose proof (idj_open_ty _ P _ _ Hpf HiA) as HiO.
  pose proof (flat_isty _ _ _ Hp HiA) as HiF. pose proof (flat_isty _ _ _ Hp HiO) as HiFO.
  pose proof (isty_code_e _ _ _ Hp HiF) as TF. pose proof (isty_code_e _ _ _ Hp HiFO) as TFO.
  pose proof (ty_fint _ _ _ _ HiO (idj_box_ty _ P _ _ _ tb)) as tfbb.
  pose proof (ty_fint _ _ _ _ HiA tb) as tfb.
  (* [e'] also has the type with the endpoint [a'] *)
  assert (Ebox : tmeq D (tfint (tbox P (subst s a))) (tfint (tbox P (subst s' a'))) (tflat k (topen P k (subst s A))) k)
    by (apply cong_fint; [exact HiO | apply cong_box, eq_wkr, taa']).
  assert (EIa' : tyeq D (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a))) (tfint (tbox P (subst s b))))
                   (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s' a'))) (tfint (tbox P (subst s b))))
                   (kT (lvl k)))
    by (apply tyeq_decode, cong_id; [apply eq_refl'; exact TFO | exact Ebox | apply eq_refl'; exact tfbb]).
  assert (EIa : tyeq D (tid k (tflat k (subst s A)) (tfint (subst s' a')) (tfint (subst s b)))
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)))
    by (apply tyeq_decode, cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym, cong_fint; [exact HiA | exact taa'] |
                                     apply eq_refl'; exact tfb]).
  assert (tyH' : forall w, typ D w (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a)))
                                   (tfint (tbox P (subst s b)))) (kT (lvl k)) ->
                 typ D (tH P k (subst s' a') w) (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { intros w Tw. eapply ty_conv; [| exact EIa]. apply idj_ty_H; [exact Hp | exact HiA | exact ta' | exact tb |].
    eapply ty_conv; [exact Tw | exact EIa']. }
  assert (congH : forall w w', tmeq D w w' (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a)))
                                          (tfint (tbox P (subst s b)))) (kT (lvl k)) ->
                  tmeq D (tH P k (subst s a) w) (tH P k (subst s' a') w')
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)))
    by (intros w w' Hw'; exact (idj_cong_H _ _ _ _ _ _ _ _ _ Hp HiA ta tb taa' Hw')).
  assert (congHl : forall w w', tmeq D w w' (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a)))
                                           (tfint (tbox P (subst s b)))) (kT (lvl k)) ->
                  tmeq D (tH P k (subst s a) w) (tH P k (subst s a) w')
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)))
    by (intros w w' Hw'; exact (idj_cong_H _ _ _ _ _ _ _ _ _ Hp HiA ta tb (eq_refl' _ _ _ _ ta) Hw')).
  assert (congHr : forall w w', tmeq D w w' (tid k (tflat k (topen P k (subst s A))) (tfint (tbox P (subst s a)))
                                           (tfint (tbox P (subst s b)))) (kT (lvl k)) ->
                  tmeq D (tH P k (subst s' a') w) (tH P k (subst s' a') w')
                    (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { intros w w' Hw'. eapply eq_conv; [| exact EIa].
    exact (idj_cong_H _ _ _ _ _ _ _ _ _ Hp HiA ta' tb (eq_refl' _ _ _ _ ta') (eq_conv _ _ _ _ _ _ Hw' EIa')). }
  pose proof (idj_ty_H _ _ _ _ _ _ _ Hp HiA ta tb Te) as TH.
  pose proof (tyH' _ Te') as TH'.
  pose proof (LRl_antired _ _ _ _ _ Yt) as AR.
  pose proof Hee as Hee'. cbn [pTmEq idPack] in Hee'. destruct Hee' as (_ & _ & _ & Hrel).
  destruct (Hrel I) as [wp [wq ((Sp & _ & Twp & Tewp) & (Sq & _ & Twq & Tewq) & [Hrf | [Np Nq]])]].
  2: {
    pose proof (refl_ne _ _ _ _ _ _ _ Yt (idj_ty_H _ _ _ _ _ _ _ Hp HiA ta tb Twp) (tyH' _ Twq)
                  (idj_ne_H _ _ _ _ Np) (idj_ne_H _ _ _ _ Nq)
                  (congH _ _ (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ Tewp) (Typing.eq_trans _ _ _ _ _ _ Tee' Tewq))))
      as Hn.
    destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ Yt Hn) as [hn1 hn2].
    assert (redL : redTm D (tH P k (subst s a) (subst s e)) (tH P k (subst s a) wp)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTm. splits; [apply idj_reds_H; exact Sp | exact TH | exact (idj_ty_H _ _ _ _ _ _ _ Hp HiA ta tb Twp) |].
      exact (congHl _ _ Tewp). }
    assert (redR : redTm D (tH P k (subst s' a') (subst s' e')) (tH P k (subst s' a') wq)
                     (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
    { unfold redTm. splits; [apply idj_reds_H; exact Sq | exact TH' | exact (tyH' _ Twq) |].
      exact (congHr _ _ Tewq). }
    destruct (AR _ _ redL hn1) as [_ H1]. destruct (AR _ _ redR hn2) as [_ H2].
    exact (LRl_tmtrans _ _ _ _ _ _ _ _ Yt H1 (LRl_tmtrans _ _ _ _ _ _ _ _ Yt Hn (LRl_tmsym _ _ _ _ _ _ _ Yt H2))). }
  destruct Hrf as [x [y (-> & -> & Hxy & Hax & Hbx & Hay & Hby)]].
  pose proof (PE_tmeq2 _ _ _ _ EQO Hax) as Hax'. pose proof (PE_tmeq2 _ _ _ _ EQO Hbx) as Hbx'.
  pose proof (PE_tmeq2 _ _ _ _ EQO Hay) as Hay'. pose proof (PE_tmeq2 _ _ _ _ EQO Hby) as Hby'.
  destruct (elem_at _ _ _ _ _ _ _ XFO Hax') as (_ & tx & tax & _).
  destruct (elem_at _ _ _ _ _ _ _ XFO Hbx') as (_ & _ & tbx & _).
  destruct (elem_at _ _ _ _ _ _ _ XFO Hay') as (_ & ty & tay & _).
  destruct (elem_at _ _ _ _ _ _ _ XFO Hby') as (_ & _ & tby & _).
  (* the endpoints are reducibly equal *)
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XFO Hax' (LRl_tmsym _ _ _ _ _ _ _ XFO Hbx')) as Hfab.
  pose proof (idj_fint_endpoints _ _ _ _ _ _ _ _ _ _ Hw Hp XA XF XO XFO ha hb Hfab) as Hab.
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ XF (LRl_tmsym _ _ _ _ _ _ _ XF HFaa') Hab) as Ha'b.
  destruct (elem_at _ _ _ _ _ _ _ XF Hab) as (_ & _ & tab & _).
  destruct (elem_at _ _ _ _ _ _ _ XF Ha'b) as (_ & _ & ta'b & _).
  pose proof (ty_fint _ _ _ _ HiA ta) as tfa. pose proof (ty_fint _ _ _ _ HiA ta') as tfa'.
  pose proof (cong_fint _ _ _ _ _ HiA taa') as tfaa'.
  assert (EIr : forall z, tmeq D (tfint (subst s a)) z (tflat k (subst s A)) k ->
                tyeq D (tid k (tflat k (subst s A)) z z)
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { intros z Hz. apply tyeq_decode, cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym; exact Hz |].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact Hz | exact tab]. }
  pose proof (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HiF tfa) (EIr _ (eq_refl' _ _ _ _ tfa))) as Tra.
  pose proof (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HiF tfa') (EIr _ tfaa')) as Tra'.
  assert (HR : pTmEq (idPack D (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k)) Qa k
                        (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b)))
                 (trefl k (tfint (subst s a))) (trefl k (tfint (subst s' a')))).
  { cbn [pTmEq idPack]. splits; [exact Tra | exact Tra' |
      exact (eq_conv _ _ _ _ _ _ (cong_refl _ _ _ _ _ HiF tfaa') (EIr _ (eq_refl' _ _ _ _ tfa))) |].
    intros _. exists (trefl k (tfint (subst s a))), (trefl k (tfint (subst s' a'))).
    splits; [apply redTm_refl; exact Tra | apply redTm_refl; exact Tra' |].
    left. exists (tfint (subst s a)), (tfint (subst s' a')). splits; try reflexivity; apply (PE_tmeq1 _ _ _ _ EQa);
      first [exact HFaa' | exact HFa0 | exact (LRl_tmsym _ _ _ _ _ _ _ XF Hab)
            | exact (LRl_tmsym _ _ _ _ _ _ _ XF Ha'b)]. }
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ Yt HR) as [hr1 hr2].
  assert (redL : redTm D (tH P k (subst s a) (subst s e)) (trefl k (tfint (subst s a)))
                   (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idj_reds_H; exact Sp | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
    - exact TH.
    - exact Tra.
    - eapply Typing.eq_trans; [exact (congHl _ _ Tewp)|].
      exact (idj_H_red _ _ _ _ _ _ _ Hp HiA ta tb tx tax tbx tab). }
  assert (redR : redTm D (tH P k (subst s' a') (subst s' e')) (trefl k (tfint (subst s' a')))
                   (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s b))) (kT (lvl k))).
  { unfold redTm. splits.
    - eapply reds_trans; [apply idj_reds_H; exact Sq | eapply reds_step; [apply r_Hbeta | apply reds_refl]].
    - exact TH'.
    - exact Tra'.
    - eapply Typing.eq_trans; [exact (congHr _ _ Tewq)|].
      assert (tay' : tmeq D (tfint (tbox P (subst s' a'))) y (tflat k (topen P k (subst s A))) k)
        by (eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ebox | exact tay]).
      eapply eq_conv; [exact (idj_H_red _ _ _ _ _ _ _ Hp HiA ta' tb ty tay' tby ta'b)|].
      apply tyeq_decode, cong_id; [apply eq_refl'; exact TF | apply Typing.eq_sym; exact tfaa' | apply eq_refl'; exact tfb]. }
  destruct (AR _ _ redL hr1) as [_ H1]. destruct (AR _ _ redR hr2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ Yt H1 (LRl_tmtrans _ _ _ _ _ _ _ _ Yt HR (LRl_tmsym _ _ _ _ _ _ _ Yt H2))).
Qed.

(** The premises under the [♭]-lock are valid exactly when they are valid
    in the context itself ([VSubEq] is transparent on locks). *)

Lemma f_cong_Hc G A a a' b e e' k : VTy (elock Mflat :: G) A k ->
  VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k -> VTmEq (elock Mflat :: G) a a' A k ->
  VTmEq G e e' (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  VTmEq G (tH Pc k a e) (tH Pc k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ Va Vb Vaa Ve. exact (idj_cong_H_core G Pc A a a' b e e' k Va Vb Vaa Ve). Qed.

Lemma f_cong_He G A a a' b e e' k : haspred G Pc -> VTy (elock Mflat :: G) A k ->
  VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k -> VTmEq (elock Mflat :: G) a a' A k ->
  VTmEq G e e' (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  VTmEq G (tH Pe k a e) (tH Pe k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ _ Va Vb Vaa Ve. exact (idj_cong_H_core G Pe A a a' b e e' k Va Vb Vaa Ve). Qed.

Lemma f_Hc G A a b e k : VTy (elock Mflat :: G) A k ->
  VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k ->
  VTm G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  VTm G (tH Pc k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ Va Vb Ve. exact (idj_cong_H_core G Pc A a a b e e k Va Vb Va Ve). Qed.

Lemma f_He G A a b e k : haspred G Pc -> VTy (elock Mflat :: G) A k ->
  VTm (elock Mflat :: G) a A k -> VTm (elock Mflat :: G) b A k ->
  VTm G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  VTm G (tH Pe k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros _ _ Va Vb Ve. exact (idj_cong_H_core G Pe A a a b e e k Va Vb Va Ve). Qed.

Lemma f_H_beta G P A a k : VTm (elock Mflat :: G) a A k ->
  VTm G (tH P k a (trefl k (tfint (tbox P a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
  VTmEq G (tH P k a (trefl k (tfint (tbox P a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)).
Proof.
  intros Va VH. pose proof (VTm_VTy _ _ _ _ _ Va) as VA.
  pose proof (f_refl _ _ _ _ (VTy_flat _ _ _ VA) (f_fint _ _ _ _ VA Va)) as Vr.
  vstart. destruct (VH D s s' Hw Hp V) as [P0 (X0 & E0 & HH)].
  destruct (Vr D s s' Hw Hp V) as [P1 (X1 & _ & HR)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 X0 HR) as HR0.
  exists P0. splits; [exact X0 | exact E0 |].
  cbn [subst] in X0, HH, HR0 |- *.
  pose proof (VSubEq_flat _ _ _ _ Hw Hp (VSubEq_refl_l _ _ _ _ V)) as Vl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va (wf_flat _ Hw) (hp_flat _ Hp) Vl) as (ta & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HH) as (TH & _).
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HR0) as [h0 _].
  assert (red : redTm D (tH P k (subst s a) (trefl k (tfint (tbox P (subst s a))))) (trefl k (tfint (subst s a)))
                  (tid k (tflat k (subst s A)) (tfint (subst s a)) (tfint (subst s a))) (kT (lvl k))).
  { unfold redTm. splits.
    - eapply reds_step; [apply r_Hbeta | apply reds_refl].
    - exact TH.
    - exact (LRl_escTm _ _ _ _ _ _ X0 h0).
    - exact (H_beta _ _ _ _ _ ta TH). }
  pose proof (LRl_antired _ _ _ _ _ X0 _ _ red h0) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 HR0).
Qed.

Lemma f_H_beta_refl G P A a b x k : VTm (elock Mflat :: G) a A k ->
  VTm G (tH P k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTm G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
  VTmEq G (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof.
  intros Va VH Vr.
  vstart. destruct (VH D s s' Hw Hp V) as [P0 (X0 & E0 & HH)].
  destruct (Vr D s s' Hw Hp V) as [P1 (X1 & _ & HR)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 X0 HR) as HR0.
  exists P0. splits; [exact X0 | exact E0 |].
  destruct (elem_at _ _ _ _ _ _ _ X0 HH) as (TH & _).
  destruct (elem_at _ _ _ _ _ _ _ X0 HR0) as (Tr & _).
  pose proof (VSubEq_flat _ _ _ _ Hw Hp (VSubEq_refl_l _ _ _ _ V)) as Vl.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va (wf_flat _ Hw) (hp_flat _ Hp) Vl) as (ta & _).
  assert (red : redTm D (subst s (tH P k a (trefl k x))) (subst s (trefl k (tfint a)))
                  (subst s (tid k (tflat k A) (tfint a) (tfint b))) (kT (lvl k))).
  { unfold redTm. splits.
    - eapply reds_step; [apply r_Hbeta | apply reds_refl].
    - exact TH.
    - exact Tr.
    - cbn [subst] in TH, Tr |- *. exact (H_beta_refl _ _ _ _ _ _ _ ta TH Tr). }
  pose proof (LRl_antired _ _ _ _ _ X0 _ _ red (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 HR0))) as [_ H1].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 HR0).
Qed.
