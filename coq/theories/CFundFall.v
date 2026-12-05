(** * Phase c, fundamental lemma: [∀]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReReflect NLReWk NValid NFund0 NFund1 NFund3 NFund9 NFundMain NNfESound MLReProps MLReWk
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid CFund0.

(** ** Generic helpers *)

(** Relations at sort [ℙ] are typing and [Prop-Irr]. *)
Lemma fall_prop D T P t u : LRC D T kP P -> typ D t T kP -> typ D u T kP -> pTmEq P t u.
Proof.
  intros X Ht Hu. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & HT).
  apply (PE_tmeq2 _ _ _ _ (inv_propC _ _ _ _ X eq_refl)). cbn. unfold irrTmEq.
  split; [exact Ht|]. split; [exact Hu|]. apply prop_irr; assumption.
Qed.

Section ElimOk2.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G Pc) (Hw : wf G) (Hk : notP k).

  Lemma fall_elimOk2 i kB F Gc D r (w : wren D r G) a b : redTy G A (tfall i kB F Gc) k ->
    typ D a (ren r F) (kG i) -> typ D b (ren r F) (kG i) -> elimOk2 A k (tinst kB) Gc kB D r a b.
  Proof.
    intros R Ha Hb. destruct (inv_fall_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_fall_c _ HpD _ _ _ _ HFD HBD) as HS.
    assert (Eab : tyeq D (codT Gc r b) (codT Gc r a) kB).
    { apply (codT_eq_e _ Hp _ _ w _ _ _ _ _ _ HF HB).
      exact (ghost_irr _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HFD) (e_typ _ _ _ _ Hb) (e_typ _ _ _ _ Ha)). }
    unfold elimOk2, codT in *. intros f Hf. pose proof (tm_down _ _ _ _ _ _ RD Hkle HS Hf) as Hf'.
    split.
    - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf' Hb HBD) Eab).
    - exact (fall_irr _ _ _ _ _ _ _ _ HpD Hf' HBD Ha Hb).
  Qed.
End ElimOk2.

Section AtWorld.
  Variables (D : ctx) (i : nat) (k : kind) (F B : tm) (P : Pack).
  Hypothesis Hk : notP (kpi (kG i) k).
  Hypothesis X : LRC D (tfall i k F B) (kpi (kG i) k) P.

  Let T := tfall i k F B.
  Let K := kpi (kG i) k.

  Lemma fall_inv : exists PF PG,
      (forall E r (w : wren E r D), LRC E (ren r F) (kG i) (PF E r w)) /\
      (forall E r (w : wren E r D) a (h : pTm (PF E r w) a), LRC E (inst1 (ren (upr r) B) a) k (PG E r w a h)) /\
      PackEq P (mkPack (fun C => binderEqC D T K PF PG C (tfall i k))
                       (funTmC D T K PF PG (tinst k) B k True)
                       (funTmEqC D T K PF PG (tinst k) B k True)).
  Proof.
    destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & HT).
    destruct (inv_fallC _ _ _ _ X _ _ _ _ Hk (redTy_refl _ _ _ HT)) as (PF & PG & XF & XG & _ & E).
    exists PF, PG. split; [exact XF|]. split; [exact XG | exact E].
  Qed.

  (** Applications of related functions to arguments in the domain. *)
  Lemma fall_app f g a b QA Q : pTmEq P f g -> LRC D F (kG i) QA -> pTm QA a -> pTm QA b ->
    LRC D (inst1 B a) k Q -> pTmEq Q (tinst k f a) (tinst k g b).
  Proof.
    intros Hfg XA Ha Hb XQ. destruct (LRC_wf _ _ _ _ X) as (Hw & Hp & HT).
    destruct fall_inv as (PF & PG & XF & XG & E).
    pose proof (PE_tmeq1 _ _ _ _ E Hfg) as H. cbn in H. destruct H as (Hf & (Tg & Hg2 & Hg3) & _ & H4).
    pose (wid := wren_id _ Hw).
    pose proof (XF _ _ wid) as XF0. rewrite ren_id in XF0.
    pose proof (LRC_irrel _ _ _ _ XA _ XF0) as EA.
    assert (ha : pTm (PF D _ wid) a) by exact (PE_tm1 _ _ _ EA Ha).
    assert (hb : pTm (PF D _ wid) b) by exact (PE_tm1 _ _ _ EA Hb).
    pose proof (redTy_refl _ _ _ HT) as R.
    assert (Ta : typ D a (ren (fun n => n) F) (kG i)) by (rewrite ren_id; exact (LRC_pTm _ _ _ _ _ XA Ha)).
    assert (Tb : typ D b (ren (fun n => n) F) (kG i)) by (rewrite ren_id; exact (LRC_pTm _ _ _ _ _ XA Hb)).
    pose proof (elimOk_fall_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ R wid Ta) as Eok.
    pose proof (fall_elimOk2 _ _ _ Hp Hw Hk _ _ _ _ _ _ wid _ _ R Ta Tb) as Eok2.
    pose proof (H4 _ _ wid _ ha Eok) as H1. pose proof (Hg3 _ _ wid _ _ ha hb (or_introl I) Eok Eok2) as H2.
    pose proof (XG _ _ wid _ ha) as XG0.
    pose proof (LRC_tmtrans _ _ _ _ _ _ _ XG0 H1 H2) as H3.
    rewrite ren_upr_id' in XG0. rewrite !ren_id in H3.
    exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ XG0 _ XQ) H3).
  Qed.

  (** Elements: typed, with applications related at all arguments of the domain. *)
  Definition fall_self (f : tm) : Prop :=
    forall E r (w : wren E r D) a c QA Q, LRC E (ren r F) (kG i) QA -> pTm QA a -> pTm QA c ->
      LRC E (inst1 (ren (upr r) B) a) k Q -> pTmEq Q (tinst k (ren r f) a) (tinst k (ren r f) c).

  Definition fall_cross (f g : tm) : Prop :=
    forall E r (w : wren E r D) a QA Q, LRC E (ren r F) (kG i) QA -> pTm QA a ->
      LRC E (inst1 (ren (upr r) B) a) k Q -> pTmEq Q (tinst k (ren r f) a) (tinst k (ren r g) a).

  Lemma fall_intro1 f : typ D f T K -> fall_self f -> pTm P f.
  Proof.
    intros Tf Hs. destruct fall_inv as (PF & PG & XF & XG & E).
    apply (PE_tm2 _ _ _ E). cbn. split; [exact Tf|]. split.
    - intros E0 r w a h _. pose proof (Hs E0 r w a a _ _ (XF _ _ w) h h (XG _ _ w _ h)) as H.
      exact (proj1 (LRC_pTmEq_pTm _ _ _ _ (XG _ _ w _ h) _ _ H)).
    - intros E0 r w a b h hb _ _ _. exact (Hs E0 r w a b _ _ (XF _ _ w) h hb (XG _ _ w _ h)).
  Qed.

  Lemma fall_intro2 f g : pTm P f -> pTm P g -> tmeq D f g T K -> fall_cross f g -> pTmEq P f g.
  Proof.
    intros Hf Hg Tfg Hc. destruct fall_inv as (PF & PG & XF & XG & E).
    apply (PE_tmeq2 _ _ _ _ E). pose proof (PE_tm1 _ _ _ E Hf) as Hf'. pose proof (PE_tm1 _ _ _ E Hg) as Hg'.
    cbn in *. split; [exact Hf'|]. split; [exact Hg'|]. split; [exact Tfg|].
    intros E0 r w a h _. exact (Hc E0 r w a _ _ (XF _ _ w) h (XG _ _ w _ h)).
  Qed.

End AtWorld.

(** ** Substitutions under binders, with a convertible domain *)

Lemma fall_up' G A kA D s s' F' : isty G A kA -> wf D -> haspred D Pc -> VSubEqC D s s' G ->
  isty D F' kA -> tyeq D F' (subst s A) kA -> VSubEqC (evar F' kA :: D) (ups s) (ups s') (evar A kA :: G).
Proof.
  intros HA Hw Hp V HF EF. assert (Hw1 : wf (evar F' kA :: D)) by (constructor; assumption).
  pose proof (wren_wk1 _ _ _ Hw1) as w. pose proof (wren_hpc _ _ _ _ w Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HF HF) as HF1.
  destruct (packability _ _ _ Hp1 HF1) as [P0 X0].
  assert (H0 : pTm P0 (tvar 0)) by (apply (LRC_var _ _ _ _ X0); constructor).
  pose proof (proj1 (subst_isty_c _ _ _ Hw1 Hp1 _ _ _ HA (VSubEqC_wk _ _ _ _ _ _ w V))) as HAs.
  destruct (packability _ _ _ Hp1 HAs) as [P X]. rewrite <- ren_subst in X.
  assert (E0 : pEq P0 (ren S (subst s A))) by (apply (LRC_pEq_complete _ _ _ _ X0); exact (tyeq_wk _ _ _ _ _ _ EF HF)).
  pose proof (LRC_conv _ _ _ _ _ _ X0 X E0) as PE.
  exact (VSubEqC_kripke1 _ _ _ _ _ _ _ _ _ _ HA Hw Hp V w X (PE_tm1 _ _ _ PE H0)).
Qed.

Definition fall_irrctx (G : ctx) (A : tm) (i : nat) : ctx := erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G.

(** The irrelevance premise of [Λ] at a world. *)
Lemma fall_irr_at G A b B i k D s X : isty G A (kG i) -> ~ haspred G Pe ->
  VTmEqC (fall_irrctx G A i) (wk b) (ren (upr S) b) (wk B) k ->
  wf D -> haspred D Pc -> VSubEqC D s s G -> isty D X (kG i) -> tyeq D X (subst s A) (kG i) ->
  tmeq (fall_irrctx D X i) (wk (subst (ups s) b)) (ren (upr S) (subst (ups s) b)) (wk (subst (ups s) B)) k.
Proof.
  intros HA Hn Vi Hw Hp V HX EX.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V HX EX) as W1.
  assert (Hw1 : wf (evar X (kG i) :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (isty_wk _ _ _ _ _ HX HX) as HX1.
  assert (EX1 : tyeq (evar X (kG i) :: D) (wk X) (subst (ups s) (wk A)) (kG i))
    by (rewrite subst_wk; exact (tyeq_wk _ _ _ _ _ _ EX HX)).
  pose proof (fall_up' _ _ _ _ _ _ _ (isty_wk _ _ _ _ _ HA HA) Hw1 Hp1 W1 HX1 EX1) as W2.
  assert (Hw2 : wf (evar (wk X) (kG i) :: evar X (kG i) :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw2) Hp1) as Hp2.
  assert (Hn2 : ~ haspred (fall_irrctx G A i) Pe) by (unfold fall_irrctx; apply notPe_restrc, notPe_var', notPe_var', Hn).
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Vi Hn2 Hw2 Hp2 (conj W2 Hp2)) as T.
  rewrite !subst_wk, <- ren_uprS_subst in T. apply eq_wkr. exact T.
Qed.

(** [Λ]-redexes reduce at phase c. *)
Lemma fall_Lbeta E F t Cod i k c T : isty E F (kG i) -> typ (evar F (kG i) :: E) t Cod k ->
  tmeq (fall_irrctx E F i) (wk t) (ren (upr S) t) (wk Cod) k ->
  isty (evar F (kG i) :: E) Cod k -> typ E c F (kG i) -> tyeq E (inst1 Cod c) T k ->
  redTmC E (tinst k (tLam k F t) c) (inst1 t c) T k.
Proof.
  intros HF Ht Hirr HC Hc HT. unfold redTmC. split; [|split; [|split]].
  - eapply reds_step; [apply r_ibeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ (ty_Lam_adm _ _ _ _ _ _ HF Ht Hirr) Hc HC) HT).
  - exact (ty_conv _ _ _ _ _ (ty_subst _ _ _ _ _ _ _ Ht Hc) HT).
  - exact (eq_conv _ _ _ _ _ _ (fall_beta_adm _ _ _ _ _ _ _ HF Ht Hirr Hc) HT).
Qed.

(** Moving a pack along a type equality at the base world. *)
Lemma fall_move_pack D E r Y Z kk QA : haspred D Pc -> wren E r D -> LRC E (ren r Y) kk QA -> tyeq D Y Z kk ->
  exists QZ, LRC E (ren r Z) kk QZ /\ PackEq QA QZ.
Proof.
  intros Hp w XA EYZ. pose proof (ren_tyeq _ _ _ _ _ _ EYZ w) as EZ.
  pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  destruct (packability _ _ _ HpE (proj2 (c_tyeq_isty _ _ _ _ HpE EZ))) as [QZ XZ].
  exists QZ. split; [exact XZ|]. exact (LRC_conv _ _ _ _ _ _ XA XZ (LRC_pEq_complete _ _ _ _ XA _ EZ)).
Qed.

(** The body of a [Λ] at a world, with a convertible domain. *)
Lemma fall_body_at G A b1 b2 B i k D s1 s2 F1 : isty G A (kG i) -> ~ haspred G Pe ->
  VTmEqC (evar A (kG i) :: G) b1 b2 B k -> VTmEqC (fall_irrctx G A i) (wk b1) (ren (upr S) b1) (wk B) k ->
  wf D -> haspred D Pc -> VSubEqC D s1 s2 G -> isty D F1 (kG i) -> tyeq D F1 (subst s1 A) (kG i) ->
  typ (evar F1 (kG i) :: D) (subst (ups s1) b1) (subst (ups s1) B) k /\
  isty (evar F1 (kG i) :: D) (subst (ups s1) B) k /\
  tmeq (fall_irrctx D F1 i) (wk (subst (ups s1) b1)) (ren (upr S) (subst (ups s1) b1)) (wk (subst (ups s1) B)) k.
Proof.
  intros HA Hn Vb Vi Hw Hp V HF EF. pose proof (VSubEqC_refl_l _ _ _ _ V) as V11.
  pose proof (fall_up' _ _ _ _ _ _ _ HA Hw Hp V11 HF EF) as W.
  assert (Hw1 : wf (evar F1 (kG i) :: D)) by (constructor; assumption).
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ (VTmEqC_refl_l _ _ _ _ _ Vb) (notPe_var' _ _ _ Hn) Hw1 Hp1 W) as Tb.
  split; [exact Tb|]. split; [exact (c_typ_isty _ _ _ _ Hp1 Tb)|].
  exact (fall_irr_at _ _ _ _ _ _ _ _ _ HA Hn Vi Hw Hp V11 HF EF).
Qed.

(** Applications of two [Λ]s at arguments of the domain. *)
Lemma fall_lam_pair G A B b1 b2 i k D s s1 s2 F1 F2 : isty G A (kG i) -> ~ haspred G Pe ->
  VTmEqC (evar A (kG i) :: G) b1 b2 B k ->
  VTmEqC (fall_irrctx G A i) (wk b1) (ren (upr S) b1) (wk B) k ->
  VTmEqC (fall_irrctx G A i) (wk b2) (ren (upr S) b2) (wk B) k ->
  wf D -> haspred D Pc -> VSubEqC D s s1 G -> VSubEqC D s1 s2 G ->
  isty D F1 (kG i) -> isty D F2 (kG i) -> tyeq D F1 (subst s A) (kG i) -> tyeq D F2 (subst s A) (kG i) ->
  forall E r (w : wren E r D) a c QA Q, LRC E (ren r (subst s A)) (kG i) QA -> pTm QA a -> pTm QA c ->
    LRC E (inst1 (ren (upr r) (subst (ups s) B)) a) k Q ->
    pTmEq Q (tinst k (ren r (tLam k F1 (subst (ups s1) b1))) a) (tinst k (ren r (tLam k F2 (subst (ups s2) b2))) c).
Proof.
  intros HA Hn Vb Vi1 Vi2 Hw Hp V01 V12 HF1 HF2 EF1 EF2 E r w a c QA Q XA Ha Hc XQ.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_hpc _ _ _ _ w Hp) as HpE.
  pose proof (notPe_var' _ A (kG i) Hn) as Hn1.
  assert (Hn2 : ~ haspred (fall_irrctx G A i) Pe) by (unfold fall_irrctx; apply notPe_restrc, notPe_var', notPe_var', Hn).
  pose proof (VSubEqC_refl_r _ _ _ _ Hp V01) as V11. pose proof (VSubEqC_refl_r _ _ _ _ Hp V12) as V22.
  pose proof (proj2 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V01)) as T01.
  pose proof (proj2 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V12)) as T12.
  pose proof (tyeq_trans _ _ _ _ _ T01 T12) as T02.
  destruct (fall_move_pack _ _ _ _ _ _ _ Hp w XA T01) as (QA1 & XA1 & EA1).
  destruct (fall_move_pack _ _ _ _ _ _ _ Hp w XA T02) as (QA2 & XA2 & EA2).
  pose proof (PE_tm1 _ _ _ EA1 Ha) as Ha1. pose proof (PE_tm1 _ _ _ EA2 Ha) as Ha2. pose proof (PE_tm1 _ _ _ EA2 Hc) as Hc2.
  (* (1) the two bodies at [a] *)
  pose proof (VSubEqC_kripke _ _ _ _ _ _ _ _ _ _ _ HA Hw Hp V12 w XA1 (LRC_tmrefl _ _ _ _ XA1 _ Ha1)) as VK1.
  destruct (Vb Hn1 E _ _ HwE HpE VK1) as [Q1 (X1 & E1 & H1)].
  (* (2) moving [a] to [c] in the second body *)
  pose proof (VSubEqC_kripke _ _ _ _ _ _ _ _ _ _ _ HA Hw Hp V22 w XA2 (LRC_tmrefl _ _ _ _ XA2 _ Ha2)) as VK2.
  assert (XA2' : LRC E (subst (scons a (fun n => ren r (s2 n))) (wk A)) (kG i) QA2)
    by (rewrite subst_wk1, shift_scons, <- ren_subst; exact XA2).
  assert (Vs : VSubEqC E (scons c (scons a (fun n => ren r (s2 n)))) (scons c (scons a (fun n => ren r (s2 n))))
                 (fall_irrctx G A i)).
  { unfold fall_irrctx. split; [|exact HpE].
    exact (VSubEqC_ext _ _ _ _ _ _ _ _ _ VK2 XA2' (LRC_tyrefl _ _ _ _ XA2') (LRC_tmrefl _ _ _ _ XA2' _ Hc2)). }
  destruct (Vi2 Hn2 E _ _ HwE HpE Vs) as [Q2 (X2 & _ & H2)].
  rewrite subst_wk1, shift_scons in X2. rewrite subst_wk1, shift_scons, subst_scons2_uprS in H2.
  (* (3) the packs *)
  pose proof (VSubEqC_kripke _ _ _ _ _ _ _ _ _ _ _ HA Hw Hp V01 w XA (LRC_tmrefl _ _ _ _ XA _ Ha)) as VK0.
  destruct (Vb Hn1 E _ _ HwE HpE VK0) as [Q0 (X0 & E0 & _)].
  rewrite subst_kripke in X0. pose proof (LRC_irrel _ _ _ _ X0 _ XQ) as P0Q.
  pose proof (PE_eq1 _ _ _ P0Q E0) as EQ1.
  pose proof (LRC_conv _ _ _ _ _ _ XQ X1 EQ1) as QQ1.
  pose proof (LRC_conv _ _ _ _ _ _ X1 X2 E1) as Q1Q2.
  pose proof (PE_eq2 _ _ _ QQ1 E1) as EQ2.
  pose proof (PackEq_trans2 _ _ _ QQ1 Q1Q2) as QQ2.
  (* (4) the reductions *)
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn Vb Vi1 Hw Hp V12 HF1 (tyeq_trans _ _ _ _ _ EF1 T01))
    as (Tb1 & HC1 & Ir1).
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn (VTmEqC_refl_r _ _ _ _ _ Vb) Vi2 Hw Hp V22 HF2
              (tyeq_trans _ _ _ _ _ EF2 T02)) as (Tb2 & HC2 & Ir2).
  unfold fall_irrctx in Ir1, Ir2.
  destruct (Lam_ren _ _ _ _ _ _ E r HF1 Tb1 Ir1 HC1 w) as (HF1' & Tb1' & Ir1' & HC1').
  destruct (Lam_ren _ _ _ _ _ _ E r HF2 Tb2 Ir2 HC2 w) as (HF2' & Tb2' & Ir2' & HC2').
  pose proof (LRC_pTm _ _ _ _ _ XA Ha) as Ta. pose proof (LRC_pTm _ _ _ _ _ XA Hc) as Tc.
  assert (Ta1 : typ E a (ren r F1) (kG i))
    by (eapply ty_conv; [exact Ta | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EF1 w)]).
  assert (Ta2 : typ E a (ren r F2) (kG i))
    by (eapply ty_conv; [exact Ta | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EF2 w)]).
  assert (Tc2 : typ E c (ren r F2) (kG i))
    by (eapply ty_conv; [exact Tc | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EF2 w)]).
  pose proof (LRC_pEq _ _ _ _ _ XQ EQ1) as TQ1. rewrite subst_kripke in TQ1.
  pose proof (LRC_pEq _ _ _ _ _ XQ EQ2) as TQ2. rewrite subst_kripke in TQ2.
  assert (TQ2' : tyeq E (inst1 (ren (upr r) (subst (ups s2) B)) c) (inst1 (ren (upr r) (subst (ups s) B)) a) k).
  { eapply tyeq_trans; [| apply tyeq_sym; exact TQ2].
    apply (inst_tyeq_c _ HpE (ren r F2) (kG i)); [apply tyeq_refl; exact HC2'|].
    exact (ghost_irr _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HF2') (e_typ _ _ _ _ Tc2) (e_typ _ _ _ _ Ta2)). }
  pose proof (fall_Lbeta _ _ _ _ _ _ _ _ HF1' Tb1' Ir1' HC1' Ta1 (tyeq_sym _ _ _ _ TQ1)) as red1.
  pose proof (fall_Lbeta _ _ _ _ _ _ _ _ HF2' Tb2' Ir2' HC2' Tc2 TQ2') as red2.
  (* (5) the chain *)
  rewrite !subst_kripke in H1. rewrite !subst_kripke in H2.
  pose proof (PE_tmeq2 _ _ _ _ QQ1 H1) as Hb1. pose proof (PE_tmeq2 _ _ _ _ QQ2 H2) as Hb2.
  pose proof (LRC_anti _ _ _ _ XQ) as AR.
  destruct (LRC_pTmEq_pTm _ _ _ _ XQ _ _ Hb1) as [h1 _].
  destruct (LRC_pTmEq_pTm _ _ _ _ XQ _ _ Hb2) as [_ h2].
  destruct (AR _ _ red1 h1) as [_ K1]. destruct (AR _ _ red2 h2) as [_ K2].
  cbn [ren].
  exact (LRC_tmtrans _ _ _ _ _ _ _ XQ K1 (LRC_tmtrans _ _ _ _ _ _ _ XQ Hb1
          (LRC_tmtrans _ _ _ _ _ _ _ XQ Hb2 (LRC_tmsym _ _ _ _ _ _ XQ K2)))).
Qed.

Lemma fall_notP i k : {notP (kpi (kG i) k)} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

(** ** [Λ] *)

Lemma fall_Lam_core G A A' b b' B i k : isty G A (kG i) -> tyeq G A A' (kG i) ->
  VTmEqC (evar A (kG i) :: G) b b' B k ->
  VTmEqC (fall_irrctx G A i) (wk b) (ren (upr S) b) (wk B) k ->
  VTmEqC (fall_irrctx G A i) (wk b') (ren (upr S) b') (wk B) k ->
  VTmEqC G (tLam k A b) (tLam k A' b') (tfall i k A B) (kpi (kG i) k).
Proof.
  intros HA EAA Vb Vi Vi'. vstartC. cbn [subst].
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl. pose proof (VSubEqC_refl_r _ _ _ _ Hp V) as Vr.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HAs EAs].
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ EAA V) as EA'.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA')) as HA's.
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as Vup.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  destruct (Vb (notPe_var' _ A (kG i) Hn) _ _ _ Hw1 Hp1 Vup) as [QB (XB & EB & HbB)].
  pose proof (proj2 (proj2 (LRC_wf _ _ _ _ XB))) as HBi. pose proof (LRC_pEq _ _ _ _ _ XB EB) as EBB.
  pose proof (isty_fall_c _ Hp _ _ _ _ HAs HBi) as HT.
  destruct (packability _ _ _ Hp HT) as [P X]. exists P. split; [exact X|].
  split; [exact (LRC_pEq_complete _ _ _ _ X _ (tyeq_fall_cong_c _ Hp Hw _ _ _ _ _ _ EAs EBB))|].
  (* typings *)
  pose proof (fall_irr_at _ _ _ _ _ _ _ _ _ HA Hn Vi Hw Hp Vl HAs (tyeq_refl _ _ _ HAs)) as Ir1.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ XB HbB) as Tb1.
  assert (EA's : tyeq D (subst s' A') (subst s' A) (kG i))
    by (eapply tyeq_trans; [apply tyeq_sym; exact EA' | exact EAs]).
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn (VTmEqC_refl_r _ _ _ _ _ Vb) Vi' Hw Hp Vr HA's EA's)
    as (Tb2 & HC2 & Ir2).
  unfold fall_irrctx in Ir1, Ir2.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HAs Tb1 Ir1) as TL1.
  pose proof (ty_Lam_adm _ _ _ _ _ _ HA's Tb2 Ir2) as TL2'.
  pose proof (tyeq_fall_cong_c _ Hp Hw _ _ _ _ _ _ EA' EBB) as ET2.
  pose proof (ty_conv _ _ _ _ _ TL2' (tyeq_sym _ _ _ _ ET2)) as TL2.
  pose proof (fall_irr_at _ _ _ _ _ _ _ _ _ HA Hn Vi' Hw Hp Vr HAs EAs) as Irx. unfold fall_irrctx in Irx.
  assert (Irx' : tmeq (erestr Pc :: evar (wk (subst s A)) (kG i) :: evar (subst s A) (kG i) :: D)
                   (wk (subst (ups s') b')) (ren (upr S) (subst (ups s') b')) (wk (subst (ups s) B)) k).
  { eapply eq_conv; [exact Irx|]. apply tyeq_wkr. apply tyeq_wk; [apply tyeq_sym; exact EBB | apply isty_wk; exact HAs]. }
  pose proof (cong_Lam_adm _ _ _ _ _ _ _ _ EA' (LRC_pTmEq _ _ _ _ _ _ XB HbB) Ir1 Irx') as TLL.
  destruct (fall_notP i k) as [Hk | ->].
  2: { exact (fall_prop _ _ _ _ _ X TL1 TL2). }
  assert (Hf : pTm P (tLam k (subst s A) (subst (ups s) b))).
  { apply (fall_intro1 _ _ _ _ _ _ Hk X _ TL1). intros E r w a c QA Q XA Ha Hc XQ.
    exact (fall_lam_pair _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hn (VTmEqC_refl_l _ _ _ _ _ Vb) Vi Vi Hw Hp Vl Vl HAs HAs
             (tyeq_refl _ _ _ HAs) (tyeq_refl _ _ _ HAs) E r w a c QA Q XA Ha Hc XQ). }
  assert (Hg : pTm P (tLam k (subst s' A') (subst (ups s') b'))).
  { apply (fall_intro1 _ _ _ _ _ _ Hk X _ TL2). intros E r w a c QA Q XA Ha Hc XQ.
    exact (fall_lam_pair _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hn (VTmEqC_refl_r _ _ _ _ _ Vb) Vi' Vi' Hw Hp V Vr HA's HA's
             (tyeq_sym _ _ _ _ EA') (tyeq_sym _ _ _ _ EA') E r w a c QA Q XA Ha Hc XQ). }
  apply (fall_intro2 _ _ _ _ _ _ Hk X _ _ Hf Hg TLL). intros E r w a QA Q XA Ha XQ.
  exact (fall_lam_pair _ _ _ _ _ _ _ _ _ _ _ _ _ HA Hn Vb Vi Vi' Hw Hp Vl V HAs HA's
           (tyeq_refl _ _ _ HAs) (tyeq_sym _ _ _ _ EA') E r w a a QA Q XA Ha Ha XQ).
Qed.

Lemma f_cong_LamC G A A' b b' B i k : tyeq G A A' (kG i) -> VTmEqC (evar A (kG i) :: G) b b' B k ->
  tmeq (evar A (kG i) :: G) b b' B k ->
  VTmEqC (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  VTmEqC (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b') (ren (upr S) b') (wk B) k ->
  VTmEqC G (tLam k A b) (tLam k A' b') (tfall i k A B) (kpi (kG i) k).
Proof.
  intros EAA Vb Tb Vi Vi'. pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ Tb))) as HA.
  exact (fall_Lam_core _ _ _ _ _ _ _ _ HA EAA Vb Vi Vi').
Qed.

Lemma f_LamC G A b B i k : isty G A (kG i) -> VTmC (evar A (kG i) :: G) b B k ->
  VTmEqC (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  VTmC G (tLam k A b) (tfall i k A B) (kpi (kG i) k).
Proof. intros HA Vb Vi. exact (fall_Lam_core _ _ _ _ _ _ _ _ HA (tyeq_refl _ _ _ HA) Vb Vi Vi). Qed.

(** ** β *)

Lemma f_fall_betaC G A b B a i k : isty G A (kG i) -> VTmC (evar A (kG i) :: G) b B k ->
  VTmEqC (erestr Pc :: evar (wk A) (kG i) :: evar A (kG i) :: G) (wk b) (ren (upr S) b) (wk B) k ->
  VTmC G a A (kG i) -> VTmEqC G (tinst k (tLam k A b) a) (inst1 b a) (inst1 B a) k.
Proof.
  intros HA Vb Vi Va. vstartC.
  pose proof (VSubEqC_refl_l _ _ _ _ V) as Vl.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HA V) as [HAs _].
  pose proof (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Va) as Vs.
  destruct (Vb (notPe_var' _ A (kG i) Hn) D _ _ Hw Hp Vs) as [Q (XQ & EQ & HQ)].
  exists Q. rewrite !subst_inst1'. split; [exact XQ|]. split; [exact EQ|].
  cbn [subst]. rewrite subst_scons in XQ, HQ |- *.
  destruct (fall_body_at _ _ _ _ _ _ _ _ _ _ _ HA Hn Vb Vi Hw Hp Vl HAs (tyeq_refl _ _ _ HAs)) as (Tb & HC & Ir).
  pose proof (VTmEqC_typ_l _ _ _ _ _ _ _ _ Va Hn Hw Hp V) as Ta.
  pose proof (fall_Lbeta _ _ _ _ _ _ _ _ HAs Tb Ir HC Ta (tyeq_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ XQ))))) as red.
  destruct (LRC_pTmEq_pTm _ _ _ _ XQ _ _ HQ) as [h _].
  destruct (LRC_anti _ _ _ _ XQ _ _ red h) as [_ K].
  rewrite subst_scons in HQ. exact (LRC_tmtrans _ _ _ _ _ _ _ XQ K HQ).
Qed.

(** ** Instantiation and [∀-Irr] *)

Lemma fall_inst_gen G f f' a a' A B i k : VTmEqC G f f' (tfall i k A B) (kpi (kG i) k) ->
  VTmC G a A (kG i) -> VTmC G a' A (kG i) -> isty (evar A (kG i) :: G) B k ->
  VTmEqC G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va Va' HB. pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))) as HA. vstartC.
  destruct (Vf Hn D s s' Hw Hp V) as [P (X & _ & Hff)]. cbn [subst] in X, Hff.
  destruct (Va Hn D s s' Hw Hp V) as [PA (XA & EA & Haa)].
  destruct (Va' Hn D s' s' Hw Hp (VSubEqC_refl_r _ _ _ _ Hp V)) as [PA' (XA' & _ & Haa')].
  pose proof (LRC_conv _ _ _ _ _ _ XA XA' EA) as PAA.
  pose proof (proj1 (LRC_pTmEq_pTm _ _ _ _ XA _ _ Haa)) as Ha.
  pose proof (PE_tm2 _ _ _ PAA (proj1 (LRC_pTmEq_pTm _ _ _ _ XA' _ _ Haa'))) as Hb.
  pose proof (VSubEqC_inst _ _ _ _ _ _ _ Hn Hw Hp V Va) as Vs.
  destruct (subst_isty_c _ _ _ Hw Hp _ _ _ HB Vs) as [HBs EBs].
  destruct (packability _ _ _ Hp HBs) as [Q XQ]. exists Q. rewrite !subst_inst1'.
  split; [exact XQ|]. split; [exact (LRC_pEq_complete _ _ _ _ XQ _ EBs)|]. cbn [subst].
  rewrite subst_scons in XQ.
  destruct (fall_notP i k) as [Hk | ->].
  - exact (fall_app _ _ _ _ _ _ Hk X _ _ _ _ _ _ Hff XA Ha Hb XQ).
  - pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as Vup.
    pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
    pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
    pose proof (proj1 (subst_isty_c _ _ _ Hw1 Hp1 _ _ _ HB Vup)) as HBu.
    pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
    pose proof (LRC_pTm _ _ _ _ _ XA Ha) as Ta. pose proof (LRC_pTm _ _ _ _ _ XA Hb) as Tb.
    apply (fall_prop _ _ _ _ _ XQ).
    + exact (ty_inst _ _ _ _ _ _ _ (LRC_pTmEq_l _ _ _ _ _ _ X Hff) Ta HBu).
    + eapply ty_conv; [exact (ty_inst _ _ _ _ _ _ _ (LRC_pTmEq_r _ _ _ _ _ _ X Hff) Tb HBu)|].
      apply (inst_tyeq_c _ Hp (subst s A) (kG i)); [apply tyeq_refl; exact HBu|].
      exact (ghost_irr _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HAs) (e_typ _ _ _ _ Tb) (e_typ _ _ _ _ Ta)).
Qed.

Lemma f_cong_instC G f f' a a' A B i k : VTmEqC G f f' (tfall i k A B) (kpi (kG i) k) ->
  VTmEqC G a a' A (kG i) -> isty (evar A (kG i) :: G) B k ->
  VTmEqC G (tinst k f a) (tinst k f' a') (inst1 B a) k.
Proof.
  intros Vf Va HB. exact (fall_inst_gen _ _ _ _ _ _ _ _ _ Vf (VTmEqC_refl_l _ _ _ _ _ Va) (VTmEqC_refl_r _ _ _ _ _ Va) HB).
Qed.

Lemma f_instC G f a A B i k : VTmC G f (tfall i k A B) (kpi (kG i) k) -> VTmC G a A (kG i) ->
  isty (evar A (kG i) :: G) B k -> VTmC G (tinst k f a) (inst1 B a) k.
Proof. intros Vf Va HB. exact (fall_inst_gen _ _ _ _ _ _ _ _ _ Vf Va Va HB). Qed.

Lemma f_fall_irrC G A B f a b i k : haspred G Pc -> VTmC G f (tfall i k A B) (kpi (kG i) k) ->
  isty (evar A (kG i) :: G) B k -> VTmC G a A (kG i) -> VTmC G b A (kG i) ->
  VTmEqC G (tinst k f a) (tinst k f b) (inst1 B a) k.
Proof. intros _ Vf HB Va Vb. exact (fall_inst_gen _ _ _ _ _ _ _ _ _ Vf Va Vb HB). Qed.

(** ** η *)

Lemma f_fall_etaC G A B f g i k : isty G A (kG i) ->
  VTmC G f (tfall i k A B) (kpi (kG i) k) -> VTmC G g (tfall i k A B) (kpi (kG i) k) ->
  VTmEqC (evar A (kG i) :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
  VTmEqC G f g (tfall i k A B) (kpi (kG i) k).
Proof.
  intros HA Vf Vg Ve. vstartC.
  destruct (Vf Hn D s s' Hw Hp V) as [P (X & EP & Hff)].
  destruct (Vg Hn D s s' Hw Hp V) as [Pg (Xg & _ & Hgg)].
  pose proof (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ Xg _ X) Hgg) as Hgg'.
  exists P. split; [exact X|]. split; [exact EP|]. cbn [subst] in X |- *.
  pose proof (LRC_pTmEq_l _ _ _ _ _ _ X Hff) as Tf. pose proof (LRC_pTmEq_r _ _ _ _ _ _ X Hgg') as Tg.
  destruct (fall_notP i k) as [Hk | ->]; [| exact (fall_prop _ _ _ _ _ X Tf Tg)].
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as Vup.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  pose proof (notPe_var' _ A (kG i) Hn) as Hn1.
  pose proof (VTmEqC_tmeq _ _ _ _ _ _ _ _ Ve Hn1 Hw1 Hp1 Vup) as Te. cbn [subst] in Te. rewrite !subst_wk in Te.
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  apply (fall_intro2 _ _ _ _ _ _ Hk X).
  - exact (proj1 (LRC_pTmEq_pTm _ _ _ _ X _ _ Hff)).
  - exact (proj2 (LRC_pTmEq_pTm _ _ _ _ X _ _ Hgg')).
  - exact (fall_eta _ _ _ _ _ _ _ HAs Tf Tg Te).
  - intros E r w a QA Q XA Ha XQ.
    pose proof (VSubEqC_kripke _ _ _ _ _ _ _ _ _ _ _ HA Hw Hp V w XA (LRC_tmrefl _ _ _ _ XA _ Ha)) as VK.
    destruct (Ve Hn1 E _ _ (wren_wf _ _ _ w) (wren_hpc _ _ _ _ w Hp) VK) as [Q' (X' & _ & H')].
    cbn [subst scons] in H'. rewrite !subst_wk1, !shift_scons, <- !ren_subst in H'.
    rewrite subst_kripke in X'.
    exact (PE_tmeq1 _ _ _ _ (LRC_irrel _ _ _ _ X' _ XQ) H').
Qed.

(** ** The code of [∀] *)

Lemma usort_notP k : notP (usort k).
Proof. destruct k; cbn; auto. Qed.

Lemma fall_code_core G A A' B B' i k : isty G A (kG i) ->
  VTmEqC G A A' (tsort (kG i)) (usort (kG i)) -> VTmEqC (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  VTmEqC G (tfall i k A B) (tfall i k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros HA VA VB. vstartC. cbn [subst].
  pose proof (isty_sort _ (kG i) Hw) as HUA.
  destruct (VA Hn D s s' Hw Hp V) as [PU (XU & _ & HAA)]. cbn [subst] in XU.
  pose proof (inv_UC _ _ _ _ XU _ (usort_notP _) (redTy_refl _ _ _ HUA)) as EU.
  destruct (PE_tmeq1 _ _ _ _ EU HAA) as (TA1 & TA2 & EAA & NA).
  pose proof (VSubEqC_up _ _ _ _ _ _ HA Hw Hp V) as Vup.
  pose proof (wf_extC _ _ _ _ _ _ HA Hw Hp V) as Hw1.
  pose proof (wren_hpc _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp) as Hp1.
  destruct (VB (notPe_var' _ A (kG i) Hn) _ _ _ Hw1 Hp1 Vup) as [PUB (XUB & _ & HBB)]. cbn [subst] in XUB.
  pose proof (inv_UC _ _ _ _ XUB _ (usort_notP _) (redTy_refl _ _ _ (isty_sort _ k Hw1))) as EUB.
  destruct (PE_tmeq1 _ _ _ _ EUB HBB) as (TB1 & TB2 & EBB & NB).
  pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
  pose proof (tyeq_decode _ _ _ _ EAA) as EA.
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as HA's.
  set (K := kpi (kG i) k).
  pose proof (isty_sort _ K Hw) as HUK.
  exists (uPackC D (tsort K) (usort K) K). split.
  { apply LRCU; [exact Hw | exact Hp | apply usort_notP | apply redTy_refl; exact HUK | apply kle_refl]. }
  split; [cbn; split; [apply tyeq_refl; exact HUK | apply redTy_refl; exact HUK]|].
  pose proof (ty_fallform _ _ _ _ _ TA1 TB1) as T1.
  pose proof (typ_ctx_conv _ _ _ _ _ _ _ TB2 HA's (tyeq_sym _ _ _ _ EA)) as TB2'.
  pose proof (ty_fallform _ _ _ _ _ TA2 TB2') as T2.
  cbn. split; [exact T1|]. split; [exact T2|]. split; [exact (cong_fall _ _ _ _ _ _ _ EAA EBB)|].
  intros D' r w'. pose proof (wren_hpc _ _ _ _ w' Hp) as HpD'. pose proof (wren_wf _ _ _ w') as HwD'.
  destruct (NA D' r w') as (vA & nA1 & nA2). cbn [ren] in nA1, nA2.
  pose proof (ren_isty _ _ _ _ _ HAs w') as HAr. pose proof (ren_isty _ _ _ _ _ HA's w') as HA'r.
  pose proof (wren_up_isty _ _ _ _ _ HAr w') as w1.
  destruct (NB _ _ w1) as (vB & nB1 & nB2). cbn [ren] in nB1, nB2.
  pose proof (nfC_ctx _ _ _ _ _ _ _ _ nB2 HpD' HA'r (ren_tyeq _ _ _ _ _ _ (tyeq_sym _ _ _ _ EA) w')) as nB2'.
  pose proof (isty_sort _ K HwD') as HUK'.
  exists (tfall i k vA vB). cbn [ren]. split.
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T1 w').
    + apply nfcC_fall; [apply kle_refl | exact nA1 | exact nB1].
  - eapply nfC_code; [apply usort_notP | apply redTy_refl; exact HUK' | apply redTmC_refl | ].
    + exact (ren_typ _ _ _ _ _ _ T2 w').
    + apply nfcC_fall; [apply kle_refl | exact nA2 | exact nB2'].
Qed.

Lemma f_cong_fallC G A A' B B' i k :
  VTmEqC G A A' (tsort (kG i)) (usort (kG i)) -> VTmEqC (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  tmeq (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  VTmEqC G (tfall i k A B) (tfall i k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof.
  intros VA VB TB. pose proof (proj2 (wf_inv_var _ _ _ (tmeq_wf _ _ _ _ _ TB))) as HA.
  exact (fall_code_core _ _ _ _ _ _ _ HA VA VB).
Qed.

Lemma f_fallformC G A B i k :
  typ G A (tsort (kG i)) (usort (kG i)) -> VTmC G A (tsort (kG i)) (usort (kG i)) ->
  VTmC (evar A (kG i) :: G) B (tsort k) (usort k) ->
  VTmC G (tfall i k A B) (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Proof. intros TA VA VB. exact (fall_code_core _ _ _ _ _ _ _ (decode _ _ _ TA) VA VB). Qed.
