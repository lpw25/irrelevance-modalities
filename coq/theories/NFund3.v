(** * Fundamental lemma, layer e: binder infrastructure and [Π] formation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma ne_var n : neutral phe (tvar n).
Proof. split; [exact I | intros []]. Qed.

Lemma subst_kripke r s a B :
  subst (scons a (fun n => ren r (s n))) B = inst1 (ren (upr r) (subst (ups s) B)) a.
Proof.
  rewrite subst_scons, ren_subst. f_equal. apply subst_ext. intros n. symmetry. apply upr_ups.
Qed.

(** ** Canonical packs at a level *)

Definition canonl (l : nat) : ctx -> tm -> kind -> Pack :=
  match l with 0 => canon 0 (fun _ _ _ _ => False) | S l' => canon (S l') (LRl l') end.

Lemma canonl_eq l G A k P : LRl l G A k P -> PackEq P (canonl l G A k).
Proof. destruct l; cbn; apply canon_eq. Qed.

Lemma LRl_canonl l G A k P : LRl l G A k P -> LRl l G A k (canonl l G A k).
Proof. destruct l; cbn; apply LR_canon. Qed.

Lemma to_canonl l l0 G A k P : l0 <= l -> LRl l0 G A k P ->
  LRl l G A k (canonl l G A k) /\ PackEq P (canonl l G A k).
Proof.
  intros H X. destruct (LRl_mono _ _ _ _ _ _ H X) as [Q (Y & E)].
  split; [exact (LRl_canonl _ _ _ _ _ Y) | exact (PackEq_trans _ _ _ E (canonl_eq _ _ _ _ _ Y))].
Qed.

(** ** Constructors at a level *)

Lemma LRl_prop l G A : wf G -> haspred G Pe -> isty G A kP -> LRl l G A kP (propPack G A kP).
Proof. intros. destruct l; cbn; apply LRprop; assumption. Qed.

Lemma LRl_pi l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tpi kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G), LRl l D (ren r F) kA (PF D r w)) ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRl l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  LRl l G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False)).
Proof. intros. destruct l; cbn in *; apply (LRpi _ _ G A k kA kB F Gc PF PG); assumption. Qed.

(** ** Validity under renaming and binders *)

Lemma VTyEq_ren G A A' k D s s' E r : VTyEq G A A' k -> wf D -> haspred D Pe -> VSubEq D s s' G -> wren E r D ->
  forall P, LRl (rank k) E (ren r (subst s A)) k P -> pEq P (ren r (subst s' A')).
Proof.
  intros VA Hw Hp V w P X. rewrite ren_subst in X |- *.
  destruct (VA E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk _ _ _ _ _ _ w V))
    as [P1 [Q1 (X1 & _ & E1)]].
  exact (pEq_irr _ _ _ _ _ _ _ X1 X E1).
Qed.

Lemma VTy_ren G A k D s s' E r : VTy G A k -> wf D -> haspred D Pe -> VSubEq D s s' G -> wren E r D ->
  exists P, LRl (rank k) E (ren r (subst s A)) k P /\ pEq P (ren r (subst s' A)).
Proof.
  intros VA Hw Hp V w. rewrite !ren_subst.
  exact (VA E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk _ _ _ _ _ _ w V)).
Qed.

(** The semantic family of a valid type under a binder, over a domain [F]
    reducibly equal to the binder's type. *)
Lemma V_fam G A kA B B' kB D s s' F : VTy G A kA -> VTyEq (evar A kA :: G) B B' kB ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  (forall E r (w : wren E r D) P1, LRl (rank kA) E (ren r (subst s A)) kA P1 -> pEq P1 (ren r F)) ->
  forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q Q', LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      LRl (rank kB) E (inst1 (ren (upr r) (subst (ups s) B')) a) kB Q' /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B')) b).
Proof.
  intros VA VB Hw Hp V HAF E r w a b P X H.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r _ _ _ _ VE)) as [P2 (X2 & _)].
  assert (X1' : LRl (rank kA) E (ren r (subst s A)) kA P1) by (rewrite ren_subst; exact X1).
  pose proof (LRl_conv _ _ _ _ _ _ _ X1' X (HAF E r w P1 X1')) as PE.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 (PE_tmeq2 _ _ _ _ PE H)) as V'.
  destruct (VB E _ _ HwE HpE V') as [Q [Q' (Y & Y' & EQ)]].
  rewrite !subst_kripke in Y, Y', EQ. exists Q, Q'. splits; assumption.
Qed.

Lemma HAF_refl G A k D s s' : VTy G A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  forall E r (w : wren E r D) P1, LRl (rank k) E (ren r (subst s A)) k P1 -> pEq P1 (ren r (subst s A)).
Proof. intros _ _ _ _ E r w P1 X. exact (LRl_tyrefl _ _ _ _ _ X). Qed.

(** Extending a valid substitution under a binder. *)
Lemma VSubEq_up G A k D s s' F : VTy G A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D F k -> tyeq D (subst s A) F k ->
  VSubEq (evar F k :: D) (ups s) (ups s') (evar A k :: G).
Proof.
  intros VA Hw Hp V HF HAF.
  assert (Hw1 : wf (evar F k :: D)) by (constructor; assumption).
  assert (w : wren (evar F k :: D) S D) by (apply wren_wk1; exact Hw1).
  pose proof (VSubEq_wk _ _ _ _ _ _ w V) as V1.
  pose proof (wren_haspred _ _ _ _ w Hp) as Hp1.
  destruct (VA _ _ _ Hw1 Hp1 V1) as [P (X & E)].
  destruct (VA _ _ _ Hw1 Hp1 (VSubEq_refl_r _ _ _ _ V1)) as [P' (X' & _)].
  assert (Ht : typ (evar F k :: D) (tvar 0) (subst (fun n => ren S (s n)) A) k).
  { rewrite <- ren_subst. apply ty_conv with (A := wk F).
    - apply ty_var; [exact Hw1 | constructor].
    - apply tyeq_wk; [apply tyeq_sym; exact HAF | exact HF]. }
  destruct (LRl_reflect _ _ _ _ _ X) as [_ R].
  assert (H0 : pTmEq P (tvar 0) (tvar 0)) by (apply R; try assumption; try apply ne_var; apply eq_refl'; exact Ht).
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 X X' E H0).
Qed.

(** ** [Π] types *)

(** The [Π] pack, explicitly. *)
Definition piPF (D : ctx) (F : tm) (kA : kind) (l : nat) : forall E r, wren E r D -> Pack :=
  fun E r _ => canonl l E (ren r F) kA.
Definition piPG (D : ctx) (F Gc : tm) (kA kB : kind) (l : nat) :
  forall E r (w : wren E r D) a, pTm (piPF D F kA l E r w) a -> Pack :=
  fun E r w a _ => canonl l E (inst1 (ren (upr r) Gc) a) kB.
Definition piPack (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tpi kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                     (piPG D F Gc kA kB (rank (kpi kA kB))) B (tpi kA kB))
         (funTm D (tpi kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                (piPG D F Gc kA kB (rank (kpi kA kB))) (tapp kB) Gc kB False)
         (funTmEq D (tpi kA kB F Gc) (kpi kA kB) (piPF D F kA (rank (kpi kA kB)))
                  (piPG D F Gc kA kB (rank (kpi kA kB))) (tapp kB) Gc kB False).

Lemma Pi_LR D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) P /\ pEq P (tpi kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'.
  destruct (rank_pi kA kB (kpi kA kB) Hk (kle_refl _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := fun E r (w : wren E r D) => canonl l E (ren r F) kA).
  pose (PG := fun E r (w : wren E r D) a (h : pTm (PF E r w) a) => canonl l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XF : forall E r (w : wren E r D), LRl l E (ren r F) kA (PF E r w) /\
     forall P, LRl (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans; [exact (LRl_irrel _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl l E (inst1 (ren (upr r) Gc) a) kB (canonl l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tpi kA kB F Gc) (kpi kA kB) PF PG B (tpi kA kB))
              (funTm D (tpi kA kB F Gc) (kpi kA kB) PF PG (tapp kB) Gc kB False)
              (funTmEq D (tpi kA kB F Gc) (kpi kA kB) PF PG (tapp kB) Gc kB False)).
  split.
  - apply (LRl_pi l D (tpi kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl; assumption.
    + apply kle_refl.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq2 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits.
    + apply redTy_refl; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq1 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.
Lemma Pi_LR_pack D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) (piPack D kA kB F Gc) /\
  pEq (piPack D kA kB F Gc) (tpi kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'.
  destruct (rank_pi kA kB (kpi kA kB) Hk (kle_refl _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := piPF D F kA l).
  pose (PG := piPG D F Gc kA kB l).
  assert (XF : forall E r (w : wren E r D), LRl l E (ren r F) kA (PF E r w) /\
     forall P, LRl (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans; [exact (LRl_irrel _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl l E (inst1 (ren (upr r) Gc) a) kB (canonl l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl l _ _ _ _ _ HrB Y). }
  unfold piPack. fold l. fold PF. fold PG.
  split.
  - apply (LRl_pi l D (tpi kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl; assumption.
    + apply kle_refl.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq2 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits.
    + apply redTy_refl; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq1 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm2 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG' E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq1 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma prop_LR D A A' : wf D -> haspred D Pe -> isty D A kP -> isty D A' kP -> tyeq D A A' kP ->
  exists P, LRl (rank kP) D A kP P /\ pEq P A'.
Proof. intros. exists (propPack D A kP). split; [apply LRl_prop; assumption | cbn; split; assumption]. Qed.

Lemma notP_dec k : {notP k} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

Lemma Pi_LR' D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) P /\ pEq P (tpi kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'. destruct (notP_dec (kpi kA kB)) as [Hk|Hk].
  - exact (Pi_LR D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG').
  - rewrite Hk in *. apply prop_LR; assumption.
Qed.

(** ** Escape of valid judgements *)

Lemma VTm_esc G t u A k D s s' : VTmEq G t u A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  typ D (subst s t) (subst s A) k /\ typ D (subst s' u) (subst s A) k /\
  tmeq D (subst s t) (subst s' u) (subst s A) k.
Proof.
  intros Vt Hw Hp V. destruct (Vt D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [H1 H2].
  splits; [eapply LRl_escTm | eapply LRl_escTm | eapply LRl_escTmEq]; eassumption.
Qed.

Lemma VTmEq_refl_l G a b A k : VTmEq G a b A k -> VTm G a A k.
Proof. intros H. exact (f_eq_trans _ _ _ _ _ _ H (f_eq_sym _ _ _ _ _ H)). Qed.
Lemma VTmEq_refl_r G a b A k : VTmEq G a b A k -> VTm G b A k.
Proof. intros H. exact (f_eq_trans _ _ _ _ _ _ (f_eq_sym _ _ _ _ _ H) H). Qed.

Lemma ext_ok D F k : wf D -> haspred D Pe -> isty D F k -> wf (evar F k :: D) /\ haspred (evar F k :: D) Pe.
Proof.
  intros Hw Hp Hi. assert (Hw1 : wf (evar F k :: D)) by (constructor; assumption).
  split; [exact Hw1 | exact (wren_haspred _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp)].
Qed.

(** Validity data for a binder type former [A, B]/[A', B']. *)
Record BinderV G A A' B B' kA kB : Prop := {
  bv_A1 : VTy G A kA;
  bv_A2 : VTy G A' kA;
  bv_Ae : VTyEq G A A' kA;
  bv_Be : VTyEq (evar A kA :: G) B B' kB;
  bv_B1 : VTyEq (evar A kA :: G) B B kB;
  bv_B2 : VTyEq (evar A kA :: G) B' B' kB;
  bv_A : VTmEq G A A' (tsort kA) (usort kA);
  bv_B : VTmEq (evar A kA :: G) B B' (tsort kB) (usort kB)
}.

Lemma mkBinderV G A A' B B' kA kB :
  VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  BinderV G A A' B B' kA kB.
Proof.
  intros VA VB. constructor; try assumption.
  - exact (f_decode _ _ _ (VTmEq_refl_l _ _ _ _ _ VA)).
  - exact (f_decode _ _ _ (VTmEq_refl_r _ _ _ _ _ VA)).
  - exact (f_tyeq_decode _ _ _ _ VA).
  - exact (f_tyeq_decode _ _ _ _ VB).
  - exact (f_tyeq_decode _ _ _ _ (VTmEq_refl_l _ _ _ _ _ VB)).
  - exact (f_tyeq_decode _ _ _ _ (VTmEq_refl_r _ _ _ _ _ VB)).
Qed.

(** The typing data of a binder type former at a substitution. *)
Lemma binder_typing G A A' B B' kA kB D s s' : BinderV G A A' B B' kA kB ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  typ D (subst s A) (tsort kA) (usort kA) /\ typ D (subst s' A') (tsort kA) (usort kA) /\
  tmeq D (subst s A) (subst s' A') (tsort kA) (usort kA) /\
  typ (evar (subst s A) kA :: D) (subst (ups s) B) (tsort kB) (usort kB) /\
  typ (evar (subst s' A') kA :: D) (subst (ups s') B') (tsort kB) (usort kB) /\
  tmeq (evar (subst s A) kA :: D) (subst (ups s) B) (subst (ups s') B') (tsort kB) (usort kB).
Proof.
  intros BV Hw Hp V.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (bv_A _ _ _ _ _ _ _ BV) Hw Hp V) as (HA1 & HA2 & HA12). cbn in HA1, HA2, HA12.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (bv_A _ _ _ _ _ _ _ BV) Hw Hp (VSubEq_refl_r _ _ _ _ V)) as (_ & _ & HA'). cbn in HA'.
  destruct (ext_ok D _ _ Hw Hp (decode _ _ _ HA1)) as [Hw1 Hp1].
  destruct (ext_ok D _ _ Hw Hp (decode _ _ _ HA2)) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ (bv_A1 _ _ _ _ _ _ _ BV) Hw Hp V (decode _ _ _ HA1)
                (tyeq_refl _ _ _ (decode _ _ _ HA1))) as V1.
  pose proof (VSubEq_up _ _ _ _ _ _ _ (bv_A1 _ _ _ _ _ _ _ BV) Hw Hp (VSubEq_refl_r _ _ _ _ V) (decode _ _ _ HA2)
                (tyeq_decode _ _ _ _ HA')) as V2.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (bv_B _ _ _ _ _ _ _ BV) Hw1 Hp1 V1) as (HB1 & _ & HB12). cbn in HB1, HB12.
  destruct (VTm_esc _ _ _ _ _ _ _ _ (bv_B _ _ _ _ _ _ _ BV) Hw2 Hp2 V2) as (_ & HB2 & _). cbn in HB2.
  splits; assumption.
Qed.

Lemma f_cong_pi G A A' B B' kA kB :
  VTmEq G A A' (tsort kA) (usort kA) -> VTmEq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEq G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof.
  intros VA VB. pose proof (mkBinderV _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart. cbn [subst].
  destruct (binder_typing _ _ _ _ _ _ _ _ _ _ (mkBinderV _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_piform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_piform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_pi _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  destruct (Pi_LR' D kA kB (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X H.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl _ _ _ _ _ _ VA1 Hw Hp Vl) E r w a b P X H)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Pi_LR' D kA kB (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X H.
      destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a b P X H)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a P X h.
      destruct (V_fam _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro D (kpi kA kB) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_piform G A B kA kB :
  VTm G A (tsort kA) (usort kA) -> VTm (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTm G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof. apply f_cong_pi. Qed.

(** ** Lowering the recorded sort *)

Lemma f_eq_lower G a b A k k' : kle k k' -> VTmEq G a b A k' -> VTy G A k -> VTmEq G a b A k.
Proof.
  intros Hkk Vab VA. vstart.
  destruct (VA D s s' Hw Hp V) as [P0 (X0 & E0)].
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_cumul_rev _ _ _ _ _ _ X0 Hkk) as [P0' (X0' & _ & _ & R2)].
  destruct (LRl_mono (rank k) (rank k') _ _ _ _ (rank_kle _ _ Hkk) X0') as [Q (Y & EQ)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X1 Y H1) as HQ.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ X0))) as HiA.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vab Hw Hp V) as (Ta & Tb & _).
  exists P0. splits; [exact X0 | exact E0 |].
  apply R2; [eapply typ_lower; [apply kle_kleq; exact Hkk | exact HiA | exact Ta]
            | eapply typ_lower; [apply kle_kleq; exact Hkk | exact HiA | exact Tb] |].
  exact (PE_tmeq2 _ _ _ _ EQ HQ).
Qed.

Lemma f_lowerT G t A i : VTm G t A (kT (S i)) -> VTy G A (kT i) -> VTm G t A (kT i).
Proof. apply f_eq_lower. cbn; lia. Qed.
Lemma f_lowerG G t A i : VTm G t A (kG (S i)) -> VTy G A (kG i) -> VTm G t A (kG i).
Proof. apply f_eq_lower. cbn; lia. Qed.
Lemma f_eq_lowerT G a b A i : VTmEq G a b A (kT (S i)) -> VTy G A (kT i) -> VTmEq G a b A (kT i).
Proof. apply f_eq_lower. cbn; lia. Qed.
Lemma f_eq_lowerG G a b A i : VTmEq G a b A (kG (S i)) -> VTy G A (kG i) -> VTmEq G a b A (kG i).
Proof. apply f_eq_lower. cbn; lia. Qed.
