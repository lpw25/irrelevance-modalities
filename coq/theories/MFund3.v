(** * Fundamental lemma, layer e: binder infrastructure and [Π] formation. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

Lemma ne_var2 n : neutral phe (tvar n).
Proof. split; [exact I | intros []]. Qed.

Lemma subst_kripke2 r s a B :
  subst (scons a (fun n => ren r (s n))) B = inst1 (ren (upr r) (subst (ups s) B)) a.
Proof.
  rewrite subst_scons2, ren_subst. f_equal. apply subst_ext. intros n. symmetry. apply upr_ups.
Qed.

(** ** Canonical packs at a level *)

Definition canonl2 (l : nat) : ctx -> tm -> kind -> Pack :=
  match l with 0 => canon2 0 (fun _ _ _ _ => False) | S l' => canon2 (S l') (LRl2 l') end.

Lemma canonl_eq2 l G A k P : LRl2 l G A k P -> PackEq P (canonl2 l G A k).
Proof. destruct l; cbn; apply canon_eq2. Qed.

Lemma LRl_canonl2 l G A k P : LRl2 l G A k P -> LRl2 l G A k (canonl2 l G A k).
Proof. destruct l; cbn; apply LR_canon2. Qed.

Lemma to_canonl2 l l0 G A k P : l0 <= l -> LRl2 l0 G A k P ->
  LRl2 l G A k (canonl2 l G A k) /\ PackEq P (canonl2 l G A k).
Proof.
  intros H X. destruct (LRl_mono2 _ _ _ _ _ _ H X) as [Q (Y & E)].
  split; [exact (LRl_canonl2 _ _ _ _ _ Y) | exact (PackEq_trans2 _ _ _ E (canonl_eq2 _ _ _ _ _ Y))].
Qed.

(** ** Constructors at a level *)

Lemma LRl_prop2 l G A : wf G -> haspred G Pe -> isty G A kP -> LRl2 l G A kP (propPack G A kP).
Proof. intros. destruct l; cbn; apply LRprop2; assumption. Qed.

Lemma LRl_pi2 l G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tpi kA kB F Gc) k ->
  kle (kpi kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
  (forall D r (w : wren D r G), LRl2 l D (ren r F) kA (PF D r w)) ->
  (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRl2 l D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
  (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
     pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
  LRl2 l G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False)).
Proof. intros. destruct l; cbn in *; apply (LRpi2 _ _ G A k kA kB F Gc PF PG); assumption. Qed.

(** ** Validity under renaming and binders *)

Lemma VTyEq_ren2 G A A' k D s s' E r : VTyEq2 G A A' k -> wf D -> haspred D Pe -> VSubEq2 D s s' G -> wren E r D ->
  forall P, LRl2 (rank k) E (ren r (subst s A)) k P -> pEq P (ren r (subst s' A')).
Proof.
  intros VA Hw Hp V w P X. rewrite ren_subst in X |- *.
  destruct (VA E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk2 _ _ _ _ _ _ w V))
    as [P1 [Q1 (X1 & _ & E1)]].
  exact (pEq_irr2 _ _ _ _ _ _ _ X1 X E1).
Qed.

Lemma VTy_ren2 G A k D s s' E r : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G -> wren E r D ->
  exists P, LRl2 (rank k) E (ren r (subst s A)) k P /\ pEq P (ren r (subst s' A)).
Proof.
  intros VA Hw Hp V w. rewrite !ren_subst.
  exact (VA E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk2 _ _ _ _ _ _ w V)).
Qed.

(** The semantic family of a valid type under a binder, over a domain [F]
    reducibly equal to the binder's type. *)
Lemma V_fam2 G A kA B B' kB D s s' F : VTy2 G A kA -> VTyEq2 (evar A kA :: G) B B' kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  (forall E r (w : wren E r D) P1, LRl2 (rank kA) E (ren r (subst s A)) kA P1 -> pEq P1 (ren r F)) ->
  forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q Q', LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB Q /\
      LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B')) a) kB Q' /\
      pEq Q (inst1 (ren (upr r) (subst (ups s') B')) b).
Proof.
  intros VA VB Hw Hp V HAF E r w a b P X H.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (VA E _ _ HwE HpE VE) as [P1 (X1 & E1)].
  destruct (VA E _ _ HwE HpE (VSubEq_refl_r2 _ _ _ _ VE)) as [P2 (X2 & _)].
  assert (X1' : LRl2 (rank kA) E (ren r (subst s A)) kA P1) by (rewrite ren_subst; exact X1).
  pose proof (LRl_conv2 _ _ _ _ _ _ _ X1' X (HAF E r w P1 X1')) as PE.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ VE X1 X2 E1 (PE_tmeq22 _ _ _ _ PE H)) as V'.
  destruct (VB E _ _ HwE HpE V') as [Q [Q' (Y & Y' & EQ)]].
  rewrite !subst_kripke2 in Y, Y', EQ. exists Q, Q'. splits2; assumption.
Qed.

Lemma HAF_refl2 G A k D s s' : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  forall E r (w : wren E r D) P1, LRl2 (rank k) E (ren r (subst s A)) k P1 -> pEq P1 (ren r (subst s A)).
Proof. intros _ _ _ _ E r w P1 X. exact (LRl_tyrefl2 _ _ _ _ _ X). Qed.

(** Extending a valid substitution under a binder. *)
Lemma VSubEq_up2 G A k D s s' F : VTy2 G A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  isty D F k -> tyeq D (subst s A) F k ->
  VSubEq2 (evar F k :: D) (ups s) (ups s') (evar A k :: G).
Proof.
  intros VA Hw Hp V HF HAF.
  assert (Hw1 : wf (evar F k :: D)) by (constructor; assumption).
  assert (w : wren (evar F k :: D) S D) by (apply wren_wk1; exact Hw1).
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as V1.
  pose proof (wren_haspred _ _ _ _ w Hp) as Hp1.
  destruct (VA _ _ _ Hw1 Hp1 V1) as [P (X & E)].
  destruct (VA _ _ _ Hw1 Hp1 (VSubEq_refl_r2 _ _ _ _ V1)) as [P' (X' & _)].
  assert (HT : tyeq (evar F k :: D) (wk F) (subst (fun n => ren S (s n)) A) k).
  { rewrite <- ren_subst. apply tyeq_wk; [apply tyeq_sym; exact HAF | exact HF]. }
  assert (Ht : typ (evar F k :: D) (tvar 0) (subst (fun n => ren S (s n)) A) k).
  { apply ty_conv with (A := wk F); [apply ty_var; [exact Hw1 | constructor] | exact HT]. }
  assert (H0 : pTmEq P (tvar 0) (tvar 0)).
  { eapply LRl_reflect_eq2; [exact X | exact Ht | exact Ht | apply ne_var2 | apply ne_var2 | apply eq_refl'; exact Ht |].
    intros Hk. apply neNf_refl. eapply var_nf; [exact Hw1 | constructor | exact Hk | exact HT]. }
  exact (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ V1 X X' E H0).
Qed.

(** ** [Π] types *)

(** The [Π] pack, explicitly. *)
Definition piPF2 (D : ctx) (F : tm) (kA : kind) (l : nat) : forall E r, wren E r D -> Pack :=
  fun E r _ => canonl2 l E (ren r F) kA.
Definition piPG2 (D : ctx) (F Gc : tm) (kA kB : kind) (l : nat) :
  forall E r (w : wren E r D) a, pTm (piPF2 D F kA l E r w) a -> Pack :=
  fun E r w a _ => canonl2 l E (inst1 (ren (upr r) Gc) a) kB.
Definition piPack2 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tpi kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                     (piPG2 D F Gc kA kB (rank (kpi kA kB))) B (tpi kA kB))
         (funTm D (tpi kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                (piPG2 D F Gc kA kB (rank (kpi kA kB))) (tapp kB) Gc kB False)
         (funTmEq D (tpi kA kB F Gc) (kpi kA kB) (piPF2 D F kA (rank (kpi kA kB)))
                  (piPG2 D F Gc kA kB (rank (kpi kA kB))) (tapp kB) Gc kB False).

Lemma Pi_LR2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) P /\ pEq P (tpi kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2.
  destruct (rank_pi2 kA kB (kpi kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := fun E r (w : wren E r D) => canonl2 l E (ren r F) kA).
  pose (PG := fun E r (w : wren E r D) a (h : pTm (PF E r w) a) => canonl2 l E (inst1 (ren (upr r) Gc) a) kB).
  assert (XF : forall E r (w : wren E r D), LRl2 l E (ren r F) kA (PF E r w) /\
     forall P, LRl2 (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl2 l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans2; [exact (LRl_irrel2 _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  exists (mkPack (fun B => binderEq D (tpi kA kB F Gc) (kpi kA kB) PF PG B (tpi kA kB))
              (funTm D (tpi kA kB F Gc) (kpi kA kB) PF PG (tapp kB) Gc kB False)
              (funTmEq D (tpi kA kB F Gc) (kpi kA kB) PF PG (tapp kB) Gc kB False)).
  split.
  - apply (LRl_pi2 l D (tpi kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl2 _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq22 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq12 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG'2 E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.
Lemma Pi_LR_pack2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (kpi kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl2 (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) (piPack2 D kA kB F Gc) /\
  pEq (piPack2 D kA kB F Gc) (tpi kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2.
  destruct (rank_pi2 kA kB (kpi kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (kpi kA kB)) in *.
  pose (PF := piPF2 D F kA l).
  pose (PG := piPG2 D F Gc kA kB l).
  assert (XF : forall E r (w : wren E r D), LRl2 l E (ren r F) kA (PF E r w) /\
     forall P, LRl2 (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl2 l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans2; [exact (LRl_irrel2 _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  unfold piPack2. fold l. fold PF. fold PG.
  split.
  - apply (LRl_pi2 l D (tpi kA kB F Gc) (kpi kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl2 _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq22 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq12 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG'2 E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma prop_LR2 D A A' : wf D -> haspred D Pe -> isty D A kP -> isty D A' kP -> tyeq D A A' kP ->
  exists P, LRl2 (rank kP) D A kP P /\ pEq P A'.
Proof. intros. exists (propPack D A kP). split; [apply LRl_prop2; assumption | cbn; split; assumption]. Qed.

Lemma notP_dec2 k : {notP k} + {k = kP}.
Proof. destruct k; cbn; auto. Qed.

Lemma Pi_LR'2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tpi kA kB F Gc) (kpi kA kB) -> isty D (tpi kA kB F' Gc') (kpi kA kB) ->
  tyeq D (tpi kA kB F Gc) (tpi kA kB F' Gc') (kpi kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  exists P, LRl2 (rank (kpi kA kB)) D (tpi kA kB F Gc) (kpi kA kB) P /\ pEq P (tpi kA kB F' Gc').
Proof.
  intros Hw Hp HiF HiG Hi Hi' Heq HF HG HG'2. destruct (notP_dec2 (kpi kA kB)) as [Hk|Hk].
  - exact (Pi_LR2 D kA kB F Gc F' Gc' Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2).
  - rewrite Hk in *. apply prop_LR2; assumption.
Qed.

(** ** Escape of valid judgements *)

Lemma VTm_esc2 G t u A k D s s' : VTmEq2 G t u A k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  typ D (subst s t) (subst s A) k /\ typ D (subst s' u) (subst s A) k /\
  tmeq D (subst s t) (subst s' u) (subst s A) k.
Proof.
  intros Vt Hw Hp V. destruct (Vt D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H) as [H1 H2].
  splits2; [eapply LRl_escTm2 | eapply LRl_escTm2 | eapply LRl_escTmEq2]; eassumption.
Qed.

Lemma VTmEq_refl_l2 G a b A k : VTmEq2 G a b A k -> VTm2 G a A k.
Proof. intros H. exact (f_eq_trans2 _ _ _ _ _ _ H (f_eq_sym2 _ _ _ _ _ H)). Qed.
Lemma VTmEq_refl_r2 G a b A k : VTmEq2 G a b A k -> VTm2 G b A k.
Proof. intros H. exact (f_eq_trans2 _ _ _ _ _ _ (f_eq_sym2 _ _ _ _ _ H) H). Qed.

Lemma ext_ok2 D F k : wf D -> haspred D Pe -> isty D F k -> wf (evar F k :: D) /\ haspred (evar F k :: D) Pe.
Proof.
  intros Hw Hp Hi. assert (Hw1 : wf (evar F k :: D)) by (constructor; assumption).
  split; [exact Hw1 | exact (wren_haspred _ _ _ _ (wren_wk1 _ _ _ Hw1) Hp)].
Qed.

(** Validity data for a binder type former [A, B]/[A', B']. *)
Record BinderV2 G A A' B B' kA kB : Prop := {
  bv_A1 : VTy2 G A kA;
  bv_A2 : VTy2 G A' kA;
  bv_Ae : VTyEq2 G A A' kA;
  bv_Be : VTyEq2 (evar A kA :: G) B B' kB;
  bv_B1 : VTyEq2 (evar A kA :: G) B B kB;
  bv_B2 : VTyEq2 (evar A kA :: G) B' B' kB;
  bv_A : VTmEq2 G A A' (tsort kA) (usort kA);
  bv_B : VTmEq2 (evar A kA :: G) B B' (tsort kB) (usort kB)
}.

Lemma mkBinderV2 G A A' B B' kA kB :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  BinderV2 G A A' B B' kA kB.
Proof.
  intros VA VB. constructor; try assumption.
  - exact (f_decode2 _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VA)).
  - exact (f_decode2 _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VA)).
  - exact (f_tyeq_decode2 _ _ _ _ VA).
  - exact (f_tyeq_decode2 _ _ _ _ VB).
  - exact (f_tyeq_decode2 _ _ _ _ (VTmEq_refl_l2 _ _ _ _ _ VB)).
  - exact (f_tyeq_decode2 _ _ _ _ (VTmEq_refl_r2 _ _ _ _ _ VB)).
Qed.

(** The typing data of a binder type former at a substitution. *)
Lemma binder_typing2 G A A' B B' kA kB D s s' : BinderV2 G A A' B B' kA kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  typ D (subst s A) (tsort kA) (usort kA) /\ typ D (subst s' A') (tsort kA) (usort kA) /\
  tmeq D (subst s A) (subst s' A') (tsort kA) (usort kA) /\
  typ (evar (subst s A) kA :: D) (subst (ups s) B) (tsort kB) (usort kB) /\
  typ (evar (subst s' A') kA :: D) (subst (ups s') B') (tsort kB) (usort kB) /\
  tmeq (evar (subst s A) kA :: D) (subst (ups s) B) (subst (ups s') B') (tsort kB) (usort kB).
Proof.
  intros BV Hw Hp V.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (bv_A _ _ _ _ _ _ _ BV) Hw Hp V) as (HA1 & HA2 & HA12). cbn in HA1, HA2, HA12.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (bv_A _ _ _ _ _ _ _ BV) Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as (_ & _ & HA'). cbn in HA'.
  destruct (ext_ok2 D _ _ Hw Hp (decode _ _ _ HA1)) as [Hw1 Hp1].
  destruct (ext_ok2 D _ _ Hw Hp (decode _ _ _ HA2)) as [Hw2 Hp2].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (bv_A1 _ _ _ _ _ _ _ BV) Hw Hp V (decode _ _ _ HA1)
                (tyeq_refl _ _ _ (decode _ _ _ HA1))) as V1.
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ (bv_A1 _ _ _ _ _ _ _ BV) Hw Hp (VSubEq_refl_r2 _ _ _ _ V) (decode _ _ _ HA2)
                (tyeq_decode _ _ _ _ HA')) as V2.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (bv_B _ _ _ _ _ _ _ BV) Hw1 Hp1 V1) as (HB1 & _ & HB12). cbn in HB1, HB12.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ (bv_B _ _ _ _ _ _ _ BV) Hw2 Hp2 V2) as (_ & HB2 & _). cbn in HB2.
  splits2; assumption.
Qed.

Lemma f_cong_pi2 G A A' B B' kA kB :
  VTmEq2 G A A' (tsort kA) (usort kA) -> VTmEq2 (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  VTmEq2 G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof.
  intros VA VB. pose proof (mkBinderV2 _ _ _ _ _ _ _ VA VB) as BV. destruct BV as [VA1 VA2 VAe VBe VB1 VB2 _ _].
  vstart2. cbn [subst].
  destruct (binder_typing2 _ _ _ _ _ _ _ _ _ _ (mkBinderV2 _ _ _ _ _ _ _ VA VB) Hw Hp V)
    as (HA1 & HA2 & HA12 & HB1 & HB2 & HB12).
  pose proof (ty_piform _ _ _ _ _ HA1 HB1) as TX.
  pose proof (ty_piform _ _ _ _ _ HA2 HB2) as TY.
  pose proof (cong_pi _ _ _ _ _ _ _ HA12 HB12) as TXY.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r2 _ _ _ _ V) as Vr.
  destruct (Pi_LR'2 D kA kB (subst s A) (subst (ups s) B) (subst s' A') (subst (ups s') B') Hw Hp
              (decode _ _ _ HA1) (decode _ _ _ HB1) (decode _ _ _ TX) (decode _ _ _ TY) (tyeq_decode _ _ _ _ TXY))
    as [P0 (X0 & E0)].
  - intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA1 Hw Hp Vl w) as [P (X & _)].
    exists P. split; [exact X | exact (VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp V w P X)].
  - intros E r w a b P X H.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB1 Hw Hp Vl (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp Vl) E r w a b P X H)
      as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VBe Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA1 Hw Hp V) E r w a a P X
                (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
  - destruct (Pi_LR'2 D kA kB (subst s' A') (subst (ups s') B') (subst s' A') (subst (ups s') B') Hw Hp
                (decode _ _ _ HA2) (decode _ _ _ HB2) (decode _ _ _ TY) (decode _ _ _ TY)
                (tyeq_refl _ _ _ (decode _ _ _ TY))) as [P1 (X1 & _)].
    + intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA2 Hw Hp Vr w).
    + intros E r w a b P X H.
      destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a b P X H)
        as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + intros E r w a P X h.
      destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA1 VB2 Hw Hp Vr
                  (fun E r w P1 X1 => VTyEq_ren2 _ _ _ _ _ _ _ E r VAe Hw Hp Vr w P1 X1) E r w a a P X
                  (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [Q' (Y & _ & EQ)]]. exists Q. split; assumption.
    + exact (univ_intro2 D (kpi kA kB) _ _ P0 P1 Hw Hp X0 X1 E0 TX TY TXY).
Qed.

Lemma f_piform2 G A B kA kB :
  VTm2 G A (tsort kA) (usort kA) -> VTm2 (evar A kA :: G) B (tsort kB) (usort kB) ->
  VTm2 G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof. apply f_cong_pi2. Qed.

(** ** Lowering the recorded sort *)

Lemma f_eq_lower2 G a b A k k' : kle k k' -> VTmEq2 G a b A k' -> VTy2 G A k -> VTmEq2 G a b A k.
Proof.
  intros Hkk Vab VA. vstart2.
  destruct (VA D s s' Hw Hp V) as [P0 (X0 & E0)].
  destruct (Vab D s s' Hw Hp V) as [P1 (X1 & _ & H1)].
  destruct (LRl_cumul_rev2 _ _ _ _ _ _ X0 Hkk) as [P0' (X0' & _ & _ & R2)].
  destruct (LRl_mono2 (rank k) (rank k') _ _ _ _ (rank_kle2 _ _ Hkk) X0') as [Q (Y & EQ)].
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ X1 Y H1) as HQ.
  pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X0))) as HiA.
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vab Hw Hp V) as (Ta & Tb & _).
  exists P0. splits2; [exact X0 | exact E0 |].
  apply R2; [eapply typ_lower; [apply kle_kleq2; exact Hkk | exact HiA | exact Ta]
            | eapply typ_lower; [apply kle_kleq2; exact Hkk | exact HiA | exact Tb] |].
  exact (PE_tmeq22 _ _ _ _ EQ HQ).
Qed.

Lemma f_lowerT2 G t A i : VTm2 G t A (kT (S i)) -> VTy2 G A (kT i) -> VTm2 G t A (kT i).
Proof. apply f_eq_lower2. cbn; lia. Qed.
Lemma f_lowerG2 G t A i : VTm2 G t A (kG (S i)) -> VTy2 G A (kG i) -> VTm2 G t A (kG i).
Proof. apply f_eq_lower2. cbn; lia. Qed.
Lemma f_eq_lowerT2 G a b A i : VTmEq2 G a b A (kT (S i)) -> VTy2 G A (kT i) -> VTmEq2 G a b A (kT i).
Proof. apply f_eq_lower2. cbn; lia. Qed.
Lemma f_eq_lowerG2 G a b A i : VTmEq2 G a b A (kG (S i)) -> VTy2 G A (kG i) -> VTmEq2 G a b A (kG i).
Proof. apply f_eq_lower2. cbn; lia. Qed.
