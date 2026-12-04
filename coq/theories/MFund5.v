(** * Fundamental lemma, layer e: units, the empty type, exfalso. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Generic helpers *)

(** Codes of propositions: only typing. *)
Lemma prop_code2 D X Y : wf D -> haspred D Pe ->
  typ D X (tsort kP) (usort kP) -> typ D Y (tsort kP) (usort kP) -> tmeq D X Y (tsort kP) (usort kP) ->
  exists P, LRl2 (rank (usort kP)) D (tsort kP) (usort kP) P /\ pEq P (tsort kP) /\ pTmEq P X Y.
Proof.
  intros Hw Hp HX HY HXY.
  apply (univ_intro2 D kP X Y (propPack D X kP) (propPack D Y kP) Hw Hp); try assumption.
  - apply LRl_prop2; try assumption. apply decode; exact HX.
  - apply LRl_prop2; try assumption. apply decode; exact HY.
  - cbn. split; [apply decode; exact HY | apply tyeq_decode; exact HXY].
Qed.

(** Neutral terms are reducible2. *)
Lemma refl_ne2 l D A k P n m : LRl2 l D A k P -> typ D n A k -> typ D m A k ->
  neutral phe n -> neutral phe m -> tmeq D n m A k -> (rel k -> neNf2 D n m A) -> pTmEq P n m.
Proof. intros X. exact (LRl_reflect_eq2 _ _ _ _ _ X n m). Qed.

(** A valid type at a substitution: a pack and both escapes. *)
Lemma VTyEq_at2 G A B k D s s' : VTyEq2 G A B k -> wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  exists P, LRl2 (rank k) D (subst s A) k P /\ pEq P (subst s' B) /\ pEq P (subst s' A) /\
    isty D (subst s A) k /\ isty D (subst s' B) k /\ tyeq D (subst s A) (subst s' B) k.
Proof.
  intros VAB Hw Hp V.
  destruct (VAB D s s' Hw Hp V) as [P [Q (X & Y & E)]].
  pose proof (f_tyeq_trans2 _ _ _ _ _ VAB (f_tyeq_sym2 _ _ _ _ VAB)) as VAA.
  destruct (VAA D s s' Hw Hp V) as [P' [_ (X' & _ & E')]].
  destruct (VAB D s' s' Hw Hp (VSubEq_refl_r2 _ _ _ _ V)) as [_ [Q' (_ & Y' & _)]].
  exists P. splits2; try assumption.
  - exact (pEq_irr2 _ _ _ _ _ _ _ X' X E').
  - exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X))).
  - exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ Y'))).
  - exact (LRl_escEq2 _ _ _ _ _ _ X E).
Qed.

Lemma ne_exfalso2 k B a : neutral phe (texfalso k B a).
Proof. split; [exact I | intros []]. Qed.

(** ** The unit and empty propositions *)

Lemma f_unitform2 G : VTm2 G tunit (tsort kP) (usort kP).
Proof.
  vstart2. cbn [subst]. pose proof (ty_unitform D Hw) as H.
  apply prop_code2; try assumption. apply eq_refl'; exact H.
Qed.

Lemma f_emptyform2 G : VTm2 G tempty (tsort kP) (usort kP).
Proof.
  vstart2. cbn [subst]. pose proof (ty_emptyform D Hw) as H.
  apply prop_code2; try assumption. apply eq_refl'; exact H.
Qed.

Lemma f_star2 G : VTm2 G tstar tunit kP.
Proof.
  vstart2. cbn [subst]. pose proof (decode _ _ _ (ty_unitform D Hw)) as Hi. pose proof (ty_star D Hw) as H.
  exists (propPack D tunit kP). splits2.
  - apply LRl_prop2; assumption.
  - cbn. split; [exact Hi | apply tyeq_refl; exact Hi].
  - cbn. unfold irrTmEq. splits2; [exact H | exact H | apply eq_refl'; exact H].
Qed.

(** ** The relevant unit *)

Lemma unit_LR2 D : wf D -> haspred D Pe -> LRl2 (rank (kT 0)) D tunitT (kT 0) (unitPack D tunitT (kT 0)).
Proof.
  intros Hw Hp. cbn. apply LRunit2; try assumption.
  - exact I.
  - apply redTy_refl2. apply decode. exact (ty_unitTform D Hw).
  - cbn; lia.
Qed.

Lemma f_unitTform2 G : VTm2 G tunitT (tsort (kT 0)) (usort (kT 0)).
Proof.
  vstart2. cbn [subst]. pose proof (ty_unitTform D Hw) as H. pose proof (unit_LR2 D Hw Hp) as U.
  apply (univ_intro2 D (kT 0) tunitT tunitT _ _ Hw Hp U U (LRl_tyrefl2 _ _ _ _ _ U) H H (eq_refl' _ _ _ _ H)).
Qed.

Lemma wnf_whnf2 D t A k w : redTm D t w A k -> whnf phe w -> wnf D t A k.
Proof. intros H1 H2. exists w. split; assumption. Qed.

Lemma f_starT2 G : VTm2 G tstarT tunitT (kT 0).
Proof.
  vstart2. cbn [subst]. pose proof (ty_starT D Hw) as H. pose proof (unit_LR2 D Hw Hp) as U.
  exists (unitPack D tunitT (kT 0)). splits2; [exact U | exact (LRl_tyrefl2 _ _ _ _ _ U) |].
  cbn. splits2; try exact H; [apply eq_refl'; exact H|]. intros _.
  split; apply (wnf_whnf2 _ _ _ _ tstarT); [apply redTm_refl2; exact H | exact I | apply redTm_refl2; exact H | exact I].
Qed.

Lemma f_unitT_eta2 G a : VTm2 G a tunitT (kT 0) -> VTmEq2 G a tstarT tunitT (kT 0).
Proof.
  intros Va. vstart2. destruct (Va D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E |- *.
  pose proof (unit_LR2 D Hw Hp) as U.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ X U H) as H'. cbn in H'. destruct H' as (H1 & H2 & _ & Hn).
  pose proof (ty_starT D Hw) as Hs.
  exists P. splits2; [exact X | exact E|]. apply (pTmEq_irr2 _ _ _ _ _ _ _ _ U X). cbn.
  splits2; [exact H1 | exact Hs | apply unitT_eta; exact H1 |]. intros Hr.
  split; [exact (proj1 (Hn Hr)) | apply (wnf_whnf2 _ _ _ _ tstarT); [apply redTm_refl2; exact Hs | exact I]].
Qed.

(** ** exfalso *)

Lemma f_cong_exfalso2 G B B' a a' k : VTyEq2 G B B' k -> VTmEq2 G a a' tempty kP ->
  VTmEq2 G (texfalso k B a) (texfalso k B' a') B k.
Proof.
  intros VB Va. vstart2. cbn [subst].
  destruct (VTyEq_at2 _ _ _ _ _ _ _ VB Hw Hp V) as [P (X & EB' & E & HiB & HiB' & HBB')].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ha & Ha' & Haa'). cbn in Ha, Ha', Haa'.
  exists P. splits2; [exact X | exact E|].
  destruct (LRl_code_eq2 _ _ _ _ _ X _ EB') as (vB & HvB & HvB').
  apply (refl_ne2 _ _ _ _ _ _ _ X); try apply ne_exfalso2.
  - apply ty_exfalso; assumption.
  - eapply ty_conv; [apply ty_exfalso; eassumption | apply tyeq_sym; exact HBB'].
  - apply cong_exfalso; assumption.
  - intros Hk. exists (texfalso k vB tstar), (subst s B), k, (subst s' B'), k. splits2.
    + apply nfneE_exfalso; assumption.
    + exact Hk.
    + apply (tyeqc_rel _ _ _ _ Hk). apply tyeq_refl'. exact HiB.
    + apply nfneE_exfalso; assumption.
    + exact Hk.
    + apply (tyeqc_rel _ _ _ _ Hk). apply tyeq_sym. exact HBB'.
Qed.

Lemma f_exfalso2 G a B k : VTm2 G a tempty kP -> VTy2 G B k -> VTm2 G (texfalso k B a) B k.
Proof. intros Va VB. exact (f_cong_exfalso2 _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VB) Va). Qed.
