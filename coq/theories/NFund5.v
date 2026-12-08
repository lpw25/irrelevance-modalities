(** * Fundamental lemma, layer e: units, the empty type, exfalso. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Generic helpers *)

(** Codes of propositions: only typing. *)
Lemma prop_code D X Y : wf D -> haspred D ->
  typ D X (tsort kP) (usort kP) -> typ D Y (tsort kP) (usort kP) -> tmeq D X Y (tsort kP) (usort kP) ->
  exists P, LRl (rank (usort kP)) D (tsort kP) (usort kP) P /\ pEq P (tsort kP) /\ pTmEq P X Y.
Proof.
  intros Hw Hp HX HY HXY.
  apply (univ_intro D kP X Y (propPack D X kP) (propPack D Y kP) Hw Hp); try assumption.
  - apply LRl_prop; try assumption. apply decode; exact HX.
  - apply LRl_prop; try assumption. apply decode; exact HY.
  - cbn. split; [apply decode; exact HY | apply tyeq_decode; exact HXY].
Qed.

(** Neutral terms are reducible. *)
Lemma refl_ne l D A k P n m : LRl l D A k P -> typ D n A k -> typ D m A k ->
  neutral phc n -> neutral phc m -> tmeq D n m A k -> pTmEq P n m.
Proof. intros X. apply (proj2 (LRl_reflect _ _ _ _ _ X)). Qed.

(** A valid type at a substitution: a pack and both escapes. *)
Lemma VTyEq_at G A B k D s s' : VTyEq G A B k -> wf D -> haspred D -> VSubEq D s s' G ->
  exists P, LRl (rank k) D (subst s A) k P /\ pEq P (subst s' B) /\ pEq P (subst s' A) /\
    isty D (subst s A) k /\ isty D (subst s' B) k /\ tyeq D (subst s A) (subst s' B) k.
Proof.
  intros VAB Hw Hp V.
  destruct (VAB D s s' Hw Hp V) as [P [Q (X & Y & E)]].
  pose proof (f_tyeq_trans _ _ _ _ _ VAB (f_tyeq_sym _ _ _ _ VAB)) as VAA.
  destruct (VAA D s s' Hw Hp V) as [P' [_ (X' & _ & E')]].
  destruct (VAB D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [_ [Q' (_ & Y' & _)]].
  exists P. splits; try assumption.
  - exact (pEq_irr _ _ _ _ _ _ _ X' X E').
  - exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
  - exact (proj2 (proj2 (LRl_wf _ _ _ _ _ Y'))).
  - exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma ne_exfalso k B a : neutral phc (texfalso k B a).
Proof. split; [exact I | intros []]. Qed.

(** ** The unit and empty propositions *)

Lemma f_unitform G : VTm G tunit (tsort kP) (usort kP).
Proof.
  vstart. cbn [subst]. pose proof (ty_unitform D Hw) as H.
  apply prop_code; try assumption. apply eq_refl'; exact H.
Qed.

Lemma f_emptyform G : VTm G tempty (tsort kP) (usort kP).
Proof.
  vstart. cbn [subst]. pose proof (ty_emptyform D Hw) as H.
  apply prop_code; try assumption. apply eq_refl'; exact H.
Qed.

Lemma f_star G : VTm G tstar tunit kP.
Proof.
  vstart. cbn [subst]. pose proof (decode _ _ _ (ty_unitform D Hw)) as Hi. pose proof (ty_star D Hw) as H.
  exists (propPack D tunit kP). splits.
  - apply LRl_prop; assumption.
  - cbn. split; [exact Hi | apply tyeq_refl; exact Hi].
  - cbn. unfold irrTmEq. splits; [exact H | exact H | apply eq_refl'; exact H].
Qed.

(** ** The relevant unit *)

Lemma unit_LR D : wf D -> haspred D -> LRl (rank (kT 0)) D tunitT (kT 0) (unitPack D tunitT (kT 0)).
Proof.
  intros Hw Hp. cbn. apply LRunit; try assumption.
  - exact I.
  - apply redTy_refl. apply decode. exact (ty_unitTform D Hw).
  - cbn; lia.
Qed.

Lemma f_unitTform G : VTm G tunitT (tsort (kT 0)) (usort (kT 0)).
Proof.
  vstart. cbn [subst]. pose proof (ty_unitTform D Hw) as H. pose proof (unit_LR D Hw Hp) as U.
  apply (univ_intro D (kT 0) tunitT tunitT _ _ Hw Hp U U (LRl_tyrefl _ _ _ _ _ U) H H (eq_refl' _ _ _ _ H)).
Qed.

Lemma wnf_whnf D t A k w : redTm D t w A k -> whnf phc w -> wnf D t A k.
Proof. intros H1 H2. exists w. split; assumption. Qed.

Lemma f_starT G : VTm G tstarT tunitT (kT 0).
Proof.
  vstart. cbn [subst]. pose proof (ty_starT D Hw) as H. pose proof (unit_LR D Hw Hp) as U.
  exists (unitPack D tunitT (kT 0)). splits; [exact U | exact (LRl_tyrefl _ _ _ _ _ U) |].
  cbn. splits; try exact H; [apply eq_refl'; exact H|]. intros _.
  split; apply (wnf_whnf _ _ _ _ tstarT); [apply redTm_refl; exact H | exact I | apply redTm_refl; exact H | exact I].
Qed.

Lemma f_unitT_eta G a : VTm G a tunitT (kT 0) -> VTmEq G a tstarT tunitT (kT 0).
Proof.
  intros Va. vstart. destruct (Va D s s' Hw Hp V) as [P (X & E & H)]. cbn [subst] in X, E |- *.
  pose proof (unit_LR D Hw Hp) as U.
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ X U H) as H'. cbn in H'. destruct H' as (H1 & H2 & _ & Hn).
  pose proof (ty_starT D Hw) as Hs.
  exists P. splits; [exact X | exact E|]. apply (pTmEq_irr _ _ _ _ _ _ _ _ U X). cbn.
  splits; [exact H1 | exact Hs | apply unitT_eta; exact H1 |]. intros Hr.
  split; [exact (proj1 (Hn Hr)) | apply (wnf_whnf _ _ _ _ tstarT); [apply redTm_refl; exact Hs | exact I]].
Qed.

(** ** exfalso *)

Lemma f_cong_exfalso G B B' a a' k : VTyEq G B B' k -> VTmEq G a a' tempty kP ->
  VTmEq G (texfalso k B a) (texfalso k B' a') B k.
Proof.
  intros VB Va. vstart. cbn [subst].
  destruct (VTyEq_at _ _ _ _ _ _ _ VB Hw Hp V) as [P (X & _ & E & HiB & HiB' & HBB')].
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ha & Ha' & Haa'). cbn in Ha, Ha', Haa'.
  exists P. splits; [exact X | exact E|].
  apply (refl_ne _ _ _ _ _ _ _ X); try apply ne_exfalso.
  - apply ty_exfalso; assumption.
  - eapply ty_conv; [apply ty_exfalso; eassumption | apply tyeq_sym; exact HBB'].
  - apply cong_exfalso; assumption.
Qed.

Lemma f_exfalso G a B k : VTm G a tempty kP -> VTy G B k -> VTm G (texfalso k B a) B k.
Proof. intros Va VB. exact (f_cong_exfalso _ _ _ _ _ _ (f_tyeq_refl _ _ _ VB) Va). Qed.

(* degho-done *)
