(** * Layer C, fundamental lemma: [coe].

    At a [¶]-world [coe e v] reduces to [v], and the constancy premise
    makes the family the same type at both ends, so [coe e v : P(y)] is
    related as [v : P(x)]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReReflect NLReAnti NValid NFund0 NFund1 NFund3 NFund4 NFundST NFundMain ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CInv CValid
  CFund0 CFundSort CFundSig CFundST CFundFall.

Lemma coe_redC D A P x y e v kA k : haspred D -> isty D A kA -> isty (evar A kA :: D) P k ->
  tyeq (cctx D A kA) (wk P) (ren (upr S) P) k -> typ D x A kA -> typ D y A kA ->
  typ D e (tid kA A x y) (kT (lvl kA)) -> typ D v (inst1 P x) k ->
  redTmC D (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros Hp HA HP C Tx Ty Te Tv. apply (redTmC_of_eq _ _ _ _ _ Hp); [apply reds_one, r_coe; reflexivity|].
  exact (coe_irr_adm _ _ _ _ _ _ _ _ _ Hp HA HP C Tx Ty Te Tv).
Qed.

Lemma f_cong_coeC G A A' P P' x x' y y' e e' v v' kA k :
  tmeq G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k ->
  tyeq (evar A kA :: G) P P' k -> tyeq (cctx G A kA) (wk P) (ren (upr S) P) k ->
  tmeq G x x' A kA -> tmeq G y y' A kA -> tmeq G e e' (tid kA A x y) (kT (lvl kA)) ->
  tmeq G v v' (inst1 P x) k -> VTmEqC G v v' (inst1 P x) k ->
  VTmEqC G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k.
Proof.
  intros E0 EP C Ex Ey Ee Ev Vv. pose proof (cctx_isty _ _ _ (tyeq_wf _ _ _ _ C)) as HA.
  assert (W : forall D s s', wf D -> haspred D -> VSubC D s s' G ->
            redTmC D (subst s (tcoe kA k A P x y e v)) (subst s v) (subst s (inst1 P y)) k /\
            tmeq D (subst s v) (subst s v') (subst s (inst1 P y)) k /\
            tyeq D (subst s (inst1 P y)) (subst s (inst1 P x)) k).
  { intros D s s' Hw Hp V. pose proof (VSubC_refl_l _ _ _ _ V) as Vl.
    pose proof (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HA V)) as HAs.
    pose proof (proj1 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ Hp)
                         (subst_tyeq_c _ _ _ (wf_extC _ _ _ _ _ _ HA Hw Hp V) (hp_var _ _ _ Hp) _ _ _ _ EP
                            (VSubC_up _ _ _ _ _ _ HA Hw Hp V)))) as HPs.
    pose proof (cst_at _ _ _ _ _ _ _ _ HA C Hw Hp V) as Cs.
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ex Vl))) as Tx.
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ey Vl))) as Ty.
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ee Vl))) as Te.
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ Ev Vl) as Evs.
    pose proof (cst_inst_c _ _ _ _ _ _ _ Hp Cs Ty Tx) as Eyx.
    rewrite !subst_inst1 in Evs. rewrite !subst_inst1. cbn [subst] in Te |- *.
    split; [exact (coe_redC _ _ _ _ _ _ _ _ _ Hp HAs HPs Cs Tx Ty Te (proj1 (c_tmeq_typ _ _ _ _ _ Hp Evs)))|].
    split; [exact (eq_conv _ _ _ _ _ _ Evs (tyeq_sym _ _ _ _ Eyx)) | exact Eyx]. }
  apply (VTmEqC_red2 _ _ v _ v').
  - intros D s s' Hw Hp V. exact (proj1 (W D s s' Hw Hp V)).
  - intros D s s' Hw Hp V. destruct (W D s s' Hw Hp V) as [(_ & _ & _ & R) [Evs _]].
    pose proof (subst_tmeq_c _ _ _ Hw Hp _ _ _ _ _ E0 (VSubC_refl_l _ _ _ _ V)) as E0s.
    apply (redTmC_of_eq _ _ _ _ _ Hp); [cbn [subst]; apply reds_one, r_coe; reflexivity|].
    exact (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ E0s) (Typing.eq_trans _ _ _ _ _ _ R Evs)).
  - apply (VTmEqC_conv_at _ _ _ _ _ _ Vv). intros D s s' Hw Hp V _ _.
    split; [exact (proj2 (proj2 (W D s s' Hw Hp V))) | exact (subst_tmeq_ty_c _ _ _ Hw Hp _ _ _ _ _ E0 V)].
Qed.

Lemma f_coeC G A P x y e v kA k : typ G (tcoe kA k A P x y e v) (inst1 P y) k ->
  isty (evar A kA :: G) P k -> tyeq (cctx G A kA) (wk P) (ren (upr S) P) k ->
  typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) -> typ G v (inst1 P x) k ->
  VTmC G v (inst1 P x) k -> VTmC G (tcoe kA k A P x y e v) (inst1 P y) k.
Proof.
  intros T HP C Tx Ty Te Tv Vv.
  exact (f_cong_coeC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ T) (tyeq_refl _ _ _ HP) C
           (eq_refl' _ _ _ _ Tx) (eq_refl' _ _ _ _ Ty) (eq_refl' _ _ _ _ Te) (eq_refl' _ _ _ _ Tv) Vv).
Qed.

Lemma f_coe_irrC G A P x y e v kA k : haspred G -> tyeq (cctx G A kA) (wk P) (ren (upr S) P) k ->
  typ G x A kA -> typ G y A kA -> tmeq G (tcoe kA k A P x y e v) v (inst1 P y) k ->
  VTmC G v (inst1 P x) k -> VTmEqC G (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros Hp C Tx Ty E Vv. apply (VTmEqC_red_l _ _ v).
  - apply RedAtC_of_eq; [intros s; cbn [subst]; apply r_coe; reflexivity | exact E].
  - exact (f_ty_convC _ _ _ _ _ Vv (cst_inst_c _ _ _ _ _ _ _ Hp C Tx Ty)).
Qed.
