(** * Head expansion at phase 0: the [unpack] case (deep conservativity, D4).

    A type that is stuck at phase 0 can have a ¶-normal form headed by a
    type former, because [unpack], [letbox] and [coe] compute under [¶]
    ([RDN0Obstr.v]). The revised normalisation plan needs such a type to
    be phase-0 equal to the former applied to phase-0 components ("head
    expansion"). This file checks the case that was open: a stuck
    [unpack] whose body is a [Π]-code, where the [∃]-family [B] depends on
    the index [i] (validity only) and both the domain [D] and the codomain
    [E] depend on the witness [x]:

    [unpack s as [i]x in Π(y : D).E
       ≡ Π(y : unpack s as [i]x in D). (unpack s as [i]x in λy.E) y]

    The domain is re-unpacked. The codomain is re-unpacked at the
    *dependent* motive [z ↦ Π(y : unpack z as [i]x in D). U], whose
    instance at [[i]x] is [Π(y : D).U] by [∃]-β, so that the body [λy.E]
    is typed; applying it to [y] recovers [E]. The equation itself is
    full [∃]-η with commuting conversions ([STEscape.exists_eta_full]),
    instantiated at the term [Π(y : unpack z D). (unpack z (λy.E)) y]
    of the context [z : ∃(i:A).B]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NDecl NLift NRed
  ShapeTransparency Presup DeclAdm Functionality STEscape.

(** ** Renaming the body premise of [unpack] *)

Lemma wren_cstb E' r D0 A0 B0 kA k : wren E' r D0 -> isty D0 A0 kA -> isty (evar A0 kA :: D0) B0 k ->
  wren (erestr :: elock Msharp :: evar (wk (ren (upr r) B0)) k :: evar (wk (ren r A0)) kA :: evar (ren r A0) kA :: E')
    (upr (upr (upr r)))
    (erestr :: elock Msharp :: evar (wk B0) k :: evar (wk A0) kA :: evar A0 kA :: D0).
Proof.
  intros w HA HB.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA1.
  pose proof (wren_up_isty _ _ _ _ _ HA1 w) as w1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (ren_isty _ _ _ _ _ HA2 w1) as HA2'.
  pose proof (wren_up_isty _ _ _ _ _ HA2' w1) as w2.
  pose proof (isty_wk _ _ _ _ _ HB HA2) as HB2.
  pose proof (ren_isty _ _ _ _ _ HB2 w2) as HB2'.
  pose proof (wren_up_isty _ _ _ _ _ HB2' w2) as w3.
  pose proof (wren_restr _ _ _ (wren_lock Msharp _ _ _ w3)) as w4.
  rewrite !ren_wk in w4. exact w4.
Qed.

Lemma cstb_ren E' r D0 A0 B0 c T kA k kC : wren E' r D0 -> isty D0 A0 kA -> isty (evar A0 kA :: D0) B0 k ->
  tmeq (erestr :: elock Msharp :: evar (wk B0) k :: evar (wk A0) kA :: evar A0 kA :: D0)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) T) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk (ren (upr r) B0)) k :: evar (wk (ren r A0)) kA :: evar (ren r A0) kA :: E')
    (ren (upr S) (ren (upr (upr r)) c)) (ren (upr (upr S)) (ren (upr (upr r)) c))
    (ren (upr S) (ren (upr (upr r)) T)) kC.
Proof.
  intros w HA HB H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_cstb _ _ _ _ _ _ _ w HA HB)) as H'.
  rewrite !ren_ren in H' |- *.
  replace (ren (fun n => upr S (upr (upr r) n)) c) with (ren (fun n => upr (upr (upr r)) (upr S n)) c)
    by (apply ren_ext; intros [|[|n]]; reflexivity).
  replace (ren (fun n => upr (upr S) (upr (upr r) n)) c) with (ren (fun n => upr (upr (upr r)) (upr (upr S) n)) c)
    by (apply ren_ext; intros [|[|n]]; reflexivity).
  replace (ren (fun n => upr S (upr (upr r) n)) T) with (ren (fun n => upr (upr (upr r)) (upr S n)) T)
    by (apply ren_ext; intros [|[|n]]; reflexivity).
  exact H'.
Qed.

(** ** Syntactic lemmas *)

Notation SS := (fun n => S (S n)).

Lemma ren_upr2_packI r C kA k :
  ren (upr (upr r)) (subst (packI kA k) C) = subst (packI kA k) (ren (upr r) C).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma inst1_uprS_var0 t : inst1 (ren (upr S) t) (tvar 0) = t.
Proof. unfold inst1. rewrite subst_ren. apply subst_var_id. intros [|n]; reflexivity. Qed.

Lemma inst2_upr2SS c : inst2 (ren (upr (upr SS)) c) (tvar 1) (tvar 0) = c.
Proof. unfold inst2. rewrite subst_ren. apply subst_var_id. intros [|[|n]]; reflexivity. Qed.

Lemma inst1_uprSS_pack C kA k : inst1 (ren (upr SS) C) (tpack kA k (tvar 1) (tvar 0)) = subst (packI kA k) C.
Proof. unfold inst1. rewrite subst_ren. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_unpackS kA k kC A B C c :
  subst (packI kA k) (tunpack kA k kC (ren S A) (ren (upr S) B) (ren (upr S) C) (ren (upr (upr S)) c) (tvar 0)) =
  tunpack kA k kC (ren SS A) (ren (upr SS) B) (ren (upr SS) C) (ren (upr (upr SS)) c) (tpack kA k (tvar 1) (tvar 0)).
Proof.
  cbn [subst]. f_equal; rewrite subst_ren, ren_as_subst; apply subst_ext;
    intros [|[|[|n]]]; reflexivity.
Qed.

Lemma inst1_unpackS kA k kC A B C c s :
  inst1 (tunpack kA k kC (ren S A) (ren (upr S) B) (ren (upr S) C) (ren (upr (upr S)) c) (tvar 0)) s =
  tunpack kA k kC A B C c s.
Proof.
  unfold inst1. cbn [subst]. f_equal; rewrite subst_ren; apply subst_var_id; intros [|[|[|n]]]; reflexivity.
Qed.

(** ** Renamed [unpack]s *)

Section Ren.
Variables (G : ctx) (A B C c : tm) (kA k kC : kind).
Hypothesis HA : isty G A kA.
Hypothesis HB : isty (evar A kA :: G) B k.
Hypothesis Hc : tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k.
Hypothesis HC : isty (evar (texists kA k A B) (kpi kA k) :: G) C kC.
Hypothesis Hcc : typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC.
Hypothesis Hci : tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC.

Section At.
Variables (Q : ctx) (r : nat -> nat).
Hypothesis w : wren Q r G.

Let HA' := ren_isty _ _ _ _ _ HA w.
Let w1 := wren_up_isty _ _ _ _ _ HA' w.
Let HB' := ren_isty _ _ _ _ _ HB w1.
Let w2 := wren_up_isty _ _ _ _ _ HB' w1.
Let Hc' := cst_ren_st _ _ _ _ _ _ _ w HA Hc.

Lemma ren_unpack_prem :
  isty (evar (texists kA k (ren r A) (ren (upr r) B)) (kpi kA k) :: Q) (ren (upr r) C) kC /\
  typ (evar (ren (upr r) B) k :: evar (ren r A) kA :: Q) (ren (upr (upr r)) c) (subst (packI kA k) (ren (upr r) C)) kC /\
  tmeq (erestr :: elock Msharp :: evar (wk (ren (upr r) B)) k :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: Q)
    (ren (upr S) (ren (upr (upr r)) c)) (ren (upr (upr S)) (ren (upr (upr r)) c))
    (ren (upr S) (subst (packI kA k) (ren (upr r) C))) kC.
Proof.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HX].
  pose proof (ren_isty _ _ _ _ _ HX w) as HX'.
  split; [| split].
  - pose proof (ren_isty _ _ _ _ _ HC (wren_up_isty _ _ _ _ _ HX' w)) as H. exact H.
  - pose proof (ren_typ _ _ _ _ _ _ Hcc w2) as H. rewrite ren_upr2_packI in H. exact H.
  - pose proof (cstb_ren _ _ _ _ _ _ _ _ _ _ w HA HB Hci) as H. rewrite ren_upr2_packI in H. exact H.
Qed.

Lemma ren_unpack_typ t : typ Q t (texists kA k (ren r A) (ren (upr r) B)) (kpi kA k) ->
  typ Q (tunpack kA k kC (ren r A) (ren (upr r) B) (ren (upr r) C) (ren (upr (upr r)) c) t)
    (inst1 (ren (upr r) C) t) kC.
Proof.
  intros Ht. destruct ren_unpack_prem as (P4 & P5 & P6).
  exact (ty_unpack _ _ _ _ _ _ _ _ _ HA' HB' Hc' P4 P5 P6 Ht).
Qed.

Lemma ren_unpack_beta a t : typ Q a (ren r A) kA -> typ Q t (inst1 (ren (upr r) B) a) k ->
  tmeq Q (tunpack kA k kC (ren r A) (ren (upr r) B) (ren (upr r) C) (ren (upr (upr r)) c) (tpack kA k a t))
    (inst2 (ren (upr (upr r)) c) a t) (inst1 (ren (upr r) C) (tpack kA k a t)) kC.
Proof.
  intros Ha Ht. destruct ren_unpack_prem as (P4 & P5 & P6).
  exact (exists_beta _ _ _ _ _ _ _ _ _ _ HA' HB' Hc' P4 P5 P6 Ha Ht).
Qed.

End At.

(** The two instances: at [z : ∃(i:A).B] (scrutinee [z]), and at
    [i : A, x : B] (scrutinee [[i]x]). *)

Lemma wf_Z : wf (evar (texists kA k A B) (kpi kA k) :: G).
Proof. exact (isty_wf _ _ _ HC). Qed.

Lemma wren_Z : wren (evar (texists kA k A B) (kpi kA k) :: G) S G.
Proof. exact (wren_wk1 _ _ _ wf_Z). Qed.

Lemma wren_Gb : wren (evar B k :: evar A kA :: G) SS G.
Proof.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HB) as Hw2.
  exact (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ (isty_wf _ _ _ HB))).
Qed.

Lemma unpackZ_typ :
  typ (evar (texists kA k A B) (kpi kA k) :: G)
    (tunpack kA k kC (ren S A) (ren (upr S) B) (ren (upr S) C) (ren (upr (upr S)) c) (tvar 0)) C kC.
Proof.
  rewrite <- (inst1_uprS_var0 C) at 2. apply ren_unpack_typ; [exact wren_Z |].
  change (texists kA k (ren S A) (ren (upr S) B)) with (wk (texists kA k A B)).
  apply ty_var; [exact wf_Z | apply look_here].
Qed.

Lemma unpackZ_beta :
  tmeq (evar B k :: evar A kA :: G)
    (subst (packI kA k) (tunpack kA k kC (ren S A) (ren (upr S) B) (ren (upr S) C) (ren (upr (upr S)) c) (tvar 0)))
    c (subst (packI kA k) C) kC.
Proof.
  rewrite packI_unpackS. rewrite <- (inst2_upr2SS c) at 2. rewrite <- inst1_uprSS_pack.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HB) as Hw2.
  apply ren_unpack_beta; [exact wren_Gb | |].
  - rewrite <- st_wk2. apply ty_var; [exact Hw2 | apply look_there, look_here].
  - rewrite <- st_inst_r2. apply ty_var; [exact Hw2 | apply look_here].
Qed.

End Ren.

(** ** Head expansion of a stuck [unpack] with a [Π]-code body *)

Section Pi.
Variables (G : ctx) (A B D E s : tm) (kA k kD kE : kind).
Let X := texists kA k A B.
Let Gb := evar B k :: evar A kA :: G.
Let Gc := erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G.
Hypothesis HA : isty G A kA.
Hypothesis HB : isty (evar A kA :: G) B k.
Hypothesis Hc : tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k.
Hypothesis Hs : typ G s X (kpi kA k).
Hypothesis HD : typ Gb D (tsort kD) (usort kD).
Hypothesis HE : typ (evar D kD :: Gb) E (tsort kE) (usort kE).
(** The body's constancy in the index, componentwise. (Under [¶],
    injectivity of [Π]-codes, from layer C, gives these from the
    constancy of the [Π]-code.) *)
Hypothesis cD : tmeq Gc (ren (upr S) D) (ren (upr (upr S)) D) (tsort kD) (usort kD).
Hypothesis cE : tmeq (evar (ren (upr S) D) kD :: Gc) (ren (upr (upr S)) E) (ren (upr (upr (upr S))) E)
  (tsort kE) (usort kE).

Let Z := evar X (kpi kA k) :: G.
Let kF := kpi kD (usort kE).
Let kU := kpi kD kE.

(** [unpack z as [i]x in D], in [Γ, z]. *)
Definition dZ := tunpack kA k (usort kD) (ren S A) (ren (upr S) B) (ren (upr S) (tsort kD)) (ren (upr (upr S)) D) (tvar 0).
(** The motive [z ↦ Π(y : unpack z D). U], and the body [λy.E]. *)
Definition CF := tpi kD (usort kE) dZ (tsort kE).
Definition cF := tlam (usort kE) D E.
(** [unpack z as [i]x in λy.E], at the motive [CF]. *)
Definition uF := tunpack kA k kF (ren S A) (ren (upr S) B) (ren (upr S) CF) (ren (upr (upr S)) cF) (tvar 0).
(** The expansion, as a term in [Γ, z]. *)
Definition dd := tpi kD kE dZ (tapp (usort kE) (wk uF) (tvar 0)).

Lemma HX : isty G X (kpi kA k).
Proof. exact (typ_isty _ _ _ _ Hs). Qed.

Lemma wfZ : wf Z.
Proof. exact (wf_var _ _ _ (isty_wf _ _ _ HX) HX). Qed.

Lemma HCD : isty Z (tsort kD) (usort kD).
Proof. exact (isty_univ _ _ wfZ). Qed.

Lemma T_dZ : typ Z dZ (tsort kD) (usort kD).
Proof.
  exact (unpackZ_typ G A B (tsort kD) D kA k (usort kD) HA HB Hc HCD HD cD).
Qed.

Lemma B_dZ : tmeq Gb (subst (packI kA k) dZ) D (tsort kD) (usort kD).
Proof. exact (unpackZ_beta G A B (tsort kD) D kA k (usort kD) HA HB Hc HCD HD cD). Qed.

Lemma HCF : isty Z CF kF.
Proof.
  apply decode. apply ty_piform; [exact T_dZ |].
  apply isty_code, isty_univ. exact (wf_var _ _ _ wfZ (decode _ _ _ T_dZ)).
Qed.

Lemma wfGb : wf Gb.
Proof. exact (wf_var _ _ _ (isty_wf _ _ _ HB) HB). Qed.

(** [Π(y : D). U ≅ Π(y : unpack [i]x D). U] in [Γ, i, x]. *)
Lemma tyF : tyeq Gb (tpi kD (usort kE) D (tsort kE)) (subst (packI kA k) CF) kF.
Proof.
  apply tyeq_decode. unfold CF. cbn [subst].
  apply cong_pi; [exact (eq_sym _ _ _ _ _ B_dZ) |].
  apply eq_refl', isty_code, isty_univ. exact (wf_var _ _ _ wfGb (decode _ _ _ HD)).
Qed.

Lemma HcF : typ Gb cF (subst (packI kA k) CF) kF.
Proof.
  eapply ty_conv; [| exact tyF]. apply ty_lam; [exact (decode _ _ _ HD) | exact HE].
Qed.

Lemma wren_cb : wren Gc (upr S) Gb.
Proof.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (wf_var _ _ _ (isty_wf _ _ _ HA2) HA2) as Hw1.
  pose proof (wren_up_isty _ _ _ _ _ (isty_wk _ _ _ _ _ HB HA2) (wren_wk1 _ _ _ Hw1)) as w1.
  pose proof (wren_wf _ _ _ w1) as Hw.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ (wf_lock _ _ Hw)) (wren_sharp_in _ Hw)) as W0. cbn beta in W0.
  exact (wren_comp _ _ _ _ _ W0 w1).
Qed.

Lemma HiF : tmeq Gc (ren (upr S) cF) (ren (upr (upr S)) cF) (ren (upr S) (subst (packI kA k) CF)) kF.
Proof.
  pose proof (ren_tyeq _ _ _ _ _ _ tyF wren_cb) as T. cbn [ren] in T.
  eapply eq_conv; [| exact T]. unfold cF. cbn [ren].
  apply cong_lam; [exact (tyeq_decode _ _ _ _ cD) | exact cE].
Qed.

Lemma T_uF : typ Z uF CF kF.
Proof. exact (unpackZ_typ G A B CF cF kA k kF HA HB Hc HCF HcF HiF). Qed.

Lemma B_uF : tmeq Gb (subst (packI kA k) uF) cF (subst (packI kA k) CF) kF.
Proof. exact (unpackZ_beta G A B CF cF kA k kF HA HB Hc HCF HcF HiF). Qed.

Lemma T_dd : typ Z dd (tsort kU) (usort kU).
Proof.
  unfold dd, kU. apply ty_piform; [exact T_dZ |].
  pose proof (wf_var _ _ _ wfZ (decode _ _ _ T_dZ)) as Hw1.
  change (tsort kE) with (inst1 (tsort kE) (tvar 0)).
  eapply ty_app.
  - pose proof (ty_wk _ _ _ _ _ _ T_uF (decode _ _ _ T_dZ)) as H. unfold CF in H. cbn [wk ren] in H. exact H.
  - apply ty_var; [exact Hw1 | apply look_here].
  - apply isty_univ. constructor; [exact Hw1 | apply isty_wk; apply decode; exact T_dZ].
Qed.

(** The body equation [Π(y:D).E ≡ dd[[i]x/z]] in [Γ, i, x]. *)
Lemma body_eq : tmeq Gb (tpi kD kE D E) (subst (packI kA k) dd) (tsort kU) (usort kU).
Proof.
  unfold dd, kU. cbn [subst]. rewrite subst_wk. cbn [ups].
  apply cong_pi; [exact (eq_sym _ _ _ _ _ B_dZ) |].
  pose proof (decode _ _ _ HD) as HDi.
  pose proof (wf_var _ _ _ wfGb HDi) as Hw1.
  pose proof (eq_conv _ _ _ _ _ _ B_uF (tyeq_sym _ _ _ _ tyF)) as E1.
  pose proof (eq_wk _ _ _ _ _ _ _ E1 HDi) as E2. cbn [wk ren] in E2.
  assert (T0 : typ (evar D kD :: Gb) (tvar 0) (wk D) kD) by (apply ty_var; [exact Hw1 | apply look_here]).
  pose proof (cong_app _ _ _ _ _ _ _ _ _ E2 (eq_refl' _ _ _ _ T0)
                (isty_univ _ _ (wf_var _ _ _ Hw1 (isty_wk _ _ _ _ _ HDi HDi)))) as E3.
  cbn [inst1 subst] in E3.
  assert (HE' : typ (evar (wk D) kD :: evar D kD :: Gb) (ren (upr S) E) (tsort kE) (usort kE)).
  { pose proof (ren_typ _ _ _ _ _ _ HE (wren_up_isty _ _ _ _ _ (isty_wk _ _ _ _ _ HDi HDi) (wren_wk1 _ _ _ Hw1))) as H.
    exact H. }
  pose proof (pi_beta _ _ _ _ _ _ _ HE' T0) as E4. rewrite inst1_uprS_var0 in E4. cbn [inst1 subst] in E4.
  unfold cF in E3. cbn [wk ren] in E3.
  exact (eq_sym _ _ _ _ _ (eq_trans _ _ _ _ _ _ E3 E4)).
Qed.

Lemma cst_body : tmeq Gc (ren (upr S) (tpi kD kE D E)) (ren (upr (upr S)) (tpi kD kE D E))
  (ren (upr S) (subst (packI kA k) (tsort kU))) (usort kU).
Proof. cbn [ren subst]. apply cong_pi; [exact cD | exact cE]. Qed.

(** **Head expansion.** A stuck [unpack] of a [Π]-code is the [Π]-code of
    re-unpacked components. *)
Theorem unpack_pi_expand :
  tmeq G (tunpack kA k (usort kU) A B (tsort kU) (tpi kD kE D E) s)
    (tpi kD kE (tunpack kA k (usort kD) A B (tsort kD) D s)
       (tapp (usort kE) (wk (tunpack kA k kF A B CF cF s)) (tvar 0)))
    (tsort kU) (usort kU).
Proof.
  pose proof (exists_eta_full _ _ _ _ _ _ _ _ _ HA HB Hc T_dd Hs) as E1.
  assert (E2 : tmeq G (tunpack kA k (usort kU) A B (tsort kU) (tpi kD kE D E) s)
                 (tunpack kA k (usort kU) A B (tsort kU) (subst (packI kA k) dd) s) (inst1 (tsort kU) s) (usort kU)).
  { apply cong_unpack; try assumption.
    - apply tyeq_refl', HA.
    - apply tyeq_refl', HB.
    - apply tyeq_refl', isty_univ, wfZ.
    - exact body_eq.
    - exact cst_body.
    - exact (exists_body_cst _ _ _ _ _ _ _ _ HA HB Hc T_dd).
    - apply eq_refl', Hs. }
  pose proof (eq_trans _ _ _ _ _ _ E2 E1) as Ef. cbn [inst1 subst] in Ef.
  unfold dd, dZ, uF in Ef. unfold inst1 in Ef. cbn [subst] in Ef. rewrite subst_wk in Ef.
  fold (inst1 (tunpack kA k kF (ren S A) (ren (upr S) B) (ren (upr S) CF) (ren (upr (upr S)) cF) (tvar 0)) s) in Ef.
  rewrite inst1_unpackS in Ef. cbn [ups scons] in Ef.
  replace (tunpack kA k (usort kD) (subst (scons s tvar) (ren S A)) (subst (ups (scons s tvar)) (ren (upr S) B))
             (subst (ups (scons s tvar)) (ren (upr S) (tsort kD))) (subst (ups_n 2 (scons s tvar)) (ren (upr (upr S)) D)) s)
    with (tunpack kA k (usort kD) A B (tsort kD) D s) in Ef.
  - exact Ef.
  - symmetry. f_equal; rewrite subst_ren; apply subst_var_id; intros [|[|[|n]]]; reflexivity.
Qed.

End Pi.

Print Assumptions unpack_pi_expand.
