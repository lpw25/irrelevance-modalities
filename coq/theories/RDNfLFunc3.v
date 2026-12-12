(** * Functionality in the three variables of the motive of [J].

    [Γ ⊢ a ≡ a' : A], [Γ ⊢ b ≡ b' : A], [Γ ⊢ e ≡ e' : Id(A, a, b)] and
    [Γ, x : A, y : A, p : Id(A, x, y) ⊢ B type] give
    [Γ ⊢ B[a, b, e] ≅ B[a', b', e']]. As for [Functionality.v], by β and
    the congruence of application, here for the code [λx.λy.λp. B]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NSubstTyp Presup Functionality CTy NFund1 RDNfLGen.

Lemma subst_sc_wk a A : subst (scons a tvar) (wk A) = A.
Proof. unfold wk. rewrite subst_ren. apply subst_id. Qed.

Lemma inst3_steps B a b e :
  inst1 (subst (ups (scons b tvar)) (subst (ups (ups (scons a tvar))) B)) e = inst3 B a b e.
Proof.
  unfold inst1, inst3. rewrite !subst_subst. apply subst_ext. intros [|[|[|x]]]; cbn; try reflexivity;
    unfold wk; rewrite ?subst_ren; cbn; rewrite ?subst_ren; cbn; rewrite ?subst_ren; cbn; try reflexivity.
  all: apply subst_id.
Qed.

Lemma Ieq kA A a b : subst (scons b tvar) (subst (ups (scons a tvar)) (tid kA (wk (wk A)) (tvar 1) (tvar 0))) =
  tid kA A a b.
Proof.
  rewrite subst_subst. cbn [subst]. f_equal.
  - unfold wk. rewrite !subst_ren. cbn. apply subst_id.
  - cbn. unfold wk. rewrite subst_ren. cbn. apply subst_id.
Qed.

Lemma Ueq k (s : nat -> tm) : subst s (tsort k) = tsort k.
Proof. reflexivity. Qed.

Theorem func3 D A kA B kB a a' b b' e e' :
  typ (Jctx D A kA) B (tsort kB) (usort kB) -> tmeq D a a' A kA -> tmeq D b b' A kA ->
  tmeq D e e' (tid kA A a b) (kT (lvl kA)) -> tyeq D (inst3 B a b e) (inst3 B a' b' e') kB.
Proof.
  intros TB Ea Eb Ee.
  pose proof (typ_wf _ _ _ _ TB) as wJ. unfold Jctx in wJ.
  destruct (wf_inv_var _ _ _ wJ) as [w2 iI]. destruct (wf_inv_var _ _ _ w2) as [w1 iwA].
  destruct (wf_inv_var _ _ _ w1) as [w0 iA].
  set (I := tid kA (wk (wk A)) (tvar 1) (tvar 0)) in *.
  pose proof (ty_lam _ _ _ _ _ _ iI TB) as Tb2.
  pose proof (ty_lam _ _ _ _ _ _ iwA Tb2) as T1.
  pose proof (functionality_tm _ _ _ _ _ _ _ _ Ea T1) as E1.
  pose proof (wsub_scons _ _ _ _ _ _ (wsub_id _ w0) ltac:(rewrite subst_id; exact (tmeq_typ_l _ _ _ _ _ Ea))) as wa.
  assert (ET1 : inst1 (tpi kA (kpi (kT (lvl kA)) (usort kB)) (wk A) (tpi (kT (lvl kA)) (usort kB) I (tsort kB))) a =
                tpi kA (kpi (kT (lvl kA)) (usort kB)) A (tpi (kT (lvl kA)) (usort kB) (subst (ups (scons a tvar)) I) (tsort kB))).
  { unfold inst1. change (subst (scons a tvar) (tpi kA (kpi (kT (lvl kA)) (usort kB)) (wk A) (tpi (kT (lvl kA)) (usort kB) I (tsort kB)))) with
      (tpi kA (kpi (kT (lvl kA)) (usort kB)) (subst (scons a tvar) (wk A)) (tpi (kT (lvl kA)) (usort kB) (subst (ups (scons a tvar)) I) (tsort kB))).
    rewrite subst_sc_wk. reflexivity. }
  rewrite ET1 in E1.
  pose proof (sub_isty _ _ _ _ _ iI (wsub_upw _ _ _ _ _ w2 wa)) as iIa. rewrite subst_sc_wk in iIa.
  assert (iB2 : isty (evar A kA :: D) (tpi (kT (lvl kA)) (usort kB) (subst (ups (scons a tvar)) I) (tsort kB)) (kpi (kT (lvl kA)) (usort kB))).
  { apply isty_pi_c; [exact iIa |]. apply isty_sort. apply wf_var; [exact (isty_wf _ _ _ iIa) | exact iIa]. }
  pose proof (cong_app _ _ _ _ _ _ _ _ _ E1 Eb iB2) as E2.
  assert (ET2 : inst1 (tpi (kT (lvl kA)) (usort kB) (subst (ups (scons a tvar)) I) (tsort kB)) b =
                tpi (kT (lvl kA)) (usort kB) (tid kA A a b) (tsort kB)).
  { unfold inst1. change (subst (scons b tvar) (tpi (kT (lvl kA)) (usort kB) (subst (ups (scons a tvar)) I) (tsort kB))) with
      (tpi (kT (lvl kA)) (usort kB) (subst (scons b tvar) (subst (ups (scons a tvar)) I)) (tsort kB)).
    unfold I. rewrite Ieq. reflexivity. }
  rewrite ET2 in E2.
  pose proof (typ_isty _ _ _ _ (tmeq_typ_l _ _ _ _ _ Ee)) as iId.
  assert (iU : isty (evar (tid kA A a b) (kT (lvl kA)) :: D) (tsort kB) (usort kB))
    by (apply isty_sort, wf_var; [exact w0 | exact iId]).
  pose proof (cong_app _ _ _ _ _ _ _ _ _ E2 Ee iU) as E3.
  assert (beta3 : forall x y p, typ D x A kA -> typ D y A kA -> typ D p (tid kA A x y) (kT (lvl kA)) ->
    tmeq D (tapp (usort kB) (tapp (kpi (kT (lvl kA)) (usort kB))
              (inst1 (tlam (kpi (kT (lvl kA)) (usort kB)) (wk A) (tlam (usort kB) I B)) x) y) p)
           (inst3 B x y p) (tsort kB) (usort kB)).
  { intros x y p Tx Ty Tp.
    pose proof (wsub_scons _ _ _ _ _ _ (wsub_id _ w0) ltac:(rewrite subst_id; exact Tx)) as wx.
    pose proof (wsub_upw _ _ _ _ _ w2 wx) as wx1.
    pose proof (sub_typ _ _ _ _ _ _ Tb2 wx1) as Tb2x.
    assert (Tyx : typ D y (subst (scons x tvar) (wk A)) kA) by (rewrite subst_sc_wk; exact Ty).
    pose proof (pi_beta _ _ _ _ _ _ _ Tb2x Tyx) as B1.
    assert (EB1 : inst1 (subst (ups (scons x tvar)) (tpi (kT (lvl kA)) (usort kB) I (tsort kB))) y =
                  tpi (kT (lvl kA)) (usort kB) (tid kA A x y) (tsort kB)).
    { unfold inst1. change (subst (scons y tvar) (subst (ups (scons x tvar)) (tpi (kT (lvl kA)) (usort kB) I (tsort kB)))) with
        (tpi (kT (lvl kA)) (usort kB) (subst (scons y tvar) (subst (ups (scons x tvar)) I)) (tsort kB)).
      unfold I. rewrite Ieq. reflexivity. }
    rewrite EB1 in B1.
    pose proof (typ_isty _ _ _ _ Tp) as iIdx.
    assert (iUx : isty (evar (tid kA A x y) (kT (lvl kA)) :: D) (tsort kB) (usort kB))
      by (apply isty_sort, wf_var; [exact w0 | exact iIdx]).
    pose proof (cong_app _ _ _ _ _ _ _ _ _ B1 (eq_refl' _ _ _ _ Tp) iUx) as B2.
    eapply eq_trans; [exact B2 |].
    (* the inner β *)
    pose proof (sub_isty _ _ _ _ _ iwA wx) as iwAx. rewrite subst_sc_wk in iwAx.
    assert (wy : wsub D (scons y (scons x tvar)) (evar (wk A) kA :: evar A kA :: D)).
    { apply wsub_scons; [exact wx | rewrite subst_sc_wk; exact Ty]. }
    pose proof (wsub_upw _ _ _ _ _ wJ wy) as wy1.
    pose proof (sub_typ _ _ _ _ _ _ TB wy1) as TBy.
    assert (EI : subst (scons y (scons x tvar)) I = tid kA A x y).
    { unfold I. cbn [subst]. f_equal. unfold wk. rewrite !subst_ren. cbn. apply subst_id. }
    rewrite EI in TBy.
    pose proof (pi_beta _ _ _ _ _ _ _ TBy Tp) as B3.
    assert (EL : inst1 (subst (ups (scons x tvar)) (tlam (usort kB) I B)) y =
                 tlam (usort kB) (tid kA A x y) (subst (ups (scons y (scons x tvar))) B)).
    { unfold inst1. change (subst (scons y tvar) (subst (ups (scons x tvar)) (tlam (usort kB) I B))) with
        (tlam (usort kB) (subst (scons y tvar) (subst (ups (scons x tvar)) I))
                         (subst (ups (scons y tvar)) (subst (ups (ups (scons x tvar))) B))).
      unfold I. rewrite Ieq. f_equal. rewrite subst_subst. apply subst_ext.
      intros [|[|[|z]]]; cbn; try reflexivity; unfold wk; rewrite ?subst_ren; cbn; rewrite ?subst_ren; cbn;
        try reflexivity; first [apply subst_id | symmetry; apply ren_as_subst]. }
    rewrite EL. cbn [inst1] in B3.
    assert (E4 : inst1 (subst (ups (scons y (scons x tvar))) B) p = inst3 B x y p).
    { unfold inst1, inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|z]]]; cbn; try reflexivity;
        unfold wk; rewrite ?subst_ren; cbn; try reflexivity; first [apply subst_id | symmetry; apply ren_as_subst]. }
    rewrite E4 in B3. exact B3. }
  pose proof (tmeq_typ_l _ _ _ _ _ Ea) as Ta. pose proof (tmeq_typ_r _ _ _ _ _ Ea) as Ta'.
  pose proof (tmeq_typ_l _ _ _ _ _ Eb) as Tb. pose proof (tmeq_typ_r _ _ _ _ _ Eb) as Tb'.
  pose proof (tmeq_typ_l _ _ _ _ _ Ee) as Te.
  assert (Te' : typ D e' (tid kA A a' b') (kT (lvl kA))).
  { apply (ty_conv _ _ (tid kA A a b)); [exact (tmeq_typ_r _ _ _ _ _ Ee) |].
    apply tyeq_decode, cong_id; [apply eq_refl', isty_code, iA | exact Ea | exact Eb]. }
  pose proof (beta3 _ _ _ Ta Tb Te) as L. pose proof (beta3 _ _ _ Ta' Tb' Te') as R.
  apply tyeq_decode. change (inst1 (tsort kB) e) with (tsort kB) in E3.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ L) (eq_trans _ _ _ _ _ _ E3 R)).
Qed.

Print Assumptions func3.

Section F3.
Variables (D : ctx) (A : tm) (kA : kind) (B : tm) (kB : kind).
Hypothesis TB : typ (Jctx D A kA) B (tsort kB) (usort kB).

Let lI := kT (lvl kA).
Let kU := usort kB.
Let I := tid kA (wk (wk A)) (tvar 1) (tvar 0).

Lemma f3_body : typ (evar (wk A) kA :: evar A kA :: D) (tlam kU I B) (tpi lI kU I (tsort kB)) (kpi lI kU).
Proof. apply ty_lam; [exact (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ TB))) | exact TB]. Qed.

End F3.
