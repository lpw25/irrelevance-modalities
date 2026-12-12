(** * The fundamental lemma: [J] on a normal neutral (milestone 4i).

    The motive is normalised in the context of the neutral's inferred
    identity type, at the three generic variables (reflected in packs for
    the normal components); the branch at a generic variable; and the
    result type at the evaluated arguments. The result is a normal
    neutral [J], reflected at the normal code of the instantiated motive. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2
  RDNfLFund3 RDNfLFund4 RDNfLFund5 RDNfLFunc3 RDNfLFundJ RDNfLJctx.

(** ** Syntax *)

Lemma subst_wk3 s A : subst (ups_n 3 s) (wk (wk (wk A))) = wk (wk (wk (subst s A))).
Proof. cbn [ups_n]. rewrite !subst_wk. reflexivity. Qed.

Lemma wk3_ren t : wk (wk (wk t)) = ren (fun n => S (S (S n))) t.
Proof. unfold wk. rewrite !ren_ren. reflexivity. Qed.

Lemma inst3_ups3 B x y z s : inst3 (subst (ups_n 3 s) B) x y z = subst (scons z (scons y (scons x s))) B.
Proof.
  unfold inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|m]]]; cbn; try reflexivity.
  unfold wk. rewrite !subst_ren. cbn. apply subst_id.
Qed.

Definition rhoR (kA : kind) : nat -> tm := scons (trefl kA (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n)))).
Definition sigR (kA : kind) (s : nat -> tm) : nat -> tm :=
  scons (trefl kA (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun x => ren S (s x)))).

Lemma reflsub kA s B : subst (rhoR kA) (subst (ups_n 3 s) B) = subst (sigR kA s) B.
Proof.
  rewrite subst_subst. apply subst_ext. intros [|[|[|m]]]; cbn; try reflexivity.
  unfold wk. rewrite !subst_ren. cbn. rewrite ren_as_subst. reflexivity.
Qed.

Lemma reflinst_ups kA s B : subst (ups s) (reflinst kA B) = subst (sigR kA s) B.
Proof. rewrite subst_reflinst. unfold reflinst. fold (rhoR kA). apply reflsub. Qed.

Lemma subst_I2 kA A x y s : subst (scons y (scons x s)) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) = tid kA (subst s A) x y.
Proof. cbn [subst]. rewrite !subst_scons_wk. reflexivity. Qed.

Lemma nhp_J G A k : ~ haspred G -> ~ haspred (Jctx G A k).
Proof. intros H. unfold Jctx. apply nhp_var, nhp_var, nhp_var, H. Qed.

Lemma Wr_wk3 D A0 kA : W D -> wf (Jctx D A0 kA) -> Wr (Jctx D A0 kA) (fun n => S (S (S n))) D.
Proof.
  intros w wJ. unfold Jctx in *. pose proof wJ as wJ'.
  destruct (wf_inv_var _ _ _ wJ') as [w2 _]. destruct (wf_inv_var _ _ _ w2) as [w1 _].
  split; [| exact (nhp_var _ _ _ (nhp_var _ _ _ (nhp_var _ _ _ (proj2 w))))].
  apply (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ wJ)). apply (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ w2)). exact (wren_wk1 _ _ _ w1).
Qed.

Theorem J_ne : J_ne_stmt.
Proof.
  intros n IHF IHC kA kB A B d a b e G D s l0 N k0 P L iA iB Td Ta Tb Te mt Hn Ss nkB HR sk EN Pe
    (nn & T0 & kn & ne & skn & hT0 & mT0 & ET0 & mnn & Enn).
  cbn in L. pose proof mt as mt0. cbn in mt. destruct mt as (mA & mB & md & ma & mb & me).
  pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as HnD.
  pose proof (SS_mltt _ _ _ Ss) as msub.
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs.
  pose proof (sub_typ _ _ _ _ _ _ Ta ws) as Tas. pose proof (sub_typ _ _ _ _ _ _ Tb ws) as Tbs.
  pose proof (sub_typ _ _ _ _ _ _ Te ws) as Tes. cbn [subst] in Tes.
  pose proof (typ_isty _ _ _ _ Tes) as iIds.
  assert (nk : notP (kT (lvl kA))) by exact Logic.I.
  assert (nk0 : notP k0) by (eapply samecls_notP; [apply samecls_sym, sk | exact nk]).
  assert (nkn : notP kn) by (eapply samecls_notP; [apply samecls_sym, skn | exact nk0]).
  (* the pack *)
  pose proof (R_head_c _ _ _ _ _ (tid kA (subst s A) (subst s a) (subst s b)) HR nk0 Logic.I Logic.I
                ltac:(cbn; discriminate) EN) as Hh.
  destruct (HN_id_inv _ _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk0 Hh) as (kA1 & A1 & a1 & b1 & EN1 & _). subst N.
  destruct (R_id_inv _ _ _ _ _ _ _ _ HR nk0) as (PA & kl & iN & _ & mA1 & ma1 & mb1 & L0 & pa1 & pb1 & pe).
  destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ HnD iIds iN EN) as (<- & EA1 & Ea1 & Eb1).
  (* the neutral's type *)
  pose proof (neLx_typ _ _ _ _ _ ne) as Tn. pose proof (typ_isty _ _ _ _ Tn) as iT0.
  pose proof (HN_eq_head _ _ _ _ _ _ HnD (LR_HN _ _ _ _ _ _ HR) nk0 hT0 nkn (tyeqk_sym _ _ _ _ ET0)) as Hh0.
  destruct (HN_id_inv _ _ _ _ _ _ _ hT0 nkn Hh0) as (kA2 & A0 & a0 & b0 & -> & hA0).
  assert (ET0s : tyeqk D (tid kA2 A0 a0 b0) (tid kA (subst s A) (subst s a) (subst s b)) kn).
  { eapply tyeqk_trans; [exact ET0 |]. apply (tyeqk_samecls _ _ _ k0); [apply samecls_sym, skn | apply tyeqk_sym, EN]. }
  destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ HnD iT0 iIds ET0s) as (-> & EA0 & Ea0 & Eb0).
  cbn in mT0. destruct mT0 as (mA0 & ma0 & mb0).
  destruct (comps_id _ _ _ _ _ _ iT0) as (TA0 & Ta0 & Tb0). pose proof (decode _ _ _ TA0) as iA0.
  pose proof (isty_id_c _ _ _ _ _ iA0 Ta0 Tb0) as iId0.
  assert (skk : samecls kn (kT (lvl kA))) by (eapply samecls_trans; eassumption).
  pose proof (typ_to _ _ _ _ _ _ Tn (tyeqk_refl _ _ _ iT0) skk iId0) as Tnk.
  pose proof (TmC_to _ _ _ _ _ _ _ Enn (tyeqk_sym _ _ _ _ EN) sk iIds) as Enn'.
  pose proof (eq_trans _ _ _ _ _ _ EA0 EA1) as EA01.
  pose proof (tyeq_decode _ _ _ _ EA0) as EA0t.
  (* the motive, in the context of the neutral's type *)
  pose proof (sub_typ _ _ _ _ _ _ (isty_code _ _ _ iB) (wsub_Jctxw _ _ _ _ _ (isty_wf _ _ _ iB) ws)) as TBs.
  pose proof (Jconv_typ _ _ _ _ _ _ _ EA0 TBs) as TB0.
  pose proof (typ_wf _ _ _ _ TB0) as wJ.
  pose proof (Wr_wk3 _ _ _ w wJ) as wr3.
  destruct (R_wk _ _ _ _ _ L0 _ _ wr3) as (Q3 & HQ3 & _).
  assert (E3 : tyeqk (Jctx D A0 kA) (wk (wk (wk A0))) (ren (fun n => S (S (S n))) A1) kA).
  { rewrite wk3_ren. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA01) (proj1 wr3)). }
  assert (hA03 : HN (Jctx D A0 kA) (wk (wk (wk A0))) kA).
  { rewrite wk3_ren. exact (HN_ren _ _ _ hA0 _ _ (proj1 wr3)). }
  assert (mA03 : mlttS (wk (wk (wk A0)))) by (unfold wk; repeat apply mlttS_ren; exact mA0).
  assert (v1 : Q3 (tvar 1)).
  { apply (proj2 (RR _ _ _ _ _ HQ3) (tvar 1) (wk (wk (wk A0))) kA); try assumption; try exact Logic.I;
      [apply neLx_var; [exact wJ | apply look_there, look_here] | apply samecls_refl]. }
  assert (v2 : Q3 (tvar 2)).
  { apply (proj2 (RR _ _ _ _ _ HQ3) (tvar 2) (wk (wk (wk A0))) kA); try assumption; try exact Logic.I;
      [apply neLx_var; [exact wJ | apply look_there, look_there, look_here] | apply samecls_refl]. }
  assert (LJ : R l0 (Jctx D A0 kA) (tid kA (ren (fun n => S (S (S n))) A1) (tvar 2) (tvar 1)) (kT (lvl kA))
                 (Pid (Jctx D A0 kA) (tid kA (ren (fun n => S (S (S n))) A1) (tvar 2) (tvar 1)) (kT (lvl kA)) kA Q3)).
  { eapply LRid; [exact (Wr_W _ _ _ wr3) | exact Logic.I | apply kle_refl0 | | | apply mlttS_ren, mA1
                 | exact Logic.I | exact Logic.I | exact HQ3 | exact v2 | exact v1 | intros; reflexivity].
    - apply isty_id_c; [exact (LR_isty _ _ _ _ _ _ HQ3) | exact (typ_of_el _ _ _ _ _ _ HQ3 v2)
                       | exact (typ_of_el _ _ _ _ _ _ HQ3 v1)].
    - apply HNid; [exact Logic.I | exact (LR_HN _ _ _ _ _ _ HQ3)]. }
  assert (ECA : forall X, tmeq D X A1 (tsort kA) (usort kA) ->
            tyeq (Jctx D A0 kA) (tid kA (wk (wk (wk X))) (tvar 2) (tvar 1))
                                (tid kA (ren (fun n => S (S (S n))) A1) (tvar 2) (tvar 1)) (kT (lvl kA))).
  { intros X EX. apply tyeq_decode, cong_id.
    - rewrite wk3_ren. exact (ren_tmeq _ _ _ _ _ _ _ EX (proj1 wr3)).
    - apply eq_refl'. apply (ty_conv _ _ (wk (wk (wk A0)))); [apply ty_var; [exact wJ | apply look_there, look_there, look_here] |].
      rewrite !wk3_ren. apply tyeq_decode.
      exact (ren_tmeq _ _ _ _ _ _ _ (eq_trans _ _ _ _ _ _ EA01 (eq_sym _ _ _ _ _ EX)) (proj1 wr3)).
    - apply eq_refl'. apply (ty_conv _ _ (wk (wk (wk A0)))); [apply ty_var; [exact wJ | apply look_there, look_here] |].
      rewrite !wk3_ren. apply tyeq_decode.
      exact (ren_tmeq _ _ _ _ _ _ _ (eq_trans _ _ _ _ _ _ EA01 (eq_sym _ _ _ _ _ EX)) (proj1 wr3)). }
  assert (v0 : Pid (Jctx D A0 kA) (tid kA (ren (fun n => S (S (S n))) A1) (tvar 2) (tvar 1)) (kT (lvl kA)) kA Q3 (tvar 0)).
  { apply (proj2 (RR _ _ _ _ _ LJ) (tvar 0) (tid kA (wk (wk (wk A0))) (tvar 2) (tvar 1)) (kT (lvl kA))).
    - apply neLx_var; [exact wJ | apply look_here].
    - apply samecls_refl.
    - apply HNid; [exact Logic.I | exact hA03].
    - cbn. repeat split; exact mA03 || exact Logic.I.
    - exact (tyeqk_of _ _ _ _ _ (samecls_refl _) (ECA A0 EA01)).
    - exact Logic.I. }
  assert (SSJ : SS (Jctx D A0 kA) (ups_n 3 s) (Jctx G A kA)).
  { split; [exact (Wr_W _ _ _ wr3) | split; [| split]].
    - apply (wsub_ext _ _ _ _ (wsub_renc _ _ _ _ _ (wsub_Jctxw _ _ _ _ _ (isty_wf _ _ _ iB) ws) (Jconv _ _ _ _ EA0))).
      intros x. apply ren_upr3_id.
    - intros [|[|[|x]]]; cbn; try exact Logic.I. unfold wk. repeat apply mlttS_ren. apply msub.
    - intros x T k Lk. unfold Jctx in Lk.
      inversion Lk as [? ? ? | ? ? ? ? ? x1 Lk1 | | | | |]; subst.
      + cbn [ups_n]. rewrite subst_wk. cbn [subst]. rewrite !subst_wk.
        apply (Sem_of _ _ _ _ _ _ _ _ LJ v0); [| apply samecls_refl].
        apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). exact (ECA _ EA1).
      + inversion Lk1 as [? ? ? | ? ? ? ? ? x2 Lk2 | | | | |]; subst.
        * rewrite subst_wk3. apply (Sem_of _ _ _ _ _ _ _ _ HQ3 v1); [| apply samecls_refl].
          rewrite wk3_ren. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA1) (proj1 wr3)).
        * inversion Lk2 as [? ? ? | ? ? ? ? ? x3 Lk3 | | | | |]; subst.
          -- rewrite subst_wk3. apply (Sem_of _ _ _ _ _ _ _ _ HQ3 v2); [| apply samecls_refl].
             rewrite wk3_ren. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA1) (proj1 wr3)).
          -- rewrite subst_wk3. cbn. rewrite !wk3_ren.
             exact (Sem_wk _ _ _ _ _ _ (proj2 (proj2 (proj2 Ss)) _ _ _ Lk3) wr3). }
  destruct (code_at n IHF B _ _ _ _ ltac:(lia) (isty_code _ _ _ iB) mB (nhp_J _ _ _ Hn) SSJ) as (NB & PB0 & nNB & EB & _).
  (* the branch, at a generic variable *)
  pose proof (Wr_wk1 _ _ _ w iA0) as w1.
  destruct (R_wk _ _ _ _ _ L0 _ _ w1) as (Q1 & HQ1 & _).
  assert (E1' : tyeqk (evar A0 kA :: D) (wk A0) (ren S A1) kA)
    by exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA01) (proj1 w1)).
  pose proof (var0_in _ _ _ _ _ _ _ HQ1 (samecls_refl _) hA0 mA0 E1') as u0.
  assert (EA1' : tyeqk (evar A0 kA :: D) (subst (fun x => ren S (s x)) A) (ren S A1) kA).
  { rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA1) (proj1 w1)). }
  pose proof (Sem_of _ _ _ _ _ _ _ _ HQ1 u0 EA1' (samecls_refl _)) as Sx.
  pose proof (SS_ext' _ _ _ _ _ _ _ _ Ss w1 iA Sx) as SS1.
  assert (SSd : SS (evar A0 kA :: D) (ups s) (evar A kA :: G)) by (change (ups s) with (scons (tvar 0) (fun x => ren S (s x))); exact SS1).
  pose proof (Sem_typ _ _ _ _ Sx (sub_isty _ _ _ _ _ iA (SS_wsub _ _ _ (SS_wk _ _ _ _ _ Ss w1)))) as Tx1.
  pose proof (SS_cons _ _ _ (wk A) _ _ SS1 ltac:(rewrite subst_scons_wk; exact Tx1) ltac:(rewrite subst_scons_wk; exact Sx)
                Logic.I) as SS2.
  assert (L1 : R l0 (evar A0 kA :: D) (tid kA (ren S A1) (tvar 0) (tvar 0)) (kT (lvl kA))
                 (Pid (evar A0 kA :: D) (tid kA (ren S A1) (tvar 0) (tvar 0)) (kT (lvl kA)) kA Q1)).
  { eapply LRid; [exact (Wr_W _ _ _ w1) | exact Logic.I | apply kle_refl0 | | | apply mlttS_ren, mA1
                 | exact Logic.I | exact Logic.I | exact HQ1 | exact u0 | exact u0 | intros; reflexivity].
    - apply isty_id_c; [exact (LR_isty _ _ _ _ _ _ HQ1) | exact (typ_of_el _ _ _ _ _ _ HQ1 u0)
                       | exact (typ_of_el _ _ _ _ _ _ HQ1 u0)].
    - apply HNid; [exact Logic.I | exact (LR_HN _ _ _ _ _ _ HQ1)]. }
  assert (Tr0 : typ (evar A0 kA :: D) (trefl kA (tvar 0)) (tid kA (ren S A1) (tvar 0) (tvar 0)) (kT (lvl kA))).
  { apply ty_refl; [exact (LR_isty _ _ _ _ _ _ HQ1) | exact (typ_of_el _ _ _ _ _ _ HQ1 u0)]. }
  assert (r0 : Pid (evar A0 kA :: D) (tid kA (ren S A1) (tvar 0) (tvar 0)) (kT (lvl kA)) kA Q1 (trefl kA (tvar 0))).
  { split; [apply TypC_of, Tr0 | split; [exact Logic.I | left; exists (tvar 0); split; [exact u0 | apply TmC_refl, TypC_of, Tr0]]]. }
  assert (ESR : tyeqk (evar A0 kA :: D) (subst (scons (tvar 0) (scons (tvar 0) (fun x => ren S (s x))))
                                          (tid kA (wk (wk A)) (tvar 1) (tvar 0))) (tid kA (ren S A1) (tvar 0) (tvar 0)) (kT (lvl kA))).
  { rewrite subst_I2. apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_decode, cong_id.
    - rewrite <- ren_subst. exact (ren_tmeq _ _ _ _ _ _ _ EA1 (proj1 w1)).
    - apply eq_refl', Tx1.
    - apply eq_refl', Tx1. }
  assert (SSR : SS (evar A0 kA :: D) (sigR kA s) (Jctx G A kA)).
  { unfold sigR, Jctx. apply (SS_cons _ _ _ _ _ _ SS2).
    - rewrite subst_I2. apply ty_refl; [exact (sub_isty _ _ _ _ _ iA (SS_wsub _ _ _ (SS_wk _ _ _ _ _ Ss w1))) | exact Tx1].
    - exact (Sem_of _ _ _ _ _ _ _ _ L1 r0 ESR (samecls_refl _)).
    - exact Logic.I. }
  destruct (code_at n IHF B _ _ _ _ ltac:(lia) (isty_code _ _ _ iB) mB (nhp_J _ _ _ Hn) SSR) as (TD & PTD & nTD & ETD & HTD).
  assert (Pd : PTD (subst (ups s) d)).
  { apply (sub_in n IHF IHC d _ _ _ _ _ _ _ _ _ ltac:(lia) Td md (nhp_var _ _ _ Hn) SSd HTD (samecls_refl _)).
    rewrite reflinst_ups. exact (tyeqk_of_tmeq _ _ _ _ ETD). }
  destruct (proj1 (RR _ _ _ _ _ HTD) _ TD Pd (NT_HN _ _ _ nTD) (NT_isty _ _ _ nTD) (proj2 nTD)
              (tyeqk_refl _ _ _ (NT_isty _ _ _ nTD))) as (vd & nvd & mvd & Evd).
  assert (wsR : wsub (evar A0 kA :: D) (rhoR kA) (Jctx D A0 kA)).
  { unfold rhoR, Jctx.
    pose proof (wsub_ren _ _ _ (proj1 w1)) as ws0.
    assert (T00 : typ (evar A0 kA :: D) (tvar 0) (subst (fun n => tvar (S n)) A0) kA).
    { rewrite <- ren_as_subst. apply ty_var; [exact (proj1 (Wr_W _ _ _ w1)) | apply look_here]. }
    pose proof (wsub_scons _ _ _ _ _ _ ws0 T00) as ws1.
    pose proof (wsub_scons _ _ _ (wk A0) _ _ ws1 ltac:(rewrite subst_scons_wk; exact T00)) as ws2.
    apply (wsub_scons _ _ _ _ _ _ ws2). rewrite subst_I2. apply ty_refl; [| exact T00].
    rewrite <- ren_as_subst. exact (ren_isty _ _ _ _ _ iA0 (proj1 w1)). }
  pose proof (proj2 (Wr_W _ _ _ w1)) as Hn1.
  assert (ETDr : tyeq (evar A0 kA :: D) (reflinst kA NB) TD kB).
  { unfold reflinst. fold (rhoR kA).
    apply (tyeqk_exact _ _ _ _ Hn1); [exact (sub_isty _ _ _ _ _ (NT_isty _ _ _ nNB) wsR) | exact (NT_isty _ _ _ nTD) |].
    eapply tyeqk_trans; [| exact (tyeqk_of_tmeq _ _ _ _ ETD)]. rewrite <- reflsub.
    apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_decode.
    exact (sub_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ EB) wsR). }
  (* the result type, at the evaluated arguments *)
  pose proof (tyeqk_of_tmeq _ _ _ _ EA1) as EA1k.
  pose proof (Sem_clos _ _ _ _ _ (Sem_of _ _ _ _ _ _ _ _ L0 pa1 EA1k (samecls_refl _)) (TmC_of _ _ _ _ _ (eq_sym _ _ _ _ _ Ea1))
                (mlttS_subst _ _ msub ma)) as Sa.
  pose proof (Sem_clos _ _ _ _ _ (Sem_of _ _ _ _ _ _ _ _ L0 pb1 EA1k (samecls_refl _)) (TmC_of _ _ _ _ _ (eq_sym _ _ _ _ _ Eb1))
                (mlttS_subst _ _ msub mb)) as Sb.
  pose proof (Sem_of _ _ _ _ _ _ _ _ HR Pe EN sk) as Se.
  pose proof (SS_cons _ _ _ _ _ _ Ss Tas Sa (mlttS_subst _ _ msub ma)) as SSe1.
  pose proof (SS_cons _ _ _ (wk A) _ _ SSe1 ltac:(rewrite subst_scons_wk; exact Tbs) ltac:(rewrite subst_scons_wk; exact Sb)
                (mlttS_subst _ _ msub mb)) as SSe2.
  pose proof (SS_cons _ _ _ (tid kA (wk (wk A)) (tvar 1) (tvar 0)) _ _ SSe2 ltac:(rewrite subst_I2; exact Tes)
                ltac:(rewrite subst_I2; exact Se) (mlttS_subst _ _ msub me)) as SSe3.
  destruct (code_at n IHF B _ _ _ _ ltac:(lia) (isty_code _ _ _ iB) mB (nhp_J _ _ _ Hn) SSe3) as (TR & PTR & nTR & ETR & HTR).
  assert (wsN : wsub D (scons nn (scons b0 (scons a0 tvar))) (Jctx D A0 kA)).
  { unfold Jctx.
    pose proof (wsub_scons _ _ _ _ _ _ (wsub_id _ (proj1 w)) ltac:(rewrite subst_id; exact Ta0)) as ws1.
    pose proof (wsub_scons _ _ _ (wk A0) _ _ ws1 ltac:(rewrite subst_scons_wk, subst_id; exact Tb0)) as ws2.
    apply (wsub_scons _ _ _ _ _ _ ws2). rewrite subst_I2, subst_id. exact Tnk. }
  assert (E0' : tyeq D (tid kA (subst s A) (subst s a) (subst s b)) (tid kA A0 a0 b0) (kT (lvl kA))).
  { apply (tyeqk_exact _ _ _ _ HnD iIds iId0). apply (tyeqk_samecls _ _ _ kn); [exact skk | apply tyeqk_sym, ET0s]. }
  assert (Enn0 : tmeq D nn (subst s e) (tid kA A0 a0 b0) (kT (lvl kA))).
  { apply (eq_conv _ _ _ _ _ _ (eq_sym _ _ _ _ _ Enn') E0'). }
  assert (ETRn : tyeq D (inst3 NB a0 b0 nn) TR kB).
  { apply (tyeqk_exact _ _ _ _ HnD); [exact (sub_isty _ _ _ _ _ (NT_isty _ _ _ nNB) wsN) | exact (NT_isty _ _ _ nTR) |].
    apply (tyeqk_of _ _ _ _ _ (samecls_refl _)).
    eapply tyeq_trans; [exact (tyeq_decode _ _ _ _ (sub_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ EB) wsN)) |].
    fold (inst3 (subst (ups_n 3 s) B) a0 b0 nn).
    eapply tyeq_trans; [exact (func3 _ _ _ _ _ _ _ _ _ _ _ TB0 Ea0 Eb0 Enn0) |].
    rewrite inst3_ups3. exact (tyeq_decode _ _ _ _ ETR). }
  (* the neutral *)
  assert (Tn' : typ D (tJ kA kB A0 NB vd a0 b0 nn) TR kB).
  { apply (ty_conv _ _ (inst3 NB a0 b0 nn)); [| exact ETRn].
    apply ty_J; [exact iA0 | exact (NT_isty _ _ _ nNB)
                | apply (ty_conv _ _ TD); [exact (nfLx_typ _ _ _ _ _ nvd) | apply tyeq_sym, ETDr]
                | exact Ta0 | exact Tb0 | exact Tnk]. }
  pose proof (neLx_J True D kn kA kB A0 NB vd a0 b0 nn TD TR ne (proj1 nNB) (proj1 nTD) ETDr nvd (proj1 nTR) ETRn Tn')
    as ne'.
  assert (Pn' : PTR (tJ kA kB A0 NB vd a0 b0 nn)).
  { apply (proj2 (RR _ _ _ _ _ HTR) _ TR kB ne' (samecls_refl _) (NT_HN _ _ _ nTR) (proj2 nTR)
             (tyeqk_refl _ _ _ (NT_isty _ _ _ nTR))).
    cbn. repeat split; try assumption; exact (proj2 nNB). }
  rewrite subst_inst3, inst3_ups3.
  apply (Sem_clos _ (tJ kA kB A0 NB vd a0 b0 nn));
    [exact (Sem_of _ _ _ _ _ _ _ _ HTR Pn' (tyeqk_of_tmeq _ _ _ _ ETR) (samecls_refl _)) | |
     exact (mlttS_subst _ _ msub mt0)].
  apply TmC_sym, TmC_of. rewrite <- inst3_ups3. cbn [subst].
  apply cong_J.
  - apply tyeq_sym, EA0t.
  - apply (Jconv_tyeq _ A0); [apply eq_sym, EA0 | exact (tyeq_decode _ _ _ _ EB)].
  - apply (tmeq_ctx_conv _ A0); [| exact iAs | apply tyeq_sym, EA0t].
    apply (TmC_to _ _ _ _ _ _ _ Evd); [| apply samecls_refl |].
    + unfold reflinst. fold (rhoR kA). rewrite reflsub. exact (tyeqk_sym _ _ _ _ (tyeqk_of_tmeq _ _ _ _ ETD)).
    + unfold reflinst. fold (rhoR kA). exact (sub_isty _ _ _ _ _ (decode _ _ _ TB0) wsR).
  - apply eq_sym. exact (eq_conv _ _ _ _ _ _ Ea0 EA0t).
  - apply eq_sym. exact (eq_conv _ _ _ _ _ _ Eb0 EA0t).
  - exact Enn'.
Qed.

Print Assumptions J_ne.
