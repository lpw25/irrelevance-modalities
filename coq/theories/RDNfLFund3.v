(** * The fundamental lemma: codes (milestone 4e).

    Under the induction hypotheses, every code former evaluates to an
    element of its universe: a normal code (whose components are
    normalised by the induction hypothesis, under binders at a generic
    variable reflected at the normal domain) with a pack. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2.

Lemma Sem_typ D a T k : Sem D a T k -> isty D T k -> typ D a T k.
Proof.
  intros H i. destruct (Sem_el _ _ _ _ H) as (_ & k0 & s & T0). exact (TypC_exact _ _ _ _ _ T0 s i).
Qed.

Lemma SS_ext' D s G A kA D' r a : SS D s G -> Wr D' r D -> isty G A kA ->
  Sem D' a (subst (fun x => ren r (s x)) A) kA -> SS D' (scons a (fun x => ren r (s x))) (evar A kA :: G).
Proof.
  intros Ss w iA Sa. pose proof (SS_wk _ _ _ _ _ Ss w) as Ss'.
  apply SS_cons; [exact Ss' | | exact Sa | exact (proj1 (Sem_el _ _ _ _ Sa))].
  exact (Sem_typ _ _ _ _ Sa (sub_isty _ _ _ _ _ iA (SS_wsub _ _ _ Ss'))).
Qed.

Lemma SS_up D s G A kA NA PA : SS D s G -> isty G A kA -> NT D NA kA -> R (rank kA) D NA kA PA ->
  TmC D (subst s A) NA (tsort kA) (usort kA) -> SS (evar NA kA :: D) (ups s) (evar A kA :: G).
Proof.
  intros Ss iA nA HA E. pose proof (Wr_wk1 _ _ _ (SS_W _ _ _ Ss) (NT_isty _ _ _ nA)) as w1.
  destruct (R_wk _ _ _ _ _ HA _ _ w1) as (Q & HQ & _).
  assert (q0 : Q (tvar 0)).
  { apply (proj2 (RR _ _ _ _ _ HQ) (tvar 0) (wk NA) kA).
    - apply neLx_var; [exact (proj1 (Wr_W _ _ _ w1)) | apply look_here].
    - apply samecls_refl.
    - exact (HN_ren _ _ _ (NT_HN _ _ _ nA) _ _ (proj1 w1)).
    - apply mlttS_ren, (proj2 nA).
    - exact (tyeqk_refl _ _ _ (LR_isty _ _ _ _ _ _ HQ)).
    - exact Logic.I. }
  change (ups s) with (scons (tvar 0) (fun x => ren Datatypes.S (s x))).
  apply (SS_ext _ _ _ _ _ _ _ _ _ _ _ Ss w1 iA HQ q0).
  rewrite <- ren_subst. apply (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ (TmC_exact _ _ _ _ _ _ E (samecls_refl _)
    (isty_sort _ _ (proj1 (SS_W _ _ _ Ss))))) (proj1 w1)).
Qed.

Section Step.
Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

Lemma code_at X G k D s : msz X < n -> typ G X (tsort k) (usort k) -> mlttS X -> ~ haspred G -> SS D s G ->
  exists N P, NT D N k /\ tmeq D (subst s X) N (tsort k) (usort k) /\ R (rank k) D N k P.
Proof.
  intros L H m Hn Ss. destruct (sub_code n IHF _ _ _ _ _ L H m Hn Ss) as (_ & N & P & nt & E & HR).
  exists N, P. split; [exact nt | split; [| exact HR]].
  exact (TmC_exact _ _ _ _ _ _ E (samecls_refl _) (isty_sort _ _ (proj1 (SS_W _ _ _ Ss)))).
Qed.

Lemma binder_code D s G A B kA kB : SS D s G -> ~ haspred G -> typ G A (tsort kA) (usort kA) ->
  typ (evar A kA :: G) B (tsort kB) (usort kB) -> mlttS A -> mlttS B -> msz A < n -> msz B < n ->
  exists NA PA NB PB, NT D NA kA /\ R (rank kA) D NA kA PA /\ tmeq D (subst s A) NA (tsort kA) (usort kA) /\
    NT (evar NA kA :: D) NB kB /\ R (rank kB) (evar NA kA :: D) NB kB PB /\
    tmeq (evar NA kA :: D) (subst (ups s) B) NB (tsort kB) (usort kB) /\ FamOK D NA NB kA kB.
Proof.
  intros Ss Hn TA TB mA mB LA LB.
  destruct (code_at _ _ _ _ _ LA TA mA Hn Ss) as (NA & PA & nA & EA & HA).
  pose proof (decode _ _ _ TA) as iA.
  pose proof (SS_up _ _ _ _ _ _ _ Ss iA nA HA (TmC_of _ _ _ _ _ EA)) as S1.
  destruct (code_at _ _ _ _ _ LB TB mB (nhp_var _ _ _ Hn) S1) as (NB & PB & nB & EB & HB).
  exists NA, PA, NB, PB. do 6 (split; [assumption |]).
  intros D' r a w' Sa.
  pose proof (Sem_typ _ _ _ _ Sa (ren_isty _ _ _ _ _ (NT_isty _ _ _ nA) (proj1 w'))) as Ta.
  assert (E1 : tyeqk D' (ren r NA) (subst (fun x => ren r (s x)) A) kA).
  { rewrite <- ren_subst. apply tyeqk_sym. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA) (proj1 w')). }
  pose proof (SS_ext' _ _ _ _ _ _ _ _ Ss w' iA (Sem_conv _ _ _ _ _ Sa E1)) as Ss'.
  destruct (code_at _ _ _ _ _ LB TB mB (nhp_var _ _ _ Hn) Ss') as (NB' & PB' & nB' & EB' & HB').
  exists NB', PB'. split; [exact nB' | split; [| exact HB']].
  eapply tyeqk_trans; [exact (tyeqk_body _ _ _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ EB) w' Ta) |].
  rewrite inst1_ren_ups. exact (tyeqk_of_tmeq _ _ _ _ EB').
Qed.

Definition HeadOK (t : tm) : Prop :=
  forall G U kU D s, msz t <= n -> CT G t U kU -> mlttS t -> ~ haspred G -> SS D s G -> notP kU ->
    Eval (msz t) D (subst s t) (subst s U) kU.

Lemma H_sort k0 : HeadOK (tsort k0).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & wG). left. cbn.
  pose proof (SS_W _ _ _ Ss) as w.
  pose proof (isty_code _ _ _ (isty_sort _ k0 (proj1 w))) as T.
  eapply (code_el _ _ _ (tsort k0) _ w T Logic.I).
  - apply NTup_of; [exact (proj2 w) | exact T | exact Logic.I |]. intros j kN L1 L2 Tj.
    apply nfLx_sort; assumption.
  - apply TmC_refl, TypC_of, T.
  - apply Sort_pack, w.
Qed.

Lemma H_pi kA kB A B : HeadOK (tpi kA kB A B).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & TA & TB). left. cbn [subst]. cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w.
  destruct (binder_code _ _ _ _ _ _ _ Ss Hn TA TB (proj1 m) (proj2 m) ltac:(lia) ltac:(lia))
    as (NA & PA & NB & PB & nA & HA & EA & nB & HB & EB & HF).
  assert (Tc : typ D (tpi kA kB NA NB) (tsort (kpi kA kB)) (usort (kpi kA kB)))
    by (apply ty_piform; [exact (NT_typ _ _ _ nA) | exact (NT_typ _ _ _ nB)]).
  pose proof (sub_typ _ _ _ _ _ _ (ty_piform _ _ _ _ _ TA TB) (SS_wsub _ _ _ Ss)) as Ts. cbn [subst] in Ts.
  assert (Ec : tmeq D (tpi kA kB (subst s A) (subst (ups s) B)) (tpi kA kB NA NB) (tsort (kpi kA kB)) (usort (kpi kA kB))).
  { apply (eq_trans _ _ (tpi kA kB NA (subst (ups s) B))).
    - apply cong_pi; [exact EA |]. apply eq_refl'.
      exact (sub_typ _ _ _ _ _ _ TB (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ TB) (SS_wsub _ _ _ Ss))).
    - apply cong_pi; [apply eq_refl', (NT_typ _ _ _ nA) | exact EB]. }
  pose proof (mlttS_subst (tpi kA kB A B) _ (SS_mltt _ _ _ Ss) m) as ms.
  assert (nt : NTup D (tpi kA kB NA NB) (kpi kA kB)).
  { apply NTup_of; [exact (proj2 w) | exact Tc | split; [exact (proj2 nA) | exact (proj2 nB)] |].
    intros j kN L1 L2 Tj. apply nfLx_cpi; [exact L1 | exact L2 | exact (proj1 nA) | exact (proj1 nB) | exact Tj]. }
  destruct kB as [iB|].
  - exact (code_el _ _ _ _ _ w Ts ms nt (TmC_of _ _ _ _ _ Ec)
             (Pi_pack _ _ (kT iB) _ _ _ w Logic.I nA HA nB HF)).
  - exact (code_el _ _ _ _ _ w Ts ms nt (TmC_of _ _ _ _ _ Ec)
             (Prop_pack _ _ w (decode _ _ _ Tc))).
Qed.

Lemma H_sig kA kB A B : HeadOK (tsig kA kB A B).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & TA & TB). left. cbn [subst]. cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w.
  destruct (binder_code _ _ _ _ _ _ _ Ss Hn TA TB (proj1 m) (proj2 m) ltac:(lia) ltac:(lia))
    as (NA & PA & NB & PB & nA & HA & EA & nB & HB & EB & HF).
  assert (Tc : typ D (tsig kA kB NA NB) (tsort (ksig kA kB)) (usort (ksig kA kB)))
    by (apply ty_sigform; [exact (NT_typ _ _ _ nA) | exact (NT_typ _ _ _ nB)]).
  pose proof (sub_typ _ _ _ _ _ _ (ty_sigform _ _ _ _ _ TA TB) (SS_wsub _ _ _ Ss)) as Ts. cbn [subst] in Ts.
  assert (Ec : tmeq D (tsig kA kB (subst s A) (subst (ups s) B)) (tsig kA kB NA NB) (tsort (ksig kA kB)) (usort (ksig kA kB))).
  { apply (eq_trans _ _ (tsig kA kB NA (subst (ups s) B))).
    - apply cong_sig; [exact EA |]. apply eq_refl'.
      exact (sub_typ _ _ _ _ _ _ TB (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ TB) (SS_wsub _ _ _ Ss))).
    - apply cong_sig; [apply eq_refl', (NT_typ _ _ _ nA) | exact EB]. }
  pose proof (mlttS_subst (tsig kA kB A B) _ (SS_mltt _ _ _ Ss) m) as ms.
  assert (nt : NTup D (tsig kA kB NA NB) (ksig kA kB)).
  { apply NTup_of; [exact (proj2 w) | exact Tc | split; [exact (proj2 nA) | exact (proj2 nB)] |].
    intros j kN L1 L2 Tj. apply nfLx_csig; [exact L1 | exact L2 | exact (proj1 nA) | exact (proj1 nB) | exact Tj]. }
  assert (Hk : notP (ksig kA kB) \/ ksig kA kB = kP) by (destruct (ksig kA kB); [left; exact Logic.I | right; reflexivity]).
  destruct Hk as [nk' | Ek].
  - exact (code_el _ _ _ _ _ w Ts ms nt (TmC_of _ _ _ _ _ Ec)
             (Sig_pack _ _ _ _ _ _ w nk' nA HA nB HF)).
  - rewrite Ek in Ts, nt, Ec, Tc |- *.
    exact (code_el _ _ _ _ _ w Ts ms nt (TmC_of _ _ _ _ _ Ec) (Prop_pack _ _ w (decode _ _ _ Tc))).
Qed.

Lemma H_sum k0 A1 A2 : HeadOK (tsum k0 A1 A2).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & s0 & T1 & T2). left. cbn [subst]. cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w.
  destruct (code_at A1 _ _ _ _ ltac:(lia) T1 (proj1 (proj2 m)) Hn Ss) as (N1 & P1 & n1 & E1 & H1).
  destruct (code_at A2 _ _ _ _ ltac:(lia) T2 (proj2 (proj2 m)) Hn Ss) as (N2 & P2 & n2 & E2 & H2).
  assert (Tc : typ D (tsum k0 N1 N2) (tsort k0) (usort k0))
    by (apply ty_sumform; [exact s0 | exact (NT_typ _ _ _ n1) | exact (NT_typ _ _ _ n2)]).
  pose proof (sub_typ _ _ _ _ _ _ (ty_sumform _ _ _ _ s0 T1 T2) (SS_wsub _ _ _ Ss)) as Ts. cbn [subst] in Ts.
  eapply (code_el _ _ _ (tsum k0 N1 N2) _ w Ts (mlttS_subst (tsum k0 A1 A2) _ (SS_mltt _ _ _ Ss) m)).
  - apply NTup_of; [exact (proj2 w) | exact Tc | split; [exact s0 | split; [exact (proj2 n1) | exact (proj2 n2)]] |].
    intros j kN L1 L2 Tj. apply nfLx_csum; [exact s0 | exact L1 | exact L2 | exact (proj1 n1) | exact (proj1 n2) | exact Tj].
  - apply TmC_of, cong_sum; assumption.
  - exact (Sum_pack _ _ _ _ _ _ w s0 n1 n2 H1 H2).
Qed.

Lemma H_id kA A0 a b : HeadOK (tid kA A0 a b).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & T0 & Ta & Tb). left. cbn [subst]. cbn in L, m.
  destruct m as (m0 & ma & mb).
  pose proof (SS_W _ _ _ Ss) as w.
  destruct (code_at A0 _ _ _ _ ltac:(lia) T0 m0 Hn Ss) as (N0 & P0 & n0 & E0 & H0).
  pose proof (tyeqk_of_tmeq _ _ _ _ E0) as E0'.
  pose proof (sub_in n IHF IHC a _ _ _ _ _ _ _ _ _ ltac:(lia) Ta ma Hn Ss H0 (samecls_refl _) E0') as pa.
  pose proof (sub_in n IHF IHC b _ _ _ _ _ _ _ _ _ ltac:(lia) Tb mb Hn Ss H0 (samecls_refl _) E0') as pb.
  pose proof (NT_isty _ _ _ n0) as i0.
  destruct (proj1 (RR _ _ _ _ _ H0) _ N0 pa (NT_HN _ _ _ n0) i0 (proj2 n0) (tyeqk_refl _ _ _ i0)) as (va & nva & mva & Eva).
  destruct (proj1 (RR _ _ _ _ _ H0) _ N0 pb (NT_HN _ _ _ n0) i0 (proj2 n0) (tyeqk_refl _ _ _ i0)) as (vb & nvb & mvb & Evb).
  pose proof (R_clos _ _ _ _ _ H0 _ _ pa Eva mva) as pva.
  pose proof (R_clos _ _ _ _ _ H0 _ _ pb Evb mvb) as pvb.
  pose proof (nfLx_typ _ _ _ _ _ nva) as Tva. pose proof (nfLx_typ _ _ _ _ _ nvb) as Tvb.
  assert (Tc : typ D (tid kA N0 va vb) (tsort (kT (lvl kA))) (usort (kT (lvl kA))))
    by (apply ty_idform; [exact (NT_typ _ _ _ n0) | exact Tva | exact Tvb]).
  pose proof (sub_typ _ _ _ _ _ _ (ty_idform _ _ _ _ _ T0 Ta Tb) (SS_wsub _ _ _ Ss)) as Ts. cbn [subst] in Ts.
  pose proof (decode _ _ _ (sub_typ _ _ _ _ _ _ T0 (SS_wsub _ _ _ Ss))) as iA0s.
  eapply (code_el _ _ _ (tid kA N0 va vb) _ w Ts ltac:(cbn; repeat split; apply mlttS_subst; auto; exact (SS_mltt _ _ _ Ss))).
  - apply NTup_of; [exact (proj2 w) | exact Tc | split; [exact (proj2 n0) | split; assumption] |].
    intros j kN L1 L2 Tj. apply nfLx_cid; [exact L1 | exact L2 | exact (proj1 n0) | exact nva | exact nvb | exact Tj].
  - apply TmC_of, cong_id; [exact E0 | |].
    + exact (TmC_to _ _ _ _ _ _ _ Eva (tyeqk_sym _ _ _ _ E0') (samecls_refl _) iA0s).
    + exact (TmC_to _ _ _ _ _ _ _ Evb (tyeqk_sym _ _ _ _ E0') (samecls_refl _) iA0s).
  - exact (Id_pack _ _ _ _ _ _ w n0 H0 pva pvb).
Qed.

Lemma H_unit : HeadOK tunit.
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & wG). left. cbn.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (ty_unitform _ (proj1 w)) as T.
  eapply (code_el _ _ _ tunit _ w T Logic.I).
  - apply NTup_of; [exact (proj2 w) | exact T | exact Logic.I |]. intros j kN L1 L2 Tj. apply nfLx_cunit; assumption.
  - apply TmC_refl, TypC_of, T.
  - exact (Prop_pack _ _ w (decode _ _ _ T)).
Qed.

Lemma H_empty : HeadOK tempty.
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & wG). left. cbn.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (ty_emptyform _ (proj1 w)) as T.
  eapply (code_el _ _ _ tempty _ w T Logic.I).
  - apply NTup_of; [exact (proj2 w) | exact T | exact Logic.I |]. intros j kN L1 L2 Tj. apply nfLx_cempty; assumption.
  - apply TmC_refl, TypC_of, T.
  - exact (Prop_pack _ _ w (decode _ _ _ T)).
Qed.

Lemma H_unitT : HeadOK tunitT.
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & wG). left. cbn.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (ty_unitTform _ (proj1 w)) as T.
  eapply (code_el _ _ _ tunitT _ w T Logic.I).
  - apply NTup_of; [exact (proj2 w) | exact T | exact Logic.I |]. intros j kN L1 L2 Tj. apply nfLx_cunitT; assumption.
  - apply TmC_refl, TypC_of, T.
  - exact (UnitT_pack _ w).
Qed.

Lemma H_closed k0 A : HeadOK (tclosed k0 A).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & TA). left. cbn [subst]. cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w.
  destruct (code_at A _ _ _ _ ltac:(lia) TA m Hn Ss) as (NA & PA & nA & EA & HA).
  assert (Tc : typ D (tclosed k0 NA) (tsort kP) (usort kP)) by (apply ty_closedform, (NT_typ _ _ _ nA)).
  pose proof (sub_typ _ _ _ _ _ _ (ty_closedform _ _ _ TA) (SS_wsub _ _ _ Ss)) as Ts. cbn [subst] in Ts.
  eapply (code_el _ _ _ (tclosed k0 NA) _ w Ts (mlttS_subst (tclosed k0 A) _ (SS_mltt _ _ _ Ss) m)).
  - apply NTup_of; [exact (proj2 w) | exact Tc | exact (proj2 nA) |].
    intros j kN L1 L2 Tj. apply nfLx_cclosed with (k0 := k0); [exact L1 | exact L2 | exact (proj1 nA) | exact Tj].
  - apply TmC_of, cong_closed, EA.
  - exact (Prop_pack _ _ w (decode _ _ _ Tc)).
Qed.

Lemma H_starT : HeadOK tstarT.
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & wG). left. cbn.
  pose proof (SS_W _ _ _ Ss) as w.
  apply (Sem_of _ _ _ _ _ _ _ _ (UnitT_pack _ w)); [| apply tyeqk_refl, decode, ty_unitTform, (proj1 w) | apply samecls_refl].
  split; [apply TypC_of, ty_starT, (proj1 w) | exact Logic.I].
Qed.

End Step.

Print Assumptions H_pi.
Print Assumptions H_id.
