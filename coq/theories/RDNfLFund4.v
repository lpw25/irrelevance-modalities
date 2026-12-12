(** * The fundamental lemma: eliminations of Π and Σ, and [exfalso] (milestone 4f). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2
  RDNfLFund3.

Lemma Eval_back m D t t' T k : Eval m D t T k -> TmC D t' t T k -> mlttS t' -> Eval m D t' T k.
Proof.
  intros [H | H] E m'.
  - left. exact (Sem_clos _ _ _ _ _ H (TmC_sym _ _ _ _ _ E) m').
  - right. destruct H as (G & u & U & kU & s & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11).
    exists G, u, U, kU, s. do 8 (split; [assumption |]). split; [exact m' |].
    split; [eapply TmC_trans; [exact E | exact h10] | exact h11].
Qed.

(** The closure an evaluation at a canonical type stands for. *)
Lemma Clo_at m D t X kX k : Clo m D t X k -> whnf phc X -> canonical X -> chead X <> 0 -> notP kX -> samecls kX k ->
  exists G u U kU s, msz u <= m /\ intro u /\ CT G u U kU /\ samecls kU k /\ mlttS u /\ ~ haspred G /\
    SS D s G /\ TmC D t (subst s u) X k /\ tyeqk D (subst s U) X kU /\ chead (subst s U) = chead X.
Proof.
  intros H w c h nX sX. pose proof H as H0.
  destruct (Clo_canon _ _ _ _ _ H)
    as (G & u & U & kU & s & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & c1 & c2 & c3 & c4).
  exists G, u, U, kU, s. do 4 (split; [assumption |]). do 5 (split; [assumption |]).
  pose proof (proj2 (SS_W _ _ _ h8)) as Hn.
  destruct (tyeqk_tyeq _ _ _ _ h11) as [k0 E0].
  assert (Hw : whnf phc (subst s U) /\ canonical (subst s U)).
  { destruct U; cbn in c1, c2 |- *; try contradiction; repeat split; auto. }
  exact (noconf0 _ _ _ _ Hn E0 (proj1 Hw) (proj2 Hw) w c).
Qed.

Lemma comps_pi_isty D kA kB F B k : isty D (tpi kA kB F B) k -> isty (evar F kA :: D) B kB.
Proof. intros H. exact (decode _ _ _ (proj2 (comps_pi _ _ _ _ _ _ H))). Qed.

Lemma comps_sig_isty D kA kB F B k : isty D (tsig kA kB F B) k -> isty D F kA /\ isty (evar F kA :: D) B kB.
Proof. intros H. destruct (comps_sig _ _ _ _ _ _ H) as [a b]. exact (conj (decode _ _ _ a) (decode _ _ _ b)). Qed.

Section Step.
Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

Lemma H_exfalso k B a : HeadOK n (texfalso k B a).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & Ta & iB). left. cbn [subst]. cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (SS_wsub _ _ _ Ss) as ws.
  destruct (code_at n IHF B _ _ _ _ ltac:(lia) (isty_code _ _ _ iB) (proj1 m) Hn Ss) as (NB & PB & nB & EB & HB).
  pose proof (sub_typ _ _ _ _ _ _ Ta ws) as Tas. cbn [subst] in Tas.
  pose proof (NT_isty _ _ _ nB) as iNB.
  assert (ne : neLx True D (texfalso k NB (subst s a)) NB k).
  { apply neLx_exfalso; [apply nfLx_prf; [exact Logic.I | exact Tas] | exact (proj1 nB) |].
    apply ty_exfalso; [exact Tas | exact iNB]. }
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) (proj2 m)) as mas.
  assert (P0 : PB (texfalso k NB (subst s a))).
  { apply (proj2 (RR _ _ _ _ _ HB) _ NB k ne (samecls_refl _) (NT_HN _ _ _ nB) (proj2 nB) (tyeqk_refl _ _ _ iNB)).
    cbn. split; [exact (proj2 nB) | exact mas]. }
  pose proof (tyeq_decode _ _ _ _ EB) as EB'.
  apply (Sem_clos _ (texfalso k NB (subst s a))).
  - exact (Sem_of _ _ _ _ _ _ _ _ HB P0 (tyeqk_of _ _ _ k k (samecls_refl _) EB') (samecls_refl _)).
  - apply TmC_sym, TmC_of. apply cong_exfalso; [exact EB' | apply eq_refl', Tas].
  - cbn. split; [apply mlttS_subst; [exact (SS_mltt _ _ _ Ss) | exact (proj1 m)] | exact mas].
Qed.

Lemma H_app kB f a : HeadOK n (tapp kB f a).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (A & B & kA & -> & -> & Tf & Ta & iB). cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (proj2 w) as HnD.
  pose proof (sub_typ _ _ _ _ _ _ Tf ws) as Tfs. cbn [subst] in Tfs.
  pose proof (sub_typ _ _ _ _ _ _ Ta ws) as Tas.
  pose proof (typ_isty _ _ _ _ Tfs) as iPi.
  pose proof (notP_kpi kA _ nk) as nkp.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) (proj1 m)) as mfs.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) (proj2 m)) as mas.
  assert (mapp : mlttS (subst s (tapp kB f a))) by (cbn; split; assumption).
  rewrite subst_inst1.
  destruct (sub_eval n IHF f _ _ _ _ _ ltac:(lia) Tf (proj1 m) Hn Ss) as [Ef | Ef]; cbn [subst] in Ef.
  - (* a semantic function *)
    left. destruct Ef as (l & N & k' & P & sk & HR & EN & Pf).
    assert (nk' : notP k') by (eapply samecls_notP; [apply samecls_sym, sk | exact nkp]).
    pose proof (R_head_c _ _ _ _ _ (tpi kA kB (subst s A) (subst (ups s) B)) HR nk' Logic.I Logic.I
                  ltac:(cbn; discriminate) EN) as Hh.
    destruct (HN_pi_inv _ _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk' Hh) as (kA' & kB' & F' & B' & -> & _ & _ & _).
    destruct (R_pi_inv _ _ _ _ _ _ _ _ HR nk') as (PF & PG & kl & iN & _ & _ & _ & HF & HG & pe).
    destruct (inj_pi _ _ _ _ _ _ _ _ _ _ _ _ HnD iPi iN EN) as (<- & <- & EF & EB).
    pose proof (Wr_id _ w) as wid.
    pose proof (HF _ _ wid) as LF.
    assert (Pa : PF D (fun x => x) (subst s a)).
    { apply (sub_in n IHF IHC a _ _ _ _ _ _ _ _ _ ltac:(lia) Ta (proj2 m) Hn Ss LF (samecls_refl _)).
      rewrite ren_id'. exact (tyeqk_of_tmeq _ _ _ _ EF). }
    pose proof (proj2 (proj2 (proj1 (pe _) Pf)) _ _ _ wid Pa) as Papp. rewrite ren_id' in Papp.
    destruct (HG _ _ _ wid Pa) as (NB & nNB & eNB & LB). rewrite ren_upr_id0 in eNB.
    apply (Sem_of _ _ _ _ _ _ _ _ LB Papp); [| apply samecls_refl].
    eapply tyeqk_trans; [| exact eNB].
    pose proof (tyeqk_body _ _ _ _ _ _ _ _ _ EB wid ltac:(rewrite ren_id'; exact Tas)) as Eb.
    rewrite !ren_upr_id0 in Eb. exact Eb.
  - (* a closure: β *)
    destruct (Clo_at _ _ _ _ _ _ Ef Logic.I Logic.I ltac:(cbn; discriminate) nkp (samecls_refl _))
      as (G' & u & U' & kU' & s' & hsz & hint & CTu & skU & mu & HnG' & Ss' & Et & EU & Hh).
    destruct u; cbn in hint; try contradiction; cbn in CTu;
      [| destruct CTu as (? & -> & _); cbn in Hh; discriminate
       | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
       | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
       | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate].
    destruct CTu as (kA0 & B0 & -> & -> & iX & Tb). rename u1 into X, u2 into b. cbn in hsz, mu.
    cbn [subst] in EU, Et.
    pose proof (isty_pi_c _ _ _ _ _ iX (typ_isty _ _ _ _ Tb)) as iU'.
    pose proof (sub_isty _ _ _ _ _ iU' (SS_wsub _ _ _ Ss')) as iU's. cbn [subst] in iU's.
    destruct (inj_pi _ _ _ _ _ _ _ _ _ _ _ _ HnD iU's iPi EU) as (-> & -> & EX & EB0).
    destruct (code_at n IHF X _ _ _ _ ltac:(lia) (isty_code _ _ _ iX) (proj1 mu) HnG' Ss') as (NX & PX & nX & ENX & HX).
    assert (Pa : PX (subst s a)).
    { apply (sub_in n IHF IHC a _ _ _ _ _ _ _ _ _ ltac:(lia) Ta (proj2 m) Hn Ss HX (samecls_refl _)).
      eapply tyeqk_trans; [apply tyeqk_sym, (tyeqk_of_tmeq _ _ _ _ EX) | exact (tyeqk_of_tmeq _ _ _ _ ENX)]. }
    pose proof (Sem_of _ _ _ _ _ _ _ _ HX Pa (tyeqk_of_tmeq _ _ _ _ ENX) (samecls_refl _)) as Sa.
    pose proof (sub_isty _ _ _ _ _ iX (SS_wsub _ _ _ Ss')) as iXs.
    pose proof (Sem_typ _ _ _ _ Sa iXs) as Ta'.
    pose proof (SS_cons _ _ _ _ _ _ Ss' Ta' Sa mas) as Ss2.
    pose proof (sub_eval n IHF b _ _ _ _ _ ltac:(lia) Tb (proj2 mu) (nhp_var _ _ _ HnG') Ss2) as Eb.
    apply (Eval_mono (msz b)); [| cbn [msz]; lia].
    (* the type *)
    assert (ET : tyeqk D (subst (scons (subst s a) s') B0) (inst1 (subst (ups s) B) (subst s a)) kB).
    { rewrite <- inst1_ups. apply (tyeqk_of _ _ _ kB); [apply samecls_refl |].
      exact (tyeq_subst _ _ _ _ _ _ _ (tyeq_decode _ _ _ _ EB0) Ta'). }
    pose proof (isty_subst _ _ _ _ _ _ (comps_pi_isty _ _ _ _ _ _ iPi) Tas) as iT.
    apply (Eval_back _ _ (subst (scons (subst s a) s') b)); [exact (Eval_conv _ _ _ _ _ _ Eb ET iT) | | exact mapp].
    (* the term *)
    cbn [subst]. apply TmC_of.
    pose proof (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tb) (SS_wsub _ _ _ Ss')) as wsu.
    pose proof (sub_typ _ _ _ _ _ _ Tb wsu) as Tbs.
    pose proof (pi_beta _ _ _ _ _ _ _ Tbs Ta') as Hb. rewrite !inst1_ups in Hb.
    apply (eq_trans _ _ (tapp kB (tlam kB (subst s' X) (subst (ups s') b)) (subst s a))).
    + apply (cong_app _ _ _ _ _ (subst s A) (subst (ups s) B) kA kB);
        [exact (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iPi) | exact (eq_refl' _ _ _ _ Tas) | exact (comps_pi_isty _ _ _ _ _ _ iPi)].
    + apply (eq_conv _ _ _ (subst (scons (subst s a) s') B0)); [exact Hb |].
      apply (tyeqk_exact _ _ _ _ HnD); [exact (typ_isty _ _ _ _ (tmeq_typ_l _ _ _ _ _ Hb)) | exact iT | exact ET].
Qed.

Lemma notP_ksigA kA kB : notP kA -> notP (ksig kA kB).
Proof. destruct kA, kB; cbn; tauto. Qed.

Lemma notP_ksigB kA kB : notP kB -> notP (ksig kA kB).
Proof. destruct kA, kB; cbn; tauto. Qed.

Lemma H_fst kA kB p : HeadOK n (tfst kA kB p).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (A & B & -> & -> & Tp & iA & iB). cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (proj2 w) as HnD.
  pose proof (sub_typ _ _ _ _ _ _ Tp ws) as Tps. cbn [subst] in Tps.
  pose proof (typ_isty _ _ _ _ Tps) as iSg.
  destruct (comps_sig_isty _ _ _ _ _ _ iSg) as [iAs iBs].
  pose proof (notP_ksigA kA kB nk) as nks.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) m) as mps.
  destruct (sub_eval n IHF p _ _ _ _ _ ltac:(lia) Tp m Hn Ss) as [Ep | Ep]; cbn [subst] in Ep |- *.
  - left. destruct Ep as (l & N & k' & P & sk & HR & EN & Pp).
    assert (nk' : notP k') by (eapply samecls_notP; [apply samecls_sym, sk | exact nks]).
    pose proof (R_head_c _ _ _ _ _ (tsig kA kB (subst s A) (subst (ups s) B)) HR nk' Logic.I Logic.I
                  ltac:(cbn; discriminate) EN) as Hh.
    destruct (HN_sig_inv _ _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk' Hh) as (kA' & kB' & F' & B' & -> & _ & _ & _).
    destruct (R_sig_inv _ _ _ _ _ _ _ _ HR nk') as (PF & PG & kl & iN & _ & _ & _ & HF & HG & pe).
    destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ HnD iSg iN EN) as (<- & <- & EF & EB).
    pose proof (Wr_id _ w) as wid.
    destruct (proj2 (proj2 (proj1 (pe _) Pp)) _ _ wid) as [P1 _]. rewrite ren_id' in P1.
    apply (Sem_of _ _ _ _ _ _ _ _ (HF _ _ wid) P1); [| apply samecls_refl].
    rewrite ren_id'. exact (tyeqk_of_tmeq _ _ _ _ EF).
  - destruct (Clo_at _ _ _ _ _ _ Ep Logic.I Logic.I ltac:(cbn; discriminate) nks (samecls_refl _))
      as (G' & u & U' & kU' & s' & hsz & hint & CTu & skU & mu & HnG' & Ss' & Et & EU & Hh).
    destruct u; cbn in hint; try contradiction; cbn in CTu;
      [ destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & -> & _); cbn in Hh; discriminate
      |
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate].
    destruct CTu as (A0 & B0 & -> & -> & iA0 & iB0 & Ta & Tb). rename u1 into a, u2 into b. cbn in hsz, mu.
    cbn [subst] in EU, Et.
    pose proof (sub_isty _ _ _ _ _ (isty_sig_c _ _ _ _ _ iA0 iB0) (SS_wsub _ _ _ Ss')) as iU's. cbn [subst] in iU's.
    destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ HnD iU's iSg EU) as (-> & -> & EA0 & EB0).
    pose proof (sub_eval n IHF a _ _ _ _ _ ltac:(lia) Ta (proj1 mu) HnG' Ss') as Ea.
    apply (Eval_mono (msz a)); [| cbn [msz]; lia].
    apply (Eval_back _ _ (subst s' a)); [exact (Eval_conv _ _ _ _ _ _ Ea (tyeqk_of_tmeq _ _ _ _ EA0) iAs) | |
                                         exact mps].
    destruct (comps_sig_isty _ _ _ _ _ _ iU's) as [iA0s iB0s].
    pose proof (sub_typ _ _ _ _ _ _ Ta (SS_wsub _ _ _ Ss')) as Tas.
    pose proof (sub_typ _ _ _ _ _ _ Tb (SS_wsub _ _ _ Ss')) as Tbs. rewrite subst_inst1 in Tbs.
    pose proof (sig_beta1 _ _ _ _ _ _ _ iA0s iB0s Tas Tbs) as B1.
    apply TmC_of. apply (eq_trans _ _ (tfst kA kB (tpair kA kB (subst s' a) (subst s' b)))).
    + apply (cong_fst _ _ (subst (ups s) B)); [exact (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iSg) | exact iAs | exact iBs].
    + apply (eq_conv _ _ _ (subst s' A0)); [exact B1 | exact (tyeq_decode _ _ _ _ EA0)].
Qed.

Lemma H_snd kA kB p : HeadOK n (tsnd kA kB p).
Proof.
  intros G U kU D s L C m Hn Ss nk. destruct C as (A & B & -> & -> & Tp & iA & iB). cbn in L, m.
  pose proof (SS_W _ _ _ Ss) as w. pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (proj2 w) as HnD.
  pose proof (sub_typ _ _ _ _ _ _ Tp ws) as Tps. cbn [subst] in Tps.
  pose proof (typ_isty _ _ _ _ Tps) as iSg.
  destruct (comps_sig_isty _ _ _ _ _ _ iSg) as [iAs iBs].
  pose proof (notP_ksigB kA kB nk) as nks.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) m) as mps.
  pose proof (ty_fst _ _ _ _ _ _ Tps iAs iBs) as Tf.
  pose proof (isty_subst _ _ _ _ _ _ iBs Tf) as iT.
  rewrite subst_inst1.
  destruct (sub_eval n IHF p _ _ _ _ _ ltac:(lia) Tp m Hn Ss) as [Ep | Ep]; cbn [subst] in Ep |- *.
  - left. destruct Ep as (l & N & k' & P & sk & HR & EN & Pp).
    assert (nk' : notP k') by (eapply samecls_notP; [apply samecls_sym, sk | exact nks]).
    pose proof (R_head_c _ _ _ _ _ (tsig kA kB (subst s A) (subst (ups s) B)) HR nk' Logic.I Logic.I
                  ltac:(cbn; discriminate) EN) as Hh.
    destruct (HN_sig_inv _ _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk' Hh) as (kA' & kB' & F' & B' & -> & _ & _ & _).
    destruct (R_sig_inv _ _ _ _ _ _ _ _ HR nk') as (PF & PG & kl & iN & _ & _ & _ & HF & HG & pe).
    destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ HnD iSg iN EN) as (<- & <- & EF & EB).
    pose proof (Wr_id _ w) as wid.
    destruct (proj2 (proj2 (proj1 (pe _) Pp)) _ _ wid) as [P1 P2]. rewrite ren_id' in P1, P2.
    destruct (HG _ _ _ wid P1) as (NB & nNB & eNB & LB). rewrite ren_upr_id0 in eNB.
    apply (Sem_of _ _ _ _ _ _ _ _ LB P2); [| apply samecls_refl].
    eapply tyeqk_trans; [| exact eNB].
    pose proof (tyeqk_body _ _ _ _ _ _ _ _ _ EB wid ltac:(rewrite ren_id'; exact Tf)) as Eb.
    rewrite !ren_upr_id0 in Eb. exact Eb.
  - destruct (Clo_at _ _ _ _ _ _ Ep Logic.I Logic.I ltac:(cbn; discriminate) nks (samecls_refl _))
      as (G' & u & U' & kU' & s' & hsz & hint & CTu & skU & mu & HnG' & Ss' & Et & EU & Hh).
    destruct u; cbn in hint; try contradiction; cbn in CTu;
      [ destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & -> & _); cbn in Hh; discriminate
      |
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate].
    destruct CTu as (A0 & B0 & -> & -> & iA0 & iB0 & Ta & Tb). rename u1 into a, u2 into b. cbn in hsz, mu.
    cbn [subst] in EU, Et.
    pose proof (sub_isty _ _ _ _ _ (isty_sig_c _ _ _ _ _ iA0 iB0) (SS_wsub _ _ _ Ss')) as iU's. cbn [subst] in iU's.
    destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ HnD iU's iSg EU) as (-> & -> & EA0 & EB0).
    destruct (comps_sig_isty _ _ _ _ _ _ iU's) as [iA0s iB0s].
    pose proof (sub_typ _ _ _ _ _ _ Ta (SS_wsub _ _ _ Ss')) as Tas.
    pose proof (sub_typ _ _ _ _ _ _ Tb (SS_wsub _ _ _ Ss')) as Tbs. rewrite subst_inst1 in Tbs.
    pose proof (sig_beta1 _ _ _ _ _ _ _ iA0s iB0s Tas Tbs) as B1.
    pose proof (sig_beta2 _ _ _ _ _ _ _ iA0s iB0s Tas Tbs) as B2.
    pose proof (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iSg) as Et'.
    pose proof (cong_fst _ _ _ _ _ _ _ Et' iAs iBs) as Ef.
    (* tfst p ≡ a at A0[s'] *)
    assert (Efa : tmeq D (tfst kA kB (subst s p)) (subst s' a) (subst s' A0) kA).
    { apply (eq_conv _ _ _ (subst s A)); [| apply tyeq_sym, (tyeq_decode _ _ _ _ EA0)].
      apply (eq_trans _ _ _ _ _ _ Ef). apply (eq_conv _ _ _ (subst s' A0)); [exact B1 | exact (tyeq_decode _ _ _ _ EA0)]. }
    assert (ET : tyeqk D (inst1 (subst (ups s') B0) (subst s' a)) (inst1 (subst (ups s) B) (tfst kA kB (subst s p))) kB).
    { apply (tyeqk_of _ _ _ kB); [apply samecls_refl |].
      eapply tyeq_trans; [exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Efa) iB0s) |].
      exact (tyeq_subst _ _ _ _ _ _ _ (tyeq_decode _ _ _ _ EB0) (tmeq_typ_l _ _ _ _ _ Efa)). }
    pose proof (sub_eval n IHF b _ _ _ _ _ ltac:(lia) Tb (proj2 mu) HnG' Ss') as Eb. rewrite subst_inst1 in Eb.
    apply (Eval_mono (msz b)); [| cbn [msz]; lia].
    apply (Eval_back _ _ (subst s' b)); [exact (Eval_conv _ _ _ _ _ _ Eb ET iT) | | exact mps].
    apply TmC_of. apply (eq_trans _ _ (tsnd kA kB (tpair kA kB (subst s' a) (subst s' b)))).
    + exact (cong_snd _ _ _ _ _ _ _ Et' iAs iBs).
    + apply (eq_conv _ _ _ (inst1 (subst (ups s') B0) (subst s' a))); [exact B2 |].
      apply (tyeqk_exact _ _ _ _ HnD); [exact (isty_subst _ _ _ _ _ _ iB0s Tas) | exact iT | exact ET].
Qed.

End Step.

Print Assumptions H_app.
Print Assumptions H_snd.
