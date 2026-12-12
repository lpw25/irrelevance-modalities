(** * The fundamental lemma: the induction step for closures (milestone 4c).

    Under the induction hypotheses for smaller sizes, closures of size [n]
    are elements of every pack at their type ([Conv_step]): the
    introduction form is taken apart by the pack (application, projections,
    the injections, [refl]) and its components are evaluated by the
    induction hypothesis. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0.

Lemma R_head_c l D N k P X : R l D N k P -> notP k -> whnf phc X -> canonical X -> chead X <> 0 ->
  tyeqk D X N k -> chead X = chead N.
Proof.
  intros H nk w c h E. pose proof (proj2 (LR_W _ _ _ _ _ _ H)) as Hn. destruct (tyeqk_tyeq _ _ _ _ E) as [k0 E0].
  destruct (HN_head _ _ _ (LR_HN _ _ _ _ _ _ H) nk) as [(w2 & c2 & h2) | (T' & kn & M & Q)].
  - exact (noconf0 _ _ _ _ Hn E0 w c w2 c2).
  - exfalso. exact (neLx_not_canonical _ _ _ _ _ _ _ Hn M Q (tyeq_sym _ _ _ _ E0) w c h).
Qed.

Lemma nhp_var A k G : ~ haspred G -> ~ haspred (evar A k :: G).
Proof. intros H Hp. inversion Hp; subst. contradiction. Qed.

Lemma SS_wsub D s G : SS D s G -> wsub D s G.
Proof. intros (_ & h & _). exact h. Qed.

Lemma SS_mltt D s G : SS D s G -> forall x, mlttS (s x).
Proof. intros (_ & _ & h & _). exact h. Qed.

Lemma SS_W D s G : SS D s G -> W D.
Proof. intros (h & _). exact h. Qed.

Section Step.
Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

Lemma sub_eval t G T k D s : msz t < n -> typ G t T k -> mlttS t -> ~ haspred G -> SS D s G ->
  Eval (msz t) D (subst s t) (subst s T) k.
Proof. intros L H m Hn S. exact (IHF (msz t) L t G T k (le_n _) H m Hn D s S). Qed.

Lemma sub_in t G T k D s l N k' P : msz t < n -> typ G t T k -> mlttS t -> ~ haspred G -> SS D s G ->
  R l D N k' P -> samecls k' k -> tyeqk D (subst s T) N k' -> P (subst s t).
Proof.
  intros L H m Hn S HR sk E. exact (Eval_in _ _ _ _ _ _ _ _ _ (IHC _ L) (sub_eval _ _ _ _ _ _ L H m Hn S) HR sk E).
Qed.

Lemma sub_code X G k D s : msz X < n -> typ G X (tsort k) (usort k) -> mlttS X -> ~ haspred G -> SS D s G ->
  mlttS (subst s X) /\ exists N P, NT D N k /\ TmC D (subst s X) N (tsort k) (usort k) /\ R (rank k) D N k P.
Proof.
  intros L H m Hn S. destruct (sub_eval _ _ _ _ _ _ L H m Hn S) as [E | E].
  - exact (Sem_code' _ _ _ _ E).
  - exfalso. exact (Clo_not_sort' _ _ _ _ _ _ (SS_W _ _ _ S) E (or_introl eq_refl)).
Qed.

(** A semantic element of a pack, as an extension of a semantic substitution. *)
Lemma SS_ext D s G A kA D' r a l F P : SS D s G -> Wr D' r D -> isty G A kA -> R l D' F kA P -> P a ->
  tyeqk D' (subst (fun x => ren r (s x)) A) F kA ->
  SS D' (scons a (fun x => ren r (s x))) (evar A kA :: G).
Proof.
  intros S w iA HR h E. pose proof (typ_of_el _ _ _ _ _ _ HR h) as Ta.
  pose proof (SS_wk _ _ _ _ _ S w) as S'.
  apply SS_cons; [exact S' | | exact (Sem_of _ _ _ _ _ _ _ _ HR h E (samecls_refl _))
                 | exact (proj2 (LR_el _ _ _ _ _ _ _ HR h))].
  apply (typ_to _ _ F _ kA); [exact Ta | apply tyeqk_sym, E | apply samecls_refl |].
  exact (sub_isty _ _ _ _ _ iA (SS_wsub _ _ _ S')).
Qed.

Lemma TypC_u D t u T k N k' l P : TmC D t u T k -> R l D N k' P -> samecls k' k -> tyeqk D T N k' -> TypC D u N k'.
Proof.
  intros Et HR sk EN. apply (TypC_conv' _ _ T _ k); [exact (TmC_typ_r _ _ _ _ _ Et) | apply samecls_sym, sk | | exact (LR_isty _ _ _ _ _ _ HR)].
  exact (tyeqk_samecls _ _ _ _ _ sk EN).
Qed.

Lemma Conv_step : ConvT n.
Proof.
  intros D t T k HC l N k' P HR sk' EN.
  destruct (Clo_canon _ _ _ _ _ HC)
    as (G & u & U & kU & s & hsz & hint & CTu & skU & nkU & mu & HnG & Ss & mt & Et & EU & c1 & c2 & c3 & c4).
  pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as Hn. pose proof (SS_wsub _ _ _ Ss) as ws.
  assert (skk : samecls kU k') by (eapply samecls_trans; [exact skU | apply samecls_sym, sk']).
  assert (nk' : notP k') by (apply (samecls_notP kU); [exact skk | exact nkU]).
  assert (EN' : tyeqk D (subst s U) N k').
  { eapply tyeqk_trans; [apply (tyeqk_samecls _ _ _ kU); [exact skk | exact EU] | exact EN]. }
  pose proof (TypC_u _ _ _ _ _ _ _ _ _ Et HR sk' EN) as Tu.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mu) as mus.
  enough (Pu : P (subst s u)).
  { apply (R_clos _ _ _ _ _ HR _ _ Pu); [| exact mt].
    apply TmC_sym. apply (TmC_conv' _ _ _ T _ k); [exact Et | apply samecls_sym, sk'
                                                 | exact (tyeqk_samecls _ _ _ _ _ sk' EN) | exact (LR_isty _ _ _ _ _ _ HR)]. }
  pose proof (LR_HN _ _ _ _ _ _ HR) as hN.
  destruct u; cbn in hint; try contradiction; cbn in CTu, hsz.
  (* λ *)
  - destruct CTu as (kA & B & -> & -> & iX & Tb). rename u1 into X, u2 into b. cbn [subst] in *.
    pose proof (R_head_c _ _ _ _ _ (tpi kA kB (subst s X) (subst (ups s) B)) HR nk' Logic.I Logic.I ltac:(cbn; discriminate) EN') as Hh.
    destruct (HN_pi_inv _ _ _ _ _ _ _ hN nk' Hh) as (kA' & kB' & F' & B' & -> & _ & _ & _).
    destruct (R_pi_inv _ _ _ _ _ _ _ _ HR nk') as (PF & PG & kl & iN & _ & _ & _ & HF & HG & pe).
    pose proof (typ_isty _ _ _ _ Tb) as iB.
    pose proof (sub_isty _ _ _ _ _ (isty_pi_c _ _ _ _ _ iX iB) ws) as iU. cbn [subst] in iU.
    destruct (inj_pi _ _ _ _ _ _ _ _ _ _ _ _ Hn iU iN EN') as (<- & <- & EF & EB).
    apply pe. split; [exact Tu | split; [exact mus |]].
    intros D' r a w' ha. pose proof (proj1 w') as wr.
    destruct (HG _ _ _ w' ha) as (NB & nNB & eNB & LB).
    pose proof (HF _ _ w') as LF.
    pose proof (sub_isty _ _ _ _ _ iX ws) as iXs.
    assert (EX : tyeqk D' (subst (fun x => ren r (s x)) X) (ren r F') kA).
    { rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) wr). }
    pose proof (SS_ext _ _ _ _ _ _ _ _ _ _ _ Ss w' iX LF ha EX) as Ss'.
    pose proof (typ_of_el _ _ _ _ _ _ LF ha) as Ta.
    assert (Ta' : typ D' a (ren r (subst s X)) kA).
    { apply (typ_to _ _ _ _ _ _ Ta); [| apply samecls_refl | exact (ren_isty _ _ _ _ _ iXs wr)].
      apply tyeqk_sym. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) wr). }
    assert (EBa : tyeqk D' (subst (scons a (fun x => ren r (s x))) B) NB kB).
    { rewrite <- inst1_ren_ups. eapply tyeqk_trans; [| exact eNB].
      exact (tyeqk_body _ _ _ _ _ _ _ _ _ EB w' Ta'). }
    assert (Pb : PG D' r a (subst (scons a (fun x => ren r (s x))) b)).
    { apply (sub_in b _ _ _ _ _ _ _ _ _ ltac:(lia) Tb (proj2 mu) (nhp_var _ _ _ HnG) Ss' LB (samecls_refl _) EBa). }
    apply (R_clos _ _ _ _ _ LB _ _ Pb).
    + pose proof (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tb) ws) as wsu.
      pose proof (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ iXs wr) wr) as wu.
      pose proof (ren_typ _ _ _ _ _ _ (sub_typ _ _ _ _ _ _ Tb wsu) wu) as Tb'.
      pose proof (pi_beta _ _ _ _ _ _ _ Tb' Ta') as Hb. rewrite !inst1_ren_ups in Hb.
      apply TmC_sym. apply (TmC_conv _ _ _ (subst (scons a (fun x => ren r (s x))) B)); [apply TmC_of; exact Hb | exact EBa |].
      exact (NT_isty _ _ _ nNB).
    + cbn [mlttS]. split; [apply mlttS_ren, mus | exact (proj2 (LR_el _ _ _ _ _ _ _ LF ha))].
  (* refl *)
  - destruct CTu as (A & -> & -> & iA & Tx). rename u into x. cbn [subst] in *.
    pose proof (R_head_c _ _ _ _ _ (tid kA (subst s A) (subst s x) (subst s x)) HR nk' Logic.I Logic.I
                  ltac:(cbn; discriminate) EN') as Hh.
    destruct (HN_id_inv _ _ _ _ _ _ _ hN nk' Hh) as (kA' & A0 & a0 & b0 & -> & _).
    destruct (R_id_inv _ _ _ _ _ _ _ _ HR nk') as (PA & kl & iN & _ & _ & _ & _ & L0 & _ & _ & pe).
    pose proof (sub_isty _ _ _ _ _ (isty_id_c _ _ _ _ _ iA Tx Tx) ws) as iU. cbn [subst] in iU.
    destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ Hn iU iN EN') as (<- & EA0 & _ & _).
    apply pe. split; [exact Tu | split; [exact mus | left]].
    exists (subst s x). split; [| apply TmC_refl, Tu].
    exact (sub_in x _ _ _ _ _ _ _ _ _ ltac:(lia) Tx mu HnG Ss L0 (samecls_refl _) (tyeqk_of_tmeq _ _ _ _ EA0)).
  (* pairs *)
  - destruct CTu as (A & B & -> & -> & iA & iB & Ta & Tb). rename u1 into a, u2 into b. cbn [subst] in *.
    pose proof (R_head_c _ _ _ _ _ (tsig kA kB (subst s A) (subst (ups s) B)) HR nk' Logic.I Logic.I ltac:(cbn; discriminate) EN') as Hh.
    destruct (HN_sig_inv _ _ _ _ _ _ _ hN nk' Hh) as (kA' & kB' & F' & B' & -> & _ & _ & _).
    destruct (R_sig_inv _ _ _ _ _ _ _ _ HR nk') as (PF & PG & kl & iN & _ & _ & _ & HF & HG & pe).
    pose proof (sub_isty _ _ _ _ _ (isty_sig_c _ _ _ _ _ iA iB) ws) as iU. cbn [subst] in iU.
    destruct (inj_sig _ _ _ _ _ _ _ _ _ _ _ _ Hn iU iN EN') as (<- & <- & EF & EB).
    apply pe. split; [exact Tu | split; [exact mus |]].
    intros D' r w'. pose proof (proj1 w') as wr.
    pose proof (HF _ _ w') as LF.
    pose proof (SS_wk _ _ _ _ _ Ss w') as Ssr.
    pose proof (sub_isty _ _ _ _ _ iA ws) as iAs.
    assert (EA : tyeqk D' (subst (fun x => ren r (s x)) A) (ren r F') kA).
    { rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EF) wr). }
    assert (Pa : PF D' r (subst (fun x => ren r (s x)) a)).
    { exact (sub_in a _ _ _ _ _ _ _ _ _ ltac:(lia) Ta (proj1 mu) HnG Ssr LF (samecls_refl _) EA). }
    pose proof (SS_wsub _ _ _ Ssr) as wsr.
    pose proof (sub_isty _ _ _ _ _ iA wsr) as iAr.
    pose proof (sub_isty _ _ _ _ _ iB (wsub_upw _ _ _ _ _ (isty_wf _ _ _ iB) wsr)) as iBr.
    pose proof (sub_typ _ _ _ _ _ _ Ta wsr) as Tar.
    pose proof (sub_typ _ _ _ _ _ _ Tb wsr) as Tbr. rewrite subst_inst1 in Tbr.
    pose proof (sig_beta1 _ _ _ _ _ _ _ iAr iBr Tar Tbr) as B1.
    pose proof (sig_beta2 _ _ _ _ _ _ _ iAr iBr Tar Tbr) as B2.
    cbn [ren]. rewrite !ren_subst.
    assert (Pf : PF D' r (tfst kA kB (tpair kA kB (subst (fun x => ren r (s x)) a) (subst (fun x => ren r (s x)) b)))).
    { apply (R_clos _ _ _ _ _ LF _ _ Pa).
      - apply TmC_sym. apply (TmC_conv _ _ _ (subst (fun x => ren r (s x)) A));
          [apply TmC_of; exact B1 | exact EA | exact (LR_isty _ _ _ _ _ _ LF)].
      - cbn [mlttS]. split; apply mlttS_subst; try exact (SS_mltt _ _ _ Ssr); cbn in mu; tauto. }
    split; [exact Pf |].
    destruct (HG _ _ _ w' Pf) as (NB & nNB & eNB & LB).
    assert (Tf : typ D' (tfst kA kB (tpair kA kB (subst (fun x => ren r (s x)) a) (subst (fun x => ren r (s x)) b)))
                   (ren r (subst s A)) kA).
    { rewrite ren_subst. exact (tmeq_typ_l _ _ _ _ _ B1). }
    assert (EB1 : tyeqk D' (inst1 (subst (ups (fun x => ren r (s x))) B) (subst (fun x => ren r (s x)) a)) NB kB).
    { eapply tyeqk_trans; [apply (tyeqk_of _ _ _ kB); [apply samecls_refl |];
        exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) iBr) |].
      rewrite <- ren_ups. eapply tyeqk_trans; [| exact eNB].
      exact (tyeqk_body _ _ _ _ _ _ _ _ _ EB w' Tf). }
    assert (Pb : PG D' r (tfst kA kB (tpair kA kB (subst (fun x => ren r (s x)) a) (subst (fun x => ren r (s x)) b)))
                   (subst (fun x => ren r (s x)) b)).
    { apply (sub_in b _ _ _ _ _ _ _ _ _ ltac:(lia) Tb (proj2 mu) HnG Ssr LB (samecls_refl _)).
      rewrite subst_inst1. exact EB1. }
    apply (R_clos _ _ _ _ _ LB _ _ Pb).
    + apply TmC_sym. apply (TmC_conv _ _ _ (inst1 (subst (ups (fun x => ren r (s x))) B) (subst (fun x => ren r (s x)) a)));
        [apply TmC_of; exact B2 | exact EB1 | exact (NT_isty _ _ _ nNB)].
    + cbn [mlttS]. split; apply mlttS_subst; try exact (SS_mltt _ _ _ Ssr); cbn in mu; tauto.
  (* left injection *)
  - destruct CTu as (A & B & -> & -> & s0 & iB & Ta). rename u into a. cbn [subst] in *.
    pose proof (R_head_c _ _ _ _ _ (tsum k0 (subst s A) (subst s B)) HR nk' Logic.I Logic.I ltac:(cbn; discriminate) EN') as Hh.
    destruct (HN_sum_inv _ _ _ _ _ _ hN nk' Hh) as (k1 & A1 & A2 & -> & _ & _).
    destruct (R_sum_inv _ _ _ _ _ _ _ HR nk') as (P1 & P2 & _ & kl & iN & _ & _ & _ & L1 & L2 & pe).
    pose proof (sub_isty _ _ _ _ _ (isty_sum_c _ _ _ _ s0 (typ_isty _ _ _ _ Ta) iB) ws) as iU. cbn [subst] in iU.
    destruct (inj_sum _ _ _ _ _ _ _ _ _ _ Hn iU iN EN') as (<- & EA1 & EA2).
    apply pe. split; [exact Tu | split; [exact mus | left]].
    exists (subst s a). split; [| apply TmC_refl, Tu].
    exact (sub_in a _ _ _ _ _ _ _ _ _ ltac:(lia) Ta (proj2 mu) HnG Ss L1 (samecls_refl _) (tyeqk_of_tmeq _ _ _ _ EA1)).
  (* right injection *)
  - destruct CTu as (A & B & -> & -> & s0 & iA & Tb). rename u into b. cbn [subst] in *.
    pose proof (R_head_c _ _ _ _ _ (tsum k0 (subst s A) (subst s B)) HR nk' Logic.I Logic.I ltac:(cbn; discriminate) EN') as Hh.
    destruct (HN_sum_inv _ _ _ _ _ _ hN nk' Hh) as (k1 & A1 & A2 & -> & _ & _).
    destruct (R_sum_inv _ _ _ _ _ _ _ HR nk') as (P1 & P2 & _ & kl & iN & _ & _ & _ & L1 & L2 & pe).
    pose proof (sub_isty _ _ _ _ _ (isty_sum_c _ _ _ _ s0 iA (typ_isty _ _ _ _ Tb)) ws) as iU. cbn [subst] in iU.
    destruct (inj_sum _ _ _ _ _ _ _ _ _ _ Hn iU iN EN') as (<- & EA1 & EA2).
    apply pe. split; [exact Tu | split; [exact mus | right; left]].
    exists (subst s b). split; [| apply TmC_refl, Tu].
    exact (sub_in b _ _ _ _ _ _ _ _ _ ltac:(lia) Tb (proj2 mu) HnG Ss L2 (samecls_refl _) (tyeqk_of_tmeq _ _ _ _ EA2)).
Qed.

End Step.
