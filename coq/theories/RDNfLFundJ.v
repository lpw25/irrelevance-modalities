(** * The fundamental lemma: [J] (milestone 4h).

    On [refl] (semantic, or a closure) [J] computes by β ([J_refl]); the
    type is adjusted by functionality in the three variables of the
    motive ([RDNfLFunc3.func3]). The case of a normal neutral is the
    statement [J_ne_stmt], proved in [RDNfLFundJne.v]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2
  RDNfLFund3 RDNfLFund4 RDNfLFund5 RDNfLFunc3.

Lemma inst1_reflinst k B x : inst1 (reflinst k B) x = inst3 B x x (trefl k x).
Proof.
  unfold inst1, reflinst, inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|z]]]; reflexivity.
Qed.

(** The neutral case. *)
Definition J_ne_stmt : Prop :=
  forall n, (forall m, m < n -> FundT m) -> (forall m, m < n -> ConvT m) ->
  forall kA kB A B d a b e G D s l0 N k0 P,
  msz (tJ kA kB A B d a b e) <= n -> isty G A kA -> isty (Jctx G A kA) B kB ->
  typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> typ G b A kA ->
  typ G e (tid kA A a b) (kT (lvl kA)) -> mlttS (tJ kA kB A B d a b e) -> ~ haspred G -> SS D s G -> notP kB ->
  R l0 D N k0 P -> samecls k0 (kT (lvl kA)) -> tyeqk D (tid kA (subst s A) (subst s a) (subst s b)) N k0 ->
  P (subst s e) -> NeS D (subst s e) N k0 ->
  Sem D (subst s (tJ kA kB A B d a b e)) (subst s (inst3 B a b e)) kB.

Section Step.
Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

Lemma J_refl kA kB A B d a b e G D s x0 :
  msz d < n -> msz A < n -> msz a < n -> isty G A kA -> isty (Jctx G A kA) B kB ->
  typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> typ G b A kA ->
  mlttS A -> mlttS a -> mlttS d -> mlttS (subst s (tJ kA kB A B d a b e)) -> ~ haspred G -> SS D s G ->
  tmeq D (subst s e) (trefl kA x0) (tid kA (subst s A) (subst s a) (subst s b)) (kT (lvl kA)) ->
  Eval (msz d) D (subst s (tJ kA kB A B d a b e)) (subst s (inst3 B a b e)) kB.
Proof.
  intros Ld LA La iA iB Td Ta Tb mA ma md mt Hn Ss Ee.
  pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as HnD.
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs.
  pose proof (sub_typ _ _ _ _ _ _ (isty_code _ _ _ iB) (wsub_Jctxw _ _ _ _ _ (isty_wf _ _ _ iB) ws)) as TBs.
  pose proof (decode _ _ _ TBs) as iBs.
  pose proof (sub_typ _ _ _ _ _ _ Td (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Td) ws)) as Tds. rewrite subst_reflinst in Tds.
  pose proof (sub_typ _ _ _ _ _ _ Ta ws) as Tas. pose proof (sub_typ _ _ _ _ _ _ Tb ws) as Tbs.
  pose proof (tmeq_typ_r _ _ _ _ _ Ee) as Trx.
  destruct (refl_inv _ _ _ _ _ _ _ _ HnD Trx) as (_ & Exa & Exb).
  pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Exa) Exb) as Eab.
  destruct (code_at n IHF A _ _ _ _ LA (isty_code _ _ _ iA) mA Hn Ss) as (NA & PA & nA & ENA & HA).
  pose proof (sub_in n IHF IHC a _ _ _ _ _ _ _ _ _ La Ta ma Hn Ss HA (samecls_refl _) (tyeqk_of_tmeq _ _ _ _ ENA)) as Pa.
  pose proof (Sem_of _ _ _ _ _ _ _ _ HA Pa (tyeqk_of_tmeq _ _ _ _ ENA) (samecls_refl _)) as Sa.
  pose proof (SS_cons _ _ _ _ _ _ Ss Tas Sa (mlttS_subst _ _ (SS_mltt _ _ _ Ss) ma)) as Ss2.
  pose proof (sub_eval n IHF d _ _ _ _ _ Ld Td md (nhp_var _ _ _ Hn) Ss2) as Ed.
  rewrite <- (inst1_ups s (subst s a) (reflinst kA B)), subst_reflinst, inst1_reflinst in Ed.
  rewrite subst_inst3.
  (* e ≡ refl a at Id(a, a) *)
  assert (Ere : tmeq D (trefl kA (subst s a)) (subst s e) (tid kA (subst s A) (subst s a) (subst s a)) (kT (lvl kA))).
  { apply (eq_trans _ _ (trefl kA x0)); [exact (cong_refl _ _ _ _ _ iAs (eq_sym _ _ _ _ _ Exa)) |].
    apply (eq_conv _ _ _ (tid kA (subst s A) (subst s a) (subst s b))); [exact (eq_sym _ _ _ _ _ Ee) |].
    apply tyeq_decode, cong_id; [apply eq_refl', isty_code, iAs | apply eq_refl', Tas | apply eq_sym, Eab]. }
  pose proof (func3 _ _ _ _ _ _ _ _ _ _ _ TBs (eq_refl' _ _ _ _ Tas) Eab Ere) as ET.
  pose proof (ty_J _ _ _ _ _ _ _ _ _ iAs iBs Tds Tas Tbs (tmeq_typ_l _ _ _ _ _ Ee)) as TJ.
  pose proof (typ_isty _ _ _ _ TJ) as iT.
  apply (Eval_back _ _ (subst (scons (subst s a) s) d));
    [exact (Eval_conv _ _ _ _ _ _ Ed (tyeqk_of _ _ _ _ _ (samecls_refl _) ET) iT) | | exact mt].
  apply TmC_of. cbn [subst].
  apply (eq_trans _ _ (tJ kA kB (subst s A) (subst (ups_n 3 s) B) (subst (ups s) d) (subst s a) (subst s b) (trefl kA x0))).
  - apply cong_J; [apply tyeq_refl, iAs | apply tyeq_refl, iBs | apply eq_refl', Tds | apply eq_refl', Tas
                  | apply eq_refl', Tbs | exact Ee].
  - pose proof (J_beta_refl _ _ _ _ _ _ _ _ _ iAs iBs Tds Tas Tbs Trx Eab) as Hb. rewrite inst1_ups in Hb.
    apply (eq_conv _ _ _ _ _ _ Hb).
    apply (func3 _ _ _ _ _ _ _ _ _ _ _ TBs (eq_refl' _ _ _ _ Tas) (eq_refl' _ _ _ _ Tbs) (eq_sym _ _ _ _ _ Ee)).
Qed.

Hypothesis Jne : J_ne_stmt.

Lemma H_J kA kB A B d a b e : HeadOK n (tJ kA kB A B d a b e).
Proof.
  intros G U kU D s L C mt Hn Ss nkB. destruct C as (-> & -> & iA & iB & Td & Ta & Tb & Te). cbn in L.
  pose proof mt as mt0. cbn in mt. destruct mt as (mA & mB & md & ma & mb & me).
  pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as HnD.
  pose proof (sub_typ _ _ _ _ _ _ Te ws) as Tes. cbn [subst] in Tes.
  pose proof (typ_isty _ _ _ _ Tes) as iIds.
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mt0) as mts.
  assert (nk : notP (kT (lvl kA))) by exact Logic.I.
  destruct (sub_eval n IHF e _ _ _ _ _ ltac:(lia) Te me Hn Ss) as [Ee | Ee]; cbn [subst] in Ee.
  - destruct Ee as (l0 & N & k0 & P & sk & HR & EN & Pe).
    assert (nk0 : notP k0) by (eapply samecls_notP; [apply samecls_sym, sk | exact nk]).
    pose proof Pe as Pe1.
    pose proof (R_head_c _ _ _ _ _ (tid kA (subst s A) (subst s a) (subst s b)) HR nk0 Logic.I Logic.I
                  ltac:(cbn; discriminate) EN) as Hh.
    destruct (HN_id_inv _ _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk0 Hh) as (kA1 & A1 & a1 & b1 & EN1 & _).
    subst N.
    destruct (R_id_inv _ _ _ _ _ _ _ _ HR nk0) as (PA & kl & iN & _ & _ & _ & _ & L0 & _ & _ & pe).
    destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ HnD iIds iN EN) as (<- & _ & _ & _).
    apply pe in Pe1 as (_ & _ & [(x0 & Px0 & Ex0) | Ne]).
    + apply (Eval_mono (msz d)); [| cbn [msz]; lia].
      exact (J_refl kA kB A B d a b e G D s x0 ltac:(lia) ltac:(lia) ltac:(lia) iA iB Td Ta Tb mA ma md mts Hn Ss
               (TmC_to _ _ _ _ _ _ _ Ex0 (tyeqk_sym _ _ _ _ EN) sk iIds)).
    + left. exact (Jne n IHF IHC kA kB A B d a b e G D s _ _ _ _ L iA iB Td Ta Tb Te mt0 Hn Ss nkB HR sk EN Pe Ne).
  - destruct (Clo_at _ _ _ _ _ _ Ee Logic.I Logic.I ltac:(cbn; discriminate) nk (samecls_refl _))
      as (G' & u & U' & kU' & s' & hsz & hint & CTu & skU & mu & HnG' & Ss' & Et & EU & Hh).
    destruct u; cbn in hint; try contradiction; cbn in CTu;
      [ destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      |
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate].
    destruct CTu as (A' & -> & -> & iA' & Tx'). rename u into x'. cbn [subst] in EU, Et.
    pose proof (sub_isty _ _ _ _ _ (isty_id_c _ _ _ _ _ iA' Tx' Tx') (SS_wsub _ _ _ Ss')) as iU's. cbn [subst] in iU's.
    destruct (inj_id _ _ _ _ _ _ _ _ _ _ _ _ HnD iU's iIds EU) as (-> & _ & _ & _).
    apply (Eval_mono (msz d)); [| cbn [msz]; lia].
    exact (J_refl kA kB A B d a b e G D s (subst s' x') ltac:(lia) ltac:(lia) ltac:(lia) iA iB Td Ta Tb mA ma md mts
             Hn Ss (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iIds)).
Qed.

End Step.
