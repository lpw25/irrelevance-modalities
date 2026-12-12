(** * The fundamental lemma: [case] (milestone 4g).

    On an injection (a semantic one or a closure) [case] computes by β;
    on a normal neutral the motive and the branches are normalised (at
    generic variables reflected at the normal components of the neutral's
    inferred type) and the result is a normal neutral, reflected at the
    normal code of the instantiated motive. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2
  RDNfLFund3 RDNfLFund4.

Lemma subst_sinl_cons a s k C : subst (scons a s) (subst (sinlI k) C) = subst (scons (tinl k a) s) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|x]; reflexivity. Qed.

Lemma subst_sinr_cons a s k C : subst (scons a s) (subst (sinrI k) C) = subst (scons (tinr k a) s) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|x]; reflexivity. Qed.

Lemma subst_sinl_ups s k C : subst (sinlI k) (subst (ups s) C) = subst (scons (tinl k (tvar 0)) (fun x => ren S (s x))) C.
Proof.
  rewrite subst_subst. apply subst_ext. intros [|x]; [reflexivity |]. cbn. unfold wk. rewrite subst_ren, ren_as_subst.
  reflexivity.
Qed.

Lemma subst_sinr_ups s k C : subst (sinrI k) (subst (ups s) C) = subst (scons (tinr k (tvar 0)) (fun x => ren S (s x))) C.
Proof.
  rewrite subst_subst. apply subst_ext. intros [|x]; [reflexivity |]. cbn. unfold wk. rewrite subst_ren, ren_as_subst.
  reflexivity.
Qed.

Lemma HN_cls D T k k' : HN D T k -> samecls k k' -> HN D T k'.
Proof.
  intros H s. destruct H.
  - apply samecls_sym, samecls_P in s. subst. apply HNprop. assumption.
  - apply HNsort; eapply samecls_notP; eassumption.
  - apply HNunitT; eapply samecls_notP; eassumption.
  - apply HNpi; [eapply samecls_notP; eassumption | assumption ..].
  - apply HNsig; [eapply samecls_notP; eassumption | assumption ..].
  - apply HNsum; [eapply samecls_notP; eassumption | assumption ..].
  - apply HNid; [eapply samecls_notP; eassumption | assumption ..].
  - eapply HNne; [eapply samecls_notP; eassumption | eassumption | assumption].
Qed.

(** The generic variable of a weakening by one, reflected in a pack. *)
Lemma var0_in l D F k k' P A0 : R l (evar A0 k :: D) F k' P -> samecls k k' -> HN D A0 k -> mlttS A0 ->
  tyeqk (evar A0 k :: D) (wk A0) F k -> P (tvar 0).
Proof.
  intros H sk h m E. apply (proj2 (RR _ _ _ _ _ H) (tvar 0) (wk A0) k).
  - apply neLx_var; [exact (proj1 (LR_W _ _ _ _ _ _ H)) | apply look_here].
  - exact sk.
  - exact (HN_ren _ _ _ h _ _ (wren_wk1 _ _ _ (proj1 (LR_W _ _ _ _ _ _ H)))).
  - apply mlttS_ren, m.
  - exact E.
  - exact Logic.I.
Qed.

Section Step.
Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

Lemma case_inl k kC A B C l r e G D s a0 :
  msz l < n -> sumsort k -> isty G A k -> isty G B k -> isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  mlttS l -> mlttS (subst s (tcase k kC A B C l r e)) -> ~ haspred G -> SS D s G ->
  Sem D a0 (subst s A) k -> tmeq D (subst s e) (tinl k a0) (tsum k (subst s A) (subst s B)) k ->
  Eval (msz l) D (subst s (tcase k kC A B C l r e)) (subst s (inst1 C e)) kC.
Proof.
  intros L s0 iA iB iC Tl Tr ml mt Hn Ss Sa Ee.
  pose proof (SS_wsub _ _ _ Ss) as ws.
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs. pose proof (sub_isty _ _ _ _ _ iB ws) as iBs.
  pose proof (sub_isty _ _ _ _ _ iC (wsub_upw _ _ _ _ _ (isty_wf _ _ _ iC) ws)) as iCs. cbn [subst] in iCs.
  pose proof (Sem_typ _ _ _ _ Sa iAs) as Ta0.
  pose proof (SS_cons _ _ _ _ _ _ Ss Ta0 Sa (proj1 (Sem_el _ _ _ _ Sa))) as Ss2.
  pose proof (sub_eval n IHF l _ _ _ _ _ L Tl ml (nhp_var _ _ _ Hn) Ss2) as El.
  rewrite subst_sinl_cons in El.
  rewrite subst_inst1.
  assert (ET : tyeqk D (subst (scons (tinl k a0) s) C) (inst1 (subst (ups s) C) (subst s e)) kC).
  { rewrite <- inst1_ups. apply (tyeqk_of _ _ _ kC); [apply samecls_refl |].
    exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Ee) iCs). }
  pose proof (isty_subst _ _ _ _ _ _ iCs (tmeq_typ_l _ _ _ _ _ Ee)) as iT.
  apply (Eval_back _ _ (subst (scons a0 s) l)); [exact (Eval_conv _ _ _ _ _ _ El ET iT) | | exact mt].
  pose proof (sub_typ _ _ _ _ _ _ Tl (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tl) ws)) as Tls. rewrite subst_sinl in Tls.
  pose proof (sub_typ _ _ _ _ _ _ Tr (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tr) ws)) as Trs. rewrite subst_sinr in Trs.
  cbn [subst]. apply TmC_of.
  apply (eq_trans _ _ (tcase k kC (subst s A) (subst s B) (subst (ups s) C) (subst (ups s) l) (subst (ups s) r) (tinl k a0))).
  - apply cong_case; [exact s0 | apply tyeq_refl, iAs | apply tyeq_refl, iBs | apply tyeq_refl, iCs
                     | apply eq_refl', Tls | apply eq_refl', Trs | exact Ee].
  - pose proof (sum_beta_inl _ _ _ _ _ _ _ _ _ s0 iAs iBs iCs Tls Trs Ta0) as Hb. rewrite inst1_ups in Hb.
    apply (eq_conv _ _ _ _ _ _ Hb). apply tyeq_sym. exact (functionality_ty _ _ _ _ _ _ _ Ee iCs).
Qed.

Lemma case_inr k kC A B C l r e G D s b0 :
  msz r < n -> sumsort k -> isty G A k -> isty G B k -> isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  mlttS r -> mlttS (subst s (tcase k kC A B C l r e)) -> ~ haspred G -> SS D s G ->
  Sem D b0 (subst s B) k -> tmeq D (subst s e) (tinr k b0) (tsum k (subst s A) (subst s B)) k ->
  Eval (msz r) D (subst s (tcase k kC A B C l r e)) (subst s (inst1 C e)) kC.
Proof.
  intros L s0 iA iB iC Tl Tr mr mt Hn Ss Sb Ee.
  pose proof (SS_wsub _ _ _ Ss) as ws.
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs. pose proof (sub_isty _ _ _ _ _ iB ws) as iBs.
  pose proof (sub_isty _ _ _ _ _ iC (wsub_upw _ _ _ _ _ (isty_wf _ _ _ iC) ws)) as iCs. cbn [subst] in iCs.
  pose proof (Sem_typ _ _ _ _ Sb iBs) as Tb0.
  pose proof (SS_cons _ _ _ _ _ _ Ss Tb0 Sb (proj1 (Sem_el _ _ _ _ Sb))) as Ss2.
  pose proof (sub_eval n IHF r _ _ _ _ _ L Tr mr (nhp_var _ _ _ Hn) Ss2) as Er.
  rewrite subst_sinr_cons in Er.
  rewrite subst_inst1.
  assert (ET : tyeqk D (subst (scons (tinr k b0) s) C) (inst1 (subst (ups s) C) (subst s e)) kC).
  { rewrite <- inst1_ups. apply (tyeqk_of _ _ _ kC); [apply samecls_refl |].
    exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Ee) iCs). }
  pose proof (isty_subst _ _ _ _ _ _ iCs (tmeq_typ_l _ _ _ _ _ Ee)) as iT.
  apply (Eval_back _ _ (subst (scons b0 s) r)); [exact (Eval_conv _ _ _ _ _ _ Er ET iT) | | exact mt].
  pose proof (sub_typ _ _ _ _ _ _ Tl (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tl) ws)) as Tls. rewrite subst_sinl in Tls.
  pose proof (sub_typ _ _ _ _ _ _ Tr (wsub_upw _ _ _ _ _ (typ_wf _ _ _ _ Tr) ws)) as Trs. rewrite subst_sinr in Trs.
  cbn [subst]. apply TmC_of.
  apply (eq_trans _ _ (tcase k kC (subst s A) (subst s B) (subst (ups s) C) (subst (ups s) l) (subst (ups s) r) (tinr k b0))).
  - apply cong_case; [exact s0 | apply tyeq_refl, iAs | apply tyeq_refl, iBs | apply tyeq_refl, iCs
                     | apply eq_refl', Tls | apply eq_refl', Trs | exact Ee].
  - pose proof (sum_beta_inr _ _ _ _ _ _ _ _ _ s0 iAs iBs iCs Tls Trs Tb0) as Hb. rewrite inst1_ups in Hb.
    apply (eq_conv _ _ _ _ _ _ Hb). apply tyeq_sym. exact (functionality_ty _ _ _ _ _ _ _ Ee iCs).
Qed.

Lemma case_ne k kC A B C l r e G D s l0 N k0 P :
  msz C < n -> msz l < n -> msz r < n -> sumsort k -> isty G A k -> isty G B k ->
  isty (evar (tsum k A B) k :: G) C kC ->
  typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
  typ G e (tsum k A B) k -> mlttS (tcase k kC A B C l r e) -> ~ haspred G -> SS D s G ->
  R l0 D N k0 P -> samecls k0 k -> tyeqk D (tsum k (subst s A) (subst s B)) N k0 -> P (subst s e) ->
  NeS D (subst s e) N k0 ->
  Sem D (subst s (tcase k kC A B C l r e)) (subst s (inst1 C e)) kC.
Proof.
  intros LC Ll Lr s0 iA iB iC Tl Tr Te mt Hn Ss HR sk EN Pe (nn & T0 & kn & ne & skn & hT0 & mT0 & ET0 & mnn & Enn).
  pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as HnD.
  pose proof mt as mt0. cbn in mt. destruct mt as (_ & mA & mB & mC & ml & mr & me).
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs. pose proof (sub_isty _ _ _ _ _ iB ws) as iBs.
  pose proof (isty_sum_c _ _ _ _ s0 iAs iBs) as iSs.
  pose proof (isty_sum_c _ _ _ _ s0 iA iB) as iSG.
  pose proof (sub_isty _ _ _ _ _ iC (wsub_upw _ _ _ _ _ (isty_wf _ _ _ iC) ws)) as iCs. cbn [subst] in iCs.
  assert (nk : notP k) by (destruct k; cbn in s0 |- *; tauto).
  assert (nk0 : notP k0) by (eapply samecls_notP; [apply samecls_sym, sk | exact nk]).
  assert (nkn : notP kn) by (eapply samecls_notP; [apply samecls_sym, skn | exact nk0]).
  (* the pack is a sum pack *)
  pose proof (R_head_c _ _ _ _ _ (tsum k (subst s A) (subst s B)) HR nk0 Logic.I Logic.I ltac:(cbn; discriminate) EN) as Hh.
  destruct (HN_sum_inv _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk0 Hh) as (k1 & A1 & A2 & -> & _ & _).
  destruct (R_sum_inv _ _ _ _ _ _ _ HR nk0) as (P1 & P2 & _ & kl & iN & _ & _ & _ & L1 & L2 & pe).
  destruct (inj_sum _ _ _ _ _ _ _ _ _ _ HnD iSs iN EN) as (<- & EA1 & EB1).
  (* the inferred type of the neutral *)
  pose proof (neLx_typ _ _ _ _ _ ne) as Tn. pose proof (typ_isty _ _ _ _ Tn) as iT0.
  pose proof (HN_eq_head _ _ _ _ _ _ HnD (LR_HN _ _ _ _ _ _ HR) nk0 hT0 nkn (tyeqk_sym _ _ _ _ ET0)) as Hh0.
  destruct (HN_sum_inv _ _ _ _ _ _ hT0 nkn Hh0) as (k2 & A0 & B0 & -> & hA0 & hB0).
  assert (ET0s : tyeqk D (tsum k2 A0 B0) (tsum k (subst s A) (subst s B)) kn).
  { eapply tyeqk_trans; [exact ET0 |]. apply (tyeqk_samecls _ _ _ k0); [apply samecls_sym, skn | apply tyeqk_sym, EN]. }
  destruct (inj_sum _ _ _ _ _ _ _ _ _ _ HnD iT0 iSs ET0s) as (-> & EA0 & EB0).
  cbn in mT0. destruct mT0 as (_ & mA0 & mB0).
  destruct (comps_sum _ _ _ _ _ iT0) as (_ & TA0 & TB0).
  pose proof (decode _ _ _ TA0) as iA0. pose proof (decode _ _ _ TB0) as iB0.
  pose proof (isty_sum_c _ _ _ _ s0 iA0 iB0) as iT0k.
  assert (skk : samecls kn k) by (eapply samecls_trans; eassumption).
  pose proof (typ_to _ _ _ _ _ _ Tn (tyeqk_refl _ _ _ iT0) skk iT0k) as Tnk.
  pose proof (TmC_to _ _ _ _ _ _ _ Enn (tyeqk_sym _ _ _ _ EN) sk iSs) as Enn'.
  assert (E0 : tyeq D (tsum k (subst s A) (subst s B)) (tsum k A0 B0) k).
  { apply (tyeqk_exact _ _ _ _ HnD iSs iT0k). apply (tyeqk_samecls _ _ _ kn); [exact skk | apply tyeqk_sym, ET0s]. }
  (* the motive *)
  pose proof (Wr_wk1 _ _ _ w iT0k) as w0.
  destruct (R_wk _ _ _ _ _ HR _ _ w0) as (Q0 & HQ0 & _).
  assert (q0 : Q0 (tvar 0)).
  { apply (var0_in _ _ _ _ _ _ _ HQ0 (samecls_sym _ _ sk) (HN_cls _ _ _ _ hT0 skk) ltac:(cbn; tauto)).
    exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_samecls _ _ _ kn k skk ET0) (proj1 w0)). }
  assert (SS0 : SS (evar (tsum k A0 B0) k :: D) (ups s) (evar (tsum k A B) k :: G)).
  { change (ups s) with (scons (tvar 0) (fun x => ren S (s x))).
    apply (SS_ext' _ _ _ _ _ _ _ _ Ss w0 iSG). apply (Sem_of _ _ _ _ _ _ _ _ HQ0 q0); [| exact sk].
    rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ EN (proj1 w0)). }
  destruct (code_at n IHF C _ _ _ _ LC (isty_code _ _ _ iC) mC (nhp_var _ _ _ Hn) SS0) as (NC & PC0 & nC & EC & _).
  (* the left branch *)
  pose proof (Wr_wk1 _ _ _ w iA0) as wL.
  destruct (R_wk _ _ _ _ _ HR _ _ wL) as (QL & HQL & _). cbn [ren] in HQL.
  destruct (R_sum_inv _ _ _ _ _ _ _ HQL nk0) as (P1' & P2' & _ & _ & _ & _ & _ & _ & L1' & L2' & peL).
  assert (EA0' : tyeqk D A0 A1 k).
  { eapply tyeqk_trans; [exact (tyeqk_of_tmeq _ _ _ _ EA0) | exact (tyeqk_of_tmeq _ _ _ _ EA1)]. }
  assert (v0 : P1' (tvar 0)).
  { apply (var0_in _ _ _ _ _ _ _ L1' (samecls_refl _) hA0 mA0). exact (tyeqk_ren _ _ _ _ _ _ EA0' (proj1 wL)). }
  assert (inl0 : QL (tinl k (tvar 0))).
  { apply peL. split; [| split; [cbn; split; [exact s0 | exact Logic.I] | left; exists (tvar 0); split; [exact v0 |]]].
    - exists k. split; [exact (samecls_sym _ _ sk) |].
      apply ty_inl; [exact s0 | exact (LR_isty _ _ _ _ _ _ L2') | exact (typ_of_el _ _ _ _ _ _ L1' v0)].
    - apply TmC_refl. exists k. split; [exact (samecls_sym _ _ sk) |].
      apply ty_inl; [exact s0 | exact (LR_isty _ _ _ _ _ _ L2') | exact (typ_of_el _ _ _ _ _ _ L1' v0)]. }
  assert (SSCL : SS (evar A0 k :: D) (scons (tinl k (tvar 0)) (fun x => ren S (s x))) (evar (tsum k A B) k :: G)).
  { apply (SS_ext' _ _ _ _ _ _ _ _ Ss wL iSG). apply (Sem_of _ _ _ _ _ _ _ _ HQL inl0); [| exact sk].
    rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ EN (proj1 wL)). }
  destruct (code_at n IHF C _ _ _ _ LC (isty_code _ _ _ iC) mC (nhp_var _ _ _ Hn) SSCL) as (TL & PTL & nTL & ETL & HTL).
  assert (SSL : SS (evar A0 k :: D) (ups s) (evar A k :: G)).
  { change (ups s) with (scons (tvar 0) (fun x => ren S (s x))).
    apply (SS_ext' _ _ _ _ _ _ _ _ Ss wL iA). apply (Sem_of _ _ _ _ _ _ _ _ L1' v0); [| apply samecls_refl].
    rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EA1) (proj1 wL)). }
  assert (PlL : PTL (subst (ups s) l)).
  { apply (sub_in n IHF IHC l _ _ _ _ _ _ _ _ _ Ll Tl ml (nhp_var _ _ _ Hn) SSL HTL (samecls_refl _)).
    change (ups s) with (scons (tvar 0) (fun x => ren S (s x))). rewrite subst_sinl_cons.
    exact (tyeqk_of_tmeq _ _ _ _ ETL). }
  destruct (proj1 (RR _ _ _ _ _ HTL) _ TL PlL (NT_HN _ _ _ nTL) (NT_isty _ _ _ nTL) (proj2 nTL)
              (tyeqk_refl _ _ _ (NT_isty _ _ _ nTL))) as (vl & nvl & mvl & Evl).
  assert (wsL : wsub (evar A0 k :: D) (sinlI k) (evar (tsum k A0 B0) k :: D)).
  { apply wsub_scons; [exact (wsub_ren _ _ _ (proj1 wL)) |].
    rewrite <- ren_as_subst. cbn [ren].
    apply ty_inl; [exact s0 | exact (ren_isty _ _ _ _ _ iB0 (proj1 wL)) |].
    apply ty_var; [exact (proj1 (Wr_W _ _ _ wL)) | apply look_here]. }
  assert (EL' : tyeqk (evar A0 k :: D) (subst (sinlI k) (subst (ups s) C)) TL kC).
  { rewrite subst_sinl_ups. exact (tyeqk_of_tmeq _ _ _ _ ETL). }
  assert (EL : tyeq (evar A0 k :: D) (subst (sinlI k) NC) TL kC).
  { apply (tyeqk_exact _ _ _ _ (proj2 (Wr_W _ _ _ wL))); [exact (sub_isty _ _ _ _ _ (NT_isty _ _ _ nC) wsL)
                                                       | exact (NT_isty _ _ _ nTL) |].
    eapply tyeqk_trans; [| exact EL'].
    apply (tyeqk_of _ _ _ kC); [apply samecls_refl |]. apply tyeq_decode.
    exact (sub_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ EC) wsL). }
  (* the right branch *)
  pose proof (Wr_wk1 _ _ _ w iB0) as wR.
  destruct (R_wk _ _ _ _ _ HR _ _ wR) as (QR & HQR & _). cbn [ren] in HQR.
  destruct (R_sum_inv _ _ _ _ _ _ _ HQR nk0) as (P1'' & P2'' & _ & _ & _ & _ & _ & _ & L1'' & L2'' & peR).
  assert (EB0' : tyeqk D B0 A2 k).
  { eapply tyeqk_trans; [exact (tyeqk_of_tmeq _ _ _ _ EB0) | exact (tyeqk_of_tmeq _ _ _ _ EB1)]. }
  assert (u0 : P2'' (tvar 0)).
  { apply (var0_in _ _ _ _ _ _ _ L2'' (samecls_refl _) hB0 mB0). exact (tyeqk_ren _ _ _ _ _ _ EB0' (proj1 wR)). }
  assert (inr0 : QR (tinr k (tvar 0))).
  { apply peR. split; [| split; [cbn; split; [exact s0 | exact Logic.I] | right; left; exists (tvar 0); split; [exact u0 |]]].
    - exists k. split; [exact (samecls_sym _ _ sk) |].
      apply ty_inr; [exact s0 | exact (LR_isty _ _ _ _ _ _ L1'') | exact (typ_of_el _ _ _ _ _ _ L2'' u0)].
    - apply TmC_refl. exists k. split; [exact (samecls_sym _ _ sk) |].
      apply ty_inr; [exact s0 | exact (LR_isty _ _ _ _ _ _ L1'') | exact (typ_of_el _ _ _ _ _ _ L2'' u0)]. }
  assert (SSCR : SS (evar B0 k :: D) (scons (tinr k (tvar 0)) (fun x => ren S (s x))) (evar (tsum k A B) k :: G)).
  { apply (SS_ext' _ _ _ _ _ _ _ _ Ss wR iSG). apply (Sem_of _ _ _ _ _ _ _ _ HQR inr0); [| exact sk].
    rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ EN (proj1 wR)). }
  destruct (code_at n IHF C _ _ _ _ LC (isty_code _ _ _ iC) mC (nhp_var _ _ _ Hn) SSCR) as (TR & PTR & nTR & ETR & HTR).
  assert (SSR : SS (evar B0 k :: D) (ups s) (evar B k :: G)).
  { change (ups s) with (scons (tvar 0) (fun x => ren S (s x))).
    apply (SS_ext' _ _ _ _ _ _ _ _ Ss wR iB). apply (Sem_of _ _ _ _ _ _ _ _ L2'' u0); [| apply samecls_refl].
    rewrite <- ren_subst. exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ EB1) (proj1 wR)). }
  assert (PrR : PTR (subst (ups s) r)).
  { apply (sub_in n IHF IHC r _ _ _ _ _ _ _ _ _ Lr Tr mr (nhp_var _ _ _ Hn) SSR HTR (samecls_refl _)).
    change (ups s) with (scons (tvar 0) (fun x => ren S (s x))). rewrite subst_sinr_cons.
    exact (tyeqk_of_tmeq _ _ _ _ ETR). }
  destruct (proj1 (RR _ _ _ _ _ HTR) _ TR PrR (NT_HN _ _ _ nTR) (NT_isty _ _ _ nTR) (proj2 nTR)
              (tyeqk_refl _ _ _ (NT_isty _ _ _ nTR))) as (vr & nvr & mvr & Evr).
  assert (wsR : wsub (evar B0 k :: D) (sinrI k) (evar (tsum k A0 B0) k :: D)).
  { apply wsub_scons; [exact (wsub_ren _ _ _ (proj1 wR)) |].
    rewrite <- ren_as_subst. cbn [ren].
    apply ty_inr; [exact s0 | exact (ren_isty _ _ _ _ _ iA0 (proj1 wR)) |].
    apply ty_var; [exact (proj1 (Wr_W _ _ _ wR)) | apply look_here]. }
  assert (ER' : tyeqk (evar B0 k :: D) (subst (sinrI k) (subst (ups s) C)) TR kC).
  { rewrite subst_sinr_ups. exact (tyeqk_of_tmeq _ _ _ _ ETR). }
  assert (ER : tyeq (evar B0 k :: D) (subst (sinrI k) NC) TR kC).
  { apply (tyeqk_exact _ _ _ _ (proj2 (Wr_W _ _ _ wR))); [exact (sub_isty _ _ _ _ _ (NT_isty _ _ _ nC) wsR)
                                                       | exact (NT_isty _ _ _ nTR) |].
    eapply tyeqk_trans; [| exact ER'].
    apply (tyeqk_of _ _ _ kC); [apply samecls_refl |]. apply tyeq_decode.
    exact (sub_tmeq _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ EC) wsR). }
  (* the type of the result *)
  pose proof (sub_typ _ _ _ _ _ _ Te ws) as Tes. cbn [subst] in Tes.
  pose proof (Sem_of _ _ _ _ _ _ _ _ HR Pe EN sk) as Sen.
  pose proof (SS_cons _ _ _ (tsum k A B) _ _ Ss Tes Sen (mlttS_subst _ _ (SS_mltt _ _ _ Ss) me)) as SSe.
  destruct (code_at n IHF C _ _ _ _ LC (isty_code _ _ _ iC) mC (nhp_var _ _ _ Hn) SSe) as (TC & PTC & nTC & ETC & HTC).
  assert (EC2' : tyeqk D (inst1 (subst (ups s) C) (subst s e)) TC kC).
  { rewrite inst1_ups. exact (tyeqk_of_tmeq _ _ _ _ ETC). }
  assert (EC2 : tyeq D (inst1 NC nn) TC kC).
  { apply (tyeqk_exact _ _ _ _ HnD); [exact (isty_subst _ _ _ _ _ _ (NT_isty _ _ _ nC) Tnk) | exact (NT_isty _ _ _ nTC) |].
    eapply tyeqk_trans; [| exact EC2'].
    apply (tyeqk_of _ _ _ kC); [apply samecls_refl |].
    eapply tyeq_trans; [exact (tyeq_subst _ _ _ _ _ _ _ (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EC)) Tnk) |].
    exact (functionality_ty _ _ _ _ _ _ _ (eq_sym _ _ _ _ _ Enn') iCs). }
  (* the neutral *)
  assert (Tn' : typ D (tcase k kC A0 B0 NC vl vr nn) TC kC).
  { apply (ty_conv _ _ (inst1 NC nn)); [| exact EC2].
    apply ty_case; [exact s0 | exact iA0 | exact iB0 | exact (NT_isty _ _ _ nC)
                   | apply (ty_conv _ _ TL); [exact (nfLx_typ _ _ _ _ _ nvl) | apply tyeq_sym, EL]
                   | apply (ty_conv _ _ TR); [exact (nfLx_typ _ _ _ _ _ nvr) | apply tyeq_sym, ER] | exact Tnk]. }
  assert (ne' : neLx True D (tcase k kC A0 B0 NC vl vr nn) TC kC).
  { exact (neLx_case True D kn k kC A0 B0 NC vl vr nn TL TR TC ne (proj1 nC) (proj1 nTL) EL nvl (proj1 nTR) ER nvr
             (proj1 nTC) EC2 Tn'). }
  assert (Pn' : PTC (tcase k kC A0 B0 NC vl vr nn)).
  { apply (proj2 (RR _ _ _ _ _ HTC) _ TC kC ne' (samecls_refl _) (NT_HN _ _ _ nTC) (proj2 nTC)
             (tyeqk_refl _ _ _ (NT_isty _ _ _ nTC))).
    cbn. repeat split; try assumption; exact (proj2 nC). }
  rewrite subst_inst1.
  apply (Sem_clos _ (tcase k kC A0 B0 NC vl vr nn));
    [exact (Sem_of _ _ _ _ _ _ _ _ HTC Pn' EC2' (samecls_refl _)) | | exact (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mt0)].
  apply TmC_sym, TmC_of. cbn [subst].
  pose proof (tyeq_decode _ _ _ _ EA0) as EA0t. pose proof (tyeq_decode _ _ _ _ EB0) as EB0t.
  apply cong_case; [exact s0 | apply tyeq_sym, EA0t | apply tyeq_sym, EB0t | | | | exact Enn'].
  - apply (tyeq_ctx_conv _ _ _ _ _ _ _ (tyeq_decode _ _ _ _ EC) iSs E0).
  - pose proof (isty_ctx_conv _ _ _ _ _ _ iCs iT0k (tyeq_sym _ _ _ _ E0)) as iC0.
    apply (tmeq_ctx_conv _ A0); [| exact iAs | apply tyeq_sym, EA0t].
    apply (TmC_to _ _ _ _ _ _ _ Evl (tyeqk_sym _ _ _ _ EL') (samecls_refl _)).
    exact (sub_isty _ _ _ _ _ iC0 wsL).
  - pose proof (isty_ctx_conv _ _ _ _ _ _ iCs iT0k (tyeq_sym _ _ _ _ E0)) as iC0.
    apply (tmeq_ctx_conv _ B0); [| exact iBs | apply tyeq_sym, EB0t].
    apply (TmC_to _ _ _ _ _ _ _ Evr (tyeqk_sym _ _ _ _ ER') (samecls_refl _)).
    exact (sub_isty _ _ _ _ _ iC0 wsR).
Qed.

Lemma H_case k kC A B C l r e : HeadOK n (tcase k kC A B C l r e).
Proof.
  intros G U kU D s L Cc mt Hn Ss nkC. destruct Cc as (-> & -> & s0 & iA & iB & iC & Tl & Tr & Te). cbn in L.
  pose proof mt as mt0. cbn in mt. destruct mt as (_ & mA & mB & mC & ml & mr & me).
  pose proof (SS_wsub _ _ _ Ss) as ws. pose proof (SS_W _ _ _ Ss) as w. pose proof (proj2 w) as HnD.
  pose proof (sub_isty _ _ _ _ _ iA ws) as iAs. pose proof (sub_isty _ _ _ _ _ iB ws) as iBs.
  pose proof (isty_sum_c _ _ _ _ s0 iAs iBs) as iSs.
  assert (nk : notP k) by (destruct k; cbn in s0 |- *; tauto).
  pose proof (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mt0) as mts.
  destruct (sub_eval n IHF e _ _ _ _ _ ltac:(lia) Te me Hn Ss) as [Ee | Ee]; cbn [subst] in Ee.
  - destruct Ee as (l0 & N & k0 & P & sk & HR & EN & Pe).
    assert (nk0 : notP k0) by (eapply samecls_notP; [apply samecls_sym, sk | exact nk]).
    pose proof (R_head_c _ _ _ _ _ (tsum k (subst s A) (subst s B)) HR nk0 Logic.I Logic.I ltac:(cbn; discriminate) EN) as Hh.
    destruct (HN_sum_inv _ _ _ _ _ _ (LR_HN _ _ _ _ _ _ HR) nk0 Hh) as (k1 & A1 & A2 & -> & _ & _).
    destruct (R_sum_inv _ _ _ _ _ _ _ HR nk0) as (P1 & P2 & _ & kl & iN & _ & _ & _ & L1 & L2 & pe).
    destruct (inj_sum _ _ _ _ _ _ _ _ _ _ HnD iSs iN EN) as (<- & EA1 & EB1).
    pose proof Pe as Pe0. apply pe in Pe0 as (_ & _ & [(a0 & Pa0 & Ea0) | [(b0 & Pb0 & Eb0) | Ne]]).
    + pose proof (Sem_of _ _ _ _ _ _ _ _ L1 Pa0 (tyeqk_of_tmeq _ _ _ _ EA1) (samecls_refl _)) as Sa.
      pose proof (TmC_to _ _ _ _ _ _ _ Ea0 (tyeqk_sym _ _ _ _ EN) sk iSs) as Ea0'.
      apply (Eval_mono (msz l)); [| cbn [msz]; lia].
      exact (case_inl k kC A B C l r e G D s _ ltac:(lia) s0 iA iB iC Tl Tr ml mts Hn Ss Sa Ea0').
    + pose proof (Sem_of _ _ _ _ _ _ _ _ L2 Pb0 (tyeqk_of_tmeq _ _ _ _ EB1) (samecls_refl _)) as Sb.
      pose proof (TmC_to _ _ _ _ _ _ _ Eb0 (tyeqk_sym _ _ _ _ EN) sk iSs) as Eb0'.
      apply (Eval_mono (msz r)); [| cbn [msz]; lia].
      exact (case_inr k kC A B C l r e G D s _ ltac:(lia) s0 iA iB iC Tl Tr mr mts Hn Ss Sb Eb0').
    + left. exact (case_ne k kC A B C l r e G D s _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) s0 iA iB iC Tl Tr Te mt0
                     Hn Ss HR sk EN Pe Ne).
  - destruct (Clo_at _ _ _ _ _ _ Ee Logic.I Logic.I ltac:(cbn; discriminate) nk (samecls_refl _))
      as (G' & u & U' & kU' & s' & hsz & hint & CTu & skU & mu & HnG' & Ss' & Et & EU & Hh).
    destruct u; cbn in hint; try contradiction; cbn in CTu;
      [ destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & -> & _); cbn in Hh; discriminate
      | destruct CTu as (? & ? & -> & _); cbn in Hh; discriminate
      | | ].
    + destruct CTu as (A' & B' & -> & -> & s1 & iB' & Ta'). rename u into a'. cbn in hsz, mu. cbn [subst] in EU, Et.
      pose proof (sub_isty _ _ _ _ _ (isty_sum_c _ _ _ _ s1 (typ_isty _ _ _ _ Ta') iB') (SS_wsub _ _ _ Ss')) as iU's.
      cbn [subst] in iU's.
      destruct (inj_sum _ _ _ _ _ _ _ _ _ _ HnD iU's iSs EU) as (-> & EA' & EB').
      destruct (code_at n IHF A _ _ _ _ ltac:(lia) (isty_code _ _ _ iA) mA Hn Ss) as (NA & PA & nA & ENA & HA).
      assert (Pa : PA (subst s' a')).
      { apply (sub_in n IHF IHC a' _ _ _ _ _ _ _ _ _ ltac:(lia) Ta' (proj2 mu) HnG' Ss' HA (samecls_refl _)).
        eapply tyeqk_trans; [exact (tyeqk_of_tmeq _ _ _ _ EA') | exact (tyeqk_of_tmeq _ _ _ _ ENA)]. }
      pose proof (Sem_of _ _ _ _ _ _ _ _ HA Pa (tyeqk_of_tmeq _ _ _ _ ENA) (samecls_refl _)) as Sa.
      apply (Eval_mono (msz l)); [| cbn [msz]; lia].
      exact (case_inl k kC A B C l r e G D s _ ltac:(lia) s0 iA iB iC Tl Tr ml mts Hn Ss Sa
               (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iSs)).
    + destruct CTu as (A' & B' & -> & -> & s1 & iA' & Tb'). rename u into b'. cbn in hsz, mu. cbn [subst] in EU, Et.
      pose proof (sub_isty _ _ _ _ _ (isty_sum_c _ _ _ _ s1 iA' (typ_isty _ _ _ _ Tb')) (SS_wsub _ _ _ Ss')) as iU's.
      cbn [subst] in iU's.
      destruct (inj_sum _ _ _ _ _ _ _ _ _ _ HnD iU's iSs EU) as (-> & EA' & EB').
      destruct (code_at n IHF B _ _ _ _ ltac:(lia) (isty_code _ _ _ iB) mB Hn Ss) as (NB & PB & nB & ENB & HB).
      assert (Pb : PB (subst s' b')).
      { apply (sub_in n IHF IHC b' _ _ _ _ _ _ _ _ _ ltac:(lia) Tb' (proj2 mu) HnG' Ss' HB (samecls_refl _)).
        eapply tyeqk_trans; [exact (tyeqk_of_tmeq _ _ _ _ EB') | exact (tyeqk_of_tmeq _ _ _ _ ENB)]. }
      pose proof (Sem_of _ _ _ _ _ _ _ _ HB Pb (tyeqk_of_tmeq _ _ _ _ ENB) (samecls_refl _)) as Sb.
      apply (Eval_mono (msz r)); [| cbn [msz]; lia].
      exact (case_inr k kC A B C l r e G D s _ ltac:(lia) s0 iA iB iC Tl Tr mr mts Hn Ss Sb
               (TmC_exact _ _ _ _ _ _ Et (samecls_refl _) iSs)).
Qed.

End Step.

Print Assumptions H_case.
