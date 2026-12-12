(** * Normalisation at phase 0, proofs exempt (milestone 5).

    [NormalisationLx True] from the fundamental lemma ([Fund_all], strong
    induction on the size of terms) and reification at the identity
    semantic substitution, built by induction on the normal context. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1 RDNfLFund2
  RDNfLFund3 RDNfLFund4 RDNfLFund5 RDNfLFunc3 RDNfLFundJ.

(** ** Formers whose elements are proofs *)

Lemma H_star n : HeadOK n tstar.
Proof. intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & _). destruct nk. Qed.

Lemma H_cbox n a : HeadOK n (tcbox a).
Proof. intros G U kU D s L C m Hn Ss nk. destruct C as (k & A & -> & -> & _). destruct nk. Qed.

Lemma H_letbox n k kC A B a b : HeadOK n (tletbox k kC A B a b).
Proof. intros G U kU D s L C m Hn Ss nk. destruct C as (-> & -> & _). cbn in m. destruct m as [-> _]. destruct nk. Qed.

(** ** The induction step *)

Section Fund.

Variable n : nat.
Hypothesis IHF : forall m, m < n -> FundT m.
Hypothesis IHC : forall m, m < n -> ConvT m.

(** [J] ([RDNfLFundJ.H_J]). *)
Hypothesis H_J : forall kA kB A B d a b e, HeadOK n (tJ kA kB A B d a b e).

Lemma via_head t G T k D s : HeadOK n t -> mhead t -> msz t <= n -> typ G t T k -> mlttS t -> ~ haspred G ->
  SS D s G -> notP k -> Eval (msz t) D (subst s t) (subst s T) k.
Proof.
  intros HO mh L Ht mt Hn Ss nk. destruct (gen2 _ _ _ _ Ht mh) as (U & kU & C & sk & Ts).
  assert (nkU : notP kU) by (eapply samecls_notP; [apply samecls_sym, sk | exact nk]).
  pose proof (HO G U kU D s L C mt Hn Ss nkU) as E.
  apply (Eval_tsubc _ _ _ (subst s U) _ kU); [exact (SS_W _ _ _ Ss) | exact E | exact sk
                                             | exact (tsubc_subst _ _ _ _ _ _ Ts (SS_wsub _ _ _ Ss)) |].
  exact (typ_isty _ _ _ _ (sub_typ _ _ _ _ _ _ Ht (SS_wsub _ _ _ Ss))).
Qed.

Lemma via_clo t G T k D s : intro t -> typ G t T k -> mlttS t -> ~ haspred G ->
  SS D s G -> notP k -> Eval (msz t) D (subst s t) (subst s T) k.
Proof.
  intros it Ht mt Hn Ss nk. right. pose proof (sub_typ _ _ _ _ _ _ Ht (SS_wsub _ _ _ Ss)) as Ts.
  exists G, t, T, k, s. split; [lia |]. do 7 (split; [assumption || apply samecls_refl |]).
  split; [exact (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mt) |].
  split; [apply TmC_refl, TypC_of, Ts | apply tyeqk_refl, (typ_isty _ _ _ _ Ts)].
Qed.

Ltac hok X := first [apply (X n IHF IHC) | apply (X n IHF) | apply (X n) | apply X].

Lemma Fund_step : FundT n.
Proof.
  intros t G T k L Ht mt Hn D s Ss.
  destruct k as [i|].
  2: { left. apply Sem_prop; [exact (SS_W _ _ _ Ss) | exact (sub_typ _ _ _ _ _ _ Ht (SS_wsub _ _ _ Ss))
                             | exact (mlttS_subst _ _ (SS_mltt _ _ _ Ss) mt)]. }
  assert (nk : notP (kT i)) by exact Logic.I.
  destruct (mltt_mhead t mt) as [[x ->] | mh].
  - destruct (gen_var2 _ _ _ _ Ht x eq_refl) as (U & kU & Lk & sk & Ts).
    destruct Ss as (w & ws & ms & hs). cbn [subst].
    apply (Eval_tsubc _ _ _ (subst s U) _ kU); [exact w | left; exact (hs _ _ _ Lk) | exact sk
                                               | exact (tsubc_subst _ _ _ _ _ _ Ts ws) |].
    exact (typ_isty _ _ _ _ (sub_typ _ _ _ _ _ _ Ht ws)).
  - destruct t; cbn in mh; try contradiction.
    all: try (eapply via_clo; [exact Logic.I | eassumption ..]).
    all: try (eapply via_head; [ | exact Logic.I | eassumption ..]).
    all: try first [ hok H_sort | hok H_pi | hok H_app | hok H_unit | hok H_star | hok H_empty | hok H_exfalso
                   | hok H_id | apply H_J | hok H_unitT | hok H_starT | hok H_sig | hok H_fst | hok H_snd
                   | hok H_sum | hok H_case | hok H_closed | hok H_cbox | hok H_letbox ].
Qed.


End Fund.

Section Main.

(** The only remaining gap: [J] on a normal neutral ([RDNfLFundJ.J_ne_stmt]). *)
Hypothesis Jne : J_ne_stmt.

Theorem Fund_all : forall n, FundT n /\ ConvT n.
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  assert (IHF : forall m, m < n -> FundT m) by (intros m L; exact (proj1 (IH m L))).
  assert (IHC : forall m, m < n -> ConvT m) by (intros m L; exact (proj2 (IH m L))).
  split; [exact (Fund_step n IHF IHC (H_J n IHF IHC Jne)) | exact (Conv_step n IHF IHC)].
Qed.

Lemma SS_ext_eq D s s' G : SS D s G -> (forall x, s x = s' x) -> SS D s' G.
Proof.
  intros (w & (h1 & h2 & h3 & h4) & m & h) E.
  split; [exact w | split; [split; [exact h1 | split; [| split; [exact h3 |]]] | split]].
  - intros x A k L. rewrite <- E, <- (subst_ext A s s' E). apply h2, L.
  - intros x A k L. rewrite <- E, <- (subst_ext A s s' E). apply h4, L.
  - intros x. rewrite <- E. apply m.
  - intros x A k L. rewrite <- E, <- (subst_ext A s s' E). apply h, L.
Qed.

Lemma code_id G A k : SS G tvar G -> ~ haspred G -> mlttS A -> typ G A (tsort k) (usort k) ->
  exists N P, NT G N k /\ tmeq G A N (tsort k) (usort k) /\ R (rank k) G N k P.
Proof.
  intros Ss Hn m T.
  assert (IHF : forall m', m' < S (msz A) -> FundT m') by (intros m' _; exact (proj1 (Fund_all m'))).
  destruct (code_at (S (msz A)) IHF A _ _ _ _ ltac:(lia) T m Hn Ss) as (N & P & nt & E & HR).
  rewrite subst_id in E. eauto.
Qed.

Lemma SS_identity G : nctxLx True G -> ~ haspred G -> SS G tvar G.
Proof.
  induction 1 as [| G A k nG IH mA nA]; intros Hn.
  - split; [split; [exact wf_nil | intros H; inversion H] |].
    split; [exact (wsub_id _ wf_nil) | split; [intros; exact Logic.I | intros x A k L; inversion L]].
  - assert (HnG : ~ haspred G) by (intros H; apply Hn, hp_var, H).
    specialize (IH HnG).
    destruct (code_id _ _ _ IH HnG mA (nfLx_typ _ _ _ _ _ nA)) as (N & P & nt & E & HR).
    pose proof (decode _ _ _ (nfLx_typ _ _ _ _ _ nA)) as iA.
    pose proof (Wr_wk1 _ _ _ (SS_W _ _ _ IH) iA) as w1.
    destruct (R_wk _ _ _ _ _ HR _ _ w1) as (Q & HQ & _).
    assert (E' : tyeqk (evar A k :: G) (wk A) (ren S N) k).
    { exact (tyeqk_ren _ _ _ _ _ _ (tyeqk_of_tmeq _ _ _ _ E) (proj1 w1)). }
    assert (q0 : Q (tvar 0)).
    { exact (var0_in _ _ _ _ _ _ _ HQ (samecls_refl _) (NT_HN _ _ _ (conj nA mA)) mA E'). }
    assert (S1 : SS (evar A k :: G) (scons (tvar 0) (fun x => ren S (tvar x))) (evar A k :: G)).
    { apply (SS_ext' _ _ _ _ _ _ _ _ IH w1 iA). apply (Sem_of _ _ _ _ _ _ _ _ HQ q0); [| apply samecls_refl].
      rewrite <- ren_subst, subst_id. exact E'. }
    apply (SS_ext_eq _ _ _ _ S1). intros [|x]; reflexivity.
Qed.

Theorem NormalisationLx_True_Jne : NormalisationLx True.
Proof.
  intros G t A k nG Hn mt mA nA Ht.
  pose proof (SS_identity _ nG Hn) as Ss.
  destruct (code_id _ _ _ Ss Hn mA (nfLx_typ _ _ _ _ _ nA)) as (N & P & nt & E & HR).
  pose proof (proj1 (Fund_all (msz t)) t G A k (le_n _) Ht mt Hn G tvar Ss) as Ev.
  rewrite !subst_id in Ev.
  pose proof (Eval_in _ _ _ _ _ _ _ _ _ (proj2 (Fund_all (msz t))) Ev HR (samecls_refl _) (tyeqk_of_tmeq _ _ _ _ E)) as Pt.
  pose proof (decode _ _ _ (nfLx_typ _ _ _ _ _ nA)) as iA.
  destruct (proj1 (RR _ _ _ _ _ HR) t A Pt (NT_HN _ _ _ (conj nA mA)) iA mA
              (tyeqk_sym _ _ _ _ (tyeqk_of_tmeq _ _ _ _ E))) as (v & nv & mv & Ev').
  exists v. split; [exact nv | split; [exact mv | exact (TmC_exact _ _ _ _ _ _ Ev' (samecls_refl _) iA)]].
Qed.

End Main.

Print Assumptions NormalisationLx_True_Jne.
Check NormalisationLx_True_Jne.
