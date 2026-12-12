(** * The fundamental lemma: statements and general tools (milestone 4b).

    [FundT n]: every MLTT term of size at most [n], typed at phase 0,
    evaluates under every semantic substitution (to a semantic element
    or to a closure). [ConvT n]: closures of size at most [n] are elements
    of every pack at their type. Both are proved by strong induction on
    [n] ([RDNfLFund*.v]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem.

(** ** Syntax *)

Lemma mlttS_subst t : forall s, (forall x, mlttS (s x)) -> mlttS t -> mlttS (subst s t).
Proof.
  assert (U : forall s, (forall x, mlttS (s x)) -> forall x, mlttS (ups s x)).
  { intros s H [|x]; cbn; [exact Logic.I | apply mlttS_ren, H]. }
  assert (U3 : forall s, (forall x, mlttS (s x)) -> forall x, mlttS (ups_n 3 s x)).
  { intros s H. cbn. apply U, U, U, H. }
  induction t; intros s H M; cbn in M |- *; try exact Logic.I; try contradiction;
    repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end;
    repeat split; try assumption; eauto.
Qed.

Lemma ren_ups r s B : ren (upr r) (subst (ups s) B) = subst (ups (fun x => ren r (s x))) B.
Proof.
  rewrite ren_subst. apply subst_ext. intros [|x]; cbn; [reflexivity |].
  unfold wk. rewrite !ren_ren. reflexivity.
Qed.

Lemma inst1_ren_ups r s a b : inst1 (ren (upr r) (subst (ups s) b)) a = subst (scons a (fun x => ren r (s x))) b.
Proof.
  rewrite ren_ups. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|x]; cbn; [reflexivity |].
  unfold wk. rewrite subst_ren. cbn. apply subst_id.
Qed.

Lemma inst1_ups s a b : inst1 (subst (ups s) b) a = subst (scons a s) b.
Proof.
  unfold inst1. rewrite subst_subst. apply subst_ext. intros [|x]; cbn; [reflexivity |].
  unfold wk. rewrite subst_ren. cbn. apply subst_id.
Qed.

Lemma subst_ren_comp r s t : ren r (subst s t) = subst (fun x => ren r (s x)) t.
Proof. apply ren_subst. Qed.

(** ** The statements *)

Definition FundT (n : nat) : Prop :=
  forall t G T k, msz t <= n -> typ G t T k -> mlttS t -> ~ haspred G ->
    forall D s, SS D s G -> Eval (msz t) D (subst s t) (subst s T) k.

Definition ConvT (n : nat) : Prop :=
  forall D t T k, Clo n D t T k -> forall l N k' P, R l D N k' P -> samecls k' k -> tyeqk D T N k' -> P t.

(** ** Closures have canonical types *)

Lemma Clo_canon n D t T k : Clo n D t T k ->
  exists G u U kU s, msz u <= n /\ intro u /\ CT G u U kU /\ samecls kU k /\ notP kU /\ mlttS u /\
    ~ haspred G /\ SS D s G /\ mlttS t /\ TmC D t (subst s u) T k /\ tyeqk D (subst s U) T kU /\
    whnf phc U /\ canonical U /\ chead U <> 1 /\ chead U <> 0.
Proof.
  intros (G & u & U0 & kU0 & s & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11).
  assert (mh : mhead u) by (destruct u; cbn in h2 |- *; tauto).
  destruct (gen2 _ _ _ _ h3 mh) as (U & kU & C & sU & Ts).
  assert (Hc : whnf phc U /\ canonical U /\ chead U <> 1 /\ chead U <> 0).
  { destruct u; cbn in h2; try contradiction; cbn in C;
      repeat match goal with Hx : exists _, _ |- _ => destruct Hx end;
      repeat match goal with Hx : _ /\ _ |- _ => destruct Hx end; subst; cbn; repeat split; discriminate. }
  destruct Hc as (c1 & c2 & c3 & c4).
  pose proof (TS_noU _ _ _ _ h7 c1 c2 c3 (tsubc_TS _ _ _ _ h7 Ts)) as E.
  exists G, u, U, kU, s. do 3 (split; [assumption |]).
  split; [eapply samecls_trans; eassumption |].
  split; [eapply samecls_notP; [apply samecls_sym, sU | exact h5] |].
  do 5 (split; [assumption |]).
  split; [| repeat split; assumption].
  destruct E as [<- | E].
  - apply (tyeqk_samecls _ _ _ kU0); [apply samecls_sym, sU | exact h11].
  - destruct E as [j Ej]. pose proof (sub_tyeq _ _ _ _ _ _ Ej (proj1 (proj2 h8))) as Es.
    eapply tyeqk_trans; [apply (tyeqk_of _ _ _ (kcls kU0 j)); [| exact Es] |].
    + eapply samecls_trans; [exact sU | apply samecls_kcls].
    + apply (tyeqk_samecls _ _ _ kU0); [apply samecls_sym, sU | exact h11].
Qed.

Lemma canon_vs_sort D X k0 kx : ~ haspred D -> tyeqk D X (tsort k0) kx -> whnf phc X -> canonical X ->
  chead X <> 1 -> False.
Proof.
  intros Hn [j E] w c h. apply h. rewrite (noconf0 _ _ _ _ Hn E w c Logic.I Logic.I). reflexivity.
Qed.

Lemma Clo_not_sort n D t k0 k : W D -> Clo n D t (tsort k0) k -> False.
Proof.
  intros w H. destruct (Clo_canon _ _ _ _ _ H) as (G & u & U & kU & s & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & c1 & c2 & c3 & _).
  assert (Hw : whnf phc (subst s U) /\ canonical (subst s U) /\ chead (subst s U) <> 1).
  { destruct U; cbn in c1, c2, c3 |- *; try contradiction; repeat split; auto. }
  destruct Hw as (w1 & w2 & w3). exact (canon_vs_sort _ _ _ _ (proj2 w) E w1 w2 w3).
Qed.

Lemma Clo_cls n D t T k k' : samecls k k' -> Clo n D t T k -> Clo n D t T k'.
Proof.
  intros s (G & u & U & kU & sb & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11).
  exists G, u, U, kU, sb. do 3 (split; [assumption |]). split; [eapply samecls_trans; eassumption |].
  do 5 (split; [assumption |]). split; [exact (TmC_cls _ _ _ _ _ _ s h10) | exact h11].
Qed.

Lemma Eval_cls m D t T k k' : samecls k k' -> Eval m D t T k -> Eval m D t T k'.
Proof. intros s [H | H]; [left; exact (Sem_cls _ _ _ _ _ s H) | right; exact (Clo_cls _ _ _ _ _ _ s H)]. Qed.

Lemma Eval_conv m D t T T' k : Eval m D t T k -> tyeqk D T T' k -> isty D T' k -> Eval m D t T' k.
Proof.
  intros [H | H] E i; [left; exact (Sem_conv _ _ _ _ _ H E) | right; exact (Clo_conv _ _ _ _ _ _ H E i)].
Qed.

(** ** Elements of packs from evaluation *)

Lemma Eval_in m l D t T k N k' P : ConvT m -> Eval m D t T k -> R l D N k' P -> samecls k' k -> tyeqk D T N k' -> P t.
Proof.
  intros C [H | H] HR s E.
  - exact (Sem_in _ _ _ _ _ _ _ _ HR H s E).
  - exact (C _ _ _ _ H _ _ _ _ HR s E).
Qed.

(** ** Transport along the subtyping of generation *)

Lemma R_sort_N l D N k P i : R l D N k P -> tyeqk D N (tsort (kT i)) k -> N = tsort (kT i) /\ notP k.
Proof.
  intros H E. pose proof (proj2 (LR_W _ _ _ _ _ _ H)) as Hn.
  assert (nk : notP k).
  { destruct E as [j Ej]. pose proof (isty_sort_kle _ _ _ Hn (tyeq_isty_r _ _ _ _ Ej)) as L.
    apply (samecls_notP (kcls k j)); [apply samecls_sym, samecls_kcls |].
    eapply kle_notP'; [exact L | apply notP_usort]. }
  pose proof (R_head _ _ _ _ _ _ _ H nk (HNsort D (kT i) k nk) nk (tyeqk_sym _ _ _ _ E)) as Hh.
  destruct (HN_sort_inv _ _ _ (kT i) (LR_HN _ _ _ _ _ _ H) nk Hh) as [k2 ->].
  destruct (tyeqk_tyeq _ _ _ _ E) as [kx Ex]. rewrite (inj0_sort _ Hn _ _ _ Ex). auto.
Qed.

Lemma Sem_cum D t i j k : W D -> i <= j -> Sem D t (tsort (kT i)) k -> Sem D t (tsort (kT j)) k.
Proof.
  intros w L (l & N & k' & P & s & H & E & h).
  destruct (R_sort_N _ _ _ _ _ _ H (tyeqk_sym _ _ _ _ E)) as [-> nk'].
  destruct (R_sort_inv _ _ _ _ _ H nk') as (rk & kl & pe).
  pose proof (proj2 w) as Hn.
  set (l2 := S (rank (kT j))).
  exists l2, (tsort (kT j)), (usort (kT j)), (PU (Rb l2) D (kT j) (usort (kT j))).
  split; [eapply samecls_trans; [apply samecls_notP2; [apply notP_usort | exact nk'] | exact s] |].
  split; [eapply LRU; [exact w | unfold l2; lia | apply kle_refl0 | intros; reflexivity] |].
  split; [apply tyeqk_refl, isty_sort, (proj1 w) |].
  apply (PU_cum _ _ i j k'); [exact L | apply samecls_notP2; [exact nk' | apply notP_usort] | exact Hn
                            | apply isty_sort, (proj1 w) |].
  apply pe in h. revert h. apply PU_rec_iff. intros m Hm D' N' k0 P'.
  rewrite (Rb_spec l m ltac:(cbn in rk, Hm; lia)), (Rb_spec l2 m ltac:(unfold l2; cbn in Hm |- *; lia)). reflexivity.
Qed.

Lemma Clo_not_sort' n D t U k k0 : W D -> Clo n D t U k -> equC D k U (tsort k0) -> False.
Proof.
  intros w H E. destruct (Clo_canon _ _ _ _ _ H)
    as (G & u & U' & kU & s & _ & _ & _ & sk & _ & _ & _ & _ & _ & _ & E' & c1 & c2 & c3 & _).
  assert (Hw : whnf phc (subst s U') /\ canonical (subst s U') /\ chead (subst s U') <> 1).
  { destruct U'; cbn in c1, c2, c3 |- *; try contradiction; repeat split; auto. }
  destruct Hw as (w1 & w2 & w3).
  assert (E2 : tyeqk D (subst s U') (tsort k0) kU).
  { destruct E as [<- | E]; [exact E' |]. eapply tyeqk_trans; [exact E' |].
    apply (tyeqk_samecls _ _ _ k); [apply samecls_sym, sk | exact E]. }
  exact (canon_vs_sort _ _ _ _ (proj2 w) E2 w1 w2 w3).
Qed.

Lemma Eval_tsubc m D t U T kU k : W D -> Eval m D t U kU -> samecls kU k -> tsubc D k U T -> isty D T k ->
  Eval m D t T k.
Proof.
  intros w H s Ts iT. pose proof (proj2 w) as Hn.
  apply (Eval_cls _ _ _ _ _ _ s) in H.
  destruct (tsubc_TS _ _ _ _ Hn Ts) as [[<- | E] | (i & j & L & E1 & E2)].
  - exact H.
  - exact (Eval_conv _ _ _ _ _ _ H E iT).
  - destruct H as [H | H]; [| exfalso; exact (Clo_not_sort' _ _ _ _ _ _ w H E1)].
    left. assert (H1 : Sem D t (tsort (kT i)) k) by (destruct E1 as [<- | E1]; [exact H | exact (Sem_conv _ _ _ _ _ H E1)]).
    pose proof (Sem_cum _ _ i j _ w ltac:(lia) H1) as H2.
    destruct E2 as [<- | E2]; [exact H2 | exact (Sem_conv _ _ _ _ _ H2 E2)].
Qed.

Print Assumptions Eval_tsubc.
