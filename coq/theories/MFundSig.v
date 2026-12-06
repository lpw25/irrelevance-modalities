(** * Fundamental lemma, layer e: [Σ] introduction and elimination. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf MLReProps MLReWk
  MLReRefl MLReConv MLReReflect MLReAnti MLReLevel MLReCumul MValid MFund0 MFund1 MFund2 MFund3 MFund4 MFund5
  MFund6 MFund7 MFund8.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.
Ltac vstart2 := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** The [Σ] pack, explicitly (families as for [Π]). *)

Definition sigPack2 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tsig kA kB F Gc) (ksig kA kB) (piPF2 D F kA (rank (ksig kA kB)))
                     (piPG2 D F Gc kA kB (rank (ksig kA kB))) B (tsig kA kB))
         (sigTm D (tsig kA kB F Gc) (ksig kA kB) (piPF2 D F kA (rank (ksig kA kB)))
                (piPG2 D F Gc kA kB (rank (ksig kA kB))) Gc kB kA F)
         (sigTmEq D (tsig kA kB F Gc) (ksig kA kB) (piPF2 D F kA (rank (ksig kA kB)))
                  (piPG2 D F Gc kA kB (rank (ksig kA kB))) Gc kB kA F).

Lemma sig_LR_pack2 D kA kB F Gc F' Gc' : wf D -> haspred D Pe -> notP (ksig kA kB) ->
  isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB) -> isty D (tsig kA kB F' Gc') (ksig kA kB) ->
  tyeq D (tsig kA kB F Gc) (tsig kA kB F' Gc') (ksig kA kB) ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r F) kA P /\ pEq P (ren r F')) ->
  (forall E r (w : wren E r D) a b P, LRl2 (rank kA) E (ren r F) kA P -> pTmEq P a b ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc) b)) ->
  (forall E r (w : wren E r D) a P, LRl2 (rank kA) E (ren r F) kA P -> pTm P a ->
    exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q /\ pEq Q (inst1 (ren (upr r) Gc') a)) ->
  LRl2 (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) (sigPack2 D kA kB F Gc) /\
  pEq (sigPack2 D kA kB F Gc) (tsig kA kB F' Gc').
Proof.
  intros Hw Hp Hk HiF HiG Hi Hi' Heq HF HG HG'2.
  destruct (rank_sig2 kA kB (ksig kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  set (l := rank (ksig kA kB)) in *.
  pose (PF := piPF2 D F kA l).
  pose (PG := piPG2 D F Gc kA kB l).
  assert (XF : forall E r (w : wren E r D), LRl2 l E (ren r F) kA (PF E r w) /\
     forall P, LRl2 (rank kA) E (ren r F) kA P -> PackEq P (PF E r w)).
  { intros E r w. destruct (HF E r w) as [P0 (X0 & _)].
    destruct (to_canonl2 l _ _ _ _ _ HrA X0) as [Y0 E0]. split; [exact Y0|].
    intros P X. eapply PackEq_trans2; [exact (LRl_irrel2 _ _ _ _ _ _ X X0) | exact E0]. }
  assert (XG : forall E r a Q, LRl2 (rank kB) E (inst1 (ren (upr r) Gc) a) kB Q ->
     LRl2 l E (inst1 (ren (upr r) Gc) a) kB (canonl2 l E (inst1 (ren (upr r) Gc) a) kB) /\
     PackEq Q (canonl2 l E (inst1 (ren (upr r) Gc) a) kB)).
  { intros E r a Q Y. exact (to_canonl2 l _ _ _ _ _ HrB Y). }
  unfold sigPack2. fold l. fold PF. fold PG.
  split.
  - apply (LRl_sig2 l D (tsig kA kB F Gc) (ksig kA kB) kA kB F Gc PF PG); try assumption.
    + apply redTy_refl2; assumption.
    + apply kle_refl2.
    + intros E r w. exact (proj1 (XF E r w)).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG E r w a a P0 X0 (LRl_tmrefl2 _ _ _ _ _ _ X0 h0)) as [Q (Y & _)].
      exact (proj1 (XG E r a Q Y)).
    + intros E r w a b ha hb hab. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tmeq22 _ _ _ _ (proj2 (XF E r w) P0 X0) hab) as hab0.
      destruct (HG E r w a b P0 X0 hab0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
  - cbn. unfold binderEq. split; [exact Heq|]. exists F', Gc'. splits2.
    + apply redTy_refl2; exact Hi'.
    + intros E r w. destruct (HF E r w) as [P0 (X0 & E0)]. exact (PE_eq12 _ _ _ (proj2 (XF E r w) P0 X0) E0).
    + intros E r w a h. destruct (HF E r w) as [P0 (X0 & _)].
      pose proof (PE_tm22 _ _ _ (proj2 (XF E r w) P0 X0) h) as h0.
      destruct (HG'2 E r w a P0 X0 h0) as [Q (Y & EQ)].
      exact (PE_eq12 _ _ _ (proj2 (XG E r a Q Y)) EQ).
Qed.

Lemma sig_pack_at2 G A kA B kB D s : notP (ksig kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  LRl2 (rank (ksig kA kB)) D (tsig kA kB (subst s A) (subst (ups s) B)) (ksig kA kB)
      (sigPack2 D kA kB (subst s A) (subst (ups s) B)).
Proof.
  intros Hk VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB))) as HiB.
  pose proof (decode _ _ _ (ty_sigform _ _ _ _ _ (isty_code_e _ _ _ Hp HiA) (isty_code_e _ _ _ Hp1 HiB))) as Hi.
  refine (proj1 (sig_LR_pack2 D kA kB _ _ _ _ Hw Hp Hk HiA HiB Hi Hi (tyeq_refl _ _ _ Hi) _ _ _)).
  - intros E r w. exact (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w).
  - intros E r w a b P X H.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a b P X H) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
  - intros E r w a P X h.
    destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
                E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h)) as [Q [_ (Y & _ & EQ)]]. exists Q. split; assumption.
Qed.

Lemma sig_comps2 G A kA B kB D s : notP (ksig kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  (forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r (subst s A)) kA P /\
     PackEq P (piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w)) /\
  (forall E r (w : wren E r D) a (h : pTm (piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w) a),
     exists R, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) a) kB R /\
     PackEq R (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (ksig kA kB)) E r w a h)).
Proof.
  intros Hk VA VB Hw Hp V. destruct (rank_sig2 kA kB (ksig kA kB) Hk (kle_refl2 _)) as [HrA HrB].
  assert (HF : forall E r (w : wren E r D), exists P, LRl2 (rank kA) E (ren r (subst s A)) kA P /\
     PackEq P (piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w)).
  { intros E r w. destruct (VTy_ren2 _ _ _ _ _ _ E r VA Hw Hp V w) as [P (X & _)].
    exists P. split; [exact X | exact (proj2 (to_canonl2 _ _ _ _ _ _ HrA X))]. }
  split; [exact HF|]. intros E r w a h. destruct (HF E r w) as [P (X & EP)].
  pose proof (PE_tm22 _ _ _ EP h) as h0.
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
              E r w a a P X (LRl_tmrefl2 _ _ _ _ _ _ X h0)) as [Q [_ (Y & _ & _)]].
  exists Q. split; [exact Y | exact (proj2 (to_canonl2 _ _ _ _ _ _ HrB Y))].
Qed.

Lemma sig_tycong2 G A A' B B' kA kB : VTyEq2 G A A' kA -> VTyEq2 (evar A kA :: G) B B' kB ->
  VTyEq2 G (tsig kA kB A B) (tsig kA kB A' B') (ksig kA kB).
Proof. intros VA VB. apply f_tyeq_decode2, f_cong_sig2; apply VTyEq_code2; assumption. Qed.

Lemma sig_VTy2 G A kA B kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTy2 G (tsig kA kB A B) (ksig kA kB).
Proof. intros VA VB. exact (VTyEq_VTy2 _ _ _ _ (sig_tycong2 _ _ _ _ _ _ _ (f_tyeq_refl2 _ _ _ VA) (f_tyeq_refl2 _ _ _ VB))). Qed.


Lemma sig_rel_l2 kA kB : rel kA -> rel (ksig kA kB).
Proof. destruct kA, kB; cbn; auto. Qed.

Lemma sig_rel_r2 kA kB : rel kB -> rel (ksig kA kB).
Proof. destruct kA, kB; cbn; auto. Qed.

(** ** Projections of pairs at a world *)

Lemma sig_fst_red2 E F Cod kA kB ra rb : isty E F kA -> isty (evar F kA :: E) Cod kB -> typ E ra F kA ->
  typ E rb (inst1 Cod ra) kB -> redTm E (tfst kA kB (tpair kA kB ra rb)) ra F kA.
Proof.
  intros HF HC Ha Hb. unfold redTm. splits2.
  - eapply reds_step; [apply r_fstbeta | apply reds_refl].
  - exact (ty_fst _ _ _ _ _ _ (ty_pair _ _ _ _ _ _ _ HF HC Ha Hb) HF HC).
  - exact Ha.
  - exact (sig_beta1 _ _ _ _ _ _ _ HF HC Ha Hb).
Qed.

Lemma sig_snd_red2 E F Cod kA kB ra rb T : isty E F kA -> isty (evar F kA :: E) Cod kB -> typ E ra F kA ->
  typ E rb (inst1 Cod ra) kB -> tyeq E (inst1 Cod ra) T kB ->
  tyeq E (inst1 Cod (tfst kA kB (tpair kA kB ra rb))) T kB ->
  redTm E (tsnd kA kB (tpair kA kB ra rb)) rb T kB.
Proof.
  intros HF HC Ha Hb H1 H2. unfold redTm. splits2.
  - eapply reds_step; [apply r_sndbeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ (ty_pair _ _ _ _ _ _ _ HF HC Ha Hb) HF HC) H2).
  - exact (ty_conv _ _ _ _ _ Hb H1).
  - exact (eq_conv _ _ _ _ _ _ (sig_beta2 _ _ _ _ _ _ _ HF HC Ha Hb) H1).
Qed.

Section World.
  Variables (E : ctx) (F Cod : tm) (kA kB : kind) (PF : Pack) (PG : forall c, pTm PF c -> Pack).
  Hypotheses (HF : isty E F kA) (HC : isty (evar F kA :: E) Cod kB).
  Hypothesis XF : exists P, LRl2 (rank kA) E F kA P /\ PackEq P PF.
  Hypothesis XG : forall c hc, exists R, LRl2 (rank kB) E (inst1 Cod c) kB R /\ PackEq R (PG c hc).
  Hypothesis Fam : forall c d hc, pTmEq PF c d -> pEq (PG c hc) (inst1 Cod d).

  Lemma sig_one2 ra rb : typ E ra F kA -> typ E rb (inst1 Cod ra) kB ->
    pTm PF ra -> (exists Q, LRl2 (rank kB) E (inst1 Cod ra) kB Q /\ pTm Q rb) ->
    pTmEq PF (tfst kA kB (tpair kA kB ra rb)) ra /\
    forall h : pTm PF (tfst kA kB (tpair kA kB ra rb)), pTmEq (PG _ h) (tsnd kA kB (tpair kA kB ra rb)) rb.
  Proof.
    intros Ha Hb ha [Q (XQ & hb)]. destruct XF as [P (XP & EP)].
    pose proof (sig_fst_red2 _ _ _ _ _ _ _ HF HC Ha Hb) as red12.
    destruct (LRl_antired2 _ _ _ _ _ XP _ _ red12 (PE_tm22 _ _ _ EP ha)) as [_ H1].
    pose proof (PE_tmeq12 _ _ _ _ EP H1) as H1'.
    split; [exact H1'|]. intros h.
    destruct (XG _ h) as [R (XR & ER)].
    pose proof (PE_eq22 _ _ _ ER (Fam _ _ h H1')) as ERa.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XR XQ ERa) as RQ.
    pose proof (LRl_escEq2 _ _ _ _ _ _ XR ERa) as T1.
    assert (red2 : redTm E (tsnd kA kB (tpair kA kB ra rb)) rb (inst1 Cod (tfst kA kB (tpair kA kB ra rb))) kB).
    { apply (sig_snd_red2 E F Cod kA kB ra rb); try assumption; [apply tyeq_sym; exact T1 |].
      apply tyeq_refl. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XR))). }
    destruct (LRl_antired2 _ _ _ _ _ XR _ _ red2 (PE_tm22 _ _ _ RQ hb)) as [_ H2].
    exact (PE_tmeq12 _ _ _ _ ER H2).
  Qed.

  Lemma sig_two2 ra1 rb1 ra2 rb2 : typ E ra1 F kA -> typ E rb1 (inst1 Cod ra1) kB ->
    typ E ra2 F kA -> typ E rb2 (inst1 Cod ra2) kB ->
    pTmEq PF ra1 ra2 -> (exists Q, LRl2 (rank kB) E (inst1 Cod ra1) kB Q /\ pTmEq Q rb1 rb2) ->
    pTmEq PF (tfst kA kB (tpair kA kB ra1 rb1)) (tfst kA kB (tpair kA kB ra2 rb2)) /\
    forall h : pTm PF (tfst kA kB (tpair kA kB ra1 rb1)),
      pTmEq (PG _ h) (tsnd kA kB (tpair kA kB ra1 rb1)) (tsnd kA kB (tpair kA kB ra2 rb2)).
  Proof.
    intros Ha1 Hb1 Ha2 Hb2 H12 [Q (XQ & HQ)]. pose proof XF as XF'. destruct XF' as [P (XP & EP)].
    pose proof (PE_tmeq22 _ _ _ _ EP H12) as H12P.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP H12P) as [ha1P ha2P].
    pose proof (PE_tm12 _ _ _ EP ha1P) as ha1. pose proof (PE_tm12 _ _ _ EP ha2P) as ha2.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XQ HQ) as [hb1 hb2].
    destruct (XG _ ha1) as [R1 (XR1 & ER1)]. destruct (XG _ ha2) as [R2 (XR2 & ER2)].
    pose proof (PE_eq22 _ _ _ ER1 (Fam _ _ ha1 H12)) as E12.
    pose proof (LRl_irrel2 _ _ _ _ _ _ XQ XR1) as QR1.
    pose proof (PE_eq22 _ _ _ QR1 E12) as EQ2.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XQ XR2 EQ2) as QR2.
    destruct (sig_one2 _ _ Ha1 Hb1 ha1 (ex_intro _ Q (conj XQ hb1))) as [O1 S1].
    destruct (sig_one2 _ _ Ha2 Hb2 ha2 (ex_intro _ R2 (conj XR2 (PE_tm12 _ _ _ QR2 hb2)))) as [O2 S2].
    assert (F12 : pTmEq PF (tfst kA kB (tpair kA kB ra1 rb1)) (tfst kA kB (tpair kA kB ra2 rb2))).
    { apply (PE_tmeq12 _ _ _ _ EP).
      eapply LRl_tmtrans2; [exact XP | exact (PE_tmeq22 _ _ _ _ EP O1) |].
      eapply LRl_tmtrans2; [exact XP | exact H12P | exact (LRl_tmsym2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP O2))]. }
    split; [exact F12|]. intros h.
    destruct (XG _ h) as [Rh (XRh & ERh)].
    pose proof (S1 h) as T1.
    pose proof (PE_eq22 _ _ _ ERh (Fam _ _ h O1)) as Eh1.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XRh XQ Eh1) as RhQ.
    pose proof (PE_tm12 _ _ _ EP (proj2 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP F12)))) as h2.
    pose proof (S2 h2) as T2.
    destruct (XG _ h2) as [Rh2 (XRh2 & ERh2)].
    pose proof (PE_eq22 _ _ _ ERh (Fam _ _ h F12)) as Eh2.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XRh XRh2 Eh2) as RhRh2.
    apply (PE_tmeq12 _ _ _ _ ERh).
    eapply LRl_tmtrans2; [exact XRh | exact (PE_tmeq22 _ _ _ _ ERh T1) |].
    eapply LRl_tmtrans2; [exact XRh | exact (PE_tmeq22 _ _ _ _ RhQ HQ) |].
    apply (LRl_tmsym2 _ _ _ _ _ _ _ XRh). apply (PE_tmeq22 _ _ _ _ RhRh2). exact (PE_tmeq22 _ _ _ _ ERh2 T2).
  Qed.

  (** Components related on the left are related to themselves on either side. *)
  Lemma sig_comp_lr2 ra1 rb1 ra2 rb2 :
    pTmEq PF ra1 ra2 -> (exists Q, LRl2 (rank kB) E (inst1 Cod ra1) kB Q /\ pTmEq Q rb1 rb2) ->
    (pTmEq PF ra1 ra1 /\ exists Q, LRl2 (rank kB) E (inst1 Cod ra1) kB Q /\ pTmEq Q rb1 rb1) /\
    (pTmEq PF ra2 ra2 /\ exists Q, LRl2 (rank kB) E (inst1 Cod ra2) kB Q /\ pTmEq Q rb2 rb2).
  Proof.
    intros H12 [Q (XQ & HQ)]. pose proof XF as XF'. destruct XF' as [P (XP & EP)].
    pose proof (PE_tmeq22 _ _ _ _ EP H12) as H12P.
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP H12P) as [ha1P ha2P].
    destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XQ HQ) as [hb1 hb2].
    pose proof (PE_tm12 _ _ _ EP ha1P) as ha1. pose proof (PE_tm12 _ _ _ EP ha2P) as ha2.
    destruct (XG _ ha1) as [R1 (XR1 & ER1)]. destruct (XG _ ha2) as [R2 (XR2 & ER2)].
    pose proof (PE_eq22 _ _ _ ER1 (Fam _ _ ha1 H12)) as E12.
    pose proof (LRl_irrel2 _ _ _ _ _ _ XQ XR1) as QR1.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XQ XR2 (PE_eq22 _ _ _ QR1 E12)) as QR2.
    split; split.
    - apply (PE_tmeq12 _ _ _ _ EP). exact (LRl_tmrefl2 _ _ _ _ _ _ XP ha1P).
    - exists Q. split; [exact XQ | exact (LRl_tmrefl2 _ _ _ _ _ _ XQ hb1)].
    - apply (PE_tmeq12 _ _ _ _ EP). exact (LRl_tmrefl2 _ _ _ _ _ _ XP ha2P).
    - exists R2. split; [exact XR2 | exact (LRl_tmrefl2 _ _ _ _ _ _ XR2 (PE_tm12 _ _ _ QR2 hb2))].
  Qed.

  (** η at a world: an element is related to the pair of its projections. *)
  Lemma sig_eta_world2 x : typ E (tfst kA kB x) F kA -> typ E (tsnd kA kB x) (inst1 Cod (tfst kA kB x)) kB ->
    forall h0 : pTm PF (tfst kA kB x), pTm (PG _ h0) (tsnd kA kB x) ->
    pTmEq PF (tfst kA kB (tpair kA kB (tfst kA kB x) (tsnd kA kB x))) (tfst kA kB x) /\
    forall h : pTm PF (tfst kA kB (tpair kA kB (tfst kA kB x) (tsnd kA kB x))),
      pTmEq (PG _ h) (tsnd kA kB (tpair kA kB (tfst kA kB x) (tsnd kA kB x))) (tsnd kA kB x).
  Proof.
    intros Ha Hb h0 hb. destruct (XG _ h0) as [R (XR & ER)].
    apply sig_one2; try assumption. exists R. split; [exact XR | exact (PE_tm22 _ _ _ ER hb)].
  Qed.
End World.

(** ** The world data of the [Σ] pack at a substitution *)

Lemma sig_fam2 G A kA B kB D s : notP (ksig kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  forall E r (w : wren E r D) c d (hc : pTm (piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w) c),
    pTmEq (piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w) c d ->
    pEq (piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (ksig kA kB)) E r w c hc)
        (inst1 (ren (upr r) (subst (ups s) B)) d).
Proof.
  intros Hk VA VB Hw Hp V E r w c d hc H.
  destruct (sig_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as [HPF HPG].
  destruct (HPF E r w) as [P (X & EP)].
  destruct (V_fam2 _ _ _ _ _ _ _ _ _ _ VA (f_tyeq_refl2 _ _ _ VB) Hw Hp V (HAF_refl2 _ _ _ _ _ _ VA Hw Hp V)
              E r w c d P X (PE_tmeq22 _ _ _ _ EP H)) as [Q [_ (Y & _ & EQ)]].
  destruct (HPG E r w c hc) as [R (XR & ER)].
  apply (PE_eq12 _ _ _ ER). exact (PE_eq12 _ _ _ (LRl_irrel2 _ _ _ _ _ _ Y XR) EQ).
Qed.

Lemma sig_istys2 G A kA B kB D s : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) kB.
Proof.
  intros VA VB Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok2 D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up2 _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)].
  split; [exact HiA | exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ XB)))].
Qed.

Lemma sig_world_isty2 D F Gc kA kB E r (w : wren E r D) : isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty E (ren r F) kA /\ isty (evar (ren r F) kA :: E) (ren (upr r) Gc) kB.
Proof.
  intros HF HG. pose proof (ren_isty _ _ _ _ _ HF w) as HF'2. split; [exact HF'2|].
  exact (ren_isty _ _ _ _ _ HG (wren_up_isty _ _ _ _ _ HF'2 w)).
Qed.

Lemma sig_ren_inst12 r t a : ren r (inst1 t a) = inst1 (ren (upr r) t) (ren r a).
Proof. apply ren_inst1. Qed.

(** ** Pairs in the [Σ] pack *)

Lemma sig_pair_rel2 G A kA B kB D s x1 y1 x2 y2 : notP (ksig kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  typ D x1 (subst s A) kA -> typ D y1 (inst1 (subst (ups s) B) x1) kB ->
  typ D x2 (subst s A) kA -> typ D y2 (inst1 (subst (ups s) B) x2) kB ->
  tmeq D (tpair kA kB x1 y1) (tpair kA kB x2 y2) (tsig kA kB (subst s A) (subst (ups s) B)) (ksig kA kB) ->
  (forall E r (w : wren E r D),
     (exists P, LRl2 (rank kA) E (ren r (subst s A)) kA P /\ pTmEq P (ren r x1) (ren r x2)) /\
     exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r x1)) kB Q /\
       pTmEq Q (ren r y1) (ren r y2)) ->
  pTmEq (sigPack2 D kA kB (subst s A) (subst (ups s) B)) (tpair kA kB x1 y1) (tpair kA kB x2 y2).
Proof.
  intros Hk VA VB Hw Hp V Tx1 Ty1 Tx2 Ty2 T12 HC.
  destruct (sig_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as [HPF HPG].
  pose proof (sig_fam2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as Fam.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp V) as [HiA HiB].
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB Tx1 Ty1) as TX1.
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB Tx2 Ty2) as TX2.
  set (PF := piPF2 D (subst s A) kA (rank (ksig kA kB))).
  set (PG := piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (ksig kA kB))).
  (* the relation at every world, for all three combinations *)
  assert (W : forall E r (w : wren E r D),
    (forall xa ya xb yb, typ D xa (subst s A) kA -> typ D ya (inst1 (subst (ups s) B) xa) kB ->
      typ D xb (subst s A) kA -> typ D yb (inst1 (subst (ups s) B) xb) kB ->
      pTmEq (PF E r w) (ren r xa) (ren r xb) ->
      (exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r xa)) kB Q /\ pTmEq Q (ren r ya) (ren r yb)) ->
      pTmEq (PF E r w) (tfst kA kB (tpair kA kB (ren r xa) (ren r ya))) (tfst kA kB (tpair kA kB (ren r xb) (ren r yb))) /\
      forall h : pTm (PF E r w) (tfst kA kB (tpair kA kB (ren r xa) (ren r ya))),
        pTmEq (PG E r w _ h) (tsnd kA kB (tpair kA kB (ren r xa) (ren r ya)))
                                     (tsnd kA kB (tpair kA kB (ren r xb) (ren r yb)))) /\
    (pTmEq (PF E r w) (ren r x1) (ren r x2) /\
       exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r x1)) kB Q /\ pTmEq Q (ren r y1) (ren r y2)) /\
    (pTmEq (PF E r w) (ren r x1) (ren r x1) /\
       exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r x1)) kB Q /\ pTmEq Q (ren r y1) (ren r y1)) /\
    (pTmEq (PF E r w) (ren r x2) (ren r x2) /\
       exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r x2)) kB Q /\ pTmEq Q (ren r y2) (ren r y2))).
  { intros E r w.
    destruct (sig_world_isty2 _ _ _ _ _ _ _ w HiA HiB) as [HFE HCE].
    destruct (HPF E r w) as [P (XP & EP)].
    pose proof (HPG E r w) as XG. pose proof (Fam E r w) as FamE.
    destruct (HC E r w) as [[P1 (X1 & H1)] [Q (XQ & HQ)]].
    pose proof (PE_tmeq12 _ _ _ _ EP (pTmEq_irr2 _ _ _ _ _ _ _ _ X1 XP H1)) as H12.
    destruct (sig_comp_lr2 E _ _ kA kB (PF E r w) (PG E r w) (ex_intro _ P (conj XP EP)) XG FamE _ _ _ _ H12
                (ex_intro _ Q (conj XQ HQ))) as [C11 C22].
    split; [|split; [split; [exact H12 | exists Q; split; assumption] | split; assumption]].
    intros xa ya xb yb Ta Tb Ta' Tb' Hab Cab.
    pose proof (ren_typ _ _ _ _ _ _ Ta w) as Ra. pose proof (ren_typ _ _ _ _ _ _ Ta' w) as Ra'.
    pose proof (ren_typ _ _ _ _ _ _ Tb w) as Rb. pose proof (ren_typ _ _ _ _ _ _ Tb' w) as Rb'.
    rewrite sig_ren_inst12 in Rb, Rb'.
    exact (sig_two2 E _ _ kA kB (PF E r w) (PG E r w) HFE HCE (ex_intro _ P (conj XP EP)) XG FamE _ _ _ _
             Ra Rb Ra' Rb' Hab Cab). }
  assert (Tm : forall xa ya, typ D xa (subst s A) kA -> typ D ya (inst1 (subst (ups s) B) xa) kB ->
    (forall E r w, pTmEq (PF E r w) (ren r xa) (ren r xa) /\
       exists Q, LRl2 (rank kB) E (inst1 (ren (upr r) (subst (ups s) B)) (ren r xa)) kB Q /\ pTmEq Q (ren r ya) (ren r ya)) ->
    forall E r (w : wren E r D),
    exists h : pTm (PF E r w) (tfst kA kB (tpair kA kB (ren r xa) (ren r ya))),
      pTm (PG E r w _ h) (tsnd kA kB (tpair kA kB (ren r xa) (ren r ya)))).
  { intros xa ya Ta Tb Hs E r w. destruct (Hs E r w) as [Hx Cx].
    destruct ((proj1 (W E r w)) xa ya xa ya Ta Tb Ta Tb Hx Cx) as [F1 S1].
    destruct (HPF E r w) as [P (XP & EP)].
    pose proof (PE_tm12 _ _ _ EP (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP F1)))) as h.
    exists h. destruct (HPG E r w _ h) as [R (XR & ER)].
    exact (PE_tm12 _ _ _ ER (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER (S1 h))))). }
  unfold sigPack2. fold PF. fold PG. cbn [pTmEq]. unfold sigTmEq, sigTm. splits2.
  - exact TX1.
  - intros _. split; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TX1) I)|].
    intros E r w _. cbn [ren]. exact (Tm x1 y1 Tx1 Ty1 (fun E r w => proj1 (proj2 (proj2 (W E r w)))) E r w).
  - exact TX2.
  - intros _. split; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TX2) I)|].
    intros E r w _. cbn [ren]. exact (Tm x2 y2 Tx2 Ty2 (fun E r w => proj2 (proj2 (proj2 (W E r w)))) E r w).
  - exact T12.
  - intros _ E r w _. cbn [ren]. destruct (W E r w) as [Wg [[H12 C12] _]].
    exact (Wg x1 y1 x2 y2 Tx1 Ty1 Tx2 Ty2 H12 C12).
Qed.

(** ** Pairs *)

Lemma sig_inst_eq2 G A kA B kB a a' D s s' : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTmEq2 G a a' A kA ->
  wf D -> haspred D Pe -> VSubEq2 D s s' G ->
  tyeq D (inst1 (subst (ups s) B) (subst s a)) (inst1 (subst (ups s) B) (subst s' a')) kB.
Proof.
  intros VA VB Va Hw Hp V. pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Haa.
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) Haa) as Vaa.
  destruct (VB _ _ _ Hw Hp Vaa) as [Pb (Xb & Eb)]. rewrite !subst_scons2 in Xb, Eb.
  exact (LRl_escEq2 _ _ _ _ _ _ Xb Eb).
Qed.

Lemma f_cong_pair2 G A B a a' b b' kA kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  VTmEq2 G a a' A kA -> VTmEq2 G b b' (inst1 B a) kB ->
  VTmEq2 G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Proof.
  intros VA VB Va Vb. pose proof (sig_VTy2 _ _ _ _ _ VA VB) as VS.
  vstart2. cbn [subst].
  destruct (VS D s s' Hw Hp V) as [P0 (X0 & E0)]. cbn [subst] in X0, E0.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & Ta' & Taa').
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp V) as (Tb & Tb' & Tbb'). rewrite subst_inst1 in Tb, Tb', Tbb'.
  pose proof (sig_inst_eq2 _ _ _ _ _ _ _ _ _ _ VA VB Va Hw Hp V) as Ebb.
  pose proof (ty_conv _ _ _ _ _ Tb' Ebb) as Tb2.
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB Ta Tb) as TF.
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB Ta' Tb2) as TG.
  pose proof (cong_pair _ _ _ _ _ _ _ _ _ HiA HiB Taa' Tbb') as TFG.
  destruct (rel_dec2 (ksig kA kB)) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (sig_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  exists (sigPack2 D kA kB (subst s A) (subst (ups s) B)).
  splits2; [exact PI | exact (pEq_irr2 _ _ _ _ _ _ _ X0 PI E0) |].
  apply (sig_pair_rel2 G A kA B kB D s); try assumption.
  intros E r w. pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  pose proof (VSubEq_wk2 _ _ _ _ _ _ w V) as VE.
  destruct (Va E _ _ HwE HpE VE) as [P (X & _ & H)].
  destruct (Vb E _ _ HwE HpE VE) as [Q (XQ & _ & HQ)].
  repeat rewrite <- ren_subst in X. repeat rewrite <- ren_subst in H.
  repeat rewrite <- ren_subst in XQ. repeat rewrite <- ren_subst in HQ.
  rewrite subst_inst1, sig_ren_inst12 in XQ.
  split; [exists P; split; assumption | exists Q; split; assumption].
Qed.

Lemma f_pair2 G A B a b kA kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTm2 G a A kA -> VTm2 G b (inst1 B a) kB ->
  VTm2 G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Proof. intros VA VB Va Vb. exact (f_cong_pair2 _ _ _ _ _ _ _ _ _ VA VB Va Vb). Qed.

(** ** Projections *)

Lemma sig_projOk2 D A B kA kB w :
  isty D A kA -> isty (evar A kA :: D) B kB ->
  projOk D (tsig kA kB A B) (ksig kA kB) (piPF2 D A kA (rank (ksig kA kB))) B kB kA A D (fun n => n) w.
Proof.
  intros HiA HiB. unfold projOk, codT. rewrite !ren_id, !ren_upr_id2. splits2.
  - intros q Hq2. exact (ty_fst _ _ _ _ _ _ Hq2 HiA HiB).
  - intros q q' Hq2. exact (cong_fst _ _ _ _ _ _ _ Hq2 HiA HiB).
  - intros q Hq2 _. exact (ty_snd _ _ _ _ _ _ Hq2 HiA HiB).
  - intros q q' Hq2 _. exact (cong_snd _ _ _ _ _ _ _ Hq2 HiA HiB).
Qed.

Lemma f_cong_fst2 G A B p p' kA kB : VTmEq2 G p p' (tsig kA kB A B) (ksig kA kB) -> VTy2 G A kA ->
  VTy2 (evar A kA :: G) B kB -> VTmEq2 G (tfst kA kB p) (tfst kA kB p') A kA.
Proof.
  intros Vp VA VB. vstart2. cbn [subst].
  destruct (VA D s s' Hw Hp V) as [PA0 (XA0 & EA0)].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vp Hw Hp V) as (Tp & Tp' & Tpp'). cbn [subst] in Tp, Tp', Tpp'.
  pose proof (ty_fst _ _ _ _ _ _ Tp HiA HiB) as TF. pose proof (ty_fst _ _ _ _ _ _ Tp' HiA HiB) as TG.
  pose proof (cong_fst _ _ _ _ _ _ _ Tpp' HiA HiB) as TFG.
  destruct (rel_dec2 kA) as [Hr|Hr].
  2: { exists PA0. splits2; [exact XA0 | exact EA0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr XA0 TF TG TFG)]. }
  pose proof (sig_rel_l2 _ kB Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (sig_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  destruct (sig_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (Vp D s s' Hw Hp V) as [Pp (Xp & _ & Hpp)]. cbn [subst] in Xp, Hpp.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xp PI Hpp) as H. unfold sigPack2 in H. cbn [pTmEq] in H.
  unfold sigTmEq in H. destruct H as (_ & _ & _ & H4). specialize (H4 Hrk).
  pose proof (wren_id _ Hw) as wid.
  destruct (H4 D (fun n => n) wid (sig_projOk2 _ _ _ _ _ wid HiA HiB)) as [F1 _].
  destruct (HPF D (fun n => n) wid) as [P1 (X1 & EP1)].
  pose proof (PE_tmeq22 _ _ _ _ EP1 F1) as F1'. rewrite ren_id in X1. repeat rewrite ren_id in F1'.
  exists PA0. splits2; [exact XA0 | exact EA0 | exact (pTmEq_irr2 _ _ _ _ _ _ _ _ X1 XA0 F1')].
Qed.

Lemma f_fst2 G A B p kA kB : VTm2 G p (tsig kA kB A B) (ksig kA kB) -> VTy2 G A kA ->
  VTy2 (evar A kA :: G) B kB -> VTm2 G (tfst kA kB p) A kA.
Proof. apply f_cong_fst2. Qed.

Lemma f_cong_snd2 G A B p p' kA kB : VTmEq2 G p p' (tsig kA kB A B) (ksig kA kB) -> VTy2 G A kA ->
  VTy2 (evar A kA :: G) B kB -> VTmEq2 G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB.
Proof.
  intros Vp VA VB. pose proof (f_cong_fst2 _ _ _ _ _ _ _ Vp VA VB) as Vf.
  pose proof (f_isty_subst2 _ _ _ _ _ _ VB (VTmEq_refl_l2 _ _ _ _ _ Vf)) as VBt.
  vstart2. repeat rewrite subst_inst1. cbn [subst].
  destruct (VBt D s s' Hw Hp V) as [P0 (X0 & E0)].
  rewrite subst_inst1 in X0. rewrite subst_inst1 in E0. cbn [subst] in X0, E0.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vp Hw Hp V) as (Tp & Tp' & Tpp'). cbn [subst] in Tp, Tp', Tpp'.
  pose proof (sig_inst_eq2 _ _ _ _ _ _ _ _ _ _ VA VB Vf Hw Hp V) as Ebb. cbn [subst] in Ebb.
  pose proof (ty_snd _ _ _ _ _ _ Tp HiA HiB) as TF.
  pose proof (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ Tp' HiA HiB) (tyeq_sym _ _ _ _ Ebb)) as TG.
  pose proof (cong_snd _ _ _ _ _ _ _ Tpp' HiA HiB) as TFG.
  destruct (rel_dec2 kB) as [Hr|Hr].
  2: { exists P0. splits2; [exact X0 | exact E0 | exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr X0 TF TG TFG)]. }
  pose proof (sig_rel_r2 kA _ Hr) as Hrk. pose proof (rel_notP2 _ Hrk) as Hk.
  pose proof (sig_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  destruct (sig_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as [HPF HPG].
  destruct (Vp D s s' Hw Hp V) as [Pp (Xp & _ & Hpp)]. cbn [subst] in Xp, Hpp.
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xp PI Hpp) as H. unfold sigPack2 in H. cbn [pTmEq] in H.
  unfold sigTmEq in H. destruct H as (_ & _ & _ & H4). specialize (H4 Hrk).
  pose proof (wren_id _ Hw) as wid.
  destruct (H4 D (fun n => n) wid (sig_projOk2 _ _ _ _ _ wid HiA HiB)) as [F1 S1].
  destruct (HPF D (fun n => n) wid) as [P1 (X1 & EP1)].
  pose proof (PE_tm12 _ _ _ EP1 (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X1 (PE_tmeq22 _ _ _ _ EP1 F1)))) as h.
  pose proof (S1 h) as S. destruct (HPG D (fun n => n) wid _ h) as [R (XR & ER)].
  pose proof (PE_tmeq22 _ _ _ _ ER S) as S'. repeat rewrite ren_id in S'. rewrite ren_upr_id2 in XR. repeat rewrite ren_id in XR.
  exists P0. splits2; [exact X0 | exact E0 | exact (pTmEq_irr2 _ _ _ _ _ _ _ _ XR X0 S')].
Qed.

Lemma f_snd2 G A B p kA kB : VTm2 G p (tsig kA kB A B) (ksig kA kB) -> VTy2 G A kA ->
  VTy2 (evar A kA :: G) B kB -> VTm2 G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Proof. apply f_cong_snd2. Qed.

(** ** β *)

Lemma f_sig_beta12 G A B a b kA kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTm2 G a A kA ->
  VTm2 G b (inst1 B a) kB -> VTmEq2 G (tfst kA kB (tpair kA kB a b)) a A kA.
Proof.
  intros VA VB Va Vb. vstart2. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  exists P. splits2; [exact X | exact E |]. cbn [subst].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vl) as (Tb & _). rewrite subst_inst1 in Tb.
  pose proof (sig_fst_red2 _ _ _ _ _ _ _ HiA HiB Ta Tb) as red.
  destruct (LRl_antired2 _ _ _ _ _ X _ _ red (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H))) as [_ H1].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X H1 H).
Qed.

Lemma f_sig_beta22 G A B a b kA kB : VTy2 G A kA -> VTy2 (evar A kA :: G) B kB -> VTm2 G a A kA ->
  VTm2 G b (inst1 B a) kB -> VTmEq2 G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB.
Proof.
  intros VA VB Va Vb. vstart2. destruct (Vb D s s' Hw Hp V) as [P (X & E & H)].
  exists P. splits2; [exact X | exact E |]. cbn [subst].
  pose proof X as X'. rewrite subst_inst1 in X'.
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Va Hw Hp Vl) as (Ta & _).
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vb Hw Hp Vl) as (Tb & _). rewrite subst_inst1 in Tb.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  pose proof (sig_fst_red2 _ _ _ _ _ _ _ HiA HiB Ta Tb) as red12.
  pose proof (VTm_in2 _ _ _ _ _ _ _ _ _ _ Va Hw Hp Vl (le_n _) XA) as Haa.
  destruct (LRl_antired2 _ _ _ _ _ XA _ _ red12 (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XA Haa))) as [_ H1].
  pose proof (VSubEq_ext2 _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl2 _ _ _ _ _ XA) H1) as Vfa.
  destruct (VB _ _ _ Hw Hp Vfa) as [Pb (Xb & Eb)]. rewrite !subst_scons2 in Xb, Eb.
  pose proof (LRl_escEq2 _ _ _ _ _ _ Xb Eb) as Efa.
  assert (red2 : redTm D (tsnd kA kB (tpair kA kB (subst s a) (subst s b))) (subst s b)
                   (inst1 (subst (ups s) B) (subst s a)) kB).
  { apply (sig_snd_red2 D (subst s A) (subst (ups s) B) kA kB); try assumption.
    apply tyeq_refl. exact (proj2 (proj2 (LRl_wf2 _ _ _ _ _ X'))). }
  destruct (LRl_antired2 _ _ _ _ _ X' _ _ red2 (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ X H))) as [_ H2].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ X H2 H).
Qed.

(** ** η *)

Lemma sig_eta_sem2 G A kA B kB D s x : notP (ksig kA kB) -> VTy2 G A kA -> VTy2 (evar A kA :: G) B kB ->
  wf D -> haspred D Pe -> VSubEq2 D s s G ->
  typ D x (tsig kA kB (subst s A) (subst (ups s) B)) (ksig kA kB) ->
  pTm (sigPack2 D kA kB (subst s A) (subst (ups s) B)) x ->
  pTmEq (sigPack2 D kA kB (subst s A) (subst (ups s) B)) x (tpair kA kB (tfst kA kB x) (tsnd kA kB x)).
Proof.
  intros Hk VA VB Hw Hp V Tx hx.
  destruct (sig_comps2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as [HPF HPG].
  pose proof (sig_fam2 _ _ _ _ _ _ _ Hk VA VB Hw Hp V) as Fam.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp V) as [HiA HiB].
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB (ty_fst _ _ _ _ _ _ Tx HiA HiB) (ty_snd _ _ _ _ _ _ Tx HiA HiB)) as TQ.
  pose proof (sig_eta _ _ _ _ _ _ Tx HiA HiB) as TxQ.
  pose proof hx as hx'. unfold sigPack2 in hx'. cbn [pTm] in hx'. unfold sigTm in hx'.
  destruct hx' as [_ Hx].
  (* at every world with projOk, the one-sided relation *)
  assert (O : forall E r (w : wren E r D),
     projOk D (tsig kA kB (subst s A) (subst (ups s) B)) (ksig kA kB) (piPF2 D (subst s A) kA (rank (ksig kA kB)))
       (subst (ups s) B) kB kA (subst s A) E r w ->
     rel (ksig kA kB) ->
     let PF := piPF2 D (subst s A) kA (rank (ksig kA kB)) E r w in
     let PG := piPG2 D (subst s A) (subst (ups s) B) kA kB (rank (ksig kA kB)) E r w in
     let y := ren r x in
     pTm PF (tfst kA kB y) /\
     pTmEq PF (tfst kA kB (tpair kA kB (tfst kA kB y) (tsnd kA kB y))) (tfst kA kB y) /\
     (forall h : pTm PF (tfst kA kB (tpair kA kB (tfst kA kB y) (tsnd kA kB y))),
        pTmEq (PG _ h) (tsnd kA kB (tpair kA kB (tfst kA kB y) (tsnd kA kB y))) (tsnd kA kB y)) /\
     (forall h0 : pTm PF (tfst kA kB y), pTm (PG _ h0) (tsnd kA kB y))).
  { intros E r w Hok Hr PF PG y.
    destruct (Hx Hr) as [_ Hx2]. destruct (Hx2 E r w Hok) as [h0 hb].
    destruct (sig_world_isty2 _ _ _ _ _ _ _ w HiA HiB) as [HFE HCE].
    pose proof (ren_typ _ _ _ _ _ _ Tx w) as Ty. cbn [ren] in Ty.
    pose proof (ty_fst _ _ _ _ _ _ Ty HFE HCE) as Ta. pose proof (ty_snd _ _ _ _ _ _ Ty HFE HCE) as Tb.
    destruct (HPF E r w) as [P (XP & EP)].
    destruct (sig_eta_world2 E _ _ kA kB PF PG HFE HCE (ex_intro _ P (conj XP EP)) (HPG E r w) (Fam E r w)
                y Ta Tb h0 hb) as [O1 O2].
    splits2; [exact h0 | exact O1 | exact O2 |].
    intros h1. destruct (HPG E r w _ h0) as [R0 (XR0 & ER0)]. destruct (HPG E r w _ h1) as [R1 (XR1 & ER1)].
    pose proof (PE_tm22 _ _ _ ER0 hb) as hb0.
    assert (E01 : pEq R0 (inst1 (ren (upr r) (subst (ups s) B)) (tfst kA kB y))).
    { apply (PE_eq22 _ _ _ ER0). apply Fam. apply (PE_tmeq12 _ _ _ _ EP).
      apply (LRl_tmrefl2 _ _ _ _ _ _ XP). exact (PE_tm22 _ _ _ EP h0). }
    exact (PE_tm12 _ _ _ ER1 (PE_tm12 _ _ _ (LRl_conv2 _ _ _ _ _ _ _ XR0 XR1 E01) hb0)). }
  unfold sigPack2. cbn [pTmEq]. unfold sigTmEq. splits2.
  - exact hx.
  - unfold sigTm. split; [exact TQ|]. intros Hr. split; [exact (wnf_whnf2 _ _ _ _ _ (redTm_refl2 _ _ _ _ TQ) I)|].
    intros E r w Hok. cbn [ren]. destruct (O E r w Hok Hr) as (h0 & O1 & O2 & _).
    destruct (HPF E r w) as [P (XP & EP)].
    pose proof (PE_tm12 _ _ _ EP (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP O1)))) as h.
    exists h. destruct (HPG E r w _ h) as [R (XR & ER)].
    exact (PE_tm12 _ _ _ ER (proj1 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XR (PE_tmeq22 _ _ _ _ ER (O2 h))))).
  - exact TxQ.
  - intros Hr E r w Hok. cbn [ren]. destruct (O E r w Hok Hr) as (h0 & O1 & O2 & O3).
    destruct (HPF E r w) as [P (XP & EP)].
    pose proof (PE_tmeq12 _ _ _ _ EP (LRl_tmsym2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP O1))) as F1.
    split; [exact F1|]. intros h.
    pose proof (PE_tm12 _ _ _ EP (proj2 (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ XP (PE_tmeq22 _ _ _ _ EP F1)))) as h'.
    destruct (HPG E r w _ h) as [R (XR & ER)]. destruct (HPG E r w _ h') as [R' (XR' & ER')].
    pose proof (PE_eq22 _ _ _ ER (Fam E r w _ _ h F1)) as ERR.
    pose proof (LRl_conv2 _ _ _ _ _ _ _ XR XR' ERR) as RR'.
    apply (PE_tmeq12 _ _ _ _ ER). apply (LRl_tmsym2 _ _ _ _ _ _ _ XR). apply (PE_tmeq22 _ _ _ _ RR').
    exact (PE_tmeq22 _ _ _ _ ER' (O2 h')).
Qed.

Lemma f_sig_eta2 G A B p kA kB : VTm2 G p (tsig kA kB A B) (ksig kA kB) -> VTy2 G A kA ->
  VTy2 (evar A kA :: G) B kB ->
  VTmEq2 G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros Vp VA VB. vstart2. cbn [subst].
  destruct (Vp D s s' Hw Hp V) as [Pp (Xp & Ep & Hpp)]. cbn [subst] in Xp, Ep, Hpp.
  exists Pp. splits2; [exact Xp | exact Ep |].
  pose proof (VSubEq_refl_l2 _ _ _ _ V) as Vl.
  destruct (sig_istys2 _ _ _ _ _ _ _ VA VB Hw Hp Vl) as [HiA HiB].
  destruct (VTm_esc2 _ _ _ _ _ _ _ _ Vp Hw Hp V) as (Tp & Tp' & Tpp'). cbn [subst] in Tp, Tp', Tpp'.
  pose proof (ty_pair _ _ _ _ _ _ _ HiA HiB (ty_fst _ _ _ _ _ _ Tp' HiA HiB) (ty_snd _ _ _ _ _ _ Tp' HiA HiB)) as TQ.
  pose proof (eq_trans _ _ _ _ _ _ (sig_eta _ _ _ _ _ _ Tp HiA HiB)
                (cong_pair _ _ _ _ _ _ _ _ _ HiA HiB (cong_fst _ _ _ _ _ _ _ Tpp' HiA HiB)
                   (cong_snd _ _ _ _ _ _ _ Tpp' HiA HiB))) as TFQ.
  destruct (rel_dec2 (ksig kA kB)) as [Hr|Hr].
  2: { exact (LRl_nonrel_tmeq2 _ _ _ _ _ _ _ Hr Xp Tp TQ TFQ). }
  pose proof (rel_notP2 _ Hr) as Hk.
  pose proof (sig_pack_at2 _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl) as PI.
  apply (pTmEq_irr2 _ _ _ _ _ _ _ _ PI Xp).
  pose proof (pTmEq_irr2 _ _ _ _ _ _ _ _ Xp PI Hpp) as H.
  destruct (LRl_pTmEq_pTm2 _ _ _ _ _ _ _ PI H) as [_ h'].
  exact (LRl_tmtrans2 _ _ _ _ _ _ _ _ PI H (sig_eta_sem2 _ _ _ _ _ _ _ _ Hk VA VB Hw Hp Vl Tp' h')).
Qed.
