(** * Fundamental lemma, layer 0: [Σ]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFund8 NFundSig NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  N0Valid N0Fund1 N0Aux.

(** ** The [Σ] pack *)

Definition sigPF0 (D : ctx) (F : tm) (kA kB : kind) : forall E r, wren E r D -> Pack :=
  fun E r _ => C0 (rank (ksig kA kB)) E (ren r F) kA.

Definition sigPG0 (D : ctx) (F Gc : tm) (kA kB : kind) :
    forall E r (w : wren E r D) a, pTm (sigPF0 D F kA kB E r w) a -> Pack :=
  fun E r _ a _ => C0 (rank (ksig kA kB)) E (inst1 (ren (upr r) Gc) a) kB.

Definition sigPack0 (D : ctx) (kA kB : kind) (F Gc : tm) : Pack :=
  mkPack (fun B => binderEq D (tsig kA kB F Gc) (ksig kA kB) (sigPF0 D F kA kB) (sigPG0 D F Gc kA kB) B (tsig kA kB))
         (sigTmg ph0 D (tsig kA kB F Gc) (ksig kA kB) (sigPF0 D F kA kB) (sigPG0 D F Gc kA kB) Gc kB kA F)
         (sigTmEqg ph0 D (tsig kA kB F Gc) (ksig kA kB) (sigPF0 D F kA kB) (sigPG0 D F Gc kA kB) Gc kB kA F).

Lemma sig_isty D kA kB F Gc : haspred D Pe -> isty D F kA -> isty (evar F kA :: D) Gc kB ->
  isty D (tsig kA kB F Gc) (ksig kA kB).
Proof.
  intros Hp HF HG. destruct (ext_ok D _ _ (isty_wf _ _ _ HF) Hp HF) as [_ Hp1].
  exact (decode _ _ _ (ty_sigform _ _ _ _ _ (isty_code_e _ _ _ Hp HF) (isty_code_e _ _ _ Hp1 HG))).
Qed.

Lemma sig_comps0 D kA kB F Gc : wf D -> haspred D Pe -> notP (ksig kA kB) -> isty D F kA ->
  isty (evar F kA :: D) Gc kB ->
  (forall E r (w : wren E r D), L (rank (ksig kA kB)) E (ren r F) kA (sigPF0 D F kA kB E r w)) /\
  (forall E r (w : wren E r D) a, typ E a (ren r F) kA ->
     L (rank (ksig kA kB)) E (inst1 (ren (upr r) Gc) a) kB (C0 (rank (ksig kA kB)) E (inst1 (ren (upr r) Gc) a) kB)).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_sig _ _ _ Hk (kle_refl _)) as [HrA HrB]. split.
  - intros E r w. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption
                                   | eapply ren_isty; eassumption].
  - intros E r w a Ha. apply canon0_L; [lia | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption |].
    eapply isty_subst; [| exact Ha]. eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.

Lemma sig_pack0 D kA kB F Gc : wf D -> haspred D Pe -> notP (ksig kA kB) -> isty D F kA ->
  isty (evar F kA :: D) Gc kB -> L (rank (ksig kA kB)) D (tsig kA kB F Gc) (ksig kA kB) (sigPack0 D kA kB F Gc).
Proof.
  intros Hw Hp Hk HF HG. destruct (rank_sig _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (sig_comps0 _ _ _ _ _ Hw Hp Hk HF HG) as [XF XG].
  apply LRgl_recg.
  apply (LRgsig ph0 False _ _ D (tsig kA kB F Gc) (ksig kA kB) kA kB F Gc (sigPF0 D F kA kB) (sigPG0 D F Gc kA kB));
    try assumption.
  - apply redTy_refl_g, sig_isty; assumption.
  - apply kle_refl.
  - intros E r w. apply LRgl_recg. exact (XF E r w).
  - intros E r w a h. apply LRgl_recg. exact (XG E r w a (LRgl_escTm _ _ _ _ _ _ (XF E r w) h)).
  - intros E r w a b ha hb hab.
    pose proof (LRgl_escTm _ _ _ _ _ _ (XF E r w) ha) as Ha.
    pose proof (LRgl_escTmEq _ _ _ _ _ _ _ (XF E r w) hab) as Hab.
    pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
    eapply LRgl_pEq; [exact (XG E r w a Ha) | lia |].
    apply (e_inst_tyeq E (ren r F) kA (ren (upr r) Gc) kB a b HpE); [| exact Hab].
    eapply ren_isty; [exact HG|]. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
Qed.

(** ** Projections of pairs *)

Lemma fst_red0 E F Cod kA kB ra rb : isty E F kA -> isty (evar F kA :: E) Cod kB -> typ E ra F kA ->
  typ E rb (inst1 Cod ra) kB -> redTmg ph0 E (tfst kA kB (tpair kA kB ra rb)) ra F kA.
Proof.
  intros HF HC Ha Hb. unfold redTmg. splits.
  - eapply reds_step; [apply r_fstbeta | apply reds_refl].
  - exact (ty_fst _ _ _ _ _ _ (ty_pair _ _ _ _ _ _ _ HF HC Ha Hb) HF HC).
  - exact Ha.
  - exact (sig_beta1 _ _ _ _ _ _ _ HF HC Ha Hb).
Qed.

Lemma snd_red0 E F Cod kA kB ra rb T : isty E F kA -> isty (evar F kA :: E) Cod kB -> typ E ra F kA ->
  typ E rb (inst1 Cod ra) kB -> tyeq E (inst1 Cod ra) T kB ->
  tyeq E (inst1 Cod (tfst kA kB (tpair kA kB ra rb))) T kB ->
  redTmg ph0 E (tsnd kA kB (tpair kA kB ra rb)) rb T kB.
Proof.
  intros HF HC Ha Hb H1 H2. unfold redTmg. splits.
  - eapply reds_step; [apply r_sndbeta | apply reds_refl].
  - exact (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ (ty_pair _ _ _ _ _ _ _ HF HC Ha Hb) HF HC) H2).
  - exact (ty_conv _ _ _ _ _ Hb H1).
  - exact (eq_conv _ _ _ _ _ _ (sig_beta2 _ _ _ _ _ _ _ HF HC Ha Hb) H1).
Qed.

(** The projections of two pairs of related components, at every world. *)
Lemma pair_world D kA kB F Gc x y x' y' P Q : wf D -> haspred D Pe -> notP (ksig kA kB) -> isty D F kA ->
  isty (evar F kA :: D) Gc kB ->
  L (rank kA) D F kA P -> pTmEq P x x' -> L (rank kB) D (inst1 Gc x) kB Q -> pTmEq Q y y' ->
  forall E r (w : wren E r D),
    pTmEq (sigPF0 D F kA kB E r w) (tfst kA kB (ren r (tpair kA kB x y))) (tfst kA kB (ren r (tpair kA kB x' y'))) /\
    forall h : pTm (sigPF0 D F kA kB E r w) (tfst kA kB (ren r (tpair kA kB x y))),
      pTmEq (sigPG0 D F Gc kA kB E r w _ h) (tsnd kA kB (ren r (tpair kA kB x y)))
                                                   (tsnd kA kB (ren r (tpair kA kB x' y'))).
Proof.
  intros Hw Hp Hk HF HG XP Hx XQ Hy E r w.
  destruct (rank_sig _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (sig_comps0 _ _ _ _ _ Hw Hp Hk HF HG) as [XF XG].
  pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  destruct (sig_world_isty _ _ _ _ _ _ _ w HF HG) as [HF' HG'].
  destruct (LRl_wk_g _ _ _ _ _ XP _ _ w) as [P' [XP' (_ & _ & WP)]].
  destruct (LRl_wk_g _ _ _ _ _ XQ _ _ w) as [Q' [XQ' (_ & _ & WQ)]].
  rewrite ren_inst1 in XQ'.
  pose proof (WP _ _ Hx) as Hx'. pose proof (WQ _ _ Hy) as Hy'.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XP Hx) as [hx hx'].
  pose proof (LRgl_escTm _ _ _ _ _ _ XP hx) as tx. pose proof (LRgl_escTm _ _ _ _ _ _ XP hx') as tx'.
  pose proof (LRgl_escTmEq _ _ _ _ _ _ _ XP Hx) as txx.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XQ Hy) as [hy hy'].
  pose proof (LRgl_escTm _ _ _ _ _ _ XQ hy) as ty. pose proof (LRgl_escTm _ _ _ _ _ _ XQ hy') as ty'.
  pose proof (ren_typ _ _ _ _ _ _ tx w) as rtx. pose proof (ren_typ _ _ _ _ _ _ tx' w) as rtx'.
  pose proof (ren_tmeq _ _ _ _ _ _ _ txx w) as rtxx.
  pose proof (ren_typ _ _ _ _ _ _ ty w) as rty. pose proof (ren_typ _ _ _ _ _ _ ty' w) as rty'.
  rewrite ren_inst1 in rty, rty'.
  pose proof (e_inst_tyeq E (ren r F) kA (ren (upr r) Gc) kB _ _ HpE HG' rtxx) as Exx.
  pose proof (ty_conv _ _ _ _ _ rty' Exx) as rty''.
  cbn [ren]. split.
  - pose proof (fst_red0 _ _ _ _ _ _ _ HF' HG' rtx rty) as R1.
    pose proof (fst_red0 _ _ _ _ _ _ _ HF' HG' rtx' rty'') as R2.
    apply (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XP' (le_n _) HrA (XF E r w))).
    exact (L_anti2 _ _ _ _ _ _ _ _ _ XP' R1 R2 Hx').
  - intros h. cbn [sigPG0]. pose proof (XG E r w _ (LRgl_escTm _ _ _ _ _ _ (XF E r w) h)) as XR.
    pose proof (fst_red0 _ _ _ _ _ _ _ HF' HG' rtx rty) as R1.
    pose proof (e_inst_tyeq E (ren r F) kA (ren (upr r) Gc) kB _ _ HpE HG' (proj2 (proj2 (proj2 R1)))) as Ef.
    pose proof (proj2 (proj2 (LRgl_wf _ _ _ _ _ XR))) as HiT.
    pose proof (snd_red0 _ _ _ _ _ _ _ _ HF' HG' rtx rty (tyeq_sym _ _ _ _ Ef) (tyeq_refl _ _ _ HiT)) as S1.
    pose proof (fst_red0 _ _ _ _ _ _ _ HF' HG' rtx' rty'') as R2.
    pose proof (e_inst_tyeq E (ren r F) kA (ren (upr r) Gc) kB _ _ HpE HG' (proj2 (proj2 (proj2 R2)))) as Ef2.
    assert (E2 : tyeq E (inst1 (ren (upr r) Gc) (tfst kA kB (tpair kA kB (ren r x') (ren r y'))))
                   (inst1 (ren (upr r) Gc) (tfst kA kB (tpair kA kB (ren r x) (ren r y)))) kB).
    { apply e_inst_tyeq with (ren r F) kA; [exact HpE | exact HG'|].
      eapply Typing.eq_trans; [exact (proj2 (proj2 (proj2 R2)))|].
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact rtxx | apply Typing.eq_sym; exact (proj2 (proj2 (proj2 R1)))]. }
    pose proof (snd_red0 _ _ _ _ _ _ _ _ HF' HG' rtx' rty''
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ Ef2) E2) E2) as S2.
    apply (L_anti2 _ _ _ _ _ _ _ _ _ XR S1 S2).
    destruct (LRl_up_g (rank kB) (rank (ksig kA kB)) _ _ _ _ (le_n _) HrB XQ') as [Q'' [XQ'' EQ]].
    exact (L_conv _ _ _ _ _ _ _ _ _ XQ'' XR HrB (tyeq_sym _ _ _ _ Ef) (PE_tmeq1 _ _ _ _ EQ Hy')).
Qed.

(** ** Pairs *)

Lemma v_pair G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
  VT G a A kA -> VT G b (inst1 B a) kB -> VT G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Proof.
  intros HA HB Ta Tb Va Vb. vstart. cbn [subst].
  pose proof (ty_pair _ _ _ _ _ _ _ HA HB Ta Tb) as Tp.
  destruct (VS_typ _ _ _ _ _ _ _ Tp Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (notP_dec (ksig kA kB)) as [Hk|Hk].
  2: { rewrite Hk in *. destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kP) D (tsig kA kB (subst s A) (subst (ups s) B)) kP
                                    (le_n _) Hw Hp ltac:(rewrite <- Hk; apply sig_isty; assumption)) as [P X].
       exists P. split; [exact X | exact (prop_tmeq0 _ _ _ _ _ _ X T1 T2 T12)]. }
  destruct (sig_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  exists (sigPack0 D kA kB (subst s A) (subst (ups s) B)). split; [apply sig_pack0; assumption|].
  destruct (Va D s s' Hw Hp V) as [Pa (Xa & Haa)].
  destruct (Vb D s s' Hw Hp V) as [Pb (Xb & Hbb)]. rewrite subst_inst1', subst_scons in Xb.
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ Xa Haa) as [ha ha'].
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ Xb Hbb) as [hb hb'].
  pose proof (pair_world _ _ _ _ _ _ _ _ _ _ _ Hw Hp Hk HiA IB Xa Haa Xb Hbb) as W12.
  pose proof (pair_world _ _ _ _ _ _ _ _ _ _ _ Hw Hp Hk HiA IB Xa (LRgl_tmrefl _ _ _ _ _ _ Xa ha) Xb
                (LRgl_tmrefl _ _ _ _ _ _ Xb hb)) as W11.
  pose proof (LRgl_escTm _ _ _ _ _ _ Xa ha') as ta'.
  pose proof (isty_subst _ _ _ _ _ _ IB ta') as HiB'.
  destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kB) _ _ _ (le_n _) Hw Hp HiB') as [Q2 X2].
  pose proof (e_inst_tyeq _ _ _ _ _ _ _ Hp IB (LRgl_escTmEq _ _ _ _ _ _ _ Xa Haa)) as Eab.
  pose proof (L_conv _ _ _ _ _ _ _ _ _ Xb X2 (le_n _) Eab Hbb) as Hbb2.
  pose proof (pair_world _ _ _ _ _ _ _ _ _ _ _ Hw Hp Hk HiA IB Xa (LRgl_tmrefl _ _ _ _ _ _ Xa ha') X2
                (LRgl_tmrefl _ _ _ _ _ _ X2 (proj2 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X2 Hbb2)))) as W22.
  assert (ST : forall x y, (forall E r (w : wren E r D),
      pTmEq (sigPF0 D (subst s A) kA kB E r w) (tfst kA kB (ren r (tpair kA kB x y))) (tfst kA kB (ren r (tpair kA kB x y))) /\
      forall h : pTm (sigPF0 D (subst s A) kA kB E r w) (tfst kA kB (ren r (tpair kA kB x y))),
        pTmEq (sigPG0 D (subst s A) (subst (ups s) B) kA kB E r w _ h) (tsnd kA kB (ren r (tpair kA kB x y)))
              (tsnd kA kB (ren r (tpair kA kB x y)))) ->
      forall E r w, exists h : pTm (sigPF0 D (subst s A) kA kB E r w) (tfst kA kB (ren r (tpair kA kB x y))),
        pTm (sigPG0 D (subst s A) (subst (ups s) B) kA kB E r w _ h) (tsnd kA kB (ren r (tpair kA kB x y)))).
  { intros x y W E r w. destruct (W E r w) as [W1 W2].
    pose proof (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (XF E r w) W1)) as h. exists h.
    exact (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (XG E r w _ (LRgl_escTm _ _ _ _ _ _ (XF E r w) h)) (W2 h))). }
  cbn [pTmEq sigPack0]. unfold sigTmEqg, sigTmg. splits.
  - exact T1.
  - intros _. split.
    + exists (tpair kA kB (subst s a) (subst s b)). split; [apply redTm0_refl; exact T1 | exact I].
    + intros E r w _. exact (ST _ _ W11 E r w).
  - exact T2.
  - intros _. split.
    + exists (tpair kA kB (subst s' a) (subst s' b)). split; [apply redTm0_refl; exact T2 | exact I].
    + intros E r w _. exact (ST _ _ W22 E r w).
  - exact T12.
  - intros _ E r w _. exact (W12 E r w).
Qed.

(** ** Projections *)

Lemma sig_projOk0 D A B kA kB (w : wren D (fun n => n) D) :
  isty D A kA -> isty (evar A kA :: D) B kB ->
  projOk D (tsig kA kB A B) (ksig kA kB) (sigPF0 D A kA kB) B kB kA A D (fun n => n) w.
Proof.
  intros HiA HiB. unfold projOk, codT. rewrite !ren_id, !ren_upr_id. splits.
  - intros q Hq. exact (ty_fst _ _ _ _ _ _ Hq HiA HiB).
  - intros q q' Hq. exact (cong_fst _ _ _ _ _ _ _ Hq HiA HiB).
  - intros q Hq _. exact (ty_snd _ _ _ _ _ _ Hq HiA HiB).
  - intros q q' Hq _. exact (cong_snd _ _ _ _ _ _ _ Hq HiA HiB).
Qed.

Lemma sig_at_id G A B p kA kB D s s' : typ G p (tsig kA kB A B) (ksig kA kB) -> isty (evar A kA :: G) B kB ->
  VT G p (tsig kA kB A B) (ksig kA kB) -> wf D -> haspred D Pe -> VS D s s' G -> notP (ksig kA kB) ->
  forall wid : wren D (fun n => n) D,
  pTmEq (sigPF0 D (subst s A) kA kB D (fun n => n) wid) (tfst kA kB (ren (fun n => n) (subst s p)))
        (tfst kA kB (ren (fun n => n) (subst s' p))) /\
  forall h : pTm (sigPF0 D (subst s A) kA kB D (fun n => n) wid) (tfst kA kB (ren (fun n => n) (subst s p))),
    pTmEq (sigPG0 D (subst s A) (subst (ups s) B) kA kB D (fun n => n) wid _ h)
                  (tsnd kA kB (ren (fun n => n) (subst s p))) (tsnd kA kB (ren (fun n => n) (subst s' p))).
Proof.
  intros Tp HB Vp Hw Hp V Hk wid.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (Vp D s s' Hw Hp V) as [Pp (Xp & Hpp)]. cbn [subst] in Xp, Hpp.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xp (sig_pack0 _ _ _ _ _ Hw Hp Hk HiA IB)) Hpp) as H.
  cbn [pTmEq sigPack0] in H. unfold sigTmEqg in H. destruct H as (_ & _ & _ & H4).
  exact (H4 Hk D (fun n => n) wid (sig_projOk0 _ _ _ _ _ wid HiA IB)).
Qed.

Lemma v_fst G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
  VT G p (tsig kA kB A B) (ksig kA kB) -> VT G (tfst kA kB p) A kA.
Proof.
  intros Tp HA HB Vp. vstart. cbn [subst].
  pose proof (ty_fst _ _ _ _ _ _ Tp HA HB) as Tf.
  destruct (VS_typ _ _ _ _ _ _ _ Tf Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst] in T1, T2, T12.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kA) _ _ _ (le_n _) Hw Hp HiA) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kA) as [HkA|HkA].
  2: { subst kA. exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12). }
  assert (Hk : notP (ksig kA kB)) by (destruct kA, kB; cbn in *; auto).
  destruct (rank_sig _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (sig_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  pose proof (wren_id _ Hw) as wid.
  destruct (sig_at_id _ _ _ _ _ _ _ _ _ Tp HB Vp Hw Hp V Hk wid) as [F1 _].
  pose proof (XF D _ wid) as X1. cbn [sigPF0] in F1, X1. rewrite !ren_id in F1. rewrite ren_id in X1.
  exact (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ X1 HrA (le_n _) X0) F1).
Qed.

Lemma v_snd G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
  VT G p (tsig kA kB A B) (ksig kA kB) -> VT G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Proof.
  intros Tp HA HB Vp. vstart. rewrite subst_inst1', subst_scons. cbn [subst].
  pose proof (ty_snd _ _ _ _ _ _ Tp HA HB) as Ts.
  destruct (VS_typ _ _ _ _ _ _ _ Ts Hw Hp V) as (T1 & T2 & T12 & _).
  rewrite subst_inst1', subst_scons in T1, T2, T12. cbn [subst] in T1, T2, T12.
  destruct (VS_body_isty _ _ _ _ _ _ _ _ HB Hw Hp V) as (HiA & IB).
  destruct (VS_typ _ _ _ _ _ _ _ Tp Hw Hp V) as (Tp1 & _). cbn [subst] in Tp1.
  pose proof (isty_subst _ _ _ _ _ _ IB (ty_fst _ _ _ _ _ _ Tp1 HiA IB)) as HiT.
  destruct (LRgl_exists (ph:=ph0) (fi:=False) (rank kB) _ _ _ (le_n _) Hw Hp HiT) as [P0 X0].
  exists P0. split; [exact X0|].
  destruct (notP_dec kB) as [HkB|HkB].
  2: { subst kB. exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12). }
  assert (Hk : notP (ksig kA kB)) by (destruct kA, kB; cbn in *; auto).
  destruct (rank_sig _ _ _ Hk (kle_refl _)) as [HrA HrB].
  destruct (sig_comps0 _ _ _ _ _ Hw Hp Hk HiA IB) as [XF XG].
  pose proof (wren_id _ Hw) as wid.
  destruct (sig_at_id _ _ _ _ _ _ _ _ _ Tp HB Vp Hw Hp V Hk wid) as [F1 S1].
  pose proof (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ (XF D _ wid) F1)) as h.
  pose proof (S1 h) as S. pose proof (XG D _ wid _ (LRgl_escTm _ _ _ _ _ _ (XF D _ wid) h)) as XR.
  unfold sigPG0 in S. repeat rewrite ren_id in S. repeat rewrite ren_upr_id in S. repeat rewrite ren_upr_id in XR.
  repeat rewrite ren_id in XR.
  exact (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XR HrB (le_n _) X0) S).
Qed.
