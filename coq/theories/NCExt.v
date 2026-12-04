(** * Fundamental lemma at phase c: extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgFwd NLRgPack NLRgSum
  NCValid NCFund1 NCAux NCMisc NCMod.

(** ** The pack of [{A | e ↪ b}] *)

Definition extPF (D : ctx) (A : tm) (k : kind) : forall E r, wren E r D -> Pack :=
  fun E r _ => C0 (rank (kG (lvl k))) E (ren r A) k.

Definition extPack0 (D : ctx) (k : kind) (A b : tm) : Pack :=
  extPackg phc D (text Pe k A b) (kG (lvl k)) (extPF D A k) k Pe A b.

Lemma ext_pack D k A b : wf D -> haspred D Pe -> isty D A k -> typ D b A k ->
  L (rank (kG (lvl k))) D (text Pe k A b) (kG (lvl k)) (extPack0 D k A b) /\
  (forall E r (w : wren E r D), L (rank (kG (lvl k))) E (ren r A) k (extPF D A k E r w)).
Proof.
  intros Hw Hp HA Hb.
  assert (XF : forall E r (w : wren E r D), L (rank (kG (lvl k))) E (ren r A) k (extPF D A k E r w)).
  { intros E r w. apply canon0_L; [apply rank_lvl | exact (wren_wf _ _ _ w) | eapply wren_haspred; eassumption
                                   | eapply ren_isty; eassumption]. }
  split; [|exact XF]. apply LRgl_recg.
  apply LRgext; first [assumption | exact I | apply kle_refl
    | (intros E r w; apply LRgl_recg; exact (XF E r w))
    | (apply redTy_refl_g; apply decode, (ty_extform _ Pe); [apply isty_code_e; assumption | apply ty_wkr; exact Hb])].
Qed.

Lemma outS_inS_red E P A x b k : holds phc P = false -> haspred E Pe -> typ E x A k -> typ E b A k ->
  tmeq E x b A k -> redTmg phc E (toutS P b (tinS P x)) x A k.
Proof.
  intros HP Hp Hx Hb Hxb. pose proof (typ_isty_e _ _ _ _ Hp Hx) as HA.
  pose proof (ty_inS _ P _ _ _ _ Hx (eq_wkr _ P _ _ _ _ Hxb)) as Hi.
  unfold redTmg. splits.
  - eapply reds_step; [apply r_outSbeta, HP | apply reds_refl].
  - exact (ty_outS _ _ _ _ _ _ Hi (ty_wkr _ P _ _ _ Hb) HA).
  - exact Hx.
  - exact (ext_beta _ _ _ _ _ _ Hx (eq_wkr _ P _ _ _ _ Hxb) Hi).
Qed.

(** ** inS *)

Lemma v_inS G P A a b k : typ G a A k -> tmeq (erestr P :: G) a b A k -> VT G a A k ->
  VT G (tinS P a) (text P k A b) (kpred P (lvl k)).
Proof.
  intros Ta Tab Va. pose proof (ty_inS _ _ _ _ _ _ Ta Tab) as Ti.
  destruct P; [apply v_prop, Ti|].
  vstart. cbn [subst kpred].
  destruct (VS_typ _ _ _ _ _ _ _ Ti Hw Hp V) as (T1 & T2 & T12 & _). cbn [subst kpred] in T1, T2, T12.
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & Ta12 & _).
  destruct (VS_tmeq _ _ _ _ _ _ _ _ Tab Hw Hp (VS_restr _ _ _ _ Pe Hp V)) as (Eab & Tb).
  pose proof Eab as Eab'. pose proof Tb as Tb'.
  pose proof (typ_isty_e _ _ _ _ Hp Ta1) as HiA.
  destruct (ext_pack _ _ _ _ Hw Hp HiA Tb') as [XE XF].
  exists (extPack0 D k (subst s A) (subst s b)). split; [exact XE|].
  destruct (Va D s s' Hw Hp V) as [PA (XA & Haa)].
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  splits; [exists (tinS Pe (subst s a)); split; [apply redTm0_refl; exact T1 | exact I]
          | exists (tinS Pe (subst s' a)); split; [apply redTm0_refl; exact T2 | exact I] |].
  intros HP _ E r w b' Hb' Hbb'. cbn [ren].
  pose proof (wren_haspred _ _ _ _ w Hp) as HpE.
  destruct (LRl_wk_g _ _ _ _ _ XA _ _ w) as [P' [XP' (_ & _ & WP)]].
  pose proof (WP _ _ Haa) as H'.
  pose proof (ren_typ _ _ _ _ _ _ Ta1 w) as x1. pose proof (ren_typ _ _ _ _ _ _ Ta2 w) as x2.
  pose proof (Typing.eq_trans _ _ _ _ _ _ (ren_tmeq _ _ _ _ _ _ _ Eab' w) Hbb') as E1.
  pose proof (Typing.eq_trans _ _ _ _ _ _ (Typing.eq_sym _ _ _ _ _ (ren_tmeq _ _ _ _ _ _ _ Ta12 w)) E1) as E2.
  apply (PE_tmeq1 _ _ _ _ (L_lift _ _ _ _ _ _ _ XP' (le_n _) (rank_lvl k) (XF E r w))).
  exact (L_anti2 _ _ _ _ _ _ _ _ _ XP' (outS_inS_red _ Pe _ _ _ _ eq_refl HpE x1 Hb' E1)
           (outS_inS_red _ Pe _ _ _ _ eq_refl HpE x2 Hb' E2) H').
Qed.

(** ** outS *)

Lemma outS_typ' D P A k a b b' : haspred D Pe -> isty D A k -> typ D a (text P k A b) (kpred P (lvl k)) ->
  typ D b' A k -> tmeq D b b' A k ->
  typ D (toutS P b' a) A k /\ tmeq D (toutS P b' a) b' A k /\ typ D a (text P k A b') (kpred P (lvl k)).
Proof.
  intros Hp HA Ha Hb' Hbb.
  assert (Ha' : typ D a (text P k A b') (kpred P (lvl k))).
  { eapply ty_conv; [exact Ha|]. eapply outS_ty_g; [exact Hp | | exact HA | exact Hb' | exact Hbb].
    exact (tyeq_refl _ _ _ (typ_isty_e _ _ _ _ Hp Ha)). }
  splits; [exact (ty_outS _ _ _ _ _ _ Ha' (ty_wkr _ P _ _ _ Hb') HA)
          | exact (ext_irr _ _ _ _ _ _ (haspred_any_g _ _ Hp) Ha' (ty_wkr _ P _ _ _ Hb')) | exact Ha'].
Qed.

Lemma v_outS_c G A a b k : typ G a (text Pc k A b) kP -> typ (erestr Pc :: G) b A k -> isty G A k ->
  VT (erestr Pc :: G) b A k -> VT G (toutS Pc b a) A k.
Proof.
  intros Ta Tb HA Vb. pose proof (ty_outS _ _ _ _ _ _ Ta Tb HA) as To.
  vstart. cbn [subst].
  destruct (VS_typ _ _ _ _ _ _ _ To Hw Hp V) as (T1 & T2 & T12 & _).
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp HiA) as [PA XA].
  exists PA. split; [exact XA|].
  destruct (notP_dec k) as [Hk|Hk]; [| subst k; exact (prop_tmeq0 _ _ _ _ _ _ XA T1 T2 T12)].
  pose proof (VS_restr _ _ _ _ Pc Hp V) as Vr.
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp Vr) as (Tb1 & Tb2 & Tb12 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & _). cbn [subst] in Ta1, Ta2.
  destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Ta1 Tb1 (eq_refl' _ _ _ _ Tb1)) as (O1 & E1 & _).
  destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Ta2 Tb2 Tb12) as (O2 & E2 & _).
  destruct (Vb D s s' Hw Hp Vr) as [Pb (Xb & Hbb)].
  apply (L_anti2 _ _ _ _ _ _ (subst s b) _ (subst s' b) XA).
  - unfold redTmg. splits; [eapply reds_step; [apply r_outSirr; reflexivity | apply reds_refl] | exact O1 | exact Tb1 | exact E1].
  - unfold redTmg. splits; [eapply reds_step; [apply r_outSirr; reflexivity | apply reds_refl] | exact O2 | exact Tb2 | exact E2].
  - exact (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xb XA) Hbb).
Qed.

Lemma inS_or_not (w : tm) : (exists y, w = tinS Pe y) \/ match w with tinS Q _ => Pe <> Q | _ => True end.
Proof.
  destruct w; try (right; exact I).
  match goal with |- context [tinS ?Q _] => destruct Q end; [right; discriminate | left; eexists; reflexivity].
Qed.

Lemma v_outS_e G A a b k : typ G a (text Pe k A b) (kG (lvl k)) -> typ (erestr Pe :: G) b A k -> isty G A k ->
  VT G a (text Pe k A b) (kG (lvl k)) -> VT G (toutS Pe b a) A k.
Proof.
  intros Ta Tb HA Va. pose proof (ty_outS _ _ _ _ _ _ Ta Tb HA) as To.
  vstart. cbn [subst].
  destruct (VS_typ _ _ _ _ _ _ _ To Hw Hp V) as (T1 & T2 & T12 & _).
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp HiA) as [PA XA].
  exists PA. split; [exact XA|].
  destruct (notP_dec k) as [Hk|Hk]; [| subst k; exact (prop_tmeq0 _ _ _ _ _ _ XA T1 T2 T12)].
  pose proof (VS_restr _ _ _ _ Pe Hp V) as Vr.
  destruct (VS_typ _ _ _ _ _ _ _ Tb Hw Hp Vr) as (Tb1 & Tb2 & Tb12 & _).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & _). cbn [subst kpred] in Ta1, Ta2.
  set (b1 := subst s b) in *. set (b2 := subst s' b) in *. set (x := subst s a) in *. set (x' := subst s' a) in *.
  destruct (ext_pack _ _ _ _ Hw Hp HiA Tb1) as [XE XF].
  destruct (Va D s s' Hw Hp V) as [Pe0 (Xe & Hxx)]. cbn [subst] in Xe, Hxx.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xe XE) Hxx) as H.
  pose proof (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XE H) as [hx hx'].
  cbn in H, hx'. destruct H as (_ & _ & _ & Hr). destruct (Hr I) as (_ & W2 & C).
  destruct hx' as (_ & Hr'). destruct (Hr' I) as (_ & C').
  pose proof (wren_id _ Hw) as wid.
  pose proof (XF D _ wid) as XF0. unfold extPF in XF0. rewrite ren_id in XF0.
  pose proof (L_lift _ _ _ _ _ _ _ XF0 (rank_lvl k) (le_n _) XA) as EF.
  assert (Hb1 : tmeq D (ren (fun n => n) b1) b1 (ren (fun n => n) (subst s A)) k)
    by (rewrite !ren_id; exact (eq_refl' _ _ _ _ Tb1)).
  assert (Hb2 : tmeq D (ren (fun n => n) b1) b2 (ren (fun n => n) (subst s A)) k) by (rewrite !ren_id; exact Tb12).
  assert (Tb1' : typ D b1 (ren (fun n => n) (subst s A)) k) by (rewrite ren_id; exact Tb1).
  assert (Tb2' : typ D b2 (ren (fun n => n) (subst s A)) k) by (rewrite ren_id; exact Tb2).
  pose proof (C eq_refl eq_refl D _ wid b1 Tb1' Hb1) as H1. unfold extPF in H1. rewrite !ren_id in H1.
  pose proof (C' eq_refl eq_refl D _ wid b2 Tb2' Hb2) as h2. unfold extPF in h2. rewrite !ren_id in h2.
  apply (PE_tmeq1 _ _ _ _ EF) in H1. apply (PE_tm1 _ _ _ EF) in h2.
  destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Ta2 Tb1 (eq_refl' _ _ _ _ Tb1)) as (O1 & E1 & _).
  destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Ta2 Tb2 Tb12) as (O2 & E2 & _).
  assert (E12 : tmeq D (toutS Pe b1 x') (toutS Pe b2 x') (subst s A) k).
  { eapply Typing.eq_trans; [exact E1|]. eapply Typing.eq_trans; [exact Tb12 | apply Typing.eq_sym; exact E2]. }
  assert (H2 : pTmEq PA (toutS Pe b1 x') (toutS Pe b2 x')).
  { destruct W2 as [w' [R' Hw']]. pose proof (proj1 (proj2 R')) as Tx'. pose proof (proj1 (proj2 (proj2 R'))) as Tw'.
    destruct (inS_or_not w') as [[y ->] | Hn].
    - apply (LRgl_join _ _ _ _ _ XA _ _ y).
      + eapply reds_trans; [apply reds_outS_g; [reflexivity | exact (proj1 R')]|].
        eapply reds_step; [apply r_outSbeta; reflexivity | apply reds_refl].
      + eapply reds_trans; [apply reds_outS_g; [reflexivity | exact (proj1 R')]|].
        eapply reds_step; [apply r_outSbeta; reflexivity | apply reds_refl].
      + exact (proj2 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ XA H1)).
      + exact h2.
      + exact E12.
    - destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Tw' Tb1 (eq_refl' _ _ _ _ Tb1)) as (Q1 & F1 & _).
      destruct (outS_typ' _ _ _ _ _ _ _ Hp HiA Tw' Tb2 Tb12) as (Q2 & F2 & _).
      assert (N : forall bb, neutral phc (toutS Pe bb w')) by (intros bb; split; [cbn; splits; [reflexivity | exact Hw' | exact Hn] | intros []]).
      assert (Fq : tmeq D (toutS Pe b1 w') (toutS Pe b2 w') (subst s A) k).
      { eapply Typing.eq_trans; [exact F1|]. eapply Typing.eq_trans; [exact Tb12 | apply Typing.eq_sym; exact F2]. }
      assert (Rr : forall bb, typ D (toutS Pe bb x') (subst s A) k -> typ D (toutS Pe bb w') (subst s A) k ->
                     tmeq D (toutS Pe bb x') (toutS Pe bb w') (subst s A) k ->
                     redTmg phc D (toutS Pe bb x') (toutS Pe bb w') (subst s A) k).
      { intros bb Ha1 Ha2 Ha3. unfold redTmg. splits; [apply reds_outS_g; [reflexivity | exact (proj1 R')] | assumption ..]. }
      apply (L_anti2 _ _ _ _ _ _ _ _ _ XA (Rr b1 O1 Q1 (Typing.eq_trans _ _ _ _ _ _ E1 (Typing.eq_sym _ _ _ _ _ F1)))
               (Rr b2 O2 Q2 (Typing.eq_trans _ _ _ _ _ _ E2 (Typing.eq_sym _ _ _ _ _ F2)))).
      exact (proj2 (LRgl_reflect _ _ _ _ _ XA) _ _ Q1 Q2 (N b1) (N b2) Fq). }
  exact (L_trans _ _ _ _ _ _ _ _ XA H1 H2).
Qed.
