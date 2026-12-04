(** * Fundamental lemma at phase c: modalities and extension types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgFwd NLRgPack NLRgSum
  NCValid NCFund1 NCAux NCMisc.

Lemma VS_restr D s s' G P : haspred D Pe -> VS D s s' G -> VS D s s' (erestr P :: G).
Proof. intros Hp V. split; [exact V | apply haspred_any_g; exact Hp]. Qed.

(** ** Open modalities *)

Lemma open_pack D P k A PA : wf D -> haspred D Pe -> notP k -> L (rank k) D A k PA ->
  L (rank k) D (topen P k A) k (openPackg phc D (topen P k A) k PA k P A).
Proof.
  intros Hw Hp Hk XA. destruct (LRgl_wf _ _ _ _ _ XA) as (_ & _ & HiA). apply LRgl_recg.
  apply LRgopen; try assumption; [| apply kle_refl | apply LRgl_recg; exact XA].
  apply redTy_refl_g. apply decode, ty_openform. apply ty_wkr. apply isty_code_e; assumption.
Qed.

Lemma unbox_red D P a A k : haspred D Pe -> typ D a A k ->
  redTmg phc D (tunbox P (tbox P a)) a A k.
Proof.
  intros Hp Ha. pose proof (typ_isty_e _ _ _ _ Hp Ha) as HiA. unfold redTmg. splits.
  - eapply reds_step; [apply r_unboxbeta | apply reds_refl].
  - apply ty_unbox; [apply ty_box, ty_wkr, Ha | apply haspred_any_g, Hp | exact HiA].
  - exact Ha.
  - apply open_beta; [exact Ha | apply haspred_any_g, Hp].
Qed.

Lemma v_box G P a A k : typ (erestr P :: G) a A k -> VT (erestr P :: G) a A k ->
  VT G (tbox P a) (topen P k A) k.
Proof.
  intros Ta Va. vstart. cbn [subst].
  pose proof (VS_restr _ _ _ _ P Hp V) as Vr.
  destruct (Va D s s' Hw Hp Vr) as [PA (XA & Haa)].
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp Vr) as (Ta1 & Ta2 & Ta12 & _).
  pose proof (ty_box _ P _ _ _ (ty_wkr _ P _ _ _ Ta1)) as T1.
  pose proof (ty_box _ P _ _ _ (ty_wkr _ P _ _ _ Ta2)) as T2.
  pose proof (cong_box _ P _ _ _ _ (eq_wkr _ P _ _ _ _ Ta12)) as T12.
  destruct (notP_dec k) as [Hk|Hk].
  2: { subst k. destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kP) _ _ _ (le_n _) Hw Hp
                            (typ_isty_e _ _ _ _ Hp T1)) as [P0 X0].
       exists P0. split; [exact X0 | exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12)]. }
  exists (openPackg phc D (topen P k (subst s A)) k PA k P (subst s A)). split; [apply open_pack; assumption|].
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  splits; [exists (tbox P (subst s a)); split; [apply redTm0_refl; exact T1 | exact I]
          | exists (tbox P (subst s' a)); split; [apply redTm0_refl; exact T2 | exact I] |].
  intros _ _. exact (L_anti2 _ _ _ _ _ _ _ _ _ XA (unbox_red _ _ _ _ _ Hp Ta1)
                       (redTm0_conv _ _ _ _ _ _ (unbox_red _ _ _ _ _ Hp Ta2) (tyeq_refl _ _ _ (typ_isty_e _ _ _ _ Hp Ta1))) Haa).
Qed.

Lemma v_unbox G P a A k : holds phc P = true -> typ G a (topen P k A) k -> isty G A k ->
  VT G a (topen P k A) k -> VT G (tunbox P a) A k.
Proof.
  intros HP Ta HA Va. vstart. cbn [subst].
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp V) as (Ta1 & Ta2 & Ta12 & _). cbn [subst] in Ta1, Ta2, Ta12.
  pose proof (ty_unbox _ _ _ _ _ Ta1 (haspred_any_g _ _ Hp) HiA) as T1.
  pose proof (ty_unbox _ _ _ _ _ Ta2 (haspred_any_g _ _ Hp) HiA) as T2.
  pose proof (cong_unbox _ _ _ _ _ _ Ta12 (haspred_any_g _ _ Hp) HiA) as T12.
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp HiA) as [PA XA].
  exists PA. split; [exact XA|].
  destruct (notP_dec k) as [Hk|Hk]; [| subst k; exact (prop_tmeq0 _ _ _ _ _ _ XA T1 T2 T12)].
  destruct (Va D s s' Hw Hp V) as [Po (Xo & Hoo)]. cbn [subst] in Xo, Hoo.
  pose proof (PE_tmeq1 _ _ _ _ (LRgl_irrel _ _ _ _ _ _ Xo (open_pack _ P _ _ _ Hw Hp Hk XA)) Hoo) as H.
  cbn in H. destruct H as (_ & _ & _ & H). exact (proj2 (proj2 (H Hk)) HP eq_refl).
Qed.

(** ** Closed modalities *)

Lemma closed_pack D k A PA : wf D -> haspred D Pe -> L (rank (kG (lvl k))) D A k PA -> rank k <= rank (kG (lvl k)) ->
  L (rank (kG (lvl k))) D (tclosed Pe k A) (kG (lvl k)) (closedPackg phc D (tclosed Pe k A) (kG (lvl k)) PA k Pe A).
Proof.
  intros Hw Hp XA _. destruct (LRgl_wf _ _ _ _ _ XA) as (_ & _ & HiA). apply LRgl_recg.
  apply LRgclosed; first [assumption | exact I | apply kle_refl | (apply LRgl_recg; exact XA)
    | (apply redTy_refl_g; apply decode, (ty_closedform _ Pe); apply isty_code_e; assumption)].
Qed.

Lemma rank_lvl k : rank k <= rank (kG (lvl k)).
Proof. destruct k; cbn; lia. Qed.

Lemma v_cbox G P a A k : typ G a A k -> VT G a A k -> VT G (tcbox P a) (tclosed P k A) (kpred P (lvl k)).
Proof.
  intros Ta Va. destruct P; [apply v_prop, ty_cbox, Ta|].
  vstart. cbn [subst kpred].
  destruct (VS_typ _ _ _ _ _ _ _ (ty_cbox _ Pe _ _ _ Ta) Hw Hp V) as (T1 & T2 & T12 & _).
  destruct (Va D s s' Hw Hp V) as [PA (XA & Haa)].
  destruct (LRl_up_g (rank k) (rank (kG (lvl k))) _ _ _ _ (le_n _) (rank_lvl k) XA) as [PA' [XA' EA]].
  exists (closedPackg phc D (tclosed Pe k (subst s A)) (kG (lvl k)) PA' k Pe (subst s A)).
  split; [apply closed_pack; [assumption | assumption | exact XA' | apply rank_lvl]|].
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  exists (tcbox Pe (subst s a)), (tcbox Pe (subst s' a)).
  splits; [apply redTm0_refl; exact T1 | apply redTm0_refl; exact T2 |].
  left. exists (subst s a), (subst s' a). splits; [reflexivity | reflexivity | exact (PE_tmeq1 _ _ _ _ EA Haa)].
Qed.
