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
