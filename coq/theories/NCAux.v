(** * Layer 0: helpers for the fundamental lemma. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1.

(** ** Canonical packs from packability *)

Lemma canon0 l E X k : rank k <= l -> wf E -> haspred E Pe -> isty E X k ->
  LRg phc False l (recg (ph:=phc) (fi:=False) l) E X k (canong (ph:=phc) (fi:=False) l (recg (ph:=phc) (fi:=False) l) E X k) /\
  (forall Y, isty E Y k -> tyeq E X Y k -> pEq (canong (ph:=phc) (fi:=False) l (recg (ph:=phc) (fi:=False) l) E X k) Y).
Proof. intros Hl Hw Hp Hi. exact (GP_canon _ _ _ _ (packable (ph:=phc) (fi:=False) l E X k Hl Hw Hp Hi)). Qed.

Lemma canon0_L l E X k : rank k <= l -> wf E -> haspred E Pe -> isty E X k ->
  L l E X k (canong (ph:=phc) (fi:=False) l (recg (ph:=phc) (fi:=False) l) E X k).
Proof. intros. apply LRgl_recg. apply canon0; assumption. Qed.

(** ** Irrelevant sorts *)

Lemma prop_tmeq0 l D A P t u : L l D A kP P -> typ D t A kP -> typ D u A kP -> tmeq D t u A kP -> pTmEq P t u.
Proof.
  intros X Ht Hu Htu. destruct (LRgl_wf _ _ _ _ _ X) as (Hw & Hp & Hi).
  assert (Y : L l D A kP (propPack D A kP)) by (apply LRgl_recg; apply LRgprop; assumption).
  apply (LRgl_irrel _ _ _ _ _ _ Y X). cbn. unfold irrTmEq. splits; assumption.
Qed.

(** ** Typing under a binder, from layer e *)

Lemma VS_body_typ G A kA b B kB D s s' : typ (evar A kA :: G) b B kB -> wf D -> haspred D Pe -> VS D s s' G ->
  isty D (subst s A) kA /\
  typ (evar (subst s A) kA :: D) (subst (ups s) b) (subst (ups s) B) kB /\
  isty (evar (subst s A) kA :: D) (subst (ups s) B) kB.
Proof.
  intros Hb Hw Hp V. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ Hb)) as [HG HA].
  pose proof (VSubEq_refl_l _ _ _ _ (VS_e _ _ _ _ HG Hw Hp V)) as Ve.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ (proj1 (proj2 fundamental) _ _ _ HA) Hw Hp Ve HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Hb _ _ _ Hw1 Hp1 W) as [P (X & _ & H)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [H1 _].
  splits; [exact HiA | eapply LRl_escTm; eassumption | exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X)))].
Qed.

Lemma VS_body_isty G A kA B kB D s s' : isty (evar A kA :: G) B kB -> wf D -> haspred D Pe -> VS D s s' G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) kB.
Proof.
  intros HB Hw Hp V. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [HG HA].
  pose proof (VSubEq_refl_l _ _ _ _ (VS_e _ _ _ _ HG Hw Hp V)) as Ve.
  destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (HiA & _).
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ (proj1 (proj2 fundamental) _ _ _ HA) Hw Hp Ve HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (proj1 (proj2 fundamental) _ _ _ HB _ _ _ Hw1 Hp1 W) as [P (X & _)].
  split; [exact HiA | exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X)))].
Qed.

(** ** Packs at equal types *)

Lemma L_conv l D A B k P Q t u : L l D A k P -> L l D B k Q -> rank k <= l -> tyeq D A B k ->
  pTmEq P t u -> pTmEq Q t u.
Proof. intros X Y Hl E H. apply (LRl_conv_g _ _ _ _ _ _ _ X Y (LRgl_pEq _ _ _ _ _ _ X Hl E)). exact H. Qed.

Lemma L_sym l D A k P t u : L l D A k P -> pTmEq P t u -> pTmEq P u t.
Proof. apply LRl_tmsym_g. Qed.

Lemma L_trans l D A k P t u v : L l D A k P -> pTmEq P t u -> pTmEq P u v -> pTmEq P t v.
Proof. apply LRl_tmtrans_g. Qed.

(** Anti-reduction on both sides. *)
Lemma L_anti2 l D A k P t t' u u' : L l D A k P -> redTmg phc D t t' A k -> redTmg phc D u u' A k ->
  pTmEq P t' u' -> pTmEq P t u.
Proof.
  intros X Rt Ru H. destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [h1 h2].
  pose proof (LRgl_anti _ _ _ _ _ X) as AR.
  destruct (AR _ _ Rt h1) as [_ H1]. destruct (AR _ _ Ru h2) as [_ H2].
  exact (L_trans _ _ _ _ _ _ _ _ X H1 (L_trans _ _ _ _ _ _ _ _ X H (L_sym _ _ _ _ _ _ _ X H2))).
Qed.

Lemma redTm0_refl D t A k : typ D t A k -> redTmg phc D t t A k.
Proof. intros H. unfold redTmg. splits; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

Lemma redTm0_conv D t u A B k : redTmg phc D t u A k -> tyeq D A B k -> redTmg phc D t u B k.
Proof.
  intros (R & H1 & H2 & H3) E. unfold redTmg. splits; [exact R | eapply ty_conv; eassumption
    | eapply ty_conv; eassumption | eapply eq_conv; eassumption].
Qed.

Notation C0 l := (canong (ph:=phc) (fi:=False) l (recg (ph:=phc) (fi:=False) l)).

(** Packs at different levels. *)
Lemma L_lift l1 l2 D X k P Q : L l1 D X k P -> rank k <= l1 -> rank k <= l2 -> L l2 D X k Q -> PackEq P Q.
Proof.
  intros X1 H1 H2 X2. destruct (LRl_up_g _ _ _ _ _ _ H1 H2 X1) as [P' [X' E]].
  exact (PackEq_trans _ _ _ E (LRgl_irrel _ _ _ _ _ _ X' X2)).
Qed.

(** Instances of a family at equal arguments are equal types (layer e). *)
Lemma e_inst_tyeq D A k B k' a b : haspred D Pe -> isty (evar A k :: D) B k' -> tmeq D a b A k ->
  tyeq D (inst1 B a) (inst1 B b) k'.
Proof.
  intros Hp HB Hab. pose proof (tmeq_wf _ _ _ _ _ Hab) as Hw.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  destruct (e_ty _ _ _ Hp HA) as [PA XA].
  pose proof (e_tmeq _ _ _ _ _ _ _ XA (le_n _) Hab) as hab.
  assert (XA' : LRl (rank k) D (subst tvar A) k PA) by (rewrite subst_id; exact XA).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ (VSubEq_id _ Hw Hp) XA' XA' (LRl_tyrefl _ _ _ _ _ XA') hab) as V1.
  destruct (proj1 (proj2 fundamental) _ _ _ HB D _ _ Hw Hp V1) as [P (X & E)].
  exact (LRl_escEq _ _ _ _ _ _ X E).
Qed.

Lemma VS_refl_r G D s s' : wf G -> wf D -> haspred D Pe -> VS D s s' G -> VS D s' s' G.
Proof.
  intros HG Hw Hp. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct (wf_inv_var _ _ _ HG) as [HG' HA]. destruct V as [V [P (X & H)]].
    split; [exact (IH HG' _ _ V)|].
    destruct (VS_isty _ _ _ _ _ _ HA Hw Hp V) as (_ & Hi' & E).
    destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp Hi') as [P' X'].
    exists P'. split; [exact X'|].
    pose proof (L_conv _ _ _ _ _ _ _ _ _ X X' (le_n _) E H) as H'.
    exact (L_trans _ _ _ _ _ _ _ _ X' (L_sym _ _ _ _ _ _ _ X' H') H').
  - destruct V as [V Hq]. split; [exact (IH (wf_inv_restr _ _ HG) _ _ V) | exact Hq].
Qed.

(** Typing presupposes a well-formed type, at [¶e] (layer e). *)
Lemma typ_isty_e D t A k : haspred D Pe -> typ D t A k -> isty D A k.
Proof.
  intros Hp Ht. destruct (reducible _ _ _ _ Hp Ht) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

(** A pack at the substituted type of a typed term. *)
Lemma VS_typ_pack G t A k D s s' : typ G t A k -> wf D -> haspred D Pe -> VS D s s' G ->
  exists P, L (rank k) D (subst s A) k P.
Proof.
  intros Ht Hw Hp V. destruct (VS_typ _ _ _ _ _ _ _ Ht Hw Hp V) as (T1 & _).
  exact (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp (typ_isty_e _ _ _ _ Hp T1)).
Qed.

(** Validity at an irrelevant sort is typing. *)
Lemma v_prop G t A : typ G t A kP -> VT G t A kP.
Proof.
  intros Ht. vstart. destruct (VS_typ_pack _ _ _ _ _ _ _ Ht Hw Hp V) as [P X].
  destruct (VS_typ _ _ _ _ _ _ _ Ht Hw Hp V) as (T1 & T2 & T12 & _).
  exists P. split; [exact X | exact (prop_tmeq0 _ _ _ _ _ _ X T1 T2 T12)].
Qed.

(** Neutral terms at their own substitutions. *)
Lemma v_neutral G t A k : typ G t A k ->
  (forall s, neutral phc (subst s t)) -> VT G t A k.
Proof.
  intros Ht Hn. vstart. destruct (VS_typ_pack _ _ _ _ _ _ _ Ht Hw Hp V) as [P X].
  destruct (VS_typ _ _ _ _ _ _ _ Ht Hw Hp V) as (T1 & T2 & T12 & _).
  exists P. split; [exact X|]. exact (proj2 (LRgl_reflect _ _ _ _ _ X) _ _ T1 T2 (Hn s) (Hn s') T12).
Qed.

(** Declarative facts of an equation at a substitution, from layer e. *)
Lemma VS_tmeq G t u A k D s s' : tmeq G t u A k -> wf D -> haspred D Pe -> VS D s s' G ->
  tmeq D (subst s t) (subst s u) (subst s A) k /\ typ D (subst s u) (subst s A) k.
Proof.
  intros Htu Hw Hp V. pose proof (VSubEq_refl_l _ _ _ _ (VS_e _ _ _ _ (tmeq_wf _ _ _ _ _ Htu) Hw Hp V)) as Ve.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ Htu D _ _ Hw Hp Ve) as [P (X & _ & H)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [_ H2].
  split; [eapply LRl_escTmEq; eassumption | eapply LRl_escTm; eassumption].
Qed.
