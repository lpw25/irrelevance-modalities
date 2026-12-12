(** * The phase-0 relation: weakening (milestone 2b).

    Helpers on class-wise typing ([TypC], [TmC]), the components of the
    canonical types (from [gen2]), injectivity in the form used below,
    and Kripke monotonicity of packs ([LR_wk], [R_wk]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CTy RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDNfLGen2 RDNfLRel.

(** ** Class-wise typing *)

Lemma TypC_of D t A k : typ D t A k -> TypC D t A k.
Proof. intros H. exists k. split; [apply samecls_refl | exact H]. Qed.

Lemma TypC_exact D t A k k' : TypC D t A k -> samecls k k' -> isty D A k' -> typ D t A k'.
Proof.
  intros (k0 & Hs & H) Hs' HA. apply (typ_tyeqk D t A A k0 k'); [eapply samecls_trans; eassumption | exact H | | exact HA].
  apply (tyeqk_samecls _ _ _ k'); [apply samecls_sym; eapply samecls_trans; eassumption | apply tyeqk_refl, HA].
Qed.

Lemma TypC_conv D t A B k : TypC D t A k -> tyeqk D A B k -> isty D B k -> TypC D t B k.
Proof.
  intros (k0 & Hs & H) E HB. apply TypC_of. eapply typ_tyeqk; [exact Hs | exact H | | exact HB].
  eapply tyeqk_samecls; [apply samecls_sym; exact Hs | exact E].
Qed.

Lemma TmC_of D t u A k : tmeq D t u A k -> TmC D t u A k.
Proof. intros H. exists k. split; [apply samecls_refl | exact H]. Qed.

Lemma TmC_exact D t u A k k' : TmC D t u A k -> samecls k k' -> isty D A k' -> tmeq D t u A k'.
Proof.
  intros (k0 & Hs & H) Hs' HA. apply (tmeq_tyeqk D t u A A k0 k'); [eapply samecls_trans; eassumption | exact H | | exact HA].
  apply (tyeqk_samecls _ _ _ k'); [apply samecls_sym; eapply samecls_trans; eassumption | apply tyeqk_refl, HA].
Qed.

Lemma TmC_conv D t u A B k : TmC D t u A k -> tyeqk D A B k -> isty D B k -> TmC D t u B k.
Proof.
  intros (k0 & Hs & H) E HB. apply TmC_of. eapply tmeq_tyeqk; [exact Hs | exact H | | exact HB].
  eapply tyeqk_samecls; [apply samecls_sym; exact Hs | exact E].
Qed.

Lemma TmC_sym D t u A k : TmC D t u A k -> TmC D u t A k.
Proof. intros (k0 & Hs & H). exists k0. split; [exact Hs | apply eq_sym, H]. Qed.

Lemma TmC_trans D t u v A k : TmC D t u A k -> TmC D u v A k -> TmC D t v A k.
Proof.
  intros (k1 & H1 & E1) (k2 & H2 & E2). exists k1. split; [exact H1 |].
  eapply eq_trans; [exact E1 |].
  apply (TmC_exact D u v A k k1); [exists k2; split; assumption | apply samecls_sym, H1 | exact (tmeq_isty _ _ _ _ _ E1)].
Qed.

Lemma TmC_refl D t A k : TypC D t A k -> TmC D t t A k.
Proof. intros (k0 & Hs & H). exists k0. split; [exact Hs | apply eq_refl', H]. Qed.

Lemma TmC_typ_l D t u A k : TmC D t u A k -> TypC D t A k.
Proof. intros (k0 & Hs & H). exists k0. split; [exact Hs | exact (tmeq_typ_l _ _ _ _ _ H)]. Qed.

Lemma TmC_typ_r D t u A k : TmC D t u A k -> TypC D u A k.
Proof. intros (k0 & Hs & H). exists k0. split; [exact Hs | exact (tmeq_typ_r _ _ _ _ _ H)]. Qed.

Lemma TypC_cls D t A k k' : samecls k k' -> TypC D t A k -> TypC D t A k'.
Proof. intros Hs (k0 & H0 & H). exists k0. split; [eapply samecls_trans; eassumption | exact H]. Qed.

Lemma TmC_cls D t u A k k' : samecls k k' -> TmC D t u A k -> TmC D t u A k'.
Proof. intros Hs (k0 & H0 & H). exists k0. split; [eapply samecls_trans; eassumption | exact H]. Qed.

Lemma tyeqk_of_tmeq D A B k : tmeq D A B (tsort k) (usort k) -> tyeqk D A B k.
Proof. intros E. apply (tyeqk_of _ _ _ k); [apply samecls_refl | apply tyeq_decode, E]. Qed.

(** ** Worlds *)

Lemma Wr_W D' r D : Wr D' r D -> W D'.
Proof. intros [w n]. split; [exact (wren_wf _ _ _ w) | exact n]. Qed.

Lemma Wr_comp D'' r' D' r D : Wr D'' r' D' -> Wr D' r D -> Wr D'' (fun n => r' (r n)) D.
Proof. intros [w1 n1] [w2 _]. split; [exact (wren_comp _ _ _ _ _ w1 w2) | exact n1]. Qed.

Lemma Wr_id D : W D -> Wr D (fun n => n) D.
Proof. intros [w n]. split; [apply wren_id, w | exact n]. Qed.

Lemma ren_upr_comp r' r t : ren (upr r') (ren (upr r) t) = ren (upr (fun n => r' (r n))) t.
Proof. rewrite ren_ren. apply ren_ext. intros n. apply upr_comp. Qed.

Lemma ren_id' t : ren (fun n => n) t = t.
Proof. apply ren_id. Qed.

(** ** Renaming of the parts of packs *)

Lemma TypC_ren D t A k D' r : TypC D t A k -> wren D' r D -> TypC D' (ren r t) (ren r A) k.
Proof. intros (k0 & Hs & H) w. exists k0. split; [exact Hs | exact (ren_typ _ _ _ _ _ _ H w)]. Qed.

Lemma TmC_ren D t u A k D' r : TmC D t u A k -> wren D' r D -> TmC D' (ren r t) (ren r u) (ren r A) k.
Proof. intros (k0 & Hs & H) w. exists k0. split; [exact Hs | exact (ren_tmeq _ _ _ _ _ _ _ H w)]. Qed.

Lemma tyeqk_ren D A B k D' r : tyeqk D A B k -> wren D' r D -> tyeqk D' (ren r A) (ren r B) k.
Proof. intros H w. exact (tyeqk_renc _ _ _ _ _ _ H (wren_wrenc _ _ _ w)). Qed.

Lemma NeS_ren D t N k D' r : NeS D t N k -> wren D' r D -> NeS D' (ren r t) (ren r N) k.
Proof.
  intros (n & T & kn & Hn & Hs & HT & MT & E & Mn & Et) w.
  exists (ren r n), (ren r T), kn. repeat split; try assumption.
  - exact (proj2 (nfLx_ren True) _ _ _ _ Hn _ _ w).
  - exact (HN_ren _ _ _ HT _ _ w).
  - apply mlttS_ren, MT.
  - exact (tyeqk_ren _ _ _ _ _ _ E w).
  - apply mlttS_ren, Mn.
  - exact (TmC_ren _ _ _ _ _ _ _ Et w).
Qed.

Lemma NTup_ren D N k D' r : NTup D N k -> wren D' r D -> NTup D' (ren r N) k.
Proof.
  intros [M H] w. split; [apply mlttS_ren, M |]. intros j kN H1 H2.
  exact (proj1 (nfLx_ren True) _ _ _ _ (H j kN H1 H2) _ _ w).
Qed.

Lemma NT_ren D N k D' r : NT D N k -> wren D' r D -> NT D' (ren r N) k.
Proof. intros [H M] w. split; [exact (proj1 (nfLx_ren True) _ _ _ _ H _ _ w) | apply mlttS_ren, M]. Qed.

(** ** Components of canonical types *)

Lemma isty_CT D X k : isty D X k -> mhead X -> exists U kU, CT D X U kU /\ samecls kU (usort k) /\ tsubc D (usort k) U (tsort k).
Proof. intros H Hm. exact (gen2 _ _ _ _ (isty_code _ _ _ H) Hm). Qed.

Lemma comps_pi D kA kB F B k : isty D (tpi kA kB F B) k ->
  typ D F (tsort kA) (usort kA) /\ typ (evar F kA :: D) B (tsort kB) (usort kB).
Proof. intros H. destruct (isty_CT _ _ _ H Logic.I) as (U & kU & (_ & _ & h1 & h2) & _). split; assumption. Qed.

Lemma comps_sig D kA kB F B k : isty D (tsig kA kB F B) k ->
  typ D F (tsort kA) (usort kA) /\ typ (evar F kA :: D) B (tsort kB) (usort kB).
Proof. intros H. destruct (isty_CT _ _ _ H Logic.I) as (U & kU & (_ & _ & h1 & h2) & _). split; assumption. Qed.

Lemma comps_sum D k0 A1 A2 k : isty D (tsum k0 A1 A2) k ->
  sumsort k0 /\ typ D A1 (tsort k0) (usort k0) /\ typ D A2 (tsort k0) (usort k0).
Proof. intros H. destruct (isty_CT _ _ _ H Logic.I) as (U & kU & (_ & _ & h0 & h1 & h2) & _). auto. Qed.

Lemma comps_id D kA A0 a b k : isty D (tid kA A0 a b) k ->
  typ D A0 (tsort kA) (usort kA) /\ typ D a A0 kA /\ typ D b A0 kA.
Proof. intros H. destruct (isty_CT _ _ _ H Logic.I) as (U & kU & (_ & _ & h0 & h1 & h2) & _). auto. Qed.

Lemma isty_pi_comp D kA kB F B k : isty D (tpi kA kB F B) k -> isty D (tpi kA kB F B) (kpi kA kB).
Proof. intros H. destruct (comps_pi _ _ _ _ _ _ H) as [h1 h2]. apply isty_pi_c; apply decode; assumption. Qed.

Lemma isty_sig_comp D kA kB F B k : isty D (tsig kA kB F B) k -> isty D (tsig kA kB F B) (ksig kA kB).
Proof. intros H. destruct (comps_sig _ _ _ _ _ _ H) as [h1 h2]. apply isty_sig_c; apply decode; assumption. Qed.

(** ** Weakening of packs *)

Section Wk.
Variable l : nat.
Variable rec : nat -> ctx -> tm -> kind -> (tm -> Prop) -> Prop.
Hypothesis Hrec : forall m D N k P, rec m D N k P -> forall D' r, Wr D' r D -> exists Q, rec m D' (ren r N) k Q.

Lemma LR_wk : forall D N k P, LR l rec D N k P -> forall D' r, Wr D' r D ->
  exists Q, LR l rec D' (ren r N) k Q /\ forall t, P t -> Q (ren r t).
Proof.
  apply (LR_ind' l rec (fun D N k P => forall D' r, Wr D' r D ->
           exists Q, LR l rec D' (ren r N) k Q /\ forall t, P t -> Q (ren r t))); intros.
  - (* prop *)
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    eexists. split; [eapply LRprop; [exact W' | eapply ren_isty; eassumption | intros; reflexivity] |].
    intros t Ht. apply H1 in Ht as [h1 h2]. split; [exact (ren_typ _ _ _ _ _ _ h1 w) | apply mlttS_ren, h2].
  - (* universe *)
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    eexists. split; [eapply LRU; [exact W' | eassumption | eassumption | intros; reflexivity] |].
    intros t Ht. apply H2 in Ht as (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
    destruct (Hrec _ _ _ _ _ h6 _ _ wr) as [Q' HQ].
    split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 |]].
    exists (ren r N'), k'', Q'. split; [exact h3 | split; [exact (NTup_ren _ _ _ _ _ h4 w) |]].
    split; [exact (TmC_ren _ _ _ _ _ _ _ h5 w) | exact HQ].
  - (* neutral *)
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    eexists. split.
    + eapply LRne; [exact W' | eassumption | eapply ren_isty; eassumption
                   | exact (proj2 (nfLx_ren True) _ _ _ _ H2 _ _ w) | eassumption | apply mlttS_ren; eassumption
                   | intros; reflexivity].
    + intros t Ht. apply H5 in Ht as (h1 & h2 & h3).
      split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 | exact (NeS_ren _ _ _ _ _ _ h3 w)]].
  - (* unit *)
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    eexists. split; [eapply LRunitT; [exact W' | eassumption | intros; reflexivity] |].
    intros t Ht. apply H1 in Ht as (h1 & h2).
    split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | apply mlttS_ren, h2].
  - (* Π *)
    rename H8 into PE. rename D' into D1. rename r into r1.
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    exists (Ppi D1 (ren r1 (tpi kA kB F B)) k kB (fun D'' r' => PF D'' (fun n => r' (r1 n)))
                                              (fun D'' r' => PG D'' (fun n => r' (r1 n)))).
    split.
    + cbn [ren]. eapply LRpi; [exact W' | eassumption | eassumption
                               | exact (ren_isty _ _ _ _ _ H2 w) | exact (HN_ren _ _ _ H3 _ _ w)
                               | apply mlttS_ren; eassumption | apply mlttS_ren; eassumption | | | intros; reflexivity].
      * intros D'' r' w'. rewrite ren_ren. exact (proj1 (H6 _ _ (Wr_comp _ _ _ _ _ w' wr))).
      * intros D'' r' a w' h. destruct (H7 _ _ a (Wr_comp _ _ _ _ _ w' wr) h) as (NB & n1 & e1 & L1 & _).
        exists NB. rewrite ren_upr_comp. auto.
    + intros t Ht. apply PE in Ht as (h1 & h2 & h3). cbn [Ppi].
      split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 |]].
      intros D'' r' a w' h. rewrite ren_ren. exact (h3 _ _ a (Wr_comp _ _ _ _ _ w' wr) h).
  - (* Σ *)
    rename H8 into PE. rename D' into D1. rename r into r1.
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    exists (Psig D1 (ren r1 (tsig kA kB F B)) k kA kB (fun D'' r' => PF D'' (fun n => r' (r1 n)))
                                              (fun D'' r' => PG D'' (fun n => r' (r1 n)))).
    split.
    + cbn [ren]. eapply LRsig; [exact W' | eassumption | eassumption
                               | exact (ren_isty _ _ _ _ _ H2 w) | exact (HN_ren _ _ _ H3 _ _ w)
                               | apply mlttS_ren; eassumption | apply mlttS_ren; eassumption | | | intros; reflexivity].
      * intros D'' r' w'. rewrite ren_ren. exact (proj1 (H6 _ _ (Wr_comp _ _ _ _ _ w' wr))).
      * intros D'' r' a w' h. destruct (H7 _ _ a (Wr_comp _ _ _ _ _ w' wr) h) as (NB & n1 & e1 & L1 & _).
        exists NB. rewrite ren_upr_comp. auto.
    + intros t Ht. apply PE in Ht as (h1 & h2 & h3). cbn [Psig].
      split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 |]].
      intros D'' r' w'. rewrite ren_ren. exact (h3 _ _ (Wr_comp _ _ _ _ _ w' wr)).
  - (* sum *)
    rename D' into D1. rename r into r1.
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    destruct (H8 _ _ wr) as (Q1 & L1 & M1). destruct (H10 _ _ wr) as (Q2 & L2 & M2).
    exists (Psum D1 (ren r1 (tsum k0 A1 A2)) k k0 Q1 Q2). split.
    + cbn [ren]. eapply LRsum; [exact W' | eassumption | eassumption | eassumption
                               | exact (ren_isty _ _ _ _ _ H3 w) | exact (HN_ren _ _ _ H4 _ _ w)
                               | apply mlttS_ren; eassumption | apply mlttS_ren; eassumption
                               | exact L1 | exact L2 | intros; reflexivity].
    + intros t Ht. apply H11 in Ht as (h1 & h2 & h3). cbn [Psum].
      split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 |]].
      destruct h3 as [(a & Pa & E) | [(b & Pb & E) | Ne]].
      * left. exists (ren r1 a). split; [apply M1, Pa | exact (TmC_ren _ _ _ _ _ _ _ E w)].
      * right; left. exists (ren r1 b). split; [apply M2, Pb | exact (TmC_ren _ _ _ _ _ _ _ E w)].
      * right; right. exact (NeS_ren _ _ _ _ _ _ Ne w).
  - (* Id *)
    rename D' into D1. rename r into r1.
    match goal with w0 : Wr _ _ _ |- _ => pose proof (Wr_W _ _ _ w0) as W'; pose proof w0 as wr; pose proof (proj1 w0) as w end.
    destruct (H8 _ _ wr) as (QA & LA & MA).
    exists (Pid D1 (ren r1 (tid kA A0 a b)) k kA QA). split.
    + cbn [ren]. eapply LRid; [exact W' | eassumption | eassumption
                              | exact (ren_isty _ _ _ _ _ H2 w) | exact (HN_ren _ _ _ H3 _ _ w)
                              | apply mlttS_ren; eassumption | apply mlttS_ren; eassumption
                              | apply mlttS_ren; eassumption | exact LA | apply MA; assumption
                              | apply MA; assumption | intros; reflexivity].
    + intros t Ht. apply H11 in Ht as (h1 & h2 & h3). cbn [Pid].
      split; [exact (TypC_ren _ _ _ _ _ _ h1 w) | split; [apply mlttS_ren, h2 |]].
      destruct h3 as [(x & Px & E) | Ne].
      * left. exists (ren r1 x). split; [apply MA, Px | exact (TmC_ren _ _ _ _ _ _ _ E w)].
      * right. exact (NeS_ren _ _ _ _ _ _ Ne w).
Qed.
End Wk.

Lemma Rb_lt l : forall m D N k P, Rb l m D N k P -> m < l.
Proof.
  induction l as [|l IH]; intros m D N k P H; [destruct H |]. cbn in H.
  destruct (Nat.eqb m l) eqn:E; [apply Nat.eqb_eq in E; lia |]. apply IH in H. lia.
Qed.

Lemma R_wk l : forall D N k P, R l D N k P -> forall D' r, Wr D' r D ->
  exists Q, R l D' (ren r N) k Q /\ forall t, P t -> Q (ren r t).
Proof.
  induction l as [l IH] using lt_wf_ind. intros D N k P H D' r w.
  eapply (LR_wk l (Rb l)); [| exact H | exact w].
  intros m D0 N0 k0 P0 H0 D1 r1 w1.
  pose proof (Rb_lt _ _ _ _ _ _ H0) as Hm.
  apply (Rb_spec l m Hm) in H0. destruct (IH m Hm _ _ _ _ H0 _ _ w1) as (Q & HQ & _).
  exists Q. apply (Rb_spec l m Hm). exact HQ.
Qed.

Print Assumptions R_wk.
