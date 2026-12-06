(** * Basic properties of the layer-e relation: escape and irrelevance. *)

From Coq Require Import List Arith Lia Setoid.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift NLRe MLRe NNfE NNfEAux MNf.

Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Normal forms are unique. *)

Lemma reds_whnf_det2 ph t w w' : reds ph t w -> whnf ph w -> reds ph t w' -> whnf ph w' -> w = w'.
Proof.
  intros H; revert w'; induction H; intros w' Hw H' Hw'.
  - destruct H'; [reflexivity | exfalso; eapply whnf_no_red; eassumption].
  - destruct H'.
    + exfalso; eapply whnf_no_red; eassumption.
    + assert (u = u0) by (eapply red_det; eassumption). subst. auto.
Qed.

Lemma redTy_det2 G A W W' k k' : redTy G A W k -> whnf phe W -> redTy G A W' k' -> whnf phe W' -> W = W'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det2; eassumption. Qed.

(** ** Packs *)

Lemma PackEq_refl2 P : PackEq P P.
Proof. repeat split; auto. Qed.

Lemma PackEq_sym2 P P' : PackEq P P' -> PackEq P' P.
Proof. intros (H1 & H2 & H3); repeat split; intros; [apply H1|apply H1|apply H2|apply H2|apply H3|apply H3]; assumption. Qed.

Lemma PackEq_trans2 P P' P'' : PackEq P P' -> PackEq P' P'' -> PackEq P P''.
Proof.
  intros (H1 & H2 & H3) (H1' & H2' & H3'); repeat split; intros.
  - apply H1', H1; assumption.
  - apply H1, H1'; assumption.
  - apply H2', H2; assumption.
  - apply H2, H2'; assumption.
  - apply H3', H3; assumption.
  - apply H3, H3'; assumption.
Qed.

Lemma PE_eq12 P Q B : PackEq P Q -> pEq P B -> pEq Q B. Proof. intros E; apply E. Qed.
Lemma PE_eq22 P Q B : PackEq P Q -> pEq Q B -> pEq P B. Proof. intros E; apply E. Qed.
Lemma PE_tm12 P Q t : PackEq P Q -> pTm P t -> pTm Q t. Proof. intros E; apply E. Qed.
Lemma PE_tm22 P Q t : PackEq P Q -> pTm Q t -> pTm P t. Proof. intros E; apply E. Qed.
Lemma PE_tmeq12 P Q t u : PackEq P Q -> pTmEq P t u -> pTmEq Q t u. Proof. intros E; apply E. Qed.
Lemma PE_tmeq22 P Q t u : PackEq P Q -> pTmEq Q t u -> pTmEq P t u. Proof. intros E; apply E. Qed.

(** ** Escape *)

Ltac conv_case2 :=
  match goal with
  | E : PackEq _ _, IH : _ |- _ => idtac
  end.

Section Escape.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Lemma LR_wf2 G A k P : LR2 l rec G A k P -> wf G /\ haspred G Pe /\ isty G A k.
  Proof.
    intros H; induction H; first [ assumption
      | repeat split; try assumption; match goal with H : redTy _ _ _ _ |- _ => apply H end ].
  Qed.

  Lemma LR_pTm2 G A k P t : LR2 l rec G A k P -> pTm P t -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTm, sigTm, irrTm, exTm2; intros Ht; try apply Ht.
    match goal with E : PackEq _ _ |- _ => apply IHLR2; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq2 G A k P t u : LR2 l rec G A k P -> pTmEq P t u -> tmeq G t u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, exTmEq2; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR2; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_l2 G A k P t u : LR2 l rec G A k P -> pTmEq P t u -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, exTmEq2; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR2; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_r2 G A k P t u : LR2 l rec G A k P -> pTmEq P t u -> typ G u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, exTmEq2; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR2; apply E; exact Ht end.
  Qed.

  Lemma LR_pEq2 G A k P B : LR2 l rec G A k P -> pEq P B -> tyeq G A B k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, exTmEq2; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR2; apply E; exact Ht end.
  Qed.

  (** Every derivation is equivalent to one whose root is not [LRconv2]. *)
  Lemma LR_LR02 G A k P : LR2 l rec G A k P -> exists P0, LR02 l rec G A k P0 /\ PackEq P0 P.
  Proof.
    induction 1;
      try (eexists; split; [ first [ eapply LR0prop2; eassumption | eapply LR0U2; eassumption | eapply LR0ne2; eassumption
                                   | eapply LR0unit2; eassumption | eapply LR0pi2; eassumption
                                   | eapply LR0fall2; eassumption | eapply LR0exists2; eassumption | eapply LR0sig2; eassumption
                                   | eapply LR0sum2; eassumption | eapply LR0id2; eassumption
                                   | eapply LR0open2; eassumption | eapply LR0closed2; eassumption
                                   | eapply LR0flat2; eassumption | eapply LR0sharp2; eassumption ]
                           | apply PackEq_refl2 ]).
    match goal with IH : exists P0, _ /\ _ |- _ => destruct IH as [P0 [X0 E0]] end.
    exists P0. split; [exact X0 | eapply PackEq_trans2; eassumption].
  Qed.

  Lemma LR0_LR2 G A k P : LR02 l rec G A k P -> LR2 l rec G A k P.
  Proof.
    destruct 1; [ eapply LRprop2 | eapply LRU2 | eapply LRne2 | eapply LRunit2 | eapply LRpi2 | eapply LRfall2 | eapply LRexists2
                | eapply LRsig2 | eapply LRsum2 | eapply LRid2 | eapply LRopen2 | eapply LRclosed2 | eapply LRflat2 | eapply LRsharp2 ];
      eassumption.
  Qed.
End Escape.

(** ** Irrelevance: two reducibility proofs of a type have equivalent packs. *)

Section Resp.
  Variables (G : ctx) (A : tm) (k : kind).
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').

  Lemma tm_to2 G' r w a : pTm (PF G' r w) a -> pTm (PF' G' r w) a.
  Proof. apply (HF G' r w). Qed.
  Lemma tm_from2 G' r w a : pTm (PF' G' r w) a -> pTm (PF G' r w) a.
  Proof. apply (HF G' r w). Qed.

  Lemma binderEq_resp2 B mk : binderEq G A k PF PG B mk -> binderEq G A k PF' PG' B mk.
  Proof.
    intros [Heq [F' [G' [Hr [H1 H2]]]]]. split; [assumption|]. exists F', G'. split; [assumption|]. split.
    - intros D r w. apply (HF D r w). apply H1.
    - intros D r w a h'. pose proof (tm_from2 D r w a h') as h.
      apply (HG D r w a h h'). apply H2.
  Qed.

  Lemma exWit_resp2 a u : exWit G PF PG a u -> exWit G PF' PG' a u.
  Proof.
    intros H D r w. destruct (H D r w) as [h Hs]. exists (tm_to2 D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma exWitEq_resp2 a u b v : exWitEq G PF PG a u b v -> exWitEq G PF' PG' a u b v.
  Proof.
    intros H D r w. destruct (H D r w) as [h [h' (Ht & Hu & Hs)]]. exists (tm_to2 D r w _ h), (tm_to2 D r w _ h').
    split; [apply (HG D r w _ h); exact Ht|]. split; [apply (HG D r w _ h'); exact Hu | apply (HG D r w _ h); exact Hs].
  Qed.

  Lemma exTm2_resp kA kB p : exTm2 G A k PF PG kA kB p -> exTm2 G A k PF' PG' kA kB p.
  Proof.
    unfold exTm2. intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [v [Hv [(a & u & -> & W)|Hn]]].
    - exists (tpack kA kB a u). split; [assumption|]. left. exists a, u. split; [reflexivity | apply exWit_resp2; exact W].
    - exists v. split; [assumption | right; assumption].
  Qed.

  Lemma exTmEq2_resp kA kB p q : exTmEq2 G A k PF PG kA kB p q -> exTmEq2 G A k PF' PG' kA kB p q.
  Proof.
    unfold exTmEq2. intros (Hp & Hq & He & Hr). splits2; try assumption. intros Hk.
    destruct (Hr Hk) as (vp & vq & Hvp & Hvq & [(a & u & b & v & -> & -> & W)|Hn]).
    - exists (tpack kA kB a u), (tpack kA kB b v). splits2; try assumption. left.
      exists a, u, b, v. splits2; try reflexivity. apply exWitEq_resp2; exact W.
    - exists vp, vq. splits2; try assumption. right; assumption.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_resp2 irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k PF' PG' elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw [Ha Hb]].
    split; [assumption|]. split.
    - intros D r w a h' Ho. pose proof (tm_from2 D r w a h') as h. apply (HG D r w a h h'). apply Ha; assumption.
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from2 D r w a h') as h.
      apply (HG D r w a h h'). apply Hb; [apply tm_from2; assumption| |assumption|assumption].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
  Qed.

  Lemma funTmEq_resp2 irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k PF' PG' elim Cod kC irr f g.
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_resp2; assumption|].
    split; [apply funTm_resp2; assumption|]. split; [assumption|].
    intros Hk D r w a h' Ho. pose proof (tm_from2 D r w a h') as h. apply (HG D r w a h h'). apply Hr; assumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_resp2 D r w : projOk G A k PF' Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits2; [exact H1 | exact H2 | |].
    - intros p Hp Hf. apply H3; [exact Hp | apply tm_to2; exact Hf].
    - intros p q Hp Hf. apply H4; [exact Hp | apply tm_to2; exact Hf].
  Qed.

  Lemma sigTm_resp2 p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k PF' PG' Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [assumption|]. intros D r w Ho. destruct (Hc D r w (projOk_resp2 _ _ _ Ho)) as [h Hs].
    exists (tm_to2 D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEq_resp2 p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF' PG' Cod kC kA Dom p q.
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTm_resp2; assumption|].
    split; [apply sigTm_resp2; assumption|]. split; [assumption|].
    intros Hk D r w Ho. destruct (Hr Hk D r w (projOk_resp2 _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). assumption.
    - intros h'. pose proof (tm_from2 D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End Resp.

Lemma binder_PackEq2 G A k PF PF' PG PG' mk tmP tmP' tmE tmE' :
  (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  (forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')) ->
  (forall t, tmP t -> tmP' t) -> (forall t, tmP' t -> tmP t) ->
  (forall t u, tmE t u -> tmE' t u) -> (forall t u, tmE' t u -> tmE t u) ->
  PackEq (mkPack (fun B => binderEq G A k PF PG B mk) tmP tmE)
         (mkPack (fun B => binderEq G A k PF' PG' B mk) tmP' tmE').
Proof.
  intros HF HG H1 H2 H3 H4. split; [|split]; intros; split; cbn; intros X; auto.
  - exact (binderEq_resp2 G A k PF PF' PG PG' HF HG _ _ X).
  - refine (binderEq_resp2 G A k PF' PF PG' PG _ _ _ _ X); intros; apply PackEq_sym2; auto.
Qed.

Lemma canonical_whnf2 ph t : canonical t -> whnf ph t.
Proof. destruct t; cbn; tauto. Qed.

Ltac whnf_of2 W :=
  first [ apply canonical_whnf2; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

Ltac same_whnf2 :=
  match goal with
  | H1 : redTy ?G ?A ?W _, H2 : redTy ?G ?A ?W' _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTy_det2; [exact H1 | whnf_of2 W | exact H2 | whnf_of2 W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

Ltac kill2 :=
  try discriminate;
  try (match goal with H : notP kP |- _ => cbn in H; contradiction end);
  try (match goal with Hn : neutral _ ?t |- _ => exfalso; apply (proj2 Hn); cbn; exact I end).

Ltac binder_case2 :=
  match goal with
  | IHF : forall D r w P', LR2 _ _ D _ _ P' -> PackEq (?PF D r w) P',
    XF : forall D r w, LR2 _ _ D _ _ (?PF1 D r w),
    IHG : forall D r w a h P', LR2 _ _ D _ _ P' -> PackEq (?PG D r w a h) P',
    XG : forall D r w a h, LR2 _ _ D _ _ (?PG1 D r w a h) |- _ =>
      let HF := fresh "HF" in let HG := fresh "HG" in
      assert (HF : forall D r w, PackEq (PF D r w) (PF1 D r w)) by (intros; apply IHF; apply XF);
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG1 D r w a h'))
        by (intros; apply IHG; apply XG);
      apply binder_PackEq2; [exact HF | exact HG | ..]; intros;
      first [ eapply funTm_resp2; [exact HF | exact HG | assumption]
            | eapply (funTm_resp2 _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption]
            | eapply funTmEq_resp2; [exact HF | exact HG | assumption]
            | eapply (funTmEq_resp2 _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption]
            | eapply exTm2_resp; [exact HF | exact HG | assumption]
            | eapply (exTm2_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption]
            | eapply exTmEq2_resp; [exact HF | exact HG | assumption]
            | eapply (exTmEq2_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption]
            | eapply sigTm_resp2; [exact HF | exact HG | assumption]
            | eapply (sigTm_resp2 _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption]
            | eapply sigTmEq_resp2; [exact HF | exact HG | assumption]
            | eapply (sigTmEq_resp2 _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym2; auto | intros; apply PackEq_sym2; auto | assumption] ]
  end.

Ltac comp_case2 :=
  repeat match goal with
         | IH : forall P', LR2 _ _ ?G ?A ?k P' -> PackEq ?P P', X : LR2 _ _ ?G ?A ?k ?P0 |- _ =>
             let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
             destruct (IH _ X) as (E1 & E2 & E3); clear IH
         end;
  unfold PackEq; cbn; unfold irrTm, irrTmEq;
  split; [intros ?B | split; [intros ?t | intros ?t ?u]];
  repeat match goal with
         | E : forall x, pEq _ x <-> pEq _ x |- _ => setoid_rewrite E
         | E : forall x, pTm _ x <-> pTm _ x |- _ => setoid_rewrite E
         | E : forall x y, pTmEq _ x y <-> pTmEq _ x y |- _ => setoid_rewrite E
         end; reflexivity.

Section Irrel.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Theorem LR_irrel2 G A k P : LR2 l rec G A k P -> forall P', LR2 l rec G A k P' -> PackEq P P'.
  Proof.
    induction 1; intros P' Y;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall P', LR2 _ _ _ _ _ P' -> PackEq ?P0 P' |- PackEq ?Q _ =>
             eapply PackEq_trans2; [apply PackEq_sym2; exact E | apply IH; exact Y] end; fail);
      (destruct (LR_LR02 _ _ _ _ _ _ Y) as [P0 [Y0 E0]]; eapply PackEq_trans2; [|exact E0]); clear Y E0;
      inversion Y0; subst; kill2;
      try (same_whnf2; subst; kill2); try (apply PackEq_refl2);
      first [binder_case2 | comp_case2].
  Qed.
End Irrel.

(** ** Canonical packs

    The pack of a reducible2 type, defined without choosing a derivation:
    what every derivation says. It is equivalent to the pack of any
    derivation, and by [LRconv2] it is the pack of a derivation. *)

Definition canon2 (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) (G : ctx) (A : tm) (k : kind) : Pack :=
  mkPack (fun B => forall P, LR2 l rec G A k P -> pEq P B)
         (fun t => forall P, LR2 l rec G A k P -> pTm P t)
         (fun t u => forall P, LR2 l rec G A k P -> pTmEq P t u).

Lemma canon_eq2 l rec G A k P : LR2 l rec G A k P -> PackEq P (canon2 l rec G A k).
Proof.
  intros X. split; [|split]; cbn; intros; split.
  - intros H P' X'. apply (LR_irrel2 _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel2 _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel2 _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
Qed.

Lemma LR_canon2 l rec G A k P : LR2 l rec G A k P -> LR2 l rec G A k (canon2 l rec G A k).
Proof. intros X. eapply LRconv2; [exact X | apply canon_eq2; exact X]. Qed.

(** Sort order as the syntactic order, and universes as types. *)
Lemma kle_kleq02 k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma isty_usort2 G k : wf G -> isty G (tsort k) (usort k).
Proof. intros Hw. apply decode. destruct k; constructor; exact Hw. Qed.
