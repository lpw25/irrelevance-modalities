(** * Basic properties of the layer-S relation: escape and irrelevance. *)

From Coq Require Import List Arith Lia Setoid.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe.

Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Normal forms are unique. *)

Lemma reds_whnf_det ph t w w' : reds ph t w -> whnf ph w -> reds ph t w' -> whnf ph w' -> w = w'.
Proof.
  intros H; revert w'; induction H; intros w' Hw H' Hw'.
  - destruct H'; [reflexivity | exfalso; eapply whnf_no_red; eassumption].
  - destruct H'.
    + exfalso; eapply whnf_no_red; eassumption.
    + assert (u = u0) by (eapply red_det; eassumption). subst. auto.
Qed.

Lemma redTy_det G A W W' k k' : redTy G A W k -> whnf phs W -> redTy G A W' k' -> whnf phs W' -> W = W'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det; eassumption. Qed.

(** ** Packs *)

Lemma PackEq_refl P : PackEq P P.
Proof. repeat split; auto. Qed.

Lemma PackEq_sym P P' : PackEq P P' -> PackEq P' P.
Proof. intros (H1 & H2 & H3); repeat split; intros; [apply H1|apply H1|apply H2|apply H2|apply H3|apply H3]; assumption. Qed.

Lemma PackEq_trans P P' P'' : PackEq P P' -> PackEq P' P'' -> PackEq P P''.
Proof.
  intros (H1 & H2 & H3) (H1' & H2' & H3'); repeat split; intros.
  - apply H1', H1; assumption.
  - apply H1, H1'; assumption.
  - apply H2', H2; assumption.
  - apply H2, H2'; assumption.
  - apply H3', H3; assumption.
  - apply H3, H3'; assumption.
Qed.

Lemma PE_eq1 P Q B : PackEq P Q -> pEq P B -> pEq Q B. Proof. intros E; apply E. Qed.
Lemma PE_eq2 P Q B : PackEq P Q -> pEq Q B -> pEq P B. Proof. intros E; apply E. Qed.
Lemma PE_tm1 P Q t : PackEq P Q -> pTm P t -> pTm Q t. Proof. intros E; apply E. Qed.
Lemma PE_tm2 P Q t : PackEq P Q -> pTm Q t -> pTm P t. Proof. intros E; apply E. Qed.
Lemma PE_tmeq1 P Q t u : PackEq P Q -> pTmEq P t u -> pTmEq Q t u. Proof. intros E; apply E. Qed.
Lemma PE_tmeq2 P Q t u : PackEq P Q -> pTmEq Q t u -> pTmEq P t u. Proof. intros E; apply E. Qed.

(** ** Escape *)

Ltac conv_case :=
  match goal with
  | E : PackEq _ _, IH : _ |- _ => idtac
  end.

Section Escape.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Lemma LR_wf G A k P : LR l rec G A k P -> wf G /\ haspred G /\ isty G A k.
  Proof.
    intros H; induction H; first [ assumption
      | repeat split; try assumption; match goal with H : redTy _ _ _ _ |- _ => apply H end ].
  Qed.

  Lemma LR_pTm G A k P t : LR l rec G A k P -> pTm P t -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTm, sigTm, irrTm, famTm; intros Ht; try apply Ht.
    match goal with E : PackEq _ _ |- _ => apply IHLR; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq G A k P t u : LR l rec G A k P -> pTmEq P t u -> tmeq G t u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, famTmEq, famTm; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_l G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, famTmEq, famTm; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_r G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, famTmEq, famTm; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR; apply E; exact Ht end.
  Qed.

  Lemma LR_pEq G A k P B : LR l rec G A k P -> pEq P B -> tyeq G A B k.
  Proof.
    intros H; induction H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq, famTmEq, famTm; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLR; apply E; exact Ht end.
  Qed.

  (** Every derivation is equivalent to one whose root is not [LRconv]. *)
  Lemma LR_LR0 G A k P : LR l rec G A k P -> exists P0, LR0 l rec G A k P0 /\ PackEq P0 P.
  Proof.
    induction 1;
      try (eexists; split; [ first [ eapply LR0prop; eassumption | eapply LR0U; eassumption | eapply LR0ne; eassumption
                                   | eapply LR0unit; eassumption | eapply LR0pi; eassumption
                                   | eapply LR0sig; eassumption
                                   | eapply LR0sum; eassumption | eapply LR0id; eassumption
                                   | eapply LR0param; eassumption ]
                           | apply PackEq_refl ]).
    match goal with IH : exists P0, _ /\ _ |- _ => destruct IH as [P0 [X0 E0]] end.
    exists P0. split; [exact X0 | eapply PackEq_trans; eassumption].
  Qed.

  Lemma LR0_LR G A k P : LR0 l rec G A k P -> LR l rec G A k P.
  Proof.
    destruct 1; [ eapply LRprop | eapply LRU | eapply LRne | eapply LRunit | eapply LRpi
                | eapply LRsig | eapply LRsum | eapply LRid | eapply LRparam ];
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

  Lemma tm_to G' r w a : pTm (PF G' r w) a -> pTm (PF' G' r w) a.
  Proof. apply (HF G' r w). Qed.
  Lemma tm_from G' r w a : pTm (PF' G' r w) a -> pTm (PF G' r w) a.
  Proof. apply (HF G' r w). Qed.

  Lemma binderEq_resp B mk : binderEq G A k PF PG B mk -> binderEq G A k PF' PG' B mk.
  Proof.
    intros [Heq [F' [G' [Hr [H1 H2]]]]]. split; [assumption|]. exists F', G'. split; [assumption|]. split.
    - intros D r w. apply (HF D r w). apply H1.
    - intros D r w a h'. pose proof (tm_from D r w a h') as h.
      apply (HG D r w a h h'). apply H2.
  Qed.


  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_resp irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k PF' PG' elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw [Ha Hb]].
    split; [assumption|]. split.
    - intros D r w a h' Ho. pose proof (tm_from D r w a h') as h. apply (HG D r w a h h'). apply Ha; assumption.
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from D r w a h') as h.
      apply (HG D r w a h h'). apply Hb; [apply tm_from; assumption| |assumption|assumption].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
  Qed.

  Lemma funTmEq_resp irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k PF' PG' elim Cod kC irr f g.
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_resp; assumption|].
    split; [apply funTm_resp; assumption|]. split; [assumption|].
    intros Hk D r w a h' Ho. pose proof (tm_from D r w a h') as h. apply (HG D r w a h h'). apply Hr; assumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_resp D r w : projOk G A k PF' Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits; [exact H1 | exact H2 | |].
    - intros p Hp Hf. apply H3; [exact Hp | apply tm_to; exact Hf].
    - intros p q Hp Hf. apply H4; [exact Hp | apply tm_to; exact Hf].
  Qed.

  Lemma sigTm_resp p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k PF' PG' Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [assumption|]. intros D r w Ho. destruct (Hc D r w (projOk_resp _ _ _ Ho)) as [h Hs].
    exists (tm_to D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEq_resp p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF' PG' Cod kC kA Dom p q.
  Proof.
    intros [Hp [Hq [He Hr]]]. split; [apply sigTm_resp; assumption|].
    split; [apply sigTm_resp; assumption|]. split; [assumption|].
    intros Hk D r w Ho. destruct (Hr Hk D r w (projOk_resp _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). assumption.
    - intros h'. pose proof (tm_from D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End Resp.

Lemma binder_PackEq G A k PF PF' PG PG' mk tmP tmP' tmE tmE' :
  (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  (forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')) ->
  (forall t, tmP t -> tmP' t) -> (forall t, tmP' t -> tmP t) ->
  (forall t u, tmE t u -> tmE' t u) -> (forall t u, tmE' t u -> tmE t u) ->
  PackEq (mkPack (fun B => binderEq G A k PF PG B mk) tmP tmE)
         (mkPack (fun B => binderEq G A k PF' PG' B mk) tmP' tmE').
Proof.
  intros HF HG H1 H2 H3 H4. split; [|split]; intros; split; cbn; intros X; auto.
  - exact (binderEq_resp G A k PF PF' PG PG' HF HG _ _ X).
  - refine (binderEq_resp G A k PF' PF PG' PG _ _ _ _ X); intros; apply PackEq_sym; auto.
Qed.

Section RespParam.
  Variables (G : ctx) (A : tm) (k : kind) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Variables (PI PI' : forall D r, wren D r G -> Pack).
  Hypothesis HI : forall D r w, PackEq (PI D r w) (PI' D r w).
  Variables (kI k' : kind).

  Lemma famTm_resp F : famTm G A k rec PI kI k' F -> famTm G A k rec PI' kI k' F.
  Proof.
    intros [Ht H]. split; [exact Ht|]. intros D r w a ha.
    destruct (H D r w a (proj2 (proj1 (proj2 (HI D r w)) a) ha)) as [P [X HP]].
    exists P. split; [exact X|]. intros b hb. apply HP. apply (HI D r w). exact hb.
  Qed.

  Lemma famTmEq_resp F F' : famTmEq G A k rec PI kI k' F F' -> famTmEq G A k rec PI' kI k' F F'.
  Proof.
    unfold famTmEq. intros (H1 & H2 & H3 & H). splits; [apply famTm_resp; exact H1 | apply famTm_resp; exact H2 | exact H3|].
    intros D r w a ha. apply (H D r w). apply (HI D r w). exact ha.
  Qed.

  Lemma paramPack_resp : PackEq (paramPack G A k rec PI kI k') (paramPack G A k rec PI' kI k').
  Proof.
    assert (HI' : forall D r w, PackEq (PI' D r w) (PI D r w)) by (intros; apply PackEq_sym; auto).
    split; [|split]; cbn.
    - intros B. split; intros (He & I0 & Hr & Hp); split; try exact He; exists I0; split; try exact Hr;
        intros D r w; [apply (HI D r w) | apply (HI' D r w)]; apply Hp.
    - intros F. split; [apply famTm_resp|].
      intros [Ht H]. split; [exact Ht|]. intros D r w a ha.
      destruct (H D r w a (proj1 (proj1 (proj2 (HI D r w)) a) ha)) as [P [X HP]].
      exists P. split; [exact X|]. intros b hb. apply HP. apply (HI' D r w). exact hb.
    - intros F F'. split; [apply famTmEq_resp|].
      unfold famTmEq. intros (H1 & H2 & H3 & H). splits; [| | exact H3|].
      + destruct H1 as [Ht Hf]. split; [exact Ht|]. intros D r w a ha.
        destruct (Hf D r w a (proj1 (proj1 (proj2 (HI D r w)) a) ha)) as [P [X HP]].
        exists P. split; [exact X|]. intros b hb. apply HP. apply (HI' D r w). exact hb.
      + destruct H2 as [Ht Hf]. split; [exact Ht|]. intros D r w a ha.
        destruct (Hf D r w a (proj1 (proj1 (proj2 (HI D r w)) a) ha)) as [P [X HP]].
        exists P. split; [exact X|]. intros b hb. apply HP. apply (HI' D r w). exact hb.
      + intros D r w a ha. apply (H D r w). apply (HI' D r w). exact ha.
  Qed.
End RespParam.

Ltac param_case :=
  match goal with
  | IHI : forall D r w P', LR _ _ D _ _ P' -> PackEq (?PI D r w) P',
    XI : forall D r w, LR _ _ D _ _ (?PI1 D r w) |- PackEq (paramPack _ _ _ _ ?PI _ _) _ =>
      apply paramPack_resp; intros; apply IHI; apply XI
  end.

Lemma canonical_whnf ph t : stable t -> whnf ph t.
Proof. destruct t; cbn; tauto. Qed.

Ltac whnf_of W :=
  first [ apply canonical_whnf; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

Ltac same_whnf :=
  match goal with
  | H1 : redTy ?G ?A ?W _, H2 : redTy ?G ?A ?W' _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTy_det; [exact H1 | whnf_of W | exact H2 | whnf_of W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

Ltac kill :=
  try discriminate;
  try (match goal with H : notP kP |- _ => cbn in H; contradiction end);
  try (match goal with Hn : neutral _ ?t |- _ => exfalso; apply (proj2 Hn); cbn; exact I end).

Ltac binder_case :=
  match goal with
  | IHF : forall D r w P', LR _ _ D _ _ P' -> PackEq (?PF D r w) P',
    XF : forall D r w, LR _ _ D _ _ (?PF1 D r w),
    IHG : forall D r w a h P', LR _ _ D _ _ P' -> PackEq (?PG D r w a h) P',
    XG : forall D r w a h, LR _ _ D _ _ (?PG1 D r w a h) |- _ =>
      let HF := fresh "HF" in let HG := fresh "HG" in
      assert (HF : forall D r w, PackEq (PF D r w) (PF1 D r w)) by (intros; apply IHF; apply XF);
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG1 D r w a h'))
        by (intros; apply IHG; apply XG);
      apply binder_PackEq; [exact HF | exact HG | ..]; intros;
      first [ eapply funTm_resp; [exact HF | exact HG | assumption]
            | eapply (funTm_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply funTmEq_resp; [exact HF | exact HG | assumption]
            | eapply (funTmEq_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply sigTm_resp; [exact HF | exact HG | assumption]
            | eapply (sigTm_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply sigTmEq_resp; [exact HF | exact HG | assumption]
            | eapply (sigTmEq_resp _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption] ]
  end.

Ltac comp_case :=
  repeat match goal with
         | IH : forall P', LR _ _ ?G ?A ?k P' -> PackEq ?P P', X : LR _ _ ?G ?A ?k ?P0 |- _ =>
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

  Theorem LR_irrel G A k P : LR l rec G A k P -> forall P', LR l rec G A k P' -> PackEq P P'.
  Proof.
    induction 1; intros P' Y;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall P', LR _ _ _ _ _ P' -> PackEq ?P0 P' |- PackEq ?Q _ =>
             eapply PackEq_trans; [apply PackEq_sym; exact E | apply IH; exact Y] end; fail);
      (destruct (LR_LR0 _ _ _ _ _ _ Y) as [P0 [Y0 E0]]; eapply PackEq_trans; [|exact E0]); clear Y E0;
      inversion Y0; subst; kill;
      try (same_whnf; subst; kill); try (apply PackEq_refl);
      first [param_case | binder_case | comp_case].
  Qed.
End Irrel.

(** ** Canonical packs

    The pack of a reducible type, defined without choosing a derivation:
    what every derivation says. It is equivalent to the pack of any
    derivation, and by [LRconv] it is the pack of a derivation. *)

Definition canon (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) (G : ctx) (A : tm) (k : kind) : Pack :=
  mkPack (fun B => forall P, LR l rec G A k P -> pEq P B)
         (fun t => forall P, LR l rec G A k P -> pTm P t)
         (fun t u => forall P, LR l rec G A k P -> pTmEq P t u).

Lemma canon_eq l rec G A k P : LR l rec G A k P -> PackEq P (canon l rec G A k).
Proof.
  intros X. split; [|split]; cbn; intros; split.
  - intros H P' X'. apply (LR_irrel _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
Qed.

Lemma LR_canon l rec G A k P : LR l rec G A k P -> LR l rec G A k (canon l rec G A k).
Proof. intros X. eapply LRconv; [exact X | apply canon_eq; exact X]. Qed.

(** Sort order as the syntactic order, and universes as types. *)
Lemma kle_kleq0 k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma isty_usort G k : wf G -> isty G (tsort k) (usort k).
Proof. intros Hw. apply decode. destruct k; constructor; exact Hw. Qed.

(** ** Irrelevant [♭]-scrutinees at phases e and c *)

