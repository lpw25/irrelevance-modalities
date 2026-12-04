(** * Basic properties of the layer-e relation: escape and irrelevance. *)

From Coq Require Import List Arith Lia Setoid.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe.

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

Lemma redTy_det G A W W' k k' : redTy G A W k -> whnf phe W -> redTy G A W' k' -> whnf phe W' -> W = W'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det; eassumption. Qed.

(** ** Escape *)

Section Escape.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Type).

  Lemma LR_wf G A k P : LR l rec G A k P -> wf G /\ haspred G Pe /\ isty G A k.
  Proof. intros H; destruct H; repeat split; try assumption; apply r. Qed.

  Lemma LR_pTm G A k P t : LR l rec G A k P -> pTm P t -> typ G t A k.
  Proof. intros H; destruct H; cbn; unfold funTm, sigTm, irrTm; intros Ht; apply Ht. Qed.

  Lemma LR_pTmEq G A k P t u : LR l rec G A k P -> pTmEq P t u -> tmeq G t u A k.
  Proof.
    intros H; destruct H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq; intros Ht;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
  Qed.

  Lemma LR_pTmEq_l G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G t A k.
  Proof.
    intros H; destruct H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq; intros Ht;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
  Qed.

  Lemma LR_pTmEq_r G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G u A k.
  Proof.
    intros H; destruct H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq; intros Ht;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
  Qed.

  Lemma LR_pEq G A k P B : LR l rec G A k P -> pEq P B -> tyeq G A B k.
  Proof.
    intros H; destruct H; cbn; unfold funTmEq, funTm, sigTmEq, sigTm, irrTm, irrTmEq, binderEq; intros Ht;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
  Qed.
End Escape.

(** ** Irrelevance: two reducibility proofs of a type have equivalent packs. *)

Definition PackEq (P P' : Pack) : Prop :=
  (forall B, pEq P B <-> pEq P' B) /\ (forall t, pTm P t <-> pTm P' t) /\
  (forall t u, pTmEq P t u <-> pTmEq P' t u).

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

Lemma canonical_whnf ph t : canonical t -> whnf ph t.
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
  | |- PackEq (mkPack (fun B => binderEq _ _ _ (ghostDom ?G ?F) ?PG B _) _ _)
              (mkPack (fun B => binderEq _ _ _ (ghostDom ?G ?F) ?PG1 B _) _ _) =>
      let HF := fresh "HF" in let HG := fresh "HG" in
      assert (HF : forall D r w, PackEq (ghostDom G F D r w) (ghostDom G F D r w)) by (intros; apply PackEq_refl);
      match goal with
      | IHG : forall D r w a h P', LR _ _ D _ _ P' -> PackEq (PG D r w a h) P',
        XG : forall D r w a h, LR _ _ D _ _ (PG1 D r w a h) |- _ =>
          assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG1 D r w a h'))
            by (intros; apply IHG; apply XG)
      end;
      apply binder_PackEq; [exact HF | exact HG | ..]; intros;
      first [ eapply funTm_resp; [exact HF | exact HG | assumption]
            | eapply (funTm_resp _ _ _ (ghostDom G F) (ghostDom G F) PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply funTmEq_resp; [exact HF | exact HG | assumption]
            | eapply (funTmEq_resp _ _ _ (ghostDom G F) (ghostDom G F) PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption] ]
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
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Type).

  Theorem LR_irrel G A k P : LR l rec G A k P -> forall P', LR l rec G A k P' -> PackEq P P'.
  Proof.
    induction 1; intros P' H2; inversion H2; subst; kill;
      try (same_whnf; subst; kill); try (apply PackEq_refl);
      first [binder_case | comp_case].
  Qed.
End Irrel.
