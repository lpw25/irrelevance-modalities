(** * Phase c: basic properties of the logical relation. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NLRe NNfE CNf CLR MLReProps.

(** ** Judgements recorded by packs *)

Section Escape.
  Lemma LRC_wf G A k P : LRC G A k P -> wf G /\ haspred G Pc /\ isty G A k.
  Proof.
    intros H; induction H; solve [ assumption
      | repeat split; try assumption; match goal with H : redTy _ _ _ _ |- _ => apply H end ].
  Qed.

  Lemma LRC_pTm G A k P t : LRC G A k P -> pTm P t -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTmC, sigTmC, irrTm, exTmC; intros Ht; try apply Ht.
    match goal with E : PackEq _ _, IH : _ -> _ |- _ => apply IH; apply E; exact Ht end.
  Qed.

  Ltac esc_tac :=
    intros H; induction H; cbn; unfold funTmEqC, funTmC, sigTmEqC, sigTmC, irrTm, irrTmEq, binderEqC, exTmEqC; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption);
      match goal with E : PackEq _ _, IH : _ -> _ |- _ => apply IH; apply E; exact Ht end.

  Lemma LRC_pTmEq G A k P t u : LRC G A k P -> pTmEq P t u -> tmeq G t u A k.
  Proof. esc_tac. Qed.

  Lemma LRC_pTmEq_l G A k P t u : LRC G A k P -> pTmEq P t u -> typ G t A k.
  Proof. esc_tac. Qed.

  Lemma LRC_pTmEq_r G A k P t u : LRC G A k P -> pTmEq P t u -> typ G u A k.
  Proof. esc_tac. Qed.

  Lemma LRC_pEq G A k P B : LRC G A k P -> pEq P B -> tyeq G A B k.
  Proof. esc_tac. Qed.

  (** Every derivation is equivalent to one whose root is not [LRCconv]. *)
  Lemma LRC_LRC0 G A k P : LRC G A k P -> exists P0, LRC0 G A k P0 /\ PackEq P0 P.
  Proof.
    induction 1;
      try (eexists; split; [ first [ eapply LRC0prop; eassumption | eapply LRC0U; eassumption | eapply LRC0ne; eassumption
                                   | eapply LRC0unit; eassumption | eapply LRC0pi; eassumption
                                   | eapply LRC0fall; eassumption | eapply LRC0exists; eassumption | eapply LRC0sig; eassumption
                                   | eapply LRC0sum; eassumption | eapply LRC0id; eassumption
                                   | eapply LRC0openc; eassumption | eapply LRC0opene; eassumption
                                   | eapply LRC0closed; eassumption
                                   | eapply LRC0flat; eassumption | eapply LRC0sharp; eassumption ]
                           | apply PackEq_refl2 ]).
    match goal with IH : exists P0, _ /\ _ |- _ => destruct IH as [P0 [X0 E0]] end.
    exists P0. split; [exact X0 | eapply PackEq_trans2; eassumption].
  Qed.

  Lemma LRC0_LRC G A k P : LRC0 G A k P -> LRC G A k P.
  Proof.
    destruct 1; [ eapply LRCprop | eapply LRCU | eapply LRCne | eapply LRCunit | eapply LRCpi | eapply LRCfall | eapply LRCexists
                | eapply LRCsig | eapply LRCsum | eapply LRCid | eapply LRCopenc | eapply LRCopene
                | eapply LRCclosed | eapply LRCflat | eapply LRCsharp ];
      eassumption.
  Qed.
End Escape.

(** ** Respecting equivalent families *)

Section RespC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').

  Lemma tm_toC G' r w a : pTm (PF G' r w) a -> pTm (PF' G' r w) a.
  Proof. apply (HF G' r w). Qed.
  Lemma tm_fromC G' r w a : pTm (PF' G' r w) a -> pTm (PF G' r w) a.
  Proof. apply (HF G' r w). Qed.

  Lemma binderEqC_resp B mk : binderEqC G A k PF PG B mk -> binderEqC G A k PF' PG' B mk.
  Proof.
    intros [Heq [F' [G' [Hr [H1 H2]]]]]. split; [assumption|]. exists F', G'. split; [assumption|]. split.
    - intros D r w. apply (HF D r w). apply H1.
    - intros D r w a h'. pose proof (tm_fromC D r w a h') as h.
      apply (HG D r w a h h'). apply H2.
  Qed.

  Lemma exWitC_resp a u : exWit G PF PG a u -> exWit G PF' PG' a u.
  Proof.
    intros H D r w. destruct (H D r w) as [h Hs]. exists (tm_toC D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma exWitEqC_resp a u b v : exWitEq G PF PG a u b v -> exWitEq G PF' PG' a u b v.
  Proof.
    intros H D r w. destruct (H D r w) as [h [h' (Ht & Hu & Hs)]]. exists (tm_toC D r w _ h), (tm_toC D r w _ h').
    split; [apply (HG D r w _ h); exact Ht|]. split; [apply (HG D r w _ h'); exact Hu | apply (HG D r w _ h); exact Hs].
  Qed.

  Lemma exTmC_resp kA kB p : exTmC G A k PF PG kA kB p -> exTmC G A k PF' PG' kA kB p.
  Proof.
    unfold exTmC. intros [Ht (v & Hv & Hc)]. split; [assumption|]. exists v. split; [assumption|].
    destruct Hc as [(a & u & -> & W) | Hn]; [left | right; assumption].
    exists a, u. split; [reflexivity | apply exWitC_resp; exact W].
  Qed.

  Lemma exTmEqC_resp kA kB p q : exTmEqC G A k PF PG kA kB p q -> exTmEqC G A k PF' PG' kA kB p q.
  Proof.
    unfold exTmEqC. intros (Hp & Hq & He & vp & vq & Hvp & Hvq & Hc).
    split; [assumption|]. split; [assumption|]. split; [assumption|]. exists vp, vq.
    split; [assumption|]. split; [assumption|].
    destruct Hc as [(a & u & b & v & -> & -> & W) | Hn]; [left | right; assumption].
    exists a, u, b, v. split; [reflexivity|]. split; [reflexivity | apply exWitEqC_resp; exact W].
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmC_resp irr f : funTmC G A k PF PG elim Cod kC irr f -> funTmC G A k PF' PG' elim Cod kC irr f.
  Proof.
    intros [Ht [Ha Hb]]. split; [assumption|]. split.
    - intros D r w a h' Ho. pose proof (tm_fromC D r w a h') as h. apply (HG D r w a h h'). apply Ha; assumption.
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_fromC D r w a h') as h.
      apply (HG D r w a h h'). apply Hb; [apply tm_fromC; assumption| |assumption|assumption].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
  Qed.

  Lemma funTmEqC_resp irr f g : funTmEqC G A k PF PG elim Cod kC irr f g -> funTmEqC G A k PF' PG' elim Cod kC irr f g.
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTmC_resp; assumption|].
    split; [apply funTmC_resp; assumption|]. split; [assumption|].
    intros D r w a h' Ho. pose proof (tm_fromC D r w a h') as h. apply (HG D r w a h h'). apply Hr; assumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOkC_resp D r w : projOkC G A k PF' Cod kC kA Dom D r w -> projOkC G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOkC. split; [exact H1|]. split; [exact H2|]. split.
    - intros p Hp Hf. apply H3; [exact Hp | apply tm_toC; exact Hf].
    - intros p q Hp Hf. apply H4; [exact Hp | apply tm_toC; exact Hf].
  Qed.

  Lemma sigTmC_resp p : sigTmC G A k PF PG Cod kC kA Dom p -> sigTmC G A k PF' PG' Cod kC kA Dom p.
  Proof.
    intros [Ht Hc]. split; [assumption|]. intros D r w Ho. destruct (Hc D r w (projOkC_resp _ _ _ Ho)) as [h Hs].
    exists (tm_toC D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEqC_resp p q : sigTmEqC G A k PF PG Cod kC kA Dom p q -> sigTmEqC G A k PF' PG' Cod kC kA Dom p q.
  Proof.
    intros [Hp [Hq2 [He Hr]]]. split; [apply sigTmC_resp; assumption|].
    split; [apply sigTmC_resp; assumption|]. split; [assumption|].
    intros D r w Ho. destruct (Hr D r w (projOkC_resp _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). assumption.
    - intros h'. pose proof (tm_fromC D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End RespC.

Lemma binder_PackEqC G A k PF PF' PG PG' mk tmP tmP' tmE tmE' :
  (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  (forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')) ->
  (forall t, tmP t -> tmP' t) -> (forall t, tmP' t -> tmP t) ->
  (forall t u, tmE t u -> tmE' t u) -> (forall t u, tmE' t u -> tmE t u) ->
  PackEq (mkPack (fun B => binderEqC G A k PF PG B mk) tmP tmE)
         (mkPack (fun B => binderEqC G A k PF' PG' B mk) tmP' tmE').
Proof.
  intros HF HG H1 H2 H3 H4. split; [|split]; intros; split; cbn; intros X; auto.
  - exact (binderEqC_resp G A k PF PF' PG PG' HF HG _ _ X).
  - refine (binderEqC_resp G A k PF' PF PG' PG _ _ _ _ X); intros; apply PackEq_sym2; auto.
Qed.


Ltac whnf_ofC W :=
  first [ apply canonical_whnf2; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

Ltac same_whnfC :=
  match goal with
  | H1 : redTy ?G ?A ?W _, H2 : redTy ?G ?A ?W' _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTy_det2; [exact H1 | whnf_ofC W | exact H2 | whnf_ofC W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

Ltac killC :=
  try discriminate;
  try (match goal with H : notP kP |- _ => cbn in H; contradiction end);
  try (match goal with Hn : neutral _ ?t |- _ => exfalso; apply (proj2 Hn); cbn; exact I end).

Ltac binder_caseC :=
  match goal with
  | |- PackEq (mkPack (fun B => binderEqC _ _ _ ?PF ?PG B _) _ _) (mkPack (fun B => binderEqC _ _ _ ?PF1 ?PG1 B _) _ _) =>
      let HF := fresh "HF" in let HG := fresh "HG" in
      assert (HF : forall D r w, PackEq (PF D r w) (PF1 D r w))
        by first [ intros; apply PackEq_refl2
                 | match goal with
                   | IHF : forall D r w P', LRC D _ _ P' -> PackEq (PF D r w) P',
                     XF : forall D r w, LRC D _ _ (PF1 D r w) |- _ => intros; apply IHF; apply XF
                   end ];
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG1 D r w a h'))
        by (match goal with
            | IHG : forall D r w a h P', LRC D _ _ P' -> PackEq (PG D r w a h) P',
              XG : forall D r w a h, LRC D _ _ (PG1 D r w a h) |- _ => intros; apply IHG; apply XG
            end);
      assert (HF' : forall D r w, PackEq (PF1 D r w) (PF D r w)) by (intros; apply PackEq_sym2; apply HF);
      assert (HG' : forall D r w a h h', PackEq (PG1 D r w a h) (PG D r w a h')) by (intros; apply PackEq_sym2; apply HG);
      apply binder_PackEqC; [exact HF | exact HG | ..]; intros;
      first [ exact (funTmC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ _ _ ltac:(eassumption))
            | exact (funTmC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ _ _ ltac:(eassumption))
            | exact (funTmEqC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ _ _ _ ltac:(eassumption))
            | exact (funTmEqC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ _ _ _ ltac:(eassumption))
            | exact (exTmC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ ltac:(eassumption))
            | exact (exTmC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ ltac:(eassumption))
            | exact (exTmEqC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ _ ltac:(eassumption))
            | exact (exTmEqC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ _ ltac:(eassumption))
            | exact (sigTmC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ _ _ ltac:(eassumption))
            | exact (sigTmC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ _ _ ltac:(eassumption))
            | exact (sigTmEqC_resp _ _ _ PF PF1 PG PG1 HF HG _ _ _ _ _ _ ltac:(eassumption))
            | exact (sigTmEqC_resp _ _ _ PF1 PF PG1 PG HF' HG' _ _ _ _ _ _ ltac:(eassumption)) ]
  end.

Ltac comp_caseC :=
  repeat match goal with
         | IH : forall P', LRC ?G ?A ?k P' -> PackEq ?P P', X : LRC ?G ?A ?k ?P0 |- _ =>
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

(** ** Irrelevance: two derivations for a type have equivalent packs *)

Section Irrel.
  Theorem LRC_irrel G A k P : LRC G A k P -> forall P', LRC G A k P' -> PackEq P P'.
  Proof.
    induction 1; intros P' Y;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall P', LRC _ _ _ P' -> PackEq ?P0 P' |- PackEq ?Q _ =>
             eapply PackEq_trans2; [apply PackEq_sym2; exact E | apply IH; exact Y] end; fail);
      (destruct (LRC_LRC0 _ _ _ _ Y) as [P0 [Y0 E0]]; eapply PackEq_trans2; [|exact E0]); clear Y E0;
      inversion Y0; subst; killC;
      try (same_whnfC; subst; killC); try (apply PackEq_refl2);
      first [binder_caseC | comp_caseC].
  Qed.
End Irrel.

(** ** Canonical packs *)

Definition canonC (G : ctx) (A : tm) (k : kind) : Pack :=
  mkPack (fun B => forall P, LRC G A k P -> pEq P B)
         (fun t => forall P, LRC G A k P -> pTm P t)
         (fun t u => forall P, LRC G A k P -> pTmEq P t u).

Lemma canonC_eq G A k P : LRC G A k P -> PackEq P (canonC G A k).
Proof.
  intros X. split; [|split]; cbn; intros; split.
  - intros H P' X'. apply (LRC_irrel _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LRC_irrel _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LRC_irrel _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
Qed.

Lemma LRC_canon G A k P : LRC G A k P -> LRC G A k (canonC G A k).
Proof. intros X. eapply LRCconv; [exact X | apply canonC_eq; exact X]. Qed.
