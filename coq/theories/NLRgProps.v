(** * Basic properties of the generic relation: escape and irrelevance.

    Ported from [NLReProps]; the statements are the same. *)

From Coq Require Import List Arith Lia Setoid.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLRg.

Section Generic.
Context {ph : phase} {fi : Prop}.
Local Notation LR := (LRg ph fi).
Local Notation LR0 := (LRg0 ph fi).
Local Notation LRl := (LRgl ph fi).
Local Notation LRprop := (LRgprop ph fi).
Local Notation LRU := (LRgU ph fi).
Local Notation LRne := (LRgne ph fi).
Local Notation LRunit := (LRgunit ph fi).
Local Notation LRpi := (LRgpi ph fi).
Local Notation LRfall := (LRgfall ph fi).
Local Notation LRsig := (LRgsig ph fi).
Local Notation LRsum := (LRgsum ph fi).
Local Notation LRid := (LRgid ph fi).
Local Notation LRopen := (LRgopen ph fi).
Local Notation LRclosed := (LRgclosed ph fi).
Local Notation LRext := (LRgext ph fi).
Local Notation LRconv := (LRgconv ph fi).
Local Notation LR0prop := (LRg0prop ph fi).
Local Notation LR0U := (LRg0U ph fi).
Local Notation LR0ne := (LRg0ne ph fi).
Local Notation LR0unit := (LRg0unit ph fi).
Local Notation LR0pi := (LRg0pi ph fi).
Local Notation LR0fall := (LRg0fall ph fi).
Local Notation LR0sig := (LRg0sig ph fi).
Local Notation LR0sum := (LRg0sum ph fi).
Local Notation LR0id := (LRg0id ph fi).
Local Notation LR0open := (LRg0open ph fi).
Local Notation LR0closed := (LRg0closed ph fi).
Local Notation LR0ext := (LRg0ext ph fi).
Local Notation funTm := (funTmg ph).
Local Notation funTmEq := (funTmEqg ph).
Local Notation sigTm := (sigTmg ph).
Local Notation sigTmEq := (sigTmEqg ph).
Local Notation nePack := (nePackg ph).
Local Notation uPack := (uPackg ph).
Local Notation unitPack := (unitPackg ph).
Local Notation idPack := (idPackg ph).
Local Notation openPack := (openPackg ph).
Local Notation closedPack := (closedPackg ph).
Local Notation extPack := (extPackg ph).
Local Notation sumPack := (sumPackg ph).
Local Notation redTm := (redTmg ph).
Local Notation wnf := (wnfg ph).
Local Notation hasnf := (hasnfg ph).
Local Notation rel := notP.


Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac conv_caseg :=
  match goal with
  | E : PackEq _ _, IH : _ |- _ => idtac
  end.

Section Escape.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Lemma LR_wf_g G A k P : LR l rec G A k P -> wf G /\ haspred G Pe /\ isty G A k.
  Proof.
    intros H; induction H; first [ assumption
      | repeat split; try assumption; match goal with H : redTy _ _ _ _ |- _ => apply H end ].
  Qed.

  Lemma LR_pTm_g G A k P t : LR l rec G A k P -> pTm P t -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTmg, sigTmg, irrTm; intros Ht; try apply Ht.
    match goal with E : PackEq _ _ |- _ => apply IHLRg; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_g G A k P t u : LR l rec G A k P -> pTmEq P t u -> tmeq G t u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEqg, funTmg, sigTmEqg, sigTmg, irrTm, irrTmEq, binderEq; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLRg; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_l_g G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G t A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEqg, funTmg, sigTmEqg, sigTmg, irrTm, irrTmEq, binderEq; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLRg; apply E; exact Ht end.
  Qed.

  Lemma LR_pTmEq_r_g G A k P t u : LR l rec G A k P -> pTmEq P t u -> typ G u A k.
  Proof.
    intros H; induction H; cbn; unfold funTmEqg, funTmg, sigTmEqg, sigTmg, irrTm, irrTmEq, binderEq; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLRg; apply E; exact Ht end.
  Qed.

  Lemma LR_pEq_g G A k P B : LR l rec G A k P -> pEq P B -> tyeq G A B k.
  Proof.
    intros H; induction H; cbn; unfold funTmEqg, funTmg, sigTmEqg, sigTmg, irrTm, irrTmEq, binderEq; intros Ht;
      try (repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    match goal with E : PackEq _ _ |- _ => apply IHLRg; apply E; exact Ht end.
  Qed.

  (** Every derivation is equivalent to one whose root is not [LRconv]. *)
  Lemma LR_LR0_g G A k P : LR l rec G A k P -> exists P0, LR0 l rec G A k P0 /\ PackEq P0 P.
  Proof.
    induction 1;
      try (eexists; split; [ first [ eapply LR0prop; eassumption | eapply LR0U; eassumption | eapply LR0ne; eassumption
                                   | eapply LR0unit; eassumption | eapply LR0pi; eassumption
                                   | eapply LR0fall; eassumption | eapply LR0sig; eassumption
                                   | eapply LR0sum; eassumption | eapply LR0id; eassumption
                                   | eapply LR0open; eassumption | eapply LR0closed; eassumption
                                   | eapply LR0ext; eassumption ]
                           | apply PackEq_refl ]).
    match goal with IH : exists P0, _ /\ _ |- _ => destruct IH as [P0 [X0 E0]] end.
    exists P0. split; [exact X0 | eapply PackEq_trans; eassumption].
  Qed.

  Lemma LR0_LR_g G A k P : LR0 l rec G A k P -> LR l rec G A k P.
  Proof.
    destruct 1; [ eapply LRprop | eapply LRU | eapply LRne | eapply LRunit | eapply LRpi | eapply LRfall
                | eapply LRsig | eapply LRsum | eapply LRid | eapply LRopen | eapply LRclosed | eapply LRext ];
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

  Lemma tm_to_g G' r w a : pTm (PF G' r w) a -> pTm (PF' G' r w) a.
  Proof. apply (HF G' r w). Qed.
  Lemma tm_from_g G' r w a : pTm (PF' G' r w) a -> pTm (PF G' r w) a.
  Proof. apply (HF G' r w). Qed.

  Lemma binderEq_resp_g B mk : binderEq G A k PF PG B mk -> binderEq G A k PF' PG' B mk.
  Proof.
    intros [Heq [F' [G' [Hr [H1 H2]]]]]. split; [assumption|]. exists F', G'. split; [assumption|]. split.
    - intros D r w. apply (HF D r w). apply H1.
    - intros D r w a h'. pose proof (tm_from_g D r w a h') as h.
      apply (HG D r w a h h'). apply H2.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTm_resp_g irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G A k PF' PG' elim Cod kC irr f.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw [Ha Hb]].
    split; [assumption|]. split.
    - intros D r w a h' Ho. pose proof (tm_from_g D r w a h') as h. apply (HG D r w a h h'). apply Ha; assumption.
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from_g D r w a h') as h.
      apply (HG D r w a h h'). apply Hb; [apply tm_from_g; assumption| |assumption|assumption].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
  Qed.

  Lemma funTmEq_resp_g irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k PF' PG' elim Cod kC irr f g.
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_resp_g; assumption|].
    split; [apply funTm_resp_g; assumption|]. split; [assumption|].
    intros Hk D r w a h' Ho. pose proof (tm_from_g D r w a h') as h. apply (HG D r w a h h'). apply Hr; assumption.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_resp D r w : projOk G A k PF' Cod kC kA Dom D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). unfold projOk. splits; [exact H1 | exact H2 | |].
    - intros p Hp Hf. apply H3; [exact Hp | apply tm_to_g; exact Hf].
    - intros p q Hp Hf. apply H4; [exact Hp | apply tm_to_g; exact Hf].
  Qed.

  Lemma sigTm_resp_g p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G A k PF' PG' Cod kC kA Dom p.
  Proof.
    intros [Ht Hr]. split; [assumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [assumption|]. intros D r w Ho. destruct (Hc D r w (projOk_resp _ _ _ Ho)) as [h Hs].
    exists (tm_to_g D r w _ h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEq_resp_g p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF' PG' Cod kC kA Dom p q.
  Proof.
    intros [Hp [Hq [He Hr]]]. split; [apply sigTm_resp_g; assumption|].
    split; [apply sigTm_resp_g; assumption|]. split; [assumption|].
    intros Hk D r w Ho. destruct (Hr Hk D r w (projOk_resp _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). assumption.
    - intros h'. pose proof (tm_from_g D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End Resp.

Lemma binder_PackEq_g G A k PF PF' PG PG' mk tmP tmP' tmE tmE' :
  (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  (forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h')) ->
  (forall t, tmP t -> tmP' t) -> (forall t, tmP' t -> tmP t) ->
  (forall t u, tmE t u -> tmE' t u) -> (forall t u, tmE' t u -> tmE t u) ->
  PackEq (mkPack (fun B => binderEq G A k PF PG B mk) tmP tmE)
         (mkPack (fun B => binderEq G A k PF' PG' B mk) tmP' tmE').
Proof.
  intros HF HG H1 H2 H3 H4. split; [|split]; intros; split; cbn; intros X; auto.
  - exact (binderEq_resp_g G A k PF PF' PG PG' HF HG _ _ X).
  - refine (binderEq_resp_g G A k PF' PF PG' PG _ _ _ _ X); intros; apply PackEq_sym; auto.
Qed.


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

Ltac binder_caseg :=
  match goal with
  | IHF : forall D r w P', LR _ _ D _ _ P' -> PackEq (?PF D r w) P',
    XF : forall D r w, LR _ _ D _ _ (?PF1 D r w),
    IHG : forall D r w a h P', LR _ _ D _ _ P' -> PackEq (?PG D r w a h) P',
    XG : forall D r w a h, LR _ _ D _ _ (?PG1 D r w a h) |- _ =>
      let HF := fresh "HF" in let HG := fresh "HG" in
      assert (HF : forall D r w, PackEq (PF D r w) (PF1 D r w)) by (intros; apply IHF; apply XF);
      assert (HG : forall D r w a h h', PackEq (PG D r w a h) (PG1 D r w a h'))
        by (intros; apply IHG; apply XG);
      apply binder_PackEq_g; [exact HF | exact HG | ..]; intros;
      first [ eapply funTm_resp_g; [exact HF | exact HG | assumption]
            | eapply (funTm_resp_g _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply funTmEq_resp_g; [exact HF | exact HG | assumption]
            | eapply (funTmEq_resp_g _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply sigTm_resp_g; [exact HF | exact HG | assumption]
            | eapply (sigTm_resp_g _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption]
            | eapply sigTmEq_resp_g; [exact HF | exact HG | assumption]
            | eapply (sigTmEq_resp_g _ _ _ PF1 PF PG1 PG);
                [intros; apply PackEq_sym; auto | intros; apply PackEq_sym; auto | assumption] ]
  end.

Ltac comp_caseg :=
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

(** Extension types: a pack is determined by the family for the underlying type. *)
Lemma ext_PackEq G A k PF PF' kA P A0 b : (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  PackEq (extPack G A k PF kA P A0 b) (extPack G A k PF' kA P A0 b).
Proof.
  intros HF. unfold PackEq; cbn. split; [|split].
  - intros B. split; intros (H1 & A0' & b' & H2 & H3 & H4); split; try assumption; exists A0', b';
      (split; [assumption|split; [|assumption]]); intros D r w; apply (HF D r w); apply H3.
  - intros t. split; intros (H1 & H2); split; try assumption; intros Hk; destruct (H2 Hk) as [H3 H4];
      split; try assumption; intros Eh Ek D r w b' Hb' Ht; apply (HF D r w); apply H4; assumption.
  - intros t u. split; intros (H1 & H1' & H1'' & H2); splits; try assumption; intros Hk;
      destruct (H2 Hk) as (H3 & H3' & H4); splits; try assumption;
      intros Eh Ek D r w b' Hb' Ht; apply (HF D r w); apply H4; assumption.
Qed.

Ltac ext_caseg :=
  match goal with
  | IHX : forall D r w P', LR _ _ D _ _ P' -> PackEq (?PF D r w) P',
    XX : forall D r w, LR _ _ D _ _ (?PF1 D r w) |- PackEq (extPack _ _ _ ?PF _ _ _ _) (extPack _ _ _ ?PF1 _ _ _ _) =>
      apply ext_PackEq; intros; apply IHX; apply XX
  end.

Section Irrel.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).

  Theorem LR_irrel_g G A k P : LR l rec G A k P -> forall P', LR l rec G A k P' -> PackEq P P'.
  Proof.
    induction 1; intros P' Y;
      try (match goal with E : PackEq ?P0 ?Q, IH : forall P', LR _ _ _ _ _ P' -> PackEq ?P0 P' |- PackEq ?Q _ =>
             eapply PackEq_trans; [apply PackEq_sym; exact E | apply IH; exact Y] end; fail);
      (destruct (LR_LR0_g _ _ _ _ _ _ Y) as [P0 [Y0 E0]]; eapply PackEq_trans; [|exact E0]); clear Y E0;
      inversion Y0; subst; kill;
      try (same_whnf; subst; kill); try (apply PackEq_refl);
      first [binder_caseg | ext_caseg | comp_caseg].
  Qed.
End Irrel.

(** ** Canonical packs

    The pack of a reducible type, defined without choosing a derivation:
    what every derivation says. It is equivalent to the pack of any
    derivation, and by [LRconv] it is the pack of a derivation. *)

Definition canong (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) (G : ctx) (A : tm) (k : kind) : Pack :=
  mkPack (fun B => forall P, LR l rec G A k P -> pEq P B)
         (fun t => forall P, LR l rec G A k P -> pTm P t)
         (fun t u => forall P, LR l rec G A k P -> pTmEq P t u).

Lemma canon_eq_g l rec G A k P : LR l rec G A k P -> PackEq P (canong l rec G A k).
Proof.
  intros X. split; [|split]; cbn; intros; split.
  - intros H P' X'. apply (LR_irrel_g _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel_g _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
  - intros H P' X'. apply (LR_irrel_g _ _ _ _ _ _ X _ X'). exact H.
  - intros H. apply H. exact X.
Qed.

Lemma LR_canon_g l rec G A k P : LR l rec G A k P -> LR l rec G A k (canong l rec G A k).
Proof. intros X. eapply LRconv; [exact X | apply canon_eq_g; exact X]. Qed.

End Generic.
