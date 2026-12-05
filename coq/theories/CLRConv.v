(** * Phase c: symmetry, transitivity and conversion for the relation.

    As in [MLReConv]: proved together, by induction on the derivation for
    [A] and inversion of the one for [B]. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NNfE
  MLReProps MLReWk MLReRefl MLReConv NNfEAux CTy CNf CNfDet CNfAux CNfRen CLR CLRProps CLRRefl.

(** ** Declarative conversion, as equivalences *)

Section DeclConvC.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma redTmC_iff t u : redTmC G t u A k <-> redTmC G t u B k.
  Proof. split; intros H; eapply redTmC_conv; eauto using tyeq_sym. Qed.

  Lemma nfC_iff (Hp : haspred G Pc) t v : nfC G t A k v <-> nfC G t B k v.
  Proof. split; intros H; eapply nfC_conv; eauto using tyeq_sym. Qed.

  Lemma nfK_iff (Hp : haspred G Pc) t : nfK G t A k <-> nfK G t B k.
  Proof.
    pose proof (fun D r (w : wren D r G) => ren_tyeq _ _ _ _ _ _ HAB w) as E.
    split; intros H D r w; destruct (H D r w) as [v Hv]; exists v;
      (eapply nfC_conv; [exact Hv | exact (proj1 (proj2 (proj2 w)) _ Hp) | first [exact (E _ _ w) | apply tyeq_sym; exact (E _ _ w)]]).
  Qed.

  Lemma nfK2_iff (Hp : haspred G Pc) t u : nfK2 G t u A k <-> nfK2 G t u B k.
  Proof.
    pose proof (fun D r (w : wren D r G) => ren_tyeq _ _ _ _ _ _ HAB w) as E.
    split; intros H D r w; destruct (H D r w) as [v [Hv Hv']]; exists v;
      (split; eapply nfC_conv; [exact Hv | exact (proj1 (proj2 (proj2 w)) _ Hp) | first [exact (E _ _ w) | apply tyeq_sym; exact (E _ _ w)]
                               | exact Hv' | exact (proj1 (proj2 (proj2 w)) _ Hp) | first [exact (E _ _ w) | apply tyeq_sym; exact (E _ _ w)]]).
  Qed.
End DeclConvC.

Lemma redTmC_detC G t w w' A A' k k' :
  redTmC G t w A k -> whnf phc w -> redTmC G t w' A' k' -> whnf phc w' -> w = w'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det2; eassumption. Qed.

Ltac same_whnf_tmC :=
  repeat match goal with
  | H1 : redTmC ?G ?t ?W _ _, H2 : redTmC ?G ?t ?W' _ _ |- _ =>
      tryif constr_eq W W' then fail else
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTmC_detC; [exact H1 | whnf_of'2 W | exact H2 | whnf_of'2 W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

Ltac destrC := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

(** ** Binder predicates under type conversion and pack change *)

Section BinderConv1C.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').
  Variables (Cod Cod' : tm) (kC : kind).
  Hypothesis HC : forall D r (w : wren D r G) a (h' : pTm (PF' D r w) a),
    tyeq D (codT Cod r a) (codT Cod' r a) kC.

  Lemma tm_from'C D r w a : pTm (PF' D r w) a -> pTm (PF D r w) a.
  Proof. apply (HF D r w). Qed.

  Lemma binderEqC_conv1 C mk : binderEqC G A k PF PG C mk -> binderEqC G B k PF' PG' C mk.
  Proof.
    intros X. pose proof (binderEqC_resp _ _ _ _ _ _ _ HF HG _ _ X) as [H1 H2].
    split; [eapply tyeq_trans; [apply tyeq_sym; exact HAB | exact H1] | exact H2].
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTmC_conv1 irr f : funTmC G A k PF PG elim Cod kC irr f -> funTmC G B k PF' PG' elim Cod' kC irr f.
  Proof.
    intros [Ht [H1 H2]]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Ht|]. split.
    - intros D r w a h' Ho. pose proof (tm_from'C D r w a h') as h. apply (HG D r w a h h'). apply H1.
      eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from'C D r w a h') as h. apply (HG D r w a h h').
      apply H2; [apply tm_from'C; assumption | | |].
      + destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
      + eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
      + eapply elimOk2_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho2].
  Qed.

  Lemma funTmEqC_conv1 irr f g : funTmEqC G A k PF PG elim Cod kC irr f g -> funTmEqC G B k PF' PG' elim Cod' kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTmC_conv1; assumption|]. split; [apply funTmC_conv1; assumption|].
    split; [apply (tmeq_iff2 _ _ _ _ HAB); exact He|].
    intros D r w a h' Ho. pose proof (tm_from'C D r w a h') as h. apply (HG D r w a h h'). apply Hr.
    eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.

  Lemma projOkC_conv1 D r w : projOkC G B k PF' Cod' kC kA Dom' D r w -> projOkC G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). pose proof (ren_tyeq _ _ _ _ _ _ HAB w) as HA.
    unfold projOkC. split; [|split; [|split]].
    - intros p Hp. eapply ty_conv; [apply H1; eapply ty_conv; eassumption | apply tyeq_sym; exact (HD _ _ w)].
    - intros p q Hp. eapply eq_conv; [apply H2; eapply eq_conv; eassumption | apply tyeq_sym; exact (HD _ _ w)].
    - intros p Hp Hf. assert (Hf' : pTm (PF' D r w) (tfst kA kC p)) by (apply (HF D r w); exact Hf).
      eapply ty_conv; [apply H3; [eapply ty_conv; eassumption | exact Hf'] | apply tyeq_sym; exact (HC _ _ w _ Hf')].
    - intros p q Hp Hf. assert (Hf' : pTm (PF' D r w) (tfst kA kC p)) by (apply (HF D r w); exact Hf).
      eapply eq_conv; [apply H4; [eapply eq_conv; eassumption | exact Hf'] | apply tyeq_sym; exact (HC _ _ w _ Hf')].
  Qed.

  Lemma sigTmC_conv1 p : sigTmC G A k PF PG Cod kC kA Dom p -> sigTmC G B k PF' PG' Cod' kC kA Dom' p.
  Proof.
    intros [Ht Hc]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Ht|]. intros D r w Ho.
    destruct (Hc D r w (projOkC_conv1 _ _ _ Ho)) as [h Hs].
    exists (proj1 (proj1 (proj2 (HF D r w)) _) h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEqC_conv1 p q : sigTmEqC G A k PF PG Cod kC kA Dom p q -> sigTmEqC G B k PF' PG' Cod' kC kA Dom' p q.
  Proof.
    intros (Hp & Hq2 & He & Hr). split; [apply sigTmC_conv1; assumption|]. split; [apply sigTmC_conv1; assumption|].
    split; [apply (tmeq_iff2 _ _ _ _ HAB); exact He|].
    intros D r w Ho. destruct (Hr D r w (projOkC_conv1 _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). exact H1.
    - intros h'. pose proof (tm_from'C D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End BinderConv1C.

Section BinderConvC.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').
  Variables (Cod Cod' : tm) (kC : kind).
  Hypothesis HC : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
    tyeq D (codT Cod r a) (codT Cod' r a) kC.

  Let HF'C : forall D r w, PackEq (PF' D r w) (PF D r w) := fun D r w => PackEq_sym2 _ _ (HF D r w).
  Let HG'C : forall D r w a h h', PackEq (PG' D r w a h) (PG D r w a h') :=
    fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h).
  Let HBAC : tyeq G B A k := tyeq_sym _ _ _ _ HAB.
  Let HC1C : forall D r (w : wren D r G) a (h' : pTm (PF' D r w) a), tyeq D (codT Cod r a) (codT Cod' r a) kC :=
    fun D r w a h' => HC D r w a (proj2 (proj1 (proj2 (HF D r w)) a) h').
  Let HC2C : forall D r (w : wren D r G) a (h : pTm (PF D r w) a), tyeq D (codT Cod' r a) (codT Cod r a) kC :=
    fun D r w a h => tyeq_sym _ _ _ _ (HC D r w a h).

  Lemma binderC_conv mk tmP tmP' tmE tmE' :
    (forall t, tmP t <-> tmP' t) -> (forall t u, tmE t u <-> tmE' t u) ->
    PackEq (mkPack (fun C => binderEqC G A k PF PG C mk) tmP tmE)
           (mkPack (fun C => binderEqC G B k PF' PG' C mk) tmP' tmE').
  Proof.
    intros H1 H2. split; [|split]; cbn; auto. intros C; split; intros X.
    - exact (binderEqC_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ X).
    - exact (binderEqC_conv1 _ _ _ _ HBAC _ _ _ _ HF'C HG'C _ _ X).
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTmC_conv irr t : funTmC G A k PF PG elim Cod kC irr t <-> funTmC G B k PF' PG' elim Cod' kC irr t.
  Proof.
    split; intros X.
    - exact (funTmC_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1C _ _ _ X).
    - exact (funTmC_conv1 _ _ _ _ HBAC _ _ _ _ HF'C HG'C _ _ _ HC2C _ _ _ X).
  Qed.

  Lemma funTmEqC_conv irr t u : funTmEqC G A k PF PG elim Cod kC irr t u <-> funTmEqC G B k PF' PG' elim Cod' kC irr t u.
  Proof.
    split; intros X.
    - exact (funTmEqC_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1C _ _ _ _ X).
    - exact (funTmEqC_conv1 _ _ _ _ HBAC _ _ _ _ HF'C HG'C _ _ _ HC2C _ _ _ _ X).
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.
  Let HD'C : forall D r (w : wren D r G), tyeq D (ren r Dom') (ren r Dom) kA :=
    fun D r w => tyeq_sym _ _ _ _ (HD D r w).

  Lemma sigTmC_conv t : sigTmC G A k PF PG Cod kC kA Dom t <-> sigTmC G B k PF' PG' Cod' kC kA Dom' t.
  Proof.
    split; intros X.
    - exact (sigTmC_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1C _ _ _ HD _ X).
    - exact (sigTmC_conv1 _ _ _ _ HBAC _ _ _ _ HF'C HG'C _ _ _ HC2C _ _ _ HD'C _ X).
  Qed.

  Lemma sigTmEqC_conv t u : sigTmEqC G A k PF PG Cod kC kA Dom t u <-> sigTmEqC G B k PF' PG' Cod' kC kA Dom' t u.
  Proof.
    split; intros X.
    - exact (sigTmEqC_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1C _ _ _ HD _ _ X).
    - exact (sigTmEqC_conv1 _ _ _ _ HBAC _ _ _ _ HF'C HG'C _ _ _ HC2C _ _ _ HD'C _ _ X).
  Qed.
End BinderConvC.

(** ** Symmetry and transitivity of binder predicates *)

Section BinderPERC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Hypothesis SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t.
  Hypothesis TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                          pTmEq (PG D r w a h) t v.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmEqC_sym irr f g : funTmEqC G A k PF PG elim Cod kC irr f g -> funTmEqC G A k PF PG elim Cod kC irr g f.
  Proof.
    intros (Hf & Hg & He & Hr). unfold funTmEqC.
    split; [assumption|]. split; [assumption|]. split; [apply Typing.eq_sym; assumption|].
    intros D r w a h Ho; apply SG, Hr; auto.
  Qed.

  Lemma funTmEqC_trans irr f g h : funTmEqC G A k PF PG elim Cod kC irr f g ->
    funTmEqC G A k PF PG elim Cod kC irr g h -> funTmEqC G A k PF PG elim Cod kC irr f h.
  Proof.
    intros (Hf & Hg & He & Hr) (_ & Hh & He' & Hr'). unfold funTmEqC.
    split; [assumption|]. split; [assumption|]. split; [eapply Typing.eq_trans; eassumption|].
    intros D r w a ha Ho. eapply TG; [apply Hr | apply Hr']; auto.
  Qed.

  Variables (kA : kind) (Dom : tm).
  Hypothesis SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t.
  Hypothesis TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v.
  Hypothesis CG : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
    pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb).

  Lemma sigTmEqC_sym p q : sigTmEqC G A k PF PG Cod kC kA Dom p q -> sigTmEqC G A k PF PG Cod kC kA Dom q p.
  Proof.
    intros (Hp & Hq2 & He & Hr). unfold sigTmEqC.
    split; [assumption|]. split; [assumption|]. split; [apply Typing.eq_sym; assumption|].
    intros D r w Ho. destruct (Hr D r w Ho) as [H1 H2]. split; [apply SF; assumption|].
    intros h. destruct Hp as [_ Hc]. destruct (Hc D r w Ho) as [h0 _].
    apply (CG D r w _ h0 _ h H1). apply SG. apply H2.
  Qed.

  Lemma sigTmEqC_trans p q o : sigTmEqC G A k PF PG Cod kC kA Dom p q -> sigTmEqC G A k PF PG Cod kC kA Dom q o ->
    sigTmEqC G A k PF PG Cod kC kA Dom p o.
  Proof.
    intros (Hp & Hq2 & He & Hr) (_ & Ho' & He' & Hr'). unfold sigTmEqC.
    split; [assumption|]. split; [assumption|]. split; [eapply Typing.eq_trans; eassumption|].
    intros D r w Ho. destruct (Hr D r w Ho) as [H1 H2]. destruct (Hr' D r w Ho) as [H1' H2'].
    split; [eapply TF; eassumption|].
    intros h. destruct Hq2 as [_ Hc]. destruct (Hc D r w Ho) as [h1 _].
    eapply TG; [apply H2|]. apply (CG D r w _ h _ h1 H1). apply H2'.
  Qed.
End BinderPERC.


(** Extension packs, under conversion of the type and change of family. *)
Lemma extPackC_conv G A B k PF PF' kk A0 A0' b b' :
  tyeq G A B k -> (forall D r w, PackEq (PF D r w) (PF' D r w)) ->
  (forall b1, tmeq (erestr Pe :: G) b b1 A0 kk <-> tmeq (erestr Pe :: G) b' b1 A0' kk) ->
  (forall D r (w : wren D r G) b1, tmeq (erestr Pe :: D) (ren r b) b1 (ren r A0) kk <->
                                    tmeq (erestr Pe :: D) (ren r b') b1 (ren r A0') kk) ->
  PackEq (extPackC G A k PF kk A0 b) (extPackC G B k PF' kk A0' b').
Proof.
  intros HAB HF EB0 EB. split; [|split]; cbn.
  - intros C. split; intros (E & A1 & b1 & R & H1 & H2).
    + split; [eapply tyeq_trans; [apply tyeq_sym; exact HAB | exact E]|]. exists A1, b1. split; [exact R|].
      split; [intros D r w; apply (proj1 (HF D r w)); apply H1 | apply EB0; exact H2].
    + split; [eapply tyeq_trans; [exact HAB | exact E]|]. exists A1, b1. split; [exact R|].
      split; [intros D r w; apply (proj1 (HF D r w)); apply H1 | apply EB0; exact H2].
  - intros t. split; intros (T & Ho).
    + split; [eapply ty_conv; [exact T | exact HAB]|]. intros D r w b1 b2 E1 E2.
      apply (proj2 (proj2 (HF D r w))). apply Ho; apply EB; assumption.
    + split; [eapply ty_conv; [exact T | apply tyeq_sym; exact HAB]|]. intros D r w b1 b2 E1 E2.
      apply (proj2 (proj2 (HF D r w))). apply Ho; apply EB; assumption.
  - intros t u. split; intros (T1 & T2 & E & Ho).
    + split; [eapply ty_conv; [exact T1 | exact HAB]|]. split; [eapply ty_conv; [exact T2 | exact HAB]|].
      split; [eapply eq_conv; [exact E | exact HAB]|]. intros D r w b1 b2 E1 E2.
      apply (proj2 (proj2 (HF D r w))). apply Ho; apply EB; assumption.
    + split; [eapply ty_conv; [exact T1 | apply tyeq_sym; exact HAB]|].
      split; [eapply ty_conv; [exact T2 | apply tyeq_sym; exact HAB]|].
      split; [eapply eq_conv; [exact E | apply tyeq_sym; exact HAB]|]. intros D r w b1 b2 E1 E2.
      apply (proj2 (proj2 (HF D r w))). apply Ho; apply EB; assumption.
Qed.

Section ConvC.

  Definition LRpropsC G A k P : Prop :=
    (forall t u, pTmEq P t u -> pTmEq P u t) /\
    (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
    (forall B P', LRC G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

  Lemma conv_LRC0 G A B k P P' : (forall P0, LRC0 G B k P0 -> pEq P B -> pEq P0 A /\ PackEq P P0) ->
    LRC G B k P' -> pEq P B -> pEq P' A /\ PackEq P P'.
  Proof.
    intros H X HB. destruct (LRC_LRC0 _ _ _ _ X) as [P0 [X0 E0]]. destruct (H P0 X0 HB) as [H1 H2].
    split; [exact (PE_eq12 _ _ _ E0 H1) | eapply PackEq_trans2; eassumption].
  Qed.

  Ltac startC := split; [|split]; [intros ?t ?u ?Htu | intros ?t ?u ?v ?Htu ?Huv
    | intros ?B ?P' ?X ?HB; refine (conv_LRC0 _ _ _ _ _ _ _ X HB); clear X HB; intros ?P' ?X ?HB].
  Ltac inv_secondC := match goal with X : LRC0 _ _ _ _ |- _ => inversion X; subst; clear X end;
                      destrC; killC; try (same_whnfC; killC).

  Ltac conv_packC HAB :=
    pose proof (tyeq_iff2 _ _ _ _ HAB); pose proof (typ_iff2 _ _ _ _ HAB); pose proof (tmeq_iff2 _ _ _ _ HAB);
    pose proof (redTmC_iff _ _ _ _ HAB);
    try (match goal with Hp : haspred _ Pc |- _ => pose proof (nfC_iff _ _ _ _ HAB Hp);
           pose proof (nfK_iff _ _ _ _ HAB Hp); pose proof (nfK2_iff _ _ _ _ HAB Hp) end);
    pose proof (neNfC_iff _ _ _ _ HAB); pose proof (neNfC2_iff _ _ _ _ HAB);
    unfold PackEq; cbn; unfold irrTm, irrTmEq;
    split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs2; try reflexivity.

  Lemma props_propC G A : isty G A kP -> LRpropsC G A kP (propPack G A kP).
  Proof.
    intros HA. startC; cbn in *; unfold irrTmEq in *; destrC.
    - split; [assumption|]. split; [assumption|]. apply Typing.eq_sym; assumption.
    - split; [assumption|]. split; [assumption|]. eapply Typing.eq_trans; eassumption.
    - inv_secondC. cbn in *. split; [split; auto using tyeq_sym|].
      pose proof (tyeq_iff2 _ _ _ _ H0). pose proof (typ_iff2 _ _ _ _ H0). pose proof (tmeq_iff2 _ _ _ _ H0).
      unfold PackEq; cbn; unfold irrTm, irrTmEq. split; [intros ?C | split; [intros ?t | intros ?t ?u]];
      rw_iffs2; reflexivity.
  Qed.

  Lemma props_UC G A k k' : haspred G Pc -> notP k -> redTy G A (tsort k') k -> LRpropsC G A k (uPackC G A k k').
  Proof.
    intros Hp Hk0 HA. startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & N).
      split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      intros D r w. destruct (N D r w) as [vv [N1 N2]]. exists vv. split; assumption.
    - destruct Htu as (Ht & Hu & E1 & N1). destruct Huv as (_ & Hv & E2 & N2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      intros D r w. destruct (N1 D r w) as [v1 [M1 M2]]. destruct (N2 D r w) as [v2 [M3 M4]].
      exists v2. split; [exact (nfC_common_trans _ _ _ _ _ _ _ _ M1 M2 M3 M4) | exact M4].
    - inv_secondC. cbn in *. split; [split; auto using tyeq_sym|]. conv_packC H.
  Qed.

  Lemma props_neC G A k N : haspred G Pc -> notP k -> redTy G A N k -> neutral phe N -> LRpropsC G A k (nePackC G A k N).
  Proof.
    intros Hp Hk0 HA HN. startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & n & m & Rn & Rm & Nn & Nm & Hnf). split; [exact Hu|]. split; [exact Ht|].
      split; [apply Typing.eq_sym; exact E|]. exists m, n.
      split; [exact Rm|]. split; [exact Rn|]. split; [exact Nm|]. split; [exact Nn|]. apply neNfC2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & n & m & Rn & Rm & Nn & Nm & Hnf1).
      destruct Huv as (_ & Hv & E2 & m' & o & Rm' & Ro & Nm' & No & Hnf2).
      assert (m' = m) by (eapply redTmC_detC; [exact Rm' | exact (proj1 Nm') | exact Rm | exact (proj1 Nm)]). subst m'.
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      exists n, o. split; [exact Rn|]. split; [exact Ro|]. split; [exact Nn|]. split; [exact No|].
      eapply neNfC2_trans; eassumption.
    - inv_secondC. cbn in *.
      match goal with HAB : tyeq G A B k, HNN : tyeq G N ?N' k |- _ =>
        split;
        [ split; [apply tyeq_sym; exact HAB|]; exists N;
          split; [assumption|]; split; [assumption | apply tyeq_sym; exact HNN]
        | pose proof (tyeq_iff2 _ _ _ _ HNN); conv_packC HAB ] end.
  Qed.

  Lemma props_unitC G A k : notP k -> redTy G A tunitT k -> LRpropsC G A k (unitPackC G A k).
  Proof.
    intros Hk0 HA. startC; cbn in *; destrC.
    - split; [assumption|]. split; [assumption|]. apply Typing.eq_sym; assumption.
    - split; [assumption|]. split; [assumption|]. eapply Typing.eq_trans; eassumption.
    - inv_secondC. cbn in *. split; [split; auto using tyeq_sym|]. conv_packC H.
  Qed.

  Ltac use_convC :=
    repeat match goal with
           | C : forall B P', LRC ?G B ?k P' -> pEq ?P B -> _, X : LRC ?G ?B ?k ?Q, E : pEq ?P ?B |- _ =>
               destruct (C _ _ X E); clear C
           end.

  Lemma props_sumC G A k k0 A1 A2 P1 P2 : haspred G Pc -> notP k -> redTy G A (tsum k0 A1 A2) k ->
    LRC G A1 k0 P1 -> LRpropsC G A1 k0 P1 -> LRC G A2 k0 P2 -> LRpropsC G A2 k0 P2 ->
    LRpropsC G A k (sumPackC G A k P1 k0 P2 A1 A2).
  Proof.
    intros Hp Hk0 HA X1 (S1 & T1 & C1) X2 (S2 & T2 & C2). startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & wt & wu & Rt & Ru & Hc).
      split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      exists wu, wt. split; [exact Ru|]. split; [exact Rt|].
      destruct Hc as [(a & a' & -> & -> & Ha) | [(b & b' & -> & -> & Hb) | (Nt & Nu & Hnf)]].
      + left. exists a', a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right; left. exists b', b. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right; right. split; [exact Nu|]. split; [exact Nt|]. apply neNfC2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & wt & wu & Rt & Ru & Hc1).
      destruct Huv as (_ & Hv & E2 & wu' & wv & Ru' & Rv & Hc2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      destruct Hc1 as [(a & a' & -> & -> & Ha) | [(b & b' & -> & -> & Hb) | (Nt & Nu & Hnf1)]];
      destruct Hc2 as [(c & c' & -> & -> & Hc) | [(d & d' & -> & -> & Hd) | (Nu' & Nv & Hnf2)]];
      same_whnf_tmC; killC.
      + exists (tinl k0 a), (tinl k0 c'). split; [exact Rt|]. split; [exact Rv|]. left.
        exists a, c'. split; [reflexivity|]. split; [reflexivity|]. eauto.
      + exists (tinr k0 b), (tinr k0 d'). split; [exact Rt|]. split; [exact Rv|]. right; left.
        exists b, d'. split; [reflexivity|]. split; [reflexivity|]. eauto.
      + exists wt, wv. split; [exact Rt|]. split; [exact Rv|]. right; right.
        split; [exact Nt|]. split; [exact Nv|]. eapply neNfC2_trans; eassumption.
    - inv_secondC. cbn in *. use_convC. split.
      + split; [auto using tyeq_sym|]. do 2 eexists; split; [eassumption|]. split; eassumption.
      + unpack_PackEq2. conv_packC H.
  Qed.

  Lemma props_idC G A k kA A0 a b PA : haspred G Pc -> notP k -> redTy G A (tid kA A0 a b) k ->
    LRC G A0 kA PA -> LRpropsC G A0 kA PA ->
    LRpropsC G A k (idPackC G A k PA kA A0 a b).
  Proof.
    intros Hp Hk0 HA X1 (S1 & T1 & C1). startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & wt & wu & Rt & Ru & Hc).
      split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      exists wu, wt. split; [exact Ru|]. split; [exact Rt|].
      destruct Hc as [(x & y & -> & -> & Hxy) | (Nt & Nu & Hnf)].
      + left. exists y, x. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Nu|]. split; [exact Nt|]. apply neNfC2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & wt & wu & Rt & Ru & Hc1).
      destruct Huv as (_ & Hv & E2 & wu' & wv & Ru' & Rv & Hc2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      destruct Hc1 as [(x & y & -> & -> & Hxy) | (Nt & Nu & Hnf1)];
      destruct Hc2 as [(x' & y' & -> & -> & Hxy') | (Nu' & Nv & Hnf2)];
      same_whnf_tmC; killC.
      + exists (trefl kA x), (trefl kA y'). split; [exact Rt|]. split; [exact Rv|]. left.
        exists x, y'. split; [reflexivity|]. split; [reflexivity|]. eauto.
      + exists wt, wv. split; [exact Rt|]. split; [exact Rv|]. right.
        split; [exact Nt|]. split; [exact Nv|]. eapply neNfC2_trans; eassumption.
    - inv_secondC. cbn in *. use_convC.
      match goal with HAB : tyeq G A B k, HA0 : pEq PA ?A0', Ha : tmeq _ a ?a' A0 ?kk, Hb : tmeq _ b ?b' A0 ?kk,
                      Hp0 : pEq ?Q A0, EQ : PackEq PA ?Q |- _ =>
        assert (EA0 : tyeq (erestr Pe :: G) A0 A0' kk) by (apply e_tyeq; exact (LRC_pEq _ _ _ _ _ X1 HA0));
        split;
        [ split; [apply tyeq_sym; exact HAB|]; exists A0, a, b; split; [assumption|]; split; [exact Hp0|];
          split; (eapply eq_conv; [apply Typing.eq_sym; eassumption | exact EA0])
        | assert (forall x, tmeq (erestr Pe :: G) a x A0 kk <-> tmeq (erestr Pe :: G) a' x A0' kk)
            by (intros; split; intros;
                [ eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Ha | eassumption] | exact EA0]
                | eapply Typing.eq_trans; [exact Ha | eapply eq_conv; [eassumption | apply tyeq_sym; exact EA0]] ]);
          assert (forall x, tmeq (erestr Pe :: G) b x A0 kk <-> tmeq (erestr Pe :: G) b' x A0' kk)
            by (intros; split; intros;
                [ eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Hb | eassumption] | exact EA0]
                | eapply Typing.eq_trans; [exact Hb | eapply eq_conv; [eassumption | apply tyeq_sym; exact EA0]] ]);
          unpack_PackEq2; conv_packC HAB ] end.
  Qed.

  Lemma props_opencC G A k k0 A0 PA : notP k -> redTy G A (topen Pc k0 A0) k ->
    LRC G A0 k0 PA -> LRpropsC G A0 k0 PA -> LRpropsC G A k (opencPackC G A k PA k0 A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). startC; cbn in *; destrC.
    - split; [assumption|]. split; [assumption|]. split; [apply Typing.eq_sym; assumption|]. auto.
    - split; [assumption|]. split; [assumption|]. split; [eapply Typing.eq_trans; eassumption|]. eauto.
    - inv_secondC. cbn in *. use_convC. split.
      + split; [auto using tyeq_sym|]. eexists; split; eassumption.
      + unpack_PackEq2. pose proof (tyeq_iff2 _ _ _ _ H). pose proof (typ_iff2 _ _ _ _ H).
        pose proof (tmeq_iff2 _ _ _ _ H). unfold PackEq; cbn.
        split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs2; reflexivity.
  Qed.

  Lemma props_openeC G A k k0 A0 : notP k -> redTy G A (topen Pe k0 A0) k ->
    LRpropsC G A k (openePackC G A k A0 k0).
  Proof.
    intros Hk0 HA. startC; cbn in *; destrC.
    - split; [assumption|]. split; [assumption|]. apply Typing.eq_sym; assumption.
    - split; [assumption|]. split; [assumption|]. eapply Typing.eq_trans; eassumption.
    - inv_secondC. cbn in *. split.
      + split; [auto using tyeq_sym|]. eexists; split; [eassumption | apply tyeq_sym; assumption].
      + pose proof (tyeq_iff2 _ _ _ _ H). pose proof (typ_iff2 _ _ _ _ H). pose proof (tmeq_iff2 _ _ _ _ H).
        match goal with E0 : tyeq (erestr Pe :: G) A0 ?A0' ?kk |- _ =>
          assert (forall X, tyeq (erestr Pe :: G) A0 X kk <-> tyeq (erestr Pe :: G) A0' X kk)
            by (intros; split; intros; eapply tyeq_trans; eauto using tyeq_sym) end.
        unfold PackEq; cbn.
        split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs2; reflexivity.
  Qed.

  Lemma props_closedC G A k k0 A0 PA : haspred G Pc -> notP k -> redTy G A (tclosed Pe k0 A0) k ->
    LRC G A0 k0 PA -> LRpropsC G A0 k0 PA -> LRpropsC G A k (closedPackC G A k PA k0 A0).
  Proof.
    intros Hp Hk0 HA X1 (S1 & T1 & C1). startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & wt & wu & Rt & Ru & Hc).
      split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      exists wu, wt. split; [exact Ru|]. split; [exact Rt|].
      destruct Hc as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf)].
      + left. exists a', a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Nu|]. split; [exact Nt|]. apply neNfC2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & wt & wu & Rt & Ru & Hc1).
      destruct Huv as (_ & Hv & E2 & wu' & wv & Ru' & Rv & Hc2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      destruct Hc1 as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf1)];
      destruct Hc2 as [(c & c' & -> & -> & Hc) | (Nu' & Nv & Hnf2)];
      same_whnf_tmC; killC.
      + exists (tcbox Pe a), (tcbox Pe c'). split; [exact Rt|]. split; [exact Rv|]. left.
        exists a, c'. split; [reflexivity|]. split; [reflexivity|]. eauto.
      + exists wt, wv. split; [exact Rt|]. split; [exact Rv|]. right.
        split; [exact Nt|]. split; [exact Nv|]. eapply neNfC2_trans; eassumption.
    - inv_secondC. cbn in *. use_convC. split.
      + split; [auto using tyeq_sym|]. eexists; split; eassumption.
      + unpack_PackEq2. conv_packC H.
  Qed.

  Lemma props_flatC G A k k0 A0 PA : haspred G Pc -> notP k -> redTy G A (tflat k0 A0) k ->
    LRC (elock Mflat :: G) A0 k0 PA -> LRpropsC (elock Mflat :: G) A0 k0 PA -> LRpropsC G A k (flatPackC G A k PA k0 A0).
  Proof.
    intros Hp Hk0 HA X1 (S1 & T1 & C1). startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & wt & wu & Rt & Ru & Hc).
      split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      exists wu, wt. split; [exact Ru|]. split; [exact Rt|].
      destruct Hc as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf)].
      + left. exists a', a. split; [reflexivity|]. split; [reflexivity|]. auto.
      + right. split; [exact Nu|]. split; [exact Nt|]. apply neNfC2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & wt & wu & Rt & Ru & Hc1).
      destruct Huv as (_ & Hv & E2 & wu' & wv & Ru' & Rv & Hc2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      destruct Hc1 as [(a & a' & -> & -> & Ha) | (Nt & Nu & Hnf1)];
      destruct Hc2 as [(c & c' & -> & -> & Hc) | (Nu' & Nv & Hnf2)];
      same_whnf_tmC; killC.
      + exists (tfint a), (tfint c'). split; [exact Rt|]. split; [exact Rv|]. left.
        exists a, c'. split; [reflexivity|]. split; [reflexivity|]. eauto.
      + exists wt, wv. split; [exact Rt|]. split; [exact Rv|]. right.
        split; [exact Nt|]. split; [exact Nv|]. eapply neNfC2_trans; eassumption.
    - inv_secondC. cbn in *. use_convC. split.
      + split; [auto using tyeq_sym|]. eexists; split; eassumption.
      + unpack_PackEq2. conv_packC H.
  Qed.

  Lemma props_sharpC G A k k0 A0 PA : notP k -> redTy G A (tsharp k0 A0) k ->
    LRC G A0 k0 PA -> LRpropsC G A0 k0 PA -> LRpropsC G A k (sharpPackC G A k PA k0 A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). startC; cbn in *; destrC.
    - split; [assumption|]. split; [assumption|]. split; [apply Typing.eq_sym; assumption|]. auto.
    - split; [assumption|]. split; [assumption|]. split; [eapply Typing.eq_trans; eassumption|]. eauto.
    - inv_secondC. cbn in *. use_convC. split.
      + split; [auto using tyeq_sym|]. eexists; split; eassumption.
      + unpack_PackEq2. pose proof (tyeq_iff2 _ _ _ _ H). pose proof (typ_iff2 _ _ _ _ H).
        pose proof (tmeq_iff2 _ _ _ _ H). unfold PackEq; cbn.
        split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs2; reflexivity.
  Qed.

  Lemma props_extC G A k k0 A0 b PF : haspred G Pc -> notP k -> redTy G A (text Pe k0 A0 b) k ->
    (forall D r (w : wren D r G), LRC D (ren r A0) k0 (PF D r w)) ->
    (forall D r (w : wren D r G), LRpropsC D (ren r A0) k0 (PF D r w)) ->
    LRpropsC G A k (extPackC G A k PF k0 A0 b).
  Proof.
    intros Hp Hk0 HA XF IF. pose proof (isty_wf _ _ _ (redTy_isty_l2 _ _ _ _ HA)) as Hw. startC; cbn in *.
    - destruct Htu as (Ht & Hu & E & Ho). split; [exact Hu|]. split; [exact Ht|]. split; [apply Typing.eq_sym; exact E|].
      intros D r w b1 b2 E1 E2. apply (proj1 (IF D r w)). apply Ho; assumption.
    - destruct Htu as (Ht & Hu & E1 & Ho1). destruct Huv as (_ & Hv & E2 & Ho2).
      split; [exact Ht|]. split; [exact Hv|]. split; [eapply Typing.eq_trans; eassumption|].
      intros D r w b1 b2 Eb1 Eb2. eapply (proj1 (proj2 (IF D r w))); [apply Ho1; [exact Eb1 | exact Eb2] |].
      apply Ho2; assumption.
    - inv_secondC. cbn in *.
      match goal with
      | HAB : tyeq G A B k, H1 : forall D r w, pEq (PF D r w) (ren r ?A0'), Hb : tmeq _ b ?b' A0 ?kk,
        XF' : forall D r w, LRC D (ren r ?A0') ?kk (?PF' D r w) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r A0) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (EA : forall D r (w : wren D r G), tyeq (erestr Pe :: D) (ren r A0) (ren r A0') kk)
            by (intros D' r' w'; apply e_tyeq; exact (LRC_pEq _ _ _ _ _ (XF D' r' w') (H1 D' r' w')));
          assert (EA0 : tyeq (erestr Pe :: G) A0 A0' kk)
            by (pose proof (EA G (fun n => n) (wren_id _ Hw)) as E0; rewrite !ren_id in E0; exact E0);
          assert (EB : forall D r (w : wren D r G) b1,
                     tmeq (erestr Pe :: D) (ren r b) b1 (ren r A0) kk <-> tmeq (erestr Pe :: D) (ren r b') b1 (ren r A0') kk)
            by (intros D' r' w' b1; pose proof (ren_tmeq _ _ _ _ _ _ _ Hb (wren_restr Pe _ _ _ w')) as Hb';
                split; intros Hx;
                [ eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Hb' | exact Hx] | exact (EA _ _ w')]
                | eapply Typing.eq_trans; [exact Hb' | eapply eq_conv; [exact Hx | apply tyeq_sym; exact (EA _ _ w')]] ]);
          assert (EB0 : forall b1, tmeq (erestr Pe :: G) b b1 A0 kk <-> tmeq (erestr Pe :: G) b' b1 A0' kk)
            by (intros b1; split; intros Hx;
                [ eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Hb | exact Hx] | exact EA0]
                | eapply Typing.eq_trans; [exact Hb | eapply eq_conv; [exact Hx | apply tyeq_sym; exact EA0]] ]);
          split;
          [ split; [apply tyeq_sym; exact HAB|]; exists A0, b; split; [assumption|];
            split; [intros D' r' w'; apply (proj1 (CF D' r' w')) | apply EB0; apply eq_refl';
              exact (proj1 (e_tmeq_typ _ _ _ _ _ (hp_here _ _) Hb))]
          | exact (extPackC_conv _ _ _ _ _ _ _ _ _ _ _ HAB (fun D r w => proj2 (CF D r w)) EB0 EB) ]
      end.
  Qed.

  Ltac binder_factsC IG :=
    assert (SG : forall D r w a h t u, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption);
    assert (TG : forall D r w a h t u v, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u v -> pTmEq (_ D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).

  Lemma props_piC G A k kA kB F Gc PF PG : notP k -> redTy G A (tpi kA kB F Gc) k ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRpropsC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRpropsC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRpropsC G A k (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
                          (funTmC G A k PF PG (tapp kB) Gc kB False) (funTmEqC G A k PF PG (tapp kB) Gc kB False)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    startC; cbn in *.
    - eapply funTmEqC_sym; eauto.
    - eapply funTmEqC_trans; eauto.
    - unfold binderEqC in HB. inv_secondC.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LRC D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LRC D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LRC_pEq; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. split; [assumption|]. split; [intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binderC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTmC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEqC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_fallC G A k i kB F Gc PF PG : notP k -> redTy G A (tfall i kB F Gc) k ->
    (forall D r (w : wren D r G), LRC D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G), LRpropsC D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRpropsC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRpropsC G A k (mkPack (fun B => binderEqC G A k PF PG B (tfall i kB))
                          (funTmC G A k PF PG (tinst kB) Gc kB True) (funTmEqC G A k PF PG (tinst kB) Gc kB True)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    startC; cbn in *.
    - eapply funTmEqC_sym; eauto.
    - eapply funTmEqC_trans; eauto.
    - unfold binderEqC in HB. inv_secondC.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LRC D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LRC D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LRC_pEq; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. split; [assumption|]. split; [intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binderC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTmC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEqC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_sigC G A k kA kB F Gc PF PG : notP k -> redTy G A (tsig kA kB F Gc) k ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRpropsC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRpropsC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    LRpropsC G A k (mkPack (fun B => binderEqC G A k PF PG B (tsig kA kB))
                          (sigTmC G A k PF PG Gc kB kA F) (sigTmEqC G A k PF PG Gc kB kA F)).
  Proof.
    intros Hk0 HA XF IF XG IG HGeq.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    assert (SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t)
      by (intros; apply (proj1 (IF _ _ _)); assumption).
    assert (TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v)
      by (intros; eapply (proj1 (proj2 (IF _ _ _))); eassumption).
    assert (CG0 : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
               pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb))
      by (intros; eapply (proj2 (proj2 (IG _ _ _ _ _))); [apply XG | apply HGeq; assumption]).
    startC; cbn in *.
    - eapply sigTmEqC_sym; eauto.
    - eapply sigTmEqC_trans; eauto.
    - unfold binderEqC in HB. inv_secondC.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LRC D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LRC D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LRC_pEq; [apply (XG D' r' w' a' h1) | apply H2]);
          assert (HD : forall D r (w : wren D r G), tyeq D (ren r F) (ren r F0) ka)
            by (intros D' r' w'; eapply LRC_pEq; [apply (XF D' r' w') | apply H1])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. split; [assumption|]. split; [intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0)
          by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binderC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply sigTmC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
        * apply sigTmEqC_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
  Qed.

  Lemma props_convC G A k P Q : LRpropsC G A k P -> PackEq P Q -> LRpropsC G A k Q.
  Proof.
    intros (S & T & C) E. split; [|split].
    - intros t u H. apply (PE_tmeq12 _ _ _ _ E), S, (PE_tmeq22 _ _ _ _ E), H.
    - intros t u v H1 H2. apply (PE_tmeq12 _ _ _ _ E). eapply T; apply (PE_tmeq22 _ _ _ _ E); eassumption.
    - intros B P' X HB. destruct (C B P' X (PE_eq22 _ _ _ E HB)) as [H1 H2].
      split; [exact H1 | eapply PackEq_trans2; [apply PackEq_sym2; exact E | exact H2]].
  Qed.

  Theorem LRC_props G A k P : LRC G A k P -> LRpropsC G A k P.
  Proof.
    induction 1.
    - apply props_propC; assumption.
    - eapply props_UC; eassumption.
    - eapply props_neC; eassumption.
    - eapply props_unitC; eassumption.
    - eapply props_piC; eassumption.
    - eapply props_fallC; eassumption.
    - eapply props_sigC; eassumption.
    - eapply props_sumC; eassumption.
    - eapply props_idC; eassumption.
    - eapply props_opencC; eassumption.
    - eapply props_openeC; eassumption.
    - eapply props_closedC; eassumption.
    - eapply props_extC; eassumption.
    - eapply props_flatC; eassumption.
    - eapply props_sharpC; eassumption.
    - eapply props_convC; eassumption.
  Qed.
End ConvC.

(** ** Corollaries *)

Corollary LRC_tmsym G A k P t u : LRC G A k P -> pTmEq P t u -> pTmEq P u t.
Proof. intros X; apply (proj1 (LRC_props _ _ _ _ X)). Qed.

Corollary LRC_tmtrans G A k P t u v : LRC G A k P -> pTmEq P t u -> pTmEq P u v -> pTmEq P t v.
Proof. intros X; apply (proj1 (proj2 (LRC_props _ _ _ _ X))). Qed.

Corollary LRC_conv G A B k P P' : LRC G A k P -> LRC G B k P' -> pEq P B -> PackEq P P'.
Proof. intros X Y E; exact (proj2 (proj2 (proj2 (LRC_props _ _ _ _ X)) _ _ Y E)). Qed.

Corollary LRC_tysym G A B k P P' : LRC G A k P -> LRC G B k P' -> pEq P B -> pEq P' A.
Proof. intros X Y E; exact (proj1 (proj2 (proj2 (LRC_props _ _ _ _ X)) _ _ Y E)). Qed.
