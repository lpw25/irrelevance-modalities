(** * Symmetry, transitivity and conversion for the layer-e relation.

    For a reducible2 type [A] with pack [P]: term equality is symmetric and
    transitive, and if [P] says [A ≡ B] for a reducible2 [B] with pack [P'],
    then [P'] says [B ≡ A] and the two packs are equivalent. The three are
    proved together, by induction on the derivation for [A] and inversion
    of the one for [B]. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe MLRe NNfE NNfEAux MNf MLReProps.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Declarative conversion, as equivalences *)

Section DeclConv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma typ_iff2 t : typ G t A k <-> typ G t B k.
  Proof. split; intros; eapply ty_conv; eauto using tyeq_sym. Qed.

  Lemma tmeq_iff2 t u : tmeq G t u A k <-> tmeq G t u B k.
  Proof. split; intros; eapply eq_conv; eauto using tyeq_sym. Qed.

  Lemma tyeq_iff2 C : tyeq G A C k <-> tyeq G B C k.
  Proof. split; intros; eapply tyeq_trans; eauto using tyeq_sym. Qed.

  Lemma redTm_iff2 t u : redTm G t u A k <-> redTm G t u B k.
  Proof. unfold redTm. rewrite typ_iff2, typ_iff2, tmeq_iff2. reflexivity. Qed.

  Lemma wnf_iff2 t : wnf G t A k <-> wnf G t B k.
  Proof. unfold wnf. setoid_rewrite redTm_iff2. reflexivity. Qed.
End DeclConv.

Lemma redTm_det2 G t w w' A A' k k' :
  redTm G t w A k -> whnf phe w -> redTm G t w' A' k' -> whnf phe w' -> w = w'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det2; eassumption. Qed.

Ltac whnf_of'2 W :=
  first [ apply canonical_whnf2; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

(** Identify the normal forms of a term reached in two ways. *)
Ltac same_whnf_tm2 :=
  repeat match goal with
  | H1 : redTm ?G ?t ?W _ _, H2 : redTm ?G ?t ?W' _ _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTm_det2; [exact H1 | whnf_of'2 W | exact H2 | whnf_of'2 W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

(** Rewrite with every equivalence in the context. *)
Ltac rw_iffs2 :=
  repeat match goal with
         | E : forall _ _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         | E : forall _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         end.

Ltac unpack_PackEq2 :=
  repeat match goal with
         | H : PackEq _ _ |- _ =>
             let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
             destruct H as (E1 & E2 & E3)
         end.

(** Symmetric and transitive term equality in a pack. *)
Lemma per_left2 (R : tm -> tm -> Prop) a a' :
  (forall t u, R t u -> R u t) -> (forall t u v, R t u -> R u v -> R t v) -> R a a' ->
  forall x, R a x <-> R a' x.
Proof. intros Hs Ht H x; split; intros; eauto. Qed.

(** ** Binder predicates under type conversion and pack change *)

Section ElimConv.
  Variables (k kC : kind) (elim : tm -> tm -> tm) (A A' Cod Cod' : tm) (D : ctx) (r : nat -> nat).
  Hypothesis HA : tyeq D (ren r A) (ren r A') k.

  Lemma elimOk_conv2 a : tyeq D (codT Cod r a) (codT Cod' r a) kC ->
    elimOk A' k elim Cod' kC D r a -> elimOk A k elim Cod kC D r a.
  Proof.
    intros HC [H1 H2]. split.
    - intros f Hf. eapply ty_conv; [apply H1; eapply ty_conv; eassumption | apply tyeq_sym; exact HC].
    - intros f g Hfg. eapply eq_conv; [apply H2; eapply eq_conv; eassumption | apply tyeq_sym; exact HC].
  Qed.

  Lemma elimOk2_conv2 a b : tyeq D (codT Cod r a) (codT Cod' r a) kC ->
    elimOk2 A' k elim Cod' kC D r a b -> elimOk2 A k elim Cod kC D r a b.
  Proof.
    intros HC H f Hf. destruct (H f) as [H1 H2]; [eapply ty_conv; eassumption|].
    split; [eapply ty_conv | eapply eq_conv]; try eassumption; apply tyeq_sym; exact HC.
  Qed.
End ElimConv.

Section BinderConv1.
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

  Lemma tm_from'2 D r w a : pTm (PF' D r w) a -> pTm (PF D r w) a.
  Proof. apply (HF D r w). Qed.

  Lemma binderEq_conv12 C mk : binderEq G A k PF PG C mk -> binderEq G B k PF' PG' C mk.
  Proof.
    intros X. pose proof (binderEq_resp2 _ _ _ _ _ _ _ HF HG _ _ X) as [H1 H2].
    split; [eapply tyeq_trans; [apply tyeq_sym; exact HAB | exact H1] | exact H2].
  Qed.

  Lemma exTm2_conv1 ka kb p : exTm2 G A k PF PG ka kb p -> exTm2 G B k PF' PG' ka kb p.
  Proof.
    intros X. assert (X' : exTm2 G A k PF' PG' ka kb p) by (eapply exTm2_resp; [exact HF | exact HG | exact X]).
    destruct X' as [Ht Hr]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Ht|]. intros Hk.
    destruct (Hr Hk) as [v [Hv Hc]]. exists v. split; [apply (redTm_iff2 _ _ _ _ HAB); exact Hv|].
    destruct Hc as [Hc | [Hn Hnf]]; [left; exact Hc|].
    right. split; [exact Hn | exact (neNf_conv _ _ _ _ Hnf (tyeqc_rel _ _ _ _ Hk HAB))].
  Qed.

  Lemma exTmEq2_conv1 ka kb p q : exTmEq2 G A k PF PG ka kb p q -> exTmEq2 G B k PF' PG' ka kb p q.
  Proof.
    intros X. assert (X' : exTmEq2 G A k PF' PG' ka kb p q) by (eapply exTmEq2_resp; [exact HF | exact HG | exact X]).
    destruct X' as (Hp & Hq & He & Hr). unfold exTmEq2.
    split; [apply (typ_iff2 _ _ _ _ HAB); exact Hp|]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Hq|].
    split; [apply (tmeq_iff2 _ _ _ _ HAB); exact He|]. intros Hk.
    destruct (Hr Hk) as (vp & vq & Hvp & Hvq & Hc). exists vp, vq.
    split; [apply (redTm_iff2 _ _ _ _ HAB); exact Hvp|]. split; [apply (redTm_iff2 _ _ _ _ HAB); exact Hvq|].
    destruct Hc as [Hc | (Hn1 & Hn2 & Hnf)]; [left; exact Hc|].
    right. split; [exact Hn1|]. split; [exact Hn2 | exact (neNf2_conv _ _ _ _ _ Hnf (tyeqc_rel _ _ _ _ Hk HAB))].
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTm_conv12 irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G B k PF' PG' elim Cod' kC irr f.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw [H1 H2]].
    split; [apply (wnf_iff2 _ _ _ _ HAB); exact Hw|]. split.
    - intros D r w a h' Ho. pose proof (tm_from'2 D r w a h') as h. apply (HG D r w a h h'). apply H1.
      eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from'2 D r w a h') as h. apply (HG D r w a h h').
      apply H2; [apply tm_from'2; assumption | | |].
      + destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
      + eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
      + eapply elimOk2_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho2].
  Qed.

  Lemma funTmEq_conv12 irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G B k PF' PG' elim Cod' kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTm_conv12; assumption|]. split; [apply funTm_conv12; assumption|].
    split; [apply (tmeq_iff2 _ _ _ _ HAB); exact He|].
    intros Hk D r w a h' Ho. pose proof (tm_from'2 D r w a h') as h. apply (HG D r w a h h'). apply Hr; [exact Hk|].
    eapply elimOk_conv2; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.

  Lemma projOk_conv12 D r w : projOk G B k PF' Cod' kC kA Dom' D r w -> projOk G A k PF Cod kC kA Dom D r w.
  Proof.
    intros (H1 & H2 & H3 & H4). pose proof (ren_tyeq _ _ _ _ _ _ HAB w) as HA.
    unfold projOk. split; [|split; [|split]].
    - intros p Hp. eapply ty_conv; [apply H1; eapply ty_conv; eassumption | apply tyeq_sym; exact (HD _ _ w)].
    - intros p q Hp. eapply eq_conv; [apply H2; eapply eq_conv; eassumption | apply tyeq_sym; exact (HD _ _ w)].
    - intros p Hp Hf. assert (Hf' : pTm (PF' D r w) (tfst kA kC p)) by (apply (HF D r w); exact Hf).
      eapply ty_conv; [apply H3; [eapply ty_conv; eassumption | exact Hf'] | apply tyeq_sym; exact (HC _ _ w _ Hf')].
    - intros p q Hp Hf. assert (Hf' : pTm (PF' D r w) (tfst kA kC p)) by (apply (HF D r w); exact Hf).
      eapply eq_conv; [apply H4; [eapply eq_conv; eassumption | exact Hf'] | apply tyeq_sym; exact (HC _ _ w _ Hf')].
  Qed.

  Lemma sigTm_conv12 p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G B k PF' PG' Cod' kC kA Dom' p.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff2 _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [apply (wnf_iff2 _ _ _ _ HAB); exact Hw|]. intros D r w Ho.
    destruct (Hc D r w (projOk_conv12 _ _ _ Ho)) as [h Hs].
    exists (proj1 (proj1 (proj2 (HF D r w)) _) h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEq_conv12 p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G B k PF' PG' Cod' kC kA Dom' p q.
  Proof.
    intros (Hp & Hq2 & He & Hr). split; [apply sigTm_conv12; assumption|]. split; [apply sigTm_conv12; assumption|].
    split; [apply (tmeq_iff2 _ _ _ _ HAB); exact He|].
    intros Hk D r w Ho. destruct (Hr Hk D r w (projOk_conv12 _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). exact H1.
    - intros h'. pose proof (tm_from'2 D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
  Qed.
End BinderConv1.

(** Both directions, from hypotheses about one. *)
Section BinderConv.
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

  Let HF'2 : forall D r w, PackEq (PF' D r w) (PF D r w) := fun D r w => PackEq_sym2 _ _ (HF D r w).
  Let HG'2 : forall D r w a h h', PackEq (PG' D r w a h) (PG D r w a h') :=
    fun D r w a h h' => PackEq_sym2 _ _ (HG D r w a h' h).
  Let HBA2 : tyeq G B A k := tyeq_sym _ _ _ _ HAB.
  Let HC12 : forall D r (w : wren D r G) a (h' : pTm (PF' D r w) a), tyeq D (codT Cod r a) (codT Cod' r a) kC :=
    fun D r w a h' => HC D r w a (proj2 (proj1 (proj2 (HF D r w)) a) h').
  Let HC22 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a), tyeq D (codT Cod' r a) (codT Cod r a) kC :=
    fun D r w a h => tyeq_sym _ _ _ _ (HC D r w a h).

  Lemma binder_conv2 mk tmP tmP' tmE tmE' :
    (forall t, tmP t <-> tmP' t) -> (forall t u, tmE t u <-> tmE' t u) ->
    PackEq (mkPack (fun C => binderEq G A k PF PG C mk) tmP tmE)
           (mkPack (fun C => binderEq G B k PF' PG' C mk) tmP' tmE').
  Proof.
    intros H1 H2. split; [|split]; cbn; auto. intros C; split; intros X.
    - exact (binderEq_conv12 _ _ _ _ HAB _ _ _ _ HF HG _ _ X).
    - exact (binderEq_conv12 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ X).
  Qed.

  Lemma exTm2_conv ka kb t : exTm2 G A k PF PG ka kb t <-> exTm2 G B k PF' PG' ka kb t.
  Proof.
    split; intros X; [exact (exTm2_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ X)
                     | exact (exTm2_conv1 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ X)].
  Qed.

  Lemma exTmEq2_conv ka kb t u : exTmEq2 G A k PF PG ka kb t u <-> exTmEq2 G B k PF' PG' ka kb t u.
  Proof.
    split; intros X; [exact (exTmEq2_conv1 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ _ X)
                     | exact (exTmEq2_conv1 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ _ X)].
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTm_conv2 irr t : funTm G A k PF PG elim Cod kC irr t <-> funTm G B k PF' PG' elim Cod' kC irr t.
  Proof.
    split; intros X.
    - exact (funTm_conv12 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC12 _ _ _ X).
    - exact (funTm_conv12 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ HC22 _ _ _ X).
  Qed.

  Lemma funTmEq_conv2 irr t u : funTmEq G A k PF PG elim Cod kC irr t u <-> funTmEq G B k PF' PG' elim Cod' kC irr t u.
  Proof.
    split; intros X.
    - exact (funTmEq_conv12 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC12 _ _ _ _ X).
    - exact (funTmEq_conv12 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ HC22 _ _ _ _ X).
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.
  Let HD'2 : forall D r (w : wren D r G), tyeq D (ren r Dom') (ren r Dom) kA :=
    fun D r w => tyeq_sym _ _ _ _ (HD D r w).

  Lemma sigTm_conv2 t : sigTm G A k PF PG Cod kC kA Dom t <-> sigTm G B k PF' PG' Cod' kC kA Dom' t.
  Proof.
    split; intros X.
    - exact (sigTm_conv12 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC12 _ _ _ HD _ X).
    - exact (sigTm_conv12 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ HC22 _ _ _ HD'2 _ X).
  Qed.

  Lemma sigTmEq_conv2 t u : sigTmEq G A k PF PG Cod kC kA Dom t u <-> sigTmEq G B k PF' PG' Cod' kC kA Dom' t u.
  Proof.
    split; intros X.
    - exact (sigTmEq_conv12 _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC12 _ _ _ HD _ _ X).
    - exact (sigTmEq_conv12 _ _ _ _ HBA2 _ _ _ _ HF'2 HG'2 _ _ _ HC22 _ _ _ HD'2 _ _ X).
  Qed.
End BinderConv.

(** ** Symmetry and transitivity of binder predicates *)

Section BinderPER.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Hypothesis SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t.
  Hypothesis TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                          pTmEq (PG D r w a h) t v.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma funTmEq_sym2 irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k PF PG elim Cod kC irr g f.
  Proof.
    intros (Hf & Hg & He & Hr). unfold funTmEq.
    splits2; [assumption | assumption | apply Typing.eq_sym; assumption | intros Hk D r w a h Ho; apply SG, Hr; auto].
  Qed.

  Lemma funTmEq_trans2 irr f g h : funTmEq G A k PF PG elim Cod kC irr f g ->
    funTmEq G A k PF PG elim Cod kC irr g h -> funTmEq G A k PF PG elim Cod kC irr f h.
  Proof.
    intros (Hf & Hg & He & Hr) (_ & Hh & He' & Hr'). unfold funTmEq.
    splits2; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w a ha Ho. eapply TG; [apply Hr | apply Hr']; auto.
  Qed.

  Variables (kA : kind) (Dom : tm).
  Hypothesis SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t.
  Hypothesis TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v.
  Hypothesis CG : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
    pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb).

  Lemma sigTmEq_sym2 p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom q p.
  Proof.
    intros (Hp & Hq2 & He & Hr). unfold sigTmEq.
    splits2; [assumption | assumption | apply Typing.eq_sym; assumption |].
    intros Hk D r w Ho. destruct (Hr Hk D r w Ho) as [H1 H2]. split; [apply SF; assumption|].
    intros h. destruct Hp as [_ Hp']. destruct (Hp' Hk) as [_ Hc]. destruct (Hc D r w Ho) as [h0 _].
    apply (CG D r w _ h0 _ h H1). apply SG. apply H2.
  Qed.

  Lemma sigTmEq_trans2 p q o : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom q o ->
    sigTmEq G A k PF PG Cod kC kA Dom p o.
  Proof.
    intros (Hp & Hq2 & He & Hr) (_ & Ho' & He' & Hr'). unfold sigTmEq.
    splits2; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w Ho. destruct (Hr Hk D r w Ho) as [H1 H2]. destruct (Hr' Hk D r w Ho) as [H1' H2'].
    split; [eapply TF; eassumption|].
    intros h. destruct Hq2 as [_ Hq']. destruct (Hq' Hk) as [_ Hc]. destruct (Hc D r w Ho) as [h1 _].
    eapply TG; [apply H2|]. apply (CG D r w _ h _ h1 H1). apply H2'.
  Qed.

  Hypothesis CGc : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
    PackEq (PG D r w a ha) (PG D r w b hb).

  Lemma exTmEq2_sym ka kb p q : exTmEq2 G A k PF PG ka kb p q -> exTmEq2 G A k PF PG ka kb q p.
  Proof.
    unfold exTmEq2. intros (Hp & Hq & He & Hr).
    splits2; [assumption | assumption | apply Typing.eq_sym; assumption |].
    intros Hk. destruct (Hr Hk) as (vp & vq & Hvp & Hvq & Hc). exists vq, vp. splits2; try assumption.
    destruct Hc as [(a & t & b & u & -> & -> & W) | (Hn1 & Hn2 & Hnf)];
      [left | right; splits2; [assumption | assumption | apply neNf2_sym; assumption]].
    exists b, u, a, t. splits2; try reflexivity.
    intros D r w. destruct (W D r w) as [ha [hb (Ht & Hu & E)]]. exists hb, ha.
    split; [exact Hu|]. split; [exact Ht|].
    apply (CGc D r w _ ha _ hb). apply SG. exact E.
  Qed.

  Lemma exTmEq2_trans ka kb p q o : exTmEq2 G A k PF PG ka kb p q -> exTmEq2 G A k PF PG ka kb q o ->
    exTmEq2 G A k PF PG ka kb p o.
  Proof.
    unfold exTmEq2. intros (Hp & Hq & He & Hr) (_ & Ho & He' & Hr').
    splits2; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk. destruct (Hr Hk) as (vp & vq & Hvp & Hvq & Hc). destruct (Hr' Hk) as (vq' & vo & Hvq' & Hvo & Hc').
    exists vp, vo. split; [assumption|]. split; [assumption|].
    destruct Hc as [(a & t & b & u & -> & -> & W) | (Hn1 & Hn2 & Hnf)];
    destruct Hc' as [(b' & u' & c & v & -> & -> & W') | (Hn1' & Hn2' & Hnf')]; same_whnf_tm2; kill2.
    - left. exists a, t, c, v. splits2; try reflexivity. intros D r w.
      destruct (W D r w) as [ha [hb (Ht & _ & E1)]]. destruct (W' D r w) as [hb' [hc (_ & Hv & E2)]].
      exists ha, hc. split; [exact Ht|]. split; [exact Hv|].
      eapply TG; [exact E1|]. apply (CGc D r w _ hb' _ ha). exact E2.
    - right. splits2; try assumption. eapply neNf2_trans; eassumption.
  Qed.
End BinderPER.

Section Conv.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).

  Definition LRprops2 G A k P : Prop :=
    (forall t u, pTmEq P t u -> pTmEq P u t) /\
    (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
    (forall B P', LR2 l rec G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

  Lemma conv_LR02 G A B k P P' : (forall P0, LR02 l rec G B k P0 -> pEq P B -> pEq P0 A /\ PackEq P P0) ->
    LR2 l rec G B k P' -> pEq P B -> pEq P' A /\ PackEq P P'.
  Proof.
    intros H X HB. destruct (LR_LR02 _ _ _ _ _ _ X) as [P0 [X0 E0]]. destruct (H P0 X0 HB) as [H1 H2].
    split; [exact (PE_eq12 _ _ _ E0 H1) | eapply PackEq_trans2; eassumption].
  Qed.

  Ltac start2 := split; [|split]; [intros ?t ?u ?Htu | intros ?t ?u ?v ?Htu ?Huv
    | intros ?B ?P' ?X ?HB; refine (conv_LR02 _ _ _ _ _ _ _ X HB); clear X HB; intros ?P' ?X ?HB].
  Ltac inv_second2 := match goal with X : LR02 _ _ _ _ _ _ |- _ => inversion X; subst; clear X end;
                     destr2; kill2; try (same_whnf2; kill2).

  Lemma props_prop2 G A : isty G A kP -> LRprops2 G A kP (propPack G A kP).
  Proof.
    intros HA. start2; cbn in *; unfold irrTmEq in *; destr2.
    - splits2; auto using Typing.eq_sym.
    - splits2; eauto using Typing.eq_trans.
    - inv_second2. cbn in *. split; [split; auto using tyeq_sym|].
      pose proof (tyeq_iff2 _ _ _ _ H0). pose proof (typ_iff2 _ _ _ _ H0). pose proof (tmeq_iff2 _ _ _ _ H0).
      unfold PackEq; cbn; unfold irrTm, irrTmEq. split; [intros ?C | split; [intros ?t | intros ?t ?u]];
      rw_iffs2; reflexivity.
  Qed.

  Ltac conv_pack2 HAB :=
    pose proof (tyeq_iff2 _ _ _ _ HAB); pose proof (typ_iff2 _ _ _ _ HAB); pose proof (tmeq_iff2 _ _ _ _ HAB);
    pose proof (redTm_iff2 _ _ _ _ HAB); pose proof (wnf_iff2 _ _ _ _ HAB);
    unfold PackEq; cbn; unfold irrTm, irrTmEq;
    split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs2; try reflexivity.

  Lemma props_U2 G A k k' : notP k -> redTy G A (tsort k') k -> LRprops2 G A k (uPack G A k rec k').
  Proof.
    intros Hk0 HA. start2; cbn in *; destr2.
    - splits2; [assumption | assumption | apply Typing.eq_sym; assumption |].
      intros Hk. match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hn1 & Hn2 & Hu) end.
      splits2; [exact Hn2 | exact Hn1 |]. destruct Hu as [P0 [[X1] [[P1 [X2]] HE]]].
      exists P1. splits2; [constructor; exact X2 | exists P0; constructor; exact X1 |].
      exact (proj1 (Hrec_conv _ _ _ _ X1 _ _ X2 HE)).
    - splits2; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
      intros Hk.
      match goal with H1 : rel k -> hasnf t /\ _, H2 : rel k -> hasnf u /\ hasnf v /\ _ |- _ =>
        destruct (H1 Hk) as (Hn1 & _ & Hu1); destruct (H2 Hk) as (_ & Hn3 & Hu2) end.
      splits2; [exact Hn1 | exact Hn3 |].
      destruct Hu1 as [Pt [[Xt] [[Pu [Xu]] E1]]]. destruct Hu2 as [Pu' [[Xu'] [[Pv [Xv]] E2]]].
      exists Pt; splits2; [constructor; exact Xt | exists Pv; constructor; exact Xv |].
      apply (proj2 (Hrec_conv _ _ _ _ Xt _ _ Xu E1)).
      apply (proj2 (Hrec_conv _ _ _ _ Xu' _ _ Xu (Hrec_refl _ _ _ _ Xu'))). exact E2.
    - inv_second2. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack2 H.
  Qed.

  Lemma props_ne2 G A k N : notP k -> redTy G A N k -> neutral phe N -> LRprops2 G A k (nePack2 G A k N).
  Proof.
    intros Hk0 HA HN. start2; cbn in *.
    - destruct Htu as (Ht & Hu & E & Hn). splits2; [exact Hu | exact Ht | apply Typing.eq_sym; exact E |].
      intros Hk. destruct (Hn Hk) as (n & m & Rn & Rm & Nn & Nm & Hnf). exists m, n.
      splits2; try assumption. apply neNf2_sym; exact Hnf.
    - destruct Htu as (Ht & Hu & E1 & Hn1). destruct Huv as (_ & Hv & E2 & Hn2).
      splits2; [exact Ht | exact Hv | eapply Typing.eq_trans; eassumption |].
      intros Hk. destruct (Hn1 Hk) as (n & m & Rn & Rm & Nn & Nm & Hnf1).
      destruct (Hn2 Hk) as (m' & o & Rm' & Ro & Nm' & No & Hnf2).
      assert (m' = m) by (eapply redTm_det2; [exact Rm' | exact (proj1 Nm') | exact Rm | exact (proj1 Nm)]). subst m'.
      exists n, o. splits2; try assumption. eapply neNf2_trans; eassumption.
    - inv_second2. cbn in *.
      match goal with HAB : tyeq G A B k, HNN : tyeq G N ?N' k, HT : nfTyEq G N ?N' k |- _ =>
        split;
        [ split; [apply tyeq_sym; exact HAB|]; exists N;
          splits2; [assumption | assumption | apply tyeq_sym; exact HNN | apply nfTyEq_sym; exact HT]
        | pose proof (tyeq_iff2 _ _ _ _ HNN); pose proof (nfTyEq_iff _ _ _ _ HT);
          destruct (rel_dec k) as [Hr|Hr];
          [ pose proof (neNf_iff _ _ _ (tyeqc_rel _ _ _ _ Hr HAB)); pose proof (neNf2_iff _ _ _ (tyeqc_rel _ _ _ _ Hr HAB));
            conv_pack2 HAB
          | conv_pack2 HAB; intuition ] ] end.
  Qed.

  Lemma props_unit2 G A k : notP k -> redTy G A tunitT k -> LRprops2 G A k (unitPack G A k).
  Proof.
    intros Hk0 HA. start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym; intros Hk; specialize (H2 Hk); destr2; split; assumption.
    - splits2; eauto using Typing.eq_trans; intros Hk; specialize (H2 Hk); specialize (H6 Hk); destr2;
        split; assumption.
    - inv_second2. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack2 H.
  Qed.

  Ltac use_conv2 :=
    repeat match goal with
           | C : forall B P', LR2 _ _ ?G B ?k P' -> pEq ?P B -> _, X : LR2 _ _ ?G ?B ?k ?Q, E : pEq ?P ?B |- _ =>
               destruct (C _ _ X E); clear C
           end.

  Lemma props_sum2 G A k k0 A1 A2 P1 P2 : notP k -> redTy G A (tsum k0 A1 A2) k ->
    LR2 l rec G A1 k0 P1 -> LRprops2 G A1 k0 P1 -> LR2 l rec G A2 k0 P2 -> LRprops2 G A2 k0 P2 ->
    LRprops2 G A k (sumPack2 G A k P1 k0 P2 A1 A2).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) X2 (S2 & T2 & C2). start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr2.
      do 2 eexists; splits2; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | [H5 | H5]] end; destr2; subst.
      + left. do 2 eexists; splits2; [reflexivity | reflexivity | auto].
      + right; left. do 2 eexists; splits2; [reflexivity | reflexivity | auto].
      + right; right; splits2; try assumption. apply neNf2_sym; assumption.
    - splits2; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr2.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr2; subst;
        same_whnf_tm2; kill2.
      + do 2 eexists; splits2; try eassumption. left. do 2 eexists; splits2; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits2; try eassumption. right; left. do 2 eexists; splits2; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits2; try eassumption. right; right; splits2; try assumption. eapply neNf2_trans; eassumption.
    - inv_second2. cbn in *. use_conv2. split.
      + split; [auto using tyeq_sym|]. do 2 eexists; splits2; eassumption.
      + unpack_PackEq2. destruct (rel_dec k) as [Hr|Hr];
          [ pose proof (neNf_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H)); pose proof (neNf2_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H));
            conv_pack2 H
          | conv_pack2 H; intuition ].
  Qed.

  Lemma props_id2 G A k kA A0 a b PA : notP k -> redTy G A (tid kA A0 a b) k ->
    LR2 l rec G A0 kA PA -> LRprops2 G A0 kA PA -> pTm PA a -> pTm PA b ->
    LRprops2 G A k (idPack2 G A k PA kA A0 a b).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) Ha Hb. start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr2.
      do 2 eexists; splits2; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | H5] end; destr2; subst.
      + left. do 2 eexists; splits2; [reflexivity | reflexivity | auto ..].
      + right; splits2; try assumption. apply neNf2_sym; assumption.
    - splits2; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr2.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr2; subst; same_whnf_tm2; kill2.
      + do 2 eexists; splits2; try eassumption. left. do 2 eexists; splits2; [reflexivity | reflexivity | eauto ..].
      + do 2 eexists; splits2; try eassumption. right; splits2; try assumption. eapply neNf2_trans; eassumption.
    - inv_second2. cbn in *. use_conv2. unpack_PackEq2.
      match goal with Ha' : pTmEq PA a ?a', Hb' : pTmEq PA b ?b', E1 : forall t u, pTmEq PA t u <-> pTmEq ?Q t u |- _ =>
        assert (Ea : forall x, pTmEq Q a x <-> pTmEq Q a' x)
          by (intros; rewrite <- !E1; apply per_left2; auto);
        assert (Eb : forall x, pTmEq Q b x <-> pTmEq Q b' x)
          by (intros; rewrite <- !E1; apply per_left2; auto);
        split; [split; [auto using tyeq_sym|]; do 3 eexists; splits2; try eassumption;
                apply E1, S1; assumption |]
      end.
      + destruct (rel_dec k) as [Hr|Hr];
          [ pose proof (neNf_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H)); pose proof (neNf2_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H));
            conv_pack2 H
          | conv_pack2 H; intuition ].
  Qed.

  Lemma props_open2 G A k P k0 A0 PA : notP k -> redTy G A (topen P k0 A0) k ->
    LR2 l rec G A0 k0 PA -> LRprops2 G A0 k0 PA -> LRprops2 G A k (openPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr2. splits2; auto.
    - splits2; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr2.
      splits2; eauto.
    - inv_second2. cbn in *. use_conv2. split.
      + split; [auto using tyeq_sym|]. eexists; splits2; eassumption.
      + unpack_PackEq2. conv_pack2 H.
  Qed.

  Lemma props_closed2 G A k P k0 A0 PA : notP k -> redTy G A (tclosed P k0 A0) k ->
    LR2 l rec G A0 k0 PA -> LRprops2 G A0 k0 PA -> LRprops2 G A k (closedPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start2; cbn in *; unfold irrTmEq in *; destr2.
    - splits2; auto using Typing.eq_sym.
    - splits2; eauto using Typing.eq_trans.
    - inv_second2. cbn in *. use_conv2. split.
      + split; [auto using tyeq_sym|]. eexists; splits2; eassumption.
      + unpack_PackEq2. conv_pack2 H.
  Qed.

  Ltac binder_facts2 IF IG :=
    assert (SG : forall D r w a h t u, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption);
    assert (TG : forall D r w a h t u v, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u v -> pTmEq (_ D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).

  Lemma props_pi2 G A k kA kB F Gc PF PG : notP k -> redTy G A (tpi kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops2 G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                          (funTm G A k PF PG (tapp kB) Gc kB False) (funTmEq G A k PF PG (tapp kB) Gc kB False)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start2; cbn in *.
    - eapply funTmEq_sym2; eauto.
    - eapply funTmEq_trans2; eauto.
    - unfold binderEq in HB. inv_second2.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR2 _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR2 _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq2; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits2; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEq_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_fall2 G A k kA kB F Gc PF PG : notP k -> redTy G A (tfall kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops2 G A k (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
                          (funTm G A k PF PG (tinst kB) Gc kB True) (funTmEq G A k PF PG (tinst kB) Gc kB True)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start2; cbn in *.
    - eapply funTmEq_sym2; eauto.
    - eapply funTmEq_trans2; eauto.
    - unfold binderEq in HB. inv_second2.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR2 _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR2 _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq2; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits2; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEq_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_exists2 G A k kA kB F Gc PF PG : notP k -> redTy G A (texists kA kB F Gc) k ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops2 D (ren r F) kA (PF D r w)) ->
    LRprops2 G A k (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
                          (exTm2 G A k PF PG kA kB) (exTmEq2 G A k PF PG kA kB)).
  Proof.
    intros Hk0 HA XG IG HGeq XF IF.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    assert (CG0 : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
               PackEq (PG D r w a ha) (PG D r w b hb))
      by (intros; eapply (proj2 (proj2 (IG _ _ _ _ _))); [apply XG | apply HGeq; assumption]).
    start2; cbn in *.
    - eapply exTmEq2_sym; eauto.
    - eapply exTmEq2_trans; eauto.
    - unfold binderEq in HB. inv_second2.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR2 _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR2 _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits2; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply exTm2_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
        * apply exTmEq2_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
  Qed.

  Lemma props_sig2 G A k kA kB F Gc PF PG : notP k -> redTy G A (tsig kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    LRprops2 G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
                          (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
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
    start2; cbn in *.
    - eapply sigTmEq_sym2; eauto.
    - eapply sigTmEq_trans2; eauto.
    - unfold binderEq in HB. inv_second2.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR2 _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR2 _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq2; [apply (XG D' r' w' a' h1) | apply H2]);
          assert (HD : forall D r (w : wren D r G), tyeq D (ren r F) (ren r F0) ka)
            by (intros D' r' w'; eapply LR_pEq2; [apply (XF D' r' w') | apply H1])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits2; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0)
          by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply sigTm_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
        * apply sigTmEq_conv2; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
  Qed.

  Lemma props_flat2 G A k k0 A0 PA : notP k -> redTy G A (tflat k0 A0) k ->
    LR2 l rec (elock Mflat :: G) A0 k0 PA -> LRprops2 (elock Mflat :: G) A0 k0 PA ->
    LRprops2 G A k (flatPack2 G A k PA k0 A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr2.
      do 2 eexists; splits2; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | H5] end; destr2; subst.
      + left. do 2 eexists; splits2; [reflexivity | reflexivity | auto].
      + right; splits2; try assumption. apply neNf2_sym; assumption.
    - splits2; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr2.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr2; subst;
        same_whnf_tm2; kill2.
      + do 2 eexists; splits2; try eassumption. left. do 2 eexists; splits2; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits2; try eassumption. right; splits2; try assumption. eapply neNf2_trans; eassumption.
    - inv_second2. cbn in *. use_conv2. split.
      + split; [auto using tyeq_sym|]. eexists; splits2; eassumption.
      + unpack_PackEq2. destruct (rel_dec k) as [Hr|Hr];
          [ pose proof (neNf_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H)); pose proof (neNf2_iff _ _ _ (tyeqc_rel _ _ _ _ Hr H));
            conv_pack2 H
          | conv_pack2 H; intuition ].
  Qed.

  Lemma props_sharp2 G A k k0 A0 PA : notP k -> redTy G A (tsharp k0 A0) k ->
    LR2 l rec G A0 k0 PA -> LRprops2 G A0 k0 PA -> LRprops2 G A k (sharpPack G A k PA k0 A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start2; cbn in *; destr2.
    - splits2; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr2. splits2; auto.
    - splits2; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr2.
      splits2; eauto.
    - inv_second2. cbn in *. use_conv2. split.
      + split; [auto using tyeq_sym|]. eexists; splits2; eassumption.
      + unpack_PackEq2. conv_pack2 H.
  Qed.

  Lemma props_conv2 G A k P Q : LRprops2 G A k P -> PackEq P Q -> LRprops2 G A k Q.
  Proof.
    intros (S & T & C) E. split; [|split].
    - intros t u H. apply (PE_tmeq12 _ _ _ _ E), S, (PE_tmeq22 _ _ _ _ E), H.
    - intros t u v H1 H2. apply (PE_tmeq12 _ _ _ _ E). eapply T; apply (PE_tmeq22 _ _ _ _ E); eassumption.
    - intros B P' X HB. destruct (C B P' X (PE_eq22 _ _ _ E HB)) as [H1 H2].
      split; [exact H1 | eapply PackEq_trans2; [apply PackEq_sym2; exact E | exact H2]].
  Qed.

  Theorem LR_props2 G A k P : LR2 l rec G A k P -> LRprops2 G A k P.
  Proof.
    induction 1.
    - apply props_prop2; assumption.
    - eapply props_U2; eassumption.
    - eapply props_ne2; eassumption.
    - eapply props_unit2; eassumption.
    - eapply props_pi2; eassumption.
    - eapply props_fall2; eassumption.
    - eapply props_exists2; eassumption.
    - eapply props_sig2; eassumption.
    - eapply props_sum2; eassumption.
    - eapply props_id2; eassumption.
    - eapply props_open2; eassumption.
    - eapply props_closed2; eassumption.
    - eapply props_flat2; eassumption.
    - eapply props_sharp2; eassumption.
    - eapply props_conv2; eassumption.
  Qed.
End Conv.

(** ** At every level *)

From IGTT Require Import MLReRefl.

Definition LRlprops2 (l : nat) G A k P : Prop :=
  (forall t u, pTmEq P t u -> pTmEq P u t) /\
  (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
  (forall B P', LRl2 l G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

Lemma LRl_tyrefl2 l : forall G A k P, LRl2 l G A k P -> pEq P A.
Proof.
  induction l; cbn; intros G A k P X; eapply LR_tyrefl2; try exact X.
  - intros; contradiction.
  - exact IHl.
Qed.

Theorem LRl_props2 l : forall G A k P, LRl2 l G A k P -> LRlprops2 l G A k P.
Proof.
  induction l; intros G A k P X.
  - cbn in X. apply (LR_props2 0 (fun _ _ _ _ => False)); [intros; contradiction | intros; contradiction | exact X].
  - cbn in X. apply (LR_props2 (S l) (LRl2 l)); [exact (LRl_tyrefl2 l) | | exact X].
    intros G0 X0 k0 P0 H0 Y P' H1 H2. destruct (IHl _ _ _ _ H0) as (_ & _ & C).
    destruct (C _ _ H1 H2) as [S [E _]]. split; [exact S | exact E].
Qed.

Corollary LRl_tmsym2 l G A k P t u : LRl2 l G A k P -> pTmEq P t u -> pTmEq P u t.
Proof. intros X; apply (proj1 (LRl_props2 l _ _ _ _ X)). Qed.

Corollary LRl_tmtrans2 l G A k P t u v : LRl2 l G A k P -> pTmEq P t u -> pTmEq P u v -> pTmEq P t v.
Proof. intros X; apply (proj1 (proj2 (LRl_props2 l _ _ _ _ X))). Qed.

Corollary LRl_conv2 l G A B k P P' : LRl2 l G A k P -> LRl2 l G B k P' -> pEq P B -> PackEq P P'.
Proof. intros X Y E; exact (proj2 (proj2 (proj2 (LRl_props2 l _ _ _ _ X)) _ _ Y E)). Qed.

Corollary LRl_tysym2 l G A B k P P' : LRl2 l G A k P -> LRl2 l G B k P' -> pEq P B -> pEq P' A.
Proof. intros X Y E; exact (proj1 (proj2 (proj2 (LRl_props2 l _ _ _ _ X)) _ _ Y E)). Qed.
