(** * Symmetry, transitivity and conversion for the layer-e relation.

    For a reducible type [A] with pack [P]: term equality is symmetric and
    transitive, and if [P] says [A ≡ B] for a reducible [B] with pack [P'],
    then [P'] says [B ≡ A] and the two packs are equivalent. The three are
    proved together, by induction on the derivation for [A] and inversion
    of the one for [B]. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps NLReRefl NLReConv NLRg NLRgProps NLRgWk NLRgRefl.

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


Ltac destr_g := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits_g := repeat match goal with |- _ /\ _ => split end.

(** ** Declarative conversion, as equivalences *)

Section DeclConv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma typ_iff_g t : typ G t A k <-> typ G t B k.
  Proof. split; intros; eapply ty_conv; eauto using tyeq_sym. Qed.

  Lemma tmeq_iff_g t u : tmeq G t u A k <-> tmeq G t u B k.
  Proof. split; intros; eapply eq_conv; eauto using tyeq_sym. Qed.

  Lemma tyeq_iff_g C : tyeq G A C k <-> tyeq G B C k.
  Proof. split; intros; eapply tyeq_trans; eauto using tyeq_sym. Qed.

  Lemma redTm_iff_g t u : redTm G t u A k <-> redTm G t u B k.
  Proof. unfold redTmg. rewrite typ_iff_g, typ_iff_g, tmeq_iff_g. reflexivity. Qed.

  Lemma wnf_iff_g t : wnf G t A k <-> wnf G t B k.
  Proof. unfold wnfg. setoid_rewrite redTm_iff_g. reflexivity. Qed.
End DeclConv.

Lemma redTm_det_g G t w w' A A' k k' :
  redTm G t w A k -> whnf ph w -> redTm G t w' A' k' -> whnf ph w' -> w = w'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det; eassumption. Qed.

Ltac whnf_of'_g W :=
  first [ apply canonical_whnf; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

(** Identify the normal forms of a term reached in two ways. *)
Ltac same_whnf_tm_g :=
  repeat match goal with
  | H1 : redTm ?G ?t ?W _ _, H2 : redTm ?G ?t ?W' _ _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTm_det_g; [exact H1 | whnf_of'_g W | exact H2 | whnf_of'_g W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

(** Rewrite with every equivalence in the context. *)
Ltac rw_iffs_g :=
  repeat match goal with
         | E : forall _ _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         | E : forall _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         end.

Ltac unpack_PackEq_g :=
  repeat match goal with
         | H : PackEq _ _ |- _ =>
             let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
             destruct H as (E1 & E2 & E3)
         end.

(** Symmetric and transitive term equality in a pack. *)
Lemma per_left_g (R : tm -> tm -> Prop) a a' :
  (forall t u, R t u -> R u t) -> (forall t u v, R t u -> R u v -> R t v) -> R a a' ->
  forall x, R a x <-> R a' x.
Proof. intros Hs Ht H x; split; intros; eauto. Qed.

(** ** Binder predicates under type conversion and pack change *)

Section ElimConv.
  Variables (k kC : kind) (elim : tm -> tm -> tm) (A A' Cod Cod' : tm) (D : ctx) (r : nat -> nat).
  Hypothesis HA : tyeq D (ren r A) (ren r A') k.

  Lemma elimOk_conv_g a : tyeq D (codT Cod r a) (codT Cod' r a) kC ->
    elimOk A' k elim Cod' kC D r a -> elimOk A k elim Cod kC D r a.
  Proof.
    intros HC [H1 H2]. split.
    - intros f Hf. eapply ty_conv; [apply H1; eapply ty_conv; eassumption | apply tyeq_sym; exact HC].
    - intros f g Hfg. eapply eq_conv; [apply H2; eapply eq_conv; eassumption | apply tyeq_sym; exact HC].
  Qed.

  Lemma elimOk2_conv_g a b : tyeq D (codT Cod r a) (codT Cod' r a) kC ->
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

  Lemma tm_from'_g D r w a : pTm (PF' D r w) a -> pTm (PF D r w) a.
  Proof. apply (HF D r w). Qed.

  Lemma binderEq_conv1_g C mk : binderEq G A k PF PG C mk -> binderEq G B k PF' PG' C mk.
  Proof.
    intros X. pose proof (binderEq_resp_g _ _ _ _ _ _ _ HF HG _ _ X) as [H1 H2].
    split; [eapply tyeq_trans; [apply tyeq_sym; exact HAB | exact H1] | exact H2].
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTm_conv1_g irr f : funTm G A k PF PG elim Cod kC irr f -> funTm G B k PF' PG' elim Cod' kC irr f.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff_g _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw [H1 H2]].
    split; [apply (wnf_iff_g _ _ _ _ HAB); exact Hw|]. split.
    - intros D r w a h' Ho. pose proof (tm_from'_g D r w a h') as h. apply (HG D r w a h h'). apply H1.
      eapply elimOk_conv_g; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
    - intros D r w a b h' hb' Hab Ho Ho2. pose proof (tm_from'_g D r w a h') as h. apply (HG D r w a h h').
      apply H2; [apply tm_from'_g; assumption | | |].
      + destruct Hab as [Hi|Hab]; [left; assumption | right; apply (HF D r w); assumption].
      + eapply elimOk_conv_g; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
      + eapply elimOk2_conv_g; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho2].
  Qed.

  Lemma funTmEq_conv1_g irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G B k PF' PG' elim Cod' kC irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). split; [apply funTm_conv1_g; assumption|]. split; [apply funTm_conv1_g; assumption|].
    split; [apply (tmeq_iff_g _ _ _ _ HAB); exact He|].
    intros Hk D r w a h' Ho. pose proof (tm_from'_g D r w a h') as h. apply (HG D r w a h h'). apply Hr; [exact Hk|].
    eapply elimOk_conv_g; [eapply ren_tyeq; eassumption | exact (HC _ _ w _ h') | exact Ho].
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.

  Lemma projOk_conv1_g D r w : projOk G B k PF' Cod' kC kA Dom' D r w -> projOk G A k PF Cod kC kA Dom D r w.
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

  Lemma sigTm_conv1_g p : sigTm G A k PF PG Cod kC kA Dom p -> sigTm G B k PF' PG' Cod' kC kA Dom' p.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff_g _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [apply (wnf_iff_g _ _ _ _ HAB); exact Hw|]. intros D r w Ho.
    destruct (Hc D r w (projOk_conv1_g _ _ _ Ho)) as [h Hs].
    exists (proj1 (proj1 (proj2 (HF D r w)) _) h). apply (HG D r w _ h). exact Hs.
  Qed.

  Lemma sigTmEq_conv1_g p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G B k PF' PG' Cod' kC kA Dom' p q.
  Proof.
    intros (Hp & Hq & He & Hr). split; [apply sigTm_conv1_g; assumption|]. split; [apply sigTm_conv1_g; assumption|].
    split; [apply (tmeq_iff_g _ _ _ _ HAB); exact He|].
    intros Hk D r w Ho. destruct (Hr Hk D r w (projOk_conv1_g _ _ _ Ho)) as [H1 H2]. split.
    - apply (HF D r w). exact H1.
    - intros h'. pose proof (tm_from'_g D r w _ h') as h. apply (HG D r w _ h h'). apply H2.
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

  Let HF'_g : forall D r w, PackEq (PF' D r w) (PF D r w) := fun D r w => PackEq_sym _ _ (HF D r w).
  Let HG'_g : forall D r w a h h', PackEq (PG' D r w a h) (PG D r w a h') :=
    fun D r w a h h' => PackEq_sym _ _ (HG D r w a h' h).
  Let HBA_g : tyeq G B A k := tyeq_sym _ _ _ _ HAB.
  Let HC1_g : forall D r (w : wren D r G) a (h' : pTm (PF' D r w) a), tyeq D (codT Cod r a) (codT Cod' r a) kC :=
    fun D r w a h' => HC D r w a (proj2 (proj1 (proj2 (HF D r w)) a) h').
  Let HC2_g : forall D r (w : wren D r G) a (h : pTm (PF D r w) a), tyeq D (codT Cod' r a) (codT Cod r a) kC :=
    fun D r w a h => tyeq_sym _ _ _ _ (HC D r w a h).

  Lemma binder_conv_g mk tmP tmP' tmE tmE' :
    (forall t, tmP t <-> tmP' t) -> (forall t u, tmE t u <-> tmE' t u) ->
    PackEq (mkPack (fun C => binderEq G A k PF PG C mk) tmP tmE)
           (mkPack (fun C => binderEq G B k PF' PG' C mk) tmP' tmE').
  Proof.
    intros H1 H2. split; [|split]; cbn; auto. intros C; split; intros X.
    - exact (binderEq_conv1_g _ _ _ _ HAB _ _ _ _ HF HG _ _ X).
    - exact (binderEq_conv1_g _ _ _ _ HBA_g _ _ _ _ HF'_g HG'_g _ _ X).
  Qed.

  Variable elim : tm -> tm -> tm.

  Lemma funTm_conv_g irr t : funTm G A k PF PG elim Cod kC irr t <-> funTm G B k PF' PG' elim Cod' kC irr t.
  Proof.
    split; intros X.
    - exact (funTm_conv1_g _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1_g _ _ _ X).
    - exact (funTm_conv1_g _ _ _ _ HBA_g _ _ _ _ HF'_g HG'_g _ _ _ HC2_g _ _ _ X).
  Qed.

  Lemma funTmEq_conv_g irr t u : funTmEq G A k PF PG elim Cod kC irr t u <-> funTmEq G B k PF' PG' elim Cod' kC irr t u.
  Proof.
    split; intros X.
    - exact (funTmEq_conv1_g _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1_g _ _ _ _ X).
    - exact (funTmEq_conv1_g _ _ _ _ HBA_g _ _ _ _ HF'_g HG'_g _ _ _ HC2_g _ _ _ _ X).
  Qed.

  Variables (kA : kind) (Dom Dom' : tm).
  Hypothesis HD : forall D r (w : wren D r G), tyeq D (ren r Dom) (ren r Dom') kA.
  Let HD'_g : forall D r (w : wren D r G), tyeq D (ren r Dom') (ren r Dom) kA :=
    fun D r w => tyeq_sym _ _ _ _ (HD D r w).

  Lemma sigTm_conv_g t : sigTm G A k PF PG Cod kC kA Dom t <-> sigTm G B k PF' PG' Cod' kC kA Dom' t.
  Proof.
    split; intros X.
    - exact (sigTm_conv1_g _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1_g _ _ _ HD _ X).
    - exact (sigTm_conv1_g _ _ _ _ HBA_g _ _ _ _ HF'_g HG'_g _ _ _ HC2_g _ _ _ HD'_g _ X).
  Qed.

  Lemma sigTmEq_conv_g t u : sigTmEq G A k PF PG Cod kC kA Dom t u <-> sigTmEq G B k PF' PG' Cod' kC kA Dom' t u.
  Proof.
    split; intros X.
    - exact (sigTmEq_conv1_g _ _ _ _ HAB _ _ _ _ HF HG _ _ _ HC1_g _ _ _ HD _ _ X).
    - exact (sigTmEq_conv1_g _ _ _ _ HBA_g _ _ _ _ HF'_g HG'_g _ _ _ HC2_g _ _ _ HD'_g _ _ X).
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

  Lemma funTmEq_sym_g irr f g : funTmEq G A k PF PG elim Cod kC irr f g -> funTmEq G A k PF PG elim Cod kC irr g f.
  Proof.
    intros (Hf & Hg & He & Hr). unfold funTmEqg.
    splits_g; [assumption | assumption | apply Typing.eq_sym; assumption | intros Hk D r w a h Ho; apply SG, Hr; auto].
  Qed.

  Lemma funTmEq_trans_g irr f g h : funTmEq G A k PF PG elim Cod kC irr f g ->
    funTmEq G A k PF PG elim Cod kC irr g h -> funTmEq G A k PF PG elim Cod kC irr f h.
  Proof.
    intros (Hf & Hg & He & Hr) (_ & Hh & He' & Hr'). unfold funTmEqg.
    splits_g; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w a ha Ho. eapply TG; [apply Hr | apply Hr']; auto.
  Qed.

  Variables (kA : kind) (Dom : tm).
  Hypothesis SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t.
  Hypothesis TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v.
  Hypothesis CG : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
    pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb).

  Lemma sigTmEq_sym_g p q : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom q p.
  Proof.
    intros (Hp & Hq & He & Hr). unfold sigTmEqg.
    splits_g; [assumption | assumption | apply Typing.eq_sym; assumption |].
    intros Hk D r w Ho. destruct (Hr Hk D r w Ho) as [H1 H2]. split; [apply SF; assumption|].
    intros h. destruct Hp as [_ Hp']. destruct (Hp' Hk) as [_ Hc]. destruct (Hc D r w Ho) as [h0 _].
    apply (CG D r w _ h0 _ h H1). apply SG. apply H2.
  Qed.

  Lemma sigTmEq_trans_g p q o : sigTmEq G A k PF PG Cod kC kA Dom p q -> sigTmEq G A k PF PG Cod kC kA Dom q o ->
    sigTmEq G A k PF PG Cod kC kA Dom p o.
  Proof.
    intros (Hp & Hq & He & Hr) (_ & Ho' & He' & Hr'). unfold sigTmEqg.
    splits_g; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w Ho. destruct (Hr Hk D r w Ho) as [H1 H2]. destruct (Hr' Hk D r w Ho) as [H1' H2'].
    split; [eapply TF; eassumption|].
    intros h. destruct Hq as [_ Hq']. destruct (Hq' Hk) as [_ Hc]. destruct (Hc D r w Ho) as [h1 _].
    eapply TG; [apply H2|]. apply (CG D r w _ h _ h1 H1). apply H2'.
  Qed.
End BinderPER.

(** The domain of [∀]: conversion at the recorded level. *)
Lemma ghost_conv_g G F F0 i D r (w : wren D r G) : pEq (ghostDom G F i D r w) (ren r F0) ->
  pEq (ghostDom G F0 i D r w) (ren r F) /\ PackEq (ghostDom G F i D r w) (ghostDom G F0 i D r w).
Proof.
  cbn. intros Hj. split; [apply tyeq_sym; exact Hj|].
  split; [|split]; cbn; intros.
  - split; intros H.
    + eapply tyeq_trans; [apply tyeq_sym; exact Hj | exact H].
    + eapply tyeq_trans; [exact Hj | exact H].
  - split; intros H; (eapply ty_conv; [exact H|]); [exact Hj | apply tyeq_sym; exact Hj].
  - split; intros (H1 & H2 & H3); (split; [|split]);
      first [ eapply ty_conv; [eassumption | first [exact Hj | apply tyeq_sym; exact Hj]]
            | eapply eq_conv; [eassumption | first [exact Hj | apply tyeq_sym; exact Hj]] ].
Qed.

Section Conv.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).

  Definition LRprops_g G A k P : Prop :=
    (forall t u, pTmEq P t u -> pTmEq P u t) /\
    (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
    (forall B P', LR l rec G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

  Lemma conv_LR0_g G A B k P P' : (forall P0, LR0 l rec G B k P0 -> pEq P B -> pEq P0 A /\ PackEq P P0) ->
    LR l rec G B k P' -> pEq P B -> pEq P' A /\ PackEq P P'.
  Proof.
    intros H X HB. destruct (LR_LR0_g _ _ _ _ _ _ X) as [P0 [X0 E0]]. destruct (H P0 X0 HB) as [H1 H2].
    split; [exact (PE_eq1 _ _ _ E0 H1) | eapply PackEq_trans; eassumption].
  Qed.

  Ltac start_g := split; [|split]; [intros ?t ?u ?Htu | intros ?t ?u ?v ?Htu ?Huv
    | intros ?B ?P' ?X ?HB; refine (conv_LR0_g _ _ _ _ _ _ _ X HB); clear X HB; intros ?P' ?X ?HB].
  Ltac inv_second_g := match goal with X : LR0 _ _ _ _ _ _ |- _ => inversion X; subst; clear X end;
                     destr_g; kill; try (same_whnf; kill).

  Lemma props_prop_g G A : isty G A kP -> LRprops_g G A kP (propPack G A kP).
  Proof.
    intros HA. start_g; cbn in *; unfold irrTmEq in *; destr_g.
    - splits_g; auto using Typing.eq_sym.
    - splits_g; eauto using Typing.eq_trans.
    - inv_second_g. cbn in *. split; [split; auto using tyeq_sym|].
      pose proof (tyeq_iff_g _ _ _ _ H0). pose proof (typ_iff_g _ _ _ _ H0). pose proof (tmeq_iff_g _ _ _ _ H0).
      unfold PackEq; cbn; unfold irrTm, irrTmEq. split; [intros ?C | split; [intros ?t | intros ?t ?u]];
      rw_iffs_g; reflexivity.
  Qed.

  Ltac conv_pack_g HAB :=
    pose proof (tyeq_iff_g _ _ _ _ HAB); pose proof (typ_iff_g _ _ _ _ HAB); pose proof (tmeq_iff_g _ _ _ _ HAB);
    pose proof (redTm_iff_g _ _ _ _ HAB); pose proof (wnf_iff_g _ _ _ _ HAB);
    unfold PackEq; cbn; unfold irrTm, irrTmEq;
    split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs_g; try reflexivity.

  Lemma props_U_g G A k k' : notP k -> redTy G A (tsort k') k -> LRprops_g G A k (uPack G A k rec k').
  Proof.
    intros Hk0 HA. start_g; cbn in *; destr_g.
    - splits_g; [assumption | assumption | apply Typing.eq_sym; assumption |].
      intros Hk. match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hn1 & Hn2 & Hu) end.
      splits_g; [exact Hn2 | exact Hn1 |]. intros Ek. destruct (Hu Ek) as [P0 [[X1] [[P1 [X2]] HE]]].
      exists P1. splits_g; [constructor; exact X2 | exists P0; constructor; exact X1 |].
      exact (proj1 (Hrec_conv _ _ _ _ X1 _ _ X2 HE)).
    - splits_g; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
      intros Hk.
      match goal with H1 : rel k -> hasnf t /\ _, H2 : rel k -> hasnf u /\ hasnf v /\ _ |- _ =>
        destruct (H1 Hk) as (Hn1 & _ & Hu1); destruct (H2 Hk) as (_ & Hn3 & Hu2) end.
      splits_g; [exact Hn1 | exact Hn3 |]. intros Ek.
      destruct (Hu1 Ek) as [Pt [[Xt] [[Pu [Xu]] E1]]]. destruct (Hu2 Ek) as [Pu' [[Xu'] [[Pv [Xv]] E2]]].
      exists Pt; splits_g; [constructor; exact Xt | exists Pv; constructor; exact Xv |].
      apply (proj2 (Hrec_conv _ _ _ _ Xt _ _ Xu E1)).
      apply (proj2 (Hrec_conv _ _ _ _ Xu' _ _ Xu (Hrec_refl _ _ _ _ Xu'))). exact E2.
    - inv_second_g. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack_g H.
  Qed.

  Lemma props_ne_g G A k N : notP k -> redTy G A N k -> neutral phe N -> LRprops_g G A k (nePack G A k N).
  Proof.
    intros Hk0 HA HN. start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr_g. do 2 eexists; splits_g; eassumption.
    - splits_g; eauto using Typing.eq_trans. intros Hk. specialize (H6 Hk). specialize (H2 Hk). destr_g.
      do 2 eexists; splits_g; eassumption.
    - inv_second_g. cbn in *. split.
      + split; [auto using tyeq_sym|]. exists N. splits_g; auto using tyeq_sym.
      + pose proof (tyeq_iff_g _ _ _ _ H2). conv_pack_g H.
  Qed.

  Lemma props_unit_g G A k : notP k -> redTy G A tunitT k -> LRprops_g G A k (unitPack G A k).
  Proof.
    intros Hk0 HA. start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym; intros Hk; specialize (H2 Hk); destr_g; split; assumption.
    - splits_g; eauto using Typing.eq_trans; intros Hk; specialize (H2 Hk); specialize (H6 Hk); destr_g;
        split; assumption.
    - inv_second_g. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack_g H.
  Qed.

  Ltac use_conv_g :=
    repeat match goal with
           | C : forall B P', LR _ _ ?G B ?k P' -> pEq ?P B -> _, X : LR _ _ ?G ?B ?k ?Q, E : pEq ?P ?B |- _ =>
               destruct (C _ _ X E); clear C
           end.

  Lemma props_sum_g G A k k0 A1 A2 P1 P2 : notP k -> redTy G A (tsum k0 A1 A2) k ->
    LR l rec G A1 k0 P1 -> LRprops_g G A1 k0 P1 -> LR l rec G A2 k0 P2 -> LRprops_g G A2 k0 P2 ->
    LRprops_g G A k (sumPack G A k P1 k0 P2 A1 A2).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) X2 (S2 & T2 & C2). start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr_g.
      do 2 eexists; splits_g; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | [H5 | H5]] end; destr_g; subst.
      + left. do 2 eexists; splits_g; [reflexivity | reflexivity | auto].
      + right; left. do 2 eexists; splits_g; [reflexivity | reflexivity | auto].
      + right; right; split; assumption.
    - splits_g; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr_g.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr_g; subst;
        same_whnf_tm_g; kill.
      + do 2 eexists; splits_g; try eassumption. left. do 2 eexists; splits_g; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits_g; try eassumption. right; left. do 2 eexists; splits_g; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits_g; try eassumption. right; right; split; assumption.
    - inv_second_g. cbn in *. use_conv_g. split.
      + split; [auto using tyeq_sym|]. do 2 eexists; splits_g; eassumption.
      + unpack_PackEq_g. conv_pack_g H.
  Qed.

  Lemma props_id_g G A k kA A0 a b PA : notP k -> redTy G A (tid kA A0 a b) k ->
    LR l rec G A0 kA PA -> LRprops_g G A0 kA PA -> typ G a A0 kA -> typ G b A0 kA ->
    LRprops_g G A k (idPack G A k PA kA A0 a b).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) Ha Hb. start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr_g.
      do 2 eexists; splits_g; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | H5] end; destr_g; subst.
      + left. do 2 eexists; splits_g; [reflexivity | reflexivity | auto ..].
      + right; split; assumption.
    - splits_g; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr_g.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr_g; subst; same_whnf_tm_g; kill.
      + do 2 eexists; splits_g; try eassumption. left. do 2 eexists; splits_g; [reflexivity | reflexivity | eauto ..].
      + do 2 eexists; splits_g; try eassumption. right; split; assumption.
    - inv_second_g. cbn in *. use_conv_g. unpack_PackEq_g.
      match goal with H1 : pEq PA ?A2, H2 : tmeq G a ?a0 A0 _, H3 : tmeq G b ?b0 A0 _ |- _ =>
        assert (EA : tyeq G A0 A2 _) by (eapply LR_pEq_g; [exact X1 | exact H1]);
        assert (Ea : forall x, tmeq G a x A0 _ <-> tmeq G a0 x A2 _)
          by (intros x; split; intros Hx;
              [eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact H2 | exact Hx] | exact EA]
              | eapply Typing.eq_trans; [exact H2 | eapply eq_conv; [exact Hx | apply tyeq_sym; exact EA]]]);
        assert (Eb : forall x, tmeq G b x A0 _ <-> tmeq G b0 x A2 _)
          by (intros x; split; intros Hx;
              [eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact H3 | exact Hx] | exact EA]
              | eapply Typing.eq_trans; [exact H3 | eapply eq_conv; [exact Hx | apply tyeq_sym; exact EA]]]);
        assert (EA' : forall x y, tmeq G x y A0 _ <-> tmeq G x y A2 _)
          by (intros x y; split; intros Hx; eapply eq_conv; [exact Hx | exact EA | exact Hx | apply tyeq_sym; exact EA])
      end.
      split.
      + split; [auto using tyeq_sym|]. exists A0, a, b. splits_g; [exact HA | assumption | |].
        * apply Ea, eq_refl'; exact Ha.
        * apply Eb, eq_refl'; exact Hb.
      + clear EA'. conv_pack_g H.
  Qed.

  Lemma props_open_g G A k P k0 A0 PA : notP k -> redTy G A (topen P k0 A0) k ->
    LR l rec G A0 k0 PA -> LRprops_g G A0 k0 PA -> LRprops_g G A k (openPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr_g. splits_g; auto.
    - splits_g; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr_g.
      splits_g; eauto.
    - inv_second_g. cbn in *. use_conv_g. split.
      + split; [auto using tyeq_sym|]. eexists; splits_g; eassumption.
      + unpack_PackEq_g. conv_pack_g H.
  Qed.

  Lemma props_closed_g G A k P k0 A0 PA : notP k -> redTy G A (tclosed P k0 A0) k ->
    LR l rec G A0 k0 PA -> LRprops_g G A0 k0 PA -> LRprops_g G A k (closedPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr_g.
      do 2 eexists; splits_g; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | H5] end; destr_g; subst.
      + left. do 2 eexists; splits_g; [reflexivity | reflexivity | auto].
      + right; split; assumption.
    - splits_g; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr_g.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr_g; subst; same_whnf_tm_g; kill.
      + do 2 eexists; splits_g; try eassumption. left. do 2 eexists; splits_g; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits_g; try eassumption. right; split; assumption.
    - inv_second_g. cbn in *. use_conv_g. split.
      + split; [auto using tyeq_sym|]. eexists; splits_g; eassumption.
      + unpack_PackEq_g. conv_pack_g H.
  Qed.

  Lemma props_ext_g G A k P k0 A0 b PF : notP k -> redTy G A (text P k0 A0 b) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r A0) k0 (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops_g D (ren r A0) k0 (PF D r w)) -> typ G b A0 k0 ->
    LRprops_g G A k (extPack G A k PF k0 P A0 b).
  Proof.
    intros Hk0 HA XF IF Hb.
    assert (SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t)
      by (intros; apply (proj1 (IF _ _ _)); assumption).
    assert (TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v)
      by (intros; eapply (proj1 (proj2 (IF _ _ _))); eassumption).
    start_g; cbn in *; destr_g.
    - splits_g; auto using Typing.eq_sym. intros Hk. destruct (H2 Hk) as (Hw1 & Hw2 & Hc).
      splits_g; try assumption. intros Eh Ek D r w b' Hb0 Hb'. apply SF, Hc; assumption.
    - splits_g; eauto using Typing.eq_trans. intros Hk. destruct (H2 Hk) as (Hw1 & Hw2 & Hc).
      destruct (H6 Hk) as (Hw3 & Hw4 & Hc'). splits_g; try assumption.
      intros Eh Ek D r w b' Hb0 Hb'. eapply TF; [apply Hc' | apply Hc]; assumption.
    - inv_second_g. cbn in *.
      match goal with H1 : forall D r w, pEq (PF D r w) (ren r ?A2), H2 : tmeq G b ?b0 A0 _,
                      X0 : forall D r w, LR _ _ D (ren r ?A2) _ (?PF0 D r w), Hw : wf G |- _ =>
        assert (CF : forall D r w, pEq (PF0 D r w) (ren r A0) /\ PackEq (PF D r w) (PF0 D r w))
          by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply X0 | apply H1]);
        assert (EA : tyeq G A0 A2 _)
          by (pose proof (LR_pEq_g _ _ _ _ _ _ _ (XF G (fun n => n) (wren_id G Hw)) (H1 G (fun n => n) (wren_id G Hw))) as E;
              rewrite !ren_id in E; exact E);
        assert (Eb : forall D r (w0 : wren D r G) x, tmeq D (ren r b) x (ren r A0) _ <-> tmeq D (ren r b0) x (ren r A2) _)
          by (intros D r w0 x; pose proof (ren_tmeq _ _ _ _ _ _ _ H2 w0) as Hr; pose proof (ren_tyeq _ _ _ _ _ _ EA w0) as Er;
              split; intros Hx;
              [eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact Hr | exact Hx] | exact Er]
              | eapply Typing.eq_trans; [exact Hr | eapply eq_conv; [exact Hx | apply tyeq_sym; exact Er]]]);
        assert (Eb0 : forall x, tmeq G b x A0 _ <-> tmeq G b0 x A2 _)
          by (intros x; split; intros Hx;
              [eapply eq_conv; [eapply Typing.eq_trans; [apply Typing.eq_sym; exact H2 | exact Hx] | exact EA]
              | eapply Typing.eq_trans; [exact H2 | eapply eq_conv; [exact Hx | apply tyeq_sym; exact EA]]])
      end.
      assert (CFe : forall D r w x, pEq (PF D r w) x <-> pEq (PF0 D r w) x) by (intros; apply (proj2 (CF _ _ _))).
      assert (CFt : forall D r w x, pTm (PF D r w) x <-> pTm (PF0 D r w) x) by (intros; apply (proj2 (CF _ _ _))).
      assert (CFq : forall D r w x y, pTmEq (PF D r w) x y <-> pTmEq (PF0 D r w) x y) by (intros; apply (proj2 (CF _ _ _))).
      split.
      + split; [auto using tyeq_sym|]. exists A0, b. splits_g; [exact HA | intros; apply (proj1 (CF _ _ _)) |].
        apply Eb0, eq_refl'; exact Hb.
      + pose proof (tyeq_iff_g _ _ _ _ H) as I1. pose proof (typ_iff_g _ _ _ _ H) as I2.
        pose proof (tmeq_iff_g _ _ _ _ H) as I3. pose proof (wnf_iff_g _ _ _ _ H) as I4.
        unfold PackEq; cbn. split; [intros C | split; [intros t | intros t u]].
        * split; intros (Ht & A0' & b' & Hr & Hf & Hbb); (split; [apply I1; exact Ht|]); exists A0', b';
            (split; [exact Hr | split]); intros; try (apply CFe; apply Hf); try (apply CFe, Hf); try (apply Eb0; exact Hbb);
            try (apply Eb0 in Hbb; exact Hbb); apply (proj2 (CFe _ _ _ _)), Hf.
        * split; intros (Ht & Hrel); (split; [apply I2; exact Ht|]); intros Hk; destruct (Hrel Hk) as [Hw Hc];
            (split; [apply I4; exact Hw|]); intros Eh Ek D r w0 b' Hb0 Hb'.
          -- apply CFt. apply Hc; [exact Eh | exact Ek | eapply ty_conv; [exact Hb0 | first [exact (ren_tyeq _ _ _ _ _ _ EA w0) | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EA w0)]] | first [exact (proj1 (Eb _ _ w0 _) Hb') | exact (proj2 (Eb _ _ w0 _) Hb')]].
          -- apply (proj2 (CFt _ _ _ _)). apply Hc; [exact Eh | exact Ek | eapply ty_conv; [exact Hb0 | first [exact (ren_tyeq _ _ _ _ _ _ EA w0) | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EA w0)]] | first [exact (proj1 (Eb _ _ w0 _) Hb') | exact (proj2 (Eb _ _ w0 _) Hb')]].
        * split; intros (Ht & Hu & Htu & Hrel); (split; [apply I2; exact Ht|]); (split; [apply I2; exact Hu|]);
            (split; [apply I3; exact Htu|]); intros Hk; destruct (Hrel Hk) as (Hw & Hw' & Hc);
            (split; [apply I4; exact Hw|]); (split; [apply I4; exact Hw'|]); intros Eh Ek D r w0 b' Hb0 Hb'.
          -- apply CFq. apply Hc; [exact Eh | exact Ek | eapply ty_conv; [exact Hb0 | first [exact (ren_tyeq _ _ _ _ _ _ EA w0) | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EA w0)]] | first [exact (proj1 (Eb _ _ w0 _) Hb') | exact (proj2 (Eb _ _ w0 _) Hb')]].
          -- apply (proj2 (CFq _ _ _ _ _)). apply Hc; [exact Eh | exact Ek | eapply ty_conv; [exact Hb0 | first [exact (ren_tyeq _ _ _ _ _ _ EA w0) | apply tyeq_sym; exact (ren_tyeq _ _ _ _ _ _ EA w0)]] | first [exact (proj1 (Eb _ _ w0 _) Hb') | exact (proj2 (Eb _ _ w0 _) Hb')]].
  Qed.

  Ltac binder_facts_g IF IG :=
    assert (SG : forall D r w a h t u, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption);
    assert (TG : forall D r w a h t u v, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u v -> pTmEq (_ D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).

  Lemma props_pi_g G A k kA kB F Gc PF PG : notP k -> redTy G A (tpi kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops_g D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops_g D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops_g G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                          (funTm G A k PF PG (tapp kB) Gc kB False) (funTmEq G A k PF PG (tapp kB) Gc kB False)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start_g; cbn in *.
    - eapply funTmEq_sym_g; eauto.
    - eapply funTmEq_trans_g; eauto.
    - unfold binderEq in HB. inv_second_g.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq_g; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits_g; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEq_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_fall_g G A k i kB F Gc PF PG : notP k -> redTy G A (tfall i kB F Gc) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops_g D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops_g D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops_g G A k (mkPack (fun B => binderEq G A k PF PG B (tfall i kB))
                          (funTm G A k PF PG (tinst kB) Gc kB fi) (funTmEq G A k PF PG (tinst kB) Gc kB fi)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start_g; cbn in *.
    - eapply funTmEq_sym_g; eauto.
    - eapply funTmEq_trans_g; eauto.
    - unfold binderEq in HB. inv_second_g.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq_g; [apply (XG D' r' w' a' h1) | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits_g; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
        * apply funTmEq_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC].
  Qed.

  Lemma props_sig_g G A k kA kB F Gc PF PG : notP k -> redTy G A (tsig kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops_g D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops_g D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    LRprops_g G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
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
    start_g; cbn in *.
    - eapply sigTmEq_sym_g; eauto.
    - eapply sigTmEq_trans_g; eauto.
    - unfold binderEq in HB. inv_second_g.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR _ _ D (ren r ?F0) ?ka (?PF' D r w),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) ?kc (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros D' r' w'; eapply (proj2 (proj2 (IF D' r' w'))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros D' r' w' a' h1 h1'; eapply (proj2 (proj2 (IG D' r' w' a' h1))); [apply XG' | apply H2]);
          assert (HC : forall D r w a (h : pTm (PF D r w) a), tyeq D (codT Gc r a) (codT G0 r a) kc)
            by (intros D' r' w' a' h1; unfold codT; eapply LR_pEq_g; [apply (XG D' r' w' a' h1) | apply H2]);
          assert (HD : forall D r (w : wren D r G), tyeq D (ren r F) (ren r F0) ka)
            by (intros D' r' w'; eapply LR_pEq_g; [apply (XF D' r' w') | apply H1])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits_g; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (hh : pTm (PF D0 r0 w0) a0)
          by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 hh h')).
      + apply binder_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply sigTm_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
        * apply sigTmEq_conv_g; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | exact HC | exact HD].
  Qed.

  Lemma props_conv_g G A k P Q : LRprops_g G A k P -> PackEq P Q -> LRprops_g G A k Q.
  Proof.
    intros (S & T & C) E. split; [|split].
    - intros t u H. apply (PE_tmeq1 _ _ _ _ E), S, (PE_tmeq2 _ _ _ _ E), H.
    - intros t u v H1 H2. apply (PE_tmeq1 _ _ _ _ E). eapply T; apply (PE_tmeq2 _ _ _ _ E); eassumption.
    - intros B P' X HB. destruct (C B P' X (PE_eq2 _ _ _ E HB)) as [H1 H2].
      split; [exact H1 | eapply PackEq_trans; [apply PackEq_sym; exact E | exact H2]].
  Qed.

  Theorem LR_props_g G A k P : LR l rec G A k P -> LRprops_g G A k P.
  Proof.
    induction 1.
    - apply props_prop_g; assumption.
    - eapply props_U_g; eassumption.
    - eapply props_ne_g; eassumption.
    - eapply props_unit_g; eassumption.
    - eapply props_pi_g; eassumption.
    - eapply props_fall_g; eassumption.
    - eapply props_sig_g; eassumption.
    - eapply props_sum_g; eassumption.
    - eapply props_id_g; eassumption.
    - eapply props_open_g; eassumption.
    - eapply props_closed_g; eassumption.
    - eapply props_ext_g; eassumption.
    - eapply props_conv_g; eassumption.
  Qed.
End Conv.

(** ** At every level *)


Definition LRlprops_g (l : nat) G A k P : Prop :=
  (forall t u, pTmEq P t u -> pTmEq P u t) /\
  (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
  (forall B P', LRl l G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

Lemma LRl_tyrefl_g l : forall G A k P, LRl l G A k P -> pEq P A.
Proof.
  induction l; cbn; intros G A k P X; eapply LR_tyrefl_g; exact X.
Qed.

Theorem LRl_props_g l : forall G A k P, LRl l G A k P -> LRlprops_g l G A k P.
Proof.
  induction l; intros G A k P X.
  - cbn in X. apply (LR_props_g 0 (fun _ _ _ _ => False)); [intros; contradiction | intros; contradiction | exact X].
  - cbn in X. apply (LR_props_g (S l) (LRl l)); [exact (LRl_tyrefl_g l) | | exact X].
    intros G0 X0 k0 P0 H0 Y P' H1 H2. destruct (IHl _ _ _ _ H0) as (_ & _ & C).
    destruct (C _ _ H1 H2) as [S [E _]]. split; [exact S | exact E].
Qed.

Corollary LRl_tmsym_g l G A k P t u : LRl l G A k P -> pTmEq P t u -> pTmEq P u t.
Proof. intros X; apply (proj1 (LRl_props_g l _ _ _ _ X)). Qed.

Corollary LRl_tmtrans_g l G A k P t u v : LRl l G A k P -> pTmEq P t u -> pTmEq P u v -> pTmEq P t v.
Proof. intros X; apply (proj1 (proj2 (LRl_props_g l _ _ _ _ X))). Qed.

Corollary LRl_conv_g l G A B k P P' : LRl l G A k P -> LRl l G B k P' -> pEq P B -> PackEq P P'.
Proof. intros X Y E; exact (proj2 (proj2 (proj2 (LRl_props_g l _ _ _ _ X)) _ _ Y E)). Qed.

Corollary LRl_tysym_g l G A B k P P' : LRl l G A k P -> LRl l G B k P' -> pEq P B -> pEq P' A.
Proof. intros X Y E; exact (proj1 (proj2 (proj2 (LRl_props_g l _ _ _ _ X)) _ _ Y E)). Qed.

End Generic.
