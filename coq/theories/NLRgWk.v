(** * Weakening of the layer-e relation along well-typed renamings. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReWk NLRg NLRgProps.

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


Lemma ren_comp_eq_g r' r t : ren r' (ren r t) = ren (fun n => r' (r n)) t.
Proof. apply ren_ren. Qed.

Lemma ren_up_comp_eq_g r' r t : ren (upr r') (ren (upr r) t) = ren (upr (fun n => r' (r n))) t.
Proof. rewrite ren_ren. apply ren_ext. intros n. apply upr_comp. Qed.

Lemma redTy_ren_g G A B k D r : redTy G A B k -> wren D r G -> redTy D (ren r A) (ren r B) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_isty | eapply ren_isty | eapply ren_tyeq]; eassumption.
Qed.

Lemma redTm_ren_g G t u A k D r : redTm G t u A k -> wren D r G -> redTm D (ren r t) (ren r u) (ren r A) k.
Proof.
  intros (H1 & H2 & H3 & H4) Hr. repeat split;
    [apply ren_reds | eapply ren_typ | eapply ren_typ | eapply ren_tmeq]; eassumption.
Qed.

Lemma wnf_ren_g G t A k D r : wnf G t A k -> wren D r G -> wnf D (ren r t) (ren r A) k.
Proof.
  intros [w [Hr Hw]] Hd. exists (ren r w). split; [eapply redTm_ren_g; eassumption | apply ren_whnf; assumption].
Qed.

Lemma hasnf_ren_g r t : hasnf t -> hasnf (ren r t).
Proof. intros [w [H1 H2]]. exists (ren r w). split; [apply ren_reds; exact H1 | apply ren_whnf; exact H2]. Qed.

Definition PackWk_g (r : nat -> nat) (P P' : Pack) : Prop :=
  (forall B, pEq P B -> pEq P' (ren r B)) /\ (forall t, pTm P t -> pTm P' (ren r t)) /\
  (forall t u, pTmEq P t u -> pTmEq P' (ren r t) (ren r u)).

Definition LRwkProp_g (R : ctx -> tm -> kind -> Pack -> Prop) : Prop :=
  forall G A k P, R G A k P -> forall D r, wren D r G -> exists P', R D (ren r A) k P' /\ PackWk_g r P P'.

Lemma LR_rw_g l rec G A A' k P : A = A' -> LR l rec G A k P -> LR l rec G A' k P.
Proof. intros ->; auto. Qed.

Definition wcomp_g {G D D' r r'} (w' : wren D' r' D) (w : wren D r G) : wren D' (fun n => r' (r n)) G :=
  wren_comp D D' G r r' w' w.

Section BinderWk.
  Variables (G D : ctx) (r : nat -> nat) (wr : wren D r G) (A : tm) (k : kind).
  Variable PF : forall D' r', wren D' r' G -> Pack.
  Variable PG : forall D' r' (w : wren D' r' G) a, pTm (PF D' r' w) a -> Pack.
  Variable PF' : forall D' r', wren D' r' D -> Pack.
  Variable PG' : forall D' r' (w : wren D' r' D) a, pTm (PF' D' r' w) a -> Pack.
  Hypothesis Ha : forall D' r' (w' : wren D' r' D), PackEq (PF' D' r' w') (PF D' _ (wcomp_g w' wr)).
  Hypothesis Hb : forall D' r' (w' : wren D' r' D) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp_g w' wr) a h0).

  Lemma to_orig_g D' r' (w' : wren D' r' D) a : pTm (PF' D' r' w') a -> pTm (PF D' _ (wcomp_g w' wr)) a.
  Proof. apply (Ha D' r' w'). Qed.

  Lemma binderEq_wk_g B mk : (forall X Y, ren r (mk X Y) = mk (ren r X) (ren (upr r) Y)) ->
    binderEq G A k PF PG B mk -> binderEq D (ren r A) k PF' PG' (ren r B) mk.
  Proof.
    intros Hmk [Heq [F' [G' [Hr [H1 H2]]]]]. split; [eapply ren_tyeq; eassumption|].
    exists (ren r F'), (ren (upr r) G'). split; [rewrite <- Hmk; eapply redTy_ren_g; eassumption|]. split.
    - intros D' r' w'. apply (Ha D' r' w'). rewrite ren_comp_eq_g. apply H1.
    - intros D' r' w' a h. pose proof (to_orig_g D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_up_comp_eq_g. apply H2.
  Qed.

  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).

  Lemma codT_wk_g r' a : codT (ren (upr r) Cod) r' a = codT Cod (fun n => r' (r n)) a.
  Proof. unfold codT. rewrite ren_up_comp_eq_g. reflexivity. Qed.

  Lemma elimOk_wk_g D' r' a :
    elimOk (ren r A) k elim (ren (upr r) Cod) kC D' r' a -> elimOk A k elim Cod kC D' (fun n => r' (r n)) a.
  Proof. unfold elimOk. rewrite !codT_wk_g, ren_comp_eq_g. auto. Qed.

  Lemma elimOk2_wk_g D' r' a b :
    elimOk2 (ren r A) k elim (ren (upr r) Cod) kC D' r' a b -> elimOk2 A k elim Cod kC D' (fun n => r' (r n)) a b.
  Proof. unfold elimOk2. rewrite !codT_wk_g, ren_comp_eq_g. auto. Qed.

  Lemma funTm_wk_g irr f : funTm G A k PF PG elim Cod kC irr f ->
    funTm D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw [H1 H2]].
    split; [eapply wnf_ren_g; eassumption|]. split.
    - intros D' r' w' a h Ho. pose proof (to_orig_g D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq_g. apply H1. apply elimOk_wk_g; exact Ho.
    - intros D' r' w' a b h hb Hab Ho Ho2. pose proof (to_orig_g D' r' w' a h) as h0.
      apply (Hb D' r' w' a h h0). rewrite ren_comp_eq_g.
      apply H2; [apply to_orig_g; assumption | | apply elimOk_wk_g; exact Ho | apply elimOk2_wk_g; exact Ho2].
      destruct Hab as [Hi|Hab]; [left; assumption | right; apply (Ha D' r' w'); assumption].
  Qed.

  Lemma funTmEq_wk_g irr f g : funTmEq G A k PF PG elim Cod kC irr f g ->
    funTmEq D (ren r A) k PF' PG' elim (ren (upr r) Cod) kC irr (ren r f) (ren r g).
  Proof.
    intros [Hf [Hg [He Hr]]]. split; [apply funTm_wk_g; assumption|]. split; [apply funTm_wk_g; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' a h Ho. pose proof (to_orig_g D' r' w' a h) as h0.
    apply (Hb D' r' w' a h h0). rewrite !ren_comp_eq_g. apply Hr; [assumption|]. apply elimOk_wk_g; exact Ho.
  Qed.

  Variables (kA : kind) (Dom : tm).

  Lemma projOk_wk_g D' r' (w' : wren D' r' D) :
    projOk D (ren r A) k PF' (ren (upr r) Cod) kC kA (ren r Dom) D' r' w' ->
    projOk G A k PF Cod kC kA Dom D' (fun n => r' (r n)) (wcomp_g w' wr).
  Proof.
    unfold projOk. rewrite !ren_comp_eq_g. intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    - exact H1.
    - exact H2.
    - intros p Hp Hf. rewrite <- codT_wk_g. apply H3; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
    - intros p q Hp Hf. rewrite <- codT_wk_g. apply H4; [exact Hp|]. apply (Ha D' r' w'). exact Hf.
  Qed.

  Lemma sigTm_wk_g p : sigTm G A k PF PG Cod kC kA Dom p ->
    sigTm D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p).
  Proof.
    intros [Ht Hr]. split; [eapply ren_typ; eassumption|]. intros Hk. destruct (Hr Hk) as [Hw Hc].
    split; [eapply wnf_ren_g; eassumption|]. intros D' r' w' Ho.
    destruct (Hc D' _ (wcomp_g w' wr) (projOk_wk_g _ _ w' Ho)) as [h0 Hs]. rewrite ren_comp_eq_g.
    assert (h : pTm (PF' D' r' w') (tfst kA kC (ren (fun n => r' (r n)) p))) by (apply (Ha D' r' w'); exact h0).
    exists h. apply (Hb D' r' w' _ h h0). exact Hs.
  Qed.

  Lemma sigTmEq_wk_g p q : sigTmEq G A k PF PG Cod kC kA Dom p q ->
    sigTmEq D (ren r A) k PF' PG' (ren (upr r) Cod) kC kA (ren r Dom) (ren r p) (ren r q).
  Proof.
    intros [Hp [Hq [He Hr]]]. split; [apply sigTm_wk_g; assumption|]. split; [apply sigTm_wk_g; assumption|].
    split; [eapply ren_tmeq; eassumption|].
    intros Hk D' r' w' Ho. destruct (Hr Hk D' _ (wcomp_g w' wr) (projOk_wk_g _ _ w' Ho)) as [H1 H2].
    rewrite !ren_comp_eq_g. split.
    - apply (Ha D' r' w'). exact H1.
    - intros h. pose proof (to_orig_g D' r' w' _ h) as h0. apply (Hb D' r' w' _ h h0). apply H2.
  Qed.
End BinderWk.



Ltac wk_ty_g wr := first [ eapply ren_isty; [eassumption | exact wr]
                       | eapply ren_typ; [eassumption | exact wr]
                       | eapply ren_tyeq; [eassumption | exact wr]
                       | eapply ren_tmeq; [eassumption | exact wr] ].

Ltac wk_basic_g wr :=
  first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; [exact wr | eassumption] | assumption
        | match goal with H : redTy _ _ ?W _ |- redTy _ _ _ _ =>
            let H' := fresh in pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end ].

Ltac destr_g := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.

Ltac splits_g := repeat match goal with |- _ /\ _ => split end.
Ltac pw_g := unfold PackWk_g; split; [|split]; intros; cbn in *; unfold irrTm, irrTmEq in *; destr_g; splits_g.

Ltac binder_wk_fields_g wr XF XG XE :=
      first [ exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | assumption
      | match goal with H : redTy _ _ _ _ |- redTy _ _ _ _ =>
          let H' := fresh in pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end
      | eapply ren_isty; [eassumption | exact wr]
      | eapply ren_isty; [eassumption | apply wren_up_isty; [eapply ren_isty; [eassumption | exact wr] | exact wr]]
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        intros D' r' w'; rewrite ren_comp_eq_g; exact (XF D' _ (wcomp_g w' wr))
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let hh := fresh "hh" in
        intros D' r' w' a hh; rewrite ren_up_comp_eq_g; exact (XG D' _ (wcomp_g w' wr) a hh)
      | let D' := fresh "D'" in let r' := fresh "r'" in let w' := fresh "w'" in
        let a := fresh "a" in let b := fresh "b" in let ha := fresh "ha" in let hb := fresh "hb" in
        let hab := fresh "hab" in
        intros D' r' w' a b ha hb hab; cbn; rewrite ren_up_comp_eq_g; apply XE; assumption ].

Section Wk.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec : LRwkProp_g rec.

  Theorem LR_wk_g : LRwkProp_g (LR l rec).
  Proof.
    intros G A k P H; induction H; intros D0 r0 wr.
    (* prop *)
    - exists (propPack D0 (ren r0 A) kP). split.
      + apply LRprop; [exact (wren_wf _ _ _ wr) | eapply wren_haspred; eassumption | wk_ty_g wr].
      + pw_g; wk_ty_g wr.
    (* universe *)
    - exists (uPack D0 (ren r0 A) k rec k'). split.
      + apply LRU; wk_basic_g wr.
      + pw_g; try wk_ty_g wr; try wk_basic_g wr.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn Hu] end.
          split; [eapply hasnf_ren_g; exact Hn|]. intros Ek. destruct (Hu Ek) as [P0 [X]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P1 [X1 _]]. exists P1; constructor; exact X1.
        * match goal with H : rel _ -> hasnf _ /\ _ |- _ =>
            intros Hk; destruct (H Hk) as [Hn1 [Hn2 Hu]] end.
          split; [eapply hasnf_ren_g; exact Hn1|]. split; [eapply hasnf_ren_g; exact Hn2|].
          intros Ek. destruct (Hu Ek) as [P0 [[X] [[P1 [X1]] He]]].
          destruct (Hrec _ _ _ _ X _ _ wr) as [P0' [X0' [Hw _]]].
          destruct (Hrec _ _ _ _ X1 _ _ wr) as [P1' [X1' _]].
          exists P0'. split; [constructor; exact X0'|]. split; [exists P1'; constructor; exact X1'|].
          apply Hw; assumption.
    (* neutral *)
    - exists (nePack D0 (ren r0 A) k (ren r0 N)). split.
      + apply LRne; try wk_basic_g wr; try (eapply redTy_ren_g; eassumption); apply ren_neutral; assumption.
      + pw_g; try wk_ty_g wr.
        all: try (eexists; split; [eapply redTy_ren_g; eassumption | split; [apply ren_neutral; assumption | wk_ty_g wr]]).
        all: intros Hk; repeat match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr_g;
             first [ eexists; split; [eapply redTm_ren_g; eassumption | apply ren_neutral; eassumption]
                   | do 2 eexists; splits_g; first [eapply redTm_ren_g; eassumption | apply ren_neutral; eassumption] ].
    (* unit *)
    - exists (unitPack D0 (ren r0 A) k). split.
      + apply LRunit; wk_basic_g wr.
      + pw_g; try wk_ty_g wr; try wk_basic_g wr.
        all: intros Hk; match goal with H : rel _ -> _ |- _ => specialize (H Hk) end; destr_g;
             splits_g; eapply wnf_ren_g; eassumption.
    (* pi *)
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp_g w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp_g w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp_g w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp_g w' wr) a h0))
        by (intros; eapply LR_irrel_g; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)).
      split.
      + apply (LRpi _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields_g wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk_g; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk_g; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk_g; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp_g w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp_g w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp_g w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp_g w' wr) a h0))
        by (intros; eapply LR_irrel_g; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tfall i kB))
                    (funTm D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB fi)
                    (funTmEq D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB fi)).
      split.
      + apply (LRfall _ _ _ _ _ i kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try binder_wk_fields_g wr l0 l1 p.
        intros D' r' w' a b ha hb. cbn. rewrite ren_up_comp_eq_g. apply p. exact hb.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk_g; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply funTm_wk_g; [exact Ha | exact Hb | eassumption].
        * eapply funTmEq_wk_g; [exact Ha | exact Hb | eassumption].
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp_g w' wr)).
      pose (PG' := fun D' r' (w' : wren D' r' D0) a (h : pTm (PF' D' r' w') a) => PG D' _ (wcomp_g w' wr) a h).
      assert (Ha : forall D' r' (w' : wren D' r' D0), PackEq (PF' D' r' w') (PF D' _ (wcomp_g w' wr)))
        by (intros; apply PackEq_refl).
      assert (Hb : forall D' r' (w' : wren D' r' D0) a h h0, PackEq (PG' D' r' w' a h) (PG D' _ (wcomp_g w' wr) a h0))
        by (intros; eapply LR_irrel_g; apply l1).
      exists (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                    (sigTm D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                    (sigTmEq D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))).
      split.
      + apply (LRsig _ _ _ _ _ kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); binder_wk_fields_g wr l0 l1 p.
      + split; [|split]; intros; cbn in *.
        * eapply binderEq_wk_g; [exact Ha | exact Hb | reflexivity | eassumption].
        * eapply sigTm_wk_g; [exact Ha | exact Hb | eassumption].
        * eapply sigTmEq_wk_g; [exact Ha | exact Hb | eassumption].
    - destruct (IHLRg1 D0 r0 wr) as [P1' [R1 (W1e & W1t & W1q)]].
      destruct (IHLRg2 D0 r0 wr) as [P2' [R2 (W2e & W2t & W2q)]].
      exists (sumPack D0 (ren r0 A) k P1' k0 P2' (ren r0 A1) (ren r0 A2)). split.
      + apply LRsum; try wk_basic_g wr; assumption.
      + pw_g; try wk_ty_g wr.
        * exists (ren r0 x), (ren r0 x0). splits_g; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | [[b0 [-> Hb0]] | Hn]].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; left; exists (ren r0 b0); split; [reflexivity | auto].
          -- right; right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren_g; eassumption|]. split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [[b0 [b1 [-> [-> Hb0]]]] | [Hn1 Hn2]]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits_g; auto.
          -- right; left; exists (ren r0 b0), (ren r0 b1); splits_g; auto.
          -- right; right; split; apply ren_neutral; assumption.
    - destruct (IHLRg D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (idPack D0 (ren r0 A) k PA' kA (ren r0 A0) (ren r0 a) (ren r0 b)). split.
      + apply LRid; try wk_basic_g wr; try wk_ty_g wr; auto.
      + pw_g; try wk_ty_g wr.
        * exists (ren r0 x), (ren r0 x0), (ren r0 x1). splits_g; auto; try wk_ty_g wr.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[x [-> [Hx1 [Hx2 Hx3]]]] | Hn].
          -- left; exists (ren r0 x); splits_g; auto; wk_ty_g wr.
          -- right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren_g; eassumption|]. split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[x [y [-> [-> [Hxy [Hx1 [Hx2 [Hy1 Hy2]]]]]]]] | [Hn1 Hn2]].
          -- left; exists (ren r0 x), (ren r0 y); splits_g; auto; wk_ty_g wr.
          -- right; split; apply ren_neutral; assumption.
    - destruct (IHLRg D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (openPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRopen; try wk_basic_g wr; auto.
      + pw_g; try wk_ty_g wr.
        * exists (ren r0 x). splits_g; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw Hu]. split; [eapply wnf_ren_g; eassumption | intros Eh Ek; apply (WAt _ (Hu Eh Ek))].
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk.
          destruct (Hrel Hk) as [Hw [Hw' Hu]].
          splits_g; [eapply wnf_ren_g; eassumption | eapply wnf_ren_g; eassumption | intros Eh Ek; apply (WAq _ _ (Hu Eh Ek))].
    - destruct (IHLRg D0 r0 wr) as [PA' [RA (WAe & WAt & WAq)]].
      exists (closedPack D0 (ren r0 A) k PA' k0 P (ren r0 A0)). split.
      + apply LRclosed; try wk_basic_g wr; auto.
      + pw_g; try wk_ty_g wr.
        * exists (ren r0 x). splits_g; auto.
          match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
            pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [w0 [Hr Hc]]. exists (ren r0 w0).
          split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[a0 [-> Ha0]] | Hn].
          -- left; exists (ren r0 a0); split; [reflexivity | auto].
          -- right; apply ren_neutral; assumption.
        * match goal with H : rel _ -> _ |- _ => rename H into Hrel end; intros Hk. destruct (Hrel Hk) as [wt [wu [Hr1 [Hr2 Hc]]]]. exists (ren r0 wt), (ren r0 wu).
          split; [eapply redTm_ren_g; eassumption|]. split; [eapply redTm_ren_g; eassumption|].
          destruct Hc as [[a0 [a1 [-> [-> Ha0]]]] | [Hn1 Hn2]].
          -- left; exists (ren r0 a0), (ren r0 a1); splits_g; auto.
          -- right; split; apply ren_neutral; assumption.
    - pose (PF' := fun D' r' (w' : wren D' r' D0) => PF D' _ (wcomp_g w' wr)).
      exists (extPack D0 (ren r0 A) k PF' k0 P (ren r0 A0) (ren r0 b)). split.
      + apply LRext; try wk_basic_g wr; try wk_ty_g wr; auto.
        intros D' r' w'. rewrite ren_comp_eq_g. exact (X D' _ (wcomp_g w' wr)).
      + unfold PackWk_g; split; [|split]; intros; cbn in *; destr_g.
        * splits_g; [wk_ty_g wr|]. exists (ren r0 x), (ren r0 x0). splits_g; try wk_ty_g wr.
          -- match goal with H : redTy _ ?X _ _ |- redTy _ (ren _ ?X) _ _ =>
               pose proof (redTy_ren_g _ _ _ _ _ _ H wr) as H'; cbn [ren] in H'; exact H' end.
          -- intros D' r' w'. rewrite ren_comp_eq_g. subst PF'; cbn. apply H2.
        * splits_g; [wk_ty_g wr|]. intros Hk.
          match goal with H : rel _ -> _ |- _ => destruct (H Hk) as [Hw Hu] end.
          split; [eapply wnf_ren_g; eassumption|]. intros Eh Ek D' r' w' b' Hb' Ht. subst PF'; cbn.
          rewrite !ren_comp_eq_g in Hb', Ht |- *. try rewrite (ren_comp_eq_g r' r0 A0) in Ht. exact (Hu Eh Ek _ _ _ _ Hb' Ht).
        * splits_g; try wk_ty_g wr. intros Hk.
          match goal with H : rel _ -> _ |- _ => destruct (H Hk) as (Hw & Hw' & Hu) end.
          splits_g; [eapply wnf_ren_g; eassumption | eapply wnf_ren_g; eassumption |].
          intros Eh Ek D' r' w' b' Hb' Ht. subst PF'; cbn.
          rewrite !ren_comp_eq_g in Hb', Ht |- *. try rewrite (ren_comp_eq_g r' r0 A0) in Ht.
          rewrite (ren_comp_eq_g r' r0 u). exact (Hu Eh Ek _ _ _ _ Hb' Ht).
    (* conv *)
    - match goal with IH : forall D r, wren D r _ -> exists P', _ |- _ => destruct (IH D0 r0 wr) as [P' [X' (W1 & W2 & W3)]] end.
      exists P'. split; [exact X'|]. destruct E as (E1 & E2 & E3).
      split; [|split]; intros; [apply W1, E1 | apply W2, E2 | apply W3, E3]; assumption.
  Qed.
End Wk.

Theorem LRl_wk_g l : LRwkProp_g (LRl l).
Proof.
  induction l; cbn; apply LR_wk_g.
  - intros G A k P [].
  - exact IHl.
Qed.

End Generic.
