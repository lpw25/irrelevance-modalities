(** * Consequences of layer e at [¶ₑ]-contexts.

    Every well-typed type is reducible at layer e; equal types and terms
    are related by its packs. Hence type formers are injective and
    distinct up to [→e]-reduction, which the other layers use to
    compare the structures of equal types. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReLevel NValid NFundMain.

(** ** Layer e at any level above the sort *)

Lemma e_transfer l G A k P0 P : LRl (rank k) G A k P0 -> LRl l G A k P -> rank k <= l -> PackEq P0 P.
Proof.
  intros X0 X Hl. destruct (LRl_level (rank k) (rank k) l G A k P0 ltac:(lia) ltac:(lia) Hl X0) as [P1 [X1 E1]].
  exact (PackEq_trans _ _ _ E1 (LRl_irrel _ _ _ _ _ _ X1 X)).
Qed.

Lemma e_ty G A k : haspred G Pe -> isty G A k -> exists P, LRl (rank k) G A k P.
Proof.
  intros Hp Hi. pose proof (isty_wf _ _ _ Hi) as Hw.
  destruct (proj1 (proj2 fundamental) _ _ _ Hi G tvar tvar Hw Hp (VSubEq_id _ Hw Hp)) as [P (X & _)].
  rewrite subst_id in X. exists P; exact X.
Qed.

Lemma e_tyeq l G A B k P : LRl l G A k P -> rank k <= l -> tyeq G A B k -> pEq P B.
Proof.
  intros X Hl E. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & _).
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P0 [Q0 (X0 & _ & E0)]].
  rewrite !subst_id in X0. rewrite !subst_id in E0. exact (PE_eq1 _ _ _ (e_transfer _ _ _ _ _ _ X0 X Hl) E0).
Qed.

Lemma e_tmeq l G A k P t u : LRl l G A k P -> rank k <= l -> tmeq G t u A k -> pTmEq P t u.
Proof.
  intros X Hl E. destruct (LRl_wf _ _ _ _ _ X) as (Hw & Hp & _).
  destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P0 (X0 & _ & E0)].
  rewrite !subst_id in X0. rewrite !subst_id in E0. exact (PE_tmeq1 _ _ _ _ (e_transfer _ _ _ _ _ _ X0 X Hl) E0).
Qed.

Lemma e_tm l G A k P t : LRl l G A k P -> rank k <= l -> typ G t A k -> pTm P t.
Proof.
  intros X Hl Ht. exact (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X (e_tmeq _ _ _ _ _ _ _ X Hl (eq_refl' _ _ _ _ Ht)))).
Qed.

(** ** Root derivations *)

Definition recl (l : nat) : ctx -> tm -> kind -> Pack -> Prop :=
  match l with 0 => fun _ _ _ _ => False | S l' => LRl l' end.

Lemma LRl_recl l G A k P : LRl l G A k P <-> LR l (recl l) G A k P.
Proof. destruct l; reflexivity. Qed.

Lemma e_LR0 G A k : haspred G Pe -> isty G A k ->
  exists l P0, rank k <= l /\ LR0 l (recl l) G A k P0 /\ (forall B, tyeq G A B k -> pEq P0 B).
Proof.
  intros Hp Hi. destruct (e_ty _ _ _ Hp Hi) as [P X].
  destruct (LR_LR0 _ _ _ _ _ _ (proj1 (LRl_recl _ _ _ _ _) X)) as [P0 [X0 E]].
  exists (rank k), P0. split; [lia|]. split; [exact X0|]. intros B HB. apply (PE_eq2 _ _ _ E). exact (e_tyeq _ _ _ _ _ _ X ltac:(lia) HB).
Qed.

Lemma LRr_l l G A k P : LR l (recl l) G A k P -> LRl l G A k P.
Proof. apply LRl_recl. Qed.

(** ** Inversion of type equality at a known head *)

Ltac e_inv_tac HA HW :=
  first
    [ contradiction
    | match goal with r : redTy _ _ _ _ |- _ =>
        tryif constr_eq r HA then fail else
        let E := fresh "E" in
        pose proof (redTy_det _ _ _ _ _ _ HA HW r) as E;
        first [ specialize (E ltac:(apply canonical_whnf; exact I))
              | match goal with n0 : neutral phe _ |- _ => specialize (E (proj1 n0)) end ];
        first [ discriminate E
              | subst; exfalso; match goal with n0 : neutral phe _ |- _ => apply (proj2 n0); exact I end
              | idtac ]
      end ].

Ltac start W HA :=
  let HW := fresh "HW" in
  assert (HW : whnf phe W) by (apply canonical_whnf; exact I);
  let X0 := fresh "X0" in let HE := fresh "HE" in
  match goal with Hp : haspred ?G Pe, HB : tyeq ?G ?A ?B ?k, Hk : notP ?k |- _ =>
    destruct (e_LR0 _ _ _ Hp (proj1 (proj2 HA))) as [? [? [Hl [X0 HE]]]];
    specialize (HE B HB); pose proof (tyeq_wf _ _ _ _ HB) as Hw;
    revert Hp Hk HB HA HW HE Hw Hl; destruct X0; intros Hp Hk HB HA HW HE Hw Hl; e_inv_tac HA HW
  end.

  Lemma e_inv_pi G A B k kA kB F Gc : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tpi kA kB F Gc) k ->
    exists F' G', redTy G B (tpi kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros Hp Hk HB HA. start (tpi kA kB F Gc) HA. injection E as <- <- <- <-.
    destruct HE as [_ [F' [G' (HR & HF & HG)]]]. exists F', G'. split; [exact HR|split].
    - pose proof (LR_pEq _ _ _ _ _ _ _ (l0 G _ (wren_id _ Hw)) (HF G _ (wren_id _ Hw))) as E.
      rewrite !ren_id in E. exact E.
    - intros D r' w' a Ha. match goal with K : kle (kpi _ _) _ |- _ => destruct (rank_pi _ _ _ Hk K) as [HrA _] end.
      assert (ha : pTm (PF D r' w') a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l0 D r' w')) ltac:(lia) Ha).
      exact (LR_pEq _ _ _ _ _ _ _ (l1 D r' w' a ha) (HG D r' w' a ha)).
  Qed.

  Lemma e_inv_fall G A B k kA kB F Gc : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tfall kA kB F Gc) k ->
    exists F' G', redTy G B (tfall kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros Hp Hk HB HA. start (tfall kA kB F Gc) HA. injection E as <- <- <- <-.
    destruct HE as [_ [F' [G' (HR & HF & HG)]]]. exists F', G'. split; [exact HR|split].
    - pose proof (LR_pEq _ _ _ _ _ _ _ (l2 G _ (wren_id _ Hw)) (HF G _ (wren_id _ Hw))) as E.
      rewrite !ren_id in E. exact E.
    - intros D r' w' a Ha. match goal with K : kle (kpi _ _) _ |- _ => destruct (rank_pi _ _ _ Hk K) as [HrA _] end.
      assert (ha : pTm (PF D r' w') a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 D r' w')) ltac:(lia) Ha).
      exact (LR_pEq _ _ _ _ _ _ _ (l0 D r' w' a ha) (HG D r' w' a ha)).
  Qed.

  (** The codomain of a [∀] is constant on its domain. *)
  Lemma e_fall_cst G A k kA kB F Gc : haspred G Pe -> notP k -> redTy G A (tfall kA kB F Gc) k ->
    forall a b, typ G a F kA -> typ G b F kA -> tyeq G (inst1 Gc a) (inst1 Gc b) kB.
  Proof.
    intros Hp Hk HA. pose proof (tyeq_refl _ _ _ (proj1 (proj2 HA))) as HB.
    start (tfall kA kB F Gc) HA. injection E as <- <- <- <-.
    intros a b Ha Hb. pose proof (wren_id _ Hw) as wid.
    match goal with K : kle (kpi _ _) _ |- _ => destruct (rank_pi _ _ _ Hk K) as [HrA _] end.
    assert (Ha' : typ G a (ren (fun n => n) F) kA) by (rewrite ren_id; exact Ha).
    assert (Hb' : typ G b (ren (fun n => n) F) kA) by (rewrite ren_id; exact Hb).
    assert (ha : pTm (PF G _ wid) a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 G _ wid)) ltac:(lia) Ha').
    assert (hb : pTm (PF G _ wid) b) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 G _ wid)) ltac:(lia) Hb').
    pose proof (LR_pEq _ _ _ _ _ _ _ (l0 G _ wid a ha) (p G _ wid a b ha hb)) as E.
    rewrite ren_upr_id0 in E. exact E.
  Qed.

  Lemma e_inv_exists G A B k kA kB F Gc : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (texists kA kB F Gc) k ->
    exists F' G', redTy G B (texists kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros Hp Hk HB HA. start (texists kA kB F Gc) HA. injection E as <- <- <- <-.
    destruct HE as [_ [F' [G' (HR & HF & HG)]]]. exists F', G'. split; [exact HR|split].
    - pose proof (LR_pEq _ _ _ _ _ _ _ (l2 G _ (wren_id _ Hw)) (HF G _ (wren_id _ Hw))) as E.
      rewrite !ren_id in E. exact E.
    - intros D r' w' a Ha. match goal with K : kle (kpi _ _) _ |- _ => destruct (rank_pi _ _ _ Hk K) as [HrA _] end.
      assert (ha : pTm (PF D r' w') a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 D r' w')) ltac:(lia) Ha).
      exact (LR_pEq _ _ _ _ _ _ _ (l0 D r' w' a ha) (HG D r' w' a ha)).
  Qed.

  (** The codomain of an [∃] is constant on its domain. *)
  Lemma e_exists_cst G A k kA kB F Gc : haspred G Pe -> notP k -> redTy G A (texists kA kB F Gc) k ->
    forall a b, typ G a F kA -> typ G b F kA -> tyeq G (inst1 Gc a) (inst1 Gc b) kB.
  Proof.
    intros Hp Hk HA. pose proof (tyeq_refl _ _ _ (proj1 (proj2 HA))) as HB.
    start (texists kA kB F Gc) HA. injection E as <- <- <- <-.
    intros a b Ha Hb. pose proof (wren_id _ Hw) as wid.
    match goal with K : kle (kpi _ _) _ |- _ => destruct (rank_pi _ _ _ Hk K) as [HrA _] end.
    assert (Ha' : typ G a (ren (fun n => n) F) kA) by (rewrite ren_id; exact Ha).
    assert (Hb' : typ G b (ren (fun n => n) F) kA) by (rewrite ren_id; exact Hb).
    assert (ha : pTm (PF G _ wid) a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 G _ wid)) ltac:(lia) Ha').
    assert (hb : pTm (PF G _ wid) b) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l2 G _ wid)) ltac:(lia) Hb').
    pose proof (LR_pEq _ _ _ _ _ _ _ (l0 G _ wid a ha) (p G _ wid a b ha hb)) as E.
    rewrite ren_upr_id0 in E. exact E.
  Qed.

  Lemma e_inv_sig G A B k kA kB F Gc : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tsig kA kB F Gc) k ->
    exists F' G', redTy G B (tsig kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros Hp Hk HB HA. start (tsig kA kB F Gc) HA. injection E as <- <- <- <-.
    destruct HE as [_ [F' [G' (HR & HF & HG)]]]. exists F', G'. split; [exact HR|split].
    - pose proof (LR_pEq _ _ _ _ _ _ _ (l0 G _ (wren_id _ Hw)) (HF G _ (wren_id _ Hw))) as E.
      rewrite !ren_id in E. exact E.
    - intros D r' w' a Ha. match goal with K : kle (ksig _ _) _ |- _ => destruct (rank_sig _ _ _ Hk K) as [HrA _] end.
      assert (ha : pTm (PF D r' w') a) by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l0 D r' w')) ltac:(lia) Ha).
      exact (LR_pEq _ _ _ _ _ _ _ (l1 D r' w' a ha) (HG D r' w' a ha)).
  Qed.

  Lemma e_inv_sum G A B k k0 A1 A2 : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tsum k0 A1 A2) k ->
    exists A1' A2', redTy G B (tsum k0 A1' A2') k /\ tyeq G A1 A1' k0 /\ tyeq G A2 A2' k0.
  Proof.
    intros Hp Hk HB HA. start (tsum k0 A1 A2) HA. injection E as <- <- <-.
    destruct HE as [_ [A1' [A2' (HR & H1 & H2)]]]. exists A1', A2'.
    split; [exact HR | split; eapply LR_pEq; eassumption].
  Qed.

  Lemma e_inv_id G A B k kA A0 a b : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tid kA A0 a b) k ->
    exists A0' a' b', redTy G B (tid kA A0' a' b') k /\ tyeq G A0 A0' kA /\
      tmeq G a a' A0 kA /\ tmeq G b b' A0 kA.
  Proof.
    intros Hp Hk HB HA. start (tid kA A0 a b) HA. injection E as <- <- <- <-.
    destruct HE as [_ [A0' [a' [b' (HR & H1 & H2 & H3)]]]]. exists A0', a', b'.
    split; [exact HR | split; [eapply LR_pEq; eassumption | split; eapply LR_pTmEq; eassumption]].
  Qed.

  Lemma e_inv_open G A B k P k0 A0 : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (topen P k0 A0) k ->
    exists A0', redTy G B (topen P k0 A0') k /\ tyeq G A0 A0' k0.
  Proof.
    intros Hp Hk HB HA. start (topen P k0 A0) HA. injection E as <- <- <-.
    destruct HE as [_ [A0' (HR & H1)]]. exists A0'. split; [exact HR | eapply LR_pEq; eassumption].
  Qed.

  Lemma e_inv_closed G A B k P k0 A0 : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tclosed P k0 A0) k ->
    exists A0', redTy G B (tclosed P k0 A0') k /\ tyeq G A0 A0' k0.
  Proof.
    intros Hp Hk HB HA. start (tclosed P k0 A0) HA. injection E as <- <- <-.
    destruct HE as [_ [A0' (HR & H1)]]. exists A0'. split; [exact HR | eapply LR_pEq; eassumption].
  Qed.

  Lemma e_inv_flat G A B k k0 A0 : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tflat k0 A0) k ->
    exists A0', redTy G B (tflat k0 A0') k /\ tyeq (elock Mflat :: G) A0 A0' k0.
  Proof.
    intros Hp Hk HB HA. start (tflat k0 A0) HA. injection E as <- <-.
    destruct HE as [_ [A0' (HR & H1)]]. exists A0'. split; [exact HR | eapply LR_pEq; eassumption].
  Qed.

  Lemma e_inv_sharp G A B k k0 A0 : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tsharp k0 A0) k ->
    exists A0', redTy G B (tsharp k0 A0') k /\ tyeq G A0 A0' k0.
  Proof.
    intros Hp Hk HB HA. start (tsharp k0 A0) HA. injection E as <- <-.
    destruct HE as [_ [A0' (HR & H1)]]. exists A0'. split; [exact HR | eapply LR_pEq; eassumption].
  Qed.

  Lemma e_inv_U G A B k k' : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A (tsort k') k -> redTy G B (tsort k') k.
  Proof.
    intros Hp Hk HB HA. start (tsort k') HA. injection E as <-. destruct HE as [_ HR]. exact HR.
  Qed.

  Lemma e_inv_unit G A B k : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A tunitT k -> redTy G B tunitT k.
  Proof.
    intros Hp Hk HB HA. start tunitT HA. destruct HE as [_ HR]. exact HR.
  Qed.

  Lemma e_inv_ne G A B k N : haspred G Pe -> notP k -> tyeq G A B k -> redTy G A N k -> neutral phe N ->
    exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k.
  Proof.
    intros Hp Hk HB HA Hn. pose proof (proj1 Hn) as HW.
    destruct (e_LR0 _ _ _ Hp (proj1 (proj2 HA))) as [? [? [Hl [X0 HE]]]].
    specialize (HE B HB). revert Hp Hk HB HA HW HE Hn Hl. destruct X0; intros Hp Hk HB HA HW HE Hn Hl;
      try contradiction;
      try (pose proof (redTy_det _ _ _ _ _ _ HA HW r) as E;
           specialize (E ltac:(apply canonical_whnf; exact I)); subst;
           exfalso; apply (proj2 Hn); exact I).
    pose proof (redTy_det _ _ _ _ _ _ HA HW r (proj1 n0)) as E. subst.
    destruct HE as [_ HE]. exact HE.
  Qed.

(** ** Presupposition of type equality at [¶ₑ] *)

Lemma e_isty_r G A B k : haspred G Pe -> isty G A k -> tyeq G A B k -> isty G B k.
Proof.
  intros Hp Hi HB. destruct (e_LR0 _ _ _ Hp Hi) as [l [P0 [_ [X0 HE]]]]. specialize (HE B HB).
  clear Hi HB. revert HE. destruct X0; cbn; unfold binderEq; intros HE;
    repeat match goal with
           | H : _ /\ _ |- _ => destruct H
           | H : exists _, _ |- _ => destruct H
           end;
    first [ assumption | match goal with R : redTy _ B _ _ |- _ => exact (proj1 (proj2 R)) end ].
Qed.
