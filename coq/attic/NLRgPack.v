(** * Packability for the generic relation.

    Types have e-structure in the generic relation, so every derivation
    of layer e gives one of the generic relation, at every world: the
    families of packs are chosen canonically, and type equality is
    compared through layer e's inversion lemmas. Hence every well-typed
    type at a [¶e]-context has a generic pack, which accepts every equal
    type. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReLevel NValid NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti.

Section Pack.
Context {ph : phase} {fi : Prop}.

Definition recg (l : nat) : ctx -> tm -> kind -> Pack -> Prop :=
  match l with 0 => fun _ _ _ _ => False | S l' => LRgl ph fi l' end.

Lemma LRgl_recg l G A k P : LRgl ph fi l G A k P <-> LRg ph fi l (recg l) G A k P.
Proof. destruct l; reflexivity. Qed.

Definition GP (l : nat) (G : ctx) (X : tm) (k : kind) : Prop :=
  exists P, LRgl ph fi l G X k P /\ (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y).

Lemma mkGP l G X k P : LRg ph fi l (recg l) G X k P -> (forall Y, isty G Y k -> tyeq G X Y k -> pEq P Y) ->
  GP l G X k.
Proof. intros H C. exists P. split; [apply LRgl_recg; exact H | exact C]. Qed.

Lemma GP_canon l G X k : GP l G X k ->
  LRg ph fi l (recg l) G X k (canong (ph:=ph) (fi:=fi) l (recg l) G X k) /\
  (forall Y, isty G Y k -> tyeq G X Y k -> pEq (canong (ph:=ph) (fi:=fi) l (recg l) G X k) Y).
Proof.
  intros [P [H C]]. apply LRgl_recg in H. split; [exact (LR_canon_g _ _ _ _ _ _ H)|].
  intros Y Hi E. apply (canon_eq_g _ _ _ _ _ _ H). apply C; assumption.
Qed.

Ltac world h r w0 :=
  let Hw0 := fresh "Hw0" in let Hp0 := fresh "Hp0" in let HR0 := fresh "HR0" in
  pose proof (wren_wf _ _ _ w0) as Hw0; pose proof (wren_haspred _ _ _ Pe w0 h) as Hp0;
  pose proof (redTy_ren _ _ _ _ _ _ r w0) as HR0; cbn [ren] in HR0.

Theorem e_to_g l G X k Pe : LR l (recl l) G X k Pe -> rank k <= l ->
  forall D r (w : wren D r G), GP l D (ren r X) k.
Proof.
  induction 1; intros Hl D0 r0 w0.
  (* prop *)
  - pose proof (wren_wf _ _ _ w0) as Hw0. pose proof (wren_haspred _ _ _ Pe w0 h) as Hp0.
    apply (mkGP _ _ _ _ (propPack D0 (ren r0 A) kP)).
    + apply LRgprop; [exact Hw0 | exact Hp0 | eapply ren_isty; eassumption].
    + intros Y Hi E. split; assumption.
  (* universe *)
  - world h r w0. apply (mkGP _ _ _ _ (uPackg ph D0 (ren r0 A) k (recg l) k')).
    + apply LRgU; assumption.
    + intros Y Hi E. split; [exact E | exact (e_inv_U _ _ _ _ _ Hp0 n E HR0)].
  (* neutral *)
  - world h r w0. apply (mkGP _ _ _ _ (nePackg ph D0 (ren r0 A) k (ren r0 N))).
    + apply LRgne; try assumption. apply ren_neutral; exact n0.
    + intros Y Hi E. split; [exact E|]. exact (e_inv_ne _ _ _ _ _ Hp0 n E HR0 (ren_neutral _ _ _ n0)).
  (* unit *)
  - world h r w0. apply (mkGP _ _ _ _ (unitPackg ph D0 (ren r0 A) k)).
    + apply LRgunit; assumption.
    + intros Y Hi E. split; [exact E | exact (e_inv_unit _ _ _ _ Hp0 n E HR0)].
  (* pi *)
  - world h r w0. destruct (rank_pi _ _ _ n k0) as [HrA HrB].
    pose (PF' := fun D r' (w' : wren D r' D0) => canong (ph:=ph) (fi:=fi) l (recg l) D (ren r' (ren r0 F)) kA).
    pose (PG' := fun D r' (w' : wren D r' D0) a (h' : pTm (PF' D r' w') a) =>
                   canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB).
    assert (XF : forall D r' (w' : wren D r' D0), LRg ph fi l (recg l) D (ren r' (ren r0 F)) kA (PF' D r' w') /\
               (forall Y, isty D Y kA -> tyeq D (ren r' (ren r0 F)) Y kA -> pEq (PF' D r' w') Y)).
    { intros D r' w'. exact (GP_canon _ _ _ _ (H D0 r0 w0 ltac:(lia) D r' w')). }
    assert (XG : forall D r' (w' : wren D r' D0) a, typ D a (ren r' (ren r0 F)) kA ->
               LRg ph fi l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB
                 (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) /\
               (forall Y, isty D Y kB -> tyeq D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) Y kB ->
                  pEq (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) Y)).
    { intros D r' w' a Ha. rewrite ren_comp_eq in Ha. rewrite ren_up_comp_eq.
      assert (he : pTm (PF D _ (wcomp w' w0)) a)
        by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l0 D _ (wcomp w' w0))) ltac:(lia) Ha).
      pose proof (H0 D _ (wcomp w' w0) a he ltac:(lia) D (fun n => n) (wren_id _ (wren_wf _ _ _ w'))) as G1.
      rewrite ren_id in G1. exact (GP_canon _ _ _ _ G1). }
    apply (mkGP _ _ _ _ (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tpi kA kB))
                                 (funTmg ph D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False)
                                 (funTmEqg ph D0 (ren r0 A) k PF' PG' (tapp kB) (ren (upr r0) Gc) kB False))).
    + apply (LRgpi ph fi l (recg l) D0 (ren r0 A) k kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try assumption.
      * eapply ren_isty; eassumption.
      * eapply ren_isty; [exact i0 | apply wren_up_isty; [eapply ren_isty; [exact i | exact w0] | exact w0]].
      * intros D r' w'. exact (proj1 (XF D r' w')).
      * intros D r' w' a ha. exact (proj1 (XG D r' w' a (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha))).
      * intros D r' w' a b ha hb hab.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) hb) as Hb.
        pose proof (LR_pTmEq_g _ _ _ _ _ _ _ _ (proj1 (XF D r' w')) hab) as Hab.
        apply (proj2 (XG D r' w' a Ha)).
        -- exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' b Hb))))).
        -- rewrite ren_comp_eq in Ha, Hb, Hab. rewrite ren_up_comp_eq.
           pose proof (LRr_l _ _ _ _ _ (l0 D _ (wcomp w' w0))) as XA.
           pose proof (e_tm _ _ _ _ _ _ XA ltac:(lia) Ha) as he_a.
           pose proof (e_tm _ _ _ _ _ _ XA ltac:(lia) Hb) as he_b.
           pose proof (e_tmeq _ _ _ _ _ _ _ XA ltac:(lia) Hab) as he_ab.
           exact (LR_pEq _ _ _ _ _ _ _ (l1 D _ (wcomp w' w0) a he_a) (p D _ (wcomp w' w0) a b he_a he_b he_ab)).
    + intros Y HiY EY. destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp0 n EY HR0) as [F' [G' (HRY & EF & EG)]].
      split; [exact EY|]. exists F', G'. split; [exact HRY|split].
      * intros D r' w'. apply (proj2 (XF D r' w')).
        -- eapply ren_isty; [eapply e_isty_r; [exact Hp0 | eapply ren_isty; eassumption | exact EF] | exact w'].
        -- eapply ren_tyeq; [exact EF | exact w'].
      * intros D r' w' a ha. pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        apply (proj2 (XG D r' w' a Ha)); [| exact (EG D r' w' a Ha)].
        eapply e_isty_r; [eapply wren_haspred; eassumption | | exact (EG D r' w' a Ha)].
        exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' a Ha))))).
  (* fall *)
  - world h r w0. destruct (rank_pi _ _ _ n k0) as [HrA HrB].
    pose (PF' := fun D r' (w' : wren D r' D0) => canong (ph:=ph) (fi:=fi) l (recg l) D (ren r' (ren r0 F)) (kG i)).
    pose (PG' := fun D r' (w' : wren D r' D0) a (h' : pTm (PF' D r' w') a) =>
                   canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB).
    assert (XF : forall D r' (w' : wren D r' D0), LRg ph fi l (recg l) D (ren r' (ren r0 F)) (kG i) (PF' D r' w') /\
               (forall Y, isty D Y (kG i) -> tyeq D (ren r' (ren r0 F)) Y (kG i) -> pEq (PF' D r' w') Y)).
    { intros D r' w'. exact (GP_canon _ _ _ _ (H0 D0 r0 w0 ltac:(lia) D r' w')). }
    assert (XG : forall D r' (w' : wren D r' D0) a, typ D a (ren r' (ren r0 F)) (kG i) ->
               LRg ph fi l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB
                 (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) /\
               (forall Y, isty D Y kB -> tyeq D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) Y kB ->
                  pEq (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) Y)).
    { intros D r' w' a Ha. rewrite ren_comp_eq in Ha. rewrite ren_up_comp_eq.
      pose proof (H D _ (wcomp w' w0) a Ha ltac:(lia) D (fun n => n) (wren_id _ (wren_wf _ _ _ w'))) as G1.
      rewrite ren_id in G1. exact (GP_canon _ _ _ _ G1). }
    apply (mkGP _ _ _ _ (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tfall i kB))
                                 (funTmg ph D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB fi)
                                 (funTmEqg ph D0 (ren r0 A) k PF' PG' (tinst kB) (ren (upr r0) Gc) kB fi))).
    + apply (LRgfall ph fi l (recg l) D0 (ren r0 A) k i kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try assumption.
      * eapply ren_isty; eassumption.
      * eapply ren_isty; [exact i0 | apply wren_up_isty; [eapply ren_isty; [exact i1 | exact w0] | exact w0]].
      * intros D r' w'. exact (proj1 (XF D r' w')).
      * intros D r' w' a ha. exact (proj1 (XG D r' w' a (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha))).
      * intros D r' w' a b ha hb.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) hb) as Hb.
        apply (proj2 (XG D r' w' a Ha)).
        -- exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' b Hb))))).
        -- rewrite ren_comp_eq in Ha, Hb. rewrite ren_up_comp_eq.
           exact (LR_pEq _ _ _ _ _ _ _ (l0 D _ (wcomp w' w0) a Ha) (p D _ (wcomp w' w0) a b Ha Hb)).
    + intros Y HiY EY. destruct (e_inv_fall _ _ _ _ _ _ _ _ Hp0 n EY HR0) as [F' [G' (HRY & EF & EG)]].
      split; [exact EY|]. exists F', G'. split; [exact HRY|split].
      * intros D r' w'. apply (proj2 (XF D r' w')).
        -- eapply ren_isty; [eapply e_isty_r; [exact Hp0 | eapply ren_isty; eassumption | exact EF] | exact w'].
        -- eapply ren_tyeq; [exact EF | exact w'].
      * intros D r' w' a ha. pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        apply (proj2 (XG D r' w' a Ha)); [| exact (EG D r' w' a Ha)].
        eapply e_isty_r; [eapply wren_haspred; eassumption | | exact (EG D r' w' a Ha)].
        exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' a Ha))))).
  (* sig *)
  - world h r w0. destruct (rank_sig _ _ _ n k0) as [HrA HrB].
    pose (PF' := fun D r' (w' : wren D r' D0) => canong (ph:=ph) (fi:=fi) l (recg l) D (ren r' (ren r0 F)) kA).
    pose (PG' := fun D r' (w' : wren D r' D0) a (h' : pTm (PF' D r' w') a) =>
                   canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB).
    assert (XF : forall D r' (w' : wren D r' D0), LRg ph fi l (recg l) D (ren r' (ren r0 F)) kA (PF' D r' w') /\
               (forall Y, isty D Y kA -> tyeq D (ren r' (ren r0 F)) Y kA -> pEq (PF' D r' w') Y)).
    { intros D r' w'. exact (GP_canon _ _ _ _ (H D0 r0 w0 ltac:(lia) D r' w')). }
    assert (XG : forall D r' (w' : wren D r' D0) a, typ D a (ren r' (ren r0 F)) kA ->
               LRg ph fi l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB
                 (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) /\
               (forall Y, isty D Y kB -> tyeq D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) Y kB ->
                  pEq (canong (ph:=ph) (fi:=fi) l (recg l) D (inst1 (ren (upr r') (ren (upr r0) Gc)) a) kB) Y)).
    { intros D r' w' a Ha. rewrite ren_comp_eq in Ha. rewrite ren_up_comp_eq.
      assert (he : pTm (PF D _ (wcomp w' w0)) a)
        by exact (e_tm _ _ _ _ _ _ (LRr_l _ _ _ _ _ (l0 D _ (wcomp w' w0))) ltac:(lia) Ha).
      pose proof (H0 D _ (wcomp w' w0) a he ltac:(lia) D (fun n => n) (wren_id _ (wren_wf _ _ _ w'))) as G1.
      rewrite ren_id in G1. exact (GP_canon _ _ _ _ G1). }
    apply (mkGP _ _ _ _ (mkPack (fun B => binderEq D0 (ren r0 A) k PF' PG' B (tsig kA kB))
                                 (sigTmg ph D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F))
                                 (sigTmEqg ph D0 (ren r0 A) k PF' PG' (ren (upr r0) Gc) kB kA (ren r0 F)))).
    + apply (LRgsig ph fi l (recg l) D0 (ren r0 A) k kA kB (ren r0 F) (ren (upr r0) Gc) PF' PG'); try assumption.
      * eapply ren_isty; eassumption.
      * eapply ren_isty; [exact i0 | apply wren_up_isty; [eapply ren_isty; [exact i | exact w0] | exact w0]].
      * intros D r' w'. exact (proj1 (XF D r' w')).
      * intros D r' w' a ha. exact (proj1 (XG D r' w' a (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha))).
      * intros D r' w' a b ha hb hab.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) hb) as Hb.
        pose proof (LR_pTmEq_g _ _ _ _ _ _ _ _ (proj1 (XF D r' w')) hab) as Hab.
        apply (proj2 (XG D r' w' a Ha)).
        -- exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' b Hb))))).
        -- rewrite ren_comp_eq in Ha, Hb, Hab. rewrite ren_up_comp_eq.
           pose proof (LRr_l _ _ _ _ _ (l0 D _ (wcomp w' w0))) as XA.
           pose proof (e_tm _ _ _ _ _ _ XA ltac:(lia) Ha) as he_a.
           pose proof (e_tm _ _ _ _ _ _ XA ltac:(lia) Hb) as he_b.
           pose proof (e_tmeq _ _ _ _ _ _ _ XA ltac:(lia) Hab) as he_ab.
           exact (LR_pEq _ _ _ _ _ _ _ (l1 D _ (wcomp w' w0) a he_a) (p D _ (wcomp w' w0) a b he_a he_b he_ab)).
    + intros Y HiY EY. destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp0 n EY HR0) as [F' [G' (HRY & EF & EG)]].
      split; [exact EY|]. exists F', G'. split; [exact HRY|split].
      * intros D r' w'. apply (proj2 (XF D r' w')).
        -- eapply ren_isty; [eapply e_isty_r; [exact Hp0 | eapply ren_isty; eassumption | exact EF] | exact w'].
        -- eapply ren_tyeq; [exact EF | exact w'].
      * intros D r' w' a ha. pose proof (LR_pTm_g _ _ _ _ _ _ _ (proj1 (XF D r' w')) ha) as Ha.
        apply (proj2 (XG D r' w' a Ha)); [| exact (EG D r' w' a Ha)].
        eapply e_isty_r; [eapply wren_haspred; eassumption | | exact (EG D r' w' a Ha)].
        exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ (proj1 (XG D r' w' a Ha))))).
  (* sum *)
  - world h r w0. pose proof (rank_kle _ _ k1) as Hk0.
    destruct (IHLR1 ltac:(lia) D0 r0 w0) as [Q1 [Y1 C1]]. destruct (IHLR2 ltac:(lia) D0 r0 w0) as [Q2 [Y2 C2]].
    apply LRgl_recg in Y1, Y2.
    apply (mkGP _ _ _ _ (sumPackg ph D0 (ren r0 A) k Q1 k0 Q2 (ren r0 A1) (ren r0 A2))).
    + apply LRgsum; assumption.
    + intros Y HiY EY. destruct (e_inv_sum _ _ _ _ _ _ _ Hp0 n EY HR0) as [A1' [A2' (HRY & E1 & E2)]].
      split; [exact EY|]. exists A1', A2'. split; [exact HRY|split].
      * apply C1; [eapply e_isty_r; [exact Hp0 | | exact E1] | exact E1].
        exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ Y1))).
      * apply C2; [eapply e_isty_r; [exact Hp0 | | exact E2] | exact E2].
        exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ Y2))).
  (* id *)
  - world h r w0. pose proof (rank_id _ _ k0) as HkA.
    destruct (IHLR ltac:(lia) D0 r0 w0) as [Q [Y0 C0]]. apply LRgl_recg in Y0.
    apply (mkGP _ _ _ _ (idPackg ph D0 (ren r0 A) k Q kA (ren r0 A0) (ren r0 a) (ren r0 b))).
    + apply LRgid; try assumption; eapply ren_typ; [eapply LR_pTm; eassumption | exact w0 | eapply LR_pTm; eassumption | exact w0].
    + intros Y HiY EY. destruct (e_inv_id _ _ _ _ _ _ _ _ Hp0 n EY HR0) as [A0' [a' [b' (HRY & E0 & Ea & Eb)]]].
      split; [exact EY|]. exists A0', a', b'. split; [exact HRY|]. split; [| split; assumption].
      apply C0; [eapply e_isty_r; [exact Hp0 | | exact E0] | exact E0].
      exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ Y0))).
  (* open *)
  - world h r w0. pose proof (rank_kle _ _ k1) as Hk0.
    destruct (IHLR ltac:(lia) D0 r0 w0) as [Q [Y0 C0]]. apply LRgl_recg in Y0.
    apply (mkGP _ _ _ _ (openPackg ph D0 (ren r0 A) k Q k0 P (ren r0 A0))).
    + apply LRgopen; assumption.
    + intros Y HiY EY. destruct (e_inv_open _ _ _ _ _ _ _ Hp0 n EY HR0) as [A0' (HRY & E0)].
      split; [exact EY|]. exists A0'. split; [exact HRY|].
      apply C0; [eapply e_isty_r; [exact Hp0 | | exact E0] | exact E0].
      exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ Y0))).
  (* closed *)
  - world h r w0. pose proof (rank_pred _ _ _ n k1) as Hk0.
    destruct (IHLR ltac:(lia) D0 r0 w0) as [Q [Y0 C0]]. apply LRgl_recg in Y0.
    apply (mkGP _ _ _ _ (closedPackg ph D0 (ren r0 A) k Q k0 P (ren r0 A0))).
    + apply LRgclosed; assumption.
    + intros Y HiY EY. destruct (e_inv_closed _ _ _ _ _ _ _ Hp0 n EY HR0) as [A0' (HRY & E0)].
      split; [exact EY|]. exists A0'. split; [exact HRY|].
      apply C0; [eapply e_isty_r; [exact Hp0 | | exact E0] | exact E0].
      exact (proj2 (proj2 (LR_wf_g _ _ _ _ _ _ Y0))).
  (* ext *)
  - world h r w0. pose proof (rank_pred _ _ _ n k1) as Hk0.
    pose (PF' := fun D r' (w' : wren D r' D0) => canong (ph:=ph) (fi:=fi) l (recg l) D (ren r' (ren r0 A0)) k0).
    assert (XF : forall D r' (w' : wren D r' D0), LRg ph fi l (recg l) D (ren r' (ren r0 A0)) k0 (PF' D r' w') /\
               (forall Y, isty D Y k0 -> tyeq D (ren r' (ren r0 A0)) Y k0 -> pEq (PF' D r' w') Y)).
    { intros D r' w'. pose proof (IHLR ltac:(lia) D _ (wcomp w' w0)) as G1. rewrite <- ren_comp_eq in G1.
      exact (GP_canon _ _ _ _ G1). }
    match goal with XA : LR _ _ _ A0 k0 _ |- _ =>
      pose proof (LR_pTm _ _ _ _ _ _ _ XA p) as Hb; pose proof (proj2 (proj2 (LR_wf _ _ _ _ _ _ XA))) as HiA0 end.
    apply (mkGP _ _ _ _ (extPackg ph D0 (ren r0 A) k PF' k0 P (ren r0 A0) (ren r0 b))).
    + apply LRgext; try assumption.
      * eapply ren_isty; eassumption.
      * intros D r' w'. exact (proj1 (XF D r' w')).
      * eapply ren_typ; eassumption.
    + intros Y HiY EY. destruct (e_inv_ext _ _ _ _ _ _ _ _ Hp0 n EY HR0) as [A0' [b' (HRY & E0 & Eb)]].
      split; [exact EY|]. exists A0', b'. split; [exact HRY|]. split; [|exact Eb].
      intros D r' w'. apply (proj2 (XF D r' w')).
      * eapply ren_isty; [eapply e_isty_r; [exact Hp0 | eapply ren_isty; eassumption | exact E0] | exact w'].
      * eapply ren_tyeq; [exact E0 | exact w'].
  (* conv *)
  - exact (IHLR Hl D0 r0 w0).
Qed.

(** ** Packability *)

Theorem packable l : Packable_g (ph:=ph) (fi:=fi) l.
Proof.
  intros G X k Hl Hw Hp Hi. destruct (e_ty _ _ _ Hp Hi) as [Pe Xe].
  destruct (LRl_level (rank k) (rank k) l G X k Pe ltac:(lia) ltac:(lia) Hl Xe) as [Pe' [Xe' _]].
  pose proof (e_to_g l G X k Pe' (proj1 (LRl_recl _ _ _ _ _) Xe') Hl G (fun n => n) (wren_id _ Hw)) as H.
  rewrite ren_id in H. exact H.
Qed.

End Pack.
