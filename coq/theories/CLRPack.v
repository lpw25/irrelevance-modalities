(** * Layer C: packability.

    Every type at a [¶]-world has a pack. The type structure comes from
    layer S: packs are built by induction on the layer-S derivation of the
    type, whose Kripke structure (over weakenings) the two relations
    share. Codomain arguments are in layer-S packs by layer-S
    reducibility, and the equality components of families come from the
    completeness of pack equality for declarative type equality. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps NLReWk
  NLReLevel NValid NEInv CTy CNf CLR CLRProps.

(** ** Pack equality is complete for type equality *)

Theorem LRC_pEq_complete G A k P : LRC G A k P -> forall B, tyeq G A B k -> pEq P B.
Proof.
  induction 1; intros B0 EB; cbn.
  (* prop *)
  - split; [exact (proj2 (c_tyeq_isty _ _ _ _ h EB)) | exact EB].
  (* U *)
  - split; [exact EB | exact (e_inv_U _ _ _ _ _ h n EB r)].
  (* ne *)
  - split; [exact EB|]. exact (e_inv_ne _ _ _ _ _ h n EB r n0).
  (* unit *)
  - split; [exact EB | exact (e_inv_unit _ _ _ _ h n EB r)].
  (* pi *)
  - split; [exact EB|]. destruct (e_inv_pi _ _ _ _ _ _ _ _ h n EB r) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact R'|]. split.
    + intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EF w0).
    + intros D r0 w0 a h0. apply H0. apply Hpw; [exact w0 | exact (LRC_pTm _ _ _ _ _ (l0 D r0 w0) h0)].
  (* sig *)
  - split; [exact EB|]. destruct (e_inv_sig _ _ _ _ _ _ _ _ h n EB r) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact R'|]. split.
    + intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EF w0).
    + intros D r0 w0 a h0. apply H0. apply Hpw; [exact w0 | exact (LRC_pTm _ _ _ _ _ (l0 D r0 w0) h0)].
  (* sum *)
  - split; [exact EB|]. destruct (e_inv_sum _ _ _ _ _ _ _ h n EB r) as (A1' & A2' & R' & E1 & E2).
    exists A1', A2'. split; [exact R'|]. split; [apply IHLRC1; exact E1 | apply IHLRC2; exact E2].
  (* id *)
  - split; [exact EB|]. destruct (e_inv_id _ _ _ _ _ _ _ _ h n EB r) as (A0' & a' & b' & R' & E0 & Ea & Eb).
    exists A0', a', b'. split; [exact R'|]. split; [apply IHLRC; exact E0 | split; assumption].
  (* param *)
  - split; [exact EB|]. destruct (e_inv_param _ _ _ _ _ _ _ h n EB r) as (I' & R' & EI).
    exists I'. split; [exact R'|]. intros D r0 w0. apply H. exact (ren_tyeq _ _ _ _ _ _ EI w0).
  (* conv *)
  - apply (PE_eq1 _ _ _ E). apply IHLRC. exact EB.
Qed.

(** ** Typed terms are in layer-S packs, at any level *)

Lemma LRl_typ_in l G A k P t : LRl l G A k P -> typ G t A k -> pTm P t.
Proof.
  intros X Ht. destruct (LRl_mono l (Nat.max l (rank k)) _ _ _ _ ltac:(lia) X) as (P' & X' & EP).
  apply (proj2 (proj1 (proj2 EP) t)). exact (e_tm _ _ _ _ _ _ X' ltac:(lia) Ht).
Qed.

(** ** Packability *)

Lemma LRC_canonC G A k : (exists P, LRC G A k P) -> LRC G A k (canonC G A k).
Proof. intros [P X]. exact (LRC_canon _ _ _ _ X). Qed.

Section Packable.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hin : forall W A k P t, LR l rec W A k P -> typ W t A k -> pTm P t.

  Lemma pk_peq E kA kB F B a b P PB : haspred E -> isty (evar F kA :: E) B kB ->
    LRC E F kA P -> pTmEq P a b -> LRC E (inst1 B a) kB PB -> pEq PB (inst1 B b).
  Proof.
    intros HpE HB XF Hab XB. apply (LRC_pEq_complete _ _ _ _ XB).
    exact (inst_tyeq_c _ _ _ _ _ _ _ _ HpE (tyeq_refl _ _ _ HB) (LRC_pTmEq _ _ _ _ _ _ XF Hab)).
  Qed.

  Theorem packable G A k P : LR l rec G A k P -> LRC G A k (canonC G A k).
  Proof.
    induction 1.
    (* prop *)
    - apply LRC_canon with (P := propPack G A kP). apply LRCprop; assumption.
    (* U *)
    - apply LRC_canon with (P := uPackC G A k k'). eapply LRCU; eassumption.
    (* ne *)
    - apply LRC_canon with (P := nePackC G A k N). eapply LRCne; eassumption.
    (* unit *)
    - apply LRC_canon with (P := unitPackC G A k). eapply LRCunit; eassumption.
    (* pi *)
    - eapply LRC_canon.
      apply (LRCpi _ _ _ kA kB F Gc (fun D r0 _ => canonC D (ren r0 F) kA)
               (fun D r0 _ a _ => canonC D (inst1 (ren (upr r0) Gc) a) kB));
        [exact w | exact h | exact n | exact r | exact k0 | exact i | exact i0 | exact H | |].
      + intros D r0 w0 a ha. apply (H0 D r0 w0 a). apply (Hin _ _ _ _ _ (l0 D r0 w0)).
        exact (LRC_pTm _ _ _ _ _ (H D r0 w0) ha).
      + intros D r0 w0 a b ha hb hab. cbn [pEq].
        refine (pk_peq _ _ _ _ _ _ _ _ _ (wren_haspred _ _ _ w0 h) _ (H D r0 w0) hab
                  (H0 D r0 w0 a (Hin _ _ _ _ _ (l0 D r0 w0) (LRC_pTm _ _ _ _ _ (H D r0 w0) ha)))).
        exact (ren_isty _ _ _ _ _ i0 (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ i w0) w0)).
    (* sig *)
    - eapply LRC_canon.
      apply (LRCsig _ _ _ kA kB F Gc (fun D r0 _ => canonC D (ren r0 F) kA)
               (fun D r0 _ a _ => canonC D (inst1 (ren (upr r0) Gc) a) kB));
        [exact w | exact h | exact n | exact r | exact k0 | exact i | exact i0 | exact H | |].
      + intros D r0 w0 a ha. apply (H0 D r0 w0 a). apply (Hin _ _ _ _ _ (l0 D r0 w0)).
        exact (LRC_pTm _ _ _ _ _ (H D r0 w0) ha).
      + intros D r0 w0 a b ha hb hab. cbn [pEq].
        refine (pk_peq _ _ _ _ _ _ _ _ _ (wren_haspred _ _ _ w0 h) _ (H D r0 w0) hab
                  (H0 D r0 w0 a (Hin _ _ _ _ _ (l0 D r0 w0) (LRC_pTm _ _ _ _ _ (H D r0 w0) ha)))).
        exact (ren_isty _ _ _ _ _ i0 (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ i w0) w0)).
    (* sum *)
    - eapply LRC_canon. eapply LRCsum; eassumption.
    (* id *)
    - eapply LRC_canon. eapply LRCid; try eassumption.
      + eapply LR_pTm; [eassumption | exact p].
      + eapply LR_pTm; [eassumption | exact p0].
    (* param *)
    - eapply LRC_canon. apply (LRCparam _ _ _ kI k' I (fun D r0 _ => canonC D (ren r0 I) kI)); assumption.
    (* conv *)
    - exact IHLR.
  Qed.
End Packable.

(** ** Every type at a [¶]-world has a pack *)

Theorem packability_canon G A k : haspred G -> isty G A k -> LRC G A k (canonC G A k).
Proof.
  intros Hp HA. destruct (e_ty _ _ _ Hp HA) as [P X]. apply LRl_recl in X.
  refine (packable _ _ _ _ _ _ _ X). intros W A' k' P' t X' Ht.
  exact (LRl_typ_in (rank k) _ _ _ _ _ (proj2 (LRl_recl _ _ _ _ _) X') Ht).
Qed.

Corollary packability G A k : haspred G -> isty G A k -> exists P, LRC G A k P.
Proof. intros Hp HA. eexists. exact (packability_canon _ _ _ Hp HA). Qed.
