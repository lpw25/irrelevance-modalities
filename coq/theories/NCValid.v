(** * Validity for normalisation at phase c.

    The generic relation at phase c with relevant [∀] arguments. Its
    fundamental lemma covers typing derivations at contexts without
    [¶e]. At phase c, [outS_c b x] reduces to its boundary whatever [x]
    is: the relevant content of an element of the prop [{A | c ↪ b}] is
    already in its type. So no prop is ever inspected, and phase-0
    normalisation follows (phase-0 term equality is [¶c]-equality).
    Validity asks only the structural content: substitutions are typed
    and equal at [¶e] by layer e, and the packs of their types come from
    packability. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NLReWk
  NLReConv NValid NFund0 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum.

Notation L := (LRgl phc False).

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Contexts without [¶e] *)

Fixpoint nope (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar _ _ :: G => nope G
  | erestr Pe :: _ => False
  | erestr Pc :: G => nope G
  end.

Lemma nope_haspred G : nope G -> haspred G Pe -> False.
Proof.
  intros N H. remember Pe as P eqn:EP. revert N EP. induction H; intros N EP; cbn in N; subst.
  - exact N.
  - exact (IHhaspred N eq_refl).
  - destruct Q; [exact (IHhaspred N eq_refl) | exact N].
  - discriminate.
Qed.

(** ** Substitutions *)

Fixpoint VS (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G =>
      VS D (shift s) (shift s') G /\
      exists P, L (rank k) D (subst (shift s) A) k P /\ pTmEq P (s 0) (s' 0)
  | erestr Q :: G => VS D s s' G /\ haspred D Q
  end.

(** Valid substitutions are valid at layer e. *)
Lemma VS_e D s s' G : wf G -> wf D -> haspred D Pe -> VS D s s' G -> VSubEq D s s' G.
Proof.
  intros HG Hw Hp. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct (wf_inv_var _ _ _ HG) as [HG' HA]. destruct V as [V [P (X & H)]].
    pose proof (IH HG' _ _ V) as Ve. split; [exact Ve|].
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp Ve) as [Pe (Xe & Ee)].
    destruct (proj1 (proj2 fundamental) _ _ _ HA D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ Ve)) as [Pe' (Xe' & _)].
    exists Pe, Pe'. splits; try assumption.
    exact (e_tmeq _ _ _ _ _ _ _ Xe ltac:(lia) (LRgl_escTmEq _ _ _ _ _ _ _ X H)).
  - destruct V as [V Hq]. split; [exact (IH (wf_inv_restr _ _ HG) _ _ V) | exact Hq].
Qed.

Lemma VS_wk E r D s s' G : wren E r D -> VS D s s' G -> VS E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof.
  intros w. revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & H)]]. split; [exact (IH _ _ V)|].
    destruct (LRl_wk_g _ _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
    rewrite ren_subst in X1. exists P1. split; [exact X1 | apply W3; exact H].
  - destruct V as [V H]. split; [exact (IH _ _ V) | eapply wren_haspred; eassumption].
Qed.

Lemma VS_ext D s s' G A k a a' P :
  VS D s s' G -> L (rank k) D (subst s A) k P -> pTmEq P a a' -> VS D (scons a s) (scons a' s') (evar A k :: G).
Proof. intros V X H. cbn. split; [exact V|]. exists P. split; assumption. Qed.

Lemma VS_var D s s' G : VS D s s' G -> forall n A k, nth_ty G n = Some (A, k) ->
  exists P, L (rank k) D (subst s A) k P /\ pTmEq P (s n) (s' n).
Proof.
  revert s s'. induction G as [|[B k'|Q] G IH]; intros s s' V n A k Hn; cbn in *.
  - discriminate.
  - destruct V as [V [P (X & H)]]. destruct n as [|n].
    + injection Hn as <- <-. unfold wk. rewrite subst_ren. exists P. split; assumption.
    + destruct (nth_ty G n) as [[A' k'']|] eqn:E; cbn in Hn; [|discriminate].
      injection Hn as <- <-. unfold wk. rewrite subst_ren. exact (IH _ _ V n A' k'' E).
  - destruct V as [V H]. exact (IH _ _ V n A k Hn).
Qed.

(** ** Valid typing *)

Definition VT (G : ctx) (t A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D Pe -> VS D s s' G ->
    exists P, L (rank k) D (subst s A) k P /\ pTmEq P (subst s t) (subst s' t).

Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** The declarative facts, from layer e. *)
Lemma VS_typ G t A k D s s' : typ G t A k -> wf D -> haspred D Pe -> VS D s s' G ->
  typ D (subst s t) (subst s A) k /\ typ D (subst s' t) (subst s A) k /\
  tmeq D (subst s t) (subst s' t) (subst s A) k /\ tyeq D (subst s A) (subst s' A) k.
Proof.
  intros Ht Hw Hp V. pose proof (VS_e _ _ _ _ (typ_wf _ _ _ _ Ht) Hw Hp V) as Ve.
  destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Ht D _ _ Hw Hp Ve) as [P (X & E & H)].
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [H1 H2].
  splits; [eapply LRl_escTm; eassumption | eapply LRl_escTm; eassumption
          | eapply LRl_escTmEq; eassumption | eapply LRl_escEq; eassumption].
Qed.

Lemma VS_isty G A k D s s' : isty G A k -> wf D -> haspred D Pe -> VS D s s' G ->
  isty D (subst s A) k /\ isty D (subst s' A) k /\ tyeq D (subst s A) (subst s' A) k.
Proof.
  intros Hi Hw Hp V. pose proof (VS_e _ _ _ _ (isty_wf _ _ _ Hi) Hw Hp V) as Ve.
  destruct (proj1 (proj2 fundamental) _ _ _ Hi D _ _ Hw Hp Ve) as [P (X & E)].
  pose proof (LRl_escEq _ _ _ _ _ _ X E) as HE.
  splits; [exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))) | eapply e_isty_r; [exact Hp | | exact HE] | exact HE].
  exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

(** A pack for every substituted type. *)
Lemma VS_pack G A k D s s' : isty G A k -> wf D -> haspred D Pe -> VS D s s' G ->
  exists P, L (rank k) D (subst s A) k P.
Proof.
  intros Hi Hw Hp V. destruct (VS_isty _ _ _ _ _ _ Hi Hw Hp V) as (H1 & _).
  exact (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp H1).
Qed.

(** To prove validity it suffices to relate the terms in one pack. *)
Lemma VT_intro G t A k : isty G A k ->
  (forall D s s' P, wf D -> haspred D Pe -> VS D s s' G -> L (rank k) D (subst s A) k P ->
     pTmEq P (subst s t) (subst s' t)) -> VT G t A k.
Proof.
  intros Hi H. vstart. destruct (VS_pack _ _ _ _ _ _ Hi Hw Hp V) as [P X].
  exists P. split; [exact X | exact (H _ _ _ _ Hw Hp V X)].
Qed.

Lemma VT_any G t A k D s s' P : VT G t A k -> wf D -> haspred D Pe -> VS D s s' G ->
  L (rank k) D (subst s A) k P -> pTmEq P (subst s t) (subst s' t).
Proof.
  intros Vt Hw Hp V X. destruct (Vt D s s' Hw Hp V) as [P0 (X0 & H)].
  apply (LRgl_irrel _ _ _ _ _ _ X0 X). exact H.
Qed.

(** Validity of substitutions is reflexive on the left. *)
Lemma VS_refl_l D s s' G : VS D s s' G -> VS D s s G.
Proof.
  revert s s'. induction G as [|[A k|Q] G IH]; intros s s' V; cbn in *.
  - exact I.
  - destruct V as [V [P (X & H)]]. split; [exact (IH _ _ V)|]. exists P. split; [exact X|].
    exact (LRgl_tmrefl _ _ _ _ _ _ X (proj1 (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X H))).
  - destruct V as [V H]. split; [exact (IH _ _ V) | exact H].
Qed.
