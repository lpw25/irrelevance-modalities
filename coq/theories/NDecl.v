(** * Declarative facts used by the normalisation proof. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen.

(** ** Every judgement has a well-formed context. *)

Lemma wf_inv_var G A k : wf (evar A k :: G) -> wf G /\ isty G A k.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_inv_restr G P : wf (erestr P :: G) -> wf G.
Proof. intros H; inversion H; subst; auto. Qed.

Theorem ctx_wf :
  (forall G, wf G -> wf G) /\
  (forall G A k, isty G A k -> wf G) /\
  (forall G t A k, typ G t A k -> wf G) /\
  (forall G A B k, tyeq G A B k -> wf G) /\
  (forall G a b A k, tmeq G a b A k -> wf G).
Proof.
  apply igtt_mut; intros; auto;
    repeat match goal with
           | H : wf (evar _ _ :: _) |- _ => apply wf_inv_var in H as [? ?]
           | H : wf (erestr _ :: _) |- _ => apply wf_inv_restr in H
           end;
    try assumption;
    try (constructor; assumption);
    try (constructor; [assumption | assumption]).
Qed.

Lemma isty_wf G A k : isty G A k -> wf G. Proof. apply ctx_wf. Qed.
Lemma typ_wf G t A k : typ G t A k -> wf G. Proof. apply ctx_wf. Qed.
Lemma tyeq_wf G A B k : tyeq G A B k -> wf G. Proof. apply ctx_wf. Qed.
Lemma tmeq_wf G a b A k : tmeq G a b A k -> wf G. Proof. apply ctx_wf. Qed.

(** ** Renamings *)

Lemma wren_id G : wf G -> wren G (fun n => n) G.
Proof.
  intros H. repeat split; auto. intros n A k Hl. rewrite ren_id. assumption.
Qed.

Lemma wren_comp D E G r s : wren E s D -> wren D r G -> wren E (fun n => s (r n)) G.
Proof.
  intros [Hw [Hl Hp]] [_ [Hl' Hp']]. repeat split; auto.
  intros n A k H. rewrite <- ren_ren. apply Hl, Hl', H.
Qed.

Lemma wren_wk1 G B k : wf (evar B k :: G) -> wren (evar B k :: G) S G.
Proof.
  intros H. repeat split; auto.
  - intros n A k' Hl. apply look_there. assumption.
  - intros P HP. constructor. assumption.
Qed.

Lemma wren_wkr G P : wf G -> wren (erestr P :: G) (fun n => n) G.
Proof.
  intros H. repeat split.
  - constructor; assumption.
  - intros n A k Hl. rewrite ren_id. constructor. assumption.
  - intros Q HQ. apply hp_restr. assumption.
Qed.

(** Discharging a restriction that already holds is a renaming. *)
Lemma wren_discharge G P : wf G -> haspred G P -> wren G (fun n => n) (erestr P :: G).
Proof.
  intros H HP. apply wren_restr_r; [apply wren_id; assumption | assumption].
Qed.

Lemma ren_isty G A k D r : isty G A k -> wren D r G -> isty D (ren r A) k.
Proof. intros H Hr. apply (proj1 (proj2 renaming) _ _ _ H). assumption. Qed.

Lemma ren_typ G t A k D r : typ G t A k -> wren D r G -> typ D (ren r t) (ren r A) k.
Proof. intros H Hr. apply (proj1 (proj2 (proj2 renaming)) _ _ _ _ H). assumption. Qed.

Lemma ren_tyeq G A B k D r : tyeq G A B k -> wren D r G -> tyeq D (ren r A) (ren r B) k.
Proof. intros H Hr. apply (proj1 (proj2 (proj2 (proj2 renaming))) _ _ _ _ H). assumption. Qed.

Lemma ren_tmeq G a b A k D r : tmeq G a b A k -> wren D r G -> tmeq D (ren r a) (ren r b) (ren r A) k.
Proof. intros H Hr. apply (proj2 (proj2 (proj2 (proj2 renaming))) _ _ _ _ _ H). assumption. Qed.

(** Judgements in a context that proves [P] hold without the restriction. *)
Lemma discharge_typ G P t A k : haspred G P -> typ (erestr P :: G) t A k -> typ G t A k.
Proof. intros; eapply ty_discharge; eassumption. Qed.

(** ** Presuppositions of equality, as far as they are easy *)

Lemma tyeq_refl' G A k : isty G A k -> tyeq G A A k.
Proof. apply tyeq_refl. Qed.

Lemma wren_up_isty G A k D r : isty D (ren r A) k -> wren D r G -> wren (evar (ren r A) k :: D) (upr r) (evar A k :: G).
Proof.
  intros HA [Hwf [Hl Hp]]. repeat split.
  - constructor; assumption.
  - intros n B k' Hn. inversion Hn; subst.
    + cbn. rewrite <- wk_ren. apply look_here.
    + cbn. rewrite <- wk_ren. apply look_there. apply Hl. assumption.
  - intros P HP. constructor. apply Hp. eapply haspred_var_inv. eassumption.
Qed.

Lemma wren_haspred D r G P : wren D r G -> haspred G P -> haspred D P.
Proof. intros [_ [_ Hp]]. apply Hp. Qed.

Lemma wren_wf D r G : wren D r G -> wf D.
Proof. intros [H _]. exact H. Qed.
