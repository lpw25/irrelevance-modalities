(** * Completeness of normal forms at [¶ₑ].

    Declaratively equal terms of a context where [¶ₑ] holds have a common
    normal form ([nfE]), and equal types a common normal form as codes.
    With soundness ([NNfESound]) and uniqueness ([NNfEDet]) of normal
    forms, this characterises conversion at [¶ₑ]: two terms are equal
    exactly when they have the same normal form. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe MLRe NNfE NNfEDet NNfEAux NNfESound
  MNf MLReProps MLReReflect MValid MFundMain.

Lemma subst_tvar_id t : subst tvar t = t.
Proof. apply subst_id. Qed.

(** Every well-typed term has a normal form. *)
Theorem normalise_e G t A k : haspred G Pe -> typ G t A k -> exists v, nfE G t A k v.
Proof.
  intros Hp Ht. destruct (reducible2 _ _ _ _ Hp Ht) as [P (X & H)]. exact (LRl_esc_tm2 _ _ _ _ _ X t H).
Qed.

(** Equal terms have a common normal form. *)
Theorem complete_e G t u A k : haspred G Pe -> tmeq G t u A k -> exists v, nfE G t A k v /\ nfE G u A k v.
Proof.
  intros Hp E. pose proof (tmeq_wf _ _ _ _ _ E) as Hw.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental2))) _ _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id2 _ Hw Hp))
    as [P (X & _ & H)].
  rewrite !subst_id in X. rewrite !subst_id in H. exact (LRl_esc_eq2 _ _ _ _ _ X _ _ H).
Qed.

(** Equal types have a common normal form, as codes. *)
Theorem complete_ty_e G A B k : haspred G Pe -> tyeq G A B k ->
  exists v, nfE G A (tsort k) (usort k) v /\ nfE G B (tsort k) (usort k) v.
Proof.
  intros Hp E. pose proof (tyeq_wf _ _ _ _ E) as Hw.
  destruct (proj1 (proj2 (proj2 (proj2 fundamental2))) _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id2 _ Hw Hp))
    as [P [Q (X & _ & H)]].
  rewrite !subst_id in X. rewrite !subst_id in H. exact (LRl_code_eq2 _ _ _ _ _ X _ H).
Qed.

(** Conversion at [¶ₑ] is the identity of normal forms. *)
Theorem conv_iff_nf_e G t u A k v : haspred G Pe -> nfE G t A k v ->
  (tmeq G t u A k <-> nfE G u A k v).
Proof.
  intros Hp Hv. split.
  - intros E. destruct (complete_e _ _ _ _ _ Hp E) as (v' & H1 & H2).
    pose proof (proj1 nf_det _ _ _ _ _ Hv _ H1) as <-. exact H2.
  - intros Hu. exact (nfE_sound _ _ _ _ _ _ Hp Hv Hu).
Qed.
