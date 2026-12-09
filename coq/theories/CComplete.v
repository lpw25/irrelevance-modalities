(** * Layer C: normalisation and completeness.

    In a context that proves [¶], every well-typed term has a normal form
    ([nfC]) and every type a shape ([nfT]). Judgementally equal terms have
    the same normal form and equal types the same shape (the fundamental
    lemma at the identity substitution); conversely, terms with the same
    normal form are equal and types with the same shape are equal
    ([CNfSoundMain]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps
  CTy CNf CNfDet CNfSoundMain CLR CLRProps CLRReflect CValid CFundMain.

(** ** Completeness *)

Theorem complete_c G t u A k : haspred G -> tmeq G t u A k ->
  exists v, nfC G t A k v /\ nfC G u A k v.
Proof.
  intros Hp E. pose proof (tmeq_wf _ _ _ _ _ E) as Hw.
  destruct (proj2 (proj2 (proj2 (proj2 fundamentalC))) _ _ _ _ _ E) as [_ V].
  destruct (V G tvar tvar Hw Hp (VSubC_id _ Hw Hp)) as [P (X & _ & H)].
  rewrite !subst_id in X. rewrite !subst_id in H. exact (LRC_esc_eq _ _ _ _ X _ _ H).
Qed.

Theorem normalise_c G t A k : haspred G -> typ G t A k -> exists v, nfC G t A k v.
Proof.
  intros Hp Ht. destruct (complete_c _ _ _ _ _ Hp (eq_refl' _ _ _ _ Ht)) as [v [Hv _]]. exists v. exact Hv.
Qed.

Theorem complete_ty_c G A B k : haspred G -> tyeq G A B k -> exists v, nfT G A k v /\ nfT G B k v.
Proof.
  intros Hp E. pose proof (tyeq_wf _ _ _ _ E) as Hw.
  destruct (proj1 (proj2 (proj2 (proj2 fundamentalC))) _ _ _ _ E) as [_ V].
  destruct (V G tvar tvar Hw Hp (VSubC_id _ Hw Hp)) as (v & N1 & N2).
  rewrite subst_id in N1. rewrite subst_id in N2. exists v. split; [exact N1 | exact N2].
Qed.

Theorem shape_c G A k : haspred G -> isty G A k -> exists v, nfT G A k v.
Proof.
  intros Hp HA. destruct (complete_ty_c _ _ _ _ Hp (tyeq_refl _ _ _ HA)) as [v [Hv _]]. exists v. exact Hv.
Qed.

(** ** Equality is equality of normal forms *)

Theorem conv_iff_nf_c G t u A k v : haspred G -> nfC G t A k v -> typ G u A k ->
  (tmeq G t u A k <-> nfC G u A k v).
Proof.
  intros Hp Nt Hu. split.
  - intros H. destruct (complete_c _ _ _ _ _ Hp H) as [v' [Nt' Nu']].
    pose proof (proj1 nfC_det _ _ _ _ _ Nt _ _ Nt' (samecls_refl _)) as <-. exact Nu'.
  - intros Nu. exact (nfC_sound' _ _ _ _ _ _ Hp Nt Nu).
Qed.

Theorem tyeq_iff_nfT_c G A B k v : haspred G -> nfT G A k v -> isty G B k ->
  (tyeq G A B k <-> nfT G B k v).
Proof.
  intros Hp NA HB. split.
  - intros H. destruct (complete_ty_c _ _ _ _ Hp H) as [v' [NA' NB']].
    pose proof (proj2 (proj2 (proj2 nfC_det)) _ _ _ _ NA _ _ NA' (samecls_refl _)) as <-. exact NB'.
  - intros NB. exact (nfT_sound _ _ _ _ _ Hp NA NB).
Qed.
