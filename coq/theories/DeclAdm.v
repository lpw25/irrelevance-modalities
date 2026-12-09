(** * Admissible declarative rules used by the derived rules.

    Generic facts about the declarative judgements, proved from the rules
    and the renaming theorem only:
    - formation of the universes and of [●A] from a type;
    - the type-level congruence of [○], from the code-level one;
    - adding a restriction [¶] below a binder, a lock or the constancy
      context [Γ, i : A, j : A, 🔒♯, ¶] of a premise. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl ShapeTransparency.

(** ** Formation *)

Lemma isty_univ G k : wf G -> isty G (tsort k) (usort k).
Proof. intros Hw. apply decode, ty_sort_sort, Hw. Qed.

Lemma isty_closed G A k : isty G A k -> isty G (tclosed k A) kP.
Proof. intros HA. apply decode, ty_closedform, isty_code, HA. Qed.

(** ** The type-level congruence of [○]

    The code [○A] depends only on the type [A] under [¶] ([cong_open]). *)

Lemma tyeq_open G A A' k : isty (erestr :: G) A k -> isty (erestr :: G) A' k ->
  tyeq (erestr :: G) A A' k -> tyeq G (topen k A) (topen k A') k.
Proof. intros HA HA' E. apply tyeq_decode, cong_open; [apply isty_code, HA | apply isty_code, HA' | exact E]. Qed.

(** ** A restriction below a binder

    A judgement in [Γ, Θ] holds in [Γ, ¶, Θ] for a telescope [Θ] of one
    variable, of a lock, or of the constancy context of a premise. *)

Lemma wren_restr_below G A kA : isty G A kA ->
  wren (evar A kA :: erestr :: G) (upr (fun n => n)) (evar A kA :: G).
Proof.
  intros HA. pose proof (wren_wkr _ (isty_wf _ _ _ HA)) as W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA0.
  pose proof (wren_up_isty _ _ _ _ _ HA0 W0) as W1. rewrite ren_id in W1. exact W1.
Qed.

Lemma isty_restr_below G X kX B k : isty (evar X kX :: G) B k -> isty (evar X kX :: erestr :: G) B k.
Proof.
  intros H. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ H)) as [_ HX].
  pose proof (ren_isty _ _ _ _ _ H (wren_restr_below _ _ _ HX)) as R. rewrite ren_upr_id0 in R. exact R.
Qed.

Lemma typ_restr_below G X kX t B k : typ (evar X kX :: G) t B k -> typ (evar X kX :: erestr :: G) t B k.
Proof.
  intros H. destruct (wf_inv_var _ _ _ (typ_wf _ _ _ _ H)) as [_ HX].
  pose proof (ren_typ _ _ _ _ _ _ H (wren_restr_below _ _ _ HX)) as R. rewrite !ren_upr_id0 in R. exact R.
Qed.

Lemma isty_restr_below_lock G m A k : isty (elock m :: G) A k -> isty (elock m :: erestr :: G) A k.
Proof.
  intros H. pose proof (wren_lock m _ _ _ (wren_wkr _ (wf_inv_lock _ _ (isty_wf _ _ _ H)))) as W.
  pose proof (ren_isty _ _ _ _ _ H W) as R. rewrite ren_id in R. exact R.
Qed.

(** The constancy premise of [∀], [∃], [coe] and [λᵖ]. *)
Lemma cst_restr_below G A B kA k : isty G A kA ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr :: G) (wk B) (ren (upr S) B) k.
Proof.
  intros HA Hc. pose proof (cst_ren_st _ _ _ _ _ _ _ (wren_wkr _ (isty_wf _ _ _ HA)) HA Hc) as R.
  rewrite ren_upr_id0, ren_id in R. exact R.
Qed.

(** The irrelevance premise of [Λ] and [letbox]. *)
Lemma irr_restr_below G A B b kA k : isty G A kA ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr :: G) (wk b) (ren (upr S) b) (wk B) k.
Proof.
  intros HA H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_cst _ _ _ _ _ (wren_wkr _ (isty_wf _ _ _ HA)) HA)) as R.
  rewrite !ren_upr2_id0, ren_id in R. exact R.
Qed.
