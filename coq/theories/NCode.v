(** * Types are codes, and type equalities are code equalities, under [¶e].

    Every type of IGTT is the decoding of a code. Under an erasure
    restriction this holds syntactically: both decoding rules give a code
    there, and the structural rules move along renamings. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Lemma wren_under_e G D r : wren D r G -> wren (erestr Pe :: D) r (erestr Pe :: G).
Proof. intros w. apply wren_restr. exact w. Qed.

(** [Γ, Pe, x : A] is a renaming of [Γ, x : A, Pe]. *)
Lemma wren_swap G A k : wf (evar A k :: erestr Pe :: G) ->
  wren (evar A k :: erestr Pe :: G) (fun n => n) (erestr Pe :: evar A k :: G).
Proof.
  intros Hw. repeat split; [exact Hw | |].
  - intros n B k' Hl. rewrite ren_id. apply lookup_restr_inv in Hl. inversion Hl; subst.
    + constructor.
    + constructor. constructor. assumption.
  - intros P HP. apply haspred_restr_cases in HP as [->|[HP|[-> _]]].
    + constructor. constructor.
    + constructor. constructor. eapply haspred_var_inv; exact HP.
    + constructor. apply hp_erase. constructor.
Qed.

Lemma wren_wk_e G B k : wf G -> isty G B k -> wren (erestr Pe :: evar B k :: G) S (erestr Pe :: G).
Proof.
  intros Hw HB. apply wren_restr_r; [|constructor].
  assert (H1 : wf (evar B k :: G)) by (constructor; assumption).
  exact (wren_comp (evar B k :: G) (erestr Pe :: evar B k :: G) G S (fun n => n) (wren_wkr _ Pe H1) (wren_wk1 _ _ _ H1)).
Qed.

Lemma wren_wkr_e G P : wf G -> wren (erestr Pe :: erestr P :: G) (fun n => n) (erestr Pe :: G).
Proof.
  intros Hw. apply wren_restr_r; [|constructor].
  assert (H1 : wf (erestr P :: G)) by (constructor; assumption).
  exact (wren_comp (erestr P :: G) (erestr Pe :: erestr P :: G) G (fun n => n) (fun n => n) (wren_wkr _ Pe H1) (wren_wkr _ P Hw)).
Qed.

Lemma wren_dis_e G P : wf G -> haspred G P -> wren (erestr Pe :: G) (fun n => n) (erestr Pe :: erestr P :: G).
Proof.
  intros Hw HP. apply wren_restr_r; [|constructor].
  apply wren_restr_r; [apply wren_wkr; exact Hw | constructor; exact HP].
Qed.

Lemma isty_code G A k : isty G A k -> typ (erestr Pe :: G) A (tsort k) (usort k).
Proof.
  induction 1.
  - apply ty_wkr; assumption.
  - assumption.
  - exact (ren_typ _ _ _ _ _ _ IHisty1 (wren_wk_e _ _ _ (isty_wf _ _ _ H) H0)).
  - pose proof (ren_typ _ _ _ _ _ _ IHisty (wren_wkr_e _ P (isty_wf _ _ _ H))) as R.
    rewrite !ren_id in R. exact R.
  - pose proof (wf_inv_restr _ _ (isty_wf _ _ _ H0)) as Hw.
    pose proof (ren_typ _ _ _ _ _ _ IHisty (wren_dis_e _ _ Hw H)) as R.
    rewrite !ren_id in R. exact R.
  - destruct (wf_inv_var _ _ _ (isty_wf _ _ _ H)) as [Hw HA].
    assert (Hw' : wf (evar A k :: erestr Pe :: G)) by (apply wf_var; [apply wf_restr; exact Hw | apply isty_wkr; exact HA]).
    pose proof (ren_typ _ _ _ _ _ _ IHisty (wren_swap _ _ _ Hw')) as R. rewrite !ren_id in R.
    exact (ty_subst _ _ _ _ _ _ _ R (ty_wkr _ Pe _ _ _ H0)).
Qed.

Lemma tyeq_code G A B k : tyeq G A B k -> tmeq (erestr Pe :: G) A B (tsort k) (usort k).
Proof.
  induction 1.
  - apply eq_wkr; assumption.
  - assumption.
  - apply eq_refl'. apply isty_code. assumption.
  - apply eq_sym. assumption.
  - eapply eq_trans; eassumption.
  - pose proof (ren_tmeq _ _ _ _ _ _ _ IHtyeq (wren_wkr_e _ P (tyeq_wf _ _ _ _ H))) as R.
    rewrite !ren_id in R. exact R.
  - pose proof (wf_inv_restr _ _ (tyeq_wf _ _ _ _ H0)) as Hw.
    pose proof (ren_tmeq _ _ _ _ _ _ _ IHtyeq (wren_dis_e _ _ Hw H)) as R.
    rewrite !ren_id in R. exact R.
  - exact (ren_tmeq _ _ _ _ _ _ _ IHtyeq (wren_wk_e _ _ _ (tyeq_wf _ _ _ _ H) H0)).
  - destruct (wf_inv_var _ _ _ (tyeq_wf _ _ _ _ H)) as [Hw HA].
    assert (Hw' : wf (evar A k :: erestr Pe :: G)) by (apply wf_var; [apply wf_restr; exact Hw | apply isty_wkr; exact HA]).
    pose proof (ren_tmeq _ _ _ _ _ _ _ IHtyeq (wren_swap _ _ _ Hw')) as R. rewrite !ren_id in R.
    exact (eq_subst _ _ _ _ _ _ _ _ R (ty_wkr _ Pe _ _ _ H0)).
Qed.

Lemma isty_code_e G A k : haspred G Pe -> isty G A k -> typ G A (tsort k) (usort k).
Proof. intros Hp H. exact (ty_discharge _ _ _ _ _ Hp (isty_code _ _ _ H)). Qed.

Lemma tyeq_code_e G A B k : haspred G Pe -> tyeq G A B k -> tmeq G A B (tsort k) (usort k).
Proof. intros Hp H. exact (eq_discharge _ _ _ _ _ _ Hp (tyeq_code _ _ _ _ H)). Qed.
