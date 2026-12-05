(** * No-confusion of type formers fails outside the phase.

    With a variable [x : {𝕋₀ | ¶c ↪ Bool}], the code [outS_c Bool x] is
    neutral in phase 0, yet it is judgementally equal to [Bool] there,
    by Ext-Irr under [¶c] and Eq-Contracted. So a neutral type has a
    canonical inhabitant [inl ⋆]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NDecl.

Definition U0 : tm := tsort (kT 0).
Definition BoolC : tm := tsum (kT 0) tunitT tunitT.
Definition XT : tm := text Pc (kT 1) U0 BoolC.
Definition G0 : ctx := [evar XT kP].
Definition T : tm := toutS Pc BoolC (tvar 0).

Lemma BoolC_ty G : wf G -> typ G BoolC U0 (kT 1).
Proof.
  intros H. apply (ty_sumform G tunitT tunitT (kT 0)); [exact I| |]; apply ty_unitTform; exact H.
Qed.

Lemma G0_wf : wf G0.
Proof.
  constructor; [constructor|]. apply decode. unfold XT.
  apply (ty_extform [] Pc U0 BoolC (kT 1)).
  - apply (ty_typeform _ 0). apply wf_lock; constructor.
  - apply BoolC_ty. apply wf_restr; apply wf_lock; constructor.
Qed.

Lemma x_ty : typ G0 (tvar 0) XT kP.
Proof. apply ty_var; [exact G0_wf | apply (look_here XT kP [])]. Qed.

Lemma T_ty : typ G0 T U0 (kT 1).
Proof.
  apply (ty_outS G0 Pc U0 (tvar 0) BoolC (kT 1)).
  - exact x_ty.
  - apply BoolC_ty. constructor. exact G0_wf.
  - apply decode. apply (ty_typeform G0 0). exact G0_wf.
Qed.

(** [outS_c Bool x ≡ Bool] in phase 0. *)
Lemma T_eq_Bool : tmeq G0 T BoolC U0 (kT 1).
Proof.
  apply eq_contracted_adm.
  - exact T_ty.
  - apply BoolC_ty. exact G0_wf.
  - apply (ext_irr (erestr Pc :: G0) Pc U0 (tvar 0) BoolC (kT 1)).
    + constructor.
    + apply ty_wkr. exact x_ty.
    + apply BoolC_ty. constructor. constructor. exact G0_wf.
Qed.

(** [T] is neutral in phase 0 (though not at phase c, where [outS_c] reduces). *)
Lemma T_neutral : neutral ph0 T.
Proof. split; [cbn; auto | cbn; auto]. Qed.

(** ... and has a canonical inhabitant. *)
Lemma inl_T : typ G0 (tinl (kT 0) tstarT) T (kT 0).
Proof.
  eapply ty_conv.
  - apply (ty_inl G0 tunitT tunitT tstarT (kT 0)); [exact I| |].
    + apply decode. apply ty_unitTform. exact G0_wf.
    + apply ty_starT. exact G0_wf.
  - apply tyeq_decode. apply eq_sym. exact T_eq_Bool.
Qed.
