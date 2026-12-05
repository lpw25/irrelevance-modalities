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
  intros Hw.
  assert (HL : forall n B k', lookup (erestr Pe :: evar A k :: G) n B k' ->
             lookup (evar A k :: erestr Pe :: G) n (ren (fun n => n) B) k').
  { intros n B k' Hl. rewrite ren_id. apply lookup_restr_inv in Hl. inversion Hl; subst.
    + constructor.
    + constructor. constructor. assumption. }
  repeat split; [exact Hw | exact HL | |].
  2:{ intros n B k' Hc. apply cl_phase; [apply HL, clookup_lookup; exact Hc |].
      constructor. apply hp_erase. constructor. }
  intros P HP. apply haspred_restr_cases in HP as [->|[HP|[-> _]]].
    + constructor. constructor.
    + constructor. constructor. eapply haspred_var_inv; exact HP.
    + constructor. apply hp_erase. constructor.
Qed.

(** [Γ, Pe, u :: A] is a renaming of [Γ, u :: A, Pe]. *)
Lemma wren_cswap G A k : wf (ecrisp A k :: erestr Pe :: G) ->
  wren (ecrisp A k :: erestr Pe :: G) (fun n => n) (erestr Pe :: ecrisp A k :: G).
Proof.
  intros Hw.
  assert (HL : forall n B k', lookup (erestr Pe :: ecrisp A k :: G) n B k' ->
             lookup (ecrisp A k :: erestr Pe :: G) n (ren (fun n => n) B) k').
  { intros n B k' Hl. rewrite ren_id. apply lookup_restr_inv in Hl. inversion Hl; subst.
    + constructor.
    + constructor. constructor. assumption. }
  repeat split; [exact Hw | exact HL | |].
  2:{ intros n B k' Hc. apply cl_phase; [apply HL, clookup_lookup; exact Hc |].
      apply hp_crisp. apply hp_erase. apply hp_here. }
  intros P HP. apply haspred_restr_cases in HP as [->|[HP|[-> _]]].
  + apply hp_crisp. apply hp_here.
  + apply hp_crisp. apply hp_restr. eapply haspred_crisp_inv; exact HP.
  + apply hp_crisp. apply hp_erase. apply hp_here.
Qed.

(** The crisp-substitution cases of [isty_code]/[tyeq_code]: move [Pe]
    under the crisp variable, and the substituted term under [♭, Pe]. *)
Lemma code_cctx G A k : wf (ecrisp A k :: G) ->
  wren (ecrisp A k :: erestr Pe :: G) (fun n => n) (erestr Pe :: ecrisp A k :: G) /\
  wren (elock Mflat :: erestr Pe :: G) (fun n => n) (elock Mflat :: G).
Proof.
  intros Hw. destruct (wf_inv_crisp _ _ _ Hw) as [HG HA].
  assert (Hl : wren (elock Mflat :: erestr Pe :: G) (fun n => n) (elock Mflat :: G))
    by (apply wren_lock; apply wren_wkr; exact HG).
  split; [|exact Hl]. apply wren_cswap. apply wf_crisp; [apply wf_restr; exact HG|].
  exact (isty_wren_id _ _ _ _ HA Hl).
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
  - destruct (code_cctx _ _ _ (isty_wf _ _ _ H)) as [Hs Hl].
    pose proof (ren_typ _ _ _ _ _ _ IHisty Hs) as R. rewrite !ren_id in R.
    exact (ty_csubst _ _ _ _ _ _ _ R (typ_wren_id _ _ _ _ _ H0 Hl)).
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
  - destruct (code_cctx _ _ _ (tyeq_wf _ _ _ _ H)) as [Hs Hl].
    pose proof (ren_tmeq _ _ _ _ _ _ _ IHtyeq Hs) as R. rewrite !ren_id in R.
    exact (eq_csubst _ _ _ _ _ _ _ _ R (typ_wren_id _ _ _ _ _ H0 Hl)).
Qed.

Lemma isty_code_e G A k : haspred G Pe -> isty G A k -> typ G A (tsort k) (usort k).
Proof. intros Hp H. exact (ty_discharge _ _ _ _ _ Hp (isty_code _ _ _ H)). Qed.

Lemma tyeq_code_e G A B k : haspred G Pe -> tyeq G A B k -> tmeq G A B (tsort k) (usort k).
Proof. intros Hp H. exact (eq_discharge _ _ _ _ _ _ Hp (tyeq_code _ _ _ _ H)). Qed.

(** ** Substituting equal terms into a type *)

Lemma code_isty_sort D k : wf D -> isty D (tsort k) (usort k).
Proof. intros Hw. destruct k; apply decode; [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact Hw. Qed.

Lemma inst_cong_code D X k Ch kC e e' : haspred D Pe -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k ->
  tmeq D (inst1 Ch e) (inst1 Ch e') (tsort kC) (usort kC).
Proof.
  intros Hp HiX HiC Hee He He'.
  pose proof (isty_wf _ _ _ HiC) as Hw1.
  pose proof (isty_code_e _ _ _ (hp_var _ _ _ _ Hp) HiC) as TC.
  pose proof (ty_lam _ _ _ _ _ _ HiX TC) as Tlam.
  pose proof (code_isty_sort _ kC Hw1) as HS.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Tlam) Hee HS) as E1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ TC He') as B2.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ E1 B2)).
Qed.

(** Under [¶c] (types are compared at [¶e]). *)
Lemma inst_cong_c G X k Ch kC e e' : haspred G Pc -> isty G X k -> isty (evar X k :: G) Ch kC ->
  tmeq G e e' X k -> typ G e X k -> typ G e' X k -> tyeq G (inst1 Ch e) (inst1 Ch e') kC.
Proof.
  intros Hp HiX HiC Hee He He'. apply tyeq_decode_erased; [exact Hp|].
  pose proof (isty_wkr _ Pe _ _ HiX) as HiX'.
  assert (Hw : wf (evar X k :: erestr Pe :: G)) by (constructor; [constructor; exact (isty_wf _ _ _ HiX) | exact HiX']).
  pose proof (isty_wren_id _ _ _ _ (isty_wkr _ Pe _ _ HiC) (wren_swap _ _ _ Hw)) as HiC'.
  exact (inst_cong_code _ _ _ _ _ _ _ (hp_here _ _) HiX' HiC' (eq_wkr _ Pe _ _ _ _ Hee) (ty_wkr _ Pe _ _ _ He)
           (ty_wkr _ Pe _ _ _ He')).
Qed.

(** ** Irrelevant [♭]-eliminations are derivable

    These are the equations behind the reductions [r_fletirr]: a ghost
    scrutinee at [¶e] may be replaced by the dummy, and a proof by [⋆]
    under [¶c] (every proposition is [𝟏] as a type there). *)

Lemma prop_star_c G A : haspred G Pc -> isty G A kP -> typ G tstar A kP.
Proof.
  intros Hp HA. pose proof (isty_wf _ _ _ HA) as Hw.
  eapply ty_conv; [exact (ty_star _ Hw)|]. apply tyeq_decode_erased; [exact Hp|].
  assert (Hw' : wf (erestr Pe :: G)) by (constructor; exact Hw).
  apply ghost_irr; [apply hp_here | exact (code_isty_sort _ kP Hw') | apply ty_unitform; exact Hw' | exact (isty_code _ _ _ HA)].
Qed.

Definition fletirr_ok (G : ctx) (k : kind) (d A : tm) : Prop :=
  (exists i, k = kG i /\ d = tdummy A /\ haspred G Pe) \/ (k = kP /\ d = tstar /\ haspred G Pc).

Lemma fletirr_ok_typ G k d A : fletirr_ok G k d A -> isty G A k -> typ G d A k.
Proof.
  intros [(i & -> & -> & Hp) | (-> & -> & Hp)] HA.
  - exact (ty_dummy _ _ _ Hp HA).
  - exact (prop_star_c _ _ Hp HA).
Qed.

Lemma fletirr_ok_lock G k d A : fletirr_ok G k d A -> fletirr_ok (elock Mflat :: G) k d A.
Proof. intros [(i & E1 & E2 & Hp) | (E1 & E2 & Hp)]; [left; exists i | right]; repeat split; try assumption; apply hp_lock; assumption. Qed.

Lemma fletirr_ok_irr G k d A X a b : fletirr_ok G k d A -> isty G X k -> typ G a X k -> typ G b X k -> tmeq G a b X k.
Proof.
  intros [(i & -> & -> & Hp) | (-> & -> & Hp)] HA Ha Hb.
  - exact (ghost_irr _ _ _ _ _ Hp HA Ha Hb).
  - exact (prop_irr _ _ _ _ Hp HA Ha Hb).
Qed.

Lemma fletirr_ok_Pc G k d A : fletirr_ok G k d A -> haspred G Pc.
Proof. intros [(i & _ & _ & Hp) | (_ & _ & Hp)]; [apply hp_erase|]; exact Hp. Qed.

Lemma flet_irr_eq G A C M N k kC d : fletirr_ok G k d A ->
  isty G (tflat k A) k -> isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
  typ G M (tflat k A) k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  tmeq G (tflet kC k A C M N) (inst1 N d) (inst1 C M) kC.
Proof.
  intros Hok HiF HiA HiC HM HN.
  pose proof (fletirr_ok_typ _ _ _ _ (fletirr_ok_lock _ _ _ _ Hok) HiA) as Hd.
  pose proof (ty_fint _ _ _ _ HiA Hd) as Hfd.
  pose proof (fletirr_ok_irr _ _ _ _ _ _ _ Hok HiF HM Hfd) as EM.
  pose proof (cong_flet _ _ _ _ _ _ _ _ _ _ _ HiA (tyeq_refl _ _ _ HiA) (tyeq_refl _ _ _ HiC) EM (eq_refl' _ _ _ _ HN)) as E1.
  pose proof (flat_beta _ _ _ _ _ _ _ HiA HiC Hd HN) as E2.
  pose proof (inst_cong_c _ _ _ _ _ _ _ (fletirr_ok_Pc _ _ _ _ Hok) HiF HiC (eq_sym _ _ _ _ _ EM) Hfd HM) as T.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E2 T)).
Qed.
