(** * Families of paths indexed by propositions are constant.

    A function [c : ℙ → 𝕋₀] and a loop [p : Id(ℙ → 𝕋₀, c, c)] give, for
    each proposition [P], the transport [tr_P := J_{x y q. El(x P) → El(y P)}
    (z. λ(w : El(z P)). w, c, c, p)] along [happly p P]. When [c] is
    constant ([c := λ z. X]), every [tr_P] has type [El X → El X].

    SepTT derives [tr_P ≡ tr_Q] for any two propositions [P], [Q]: under
    [¶] the two motives are equal types (their codes agree under [¶ₑ], where
    [P ≡ Q] by [Ghost-Irr]), and so are the domains of the two branches;
    [Eq-Contracted] moves the equation out of the phase.

    So SepTT (with function extensionality) proves that every family of
    loops [h : ℙ → Id(𝕋₀, X, X)] has [tr_{h P} = tr_{h Q}]. MLTT with SProp,
    function extensionality and UIP for SProp does not: in the groupoid
    model with classical [SProp = {⊤, ⊥}], [h z := if z then refl else
    swap] at [X := Bool] is a counterexample (notes/conservative-model.md
    §26). *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl GhostLoops.

(** ** The type [ℙ → 𝕋₀] and the constant family *)

Definition FP : tm := tpi kPP kU PP U0.

(** [λ (z : ℙ). X] where [X] is variable [n] outside the binder. *)
Definition cst (n : nat) : tm := tlam kU PP (tvar (S n)).

Lemma ty_FP G : wf G -> typ G FP (tsort kU) (usort kU).
Proof.
  intros HG. unfold FP.
  change (typ G (tpi kPP kU PP U0) (tsort (kpi kPP kU)) (usort (kpi kPP kU))).
  apply ty_piform; [exact (ty_PP _ HG) |].
  apply ty_U0. apply wf_ext; [exact HG | exact (ty_PP _ HG)].
Qed.

Lemma ty_cst G n : typ G (tvar n) U0 kU -> typ G (cst n) FP kU.
Proof.
  intros HX. pose proof (typ_wf _ _ _ _ HX) as HG. unfold cst, FP.
  change (typ G (tlam kU PP (tvar (S n))) (tpi kPP kU PP U0) (kpi kPP kU)).
  apply ty_lam; [apply decode; exact (ty_PP _ HG) |].
  change (tvar (S n)) with (wk (tvar n)). change U0 with (wk U0).
  apply ty_wk; [exact HX | apply decode; exact (ty_PP _ HG)].
Qed.

(** [(λ z. X) a ≡ X]. *)
Lemma cst_beta G n a : typ G (tvar n) U0 kU -> typ G a PP kPP ->
  tmeq G (tapp kU (cst n) a) (tvar n) U0 kU.
Proof.
  intros HX Ha. pose proof (typ_wf _ _ _ _ HX) as HG. unfold cst.
  change (tmeq G (tapp kU (tlam kU PP (tvar (S n))) a) (inst1 (tvar (S n)) a) (inst1 U0 a) kU).
  apply pi_beta with (kA := kPP); [| exact Ha].
  change (tvar (S n)) with (wk (tvar n)). change U0 with (wk U0).
  apply ty_wk; [exact HX | apply decode; exact (ty_PP _ HG)].
Qed.

(** ** The context [X : 𝕋₀, P : ℙ, Q : ℙ, p : Id(ℙ → 𝕋₀, λz. X, λz. X)] *)

Definition Lc : tm := tid kU FP (cst 2) (cst 2).
Definition G1 : ctx := [evar Lc kU; evar PP kPP; evar PP kPP; evar U0 kU].

Lemma wf_G1 : wf G1.
Proof.
  assert (W1 : wf [evar U0 kU]) by exact wf_X.
  assert (W2 : wf [evar PP kPP; evar U0 kU]) by (apply wf_ext; [exact W1 | exact (ty_PP _ W1)]).
  assert (W3 : wf [evar PP kPP; evar PP kPP; evar U0 kU]) by (apply wf_ext; [exact W2 | exact (ty_PP _ W2)]).
  apply wf_ext; [exact W3 |]. unfold Lc.
  change (typ [evar PP kPP; evar PP kPP; evar U0 kU] (tid kU FP (cst 2) (cst 2))
            (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
  assert (HX : typ [evar PP kPP; evar PP kPP; evar U0 kU] (tvar 2) U0 kU) by (apply ty_var; [exact W3 | lk]).
  apply ty_idform; [exact (ty_FP _ W3) | exact (ty_cst _ _ HX) | exact (ty_cst _ _ HX)].
Qed.

(** ** The two motives and branches

    In [Jctx G1 FP kU]: [q = 0, y = 1, x = 2, p = 3, Q = 4, P = 5, X = 6]. *)

Definition BP : tm := tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 5)) (tapp kU (tvar 2) (tvar 6)).
Definition BQ : tm := tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 4)) (tapp kU (tvar 2) (tvar 5)).

(** In [z :: G1]: [z = 0, p = 1, Q = 2, P = 3, X = 4]. *)
Definition dP : tm := tlam (kT 0) (tapp kU (tvar 0) (tvar 3)) (tvar 0).
Definition dQ : tm := tlam (kT 0) (tapp kU (tvar 0) (tvar 2)) (tvar 0).

Definition trP : tm := tJ kU (kT 0) FP BP dP (cst 3) (cst 3) (tvar 0).
Definition trQ : tm := tJ kU (kT 0) FP BQ dQ (cst 3) (cst 3) (tvar 0).

(** [El(f a)] is a type of sort [𝕋₀] when [f : ℙ → 𝕋₀] and [a : ℙ]. *)
Lemma ty_Elapp G f a : typ G f FP kU -> typ G a PP kPP -> typ G (tapp kU f a) (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros Hf Ha. pose proof (typ_wf _ _ _ _ Hf) as HG.
  refine (ty_app G f a PP U0 kPP kU Hf Ha _).
  apply decode. apply ty_U0. apply wf_ext; [exact HG | exact (ty_PP _ HG)].
Qed.

Lemma Elapp_eq G f f' a a' : tmeq G f f' FP kU -> tmeq G a a' PP kPP ->
  tmeq G (tapp kU f a) (tapp kU f' a') (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros Hf Ha. pose proof (tmeq_wf _ _ _ _ _ Hf) as HG.
  refine (cong_app G f f' a a' PP U0 kPP kU Hf Ha _).
  apply decode. apply ty_U0. apply wf_ext; [exact HG | exact (ty_PP _ HG)].
Qed.

Section Motives.
  Variable G : ctx.
  Hypothesis HG : wf G.
  (** [G] is [G1] possibly behind [¶]: variables 0–3 are [p, Q, P, X]. *)
  Hypothesis HQ : typ G (tvar 1) PP kPP.
  Hypothesis HP : typ G (tvar 2) PP kPP.

  Let HJ : wf (Jctx G FP kU) := wf_Jctx G FP kU HG (ty_FP G HG).
  Let HZ : wf (evar FP kU :: G) := wf_ext G FP kU HG (ty_FP G HG).

  Lemma wkP D A k n : typ D (tvar n) PP kPP -> isty D A k -> typ (evar A k :: D) (tvar (S n)) PP kPP.
  Proof. intros H HA. change (tvar (S n)) with (wk (tvar n)). change PP with (wk PP). now apply ty_wk. Qed.

  Lemma ty_J_vars :
    typ (Jctx G FP kU) (tvar 5) PP kPP /\ typ (Jctx G FP kU) (tvar 4) PP kPP /\
    typ (Jctx G FP kU) (tvar 2) FP kU /\ typ (Jctx G FP kU) (tvar 1) FP kU.
  Proof.
    unfold Jctx.
    assert (H1 : wf (evar FP kU :: G)) by exact HZ.
    assert (H2 : wf (evar (wk FP) kU :: evar FP kU :: G)) by (apply wf_ext; [exact H1 | exact (ty_FP _ H1)]).
    assert (HI : isty (evar (wk FP) kU :: evar FP kU :: G) (tid kU (wk (wk FP)) (tvar 1) (tvar 0)) (kT (lvl kU))).
    { apply decode. apply ty_idform; [exact (ty_FP _ H2) | |]; apply ty_var; (exact H2 || lk). }
    repeat split.
    - apply wkP; [| exact HI]. apply wkP; [| apply decode; exact (ty_FP _ H1)].
      apply wkP; [exact HP | apply decode; exact (ty_FP _ HG)].
    - apply wkP; [| exact HI]. apply wkP; [| apply decode; exact (ty_FP _ H1)].
      apply wkP; [exact HQ | apply decode; exact (ty_FP _ HG)].
    - apply ty_var; [exact HJ | lkJ].
    - apply ty_var; [exact HJ | lkJ].
  Qed.

  Lemma ty_BP : typ (Jctx G FP kU) BP (tsort (kT 0)) (usort (kT 0)).
  Proof.
    destruct ty_J_vars as (H5 & H4 & Hx & Hy). unfold BP.
    change (typ (Jctx G FP kU) (tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 5)) (tapp kU (tvar 2) (tvar 6)))
              (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
    pose proof (ty_Elapp _ _ _ Hx H5) as HA.
    apply ty_piform; [exact HA |].
    apply ty_Elapp.
    - change (tvar 2) with (wk (tvar 1)). change FP with (wk FP). apply ty_wk; [exact Hy | now apply decode].
    - apply wkP; [exact H5 | now apply decode].
  Qed.

  Lemma ty_BQ : typ (Jctx G FP kU) BQ (tsort (kT 0)) (usort (kT 0)).
  Proof.
    destruct ty_J_vars as (H5 & H4 & Hx & Hy). unfold BQ.
    change (typ (Jctx G FP kU) (tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 4)) (tapp kU (tvar 2) (tvar 5)))
              (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
    pose proof (ty_Elapp _ _ _ Hx H4) as HA.
    apply ty_piform; [exact HA |].
    apply ty_Elapp.
    - change (tvar 2) with (wk (tvar 1)). change FP with (wk FP). apply ty_wk; [exact Hy | now apply decode].
    - apply wkP; [exact H4 | now apply decode].
  Qed.

  Lemma ty_branch n : typ G (tvar n) PP kPP ->
    typ (evar FP kU :: G) (tlam (kT 0) (tapp kU (tvar 0) (tvar (S n))) (tvar 0))
      (tpi (kT 0) (kT 0) (tapp kU (tvar 0) (tvar (S n))) (tapp kU (tvar 1) (tvar (S (S n))))) (kT 0).
  Proof.
    intros Hn.
    assert (Hz : typ (evar FP kU :: G) (tvar 0) FP kU) by (apply ty_var; [exact HZ | lk]).
    assert (Hn1 : typ (evar FP kU :: G) (tvar (S n)) PP kPP) by (apply wkP; [exact Hn | apply decode; exact (ty_FP _ HG)]).
    pose proof (ty_Elapp _ _ _ Hz Hn1) as HA.
    change (typ (evar FP kU :: G) (tlam (kT 0) (tapp kU (tvar 0) (tvar (S n))) (tvar 0))
      (tpi (kT 0) (kT 0) (tapp kU (tvar 0) (tvar (S n))) (wk (tapp kU (tvar 0) (tvar (S n))))) (kpi (kT 0) (kT 0))).
    apply ty_lam; [now apply decode |].
    apply ty_var; [apply wf_ext; [exact HZ | exact HA] | lk].
  Qed.

  Lemma ty_dP : typ (evar FP kU :: G) dP (reflinst kU BP) (kT 0).
  Proof. exact (ty_branch 2 HP). Qed.

  Lemma ty_dQ : typ (evar FP kU :: G) dQ (reflinst kU BQ) (kT 0).
  Proof. exact (ty_branch 1 HQ). Qed.

  Hypothesis HX : typ G (tvar 3) U0 kU.
  Hypothesis Hp : typ G (tvar 0) (tid kU FP (cst 3) (cst 3)) (kT (lvl kU)).

  Lemma ty_trP : typ G trP (inst3 BP (cst 3) (cst 3) (tvar 0)) (kT 0).
  Proof.
    unfold trP. apply ty_J; [apply decode; exact (ty_FP _ HG) | apply decode; exact ty_BP | exact ty_dP
                            | exact (ty_cst _ _ HX) | exact (ty_cst _ _ HX) | exact Hp].
  Qed.

  Lemma ty_trQ : typ G trQ (inst3 BQ (cst 3) (cst 3) (tvar 0)) (kT 0).
  Proof.
    unfold trQ. apply ty_J; [apply decode; exact (ty_FP _ HG) | apply decode; exact ty_BQ | exact ty_dQ
                            | exact (ty_cst _ _ HX) | exact (ty_cst _ _ HX) | exact Hp].
  Qed.

  (** Both instances are [El X → El X]. *)
  Definition LX : tm := tpi (kT 0) (kT 0) (tvar 3) (tvar 4).

  Lemma inst_eq n : typ G (tvar n) PP kPP ->
    tyeq G (tpi (kT 0) (kT 0) (tapp kU (cst 3) (tvar n)) (tapp kU (cst 4) (tvar (S n)))) LX (kT 0).
  Proof.
    intros Hn. apply tyeq_decode. unfold LX.
    change (tmeq G (tpi (kT 0) (kT 0) (tapp kU (cst 3) (tvar n)) (tapp kU (cst 4) (tvar (S n))))
              (tpi (kT 0) (kT 0) (tvar 3) (tvar 4)) (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
    pose proof (cst_beta _ _ _ HX Hn) as E1.
    pose proof (ty_Elapp _ _ _ (ty_cst _ _ HX) Hn) as HA.
    apply cong_pi; [exact E1 |].
    assert (HA' : isty G (tapp kU (cst 3) (tvar n)) (kT 0)) by now apply decode.
    apply cst_beta.
    - change (tvar 4) with (wk (tvar 3)). change U0 with (wk U0). now apply ty_wk.
    - now apply wkP.
  Qed.

  Lemma instP : tyeq G (inst3 BP (cst 3) (cst 3) (tvar 0)) LX (kT 0).
  Proof. exact (inst_eq 2 HP). Qed.

  Lemma instQ : tyeq G (inst3 BQ (cst 3) (cst 3) (tvar 0)) LX (kT 0).
  Proof. exact (inst_eq 1 HQ). Qed.
End Motives.

(** ** The main lemma *)

Lemma G1_vars G : wf G -> (forall n A k, lookup G1 n A k -> lookup G n A k) ->
  typ G (tvar 0) (tid kU FP (cst 3) (cst 3)) (kT (lvl kU)) /\ typ G (tvar 1) PP kPP /\
  typ G (tvar 2) PP kPP /\ typ G (tvar 3) U0 kU.
Proof.
  intros HG L. repeat split; apply ty_var; try exact HG; apply L; unfold G1, Lc; lk.
Qed.

(** [tr_P ≡ tr_Q : El X → El X]. *)
Theorem trP_eq_trQ : tmeq G1 trP trQ LX (kT 0).
Proof.
  destruct (G1_vars G1 wf_G1 (fun _ _ _ H => H)) as (Hp & HQ & HP & HX).
  assert (HC : wf (erestr Pc :: G1)) by (apply wf_restr; exact wf_G1).
  destruct (G1_vars (erestr Pc :: G1) HC (fun _ _ _ H => look_restr _ _ _ _ _ H)) as (Hpc & HQc & HPc & HXc).
  apply eq_conv with (A := inst3 BP (cst 3) (cst 3) (tvar 0)); [| exact (instP _ HP HX)].
  apply eq_contracted_adm.
  - exact (ty_trP _ wf_G1 HQ HP HX Hp).
  - apply ty_conv with (A := inst3 BQ (cst 3) (cst 3) (tvar 0)); [exact (ty_trQ _ wf_G1 HQ HP HX Hp) |].
    apply tyeq_trans with (B := LX); [exact (instQ _ HQ HX) |].
    apply tyeq_sym. exact (instP _ HP HX).
  - set (GC := erestr Pc :: G1).
    pose proof (wf_Jctx GC FP kU HC (ty_FP GC HC)) as HJ.
    assert (HZ : wf (evar FP kU :: GC)) by (apply wf_ext; [exact HC | exact (ty_FP _ HC)]).
    unfold trP, trQ. apply cong_J.
    + apply tyeq_refl. apply decode. exact (ty_FP _ HC).
    + (* the motives, compared as codes under [¶ₑ] *)
      apply tyeq_decode_erased; [unfold Jctx; repeat apply hp_var; constructor |].
      assert (HE : wf (erestr Pe :: Jctx GC FP kU)) by now apply wf_restr.
      destruct (ty_J_vars GC HC HQc HPc) as (H5 & H4 & Hx & Hy).
      assert (H5e : typ (erestr Pe :: Jctx GC FP kU) (tvar 5) PP kPP) by now apply ty_wkr.
      assert (H4e : typ (erestr Pe :: Jctx GC FP kU) (tvar 4) PP kPP) by now apply ty_wkr.
      assert (Hxe : typ (erestr Pe :: Jctx GC FP kU) (tvar 2) FP kU) by now apply ty_wkr.
      assert (Hye : typ (erestr Pe :: Jctx GC FP kU) (tvar 1) FP kU) by now apply ty_wkr.
      assert (HPe : isty (erestr Pe :: Jctx GC FP kU) PP kPP) by (apply decode; exact (ty_PP _ HE)).
      unfold BP, BQ.
      change (tmeq (erestr Pe :: Jctx GC FP kU)
                (tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 5)) (tapp kU (tvar 2) (tvar 6)))
                (tpi (kT 0) (kT 0) (tapp kU (tvar 2) (tvar 4)) (tapp kU (tvar 2) (tvar 5)))
                (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
      apply cong_pi.
      * apply Elapp_eq; [now apply eq_refl' |].
        apply ghost_irr; [constructor | exact HPe | exact H5e | exact H4e].
      * pose proof (ty_Elapp _ _ _ Hxe H5e) as HA.
        assert (HA' : isty (erestr Pe :: Jctx GC FP kU) (tapp kU (tvar 2) (tvar 5)) (kT 0)) by now apply decode.
        apply Elapp_eq.
        -- apply eq_refl'. change (tvar 2) with (wk (tvar 1)). change FP with (wk FP). now apply ty_wk.
        -- apply ghost_irr; [apply hp_var; constructor | | now apply wkP | now apply wkP].
           apply decode. apply ty_PP. now apply wf_ext.
    + (* the branches: their domains are compared as codes under [¶ₑ] *)
      assert (Hz : typ (evar FP kU :: GC) (tvar 0) FP kU) by (apply ty_var; [exact HZ | lk]).
      assert (H3 : typ (evar FP kU :: GC) (tvar 3) PP kPP) by (apply wkP; [exact HPc | apply decode; exact (ty_FP _ HC)]).
      pose proof (ty_Elapp _ _ _ Hz H3) as HA.
      change (tmeq (evar FP kU :: GC) (tlam (kT 0) (tapp kU (tvar 0) (tvar 3)) (tvar 0))
                (tlam (kT 0) (tapp kU (tvar 0) (tvar 2)) (tvar 0))
                (tpi (kT 0) (kT 0) (tapp kU (tvar 0) (tvar 3)) (wk (tapp kU (tvar 0) (tvar 3))))
                (kpi (kT 0) (kT 0))).
      apply cong_lam.
      * apply tyeq_decode_erased; [apply hp_var; constructor |].
        assert (HE : wf (erestr Pe :: evar FP kU :: GC)) by now apply wf_restr.
        apply Elapp_eq; [apply eq_refl'; now apply ty_wkr |].
        apply ghost_irr; [constructor | apply decode; exact (ty_PP _ HE) | now apply ty_wkr |].
        apply ty_wkr. apply wkP; [exact HQc | apply decode; exact (ty_FP _ HC)].
      * apply eq_refl'. apply ty_var; [apply wf_ext; [exact HZ | exact HA] | lk].
    + apply eq_refl'. exact (ty_cst _ _ HXc).
    + apply eq_refl'. exact (ty_cst _ _ HXc).
    + apply eq_refl'. exact Hpc.
Qed.
