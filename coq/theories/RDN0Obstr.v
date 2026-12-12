(** * Phase-0 normalisation: obstructions to the planned proof.

    The plan ([notes/phase0-normalisation.md] §3–§6) analyses types by
    phase-0 weak-head reduction ([ph0]) and relies on no-confusion: a
    type in [ph0]-weak-head normal form is reducible by exactly one
    clause, determined by its head, and two equal types use the same
    clause (lemma 3, "irrelevance and conversion").

    This fails at phase 0. The eliminators whose result is constant
    under [¶] ([coe], [unpack], [letbox]) do not compute at phase 0, yet
    by Eq-Structural and Eq-Contracted♯ a term built with them is
    judgementally equal to its [¶]-reduct whenever both are typed at the
    same type. So a [ph0]-neutral type can equal a canonical one:

    - [T2 := coe_{x.𝕋₀}(refl ⋆, 𝟏)] is a closed code, [ph0]-neutral, and
      [⊢ T2 ≡ 𝟏] ([T2_eq]). Its element [⋆] is not a phase-0 normal form
      ([star_not_nf0]), although [⋆] is the only canonical element of
      [𝟏]; its normal form must hide the conversion in a trivial
      [coe] ([star_nf0_coe]).
    - In [Γ := (R : 𝕋₀, s : ∃(i:𝟏).𝟏)] the code
      [T := unpack s as (i, x) in (𝟏 → R)] is [ph0]-neutral and
      [Γ ⊢ T ≡ (𝟏 → R)] ([T_eq]). In [Γ, f : T] the application [f ⋆] is
      well typed and [ph0]-neutral, with a variable head and a normal
      argument, but it is not a normal form: neither [nfne0] nor [nf0]
      ([fstar_not_nfne0], [fstar_not_nf0]), because [ne0_app] asks the
      head's type to reduce to a [Π].

    Hence a reducibility relation that analyses types by [ph0]-reduction
    has two incompatible clauses for [T] (neutral, and [Π] through
    [T ≡ 𝟏 → R]), its irrelevance lemma is false, and the normal forms it
    produces for elements of [T] are not [nf0]. See the report for the
    changes proposed to [nf0] and to the plan. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl Presup RDNf.

(** ** Typing helpers *)

Definition U0 : tm := tsort (kT 0).

Ltac wfc :=
  repeat first
    [ apply wf_nil
    | apply wf_restr
    | apply wf_lock
    | apply wf_var; [| apply decode]
    | apply wf_crisp; [| apply decode] ].

Ltac tyc :=
  cbn [wk ren upr inst1 subst scons ups];
  first
    [ apply ty_unitTform; wfc; tyc
    | apply ty_starT; wfc; tyc
    | apply ty_typeform; wfc; tyc
    | apply ty_var; [wfc; tyc | lk]
    | apply ty_piform; tyc
    | idtac ].

Lemma ty_unitT G : wf G -> typ G tunitT U0 (kT 1).
Proof. intros; apply ty_unitTform; assumption. Qed.

Lemma isty_unitT G : wf G -> isty G tunitT (kT 0).
Proof. intros; apply decode, ty_unitTform; assumption. Qed.

Lemma isty_U0 G : wf G -> isty G U0 (kT 1).
Proof. intros; apply decode, ty_typeform; assumption. Qed.

(** ** A closed [coe]-type equal to [𝟏] *)

Definition reflstar : tm := trefl (kT 0) tstarT.

(** [coe] in the constant family [x. 𝕋₀] along [refl ⋆ : Id(𝟏, ⋆, ⋆)]. *)
Definition T2 : tm := tcoe (kT 0) (kT 1) tunitT U0 tstarT tstarT reflstar tunitT.

Lemma ty_reflstar G : wf G -> typ G reflstar (tid (kT 0) tunitT tstarT tstarT) (kT 0).
Proof.
  intros Hw. exact (ty_refl _ _ _ _ (isty_unitT _ Hw) (ty_starT _ Hw)).
Qed.

Lemma cst_U0 G : wf G -> tyeq (erestr :: elock Msharp :: evar (wk tunitT) (kT 0) :: evar tunitT (kT 0) :: G)
  (wk U0) (ren (upr S) U0) (kT 1).
Proof.
  intros Hw. cbn. apply tyeq_refl. apply isty_U0.
  apply wf_restr, wf_lock, wf_var; [apply wf_var; [exact Hw | apply isty_unitT, Hw] | apply isty_unitT].
  apply wf_var; [exact Hw | apply isty_unitT, Hw].
Qed.

Lemma ty_T2 G : wf G -> typ G T2 U0 (kT 1).
Proof.
  intros Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  exact (ty_coe _ _ _ _ _ _ _ _ _ (isty_unitT _ Hw) (isty_U0 _ Hw1) (cst_U0 _ Hw)
           (ty_starT _ Hw) (ty_starT _ Hw) (ty_reflstar _ Hw) (ty_unitT _ Hw)).
Qed.

Lemma T2_neutral : neutral ph0 T2.
Proof. split; [reflexivity | intros H; exact H]. Qed.

(** [Γ ⊢ T2 ≡ 𝟏] in every context, by [coe-Irr] at [Γ/♯, ¶], then
    Eq-Contracted♯ and Eq-Structural. *)
Lemma T2_eq_tm G : wf G -> tmeq G T2 tunitT U0 (kT 1).
Proof.
  intros Hw. apply locked_adm; [exact (ty_T2 _ Hw) | exact (ty_unitT _ Hw) |].
  pose proof (wf_restr _ (wf_lock _ Msharp Hw)) as Hw'.
  exact (coe_irr _ _ _ _ _ _ _ _ _ (isty_unitT _ Hw') (isty_U0 _ (wf_var _ _ _ Hw' (isty_unitT _ Hw')))
           (cst_U0 _ Hw') (ty_starT _ Hw') (ty_starT _ Hw') (ty_reflstar _ Hw') (ty_unitT _ Hw')).
Qed.

Theorem T2_eq G : wf G -> tyeq G T2 tunitT (kT 0).
Proof. intros Hw. apply tyeq_decode, T2_eq_tm, Hw. Qed.

(** [⋆ : T2], but [⋆] is not a phase-0 normal form at [T2]. *)
Lemma star_T2 G : wf G -> typ G tstarT T2 (kT 0).
Proof. intros Hw. exact (ty_conv _ _ _ _ _ (ty_starT _ Hw) (tyeq_sym _ _ _ _ (T2_eq _ Hw))). Qed.

Lemma nfne0_not_star G T k : ~ nfne0 G tstarT T k.
Proof. intros H; inversion H. Qed.

Theorem star_not_nf0 G k : ~ nf0 G tstarT T2 k.
Proof.
  intros H. inversion H; subst.
  - eapply nfne0_not_star; eassumption.
  - match goal with R : redTy0 _ _ _ _ |- _ => let R0 := fresh in destruct R as (R0 & _);
      inversion R0; subst; match goal with R' : red _ T2 _ |- _ => inversion R'; discriminate end end.
Qed.

(** Its normal form hides the conversion [T2 ≡ 𝟏] in a trivial [coe]. *)
Definition star_cast : tm := tcoe (kT 0) (kT 0) tunitT tunitT tstarT tstarT reflstar tstarT.

Lemma redTy0_refl G A k : isty G A k -> redTy0 G A A k.
Proof. intros H. split; [constructor | split; [exact H | apply tyeq_refl, H]]. Qed.

Lemma isU0 G : wf G -> isU G U0 (kT 1) (kT 0).
Proof. intros Hw. apply redTy0_refl, isty_U0, Hw. Qed.

Lemma nf0_unitT_code G : wf G -> nf0 G tunitT U0 (kT 1).
Proof. intros Hw. eapply nf0_cunitT; [exact (isU0 _ Hw) | cbn; lia | exact (ty_unitT _ Hw)]. Qed.

Lemma nf0_starT' G : wf G -> nf0 G tstarT tunitT (kT 0).
Proof. intros Hw. apply nf0_starT; [apply redTy0_refl, isty_unitT, Hw | apply ty_starT, Hw]. Qed.

Lemma cst_unitT G : wf G -> tyeq (erestr :: elock Msharp :: evar (wk tunitT) (kT 0) :: evar tunitT (kT 0) :: G)
  (wk tunitT) (ren (upr S) tunitT) (kT 0).
Proof.
  intros Hw. cbn. apply tyeq_refl. apply isty_unitT.
  apply wf_restr, wf_lock, wf_var; [apply wf_var; [exact Hw | apply isty_unitT, Hw] | apply isty_unitT].
  apply wf_var; [exact Hw | apply isty_unitT, Hw].
Qed.

Lemma ty_star_cast G : wf G -> typ G star_cast tunitT (kT 0).
Proof.
  intros Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  exact (ty_coe _ _ _ _ _ _ _ _ _ (isty_unitT _ Hw) (isty_unitT _ Hw1) (cst_unitT _ Hw)
           (ty_starT _ Hw) (ty_starT _ Hw) (ty_reflstar _ Hw) (ty_starT _ Hw)).
Qed.

Theorem star_nf0_coe G : wf G -> nf0 G star_cast T2 (kT 0) /\ tmeq G tstarT star_cast T2 (kT 0).
Proof.
  intros Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  pose proof (ty_conv _ _ _ _ _ (ty_star_cast _ Hw) (tyeq_sym _ _ _ _ (T2_eq _ Hw))) as Tc.
  split.
  - apply nf0_coe; [exact (nf0_unitT_code _ Hw) | exact (nf0_unitT_code _ Hw1) | exact (nf0_starT' _ Hw)
                   | exact (nf0_starT' _ Hw) | | exact (nf0_starT' _ Hw) | exact Tc].
    apply nf0_refl with (A0 := tunitT) (a := tstarT) (b := tstarT).
    + apply redTy0_refl. apply typ_isty with (t := reflstar). exact (ty_reflstar _ Hw).
    + exact (nf0_starT' _ Hw).
    + exists (kT 0). apply tyeq_refl. apply typ_isty with (t := reflstar). exact (ty_reflstar _ Hw).
    + exact (ty_reflstar _ Hw).
  - eapply eq_conv; [| apply tyeq_sym, T2_eq, Hw].
    apply eq_sym. apply unitT_eta. exact (ty_star_cast _ Hw).
Qed.

(** ** An [unpack]-type equal to a [Π]-type *)

Definition Ex : tm := texists (kT 0) (kT 0) tunitT tunitT.

Lemma ty_Ex G : wf G -> typ G Ex U0 (kT 1).
Proof.
  intros Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  exact (ty_existsform _ _ _ _ _ (ty_unitT _ Hw) (ty_unitT _ Hw1) (cst_unitT _ Hw)).
Qed.

Ltac wf0 :=
  repeat first
    [ apply wf_nil
    | apply wf_restr
    | apply wf_lock
    | apply wf_var; [| apply decode; cbn [wk ren upr];
                       first [ apply ty_unitTform | apply ty_typeform | apply ty_Ex ] ] ].

Ltac var0 := apply ty_var; [wf0 | lk].

(** [Γ₀ := (R : 𝕋₀, s : ∃(i:𝟏).𝟏)]; [s] is variable 0, [R] variable 1. *)
Definition G0 : ctx := [evar Ex (kT 0); evar U0 (kT 1)].

Lemma wf_G0 : wf G0.
Proof. unfold G0. wf0. Qed.

Lemma nohp_G0 : ~ haspred G0.
Proof. intros H. inversion H; subst. match goal with H : haspred _ |- _ => inversion H; subst end.
  match goal with H : haspred [] |- _ => inversion H end. Qed.

(** The body [𝟏 → R], in the context [x : 𝟏, i : 𝟏] of [unpack]. *)
Definition cT : tm := tpi (kT 0) (kT 0) tunitT (tvar 4).
Definition T : tm := tunpack (kT 0) (kT 0) (kT 1) tunitT tunitT U0 cT (tvar 0).
Definition W : tm := tpi (kT 0) (kT 0) tunitT (tvar 2).

Lemma T_neutral : neutral ph0 T.
Proof. split; [cbn; repeat split; reflexivity | intros H; exact H]. Qed.

(** The typing facts, in [Γ₀] and in [Γ₀, ¶]. *)
Section Facts.
  Variable G : ctx.
  Hypothesis HG : G = G0 \/ G = erestr :: G0.

  Lemma wfG : wf G.
  Proof. destruct HG as [-> | ->]; [exact wf_G0 | apply wf_restr, wf_G0]. Qed.

  Ltac wfg := first [ exact wfG | wf0; exact wfG ].

  Lemma tyW : typ G W U0 (kT 1).
  Proof.
    pose proof wfG as Hw.
    apply (ty_piform G tunitT (tvar 2) (kT 0) (kT 0)); [apply ty_unitTform; exact Hw|].
    apply ty_var; [wf0; exact Hw|]. destruct HG as [-> | ->]; unfold G0; lk.
  Qed.

  Lemma ty_cT : typ (evar tunitT (kT 0) :: evar tunitT (kT 0) :: G) cT U0 (kT 1).
  Proof.
    pose proof wfG as Hw.
    apply (ty_piform _ tunitT (tvar 4) (kT 0) (kT 0)); [apply ty_unitTform; wf0; exact Hw|].
    apply ty_var; [wf0; exact Hw|]. destruct HG as [-> | ->]; unfold G0; lk.
  Qed.

  Lemma cst_cT : tmeq (erestr :: elock Msharp :: evar (wk tunitT) (kT 0) :: evar (wk tunitT) (kT 0)
      :: evar tunitT (kT 0) :: G) (ren (upr S) cT) (ren (upr (upr S)) cT)
      (ren (upr S) (subst (packI (kT 0) (kT 0)) U0)) (kT 1).
  Proof.
    pose proof wfG as Hw. cbn. apply eq_refl'.
    apply (ty_piform _ tunitT (tvar 5) (kT 0) (kT 0)); [apply ty_unitTform; wf0; exact Hw|].
    apply ty_var; [wf0; exact Hw|]. destruct HG as [-> | ->]; unfold G0; lk.
  Qed.

  Lemma ty_s : typ G (tvar 0) Ex (kT 0).
  Proof. apply ty_var; [exact wfG|]. destruct HG as [-> | ->]; unfold G0; lk. Qed.

  Lemma tyT : typ G T U0 (kT 1).
  Proof.
    pose proof wfG as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
    exact (ty_unpack G tunitT tunitT U0 cT (tvar 0) (kT 0) (kT 0) (kT 1) (isty_unitT _ Hw) (isty_unitT _ Hw1)
             (cst_unitT _ Hw) (isty_U0 _ (wf_var _ _ _ Hw (decode _ _ _ (ty_Ex _ Hw)))) ty_cT cst_cT ty_s).
  Qed.
End Facts.

Lemma T_eq_pc : tmeq (erestr :: G0) T W U0 (kT 1).
Proof.
  set (G := erestr :: G0). assert (HG : G = G0 \/ G = erestr :: G0) by (right; reflexivity).
  pose proof (wfG _ HG) as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  assert (Hp : haspred G) by apply hp_here.
  (* [s : 𝟏] under [¶], and [s ≡ pack ⋆ s] *)
  pose proof (tyeq_st_exists G tunitT tunitT tstarT (kT 0) (kT 0) Hp (ty_unitT _ Hw) (ty_unitT _ Hw1)
                (cst_unitT _ Hw) (ty_starT _ Hw)) as EEx.
  pose proof (ty_conv _ _ _ _ _ (ty_s _ HG) EEx) as Ts1.
  pose proof (st_pack_adm G tunitT tunitT tstarT (tvar 0) (kT 0) (kT 0) Hp (isty_unitT _ Hw) (isty_unitT _ Hw1)
                (cst_unitT _ Hw) (ty_starT _ Hw) Ts1 (ty_s _ HG)) as Epack.
  pose proof (isty_U0 _ (wf_var _ _ _ Hw (decode _ _ _ (ty_Ex _ Hw)))) as HC.
  pose proof (ty_cT _ HG) as Tc. pose proof (cst_cT _ HG) as Cc.
  eapply eq_trans.
  - exact (cong_unpack G tunitT tunitT tunitT tunitT U0 U0 cT cT (tvar 0) (tpack (kT 0) (kT 0) tstarT (tvar 0))
             (kT 0) (kT 0) (kT 1) (tyeq_refl _ _ _ (isty_unitT _ Hw)) (tyeq_refl _ _ _ (isty_unitT _ Hw1))
             (cst_unitT _ Hw) (cst_unitT _ Hw) (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tc) Cc Cc (eq_sym _ _ _ _ _ Epack)).
  - exact (exists_beta G tunitT tunitT U0 cT tstarT (tvar 0) (kT 0) (kT 0) (kT 1) (isty_unitT _ Hw)
             (isty_unitT _ Hw1) (cst_unitT _ Hw) HC Tc Cc (ty_starT _ Hw) Ts1).
Qed.

(** [Γ₀ ⊢ T ≡ 𝟏 → R], though [T] is [ph0]-neutral. *)
Theorem T_eq : tyeq G0 T W (kT 0).
Proof.
  assert (HG : G0 = G0 \/ G0 = erestr :: G0) by (left; reflexivity).
  apply tyeq_decode. apply eq_contracted_adm; [exact (tyT _ HG) | exact (tyW _ HG) | exact T_eq_pc].
Qed.

(** ** [unpack] of a variable [s : ∃(i:𝟏).𝟏] computes under [¶]

    In any context proving [¶], [unpack s as (i, x) in c ≡ c[⋆, s]]. *)
Lemma unpack_pc G C c s kC : haspred G -> typ G s Ex (kT 0) -> isty (evar Ex (kT 0) :: G) C kC ->
  typ (evar tunitT (kT 0) :: evar tunitT (kT 0) :: G) c (subst (packI (kT 0) (kT 0)) C) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk tunitT) (kT 0) :: evar (wk tunitT) (kT 0) :: evar tunitT (kT 0) :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI (kT 0) (kT 0)) C)) kC ->
  tmeq G (tunpack (kT 0) (kT 0) kC tunitT tunitT C c s) (inst2 c tstarT s) (inst1 C s) kC.
Proof.
  intros Hp Ts HC Tc Cc. pose proof (typ_wf _ _ _ _ Ts) as Hw.
  pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  pose proof (tyeq_st_exists G tunitT tunitT tstarT (kT 0) (kT 0) Hp (ty_unitT _ Hw) (ty_unitT _ Hw1)
                (cst_unitT _ Hw) (ty_starT _ Hw)) as EEx.
  pose proof (ty_conv _ _ _ _ _ Ts EEx) as Ts1.
  pose proof (st_pack_adm G tunitT tunitT tstarT s (kT 0) (kT 0) Hp (isty_unitT _ Hw) (isty_unitT _ Hw1)
                (cst_unitT _ Hw) (ty_starT _ Hw) Ts1 Ts) as Epack.
  pose proof (ty_pack _ _ _ _ _ _ _ (isty_unitT _ Hw) (isty_unitT _ Hw1) (cst_unitT _ Hw) (ty_starT _ Hw) Ts1) as Tp.
  eapply eq_trans.
  - exact (cong_unpack G tunitT tunitT tunitT tunitT C C c c s (tpack (kT 0) (kT 0) tstarT s)
             (kT 0) (kT 0) kC (tyeq_refl _ _ _ (isty_unitT _ Hw)) (tyeq_refl _ _ _ (isty_unitT _ Hw1))
             (cst_unitT _ Hw) (cst_unitT _ Hw) (tyeq_refl _ _ _ HC) (eq_refl' _ _ _ _ Tc) Cc Cc (eq_sym _ _ _ _ _ Epack)).
  - eapply eq_conv.
    + exact (exists_beta G tunitT tunitT C c tstarT s (kT 0) (kT 0) kC (isty_unitT _ Hw)
               (isty_unitT _ Hw1) (cst_unitT _ Hw) HC Tc Cc (ty_starT _ Hw) Ts1).
    + exact (inst_cong _ _ _ _ _ _ _ (decode _ _ _ (ty_Ex _ Hw)) HC Tp Ts Epack).
Qed.

(** ** The application [f ⋆], for [f : T] *)

Definition G1 : ctx := evar T (kT 0) :: G0.
Definition fstar : tm := tapp (kT 0) (tvar 0) tstarT.

Lemma isty_T : isty G0 T (kT 0).
Proof. exact (tyeq_isty_l _ _ _ _ T_eq). Qed.

Lemma wf_G1 : wf G1.
Proof. exact (wf_var _ _ _ wf_G0 isty_T). Qed.

Lemma nohp_G1 : ~ haspred G1.
Proof. intros H. inversion H; subst. exact (nohp_G0 ltac:(assumption)). Qed.

Lemma T_eq1 : tyeq G1 (wk T) (wk W) (kT 0).
Proof. exact (tyeq_wk _ _ _ _ _ _ T_eq isty_T). Qed.

Lemma ty_f : typ G1 (tvar 0) (wk W) (kT 0).
Proof. eapply ty_conv; [apply ty_var; [exact wf_G1 | apply look_here] | exact T_eq1]. Qed.

Lemma ty_R1 : isty (evar tunitT (kT 0) :: G1) (tvar 3) (kT 0).
Proof.
  apply decode. apply ty_var; [exact (wf_var _ _ _ wf_G1 (isty_unitT _ wf_G1)) |]. unfold G1, G0. lk.
Qed.

Theorem ty_fstar : typ G1 fstar (tvar 2) (kT 0).
Proof.
  exact (ty_app G1 (tvar 0) tstarT tunitT (tvar 3) (kT 0) (kT 0) ty_f (ty_starT _ wf_G1) ty_R1).
Qed.

Lemma fstar_neutral : neutral ph0 fstar.
Proof. split; [cbn; split; exact Logic.I | intros H; exact H]. Qed.

Lemma reds_T_inv X : reds ph0 (wk T) X -> X = wk T.
Proof.
  intros R. inversion R; subst; [reflexivity|].
  match goal with R1 : red _ _ _ |- _ => inversion R1; subst end;
    try discriminate; match goal with R2 : red _ (tvar _) _ |- _ => inversion R2 end.
Qed.

(** [f ⋆] is not a neutral normal form: [ne0_app] asks the type [T] of [f]
    to reduce to a [Π]-type. *)
Theorem fstar_not_nfne0 X k : ~ nfne0 G1 fstar X k.
Proof.
  intros H. inversion H; subst.
  match goal with Hn : nfne0 _ (tvar 0) _ _ |- _ => inversion Hn; subst end.
  match goal with L : lookup _ 0 _ _ |- _ => inversion L; subst end.
  match goal with R : redTy0 _ _ _ _ |- _ => destruct R as (R0 & _) end.
  apply reds_T_inv in R0. discriminate.
Qed.

Theorem fstar_not_nf0 X k : ~ nf0 G1 fstar X k.
Proof.
  intros H. inversion H; subst. eapply fstar_not_nfne0. eassumption.
Qed.

(** ** The normal form of [f ⋆] needs a cast through [unpack]

    [f ⋆ ≡ (unpack s as (i, x) in f) ⋆], and the latter is a normal form:
    the [unpack] is a neutral whose inferred type is the motive [𝟏 → R],
    which is a [Π]-type syntactically. *)

Definition Cm : tm := tpi (kT 0) (kT 0) tunitT (tvar 4).
Definition ncast : tm := tunpack (kT 0) (kT 0) (kT 0) tunitT tunitT Cm (tvar 2) (tvar 1).
Definition fcast : tm := tapp (kT 0) ncast tstarT.

Section Facts1.
  Variable G : ctx.
  Hypothesis HG : G = G1 \/ G = erestr :: G1.

  Lemma wfG1 : wf G.
  Proof. destruct HG as [-> | ->]; [exact wf_G1 | apply wf_restr, wf_G1]. Qed.

  Lemma TeqG : tyeq G (wk T) (wk W) (kT 0).
  Proof. destruct HG as [-> | ->]; [exact T_eq1 | apply tyeq_wkr, T_eq1]. Qed.

  Lemma Hw2 : wf (evar tunitT (kT 0) :: evar tunitT (kT 0) :: G).
  Proof.
    pose proof wfG1 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
    exact (wf_var _ _ _ Hw1 (isty_unitT _ Hw1)).
  Qed.

  Lemma TeqG2 : tyeq (evar tunitT (kT 0) :: evar tunitT (kT 0) :: G) (wk (wk (wk T))) (wk (wk (wk W))) (kT 0).
  Proof.
    pose proof wfG1 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
    exact (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ TeqG (isty_unitT _ Hw)) (isty_unitT _ Hw1)).
  Qed.

  Lemma ty_Cm : typ (evar Ex (kT 0) :: G) Cm U0 (kT 1).
  Proof.
    pose proof wfG1 as Hw.
    apply (ty_piform _ tunitT (tvar 4) (kT 0) (kT 0)); [apply ty_unitTform; wf0; exact Hw|].
    apply ty_var; [wf0; exact Hw|]. destruct HG as [-> | ->]; unfold G1, G0; lk.
  Qed.

  Lemma ty_body : typ (evar tunitT (kT 0) :: evar tunitT (kT 0) :: G) (tvar 2)
    (subst (packI (kT 0) (kT 0)) Cm) (kT 0).
  Proof.
    eapply ty_conv; [| exact TeqG2].
    apply ty_var; [exact Hw2|]. destruct HG as [-> | ->]; unfold G1; lk.
  Qed.

  Lemma cst_body : tmeq (erestr :: elock Msharp :: evar (wk tunitT) (kT 0) :: evar (wk tunitT) (kT 0)
      :: evar tunitT (kT 0) :: G) (ren (upr S) (tvar 2)) (ren (upr (upr S)) (tvar 2))
      (ren (upr S) (subst (packI (kT 0) (kT 0)) Cm)) (kT 0).
  Proof.
    pose proof Hw2 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw3.
    apply eq_refl'. cbn [ren upr].
    pose proof (tyeq_wkr _ _ _ _ (tyeq_sharp_in _ _ _ _ (tyeq_wk _ _ _ _ _ _ TeqG2 (isty_unitT _ Hw)))) as E.
    eapply ty_conv; [| exact E].
    apply ty_var; [wf0; exact wfG1|]. destruct HG as [-> | ->]; unfold G1; lk.
  Qed.

  Lemma ty_s1 : typ G (tvar 1) Ex (kT 0).
  Proof. apply ty_var; [exact wfG1|]. destruct HG as [-> | ->]; unfold G1, G0; lk. Qed.

  Lemma ty_ncast : typ G ncast (wk W) (kT 0).
  Proof.
    pose proof wfG1 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
    exact (ty_unpack G tunitT tunitT Cm (tvar 2) (tvar 1) (kT 0) (kT 0) (kT 0) (isty_unitT _ Hw) (isty_unitT _ Hw1)
             (cst_unitT _ Hw) (decode _ _ _ ty_Cm) ty_body cst_body ty_s1).
  Qed.
End Facts1.

Theorem fcast_nf0 : nf0 G1 fcast (tvar 2) (kT 0).
Proof.
  assert (HG : G1 = G1 \/ G1 = erestr :: G1) by (left; reflexivity).
  pose proof wf_G1 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  pose proof (wf_var _ _ _ Hw (decode _ _ _ (ty_Ex _ Hw))) as HwE.
  pose proof (wf_var _ _ _ HwE (isty_unitT _ HwE)) as HwE1.
  assert (Tf : typ G1 fcast (tvar 2) (kT 0)).
  { exact (ty_app G1 ncast tstarT tunitT (tvar 3) (kT 0) (kT 0) (ty_ncast _ HG) (ty_starT _ Hw) ty_R1). }
  apply (nf0_ne _ _ _ _ (tvar 2) (kT 0)); [| exact Logic.I | exists 0; apply tyeq_refl, (typ_isty _ _ _ _ Tf) | exact Tf].
  change (tvar 2) with (inst1 (tvar 3) tstarT).
  apply (ne0_app _ _ _ _ (wk W) (kT 0) (kT 0) tunitT); [| | exact (nf0_starT' _ Hw) | exact Tf].
  - change (wk W) with (inst1 Cm (tvar 1)).
    apply (ne0_unpack _ _ _ _ _ _ _ _ _ Ex (kT 0)).
    + apply ne0_var; [exact Hw | unfold G1, G0; lk].
    + exists 0. apply tyeq_refl. apply decode, ty_Ex, Hw.
    + exact (nf0_unitT_code _ Hw).
    + exact (nf0_unitT_code _ Hw1).
    + eapply nf0_cpi; [exact (isU0 _ HwE) | cbn; lia | exact (nf0_unitT_code _ HwE) | | exact (ty_Cm _ HG)].
      assert (TR : typ (evar tunitT (kT 0) :: evar Ex (kT 0) :: G1) (tvar 4) U0 (kT 1)).
      { apply ty_var; [exact HwE1 | unfold G1, G0; lk]. }
      apply (nf0_ne _ _ _ _ U0 (kT 1)); [| exact Logic.I | exists 1; apply tyeq_refl, isty_U0, HwE1 | exact TR].
      apply ne0_var; [exact HwE1 | unfold G1, G0; lk].
    + pose proof (ty_body _ HG) as Tb.
      apply (nf0_ne _ _ _ _ (wk (wk (wk T))) (kT 0)); [| exact Logic.I | | exact Tb].
      * apply ne0_var; [exact (Hw2 _ HG) | unfold G1; lk].
      * exists 0. exact (TeqG2 _ HG).
    + exact (ty_ncast _ HG).
  - apply redTy0_refl. apply (typ_isty _ ncast). exact (ty_ncast _ HG).
Qed.

Theorem fstar_eq_fcast : tmeq G1 fstar fcast (tvar 2) (kT 0).
Proof.
  assert (HG : G1 = G1 \/ G1 = erestr :: G1) by (left; reflexivity).
  assert (HGp : erestr :: G1 = G1 \/ erestr :: G1 = erestr :: G1) by (right; reflexivity).
  pose proof wf_G1 as Hw.
  apply (cong_app G1 (tvar 0) ncast tstarT tstarT tunitT (tvar 3) (kT 0) (kT 0)); [| | exact ty_R1].
  - apply eq_contracted_adm; [exact ty_f | exact (ty_ncast _ HG) |].
    pose proof (unpack_pc (erestr :: G1) Cm (tvar 2) (tvar 1) (kT 0) (hp_here _) (ty_s1 _ HGp)
                  (decode _ _ _ (ty_Cm _ HGp)) (ty_body _ HGp) (cst_body _ HGp)) as E.
    exact (eq_sym _ _ _ _ _ E).
  - apply eq_refl'. apply ty_starT, Hw.
Qed.

(** ** Summary: phase-0 normal forms are not closed under conversion of the type

    [⋆] is a normal form at [𝟏] but not at the equal type [T2]; so the
    conversion case of a fundamental lemma cannot keep the normal form of
    a term when it changes the type. *)
Corollary nf0_not_conv : nf0 [] tstarT tunitT (kT 0) /\ tyeq [] tunitT T2 (kT 0) /\ ~ nf0 [] tstarT T2 (kT 0).
Proof.
  split; [exact (nf0_starT' _ wf_nil)|]. split; [exact (tyeq_sym _ _ _ _ (T2_eq _ wf_nil)) | apply star_not_nf0].
Qed.

(** And a [ph0]-neutral type equal to a [Π]-type, in a context without [¶],
    whose elements' eliminations are not neutral normal forms. *)
Corollary neutral_type_is_pi :
  ~ haspred G0 /\ neutral ph0 T /\ tyeq G0 T W (kT 0) /\
  typ G1 fstar (tvar 2) (kT 0) /\ neutral ph0 fstar /\ (forall X k, ~ nf0 G1 fstar X k) /\
  nf0 G1 fcast (tvar 2) (kT 0) /\ tmeq G1 fstar fcast (tvar 2) (kT 0).
Proof.
  exact (conj nohp_G0 (conj T_neutral (conj T_eq (conj ty_fstar (conj fstar_neutral
           (conj fstar_not_nf0 (conj fcast_nf0 fstar_eq_fcast))))))).
Qed.
