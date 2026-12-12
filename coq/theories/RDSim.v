(** * Strand B2: [¶]-inversion of η-long phase-0 normal forms.

    Two normal forms ([RDNfLx.nfLx]) at one normal type, in a context
    without [¶], that are equal at phase 0 have the same skeleton
    ([simL]). Since phase-0 equality is equality under [¶]
    ([NDecl.eq_contracted_adm]), the statement is proved for pairs that
    are equal in a [¶]-world [Δ]; this generality is forced by the
    recursion. Two equal neutrals infer types that are equal only under
    [¶] (the motives of [J] and [case] may differ in propositions in type
    positions, which Prop-Collapse identifies), so the arguments of two
    equal neutral applications, and the bodies of the λs among them, live
    at types (and in contexts) that are equal only under [¶].

    ** The relation

    [simL Δ v₁ A₁ v₂ A₂ k] relates two normal forms [v₁ : A₁], [v₂ : A₂]
    of sort [k], and [simNe Δ n₁ T₁ n₂ T₂] two neutrals with their
    inferred types. [Δ] is the [¶]-world; under binders the relation
    extends it with the domain *of the left side*. The clauses:
    - [simL_prf]: at [ℙ] there is no condition (proof components);
    - same head former, with
      - **term components** (arguments, endpoints, scrutinees, codes in
        term position, components of introductions, branch bodies)
        related recursively, at their own types;
      - **annotation components** ([X] of [λ], the motive and the
        summand annotations of [case], the motive and endpoint type of
        [J], the type of [exfalso]) equal *as types in [Δ]*, i.e. under
        [¶] (Prop-Collapse included);
      - proofs (the argument of [exfalso]) unconstrained.
    The types [A₁], [A₂] of the conclusion are the syntactic types of the
    introduction rules where these are determined by the term (e.g. [Π]
    for [λ]), and free otherwise (codes, the switch). Types that the
    normal forms choose up to conversion (the normal form [TB] of [B[a]]
    for a pair, the inferred type of an application, the types of the
    branches of [case] and [J]) are pinned down by equations in [Δ] (and
    the type of a variable by its lookup in [Δ]); without them the
    relation would not be sound (a free domain could be taken to be a
    proposition, making the argument unconstrained).

    ** Hypotheses

    The types and the context must be normal ([nTy], [nctxS]): at a
    non-normal type equal to a [Π], [nfLx_ne] admits a neutral, which is
    η-equal to a [λ] normal form with another head. The pair of ¶-free
    worlds [Γ₁], [Γ₂] of the two normal forms embeds into [Δ] up to
    conversion ([PairW]).

    ** The results ([RDSim.v], [RDSimSound.v])

    - Completeness ([simL_complete], [simNe_complete_nf],
      [simNe_complete]): two normal forms at normal types equal in [Δ],
      equal in [Δ], are [simL]-related; two relevant neutrals with the
      same layer-C normal form (or equal in [Δ] at a base type) are
      [simNe]-related and their inferred types are equal in [Δ], i.e. as
      types under [¶] (for [J]/[case]: the instances of the motives). At
      phase 0 ([simL_complete0], [simL_complete0_one],
      [simNe_complete0]): [Δ = Γ, ¶]; for neutrals used at one type the
      inferred types are moreover equal at phase 0 ([cumL_pair_eq0]).
    - Soundness ([RDSimSound.v]): [simL] implies equality in [Δ], and at
      phase 0, for normal forms at phase-0-equal types, phase-0
      equality ([simL_sound0], [simL_iff0]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReReflect NEInv
  Presup CTy CNf CNfAux CNfDet CNfRen CNfSound CNfSoundMain CComplete Decide RDN0Inj
  RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDSimBase.

(** ** The relation *)

Inductive simL : ctx -> tm -> tm -> tm -> tm -> kind -> Prop :=
(* proofs *)
| simL_prf D v1 A1 v2 A2 : simL D v1 A1 v2 A2 kP
(* codes *)
| simL_sort D k0 A1 A2 k : simL D (tsort k0) A1 (tsort k0) A2 k
| simL_cpi D kA kB F1 B1 F2 B2 A1 A2 k :
    simL D F1 (tsort kA) F2 (tsort kA) (usort kA) ->
    simL (evar F1 kA :: D) B1 (tsort kB) B2 (tsort kB) (usort kB) ->
    simL D (tpi kA kB F1 B1) A1 (tpi kA kB F2 B2) A2 k
| simL_csig D kA kB F1 B1 F2 B2 A1 A2 k :
    simL D F1 (tsort kA) F2 (tsort kA) (usort kA) ->
    simL (evar F1 kA :: D) B1 (tsort kB) B2 (tsort kB) (usort kB) ->
    simL D (tsig kA kB F1 B1) A1 (tsig kA kB F2 B2) A2 k
| simL_csum D k0 P1 Q1 P2 Q2 A1 A2 k :
    simL D P1 (tsort k0) P2 (tsort k0) (usort k0) -> simL D Q1 (tsort k0) Q2 (tsort k0) (usort k0) ->
    simL D (tsum k0 P1 Q1) A1 (tsum k0 P2 Q2) A2 k
| simL_cid D kA X1 a1 b1 X2 a2 b2 A1 A2 k :
    simL D X1 (tsort kA) X2 (tsort kA) (usort kA) -> simL D a1 X1 a2 X2 kA -> simL D b1 X1 b2 X2 kA ->
    simL D (tid kA X1 a1 b1) A1 (tid kA X2 a2 b2) A2 k
| simL_cunit D A1 A2 k : simL D tunit A1 tunit A2 k
| simL_cempty D A1 A2 k : simL D tempty A1 tempty A2 k
| simL_cunitT D A1 A2 k : simL D tunitT A1 tunitT A2 k
| simL_cclosed D k0 X1 X2 A1 A2 k :
    simL D X1 (tsort k0) X2 (tsort k0) (usort k0) -> simL D (tclosed k0 X1) A1 (tclosed k0 X2) A2 k
(* introductions *)
| simL_lam D kA kB F1 B1 F2 B2 X1 X2 b1 b2 k :
    tyeq D X1 X2 kA ->
    simL (evar F1 kA :: D) b1 B1 b2 B2 kB ->
    simL D (tlam kB X1 b1) (tpi kA kB F1 B1) (tlam kB X2 b2) (tpi kA kB F2 B2) k
| simL_pair D kA kB F1 B1 F2 B2 a1 b1 a2 b2 TB1 TB2 k :
    simL D a1 F1 a2 F2 kA -> simL D b1 TB1 b2 TB2 kB ->
    tyeq D (inst1 B1 a1) TB1 kB -> tyeq D (inst1 B2 a2) TB2 kB ->
    simL D (tpair kA kB a1 b1) (tsig kA kB F1 B1) (tpair kA kB a2 b2) (tsig kA kB F2 B2) k
| simL_starT D A1 A2 k : simL D tstarT A1 tstarT A2 k
| simL_inl D k0 P1 Q1 P2 Q2 a1 a2 k :
    simL D a1 P1 a2 P2 k0 -> simL D (tinl k0 a1) (tsum k0 P1 Q1) (tinl k0 a2) (tsum k0 P2 Q2) k
| simL_inr D k0 P1 Q1 P2 Q2 b1 b2 k :
    simL D b1 Q1 b2 Q2 k0 -> simL D (tinr k0 b1) (tsum k0 P1 Q1) (tinr k0 b2) (tsum k0 P2 Q2) k
| simL_refl D kA X1 a1 b1 X2 a2 b2 x1 x2 k :
    simL D x1 X1 x2 X2 kA -> simL D (trefl kA x1) (tid kA X1 a1 b1) (trefl kA x2) (tid kA X2 a2 b2) k
(* the switch *)
| simL_ne D n1 T1 n2 T2 A1 A2 k : simNe D n1 T1 n2 T2 -> simL D n1 A1 n2 A2 k

with simNe : ctx -> tm -> tm -> tm -> tm -> Prop :=
| simNe_var D x U k T1 T2 : lookup D x U k -> tyeq D U T1 k -> tyeq D U T2 k ->
    simNe D (tvar x) T1 (tvar x) T2
| simNe_app D kA kB m1 F1 B1 m2 F2 B2 a1 a2 T1 T2 :
    simNe D m1 (tpi kA kB F1 B1) m2 (tpi kA kB F2 B2) -> simL D a1 F1 a2 F2 kA ->
    tyeq D (inst1 B1 a1) T1 kB -> tyeq D (inst1 B2 a2) T2 kB ->
    simNe D (tapp kB m1 a1) T1 (tapp kB m2 a2) T2
| simNe_fst D kA kB m1 F1 B1 m2 F2 B2 :
    simNe D m1 (tsig kA kB F1 B1) m2 (tsig kA kB F2 B2) ->
    simNe D (tfst kA kB m1) F1 (tfst kA kB m2) F2
| simNe_snd D kA kB m1 F1 B1 m2 F2 B2 T1 T2 :
    simNe D m1 (tsig kA kB F1 B1) m2 (tsig kA kB F2 B2) ->
    tyeq D (inst1 B1 (tfst kA kB m1)) T1 kB -> tyeq D (inst1 B2 (tfst kA kB m2)) T2 kB ->
    simNe D (tsnd kA kB m1) T1 (tsnd kA kB m2) T2
| simNe_case D k kC P1 Q1 C1 l1 r1 m1 P2 Q2 C2 l2 r2 m2 TL1 TL2 TR1 TR2 T1 T2 :
    simNe D m1 (tsum k P1 Q1) m2 (tsum k P2 Q2) ->
    tyeq D P1 P2 k -> tyeq D Q1 Q2 k ->
    tyeq (evar (tsum k P1 Q1) k :: D) C1 C2 kC ->
    simL (evar P1 k :: D) l1 TL1 l2 TL2 kC ->
    simL (evar Q1 k :: D) r1 TR1 r2 TR2 kC ->
    tyeq (evar P1 k :: D) (subst (sinlI k) C1) TL1 kC -> tyeq (evar P1 k :: D) (subst (sinlI k) C2) TL2 kC ->
    tyeq (evar Q1 k :: D) (subst (sinrI k) C1) TR1 kC -> tyeq (evar Q1 k :: D) (subst (sinrI k) C2) TR2 kC ->
    tyeq D (inst1 C1 m1) T1 kC -> tyeq D (inst1 C2 m2) T2 kC ->
    simNe D (tcase k kC P1 Q1 C1 l1 r1 m1) T1 (tcase k kC P2 Q2 C2 l2 r2 m2) T2
| simNe_J D kA kB X1 B1 d1 a1 b1 e1 X2 B2 d2 a2 b2 e2 TD1 TD2 T1 T2 :
    simNe D e1 (tid kA X1 a1 b1) e2 (tid kA X2 a2 b2) ->
    tyeq D X1 X2 kA ->
    tyeq (Jctx D X1 kA) B1 B2 kB ->
    simL D a1 X1 a2 X2 kA -> simL D b1 X1 b2 X2 kA ->
    simL (evar X1 kA :: D) d1 TD1 d2 TD2 kB ->
    tyeq (evar X1 kA :: D) (reflinst kA B1) TD1 kB -> tyeq (evar X1 kA :: D) (reflinst kA B2) TD2 kB ->
    tyeq D (inst3 B1 a1 b1 e1) T1 kB -> tyeq D (inst3 B2 a2 b2 e2) T2 kB ->
    simNe D (tJ kA kB X1 B1 d1 a1 b1 e1) T1 (tJ kA kB X2 B2 d2 a2 b2 e2) T2
| simNe_exfalso D k B1 B2 a1 a2 :
    tyeq D B1 B2 k -> simNe D (texfalso k B1 a1) B1 (texfalso k B2 a2) B2.

Scheme simL_mut := Induction for simL Sort Prop
  with simNe_mut := Induction for simNe Sort Prop.
Combined Scheme simL_ind2 from simL_mut, simNe_mut.

(** ** Injectivity of type formers in [¶]-worlds, at relevant sorts *)

Lemma pi_tyeq_inv D kA kB F B kA' kB' F' B' k : haspred D -> notP k ->
  tyeq D (tpi kA kB F B) (tpi kA' kB' F' B') k ->
  kA = kA' /\ kB = kB' /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E)) as R.
  destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp Hk E R) as (F'' & B'' & R' & EF & PW).
  apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as -> -> -> ->.
  repeat split; auto.
Qed.

Lemma sig_tyeq_inv D kA kB F B kA' kB' F' B' k : haspred D -> notP k ->
  tyeq D (tsig kA kB F B) (tsig kA' kB' F' B') k ->
  kA = kA' /\ kB = kB' /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E)) as R.
  destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp Hk E R) as (F'' & B'' & R' & EF & PW).
  apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as -> -> -> ->.
  repeat split; auto.
Qed.

Lemma sum_tyeq_inv D k0 P Q k0' P' Q' k : haspred D -> notP k ->
  tyeq D (tsum k0 P Q) (tsum k0' P' Q') k -> k0 = k0' /\ tyeq D P P' k0 /\ tyeq D Q Q' k0.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E)) as R.
  destruct (e_inv_sum _ _ _ _ _ _ _ Hp Hk E R) as (P'' & Q'' & R' & E1 & E2).
  apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as -> -> ->. auto.
Qed.

Lemma id_tyeq_inv D kA X a b kA' X' a' b' k : haspred D -> notP k ->
  tyeq D (tid kA X a b) (tid kA' X' a' b') k ->
  kA = kA' /\ tyeq D X X' kA /\ tmeq D a a' X kA /\ tmeq D b b' X kA.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E)) as R.
  destruct (e_inv_id _ _ _ _ _ _ _ _ Hp Hk E R) as (X'' & a'' & b'' & R' & E1 & E2 & E3).
  apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as -> -> -> ->. auto.
Qed.

Lemma sort_tyeq_inv D k0 k1 kk : haspred D -> notP kk -> tyeq D (tsort k0) (tsort k1) kk -> k0 = k1.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (proj1 (c_tyeq_isty _ _ _ _ Hp E))) as R.
  pose proof (e_inv_U _ _ _ _ _ Hp Hk E R) as R'.
  pose proof (redTy_whnf_eq _ _ _ _ R' Logic.I) as Eq. injection Eq as ->. reflexivity.
Qed.

(** ** Pairs of neutral layer-C normal forms with one output *)

Ltac fill := lazymatch goal with
  | |- _ /\ _ => split; [first [reflexivity | eassumption] | fill]
  | _ => first [reflexivity | eassumption] end.

Ltac nfne_pair H1 H2 := inversion H1; subst; inversion H2; subst.

Lemma nfneC_var_pair D x w T1 k1 n2 T2 k2 : nfneC D (tvar x) w T1 k1 -> nfneC D n2 w T2 k2 ->
  n2 = tvar x /\ lookup D x T1 k1 /\ lookup D x T2 k2.
Proof. intros H1 H2. nfne_pair H1 H2. auto. Qed.

Lemma nfneC_app_pair D kB m1 a1 w T1 k1 n2 T2 k2 : nfneC D (tapp kB m1 a1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists m2 a2 vm va Tm1 km1 kA1 Fa1 Ba1 Tm2 km2 kA2 Fa2 Ba2,
    n2 = tapp kB m2 a2 /\ nfneC D m1 vm Tm1 km1 /\ nfneC D m2 vm Tm2 km2 /\
    redTy D Tm1 (tpi kA1 kB Fa1 Ba1) km1 /\ redTy D Tm2 (tpi kA2 kB Fa2 Ba2) km2 /\
    nfC D a1 Fa1 kA1 va /\ nfC D a2 Fa2 kA2 va.
Proof. intros H1 H2. nfne_pair H1 H2. do 14 eexists. fill. Qed.

Lemma nfneC_fst_pair D kA kB m1 w T1 k1 n2 T2 k2 : nfneC D (tfst kA kB m1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists m2 vm Tm1 km1 Tm2 km2, n2 = tfst kA kB m2 /\ nfneC D m1 vm Tm1 km1 /\ nfneC D m2 vm Tm2 km2.
Proof. intros H1 H2. nfne_pair H1 H2. do 6 eexists. fill. Qed.

Lemma nfneC_snd_pair D kA kB m1 w T1 k1 n2 T2 k2 : nfneC D (tsnd kA kB m1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists m2 vm Tm1 km1 Tm2 km2, n2 = tsnd kA kB m2 /\ nfneC D m1 vm Tm1 km1 /\ nfneC D m2 vm Tm2 km2.
Proof. intros H1 H2. nfne_pair H1 H2. do 6 eexists. fill. Qed.

Lemma nfneC_case_pair D k kC P1 Q1 C1 l1 r1 m1 w T1 k1 n2 T2 k2 :
  nfneC D (tcase k kC P1 Q1 C1 l1 r1 m1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists P2 Q2 C2 l2 r2 m2 vm vC vl vr Tm1 km1 Tm2 km2,
    n2 = tcase k kC P2 Q2 C2 l2 r2 m2 /\ nfneC D m1 vm Tm1 km1 /\ nfneC D m2 vm Tm2 km2 /\
    nfT (evar (tsum k P1 Q1) k :: D) C1 kC vC /\ nfT (evar (tsum k P2 Q2) k :: D) C2 kC vC /\
    nfC (evar P1 k :: D) l1 (subst (sinlI k) C1) kC vl /\ nfC (evar P2 k :: D) l2 (subst (sinlI k) C2) kC vl /\
    nfC (evar Q1 k :: D) r1 (subst (sinrI k) C1) kC vr /\ nfC (evar Q2 k :: D) r2 (subst (sinrI k) C2) kC vr.
Proof. intros H1 H2. nfne_pair H1 H2. do 14 eexists. fill. Qed.

Lemma nfneC_J_pair D kA kB X1 B1 d1 a1 b1 e1 w T1 k1 n2 T2 k2 :
  nfneC D (tJ kA kB X1 B1 d1 a1 b1 e1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists X2 B2 d2 a2 b2 e2 ve vB vd Te1 ke1 Te2 ke2,
    n2 = tJ kA kB X2 B2 d2 a2 b2 e2 /\ nfneC D e1 ve Te1 ke1 /\ nfneC D e2 ve Te2 ke2 /\
    nfT (Jctx D X1 kA) B1 kB vB /\ nfT (Jctx D X2 kA) B2 kB vB /\
    nfC (evar X1 kA :: D) d1 (reflinst kA B1) kB vd /\ nfC (evar X2 kA :: D) d2 (reflinst kA B2) kB vd.
Proof. intros H1 H2. nfne_pair H1 H2. do 13 eexists. fill. Qed.

Lemma nfneC_exfalso_pair D k B1 a1 w T1 k1 n2 T2 k2 :
  nfneC D (texfalso k B1 a1) w T1 k1 -> nfneC D n2 w T2 k2 ->
  exists B2 a2 vB, n2 = texfalso k B2 a2 /\ nfT D B1 k vB /\ nfT D B2 k vB.
Proof. intros H1 H2. nfne_pair H1 H2. do 3 eexists. fill. Qed.

(** Equal neutral normal forms: equal neutrals. *)
Lemma ne_tmeq D m1 m2 v T1 k1 T2 k2 : haspred D -> nfneC D m1 v T1 k1 -> nfneC D m2 v T2 k2 ->
  tmeq D m1 m2 T1 k1.
Proof. intros Hp H1 H2. exact (proj2 (proj2 (proj1 (proj2 (proj2 nfC_sound)) _ _ _ _ _ H1 Hp _ _ _ H2))). Qed.

(** [β] at the variable, for a [λ] whose annotation is its domain up to
    conversion. *)
Lemma lam_beta_var D kA kB X F b B : isty D F kA -> tyeq D X F kA -> typ (evar F kA :: D) b B kB ->
  tmeq (evar F kA :: D) (tapp kB (wk (tlam kB X b)) (tvar 0)) b B kB.
Proof.
  intros HF EX Hb. pose proof (wf_var _ _ _ (isty_wf _ _ _ HF) HF) as Hw1.
  pose proof (wren_wk1 _ _ _ Hw1) as W1.
  pose proof (ren_isty _ _ _ _ _ (tyeq_isty_l _ _ _ _ EX) W1) as HX1.
  assert (E1 : tyeq (evar F kA :: D) (wk X) (wk F) kA) by exact (tyeq_wk _ _ _ _ _ _ EX HF).
  assert (wr : wrenc (evar (wk X) kA :: evar F kA :: D) (upr S) (evar F kA :: D)).
  { apply wrenc_ext; [exact (wren_wrenc _ _ _ W1) | exact HX1 | exact E1]. }
  pose proof (renc_typ _ _ _ _ _ _ Hb wr) as Hb'.
  assert (H0 : typ (evar F kA :: D) (tvar 0) (wk X) kA).
  { eapply ty_conv; [apply ty_var; [exact Hw1 | apply look_here] | apply tyeq_sym; exact E1]. }
  pose proof (pi_beta _ _ _ _ _ _ _ Hb' H0) as E.
  rewrite !inst1_upS_var0 in E. exact E.
Qed.

Lemma nTy_sort irrP G k0 : wf G -> nTy irrP G (tsort k0) (usort k0).
Proof.
  intros Hw. unfold nTy. apply nfLx_sort; [apply kle_refl' | apply kle_refl' |].
  destruct k0; [apply ty_typeform | apply ty_propform]; exact Hw.
Qed.

Lemma neLx_hd irrP G n T k : neLx irrP G n T k ->
  hd n = 1 \/ hd n = 5 \/ hd n = 9 \/ hd n = 12 \/ hd n = 17 \/ hd n = 18 \/ hd n = 22 \/ hd n = 25.
Proof. destruct 1; cbn; tauto. Qed.


(** ** Pairs of worlds *)

Section Sim.
Variable irrP : Prop.

Notation nf := (nfLx irrP).
Notation ne := (neLx irrP).
Notation nTy := (nTy irrP).

Definition PairW (D G1 G2 : ctx) : Prop :=
  haspred D /\ cv D G1 /\ cv D G2 /\ ~ haspred G1 /\ ~ haspred G2 /\ nctxS irrP G1 /\ nctxS irrP G2.

Lemma nTy_isty G A k : nTy G A k -> isty G A k.
Proof. intros H. exact (decode _ _ _ (nfLx_typ _ _ _ _ _ H)). Qed.

Lemma PairW_ext D G1 G2 A1 A2 k : PairW D G1 G2 -> nTy G1 A1 k -> nTy G2 A2 k -> tyeq D A1 A2 k ->
  PairW (evar A1 k :: D) (evar A1 k :: G1) (evar A2 k :: G2).
Proof.
  intros (Hp & c1 & c2 & n1 & n2 & N1 & N2) H1 H2 E.
  pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ H1)) as HA.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - apply hp_var; exact Hp.
  - apply cv_ext; [exact c1 | exact HA | apply tyeq_refl; exact HA].
  - apply cv_ext; [exact c2 | exact HA | exact E].
  - intros H; apply n1; inversion H; assumption.
  - intros H; apply n2; inversion H; assumption.
  - constructor; assumption.
  - constructor; assumption.
Qed.

(** ** Agreement of the inferred types of [neLx] and of [nfneC] *)

Lemma ne_rel_head_pi G m kA kB F B kn : ne G m (tpi kA kB F B) kn -> notP kB -> notP kn.
Proof.
  intros N Hk. pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S.
  cbn in S. destruct kB, kn; cbn in *; tauto.
Qed.

Lemma ne_rel_head_sig G m kA kB F B kn : ne G m (tsig kA kB F B) kn -> (notP kA \/ notP kB) -> notP kn.
Proof.
  intros N Hk. pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S.
  cbn in S. destruct kA, kB, kn; cbn in *; tauto.
Qed.

Lemma ne_rel_head_sum G m k0 P Q kn : ne G m (tsum k0 P Q) kn -> notP kn.
Proof.
  intros N. pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S.
  cbn in S. destruct S as [S1 S]. destruct k0, kn; cbn in *; tauto.
Qed.

Lemma ne_rel_head_id G m kA X a b kn : ne G m (tid kA X a b) kn -> notP kn.
Proof.
  intros N. pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S.
  cbn in S. destruct kn; cbn in *; tauto.
Qed.

Lemma ne_agree G n T kn : ne G n T kn -> notP kn -> forall D w T' k', haspred D -> cv D G ->
  nfneC D n w T' k' -> k' = kn /\ tyeq D T' T kn.
Proof.
  intros H. revert H.
  apply (neLx_mut irrP (fun _ _ _ _ _ => True)
           (fun G n T kn _ => notP kn -> forall D w T' k', haspred D -> cv D G ->
              nfneC D n w T' k' -> k' = kn /\ tyeq D T' T kn));
    intros; try exact Logic.I;
    match goal with N : nfneC _ _ _ _ _ |- _ => inversion N; subst end.
  - (* var *)
    match goal with c : cv ?D ?G, L : lookup ?G _ _ _, L2 : lookup ?D _ _ _ |- _ =>
      destruct (cv_lookup _ _ _ _ _ c L) as (T'' & L' & E);
      destruct (lookup_det _ _ _ _ L' _ _ L2) as [<- <-]; split; [reflexivity | exact E] end.
  - (* app *)
    match goal with IH : notP ?kn0 -> forall D w T' k', haspred D -> cv D ?G -> nfneC D ?m w T' k' -> _,
                    Nm : ne _ ?m (tpi _ _ _ _) ?kn0, Hk : notP ?kB, Hp : haspred ?D, c : cv ?D ?G,
                    M : nfneC ?D ?m _ _ _ |- _ =>
      pose proof (ne_rel_head_pi _ _ _ _ _ _ _ Nm Hk) as Hkn0;
      destruct (IH Hkn0 _ _ _ _ Hp c M) as [-> Em] end.
    match goal with R : redTy _ _ (tpi _ _ _ _) _, Hp : haspred _, Hkn0 : notP _, Em : tyeq _ _ (tpi _ _ _ _) _ |- _ =>
      destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp Hkn0 Em R) as (F' & B' & R' & EF & PW) end.
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R'; intros; subst.
    split; [reflexivity |].
    eapply tyeq_trans; [eapply body_at; [exact PW | eapply nfC_typ; eassumption] |].
    match goal with c : cv _ _, E : tyeq _ (inst1 _ _) _ _ |- _ => exact (cv_tyeq _ _ _ _ _ c E) end.
  - (* fst *)
    match goal with IH : notP ?kn0 -> forall D w T' k', haspred D -> cv D ?G -> nfneC D ?m w T' k' -> _,
                    Nm : ne _ ?m (tsig _ _ _ _) ?kn0, Hk : notP ?kA, Hp : haspred ?D, c : cv ?D ?G,
                    M : nfneC ?D ?m _ _ _ |- _ =>
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm (or_introl Hk)) as Hkn0;
      destruct (IH Hkn0 _ _ _ _ Hp c M) as [-> Em] end.
    match goal with R : redTy _ _ (tsig _ _ _ _) _, Hp : haspred _, Hkn0 : notP _, Em : tyeq _ _ (tsig _ _ _ _) _ |- _ =>
      destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp Hkn0 Em R) as (F' & B' & R' & EF & PW) end.
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R'; intros; subst.
    split; [reflexivity | exact EF].
  - (* snd *)
    match goal with IH : notP ?kn0 -> forall D w T' k', haspred D -> cv D ?G -> nfneC D ?m w T' k' -> _,
                    Nm : ne _ ?m (tsig _ _ _ _) ?kn0, Hk : notP ?kB, Hp : haspred ?D, c : cv ?D ?G,
                    M : nfneC ?D ?m _ _ _ |- _ =>
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm (or_intror Hk)) as Hkn0;
      destruct (IH Hkn0 _ _ _ _ Hp c M) as [-> Em] end.
    match goal with R : redTy _ _ (tsig _ _ _ _) _, Hp : haspred _, Hkn0 : notP _, Em : tyeq _ _ (tsig _ _ _ _) _ |- _ =>
      pose proof (inv_sig _ _ _ _ _ _ _ Hp Hkn0 R) as (_ & HF0 & HB0);
      destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp Hkn0 Em R) as (F' & B' & R' & EF & PW) end.
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R'; intros; subst.
    split; [reflexivity |].
    eapply tyeq_trans; [eapply body_at; [exact PW | eapply ty_fst; [eassumption | exact HF0 | exact HB0]] |].
    match goal with c : cv _ _, E : tyeq _ (inst1 _ _) _ _ |- _ => exact (cv_tyeq _ _ _ _ _ c E) end.
  - (* case *) split; [reflexivity |].
    match goal with c : cv _ _, E : tyeq _ (inst1 _ _) _ _ |- _ => exact (cv_tyeq _ _ _ _ _ c E) end.
  - (* J *) split; [reflexivity |].
    match goal with c : cv _ _, E : tyeq _ (inst3 _ _ _ _) _ _ |- _ => exact (cv_tyeq _ _ _ _ _ c E) end.
  - (* exfalso *) split; [reflexivity | apply tyeq_refl].
    match goal with c : cv _ _, T : typ _ (texfalso _ _ _) _ _ |- _ => exact (cv_isty _ _ _ _ c (typ_isty _ _ _ _ T)) end.
Qed.



(** ** Inversion of normal forms by head *)

Ltac nfinv := intros H Hk; inversion H; subst;
  try (match goal with N : neLx _ _ _ _ _ |- _ => inversion N end);
  try contradiction; eauto 12.

Lemma nf_cpi_inv G kA kB F B A k : nf G (tpi kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ nf G F (tsort kA) (usort kA) /\ nf (evar F kA :: G) B (tsort kB) (usort kB).
Proof. nfinv. Qed.
Lemma nf_csig_inv G kA kB F B A k : nf G (tsig kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ nf G F (tsort kA) (usort kA) /\ nf (evar F kA :: G) B (tsort kB) (usort kB).
Proof. nfinv. Qed.
Lemma nf_csum_inv G k0 P Q A k : nf G (tsum k0 P Q) A k -> notP k ->
  exists k', A = tsort k' /\ nf G P (tsort k0) (usort k0) /\ nf G Q (tsort k0) (usort k0).
Proof. nfinv. Qed.
Lemma nf_cid_inv G kA X a b A k : nf G (tid kA X a b) A k -> notP k ->
  exists k', A = tsort k' /\ nf G X (tsort kA) (usort kA) /\ nf G a X kA /\ nf G b X kA.
Proof. nfinv. Qed.
Lemma nf_cclosed_inv G k0 X A k : nf G (tclosed k0 X) A k -> notP k ->
  exists k', A = tsort k' /\ nf G X (tsort k0) (usort k0).
Proof. nfinv. Qed.
Lemma nf_lam_inv G kB X b A k : nf G (tlam kB X b) A k -> notP k ->
  exists kA F B, A = tpi kA kB F B /\ nf (evar F kA :: G) b B kB /\ typ G (tlam kB X b) A k.
Proof. nfinv. Qed.
Lemma nf_pair_inv G kA kB a b A k : nf G (tpair kA kB a b) A k -> notP k ->
  exists F B TB, A = tsig kA kB F B /\ nf G a F kA /\ nf G TB (tsort kB) (usort kB) /\
    tyeq G (inst1 B a) TB kB /\ nf G b TB kB.
Proof. nfinv. Qed.
Lemma nf_inl_inv G k0 a A k : nf G (tinl k0 a) A k -> notP k -> exists P Q, A = tsum k0 P Q /\ nf G a P k0.
Proof. nfinv. Qed.
Lemma nf_inr_inv G k0 a A k : nf G (tinr k0 a) A k -> notP k -> exists P Q, A = tsum k0 P Q /\ nf G a Q k0.
Proof. nfinv. Qed.
Lemma nf_refl_inv G kA x A k : nf G (trefl kA x) A k -> notP k ->
  exists X a b, A = tid kA X a b /\ nf G x X kA.
Proof. nfinv. Qed.

Lemma noncanon_hd t : hd t = 1 \/ hd t = 5 \/ hd t = 9 \/ hd t = 12 \/ hd t = 17 \/ hd t = 18 \/ hd t = 22 \/ hd t = 25 ->
  ~ canonical t.
Proof. destruct t; cbn; intros H; lia || tauto. Qed.

Lemma nf_ne_inv G n A k : nf G n A k -> notP k -> ~ canonical n ->
  exists T kn, ne G n T kn /\ cumL G T A kn k /\ RDNfL.baseL A.
Proof. intros H Hk Hc. inversion H; subst; cbn in Hc; try contradiction; eauto 6. Qed.


Lemma hd_6 t : 6 = hd t -> t = tunit.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_8 t : 8 = hd t -> t = tempty.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_13 t : 13 = hd t -> t = tunitT.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_14 t : 14 = hd t -> t = tstarT.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_2 t : 2 = hd t -> exists k0, t = tsort k0.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_3 t : 3 = hd t -> exists kA kB F B, t = tpi kA kB F B.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_15 t : 15 = hd t -> exists kA kB F B, t = tsig kA kB F B.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_19 t : 19 = hd t -> exists k0 P Q, t = tsum k0 P Q.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_10 t : 10 = hd t -> exists kA X a b, t = tid kA X a b.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_23 t : 23 = hd t -> exists k0 X, t = tclosed k0 X.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_4 t : 4 = hd t -> exists kB X b, t = tlam kB X b.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_16 t : 16 = hd t -> exists kA kB a b, t = tpair kA kB a b.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_20 t : 20 = hd t -> exists k0 a, t = tinl k0 a.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_21 t : 21 = hd t -> exists k0 a, t = tinr k0 a.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.
Lemma hd_11 t : 11 = hd t -> exists kA x, t = trefl kA x.
Proof. destruct t; cbn; intros H; try discriminate; eauto. Qed.

Lemma kind_cases k : k = kP \/ notP k.
Proof. destruct k; cbn; auto. Qed.

(** ** Completeness *)

Fixpoint tsize (t : tm) : nat :=
  match t with
  | tvar _ | tsort _ | tunit | tstar | tempty | tunitT | tstarT => 1
  | tpi _ _ A B | tsig _ _ A B | tlam _ A B | tfall _ _ A B | tLam _ _ A B | texists _ _ A B
  | tplam _ _ A B | tsum _ A B => S (tsize A + tsize B)
  | tapp _ f a | tinst _ f a | tpair _ _ f a | texfalso _ f a | tpack _ _ f a | tpapp _ _ f a =>
      S (tsize f + tsize a)
  | tid _ A a b => S (tsize A + tsize a + tsize b)
  | trefl _ a | topen _ a | tbox a | tunbox a | tclosed _ a | tcbox a | tfst _ _ a | tsnd _ _ a
  | tinl _ a | tinr _ a | tflat _ a | tfint a | tsharp _ a | tsint a | tsel a | tparam _ _ a => S (tsize a)
  | tJ _ _ A B d a b e | tH _ _ A B d a b e | tcoe _ _ A B d a b e =>
      S (tsize A + tsize B + tsize d + tsize a + tsize b + tsize e)
  | tcase _ _ A B C l r x => S (tsize A + tsize B + tsize C + tsize l + tsize r + tsize x)
  | tletbox _ _ A B a b | tflet _ _ A B a b => S (tsize A + tsize B + tsize a + tsize b)
  | tunpack _ _ _ A B C c x => S (tsize A + tsize B + tsize C + tsize c + tsize x)
  end.

Lemma tsize_pos t : 1 <= tsize t.
Proof. destruct t; cbn; lia. Qed.

Definition NeP (n1 : tm) : Prop :=
  forall G1 T1 kn1 G2 n2 T2 kn2 D w T1' T2' k1' k2',
  ne G1 n1 T1 kn1 -> notP kn1 -> ne G2 n2 T2 kn2 -> notP kn2 -> PairW D G1 G2 ->
  nfneC D n1 w T1' k1' -> nfneC D n2 w T2' k2' ->
  simNe D n1 T1 n2 T2 /\ kn1 = kn2 /\ tyeq D T1 T2 kn1.

Definition NfP (v1 : tm) : Prop :=
  forall G1 A1 k G2 v2 A2 D,
  nf G1 v1 A1 k -> nf G2 v2 A2 k -> PairW D G1 G2 -> nTy G1 A1 k -> nTy G2 A2 k ->
  tyeq D A1 A2 k -> tmeq D v1 v2 A1 k -> simL D v1 A1 v2 A2 k.

Lemma PairW_hp D G1 G2 : PairW D G1 G2 -> haspred D.
Proof. intros P; exact (proj1 P). Qed.
Lemma PairW_c1 D G1 G2 : PairW D G1 G2 -> cv D G1.
Proof. intros P; exact (proj1 (proj2 P)). Qed.
Lemma PairW_c2 D G1 G2 : PairW D G1 G2 -> cv D G2.
Proof. intros P; exact (proj1 (proj2 (proj2 P))). Qed.
Lemma PairW_n1 D G1 G2 : PairW D G1 G2 -> ~ haspred G1.
Proof. intros P; exact (proj1 (proj2 (proj2 (proj2 P)))). Qed.
Lemma PairW_n2 D G1 G2 : PairW D G1 G2 -> ~ haspred G2.
Proof. intros P; exact (proj1 (proj2 (proj2 (proj2 (proj2 P))))). Qed.
Lemma PairW_N1 D G1 G2 : PairW D G1 G2 -> nctxS irrP G1.
Proof. intros P; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P)))))). Qed.
Lemma PairW_N2 D G1 G2 : PairW D G1 G2 -> nctxS irrP G2.
Proof. intros P; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 P)))))). Qed.


Ltac pw_facts P :=
  pose proof (PairW_hp _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ P) as c1;
  pose proof (PairW_c2 _ _ _ P) as c2; pose proof (PairW_N1 _ _ _ P) as NC1;
  pose proof (PairW_N2 _ _ _ P) as NC2.

Lemma sim_main N : (forall n, tsize n <= N -> NeP n) /\ (forall v, tsize v <= N -> NfP v).
Proof.
  induction N as [|N [IHne IHnf]].
  { split; intros t Ht; pose proof (tsize_pos t); lia. }
  assert (Hne : forall n, tsize n <= S N -> NeP n).
  { intros n1 Hs G1 T1 kn1 G2 n2 T2 kn2 D w T1' T2' k1' k2' Hn1 Hk1 Hn2 Hk2 P M1 M2.
    pw_facts P.
    revert Hs M1 Hk1. destruct Hn1 as
      [G1 x T1 kn1 Hw L
      | G1 kn0 kA kB m1 a1 F1 B1 TB1 Nm Na NTB ETB Ty
      | G1 kn0 kA kB m1 F1 B1 Nm Ty
      | G1 kn0 kA kB m1 F1 B1 TB1 Nm NTB ETB Ty
      | G1 kn0 k kC P1 Q1 C1 l1 r1 m1 TL1 TR1 TC1 Nm NC NTL ETL Nl NTR ETR Nr NTC ETC Ty
      | G1 kn0 kA kB X1 B1 d1 a1 b1 e1 TD1 TR1 Nm NB NTD ETD Nd NTR ETR Ty
      | G1 k B1 a1 Na NB Ty
      | G1 kn0 kA X1 B1 a1 b1 TB1 TR1 Nm NB NTB ETB Nb NTR ETR Ty ];
      intros Hs M1 Hk1.
    - (* var *)
      destruct (nfneC_var_pair _ _ _ _ _ _ _ _ M1 M2) as (-> & L1 & L2).
      inversion Hn2; subst.
      destruct (cv_lookup _ _ _ _ _ c1 L) as (U1 & L1' & E1).
      match goal with L' : lookup G2 x T2 kn2 |- _ => destruct (cv_lookup _ _ _ _ _ c2 L') as (U2 & L2' & E2) end.
      destruct (lookup_det _ _ _ _ L1' _ _ L2') as [<- <-].
      split; [exact (simNe_var _ _ _ _ _ _ L1' E1 E2) | split; [reflexivity |]].
      eapply tyeq_trans; [apply tyeq_sym; exact E1 | exact E2].
    - (* app *)
      destruct (nfneC_app_pair _ _ _ _ _ _ _ _ _ _ M1 M2)
        as (m2 & a2 & vm & va & Tm1 & km1 & kA1 & Fa1 & Ba1 & Tm2 & km2 & kA2 & Fa2 & Ba2 & -> & Mm1 & Mm2 & R1 & R2 & Na1 & Na2).
      inversion Hn2 as [| ? kn02 kA' ? ? ? F2 B2 TB2 Nm2 Na2' NTB2 ETB2 Ty2 | | | | | |]; subst.
      pose proof (ne_rel_head_pi _ _ _ _ _ _ _ Nm Hk1) as Hkn0.
      pose proof (ne_rel_head_pi _ _ _ _ _ _ _ Nm2 Hk2) as Hkn02.
      destruct (ne_agree _ _ _ _ Nm Hkn0 _ _ _ _ Hp c1 Mm1) as [-> Em1].
      destruct (ne_agree _ _ _ _ Nm2 Hkn02 _ _ _ _ Hp c2 Mm2) as [-> Em2].
      destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp Hkn0 Em1 R1) as (F' & B' & R' & EF1 & _).
      apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as <- <- <-.
      destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp Hkn02 Em2 R2) as (F'' & B'' & R'' & EF2 & _).
      apply redTy_whnf_eq in R''; [| exact Logic.I]. injection R'' as <- <- <-.
      destruct (IHne m1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ Nm Hkn0 Nm2 Hkn02 P Mm1 Mm2)
        as (Sm & <- & Etp).
      destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hkn0 Etp) as (<- & _ & EF & PW).
      destruct (nTy_pi_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm NC1)) as [NF1 _].
      destruct (nTy_pi_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm2 NC2)) as [NF2 _].
      pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NF1)) as HF1.
      pose proof (nfC_conv _ _ _ _ _ _ Na1 Hp EF1) as Na1'.
      pose proof (nfC_conv _ _ _ _ _ _ Na2 Hp (tyeq_trans _ _ _ _ _ EF2 (tyeq_sym _ _ _ _ EF))) as Na2''.
      pose proof (nfC_sound' _ _ _ _ _ _ Hp Na1' Na2'') as Ea.
      pose proof (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na Na2' P NF1 NF2 EF Ea) as Sa.
      split; [exact (simNe_app _ _ _ _ _ _ _ _ _ _ _ _ _ Sm Sa (cv_tyeq _ _ _ _ _ c1 ETB) (cv_tyeq _ _ _ _ _ c2 ETB2))
             | split; [reflexivity |]].
      eapply tyeq_trans; [apply tyeq_sym; exact (cv_tyeq _ _ _ _ _ c1 ETB) |].
      eapply tyeq_trans; [| exact (cv_tyeq _ _ _ _ _ c2 ETB2)].
      apply (inst_tyeq_c _ F1 kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW HF1 (tyeq_refl _ _ _ HF1)) | exact Ea].
    - (* fst *)
      destruct (nfneC_fst_pair _ _ _ _ _ _ _ _ _ _ M1 M2) as (m2 & vm & Tm1 & km1 & Tm2 & km2 & -> & Mm1 & Mm2).
      inversion Hn2 as [| | ? kn02 ? ? ? F2 B2 Nm2 Ty2 | | | | |]; subst.
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm (or_introl Hk1)) as Hkn0.
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm2 (or_introl Hk2)) as Hkn02.
      destruct (IHne m1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ Nm Hkn0 Nm2 Hkn02 P Mm1 Mm2)
        as (Sm & <- & Etp).
      destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hkn0 Etp) as (_ & _ & EF & _).
      split; [exact (simNe_fst _ _ _ _ _ _ _ _ _ Sm) | split; [reflexivity | exact EF]].
    - (* snd *)
      destruct (nfneC_snd_pair _ _ _ _ _ _ _ _ _ _ M1 M2) as (m2 & vm & Tm1 & km1 & Tm2 & km2 & -> & Mm1 & Mm2).
      inversion Hn2 as [| | | ? kn02 ? ? ? F2 B2 TB2 Nm2 NTB2 ETB2 Ty2 | | | |]; subst.
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm (or_intror Hk1)) as Hkn0.
      pose proof (ne_rel_head_sig _ _ _ _ _ _ _ Nm2 (or_intror Hk2)) as Hkn02.
      destruct (IHne m1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ Nm Hkn0 Nm2 Hkn02 P Mm1 Mm2)
        as (Sm & <- & Etp).
      destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hkn0 Etp) as (_ & _ & EF & PW).
      destruct (ne_agree _ _ _ _ Nm Hkn0 _ _ _ _ Hp c1 Mm1) as [-> Em1].
      pose proof (tyeq_isty_l _ _ _ _ Em1) as _.
      destruct (inv_sig _ _ _ _ _ _ _ Hp Hkn0 (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ Etp))) as (Ksig & HF1 & HB1).
      pose proof (eq_conv _ _ _ _ _ _ (ne_tmeq _ _ _ _ _ _ _ _ Hp Mm1 Mm2) Em1) as Em.
      pose proof (tmeq_samecls _ _ _ _ _ _ (kle_samecls _ _ Ksig) (isty_sig_c _ _ _ _ _ HF1 HB1) Em) as Em'.
      pose proof (cong_fst _ _ _ _ _ _ _ Em' HF1 HB1) as Efst.
      split; [exact (simNe_snd _ _ _ _ _ _ _ _ _ _ _ Sm (cv_tyeq _ _ _ _ _ c1 ETB) (cv_tyeq _ _ _ _ _ c2 ETB2))
             | split; [reflexivity |]].
      eapply tyeq_trans; [apply tyeq_sym; exact (cv_tyeq _ _ _ _ _ c1 ETB) |].
      eapply tyeq_trans; [| exact (cv_tyeq _ _ _ _ _ c2 ETB2)].
      apply (inst_tyeq_c _ F1 kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW HF1 (tyeq_refl _ _ _ HF1)) | exact Efst].
    - (* case *)
      destruct (nfneC_case_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M1 M2)
        as (P2 & Q2 & C2 & l2 & r2 & m2 & vm & vC & vl & vr & Tm1 & km1 & Tm2 & km2 & -> & Mm1 & Mm2
            & NC1' & NC2' & Nl1 & Nl2 & Nr1 & Nr2).
      assert (Ek : kn2 = kC) by (inversion Hn2; reflexivity). subst kn2.
      inversion Hn2 as [| | | | ? kn02 ? ? ? ? ? ? ? ? TL2 TR2 TC2 Nm2 NC2x NTL2 ETL2 Nl2x NTR2 ETR2 Nr2x NTC2 ETC2 Ty2 | | |];
        subst.
      pose proof (ne_rel_head_sum _ _ _ _ _ _ Nm) as Hkn0.
      pose proof (ne_rel_head_sum _ _ _ _ _ _ Nm2) as Hkn02.
      destruct (IHne m1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ Nm Hkn0 Nm2 Hkn02 P Mm1 Mm2)
        as (Sm & <- & Etp).
      destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hkn0 Etp) as (_ & EP & EQ).
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ Nm)) Logic.I Logic.I) as Ssum.
      cbn in Ssum. destruct Ssum as [Hsk Hkle].
      destruct (nTy_sum_inv _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm NC1)) as [NP1 NQ1].
      destruct (nTy_sum_inv _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm2 NC2)) as [NP2 NQ2].
      pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NP1)) as HP1.
      pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NQ1)) as HQ1.
      pose proof (cv_isty _ _ _ _ c2 (nTy_isty _ _ _ NP2)) as HP2.
      pose proof (cv_isty _ _ _ _ c2 (nTy_isty _ _ _ NQ2)) as HQ2.
      pose proof (isty_sum_c _ _ _ _ Hsk HP1 HQ1) as Hsum1.
      pose proof (isty_sum_c _ _ _ _ Hsk HP2 HQ2) as Hsum2.
      assert (Esum : tyeq D (tsum k P1 Q1) (tsum k P2 Q2) k).
      { eapply tyeq_lower_c; [exact Hp | | exact Hsum1 | exact Hsum2 | exact Etp]. exact (kle_samecls _ _ Hkle). }
      (* the motive *)
      pose proof (nfT_ctx _ _ _ _ _ _ _ NC2' Hp Hsum1 Esum) as NC2''.
      pose proof (nfT_sound _ _ _ _ _ (hp_var _ _ _ Hp) NC1' NC2'') as EC.
      (* the branches *)
      pose proof (PairW_ext _ _ _ _ _ _ P NP1 NP2 EP) as Pl.
      pose proof (PairW_ext _ _ _ _ _ _ P NQ1 NQ2 EQ) as Pr.
      pose proof (sinl_tyeq _ _ _ _ _ _ _ Hp Hsk HP1 HQ1 EC) as El.
      pose proof (sinr_tyeq _ _ _ _ _ _ _ Hp Hsk HP1 HQ1 EC) as Er.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ Nl2 Hp HP1 EP) as Nl2'.
      pose proof (nfC_conv _ _ _ _ _ _ Nl2' (hp_var _ _ _ Hp) (tyeq_sym _ _ _ _ El)) as Nl2''.
      pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) Nl1 Nl2'') as Elt.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ Nr2 Hp HQ1 EQ) as Nr2'.
      pose proof (nfC_conv _ _ _ _ _ _ Nr2' (hp_var _ _ _ Hp) (tyeq_sym _ _ _ _ Er)) as Nr2''.
      pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) Nr1 Nr2'') as Ert.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ Pl) ETL) as ETL1.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ Pl) ETL2) as ETL2'.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ Pr) ETR) as ETR1.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ Pr) ETR2) as ETR2'.
      assert (Sl : simL (evar P1 k :: D) l1 TL1 l2 TL2 kC).
      { apply (IHnf l1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nl Nl2x Pl NTL NTL2).
        - eapply tyeq_trans; [apply tyeq_sym; exact ETL1 |]. eapply tyeq_trans; [exact El | exact ETL2'].
        - exact (eq_conv _ _ _ _ _ _ Elt ETL1). }
      assert (Sr : simL (evar Q1 k :: D) r1 TR1 r2 TR2 kC).
      { apply (IHnf r1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nr Nr2x Pr NTR NTR2).
        - eapply tyeq_trans; [apply tyeq_sym; exact ETR1 |]. eapply tyeq_trans; [exact Er | exact ETR2'].
        - exact (eq_conv _ _ _ _ _ _ Ert ETR1). }
      (* the scrutinees *)
      destruct (ne_agree _ _ _ _ Nm Hkn0 _ _ _ _ Hp c1 Mm1) as [-> Em1].
      pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (samecls_sym _ _ (kle_samecls _ _ Hkle)) (ne_tmeq _ _ _ _ _ _ _ _ Hp Mm1 Mm2)
                    (tyeqk_of _ _ _ _ _ (samecls_refl _) Em1) Hsum1) as Em.
      split; [eapply simNe_case; [exact Sm | exact EP | exact EQ | exact EC | exact Sl | exact Sr
                                  | exact ETL1 | exact ETL2' | exact ETR1 | exact ETR2'
                                  | exact (cv_tyeq _ _ _ _ _ c1 ETC) | exact (cv_tyeq _ _ _ _ _ c2 ETC2)] |
              split; [reflexivity |]].
      eapply tyeq_trans; [apply tyeq_sym; exact (cv_tyeq _ _ _ _ _ c1 ETC) |].
      eapply tyeq_trans; [| exact (cv_tyeq _ _ _ _ _ c2 ETC2)].
      exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp EC Em).
    - (* J *)
      destruct (nfneC_J_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M1 M2)
        as (X2 & B2 & d2 & a2 & b2 & e2 & ve & vB & vd & Te1 & ke1 & Te2 & ke2 & -> & Me1 & Me2
            & NB1' & NB2' & Nd1 & Nd2).
      assert (Ek : kn2 = kB) by (inversion Hn2; reflexivity). subst kn2.
      inversion Hn2 as [| | | | | ? kn02 ? ? ? ? ? ? ? ? TD2 TR2 Nm2 NB2x NTD2 ETD2 Nd2x NTR2 ETR2 Ty2 | |]; subst.
      pose proof (ne_rel_head_id _ _ _ _ _ _ _ Nm) as Hkn0.
      pose proof (ne_rel_head_id _ _ _ _ _ _ _ Nm2) as Hkn02.
      destruct (IHne e1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ _ _ _ _ _ _ Nm Hkn0 Nm2 Hkn02 P Me1 Me2)
        as (Se & <- & Etp).
      destruct (id_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hkn0 Etp) as (_ & EX & Ea & Eb).
      destruct (nTy_id_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm NC1)) as (NX1 & Na1 & Nb1).
      destruct (nTy_id_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm2 NC2)) as (NX2 & Na2 & Nb2).
      pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NX1)) as HX1.
      pose proof (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na1 Na2 P NX1 NX2 EX Ea) as Sa.
      pose proof (IHnf b1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nb1 Nb2 P NX1 NX2 EX Eb) as Sb.
      (* the motive *)
      pose proof (nfT_Jctx _ _ _ _ _ _ _ Hp NB2' HX1 EX) as NB2''.
      assert (HpJ : haspred (Jctx D X1 kA)) by (unfold Jctx; repeat apply hp_var; exact Hp).
      pose proof (nfT_sound _ _ _ _ _ HpJ NB1' NB2'') as EB.
      (* the branch *)
      pose proof (PairW_ext _ _ _ _ _ _ P NX1 NX2 EX) as Pd.
      pose proof (reflinst_tyeq _ _ _ _ _ _ Hp HX1 EB) as Ed.
      pose proof (nfC_ctx _ _ _ _ _ _ _ _ Nd2 Hp HX1 EX) as Nd2'.
      pose proof (nfC_conv _ _ _ _ _ _ Nd2' (hp_var _ _ _ Hp) (tyeq_sym _ _ _ _ Ed)) as Nd2''.
      pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) Nd1 Nd2'') as Edt.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ Pd) ETD) as ETD1.
      pose proof (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ Pd) ETD2) as ETD2'.
      assert (Sd : simL (evar X1 kA :: D) d1 TD1 d2 TD2 kB).
      { apply (IHnf d1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nd Nd2x Pd NTD NTD2).
        - eapply tyeq_trans; [apply tyeq_sym; exact ETD1 |]. eapply tyeq_trans; [exact Ed | exact ETD2'].
        - exact (eq_conv _ _ _ _ _ _ Edt ETD1). }
      (* the scrutinees *)
      destruct (ne_agree _ _ _ _ Nm Hkn0 _ _ _ _ Hp c1 Me1) as [-> Em1].
      pose proof (isty_id_c _ _ _ _ _ HX1 (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1))
                    (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Nb1))) as HId.
      assert (Scl : samecls kn0 (kT (lvl kA))) by (destruct kn0; cbn in *; tauto).
      pose proof (tmeq_tyeqk _ _ _ _ _ _ _ Scl (ne_tmeq _ _ _ _ _ _ _ _ Hp Me1 Me2)
                    (tyeqk_of _ _ _ _ _ (samecls_refl _) Em1) HId) as Ee.
      split; [eapply simNe_J; [exact Se | exact EX | exact EB | exact Sa | exact Sb | exact Sd | exact ETD1 | exact ETD2'
                       | exact (cv_tyeq _ _ _ _ _ c1 ETR) | exact (cv_tyeq _ _ _ _ _ c2 ETR2)] |
              split; [reflexivity |]].
      eapply tyeq_trans; [apply tyeq_sym; exact (cv_tyeq _ _ _ _ _ c1 ETR) |].
      eapply tyeq_trans; [| exact (cv_tyeq _ _ _ _ _ c2 ETR2)].
      exact (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HX1 EB Ea Eb Ee).
    - (* exfalso *)
      destruct (nfneC_exfalso_pair _ _ _ _ _ _ _ _ _ _ M1 M2) as (B2 & a2 & vB & -> & NB1' & NB2').
      inversion Hn2; subst.
      pose proof (nfT_sound _ _ _ _ _ Hp NB1' NB2') as EB.
      split; [exact (simNe_exfalso _ _ _ _ _ _ EB) | split; [reflexivity | exact EB]].
    - (* letbox *) destruct Hk1. }
  split; [exact Hne |].
  intros v1 Hs G1 A1 k G2 v2 A2 D H1 H2 P HA1 HA2 EA E.
  pw_facts P.
  destruct (kind_cases k) as [-> | Hk]; [apply simL_prf |].
  destruct (complete_c _ _ _ _ _ Hp E) as (w & W1 & W2).
  pose proof (hd_nfC _ _ _ _ _ _ _ H1 Hk HA1 W1) as Hd1.
  pose proof (hd_nfC _ _ _ _ _ _ _ H2 Hk HA2 (nfC_conv _ _ _ _ _ _ W2 Hp EA)) as Hd2.
  assert (Hd : hd v1 = hd v2) by congruence. clear Hd1 Hd2.
  pose proof (PairW_n1 _ _ _ P) as Hn1. pose proof (PairW_n2 _ _ _ P) as Hn2.
  pose proof (cv_wf _ _ c1) as HwD.
  pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ H1)) as HwG1.
  pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ H2)) as HwG2.
  revert Hs HA1 EA E W1 W2 Hd Hk HwG1. destruct H1 as
    [ G1 k0 k1' k Hl1 Hl2 Ty
    | G1 k1' k kA kB F1 B1 Hl1 Hl2 NF1 NB1 Ty
    | G1 k1' k kA kB F1 B1 Hl1 Hl2 NF1 NB1 Ty
    | G1 k1' k k0 P1 Q1 Hsk Hl1 Hl2 NP1 NQ1 Ty
    | G1 k1' k kA X1 a1 b1 Hl1 Hl2 NX1 Na1 Nb1 Ty
    | G1 k1' k Hl1 Hl2 Ty
    | G1 k1' k Hl1 Hl2 Ty
    | G1 k1' k Hl1 Hl2 Ty
    | G1 k1' k k0 X1 Hl1 Hl2 NX1 Ty
    | G1 k kA kB F1 B1 X1 b1 Nb1 Ty
    | G1 k kA kB F1 B1 a1 b1 TB1 Na1 NTB1 ETB1 Nb1 Ty
    | G1 k Ty
    | G1 k Ty
    | G1 k k0 P1 Q1 a1 Na1 Ty
    | G1 k k0 P1 Q1 a1 Na1 Ty
    | G1 k kA X1 a1 b1 x1 Nx1 Ty
    | G1 k k0 X1 a1 Na1 Ty
    | G1 n1 T1 kn1 A1 k Nn1 Hb1 Cu1 Ty
    | G1 t1 A1 Hirr Ty ];
    intros Hs HA1 EA E W1 W2 Hd Hk HwG1;
    cbn [hd] in Hd.
  - (* sort *)
    destruct (hd_2 _ Hd) as (k0' & ->).
    pose proof (nfcC_sort_inv _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as ->.
    pose proof (nfcC_sort_inv _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as Ew.
    injection Ew as ->. apply simL_sort.
  - (* cpi *)
    destruct (hd_3 _ Hd) as (kA2 & kB2 & F2 & B2 & ->).
    destruct (nf_cpi_inv _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & NF2 & NB2).
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as (vF & vB & -> & MF1 & MB1).
    destruct (nfcC_pi_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as (vF' & vB' & Ew & MF2 & MB2).
    injection Ew as <- <- <- <-.
    pose proof (nfC_sound' _ _ _ _ _ _ Hp MF1 MF2) as EF.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NF1)) as HF1.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ MB2 Hp HF1 (tyeq_decode _ _ _ _ EF)) as MB2'.
    pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) MB1 MB2') as EB.
    pose proof (PairW_ext _ _ _ _ _ _ P NF1 NF2 (tyeq_decode _ _ _ _ EF)) as PB.
    apply simL_cpi.
    + exact (IHnf F1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NF1 NF2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) EF).
    + exact (IHnf B1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NB1 NB2 PB
               (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB1)))
               (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB2)))
               (tyeq_refl_usort _ _ (cv_wf _ _ (PairW_c1 _ _ _ PB))) EB).
  - (* csig *)
    destruct (hd_15 _ Hd) as (kA2 & kB2 & F2 & B2 & ->).
    destruct (nf_csig_inv _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & NF2 & NB2).
    destruct (nfcC_sig_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as (vF & vB & -> & MF1 & MB1).
    destruct (nfcC_sig_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as (vF' & vB' & Ew & MF2 & MB2).
    injection Ew as <- <- <- <-.
    pose proof (nfC_sound' _ _ _ _ _ _ Hp MF1 MF2) as EF.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NF1)) as HF1.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ MB2 Hp HF1 (tyeq_decode _ _ _ _ EF)) as MB2'.
    pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) MB1 MB2') as EB.
    pose proof (PairW_ext _ _ _ _ _ _ P NF1 NF2 (tyeq_decode _ _ _ _ EF)) as PB.
    apply simL_csig.
    + exact (IHnf F1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NF1 NF2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) EF).
    + exact (IHnf B1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NB1 NB2 PB
               (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB1)))
               (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB2)))
               (tyeq_refl_usort _ _ (cv_wf _ _ (PairW_c1 _ _ _ PB))) EB).
  - (* csum *)
    destruct (hd_19 _ Hd) as (k02 & P2 & Q2 & ->).
    destruct (nf_csum_inv _ _ _ _ _ _ H2 Hk) as (k2' & -> & NP2 & NQ2).
    destruct (nfcC_sum_inv _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as (vP & vQ & -> & MP1 & MQ1).
    destruct (nfcC_sum_inv _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as (vP' & vQ' & Ew & MP2 & MQ2).
    injection Ew as <- <- <-.
    apply simL_csum.
    + exact (IHnf P1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NP1 NP2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) (nfC_sound' _ _ _ _ _ _ Hp MP1 MP2)).
    + exact (IHnf Q1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NQ1 NQ2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) (nfC_sound' _ _ _ _ _ _ Hp MQ1 MQ2)).
  - (* cid *)
    destruct (hd_10 _ Hd) as (kA2 & X2 & a2 & b2 & ->).
    destruct (nf_cid_inv _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & NX2 & Na2 & Nb2).
    destruct (nfcC_id_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as (vX & va & vb & -> & MX1 & Ma1 & Mb1).
    destruct (nfcC_id_inv _ _ _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as (vX' & va' & vb' & Ew & MX2 & Ma2 & Mb2).
    injection Ew as <- <- <- <-.
    pose proof (nfC_sound' _ _ _ _ _ _ Hp MX1 MX2) as EX.
    pose proof (tyeq_decode _ _ _ _ EX) as EXt.
    pose proof (nfC_conv _ _ _ _ _ _ Ma2 Hp (tyeq_sym _ _ _ _ EXt)) as Ma2'.
    pose proof (nfC_conv _ _ _ _ _ _ Mb2 Hp (tyeq_sym _ _ _ _ EXt)) as Mb2'.
    apply simL_cid.
    + exact (IHnf X1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NX1 NX2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) EX).
    + exact (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na1 Na2 P NX1 NX2 EXt (nfC_sound' _ _ _ _ _ _ Hp Ma1 Ma2')).
    + exact (IHnf b1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nb1 Nb2 P NX1 NX2 EXt (nfC_sound' _ _ _ _ _ _ Hp Mb1 Mb2')).
  - (* cunit *) rewrite (hd_6 _ Hd). apply simL_cunit.
  - (* cempty *) rewrite (hd_8 _ Hd). apply simL_cempty.
  - (* cunitT *) rewrite (hd_13 _ Hd). apply simL_cunitT.
  - (* cclosed *)
    destruct (hd_23 _ Hd) as (k02 & X2 & ->).
    destruct (nf_cclosed_inv _ _ _ _ _ H2 Hk) as (k2' & -> & NX2).
    destruct (nfcC_closed_inv _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W1 Hk Logic.I)) as (vX & -> & MX1).
    destruct (nfcC_closed_inv _ _ _ _ _ (nfC_code_inv2 _ _ _ _ _ W2 Hk Logic.I)) as (vX' & Ew & MX2).
    injection Ew as <- <-.
    apply simL_cclosed.
    exact (IHnf X1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ NX1 NX2 P (nTy_sort _ _ _ HwG1) (nTy_sort _ _ _ HwG2)
               (tyeq_refl_usort _ _ HwD) (nfC_sound' _ _ _ _ _ _ Hp MX1 MX2)).
  - (* lam *)
    destruct (hd_4 _ Hd) as (kB2 & X2 & b2 & ->).
    destruct (nf_lam_inv _ _ _ _ _ _ H2 Hk) as (kA2 & F2 & B2 & -> & Nb2 & Ty2).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk EA) as (<- & <- & EF & PW).
    destruct (nTy_pi_inv _ _ _ _ _ _ _ HA1) as [NF1 NB1].
    destruct (nTy_pi_inv _ _ _ _ _ _ _ HA2) as [NF2 NB2].
    destruct (nfC_pi_inv _ _ _ _ _ _ _ _ W1 Hk) as (vb & -> & V1).
    destruct (nfC_pi_inv _ _ _ _ _ _ _ _ W2 Hk) as (vb' & Ew & V2).
    injection Ew as <-.
    pose proof (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) V1 V2) as Eapp.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NF1)) as HF1.
    pose proof (cv_tyeq _ _ _ _ _ c1 (lam_ann _ _ _ _ _ _ _ _ _ Hn1 Ty)) as EX1.
    pose proof (cv_tyeq _ _ _ _ _ c2 (lam_ann _ _ _ _ _ _ _ _ _ Hn2 Ty2)) as EX2.
    pose proof (PairW_ext _ _ _ _ _ _ P NF1 NF2 EF) as PB.
    pose proof (cv_typ _ _ _ _ _ (PairW_c1 _ _ _ PB) (nfLx_typ _ _ _ _ _ Nb1)) as Tb1.
    pose proof (cv_typ _ _ _ _ _ (PairW_c2 _ _ _ PB) (nfLx_typ _ _ _ _ _ Nb2)) as Tb2.
    pose proof (body_eq _ _ _ _ _ _ _ PW HF1 (tyeq_refl _ _ _ HF1)) as EB.
    pose proof (ty_conv _ _ _ _ _ Tb2 (tyeq_sym _ _ _ _ EB)) as Tb2'.
    pose proof (lam_beta_var _ _ _ _ _ _ _ HF1 EX1 Tb1) as Be1.
    pose proof (lam_beta_var _ _ _ _ _ _ _ HF1 (tyeq_trans _ _ _ _ _ EX2 (tyeq_sym _ _ _ _ EF)) Tb2') as Be2.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ Be1) (eq_trans _ _ _ _ _ _ Eapp Be2)) as Eb.
    apply simL_lam.
    + exact (tyeq_trans _ _ _ _ _ EX1 (tyeq_trans _ _ _ _ _ EF (tyeq_sym _ _ _ _ EX2))).
    + exact (IHnf b1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nb1 Nb2 PB NB1 NB2 EB Eb).
  - (* pair *)
    destruct (hd_16 _ Hd) as (kA2 & kB2 & a2 & b2 & ->).
    destruct (nf_pair_inv _ _ _ _ _ _ _ H2 Hk) as (F2 & B2 & TB2 & -> & Na2 & NTB2 & ETB2 & Nb2).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk EA) as (<- & <- & EF & PW).
    destruct (nTy_sig_inv _ _ _ _ _ _ _ HA1) as [NF1 NB1].
    destruct (nfC_sig_inv _ _ _ _ _ _ _ _ W1 Hk) as (w1 & w2 & -> & V1a & V1b).
    destruct (nfC_sig_inv _ _ _ _ _ _ _ _ W2 Hk) as (w1' & w2' & Ew & V2a & V2b).
    injection Ew as <- <-.
    pose proof (nfC_sound' _ _ _ _ _ _ Hp V1a V2a) as Efst.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ NF1)) as HF1.
    pose proof (cv_isty _ _ _ _ (cv_ext _ _ _ _ _ c1 HF1 (tyeq_refl _ _ _ HF1)) (nTy_isty _ _ _ NB1)) as HB1.
    pose proof (nfC_conv _ _ _ _ _ _ V2b Hp
                  (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB1) (eq_sym _ _ _ _ _ Efst))) as V2b'.
    pose proof (nfC_sound' _ _ _ _ _ _ Hp V1b V2b') as Esnd.
    pose proof (cv_tyeq _ _ _ _ _ c1 ETB1) as ETB1'.
    pose proof (cv_tyeq _ _ _ _ _ c2 ETB2) as ETB2'.
    pose proof (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1)) as Ta1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Nb1)) (tyeq_sym _ _ _ _ ETB1')) as Tb1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ Na2)) (tyeq_sym _ _ _ _ EF)) as Ta2.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ Nb2))
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETB2') (tyeq_sym _ _ _ _ (body_at _ _ _ _ _ _ _ PW Ta2)))) as Tb2.
    pose proof (sig_beta1 _ _ _ _ _ _ _ HF1 HB1 Ta1 Tb1) as B1a.
    pose proof (sig_beta1 _ _ _ _ _ _ _ HF1 HB1 Ta2 Tb2) as B2a.
    pose proof (sig_beta2 _ _ _ _ _ _ _ HF1 HB1 Ta1 Tb1) as B1b.
    pose proof (sig_beta2 _ _ _ _ _ _ _ HF1 HB1 Ta2 Tb2) as B2b.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1a) (eq_trans _ _ _ _ _ _ Efst B2a)) as Ea.
    pose proof (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB1) B1a) as Ei1.
    pose proof (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB1) (eq_sym _ _ _ _ _ Ea)) as Ei2.
    pose proof (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1b)
                  (eq_trans _ _ _ _ _ _ (eq_conv _ _ _ _ _ _ Esnd Ei1) (eq_conv _ _ _ _ _ _ B2b Ei2))) as Eb.
    apply (simL_pair _ _ _ _ _ _ _ _ _ _ _ TB1 TB2); [| | exact ETB1' | exact ETB2'].
    + exact (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na1 Na2 P NF1 (proj1 (nTy_sig_inv _ _ _ _ _ _ _ HA2)) EF Ea).
    + apply (IHnf b1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nb1 Nb2 P NTB1 NTB2).
      * eapply tyeq_trans; [apply tyeq_sym; exact ETB1' |]. eapply tyeq_trans; [| exact ETB2'].
        apply (inst_tyeq_c _ F1 kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW HF1 (tyeq_refl _ _ _ HF1)) | exact Ea].
      * exact (eq_conv _ _ _ _ _ _ Eb ETB1').
  - (* starT *) rewrite (hd_14 _ Hd). apply simL_starT.
  - (* star *) destruct (nfC_unit_inv _ _ _ _ W1 Hk).
  - (* inl *)
    destruct (hd_20 _ Hd) as (k02 & a2 & ->).
    destruct (nf_inl_inv _ _ _ _ _ H2 Hk) as (P2 & Q2 & -> & Na2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk EA) as (<- & EP & EQ).
    destruct (nfC_inl_inv _ _ _ _ _ _ _ _ W1 Hk) as (wa & -> & _ & V1).
    destruct (nfC_inl_inv _ _ _ _ _ _ _ _ W2 Hk) as (wa' & Ew & _ & V2).
    injection Ew as <-.
    apply simL_inl.
    exact (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na1 Na2 P (proj1 (nTy_sum_inv _ _ _ _ _ _ HA1))
             (proj1 (nTy_sum_inv _ _ _ _ _ _ HA2)) EP (nfC_sound' _ _ _ _ _ _ Hp V1 V2)).
  - (* inr *)
    destruct (hd_21 _ Hd) as (k02 & a2 & ->).
    destruct (nf_inr_inv _ _ _ _ _ H2 Hk) as (P2 & Q2 & -> & Na2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk EA) as (<- & EP & EQ).
    destruct (nfC_inr_inv _ _ _ _ _ _ _ _ W1 Hk) as (wa & -> & _ & V1).
    destruct (nfC_inr_inv _ _ _ _ _ _ _ _ W2 Hk) as (wa' & Ew & _ & V2).
    injection Ew as <-.
    apply simL_inr.
    exact (IHnf a1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Na1 Na2 P (proj2 (nTy_sum_inv _ _ _ _ _ _ HA1))
             (proj2 (nTy_sum_inv _ _ _ _ _ _ HA2)) EQ (nfC_sound' _ _ _ _ _ _ Hp V1 V2)).
  - (* refl *)
    destruct (hd_11 _ Hd) as (kA2 & x2 & ->).
    destruct (nf_refl_inv _ _ _ _ _ H2 Hk) as (X2 & a2 & b2 & -> & Nx2).
    destruct (id_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk EA) as (<- & EX & _ & _).
    destruct (nfC_refl_inv _ _ _ _ _ _ _ _ _ W1 Hk) as (wx & -> & _ & V1).
    destruct (nfC_refl_inv _ _ _ _ _ _ _ _ _ W2 Hk) as (wx' & Ew & _ & V2).
    injection Ew as <-.
    apply simL_refl.
    exact (IHnf x1 ltac:(cbn in Hs; lia) _ _ _ _ _ _ _ Nx1 Nx2 P (proj1 (nTy_id_inv _ _ _ _ _ _ _ HA1))
             (proj1 (nTy_id_inv _ _ _ _ _ _ _ HA2)) EX (nfC_sound' _ _ _ _ _ _ Hp V1 V2)).
  - (* cbox *) destruct (nfC_closed_inv _ _ _ _ _ _ W1 Hk).
  - (* ne *)
    destruct Cu1 as [Scl1 _].
    assert (Hkn1 : notP kn1) by (destruct kn1, k; cbn in *; tauto).
    pose proof (neLx_hd _ _ _ _ _ Nn1) as Hh1.
    assert (Hc2 : ~ canonical v2) by (apply noncanon_hd; rewrite <- Hd; exact Hh1).
    destruct (nf_ne_inv _ _ _ _ H2 Hk Hc2) as (T2 & kn2 & Nn2 & Cu2 & Hb2).
    destruct Cu2 as [Scl2 _].
    assert (Hkn2 : notP kn2) by (destruct kn2, k; cbn in *; tauto).
    pose proof (nTy_whnf _ _ _ _ HA1) as HwA1.
    assert (HsA1 : match A1 with tpi _ _ _ _ | tsig _ _ _ _ | tunitT => False | _ => True end)
      by (destruct A1; cbn in *; tauto).
    destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ Nn1 Hkn1) HwA1 HsA1 W1 Hk) as (T1' & k1' & M1).
    destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ Nn2 Hkn2) HwA1 HsA1 W2 Hk) as (T2' & k2' & M2).
    destruct (Hne n1 Hs _ _ _ _ _ _ _ _ _ _ _ _ _ Nn1 Hkn1 Nn2 Hkn2 P M1 M2) as (Sn & _ & _).
    exact (simL_ne _ _ _ _ _ _ _ _ Sn).
  - (* prf *) contradiction.
Qed.

(** ** Completeness: the statements *)

(** In a [¶]-world, for a pair of worlds. *)
Theorem simL_complete G1 G2 D v1 v2 A1 A2 k : PairW D G1 G2 ->
  nf G1 v1 A1 k -> nf G2 v2 A2 k -> nTy G1 A1 k -> nTy G2 A2 k ->
  tyeq D A1 A2 k -> tmeq D v1 v2 A1 k -> simL D v1 A1 v2 A2 k.
Proof.
  intros P H1 H2 HA1 HA2 EA E.
  exact (proj2 (sim_main (tsize v1)) v1 (le_n _) _ _ _ _ _ _ _ H1 H2 P HA1 HA2 EA E).
Qed.

(** Neutrals with one layer-C normal form: same skeleton, and inferred
    types equal under [¶] (for [J] and [case], the instances of the two
    motives, which may differ in propositions in type positions). *)
Theorem simNe_complete_nf G1 G2 D n1 n2 T1 T2 kn1 kn2 w T1' T2' k1' k2' : PairW D G1 G2 ->
  ne G1 n1 T1 kn1 -> notP kn1 -> ne G2 n2 T2 kn2 -> notP kn2 ->
  nfneC D n1 w T1' k1' -> nfneC D n2 w T2' k2' ->
  simNe D n1 T1 n2 T2 /\ kn1 = kn2 /\ tyeq D T1 T2 kn1.
Proof.
  intros P N1 K1 N2 K2 M1 M2.
  exact (proj1 (sim_main (tsize n1)) n1 (le_n _) _ _ _ _ _ _ _ _ _ _ _ _ _ N1 K1 N2 K2 P M1 M2).
Qed.

(** Neutrals equal in [Δ] at the inferred type of the first, when it is
    not a [Π], [Σ] or [𝟏] (at those types neutrals are not η-long normal
    forms; the switch [nfLx_ne] only occurs at base types). *)
Theorem simNe_complete G1 G2 D n1 n2 T1 T2 kn1 kn2 : PairW D G1 G2 ->
  ne G1 n1 T1 kn1 -> notP kn1 -> ne G2 n2 T2 kn2 -> notP kn2 ->
  match T1 with tpi _ _ _ _ | tsig _ _ _ _ | tunitT => False | _ => True end ->
  tmeq D n1 n2 T1 kn1 -> simNe D n1 T1 n2 T2 /\ kn1 = kn2 /\ tyeq D T1 T2 kn1.
Proof.
  intros P N1 K1 N2 K2 HT E. pose proof (PairW_hp _ _ _ P) as Hp.
  destruct (complete_c _ _ _ _ _ Hp E) as (w & W1 & W2).
  pose proof (nTy_whnf _ _ _ _ (neLx_nTy _ _ _ _ _ N1 (PairW_N1 _ _ _ P))) as Hw.
  destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ N1 K1) Hw HT W1 K1) as (T1' & k1' & M1).
  destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ N2 K2) Hw HT W2 K1) as (T2' & k2' & M2).
  exact (simNe_complete_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ P N1 K1 N2 K2 M1 M2).
Qed.

(** ** At phase 0 *)

Lemma PairW_init G : ~ haspred G -> nctxS irrP G -> wf G -> PairW (erestr :: G) G G.
Proof.
  intros Hn N Hw. pose proof (cv_restr _ Hw) as c.
  refine (conj (hp_here _) (conj c (conj c (conj Hn (conj Hn (conj N N)))))).
Qed.

(** Two normal forms at phase-0-equal normal types, equal at phase 0:
    same skeleton, with annotations equal as types under [¶]. *)
Theorem simL_complete0 G v1 v2 A1 A2 k : ~ haspred G -> nctxS irrP G ->
  nTy G A1 k -> nTy G A2 k -> tyeq G A1 A2 k ->
  nf G v1 A1 k -> nf G v2 A2 k -> tmeq G v1 v2 A1 k -> simL (erestr :: G) v1 A1 v2 A2 k.
Proof.
  intros Hn N HA1 HA2 EA H1 H2 E.
  apply (simL_complete G G); try assumption.
  - exact (PairW_init _ Hn N (tyeq_wf _ _ _ _ EA)).
  - apply tyeq_wkr; exact EA.
  - apply eq_wkr; exact E.
Qed.

Corollary simL_complete0_one G v1 v2 A k : ~ haspred G -> nctxS irrP G -> nTy G A k ->
  nf G v1 A k -> nf G v2 A k -> tmeq G v1 v2 A k -> simL (erestr :: G) v1 A v2 A k.
Proof.
  intros Hn N HA H1 H2 E. apply simL_complete0; try assumption.
  apply tyeq_refl, nTy_isty, HA.
Qed.

(** The inferred types of two neutrals used at one type are equal at phase
    0 when they are equal under [¶] (the only gap is cumulativity of
    universes, closed by injectivity of sorts under [¶]). *)
Lemma tyeqk_wkr G A B k : tyeqk G A B k -> tyeqk (erestr :: G) A B k.
Proof. intros [j E]. exists j. apply tyeq_wkr; exact E. Qed.

Lemma univ_level_eq D T1 T2 i j kn : haspred D -> notP kn ->
  tyeqk D T1 (tsort (kT i)) kn -> tyeqk D T2 (tsort (kT j)) kn -> tyeqk D T1 T2 kn -> i = j.
Proof.
  intros Hp Hk E1 E2 E.
  assert (Eij : tyeqk D (tsort (kT i)) (tsort (kT j)) kn).
  { eapply tyeqk_trans; [apply tyeqk_sym, E1 |]. eapply tyeqk_trans; [exact E | exact E2]. }
  destruct Eij as [l El].
  pose proof (sort_tyeq_inv _ _ _ _ Hp (notP_kcls _ _ Hk) El) as Eq. injection Eq; auto.
Qed.

Lemma cumL_pair_eq0 G T1 T2 A kn k : notP kn ->
  cumL G T1 A kn k -> cumL G T2 A kn k -> tyeqk (erestr :: G) T1 T2 kn -> tyeqk G T1 T2 kn.
Proof.
  intros Hk [S1 C1] [S2 C2] E. pose proof (hp_here G) as Hp.
  assert (Sc : forall l, samecls kn (kT l)) by (intros l; destruct kn; cbn in *; tauto).
  destruct C1 as [E1 | (i & j & Hij & E1 & E1')]; destruct C2 as [E2 | (i' & j' & Hij' & E2 & E2')].
  - exact (tyeqk_trans _ _ _ _ _ E1 (tyeqk_sym _ _ _ _ E2)).
  - assert (E1u : tyeqk G T1 (tsort (kT j')) kn).
    { eapply tyeqk_trans; [exact E1 | apply tyeqk_sym, (tyeqk_of _ _ _ _ _ (Sc _) E2')]. }
    pose proof (tyeqk_of _ _ _ _ _ (Sc _) E2) as E2u.
    assert (j' = i') as <-.
    { exact (univ_level_eq _ _ _ _ _ _ Hp Hk (tyeqk_wkr _ _ _ _ E1u) (tyeqk_wkr _ _ _ _ E2u) E). }
    exact (tyeqk_trans _ _ _ _ _ E1u (tyeqk_sym _ _ _ _ E2u)).
  - assert (E2u : tyeqk G T2 (tsort (kT j)) kn).
    { eapply tyeqk_trans; [exact E2 | apply tyeqk_sym, (tyeqk_of _ _ _ _ _ (Sc _) E1')]. }
    pose proof (tyeqk_of _ _ _ _ _ (Sc _) E1) as E1u.
    assert (i = j) as <-.
    { exact (univ_level_eq _ _ _ _ _ _ Hp Hk (tyeqk_wkr _ _ _ _ E1u) (tyeqk_wkr _ _ _ _ E2u) E). }
    exact (tyeqk_trans _ _ _ _ _ E1u (tyeqk_sym _ _ _ _ E2u)).
  - pose proof (tyeqk_of _ _ _ _ _ (Sc _) E1) as E1u.
    pose proof (tyeqk_of _ _ _ _ _ (Sc _) E2) as E2u.
    assert (i = i') as <-.
    { exact (univ_level_eq _ _ _ _ _ _ Hp Hk (tyeqk_wkr _ _ _ _ E1u) (tyeqk_wkr _ _ _ _ E2u) E). }
    exact (tyeqk_trans _ _ _ _ _ E1u (tyeqk_sym _ _ _ _ E2u)).
Qed.

(** The neutral version at phase 0: two neutral normal forms at one
    normal base type, equal at phase 0, have one skeleton; their inferred
    types are equal at phase 0 (in the class of their sort), and
    [Γ, ¶]-equal at their sort. *)
Theorem simNe_complete0 G n1 n2 T1 T2 kn1 kn2 A k : ~ haspred G -> nctxS irrP G -> notP k ->
  nTy G A k -> RDNfL.baseL A ->
  ne G n1 T1 kn1 -> cumL G T1 A kn1 k -> ne G n2 T2 kn2 -> cumL G T2 A kn2 k ->
  tmeq G n1 n2 A k ->
  simNe (erestr :: G) n1 T1 n2 T2 /\ kn1 = kn2 /\ tyeq (erestr :: G) T1 T2 kn1 /\ tyeqk G T1 T2 kn1.
Proof.
  intros Hn N Hk HA Hb N1 C1 N2 C2 E.
  assert (K1 : notP kn1) by (destruct C1 as [S _]; destruct kn1, k; cbn in *; tauto).
  assert (K2 : notP kn2) by (destruct C2 as [S _]; destruct kn2, k; cbn in *; tauto).
  pose proof (PairW_init _ Hn N (tmeq_wf _ _ _ _ _ E)) as P.
  destruct (complete_c _ _ _ _ _ (hp_here _) (eq_wkr _ _ _ _ _ E)) as (w & W1 & W2).
  pose proof (nTy_whnf _ _ _ _ HA) as Hw.
  assert (HT : match A with tpi _ _ _ _ | tsig _ _ _ _ | tunitT => False | _ => True end)
    by (destruct A; cbn in *; tauto).
  destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ N1 K1) Hw HT W1 Hk) as (T1' & k1' & M1).
  destruct (nfC_ne_inv _ _ _ _ _ (neLx_neutral _ _ _ _ _ N2 K2) Hw HT W2 Hk) as (T2' & k2' & M2).
  destruct (simNe_complete_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ P N1 K1 N2 K2 M1 M2) as (S & <- & ET).
  split; [exact S | split; [reflexivity | split; [exact ET |]]].
  exact (cumL_pair_eq0 _ _ _ _ _ _ K1 C1 C2 (tyeqk_of _ _ _ _ _ (samecls_refl _) ET)).
Qed.

End Sim.
