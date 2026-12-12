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
    for [λ]), and free otherwise (codes, neutrals).

    ** The results ([RDSim.v], [RDSimSound.v])

    - Completeness ([simL_complete], [simNe_complete]): two normal forms
      at normal types equal in [Δ], equal in [Δ], are [simL]-related; two
      relevant neutrals with the same layer-C normal form are
      [simNe]-related and their inferred types are equal in [Δ] (as types
      under [¶]). At phase 0 ([simL_complete0], [simNe_complete0]):
      [Δ = Γ, ¶].
    - Soundness ([RDSimSound.v]): [simL] implies equality in [Δ], and at
      phase 0, for normal forms at phase-0-equal types, phase-0
      equality. *)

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
| simNe_var D x T1 T2 : simNe D (tvar x) T1 (tvar x) T2
| simNe_app D kA kB m1 F1 B1 m2 F2 B2 a1 a2 T1 T2 :
    simNe D m1 (tpi kA kB F1 B1) m2 (tpi kA kB F2 B2) -> simL D a1 F1 a2 F2 kA ->
    simNe D (tapp kB m1 a1) T1 (tapp kB m2 a2) T2
| simNe_fst D kA kB m1 F1 B1 m2 F2 B2 :
    simNe D m1 (tsig kA kB F1 B1) m2 (tsig kA kB F2 B2) ->
    simNe D (tfst kA kB m1) F1 (tfst kA kB m2) F2
| simNe_snd D kA kB m1 F1 B1 m2 F2 B2 T1 T2 :
    simNe D m1 (tsig kA kB F1 B1) m2 (tsig kA kB F2 B2) ->
    simNe D (tsnd kA kB m1) T1 (tsnd kA kB m2) T2
| simNe_case D k kC P1 Q1 C1 l1 r1 m1 P2 Q2 C2 l2 r2 m2 TL1 TL2 TR1 TR2 T1 T2 :
    simNe D m1 (tsum k P1 Q1) m2 (tsum k P2 Q2) ->
    tyeq D P1 P2 k -> tyeq D Q1 Q2 k ->
    tyeq (evar (tsum k P1 Q1) k :: D) C1 C2 kC ->
    simL (evar P1 k :: D) l1 TL1 l2 TL2 kC ->
    simL (evar Q1 k :: D) r1 TR1 r2 TR2 kC ->
    simNe D (tcase k kC P1 Q1 C1 l1 r1 m1) T1 (tcase k kC P2 Q2 C2 l2 r2 m2) T2
| simNe_J D kA kB X1 B1 d1 a1 b1 e1 X2 B2 d2 a2 b2 e2 TD1 TD2 T1 T2 :
    simNe D e1 (tid kA X1 a1 b1) e2 (tid kA X2 a2 b2) ->
    tyeq D X1 X2 kA ->
    tyeq (Jctx D X1 kA) B1 B2 kB ->
    simL D a1 X1 a2 X2 kA -> simL D b1 X1 b2 X2 kA ->
    simL (evar X1 kA :: D) d1 TD1 d2 TD2 kB ->
    simNe D (tJ kA kB X1 B1 d1 a1 b1 e1) T1 (tJ kA kB X2 B2 d2 a2 b2 e2) T2
| simNe_exfalso D k B1 B2 a1 a2 T1 T2 :
    tyeq D B1 B2 k -> simNe D (texfalso k B1 a1) T1 (texfalso k B2 a2) T2.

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

Lemma tyeqk_notP D A B kn : notP kn -> tyeqk D A B kn -> exists k, notP k /\ samecls kn k /\ tyeq D A B k.
Proof. intros Hk [j E]. exists (kcls kn j). split; [exact (notP_kcls _ _ Hk) | split; [apply samecls_kcls | exact E]]. Qed.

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

Lemma PairW_sym D G1 G2 : PairW D G1 G2 -> PairW D G2 G1.
Proof. intros (a & b & c & d & e & f & g). repeat (split; [assumption|]). assumption. Qed.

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
    - (* var *) admit.
    - (* app *) admit.
    - (* fst *) admit.
    - (* snd *) admit.
    - (* case *) admit.
    - (* J *) admit.
    - (* exfalso *) admit.
    - (* letbox *) destruct Hk1. }
  split; [exact Hne |].
  admit.
Admitted.
End Sim.
