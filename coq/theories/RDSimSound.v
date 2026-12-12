(** * Strand B2: soundness of the skeleton relation.

    [simL] implies equality in the [¶]-world, by congruence (and [η] for
    [λ]); at phase 0, for normal forms at phase-0-equal types, it implies
    phase-0 equality ([eq_contracted_adm]). Together with [RDSim.v]:
    at phase 0, two normal forms at one normal type (in a ¶-free normal
    context) are equal iff they are [simL]-related in [Γ, ¶]
    ([simL_iff0]).

    The type indices of the relation are pinned down only up to equality
    in [Δ] (they are those of the clauses, e.g. a normal form of [B[a]]
    for the second component of a pair); the soundness statement is
    therefore stated for normal-form derivations at types equal in [Δ] to
    the indices. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReReflect NEInv
  Presup CTy CNf CNfAux CNfDet CNfRen CNfSound CNfSoundMain CComplete Decide RDN0Inj
  RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDSimBase RDSim.

Lemma kle_kleq k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

(** ** Cumulative use of an inferred type, in a [¶]-world *)

Lemma cv_cumL D G T A kn k : cv D G -> cumL G T A kn k -> cumL D T A kn k.
Proof.
  intros c [S [E | (i & j & Hij & E1 & E2)]]; split; [exact S | left; exact (cv_tyeqk _ _ _ _ _ c E) | exact S |].
  right. exists i, j. split; [exact Hij | split; apply (cv_tyeq _ _ _ _ _ c); assumption].
Qed.

Lemma cumL_tmeq D T A kn k n1 n2 : notP k -> cumL D T A kn k -> tmeq D n1 n2 T kn -> isty D A k ->
  tmeq D n1 n2 A k.
Proof.
  intros Hk [S [E | (i & j & Hij & E1 & E2)]] En HA.
  - exact (tmeq_tyeqk _ _ _ _ _ _ _ S En E HA).
  - assert (Sc : forall l, samecls kn (kT l)) by (intros l; destruct kn, k; cbn in *; tauto).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (Sc _) En (tyeqk_of _ _ _ _ _ (Sc _) E1)
                  (isty_univ _ _ (tyeq_wf _ _ _ _ E1))) as Ei.
    pose proof (code_up _ _ _ (kT i) (kT j) Hij Ei) as Ej.
    assert (Sk : samecls (kT (S j)) k) by (destruct k; cbn in *; tauto).
    exact (tmeq_tyeqk _ _ _ _ _ _ _ Sk Ej (tyeqk_of _ _ _ _ _ (samecls_refl _) E2) HA).
Qed.

Lemma simNe_noncanon D n1 T1 n2 T2 : simNe D n1 T1 n2 T2 -> ~ canonical n1 /\ ~ canonical n2.
Proof. destruct 1; cbn; tauto. Qed.

(** ** Pairs of worlds, extended up to conversion *)

Section Sound.
Variable irrP : Prop.

Notation nf := (nfLx irrP).
Notation ne := (neLx irrP).
Notation nTy := (nTy irrP).
Notation PairW := (PairW irrP).

Lemma PairW_ext' D G1 G2 A0 A1 A2 k : PairW D G1 G2 -> isty D A0 k -> tyeq D A0 A1 k -> tyeq D A0 A2 k ->
  nTy G1 A1 k -> nTy G2 A2 k -> PairW (evar A0 k :: D) (evar A1 k :: G1) (evar A2 k :: G2).
Proof.
  intros (Hp & c1 & c2 & n1 & n2 & N1 & N2) HA E1 E2 H1 H2.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - apply hp_var; exact Hp.
  - apply cv_ext; [exact c1 | exact HA | exact E1].
  - apply cv_ext; [exact c2 | exact HA | exact E2].
  - intros H; apply n1; inversion H; assumption.
  - intros H; apply n2; inversion H; assumption.
  - constructor; assumption.
  - constructor; assumption.
Qed.

(** Inversion of normal codes, with their sorts. *)
Ltac nfinv := intros H Hk; inversion H; subst;
  try (match goal with N : neLx _ _ _ _ _ |- _ => inversion N end);
  try contradiction; eauto 12.

Lemma nf_code_sort G c A k : nf G c A k -> notP k -> whnf phc c -> canonical c ->
  match c with tlam _ _ _ | tpair _ _ _ _ | tstarT | tstar | tinl _ _ | tinr _ _ | trefl _ _ | tcbox _ => False
             | _ => True end ->
  exists k', A = tsort k' /\ kle (usort k') k.
Proof. intros H Hk Hw Hc Hn. inversion H; subst; cbn in *; try contradiction; eauto. Qed.

Lemma nf_cpi_sort G kA kB F B A k : nf G (tpi kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ kle (kpi kA kB) k' /\ kle (usort k') k.
Proof. nfinv. Qed.
Lemma nf_csig_sort G kA kB F B A k : nf G (tsig kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ kle (ksig kA kB) k' /\ kle (usort k') k.
Proof. nfinv. Qed.
Lemma nf_csum_sort G k0 P Q A k : nf G (tsum k0 P Q) A k -> notP k ->
  exists k', A = tsort k' /\ sumsort k0 /\ kle k0 k' /\ kle (usort k') k.
Proof. nfinv. Qed.
Lemma nf_cid_sort G kA X a b A k : nf G (tid kA X a b) A k -> notP k ->
  exists k', A = tsort k' /\ kle (kT (lvl kA)) k' /\ kle (usort k') k.
Proof. nfinv. Qed.
Lemma nf_cclosed_sort G k0 X A k : nf G (tclosed k0 X) A k -> notP k ->
  exists k', A = tsort k' /\ kle kP k' /\ kle (usort k') k.
Proof. nfinv. Qed.

(** A code equation at its own universe, moved to the recorded one. *)
Lemma code_to D X Y k0 k' k A : kle k0 k' -> kle (usort k') k -> tyeq D A (tsort k') k ->
  tmeq D X Y (tsort k0) (usort k0) -> tmeq D X Y A k.
Proof.
  intros H1 H2 E H. pose proof (code_up _ _ _ _ _ H1 H) as H'.
  pose proof (tmeq_kleq _ _ _ _ _ _ (kle_kleq _ _ H2) H') as H''.
  exact (eq_conv _ _ _ _ _ _ H'' (tyeq_sym _ _ _ _ E)).
Qed.

(** ** The soundness statements *)

Definition SoundL (D : ctx) (v1 A1 v2 A2 : tm) (k : kind) : Prop :=
  forall G1 G2 A1' A2', PairW D G1 G2 -> nf G1 v1 A1' k -> nf G2 v2 A2' k -> nTy G1 A1' k -> nTy G2 A2' k ->
  tyeq D A1 A1' k -> tyeq D A2 A2' k -> tyeq D A1 A2 k -> tmeq D v1 v2 A1 k.

Definition SoundNe (D : ctx) (n1 T1 n2 T2 : tm) : Prop :=
  forall G1 G2 U1 U2 kn1 kn2, PairW D G1 G2 -> ne G1 n1 U1 kn1 -> ne G2 n2 U2 kn2 -> notP kn1 -> notP kn2 ->
  kn1 = kn2 /\ tyeq D T1 U1 kn1 /\ tyeq D T2 U2 kn1 /\ tmeq D n1 n2 U1 kn1 /\ tyeq D U1 U2 kn1.

(** Proofs. *)
Lemma sound_prf D v1 A1 v2 A2 G1 G2 A1' A2' : PairW D G1 G2 -> nf G1 v1 A1' kP -> nf G2 v2 A2' kP ->
  tyeq D A1 A1' kP -> tyeq D A2 A2' kP -> tyeq D A1 A2 kP -> tmeq D v1 v2 A1 kP.
Proof.
  intros P H1 H2 E1 E2 E. pose proof (PairW_hp _ _ _ _ P) as Hp.
  apply prop_irr; [exact Hp | exact (tyeq_isty_l _ _ _ _ E1) | |].
  - eapply ty_conv; [exact (cv_typ _ _ _ _ _ (PairW_c1 _ _ _ _ P) (nfLx_typ _ _ _ _ _ H1)) | apply tyeq_sym; exact E1].
  - eapply ty_conv; [exact (cv_typ _ _ _ _ _ (PairW_c2 _ _ _ _ P) (nfLx_typ _ _ _ _ _ H2)) |].
    eapply tyeq_trans; [apply tyeq_sym; exact E2 | apply tyeq_sym; exact E].
Qed.

(** Reflexive cases. *)
Lemma sound_refl D v A1 A2 G1 G2 A1' A2' k : PairW D G1 G2 -> nf G1 v A1' k ->
  tyeq D A1 A1' k -> tmeq D v v A1 k.
Proof.
  intros P H1 E1. apply eq_refl'.
  eapply ty_conv; [exact (cv_typ _ _ _ _ _ (PairW_c1 _ _ _ _ P) (nfLx_typ _ _ _ _ _ H1)) | apply tyeq_sym; exact E1].
Qed.

Ltac start_sound := intros G1 G2 A1' A2' P H1 H2 HA1 HA2 E1 E2 E;
  pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
  pose proof (PairW_c2 _ _ _ _ P) as c2.

Theorem sim_sound :
  (forall D v1 A1 v2 A2 k, simL D v1 A1 v2 A2 k -> SoundL D v1 A1 v2 A2 k) /\
  (forall D n1 T1 n2 T2, simNe D n1 T1 n2 T2 -> SoundNe D n1 T1 n2 T2).
Proof.
  apply simL_ind2.
  - (* prf *) intros D v1 A1 v2 A2. start_sound. exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E).
  - (* sort *) intros D k0 A1 A2 k. start_sound. exact (sound_refl _ _ _ A2 _ _ _ A2' _ P H1 E1).
  - (* cpi *) admit.
  - (* csig *) admit.
  - (* csum *) admit.
  - (* cid *) admit.
  - (* cunit *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ A2 _ _ _ A2' _ P H1 E1).
  - (* cempty *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ A2 _ _ _ A2' _ P H1 E1).
  - (* cunitT *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ A2 _ _ _ A2' _ P H1 E1).
  - (* cclosed *) admit.
  - (* lam *) admit.
  - (* pair *) admit.
  - (* starT *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ A2 _ _ _ A2' _ P H1 E1).
  - (* inl *) admit.
  - (* inr *) admit.
  - (* refl *) admit.
  - (* ne *) admit.
  - (* var *) admit.
  - (* app *) admit.
  - (* fst *) admit.
  - (* snd *) admit.
  - (* case *) admit.
  - (* J *) admit.
  - (* exfalso *) admit.
Admitted.

End Sound.
