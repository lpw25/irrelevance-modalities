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
  intros c [Scl [E | (i & j & Hij & E1 & E2)]]; split; [exact Scl | left; exact (cv_tyeqk _ _ _ _ _ c E) | exact Scl |].
  right. exists i, j. split; [exact Hij | split; apply (cv_tyeq _ _ _ _ _ c); assumption].
Qed.

Lemma cumL_tmeq D T A kn k n1 n2 : notP k -> cumL D T A kn k -> tmeq D n1 n2 T kn -> isty D A k ->
  tmeq D n1 n2 A k.
Proof.
  intros Hk [Scl [E | (i & j & Hij & E1 & E2)]] En HA.
  - exact (tmeq_tyeqk _ _ _ _ _ _ _ Scl En E HA).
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

Lemma nf_cpi_sort G kA kB F B A k : nf G (tpi kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ kle (kpi kA kB) k' /\ kle (usort k') k /\
    nf G F (tsort kA) (usort kA) /\ nf (evar F kA :: G) B (tsort kB) (usort kB).
Proof. nfinv. Qed.
Lemma nf_csig_sort G kA kB F B A k : nf G (tsig kA kB F B) A k -> notP k ->
  exists k', A = tsort k' /\ kle (ksig kA kB) k' /\ kle (usort k') k /\
    nf G F (tsort kA) (usort kA) /\ nf (evar F kA :: G) B (tsort kB) (usort kB).
Proof. nfinv. Qed.
Lemma nf_csum_sort G k0 P Q A k : nf G (tsum k0 P Q) A k -> notP k ->
  exists k', A = tsort k' /\ sumsort k0 /\ kle k0 k' /\ kle (usort k') k /\
    nf G P (tsort k0) (usort k0) /\ nf G Q (tsort k0) (usort k0).
Proof. nfinv. Qed.
Lemma nf_cid_sort G kA X a b A k : nf G (tid kA X a b) A k -> notP k ->
  exists k', A = tsort k' /\ kle (kT (lvl kA)) k' /\ kle (usort k') k /\
    nf G X (tsort kA) (usort kA) /\ nf G a X kA /\ nf G b X kA.
Proof. nfinv. Qed.
Lemma nf_cclosed_sort G k0 X A k : nf G (tclosed k0 X) A k -> notP k ->
  exists k', A = tsort k' /\ kle kP k' /\ kle (usort k') k /\ nf G X (tsort k0) (usort k0).
Proof. nfinv. Qed.

(** Inversion of neutrals by head. *)
Ltac neinv := intros H; inversion H; subst; eauto 20.

Lemma ne_var_inv G x U kn : ne G (tvar x) U kn -> lookup G x U kn /\ wf G.
Proof. neinv. Qed.
Lemma ne_app_inv G kB m a U kn : ne G (tapp kB m a) U kn ->
  exists kn0 kA F B, kn = kB /\ ne G m (tpi kA kB F B) kn0 /\ nf G a F kA /\
    nf G U (tsort kB) (usort kB) /\ tyeq G (inst1 B a) U kB.
Proof. neinv. Qed.
Lemma ne_fst_inv G kA kB m U kn : ne G (tfst kA kB m) U kn -> exists kn0 B, kn = kA /\ ne G m (tsig kA kB U B) kn0.
Proof. neinv. Qed.
Lemma ne_snd_inv G kA kB m U kn : ne G (tsnd kA kB m) U kn ->
  exists kn0 F B, kn = kB /\ ne G m (tsig kA kB F B) kn0 /\ nf G U (tsort kB) (usort kB) /\
    tyeq G (inst1 B (tfst kA kB m)) U kB.
Proof. neinv. Qed.
Lemma ne_case_inv G k kC P Q C l r m U kn : ne G (tcase k kC P Q C l r m) U kn ->
  exists kn0 TL TR, kn = kC /\ ne G m (tsum k P Q) kn0 /\
    nf (evar P k :: G) TL (tsort kC) (usort kC) /\ tyeq (evar P k :: G) (subst (sinlI k) C) TL kC /\
    nf (evar P k :: G) l TL kC /\
    nf (evar Q k :: G) TR (tsort kC) (usort kC) /\ tyeq (evar Q k :: G) (subst (sinrI k) C) TR kC /\
    nf (evar Q k :: G) r TR kC /\ tyeq G (inst1 C m) U kC.
Proof. neinv. Qed.
Lemma ne_J_inv G kA kB X B d a b e U kn : ne G (tJ kA kB X B d a b e) U kn ->
  exists kn0 TD, kn = kB /\ ne G e (tid kA X a b) kn0 /\
    nf (evar X kA :: G) TD (tsort kB) (usort kB) /\ tyeq (evar X kA :: G) (reflinst kA B) TD kB /\
    nf (evar X kA :: G) d TD kB /\ tyeq G (inst3 B a b e) U kB.
Proof. neinv. Qed.
Lemma ne_exfalso_inv G k B a U kn : ne G (texfalso k B a) U kn -> U = B /\ kn = k /\ nf G a tempty kP.
Proof. neinv. Qed.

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
Lemma sound_refl D v A1 G1 A1' k : cv D G1 -> nf G1 v A1' k ->
  tyeq D A1 A1' k -> tmeq D v v A1 k.
Proof.
  intros c H1 E1. apply eq_refl'.
  eapply ty_conv; [exact (cv_typ _ _ _ _ _ c (nfLx_typ _ _ _ _ _ H1)) | apply tyeq_sym; exact E1].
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
  - (* sort *) intros D k0 A1 A2 k. start_sound. exact (sound_refl _ _ _ _ _ _ c1 H1 E1).
  - (* cpi *) intros D kA kB F1 B1 F2 B2 A1 A2 k SF IHF SB IHB. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_cpi_sort _ _ _ _ _ _ _ H1 Hk) as (k1' & -> & Hl1 & Hl2 & NF1 & NB1).
    destruct (nf_cpi_sort _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & _ & _ & NF2 & NB2).
    pose proof (cv_wf _ _ c1) as HwD.
    pose proof (IHF G1 G2 (tsort kA) (tsort kA) P NF1 NF2
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NF1)))
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NF2)))
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EF.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ _ NF1)) as HF1.
    pose proof (PairW_ext' _ _ _ _ _ _ _ P HF1 (tyeq_refl _ _ _ HF1) (tyeq_decode _ _ _ _ EF) NF1 NF2) as PB.
    pose proof (cv_wf _ _ (PairW_c1 _ _ _ _ PB)) as HwB.
    pose proof (IHB _ _ _ _ PB NB1 NB2
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB1)))
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB2)))
                  (tyeq_refl_usort _ _ HwB) (tyeq_refl_usort _ _ HwB) (tyeq_refl_usort _ _ HwB)) as EB.
    exact (code_to _ _ _ _ _ _ _ Hl1 Hl2 E1 (cong_pi _ _ _ _ _ _ _ EF EB)).
  - (* csig *) intros D kA kB F1 B1 F2 B2 A1 A2 k SF IHF SB IHB. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_csig_sort _ _ _ _ _ _ _ H1 Hk) as (k1' & -> & Hl1 & Hl2 & NF1 & NB1).
    destruct (nf_csig_sort _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & _ & _ & NF2 & NB2).
    pose proof (cv_wf _ _ c1) as HwD.
    pose proof (IHF G1 G2 (tsort kA) (tsort kA) P NF1 NF2
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NF1)))
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NF2)))
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EF.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ _ NF1)) as HF1.
    pose proof (PairW_ext' _ _ _ _ _ _ _ P HF1 (tyeq_refl _ _ _ HF1) (tyeq_decode _ _ _ _ EF) NF1 NF2) as PB.
    pose proof (cv_wf _ _ (PairW_c1 _ _ _ _ PB)) as HwB.
    pose proof (IHB _ _ _ _ PB NB1 NB2
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB1)))
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NB2)))
                  (tyeq_refl_usort _ _ HwB) (tyeq_refl_usort _ _ HwB) (tyeq_refl_usort _ _ HwB)) as EB.
    exact (code_to _ _ _ _ _ _ _ Hl1 Hl2 E1 (cong_sig _ _ _ _ _ _ _ EF EB)).
  - (* csum *) intros D k0 P1 Q1 P2 Q2 A1 A2 k SP IHP SQ IHQ. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_csum_sort _ _ _ _ _ _ H1 Hk) as (k1' & -> & Hsk & Hl1 & Hl2 & NP1 & NQ1).
    destruct (nf_csum_sort _ _ _ _ _ _ H2 Hk) as (k2' & -> & _ & _ & _ & NP2 & NQ2).
    pose proof (cv_wf _ _ c1) as HwD.
    pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NP1)) as Hw1.
    pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NP2)) as Hw2.
    pose proof (IHP G1 G2 _ _ P NP1 NP2 (nTy_sort _ _ _ Hw1) (nTy_sort _ _ _ Hw2)
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EP.
    pose proof (IHQ G1 G2 _ _ P NQ1 NQ2 (nTy_sort _ _ _ Hw1) (nTy_sort _ _ _ Hw2)
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EQ.
    exact (code_to _ _ _ _ _ _ _ Hl1 Hl2 E1 (cong_sum _ _ _ _ _ _ Hsk EP EQ)).
  - (* cid *) intros D kA X1 a1 b1 X2 a2 b2 A1 A2 k SX IHX Sa IHa Sb IHb. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_cid_sort _ _ _ _ _ _ _ H1 Hk) as (k1' & -> & Hl1 & Hl2 & NX1 & Na1 & Nb1).
    destruct (nf_cid_sort _ _ _ _ _ _ _ H2 Hk) as (k2' & -> & _ & _ & NX2 & Na2 & Nb2).
    pose proof (cv_wf _ _ c1) as HwD.
    pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NX1)) as Hw1.
    pose proof (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NX2)) as Hw2.
    pose proof (IHX G1 G2 _ _ P NX1 NX2 (nTy_sort _ _ _ Hw1) (nTy_sort _ _ _ Hw2)
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EX.
    pose proof (tyeq_decode _ _ _ _ EX) as EXt.
    pose proof (tyeq_isty_l _ _ _ _ EXt) as HX1. pose proof (tyeq_isty_r _ _ _ _ EXt) as HX2.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NX1 NX2 (tyeq_refl _ _ _ HX1) (tyeq_refl _ _ _ HX2) EXt) as Ea.
    pose proof (IHb G1 G2 _ _ P Nb1 Nb2 NX1 NX2 (tyeq_refl _ _ _ HX1) (tyeq_refl _ _ _ HX2) EXt) as Eb.
    exact (code_to _ _ _ _ _ _ _ Hl1 Hl2 E1 (cong_id _ _ _ _ _ _ _ _ EX Ea Eb)).
  - (* cunit *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ _ _ _ c1 H1 E1).
  - (* cempty *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ _ _ _ c1 H1 E1).
  - (* cunitT *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ _ _ _ c1 H1 E1).
  - (* cclosed *) intros D k0 X1 X2 A1 A2 k SX IHX. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_cclosed_sort _ _ _ _ _ H1 Hk) as (k1' & -> & Hl1 & Hl2 & NX1).
    destruct (nf_cclosed_sort _ _ _ _ _ H2 Hk) as (k2' & -> & _ & _ & NX2).
    pose proof (cv_wf _ _ c1) as HwD.
    pose proof (IHX G1 G2 _ _ P NX1 NX2
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NX1)))
                  (nTy_sort _ _ _ (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ NX2)))
                  (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD) (tyeq_refl_usort _ _ HwD)) as EX.
    exact (code_to _ _ _ _ _ _ _ Hl1 Hl2 E1 (cong_closed _ _ _ _ EX)).
  - (* lam *) intros D kA kB F1 B1 F2 B2 X1 X2 b1 b2 k EX Sb IHb. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_lam_inv _ _ _ _ _ _ _ H1 Hk) as (kA1 & F1' & B1' & -> & Nb1 & Ty1).
    destruct (nf_lam_inv _ _ _ _ _ _ _ H2 Hk) as (kA2 & F2' & B2' & -> & Nb2 & Ty2).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E1) as (<- & _ & EF1 & PW1).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E2) as (<- & _ & EF2 & PW2).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E) as (_ & _ & EF12 & PW12).
    destruct (nTy_pi_inv _ _ _ _ _ _ _ HA1) as [NF1' NB1'].
    destruct (nTy_pi_inv _ _ _ _ _ _ _ HA2) as [NF2' NB2'].
    pose proof (tyeq_isty_l _ _ _ _ EF1) as HF1.
    pose proof (PairW_ext' _ _ _ _ _ _ _ P HF1 EF1 (tyeq_trans _ _ _ _ _ EF12 EF2) NF1' NF2') as PB.
    pose proof (body_eq _ _ _ _ _ _ _ PW1 HF1 (tyeq_refl _ _ _ HF1)) as EB1.
    pose proof (body_eq _ _ _ _ _ _ _ PW2 HF1 EF12) as EB2.
    pose proof (body_eq _ _ _ _ _ _ _ PW12 HF1 (tyeq_refl _ _ _ HF1)) as EB12.
    pose proof (IHb _ _ _ _ PB Nb1 Nb2 NB1' NB2' EB1 EB2 EB12) as Eb.
    pose proof (tyeq_trans _ _ _ _ _ (cv_tyeq _ _ _ _ _ c1 (lam_ann _ _ _ _ _ _ _ _ _ (PairW_n1 _ _ _ _ P) Ty1))
                  (tyeq_sym _ _ _ _ EF1)) as EX1.
    pose proof (tyeq_trans _ _ _ _ _ (cv_tyeq _ _ _ _ _ c2 (lam_ann _ _ _ _ _ _ _ _ _ (PairW_n2 _ _ _ _ P) Ty2))
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ EF2) (tyeq_sym _ _ _ _ EF12))) as EX2.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ (PairW_c1 _ _ _ _ PB) (nfLx_typ _ _ _ _ _ Nb1))
                  (tyeq_sym _ _ _ _ EB1)) as Tb1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ (PairW_c2 _ _ _ _ PB) (nfLx_typ _ _ _ _ _ Nb2))
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ EB2) (tyeq_sym _ _ _ _ EB12))) as Tb2.
    pose proof (lam_beta_var _ _ _ _ _ _ _ HF1 EX1 Tb1) as Be1.
    pose proof (lam_beta_var _ _ _ _ _ _ _ HF1 EX2 Tb2) as Be2.
    pose proof (eq_trans _ _ _ _ _ _ Be1 (eq_trans _ _ _ _ _ _ Eb (eq_sym _ _ _ _ _ Be2))) as Eeta.
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hk (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E1))) as (Kle & _ & HB1).
    pose proof (isty_pi_c _ _ _ _ _ HF1 HB1) as HPi.
    pose proof (kle_samecls _ _ Kle) as Scl.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ H1)) (tyeq_sym _ _ _ _ E1)) as Tv1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ H2))
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ E2) (tyeq_sym _ _ _ _ E))) as Tv2.
    pose proof (pi_eta _ _ _ _ _ _ _ HF1 (typ_samecls _ _ _ _ _ Scl HPi Tv1) (typ_samecls _ _ _ _ _ Scl HPi Tv2) Eeta)
      as Eta.
    exact (tmeq_samecls _ _ _ _ _ _ (samecls_sym _ _ Scl) (tyeq_isty_l _ _ _ _ E1) Eta).
  - (* pair *) intros D kA kB F1 B1 F2 B2 a1 b1 a2 b2 TB1 TB2 k Sa IHa Sb IHb ET1 ET2. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_pair_inv _ _ _ _ _ _ _ _ H1 Hk) as (F1' & B1' & TB1' & -> & Na1 & NTB1 & ETB1 & Nb1).
    destruct (nf_pair_inv _ _ _ _ _ _ _ _ H2 Hk) as (F2' & B2' & TB2' & -> & Na2 & NTB2 & ETB2 & Nb2).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E1) as (_ & _ & EF1 & PW1).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E2) as (_ & _ & EF2 & PW2).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E) as (_ & _ & EF12 & PW12).
    destruct (nTy_sig_inv _ _ _ _ _ _ _ HA1) as [NF1' _].
    destruct (nTy_sig_inv _ _ _ _ _ _ _ HA2) as [NF2' _].
    pose proof (tyeq_isty_l _ _ _ _ EF1) as HF1.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NF1' NF2' EF1 EF2 EF12) as Ea.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1)) (tyeq_sym _ _ _ _ EF1)) as Ta1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ Na2)) (tyeq_sym _ _ _ _ EF2)) as Ta2.
    pose proof (cv_tyeq _ _ _ _ _ c1 ETB1) as ETB1'.
    pose proof (cv_tyeq _ _ _ _ _ c2 ETB2) as ETB2'.
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hk (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E1))) as (Ksig & _ & HB1).
    assert (F1b : tyeq D TB1 TB1' kB).
    { eapply tyeq_trans; [apply tyeq_sym; exact ET1 |].
      eapply tyeq_trans; [exact (body_at _ _ _ _ _ _ _ PW1 Ta1) | exact ETB1']. }
    assert (F2b : tyeq D TB2 TB2' kB).
    { eapply tyeq_trans; [apply tyeq_sym; exact ET2 |].
      eapply tyeq_trans; [exact (body_at _ _ _ _ _ _ _ PW2 Ta2) | exact ETB2']. }
    assert (F12b : tyeq D TB1 TB2 kB).
    { eapply tyeq_trans; [apply tyeq_sym; exact ET1 |]. eapply tyeq_trans; [| exact ET2].
      apply (inst_tyeq_c _ F1 kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW12 HF1 (tyeq_refl _ _ _ HF1)) | exact Ea]. }
    pose proof (IHb G1 G2 _ _ P Nb1 Nb2 NTB1 NTB2 F1b F2b F12b) as Eb.
    pose proof (cong_pair _ _ _ _ _ _ _ _ _ HF1 HB1 Ea (eq_conv _ _ _ _ _ _ Eb (tyeq_sym _ _ _ _ ET1))) as Ep.
    exact (tmeq_samecls _ _ _ _ _ _ (samecls_sym _ _ (kle_samecls _ _ Ksig)) (tyeq_isty_l _ _ _ _ E1) Ep).
  - (* starT *) intros D A1 A2 k. start_sound. exact (sound_refl _ _ _ _ _ _ c1 H1 E1).
  - (* inl *) intros D k0 P1 Q1 P2 Q2 a1 a2 k Sa IHa. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_inl_inv _ _ _ _ _ _ H1 Hk) as (P1' & Q1' & -> & Na1).
    destruct (nf_inl_inv _ _ _ _ _ _ H2 Hk) as (P2' & Q2' & -> & Na2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E1) as (_ & EP1 & EQ1).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E2) as (_ & EP2 & EQ2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E) as (_ & EP12 & EQ12).
    destruct (nTy_sum_inv _ _ _ _ _ _ HA1) as [NP1' NQ1'].
    destruct (nTy_sum_inv _ _ _ _ _ _ HA2) as [NP2' NQ2'].
    destruct (inv_sum _ _ _ _ _ _ Hp Hk (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E1))) as (Kle & HP1 & HQ1).
    pose proof (notP_kle_sumsort _ _ Hk Kle) as Hsk.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NP1' NP2' EP1 EP2 EP12) as Ea.
    pose proof (cong_inl _ _ _ _ _ _ Hsk HQ1 Ea) as Ei.
    exact (tmeq_samecls _ _ _ _ _ _ (samecls_sym _ _ (kle_samecls _ _ Kle)) (tyeq_isty_l _ _ _ _ E1) Ei).
  - (* inr *) intros D k0 P1 Q1 P2 Q2 a1 a2 k Sa IHa. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_inr_inv _ _ _ _ _ _ H1 Hk) as (P1' & Q1' & -> & Na1).
    destruct (nf_inr_inv _ _ _ _ _ _ H2 Hk) as (P2' & Q2' & -> & Na2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E1) as (_ & EP1 & EQ1).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E2) as (_ & EP2 & EQ2).
    destruct (sum_tyeq_inv _ _ _ _ _ _ _ _ Hp Hk E) as (_ & EP12 & EQ12).
    destruct (nTy_sum_inv _ _ _ _ _ _ HA1) as [NP1' NQ1'].
    destruct (nTy_sum_inv _ _ _ _ _ _ HA2) as [NP2' NQ2'].
    destruct (inv_sum _ _ _ _ _ _ Hp Hk (redTy_refl _ _ _ (tyeq_isty_l _ _ _ _ E1))) as (Kle & HP1 & HQ1).
    pose proof (notP_kle_sumsort _ _ Hk Kle) as Hsk.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NQ1' NQ2' EQ1 EQ2 EQ12) as Ea.
    pose proof (cong_inr _ _ _ _ _ _ Hsk HP1 Ea) as Ei.
    exact (tmeq_samecls _ _ _ _ _ _ (samecls_sym _ _ (kle_samecls _ _ Kle)) (tyeq_isty_l _ _ _ _ E1) Ei).
  - (* refl *) intros D kA X1 a1 b1 X2 a2 b2 x1 x2 k Sx IHx. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (nf_refl_inv _ _ _ _ _ _ H1 Hk) as (X1' & a1' & b1' & -> & Nx1).
    destruct (nf_refl_inv _ _ _ _ _ _ H2 Hk) as (X2' & a2' & b2' & -> & Nx2).
    destruct (id_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E1) as (_ & EX1 & _ & _).
    destruct (id_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E2) as (_ & EX2 & _ & _).
    destruct (id_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp Hk E) as (_ & EX12 & _ & _).
    destruct (nTy_id_inv _ _ _ _ _ _ _ HA1) as (NX1' & _ & _).
    destruct (nTy_id_inv _ _ _ _ _ _ _ HA2) as (NX2' & _ & _).
    pose proof (IHx G1 G2 _ _ P Nx1 Nx2 NX1' NX2' EX1 EX2 EX12) as Ex.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ H1)) (tyeq_sym _ _ _ _ E1)) as Tv1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ H2))
                  (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ E2) (tyeq_sym _ _ _ _ E))) as Tv2.
    destruct (normalise_c _ _ _ _ Hp Tv1) as [w W1].
    destruct (nfC_refl_inv _ _ _ _ _ _ _ _ _ W1 Hk) as (wx & -> & _ & V1).
    pose proof (proj1 (conv_iff_nf_c _ _ _ _ _ _ Hp V1 (tmeq_typ_r _ _ _ _ _ Ex)) Ex) as V2.
    assert (W2 : nfC D (trefl kA x2) (tid kA X1 a1 b1) k (trefl kA wx)).
    { apply (nfC_refl D (trefl kA x2) (tid kA X1 a1 b1) k kA X1 a1 b1 x2 wx);
        [exact Hk | exact (redTy_refl _ _ _ (typ_isty _ _ _ _ Tv1)) | | exact V2].
      split; [apply reds_refl | split; [exact Tv2 | split; [exact Tv2 | apply eq_refl'; exact Tv2]]]. }
    exact (nfC_sound' _ _ _ _ _ _ Hp W1 W2).
  - (* ne *) intros D n1 T1 n2 T2 A1 A2 k Sn IHn. start_sound.
    destruct (kind_cases k) as [-> | Hk]; [exact (sound_prf _ _ _ _ _ _ _ _ _ P H1 H2 E1 E2 E) |].
    destruct (simNe_noncanon _ _ _ _ _ Sn) as [Hc1 Hc2].
    destruct (nf_ne_inv _ _ _ _ _ H1 Hk Hc1) as (U1 & kn1 & N1 & C1 & _).
    destruct (nf_ne_inv _ _ _ _ _ H2 Hk Hc2) as (U2 & kn2 & N2 & C2 & _).
    assert (K1 : notP kn1) by (destruct C1 as [Scl _]; destruct kn1, k; cbn in *; tauto).
    assert (K2 : notP kn2) by (destruct C2 as [Scl _]; destruct kn2, k; cbn in *; tauto).
    destruct (IHn G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2) as (<- & _ & _ & En & _).
    pose proof (cumL_tmeq _ _ _ _ _ _ _ Hk (cv_cumL _ _ _ _ _ _ c1 C1) En (tyeq_isty_r _ _ _ _ E1)) as Ea.
    exact (eq_conv _ _ _ _ _ _ Ea (tyeq_sym _ _ _ _ E1)).
  - (* var *) intros D x U k T1 T2 L ET1 ET2 G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_var_inv _ _ _ _ N1) as [L1 Hw1]. destruct (ne_var_inv _ _ _ _ N2) as [L2 Hw2].
    destruct (cv_lookup _ _ _ _ _ c1 L1) as (V1 & L1' & EV1).
    destruct (cv_lookup _ _ _ _ _ c2 L2) as (V2 & L2' & EV2).
    destruct (lookup_det _ _ _ _ L _ _ L1') as [<- <-].
    destruct (lookup_det _ _ _ _ L _ _ L2') as [<- <-].
    split; [reflexivity |]. split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET1) EV1) |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET2) EV2) |].
    split; [apply eq_refl'; exact (cv_typ _ _ _ _ _ c1 (ty_var _ _ _ _ Hw1 L1)) |].
    exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ EV1) EV2).
  - (* app *) intros D kA kB m1 F1 B1 m2 F2 B2 a1 a2 T1 T2 Sm IHm Sa IHa ET1 ET2 G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_app_inv _ _ _ _ _ _ N1) as (kn0 & kA1 & F1' & B1' & -> & Nm1 & Na1 & NU1 & EU1).
    destruct (ne_app_inv _ _ _ _ _ _ N2) as (kn02 & kA2 & F2' & B2' & -> & Nm2 & Na2 & NU2 & EU2).
    pose proof (ne_rel_head_pi _ _ _ _ _ _ _ _ Nm1 K1) as K0.
    pose proof (ne_rel_head_pi _ _ _ _ _ _ _ _ Nm2 K2) as K02.
    destruct (IHm G1 G2 _ _ kn0 kn02 P Nm1 Nm2 K0 K02) as (<- & EM1 & EM2 & Em & EMU).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM1) as (<- & _ & EF1 & PW1).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM2) as (<- & _ & EF2 & PW2).
    destruct (pi_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EMU) as (_ & _ & EF12' & PW12').
    destruct (nTy_pi_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm1 (PairW_N1 _ _ _ _ P))) as [NF1' _].
    destruct (nTy_pi_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm2 (PairW_N2 _ _ _ _ P))) as [NF2' _].
    pose proof (tyeq_trans _ _ _ _ _ EF1 (tyeq_trans _ _ _ _ _ EF12' (tyeq_sym _ _ _ _ EF2))) as EF12.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NF1' NF2' EF1 EF2 EF12) as Ea.
    destruct (inv_pi _ _ _ _ _ _ _ Hp K0 (redTy_refl _ _ _ (tyeq_isty_r _ _ _ _ EM1))) as (Kle & HF1' & HB1').
    pose proof (tmeq_samecls _ _ _ _ _ _ (kle_samecls _ _ Kle) (isty_pi_c _ _ _ _ _ HF1' HB1') Em) as Em'.
    pose proof (eq_conv _ _ _ _ _ _ Ea EF1) as Ea'.
    pose proof (cong_app _ _ _ _ _ _ _ _ _ Em' Ea' HB1') as Eapp.
    pose proof (cv_tyeq _ _ _ _ _ c1 EU1) as EU1'. pose proof (cv_tyeq _ _ _ _ _ c2 EU2) as EU2'.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1)) (tyeq_sym _ _ _ _ EF1)) as Ta1.
    pose proof (ty_conv _ _ _ _ _ (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ Na2)) (tyeq_sym _ _ _ _ EF2)) as Ta2.
    split; [reflexivity |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET1)
                     (tyeq_trans _ _ _ _ _ (body_at _ _ _ _ _ _ _ PW1 Ta1) EU1')) |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET2)
                     (tyeq_trans _ _ _ _ _ (body_at _ _ _ _ _ _ _ PW2 Ta2) EU2')) |].
    split; [exact (eq_conv _ _ _ _ _ _ Eapp EU1') |].
    eapply tyeq_trans; [apply tyeq_sym; exact EU1' |]. eapply tyeq_trans; [| exact EU2'].
    apply (inst_tyeq_c _ F1' kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW12' HF1' (tyeq_refl _ _ _ HF1')) | exact Ea'].
  - (* fst *) intros D kA kB m1 F1 B1 m2 F2 B2 Sm IHm G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_fst_inv _ _ _ _ _ _ N1) as (kn0 & B1' & -> & Nm1).
    destruct (ne_fst_inv _ _ _ _ _ _ N2) as (kn02 & B2' & -> & Nm2).
    pose proof (ne_rel_head_sig _ _ _ _ _ _ _ _ Nm1 (or_introl K1)) as K0.
    pose proof (ne_rel_head_sig _ _ _ _ _ _ _ _ Nm2 (or_introl K2)) as K02.
    destruct (IHm G1 G2 _ _ kn0 kn02 P Nm1 Nm2 K0 K02) as (<- & EM1 & EM2 & Em & EMU).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM1) as (_ & _ & EF1 & _).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM2) as (_ & _ & EF2 & _).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EMU) as (_ & _ & EF12 & _).
    destruct (inv_sig _ _ _ _ _ _ _ Hp K0 (redTy_refl _ _ _ (tyeq_isty_r _ _ _ _ EM1))) as (Ksig & HU1 & HB1').
    pose proof (tmeq_samecls _ _ _ _ _ _ (kle_samecls _ _ Ksig) (isty_sig_c _ _ _ _ _ HU1 HB1') Em) as Em'.
    split; [reflexivity | split; [exact EF1 | split; [exact EF2 | split; [| exact EF12]]]].
    exact (cong_fst _ _ _ _ _ _ _ Em' HU1 HB1').
  - (* snd *) intros D kA kB m1 F1 B1 m2 F2 B2 T1 T2 Sm IHm ET1 ET2 G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_snd_inv _ _ _ _ _ _ N1) as (kn0 & F1' & B1' & -> & Nm1 & NU1 & EU1).
    destruct (ne_snd_inv _ _ _ _ _ _ N2) as (kn02 & F2' & B2' & -> & Nm2 & NU2 & EU2).
    pose proof (ne_rel_head_sig _ _ _ _ _ _ _ _ Nm1 (or_intror K1)) as K0.
    pose proof (ne_rel_head_sig _ _ _ _ _ _ _ _ Nm2 (or_intror K2)) as K02.
    destruct (IHm G1 G2 _ _ kn0 kn02 P Nm1 Nm2 K0 K02) as (<- & EM1 & EM2 & Em & EMU).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM1) as (_ & _ & EF1 & PW1).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EM2) as (_ & _ & EF2 & PW2).
    destruct (sig_tyeq_inv _ _ _ _ _ _ _ _ _ _ Hp K0 EMU) as (_ & _ & EF12 & PW12).
    destruct (inv_sig _ _ _ _ _ _ _ Hp K0 (redTy_refl _ _ _ (tyeq_isty_r _ _ _ _ EM1))) as (Ksig & HF1' & HB1').
    destruct (inv_sig _ _ _ _ _ _ _ Hp K0 (redTy_refl _ _ _ (tyeq_isty_r _ _ _ _ EM2))) as (Ksig2 & HF2' & HB2').
    pose proof (tmeq_samecls _ _ _ _ _ _ (kle_samecls _ _ Ksig) (isty_sig_c _ _ _ _ _ HF1' HB1') Em) as Em'.
    pose proof (cong_fst _ _ _ _ _ _ _ Em' HF1' HB1') as Efst.
    pose proof (cong_snd _ _ _ _ _ _ _ Em' HF1' HB1') as Esnd.
    pose proof (cv_tyeq _ _ _ _ _ c1 EU1) as EU1'. pose proof (cv_tyeq _ _ _ _ _ c2 EU2) as EU2'.
    pose proof (ty_fst _ _ _ _ _ _ (tmeq_typ_l _ _ _ _ _ Em') HF1' HB1') as Tf1.
    pose proof (ty_fst _ _ _ _ _ _ (tmeq_typ_r _ _ _ _ _ Em') HF1' HB1') as Tf2.
    pose proof (ty_conv _ _ _ _ _ Tf2 EF12) as Tf2'.
    split; [reflexivity |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET1)
                     (tyeq_trans _ _ _ _ _ (body_at _ _ _ _ _ _ _ PW1 (ty_conv _ _ _ _ _ Tf1 (tyeq_sym _ _ _ _ EF1))) EU1')) |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET2)
                     (tyeq_trans _ _ _ _ _ (body_at _ _ _ _ _ _ _ PW2 (ty_conv _ _ _ _ _ Tf2' (tyeq_sym _ _ _ _ EF2))) EU2')) |].
    split; [exact (eq_conv _ _ _ _ _ _ Esnd EU1') |].
    eapply tyeq_trans; [apply tyeq_sym; exact EU1' |]. eapply tyeq_trans; [| exact EU2'].
    apply (inst_tyeq_c _ F1' kA); [exact Hp | exact (body_eq _ _ _ _ _ _ _ PW12 HF1' (tyeq_refl _ _ _ HF1')) | exact Efst].
  - (* case *) intros D k kC P1 Q1 C1 l1 r1 m1 P2 Q2 C2 l2 r2 m2 TL1 TL2 TR1 TR2 T1 T2 Sm IHm EP EQ EC Sl IHl Sr IHr
      ETL1 ETL2 ETR1 ETR2 ET1 ET2 G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_case_inv _ _ _ _ _ _ _ _ _ _ _ N1)
      as (kn0 & TL1' & TR1' & -> & Nm1 & NTL1 & ETL1' & Nl1 & NTR1 & ETR1' & Nr1 & EU1).
    destruct (ne_case_inv _ _ _ _ _ _ _ _ _ _ _ N2)
      as (kn02 & TL2' & TR2' & -> & Nm2 & NTL2 & ETL2' & Nl2 & NTR2 & ETR2' & Nr2 & EU2).
    pose proof (ne_rel_head_sum _ _ _ _ _ _ _ Nm1) as K0.
    pose proof (ne_rel_head_sum _ _ _ _ _ _ _ Nm2) as K02.
    destruct (IHm G1 G2 _ _ kn0 kn02 P Nm1 Nm2 K0 K02) as (<- & _ & _ & Em & _).
    pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ Nm1)) Logic.I Logic.I) as Ssum.
    cbn in Ssum. destruct Ssum as [Hsk Hkle].
    destruct (nTy_sum_inv _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm1 (PairW_N1 _ _ _ _ P))) as [NP1 NQ1].
    destruct (nTy_sum_inv _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Nm2 (PairW_N2 _ _ _ _ P))) as [NP2 NQ2].
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ _ NP1)) as HP1.
    pose proof (cv_isty _ _ _ _ c1 (nTy_isty _ _ _ _ NQ1)) as HQ1.
    pose proof (PairW_ext _ _ _ _ _ _ _ P NP1 NP2 EP) as Pl.
    pose proof (PairW_ext _ _ _ _ _ _ _ P NQ1 NQ2 EQ) as Pr.
    pose proof (sinl_tyeq _ _ _ _ _ _ _ Hp Hsk HP1 HQ1 EC) as ELs.
    pose proof (sinr_tyeq _ _ _ _ _ _ _ Hp Hsk HP1 HQ1 EC) as ERs.
    assert (El : tmeq (evar P1 k :: D) l1 l2 TL1 kC).
    { apply (IHl _ _ _ _ Pl Nl1 Nl2 NTL1 NTL2).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETL1) (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ _ Pl) ETL1')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETL2) (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ _ Pl) ETL2')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETL1) (tyeq_trans _ _ _ _ _ ELs ETL2)). }
    assert (Er : tmeq (evar Q1 k :: D) r1 r2 TR1 kC).
    { apply (IHr _ _ _ _ Pr Nr1 Nr2 NTR1 NTR2).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETR1) (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ _ Pr) ETR1')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETR2) (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ _ Pr) ETR2')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETR1) (tyeq_trans _ _ _ _ _ ERs ETR2)). }
    pose proof (tmeq_samecls _ _ _ _ _ _ (kle_samecls _ _ Hkle) (isty_sum_c _ _ _ _ Hsk HP1 HQ1) Em) as Em'.
    pose proof (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsk EP EQ EC
                  (eq_conv _ _ _ _ _ _ El (tyeq_sym _ _ _ _ ETL1)) (eq_conv _ _ _ _ _ _ Er (tyeq_sym _ _ _ _ ETR1)) Em')
      as Ecase.
    pose proof (cv_tyeq _ _ _ _ _ c1 EU1) as EU1'. pose proof (cv_tyeq _ _ _ _ _ c2 EU2) as EU2'.
    split; [reflexivity |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET1) EU1') |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET2) EU2') |].
    split; [exact (eq_conv _ _ _ _ _ _ Ecase EU1') |].
    eapply tyeq_trans; [apply tyeq_sym; exact EU1' |]. eapply tyeq_trans; [| exact EU2'].
    exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp EC Em').
  - (* J *) intros D kA kB X1 B1 d1 a1 b1 e1 X2 B2 d2 a2 b2 e2 TD1 TD2 T1 T2 Se IHe EX EB Sa IHa Sb IHb Sd IHd
      ETD1 ETD2 ET1 ET2 G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_J_inv _ _ _ _ _ _ _ _ _ _ _ N1) as (kn0 & TD1' & -> & Ne1 & NTD1 & ETD1' & Nd1 & EU1).
    destruct (ne_J_inv _ _ _ _ _ _ _ _ _ _ _ N2) as (kn02 & TD2' & -> & Ne2 & NTD2 & ETD2' & Nd2 & EU2).
    pose proof (ne_rel_head_id _ _ _ _ _ _ _ _ Ne1) as K0.
    pose proof (ne_rel_head_id _ _ _ _ _ _ _ _ Ne2) as K02.
    destruct (IHe G1 G2 _ _ kn0 kn02 P Ne1 Ne2 K0 K02) as (<- & _ & _ & Ee & _).
    destruct (nTy_id_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Ne1 (PairW_N1 _ _ _ _ P))) as (NX1 & Na1 & Nb1).
    destruct (nTy_id_inv _ _ _ _ _ _ _ (neLx_nTy _ _ _ _ _ Ne2 (PairW_N2 _ _ _ _ P))) as (NX2 & Na2 & Nb2).
    pose proof (tyeq_isty_l _ _ _ _ EX) as HX1. pose proof (tyeq_isty_r _ _ _ _ EX) as HX2.
    pose proof (IHa G1 G2 _ _ P Na1 Na2 NX1 NX2 (tyeq_refl _ _ _ HX1) (tyeq_refl _ _ _ HX2) EX) as Ea.
    pose proof (IHb G1 G2 _ _ P Nb1 Nb2 NX1 NX2 (tyeq_refl _ _ _ HX1) (tyeq_refl _ _ _ HX2) EX) as Eb.
    pose proof (PairW_ext _ _ _ _ _ _ _ P NX1 NX2 EX) as Pd.
    pose proof (reflinst_tyeq _ _ _ _ _ _ Hp HX1 EB) as ERf.
    assert (Ed : tmeq (evar X1 kA :: D) d1 d2 TD1 kB).
    { apply (IHd _ _ _ _ Pd Nd1 Nd2 NTD1 NTD2).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETD1) (cv_tyeq _ _ _ _ _ (PairW_c1 _ _ _ _ Pd) ETD1')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETD2) (cv_tyeq _ _ _ _ _ (PairW_c2 _ _ _ _ Pd) ETD2')).
      - exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ETD1) (tyeq_trans _ _ _ _ _ ERf ETD2)). }
    pose proof (isty_id_c _ _ _ _ _ HX1 (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1))
                  (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Nb1))) as HId.
    assert (Scl : samecls (kT (lvl kA)) kn0) by (destruct kn0; cbn in *; tauto).
    pose proof (tmeq_samecls _ _ _ _ _ _ Scl HId Ee) as Ee'.
    pose proof (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EX EB (eq_conv _ _ _ _ _ _ Ed (tyeq_sym _ _ _ _ ETD1)) Ea Eb Ee')
      as EJ.
    pose proof (cv_tyeq _ _ _ _ _ c1 EU1) as EU1'. pose proof (cv_tyeq _ _ _ _ _ c2 EU2) as EU2'.
    split; [reflexivity |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET1) EU1') |].
    split; [exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ ET2) EU2') |].
    split; [exact (eq_conv _ _ _ _ _ _ EJ EU1') |].
    eapply tyeq_trans; [apply tyeq_sym; exact EU1' |]. eapply tyeq_trans; [| exact EU2'].
    exact (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HX1 EB Ea Eb Ee').
  - (* exfalso *) intros D k B1 B2 a1 a2 EB G1 G2 U1 U2 kn1 kn2 P N1 N2 K1 K2.
    pose proof (PairW_hp _ _ _ _ P) as Hp; pose proof (PairW_c1 _ _ _ _ P) as c1;
    pose proof (PairW_c2 _ _ _ _ P) as c2.
    destruct (ne_exfalso_inv _ _ _ _ _ _ N1) as (-> & -> & Na1).
    destruct (ne_exfalso_inv _ _ _ _ _ _ N2) as (-> & -> & Na2).
    pose proof (cv_wf _ _ c1) as HwD.
    split; [reflexivity |].
    split; [apply tyeq_refl; exact (tyeq_isty_l _ _ _ _ EB) |].
    split; [apply tyeq_refl; exact (tyeq_isty_r _ _ _ _ EB) |].
    split; [| exact EB].
    apply cong_exfalso; [exact EB |].
    apply prop_irr; [exact Hp | exact (decode _ _ _ (ty_emptyform _ HwD)) |
                     exact (cv_typ _ _ _ _ _ c1 (nfLx_typ _ _ _ _ _ Na1)) |
                     exact (cv_typ _ _ _ _ _ c2 (nfLx_typ _ _ _ _ _ Na2))].
Qed.

(** ** The statements *)

Theorem simL_sound G1 G2 D v1 v2 A1 A2 k : PairW D G1 G2 ->
  nf G1 v1 A1 k -> nf G2 v2 A2 k -> nTy G1 A1 k -> nTy G2 A2 k -> tyeq D A1 A2 k ->
  simL D v1 A1 v2 A2 k -> tmeq D v1 v2 A1 k.
Proof.
  intros P H1 H2 HA1 HA2 E S.
  exact (proj1 sim_sound _ _ _ _ _ _ S G1 G2 A1 A2 P H1 H2 HA1 HA2
           (tyeq_refl _ _ _ (tyeq_isty_l _ _ _ _ E)) (tyeq_refl _ _ _ (tyeq_isty_r _ _ _ _ E)) E).
Qed.

Theorem simNe_sound G1 G2 D n1 n2 T1 T2 kn1 kn2 : PairW D G1 G2 ->
  ne G1 n1 T1 kn1 -> ne G2 n2 T2 kn2 -> notP kn1 -> notP kn2 -> simNe D n1 T1 n2 T2 ->
  kn1 = kn2 /\ tmeq D n1 n2 T1 kn1 /\ tyeq D T1 T2 kn1.
Proof.
  intros P N1 N2 K1 K2 S.
  destruct (proj2 sim_sound _ _ _ _ _ S G1 G2 T1 T2 kn1 kn2 P N1 N2 K1 K2) as (-> & _ & _ & E & ET).
  auto.
Qed.

(** At phase 0: two normal forms at phase-0-equal normal types that are
    [simL]-related in [Γ, ¶] are equal at phase 0. *)
Theorem simL_sound0 G v1 v2 A1 A2 k : ~ haspred G -> nctxS irrP G ->
  nTy G A1 k -> nTy G A2 k -> tyeq G A1 A2 k ->
  nf G v1 A1 k -> nf G v2 A2 k -> simL (erestr :: G) v1 A1 v2 A2 k -> tmeq G v1 v2 A1 k.
Proof.
  intros Hn N HA1 HA2 EA H1 H2 S.
  pose proof (PairW_init _ _ Hn N (tyeq_wf _ _ _ _ EA)) as P.
  apply eq_contracted_adm.
  - exact (nfLx_typ _ _ _ _ _ H1).
  - exact (ty_conv _ _ _ _ _ (nfLx_typ _ _ _ _ _ H2) (tyeq_sym _ _ _ _ EA)).
  - exact (simL_sound _ _ _ _ _ _ _ _ P H1 H2 HA1 HA2 (tyeq_wkr _ _ _ _ EA) S).
Qed.

(** ** Phase-0 equality of normal forms is the skeleton relation *)

Theorem simL_iff0 G v1 v2 A k : ~ haspred G -> nctxS irrP G -> nTy G A k ->
  nf G v1 A k -> nf G v2 A k -> (tmeq G v1 v2 A k <-> simL (erestr :: G) v1 A v2 A k).
Proof.
  intros Hn N HA H1 H2. split.
  - exact (simL_complete0_one _ _ _ _ _ _ Hn N HA H1 H2).
  - apply simL_sound0; try assumption. apply tyeq_refl. exact (nTy_isty _ _ _ _ HA).
Qed.

Theorem simL_iff0' G v1 v2 A1 A2 k : ~ haspred G -> nctxS irrP G ->
  nTy G A1 k -> nTy G A2 k -> tyeq G A1 A2 k -> nf G v1 A1 k -> nf G v2 A2 k ->
  (tmeq G v1 v2 A1 k <-> simL (erestr :: G) v1 A1 v2 A2 k).
Proof.
  intros Hn N HA1 HA2 EA H1 H2. split.
  - exact (simL_complete0 _ _ _ _ _ _ _ Hn N HA1 HA2 EA H1 H2).
  - exact (simL_sound0 _ _ _ _ _ _ Hn N HA1 HA2 EA H1 H2).
Qed.

End Sound.

Print Assumptions simL_complete.
Print Assumptions simNe_complete0.
Print Assumptions simL_iff0'.
Print Assumptions simNe_sound.
