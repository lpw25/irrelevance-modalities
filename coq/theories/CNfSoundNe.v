(** * Soundness of phase-c normal forms: auxiliary facts and neutral
    eliminations. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReCumul NValid NFund0 NFund10 NFundSum NFundId NFundMain NEInv
  NNfE NNfEDet NNfEAux NNfERen NNfESound CTy CNf CNfDet CNfAux CNfRen CNfSound.

(** ** Sort classes *)

Lemma samecls_notP k k' : samecls k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kle_samecls k k' : kle k k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kle_notP_up k k' : kle k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma rel_samecls_kT kn i : rel kn -> samecls kn (kT i).
Proof. destruct kn; cbn; tauto. Qed.

Lemma tyeqk_cls G A B k k' : samecls k k' -> tyeqk G A B k' -> tyeqk G A B k.
Proof. intros H [j E]. exists j. destruct k, k'; cbn in *; tauto. Qed.

Lemma tmeq_samecls G a b A k k' : samecls k k' -> isty G A k -> tmeq G a b A k' -> tmeq G a b A k.
Proof.
  intros Hs HA E. destruct k as [i|i|], k' as [j|j|]; cbn in Hs; try contradiction; [| | exact E].
  - destruct (le_ge_dec j i) as [L|L]; [exact (tmeq_liftT_le _ _ _ _ _ _ L E) | exact (tmeq_lowerT_le _ _ _ _ _ _ L HA E)].
  - destruct (le_ge_dec j i) as [L|L]; [exact (tmeq_liftG_le _ _ _ _ _ _ L E) | exact (tmeq_lowerG_le _ _ _ _ _ _ L HA E)].
Qed.

Lemma redTmC_kle G t u A k k' : kle k k' -> redTmC G t u A k -> redTmC G t u A k'.
Proof.
  intros H (R & T1 & T2 & E). pose proof (kle_kleq _ _ H) as Hq.
  repeat split; [exact R | eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption.
Qed.

(** Composing with the reductions to weak-head normal forms. *)
Lemma redTmC_join G t u w w' A k k2 : samecls k k2 -> isty G A k -> redTmC G t w A k -> redTmC G u w' A k2 ->
  tmeq G w w' A k -> tmeq G t u A k.
Proof.
  intros Hs HA R R' E. eapply Typing.eq_trans; [exact (proj2 (proj2 (proj2 R)))|].
  eapply Typing.eq_trans; [exact E|]. apply Typing.eq_sym. exact (tmeq_samecls _ _ _ _ _ _ Hs HA (proj2 (proj2 (proj2 R')))).
Qed.

(** Two inferred types and their weak-head normal forms. *)
Lemma tyeqk_whnf G T T2 X X2 kn kn2 : samecls kn kn2 -> redTy G T X kn -> redTy G T2 X2 kn2 -> tyeqk G T T2 kn ->
  tyeqk G X X2 kn.
Proof.
  intros Hs R R2 E. eapply tyeqk_trans; [apply tyeqk_sym; exact (tyeqk_of _ _ _ _ _ (samecls_refl _) (proj2 (proj2 (proj2 R))))|].
  eapply tyeqk_trans; [exact E|]. exact (tyeqk_of _ _ _ _ _ Hs (proj2 (proj2 (proj2 R2)))).
Qed.

(** ** Raising the sort of a normal form *)

Lemma nfC_up G t A k k' v : nfC G t A k v -> kle k k' -> nfC G t A k' v.
Proof.
  intros H Hk. pose proof (kle_kleq _ _ Hk) as Hq. revert Hk Hq. destruct H; intros Hk Hq;
    [destruct k'; cbn in Hk; try contradiction; apply nfC_irr; assumption | ..];
    (match type of Hk with kle ?k _ =>
      repeat match goal with
      | H : notP k |- _ => pose proof (kle_notP_up _ _ Hk H); clear H
      | H : redTy _ _ _ k |- _ => pose proof (NLReCumul.redTy_kle _ _ _ Hk _ _ H); clear H
      | H : typ _ _ _ k |- _ => pose proof (typ_kleq _ _ _ _ _ Hq H); clear H
      | H : redTmC _ _ _ _ k |- _ => pose proof (redTmC_kle _ _ _ _ _ _ Hk H); clear H
      | H : samecls ?kn k |- _ => pose proof (samecls_trans _ _ _ H (kle_samecls _ _ Hk)); clear H
      end end);
    solve [ eapply nfC_code; eassumption | eapply nfC_pi; eassumption | eapply nfC_fall; eassumption
          | eapply nfC_sig; eassumption | eapply nfC_unit; eassumption | eapply nfC_inl; eassumption
          | eapply nfC_inr; eassumption | eapply nfC_refl; eassumption | eapply nfC_cbox; eassumption
          | eapply nfC_openc; eassumption | eapply nfC_opene; eassumption
          | eapply nfC_fint; eassumption | eapply nfC_sharp; eassumption | eapply nfC_pack; eassumption
          | eapply nfC_ne; eassumption ].
Qed.

(** ** Codes at phase e at different universe levels *)

Lemma nfcE_up G w k1 k2 v : nfcE G w k1 v -> kle k1 k2 -> nfcE G w k2 v.
Proof.
  intros H Hk. destruct H as [ | | | | | | | | | | | | | | G0 n0 k0' v0 T0 kn0 k00 Hn Hnn Hr Hle Hc];
    try (econstructor; eassumption).
  exact (nfcE_ne _ _ _ _ _ _ _ Hn Hnn Hr (kle_trans _ _ _ Hle Hk) Hc).
Qed.

Lemma nfE_code_inv' G B k v : rel (usort k) -> nfE G B (tsort k) (usort k) v ->
  exists w, redTm G B w (tsort k) (usort k) /\ nfcE G w k v.
Proof.
  intros Hs H.
  assert (W : forall X kk, redTy G (tsort k) X kk -> X = tsort k).
  { intros X kk [R _]. symmetry. apply (reds_whnf_eq _ _ _ R). exact I. }
  inversion H; subst; clear H;
    try (exfalso; match goal with H' : ~ rel _ |- _ => exact (H' Hs) end);
    match goal with R : redTy _ _ _ _ |- _ => apply W in R; try discriminate; try (injection R as ->); try subst end.
  all: try (eexists; split; eassumption).
  all: match goal with N : neData _ |- _ => inversion N end.
  all: match goal with N' : neutral _ (tsort _) |- _ => exfalso; apply (proj2 N'); exact I end.
Qed.

(** Two ghost codes with the same normal form are equal at the larger level. *)
Lemma nfE_codeG_sound G B B2 i i2 v : haspred G Pe -> nfE G B (tsort (kG i)) (usort (kG i)) v ->
  nfE G B2 (tsort (kG i2)) (usort (kG i2)) v -> tmeq G B B2 (tsort (kG (max i i2))) (usort (kG (max i i2))).
Proof.
  intros Hp H1 H2.
  destruct (nfE_code_inv' _ _ (kG i) _ I H1) as (w1 & R1 & C1).
  destruct (nfE_code_inv' _ _ (kG i2) _ I H2) as (w2 & R2 & C2).
  assert (L1 : i <= max i i2) by lia. assert (L2 : i2 <= max i i2) by lia.
  pose proof (nfcE_up _ _ _ (kG (max i i2)) _ C1 L1) as C1'.
  pose proof (nfcE_up _ _ _ (kG (max i i2)) _ C2 L2) as C2'.
  pose proof (code_upG _ _ _ _ _ L1 (proj2 (proj2 (proj2 R1)))) as E1.
  pose proof (code_upG _ _ _ _ _ L2 (proj2 (proj2 (proj2 R2)))) as E2.
  pose proof (proj2 (e_tmeq_typ _ _ _ _ _ Hp E1)) as T1.
  pose proof (proj2 (e_tmeq_typ _ _ _ _ _ Hp E2)) as T2.
  pose proof (proj1 (proj2 nf_sound) _ _ _ _ C1' Hp I _ C2' T1 T2) as E.
  eapply Typing.eq_trans; [exact E1|]. eapply Typing.eq_trans; [exact E|]. apply Typing.eq_sym. exact E2.
Qed.

(** ** Context conversion for the motive of [J], at [¶] *)

Lemma wrenc_Jctx_conv_c G A A2 kA : haspred G Pc -> isty G A kA -> tyeq G A A2 kA ->
  wrenc (Jctx G A kA) (upr_n 3 (fun n => n)) (Jctx G A2 kA).
Proof.
  intros Hp HA E. pose proof (isty_wf _ _ _ HA) as Hw. unfold Jctx. cbn [upr_n].
  pose proof (wrenc_head G A2 A kA Hw HA E) as w1.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (w2 : wrenc (evar (wk A) kA :: evar A kA :: G) (upr (upr (fun n => n))) (evar (wk A2) kA :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HA1 |]. rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ E HA). }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HA1 (wren_wk1 _ _ _ Hw2)) as HA2.
  assert (Hv1 : typ (evar (wk A) kA :: evar A kA :: G) (tvar 1) (wk (wk A)) kA).
  { apply ty_var; [exact Hw2 | apply look_there; apply look_here]. }
  assert (Hv0 : typ (evar (wk A) kA :: evar A kA :: G) (tvar 0) (wk (wk A)) kA).
  { apply ty_var; [exact Hw2 | apply look_here]. }
  assert (Hp2 : haspred (evar (wk A) kA :: evar A kA :: G) Pc) by (repeat apply hp_var; exact Hp).
  pose proof (c_isty _ _ _ Hp2 Hw2 (isty_id_e _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HA2) (e_typ _ _ _ _ Hv1)
                                     (e_typ _ _ _ _ Hv0))) as HI.
  apply wrenc_ext; [exact w2 | exact HI |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  apply (c_tyeq _ _ _ _ Hp2 Hw2). apply tyeq_decode. apply cong_id.
  - apply tyeq_code_e; [apply hp_here|]. exact (e_tyeq _ _ _ _ (tyeq_wk _ _ _ _ _ _ (tyeq_wk _ _ _ _ _ _ E HA) HA1)).
  - apply eq_refl'. exact (e_typ _ _ _ _ Hv1).
  - apply eq_refl'. exact (e_typ _ _ _ _ Hv0).
Qed.

(** ** [H] at [¶] *)

Lemma cong_H_c G P A a a' b e e' k : haspred G Pc -> isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k ->
  typ (elock Mflat :: G) b A k -> tmeq (elock Mflat :: G) a a' A k ->
  tmeq G e e' (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
  tmeq G (tH P k a e) (tH P k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)).
Proof. intros; destruct P; [apply cong_Hc | apply cong_He]; assumption. Qed.

Lemma HP_tyeq_c G A a b T kn X x y : haspred G Pc -> wf G -> rel kn -> redTy G T (tid kP X x y) kn ->
  typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
  tyeq G (tid kP (tflat kP A) (tfint a) (tfint b)) (tid kP X (tfint a) y) (kT 0).
Proof.
  intros Hp Hw Hkn RT Tb Ta. apply c_tyeq; [exact Hp | exact Hw |].
  assert (Hpe : haspred (erestr Pe :: G) Pe) by apply hp_here.
  pose proof (typ_flat_e _ _ _ _ Tb) as Tb'. pose proof (typ_flat_e _ _ _ _ Ta) as Ta'.
  pose proof (hp_lock Mflat _ _ Hpe) as Hpf.
  pose proof (e_typ_isty _ _ _ _ Hpf Tb') as HA.
  pose proof (flat_isty_e _ _ _ Hpe HA) as HiF.
  destruct (inv_id _ _ _ _ _ _ _ Hpe (rel_notP _ Hkn) (e_redTy _ _ _ _ RT)) as (_ & HX & _ & Ty).
  pose proof (tyeq_prop _ _ _ Hpe HiF HX) as EFX.
  pose proof (haspred_any _ Pc Hpe) as Hc'.
  apply tyeq_decode, cong_id.
  - apply tyeq_code_e; [exact Hpe | exact EFX].
  - apply eq_refl'. exact (ty_fint _ _ _ _ HA Ta').
  - apply prop_irr; [exact Hc' | exact HiF | exact (ty_fint _ _ _ _ HA Tb') |].
    eapply ty_conv; [exact Ty | apply tyeq_sym; exact EFX].
Qed.

(** ** [♭]-instantiation of a motive at [¶] *)

Lemma flatinst_tyeq_c G A k C C' kC : haspred G Pc -> isty (elock Mflat :: G) A k ->
  tyeq (evar (tflat k A) k :: G) C C' kC -> tyeq (ecrisp A k :: G) (flatinst C) (flatinst C') kC.
Proof.
  intros Hp HA E. pose proof (wf_inv_lock _ _ (isty_wf _ _ _ HA)) as Hw.
  apply (c_tyeq_mid [ecrisp A k] G _ _ _ I Hp (wf_crisp _ _ _ Hw HA)). cbn [app].
  apply flatinst_tyeq; [apply hp_here | exact (isty_flat_e _ _ _ HA) |].
  exact (tyeq_bind_e [evar (tflat k A) k] G _ _ _ E).
Qed.

(** ** Soundness of neutral eliminations at [¶] *)

(** ** Context conversion for the branch of [unpack] *)

Lemma wrenc_ex_conv_c G A A2 B B2 kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq G A A2 kA -> tyeq (evar A kA :: G) B B2 k ->
  wrenc (evar (wk B) k :: evar (wk A) kA :: evar A kA :: G) (upr_n 3 (fun n => n))
        (evar (wk B2) k :: evar (wk A2) kA :: evar A2 kA :: G).
Proof.
  intros HA HB EA EB. pose proof (isty_wf _ _ _ HA) as Hw. cbn [upr_n].
  pose proof (wrenc_head G A2 A kA Hw HA EA) as w1.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  pose proof (ren_isty _ _ _ _ _ HA (wren_wk1 _ _ _ Hw1)) as HA1.
  assert (w2 : wrenc (evar (wk A) kA :: evar A kA :: G) (upr (upr (fun n => n))) (evar (wk A2) kA :: evar A2 kA :: G)).
  { apply wrenc_ext; [exact w1 | exact HA1 |]. rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ EA HA). }
  pose proof (wf_var _ _ _ Hw1 HA1) as Hw2.
  pose proof (ren_isty _ _ _ _ _ HB (wren_wk1 _ _ _ Hw2)) as HB1.
  apply wrenc_ext; [exact w2 | exact HB1 |].
  rewrite (ren_var_id _ (upr (upr (fun n => n)))) by (intros [|[|n]]; reflexivity).
  exact (tyeq_wk _ _ _ _ _ _ EB HA1).
Qed.

Lemma tyeq_uprS_c D FA FB kA k X Y kC : wf D -> isty D FA kA -> isty (evar FA kA :: D) FB k ->
  tyeq (evar FB k :: evar FA kA :: D) X Y kC ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) X) (ren (upr S) Y) kC.
Proof.
  intros Hw HFA HFB H.
  pose proof (wf_var _ _ _ Hw HFA) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  pose proof (wf_var _ _ _ Hw1 HwA) as Hw2.
  pose proof (wren_wk1 _ _ _ Hw2) as w1.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  pose proof (wren_up_isty _ _ _ _ _ HwB w1) as w2.
  apply tyeq_phase_sharp, tyeq_wkr. exact (ren_tyeq _ _ _ _ _ _ H w2).
Qed.

Section NeSoundC.
  Variables (G : ctx) (Hp : haspred G Pc) (Hw : wf G).

  Lemma L_app_c kB n a va T kn kA F B n2 a2 T2 kn2 kA2 F2 B2 :
    notP kn -> redTy G T (tpi kA kB F B) kn -> redTy G T2 (tpi kA2 kB F2 B2) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn -> (forall k2 u, nfC G u F k2 va -> samecls kA k2 -> tmeq G a u F kA) ->
    nfC G a2 F2 kA2 va ->
    tyeq G (inst1 B a) (inst1 B2 a2) kB /\ tmeq G (tapp kB n a) (tapp kB n2 a2) (inst1 B a) kB.
  Proof.
    intros Hkn R R2 Hs ET En IHa Ha2.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_pi _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ _ (redTy_refl _ _ _ HiX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2 E3. subst kA2 F2 B2.
    pose proof (nfC_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EF)) as Ha2'.
    pose proof (IHa _ _ Ha2' (samecls_refl _)) as Ea.
    destruct (inv_pi_c _ _ _ Hp Hw Hkn _ _ _ _ R) as (Hkle & HF & HB).
    split.
    - eapply tyeq_trans; [exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HB) (e_tmeq _ _ _ _ _ Ea))|].
      exact (body_at _ _ _ _ _ _ _ Hpw (nfC_typ _ _ _ _ _ Ha2')).
    - eapply cong_app; [exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_pi_c _ Hp _ _ _ _ HF HB) En) | exact Ea | exact HB].
  Qed.

  Lemma L_inst_c kB n a T kn kA F B n2 a2 T2 kn2 kA2 F2 B2 :
    notP kn -> redTy G T (tfall kA kB F B) kn -> redTy G T2 (tfall kA2 kB F2 B2) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn -> typ G n (tfall kA kB F B) (kpi kA kB) ->
    typ G a F kA -> typ G a2 F2 kA2 ->
    tyeq G (inst1 B a) (inst1 B2 a2) kB /\ tmeq G (tinst kB n a) (tinst kB n2 a2) (inst1 B a) kB.
  Proof.
    intros Hkn R R2 Hs ET En Tn Ta Ta2.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_fall _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ _ (redTy_refl _ _ _ HiX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2 E3. subst kA2 F2 B2.
    pose proof (ty_conv _ _ _ _ _ Ta2 (tyeq_sym _ _ _ _ EF)) as Ta2'.
    destruct (inv_fall_c _ _ _ Hp Hw Hkn _ _ _ _ R) as (Hkle & HF & HB & HC).
    pose proof (c_fall_cst _ _ _ Hp Hw Hkn _ _ _ _ _ _ R Ta Ta2') as EI.
    split.
    - eapply tyeq_trans; [exact EI | exact (body_at _ _ _ _ _ _ _ Hpw Ta2')].
    - eapply Typing.eq_trans; [exact (fall_irr_adm _ _ _ _ _ _ _ _ Hp Tn HB (tyeq_phase_sharp _ _ _ _ _ HC) Ta Ta2')|].
      eapply eq_conv; [| apply tyeq_sym; exact EI].
      eapply cong_inst; [exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_fall_c _ Hp _ _ _ _ HF HB HC) En)
                        | apply eq_refl'; exact Ta2' | exact HB | exact (tyeq_phase_sharp _ _ _ _ _ HC)].
  Qed.

  Lemma L_sig_c kA kB n T kn F B n2 T2 kn2 F2 B2 :
    notP kn -> redTy G T (tsig kA kB F B) kn -> redTy G T2 (tsig kA kB F2 B2) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn -> typ G n2 (tsig kA kB F2 B2) (ksig kA kB) ->
    tyeq G F F2 kA /\ tmeq G (tfst kA kB n) (tfst kA kB n2) F kA /\
    tyeq G (inst1 B (tfst kA kB n)) (inst1 B2 (tfst kA kB n2)) kB /\
    tmeq G (tsnd kA kB n) (tsnd kA kB n2) (inst1 B (tfst kA kB n)) kB.
  Proof.
    intros Hkn R R2 Hs ET En Tn2.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_sig _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ _ (redTy_refl _ _ _ HiX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E2 E3. subst F2 B2.
    destruct (inv_sig_c _ _ _ Hp Hw Hkn _ _ _ _ R) as (Hkle & HF & HB).
    destruct (inv_sig_c _ _ _ Hp Hw (samecls_notP _ _ Hs Hkn) _ _ _ _ R2) as (_ & HF2 & HB2).
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_sig_c _ Hp _ _ _ _ HF HB) En) as Es.
    pose proof (cong_fst _ _ _ _ _ _ _ Es HF HB) as Ef.
    assert (Tf2 : typ G (tfst kA kB n2) F kA).
    { eapply ty_conv; [eapply ty_fst; [exact Tn2 | exact HF2 | exact HB2] | apply tyeq_sym; exact EF]. }
    split; [exact EF|]. split; [exact Ef|]. split.
    - eapply tyeq_trans; [exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ (tyeq_refl _ _ _ HB) (e_tmeq _ _ _ _ _ Ef))|].
      exact (body_at _ _ _ _ _ _ _ Hpw Tf2).
    - exact (cong_snd _ _ _ _ _ _ _ Es HF HB).
  Qed.

  Lemma L_unbox_c n T kn k0 A0 n2 T2 kn2 k02 A02 :
    notP kn -> redTy G T (topen Pc k0 A0) kn -> redTy G T2 (topen Pc k02 A02) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn ->
    k0 = k02 /\ tyeq G A0 A02 k0 /\ tmeq G (tunbox Pc n) (tunbox Pc n2) A0 k0.
  Proof.
    intros Hkn R R2 Hs ET En.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_open _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ (redTy_refl _ _ _ HiX)) as (A0' & R' & E0).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2. subst k02 A02.
    destruct (inv_open_c _ _ _ Hp Hw Hkn _ _ _ R) as (Hkle & HA0c).
    pose proof (isty_discharge _ _ _ _ Hp HA0c) as HA0.
    split; [reflexivity|]. split; [exact (c_tyeq _ _ _ _ Hp Hw E0)|].
    apply cong_unbox; [| exact Hp | exact HA0].
    exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_open_c _ Hp _ _ _ Hw (e_isty _ _ _ HA0)) En).
  Qed.

  Lemma L_case_c k kC A B C l r n T kn vC vl vr A2 B2 C2 l2 r2 n2 T2 kn2 :
    notP kn -> tyeqk G T (tsum k A B) kn -> typ G n (tsum k A B) k -> sumsort k -> elimok k kC ->
    nfE (erestr Pe :: evar (tsum k A B) k :: G) C (tsort kC) (usort kC) vC ->
    samecls kn kn2 -> tyeqk G T2 (tsum k A2 B2) kn2 -> tyeqk G T T2 kn -> tmeq G n n2 T kn ->
    nfE (erestr Pe :: evar (tsum k A2 B2) k :: G) C2 (tsort kC) (usort kC) vC ->
    (forall k2 u, nfC (evar A k :: G) u (subst (sinlI k) C) k2 vl -> samecls kC k2 ->
       tmeq (evar A k :: G) l u (subst (sinlI k) C) kC) ->
    nfC (evar A2 k :: G) l2 (subst (sinlI k) C2) kC vl ->
    (forall k2 u, nfC (evar B k :: G) u (subst (sinrI k) C) k2 vr -> samecls kC k2 ->
       tmeq (evar B k :: G) r u (subst (sinrI k) C) kC) ->
    nfC (evar B2 k :: G) r2 (subst (sinrI k) C2) kC vr ->
    tyeq G (inst1 C n) (inst1 C2 n2) kC /\
    tmeq G (tcase k kC A B C l r n) (tcase k kC A2 B2 C2 l2 r2 n2) (inst1 C n) kC.
  Proof.
    intros Hkn Hc Tn Hs He HC Hs2 Hc2 ET En HC2 IHl Hl2 IHr Hr2.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_cls _ _ _ _ _ Hs2 Hc2)))
      as [m Em].
    pose proof (c_typ_isty _ _ _ _ Hp Tn) as HS.
    destruct (inv_sum_c _ _ _ Hp Hw (sumsort_notP _ Hs) _ _ _ (redTy_refl _ _ _ HS)) as (_ & HA & HB).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiS.
    destruct (c_inv_sum _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ (redTy_refl _ _ _ HiS)) as (A1' & A2' & R' & EA & EB).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <-.
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HSj.
    destruct (inv_sum_c _ _ _ Hp Hw (notP_kcls _ _ Hkn) _ _ _ (redTy_refl _ _ _ HSj)) as (Hkj & _ & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HS) as Es.
    assert (ESum : tyeq G (tsum k A B) (tsum k A2 B2) k).
    { apply (c_tyeq _ _ _ _ Hp Hw). apply tyeq_decode, cong_sum;
        [exact Hs | apply tyeq_code_e; [apply hp_here | apply e_tyeq; assumption] ..]. }
    assert (HC2' : nfE (erestr Pe :: evar (tsum k A B) k :: G) C2 (tsort kC) (usort kC) vC).
    { pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) HC2 (hp_here _ _)
                   (wrenc_restr Pe _ _ _ (wrenc_head _ _ _ _ Hw HS ESum))) as H'.
      rewrite !ren_upr_id' in H'. apply H'. apply tyeq_refl_usort. apply wf_restr. apply wf_var; [exact Hw | exact HS]. }
    pose proof (tyeq_decode_erased _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_sound _ _ _ _ _ _ (hp_here _ _) HC HC2')) as EC.
    pose proof (IHl _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hl2 Hp HA EA) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinl_tyeq_c _ Hp _ _ _ _ _ _ Hs HA HB EC))) (samecls_refl _)) as El.
    pose proof (IHr _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hr2 Hp HB EB) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinr_tyeq_c _ Hp _ _ _ _ _ _ Hs HA HB EC))) (samecls_refl _)) as Er.
    split; [exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EC (e_tmeq _ _ _ _ _ Es))
           | exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs He EA EB EC El Er Es)].
  Qed.

  Lemma L_J_c kA kB A B d a b e T kn vB vd va vb A2 B2 d2 a2 b2 e2 T2 kn2 :
    notP kn -> tyeqk G T (tid kA A a b) kn -> typ G e (tid kA A a b) (kT (lvl kA)) ->
    nfE (erestr Pe :: Jctx G A kA) B (tsort kB) (usort kB) vB ->
    samecls kn kn2 -> tyeqk G T2 (tid kA A2 a2 b2) kn2 -> tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    nfE (erestr Pe :: Jctx G A2 kA) B2 (tsort kB) (usort kB) vB ->
    (forall k2 u, nfC (evar A kA :: G) u (reflinst kA B) k2 vd -> samecls kB k2 ->
       tmeq (evar A kA :: G) d u (reflinst kA B) kB) ->
    nfC (evar A2 kA :: G) d2 (reflinst kA B2) kB vd ->
    (forall k2 u, nfC G u A k2 va -> samecls kA k2 -> tmeq G a u A kA) -> nfC G a2 A2 kA va ->
    (forall k2 u, nfC G u A k2 vb -> samecls kA k2 -> tmeq G b u A kA) -> nfC G b2 A2 kA vb ->
    tyeq G (inst3 B a b e) (inst3 B2 a2 b2 e2) kB /\
    tmeq G (tJ kA kB A B d a b e) (tJ kA kB A2 B2 d2 a2 b2 e2) (inst3 B a b e) kB.
  Proof.
    intros Hkn Hc Te HB Hs2 Hc2 ET En HB2 IHd Hd2 IHa Ha2 IHb Hb2.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_cls _ _ _ _ _ Hs2 Hc2)))
      as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiI.
    destruct (c_inv_id _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ _ (redTy_refl _ _ _ HiI)) as (A0' & a' & b' & R' & EA & _ & _).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <- <-.
    pose proof (c_typ_isty _ _ _ _ Hp Te) as HI.
    destruct (inv_id_c _ _ (kT (lvl kA)) Hp Hw I _ _ _ _ (redTy_refl _ _ _ HI)) as (_ & HA & _).
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HIj.
    destruct (inv_id_c _ _ _ Hp Hw (notP_kcls _ _ Hkn) _ _ _ _ (redTy_refl _ _ _ HIj)) as (Hkj & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HI) as Ee.
    pose proof (IHa _ _ (nfC_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Ea.
    pose proof (IHb _ _ (nfC_conv _ _ _ _ _ _ Hb2 Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Eb.
    assert (HB2' : nfE (erestr Pe :: Jctx G A kA) B2 (tsort kB) (usort kB) vB).
    { pose proof (wrenc_Jctx_conv_c _ _ _ _ Hp HA EA) as wJ.
      pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kB) HB2 (hp_here _ _) (wrenc_restr Pe _ _ _ wJ)) as H'.
      rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id.
      apply H'. apply tyeq_refl_usort. apply wf_restr. exact (wrenc_wf _ _ _ wJ). }
    assert (HpJ : haspred (Jctx G A kA) Pc) by (unfold Jctx; repeat apply hp_var; exact Hp).
    pose proof (tyeq_decode_erased _ _ _ _ HpJ (nfE_sound _ _ _ _ _ _ (hp_here _ _) HB HB2')) as EB.
    pose proof (IHd _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hd2 Hp HA EA) (hp_var _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (reflinst_tyeq_c _ Hp _ _ _ _ _ HA EB))) (samecls_refl _)) as Ed.
    split; [exact (inst3_tyeq_c _ Hp _ _ _ _ _ _ _ _ _ _ _ HA EB (e_tmeq _ _ _ _ _ Ea) (e_tmeq _ _ _ _ _ Eb)
                     (e_tmeq _ _ _ _ _ Ee))
           | exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EA EB Ed Ea Eb Ee)].
  Qed.

  Lemma L_H_c P k A a b e T kn X x y X1 A1 va a2 e2 T2 kn2 X2 x2 y2 X12 A12 :
    rel kn -> notP k -> redTy G T (tid k X x y) kn -> redTy G X (tflat k X1) k ->
    redTy (elock Mflat :: G) X1 (topen P k A1) k ->
    tyeqk G T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) kn ->
    typ G e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k -> nfC (elock Mflat :: G) a A1 k va ->
    samecls kn kn2 -> redTy G T2 (tid k X2 x2 y2) kn2 -> redTy G X2 (tflat k X12) k ->
    redTy (elock Mflat :: G) X12 (topen P k A12) k -> nfC (elock Mflat :: G) a2 A12 k va ->
    tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    (forall k2 u, nfC (elock Mflat :: G) u A1 k2 va -> samecls k k2 -> tmeq (elock Mflat :: G) a u A1 k) ->
    tyeq G (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (tid k (tflat k A12) (tfint a2) (Hend P k X12 A12 y2)) (kT (lvl k)) /\
    tmeq G (tH P k a e) (tH P k a2 e2) (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (kT (lvl k)).
  Proof.
    intros Hkn Hk RT RX RX1 Hc Te Tb Ha Hs RT2 RX2 RX12 Ha2 ET En IHa.
    pose proof (hp_lock Mflat _ _ Hp) as Hpf. pose proof (wf_lock _ Mflat Hw) as Hwf.
    assert (Hpe : haspred (erestr Pe :: G) Pe) by apply hp_here.
    pose proof (hp_lock Mflat _ _ Hpe) as Hpef.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs RT RT2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_id _ _ _ _ Hp Hw (notP_kcls _ _ (rel_notP _ Hkn)) Em _ _ _ _ (redTy_refl _ _ _ HiX))
      as (X' & x' & y' & R' & EX & _ & Ey).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2 E3. subst X2 x2 y2.
    destruct (c_inv_flat _ _ _ _ Hp Hw Hk EX _ _ RX) as (X1'' & R1 & EX1).
    pose proof (redTy_det _ _ _ _ _ _ R1 I RX2 I) as E. injection E as E1. subst X12.
    destruct (c_inv_open _ _ _ _ Hpf Hwf Hk EX1 _ _ _ RX1) as (A1'' & R'' & EA1).
    pose proof (redTy_det _ _ _ _ _ _ R'' I RX12 I) as E. injection E as E1. subst A12.
    pose proof (c_tyeq _ _ _ _ Hpf Hwf EA1) as EA1c.
    pose proof (IHa _ _ (nfC_conv _ _ _ _ _ _ Ha2 Hpf (tyeq_sym _ _ _ _ EA1c)) (samecls_refl _)) as Ea.
    pose proof (nfC_typ _ _ _ _ _ Ha) as Ta0. pose proof (c_typ_isty _ _ _ _ Hpf Ta0) as HA1.
    destruct (H_facts_c _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX RX1 Hc Tb HA1) as (EA1A & EH).
    pose proof RX1 as (_ & HiX1 & _ & EX1o).
    pose proof (proj2 (proj2 (proj2 RX))) as RXt.
    pose proof (Hend_cong _ _ _ _ _ _ _ _ _ Hpe (isty_flat_e _ _ _ HiX1) (tyeq_flat_e _ _ _ _ EX1o)
                  (isty_flat_e _ _ _ HA1) (tyeq_flat_e _ _ _ _ EX1) (tyeq_flat_e _ _ _ _ EA1c)
                  (eq_conv _ _ _ _ _ _ Ey (e_tyeq _ _ _ _ RXt))) as EHH.
    split.
    - apply (c_tyeq _ _ _ _ Hp Hw). apply tyeq_decode, cong_id.
      + apply cong_flat, tyeq_code_e; [exact Hpef | exact (tyeq_flat_e _ _ _ _ EA1c)].
      + apply cong_fint; [exact (isty_flat_e _ _ _ HA1) | exact (tmeq_flat_e _ _ _ _ _ Ea)].
      + exact EHH.
    - pose proof (ty_conv _ _ _ _ _ Ta0 EA1A) as Ta.
      pose proof (c_typ_isty _ _ _ _ Hpf Tb) as HA.
      pose proof (cong_H_c _ _ _ _ _ _ _ _ _ Hp HA Ta Tb (eq_conv _ _ _ _ _ _ Ea EA1A)
                    (tmeq_tyeqk _ _ _ _ _ _ _ (rel_samecls_kT _ _ Hkn) En Hc (c_typ_isty _ _ _ _ Hp Te))) as E1.
      eapply eq_conv; [exact E1|]. apply (c_tyeq _ _ _ _ Hp Hw). apply tyeq_decode, cong_id.
      + apply cong_flat, tyeq_code_e; [exact Hpef | apply tyeq_sym; exact (tyeq_flat_e _ _ _ _ EA1A)].
      + apply eq_refl'. exact (e_typ _ _ _ _ (ty_fint _ _ _ _ HA Ta)).
      + apply Typing.eq_sym. eapply eq_conv; [exact EH|].
        apply tyeq_decode, cong_flat, tyeq_code_e; [exact Hpef | exact (tyeq_flat_e _ _ _ _ EA1A)].
  Qed.

  Lemma L_HP_c P A a b e T kn X x y A2 a2 b2 e2 T2 kn2 X2 x2 y2 :
    rel kn -> redTy G T (tid kP X x y) kn ->
    tyeqk G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) kn ->
    typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
    samecls kn kn2 -> redTy G T2 (tid kP X2 x2 y2) kn2 ->
    tyeqk G T2 (tid kP (tflat kP (topen P kP A2)) (tfint (tbox P a2)) (tfint (tbox P b2))) kn2 ->
    typ (elock Mflat :: G) b2 A2 kP -> typ (elock Mflat :: G) a2 A2 kP ->
    tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    tyeq G (tid kP X (tfint a) y) (tid kP X2 (tfint a2) y2) (kT 0) /\
    tmeq G (tH P kP a e) (tH P kP a2 e2) (tid kP X (tfint a) y) (kT 0).
  Proof.
    intros Hkn RT Hc Te Tb Ta Hs RT2 Hc2 Tb2 Ta2 ET En.
    destruct kn as [i| |]; [| contradiction ..]. destruct kn2 as [i2| |]; cbn in Hs; try contradiction.
    pose proof (Nat.le_max_l i i2) as L1. pose proof (Nat.le_max_r i i2) as L2.
    destruct (L_HP (erestr Pe :: G) (hp_here _ _) P A a b e T (kT (max i i2)) X x y A2 a2 b2 e2 T2 X2 x2 y2 I
                (e_redTy _ _ _ _ (redTy_liftT_le _ _ _ _ _ L1 RT)) (tyeqk_rel _ _ _ (kT i) I (tyeqk_e _ _ _ _ Hc))
                (e_typ _ _ _ _ Te) (typ_flat_e _ _ _ _ Tb) (typ_flat_e _ _ _ _ Ta)
                (e_redTy _ _ _ _ (redTy_liftT_le _ _ _ _ _ L2 RT2)) (tyeqk_rel _ _ _ (kT i2) I (tyeqk_e _ _ _ _ Hc2))
                (typ_flat_e _ _ _ _ Tb2) (typ_flat_e _ _ _ _ Ta2) (e_tmeq _ _ _ _ _ (tmeq_liftT_le _ _ _ _ _ _ L1 En)))
      as [ET0 _].
    split; [exact (c_tyeq _ _ _ _ Hp Hw ET0)|].
    pose proof (hp_lock Mflat _ _ Hp) as Hpf. pose proof (wf_lock _ Mflat Hw) as Hwf.
    pose proof (c_typ_isty _ _ _ _ Hpf Ta) as HA. pose proof (c_typ_isty _ _ _ _ Hpf Ta2) as HA2.
    pose proof (c_tyeq _ _ _ _ Hpf Hwf (tyeq_prop _ _ _ (hp_here _ _) (e_isty _ _ _ HA2) (e_isty _ _ _ HA))) as EAA.
    pose proof (prop_irr _ _ _ _ Hpf HA Ta (ty_conv _ _ _ _ _ Ta2 EAA)) as Ea.
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (I : samecls (kT i) (kT 0)) En Hc (c_typ_isty _ _ _ _ Hp Te)) as Ee.
    eapply eq_conv; [exact (cong_H_c _ _ _ _ _ _ _ _ _ Hp HA Ta Tb Ea Ee)|].
    exact (HP_tyeq_c _ _ _ _ _ (kT i) _ _ _ Hp Hw I RT Tb Ta).
  Qed.

  Lemma L_sel_c n T kn k0 A0 n2 T2 kn2 k02 A02 :
    notP kn -> redTy G T (tsharp k0 A0) kn -> typ G n (tsharp k0 A0) k0 -> redTy G T2 (tsharp k02 A02) kn2 ->
    samecls kn kn2 -> tyeqk G T T2 kn -> tmeq G n n2 T kn ->
    k0 = k02 /\ tyeq G A0 A02 k0 /\ tmeq G (tsel n) (tsel n2) A0 k0.
  Proof.
    intros Hkn R Tn R2 Hs ET En.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_sharp _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ (redTy_refl _ _ _ HiX)) as (A0' & R' & E0).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2. subst k02 A02.
    destruct (inv_sharp_c _ _ _ Hp Hw Hkn _ _ R) as (Hkle & HA0).
    pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    pose proof (c_typ_isty _ _ _ _ Hp Tn) as HS.
    split; [reflexivity|]. split; [exact E0|].
    apply cong_sel; [exact (isty_flat_c _ Hp _ _ HA0) |].
    apply (tmeq_flat_c _ Hp). exact (tmeq_down _ _ _ _ _ _ _ R Hkle HS En).
  Qed.

  Lemma L_flet_c kC k A C M N T kn vC vN A2 C2 M2 N2 T2 kn2 :
    notP kn -> notP k -> tyeqk G T (tflat k A) kn -> typ G M (tflat k A) k -> isty (elock Mflat :: G) A k ->
    nfE (erestr Pe :: evar (tflat k A) k :: G) C (tsort kC) (usort kC) vC ->
    samecls kn kn2 -> tyeqk G T2 (tflat k A2) kn2 -> tyeqk G T T2 kn -> tmeq G M M2 T kn ->
    nfE (erestr Pe :: evar (tflat k A2) k :: G) C2 (tsort kC) (usort kC) vC ->
    (forall k2 u, nfC (ecrisp A k :: G) u (flatinst C) k2 vN -> samecls kC k2 ->
       tmeq (ecrisp A k :: G) N u (flatinst C) kC) ->
    nfC (ecrisp A2 k :: G) N2 (flatinst C2) kC vN ->
    tyeq G (inst1 C M) (inst1 C2 M2) kC /\
    tmeq G (tflet kC k A C M N) (tflet kC k A2 C2 M2 N2) (inst1 C M) kC.
  Proof.
    intros Hkn Hk Hc TM HA HC Hs2 Hc2 ET En HC2 IHN HN2.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_cls _ _ _ _ _ Hs2 Hc2)))
      as [m Em].
    pose proof (c_typ_isty _ _ _ _ Hp TM) as HF.
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiF.
    destruct (c_inv_flat _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ (redTy_refl _ _ _ HiF)) as (A0' & R' & EA).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <-.
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HFj.
    destruct (inv_flat_c _ _ _ Hp Hw (notP_kcls _ _ Hkn) _ _ (redTy_refl _ _ _ HFj)) as (Hkj & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HF) as EM.
    pose proof (tyeq_flat_cong_c _ Hp Hw _ _ _ EA) as EF.
    assert (HC2' : nfE (erestr Pe :: evar (tflat k A) k :: G) C2 (tsort kC) (usort kC) vC).
    { pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) HC2 (hp_here _ _)
                   (wrenc_restr Pe _ _ _ (wrenc_head _ _ _ _ Hw HF EF))) as H'.
      rewrite !ren_upr_id' in H'. apply H'. apply tyeq_refl_usort. apply wf_restr. apply wf_var; [exact Hw | exact HF]. }
    pose proof (tyeq_decode_erased _ _ _ _ (hp_var _ _ _ _ Hp) (nfE_sound _ _ _ _ _ _ (hp_here _ _) HC HC2')) as EC.
    pose proof (IHN _ _ (nfC_conv _ _ _ _ _ _ (nfC_cctx _ _ _ _ _ _ _ _ HN2 Hp HA EA) (hp_crisp _ _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (flatinst_tyeq_c _ _ _ _ _ _ Hp HA EC))) (samecls_refl _)) as EN.
    split; [exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EC (e_tmeq _ _ _ _ _ EM))
           | exact (cong_flet _ _ _ _ _ _ _ _ _ _ _ HA EA EC EM EN)].
  Qed.

  Lemma L_letbox_c B n b T kn k0 A0 i vB vb B2 n2 b2 T2 kn2 k02 A02 i2 :
    notP kn -> redTy G T (tclosed Pe k0 A0) kn -> isty G A0 k0 ->
    nfE (erestr Pe :: evar (tclosed Pe k0 A0) (kG (lvl k0)) :: G) B (tsort (kG i)) (usort (kG i)) vB ->
    typ G (tletbox Pe B n b) (inst1 B n) (kG i) ->
    samecls kn kn2 -> redTy G T2 (tclosed Pe k02 A02) kn2 ->
    nfE (erestr Pe :: evar (tclosed Pe k02 A02) (kG (lvl k02)) :: G) B2 (tsort (kG i2)) (usort (kG i2)) vB ->
    nfC (evar A02 k02 :: G) b2 (boxinst Pe B2) (kG i2) vb ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn ->
    (forall k2 u, nfC (evar A0 k0 :: G) u (boxinst Pe B) k2 vb -> samecls (kG i) k2 ->
       tmeq (evar A0 k0 :: G) b u (boxinst Pe B) (kG i)) ->
    tyeqk G (inst1 B n) (inst1 B2 n2) (kG i) /\ tmeq G (tletbox Pe B n b) (tletbox Pe B2 n2 b2) (inst1 B n) (kG i).
  Proof.
    intros Hkn R HA0 HB TL Hs R2 HB2 Hb2 ET En IHb.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (c_inv_closed _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ (redTy_refl _ _ _ HiX)) as (A0' & R' & EA0).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as E1 E2. subst k02 A02.
    destruct (inv_closed_c _ _ _ Hp Hw Hkn _ _ _ R) as (Hkle & _).
    pose proof (isty_closed_c _ Hp Pe _ _ HA0) as HC.
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle HC En) as En'.
    pose proof (tyeq_closed_cong_c _ Hp Hw Pe _ _ _ EA0) as EC.
    assert (HB2' : nfE (erestr Pe :: evar (tclosed Pe k0 A0) (kG (lvl k0)) :: G) B2 (tsort (kG i2)) (usort (kG i2)) vB).
    { pose proof (nfE_renc _ _ _ _ _ _ _ (tsort (kG i2)) HB2 (hp_here _ _)
                   (wrenc_restr Pe _ _ _ (wrenc_head _ _ _ _ Hw HC EC))) as H'.
      rewrite !ren_upr_id' in H'. apply H'. apply tyeq_refl_usort. apply wf_restr. apply wf_var; [exact Hw | exact HC]. }
    pose proof (nfE_codeG_sound _ _ _ _ _ _ (hp_here _ _) HB HB2') as EBc.
    pose proof (tyeq_decode_erased _ _ _ _ (hp_var _ _ _ _ Hp) EBc) as EB.
    pose proof (nfC_ctx _ _ _ _ _ _ _ _ Hb2 Hp HA0 EA0) as Hb2a.
    pose proof (nfC_up _ _ _ _ (kG (max i i2)) _ Hb2a (Nat.le_max_r i i2)) as Hb2b.
    pose proof (tyeq_boxinst _ _ _ Pe _ _ (max i i2) (tyeq_sym _ _ _ _ EB) HA0) as EBB.
    pose proof (IHb _ _ (nfC_conv _ _ _ _ _ _ Hb2b (hp_var _ _ _ _ Hp) EBB) I) as Eb.
    pose proof (cong_letbox _ Pe _ _ _ _ _ _ _ _ (max i i2) HA0 EB En'
                  (tmeq_liftG_le _ _ _ _ _ _ (Nat.le_max_l i i2) Eb)) as EL.
    split.
    - exists (max i i2). exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EB (e_tmeq _ _ _ _ _ En')).
    - exact (tmeq_lowerG_le _ _ _ _ _ _ (Nat.le_max_l i i2) (c_typ_isty _ _ _ _ Hp TL) EL).
  Qed.


  Lemma L_unpack_c kA k kC A B C c e T kn vC vc A2 B2 C2 c2 e2 T2 kn2 :
    notP kn -> exirr phc k = false -> tyeqk G T (texists kA k A B) kn -> typ G e (texists kA k A B) (kpi kA k) ->
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    nfE (erestr Pe :: evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) vC ->
    samecls kn kn2 -> tyeqk G T2 (texists kA k A2 B2) kn2 ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A2) kA :: evar A2 kA :: G) (wk B2) (ren (upr S) B2) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B2) k :: evar (wk A2) kA :: evar A2 kA :: G)
      (ren (upr S) c2) (ren (upr (upr S)) c2) (ren (upr S) (subst (packI kA k) C2)) kC ->
    tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    nfE (erestr Pe :: evar (texists kA k A2 B2) (kpi kA k) :: G) C2 (tsort kC) (usort kC) vC ->
    (forall k2 u, nfC (evar B k :: evar A kA :: G) u (subst (packI kA k) C) k2 vc -> samecls kC k2 ->
       tmeq (evar B k :: evar A kA :: G) c u (subst (packI kA k) C) kC) ->
    nfC (evar B2 k :: evar A2 kA :: G) c2 (subst (packI kA k) C2) kC vc ->
    tyeq G (inst1 C e) (inst1 C2 e2) kC /\
    tmeq G (tunpack kA k kC A B C c e) (tunpack kA k kC A2 B2 C2 c2 e2) (inst1 C e) kC.
  Proof.
    intros Hkn Hk Hc Te HA HB Cs Bc HC Hs2 Hc2 Cs2 Bc2 ET En HC2 IHc Hcc2.
    assert (Hke : notP (kpi kA k)) by (destruct k; cbn in Hk |- *; [exact I | exact I | discriminate]).
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_cls _ _ _ _ _ Hs2 Hc2)))
      as [m Em].
    pose proof (c_typ_isty _ _ _ _ Hp Te) as HS.
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiS.
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Em)) as HiS2.
    destruct (c_inv_exists _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) Em _ _ _ _ (redTy_refl _ _ _ HiS)) as (A' & B' & R' & EA & Hpw).
    apply redTy_whnf_eq in R'; [| exact I]. injection R' as <- <-.
    pose proof (wf_var _ _ _ Hw HA) as Hw1.
    assert (EB : tyeq (evar A kA :: G) B B2 k).
    { assert (Tv : typ (evar A kA :: G) (tvar 0) (ren S A) kA) by (apply ty_var; [exact Hw1 | apply look_here]).
      pose proof (Hpw _ _ (wren_wk1 _ _ _ Hw1) (tvar 0) Tv) as E. rewrite !inst1_upS_var0 in E. exact E. }
    destruct (inv_exists_c _ _ _ Hp Hw Hke _ _ _ _ (redTy_refl _ _ _ HS)) as (_ & _ & _ & HCu).
    destruct (inv_exists_c _ _ _ Hp Hw (notP_kcls _ _ Hkn) _ _ _ _ (redTy_refl _ _ _ HiS2)) as (_ & HA2 & HB2 & HCu2).
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HSj.
    destruct (inv_exists_c _ _ _ Hp Hw (notP_kcls _ _ Hkn) _ _ _ _ (redTy_refl _ _ _ HSj)) as (Hkj & _ & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HS) as Es.
    pose proof (tyeq_exists_cong_c _ Hp Hw _ _ _ _ _ _ EA EB
                  (tyeq_bind_e [erestr Pc; evar (wk A) kA; evar A kA] G _ _ _ HCu)
                  (tyeq_bind_e [erestr Pc; evar (wk A2) kA; evar A2 kA] G _ _ _ HCu2)) as ESum.
    assert (HC2' : nfE (erestr Pe :: evar (texists kA k A B) (kpi kA k) :: G) C2 (tsort kC) (usort kC) vC).
    { pose proof (nfE_renc _ _ _ _ _ _ _ (tsort kC) HC2 (hp_here _ _)
                   (wrenc_restr Pe _ _ _ (wrenc_head _ _ _ _ Hw HS ESum))) as H'.
      rewrite !ren_upr_id' in H'. apply H'. apply tyeq_refl_usort. apply wf_restr. apply wf_var; [exact Hw | exact HS]. }
    pose proof (nfE_sound _ _ _ _ _ _ (hp_here _ _) HC HC2') as ECe.
    pose proof (tyeq_decode_erased _ _ _ _ (hp_var _ _ _ _ Hp) ECe) as EC.
    (* the motive at a pack *)
    pose proof (e_isty _ _ _ HA) as HAe.
    pose proof (isty_bind_e [evar A kA] G _ _ HB) as HBe.
    pose proof (ren_tyeq _ _ _ _ _ _ (tyeq_decode _ _ _ _ ECe) (wren_swap1 _ _ _ (e_isty _ _ _ HS))) as ECs.
    rewrite !ren_id in ECs.
    pose proof (packI_tyeq _ _ _ _ _ _ _ _ (hp_here _ _) HAe HBe
                  (tyeq_bind_e [erestr Pc; evar (wk A) kA; evar A kA] G _ _ _ HCu) ECs) as EPCe.
    pose proof (wf_var _ _ _ Hw1 HB) as Hw2.
    pose proof (c_tyeq_mid [evar B k; evar A kA] G _ _ _ I Hp Hw2 EPCe) as EPC.
    pose proof (IHc _ _ (nfC_ctx2 _ _ _ _ _ _ _ _ _ _ _ _ Hcc2 Hp HA HB EA EB EPC) (samecls_refl _)) as Ec.
    (* the body premise of the right-hand side, in the left-hand context *)
    pose proof (wrenc_ex_conv_c _ _ _ _ _ _ _ HA HB EA EB) as W3.
    pose proof (wrenc_restr Pc _ _ _ (wrenc_lock Msharp _ _ _ W3)) as W5.
    pose proof (renc_tmeq _ _ _ _ _ _ _ Bc2 W5) as Bc2'.
    rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in Bc2' by apply upr_n_id.
    pose proof (tyeq_uprS_c _ _ _ _ _ _ _ _ Hw HA HB (tyeq_sym _ _ _ _ EPC)) as EU.
    split.
    - exact (inst_tyeq_c _ Hp _ _ _ _ _ _ _ EC (e_tmeq _ _ _ _ _ Es)).
    - apply cong_unpack; [exact EA | exact EB | exact Cs | exact Cs2 | exact EC | exact Ec | exact Bc
                         | eapply eq_conv; [exact Bc2' | exact EU] | exact Es].
  Qed.
End NeSoundC.
