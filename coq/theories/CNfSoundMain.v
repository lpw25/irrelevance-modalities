(** * Soundness of normal forms at [¶]-worlds: terms with the same normal
    form are equal, and so are types with the same shape. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReCumul NValid NFundMain NEInv ShapeTransparency
  CTy CNf CNfDet CNfAux CNfRen CNfSound.

Ltac inv2C H := inversion H; subst; repeat detC_step;
  try (match goal with N : nfneC _ _ _ _ _ |- _ => solve [inversion N] end);
  try (match goal with N : nfcC _ _ _ _ |- _ => solve [inversion N] end).

Ltac getIHC Hn IHn Hp :=
  match goal with H2 : nfneC _ _ _ _ _ |- _ =>
    tryif constr_eq H2 Hn then fail else
    let r := fresh in pose proof (IHn Hp _ _ _ H2) as r;
    let Hs := fresh "Hs" in let ET := fresh "ET" in let En := fresh "En" in destruct r as (Hs & ET & En)
  end.

Ltac ne_done E1 E2 := split; [apply samecls_refl|]; split; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) E1) | exact E2].

(** Two types with shape normal forms that are equal. *)
Lemma tyeq_via G A B W W' k : redTy G A W k -> redTy G B W' k -> tyeq G W W' k -> tyeq G A B k.
Proof.
  intros R R' E. eapply tyeq_trans; [exact (proj2 (proj2 (proj2 R)))|].
  eapply tyeq_trans; [exact E | apply tyeq_sym; exact (proj2 (proj2 (proj2 R')))].
Qed.

Theorem nfC_sound :
  (forall G t A k v, nfC G t A k v -> haspred G -> forall k2 u, nfC G u A k2 v -> samecls k k2 -> tmeq G t u A k) /\
  (forall G w k' v, nfcC G w k' v -> haspred G -> forall w', nfcC G w' k' v ->
     typ G w (tsort k') (usort k') -> typ G w' (tsort k') (usort k') -> tmeq G w w' (tsort k') (usort k')) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G -> forall n' T' kn', nfneC G n' v T' kn' ->
     samecls kn kn' /\ tyeqk G T T' kn /\ tmeq G n n' T kn) /\
  (forall G A k v, nfT G A k v -> haspred G -> forall B, nfT G B k v -> tyeq G A B k).
Proof.
  apply nfC_ind4.
  - (* irr *) intros G t A Ht Hp k2 u Hu Hs. inv2C Hu.
    apply prop_irr; [exact Hp | exact (c_typ_isty _ _ _ _ Hp Ht) | exact Ht | assumption].
  - (* code *) intros G t A k k' w v Hk R RT Hc IHc Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ (proj1 (proj2 RT))) as Hw.
    pose proof (inv_U _ _ _ _ Hp Hk R) as Hku.
    match type of R with redTy _ _ (tsort ?kk) _ => pose proof (isty_usort _ kk Hw) as HU end.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    pose proof (tm_down _ _ _ _ _ _ R Hku HU (proj1 (proj2 (proj2 RT)))) as Tw.
    match goal with RT' : redTmC G u ?w' A k2, Hc' : nfcC G ?w' _ v |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hku HU (typ_samecls _ _ _ _ _ Hs HA (proj1 (proj2 (proj2 RT'))))) as Tw';
      exact (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT' (tmeq_up _ _ _ _ _ _ _ R Hku (IHc Hp _ Hc' Tw Tw'))) end.
  - (* pi *) intros G t A k kA kB F B vb Hk Tt R Hb IHb Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (isty_pi_c _ _ _ _ _ HF HB) as HP.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    match goal with Tu : typ G u A k2, Hb' : nfC _ (tapp _ (wk u) _) _ _ _ |- _ =>
      apply pi_eta; [exact HF | exact (tm_down _ _ _ _ _ _ R Hkle HP Tt)
                    | exact (tm_down _ _ _ _ _ _ R Hkle HP (typ_samecls _ _ _ _ _ Hs HA Tu))
                    | exact (IHb (hp_var _ _ _ Hp) _ _ Hb' (samecls_refl _))] end.
  - (* sig *) intros G t A k kA kB F B v1 v2 Hk Tt R H1 IH1 H2 IH2 Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (isty_sig_c _ _ _ _ _ HF HB) as HP.
    match goal with Tu : typ G u A k2, H1' : nfC G (tfst _ _ u) _ _ _, H2' : nfC G (tsnd _ _ u) _ _ _ |- _ =>
      pose proof (tm_down _ _ _ _ _ _ R Hkle HP (typ_samecls _ _ _ _ _ Hs HA Tu)) as Tu';
      pose proof (IH1 Hp _ _ H1' (samecls_refl _)) as E1;
      pose proof (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) E1) as EI;
      pose proof (IH2 Hp _ _ (nfC_conv _ _ _ _ _ _ H2' Hp (tyeq_sym _ _ _ _ EI)) (samecls_refl _)) as E2 end.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HP Tt) as Tt'.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply sig_eta; [exact Tt' | exact HF | exact HB]|].
    eapply Typing.eq_trans; [| apply Typing.eq_sym, sig_eta; [exact Tu' | exact HF | exact HB]].
    apply cong_pair; assumption.
  - (* unit *) intros G t A k Hk Tt R Hp k2 u Hu Hs. inv2C Hu.
    pose proof (typ_wf _ _ _ _ Tt) as Hw. pose proof (redTy_isty_l _ _ _ _ R) as HA.
    pose proof (inv_unitT _ _ _ Hp Hk R) as Hkle.
    pose proof (isty_unitT _ Hw) as HU.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    eapply Typing.eq_trans; [apply unitT_eta; exact (tm_down _ _ _ _ _ _ R Hkle HU Tt)|].
    apply Typing.eq_sym, unitT_eta.
    match goal with Tu : typ G u A k2 |- _ => exact (tm_down _ _ _ _ _ _ R Hkle HU (typ_samecls _ _ _ _ _ Hs HA Tu)) end.
  - (* inl *) intros G t A k k0 A1 A2 a va Hk R RT Ha IHa Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sum _ _ _ _ _ _ Hp Hk R) as (Hkle & HA1 & HA2).
    match goal with RT' : redTmC G u (tinl _ ?a') A k2, Ha' : nfC G ?a' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      apply cong_inl; [exact (notP_kle_sumsort _ _ Hk Hkle) | exact HA2 | exact (IHa Hp _ _ Ha' (samecls_refl _))] end.
  - (* inr *) intros G t A k k0 A1 A2 b vb Hk R RT Hb IHb Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_sum _ _ _ _ _ _ Hp Hk R) as (Hkle & HA1 & HA2).
    match goal with RT' : redTmC G u (tinr _ ?b') A k2, Hb' : nfC G ?b' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      apply (tmeq_up _ _ _ _ _ _ _ R Hkle);
      apply cong_inr; [exact (notP_kle_sumsort _ _ Hk Hkle) | exact HA1 | exact (IHb Hp _ _ Hb' (samecls_refl _))] end.
  - (* refl *) intros G t A k kA A0 a b x vx Hk R RT Hx IHx Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_id _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HA0 & Ta & Tb).
    destruct (canon_refl_c _ _ _ _ _ _ _ _ Hp Hk R (proj1 (proj2 (proj2 RT)))) as (Eax & Ebx).
    match goal with RT' : redTmC G u (trefl _ ?x') A k2, Hx' : nfC G ?x' _ _ _ |- _ =>
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      pose proof (IHx Hp _ _ Hx' (samecls_refl _)) as E end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle).
    pose proof (proj1 (c_tmeq_typ _ _ _ _ _ Hp E)) as Tx.
    eapply eq_conv; [apply cong_refl; [exact HA0 | exact E]|].
    apply tyeq_id; [apply tyeq_refl; exact HA0 | apply Typing.eq_sym; exact Eax | apply Typing.eq_sym; exact Ebx
                   | apply isty_id_c; assumption ..].
  - (* plam *) intros G t A k kI k0 I0 X T vT Hk R RT EX Cs HT IHT Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    destruct (inv_param _ _ _ _ _ _ Hp Hk R) as (Hkle & HI0).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp EX)) as HX.
    match goal with RT' : redTmC G u (tplam _ _ ?X2 ?T2) A k2, EX2 : tyeq G ?X2 _ kI,
                    Cs2 : tyeq _ (wk ?T2) (ren (upr S) ?T2) k0, HT2 : nfC _ ?T2 _ _ vT |- _ =>
      tryif constr_eq HT2 HT then fail else
      apply (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT');
      pose proof (tyeq_trans _ _ _ _ _ EX (tyeq_sym _ _ _ _ EX2)) as EXX;
      pose proof (IHT (hp_var _ _ _ Hp) _ _ HT2 (samecls_refl _)) as ET;
      pose proof (cong_plam _ _ _ _ _ _ _ EXX (tmeq_ctx_conv _ _ _ _ _ _ _ _ ET HX EX) Cs
                    (cst_conv _ _ _ _ _ _ HX EXX Cs2)) as E end.
    apply (tmeq_up _ _ _ _ _ _ _ R Hkle). eapply eq_conv; [exact E | exact (tyeq_param_c _ Hp _ _ _ _ EX)].
  - (* ne *) intros G t A k X n v T kn Hk R HX RT Hn Hnn IHn Hkn Hc Hp k2 u Hu Hs. inv2C Hu.
    pose proof (redTy_isty_l _ _ _ _ R) as HA.
    match goal with RT' : redTmC G u ?n' A k2, Hnn' : nfneC G ?n' v _ _ |- _ =>
      destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E);
      exact (redTmC_join _ _ _ _ _ _ _ _ Hs HA RT RT' (tmeq_tyeqk _ _ _ _ _ _ _ Hkn E Hc HA)) end.
  (* codes *)
  - (* sort *) intros G k0 k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - (* pi *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tpi _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_pi; assumption.
  - (* fall *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB C1 Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tfall _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle).
    apply cong_fall; assumption.
  - (* exists *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB C1 Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (texists _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle).
    apply cong_exists; assumption.
  - (* sig *) intros G kA kB F B k' vF vB Hle HF IHF HB IHB Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsig _ _ ?F2 ?B2) _ _ =>
      match goal with HF2 : nfC G F2 _ _ _, HB2 : nfC _ B2 _ _ _ |- _ =>
        pose proof (IHF Hp _ _ HF2 (samecls_refl _)) as EF;
        pose proof (IHB (hp_var _ _ _ Hp) _ _ (nfC_ctx _ _ _ _ _ _ _ _ HB2 Hp (isty_nfC_code _ _ _ _ HF)
                                                   (tyeq_decode _ _ _ _ EF)) (samecls_refl _)) as EB
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sig; assumption.
  - (* sum *) intros G k0 A1 A2 k' v1 v2 Hs0 Hle H1 IH1 H2 IH2 Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsum _ ?B1 ?B2) _ _ =>
      match goal with H1' : nfC G B1 _ _ _, H2' : nfC G B2 _ _ _ |- _ =>
        pose proof (IH1 Hp _ _ H1' (samecls_refl _)) as E1; pose proof (IH2 Hp _ _ H2' (samecls_refl _)) as E2 end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sum; assumption.
  - (* id *) intros G kA A0 a b k' vA va vb Hle HA IHA Ha IHa Hb IHb Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tid _ ?A0' ?a' ?b') _ _ =>
      match goal with HA' : nfC G A0' _ _ _, Ha' : nfC G a' _ _ _, Hb' : nfC G b' _ _ _ |- _ =>
        pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA;
        pose proof (IHa Hp _ _ (nfC_conv _ _ _ _ _ _ Ha' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA))) (samecls_refl _)) as Ea;
        pose proof (IHb Hp _ _ (nfC_conv _ _ _ _ _ _ Hb' Hp (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ EA))) (samecls_refl _)) as Eb
      end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_id; assumption.
  - (* open *) intros G k0 A0 k' vA Hle TA HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (topen _ ?A0') _ _ =>
      match goal with TA' : typ _ A0' _ _, HA' : nfT _ A0' _ _ |- _ =>
        pose proof (IHA (hp_here _) _ HA') as EA;
        apply (code_up _ _ _ _ _ Hle); exact (cong_open _ _ _ _ TA TA' EA) end end.
  - (* closed *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tclosed _ ?A0') _ _ =>
      match goal with HA' : nfC G A0' _ _ _ |- _ => pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_closed. exact EA.
  - (* flat *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tflat _ ?A0') _ _ =>
      match goal with HA' : nfC _ A0' _ _ _ |- _ => pose proof (IHA (hp_lock Mflat _ Hp) _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_flat. exact EA.
  - (* sharp *) intros G k0 A0 k' vA Hle HA IHA Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tsharp _ ?A0') _ _ =>
      match goal with HA' : nfC G A0' _ _ _ |- _ => pose proof (IHA Hp _ _ HA' (samecls_refl _)) as EA end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_sharp. exact EA.
  - (* param *) intros G kI k0 I k' vI Hle HI IHI Hp w' Hw' T1 T2. inv2C Hw'.
    match type of T2 with typ _ (tparam _ _ ?I') _ _ =>
      match goal with HI' : nfC G I' _ _ _ |- _ => pose proof (IHI Hp _ _ HI' (samecls_refl _)) as EI end end.
    apply (code_up _ _ _ _ _ Hle). apply cong_param. exact EI.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - intros G k' Hp w' Hw' T1 T2. inv2C Hw'. apply eq_refl'. exact T1.
  - (* ne *) intros G n k' v T kn k0 Hn Hnn IHn Hkn Hk0 Hc Hp w' Hw' T1 T2. inv2C Hw'.
    match goal with Hnn' : nfneC G w' _ _ _ |- _ => destruct (IHn Hp _ _ _ Hnn') as (_ & _ & E) end.
    pose proof (typ_wf _ _ _ _ T1) as Hw.
    destruct Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HUj.
    pose proof (inv_U _ _ _ _ Hp (notP_kcls _ _ Hkn) (redTy_refl _ _ _ HUj)) as Hku.
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (samecls_kcls _ _) E (ex_intro _ j Ej) HUj) as E'.
    apply (code_up _ _ _ _ _ Hk0).
    exact (tmeq_lower _ _ _ _ _ _ (kle_kleq _ _ Hku) (isty_usort _ k0 Hw) E').
  (* neutrals *)
  - (* var *) intros G x T k Hw Hl Hp n' T' kn' Hn'. inv2C Hn'.
    split; [apply samecls_refl|].
    split; [exact (tyeqk_of _ _ _ _ _ (samecls_refl _) (tyeq_refl _ _ _ (lookup_isty _ _ _ _ Hw Hl)))
           | apply eq_refl', ty_var; assumption].
  - (* app *) intros G kB n a vn va T kn kA F B Hn IHn Hkn R Tn Ha IHa Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    match goal with R2 : redTy G _ (tpi _ _ _ _) _, Ha2 : nfC G _ _ _ va |- _ =>
      tryif first [constr_eq R2 R | constr_eq Ha2 Ha] then fail else
      destruct (L_app_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En (IHa Hp) Ha2) as [E1 E2] end.
    ne_done E1 E2.
  - (* fst *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    match goal with R2 : redTy G _ (tsig _ _ _ _) _, Tn2 : typ G _ (tsig _ _ _ _) _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq Tn2 Tn] then fail else
      destruct (L_sig_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En Tn2) as (E1 & E2 & _) end.
    ne_done E1 E2.
  - (* snd *) intros G kA kB n vn T kn F B Hn IHn Hkn R Tn Hp n' T' kn' Hn'. inv2C Hn'. getIHC Hn IHn Hp.
    match goal with R2 : redTy G _ (tsig _ _ _ _) _, Tn2 : typ G _ (tsig _ _ _ _) _ |- _ =>
      tryif first [constr_eq R2 R | constr_eq Tn2 Tn] then fail else
      destruct (L_sig_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ Hkn R R2 Hs ET En Tn2) as (_ & _ & E1 & E2) end.
    ne_done E1 E2.
  - (* case *) intros G k kC A B C l rr n vn T kn vC vl vr Hn IHn Hkn Hc Tn Hs0 HC IHC Hl IHl Hr IHr Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC Hn IHn Hp.
    match goal with Hc2 : tyeqk G _ (tsum _ _ _) _, HC2 : nfT (evar (tsum _ _ _) _ :: G) _ _ _,
                    Hl2 : nfC (evar _ _ :: G) _ (subst (sinlI _) _) _ _, Hr2 : nfC (evar _ _ :: G) _ (subst (sinrI _) _) _ _ |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HC2 HC | constr_eq Hl2 Hl | constr_eq Hr2 Hr] then fail else
      destruct (L_case_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Tn Hs0 (IHC (hp_var _ _ _ Hp)) Hs Hc2 ET En HC2
                  (IHl (hp_var _ _ _ Hp)) Hl2 (IHr (hp_var _ _ _ Hp)) Hr2) as [E1 E2] end.
    ne_done E1 E2.
  - (* J *) intros G kA kB A B d a b e ve T kn vB vd va vb He IHe Hkn Hc Te HB IHB Hd IHd Ha IHa Hb IHb Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    match goal with Hc2 : tyeqk G _ (tid _ _ _ _) _, HB2 : nfT (Jctx G _ _) _ _ _,
                    Hd2 : nfC (evar _ _ :: G) _ (reflinst _ _) _ _, Ha2 : nfC G _ _ _ va, Hb2 : nfC G _ _ _ vb |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HB2 HB | constr_eq Hd2 Hd | constr_eq Ha2 Ha | constr_eq Hb2 Hb]
      then fail else
      destruct (L_J_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Te
                  (IHB ltac:(unfold Jctx; repeat apply hp_var; exact Hp)) Hs Hc2 ET En HB2
                  (IHd (hp_var _ _ _ Hp)) Hd2 (IHa Hp) Ha2 (IHb Hp) Hb2) as [E1 E2] end.
    ne_done E1 E2.
  - (* H *) intros G k kC A C d a b e ve T kn vC vd va vb He IHe Hkn Hc Te HC IHC Hd IHd Ha IHa Hb IHb Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC He IHe Hp.
    match goal with Hc2 : tyeqk G _ (Hid _ _ _ _) _, HC2 : nfT (Hctx G _ _ _) _ _ _,
                    Hd2 : nfC G _ (inst2 _ _ _) _ vd, Ha2 : nfC (elock Mflat :: G) _ _ _ va,
                    Hb2 : nfC (elock Mflat :: G) _ _ _ vb |- _ =>
      tryif first [constr_eq Hc2 Hc | constr_eq HC2 HC | constr_eq Hd2 Hd | constr_eq Ha2 Ha | constr_eq Hb2 Hb]
      then fail else
      destruct (L_H_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn Hc Te
                  (IHC (hp_var _ _ _ (hp_crisp _ _ _ Hp))) Hs Hc2 ET En HC2
                  (IHd Hp) Hd2 Ha (IHa (hp_lock _ _ Hp)) Ha2 (IHb (hp_lock _ _ Hp)) Hb2) as [E1 E2] end.
    ne_done E1 E2.
  - (* papp *) intros G kI k F a vF va T kn I0 HF IHF Hkn R TF Ha IHa Hp n' T' kn' Hn'.
    inv2C Hn'. getIHC HF IHF Hp.
    pose proof (typ_wf _ _ _ _ TF) as Hw.
    match goal with R2 : redTy G _ (tparam _ _ _) _, Ha2 : nfC G _ _ _ va |- _ =>
      tryif first [constr_eq R2 R | constr_eq Ha2 Ha] then fail else
      pose proof (L_papp_c _ Hp _ _ _ _ _ _ _ _ _ _ _ _ _ Hkn R TF Hs R2 Ha2 ET En (IHa Hp)) as E2 end.
    ne_done (tyeq_refl_usort _ k Hw) E2.
  - (* exfalso *) intros G k B a vB Ta HB IHB Hp n' T' kn' Hn'. inv2C Hn'.
    pose proof (typ_wf _ _ _ _ Ta) as Hw.
    match goal with HB2 : nfT G _ _ _, Ta2 : typ G _ tempty kP |- _ =>
      tryif first [constr_eq HB2 HB | constr_eq Ta2 Ta] then fail else
      pose proof (IHB Hp _ HB2) as EB;
      assert (HE : isty G tempty kP) by (apply decode, ty_emptyform; exact Hw);
      ne_done EB (cong_exfalso _ _ _ _ _ _ EB (prop_irr _ _ _ _ Hp HE Ta Ta2)) end.
  (* types *)
  - (* prop *) intros G A HA Hp B HB. inv2C HB. apply tyeq_prop_collapse; assumption.
  - (* sort *) intros G A k k0 Hk R Hp B HB. inv2C HB.
    match goal with R2 : redTy G B (tsort _) _ |- _ =>
      apply (tyeq_via _ _ _ _ _ _ R R2); apply tyeq_refl; exact (redTy_isty_r _ _ _ _ R) end.
  - (* pi *) intros G A k kA kB F B vF vB Hk R HF IHF HB IHB Hp B0 H0. inv2C H0.
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HiF & _).
    match goal with R2 : redTy G B0 _ _, HF2 : nfT G ?F2 kA vF, HB2 : nfT (evar ?F2 kA :: G) _ kB vB |- _ =>
      tryif constr_eq HF2 HF then fail else
      apply (tyeq_via _ _ _ _ _ _ R R2);
      pose proof (IHF Hp _ HF2) as EF;
      pose proof (IHB (hp_var _ _ _ Hp) _ (nfT_ctx _ _ _ _ _ _ _ HB2 Hp HiF EF)) as EB end.
    exact (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hkle) (tyeq_pi_c _ Hp _ _ _ _ _ _ EF EB)).
  - (* sig *) intros G A k kA kB F B vF vB Hk R HF IHF HB IHB Hp B0 H0. inv2C H0.
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HiF & _).
    match goal with R2 : redTy G B0 _ _, HF2 : nfT G ?F2 kA vF, HB2 : nfT (evar ?F2 kA :: G) _ kB vB |- _ =>
      tryif constr_eq HF2 HF then fail else
      apply (tyeq_via _ _ _ _ _ _ R R2);
      pose proof (IHF Hp _ HF2) as EF;
      pose proof (IHB (hp_var _ _ _ Hp) _ (nfT_ctx _ _ _ _ _ _ _ HB2 Hp HiF EF)) as EB end.
    exact (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hkle) (tyeq_sig_c _ Hp _ _ _ _ _ _ EF EB)).
  - (* sum *) intros G A k k0 A1 A2 v1 v2 Hk R H1 IH1 H2 IH2 Hp B0 H0. inv2C H0.
    destruct (inv_sum _ _ _ _ _ _ Hp Hk R) as (Hkle & HA1 & HA2).
    match goal with R2 : redTy G B0 _ _, H1' : nfT G ?B1 k0 v1, H2' : nfT G ?B2 k0 v2 |- _ =>
      tryif first [constr_eq H1' H1 | constr_eq H2' H2] then fail else
      apply (tyeq_via _ _ _ _ _ _ R R2);
      pose proof (IH1 Hp _ H1') as E1; pose proof (IH2 Hp _ H2') as E2 end.
    pose proof (notP_kle_sumsort _ _ Hk Hkle) as Hs.
    apply (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hkle)).
    apply tyeq_sum; [exact E1 | exact E2 | apply isty_sum_c; assumption |].
    apply isty_sum_c; [exact Hs | exact (proj2 (c_tyeq_isty _ _ _ _ Hp E1)) | exact (proj2 (c_tyeq_isty _ _ _ _ Hp E2))].
  - (* id *) intros G A k kA A0 a b vA va vb Hk R HA IHA Ha IHa Hb IHb Hp B0 H0. inv2C H0.
    destruct (inv_id _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HA0 & Ta & Tb).
    match goal with R2 : redTy G B0 _ _, HA' : nfT G ?A0' kA vA, Ha' : nfC G ?a' ?A0' kA va, Hb' : nfC G ?b' ?A0' kA vb |- _ =>
      tryif constr_eq HA' HA then fail else
      apply (tyeq_via _ _ _ _ _ _ R R2);
      pose proof (IHA Hp _ HA') as EA;
      pose proof (IHa Hp _ _ (nfC_conv _ _ _ _ _ _ Ha' Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Ea;
      pose proof (IHb Hp _ _ (nfC_conv _ _ _ _ _ _ Hb' Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Eb;
      pose proof (nfC_typ _ _ _ _ _ Ha') as Ta'; pose proof (nfC_typ _ _ _ _ _ Hb') as Tb' end.
    apply (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hkle)).
    apply tyeq_id; [exact EA | exact Ea | exact Eb | apply isty_id_c; assumption |].
    apply isty_id_c; [exact (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) | exact Ta' | exact Tb'].
  - (* unit *) intros G A k Hk R Hp B HB. inv2C HB.
    match goal with R2 : redTy G B tunitT _ |- _ =>
      apply (tyeq_via _ _ _ _ _ _ R R2); apply tyeq_refl; exact (redTy_isty_r _ _ _ _ R) end.
  - (* param *) intros G A k kI k0 I vI Hk R HI IHI Hp B0 H0. inv2C H0.
    destruct (inv_param _ _ _ _ _ _ Hp Hk R) as (Hkle & _).
    match goal with R2 : redTy G B0 _ _, HI' : nfT G ?I' kI vI |- _ =>
      tryif constr_eq HI' HI then fail else
      apply (tyeq_via _ _ _ _ _ _ R R2); pose proof (IHI Hp _ HI') as EI end.
    exact (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hkle) (tyeq_param_c _ Hp _ _ _ _ EI)).
  - (* papp *) intros G A k kI k0 F a vF T kn I0 Hk R Hle HnF HF IHF Hkn RT TF Ta Hp B0 H0. inv2C H0.
    + match goal with R2 : redTy G B0 (tpapp _ _ ?F2 ?a2) _, HF2 : nfneC G ?F2 vF ?T2 ?kn2,
                      RT2 : redTy G ?T2 (tparam _ _ ?I02) _, Ta2 : typ G ?a2 ?I02 kI |- _ =>
        tryif constr_eq HF2 HF then fail else
        apply (tyeq_via _ _ _ _ _ _ R R2);
        destruct (IHF Hp _ _ _ HF2) as (Hs & ET & En);
        destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs RT RT2 ET) as [m Em];
        destruct (e_inv_param _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em
                    (redTy_refl _ _ _ (proj1 (c_tyeq_isty _ _ _ _ Hp Em)))) as (I' & R' & EI);
        apply redTy_whnf_eq in R'; [| exact Logic.I]; injection R' as <-;
        pose proof (ty_conv _ _ _ _ _ Ta2 (tyeq_sym _ _ _ _ EI)) as Ta2'
      end.
      destruct (inv_param _ _ _ _ _ _ Hp Hkn RT) as (HkT & HI0).
      pose proof (tmeq_down _ _ _ _ _ _ _ RT HkT (isty_param_c _ _ _ _ HI0) En) as EF.
      apply (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hle)).
      eapply tyeq_trans; [exact (tyeq_param_irr _ _ _ _ _ _ _ Hp HI0 TF Ta Ta2')|].
      apply tyeq_decode. apply (cong_papp _ I0); [exact HI0 | exact EF | apply eq_refl'; exact Ta2'].
    + exfalso. match goal with N : nfneC _ _ (tpapp _ _ _ _) _ _, Np : notpapp _ |- _ =>
        inversion N; subst; exact Np end.
  - (* ne *) intros G A k N v T kn k0 Hk R HN HNp HN' IHN Hkn Hle Hc Hp B0 H0. inv2C H0.
    + exfalso. inversion HN'; subst; exact HNp.
    + match goal with R2 : redTy G B0 ?N2 _, HN2 : nfneC G ?N2 v ?T2 ?kn2 |- _ =>
        tryif constr_eq HN2 HN' then fail else
        apply (tyeq_via _ _ _ _ _ _ R R2);
        destruct (IHN Hp _ _ _ HN2) as (Hs & ET & En)
      end.
      pose proof (isty_usort _ k0 (isty_wf _ _ _ (redTy_isty_l _ _ _ _ R))) as HU.
      assert (Hs0 : samecls kn (usort k0)) by (destruct kn, k0; cbn in *; tauto).
      apply (tyeq_kleq _ _ _ _ _ (kle_kleq0 _ _ Hle)). apply tyeq_decode.
      exact (tmeq_tyeqk _ _ _ _ _ _ _ Hs0 En Hc HU).
Qed.

Corollary nfC_sound' G t u A k v : haspred G -> nfC G t A k v -> nfC G u A k v -> tmeq G t u A k.
Proof. intros Hp Ht Hu. exact (proj1 nfC_sound _ _ _ _ _ Ht Hp _ _ Hu (samecls_refl _)). Qed.

Corollary nfT_sound G A B k v : haspred G -> nfT G A k v -> nfT G B k v -> tyeq G A B k.
Proof. intros Hp HA HB. exact (proj2 (proj2 (proj2 nfC_sound)) _ _ _ _ HA Hp _ HB). Qed.
