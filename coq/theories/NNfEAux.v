(** * Normal forms at [¶ₑ]: auxiliary facts.

    Inversion of weak-head normal types at [¶ₑ] (from layer e), type
    equality at some relevant level ([tyeqc]), and the typing that normal
    forms record. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NValid NFundId NFundMain NEInv NNfE NNfEDet ShapeTransparency.

(** ** Presuppositions at [¶ₑ] *)

Lemma e_typ_isty G t A k : haspred G Pe -> typ G t A k -> isty G A k.
Proof.
  intros Hp Ht. destruct (reducible _ _ _ _ Hp Ht) as [P (X & _)]. exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))).
Qed.

Lemma e_tmeq_typ G t u A k : haspred G Pe -> tmeq G t u A k -> typ G t A k /\ typ G u A k.
Proof.
  intros Hp E. pose proof (tmeq_wf _ _ _ _ _ E) as Hw.
  destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P (X & _ & H)]. rewrite !subst_id in X. rewrite !subst_id in H.
  apply LRl_recl in X. split; [eapply LR_pTmEq_l | eapply LR_pTmEq_r]; eassumption.
Qed.

Lemma e_tyeq_isty G A B k : haspred G Pe -> tyeq G A B k -> isty G A k /\ isty G B k.
Proof.
  intros Hp E. pose proof (tyeq_wf _ _ _ _ E) as Hw.
  destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ E G tvar tvar Hw Hp (VSubEq_id _ Hw Hp))
    as [P [Q (X & _ & _)]]. rewrite !subst_id in X.
  pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ X))) as HA. split; [exact HA | exact (e_isty_r _ _ _ _ Hp HA E)].
Qed.

(** ** Inversion of weak-head normal types *)

Ltac winv R :=
  match goal with r : redTy _ _ _ _ |- _ =>
    tryif constr_eq r R then fail else
    let E := fresh "E" in
    pose proof (redTy_det _ _ _ _ _ _ R ltac:(apply canonical_whnf; exact I) r) as E;
    first [ specialize (E ltac:(apply canonical_whnf; exact I))
          | match goal with n0 : neutral phe _ |- _ => specialize (E (proj1 n0)) end ];
    first [ discriminate E
          | subst; exfalso; match goal with n0 : neutral phe _ |- _ => apply (proj2 n0); exact I end
          | injection E; intros; subst
          | clear E ]
  end.

Ltac winv_start :=
  let Hp := fresh "Hp" in let Hk := fresh "Hk" in let R := fresh "R" in
  intros Hp Hk R;
  let l := fresh "l" in let P0 := fresh "P0" in let X0 := fresh "X0" in
  destruct (e_LR0 _ _ _ Hp (redTy_isty_l _ _ _ _ R)) as (l & P0 & _ & X0 & _);
  revert Hp Hk R; destruct X0; intros Hp Hk R; [cbn in Hk; contradiction | ..];
  try (match goal with EP : ?Q = Pe |- _ => subst Q end); winv R;
  repeat split;
  first [ assumption
        | eapply (fun H => proj2 (proj2 (LR_wf _ _ _ _ _ _ H))); eassumption
        | eapply LR_pTm; eassumption ].

Lemma inv_pi G A k kA kB F B : haspred G Pe -> notP k -> redTy G A (tpi kA kB F B) k ->
  kle (kpi kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
Proof. winv_start. Qed.

Lemma inv_sig G A k kA kB F B : haspred G Pe -> notP k -> redTy G A (tsig kA kB F B) k ->
  kle (ksig kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
Proof. winv_start. Qed.

Lemma inv_sum G A k k0 A1 A2 : haspred G Pe -> notP k -> redTy G A (tsum k0 A1 A2) k ->
  kle k0 k /\ isty G A1 k0 /\ isty G A2 k0.
Proof. winv_start. Qed.

Lemma inv_id G A k kA A0 a b : haspred G Pe -> notP k -> redTy G A (tid kA A0 a b) k ->
  kle (kT (lvl kA)) k /\ isty G A0 kA /\ typ G a A0 kA /\ typ G b A0 kA.
Proof. winv_start. Qed.

Lemma inv_open G A k k0 A0 : haspred G Pe -> notP k -> redTy G A (topen Pe k0 A0) k ->
  kle k0 k /\ isty G A0 k0.
Proof. winv_start. Qed.

Lemma inv_U G A k k' : haspred G Pe -> notP k -> redTy G A (tsort k') k -> kle (usort k') k.
Proof. winv_start. Qed.

(** A weak-head normal form only reduces to itself. *)
Lemma reds_whnf_eq ph W W' : reds ph W W' -> whnf ph W -> W = W'.
Proof. destruct 1 as [|t u v Ht]; [reflexivity | intros Hw; destruct (whnf_no_red _ _ _ Ht Hw)]. Qed.

Lemma redTy_whnf_eq G W W' k : redTy G W W' k -> whnf phe W -> W = W'.
Proof. intros [R _]. exact (reds_whnf_eq _ _ _ R). Qed.

(** ** Type equality at some relevant level *)

Lemma tyeqc_rel G A B k : rel k -> tyeq G A B k -> tyeqc G A B.
Proof. destruct k as [i|i|]; cbn; try contradiction. intros _ E. exists i. exact E. Qed.

Lemma tyeqc_sym G A B : tyeqc G A B -> tyeqc G B A.
Proof. intros [i E]. exists i. apply tyeq_sym. exact E. Qed.

Lemma tyeqc_trans G A B C : tyeqc G A B -> tyeqc G B C -> tyeqc G A C.
Proof.
  intros [i E1] [j E2]. exists (max i j). eapply tyeq_trans; eapply tyeq_liftT_le; try eassumption; lia.
Qed.

Lemma tyeqc_renc G A B D r : tyeqc G A B -> wrenc D r G -> tyeqc D (ren r A) (ren r B).
Proof. intros [i E] w. exists i. exact (renc_tyeq _ _ _ _ _ _ E w). Qed.

Lemma redTy_liftT_le G A B i j : i <= j -> redTy G A B (kT i) -> redTy G A B (kT j).
Proof.
  intros Hij (R & H1 & H2 & E). split; [exact R|].
  split; [|split]; [eapply isty_liftT_le | eapply isty_liftT_le | eapply tyeq_liftT_le]; eassumption.
Qed.

(** Two relevant levels have a common upper bound. *)
Lemma rel_join k k' : rel k -> rel k' -> exists m, kleq k (kT m) /\ kleq k' (kT m).
Proof.
  destruct k as [i|i|], k' as [j|j|]; cbn; try contradiction. intros _ _. exists (max i j). split; lia.
Qed.

(** Terms move between convertible types at the same relevant sort. *)
Lemma typ_tyeqc G t A B k : rel k -> typ G t A k -> tyeqc G A B -> isty G B k -> typ G t B k.
Proof.
  intros Hk Ht [i E] HB. destruct k as [j|j|]; cbn in Hk; try contradiction.
  eapply typ_lower; [| exact HB |].
  - instantiate (1 := kT (max i j)). cbn. lia.
  - eapply ty_conv; [eapply typ_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
Qed.

Lemma tmeq_tyeqc G t u A B k : rel k -> tmeq G t u A k -> tyeqc G A B -> isty G B k -> tmeq G t u B k.
Proof.
  intros Hk Ht [i E] HB. destruct k as [j|j|]; cbn in Hk; try contradiction.
  eapply tmeq_lower; [| exact HB |].
  - instantiate (1 := kT (max i j)). cbn. lia.
  - eapply eq_conv; [eapply tmeq_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
Qed.

Lemma tyeq_tyeqc G A B k : rel k -> tyeq G A B k -> tyeqc G A B.
Proof. apply tyeqc_rel. Qed.

(** At [¶ₑ] all prop types are equal: their codes are ghosts. *)
Lemma tyeq_prop G A B : haspred G Pe -> isty G A kP -> isty G B kP -> tyeq G A B kP.
Proof.
  intros Hp HA HB. apply tyeq_decode. apply ghost_irr; [exact Hp | | apply isty_code_e; assumption ..].
  exact (isty_usort _ kP (isty_wf _ _ _ HA)).
Qed.

Lemma rel_notP k : rel k -> notP k.
Proof. destruct k; cbn; tauto. Qed.

Lemma sumsort_notP k : sumsort k -> notP k.
Proof. destruct k; cbn; tauto. Qed.

(** ** The inferred type of [H] *)

Lemma flatinst_wk t : flatinst (wk t) = wk t.
Proof. unfold flatinst, wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n. reflexivity. Qed.

Lemma flat_isty_e G A k : haspred G Pe -> isty (elock Mflat :: G) A k -> isty G (tflat k A) k.
Proof. intros Hp Hi. apply decode, ty_flatform, isty_code_e; [apply hp_lock; exact Hp | exact Hi]. Qed.

(** The inferred type [Id X x y] of the proof of an [H]: [X ≡ ♭(○_P A)]
    and its endpoints are the boxed ones. *)
Lemma H_inv G P k A a b T kn X x y : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  tyeqc G T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
  tyeq G X (tflat k (topen P k A)) k /\ tmeq G x (tfint (tbox P a)) X k /\ tmeq G y (tfint (tbox P b)) X k.
Proof.
  intros Hp Hkn Hk RT [i E]. destruct kn as [j|j|]; cbn in Hkn; try contradiction.
  pose proof (redTy_liftT_le _ _ _ j (max i j) ltac:(lia) RT) as RT'.
  pose proof (tyeq_liftT_le _ _ _ i (max i j) ltac:(lia) E) as E'.
  destruct (e_inv_id _ _ _ (kT (max i j)) _ _ _ _ Hp I E' RT') as (A0' & a' & b' & R0 & EX & Ex & Ey).
  apply redTy_whnf_eq in R0; [| exact I]. injection R0 as <- <- <-.
  split; [exact EX|]. split; [exact Ex | exact Ey].
Qed.

(** For [○_c]: [X ≡ A], [x ≡ a] and [y ≡ b] (shape transparency). *)
Lemma Hc_facts G k A a b T kn X x y : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  tyeqc G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
  tyeq G X A k /\ typ (elock Mflat :: G) a A k /\ tmeq G x a X k /\ tmeq G y b X k.
Proof.
  intros Hp Hkn Hk RT Hc Tb Ta. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (H_inv _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT Hc) as (EX & Ex & Ey).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (idj_open_ty _ Pc _ _ Hp HA) as HO.
  pose proof (tyeq_trans _ _ _ _ _ (tyeq_st_flat _ _ _ Hpc HO) (tyeq_st_open _ _ _ Hpc HA)) as EFA.
  pose proof (tyeq_trans _ _ _ _ _ EX EFA) as EXA.
  pose proof (ty_conv _ _ _ _ _ Ta (tyeq_flat_in_e _ _ _ _ Hp EXA)) as TaA.
  assert (Eb : forall c, typ (elock Mflat :: G) c A k -> tmeq G (tfint (tbox Pc c)) c X k).
  { intros c Tc. pose proof (typ_flat_out _ _ _ _ Tc) as Tc0.
    pose proof (st_fint_gen _ _ _ _ Hpc (isty_flat_in_e _ _ _ Hp HO) (typ_flat_in_e _ _ _ _ Hp (idj_box_ty _ Pc _ _ _ Tc0))) as E1.
    pose proof (box_st _ _ _ _ Hpc HA Tc0) as E2.
    apply (eq_conv _ _ _ (tflat k (topen Pc k A))); [| apply tyeq_sym; exact EX].
    eapply Typing.eq_trans; [exact E1|]. eapply eq_conv; [exact E2 | apply tyeq_sym, tyeq_st_flat; assumption]. }
  split; [exact EXA|]. split; [exact TaA|]. split.
  - eapply Typing.eq_trans; [exact Ex | exact (Eb _ TaA)].
  - eapply Typing.eq_trans; [exact Ey | exact (Eb _ Tb)].
Qed.

Lemma Hc_typ G k A a b e T kn X x y : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  tyeqc G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) ->
  typ G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
  typ G (tH Pc k a e) (tid k X x y) (kT (lvl k)).
Proof.
  intros Hp Hkn Hk RT Hc Te Tb Ta. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (Hc_facts _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT Hc Tb Ta) as (EXA & TaA & Ex & Ey).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (isty_flat_in_e _ _ _ Hp HA) as HAf.
  pose proof (ty_Hc _ _ _ _ _ _ HAf TaA Tb Te) as TH.
  pose proof (tyeq_st_flat _ _ _ Hpc HA) as EF.
  pose proof (tyeq_trans _ _ _ _ _ EF (tyeq_sym _ _ _ _ EXA)) as EFX.
  eapply ty_conv; [exact TH|]. apply tyeq_decode. apply cong_id.
  - exact (tyeq_code_e _ _ _ _ Hp EFX).
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf TaA)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Ex | apply tyeq_sym; exact EFX].
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf Tb)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Ey | apply tyeq_sym; exact EFX].
Qed.

(** For [○ₑ]: [X ⟶ ○ₑA₁] with [A₁ ≡ A], and [unbox y ≡ b]. *)
Lemma He_facts G k A a b T kn X x y A1 : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  redTy G X (topen Pe k A1) k ->
  tyeqc G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) ->
  typ (elock Mflat :: G) b A k -> tyeq G A1 A k /\ tmeq G (tunbox Pe y) b A1 k.
Proof.
  intros Hp Hkn Hk RT RX Hc Tb. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (H_inv _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT Hc) as (EX & _ & Ey).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (idj_open_ty _ Pe _ _ Hp HA) as HO.
  pose proof (tyeq_trans _ _ _ _ _ EX (tyeq_st_flat _ _ _ Hpc HO)) as EXO.
  destruct (e_inv_open _ _ _ _ _ _ Hp Hk (tyeq_sym _ _ _ _ EXO) (redTy_refl _ _ _ HO)) as (A0 & R0 & E0).
  pose proof (redTy_det _ _ _ _ _ _ R0 I RX I) as E. injection E as <-.
  pose proof (proj2 (proj2 (proj2 RX))) as EXA1.
  pose proof (typ_flat_out _ _ _ _ Tb) as Tb0.
  pose proof (idj_box_ty _ Pe _ _ _ Tb0) as Tbb.
  pose proof (st_fint_gen _ _ _ _ Hpc (isty_flat_in_e _ _ _ Hp HO) (typ_flat_in_e _ _ _ _ Hp Tbb)) as E1.
  assert (Ey' : tmeq G y (tbox Pe b) (topen Pe k A) k).
  { eapply eq_conv; [eapply Typing.eq_trans; [exact Ey | eapply eq_conv; [exact E1 | apply tyeq_sym; exact EX]] | exact EXO]. }
  split; [apply tyeq_sym; exact E0|].
  eapply eq_conv; [| exact E0].
  eapply Typing.eq_trans; [exact (cong_unbox _ _ _ _ _ _ Ey' (haspred_any _ Pe Hp) HA) |].
  exact (open_beta _ _ _ _ _ Tb0 (haspred_any _ Pe Hp)).
Qed.

Lemma He_typ G k A a b e T kn X x y A1 : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  redTy G X (topen Pe k A1) k ->
  tyeqc G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) ->
  typ G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a A1 k ->
  typ G (tH Pe k a e) (tid k A1 a (tunbox Pe y)) (kT (lvl k)).
Proof.
  intros Hp Hkn Hk RT RX Hc Te Tb Ta. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (He_facts _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX Hc Tb) as (EA & Eu).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (isty_flat_in_e _ _ _ Hp HA) as HAf.
  pose proof (ty_conv _ _ _ _ _ Ta (tyeq_flat_in_e _ _ _ _ Hp EA)) as TaA.
  pose proof (ty_He _ _ _ _ _ _ Hpc HAf TaA Tb Te) as TH.
  pose proof (tyeq_trans _ _ _ _ _ (tyeq_st_flat _ _ _ Hpc HA) (tyeq_sym _ _ _ _ EA)) as EFA.
  eapply ty_conv; [exact TH|]. apply tyeq_decode. apply cong_id.
  - exact (tyeq_code_e _ _ _ _ Hp EFA).
  - exact (st_fint_gen _ _ _ _ Hpc HAf TaA).
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf Tb)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Eu | apply tyeq_sym; exact EFA].
Qed.


(** The type of [H] and the inferred one are equal. *)
Lemma Hc_tyeq G k A a b T kn X x y : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  tyeqc G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
  tyeq G (tid k (tflat k A) (tfint a) (tfint b)) (tid k X x y) (kT (lvl k)).
Proof.
  intros Hp Hkn Hk RT Hc Tb Ta. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (Hc_facts _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT Hc Tb Ta) as (EXA & TaA & Ex & Ey).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (isty_flat_in_e _ _ _ Hp HA) as HAf.
  pose proof (tyeq_trans _ _ _ _ _ (tyeq_st_flat _ _ _ Hpc HA) (tyeq_sym _ _ _ _ EXA)) as EFX.
  apply tyeq_decode. apply cong_id.
  - exact (tyeq_code_e _ _ _ _ Hp EFX).
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf TaA)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Ex | apply tyeq_sym; exact EFX].
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf Tb)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Ey | apply tyeq_sym; exact EFX].
Qed.

Lemma He_tyeq G k A a b T kn X x y A1 : haspred G Pe -> rel kn -> notP k -> redTy G T (tid k X x y) kn ->
  redTy G X (topen Pe k A1) k ->
  tyeqc G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a A1 k ->
  tyeq G (tid k (tflat k A) (tfint a) (tfint b)) (tid k A1 a (tunbox Pe y)) (kT (lvl k)).
Proof.
  intros Hp Hkn Hk RT RX Hc Tb Ta. pose proof (hp_erase _ Hp) as Hpc. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  destruct (He_facts _ _ _ _ _ _ _ _ _ _ _ Hp Hkn Hk RT RX Hc Tb) as (EA & Eu).
  pose proof (isty_flat_out _ _ _ (e_typ_isty _ _ _ _ Hpf Tb)) as HA.
  pose proof (isty_flat_in_e _ _ _ Hp HA) as HAf.
  pose proof (ty_conv _ _ _ _ _ Ta (tyeq_flat_in_e _ _ _ _ Hp EA)) as TaA.
  pose proof (tyeq_trans _ _ _ _ _ (tyeq_st_flat _ _ _ Hpc HA) (tyeq_sym _ _ _ _ EA)) as EFA.
  apply tyeq_decode. apply cong_id.
  - exact (tyeq_code_e _ _ _ _ Hp EFA).
  - exact (st_fint_gen _ _ _ _ Hpc HAf TaA).
  - eapply Typing.eq_trans; [exact (st_fint_gen _ _ _ _ Hpc HAf Tb)|].
    eapply eq_conv; [apply Typing.eq_sym; exact Eu | apply tyeq_sym; exact EFA].
Qed.

(** ** Normal forms record their typing *)

Lemma nfE_typ G t A k v : nfE G t A k v -> typ G t A k.
Proof.
  destruct 1; first [ assumption | match goal with R : redTm _ _ _ _ _ |- _ => exact (proj1 (proj2 R)) end ].
Qed.

(** At sort [ℙ]. *)
Lemma HP_typ G P A a b e T kn X x y : haspred G Pe -> rel kn -> redTy G T (tid kP X x y) kn ->
  tyeqc G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
  typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
  typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
  typ G (tH P kP a e) (tid kP X (tfint a) y) (kT 0).
Proof.
  intros Hp Hkn RT Hc Te Tb Ta.
  pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  pose proof (e_typ_isty _ _ _ _ Hpf Tb) as HA.
  pose proof (flat_isty_e _ _ _ Hp HA) as HiF.
  destruct (inv_id _ _ _ _ _ _ _ Hp (rel_notP _ Hkn) RT) as (_ & HX & _ & Ty).
  pose proof (tyeq_prop _ _ _ Hp HiF HX) as EFX.
  assert (TH : typ G (tH P kP a e) (tid kP (tflat kP A) (tfint a) (tfint b)) (kT (lvl kP))).
  { destruct P; [apply ty_Hc | apply ty_He; [apply haspred_any; exact Hp|..]]; assumption. }
  eapply ty_conv; [exact TH|]. apply tyeq_decode. apply cong_id.
  - apply tyeq_code_e; [exact Hp | exact EFX].
  - apply eq_refl'. exact (ty_fint _ _ _ _ HA Ta).
  - apply prop_irr; [apply haspred_any; exact Hp | exact HiF | exact (ty_fint _ _ _ _ HA Tb) |].
    eapply ty_conv; [exact Ty | apply tyeq_sym; exact EFX].
Qed.

Theorem nfneE_typ_all :
  (forall G t A k v, nfE G t A k v -> True) /\ (forall G w k v, nfcE G w k v -> True) /\
  (forall G n v T kn, nfneE G n v T kn -> haspred G Pe -> typ G n T kn).
Proof.
  apply nfE_ind3; intros; try exact I.
  - (* var *) apply ty_var; assumption.
  - (* app *) eapply ty_app; [eassumption | eapply nfE_typ; eassumption |].
    eapply (fun H => proj2 (proj2 H)). eapply inv_pi; [eassumption | apply rel_notP; eassumption | eassumption].
  - (* fst *) match goal with Hp : haspred _ Pe, Hk : rel _, R : redTy _ _ (tsig _ _ _ _) _ |- _ =>
      destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (_ & HF & HB) end.
    eapply ty_fst; eassumption.
  - (* snd *) match goal with Hp : haspred _ Pe, Hk : rel _, R : redTy _ _ (tsig _ _ _ _) _ |- _ =>
      destruct (inv_sig _ _ _ _ _ _ _ Hp (rel_notP _ Hk) R) as (_ & HF & HB) end.
    eapply ty_snd; eassumption.
  - (* case *) match goal with Hp : haspred _ Pe, Ts : typ _ _ (tsum _ _ _) _, Hs : sumsort _ |- _ =>
      destruct (inv_sum _ _ _ _ _ _ Hp (sumsort_notP _ Hs) (redTy_refl _ _ _ (e_typ_isty _ _ _ _ Hp Ts)))
        as (_ & HA & HB) end.
    eapply ty_case; try eassumption; first [apply decode | idtac]; eapply nfE_typ; eassumption.
  - (* J *) match goal with Hp : haspred _ Pe, Te : typ _ _ (tid _ _ _ _) _ |- _ =>
      destruct ((fun Hn => inv_id _ _ _ _ _ _ _ Hp Hn (redTy_refl _ _ _ (e_typ_isty _ _ _ _ Hp Te))) I)
        as (_ & HA & _) end.
    eapply ty_J; try eassumption; first [apply decode | idtac]; eapply nfE_typ; eassumption.
  - (* Hc *) eapply Hc_typ; try eassumption. eapply nfE_typ; eassumption.
  - (* He *) eapply He_typ; try eassumption. eapply nfE_typ; eassumption.
  - (* HP *) eapply HP_typ; eassumption.
  - (* unbox *) eapply ty_unbox; [eassumption | apply haspred_any; eassumption |].
    eapply (fun H => proj2 H). eapply inv_open; [eassumption | apply rel_notP; eassumption | eassumption].
  - (* exfalso *) apply ty_exfalso; [assumption | apply decode; eapply nfE_typ; eassumption].
Qed.

Corollary nfneE_typ G n v T kn : nfneE G n v T kn -> haspred G Pe -> typ G n T kn.
Proof. apply nfneE_typ_all. Qed.
