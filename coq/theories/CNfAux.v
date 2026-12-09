(** * Normal forms at [¶]-worlds: auxiliary facts.

    Type equality at some level of a class ([tyeqk]), conversions of terms
    along it, the type of [H] under [¶], and the typing that normal forms
    record. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NEInv ShapeTransparency CTy CNf CNfDet.

(** ** Type equality within a class *)

Lemma tyeqk_of G A B k kn : samecls kn k -> tyeq G A B k -> tyeqk G A B kn.
Proof. destruct kn, k; cbn; try contradiction; intros _ E; [exists i0 | exists 0]; exact E. Qed.

Lemma tyeqk_refl G A k : isty G A k -> tyeqk G A A k.
Proof. intros H. apply (tyeqk_of _ _ _ k); [apply samecls_refl | apply tyeq_refl; exact H]. Qed.

Lemma tyeqk_sym G A B k : tyeqk G A B k -> tyeqk G B A k.
Proof. intros [j E]. exists j. apply tyeq_sym. exact E. Qed.

Lemma tyeqk_trans G A B C k : tyeqk G A B k -> tyeqk G B C k -> tyeqk G A C k.
Proof.
  intros [i E1] [j E2]. exists (max i j). destruct k; cbn in *.
  - eapply tyeq_trans; eapply tyeq_liftT_le; try eassumption; lia.
  - eapply tyeq_trans; eassumption.
Qed.

Lemma tyeqk_samecls G A B k k' : samecls k k' -> tyeqk G A B k -> tyeqk G A B k'.
Proof. destruct k, k'; cbn; try contradiction; intros _ H; exact H. Qed.

Lemma tyeqk_renc G A B k D r : tyeqk G A B k -> wrenc D r G -> tyeqk D (ren r A) (ren r B) k.
Proof. intros [j E] w. exists j. exact (renc_tyeq _ _ _ _ _ _ E w). Qed.

Lemma tyeqk_ren G A B k D r : tyeqk G A B k -> wren D r G -> tyeqk D (ren r A) (ren r B) k.
Proof. intros H w. exact (tyeqk_renc _ _ _ _ _ _ H (wren_wrenc _ _ _ w)). Qed.

(** Terms move between types equal in their class. *)
Lemma typ_tyeqk G t T A kn k : samecls kn k -> typ G t T kn -> tyeqk G T A kn -> isty G A k -> typ G t A k.
Proof.
  intros Hs Ht [i E] HA. destruct kn as [j|], k as [m|]; cbn in Hs, E; try contradiction.
  - eapply typ_lower; [| exact HA |]; [instantiate (1 := kT (max i (max j m))); cbn; lia |].
    eapply ty_conv; [eapply typ_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
  - eapply ty_conv; eassumption.
Qed.

Lemma tmeq_tyeqk G t u T A kn k : samecls kn k -> tmeq G t u T kn -> tyeqk G T A kn -> isty G A k -> tmeq G t u A k.
Proof.
  intros Hs Ht [i E] HA. destruct kn as [j|], k as [m|]; cbn in Hs, E; try contradiction.
  - eapply tmeq_lower; [| exact HA |]; [instantiate (1 := kT (max i (max j m))); cbn; lia |].
    eapply eq_conv; [eapply tmeq_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
  - eapply eq_conv; eassumption.
Qed.

(** ** The type of [H] under [¶] *)

Lemma H_type_eq G A a b k : haspred G -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
  tyeq G (tid k (tflat k A) (tfint a) (tfint b)) (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b)))
    (kT (lvl k)).
Proof.
  intros Hp HA Ha Hb. pose proof (hp_lock Mflat _ Hp) as Hpf.
  pose proof (isty_flat_out _ _ _ HA) as HA0.
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code; exact HA).
  assert (EA : tyeq G (tflat k A) (tflat k (topen k A)) k).
  { eapply tyeq_trans; [exact (st_flat_ty _ _ _ Hp HA0)|].
    eapply tyeq_trans; [exact (tyeq_sym _ _ _ _ (st_open_ty _ _ _ Hp HA0))|].
    apply tyeq_sym. exact (st_flat_ty _ _ _ Hp (isty_flat_out _ _ _ HO)). }
  assert (Ebox : forall c, typ (elock Mflat :: G) c A k -> tmeq G (tfint c) (tfint (tbox c)) (tflat k A) k).
  { intros c Hc. apply cong_fint; [exact HA|]. apply eq_sym.
    eapply eq_conv; [exact (box_st _ _ _ _ Hpf HA Hc) | exact (st_open_ty _ _ _ Hpf HA)]. }
  pose proof (isty_flat_c _ _ _ HA) as HF. pose proof (isty_flat_c _ _ _ HO) as HFO.
  apply tyeq_id; [exact EA | exact (Ebox _ Ha) | exact (Ebox _ Hb) | |].
  - apply isty_id_c; [exact HF | apply ty_fint; assumption ..].
  - apply isty_id_c; [exact HFO | apply (ty_fint _ (topen k A)) | apply (ty_fint _ (topen k A))];
      first [ exact HO | apply ty_box, ty_wkr; assumption ].
Qed.

(** The shape of the type of the identification in [H a e] is that of the
    type of [a]. *)
Lemma H_shape G k A a b T kn X x y : haspred G -> notP kn -> redTy G T (tid k X x y) kn ->
  tyeqk G T (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) kn ->
  isty (elock Mflat :: G) A k -> tyeq G X A k.
Proof.
  intros Hp Hkn R [j E] HA. assert (Hj : notP (kcls kn j)) by (destruct kn; cbn in *; tauto).
  pose proof (redTy_sort _ _ _ _ _ Hp Hj R Logic.I (proj1 (c_tyeq_isty _ _ _ _ Hp E))) as R'.
  destruct (e_inv_id _ _ _ _ _ _ _ _ Hp Hj E R') as (A0' & a' & b' & R0 & EX & _).
  pose proof (redTy_whnf_eq _ _ _ _ R0 Logic.I) as E0. injection E0 as <- _ _.
  pose proof (isty_flat_out _ _ _ HA) as HA0.
  assert (HO : isty G (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code; exact HA0).
  eapply tyeq_trans; [exact EX|].
  eapply tyeq_trans; [exact (st_flat_ty _ _ _ Hp HO)|]. exact (st_open_ty _ _ _ Hp HA0).
Qed.

Lemma H_typ G k A a b e T kn X x y : haspred G -> notP kn -> redTy G T (tid k X x y) kn ->
  tyeqk G T (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) kn ->
  typ G e (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
  isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
  typ G (tH k a e) T kn.
Proof.
  intros Hp Hkn R Hc Te HA Tb Ta.
  pose proof (tyeq_flat_in _ _ _ _ Hp (H_shape _ _ _ _ _ _ _ _ _ _ Hp Hkn R Hc HA)) as EX.
  pose proof (ty_conv _ _ _ _ _ Ta EX) as TaA.
  pose proof (ty_H _ _ _ _ _ _ HA TaA Tb Te) as TH.
  assert (Hs : samecls (kT (lvl k)) kn) by (destruct kn; cbn in *; tauto).
  apply (typ_tyeqk _ _ _ _ _ _ Hs TH); [| exact (proj1 (proj2 R))].
  apply (tyeqk_trans _ _ (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b)))).
  - apply tyeqk_of with (k := kT (lvl k)); [exact Logic.I | exact (H_type_eq _ _ _ _ _ Hp HA TaA Tb)].
  - apply tyeqk_samecls with (k := kn); [destruct kn; cbn in *; tauto | apply tyeqk_sym; exact Hc].
Qed.

(** ** Normal forms record their typing *)

Lemma nfC_typ G t A k v : nfC G t A k v -> typ G t A k.
Proof.
  destruct 1; first [ assumption | match goal with R : redTmC _ _ _ _ _ |- _ => exact (proj1 (proj2 R)) end ].
Qed.

Lemma nfT_isty G A k v : nfT G A k v -> isty G A k.
Proof.
  destruct 1; first [ assumption | match goal with R : redTy _ _ _ _ |- _ => exact (proj1 (proj2 R)) end ].
Qed.

Theorem nfneC_typ_all :
  (forall G t A k v, nfC G t A k v -> True) /\ (forall G w k v, nfcC G w k v -> True) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G -> typ G n T kn) /\
  (forall G A k v, nfT G A k v -> True).
Proof.
  apply nfC_ind4; intros; try exact Logic.I.
  - (* var *) apply ty_var; assumption.
  - (* app *) match goal with Hp : haspred ?G, Hk : notP ?k, R : redTy ?G _ (tpi _ _ _ _) ?k |- _ =>
      eapply ty_app; [eassumption | eapply nfC_typ; eassumption |
                      exact (proj2 (proj2 (inv_pi _ _ _ _ _ _ _ Hp Hk R)))] end.
  - (* fst *) match goal with Hp : haspred ?G, Hk : notP ?k, R : redTy ?G ?T (tsig _ _ _ _) ?k |- _ =>
      destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (_ & HF & HB) end.
    eapply ty_fst; eassumption.
  - (* snd *) match goal with Hp : haspred ?G, Hk : notP ?k, R : redTy ?G ?T (tsig _ _ _ _) ?k |- _ =>
      destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (_ & HF & HB) end.
    eapply ty_snd; eassumption.
  - (* case *) match goal with Hp : haspred ?G, Ts : typ ?G _ (tsum _ _ _) _, Hs : sumsort _ |- _ =>
      destruct (inv_sum _ _ _ _ _ _ Hp (sumsort_notP _ Hs) (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Ts)))
        as (_ & HA & HB);
      eapply ty_case; try eassumption; [eapply nfT_isty; eassumption | eapply nfC_typ; eassumption ..] end.
  - (* J *) match goal with Hp : haspred ?G, Te : typ ?G _ (tid _ _ _ _) _ |- _ =>
      destruct (inv_id _ _ (kT (lvl _)) _ _ _ _ Hp Logic.I (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Te)))
        as (_ & HA & _);
      eapply ty_J; try eassumption; [eapply nfT_isty; eassumption | eapply nfC_typ; eassumption ..] end.
  - (* H *) eapply H_typ; try eassumption. eapply nfC_typ; eassumption.
  - (* papp *) match goal with Hp : haspred ?G, Hk : notP ?k, R : redTy ?G _ (tparam _ _ _) ?k |- _ =>
      eapply ty_papp; [exact (proj2 (inv_param _ _ _ _ _ _ Hp Hk R)) | eassumption | eapply nfC_typ; eassumption] end.
  - (* exfalso *) apply ty_exfalso; [assumption | eapply nfT_isty; eassumption].
Qed.

Corollary nfneC_typ G n v T kn : nfneC G n v T kn -> haspred G -> typ G n T kn.
Proof. intros H Hp. exact (proj1 (proj2 (proj2 nfneC_typ_all)) _ _ _ _ _ H Hp). Qed.
