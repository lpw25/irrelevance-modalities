(** * Layer C: reflection and escape.

    Reflection: well-typed neutral terms whose normal forms exist at every
    weakening are in every pack (pairs with common normal forms are
    equal). Escape: elements of packs have normal forms, equal elements a
    common one. The two are proved together, by induction on the
    derivation: reflecting a neutral function needs the normal forms of
    its arguments, and escaping a function needs a reflected variable.

    A neutral code has a shape as a type: its normal form as a neutral,
    except that the argument of an application [F a] of a parameterised
    type is erased (Param-Irr), and that all propositions have the shape
    [⋆]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReReflect NFund1 NEInv CTy CNf CNfDet CNfAux CNfRen CNfSound CLR CLRProps CLRWk CLRRefl.

(** ** Neutrals *)

Lemma ne_pappC kI k F a : neutral phc F -> neutral phc (tpapp kI k F a).
Proof. intros H. apply (proj1 (neutral_phs_phc _)), ne_papp, H. Qed.

Lemma redTmC_refl G t A k : typ G t A k -> redTmC G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

(** The subject of a neutral normal form is neutral. *)
Lemma nfneC_neutral G n v T kn : nfneC G n v T kn -> neutral phc n.
Proof.
  induction 1;
    first [ match goal with IH : neutral phc ?m |- _ =>
              destruct IH as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end
          | split; cbn; tauto ].
Qed.

Lemma notP_usort k : notP (usort k).
Proof. destruct k; exact Logic.I. Qed.

(** Sorts are injective. *)
Lemma sort_inj D k0 k1 kk : haspred D -> notP kk -> tyeq D (tsort k0) (tsort k1) kk -> k0 = k1.
Proof.
  intros Hp Hk E. pose proof (redTy_refl _ _ _ (proj1 (c_tyeq_isty _ _ _ _ Hp E))) as R.
  pose proof (e_inv_U _ _ _ _ _ Hp Hk E R) as R'.
  pose proof (redTy_whnf_eq _ _ _ _ R' Logic.I) as Eq. injection Eq as ->. reflexivity.
Qed.

(** ** The weak-head normal form of an inferred type *)

Section Inf.
  Variables (D : ctx) (Hp : haspred D).

  Lemma inf_pi T kn A k kA kB F B : notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tpi kA kB F B) k ->
    exists F' B', redTy D T (tpi kA kB F' B') kn /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hkn HT [j E] R. pose proof (notP_kcls _ j Hkn) as Hj.
    pose proof (redTy_sort _ _ _ _ _ Hp Hj R Logic.I (proj2 (c_tyeq_isty _ _ _ _ Hp E))) as R'.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp Hj (tyeq_sym _ _ _ _ E) R') as (F' & B' & RT & EF & Hpw).
    exists F', B'. split; [exact (redTy_sort _ _ _ _ _ Hp Hkn RT Logic.I HT) | split; [exact EF | exact Hpw]].
  Qed.

  Lemma inf_sig T kn A k kA kB F B : notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tsig kA kB F B) k ->
    exists F' B', redTy D T (tsig kA kB F' B') kn /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hkn HT [j E] R. pose proof (notP_kcls _ j Hkn) as Hj.
    pose proof (redTy_sort _ _ _ _ _ Hp Hj R Logic.I (proj2 (c_tyeq_isty _ _ _ _ Hp E))) as R'.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp Hj (tyeq_sym _ _ _ _ E) R') as (F' & B' & RT & EF & Hpw).
    exists F', B'. split; [exact (redTy_sort _ _ _ _ _ Hp Hkn RT Logic.I HT) | split; [exact EF | exact Hpw]].
  Qed.

  Lemma inf_param T kn A k kI k' I : notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tparam kI k' I) k ->
    exists I', redTy D T (tparam kI k' I') kn /\ tyeq D I I' kI.
  Proof.
    intros Hkn HT [j E] R. pose proof (notP_kcls _ j Hkn) as Hj.
    pose proof (redTy_sort _ _ _ _ _ Hp Hj R Logic.I (proj2 (c_tyeq_isty _ _ _ _ Hp E))) as R'.
    destruct (e_inv_param _ _ _ _ _ _ _ Hp Hj (tyeq_sym _ _ _ _ E) R') as (I' & RT & EI).
    exists I'. split; [exact (redTy_sort _ _ _ _ _ Hp Hkn RT Logic.I HT) | exact EI].
  Qed.
End Inf.

(** ** Normal forms of neutral eliminations *)

(** A neutral with a given normal form, inferring a type equal to [A]. *)
Definition neOut (G : ctx) (n vn A : tm) (k : kind) : Prop :=
  exists T kn, nfneC G n vn T kn /\ samecls kn k /\ tyeqk G T A kn.

Lemma neOut_0 G n vn A k : neOut G n vn A k -> neNfC0 G n A k.
Proof. intros (T & kn & H). exists vn, T, kn. exact H. Qed.

Lemma neOut_20 G n m vn A k : neOut G n vn A k -> neOut G m vn A k -> neNfC20 G n m A k.
Proof. intros (T & kn & H1 & H2 & H3) (T' & kn' & H1' & H2' & H3'). exists vn, T, kn, T', kn'. repeat split; assumption. Qed.

Lemma neNfC0_out G n A k : neNfC0 G n A k -> exists vn, neOut G n vn A k.
Proof. intros (v & T & kn & H). exists v, T, kn. exact H. Qed.

Lemma neNfC20_out G n m A k : neNfC20 G n m A k -> exists vn, neOut G n vn A k /\ neOut G m vn A k.
Proof.
  intros (v & T & kn & T' & kn' & H1 & H2 & H3 & H1' & H2' & H3'). exists v.
  split; [exists T, kn | exists T', kn']; repeat split; assumption.
Qed.

Lemma neOut_conv G n vn A A' k : neOut G n vn A k -> tyeq G A A' k -> neOut G n vn A' k.
Proof.
  intros (T & kn & H1 & H2 & H3) E. exists T, kn. split; [exact H1|]. split; [exact H2|].
  eapply tyeqk_trans; [exact H3 | exact (tyeqk_of _ _ _ _ _ H2 E)].
Qed.

Section NeOut.
  Variables (D : ctx) (Hp : haspred D).

  Ltac open_out H Hk :=
    let T := fresh "T" in let kn := fresh "kn" in let Hn := fresh "Hn" in let Hs := fresh "Hs" in
    let E := fresh "E" in let Hkn := fresh "Hkn" in let Tn := fresh "Tn" in let HT := fresh "HT" in
    destruct H as (T & kn & Hn & Hs & E);
    pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn;
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn; pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.

  Lemma out_app n vn A k kA kB F B a va : notP k -> neOut D n vn A k -> redTy D A (tpi kA kB F B) k ->
    nfC D a F kA va -> neOut D (tapp kB n a) (tapp kB vn va) (inst1 B a) kB.
  Proof.
    intros Hk H R Ha. open_out H Hk.
    destruct (inf_pi _ Hp _ _ _ _ _ _ _ _ Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hkn RT) as (Hkle & HF & HB).
    exists (inst1 B' a), kB. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_app; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_pi_c _ _ _ _ _ HF HB) Tn) |].
      exact (nfC_conv _ _ _ _ _ _ Ha Hp EF).
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw (nfC_typ _ _ _ _ _ Ha)).
  Qed.

  Lemma out_fst n vn A k kA kB F B : notP k -> neOut D n vn A k -> redTy D A (tsig kA kB F B) k ->
    neOut D (tfst kA kB n) (tfst kA kB vn) F kA.
  Proof.
    intros Hk H R. open_out H Hk.
    destruct (inf_sig _ Hp _ _ _ _ _ _ _ _ Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hkn RT) as (Hkle & HF & HB).
    exists F', kA. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_fst; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_sig_c _ _ _ _ _ HF HB) Tn)].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact EF.
  Qed.

  Lemma out_snd n vn A k kA kB F B : notP k -> neOut D n vn A k -> redTy D A (tsig kA kB F B) k ->
    neOut D (tsnd kA kB n) (tsnd kA kB vn) (inst1 B (tfst kA kB n)) kB.
  Proof.
    intros Hk H R. open_out H Hk.
    destruct (inf_sig _ Hp _ _ _ _ _ _ _ _ Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hkn RT) as (Hkle & HF & HB).
    pose proof (tm_down _ _ _ _ _ _ RT Hkle (isty_sig_c _ _ _ _ _ HF HB) Tn) as Tn'.
    assert (Tf : typ D (tfst kA kB n) F kA)
      by (eapply ty_conv; [exact (ty_fst _ _ _ _ _ _ Tn' HF HB) | apply tyeq_sym; exact EF]).
    exists (inst1 B' (tfst kA kB n)), kB. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_snd; [exact Hn | exact Hkn | exact RT | exact Tn'].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  Qed.

  Lemma out_papp n vn A k kI k' I a va : notP k -> neOut D n vn A k -> redTy D A (tparam kI k' I) k ->
    nfC D a I kI va -> neOut D (tpapp kI k' n a) (tpapp kI k' vn va) (tsort k') (usort k').
  Proof.
    intros Hk H R Ha. open_out H Hk.
    destruct (inf_param _ Hp _ _ _ _ _ _ _ Hkn HT E R) as (I' & RT & EI).
    destruct (inv_param _ _ _ _ _ _ Hp Hkn RT) as (Hkle & HI).
    exists (tsort k'), (usort k'). split; [|split; [apply samecls_refl|]].
    - eapply nfneC_papp; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_param_c _ _ _ _ HI) Tn) |].
      exact (nfC_conv _ _ _ _ _ _ Ha Hp EI).
    - apply tyeqk_refl. apply isty_usort. exact (typ_wf _ _ _ _ Tn).
  Qed.
End NeOut.

(** ** Neutral codes *)

(** The shape of a neutral code of the universe [tsort k'] with normal
    form [vn]. *)
Definition neShape (k' : kind) (vn : tm) : tm :=
  match k' with
  | kP => tstar
  | _ => match vn with tpapp kI k0 vF _ => tpapp kI k0 vF tstar | _ => vn end
  end.

Lemma ne_code_nfT D n vn T kn k' : haspred D -> nfneC D n vn T kn -> notP kn -> tyeqk D T (tsort k') kn ->
  typ D n (tsort k') (usort k') -> nfT D n k' (neShape k' vn).
Proof.
  intros Hp Hn Hkn E Tn. pose proof (decode _ _ _ Tn) as Hi. destruct k' as [i|].
  2: { cbn. apply nfT_prop. exact Hi. }
  pose proof (redTy_refl _ _ _ Hi) as R. pose proof (nfneC_neutral _ _ _ _ _ Hn) as Nn.
  inversion Hn; subst; cbn [neShape];
    try (eapply nfT_ne; [exact Logic.I | exact R | apply (proj2 (neutral_phs_phc _)); exact Nn | exact Logic.I
                        | exact Hn | exact Hkn | apply kle_refl | exact E]; fail).
  destruct E as [j E]. cbn in E.
  pose proof (sort_inj _ _ _ _ Hp (notP_kcls _ j Hkn) E) as Ek. subst.
  eapply nfT_papp; [exact Logic.I | exact R | apply kle_refl | | eassumption | assumption | eassumption | eassumption
                   | exact (nfC_typ _ _ _ _ _ ltac:(eassumption))].
  apply (proj2 (neutral_phs_phc _)). eapply nfneC_neutral; eassumption.
Qed.

(** A neutral code has its neutral normal form, and the shape of it. *)
Section NeCode.
  Variables (D : ctx) (Hp : haspred D) (A : tm) (k k' : kind) (Hk : notP k) (R : redTy D A (tsort k') k).

  Lemma neOut_code n vn : neOut D n vn A k ->
    exists T kn, nfneC D n vn T kn /\ notP kn /\ tyeqk D T (tsort k') kn.
  Proof.
    intros (T & kn & Hv & Hs & E). exists T, kn. split; [exact Hv|].
    split; [exact (samecls_notP _ _ (samecls_sym _ _ Hs) Hk)|].
    eapply tyeqk_trans; [exact E | exact (tyeqk_of _ _ _ _ _ Hs (proj2 (proj2 (proj2 R))))].
  Qed.

  Lemma ne_code_nf n vn : typ D n A k -> neOut D n vn A k -> nfC D n A k vn.
  Proof.
    intros Tn Ho. destruct (neOut_code _ _ Ho) as (T & kn & Hv & Hkn & E).
    eapply nfC_code; [exact Hk | exact R | exact (redTmC_refl _ _ _ _ Tn) |].
    eapply nfcC_ne; [exact (nfneC_neutral _ _ _ _ _ Hv) | exact Hv | exact Hkn | apply kle_refl | exact E].
  Qed.

  Lemma ne_code_shape n vn : typ D n A k -> neOut D n vn A k -> nfT D n k' (neShape k' vn).
  Proof.
    intros Tn Ho. destruct (neOut_code _ _ Ho) as (T & kn & Hv & Hkn & E).
    apply (ne_code_nfT _ _ _ _ _ _ Hp Hv Hkn E).
    exact (tm_down _ _ _ _ _ _ R (inv_U _ _ _ _ Hp Hk R) (isty_usort _ _ (typ_wf _ _ _ _ Tn)) Tn).
  Qed.
End NeCode.

(** At every weakening. *)
Lemma ne_code_K G A k k' n : haspred G -> notP k -> redTy G A (tsort k') k -> typ G n A k -> neNfC G n A k ->
  nfK G n A k /\ nfTK G n k'.
Proof.
  intros Hp Hk R Tn Hn. split; intros D r w;
    destruct (neNfC0_out _ _ _ _ (Hn D r w)) as [vn Ho];
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD; pose proof (ren_typ _ _ _ _ _ _ Tn w) as TD;
    pose proof (wren_haspred _ _ _ w Hp) as HpD.
  - exists vn. exact (ne_code_nf _ _ _ _ Hk RD _ _ TD Ho).
  - exists (neShape k' vn). exact (ne_code_shape _ HpD _ _ _ Hk RD _ _ TD Ho).
Qed.

Lemma ne_code_K2 G A k k' n m : haspred G -> notP k -> redTy G A (tsort k') k -> typ G n A k -> typ G m A k ->
  neNfC2 G n m A k -> nfK2 G n m A k /\ nfTK2 G n m k'.
Proof.
  intros Hp Hk R Tn Tm Hn. split; intros D r w;
    destruct (neNfC20_out _ _ _ _ _ (Hn D r w)) as (vn & Ho & Ho');
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD; pose proof (ren_typ _ _ _ _ _ _ Tn w) as TD;
    pose proof (ren_typ _ _ _ _ _ _ Tm w) as TD'; pose proof (wren_haspred _ _ _ w Hp) as HpD.
  - exists vn. split; [exact (ne_code_nf _ _ _ _ Hk RD _ _ TD Ho) | exact (ne_code_nf _ _ _ _ Hk RD _ _ TD' Ho')].
  - exists (neShape k' vn).
    split; [exact (ne_code_shape _ HpD _ _ _ Hk RD _ _ TD Ho) | exact (ne_code_shape _ HpD _ _ _ Hk RD _ _ TD' Ho')].
Qed.

(** Neutrals of data types. *)
Lemma ne_nfK G A k X n : notP k -> redTy G A X k -> neDataC X -> typ G n A k -> neutral phc n -> neNfC G n A k ->
  nfK G n A k.
Proof.
  intros Hk R HX Tn Nn Hn D r w. destruct (Hn D r w) as (v & T & kn & Hv & Hs & E). exists v.
  eapply nfC_ne; [exact Hk | exact (redTy_ren _ _ _ _ _ _ R w) | exact (neDataC_ren _ _ HX)
                 | exact (redTmC_refl _ _ _ _ (ren_typ _ _ _ _ _ _ Tn w)) | exact (ren_neutral _ _ _ Nn)
                 | exact Hv | exact Hs | exact E].
Qed.

Lemma ne_nfK2 G A k X n m : notP k -> redTy G A X k -> neDataC X -> typ G n A k -> typ G m A k ->
  neutral phc n -> neutral phc m -> neNfC2 G n m A k -> nfK2 G n m A k.
Proof.
  intros Hk R HX Tn Tm Nn Nm Hn D r w. destruct (Hn D r w) as (v & T & kn & T' & kn' & Hv & Hs & E & Hv' & Hs' & E').
  exists v. split.
  - eapply nfC_ne; [exact Hk | exact (redTy_ren _ _ _ _ _ _ R w) | exact (neDataC_ren _ _ HX)
                   | exact (redTmC_refl _ _ _ _ (ren_typ _ _ _ _ _ _ Tn w)) | exact (ren_neutral _ _ _ Nn)
                   | exact Hv | exact Hs | exact E].
  - eapply nfC_ne; [exact Hk | exact (redTy_ren _ _ _ _ _ _ R w) | exact (neDataC_ren _ _ HX)
                   | exact (redTmC_refl _ _ _ _ (ren_typ _ _ _ _ _ _ Tm w)) | exact (ren_neutral _ _ _ Nm)
                   | exact Hv' | exact Hs' | exact E'].
Qed.

Lemma nfK_id G t A k : wf G -> nfK G t A k -> exists v, nfC G t A k v.
Proof. intros Hw H. destruct (H G _ (wren_id _ Hw)) as [v Hv]. rewrite !ren_id in Hv. exists v. exact Hv. Qed.

Lemma nfK2_id G t u A k : wf G -> nfK2 G t u A k -> exists v, nfC G t A k v /\ nfC G u A k v.
Proof. intros Hw H. destruct (H G _ (wren_id _ Hw)) as [v Hv]. rewrite !ren_id in Hv. exists v. exact Hv. Qed.

Lemma neNfC_id G n A k : wf G -> neNfC G n A k -> neNfC0 G n A k.
Proof. intros Hw H. pose proof (H G _ (wren_id _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma neNfC2_id G n m A k : wf G -> neNfC2 G n m A k -> neNfC20 G n m A k.
Proof. intros Hw H. pose proof (H G _ (wren_id _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

(** ** Eliminations are typable at every weakening *)

Section ElimOkC.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G) (Hk : notP k).

  Lemma elimOk_pi_c kA kB F Gc D r a : redTy G A (tpi kA kB F Gc) k -> wren D r G -> typ D a (ren r F) kA ->
    elimOk A k (tapp kB) Gc kB D r a.
  Proof.
    intros R w Ha. destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_pi_c _ _ _ _ _ HFD HBD) as HS. unfold elimOk, codT. split.
    - intros f Hf. exact (ty_app _ _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hf) Ha HBD).
    - intros f g Hfg. exact (cong_app _ _ _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hfg) (eq_refl' _ _ _ _ Ha) HBD).
  Qed.

  Lemma projOkC_sig_c kA kB F Gc PF D r (w : wren D r G) : redTy G A (tsig kA kB F Gc) k ->
    projOkC G A k PF Gc kB kA F D r w.
  Proof.
    intros R. destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_sig_c _ _ _ _ _ HFD HBD) as HS. unfold projOkC, codT. split; [|split; [|split]].
    - intros p Hp0. exact (ty_fst _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq. exact (cong_fst _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
    - intros p Hp0 _. exact (ty_snd _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq _. exact (cong_snd _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
  Qed.

  (** Codomains at equal arguments. *)
  Lemma codT_eq D r (w : wren D r G) kA kB F Gc a b : isty G F kA -> isty (evar F kA :: G) Gc kB ->
    tmeq D a b (ren r F) kA -> tyeq D (codT Gc r b) (codT Gc r a) kB.
  Proof.
    intros HF HB E. pose proof (wren_haspred _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    unfold codT. exact (inst_tyeq_c _ _ _ _ _ _ _ _ HpD (tyeq_refl _ _ _ HBD) (Typing.eq_sym _ _ _ _ _ E)).
  Qed.
End ElimOkC.

(** ** Normal forms of elements of a family, at every weakening *)

Section FamNf.
  Variables (G : ctx) (F : tm) (kA : kind) (PF : forall D r, wren D r G -> Pack).
  Hypothesis XF : forall D r w, LRC D (ren r F) kA (PF D r w).
  Hypothesis EF : forall D r w t, pTm (PF D r w) t -> exists v, nfC D t (ren r F) kA v.
  Hypothesis EF2 : forall D r w t u, pTmEq (PF D r w) t u -> exists v, nfC D t (ren r F) kA v /\ nfC D u (ren r F) kA v.

  Lemma fam_wk D r (w : wren D r G) E s (ws : wren E s D) :
    PackWk s (PF D r w) (PF E _ (wcomp ws w)).
  Proof.
    destruct (LRC_wk _ _ _ _ (XF D r w) E s ws) as (P' & X' & W). rewrite ren_comp_eq in X'.
    pose proof (LRC_irrel _ _ _ _ X' _ (XF E _ (wcomp ws w))) as (E1 & E2 & E3). destruct W as (W1 & W2 & W3).
    split; [|split]; intros; [apply E1, W1 | apply E2, W2 | apply E3, W3]; assumption.
  Qed.

  Lemma fam_nfK D r (w : wren D r G) a : pTm (PF D r w) a -> nfK D a (ren r F) kA.
  Proof.
    intros h E s ws. pose proof (proj1 (proj2 (fam_wk D r w E s ws)) _ h) as h'.
    destruct (EF _ _ _ _ h') as [v Hv]. exists v. rewrite ren_comp_eq. exact Hv.
  Qed.

  Lemma fam_nfK2 D r (w : wren D r G) a b : pTmEq (PF D r w) a b -> nfK2 D a b (ren r F) kA.
  Proof.
    intros h E s ws. pose proof (proj2 (proj2 (fam_wk D r w E s ws)) _ _ h) as h'.
    destruct (EF2 _ _ _ _ _ h') as [v Hv]. exists v. rewrite ren_comp_eq. exact Hv.
  Qed.
End FamNf.

(** ** Neutral eliminations, at every weakening *)

Section NeK.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G) (Hk : notP k).

  Ltac at_world w :=
    let E := fresh "E" in let s := fresh "s" in let ws := fresh "ws" in
    intros E s ws;
    let w2 := fresh "w2" in pose (w2 := wcomp ws w);
    let HpE := fresh "HpE" in pose proof (wren_haspred _ _ _ w2 Hp) as HpE.

  Lemma neK_app kA kB F Gc D r (w : wren D r G) n a : redTy G A (tpi kA kB F Gc) k -> neNfC G n A k ->
    nfK D a (ren r F) kA -> neNfC D (tapp kB (ren r n) a) (codT Gc r a) kB.
  Proof.
    intros R Hn Ha. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    destruct (Ha E s ws) as [va Hva]. rewrite ren_comp_eq in Hva. pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq, ren_comp_eq.
    exact (neOut_0 _ _ _ _ _ (out_app _ HpE _ _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)).
  Qed.

  Lemma neK2_app kA kB F Gc D r (w : wren D r G) n m a b : redTy G A (tpi kA kB F Gc) k -> neNfC2 G n m A k ->
    nfK2 D a b (ren r F) kA -> tyeq D (codT Gc r b) (codT Gc r a) kB ->
    neNfC2 D (tapp kB (ren r n) a) (tapp kB (ren r m) b) (codT Gc r a) kB.
  Proof.
    intros R Hn Hab Eab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    destruct (Hab E s ws) as (va & Hva & Hvb). rewrite ren_comp_eq in Hva, Hvb.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tyeq _ _ _ _ _ _ Eab ws) as EabE. unfold codT in EabE. rewrite !ren_inst1, !ren_up_comp_eq in EabE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq, !ren_comp_eq.
    eapply neOut_20; [exact (out_app _ HpE _ _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)|].
    exact (neOut_conv _ _ _ _ _ _ (out_app _ HpE _ _ _ _ _ _ _ _ _ _ Hk Ho' RE Hvb) EabE).
  Qed.

  Lemma neK_fst kA kB F Gc D r (w : wren D r G) n : redTy G A (tsig kA kB F Gc) k -> neNfC G n A k ->
    neNfC D (tfst kA kB (ren r n)) (ren r F) kA.
  Proof.
    intros R Hn. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. rewrite !ren_comp_eq.
    exact (neOut_0 _ _ _ _ _ (out_fst _ HpE _ _ _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_fst kA kB F Gc D r (w : wren D r G) n m : redTy G A (tsig kA kB F Gc) k -> neNfC2 G n m A k ->
    neNfC2 D (tfst kA kB (ren r n)) (tfst kA kB (ren r m)) (ren r F) kA.
  Proof.
    intros R Hn. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. rewrite !ren_comp_eq.
    exact (neOut_20 _ _ _ _ _ _ (out_fst _ HpE _ _ _ _ _ _ _ _ Hk Ho RE) (out_fst _ HpE _ _ _ _ _ _ _ _ Hk Ho' RE)).
  Qed.

  Lemma neK_snd kA kB F Gc D r (w : wren D r G) n : redTy G A (tsig kA kB F Gc) k -> neNfC G n A k ->
    neNfC D (tsnd kA kB (ren r n)) (codT Gc r (tfst kA kB (ren r n))) kB.
  Proof.
    intros R Hn. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq. cbn [ren]. rewrite !ren_comp_eq.
    exact (neOut_0 _ _ _ _ _ (out_snd _ HpE _ _ _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_snd kA kB F Gc D r (w : wren D r G) n m : redTy G A (tsig kA kB F Gc) k -> neNfC2 G n m A k ->
    tyeq D (codT Gc r (tfst kA kB (ren r m))) (codT Gc r (tfst kA kB (ren r n))) kB ->
    neNfC2 D (tsnd kA kB (ren r n)) (tsnd kA kB (ren r m)) (codT Gc r (tfst kA kB (ren r n))) kB.
  Proof.
    intros R Hn Eab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tyeq _ _ _ _ _ _ Eab ws) as EabE. unfold codT in EabE. rewrite !ren_inst1, !ren_up_comp_eq in EabE.
    cbn [ren] in EabE. rewrite !ren_comp_eq in EabE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq. cbn [ren]. rewrite !ren_comp_eq.
    eapply neOut_20; [exact (out_snd _ HpE _ _ _ _ _ _ _ _ Hk Ho RE)|].
    exact (neOut_conv _ _ _ _ _ _ (out_snd _ HpE _ _ _ _ _ _ _ _ Hk Ho' RE) EabE).
  Qed.

  (** Applications of a neutral family are neutral codes: equal at
      arguments with a common normal form, and with one shape at any two
      arguments. *)
  Lemma neK_papp kI k' I D r (w : wren D r G) n a : redTy G A (tparam kI k' I) k -> neNfC G n A k ->
    nfK D a (ren r I) kI -> neNfC D (tpapp kI k' (ren r n) a) (tsort k') (usort k').
  Proof.
    intros R Hn Ha. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    destruct (Ha E s ws) as [va Hva]. rewrite ren_comp_eq in Hva. pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE |- *.
    rewrite ren_comp_eq.
    exact (neOut_0 _ _ _ _ _ (out_papp _ HpE _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)).
  Qed.

  Lemma neK2_papp kI k' I D r (w : wren D r G) n m a b : redTy G A (tparam kI k' I) k -> neNfC2 G n m A k ->
    nfK2 D a b (ren r I) kI -> neNfC2 D (tpapp kI k' (ren r n) a) (tpapp kI k' (ren r m) b) (tsort k') (usort k').
  Proof.
    intros R Hn Hab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    destruct (Hab E s ws) as (va & Hva & Hvb). rewrite ren_comp_eq in Hva, Hvb.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE |- *. rewrite !ren_comp_eq.
    exact (neOut_20 _ _ _ _ _ _ (out_papp _ HpE _ _ _ _ _ _ _ _ _ Hk Ho RE Hva) (out_papp _ HpE _ _ _ _ _ _ _ _ _ Hk Ho' RE Hvb)).
  Qed.

  Lemma neK_papp_shape kI k' I D r (w : wren D r G) n a b : redTy G A (tparam kI k' I) k -> neNfC G n A k ->
    typ G n A k -> nfK D a (ren r I) kI -> nfK D b (ren r I) kI ->
    nfTK2 D (tpapp kI k' (ren r n) a) (tpapp kI k' (ren r n) b) k'.
  Proof.
    intros R Hn Tn Ha Hb. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    destruct (Ha E s ws) as [va Hva]. destruct (Hb E s ws) as [vb Hvb]. rewrite ren_comp_eq in Hva, Hvb.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE |- *. rewrite !ren_comp_eq.
    destruct (inv_param _ _ _ _ _ _ Hp Hk R) as (Hkle & HI).
    pose proof (isty_param_c _ _ k' _ (ren_isty _ _ _ _ _ HI w2)) as HPE.
    pose proof (tm_down _ _ _ _ _ _ RE Hkle HPE (ren_typ _ _ _ _ _ _ Tn w2)) as TnE.
    pose proof (redTy_refl _ _ _ (isty_usort _ k' (wren_wf _ _ _ w2))) as RU.
    exists (neShape k' (tpapp kI k' vn tstar)). split.
    - replace (neShape k' (tpapp kI k' vn tstar)) with (neShape k' (tpapp kI k' vn va)) by (destruct k'; reflexivity).
      apply (ne_code_shape _ HpE _ _ _ (notP_usort k') RU); [| exact (out_papp _ HpE _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)].
      exact (ty_papp _ _ _ _ _ _ (ren_isty _ _ _ _ _ HI w2) TnE (nfC_typ _ _ _ _ _ Hva)).
    - replace (neShape k' (tpapp kI k' vn tstar)) with (neShape k' (tpapp kI k' vn vb)) by (destruct k'; reflexivity).
      apply (ne_code_shape _ HpE _ _ _ (notP_usort k') RU); [| exact (out_papp _ HpE _ _ _ _ _ _ _ _ _ Hk Ho RE Hvb)].
      exact (ty_papp _ _ _ _ _ _ (ren_isty _ _ _ _ _ HI w2) TnE (nfC_typ _ _ _ _ _ Hvb)).
  Qed.
End NeK.

(** Variables. *)
Lemma ne_var x : neutral phc (tvar x).
Proof. split; cbn; tauto. Qed.

Lemma var0_typC G F kA : wf G -> isty G F kA -> typ (evar F kA :: G) (tvar 0) (ren S F) kA.
Proof. intros Hw HF. exact (ty_var _ _ _ _ (wf_var _ _ _ Hw HF) (look_here F kA G)). Qed.

Lemma var_neK G x T k : wf G -> lookup G x T k -> neNfC G (tvar x) T k.
Proof.
  intros Hw Hl D r w. pose proof (proj1 (proj2 w) _ _ _ Hl) as HlD.
  exists (tvar (r x)), (ren r T), k. split; [exact (nfneC_var _ _ _ _ (wren_wf _ _ _ w) HlD)|].
  split; [apply samecls_refl|]. apply tyeqk_refl. exact (lookup_isty _ _ _ _ (wren_wf _ _ _ w) HlD).
Qed.

(** ** The combined statement *)

Definition EscC G A k P : Prop :=
  (forall n, typ G n A k -> neutral phc n -> neNfC G n A k -> pTm P n) /\
  (forall n m, typ G n A k -> typ G m A k -> neutral phc n -> neutral phc m -> tmeq G n m A k ->
     neNfC2 G n m A k -> pTmEq P n m) /\
  (forall t, pTm P t -> exists v, nfC G t A k v) /\
  (forall t u, pTmEq P t u -> exists v, nfC G t A k v /\ nfC G u A k v).

Lemma EscC_conv G A k P Q : EscC G A k P -> PackEq P Q -> EscC G A k Q.
Proof.
  intros (R1 & R2 & E1 & E2) E. split; [|split; [|split]].
  - intros; apply (PE_tm1 _ _ _ E); auto.
  - intros; apply (PE_tmeq1 _ _ _ _ E); auto.
  - intros t Ht; apply E1, (PE_tm2 _ _ _ E), Ht.
  - intros t u Ht; apply E2, (PE_tmeq2 _ _ _ _ E), Ht.
Qed.

(** ** Neutral functions *)

Section FunReflC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind).
  Hypothesis Helim : forall f a, neutral phc f -> neutral phc (elim f a).
  Hypothesis IG : forall D r w a h, EscC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis N1 : forall n D r (w : wren D r G) a (h : pTm (PF D r w) a), neNfC G n A k ->
    neNfC D (elim (ren r n) a) (codT Cod r a) kC.
  Hypothesis N2 : forall n m D r (w : wren D r G) a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
    pTmEq (PF D r w) a b -> neNfC2 G n m A k ->
    neNfC2 D (elim (ren r n) a) (elim (ren r m) b) (codT Cod r a) kC.
  Hypothesis N3 : forall n m D r (w : wren D r G) a (h : pTm (PF D r w) a), neNfC2 G n m A k ->
    neNfC2 D (elim (ren r n) a) (elim (ren r m) a) (codT Cod r a) kC.

  Lemma funTmC_ne n : typ G n A k -> neutral phc n -> neNfC G n A k -> funTmC G A k PF PG elim Cod kC n.
  Proof.
    intros Hn Nn Hnf. split; [exact Hn|]. split.
    - intros D r w a h [Ho _]. apply (proj1 (IG D r w a h)).
      + apply Ho. eapply ren_typ; eassumption.
      + apply Helim, ren_neutral, Nn.
      + exact (N1 n D r w a h Hnf).
    - intros D r w a b h hb Hab Ho Ho2. destruct (Ho2 (ren r n)) as [Ht2 He]; [eapply ren_typ; eassumption|].
      apply (proj1 (proj2 (IG D r w a h))); [ | exact Ht2 | apply Helim, ren_neutral, Nn | apply Helim, ren_neutral, Nn
                                              | exact He | exact (N2 n n D r w a b h hb Hab (neNfC_refl _ _ _ _ Hnf))].
      apply (proj1 Ho). eapply ren_typ; eassumption.
  Qed.

  Lemma funTmEqC_ne n m : typ G n A k -> typ G m A k -> neutral phc n -> neutral phc m -> tmeq G n m A k ->
    neNfC2 G n m A k -> funTmEqC G A k PF PG elim Cod kC n m.
  Proof.
    intros Hn Hm Nn Nm Hnm Hnf.
    split; [apply funTmC_ne; [assumption | assumption | exact (neNfC2_l _ _ _ _ _ Hnf)]|].
    split; [apply funTmC_ne; [assumption | assumption | exact (neNfC2_r _ _ _ _ _ Hnf)]|].
    split; [exact Hnm|]. intros D r w a h Ho. apply (proj1 (proj2 (IG D r w a h))).
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply Helim, ren_neutral, Nn.
    - apply Helim, ren_neutral, Nm.
    - apply (proj2 Ho). eapply ren_tmeq; eassumption.
    - exact (N3 n m D r w a h Hnf).
  Qed.
End FunReflC.

(** ** The cases *)

Section EscCases.

  Lemma escC_prop G A : isty G A kP -> EscC G A kP (propPack G A kP).
  Proof.
    intros HA. unfold EscC; cbn; unfold irrTm, irrTmEq. split; [|split; [|split]].
    - intros; assumption.
    - intros; repeat split; assumption.
    - intros t Ht. exists tstar. apply nfC_irr; exact Ht.
    - intros t u (Ht & Hu & _). exists tstar. split; apply nfC_irr; assumption.
  Qed.

  Lemma escC_U G A k k' : wf G -> haspred G -> notP k -> redTy G A (tsort k') k -> EscC G A k (uPackC G A k k').
  Proof.
    intros Hw Hp Hk R. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exact (ne_code_K _ _ _ _ _ Hp Hk R Hn Hnf).
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exact (ne_code_K2 _ _ _ _ _ _ Hp Hk R Hn Hm Hnf).
    - intros t (Ht & HK & _). exact (nfK_id _ _ _ _ Hw HK).
    - intros t u (_ & _ & _ & HK & _). exact (nfK2_id _ _ _ _ _ Hw HK).
  Qed.

  Lemma escC_ne G A k N : wf G -> haspred G -> notP k -> redTy G A N k -> neutral phs N -> EscC G A k (nePackC G A k N).
  Proof.
    intros Hw Hp Hk R HN. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exists n. split; [exact (redTmC_refl _ _ _ _ Hn) | split; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exists n, m. split; [exact (redTmC_refl _ _ _ _ Hn)|]. split; [exact (redTmC_refl _ _ _ _ Hm)|].
      split; [exact Nn|]. split; [exact Nm | exact Hnf].
    - intros t (Ht & m & Rm & Nm & Hnf). destruct (neNfC_id _ _ _ _ Hw Hnf) as (v & T & kn & Hv & Hs & Hc).
      exists v. eapply nfC_ne; [exact Hk | exact R | apply neDataC_ne; exact HN | exact Rm | exact Nm | exact Hv | exact Hs | exact Hc].
    - intros t u (Ht & Hu & _ & n1 & m1 & Rn & Rm & Nn & Nm & Hnf).
      destruct (neNfC2_id _ _ _ _ _ Hw Hnf) as (v & T & kn & T2 & kn2 & Hv & Hs & Hc & Hv2 & Hs2 & Hc2).
      exists v. split; (eapply nfC_ne; [exact Hk | exact R | apply neDataC_ne; exact HN | eassumption ..]).
  Qed.

  Lemma escC_unit G A k : wf G -> haspred G -> notP k -> redTy G A tunitT k -> EscC G A k (unitPackC G A k).
  Proof.
    intros Hw Hp Hk R. cbn. split; [|split; [|split]].
    - intros; assumption.
    - intros; repeat split; assumption.
    - intros t Ht. exists tstarT. apply nfC_unit; assumption.
    - intros t u (Ht & Hu & _). exists tstarT. split; apply nfC_unit; assumption.
  Qed.

  Lemma escC_pi G A k kA kB F Gc PF PG : wf G -> haspred G -> notP k -> redTy G A (tpi kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), EscC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    EscC G A k (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
                       (funTmC G A k PF PG (tapp kB) Gc kB) (funTmEqC G A k PF PG (tapp kB) Gc kB)).
  Proof.
    intros Hw Hp Hk R HF HGc XF IF XG IG.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typC _ _ _ Hw HF) (ne_var 0) (var_neK _ _ _ _ Hw1 (look_here F kA G))).
    pose (EF := fun D r w t (h : pTm (PF D r w) t) => proj1 (proj2 (proj2 (IF D r w))) t h).
    pose (EF2 := fun D r w t u (h : pTmEq (PF D r w) t u) => proj2 (proj2 (proj2 (IF D r w))) t u h).
    assert (N1 : forall n D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC G n A k ->
               neNfC D (tapp kB (ren r0 n) a) (codT Gc r0 a) kB)
      by (intros n D r0 w a h Hn; exact (neK_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hn (fam_nfK _ _ _ _ XF EF _ _ w _ h))).
    assert (N2 : forall n m D r0 (w : wren D r0 G) a b (h : pTm (PF D r0 w) a), pTm (PF D r0 w) b ->
               pTmEq (PF D r0 w) a b -> neNfC2 G n m A k ->
               neNfC2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) b) (codT Gc r0 a) kB).
    { intros n m D r0 w a b h hb Hab Hn.
      exact (neK2_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn (fam_nfK2 _ _ _ _ XF EF2 _ _ w _ _ Hab)
               (codT_eq _ Hp _ _ w _ _ _ _ _ _ HF HGc (LRC_pTmEq _ _ _ _ _ _ (XF _ _ w) Hab))). }
    assert (N3 : forall n m D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC2 G n m A k ->
               neNfC2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) a) (codT Gc r0 a) kB).
    { intros n m D r0 w a h Hn.
      exact (neK2_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn (nfK_refl _ _ _ _ (fam_nfK _ _ _ _ XF EF _ _ w _ h))
               (tyeq_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ (XG _ _ w _ h)))))). }
    assert (Eok : elimOk A k (tapp kB) Gc kB (evar F kA :: G) S (tvar 0))
      by (exact (elimOk_pi_c _ _ _ Hp Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF))).
    cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. apply funTmC_ne; first [assumption | intros; apply ne_app; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. apply funTmEqC_ne; first [assumption | intros; apply ne_app; assumption].
    - intros f (Hf & Happ & _). pose proof (Happ _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (IG _ _ w1 _ h0))) _ Ha) as [vb Hvb]. rewrite inst1_upS_var0 in Hvb.
      exists (tlam kB tstar vb). eapply nfC_pi; [exact Hk | exact Hf | exact R | exact Hvb].
    - intros f g (Hf & Hg & _ & Hr). pose proof (Hr _ _ w1 _ h0 Eok) as Ha.
      destruct (proj2 (proj2 (proj2 (IG _ _ w1 _ h0))) _ _ Ha) as (vb & Hvb & Hvb').
      rewrite inst1_upS_var0 in Hvb, Hvb'.
      exists (tlam kB tstar vb).
      split; (eapply nfC_pi; [exact Hk | first [exact (proj1 Hf) | exact (proj1 Hg)] | exact R | eassumption]).
  Qed.

  Lemma escC_sig G A k kA kB F Gc PF PG : wf G -> haspred G -> notP k -> redTy G A (tsig kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), EscC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    EscC G A k (mkPack (fun B => binderEqC G A k PF PG B (tsig kA kB))
                       (sigTmC G A k PF PG Gc kB kA F) (sigTmEqC G A k PF PG Gc kB kA F)).
  Proof.
    intros Hw Hp Hk R HF HGc XF IF XG IG. pose proof (wren_id _ Hw) as wid.
    assert (Hs1 : forall x, typ G x A k -> neutral phc x -> neNfC G x A k -> sigTmC G A k PF PG Gc kB kA F x).
    { intros x Hx Nx Hxf. split; [exact Hx|]. intros D r w Ho. pose proof (ren_typ _ _ _ _ _ _ Hx w) as Hx'.
      pose (hf := proj1 (IF D r w) _ (proj1 Ho _ Hx') (ne_fst _ _ _ (ren_neutral _ _ _ Nx))
                    (neK_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hxf)).
      exists hf. apply (proj1 (IG D r w _ hf)); [exact (proj1 (proj2 (proj2 Ho)) _ Hx' hf) | apply ne_snd, ren_neutral, Nx |].
      exact (neK_snd _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hxf). }
    cbn. split; [|split; [|split]].
    - exact Hs1.
    - intros n m Hn Hm Nn Nm Hnm Hnf.
      split; [exact (Hs1 _ Hn Nn (neNfC2_l _ _ _ _ _ Hnf))|].
      split; [exact (Hs1 _ Hm Nm (neNfC2_r _ _ _ _ _ Hnf))|]. split; [exact Hnm|].
      intros D r w Ho. pose proof (ren_typ _ _ _ _ _ _ Hn w) as Hn'. pose proof (ren_typ _ _ _ _ _ _ Hm w) as Hm'.
      pose proof (ren_tmeq _ _ _ _ _ _ _ Hnm w) as Hnm'.
      pose proof (proj1 (proj2 Ho) _ _ Hnm') as Ef.
      split.
      + apply (proj1 (proj2 (IF D r w))); [exact (proj1 Ho _ Hn') | exact (proj1 Ho _ Hm') | apply ne_fst, ren_neutral; assumption
                                           | apply ne_fst, ren_neutral; assumption | exact Ef |].
        exact (neK2_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hnf).
      + intros h. pose proof (codT_eq _ Hp _ _ w _ _ _ _ _ _ HF HGc Ef) as EC.
        apply (proj1 (proj2 (IG D r w _ h))).
        * exact (proj1 (proj2 (proj2 Ho)) _ Hn' h).
        * eapply ty_conv; [| exact EC].
          assert (hm : pTm (PF D r w) (tfst kA kB (ren r m))).
          { apply (proj1 (IF D r w)); [exact (proj1 Ho _ Hm') | apply ne_fst, ren_neutral; assumption |].
            exact (neK_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ R (neNfC2_r _ _ _ _ _ Hnf)). }
          exact (proj1 (proj2 (proj2 Ho)) _ Hm' hm).
        * apply ne_snd, ren_neutral; assumption.
        * apply ne_snd, ren_neutral; assumption.
        * exact (proj2 (proj2 (proj2 Ho)) _ _ Hnm' h).
        * exact (neK2_snd _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hnf EC).
    - intros t (Ht & Hc). destruct (Hc G _ wid (projOkC_sig_c _ _ _ Hp Hk _ _ _ _ _ _ _ wid R)) as [h1 Hs].
      destruct (proj1 (proj2 (proj2 (IF _ _ wid))) _ h1) as [v1 Hv1].
      destruct (proj1 (proj2 (proj2 (IG _ _ wid _ h1))) _ Hs) as [v2 Hv2].
      rewrite !ren_id in Hv1. rewrite !ren_id, ren_upr_id', ?ren_id in Hv2.
      exists (tpair kA kB v1 v2). eapply nfC_sig; [exact Hk | exact Ht | exact R | exact Hv1 | exact Hv2].
    - intros t u (Hpt & Hqt & _ & Hr). pose proof (projOkC_sig_c _ _ _ Hp Hk _ _ _ _ PF _ _ wid R) as Hok.
      destruct (proj2 Hpt G _ wid Hok) as [h1 _]. destruct (Hr G _ wid Hok) as [Hf Hs].
      destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ Hf) as (v1 & Hv1 & Hv1').
      destruct (proj2 (proj2 (proj2 (IG _ _ wid _ h1))) _ _ (Hs h1)) as (v2 & Hv2 & Hv2').
      rewrite !ren_id in Hv1, Hv1'. rewrite !ren_id, ren_upr_id', ?ren_id in Hv2, Hv2'. rewrite ?ren_id in Hv2'.
      pose proof (LRC_pTmEq _ _ _ _ _ _ (XF _ _ wid) Hf) as Ef. rewrite !ren_id in Ef.
      exists (tpair kA kB v1 v2). split; [eapply nfC_sig; [exact Hk | exact (proj1 Hpt) | exact R | exact Hv1 | exact Hv2]|].
      eapply nfC_sig; [exact Hk | exact (proj1 Hqt) | exact R | exact Hv1' |].
      eapply nfC_conv; [exact Hv2' | exact Hp |].
      exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HGc) Ef).
  Qed.

  Lemma escC_sum G A k k0 A1 A2 P1 P2 : wf G -> haspred G -> notP k -> redTy G A (tsum k0 A1 A2) k ->
    EscC G A1 k0 P1 -> EscC G A2 k0 P2 -> EscC G A k (sumPackC G A k P1 k0 P2 A1 A2).
  Proof.
    intros Hw Hp Hk R E1 E2. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exists n. split; [exact (redTmC_refl _ _ _ _ Hn)|]. right; right. split; assumption.
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exists n, m. split; [exact (redTmC_refl _ _ _ _ Hn)|]. split; [exact (redTmC_refl _ _ _ _ Hm)|].
      right; right. split; [exact Nn|]. split; [exact Nm | exact Hnf].
    - intros t (Ht & wt & Rw & [[a [-> Ha]] | [[b [-> Hb]] | [Nw Hnf]]]).
      + destruct (proj1 (proj2 (proj2 E1)) _ Ha) as [va Hva]. exists (tinl k0 va). eapply nfC_inl; eassumption.
      + destruct (proj1 (proj2 (proj2 E2)) _ Hb) as [vb Hvb]. exists (tinr k0 vb). eapply nfC_inr; eassumption.
      + destruct (neNfC_id _ _ _ _ Hw Hnf) as (v & T & kn & Hv & Hs & Hc).
        exists v. eapply nfC_ne; [exact Hk | exact R | apply neDataC_sum | exact Rw | exact Nw | exact Hv | exact Hs | exact Hc].
    - intros t u (Ht & Hu & _ & wt & wu & Rt & Ru & [[a [a' [-> [-> Ha]]]] | [[b [b' [-> [-> Hb]]]] | [Nt [Nu Hnf]]]]).
      + destruct (proj2 (proj2 (proj2 E1)) _ _ Ha) as (va & Hva & Hva').
        exists (tinl k0 va). split; eapply nfC_inl; eassumption.
      + destruct (proj2 (proj2 (proj2 E2)) _ _ Hb) as (vb & Hvb & Hvb').
        exists (tinr k0 vb). split; eapply nfC_inr; eassumption.
      + destruct (neNfC2_id _ _ _ _ _ Hw Hnf) as (v & T & kn & T2 & kn2 & Hv & Hs & Hc & Hv2 & Hs2 & Hc2).
        exists v. split; (eapply nfC_ne; [exact Hk | exact R | apply neDataC_sum | eassumption ..]).
  Qed.

  Lemma escC_id G A k kA A0 a b PA : wf G -> haspred G -> notP k -> redTy G A (tid kA A0 a b) k ->
    EscC G A0 kA PA -> EscC G A k (idPackC G A k PA kA A0 a b).
  Proof.
    intros Hw Hp Hk R E. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exists n. split; [exact (redTmC_refl _ _ _ _ Hn)|]. right. split; assumption.
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exists n, m. split; [exact (redTmC_refl _ _ _ _ Hn)|]. split; [exact (redTmC_refl _ _ _ _ Hm)|].
      right. split; [exact Nn|]. split; [exact Nm | exact Hnf].
    - intros t (Ht & wt & Rw & [(x & -> & Hx) | [Nw Hnf]]).
      + destruct (proj1 (proj2 (proj2 E)) _ Hx) as [vx Hvx]. exists (trefl kA vx). eapply nfC_refl; eassumption.
      + destruct (neNfC_id _ _ _ _ Hw Hnf) as (v & T & kn & Hv & Hs & Hc).
        exists v. eapply nfC_ne; [exact Hk | exact R | apply neDataC_id | exact Rw | exact Nw | exact Hv | exact Hs | exact Hc].
    - intros t u (Ht & Hu & _ & wt & wu & Rt & Ru & [(x & y & -> & -> & Hxy) | [Nt [Nu Hnf]]]).
      + destruct (proj2 (proj2 (proj2 E)) _ _ Hxy) as (vx & Hvx & Hvy).
        exists (trefl kA vx). split; eapply nfC_refl; eassumption.
      + destruct (neNfC2_id _ _ _ _ _ Hw Hnf) as (v & T & kn & T2 & kn2 & Hv & Hs & Hc & Hv2 & Hs2 & Hc2).
        exists v. split; (eapply nfC_ne; [exact Hk | exact R | apply neDataC_id | eassumption ..]).
  Qed.

  Lemma escC_param G A k kI k' I PI : wf G -> haspred G -> notP k -> redTy G A (tparam kI k' I) k ->
    (forall D r (w : wren D r G), LRC D (ren r I) kI (PI D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r I) kI (PI D r w)) ->
    EscC G A k (paramPackC G A k PI kI k').
  Proof.
    intros Hw Hp Hk R XI II. destruct (inv_param _ _ _ _ _ _ Hp Hk R) as (Hkle & HI).
    pose (EF := fun D r w t (h : pTm (PI D r w) t) => proj1 (proj2 (proj2 (II D r w))) t h).
    pose (EF2 := fun D r w t u (h : pTmEq (PI D r w) t u) => proj2 (proj2 (proj2 (II D r w))) t u h).
    assert (TF : forall F D r (w : wren D r G), typ G F A k ->
               typ D (ren r F) (tparam kI k' (ren r I)) (kpi kI (usort k')))
      by (intros F D r w TF; exact (tm_down _ _ _ _ _ _ (redTy_ren _ _ _ _ _ _ R w) Hkle
                                      (isty_param_c _ _ k' _ (ren_isty _ _ _ _ _ HI w)) (ren_typ _ _ _ _ _ _ TF w))).
    assert (Tapp : forall F D r (w : wren D r G) a, typ G F A k -> typ D a (ren r I) kI ->
               typ D (tpapp kI k' (ren r F) a) (tsort k') (usort k'))
      by (intros F D r w a TF0 Ta; exact (ty_papp _ _ _ _ _ _ (ren_isty _ _ _ _ _ HI w) (TF _ _ _ w TF0) Ta)).
    assert (RU : forall D r (w : wren D r G), redTy D (tsort k') (tsort k') (usort k'))
      by (intros D r w; exact (redTy_refl _ _ _ (isty_usort _ k' (wren_wf _ _ _ w)))).
    assert (RF : forall F, typ G F A k -> neutral phc F -> neNfC G F A k -> famTmC G A k PI kI k' F).
    { intros F TF0 NF HF. split; [exact TF0|].
      split; [exact (ne_nfK _ _ _ _ _ Hk R (neDataC_param _ _ _) TF0 NF HF)|]. split; [|split].
      - intros D r w a ha. pose proof (LRC_pTm _ _ _ _ _ (XI D r w) ha) as Ta.
        pose proof (neK_papp _ _ _ Hp Hk _ _ _ _ _ w _ _ R HF (fam_nfK _ _ _ _ XI EF _ _ w _ ha)) as Na.
        split; [exact (Tapp _ _ _ w _ TF0 Ta)|].
        exact (ne_code_K _ _ _ _ _ (wren_haspred _ _ _ w Hp) (notP_usort k') (RU _ _ w) (Tapp _ _ _ w _ TF0 Ta) Na).
      - intros D r w a b hab. pose proof (LRC_pTmEq_l _ _ _ _ _ _ (XI D r w) hab) as Ta.
        pose proof (LRC_pTmEq_r _ _ _ _ _ _ (XI D r w) hab) as Tb.
        pose proof (neK2_papp _ _ _ Hp Hk _ _ _ _ _ w _ _ _ _ R (neNfC_refl _ _ _ _ HF)
                      (fam_nfK2 _ _ _ _ XI EF2 _ _ w _ _ hab)) as Nab.
        split; [exact (Tapp _ _ _ w _ TF0 Ta)|]. split; [exact (Tapp _ _ _ w _ TF0 Tb)|].
        split; [exact (cong_papp _ _ _ _ _ _ _ _ (ren_isty _ _ _ _ _ HI w) (eq_refl' _ _ _ _ (TF _ _ _ w TF0))
                                 (LRC_pTmEq _ _ _ _ _ _ (XI D r w) hab))|].
        exact (ne_code_K2 _ _ _ _ _ _ (wren_haspred _ _ _ w Hp) (notP_usort k') (RU _ _ w)
                 (Tapp _ _ _ w _ TF0 Ta) (Tapp _ _ _ w _ TF0 Tb) Nab).
      - intros D r w a b ha hb.
        exact (neK_papp_shape _ _ _ Hp Hk _ _ _ _ _ w _ _ _ R HF TF0 (fam_nfK _ _ _ _ XI EF _ _ w _ ha)
                 (fam_nfK _ _ _ _ XI EF _ _ w _ hb)). }
    cbn. split; [|split; [|split]].
    - exact RF.
    - intros n m Hn Hm Nn Nm Hnm Hnf. unfold famTmEqC.
      split; [exact (RF _ Hn Nn (neNfC2_l _ _ _ _ _ Hnf))|]. split; [exact (RF _ Hm Nm (neNfC2_r _ _ _ _ _ Hnf))|].
      split; [exact Hnm|]. split; [exact (ne_nfK2 _ _ _ _ _ _ Hk R (neDataC_param _ _ _) Hn Hm Nn Nm Hnf)|].
      intros D r w a ha. pose proof (LRC_pTm _ _ _ _ _ (XI D r w) ha) as Ta.
      pose proof (neK2_papp _ _ _ Hp Hk _ _ _ _ _ w _ _ _ _ R Hnf
                    (nfK_refl _ _ _ _ (fam_nfK _ _ _ _ XI EF _ _ w _ ha))) as Nab.
      split; [exact (Tapp _ _ _ w _ Hn Ta)|]. split; [exact (Tapp _ _ _ w _ Hm Ta)|].
      split; [exact (cong_papp _ _ _ _ _ _ _ _ (ren_isty _ _ _ _ _ HI w)
                       (tmeq_down _ _ _ _ _ _ _ (redTy_ren _ _ _ _ _ _ R w) Hkle
                          (isty_param_c _ _ k' _ (ren_isty _ _ _ _ _ HI w)) (ren_tmeq _ _ _ _ _ _ _ Hnm w))
                       (eq_refl' _ _ _ _ Ta))|].
      exact (ne_code_K2 _ _ _ _ _ _ (wren_haspred _ _ _ w Hp) (notP_usort k') (RU _ _ w)
               (Tapp _ _ _ w _ Hn Ta) (Tapp _ _ _ w _ Hm Ta) Nab).
    - intros t (_ & HK & _). exact (nfK_id _ _ _ _ Hw HK).
    - intros t u (_ & _ & _ & HK & _). exact (nfK2_id _ _ _ _ _ Hw HK).
  Qed.

End EscCases.

(** ** The theorem *)

Theorem LRC_esc G A k P : LRC G A k P -> EscC G A k P.
Proof.
  induction 1.
  - apply escC_prop; assumption.
  - apply escC_U; assumption.
  - apply escC_ne; assumption.
  - apply escC_unit; assumption.
  - eapply escC_pi; eassumption.
  - eapply escC_sig; eassumption.
  - apply escC_sum; assumption.
  - apply escC_id; assumption.
  - eapply escC_param; eassumption.
  - eapply EscC_conv; eassumption.
Qed.

Section Cor.
  Variables (G : ctx) (A : tm) (k : kind) (P : Pack) (X : LRC G A k P).

  Lemma LRC_reflect n : typ G n A k -> neutral phc n -> neNfC G n A k -> pTm P n.
  Proof. exact (proj1 (LRC_esc _ _ _ _ X) n). Qed.

  Lemma LRC_reflect_eq n m : typ G n A k -> typ G m A k -> neutral phc n -> neutral phc m -> tmeq G n m A k ->
    neNfC2 G n m A k -> pTmEq P n m.
  Proof. exact (proj1 (proj2 (LRC_esc _ _ _ _ X)) n m). Qed.

  Lemma LRC_esc_tm t : pTm P t -> exists v, nfC G t A k v.
  Proof. exact (proj1 (proj2 (proj2 (LRC_esc _ _ _ _ X))) t). Qed.

  Lemma LRC_esc_eq t u : pTmEq P t u -> exists v, nfC G t A k v /\ nfC G u A k v.
  Proof. exact (proj2 (proj2 (proj2 (LRC_esc _ _ _ _ X))) t u). Qed.

  (** Variables are reducible. *)
  Lemma LRC_var x : lookup G x A k -> pTm P (tvar x).
  Proof.
    intros Hl. destruct (LRC_wf _ _ _ _ X) as (Hw & _).
    apply LRC_reflect; [exact (ty_var _ _ _ _ Hw Hl) | apply ne_var | exact (var_neK _ _ _ _ Hw Hl)].
  Qed.
End Cor.
