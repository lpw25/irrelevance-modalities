(** * Phase c: reflection and escape.

    Reflection: well-typed neutral terms whose normal forms exist at every
    weakening are in every pack (pairs with common normal forms are
    equal). Escape: elements of packs have normal forms, equal elements a
    common one. The two are proved together, by induction on the
    derivation: reflecting a neutral function needs the normal forms of
    its arguments, and escaping a function needs a reflected variable. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReReflect
  NNfE NNfEAux NNfERen NNfESound MLReProps MLReWk MLReReflect MComplete
  NLReWk MLReRefl CTy CNf CNfDet CNfAux CNfRen CNfSound CNfSoundNe CLR CLRProps CLRWk CLRRefl.

(** ** Neutrals at phase c *)

Lemma neC_var x : neutral phc (tvar x).
Proof. split; cbn; auto. Qed.

Lemma neC_app kB f a : neutral phc f -> neutral phc (tapp kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_inst kB f a : neutral phc f -> neutral phc (tinst kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_fst kA kB p : neutral phc p -> neutral phc (tfst kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_snd kA kB p : neutral phc p -> neutral phc (tsnd kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_unbox P a : neutral phc a -> neutral phc (tunbox P a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_outS b x : neutral phc x -> neutral phc (toutS Pe b x).
Proof. intros [Hw Hc]. split; [cbn; repeat split; [exact Hw | destruct x; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma neC_sel a : neutral phc a -> neutral phc (tsel a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma redTmC_refl G t A k : typ G t A k -> redTmC G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

(** ** The weak-head normal form of an inferred type *)

Section Inf.
  Variables (D : ctx) (Hp : haspred D Pc) (Hw : wf D).

  Lemma inf_whnf T kn A k X : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn -> redTy D A X k -> whnf phe X ->
    exists W m, redTy D T W kn /\ whnf phe W /\ tyeq D X W (kcls kn m) /\ isty D X (kcls kn m).
  Proof.
    intros Hs Hkn HT E R HX. destruct (c_whnf _ _ _ Hp Hkn HT) as (W & RW & HW).
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs RW R E) as [m Em].
    exists W, m. split; [exact RW|]. split; [exact HW|]. split; [apply tyeq_sym; exact Em|].
    exact (proj2 (c_tyeq_isty _ _ _ _ Hp Em)).
  Qed.

  Lemma inf_pi T kn A k kA kB F B : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tpi kA kB F B) k ->
    exists F' B', redTy D T (tpi kA kB F' B') kn /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_pi _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ _ (redTy_refl _ _ _ HX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists F', B'. split; [exact RW|]. split; [exact EF | exact Hpw].
  Qed.

  Lemma inf_fall T kn A k i kB F B : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tfall i kB F B) k ->
    exists F' B', redTy D T (tfall i kB F' B') kn /\ tyeq D F F' (kG i) /\ Pointwise D F B B' (kG i) kB.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_fall _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ _ (redTy_refl _ _ _ HX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists F', B'. split; [exact RW|]. split; [exact EF | exact Hpw].
  Qed.

  Lemma inf_sig T kn A k kA kB F B : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tsig kA kB F B) k ->
    exists F' B', redTy D T (tsig kA kB F' B') kn /\ tyeq D F F' kA /\ Pointwise D F B B' kA kB.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_sig _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ _ (redTy_refl _ _ _ HX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists F', B'. split; [exact RW|]. split; [exact EF | exact Hpw].
  Qed.

  Lemma inf_open T kn A k P k0 A0 : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (topen P k0 A0) k ->
    exists A0', redTy D T (topen P k0 A0') kn /\ tyeq (erestr Pe :: D) A0 A0' k0.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_open _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ (redTy_refl _ _ _ HX)) as (A0' & R' & E0).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists A0'. split; [exact RW | exact E0].
  Qed.

  Lemma inf_ext T kn A k P k0 A0 b : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (text P k0 A0 b) k ->
    exists A0' b', redTy D T (text P k0 A0' b') kn /\ tyeq D A0 A0' k0 /\ tmeq (erestr Pe :: D) b b' A0 k0.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_ext _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ _ _ (redTy_refl _ _ _ HX)) as (A0' & b' & R' & E0 & Eb).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists A0', b'. split; [exact RW | split; assumption].
  Qed.

  Lemma inf_sharp T kn A k k0 A0 : samecls kn k -> notP kn -> isty D T kn -> tyeqk D T A kn ->
    redTy D A (tsharp k0 A0) k ->
    exists A0', redTy D T (tsharp k0 A0') kn /\ tyeq D A0 A0' k0.
  Proof.
    intros Hs Hkn HT E R. destruct (inf_whnf _ _ _ _ _ Hs Hkn HT E R I) as (W & m & RW & HW & EW & HX).
    destruct (c_inv_sharp _ _ _ _ Hp Hw (notP_kcls _ _ Hkn) EW _ _ (redTy_refl _ _ _ HX)) as (A0' & R' & E0).
    apply redTy_whnf_eq in R'; [| exact HW]. subst W. exists A0'. split; [exact RW | exact E0].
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
Proof. intros (v & T & kn & T' & kn' & H1 & H2 & H3 & H1' & H2' & H3'). exists v. split; [exists T, kn | exists T', kn']; repeat split; assumption. Qed.

Lemma neOut_conv G n vn A A' k : neOut G n vn A k -> tyeq G A A' k -> neOut G n vn A' k.
Proof.
  intros (T & kn & H1 & H2 & H3) E. exists T, kn. split; [exact H1|]. split; [exact H2|].
  eapply tyeqk_trans; [exact H3 | exact (tyeqk_of _ _ _ _ _ H2 E)].
Qed.

Section NeOut.
  Variables (D : ctx) (Hp : haspred D Pc) (Hw : wf D).

  Ltac open_out H :=
    let T := fresh "T" in let kn := fresh "kn" in let Hn := fresh "Hn" in let Hs := fresh "Hs" in let E := fresh "E" in
    destruct H as (T & kn & Hn & Hs & E).

  Lemma out_app n vn A k kA kB F B a va : notP k -> neOut D n vn A k -> redTy D A (tpi kA kB F B) k ->
    nfC D a F kA va -> neOut D (tapp kB n a) (tapp kB vn va) (inst1 B a) kB.
  Proof.
    intros Hk H R Ha. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_pi _ Hp Hw _ _ _ _ _ _ _ _ Hs Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_pi_c _ _ _ Hp Hw Hkn _ _ _ _ RT) as (Hkle & HF & HB).
    pose proof (nfC_typ _ _ _ _ _ Ha) as Ta.
    exists (inst1 B' a), kB. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_app; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_pi_c _ Hp _ _ _ _ HF HB) Tn) |].
      exact (nfC_conv _ _ _ _ _ _ Ha Hp EF).
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta).
  Qed.

  Lemma out_inst n vn A k i kB F B a : notP k -> neOut D n vn A k -> redTy D A (tfall i kB F B) k ->
    typ D a F (kG i) -> neOut D (tinst kB n a) (tinst kB vn tstar) (inst1 B a) kB.
  Proof.
    intros Hk H R Ta. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_fall _ Hp Hw _ _ _ _ _ _ _ _ Hs Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_fall_c _ _ _ Hp Hw Hkn _ _ _ _ RT) as (Hkle & HF & HB).
    exists (inst1 B' a), kB. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_inst; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_fall_c _ Hp _ _ _ _ HF HB) Tn) |].
      exact (ty_conv _ _ _ _ _ Ta EF).
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Ta).
  Qed.

  Lemma out_fst n vn A k kA kB F B : notP k -> neOut D n vn A k -> redTy D A (tsig kA kB F B) k ->
    neOut D (tfst kA kB n) (tfst kA kB vn) F kA.
  Proof.
    intros Hk H R. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_sig _ Hp Hw _ _ _ _ _ _ _ _ Hs Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_sig_c _ _ _ Hp Hw Hkn _ _ _ _ RT) as (Hkle & HF & HB).
    exists F', kA. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_fst; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle (isty_sig_c _ Hp _ _ _ _ HF HB) Tn)].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact EF.
  Qed.

  Lemma out_snd n vn A k kA kB F B : notP k -> neOut D n vn A k -> redTy D A (tsig kA kB F B) k ->
    neOut D (tsnd kA kB n) (tsnd kA kB vn) (inst1 B (tfst kA kB n)) kB.
  Proof.
    intros Hk H R. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_sig _ Hp Hw _ _ _ _ _ _ _ _ Hs Hkn HT E R) as (F' & B' & RT & EF & Hpw).
    destruct (inv_sig_c _ _ _ Hp Hw Hkn _ _ _ _ RT) as (Hkle & HF & HB).
    pose proof (tm_down _ _ _ _ _ _ RT Hkle (isty_sig_c _ Hp _ _ _ _ HF HB) Tn) as Tn'.
    assert (Tf : typ D (tfst kA kB n) F kA) by (eapply ty_conv; [exact (ty_fst _ _ _ _ _ _ Tn' HF HB) | apply tyeq_sym; exact EF]).
    exists (inst1 B' (tfst kA kB n)), kB. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_snd; [exact Hn | exact Hkn | exact RT | exact Tn'].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (body_at _ _ _ _ _ _ _ Hpw Tf).
  Qed.

  Lemma out_unbox n vn A k k0 A0 : notP k -> neOut D n vn A k -> redTy D A (topen Pc k0 A0) k ->
    neOut D (tunbox Pc n) (tunbox Pc vn) A0 k0.
  Proof.
    intros Hk H R. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_open _ Hp Hw _ _ _ _ _ _ _ Hs Hkn HT E R) as (A0' & RT & E0).
    destruct (inv_open_c _ _ _ Hp Hw Hkn _ _ _ RT) as (Hkle & HA0).
    assert (HA0e : isty (erestr Pe :: D) A0' k0).
    { pose proof (ren_isty _ _ _ _ _ HA0 (wren_restr_r Pc _ _ _ (wren_wkr D Pe Hw) (haspred_any2 _ _ (hp_here _ _)))) as H'.
      rewrite ren_id in H'. exact H'. }
    pose proof (isty_open_c _ Hp Pc _ _ Hw HA0e) as HO.
    exists A0', k0. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_unbox; [exact Hn | exact Hkn | exact Hp | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle HO Tn)].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact (c_tyeq _ _ _ _ Hp Hw E0).
  Qed.

  Lemma out_outS n vn A k k0 A0 b0 b : notP k -> neOut D n vn A k -> redTy D A (text Pe k0 A0 b0) k ->
    tmeq (erestr Pe :: D) b0 b A0 k0 -> neOut D (toutS Pe b n) (toutS Pe tstar vn) A0 k0.
  Proof.
    intros Hk H R Eb. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_ext _ Hp Hw _ _ _ _ _ _ _ _ Hs Hkn HT E R) as (A0' & b0' & RT & E0 & Eb0).
    destruct (inv_ext_c _ _ _ Hp Hw Hkn _ _ _ _ RT) as (Hkle & HA0 & Tb0).
    assert (Eb' : tmeq (erestr Pe :: D) b0' b A0' k0).
    { eapply eq_conv; [| exact (e_tyeq _ _ _ _ E0)].
      eapply Typing.eq_trans; [apply Typing.eq_sym; exact Eb0 | exact Eb]. }
    pose proof (proj2 (e_tmeq_typ _ _ _ _ _ (hp_here _ _) Eb')) as Tb.
    pose proof (isty_ext_c _ Hp Pe _ _ _ HA0 Tb) as HX. cbn [kpred] in HX.
    exists A0', k0. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_outS; [exact Hn | exact Hkn | exact RT | | exact Tb | exact Eb'].
      eapply ty_conv; [exact (tm_down _ _ _ _ _ _ RT Hkle (isty_ext_c _ Hp Pe _ _ _ HA0 Tb0) Tn)|].
      apply tyeq_sym. apply (tyeq_ext_cong_c _ Hp Hw); [apply tyeq_refl; exact HA0 | apply Typing.eq_sym; exact Eb'].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact E0.
  Qed.

  Lemma out_sel n vn A k k0 A0 : notP k -> neOut D n vn A k -> redTy D A (tsharp k0 A0) k ->
    neOut D (tsel n) (tsel vn) A0 k0.
  Proof.
    intros Hk H R. open_out H. pose proof (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) as Hkn.
    pose proof (nfneC_typ _ _ _ _ _ Hn Hp) as Tn. pose proof (c_typ_isty _ _ _ _ Hp Tn) as HT.
    destruct (inf_sharp _ Hp Hw _ _ _ _ _ _ Hs Hkn HT E R) as (A0' & RT & E0).
    destruct (inv_sharp_c _ _ _ Hp Hw Hkn _ _ RT) as (Hkle & HA0).
    assert (HS : isty D (tsharp k0 A0') k0)
      by (apply c_isty; [exact Hp | exact Hw | apply decode, ty_sharpform, c_code; exact HA0]).
    exists A0', k0. split; [|split; [apply samecls_refl|]].
    - eapply nfneC_sel; [exact Hn | exact Hkn | exact RT | exact (tm_down _ _ _ _ _ _ RT Hkle HS Tn)].
    - apply (tyeqk_of _ _ _ _ _ (samecls_refl _)). apply tyeq_sym. exact E0.
  Qed.
End NeOut.

(** ** Eliminations are typable at every weakening *)

Section ElimOkC.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G Pc) (Hw : wf G) (Hk : notP k).

  Lemma elimOk_pi_c kA kB F Gc D r a : redTy G A (tpi kA kB F Gc) k -> wren D r G -> typ D a (ren r F) kA ->
    elimOk A k (tapp kB) Gc kB D r a.
  Proof.
    intros R w Ha. destruct (inv_pi_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_pi_c _ HpD _ _ _ _ HFD HBD) as HS. unfold elimOk, codT. split.
    - intros f Hf. exact (ty_app _ _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hf) Ha HBD).
    - intros f g Hfg. exact (cong_app _ _ _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hfg) (eq_refl' _ _ _ _ Ha) HBD).
  Qed.

  Lemma elimOk_fall_c i kB F Gc D r a : redTy G A (tfall i kB F Gc) k -> wren D r G -> typ D a (ren r F) (kG i) ->
    elimOk A k (tinst kB) Gc kB D r a.
  Proof.
    intros R w Ha. destruct (inv_fall_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_fall_c _ HpD _ _ _ _ HFD HBD) as HS. unfold elimOk, codT. split.
    - intros f Hf. exact (ty_inst _ _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hf) Ha HBD).
    - intros f g Hfg. exact (cong_inst _ _ _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hfg) (eq_refl' _ _ _ _ Ha) HBD).
  Qed.

  Lemma projOkC_sig_c kA kB F Gc PF D r (w : wren D r G) : redTy G A (tsig kA kB F Gc) k ->
    projOkC G A k PF Gc kB kA F D r w.
  Proof.
    intros R. destruct (inv_sig_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HF & HB).
    pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_sig_c _ HpD _ _ _ _ HFD HBD) as HS. unfold projOkC, codT. split; [|split; [|split]].
    - intros p Hp0. exact (ty_fst _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq. exact (cong_fst _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
    - intros p Hp0 _. exact (ty_snd _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq _. exact (cong_snd _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
  Qed.
End ElimOkC.

(** ** Normal forms of elements of a family, at every weakening *)

Section FamNf.
  Variables (G : ctx) (F : tm) (kA : kind) (PF : forall D r, wren D r G -> Pack).
  Hypothesis XF : forall D r w, LRC D (ren r F) kA (PF D r w).
  Hypothesis EF : forall D r w t, pTm (PF D r w) t -> exists v, nfC D t (ren r F) kA v.
  Hypothesis EF2 : forall D r w t u, pTmEq (PF D r w) t u -> exists v, nfC D t (ren r F) kA v /\ nfC D u (ren r F) kA v.

  Lemma fam_wk D r (w : wren D r G) E s (ws : wren E s D) :
    PackWk2 s (PF D r w) (PF E _ (wcompc ws w)).
  Proof.
    destruct (LRC_wk _ _ _ _ (XF D r w) E s ws) as (P' & X' & W). rewrite ren_comp_eq2 in X'.
    pose proof (LRC_irrel _ _ _ _ X' _ (XF E _ (wcompc ws w))) as (E1 & E2 & E3). destruct W as (W1 & W2 & W3).
    split; [|split]; intros; [apply E1, W1 | apply E2, W2 | apply E3, W3]; assumption.
  Qed.

  Lemma fam_nfK D r (w : wren D r G) a : pTm (PF D r w) a -> nfK D a (ren r F) kA.
  Proof.
    intros h E s ws. pose proof (proj1 (proj2 (fam_wk D r w E s ws)) _ h) as h'.
    destruct (EF _ _ _ _ h') as [v Hv]. exists v. rewrite ren_comp_eq2. exact Hv.
  Qed.

  Lemma fam_nfK2 D r (w : wren D r G) a b : pTmEq (PF D r w) a b -> nfK2 D a b (ren r F) kA.
  Proof.
    intros h E s ws. pose proof (proj2 (proj2 (fam_wk D r w E s ws)) _ _ h) as h'.
    destruct (EF2 _ _ _ _ _ h') as [v Hv]. exists v. rewrite ren_comp_eq2. exact Hv.
  Qed.
End FamNf.

(** ** Neutral eliminations, at every weakening *)

Section NeK.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G Pc) (Hk : notP k).

  Ltac at_world w :=
    let E := fresh "E" in let s := fresh "s" in let ws := fresh "ws" in
    intros E s ws;
    let w2 := fresh "w2" in pose (w2 := wcompc ws w);
    let HpE := fresh "HpE" in let HwE := fresh "HwE" in
    pose proof (wren_haspred _ _ _ _ w2 Hp) as HpE; pose proof (wren_wf _ _ _ w2) as HwE.

  Lemma neK_app kA kB F Gc D r (w : wren D r G) n a : redTy G A (tpi kA kB F Gc) k -> neNfC G n A k ->
    nfK D a (ren r F) kA -> neNfC D (tapp kB (ren r n) a) (codT Gc r a) kB.
  Proof.
    intros R Hn Ha. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    destruct (Ha E s ws) as [va Hva]. rewrite ren_comp_eq2 in Hva. pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2, ren_comp_eq2.
    exact (neOut_0 _ _ _ _ _ (out_app _ HpE HwE _ _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)).
  Qed.

  Lemma neK2_app kA kB F Gc D r (w : wren D r G) n m a b : redTy G A (tpi kA kB F Gc) k -> neNfC2 G n m A k ->
    nfK2 D a b (ren r F) kA -> tyeq D (codT Gc r b) (codT Gc r a) kB ->
    neNfC2 D (tapp kB (ren r n) a) (tapp kB (ren r m) b) (codT Gc r a) kB.
  Proof.
    intros R Hn Hab Eab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    destruct (Hab E s ws) as (va & Hva & Hvb). rewrite ren_comp_eq2 in Hva, Hvb.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tyeq _ _ _ _ _ _ Eab ws) as EabE. unfold codT in EabE. rewrite !ren_inst1, !ren_up_comp_eq2 in EabE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2, !ren_comp_eq2.
    eapply neOut_20; [exact (out_app _ HpE HwE _ _ _ _ _ _ _ _ _ _ Hk Ho RE Hva)|].
    exact (neOut_conv _ _ _ _ _ _ (out_app _ HpE HwE _ _ _ _ _ _ _ _ _ _ Hk Ho' RE Hvb) EabE).
  Qed.

  Lemma neK_inst i kB F Gc D r (w : wren D r G) n a : redTy G A (tfall i kB F Gc) k -> neNfC G n A k ->
    typ D a (ren r F) (kG i) -> neNfC D (tinst kB (ren r n) a) (codT Gc r a) kB.
  Proof.
    intros R Hn Ta. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (ren_typ _ _ _ _ _ _ Ta ws) as TaE. rewrite ren_comp_eq2 in TaE.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2, ren_comp_eq2.
    exact (neOut_0 _ _ _ _ _ (out_inst _ HpE HwE _ _ _ _ _ _ _ _ _ Hk Ho RE TaE)).
  Qed.

  Lemma neK2_inst i kB F Gc D r (w : wren D r G) n m a b : redTy G A (tfall i kB F Gc) k -> neNfC2 G n m A k ->
    typ D a (ren r F) (kG i) -> typ D b (ren r F) (kG i) -> tyeq D (codT Gc r b) (codT Gc r a) kB ->
    neNfC2 D (tinst kB (ren r n) a) (tinst kB (ren r m) b) (codT Gc r a) kB.
  Proof.
    intros R Hn Ta Tb Eab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (ren_typ _ _ _ _ _ _ Ta ws) as TaE. pose proof (ren_typ _ _ _ _ _ _ Tb ws) as TbE.
    rewrite ren_comp_eq2 in TaE, TbE.
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tyeq _ _ _ _ _ _ Eab ws) as EabE. unfold codT in EabE. rewrite !ren_inst1, !ren_up_comp_eq2 in EabE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2, !ren_comp_eq2.
    eapply neOut_20; [exact (out_inst _ HpE HwE _ _ _ _ _ _ _ _ _ Hk Ho RE TaE)|].
    exact (neOut_conv _ _ _ _ _ _ (out_inst _ HpE HwE _ _ _ _ _ _ _ _ _ Hk Ho' RE TbE) EabE).
  Qed.

  Lemma neK_fst kA kB F Gc D r (w : wren D r G) n : redTy G A (tsig kA kB F Gc) k -> neNfC G n A k ->
    neNfC D (tfst kA kB (ren r n)) (ren r F) kA.
  Proof.
    intros R Hn. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. rewrite !ren_comp_eq2.
    exact (neOut_0 _ _ _ _ _ (out_fst _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_fst kA kB F Gc D r (w : wren D r G) n m : redTy G A (tsig kA kB F Gc) k -> neNfC2 G n m A k ->
    neNfC2 D (tfst kA kB (ren r n)) (tfst kA kB (ren r m)) (ren r F) kA.
  Proof.
    intros R Hn. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. rewrite !ren_comp_eq2.
    exact (neOut_20 _ _ _ _ _ _ (out_fst _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho RE) (out_fst _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho' RE)).
  Qed.

  Lemma neK_snd kA kB F Gc D r (w : wren D r G) n : redTy G A (tsig kA kB F Gc) k -> neNfC G n A k ->
    neNfC D (tsnd kA kB (ren r n)) (codT Gc r (tfst kA kB (ren r n))) kB.
  Proof.
    intros R Hn. at_world w. destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2. cbn [ren]. rewrite !ren_comp_eq2.
    exact (neOut_0 _ _ _ _ _ (out_snd _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_snd kA kB F Gc D r (w : wren D r G) n m : redTy G A (tsig kA kB F Gc) k -> neNfC2 G n m A k ->
    tyeq D (codT Gc r (tfst kA kB (ren r m))) (codT Gc r (tfst kA kB (ren r n))) kB ->
    neNfC2 D (tsnd kA kB (ren r n)) (tsnd kA kB (ren r m)) (codT Gc r (tfst kA kB (ren r n))) kB.
  Proof.
    intros R Hn Eab. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tyeq _ _ _ _ _ _ Eab ws) as EabE. unfold codT in EabE. rewrite !ren_inst1, !ren_up_comp_eq2 in EabE.
    cbn [ren] in EabE. rewrite !ren_comp_eq2 in EabE.
    unfold codT. cbn [ren]. rewrite ren_inst1, ren_up_comp_eq2. cbn [ren]. rewrite !ren_comp_eq2.
    eapply neOut_20; [exact (out_snd _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho RE)|].
    exact (neOut_conv _ _ _ _ _ _ (out_snd _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho' RE) EabE).
  Qed.

  Lemma neK_unbox k0 A0 n : redTy G A (topen Pc k0 A0) k -> neNfC G n A k -> neNfC G (tunbox Pc n) A0 k0.
  Proof.
    intros R Hn. pose proof (isty_wf _ _ _ (redTy_isty_l2 _ _ _ _ R)) as Hw.
    at_world (wren_id _ Hw). destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. exact (neOut_0 _ _ _ _ _ (out_unbox _ HpE HwE _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_unbox k0 A0 n m : redTy G A (topen Pc k0 A0) k -> neNfC2 G n m A k ->
    neNfC2 G (tunbox Pc n) (tunbox Pc m) A0 k0.
  Proof.
    intros R Hn. pose proof (isty_wf _ _ _ (redTy_isty_l2 _ _ _ _ R)) as Hw.
    at_world (wren_id _ Hw). destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. exact (neOut_20 _ _ _ _ _ _ (out_unbox _ HpE HwE _ _ _ _ _ _ Hk Ho RE) (out_unbox _ HpE HwE _ _ _ _ _ _ Hk Ho' RE)).
  Qed.

  Lemma neK2_outS k0 A0 b D r (w : wren D r G) n m b1 b2 : redTy G A (text Pe k0 A0 b) k -> neNfC2 G n m A k ->
    tmeq (erestr Pe :: D) (ren r b) b1 (ren r A0) k0 -> tmeq (erestr Pe :: D) (ren r b) b2 (ren r A0) k0 ->
    neNfC2 D (toutS Pe b1 (ren r n)) (toutS Pe b2 (ren r m)) (ren r A0) k0.
  Proof.
    intros R Hn E1 E2. at_world w. destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    pose proof (ren_tmeq _ _ _ _ _ _ _ E1 (wren_restr Pe _ _ _ ws)) as E1E.
    pose proof (ren_tmeq _ _ _ _ _ _ _ E2 (wren_restr Pe _ _ _ ws)) as E2E. rewrite !ren_comp_eq2 in E1E, E2E.
    cbn [ren]. rewrite !ren_comp_eq2.
    exact (neOut_20 _ _ _ _ _ _ (out_outS _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho RE E1E) (out_outS _ HpE HwE _ _ _ _ _ _ _ _ Hk Ho' RE E2E)).
  Qed.

  Lemma neK_sel k0 A0 n : redTy G A (tsharp k0 A0) k -> neNfC G n A k -> neNfC G (tsel n) A0 k0.
  Proof.
    intros R Hn. pose proof (isty_wf _ _ _ (redTy_isty_l2 _ _ _ _ R)) as Hw.
    at_world (wren_id _ Hw). destruct (neNfC0_out _ _ _ _ (Hn E _ w2)) as [vn Ho].
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. exact (neOut_0 _ _ _ _ _ (out_sel _ HpE HwE _ _ _ _ _ _ Hk Ho RE)).
  Qed.

  Lemma neK2_sel k0 A0 n m : redTy G A (tsharp k0 A0) k -> neNfC2 G n m A k ->
    neNfC2 G (tsel n) (tsel m) A0 k0.
  Proof.
    intros R Hn. pose proof (isty_wf _ _ _ (redTy_isty_l2 _ _ _ _ R)) as Hw.
    at_world (wren_id _ Hw). destruct (neNfC20_out _ _ _ _ _ (Hn E _ w2)) as (vn & Ho & Ho').
    pose proof (redTy_ren _ _ _ _ _ _ R w2) as RE. cbn [ren] in RE.
    cbn [ren]. exact (neOut_20 _ _ _ _ _ _ (out_sel _ HpE HwE _ _ _ _ _ _ Hk Ho RE) (out_sel _ HpE HwE _ _ _ _ _ _ Hk Ho' RE)).
  Qed.
End NeK.

(** The bound variable of a binder. *)
Lemma var0_typC G F kA : wf G -> isty G F kA -> typ (evar F kA :: G) (tvar 0) (ren S F) kA.
Proof. intros Hw HF. exact (ty_var _ _ _ _ (wf_var _ _ _ Hw HF) (look_here F kA G)). Qed.

Lemma var_neK G x T k : wf G -> lookup G x T k -> neNfC G (tvar x) T k.
Proof.
  intros Hw Hl D r w. pose proof (proj1 (proj2 w) _ _ _ Hl) as HlD.
  exists (tvar (r x)), (ren r T), k. split; [exact (nfneC_var _ _ _ _ (wren_wf _ _ _ w) HlD)|].
  split; [apply samecls_refl|]. exists (lvl k). cbn [ren].
  apply tyeq_refl. pose proof (lookup_isty _ _ _ _ (wren_wf _ _ _ w) HlD) as Hi.
  destruct k; cbn; exact Hi.
Qed.

(** ** Typing of eliminations of modal types *)

Section ModTyp.
  Variables (G : ctx) (Hp : haspred G Pc) (Hw : wf G).

  Lemma restr_c_isty B kB : isty (erestr Pc :: G) B kB -> isty G B kB.
  Proof.
    intros H. pose proof (ren_isty _ _ _ _ _ H (wren_restr_r Pc _ _ _ (wren_id _ Hw) Hp)) as H'.
    rewrite ren_id in H'. exact H'.
  Qed.

  Lemma typ_unbox_c t A k k0 A0 : notP k -> typ G t A k -> redTy G A (topen Pc k0 A0) k -> typ G (tunbox Pc t) A0 k0.
  Proof.
    intros Hk Ht R. destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0).
    pose proof (restr_c_isty _ _ HA0) as HA0'.
    pose proof (isty_open_c _ Hp Pc _ _ Hw (e_isty _ _ _ HA0')) as HO.
    exact (ty_unbox _ _ _ _ _ (tm_down _ _ _ _ _ _ R Hkle HO Ht) Hp HA0').
  Qed.

  Lemma tmeq_unbox_c t u A k k0 A0 : notP k -> tmeq G t u A k -> redTy G A (topen Pc k0 A0) k ->
    tmeq G (tunbox Pc t) (tunbox Pc u) A0 k0.
  Proof.
    intros Hk Ht R. destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & HA0).
    pose proof (restr_c_isty _ _ HA0) as HA0'.
    pose proof (isty_open_c _ Hp Pc _ _ Hw (e_isty _ _ _ HA0')) as HO.
    exact (cong_unbox _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ R Hkle HO Ht) Hp HA0').
  Qed.

  Lemma tmeq_outS_c t u A k k0 A0 b b1 b2 : notP k -> tmeq G t u A k -> redTy G A (text Pe k0 A0 b) k ->
    tmeq (erestr Pe :: G) b b1 A0 k0 -> tmeq (erestr Pe :: G) b b2 A0 k0 ->
    tmeq G (toutS Pe b1 t) (toutS Pe b2 u) A0 k0.
  Proof.
    intros Hk Ht R E1 E2. destruct (inv_ext_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HA0 & Tb).
    pose proof (isty_ext_c _ Hp Pe _ _ _ HA0 Tb) as HX.
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle HX Ht) as Ht'.
    assert (EX : tyeq G (text Pe k0 A0 b) (text Pe k0 A0 b1) (kpred Pe (lvl k0)))
      by (apply (tyeq_ext_cong_c _ Hp Hw); [apply tyeq_refl; exact HA0 | exact E1]).
    apply cong_outS; [exact (eq_conv _ _ _ _ _ _ Ht' EX) | | exact HA0].
    eapply Typing.eq_trans; [apply Typing.eq_sym; exact E1 | exact E2].
  Qed.

  Lemma typ_outS_c t A k k0 A0 b b1 : notP k -> typ G t A k -> redTy G A (text Pe k0 A0 b) k ->
    tmeq (erestr Pe :: G) b b1 A0 k0 -> typ G (toutS Pe b1 t) A0 k0.
  Proof.
    intros Hk Ht R E1. destruct (inv_ext_c _ _ _ Hp Hw Hk _ _ _ _ R) as (Hkle & HA0 & Tb).
    pose proof (isty_ext_c _ Hp Pe _ _ _ HA0 Tb) as HX.
    pose proof (tm_down _ _ _ _ _ _ R Hkle HX Ht) as Ht'.
    assert (EX : tyeq G (text Pe k0 A0 b) (text Pe k0 A0 b1) (kpred Pe (lvl k0)))
      by (apply (tyeq_ext_cong_c _ Hp Hw); [apply tyeq_refl; exact HA0 | exact E1]).
    apply ty_outS; [exact (ty_conv _ _ _ _ _ Ht' EX) | exact (proj2 (e_tmeq_typ _ _ _ _ _ (hp_here _ _) E1)) | exact HA0].
  Qed.

  (** Codomains at equal arguments. *)
  Lemma codT_eq D r (w : wren D r G) kA kB F Gc a b : isty G F kA -> isty (evar F kA :: G) Gc kB ->
    tmeq D a b (ren r F) kA -> tyeq D (codT Gc r b) (codT Gc r a) kB.
  Proof.
    intros HF HB E. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    unfold codT. apply (inst_tyeq_c _ HpD (ren r F) kA); [apply tyeq_refl; exact HBD | apply e_tmeq; apply Typing.eq_sym; exact E].
  Qed.

  Lemma typ_sel_c t A k k0 A0 : notP k -> typ G t A k -> redTy G A (tsharp k0 A0) k -> typ G (tsel t) A0 k0.
  Proof.
    intros Hk Ht R. destruct (inv_sharp_c _ _ _ Hp Hw Hk _ _ R) as (Hkle & HA0).
    assert (HS : isty G (tsharp k0 A0) k0)
      by (apply c_isty; [exact Hp | exact Hw | apply decode, ty_sharpform, c_code; exact HA0]).
    apply ty_sel; [exact (isty_flat_c _ Hp _ _ HA0) | exact (typ_flat_c _ Hp _ _ _ (tm_down _ _ _ _ _ _ R Hkle HS Ht))].
  Qed.

  Lemma tmeq_sel_c t u A k k0 A0 : notP k -> tmeq G t u A k -> redTy G A (tsharp k0 A0) k ->
    tmeq G (tsel t) (tsel u) A0 k0.
  Proof.
    intros Hk Ht R. destruct (inv_sharp_c _ _ _ Hp Hw Hk _ _ R) as (Hkle & HA0).
    assert (HS : isty G (tsharp k0 A0) k0)
      by (apply c_isty; [exact Hp | exact Hw | apply decode, ty_sharpform, c_code; exact HA0]).
    apply cong_sel; [exact (isty_flat_c _ Hp _ _ HA0) | exact (tmeq_flat_c _ Hp _ _ _ _ (tmeq_down _ _ _ _ _ _ _ R Hkle HS Ht))].
  Qed.
End ModTyp.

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
  - intros; apply (PE_tm12 _ _ _ E); auto.
  - intros; apply (PE_tmeq12 _ _ _ _ E); auto.
  - intros t Ht; apply E1, (PE_tm22 _ _ _ E), Ht.
  - intros t u Ht; apply E2, (PE_tmeq22 _ _ _ _ E), Ht.
Qed.

Lemma nfK_id G t A k : wf G -> nfK G t A k -> exists v, nfC G t A k v.
Proof. intros Hw H. destruct (H G _ (wren_id _ Hw)) as [v Hv]. rewrite !ren_id in Hv. exists v. exact Hv. Qed.

Lemma nfK2_id G t u A k : wf G -> nfK2 G t u A k -> exists v, nfC G t A k v /\ nfC G u A k v.
Proof. intros Hw H. destruct (H G _ (wren_id _ Hw)) as [v Hv]. rewrite !ren_id in Hv. exists v. exact Hv. Qed.

Lemma neNfC_id G n A k : wf G -> neNfC G n A k -> neNfC0 G n A k.
Proof. intros Hw H. pose proof (H G _ (wren_id _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

Lemma neNfC2_id G n m A k : wf G -> neNfC2 G n m A k -> neNfC20 G n m A k.
Proof. intros Hw H. pose proof (H G _ (wren_id _ Hw)) as H'. rewrite !ren_id in H'. exact H'. Qed.

(** ** Neutral functions *)

Section FunReflC.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind) (irr : Prop).
  Hypothesis Helim : forall f a, neutral phc f -> neutral phc (elim f a).
  Hypothesis IG : forall D r w a h, EscC D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis N1 : forall n D r (w : wren D r G) a (h : pTm (PF D r w) a), neNfC G n A k ->
    neNfC D (elim (ren r n) a) (codT Cod r a) kC.
  Hypothesis N2 : forall n m D r (w : wren D r G) a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
    (irr \/ pTmEq (PF D r w) a b) -> neNfC2 G n m A k ->
    neNfC2 D (elim (ren r n) a) (elim (ren r m) b) (codT Cod r a) kC.
  Hypothesis N3 : forall n m D r (w : wren D r G) a (h : pTm (PF D r w) a), neNfC2 G n m A k ->
    neNfC2 D (elim (ren r n) a) (elim (ren r m) a) (codT Cod r a) kC.

  Lemma funTmC_ne n : typ G n A k -> neutral phc n -> neNfC G n A k -> funTmC G A k PF PG elim Cod kC irr n.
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
    neNfC2 G n m A k -> funTmEqC G A k PF PG elim Cod kC irr n m.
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

Lemma codT_eq_e G (Hp : haspred G Pc) D r (w : wren D r G) kA kB F Gc a b : isty G F kA -> isty (evar F kA :: G) Gc kB ->
  tmeq (erestr Pe :: D) b a (ren r F) kA -> tyeq D (codT Gc r b) (codT Gc r a) kB.
Proof.
  intros HF HB E. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
  pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
  unfold codT. apply (inst_tyeq_c _ HpD (ren r F) kA); [apply tyeq_refl; exact HBD | exact E].
Qed.

(** A neutral code has its neutral normal form. *)
Lemma nf_code_ne D n vn A k k' : notP k -> redTy D A (tsort k') k -> typ D n A k -> neutral phc n ->
  neOut D n vn A k -> nfC D n A k vn.
Proof.
  intros Hk R Hn Nn (T & kn & Hv & Hs & E).
  eapply nfC_code; [exact Hk | exact R | exact (redTmC_refl _ _ _ _ Hn) |].
  eapply nfcC_ne; [exact Nn | exact Hv | exact (samecls_notP _ _ (samecls_sym _ _ Hs) Hk) | apply kle_refl_r |].
  eapply tyeqk_trans; [exact E | exact (tyeqk_of _ _ _ _ _ Hs (proj2 (proj2 (proj2 R))))].
Qed.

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

  Lemma escC_U G A k k' : wf G -> haspred G Pc -> notP k -> redTy G A (tsort k') k -> EscC G A k (uPackC G A k k').
  Proof.
    intros Hw Hp Hk R. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. intros D r w. destruct (neNfC0_out _ _ _ _ (Hnf D r w)) as [vn Ho].
      exists vn. apply (nf_code_ne _ _ _ _ _ k' Hk); [exact (redTy_ren _ _ _ _ _ _ R w) | exact (ren_typ _ _ _ _ _ _ Hn w)
                                                      | apply ren_neutral; exact Nn | exact Ho].
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      intros D r w. destruct (neNfC20_out _ _ _ _ _ (Hnf D r w)) as (vn & Ho & Ho').
      exists vn. split; (apply (nf_code_ne _ _ _ _ _ k' Hk); [exact (redTy_ren _ _ _ _ _ _ R w) | eapply ren_typ; eassumption
                                                             | apply ren_neutral; assumption | assumption]).
    - intros t (Ht & HK). exact (nfK_id _ _ _ _ Hw HK).
    - intros t u (_ & _ & _ & HK). exact (nfK2_id _ _ _ _ _ Hw HK).
  Qed.

  Lemma escC_ne G A k N : wf G -> haspred G Pc -> notP k -> redTy G A N k -> neutral phe N -> EscC G A k (nePackC G A k N).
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

  Lemma escC_unit G A k : wf G -> haspred G Pc -> notP k -> redTy G A tunitT k -> EscC G A k (unitPackC G A k).
  Proof.
    intros Hw Hp Hk R. cbn. split; [|split; [|split]].
    - intros; assumption.
    - intros; repeat split; assumption.
    - intros t Ht. exists tstarT. apply nfC_unit; assumption.
    - intros t u (Ht & Hu & _). exists tstarT. split; apply nfC_unit; assumption.
  Qed.

  Lemma escC_pi G A k kA kB F Gc PF PG : wf G -> haspred G Pc -> notP k -> redTy G A (tpi kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), EscC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    EscC G A k (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
                       (funTmC G A k PF PG (tapp kB) Gc kB False) (funTmEqC G A k PF PG (tapp kB) Gc kB False)).
  Proof.
    intros Hw Hp Hk R HF HGc XF IF XG IG.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typC _ _ _ Hw HF) (neC_var 0) (var_neK _ _ _ _ Hw1 (look_here F kA G))).
    pose (EF := fun D r w t (h : pTm (PF D r w) t) => proj1 (proj2 (proj2 (IF D r w))) t h).
    pose (EF2 := fun D r w t u (h : pTmEq (PF D r w) t u) => proj2 (proj2 (proj2 (IF D r w))) t u h).
    assert (N1 : forall n D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC G n A k ->
               neNfC D (tapp kB (ren r0 n) a) (codT Gc r0 a) kB)
      by (intros n D r0 w a h Hn; exact (neK_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hn (fam_nfK _ _ _ _ XF EF _ _ w _ h))).
    assert (N2 : forall n m D r0 (w : wren D r0 G) a b (h : pTm (PF D r0 w) a), pTm (PF D r0 w) b ->
               (False \/ pTmEq (PF D r0 w) a b) -> neNfC2 G n m A k ->
               neNfC2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) b) (codT Gc r0 a) kB).
    { intros n m D r0 w a b h hb [[] | Hab] Hn.
      exact (neK2_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn (fam_nfK2 _ _ _ _ XF EF2 _ _ w _ _ Hab)
               (codT_eq _ Hp _ _ w _ _ _ _ _ _ HF HGc (LRC_pTmEq _ _ _ _ _ _ (XF _ _ w) Hab))). }
    assert (N3 : forall n m D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC2 G n m A k ->
               neNfC2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) a) (codT Gc r0 a) kB).
    { intros n m D r0 w a h Hn.
      exact (neK2_app _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn (nfK_refl _ _ _ _ (fam_nfK _ _ _ _ XF EF _ _ w _ h))
               (tyeq_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ (XG _ _ w _ h)))))). }
    assert (Eok : elimOk A k (tapp kB) Gc kB (evar F kA :: G) S (tvar 0))
      by (exact (elimOk_pi_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF))).
    cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. apply funTmC_ne; first [assumption | intros; apply neC_app; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. apply funTmEqC_ne; first [assumption | intros; apply neC_app; assumption].
    - intros f (Hf & Happ & _). pose proof (Happ _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (IG _ _ w1 _ h0))) _ Ha) as [vb Hvb]. rewrite inst1_upS_var0 in Hvb.
      exists (tlam kB tstar vb). eapply nfC_pi; [exact Hk | exact Hf | exact R | exact Hvb].
    - intros f g (Hf & Hg & _ & Hr). pose proof (Hr _ _ w1 _ h0 Eok) as Ha.
      destruct (proj2 (proj2 (proj2 (IG _ _ w1 _ h0))) _ _ Ha) as (vb & Hvb & Hvb').
      rewrite inst1_upS_var0 in Hvb, Hvb'.
      exists (tlam kB tstar vb). split; (eapply nfC_pi; [exact Hk | first [exact (proj1 Hf) | exact (proj1 Hg)] | exact R | eassumption]).
  Qed.

  Lemma escC_fall G A k i kB F Gc PF PG : wf G -> haspred G Pc -> notP k -> redTy G A (tfall i kB F Gc) k ->
    isty G F (kG i) -> isty (evar F (kG i) :: G) Gc kB ->
    (forall D r (w : wren D r G), LRC D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r F) (kG i) (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), EscC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    EscC G A k (mkPack (fun B => binderEqC G A k (PF) PG B (tfall i kB))
                       (funTmC G A k (PF) PG (tinst kB) Gc kB True)
                       (funTmEqC G A k (PF) PG (tinst kB) Gc kB True)).
  Proof.
    intros Hw Hp Hk R HF HGc XF IF XG IG.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typC _ _ _ Hw HF) (neC_var 0) (var_neK _ _ _ _ Hw1 (look_here F (kG i) G))).
    assert (N1 : forall n D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC G n A k ->
               neNfC D (tinst kB (ren r0 n) a) (codT Gc r0 a) kB)
      by (intros n D r0 w a h Hn; exact (neK_inst _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hn (LRC_pTm _ _ _ _ _ (XF _ _ w) h))).
    assert (N2 : forall n m D r0 (w : wren D r0 G) a b (h : pTm (PF D r0 w) a), pTm (PF D r0 w) b ->
               (True \/ pTmEq (PF D r0 w) a b) -> neNfC2 G n m A k ->
               neNfC2 D (tinst kB (ren r0 n) a) (tinst kB (ren r0 m) b) (codT Gc r0 a) kB).
    { intros n m D r0 w a b h0' hb0 _ Hn.
      pose proof (LRC_pTm _ _ _ _ _ (XF _ _ w) h0') as h. pose proof (LRC_pTm _ _ _ _ _ (XF _ _ w) hb0) as hb.
      pose proof (ren_isty _ _ _ _ _ HF w) as HFD.
      exact (neK2_inst _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn h hb
               (codT_eq_e _ Hp _ _ w _ _ _ _ _ _ HF HGc
                  (ghost_irr _ _ _ _ _ (hp_here _ _) (e_isty _ _ _ HFD) (e_typ _ _ _ _ hb) (e_typ _ _ _ _ h)))). }
    assert (N3 : forall n m D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), neNfC2 G n m A k ->
               neNfC2 D (tinst kB (ren r0 n) a) (tinst kB (ren r0 m) a) (codT Gc r0 a) kB).
    { intros n m D r0 w a h' Hn. pose proof (LRC_pTm _ _ _ _ _ (XF _ _ w) h') as h.
      exact (neK2_inst _ _ _ Hp Hk _ _ _ _ _ _ w _ _ _ _ R Hn h h
               (tyeq_refl _ _ _ (proj2 (proj2 (LRC_wf _ _ _ _ (XG _ _ w _ h')))))). }
    assert (Eok : elimOk A k (tinst kB) Gc kB (evar F (kG i) :: G) S (tvar 0))
      by (exact (elimOk_fall_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ R w1 (var0_typC _ _ _ Hw HF))).
    cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. apply funTmC_ne; first [assumption | intros; apply neC_inst; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. apply funTmEqC_ne; first [assumption | intros; apply neC_inst; assumption].
    - intros f (Hf & Happ & _). pose proof (Happ _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (IG _ _ w1 _ h0))) _ Ha) as [vb Hvb]. rewrite inst1_upS_var0 in Hvb.
      exists (tLam kB tstar vb). eapply nfC_fall; [exact Hk | exact Hf | exact R | exact Hvb].
    - intros f g (Hf & Hg & _ & Hr). pose proof (Hr _ _ w1 _ h0 Eok) as Ha.
      destruct (proj2 (proj2 (proj2 (IG _ _ w1 _ h0))) _ _ Ha) as (vb & Hvb & Hvb').
      rewrite inst1_upS_var0 in Hvb, Hvb'.
      exists (tLam kB tstar vb). split; (eapply nfC_fall; [exact Hk | first [exact (proj1 Hf) | exact (proj1 Hg)] | exact R | eassumption]).
  Qed.
End EscCases.

Section EscCases2.

  Lemma escC_sig G A k kA kB F Gc PF PG : wf G -> haspred G Pc -> notP k -> redTy G A (tsig kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), EscC D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), EscC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    EscC G A k (mkPack (fun B => binderEqC G A k PF PG B (tsig kA kB))
                       (sigTmC G A k PF PG Gc kB kA F) (sigTmEqC G A k PF PG Gc kB kA F)).
  Proof.
    intros Hw Hp Hk R HF HGc XF IF XG IG. pose proof (wren_id _ Hw) as wid.
    cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. intros D r w Ho. pose proof (ren_typ _ _ _ _ _ _ Hn w) as Hn'.
      pose (hf := proj1 (IF D r w) _ (proj1 Ho _ Hn') (neC_fst _ _ _ (ren_neutral _ _ _ Nn))
                    (neK_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hnf)).
      exists hf. apply (proj1 (IG D r w _ hf)); [exact (proj1 (proj2 (proj2 Ho)) _ Hn' hf) | apply neC_snd, ren_neutral, Nn |].
      exact (neK_snd _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hnf).
    - intros n m Hn Hm Nn Nm Hnm Hnf.
      assert (Hs1 : forall x, typ G x A k -> neutral phc x -> neNfC G x A k -> sigTmC G A k PF PG Gc kB kA F x).
      { intros x Hx Nx Hxf. split; [exact Hx|]. intros D r w Ho. pose proof (ren_typ _ _ _ _ _ _ Hx w) as Hx'.
        pose (hf := proj1 (IF D r w) _ (proj1 Ho _ Hx') (neC_fst _ _ _ (ren_neutral _ _ _ Nx))
                      (neK_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hxf)).
        exists hf. apply (proj1 (IG D r w _ hf)); [exact (proj1 (proj2 (proj2 Ho)) _ Hx' hf) | apply neC_snd, ren_neutral, Nx |].
        exact (neK_snd _ _ _ Hp Hk _ _ _ _ _ _ w _ R Hxf). }
      split; [exact (Hs1 _ Hn Nn (neNfC2_l _ _ _ _ _ Hnf))|].
      split; [exact (Hs1 _ Hm Nm (neNfC2_r _ _ _ _ _ Hnf))|]. split; [exact Hnm|].
      intros D r w Ho. pose proof (ren_typ _ _ _ _ _ _ Hn w) as Hn'. pose proof (ren_typ _ _ _ _ _ _ Hm w) as Hm'.
      pose proof (ren_tmeq _ _ _ _ _ _ _ Hnm w) as Hnm'.
      pose proof (proj1 (proj2 Ho) _ _ Hnm') as Ef.
      split.
      + apply (proj1 (proj2 (IF D r w))); [exact (proj1 Ho _ Hn') | exact (proj1 Ho _ Hm') | apply neC_fst, ren_neutral; assumption
                                           | apply neC_fst, ren_neutral; assumption | exact Ef |].
        exact (neK2_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hnf).
      + intros h. pose proof (codT_eq _ Hp _ _ w _ _ _ _ _ _ HF HGc Ef) as EC.
        apply (proj1 (proj2 (IG D r w _ h))).
        * exact (proj1 (proj2 (proj2 Ho)) _ Hn' h).
        * eapply ty_conv; [| exact EC].
          assert (hm : pTm (PF D r w) (tfst kA kB (ren r m))).
          { apply (proj1 (IF D r w)); [exact (proj1 Ho _ Hm') | apply neC_fst, ren_neutral; assumption |].
            exact (neK_fst _ _ _ Hp Hk _ _ _ _ _ _ w _ R (neNfC2_r _ _ _ _ _ Hnf)). }
          exact (proj1 (proj2 (proj2 Ho)) _ Hm' hm).
        * apply neC_snd, ren_neutral; assumption.
        * apply neC_snd, ren_neutral; assumption.
        * exact (proj2 (proj2 (proj2 Ho)) _ _ Hnm' h).
        * exact (neK2_snd _ _ _ Hp Hk _ _ _ _ _ _ w _ _ R Hnf EC).
    - intros t (Ht & Hc). destruct (Hc G _ wid (projOkC_sig_c _ _ _ Hp Hw Hk _ _ _ _ _ _ _ wid R)) as [h1 Hs].
      destruct (proj1 (proj2 (proj2 (IF _ _ wid))) _ h1) as [v1 Hv1].
      destruct (proj1 (proj2 (proj2 (IG _ _ wid _ h1))) _ Hs) as [v2 Hv2].
      rewrite !ren_id in Hv1. rewrite !ren_id, ren_upr_id', ?ren_id in Hv2.
      exists (tpair kA kB v1 v2). eapply nfC_sig; [exact Hk | exact Ht | exact R | exact Hv1 | exact Hv2].
    - intros t u (Hpt & Hqt & _ & Hr). pose proof (projOkC_sig_c _ _ _ Hp Hw Hk _ _ _ _ PF _ _ wid R) as Hok.
      destruct (proj2 Hpt G _ wid Hok) as [h1 _]. destruct (Hr G _ wid Hok) as [Hf Hs].
      destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ Hf) as (v1 & Hv1 & Hv1').
      destruct (proj2 (proj2 (proj2 (IG _ _ wid _ h1))) _ _ (Hs h1)) as (v2 & Hv2 & Hv2').
      rewrite !ren_id in Hv1, Hv1'. rewrite !ren_id, ren_upr_id', ?ren_id in Hv2, Hv2'. rewrite ?ren_id in Hv2'.
      pose proof (LRC_pTmEq _ _ _ _ _ _ (XF _ _ wid) Hf) as Ef. rewrite !ren_id in Ef.
      exists (tpair kA kB v1 v2). split; [eapply nfC_sig; [exact Hk | exact (proj1 Hpt) | exact R | exact Hv1 | exact Hv2]|].
      eapply nfC_sig; [exact Hk | exact (proj1 Hqt) | exact R | exact Hv1' |].
      eapply nfC_conv; [exact Hv2' | exact Hp |].
      exact (inst_tyeq_c _ Hp F kA _ _ _ _ _ (tyeq_refl _ _ _ HGc) (e_tmeq _ _ _ _ _ Ef)).
  Qed.

  Lemma escC_sum G A k k0 A1 A2 P1 P2 : wf G -> haspred G Pc -> notP k -> redTy G A (tsum k0 A1 A2) k ->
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

  Lemma escC_id G A k kA A0 a b PA : wf G -> haspred G Pc -> notP k -> redTy G A (tid kA A0 a b) k ->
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

  Lemma escC_closed G A k k0 A0 PA : wf G -> haspred G Pc -> notP k -> redTy G A (tclosed Pe k0 A0) k ->
    EscC G A0 k0 PA -> EscC G A k (closedPackC G A k PA k0 A0).
  Proof.
    intros Hw Hp Hk R E. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exists n. split; [exact (redTmC_refl _ _ _ _ Hn)|]. right. split; assumption.
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exists n, m. split; [exact (redTmC_refl _ _ _ _ Hn)|]. split; [exact (redTmC_refl _ _ _ _ Hm)|].
      right. split; [exact Nn|]. split; [exact Nm | exact Hnf].
    - intros t (Ht & wt & Rw & [(a & -> & Ha) | [Nw Hnf]]).
      + destruct (proj1 (proj2 (proj2 E)) _ Ha) as [va Hva]. exists (tcbox Pe va). eapply nfC_cbox; eassumption.
      + destruct (neNfC_id _ _ _ _ Hw Hnf) as (v & T & kn & Hv & Hs & Hc).
        exists v. eapply nfC_ne; [exact Hk | exact R | apply neDataC_closed | exact Rw | exact Nw | exact Hv | exact Hs | exact Hc].
    - intros t u (Ht & Hu & _ & wt & wu & Rt & Ru & [(a & a' & -> & -> & Ha) | [Nt [Nu Hnf]]]).
      + destruct (proj2 (proj2 (proj2 E)) _ _ Ha) as (va & Hva & Hva').
        exists (tcbox Pe va). split; eapply nfC_cbox; eassumption.
      + destruct (neNfC2_id _ _ _ _ _ Hw Hnf) as (v & T & kn & T2 & kn2 & Hv & Hs & Hc & Hv2 & Hs2 & Hc2).
        exists v. split; (eapply nfC_ne; [exact Hk | exact R | apply neDataC_closed | eassumption ..]).
  Qed.

  Lemma escC_openc G A k k0 A0 PA : wf G -> haspred G Pc -> notP k -> redTy G A (topen Pc k0 A0) k ->
    EscC G A0 k0 PA -> EscC G A k (opencPackC G A k PA k0 A0).
  Proof.
    intros Hw Hp Hk R E. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. apply (proj1 E); [exact (typ_unbox_c _ Hp Hw _ _ _ _ _ Hk Hn R) | apply neC_unbox; exact Nn |].
      exact (neK_unbox _ _ _ Hp Hk _ _ _ R Hnf).
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      apply (proj1 (proj2 E)); [exact (typ_unbox_c _ Hp Hw _ _ _ _ _ Hk Hn R) | exact (typ_unbox_c _ Hp Hw _ _ _ _ _ Hk Hm R)
                               | apply neC_unbox; exact Nn | apply neC_unbox; exact Nm
                               | exact (tmeq_unbox_c _ Hp Hw _ _ _ _ _ _ Hk Hnm R) |].
      exact (neK2_unbox _ _ _ Hp Hk _ _ _ _ R Hnf).
    - intros t (Ht & Hu). destruct (proj1 (proj2 (proj2 E)) _ Hu) as [vu Hvu].
      exists (tbox Pc vu). eapply nfC_openc; eassumption.
    - intros t u (Ht & Hu & _ & Htu). destruct (proj2 (proj2 (proj2 E)) _ _ Htu) as (vu & Hvt & Hvu).
      exists (tbox Pc vu). split; eapply nfC_openc; eassumption.
  Qed.

  Lemma escC_flat G A k k0 A0 PA : wf G -> haspred G Pc -> notP k -> redTy G A (tflat k0 A0) k ->
    EscC (elock Mflat :: G) A0 k0 PA -> EscC G A k (flatPackC G A k PA k0 A0).
  Proof.
    intros Hw Hp Hk R E. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. exists n. split; [exact (redTmC_refl _ _ _ _ Hn)|]. right. split; assumption.
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      exists n, m. split; [exact (redTmC_refl _ _ _ _ Hn)|]. split; [exact (redTmC_refl _ _ _ _ Hm)|].
      right. split; [exact Nn|]. split; [exact Nm | exact Hnf].
    - intros t (Ht & wt & Rw & [(a & -> & Ha) | [Nw Hnf]]).
      + destruct (proj1 (proj2 (proj2 E)) _ Ha) as [va Hva]. exists (tfint va). eapply nfC_fint; eassumption.
      + destruct (neNfC_id _ _ _ _ Hw Hnf) as (v & T & kn & Hv & Hs & Hc).
        exists v. eapply nfC_ne; [exact Hk | exact R | apply neDataC_flat | exact Rw | exact Nw | exact Hv | exact Hs | exact Hc].
    - intros t u (Ht & Hu & _ & wt & wu & Rt & Ru & [(a & a' & -> & -> & Ha) | [Nt [Nu Hnf]]]).
      + destruct (proj2 (proj2 (proj2 E)) _ _ Ha) as (va & Hva & Hva').
        exists (tfint va). split; eapply nfC_fint; eassumption.
      + destruct (neNfC2_id _ _ _ _ _ Hw Hnf) as (v & T & kn & T2 & kn2 & Hv & Hs & Hc & Hv2 & Hs2 & Hc2).
        exists v. split; (eapply nfC_ne; [exact Hk | exact R | apply neDataC_flat | eassumption ..]).
  Qed.

  Lemma escC_sharp G A k k0 A0 PA : wf G -> haspred G Pc -> notP k -> redTy G A (tsharp k0 A0) k ->
    EscC G A0 k0 PA -> EscC G A k (sharpPackC G A k PA k0 A0).
  Proof.
    intros Hw Hp Hk R E. cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. apply (proj1 E); [exact (typ_sel_c _ Hp Hw _ _ _ _ _ Hk Hn R) | apply neC_sel; exact Nn |].
      exact (neK_sel _ _ _ Hp Hk _ _ _ R Hnf).
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      apply (proj1 (proj2 E)); [exact (typ_sel_c _ Hp Hw _ _ _ _ _ Hk Hn R) | exact (typ_sel_c _ Hp Hw _ _ _ _ _ Hk Hm R)
                               | apply neC_sel; exact Nn | apply neC_sel; exact Nm
                               | exact (tmeq_sel_c _ Hp Hw _ _ _ _ _ _ Hk Hnm R) |].
      exact (neK2_sel _ _ _ Hp Hk _ _ _ _ R Hnf).
    - intros t (Ht & Hu). destruct (proj1 (proj2 (proj2 E)) _ Hu) as [vu Hvu].
      exists (tsint vu). eapply nfC_sharp; eassumption.
    - intros t u (Ht & Hu & _ & Htu). destruct (proj2 (proj2 (proj2 E)) _ _ Htu) as (vu & Hvt & Hvu).
      exists (tsint vu). split; eapply nfC_sharp; eassumption.
  Qed.

  Lemma escC_opene G A k k0 A0 : wf G -> haspred G Pc -> notP k -> redTy G A (topen Pe k0 A0) k ->
    isty (erestr Pe :: G) A0 k0 -> EscC G A k (openePackC G A k A0 k0).
  Proof.
    intros Hw Hp Hk R HA0. destruct (inv_open_c _ _ _ Hp Hw Hk _ _ _ R) as (Hkle & _).
    pose proof (isty_open_c _ Hp Pe _ _ Hw HA0) as HO.
    assert (Tu : forall t, typ G t A k -> typ (erestr Pe :: G) (tunbox Pe t) A0 k0).
    { intros t Ht. apply ty_unbox; [exact (e_typ _ _ _ _ (tm_down _ _ _ _ _ _ R Hkle HO Ht)) | apply hp_here | exact HA0]. }
    cbn. split; [|split; [|split]].
    - intros; assumption.
    - intros; repeat split; assumption.
    - intros t Ht. destruct (normalise_e _ _ _ _ (hp_here _ _) (Tu _ Ht)) as [vu Hvu].
      exists (tbox Pe vu). eapply nfC_opene; eassumption.
    - intros t u (Ht & Hu & E).
      assert (Eu : tmeq (erestr Pe :: G) (tunbox Pe t) (tunbox Pe u) A0 k0).
      { apply cong_unbox; [exact (e_tmeq _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ R Hkle HO E)) | apply hp_here | exact HA0]. }
      destruct (complete_e _ _ _ _ _ (hp_here _ _) Eu) as (vu & Hvt & Hvu).
      exists (tbox Pe vu). split; eapply nfC_opene; eassumption.
  Qed.

  Lemma escC_ext G A k k0 A0 b PF : wf G -> haspred G Pc -> notP k -> redTy G A (text Pe k0 A0 b) k ->
    isty G A0 k0 -> typ (erestr Pe :: G) b A0 k0 ->
    (forall D r (w : wren D r G), EscC D (ren r A0) k0 (PF D r w)) ->
    EscC G A k (extPackC G A k PF k0 A0 b).
  Proof.
    intros Hw Hp Hk R HA0 Hb IF. pose proof (wren_id _ Hw) as wid.
    assert (Hb0 : tmeq (erestr Pe :: G) (ren (fun n => n) b) b (ren (fun n => n) A0) k0) by (rewrite !ren_id; exact (eq_refl' _ _ _ _ Hb)).
    cbn. split; [|split; [|split]].
    - intros n Hn Nn Hnf. split; [exact Hn|]. intros D r w b1 b2 E1 E2.
      pose proof (wren_haspred _ _ _ _ w Hp) as HpD. pose proof (wren_wf _ _ _ w) as HwD.
      pose proof (ren_typ _ _ _ _ _ _ Hn w) as Hn'. pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. cbn [ren] in RD.
      apply (proj1 (proj2 (IF D r w))); [exact (typ_outS_c _ HpD HwD _ _ _ _ _ _ _ Hk Hn' RD E1)
                                       | exact (typ_outS_c _ HpD HwD _ _ _ _ _ _ _ Hk Hn' RD E2)
                                       | apply neC_outS, ren_neutral, Nn | apply neC_outS, ren_neutral, Nn
                                       | exact (tmeq_outS_c _ HpD HwD _ _ _ _ _ _ _ _ _ Hk (eq_refl' _ _ _ _ Hn') RD E1 E2) |].
      exact (neK2_outS _ _ _ Hp Hk _ _ _ _ _ w _ _ _ _ R (neNfC_refl _ _ _ _ Hnf) E1 E2).
    - intros n m Hn Hm Nn Nm Hnm Hnf. split; [exact Hn|]. split; [exact Hm|]. split; [exact Hnm|].
      intros D r w b1 b2 E1 E2.
      pose proof (wren_haspred _ _ _ _ w Hp) as HpD. pose proof (wren_wf _ _ _ w) as HwD.
      pose proof (ren_typ _ _ _ _ _ _ Hn w) as Hn'. pose proof (ren_typ _ _ _ _ _ _ Hm w) as Hm'.
      pose proof (redTy_ren _ _ _ _ _ _ R w) as RD. cbn [ren] in RD.
      apply (proj1 (proj2 (IF D r w))); [exact (typ_outS_c _ HpD HwD _ _ _ _ _ _ _ Hk Hn' RD E1)
                                       | exact (typ_outS_c _ HpD HwD _ _ _ _ _ _ _ Hk Hm' RD E2)
                                       | apply neC_outS, ren_neutral, Nn | apply neC_outS, ren_neutral, Nm
                                       | exact (tmeq_outS_c _ HpD HwD _ _ _ _ _ _ _ _ _ Hk (ren_tmeq _ _ _ _ _ _ _ Hnm w) RD E1 E2) |].
      exact (neK2_outS _ _ _ Hp Hk _ _ _ _ _ w _ _ _ _ R Hnf E1 E2).
    - intros t (Ht & Ho).
      destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ (Ho G _ wid b b Hb0 Hb0)) as (vo & Hvo & _).
      rewrite !ren_id in Hvo.
      exists (tinS Pe vo). eapply nfC_ext; [exact Hk | exact Hp | exact Ht | exact R | exact HA0 | exact Hb |].
      intros b' Eb'.
      assert (Eb1 : tmeq (erestr Pe :: G) (ren (fun n => n) b) b' (ren (fun n => n) A0) k0) by (rewrite !ren_id; exact Eb').
      destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ (Ho G _ wid b' b Eb1 Hb0)) as (v' & Hv1 & Hv2).
      rewrite !ren_id in Hv1, Hv2.
      rewrite <- (proj1 nfC_det _ _ _ _ _ Hv2 _ _ Hvo (samecls_refl _)). exact Hv1.
    - intros t u (Ht & Hu & _ & Ho).
      destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ (Ho G _ wid b b Hb0 Hb0)) as (vo & Hvt & Hvu).
      rewrite !ren_id in Hvt, Hvu.
      exists (tinS Pe vo). split; (eapply nfC_ext; [exact Hk | exact Hp | eassumption | exact R | exact HA0 | exact Hb |]);
        intros b' Eb';
        (assert (Eb1 : tmeq (erestr Pe :: G) (ren (fun n => n) b) b' (ren (fun n => n) A0) k0) by (rewrite !ren_id; exact Eb')).
      + destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ (Ho G _ wid b' b Eb1 Hb0)) as (v' & Hv1 & Hv2).
        rewrite !ren_id in Hv1, Hv2.
        rewrite <- (proj1 nfC_det _ _ _ _ _ Hv2 _ _ Hvu (samecls_refl _)). exact Hv1.
      + destruct (proj2 (proj2 (proj2 (IF _ _ wid))) _ _ (Ho G _ wid b b' Hb0 Eb1)) as (v' & Hv1 & Hv2).
        rewrite !ren_id in Hv1, Hv2.
        rewrite <- (proj1 nfC_det _ _ _ _ _ Hv1 _ _ Hvt (samecls_refl _)). exact Hv2.
  Qed.
End EscCases2.

(** ** The theorem *)

Theorem LRC_esc G A k P : LRC G A k P -> EscC G A k P.
Proof.
  induction 1.
  - apply escC_prop; assumption.
  - apply escC_U; assumption.
  - apply escC_ne; assumption.
  - apply escC_unit; assumption.
  - eapply escC_pi; eassumption.
  - eapply escC_fall; eassumption.
  - eapply escC_sig; eassumption.
  - apply escC_sum; assumption.
  - apply escC_id; assumption.
  - apply escC_openc; assumption.
  - apply escC_opene; assumption.
  - apply escC_closed; assumption.
  - eapply escC_ext; eassumption.
  - apply escC_flat; assumption.
  - apply escC_sharp; assumption.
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
    apply LRC_reflect; [exact (ty_var _ _ _ _ Hw Hl) | apply neC_var | exact (var_neK _ _ _ _ Hw Hl)].
  Qed.
End Cor.
