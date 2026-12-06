(** * Reflection and escape for the second pass of layer e.

    Reflection: well-typed neutral terms with normal forms are reducible,
    and pairs of them with a common normal form are reducibly equal.
    Escape: reducible terms have normal forms, reducibly equal terms have a
    common one, and likewise for (equal) types. The two are proved
    together: reflecting a neutral function needs the normal forms of its
    arguments, and escaping a function needs a reflected variable. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NNfE NNfEDet NNfEAux
  NNfERen NNfESound NLReReflect MLRe MNf MNfHead MLReProps MLReWk.

Ltac destr2 := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits2 := repeat match goal with |- _ /\ _ => split end.

(** ** Neutrals *)

Lemma redTm_refl2 G t A k : typ G t A k -> redTm G t t A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply eq_refl'; exact H]. Qed.

Lemma redTy_refl2 G A k : isty G A k -> redTy G A A k.
Proof. intros H. repeat split; [constructor | exact H | exact H | apply tyeq_refl; exact H]. Qed.

Lemma wnf_ne2 G n A k : typ G n A k -> neutral phe n -> wnf G n A k.
Proof. intros H [Hw _]. exists n. split; [apply redTm_refl2; exact H | exact Hw]. Qed.

Lemma hasnf_ne2 n : neutral phe n -> hasnf n.
Proof. intros [Hw _]. exists n. split; [constructor | exact Hw]. Qed.

Lemma ne_app2 kB f a : neutral phe f -> neutral phe (tapp kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_inst2 kB f a : neutral phe f -> neutral phe (tinst kB f a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct f; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_fst2 kA kB p : neutral phe p -> neutral phe (tfst kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_snd2 kA kB p : neutral phe p -> neutral phe (tsnd kA kB p).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct p; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma ne_unbox2 P a : neutral phe a -> neutral phe (tunbox P a).
Proof. intros [Hw Hc]. split; [cbn; split; [exact Hw | destruct a; cbn in *; tauto] | cbn; tauto]. Qed.

Lemma haspred_any2 G P : haspred G Pe -> haspred G P.
Proof. intros H; destruct P; [apply hp_erase |]; exact H. Qed.


Lemma ne_var_r n : neutral phe (tvar n).
Proof. split; cbn; auto. Qed.

Lemma kle_refl_r k : kle k k.
Proof. destruct k; cbn; auto. Qed.

Lemma rel_kle_r k0 k : kle k0 k -> rel k0 -> rel k.
Proof. destruct k0, k; cbn; tauto. Qed.

Lemma rel_kpi_r kA kB : rel kB -> rel (kpi kA kB).
Proof. destruct kB; cbn; tauto. Qed.

Lemma rel_ksig_l kA kB : rel kA -> rel (ksig kA kB).
Proof. destruct kA, kB; cbn; tauto. Qed.

Lemma rel_ksig_r kA kB : rel kB -> rel (ksig kA kB).
Proof. destruct kA, kB; cbn; tauto. Qed.

Lemma nrel_kpred P i k : kle (kpred P i) k -> ~ rel k.
Proof. destruct P, k; cbn; tauto. Qed.

(** ** Normal forms of types *)

(** A type as a code: its normal form in its universe. *)
Definition codeNf G A k : Prop := exists v, nfE G A (tsort k) (usort k) v.
Definition codeNf2 G A B k : Prop := exists v, nfE G A (tsort k) (usort k) v /\ nfE G B (tsort k) (usort k) v.

(** A (non-prop) type: its weak-head normal form, with a normal form. *)
Definition TyNf G A k : Prop := exists W v, redTy G A W k /\ nfcE G W k v.
Definition TyNf2 G A B k : Prop :=
  exists W W' v, redTy G A W k /\ redTy G B W' k /\ nfcE G W k v /\ nfcE G W' k v.

Lemma redTy_code G A W k : haspred G Pe -> redTy G A W k -> redTm G A W (tsort k) (usort k).
Proof.
  intros Hp (R & HA & HW & E). repeat split; [exact R | apply isty_code_e; assumption .. | apply tyeq_code_e; assumption].
Qed.

Lemma redTm_up G t u A W k k0 : redTy G A W k -> kle k0 k -> redTm G t u W k0 -> redTm G t u A k.
Proof.
  intros RA Hk (R & Ht & Hu & E). pose proof (kle_kleq02 _ _ Hk) as Hq.
  pose proof (tyeq_sym _ _ _ _ (proj2 (proj2 (proj2 RA)))) as EA.
  repeat split; [exact R | eapply ty_conv; [exact (typ_kleq _ _ _ _ _ Hq Ht) | exact EA]
                 | eapply ty_conv; [exact (typ_kleq _ _ _ _ _ Hq Hu) | exact EA] | eapply tmeq_up; eassumption].
Qed.

Lemma nfE_code_of G t k W v : haspred G Pe -> notP k -> redTy G t W k -> nfcE G W k v ->
  nfE G t (tsort k) (usort k) v.
Proof.
  intros Hp Hk R Hv. eapply nfE_code; [apply usort_rel; exact Hk | | exact (redTy_code _ _ _ _ Hp R) | exact Hv].
  apply redTy_refl2, isty_usort2, (isty_wf _ _ _ (proj1 (proj2 R))).
Qed.

Lemma tyNf_code G A k : haspred G Pe -> notP k -> TyNf G A k -> codeNf G A k.
Proof. intros Hp Hk (W & v & R & Hv). exists v. eapply nfE_code_of; eassumption. Qed.

Lemma tyNf2_code G A B k : haspred G Pe -> notP k -> TyNf2 G A B k -> codeNf2 G A B k.
Proof.
  intros Hp Hk (W & W' & v & R & R' & Hv & Hv'). exists v. split; eapply nfE_code_of; eassumption.
Qed.

Lemma prop_code G A : haspred G Pe -> isty G A kP -> codeNf G A kP.
Proof. intros Hp HA. exists tstar. apply nfE_irr; [exact (isty_code_e _ _ _ Hp HA) | cbn; tauto]. Qed.

(** ** The combined statement *)

Definition Esc2 G A k P : Prop :=
  (forall n, typ G n A k -> neutral phe n -> (rel k -> neNf G n A) -> pTm P n) /\
  (forall n m, typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k ->
     (rel k -> neNf2 G n m A) -> pTmEq P n m) /\
  (forall t, pTm P t -> exists v, nfE G t A k v) /\
  (forall t u, pTmEq P t u -> exists v, nfE G t A k v /\ nfE G u A k v) /\
  (notP k -> TyNf G A k) /\
  (forall B, pEq P B -> notP k -> TyNf2 G A B k).

Lemma Esc2_code l rec G A k P : LR2 l rec G A k P -> Esc2 G A k P -> codeNf G A k.
Proof.
  intros X E. destruct (LR_wf2 _ _ _ _ _ _ X) as (_ & Hp & HA).
  destruct k as [i|i|]; [apply tyNf_code; [exact Hp | exact I | apply (proj1 (proj2 (proj2 (proj2 (proj2 E))))); exact I] ..|].
  apply prop_code; assumption.
Qed.

Lemma Esc2_code2 l rec G A k P B : LR2 l rec G A k P -> Esc2 G A k P -> pEq P B -> codeNf2 G A B k.
Proof.
  intros X E HB. destruct (LR_wf2 _ _ _ _ _ _ X) as (_ & Hp & HA).
  destruct k as [i|i|]; [apply tyNf2_code; [exact Hp | exact I | apply (proj2 (proj2 (proj2 (proj2 (proj2 E))))); [exact HB | exact I]] ..|].
  pose proof (proj2 (e_tyeq_isty _ _ _ _ Hp (LR_pEq2 _ _ _ _ _ _ _ X HB))) as HB'.
  exists tstar. split; apply nfE_irr; [exact (isty_code_e _ _ _ Hp HA) | cbn; tauto | exact (isty_code_e _ _ _ Hp HB') | cbn; tauto].
Qed.

Lemma Esc2_conv G A k P Q : Esc2 G A k P -> PackEq P Q -> Esc2 G A k Q.
Proof.
  intros (R1 & R2 & E1 & E2 & T1 & T2) E. split; [|split; [|split; [|split; [|split]]]].
  - intros; apply (PE_tm12 _ _ _ E); auto.
  - intros; apply (PE_tmeq12 _ _ _ _ E); auto.
  - intros t Ht; apply E1, (PE_tm22 _ _ _ E), Ht.
  - intros t u Ht; apply E2, (PE_tmeq22 _ _ _ _ E), Ht.
  - exact T1.
  - intros B HB; apply T2, (PE_eq22 _ _ _ E), HB.
Qed.

(** A neutral type is reducible, at any level. *)
Lemma LR_ne_ty2 l rec G X k : wf G -> haspred G Pe -> isty G X k -> neutral phe X -> (exists v, nfcE G X k v) ->
  {P : Pack & (LR2 l rec G X k P *
     (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> nfTyEq G X Y k -> pEq P Y))%type}.
Proof.
  intros Hw Hp HX NX Hnf. destruct k as [i|i|].
  - exists (nePack2 G X (kT i) X). split.
    + apply LRne2; [exact Hw | exact Hp | exact I | apply redTy_refl2; exact HX | exact NX | exact Hnf].
    + intros Y HY NY E E'. cbn. split; [exact E|]. exists Y. splits2; [apply redTy_refl2; exact HY | exact NY | exact E | exact E'].
  - exists (nePack2 G X (kG i) X). split.
    + apply LRne2; [exact Hw | exact Hp | exact I | apply redTy_refl2; exact HX | exact NX | exact Hnf].
    + intros Y HY NY E E'. cbn. split; [exact E|]. exists Y. splits2; [apply redTy_refl2; exact HY | exact NY | exact E | exact E'].
  - exists (propPack G X kP). split; [apply LRprop2; assumption|]. intros Y HY NY E _; cbn; split; assumption.
Qed.

(** ** Eliminations are typable at every world *)

Section ElimOk.
  Variables (G : ctx) (A : tm) (k : kind) (Hp : haspred G Pe) (Hk : notP k).

  Lemma elimOk_pi kA kB F Gc D r a : redTy G A (tpi kA kB F Gc) k -> wren D r G -> typ D a (ren r F) kA ->
    elimOk A k (tapp kB) Gc kB D r a.
  Proof.
    intros R w Ha. destruct (inv_pi _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (redTy_ren2 _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_pi_e _ _ _ _ _ HpD HFD HBD) as HS. unfold elimOk, codT. split.
    - intros f Hf. exact (ty_app _ _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hf) Ha HBD).
    - intros f g Hfg. exact (cong_app _ _ _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hfg) (eq_refl' _ _ _ _ Ha) HBD).
  Qed.

  Lemma elimOk_fall kA kB F Gc D r a : redTy G A (tfall kA kB F Gc) k -> wren D r G -> typ D a (ren r F) kA ->
    elimOk A k (tinst kB) Gc kB D r a.
  Proof.
    intros R w Ha.
    pose proof (redTy_ren2 _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD. cbn [ren] in RD.
    destruct (inv_fall _ _ _ _ _ _ _ HpD Hk RD) as (Hkle & HFD & HBD & HCD).
    pose proof (isty_fall_e _ _ _ _ _ HpD HFD HBD HCD) as HS. unfold elimOk, codT. split.
    - intros f Hf. exact (ty_inst_adm _ _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hf) Ha HBD HCD).
    - intros f g Hfg. exact (cong_inst _ _ _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hfg) (eq_refl' _ _ _ _ Ha) HBD
                               (tyeq_phase_sharp _ _ _ _ _ HCD)).
  Qed.

  Lemma projOk_sig kA kB F Gc PF D r (w : wren D r G) : redTy G A (tsig kA kB F Gc) k ->
    projOk G A k PF Gc kB kA F D r w.
  Proof.
    intros R. destruct (inv_sig _ _ _ _ _ _ _ Hp Hk R) as (Hkle & HF & HB).
    pose proof (redTy_ren2 _ _ _ _ _ _ R w) as RD. pose proof (wren_haspred _ _ _ _ w Hp) as HpD.
    pose proof (ren_isty _ _ _ _ _ HF w) as HFD. pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HFD w)) as HBD.
    pose proof (isty_sig_e _ _ _ _ _ HpD HFD HBD) as HS. unfold projOk, codT. splits2.
    - intros p Hp0. exact (ty_fst _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq. exact (cong_fst _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
    - intros p Hp0 _. exact (ty_snd _ _ _ _ _ _ (tm_down _ _ _ _ _ _ RD Hkle HS Hp0) HFD HBD).
    - intros p q Hpq _. exact (cong_snd _ _ _ _ _ _ _ (tmeq_down _ _ _ _ _ _ _ RD Hkle HS Hpq) HFD HBD).
  Qed.
End ElimOk.

(** ** The bound variable of a binder, reflected *)

Lemma var0_typ G F kA : wf G -> isty G F kA -> typ (evar F kA :: G) (tvar 0) (ren S F) kA.
Proof. intros Hw HF. exact (ty_var _ _ _ _ (wf_var _ _ _ Hw HF) (look_here F kA G)). Qed.

Lemma var0_nf G F kA : wf G -> isty G F kA -> rel kA -> neNf (evar F kA :: G) (tvar 0) (ren S F).
Proof.
  intros Hw HF Hk. pose proof (wf_var _ _ _ Hw HF) as Hw1.
  exists (tvar 0), (wk F), kA. split; [exact (nfneE_var _ _ _ _ Hw1 (look_here F kA G))|]. split; [exact Hk|].
  apply (tyeqc_rel _ _ _ kA Hk). apply tyeq_refl'. exact (ren_isty _ _ _ _ _ HF (wren_wk1 _ _ _ Hw1)).
Qed.

(** ** Neutral functions *)

Section FunRefl.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (elim : tm -> tm -> tm) (Cod : tm) (kC : kind) (irr : Prop).
  Hypothesis Helim : forall f a, neutral phe f -> neutral phe (elim f a).
  Hypothesis IG : forall D r w a h, Esc2 D (inst1 (ren (upr r) Cod) a) kC (PG D r w a h).
  Hypothesis N1 : forall n D r (w : wren D r G) a (h : pTm (PF D r w) a), rel k -> neNf G n A -> rel kC ->
    neNf D (elim (ren r n) a) (codT Cod r a).
  Hypothesis N2 : forall n m D r (w : wren D r G) a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
    (irr \/ pTmEq (PF D r w) a b) -> rel k -> neNf2 G n m A -> rel kC ->
    neNf2 D (elim (ren r n) a) (elim (ren r m) b) (codT Cod r a).
  Hypothesis N3 : forall n m D r (w : wren D r G) a (h : pTm (PF D r w) a), rel k -> neNf2 G n m A -> rel kC ->
    neNf2 D (elim (ren r n) a) (elim (ren r m) a) (codT Cod r a).

  Lemma funTm_ne2 n : typ G n A k -> neutral phe n -> (rel k -> neNf G n A) -> funTm G A k PF PG elim Cod kC irr n.
  Proof.
    intros Hn Nn Hnf. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|]. split.
    - intros D r w a h [Ho _]. apply (proj1 (IG D r w a h)).
      + apply Ho. eapply ren_typ; eassumption.
      + apply Helim, ren_neutral, Nn.
      + intros HkC. exact (N1 n D r w a h Hk (Hnf Hk) HkC).
    - intros D r w a b h hb Hab Ho Ho2. destruct (Ho2 (ren r n)) as [Ht2 He]; [eapply ren_typ; eassumption|].
      apply (proj1 (proj2 (IG D r w a h))); [ | exact Ht2 | apply Helim, ren_neutral, Nn | apply Helim, ren_neutral, Nn
                                              | exact He | intros HkC; exact (N2 n n D r w a b h hb Hab Hk (neNf_refl _ _ _ (Hnf Hk)) HkC)].
      apply (proj1 Ho). eapply ren_typ; eassumption.
  Qed.

  Lemma funTmEq_ne2 n m : typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k ->
    (rel k -> neNf2 G n m A) -> funTmEq G A k PF PG elim Cod kC irr n m.
  Proof.
    intros Hn Hm Nn Nm Hnm Hnf.
    split; [apply funTm_ne2; [assumption | assumption | intros Hk; exact (neNf2_l _ _ _ _ (Hnf Hk))]|].
    split; [apply funTm_ne2; [assumption | assumption | intros Hk; exact (neNf2_r _ _ _ _ (Hnf Hk))]|].
    split; [exact Hnm|]. intros Hk D r w a h Ho. apply (proj1 (proj2 (IG D r w a h))).
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply (proj1 Ho). eapply ren_typ; eassumption.
    - apply Helim, ren_neutral, Nn.
    - apply Helim, ren_neutral, Nm.
    - apply (proj2 Ho). eapply ren_tmeq; eassumption.
    - intros HkC. exact (N3 n m D r w a h Hk (Hnf Hk) HkC).
  Qed.
End FunRefl.

(** ** The cases *)

Section Reflect.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop).
  Hypothesis Hrec_ne : forall G X k, rank k < l -> wf G -> haspred G Pe -> isty G X k -> neutral phe X ->
    (exists v, nfcE G X k v) ->
    {P : Pack & (rec G X k P * (forall Y, isty G Y k -> neutral phe Y -> tyeq G X Y k -> nfTyEq G X Y k -> pEq P Y))%type}.
  Hypothesis Hrec_esc : forall G X k P, rec G X k P -> notP k -> TyNf G X k /\ (forall Y, pEq P Y -> TyNf2 G X Y k).

  Ltac nrel := let Hk := fresh "Hk" in destruct (rel_dec _) as [Hk|Hk].

  Lemma esc_prop G A : haspred G Pe -> isty G A kP -> Esc2 G A kP (propPack G A kP).
  Proof.
    intros Hp HA. unfold Esc2, propPack, irrTm, irrTmEq; cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros; assumption.
    - intros; splits2; assumption.
    - intros t Ht. exists tstar. apply nfE_irr; [exact Ht | cbn; tauto].
    - intros t u (Ht & Hu & _). exists tstar. split; apply nfE_irr; first [assumption | cbn; tauto].
    - cbn; tauto.
    - cbn; tauto.
  Qed.

  Lemma esc_U G A k k' : wf G -> haspred G Pe -> notP k -> redTy G A (tsort k') k -> kle (usort k') k -> rank k' < l ->
    Esc2 G A k (uPack G A k rec k').
  Proof.
    intros w h n r k0 l0. pose proof (kle_kleq02 _ _ k0) as Hq2. pose proof (isty_usort2 _ k' w) as HU.
    assert (Hc : forall t, rel k -> neNf G t A -> neutral phe t -> exists v, nfcE G t k' v).
    { intros t Hk (v & T & kn & Hv & Hkn & Hc) Nt. exists v. eapply nfcE_ne; [exact Nt | exact Hv | exact Hkn | apply kle_refl_r |].
      eapply tyeqc_trans; [exact Hc | exact (tyeqc_rel _ _ _ _ Hk (proj2 (proj2 (proj2 r))))]. }
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. split; [apply hasnf_ne2; exact Nn|].
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      destruct (Hrec_ne G nt k' l0 w h HX Nn (Hc _ Hk (Hnf Hk) Nn)) as [P0 [X0 _]]. exists P0. constructor. exact X0.
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. split; [apply hasnf_ne2; exact Nn|].
      split; [apply hasnf_ne2; exact Nm|].
      assert (HX : isty G nt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hn | apply r]]).
      assert (HY : isty G mt k') by (apply decode; eapply typ_lower; [exact Hq2 | exact HU | eapply ty_conv; [exact Hm | apply r]]).
      assert (HE : tyeq G nt mt k') by (apply tyeq_decode; eapply tmeq_lower; [exact Hq2 | exact HU | eapply eq_conv; [exact Hnm | apply r]]).
      pose proof (Hnf Hk) as (v & T & kn & T2 & kn2 & Hv & Hkn & Hcn & Hv2 & Hkn2 & Hcn2).
      assert (Hnn : nfTyEq G nt mt k').
      { exists v. split; (eapply nfcE_ne; [| eassumption | eassumption | apply kle_refl_r |]); try assumption;
          (eapply tyeqc_trans; [eassumption | exact (tyeqc_rel _ _ _ _ Hk (proj2 (proj2 (proj2 r))))]). }
      pose proof Hnn as (v0 & Hn1 & Hn2).
      destruct (Hrec_ne G nt k' l0 w h HX Nn (ex_intro _ v0 Hn1)) as [P0 [X0 E0]].
      destruct (Hrec_ne G mt k' l0 w h HY Nm (ex_intro _ v0 Hn2)) as [P1 [X1 _]].
      exists P0. splits2; [constructor; exact X0 | exists P1; constructor; exact X1 | apply E0; assumption].
    - intros X (HX & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & P0 & [X0]).
      destruct (proj1 (Hrec_esc _ _ _ _ X0 (usort_notP _ _ Hk k0))) as (W & v & RW & Hv).
      exists v. eapply nfE_code; [exact Hk | exact r | eapply redTm_up; [exact r | exact k0 | exact (redTy_code _ _ _ _ h RW)] | exact Hv].
    - intros X Y (HX & HY & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & _ & P0 & [X0] & _ & EY).
      destruct (proj2 (Hrec_esc _ _ _ _ X0 (usort_notP _ _ Hk k0)) _ EY) as (W & W' & v & RW & RW' & Hv & Hv').
      exists v. split; (eapply nfE_code; [exact Hk | exact r | eapply redTm_up; [exact r | exact k0 | eapply redTy_code; eassumption] | eassumption]).
    - intros _. exists (tsort k'), (tsort k'). split; [exact r | apply nfcE_sort].
    - intros B (_ & RB) _. exists (tsort k'), (tsort k'), (tsort k'). splits2; [exact r | exact RB | apply nfcE_sort ..].
  Qed.

  Lemma esc_ne G A k N : wf G -> haspred G Pe -> notP k -> redTy G A N k -> neutral phe N -> (exists v, nfcE G N k v) ->
    Esc2 G A k (nePack2 G A k N).
  Proof.
    intros w h n r n0 nf. cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. exists nt. splits2; [apply redTm_refl2; exact Hn | exact Nn | exact (Hnf Hk)].
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption); try assumption. exact (Hnf Hk).
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (m & Rm & Nm & v & T & kn & Hv & Hkn & Hc).
      exists v. eapply nfE_ne; [exact Hk | exact r | apply neData_ne; exact n0 | exact Rm | exact Nm | exact Hv | exact Hkn | exact Hc].
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (n1 & m1 & Rn & Rm & Nn & Nm & v & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2).
      exists v. split; (eapply nfE_ne; [exact Hk | exact r | apply neData_ne; exact n0 | eassumption ..]).
    - intros _. destruct nf as [v Hv]. exists N, v. split; assumption.
    - intros B (_ & N' & RB & NN' & _ & v & Hv & Hv') _. exists N, N', v. splits2; assumption.
  Qed.

  Lemma esc_unit G A k : wf G -> haspred G Pe -> notP k -> redTy G A tunitT k -> Esc2 G A k (unitPack G A k).
  Proof.
    intros w h n r. cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn _. split; [exact Hn|]. intros Hk. apply wnf_ne2; assumption.
    - intros nt mt Hn Hm Nn Nm Hnm _. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. split; apply wnf_ne2; assumption.
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      exists tstarT. apply nfE_unit; assumption.
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      exists tstarT. split; apply nfE_unit; assumption.
    - intros _. exists tunitT, tunitT. split; [exact r | apply nfcE_unitT].
    - intros B (_ & RB) _. exists tunitT, tunitT, tunitT. splits2; [exact r | exact RB | apply nfcE_unitT ..].
  Qed.

  Lemma esc_sum G A k k0 A1 A2 P1 P2 : wf G -> haspred G Pe -> notP k -> redTy G A (tsum k0 A1 A2) k -> kle k0 k ->
    LR2 l rec G A1 k0 P1 -> LR2 l rec G A2 k0 P2 -> Esc2 G A1 k0 P1 -> Esc2 G A2 k0 P2 ->
    Esc2 G A k (sumPack2 G A k P1 k0 P2 A1 A2).
  Proof.
    intros w h n r k1 X1 X2 E1 E2. cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. exists nt.
      split; [apply redTm_refl2; exact Hn | right; right; split; [exact Nn | exact (Hnf Hk)]].
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption). right; right; splits2; [exact Nn | exact Nm | exact (Hnf Hk)].
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & Rw & [[a [-> Ha]] | [[b [-> Hb]] | [Nw (v & T & kn & Hv & Hkn & Hc)]]]).
      + destruct (proj1 (proj2 (proj2 E1)) _ Ha) as [va Hva]. exists (tinl k0 va). eapply nfE_inl; eassumption.
      + destruct (proj1 (proj2 (proj2 E2)) _ Hb) as [vb Hvb]. exists (tinr k0 vb). eapply nfE_inr; eassumption.
      + exists v. eapply nfE_ne; [exact Hk | exact r | apply neData_sum | eassumption ..].
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & wu & Rt & Ru & [[a [a' [-> [-> Ha]]]] | [[b [b' [-> [-> Hb]]]] |
                                                 [Nt [Nu (v & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2)]]]]).
      + destruct (proj1 (proj2 (proj2 (proj2 E1))) _ _ Ha) as (va & Hva & Hva').
        exists (tinl k0 va). split; eapply nfE_inl; eassumption.
      + destruct (proj1 (proj2 (proj2 (proj2 E2))) _ _ Hb) as (vb & Hvb & Hvb').
        exists (tinr k0 vb). split; eapply nfE_inr; eassumption.
      + exists v. split; (eapply nfE_ne; [exact Hk | exact r | apply neData_sum | eassumption ..]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X1 E1) as [v1 H1]. destruct (Esc2_code _ _ _ _ _ _ X2 E2) as [v2 H2].
      exists (tsum k0 A1 A2), (tsum k0 v1 v2). split; [exact r | apply nfcE_sum; assumption].
    - intros B (_ & A1' & A2' & RB & HE1 & HE2) _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ X1 E1 HE1) as (v1 & H1 & H1').
      destruct (Esc2_code2 _ _ _ _ _ _ _ X2 E2 HE2) as (v2 & H2 & H2').
      exists (tsum k0 A1 A2), (tsum k0 A1' A2'), (tsum k0 v1 v2). splits2; [exact r | exact RB | apply nfcE_sum; assumption ..].
  Qed.

  Lemma esc_id G A k kA A0 a b PA : wf G -> haspred G Pe -> notP k -> redTy G A (tid kA A0 a b) k ->
    LR2 l rec G A0 kA PA -> Esc2 G A0 kA PA -> pTm PA a -> pTm PA b -> Esc2 G A k (idPack2 G A k PA kA A0 a b).
  Proof.
    intros w h n r X E p p0. cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. exists nt.
      split; [apply redTm_refl2; exact Hn | right; split; [exact Nn | exact (Hnf Hk)]].
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption). right; splits2; [exact Nn | exact Nm | exact (Hnf Hk)].
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & Rw & [(x & -> & _) | [Nw (v & T & kn & Hv & Hkn & Hc)]]).
      + exists (trefl kA tstar). eapply nfE_refl; eassumption.
      + exists v. eapply nfE_ne; [exact Hk | exact r | apply neData_id | eassumption ..].
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & wu & Rt & Ru & [(x & y & -> & -> & _) |
                                                 [Nt [Nu (v & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2)]]]).
      + exists (trefl kA tstar). split; eapply nfE_refl; eassumption.
      + exists v. split; (eapply nfE_ne; [exact Hk | exact r | apply neData_id | eassumption ..]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X E) as [vA HA].
      destruct (proj1 (proj2 (proj2 E)) _ p) as [va Ha]. destruct (proj1 (proj2 (proj2 E)) _ p0) as [vb Hb].
      exists (tid kA A0 a b), (tid kA vA va vb). split; [exact r | apply nfcE_id; assumption].
    - intros B (_ & A0' & a' & b' & RB & HE & Ha' & Hb') _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ X E HE) as (vA & HA & HA').
      destruct (proj1 (proj2 (proj2 (proj2 E))) _ _ Ha') as (va & Ha & Ha2).
      destruct (proj1 (proj2 (proj2 (proj2 E))) _ _ Hb') as (vb & Hb & Hb2).
      pose proof (LR_pEq2 _ _ _ _ _ _ _ X HE) as EA.
      exists (tid kA A0 a b), (tid kA A0' a' b'), (tid kA vA va vb). splits2; [exact r | exact RB | apply nfcE_id; assumption |].
      apply nfcE_id; [exact HA' | exact (nfE_conv _ _ _ _ _ _ Ha2 h EA) | exact (nfE_conv _ _ _ _ _ _ Hb2 h EA)].
  Qed.

  Lemma esc_open G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (topen P k0 A0) k -> kle k0 k ->
    LR2 l rec G A0 k0 PA -> Esc2 G A0 k0 PA -> Esc2 G A k (openPack G A k PA k0 P A0).
  Proof.
    intros w h n r k1 X IH. pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0.
    assert (HO : isty G (topen P k0 A0) k0) by (apply decode, ty_openform, ty_wkr, isty_code_e; assumption).
    pose proof (kle_kleq02 _ _ k1) as Hq2.
    assert (Tu : forall t, typ G t A k -> typ G (tunbox P t) A0 k0)
      by (intros t Ht; apply ty_unbox; [eapply typ_lower; [exact Hq2 | exact HO | eapply ty_conv; [exact Ht | apply r]]
                                        | apply haspred_any2; exact h | exact HA0]).
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
      apply (proj1 IH); [exact (Tu _ Hn) | apply ne_unbox2; exact Nn |].
      intros Hk0. exact (neNf_unbox _ h _ _ _ _ _ _ Hk r (Hnf Hk) Hk0).
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. split; [apply wnf_ne2; assumption|].
      split; [apply wnf_ne2; assumption|].
      apply (proj1 (proj2 IH)); try (apply ne_unbox2; assumption); try (apply Tu; assumption).
      + apply cong_unbox; [eapply tmeq_lower; [exact Hq2 | exact HO | eapply eq_conv; [exact Hnm | apply r]]
                          | apply haspred_any2; exact h | exact HA0].
      + intros Hk0. exact (neNf2_unbox _ h _ _ _ _ _ _ _ Hk r (Hnf Hk) Hk0).
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & Hu). destruct (proj1 (proj2 (proj2 IH)) _ Hu) as [vu Hvu].
      exists (tbox P vu). eapply nfE_open; eassumption.
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & _ & Hun). destruct (proj1 (proj2 (proj2 (proj2 IH))) _ _ Hun) as (vu & Hvt & Hvu).
      exists (tbox P vu). split; eapply nfE_open; eassumption.
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X IH) as [vA HvA].
      exists (topen P k0 A0), (topen P k0 vA). split; [exact r | apply nfcE_open; exact HvA].
    - intros B (_ & A0' & RB & HE) _. destruct (Esc2_code2 _ _ _ _ _ _ _ X IH HE) as (vA & HvA & HvA').
      exists (topen P k0 A0), (topen P k0 A0'), (topen P k0 vA). splits2; [exact r | exact RB | apply nfcE_open; assumption ..].
  Qed.

  Lemma esc_closed G A k P k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
    kle (kpred P (lvl k0)) k -> LR2 l rec G A0 k0 PA -> Esc2 G A0 k0 PA -> Esc2 G A k (closedPack G A k PA k0 P A0).
  Proof.
    intros w h n r k1 X IH. pose proof (nrel_kpred _ _ _ k1) as Hk. unfold Esc2, closedPack, irrTm, irrTmEq; cbn.
    split; [|split; [|split; [|split; [|split]]]].
    - intros; assumption.
    - intros; splits2; assumption.
    - intros t Ht. exists tstar. apply nfE_irr; assumption.
    - intros t u (Ht & Hu & _). exists tstar. split; apply nfE_irr; assumption.
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X IH) as [vA HvA].
      exists (tclosed P k0 A0), (tclosed P k0 vA). split; [exact r | apply nfcE_closed; exact HvA].
    - intros B (_ & A0' & RB & HE) _. destruct (Esc2_code2 _ _ _ _ _ _ _ X IH HE) as (vA & HvA & HvA').
      exists (tclosed P k0 A0), (tclosed P k0 A0'), (tclosed P k0 vA). splits2; [exact r | exact RB | apply nfcE_closed; assumption ..].
  Qed.

  (** Binders. [D1] is the world under the binder, where the bound
      variable is reflected. *)
  Lemma esc_pi G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tpi kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), Esc2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), Esc2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    Esc2 G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                       (funTm G A k PF PG (tapp kB) Gc kB False) (funTmEq G A k PF PG (tapp kB) Gc kB False)).
  Proof.
    intros Hw Hp Hk0 r HF HGc XF IF XG IG.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typ _ _ _ Hw HF) (ne_var_r 0) (var0_nf _ _ _ Hw HF)).
    pose proof (wren_id _ Hw) as wid.
    assert (N1 : forall n D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), rel k -> neNf G n A -> rel kB ->
               neNf D (tapp kB (ren r0 n) a) (codT Gc r0 a)).
    { intros n D r0 w a h Hk Hn HkB. destruct (proj1 (proj2 (proj2 (IF D r0 w))) a h) as [va Hva].
      exact (neNf_app _ (wren_haspred _ _ _ _ w Hp) _ _ _ _ _ _ _ _ _ Hk (redTy_ren2 _ _ _ _ _ _ r w)
               (neNf_ren _ _ _ _ _ Hp w Hn) Hva HkB). }
    assert (HGD : forall D r0 (w : wren D r0 G), isty (evar (ren r0 F) kA :: D) (ren (upr r0) Gc) kB)
      by (intros D r0 w; exact (ren_isty _ _ _ _ _ HGc (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF w) w))).
    assert (N2 : forall n m D r0 (w : wren D r0 G) a b (h : pTm (PF D r0 w) a), pTm (PF D r0 w) b ->
               (False \/ pTmEq (PF D r0 w) a b) -> rel k -> neNf2 G n m A -> rel kB ->
               neNf2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) b) (codT Gc r0 a)).
    { intros n m D r0 w a b h hb [[] | Hab] Hk Hn HkB.
      destruct (proj1 (proj2 (proj2 (proj2 (IF D r0 w)))) a b Hab) as (va & Ha & Hb).
      exact (neNf2_app _ (wren_haspred _ _ _ _ w Hp) _ _ _ _ _ _ _ _ _ _ _ Hk (redTy_ren2 _ _ _ _ _ _ r w)
               (neNf2_ren _ _ _ _ _ _ Hp w Hn) Ha Hb HkB (HGD D r0 w)). }
    assert (N3 : forall n m D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), rel k -> neNf2 G n m A -> rel kB ->
               neNf2 D (tapp kB (ren r0 n) a) (tapp kB (ren r0 m) a) (codT Gc r0 a)).
    { intros n m D r0 w a h Hk Hn HkB. destruct (proj1 (proj2 (proj2 (IF D r0 w))) a h) as [va Ha].
      exact (neNf2_app _ (wren_haspred _ _ _ _ w Hp) _ _ _ _ _ _ _ _ _ _ _ Hk (redTy_ren2 _ _ _ _ _ _ r w)
               (neNf2_ren _ _ _ _ _ _ Hp w Hn) Ha Ha HkB (HGD D r0 w)). }
    assert (Eok : elimOk A k (tapp kB) Gc kB (evar F kA :: G) S (tvar 0))
      by (exact (elimOk_pi _ _ _ Hp Hk0 _ _ _ _ _ _ _ r w1 (var0_typ _ _ _ Hw HF))).
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros n Hn Nn Hnf. apply funTm_ne2; first [assumption | intros; apply ne_app2; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. apply funTmEq_ne2; first [assumption | intros; apply ne_app2; assumption].
    - intros f (Hf & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & Happ & _). pose proof (Happ _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (IG _ _ w1 _ h0))) _ Ha) as [vb Hvb]. rewrite inst1_upS_var0 in Hvb.
      exists (tlam kB tstar vb). eapply nfE_pi; [exact Hk | exact Hf | exact r | exact Hvb].
    - intros f g (Hf & Hg & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; first [exact (proj1 Hf) | exact (proj1 Hg) | exact Hk]].
      pose proof (Hr Hk _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (proj2 (IG _ _ w1 _ h0)))) _ _ Ha) as (vb & Hvb & Hvb'). rewrite !inst1_upS_var0 in Hvb. rewrite !inst1_upS_var0 in Hvb'.
      exists (tlam kB tstar vb). split; (eapply nfE_pi; [exact Hk | first [exact (proj1 Hf) | exact (proj1 Hg)] | exact r | eassumption]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid)) as [vF HvF]. rewrite ren_id in HvF.
      destruct (Esc2_code _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0)) as [vB HvB]. rewrite inst1_upS_var0 in HvB.
      exists (tpi kA kB F Gc), (tpi kA kB vF vB). split; [exact r | apply nfcE_pi; assumption].
    - intros B (_ & F' & G' & RB & H1 & H2) _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid) (H1 _ _ wid)) as (vF & HvF & HvF'). rewrite !ren_id in HvF. rewrite !ren_id in HvF'.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0) (H2 _ _ w1 _ h0)) as (vB & HvB & HvB').
      rewrite !inst1_upS_var0 in HvB. rewrite !inst1_upS_var0 in HvB'.
      pose proof (LR_pEq2 _ _ _ _ _ _ _ (XF _ _ wid) (H1 _ _ wid)) as EF. rewrite !ren_id in EF.
      exists (tpi kA kB F Gc), (tpi kA kB F' G'), (tpi kA kB vF vB). splits2; [exact r | exact RB | apply nfcE_pi; assumption |].
      apply nfcE_pi; [exact HvF'|]. eapply nfE_ctx; [exact Hp | exact HvB' | exact (proj2 (e_tyeq_isty _ _ _ _ Hp EF)) | apply tyeq_sym; exact EF].
  Qed.

  Lemma esc_fall G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tfall kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), Esc2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       Esc2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    Esc2 G A k (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
                       (funTm G A k PF PG (tinst kB) Gc kB True)
                       (funTmEq G A k PF PG (tinst kB) Gc kB True)).
  Proof.
    intros Hw Hp Hk0 r HF HGc XF IF XG IG.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typ _ _ _ Hw HF) (ne_var_r 0) (var0_nf _ _ _ Hw HF)).
    pose proof (wren_id _ Hw) as wid.
    assert (HGD : forall D r0 (w : wren D r0 G), isty (evar (ren r0 F) kA :: D) (ren (upr r0) Gc) kB)
      by (intros D r0 w; exact (ren_isty _ _ _ _ _ HGc (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF w) w))).
    assert (N1 : forall n D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), rel k -> neNf G n A -> rel kB ->
               neNf D (tinst kB (ren r0 n) a) (codT Gc r0 a)).
    { intros n D r0 w a h Hk Hn HkB.
      exact (neNf_inst _ (wren_haspred _ _ _ _ w Hp) _ _ _ _ _ _ _ _ Hk (redTy_ren2 _ _ _ _ _ _ r w)
               (neNf_ren _ _ _ _ _ Hp w Hn) (LR_pTm2 _ _ _ _ _ _ _ (XF D r0 w) h) HkB). }
    assert (N2 : forall n m D r0 (w : wren D r0 G) a b (h : pTm (PF D r0 w) a),
               pTm (PF D r0 w) b ->
               (True \/ pTmEq (PF D r0 w) a b) -> rel k -> neNf2 G n m A -> rel kB ->
               neNf2 D (tinst kB (ren r0 n) a) (tinst kB (ren r0 m) b) (codT Gc r0 a)).
    { intros n m D r0 w a b h hb _ Hk Hn HkB.
      exact (neNf2_inst _ (wren_haspred _ _ _ _ w Hp) _ _ _ _ _ _ _ _ _ _ Hk (redTy_ren2 _ _ _ _ _ _ r w)
               (neNf2_ren _ _ _ _ _ _ Hp w Hn)
               (LR_pTm2 _ _ _ _ _ _ _ (XF D r0 w) h) (LR_pTm2 _ _ _ _ _ _ _ (XF D r0 w) hb) HkB (HGD D r0 w)). }
    assert (N3 : forall n m D r0 (w : wren D r0 G) a (h : pTm (PF D r0 w) a), rel k -> neNf2 G n m A ->
               rel kB -> neNf2 D (tinst kB (ren r0 n) a) (tinst kB (ren r0 m) a) (codT Gc r0 a))
      by (intros n m D r0 w a h Hk Hn HkB; exact (N2 n m D r0 w a a h h (or_introl I) Hk Hn HkB)).
    assert (Eok : elimOk A k (tinst kB) Gc kB (evar F kA :: G) S (tvar 0))
      by (exact (elimOk_fall _ _ _ Hp Hk0 _ _ _ _ _ _ _ r w1 (var0_typ _ _ _ Hw HF))).
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros n Hn Nn Hnf. apply funTm_ne2; first [assumption | intros; apply ne_inst2; assumption].
    - intros n m Hn Hm Nn Nm Hnm Hnf. apply funTmEq_ne2; first [assumption | intros; apply ne_inst2; assumption].
    - intros f (Hf & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & Happ & _). pose proof (Happ _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (IG _ _ w1 _ h0))) _ Ha) as [vb Hvb]. rewrite inst1_upS_var0 in Hvb.
      exists (tLam kA kB tstar vb). eapply nfE_fall; [exact Hk | exact Hf | exact r | exact Hvb].
    - intros f g (Hf & Hg & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; first [exact (proj1 Hf) | exact (proj1 Hg) | exact Hk]].
      pose proof (Hr Hk _ _ w1 _ h0 Eok) as Ha.
      destruct (proj1 (proj2 (proj2 (proj2 (IG _ _ w1 _ h0)))) _ _ Ha) as (vb & Hvb & Hvb'). rewrite !inst1_upS_var0 in Hvb. rewrite !inst1_upS_var0 in Hvb'.
      exists (tLam kA kB tstar vb). split; (eapply nfE_fall; [exact Hk | first [exact (proj1 Hf) | exact (proj1 Hg)] | exact r | eassumption]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid)) as [vF HvF]. rewrite ren_id in HvF.
      destruct (Esc2_code _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0)) as [vB HvB]. rewrite inst1_upS_var0 in HvB.
      exists (tfall kA kB F Gc), (tfall kA kB vF vB). split; [exact r | apply nfcE_fall; assumption].
    - intros B (_ & F' & G' & RB & H1 & H2) _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid) (H1 _ _ wid)) as (vF & HvF & HvF'). rewrite !ren_id in HvF. rewrite !ren_id in HvF'.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0) (H2 _ _ w1 _ h0)) as (vB & HvB & HvB').
      rewrite !inst1_upS_var0 in HvB. rewrite !inst1_upS_var0 in HvB'.
      pose proof (LR_pEq2 _ _ _ _ _ _ _ (XF _ _ wid) (H1 _ _ wid)) as EF. rewrite !ren_id in EF.
      exists (tfall kA kB F Gc), (tfall kA kB F' G'), (tfall kA kB vF vB). splits2; [exact r | exact RB | apply nfcE_fall; assumption |].
      apply nfcE_fall; [exact HvF'|]. eapply nfE_ctx; [exact Hp | exact HvB' | exact (proj2 (e_tyeq_isty _ _ _ _ Hp EF)) | apply tyeq_sym; exact EF].
  Qed.

  Lemma esc_exists G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (texists kA kB F Gc) k ->
    isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), Esc2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       Esc2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    Esc2 G A k (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
                       (exTm2 G A k PF PG kA kB) (exTmEq2 G A k PF PG kA kB)).
  Proof.
    intros Hw Hp Hk0 r HF HGc XF IF XG IG p.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typ _ _ _ Hw HF) (ne_var_r 0) (var0_nf _ _ _ Hw HF)).
    pose proof (wren_id _ Hw) as wid.
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. exists nt.
      split; [apply redTm_refl2; exact Hn | right; split; [exact Nn | exact (Hnf Hk)]].
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk.
      exists nt, mt. splits2; try (apply redTm_refl2; assumption). right; splits2; [exact Nn | exact Nm | exact (Hnf Hk)].
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & Rw & [(a & u & -> & W) | [Nw (v & T & kn & Hv & Hkn & Hc)]]).
      + destruct (W _ _ wid) as [ha hu].
        destruct (proj1 (proj2 (proj2 (IG _ _ wid _ ha))) _ hu) as [vu Hvu].
        pose proof (LR_pTm2 _ _ _ _ _ _ _ (XF _ _ wid) ha) as Ta.
        rewrite ?ren_id, ?ren_upr_id' in Hvu. rewrite ?ren_id in Ta.
        exists (tpack kA kB tstar vu). eapply nfE_pack; [exact Hk | exact r | exact Rw | exact Ta | exact Hvu].
      + exists v. eapply nfE_ne; [exact Hk | exact r | apply neData_exists | eassumption ..].
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & wu & Rt & Ru & [(a & x & b & y & -> & -> & W) |
                                                 [Nt [Nu (v & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2)]]]).
      + destruct (W _ _ wid) as [ha [hb (hx & hy & Exy)]].
        destruct (proj1 (proj2 (proj2 (proj2 (IG _ _ wid _ ha)))) _ _ Exy) as (vu & Hx & Hy).
        pose proof (LR_pTm2 _ _ _ _ _ _ _ (XF _ _ wid) ha) as Ta.
        pose proof (LR_pTm2 _ _ _ _ _ _ _ (XF _ _ wid) hb) as Tb.
        pose proof (LR_pEq2 _ _ _ _ _ _ _ (XG _ _ wid _ ha) (p _ _ wid _ _ ha hb)) as EB.
        rewrite ?ren_id, ?ren_upr_id' in Hx, Hy, EB. rewrite ?ren_id in Ta, Tb.
        exists (tpack kA kB tstar vu). split; [eapply nfE_pack; [exact Hk | exact r | exact Rt | exact Ta | exact Hx]|].
        eapply nfE_pack; [exact Hk | exact r | exact Ru | exact Tb | exact (nfE_conv _ _ _ _ _ _ Hy Hp EB)].
      + exists v. split; (eapply nfE_ne; [exact Hk | exact r | apply neData_exists | eassumption ..]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid)) as [vF HvF]. rewrite ren_id in HvF.
      destruct (Esc2_code _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0)) as [vB HvB]. rewrite inst1_upS_var0 in HvB.
      exists (texists kA kB F Gc), (texists kA kB vF vB). split; [exact r | apply nfcE_exists; assumption].
    - intros B (_ & F' & G' & RB & H1 & H2) _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid) (H1 _ _ wid)) as (vF & HvF & HvF'). rewrite !ren_id in HvF. rewrite !ren_id in HvF'.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0) (H2 _ _ w1 _ h0)) as (vB & HvB & HvB').
      rewrite !inst1_upS_var0 in HvB. rewrite !inst1_upS_var0 in HvB'.
      pose proof (LR_pEq2 _ _ _ _ _ _ _ (XF _ _ wid) (H1 _ _ wid)) as EF. rewrite !ren_id in EF.
      exists (texists kA kB F Gc), (texists kA kB F' G'), (texists kA kB vF vB). splits2; [exact r | exact RB | apply nfcE_exists; assumption |].
      apply nfcE_exists; [exact HvF'|]. eapply nfE_ctx; [exact Hp | exact HvB' | exact (proj2 (e_tyeq_isty _ _ _ _ Hp EF)) | apply tyeq_sym; exact EF].
  Qed.

  Lemma esc_sig G A k kA kB F Gc PF PG : wf G -> haspred G Pe -> notP k -> redTy G A (tsig kA kB F Gc) k ->
    kle (ksig kA kB) k -> isty G F kA -> isty (evar F kA :: G) Gc kB ->
    (forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), Esc2 D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), Esc2 D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    Esc2 G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
                       (sigTm G A k PF PG Gc kB kA F) (sigTmEq G A k PF PG Gc kB kA F)).
  Proof.
    intros Hw Hp Hk0 r k0 HF HGc XF IF XG IG p.
    pose proof (wf_var _ _ _ Hw HF) as Hw1. pose (w1 := wren_wk1 _ _ _ Hw1).
    pose (h0 := proj1 (IF _ _ w1) (tvar 0) (var0_typ _ _ _ Hw HF) (ne_var_r 0) (var0_nf _ _ _ Hw HF)).
    pose proof (wren_id _ Hw) as wid.
    assert (HGD : forall D r0 (w : wren D r0 G), isty (evar (ren r0 F) kA :: D) (ren (upr r0) Gc) kB)
      by (intros D r0 w; exact (ren_isty _ _ _ _ _ HGc (wren_up_isty _ _ _ _ _ (ren_isty _ _ _ _ _ HF w) w))).
    assert (Pok : projOk G A k PF Gc kB kA F G (fun n => n) wid) by (apply projOk_sig; assumption).
    (* reflection of one neutral pair *)
    assert (RT : forall nt, typ G nt A k -> neutral phe nt -> (rel k -> neNf G nt A) -> sigTm G A k PF PG Gc kB kA F nt).
    { intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
      intros D0 r0 w0 (H1 & H2 & H3 & H4). pose proof (wren_haspred _ _ _ _ w0 Hp) as HpD.
      pose proof (redTy_ren2 _ _ _ _ _ _ r w0) as RD. pose proof (neNf_ren _ _ _ _ _ Hp w0 (Hnf Hk)) as HnD.
      assert (Hf : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
      pose proof (proj1 (IF D0 r0 w0) _ Hf (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nn))
                    (fun HkA => neNf_fst _ HpD _ _ _ _ _ _ _ Hk RD HnD HkA)) as hf.
      exists hf. apply (proj1 (IG D0 r0 w0 _ hf)).
      - apply H3; [eapply ren_typ; eassumption | exact hf].
      - apply ne_snd2, ren_neutral, Nn.
      - intros HkB. exact (neNf_snd _ HpD _ _ _ _ _ _ _ Hk RD HnD HkB). }
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - exact RT.
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. split; [|split; [|split; [exact Hnm|]]].
      + apply RT; [assumption | assumption | intros Hk; exact (neNf2_l _ _ _ _ (Hnf Hk))].
      + apply RT; [assumption | assumption | intros Hk; exact (neNf2_r _ _ _ _ (Hnf Hk))].
      + intros Hk D0 r0 w0 (H1 & H2 & H3 & H4). pose proof (wren_haspred _ _ _ _ w0 Hp) as HpD.
        pose proof (redTy_ren2 _ _ _ _ _ _ r w0) as RD. pose proof (neNf2_ren _ _ _ _ _ _ Hp w0 (Hnf Hk)) as HnD.
        assert (Hfn : typ D0 (tfst kA kB (ren r0 nt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        assert (Hfm : typ D0 (tfst kA kB (ren r0 mt)) (ren r0 F) kA) by (apply H1; eapply ren_typ; eassumption).
        assert (Efst : tmeq D0 (tfst kA kB (ren r0 nt)) (tfst kA kB (ren r0 mt)) (ren r0 F) kA)
          by (apply H2; eapply ren_tmeq; eassumption).
        pose proof (proj1 (IF D0 r0 w0) _ Hfm (ne_fst2 _ _ _ (ren_neutral _ r0 _ Nm))
                      (fun HkA => neNf2_r _ _ _ _ (neNf2_fst _ HpD _ _ _ _ _ _ _ _ Hk RD HnD HkA))) as hm.
        assert (Heq : pTmEq (PF D0 r0 w0) (tfst kA kB (ren r0 nt)) (tfst kA kB (ren r0 mt))).
        { apply (proj1 (proj2 (IF D0 r0 w0))); try assumption; try (apply ne_fst2, ren_neutral; assumption).
          intros HkA. exact (neNf2_fst _ HpD _ _ _ _ _ _ _ _ Hk RD HnD HkA). }
        split; [exact Heq|]. intros hh.
        apply (proj1 (proj2 (IG D0 r0 w0 _ hh))).
        * apply H3; [eapply ren_typ; eassumption | exact hh].
        * eapply ty_conv; [apply H3; [eapply ren_typ; eassumption | exact hm] |].
          apply tyeq_sym. eapply LR_pEq2; [apply XG | apply (p D0 r0 w0 _ _ hh hm Heq)].
        * apply ne_snd2, ren_neutral, Nn.
        * apply ne_snd2, ren_neutral, Nm.
        * apply H4; [eapply ren_tmeq; eassumption | exact hh].
        * intros HkB. exact (neNf2_snd _ HpD _ _ _ _ _ _ _ _ Hk RD HnD HkB (HGD D0 r0 w0) Efst).
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & Hc). destruct (Hc _ _ wid Pok) as [hf Hs].
      destruct (proj1 (proj2 (proj2 (IF _ _ wid))) _ hf) as [v1 Hv1].
      destruct (proj1 (proj2 (proj2 (IG _ _ wid _ hf))) _ Hs) as [v2 Hv2].
      rewrite !ren_id in Hv1. rewrite ren_upr_id' in Hv2. rewrite !ren_id in Hv2.
      exists (tpair kA kB v1 v2). eapply nfE_sig; [exact Hk | exact Ht | exact r | exact Hv1 | exact Hv2].
    - intros t u (St & Su & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; first [exact (proj1 St) | exact (proj1 Su) | exact Hk]].
      destruct (Hr Hk _ _ wid Pok) as [Hfst Hsnd]. destruct (proj2 St Hk) as (_ & Hc).
      destruct (Hc _ _ wid Pok) as [hf _].
      destruct (proj1 (proj2 (proj2 (proj2 (IF _ _ wid)))) _ _ Hfst) as (v1 & Hv1 & Hv1').
      destruct (proj1 (proj2 (proj2 (proj2 (IG _ _ wid _ hf)))) _ _ (Hsnd hf)) as (v2 & Hv2 & Hv2').
      pose proof (LR_pTmEq2 _ _ _ _ _ _ _ _ (XF _ _ wid) Hfst) as Ef.
      rewrite !ren_id in Hv1. rewrite !ren_id in Hv1'. rewrite !ren_id in Ef. rewrite !ren_upr_id' in Hv2. rewrite !ren_upr_id' in Hv2'. rewrite !ren_id in Hv2. rewrite !ren_id in Hv2'.
      exists (tpair kA kB v1 v2). split; [eapply nfE_sig; [exact Hk | exact (proj1 St) | exact r | exact Hv1 | exact Hv2]|].
      eapply nfE_sig; [exact Hk | exact (proj1 Su) | exact r | exact Hv1' |].
      exact (nfE_conv _ _ _ _ _ _ Hv2' Hp (inst_tyeq _ _ _ _ _ _ _ _ Hp (tyeq_refl' _ _ _ HGc) Ef)).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid)) as [vF HvF]. rewrite ren_id in HvF.
      destruct (Esc2_code _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0)) as [vB HvB]. rewrite inst1_upS_var0 in HvB.
      exists (tsig kA kB F Gc), (tsig kA kB vF vB). split; [exact r | apply nfcE_sig; assumption].
    - intros B (_ & F' & G' & RB & H1 & H2) _.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XF _ _ wid) (IF _ _ wid) (H1 _ _ wid)) as (vF & HvF & HvF'). rewrite !ren_id in HvF. rewrite !ren_id in HvF'.
      destruct (Esc2_code2 _ _ _ _ _ _ _ (XG _ _ w1 _ h0) (IG _ _ w1 _ h0) (H2 _ _ w1 _ h0)) as (vB & HvB & HvB').
      rewrite !inst1_upS_var0 in HvB. rewrite !inst1_upS_var0 in HvB'.
      pose proof (LR_pEq2 _ _ _ _ _ _ _ (XF _ _ wid) (H1 _ _ wid)) as EF. rewrite !ren_id in EF.
      exists (tsig kA kB F Gc), (tsig kA kB F' G'), (tsig kA kB vF vB). splits2; [exact r | exact RB | apply nfcE_sig; assumption |].
      apply nfcE_sig; [exact HvF'|]. eapply nfE_ctx; [exact Hp | exact HvB' | exact (proj2 (e_tyeq_isty _ _ _ _ Hp EF)) | apply tyeq_sym; exact EF].
  Qed.

  Lemma esc_flat G A k k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tflat k0 A0) k -> kle k0 k ->
    LR2 l rec (elock Mflat :: G) A0 k0 PA -> Esc2 (elock Mflat :: G) A0 k0 PA ->
    Esc2 G A k (flatPack2 G A k PA k0 A0).
  Proof.
    intros w h n r k1 X IH. cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. exists nt.
      split; [apply redTm_refl2; exact Hn | right; split; [exact Nn | exact (Hnf Hk)]].
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk. exists nt, mt.
      splits2; try (apply redTm_refl2; assumption). right; splits2; [exact Nn | exact Nm | exact (Hnf Hk)].
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & Rw & [[a [-> Ha]] | [Nw (v & T & kn & Hv & Hkn & Hc)]]).
      + destruct (proj1 (proj2 (proj2 IH)) _ Ha) as [va Hva]. exists (tfint va). eapply nfE_fint; eassumption.
      + exists v. eapply nfE_ne; [exact Hk | exact r | apply neData_flat | eassumption ..].
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (wt & wu & Rt & Ru & [[a [a' [-> [-> Ha]]]] |
                                                 [Nt [Nu (v & T & kn & T2 & kn2 & Hv & Hkn & Hc & Hv2 & Hkn2 & Hc2)]]]).
      + destruct (proj1 (proj2 (proj2 (proj2 IH))) _ _ Ha) as (va & Hva & Hva').
        exists (tfint va). split; eapply nfE_fint; eassumption.
      + exists v. split; (eapply nfE_ne; [exact Hk | exact r | apply neData_flat | eassumption ..]).
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X IH) as [vA HvA].
      exists (tflat k0 A0), (tflat k0 vA). split; [exact r | apply nfcE_flat; exact HvA].
    - intros B (_ & A0' & RB & HE) _. destruct (Esc2_code2 _ _ _ _ _ _ _ X IH HE) as (vA & HvA & HvA').
      exists (tflat k0 A0), (tflat k0 A0'), (tflat k0 vA). splits2; [exact r | exact RB | apply nfcE_flat; assumption ..].
  Qed.

  Lemma esc_sharp G A k k0 A0 PA : wf G -> haspred G Pe -> notP k -> redTy G A (tsharp k0 A0) k -> kle k0 k ->
    LR2 l rec G A0 k0 PA -> Esc2 G A0 k0 PA -> Esc2 G A k (sharpPack G A k PA k0 A0).
  Proof.
    intros w h n r k1 X IH. pose proof (proj2 (proj2 (LR_wf2 _ _ _ _ _ _ X))) as HA0.
    cbn. split; [|split; [|split; [|split; [|split]]]].
    - intros nt Hn Nn Hnf. split; [exact Hn|]. intros Hk. split; [apply wnf_ne2; assumption|].
      apply (proj1 IH); [exact (sel_typ_e _ _ _ _ _ _ h Hn r k1 HA0) | apply ne_sel; exact Nn |].
      intros Hk0. exact (neNf_sel _ h _ _ _ _ _ Hk r (Hnf Hk) Hk0).
    - intros nt mt Hn Hm Nn Nm Hnm Hnf. cbn. split; [assumption | split; [assumption | split; [assumption |]]]. intros Hk.
      split; [apply wnf_ne2; assumption|]. split; [apply wnf_ne2; assumption|].
      apply (proj1 (proj2 IH)); try (apply ne_sel; assumption);
        try (eapply sel_typ_e; eassumption).
      + exact (sel_tmeq_e _ _ _ _ _ _ _ h Hnm r k1 HA0).
      + intros Hk0. exact (neNf2_sel _ h _ _ _ _ _ _ Hk r (Hnf Hk) Hk0).
    - intros t (Ht & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & Hu). destruct (proj1 (proj2 (proj2 IH)) _ Hu) as [vu Hvu].
      exists (tsint vu). eapply nfE_sharp; eassumption.
    - intros t u (Ht & Hu & _ & Hr). destruct (rel_dec k) as [Hk|Hk]; [|exists tstar; split; apply nfE_irr; assumption].
      destruct (Hr Hk) as (_ & _ & Hun). destruct (proj1 (proj2 (proj2 (proj2 IH))) _ _ Hun) as (vu & Hvt & Hvu).
      exists (tsint vu). split; eapply nfE_sharp; eassumption.
    - intros _. destruct (Esc2_code _ _ _ _ _ _ X IH) as [vA HvA].
      exists (tsharp k0 A0), (tsharp k0 vA). split; [exact r | apply nfcE_sharp; exact HvA].
    - intros B (_ & A0' & RB & HE) _. destruct (Esc2_code2 _ _ _ _ _ _ _ X IH HE) as (vA & HvA & HvA').
      exists (tsharp k0 A0), (tsharp k0 A0'), (tsharp k0 vA). splits2; [exact r | exact RB | apply nfcE_sharp; assumption ..].
  Qed.

  Theorem LR_esc2 G A k P : LR2 l rec G A k P -> Esc2 G A k P.
  Proof.
    induction 1.
    - apply esc_prop; assumption.
    - apply esc_U; assumption.
    - apply esc_ne; assumption.
    - apply esc_unit; assumption.
    - eapply esc_pi; eassumption.
    - eapply esc_fall; try eassumption; exact i1.
    - eapply esc_exists; try eassumption; exact i1.
    - eapply esc_sig; eassumption.
    - eapply esc_sum; eassumption.
    - eapply esc_id; eassumption.
    - eapply esc_open; eassumption.
    - eapply esc_closed; eassumption.
    - eapply esc_flat; eassumption.
    - eapply esc_sharp; eassumption.
    - eapply Esc2_conv; eassumption.
  Qed.
End Reflect.

Theorem LRl_esc2 l : forall G A k P, LRl2 l G A k P -> Esc2 G A k P.
Proof.
  induction l as [|l IH]; cbn; intros G A k P X.
  - apply (LR_esc2 0 (fun _ _ _ _ => False)); [intros; lia | intros; contradiction | exact X].
  - apply (LR_esc2 (S l) (LRl2 l)); [ | | exact X].
    + intros G0 X0 k0 _ Hw Hp HX NX Hnf. destruct l; cbn; apply LR_ne_ty2; assumption.
    + intros G0 X0 k0 P0 X1 Hk. pose proof (IH _ _ _ _ X1) as E. split.
      * exact (proj1 (proj2 (proj2 (proj2 (proj2 E)))) Hk).
      * intros Y HY. exact (proj2 (proj2 (proj2 (proj2 (proj2 E)))) Y HY Hk).
Qed.

(** ** Corollaries *)

Section Cor.
  Variables (l : nat) (G : ctx) (A : tm) (k : kind) (P : Pack) (X : LRl2 l G A k P).

  Lemma LRl_reflect_tm2 n : typ G n A k -> neutral phe n -> (rel k -> neNf G n A) -> pTm P n.
  Proof. exact (proj1 (LRl_esc2 _ _ _ _ _ X) n). Qed.

  Lemma LRl_reflect_eq2 n m : typ G n A k -> typ G m A k -> neutral phe n -> neutral phe m -> tmeq G n m A k ->
    (rel k -> neNf2 G n m A) -> pTmEq P n m.
  Proof. exact (proj1 (proj2 (LRl_esc2 _ _ _ _ _ X)) n m). Qed.

  Lemma LRl_esc_tm2 t : pTm P t -> exists v, nfE G t A k v.
  Proof. exact (proj1 (proj2 (proj2 (LRl_esc2 _ _ _ _ _ X))) t). Qed.

  Lemma LRl_esc_eq2 t u : pTmEq P t u -> exists v, nfE G t A k v /\ nfE G u A k v.
  Proof. exact (proj1 (proj2 (proj2 (proj2 (LRl_esc2 _ _ _ _ _ X)))) t u). Qed.

  Lemma LRl_esc_ty2 : notP k -> TyNf G A k.
  Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (LRl_esc2 _ _ _ _ _ X)))))). Qed.

  Lemma LRl_esc_tyeq2 B : pEq P B -> notP k -> TyNf2 G A B k.
  Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (LRl_esc2 _ _ _ _ _ X))))) B). Qed.

  Lemma LRl_code2 : codeNf G A k.
  Proof. pose proof (LRl_esc2 _ _ _ _ _ X) as E. destruct l; cbn in X; exact (Esc2_code _ _ _ _ _ _ X E). Qed.

  Lemma LRl_code_eq2 B : pEq P B -> codeNf2 G A B k.
  Proof. pose proof (LRl_esc2 _ _ _ _ _ X) as E. destruct l; cbn in X; exact (Esc2_code2 _ _ _ _ _ _ _ X E). Qed.
End Cor.

(** A variable has a neutral normal form. *)
Lemma var_nf G x T k A : wf G -> lookup G x T k -> rel k -> tyeq G T A k -> neNf G (tvar x) A.
Proof.
  intros Hw Hl Hk E. exists (tvar x), T, k. split; [exact (nfneE_var _ _ _ _ Hw Hl)|].
  split; [exact Hk | exact (tyeqc_rel _ _ _ _ Hk E)].
Qed.
