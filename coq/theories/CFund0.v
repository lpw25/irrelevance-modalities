(** * Layer C, fundamental lemma: structural rules. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReReflect NValid NFund0 NFund1 NFundMain CTy CNf CNfDet CNfAux CNfRen CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect
  CLRPack CLRAnti CInv CValid.

Ltac vstartC := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Equality structure *)

Lemma VTyEqC_sym G A B k : VTyEqC G A B k -> VTyEqC G B A k.
Proof.
  intros VA. vstartC. destruct (VA D s' s Hw Hp (VSubC_sym _ _ _ _ V)) as (v & H1 & H2).
  exists v. split; assumption.
Qed.

Lemma VTyEqC_trans G A B C k : VTyEqC G A B k -> VTyEqC G B C k -> VTyEqC G A C k.
Proof.
  intros V1 V2. vstartC. destruct (V1 D s s' Hw Hp V) as (v1 & H1 & H2).
  destruct (V2 D s' s' Hw Hp (VSubC_refl_r _ _ _ _ V)) as (v2 & H3 & H4).
  rewrite (nfT_det _ _ _ _ _ _ H2 H3 (samecls_refl _)) in H1. exists v2. split; assumption.
Qed.

Lemma VTyEqC_refl_l G A B k : VTyEqC G A B k -> VTyC G A k.
Proof. intros V. exact (VTyEqC_trans _ _ _ _ _ V (VTyEqC_sym _ _ _ _ V)). Qed.

Lemma VTyEqC_refl_r G A B k : VTyEqC G A B k -> VTyC G B k.
Proof. intros V. exact (VTyEqC_trans _ _ _ _ _ (VTyEqC_sym _ _ _ _ V) V). Qed.

Lemma VTmEqC_sym G t u A k : VTmEqC G t u A k -> VTmEqC G u t A k.
Proof.
  intros Vt. vstartC. destruct (Vt D s' s Hw Hp (VSubC_sym _ _ _ _ V)) as [P (X & E & H)].
  destruct (Vt D s s' Hw Hp V) as [Q (Y & E' & _)].
  pose proof (LRC_conv _ _ _ _ _ _ X Y E) as PQ.
  exists Q. split; [exact Y|]. split; [exact E'|].
  apply (LRC_tmsym _ _ _ _ _ _ Y). apply (PE_tmeq1 _ _ _ _ PQ). exact H.
Qed.

Lemma VTmEqC_trans G t u v A k : VTmEqC G t u A k -> VTmEqC G u v A k -> VTmEqC G t v A k.
Proof.
  intros V1 V2. vstartC. destruct (V1 D s s' Hw Hp V) as [P (X & E & H1)].
  destruct (V1 D s' s' Hw Hp (VSubC_refl_r _ _ _ _ V)) as [P' (X' & _ & _)].
  pose proof (VTmEqC_at _ _ _ _ _ _ _ _ _ V2 Hw Hp (VSubC_refl_r _ _ _ _ V) X') as H2.
  pose proof (LRC_conv _ _ _ _ _ _ X X' E) as PP'.
  exists P. split; [exact X|]. split; [exact E|].
  apply (LRC_tmtrans _ _ _ _ _ _ _ X H1). apply (PE_tmeq2 _ _ _ _ PP'). exact H2.
Qed.

Lemma VTmEqC_refl_l G t u A k : VTmEqC G t u A k -> VTmC G t A k.
Proof. intros V. exact (VTmEqC_trans _ _ _ _ _ _ V (VTmEqC_sym _ _ _ _ _ V)). Qed.

Lemma VTmEqC_refl_r G t u A k : VTmEqC G t u A k -> VTmC G u A k.
Proof. intros V. exact (VTmEqC_trans _ _ _ _ _ _ (VTmEqC_sym _ _ _ _ _ V) V). Qed.

(** ** Universes: codes have shapes *)

Lemma nfTK2_id G A B k : wf G -> nfTK2 G A B k -> exists v, nfT G A k v /\ nfT G B k v.
Proof. intros Hw H. destruct (H G _ (wren_id _ Hw)) as [v Hv]. rewrite !ren_id in Hv. exists v. exact Hv. Qed.

Lemma univC_pack D k P : wf D -> haspred D -> LRC D (tsort k) (usort k) P -> PackEq P (uPackC D (tsort k) (usort k) k).
Proof.
  intros Hw Hp X. exact (inv_UC _ _ _ _ X _ (notP_usort k) (redTy_refl _ _ _ (isty_usort _ k Hw))).
Qed.

Lemma f_tyeq_decodeC G A B k : VTmEqC G A B (tsort k) (usort k) -> VTyEqC G A B k.
Proof.
  intros VA. vstartC. destruct (VA D s s' Hw Hp V) as [P (X & _ & H)]. cbn in X.
  pose proof (proj1 (proj2 (proj2 (univC_pack _ _ _ Hw Hp X)) _ _) H) as (_ & _ & _ & _ & HS).
  exact (nfTK2_id _ _ _ _ Hw HS).
Qed.

Lemma f_decodeC G A k : VTmC G A (tsort k) (usort k) -> VTyC G A k.
Proof. exact (f_tyeq_decodeC G A A k). Qed.

(** ** Variables and conversion *)

Lemma f_varC G n A k : lookup G n A k -> VTmC G (tvar n) A k.
Proof.
  intros Hl. vstartC. destruct (VSubC_var _ _ _ _ _ _ _ V Hl) as [P (X & E & H)].
  exists P. cbn. split; [exact X | split; assumption].
Qed.

Lemma tyeq_r G A B k : tyeq G A B k -> tyeq G B B k.
Proof. intros E. exact (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ E) E). Qed.

Lemma tyeq_l G A B k : tyeq G A B k -> tyeq G A A k.
Proof. intros E. exact (tyeq_trans _ _ _ _ _ E (tyeq_sym _ _ _ _ E)). Qed.

(** The judgements a valid equality gives at a substitution. *)
Lemma VTmEqC_typ_l G t u A k D s s' : VTmEqC G t u A k -> wf D -> haspred D -> VSubC D s s' G ->
  typ D (subst s t) (subst s A) k.
Proof. intros Vt Hw Hp V. destruct (Vt D s s' Hw Hp V) as (P & X & _ & H). exact (LRC_pTmEq_l _ _ _ _ _ _ X H). Qed.

Lemma VTmEqC_typ_r G t u A k D s s' : VTmEqC G t u A k -> wf D -> haspred D -> VSubC D s s' G ->
  typ D (subst s' u) (subst s A) k.
Proof. intros Vt Hw Hp V. destruct (Vt D s s' Hw Hp V) as (P & X & _ & H). exact (LRC_pTmEq_r _ _ _ _ _ _ X H). Qed.

Lemma VTmEqC_tmeq G t u A k D s s' : VTmEqC G t u A k -> wf D -> haspred D -> VSubC D s s' G ->
  tmeq D (subst s t) (subst s' u) (subst s A) k.
Proof. intros Vt Hw Hp V. destruct (Vt D s s' Hw Hp V) as (P & X & _ & H). exact (LRC_pTmEq _ _ _ _ _ _ X H). Qed.

(** Moving along a type equality, at a pack. *)
Lemma tyeqC_move G A B k D s s' P : tyeq G A B k -> wf D -> haspred D -> VSubC D s s' G ->
  LRC D (subst s A) k P -> exists Q, LRC D (subst s B) k Q /\ pEq Q (subst s' B) /\ PackEq P Q.
Proof.
  intros E Hw Hp V X. destruct (tyeq_pack_c _ _ _ Hw Hp _ _ _ _ (tyeq_r _ _ _ _ E) V) as [? (Y & EQ)].
  eexists. split; [exact Y|]. split; [exact EQ|].
  apply (LRC_conv _ _ _ _ _ _ X Y). apply (LRC_pEq_complete _ _ _ _ X).
  exact (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ E (VSubC_refl_l _ _ _ _ V)).
Qed.

Lemma f_eq_convC G a b A B k : VTmEqC G a b A k -> tyeq G A B k -> VTmEqC G a b B k.
Proof.
  intros Vt E. vstartC. destruct (Vt D s s' Hw Hp V) as [P (X & _ & H)].
  destruct (tyeqC_move _ _ _ _ _ _ _ _ E Hw Hp V X) as [Q (Y & EQ & PQ)].
  exists Q. split; [exact Y|]. split; [exact EQ | exact (PE_tmeq1 _ _ _ _ PQ H)].
Qed.

Lemma f_ty_convC G a A B k : VTmC G a A k -> tyeq G A B k -> VTmC G a B k.
Proof. exact (f_eq_convC G a a A B k). Qed.

(** ** Weakening, restriction, discharge *)

Lemma f_tyeq_wkC G A B k C k' : VTyEqC G A B k -> VTyEqC (evar C k' :: G) (wk A) (wk B) k.
Proof. intros VA. vstartC. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_isty_wkC G A k B k' : VTyC G A k -> VTyC (evar B k' :: G) (wk A) k.
Proof. exact (fun V => f_tyeq_wkC G A A k B k' V). Qed.
Lemma f_eq_wkC G a b A k B k' : VTmEqC G a b A k -> VTmEqC (evar B k' :: G) (wk a) (wk b) (wk A) k.
Proof. intros VA. vstartC. destruct V as [V _]. rewrite !subst_wk1. exact (VA D _ _ Hw Hp V). Qed.
Lemma f_ty_wkC G t A k B k' : VTmC G t A k -> VTmC (evar B k' :: G) (wk t) (wk A) k.
Proof. exact (f_eq_wkC G t t A k B k'). Qed.

Lemma f_tyeq_wkrC G A B k : VTyEqC G A B k -> VTyEqC (erestr :: G) A B k.
Proof. intros VA. vstartC. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_isty_wkrC G A k : VTyC G A k -> VTyC (erestr :: G) A k.
Proof. exact (f_tyeq_wkrC G A A k). Qed.
Lemma f_eq_wkrC G a b A k : VTmEqC G a b A k -> VTmEqC (erestr :: G) a b A k.
Proof. intros VA. vstartC. exact (VA D _ _ Hw Hp (proj1 V)). Qed.
Lemma f_ty_wkrC G t A k : VTmC G t A k -> VTmC (erestr :: G) t A k.
Proof. exact (f_eq_wkrC G t t A k). Qed.

Lemma f_tyeq_dischargeC G A B k : haspred G -> VTyEqC (erestr :: G) A B k -> VTyEqC G A B k.
Proof. intros HP VA. vstartC. exact (VA D _ _ Hw Hp (conj V (VSubC_haspred _ _ _ _ V HP))). Qed.
Lemma f_isty_dischargeC G A k : haspred G -> VTyC (erestr :: G) A k -> VTyC G A k.
Proof. exact (f_tyeq_dischargeC G A A k). Qed.
Lemma f_eq_dischargeC G a b A k : haspred G -> VTmEqC (erestr :: G) a b A k -> VTmEqC G a b A k.
Proof. intros HP VA. vstartC. exact (VA D _ _ Hw Hp (conj V (VSubC_haspred _ _ _ _ V HP))). Qed.
Lemma f_ty_dischargeC G t A k : haspred G -> VTmC (erestr :: G) t A k -> VTmC G t A k.
Proof. exact (f_eq_dischargeC G t t A k). Qed.

Lemma f_eq_contractedC G a b A k : VTmEqC (erestr :: G) a b A k -> VTmEqC G a b A k.
Proof. intros VA. vstartC. exact (VA D _ _ Hw Hp (conj V Hp)). Qed.

(** ** Substitution *)

Lemma VSubC_inst D s s' G A k a : wf D -> haspred D -> VSubC D s s' G -> VTmC G a A k ->
  VSubC D (scons (subst s a) s) (scons (subst s' a) s') (evar A k :: G).
Proof.
  intros Hw Hp V Va. destruct (Va D s s' Hw Hp V) as [P (X & E & H)].
  eapply VSubC_ext; eassumption.
Qed.

Lemma f_tyeq_substC G A k B B' k' a : VTyEqC (evar A k :: G) B B' k' -> VTmC G a A k ->
  VTyEqC G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubC_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_isty_substC G A k B k' a : VTyC (evar A k :: G) B k' -> VTmC G a A k -> VTyC G (inst1 B a) k'.
Proof. exact (f_tyeq_substC G A k B B k' a). Qed.
Lemma f_eq_substC G A k t u B k' a : VTmEqC (evar A k :: G) t u B k' -> VTmC G a A k ->
  VTmEqC G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubC_inst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_substC G A k t B k' a : VTmC (evar A k :: G) t B k' -> VTmC G a A k ->
  VTmC G (inst1 t a) (inst1 B a) k'.
Proof. exact (f_eq_substC G A k t t B k' a). Qed.

(** ** Locks *)

(** A judgement behind a lock holds without it. *)
Lemma VTyEqC_unlock m G A B k : VTyEqC (elock m :: G) A B k -> VTyEqC G A B k.
Proof. intros VA. vstartC. exact (VA D s s' Hw Hp (VSubC_lock m _ _ _ _ V)). Qed.
Lemma VTmEqC_unlock m G t u A k : VTmEqC (elock m :: G) t u A k -> VTmEqC G t u A k.
Proof. intros VA. vstartC. exact (VA D s s' Hw Hp (VSubC_lock m _ _ _ _ V)). Qed.

(** Under a phase the locks are invisible to substitutions. *)
Lemma VTyEqC_unlock_restr m G A B k : VTyEqC (erestr :: elock m :: G) A B k -> VTyEqC (erestr :: G) A B k.
Proof. intros VA. vstartC. exact (VA D s s' Hw Hp (conj (VSubC_lock m _ _ _ _ (proj1 V)) (proj2 V))). Qed.
Lemma VTmEqC_unlock_restr m G t u A k : VTmEqC (erestr :: elock m :: G) t u A k -> VTmEqC (erestr :: G) t u A k.
Proof. intros VA. vstartC. exact (VA D s s' Hw Hp (conj (VSubC_lock m _ _ _ _ (proj1 V)) (proj2 V))). Qed.

(** ** Crisp substitution *)

Lemma VSubC_cinst D s s' G A k a : wf D -> haspred D -> VSubC D s s' G -> VTmC (elock Mflat :: G) a A k ->
  VSubC D (scons (subst s a) s) (scons (subst s' a) s') (ecrisp A k :: G).
Proof.
  intros Hw Hp V Va. destruct (Va D s s' Hw Hp (VSubC_lock Mflat _ _ _ _ V)) as [P (X & E & H)].
  eapply VSubC_cext; eassumption.
Qed.

Lemma f_tyeq_csubstC G A k B B' k' a : VTyEqC (ecrisp A k :: G) B B' k' -> VTmC (elock Mflat :: G) a A k ->
  VTyEqC G (inst1 B a) (inst1 B' a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubC_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_isty_csubstC G A k B k' a : VTyC (ecrisp A k :: G) B k' -> VTmC (elock Mflat :: G) a A k ->
  VTyC G (inst1 B a) k'.
Proof. exact (f_tyeq_csubstC G A k B B k' a). Qed.
Lemma f_eq_csubstC G A k t u B k' a : VTmEqC (ecrisp A k :: G) t u B k' -> VTmC (elock Mflat :: G) a A k ->
  VTmEqC G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Proof.
  intros VB Va. vstartC. rewrite !subst_inst1'. exact (VB D _ _ Hw Hp (VSubC_cinst _ _ _ _ _ _ _ Hw Hp V Va)).
Qed.
Lemma f_ty_csubstC G A k t B k' a : VTmC (ecrisp A k :: G) t B k' -> VTmC (elock Mflat :: G) a A k ->
  VTmC G (inst1 t a) (inst1 B a) k'.
Proof. exact (f_eq_csubstC G A k t t B k' a). Qed.

(** ** Proof irrelevance *)

Lemma f_prop_irrC G a b A : isty G A kP -> typ G a A kP -> typ G b A kP -> VTmEqC G a b A kP.
Proof.
  intros HA Ta Tb. vstartC.
  destruct (ty_pack_c _ _ _ Hw Hp _ _ _ HA V) as [? (X & E)].
  eexists. split; [exact X|]. split; [exact E|].
  pose proof (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Ta V)) as Ha.
  pose proof (proj1 (subst_typ_c _ _ _ Hw Hp _ _ _ _ Tb (VSubC_refl_r _ _ _ _ V))) as Hb.
  pose proof (ty_conv _ _ _ _ _ Hb (tyeq_sym _ _ _ _ (LRC_pEq _ _ _ _ _ X E))) as Hb'.
  apply (PE_tmeq2 _ _ _ _ (inv_propC _ _ _ _ X eq_refl)).
  cbn. unfold irrTmEq. split; [exact Ha|]. split; [exact Hb'|].
  exact (prop_irr _ _ _ _ Hp (proj2 (proj2 (LRC_wf _ _ _ _ X))) Ha Hb').
Qed.

(** ** Substitutions under binders *)

(** The general forms ask only [tyeq G F F kA] of the domain, which is what the
    decoding of a valid code provides; the [isty] forms are corollaries. *)

(** Extending a weakened substitution by reducibly equal terms. *)
Lemma VSubC_kripke_eq G F kA D s s' E r P a b : tyeq G F F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wren E r D -> LRC E (ren r (subst s F)) kA P -> pTmEq P a b ->
  VSubC E (scons a (fun n => ren r (s n))) (scons b (fun n => ren r (s' n))) (evar F kA :: G).
Proof.
  intros HF Hw Hp V w X H. pose proof (VSubC_wk _ _ _ _ _ _ w V) as VE.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
  rewrite ren_subst in X.
  pose proof (subst_tyeq_c _ _ _ HwE HpE _ _ _ _ HF VE) as EF.
  apply (VSubC_ext _ _ _ _ _ _ _ _ P VE X); [exact (LRC_pEq_complete _ _ _ _ X _ EF) | exact H].
Qed.

Lemma VSubC_kripke G F kA D s s' E r P a b : isty G F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wren E r D -> LRC E (ren r (subst s F)) kA P -> pTmEq P a b ->
  VSubC E (scons a (fun n => ren r (s n))) (scons b (fun n => ren r (s' n))) (evar F kA :: G).
Proof. intros HF. apply VSubC_kripke_eq. apply tyeq_refl. exact HF. Qed.

Lemma VSubC_kripke1 G F kA D s s' E r P a : isty G F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wren E r D -> LRC E (ren r (subst s F)) kA P -> pTm P a ->
  VSubC E (scons a (fun n => ren r (s n))) (scons a (fun n => ren r (s' n))) (evar F kA :: G).
Proof. intros HF Hw Hp V w X H. eapply VSubC_kripke; try eassumption. exact (LRC_tmrefl _ _ _ _ X _ H). Qed.

(** Extending a substitution under a binder, with the extended context. *)
Lemma VSubC_up_eq G F kA D s s' : tyeq G F F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wf (evar (subst s F) kA :: D) /\ VSubC (evar (subst s F) kA :: D) (ups s) (ups s') (evar F kA :: G).
Proof.
  intros HF Hw Hp V.
  pose proof (subst_tyeq_c _ _ _ Hw Hp _ _ _ _ HF (VSubC_refl_l _ _ _ _ V)) as EF.
  pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp EF)) as HFs.
  assert (Hw1 : wf (evar (subst s F) kA :: D)) by (constructor; assumption).
  split; [exact Hw1|].
  pose proof (wren_wk1 _ _ _ Hw1) as w.
  pose proof (wren_haspred _ _ _ w Hp) as Hp1.
  pose proof (packability_canon _ _ _ Hp1 (ren_isty _ _ _ _ _ HFs w)) as X.
  assert (H0 : pTm (canonC (evar (subst s F) kA :: D) (ren S (subst s F)) kA) (tvar 0))
    by (apply (LRC_var _ _ _ _ X); constructor).
  exact (VSubC_kripke_eq _ _ _ _ _ _ _ _ _ _ _ HF Hw Hp V w X (LRC_tmrefl _ _ _ _ X _ H0)).
Qed.

(** The context extension at a world. *)
Lemma wf_extC G F kA D s s' : isty G F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wf (evar (subst s F) kA :: D).
Proof. intros HF Hw Hp V. exact (proj1 (VSubC_up_eq _ _ _ _ _ _ (tyeq_refl _ _ _ HF) Hw Hp V)). Qed.

Lemma VSubC_up G F kA D s s' : isty G F kA -> wf D -> haspred D -> VSubC D s s' G ->
  VSubC (evar (subst s F) kA :: D) (ups s) (ups s') (evar F kA :: G).
Proof. intros HF Hw Hp V. exact (proj2 (VSubC_up_eq _ _ _ _ _ _ (tyeq_refl _ _ _ HF) Hw Hp V)). Qed.

(** ** Substitutions under crisp binders *)

Lemma VSubC_ckripke G F kA D s s' E r P a b : isty (elock Mflat :: G) F kA -> wf D -> haspred D ->
  VSubC D s s' G -> wren E r D -> LRC E (ren r (subst s F)) kA P -> pTmEq P a b ->
  VSubC E (scons a (fun n => ren r (s n))) (scons b (fun n => ren r (s' n))) (ecrisp F kA :: G).
Proof.
  intros HF Hw Hp V w X H. pose proof (VSubC_wk _ _ _ _ _ _ w V) as VE.
  pose proof (wren_wf _ _ _ w) as HwE. pose proof (wren_haspred _ _ _ w Hp) as HpE.
  rewrite ren_subst in X.
  pose proof (proj2 (subst_isty_c _ _ _ HwE HpE _ _ _ HF (VSubC_lock Mflat _ _ _ _ VE))) as EF.
  apply (VSubC_cext _ _ _ _ _ _ _ _ P VE X); [exact (LRC_pEq_complete _ _ _ _ X _ EF) | exact H].
Qed.

Lemma VSubC_ckripke1 G F kA D s s' E r P a : isty (elock Mflat :: G) F kA -> wf D -> haspred D ->
  VSubC D s s' G -> wren E r D -> LRC E (ren r (subst s F)) kA P -> pTm P a ->
  VSubC E (scons a (fun n => ren r (s n))) (scons a (fun n => ren r (s' n))) (ecrisp F kA :: G).
Proof. intros HF Hw Hp V w X H. eapply VSubC_ckripke; try eassumption. exact (LRC_tmrefl _ _ _ _ X _ H). Qed.

(** The crisp context extension at a world. *)
Lemma wf_cextC G F kA D s s' : isty (elock Mflat :: G) F kA -> wf D -> haspred D -> VSubC D s s' G ->
  wf (ecrisp (subst s F) kA :: D).
Proof.
  intros HF Hw Hp V. apply wf_crisp; [exact Hw|]. apply isty_flat_in; [exact Hp|].
  exact (proj1 (subst_isty_c _ _ _ Hw Hp _ _ _ HF (VSubC_lock Mflat _ _ _ _ V))).
Qed.

(** Extending a substitution under a crisp binder. *)
Lemma VSubC_cup G F kA D s s' : isty (elock Mflat :: G) F kA -> wf D -> haspred D -> VSubC D s s' G ->
  VSubC (ecrisp (subst s F) kA :: D) (ups s) (ups s') (ecrisp F kA :: G).
Proof.
  intros HF Hw Hp V. pose proof (wf_cextC _ _ _ _ _ _ HF Hw Hp V) as Hw1.
  pose proof (wren_wkc _ _ _ Hw1) as w.
  pose proof (wren_haspred _ _ _ w Hp) as Hp1.
  pose proof (packability_canon _ _ _ Hp1 (proj1 (subst_isty_c _ _ _ Hw1 Hp1 _ _ _ HF
                (VSubC_lock Mflat _ _ _ _ (VSubC_wk _ _ _ _ _ _ w V))))) as X.
  rewrite <- ren_subst in X.
  assert (H0 : pTm (canonC (ecrisp (subst s F) kA :: D) (ren S (subst s F)) kA) (tvar 0)).
  { apply (LRC_var _ _ _ _ X). apply look_chere. }
  exact (VSubC_ckripke1 _ _ _ _ _ _ _ _ _ _ HF Hw Hp V w X H0).
Qed.
