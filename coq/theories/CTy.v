(** * Types at [¶]-contexts, from layer e.

    At a context [Γ] that proves [¶] (but maybe not [¶ₑ]), types are
    codes under [¶ₑ] (Decode-Erased) and type equality is code equality
    under [¶ₑ] (Decode-Eq-Erased). So every fact about types at [Γ] comes
    from layer e at [Γ, ¶ₑ], and goes back through these two rules. A
    restriction can be moved to the front of a context by a renaming, so
    the same holds under binders. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps
  NLReWk NLReRefl NValid NFundMain NEInv NNfEAux.

(** ** Moving a restriction to the front *)

Lemma lookup_restr_inv Q X n A k : lookup (erestr Q :: X) n A k -> lookup X n A k.
Proof. intros H. inversion H; subst. assumption. Qed.

Lemma haspred_mid D P G Q : haspred (D ++ erestr P :: G) Q -> haspred (erestr P :: D ++ G) Q.
Proof.
  revert Q. induction D as [|[B k'|R|B k'|m] D IH]; intros Q H; cbn in *.
  - destruct (haspred_restr_cases _ _ _ H) as [->|[H'|[-> ->]]];
      [apply hp_here | apply hp_restr; exact H' | apply hp_erase, hp_here].
  - apply haspred_var_inv in H. specialize (IH _ H).
    destruct (haspred_restr_cases _ _ _ IH) as [->|[H'|[-> ->]]];
      [apply hp_here | apply hp_restr, hp_var; exact H' | apply hp_erase, hp_here].
  - destruct (haspred_restr_cases _ _ _ H) as [->|[H'|[-> ->]]].
    + apply hp_restr, hp_here.
    + specialize (IH _ H'). destruct (haspred_restr_cases _ _ _ IH) as [->|[H''|[-> ->]]];
        [apply hp_here | apply hp_restr, hp_restr; exact H'' | apply hp_erase, hp_here].
    + apply hp_restr, hp_erase, hp_here.
  - apply haspred_crisp_inv in H. specialize (IH _ H).
    destruct (haspred_restr_cases _ _ _ IH) as [->|[H'|[-> ->]]];
      [apply hp_here | apply hp_restr, hp_crisp; exact H' | apply hp_erase, hp_here].
  - apply haspred_lock_inv in H. specialize (IH _ H).
    destruct (haspred_restr_cases _ _ _ IH) as [->|[H'|[-> ->]]];
      [apply hp_here | apply hp_restr, hp_lock; exact H' | apply hp_erase, hp_here].
Qed.

Lemma haspred_app D G Q : haspred G Q -> haspred (D ++ G) Q.
Proof.
  intros H. induction D as [|[B k'|R|B k'|m] D IH]; cbn;
    [exact H | apply hp_var, IH | apply hp_restr, IH | apply hp_crisp, IH | apply hp_lock, IH].
Qed.

Lemma lookup_mid D P G n A k : nolock D -> lookup (D ++ erestr P :: G) n A k -> lookup (D ++ G) n A k.
Proof.
  revert n A k. induction D as [|[B k'|Q|B k'|m] D IH]; intros n A k HD H; cbn in *.
  - inversion H; subst; assumption.
  - inversion H; subst; [apply look_here | apply look_there, IH; assumption].
  - inversion H; subst. apply look_restr, IH; assumption.
  - inversion H; subst; [apply look_chere | apply look_cthere, IH; assumption].
  - contradiction.
Qed.

(** Moving [¶ₑ] to the front, past entries without locks. *)
Lemma wren_mid D G : nolock D -> wf (erestr Pe :: D ++ G) ->
  wren (erestr Pe :: D ++ G) (fun n => n) (D ++ erestr Pe :: G).
Proof.
  intros HD Hw.
  assert (HL : forall n A k, lookup (D ++ erestr Pe :: G) n A k -> lookup (erestr Pe :: D ++ G) n (ren (fun n => n) A) k).
  { intros n A k H. rewrite ren_id. apply look_restr. exact (lookup_mid _ _ _ _ _ _ HD H). }
  repeat split; [exact Hw | exact HL | |].
  - intros Q H. exact (haspred_mid _ _ _ _ H).
  - intros n A k H. apply cl_phase; [apply HL, clookup_lookup; exact H | apply hp_erase, hp_here].
Qed.

(** ** Back from [¶ₑ] *)

Lemma c_isty_mid D G A k : nolock D -> haspred G Pc -> wf (D ++ G) -> isty (D ++ erestr Pe :: G) A k -> isty (D ++ G) A k.
Proof.
  intros HD Hp Hw H. pose proof (ren_isty _ _ _ _ _ H (wren_mid D G HD (wf_restr _ _ Hw))) as H'. rewrite ren_id in H'.
  apply decode_erased; [exact (haspred_app _ _ _ Hp) | exact (isty_code_e _ _ _ (hp_here _ _) H')].
Qed.

Lemma c_tyeq_mid D G A B k : nolock D -> haspred G Pc -> wf (D ++ G) -> tyeq (D ++ erestr Pe :: G) A B k -> tyeq (D ++ G) A B k.
Proof.
  intros HD Hp Hw H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_mid D G HD (wf_restr _ _ Hw))) as H'. rewrite !ren_id in H'.
  apply tyeq_decode_erased; [exact (haspred_app _ _ _ Hp) | exact (tyeq_code_e _ _ _ _ (hp_here _ _) H')].
Qed.

Lemma c_isty G A k : haspred G Pc -> wf G -> isty (erestr Pe :: G) A k -> isty G A k.
Proof. exact (c_isty_mid [] G A k I). Qed.

Lemma c_tyeq G A B k : haspred G Pc -> wf G -> tyeq (erestr Pe :: G) A B k -> tyeq G A B k.
Proof. exact (c_tyeq_mid [] G A B k I). Qed.

Lemma c_isty1 G F kF A k : haspred G Pc -> wf (evar F kF :: G) ->
  isty (evar F kF :: erestr Pe :: G) A k -> isty (evar F kF :: G) A k.
Proof. exact (c_isty_mid [evar F kF] G A k I). Qed.

Lemma c_tyeq1 G F kF A B k : haspred G Pc -> wf (evar F kF :: G) ->
  tyeq (evar F kF :: erestr Pe :: G) A B k -> tyeq (evar F kF :: G) A B k.
Proof. exact (c_tyeq_mid [evar F kF] G A B k I). Qed.

(** ** Into [¶ₑ] *)

Lemma e_isty G A k : isty G A k -> isty (erestr Pe :: G) A k.
Proof.
  intros H. pose proof (ren_isty _ _ _ _ _ H (wren_wkr _ Pe (isty_wf _ _ _ H))) as H'. rewrite ren_id in H'. exact H'.
Qed.

Lemma e_tyeq G A B k : tyeq G A B k -> tyeq (erestr Pe :: G) A B k.
Proof.
  intros H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_wkr _ Pe (tyeq_wf _ _ _ _ H))) as H'. rewrite !ren_id in H'. exact H'.
Qed.

Lemma e_typ G t A k : typ G t A k -> typ (erestr Pe :: G) t A k.
Proof.
  intros H. pose proof (ren_typ _ _ _ _ _ _ H (wren_wkr _ Pe (typ_wf _ _ _ _ H))) as H'. rewrite !ren_id in H'. exact H'.
Qed.

Lemma e_tmeq G t u A k : tmeq G t u A k -> tmeq (erestr Pe :: G) t u A k.
Proof.
  intros H. pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_wkr _ Pe (tmeq_wf _ _ _ _ _ H))) as H'. rewrite !ren_id in H'.
  exact H'.
Qed.

Lemma e_redTy G A B k : redTy G A B k -> redTy (erestr Pe :: G) A B k.
Proof. intros (R & H1 & H2 & E). repeat split; [exact R | apply e_isty; assumption ..| apply e_tyeq; assumption]. Qed.

Lemma c_redTy G A B k : haspred G Pc -> wf G -> redTy (erestr Pe :: G) A B k -> redTy G A B k.
Proof. intros Hp Hw (R & H1 & H2 & E). repeat split; [exact R | apply c_isty; assumption .. | apply c_tyeq; assumption]. Qed.

(** Types are codes under [¶ₑ]. *)
Lemma c_code G A k : isty G A k -> typ (erestr Pe :: G) A (tsort k) (usort k).
Proof. intros H. exact (isty_code_e _ _ _ (hp_here _ _) (e_isty _ _ _ H)). Qed.

Lemma c_tyeq_code G A B k : tyeq G A B k -> tmeq (erestr Pe :: G) A B (tsort k) (usort k).
Proof. intros H. exact (tyeq_code_e _ _ _ _ (hp_here _ _) (e_tyeq _ _ _ _ H)). Qed.

(** Presuppositions of type equality. *)
Lemma c_tyeq_isty G A B k : haspred G Pc -> tyeq G A B k -> isty G A k /\ isty G B k.
Proof.
  intros Hp E. pose proof (tyeq_wf _ _ _ _ E) as Hw.
  destruct (e_tyeq_isty _ _ _ _ (hp_here _ _) (e_tyeq _ _ _ _ E)) as [H1 H2].
  split; apply c_isty; assumption.
Qed.

(** Every type of relevant or ghost sort has a weak-head normal form, at [Γ]. *)
Lemma c_whnf G A k : haspred G Pc -> notP k -> isty G A k -> exists W, redTy G A W k /\ whnf phe W.
Proof.
  intros Hp Hk Hi. pose proof (isty_wf _ _ _ Hi) as Hw.
  destruct (e_LR0 _ _ _ (hp_here _ _) (e_isty _ _ _ Hi)) as (l & P0 & _ & X0 & _).
  remember (erestr Pe :: G) as G' eqn:EG. revert Hk. destruct X0; intros Hk; subst; [cbn in Hk; contradiction | ..];
    eexists; (split; [apply c_redTy; [exact Hp | exact Hw | eassumption] |]);
    first [ apply canonical_whnf; exact I | match goal with H : neutral _ _ |- _ => exact (proj1 H) end ].
Qed.

(** ** Inversion of weak-head normal types *)

(** The constancy premise of a [∀]-code, from layer e (for a prop
    codomain it is Prop-Collapse). *)
Lemma c_fall_cst_code G kA kB F B k' : haspred G Pc -> kle (kpi kA kB) k' ->
  typ G (tfall kA kB F B) (tsort k') (usort k') -> isty (evar F kA :: G) B kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB.
Proof.
  intros Hp Hle T HB. pose proof (typ_wf _ _ _ _ T) as Hw.
  assert (Gen : notP k' -> tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB).
  { intros Hk. pose proof (decode _ _ _ T) as HiT.
    assert (RT : redTy (erestr Pe :: G) (tfall kA kB F B) (tfall kA kB F B) k').
    { apply e_redTy. repeat split; [constructor | exact HiT | exact HiT | apply tyeq_refl; exact HiT]. }
    destruct (inv_fall _ _ _ _ _ _ _ (hp_here _ _) Hk RT) as (_ & HF & _ & HC).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    assert (Hw1 : wf (evar F kA :: G)) by (constructor; assumption).
    assert (Hw3 : wf (erestr Pc :: evar (wk F) kA :: evar F kA :: G)).
    { constructor. constructor; [exact Hw1 | exact (isty_wk _ _ _ _ _ HF' HF')]. }
    exact (c_tyeq_mid [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ I Hp Hw3 HC). }
  destruct kB as [j|j|]; [apply Gen; destruct k'; cbn in Hle |- *; tauto .. |].
  - destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [Hw0 HF].
    pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
    pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HwF) as Hw2.
    apply tyeq_prop_collapse; [apply hp_here | apply isty_wkr | apply isty_wkr].
    + exact (isty_wk _ _ _ _ _ HB HwF).
    + exact (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HwF (wren_wk1 _ _ _ (isty_wf _ _ _ HB)))).
Qed.

Lemma c_exists_cst_code G kA kB F B k' : haspred G Pc -> kle (kpi kA kB) k' ->
  typ G (texists kA kB F B) (tsort k') (usort k') -> isty (evar F kA :: G) B kB ->
  tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB.
Proof.
  intros Hp Hle T HB. pose proof (typ_wf _ _ _ _ T) as Hw.
  assert (Gen : notP k' -> tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB).
  { intros Hk. pose proof (decode _ _ _ T) as HiT.
    assert (RT : redTy (erestr Pe :: G) (texists kA kB F B) (texists kA kB F B) k').
    { apply e_redTy. repeat split; [constructor | exact HiT | exact HiT | apply tyeq_refl; exact HiT]. }
    destruct (inv_exists _ _ _ _ _ _ _ (hp_here _ _) Hk RT) as (_ & HF & _ & HC).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    assert (Hw1 : wf (evar F kA :: G)) by (constructor; assumption).
    assert (Hw3 : wf (erestr Pc :: evar (wk F) kA :: evar F kA :: G)).
    { constructor. constructor; [exact Hw1 | exact (isty_wk _ _ _ _ _ HF' HF')]. }
    exact (c_tyeq_mid [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ I Hp Hw3 HC). }
  destruct kB as [j|j|]; [apply Gen; destruct k'; cbn in Hle |- *; tauto .. |].
  - destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [Hw0 HF].
    pose proof (isty_wk _ _ _ _ _ HF HF) as HwF.
    pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HwF) as Hw2.
    apply tyeq_prop_collapse; [apply hp_here | apply isty_wkr | apply isty_wkr].
    + exact (isty_wk _ _ _ _ _ HB HwF).
    + exact (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HwF (wren_wk1 _ _ _ (isty_wf _ _ _ HB)))).
Qed.

Lemma inv_closed G A k P k0 A0 : haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
  kle (kpred P (lvl k0)) k /\ isty G A0 k0.
Proof. winv_start. Qed.

Section CInv.
  Variables (G : ctx) (A : tm) (k : kind).
  Hypotheses (Hp : haspred G Pc) (Hw : wf G) (Hk : notP k).

  Lemma inv_pi_c kA kB F B : redTy G A (tpi kA kB F B) k ->
    kle (kpi kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
  Proof.
    intros R. destruct (inv_pi _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & HF & HB).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    split; [exact K | split; [exact HF' | apply c_isty1; [exact Hp | constructor; assumption | exact HB]]].
  Qed.

  Lemma inv_fall_c kA kB F B : redTy G A (tfall kA kB F B) k ->
    kle (kpi kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB /\
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB.
  Proof.
    intros R. destruct (inv_fall _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & HF & HB & HC).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    assert (Hw1 : wf (evar F kA :: G)) by (constructor; assumption).
    assert (Hw3 : wf (erestr Pc :: evar (wk F) kA :: evar F kA :: G)).
    { constructor. constructor; [exact Hw1 | exact (isty_wk _ _ _ _ _ HF' HF')]. }
    split; [exact K | split; [exact HF' | split; [apply c_isty1; [exact Hp | exact Hw1 | exact HB] |]]].
    exact (c_tyeq_mid [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ I Hp Hw3 HC).
  Qed.

  (** The codomain of a [∀] is constant on its domain. *)
  Lemma c_fall_cst kA kB F Gc a b : redTy G A (tfall kA kB F Gc) k -> typ G a F kA -> typ G b F kA ->
    tyeq G (inst1 Gc a) (inst1 Gc b) kB.
  Proof.
    intros R Ha Hb. apply c_tyeq; [exact Hp | exact Hw |].
    exact (e_fall_cst _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R) _ _ (e_typ _ _ _ _ Ha) (e_typ _ _ _ _ Hb)).
  Qed.

  Lemma inv_exists_c kA kB F B : redTy G A (texists kA kB F B) k ->
    kle (kpi kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB /\
    tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB.
  Proof.
    intros R. destruct (inv_exists _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & HF & HB & HC).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    assert (Hw1 : wf (evar F kA :: G)) by (constructor; assumption).
    assert (Hw3 : wf (erestr Pc :: evar (wk F) kA :: evar F kA :: G)).
    { constructor. constructor; [exact Hw1 | exact (isty_wk _ _ _ _ _ HF' HF')]. }
    split; [exact K | split; [exact HF' | split; [apply c_isty1; [exact Hp | exact Hw1 | exact HB] |]]].
    exact (c_tyeq_mid [erestr Pc; evar (wk F) kA; evar F kA] G _ _ _ I Hp Hw3 HC).
  Qed.

  (** The family of an [∃] is constant on its domain. *)
  Lemma c_exists_cst kA kB F Gc a b : redTy G A (texists kA kB F Gc) k -> typ G a F kA -> typ G b F kA ->
    tyeq G (inst1 Gc a) (inst1 Gc b) kB.
  Proof.
    intros R Ha Hb. apply c_tyeq; [exact Hp | exact Hw |].
    exact (e_exists_cst _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R) _ _ (e_typ _ _ _ _ Ha) (e_typ _ _ _ _ Hb)).
  Qed.

  Lemma inv_sig_c kA kB F B : redTy G A (tsig kA kB F B) k ->
    kle (ksig kA kB) k /\ isty G F kA /\ isty (evar F kA :: G) B kB.
  Proof.
    intros R. destruct (inv_sig _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & HF & HB).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    split; [exact K | split; [exact HF' | apply c_isty1; [exact Hp | constructor; assumption | exact HB]]].
  Qed.

  Lemma inv_sum_c k0 A1 A2 : redTy G A (tsum k0 A1 A2) k -> kle k0 k /\ isty G A1 k0 /\ isty G A2 k0.
  Proof.
    intros R. destruct (inv_sum _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1 & H2).
    split; [exact K | split; apply c_isty; assumption].
  Qed.

  Lemma inv_id_c kA A0 a b : redTy G A (tid kA A0 a b) k ->
    kle (kT (lvl kA)) k /\ isty G A0 kA /\ typ (erestr Pe :: G) a A0 kA /\ typ (erestr Pe :: G) b A0 kA.
  Proof.
    intros R. destruct (inv_id _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1 & H2 & H3).
    split; [exact K | split; [apply c_isty; assumption | split; assumption]].
  Qed.

  (** The body of [○_P] is a type under [¶P]. *)
  Lemma c_isty_restr P B kB : isty (erestr Pe :: G) B kB -> isty (erestr P :: G) B kB.
  Proof.
    intros H. apply (c_isty_mid [erestr P] G B kB I Hp); [constructor; exact Hw |].
    cbn. pose proof (ren_isty _ _ _ _ _ H (wren_wkr _ P (isty_wf _ _ _ H))) as H'. rewrite ren_id in H'. exact H'.
  Qed.

  Lemma inv_open_c P k0 A0 : redTy G A (topen P k0 A0) k -> kle k0 k /\ isty (erestr P :: G) A0 k0.
  Proof.
    intros R. destruct (inv_open _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1).
    split; [exact K | exact (c_isty_restr _ _ _ H1)].
  Qed.

  Lemma inv_closed_c P k0 A0 : redTy G A (tclosed P k0 A0) k -> kle (kpred P (lvl k0)) k /\ isty G A0 k0.
  Proof.
    intros R. destruct (inv_closed _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1).
    split; [exact K | apply c_isty; assumption].
  Qed.

  Lemma flat_isty_c B kB : isty (elock Mflat :: erestr Pe :: G) B kB -> isty (elock Mflat :: G) B kB.
  Proof.
    intros H. apply (isty_wren_id G); [| exact (wren_flat_in_phase _ Hw Hp)].
    apply c_isty; [exact Hp | exact Hw | exact (isty_flat_out _ _ _ H)].
  Qed.

  Lemma inv_flat_c k0 A0 : redTy G A (tflat k0 A0) k -> kle k0 k /\ isty (elock Mflat :: G) A0 k0.
  Proof.
    intros R. destruct (inv_flat _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1).
    split; [exact K | exact (flat_isty_c _ _ H1)].
  Qed.

  Lemma inv_sharp_c k0 A0 : redTy G A (tsharp k0 A0) k -> kle k0 k /\ isty G A0 k0.
  Proof.
    intros R. destruct (inv_sharp _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1).
    split; [exact K | apply c_isty; assumption].
  Qed.

  Lemma inv_U_c k' : redTy G A (tsort k') k -> kle (usort k') k.
  Proof. intros R. exact (inv_U _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)). Qed.
End CInv.

(** ** Inversion of type equality *)

Section CEInv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypotheses (Hp : haspred G Pc) (Hw : wf G) (Hk : notP k) (HAB : tyeq G A B k).

  Let Hp' : haspred (erestr Pe :: G) Pe := hp_here _ _.
  Let HAB' := e_tyeq _ _ _ _ HAB.

  Lemma c_pointwise F Gc G' kA kB :
    (forall D r (w : wren D r (erestr Pe :: G)) a, typ D a (ren r F) kA ->
       tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB) ->
    forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
      tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB.
  Proof.
    intros H D r w a Ha. apply c_tyeq; [exact (wren_haspred _ _ _ _ w Hp) | exact (wren_wf _ _ _ w) |].
    apply (H _ r (wren_restr Pe _ _ _ w)). exact (e_typ _ _ _ _ Ha).
  Qed.

  Lemma c_inv_pi kA kB F Gc : redTy G A (tpi kA kB F Gc) k ->
    exists F' G', redTy G B (tpi kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros R. destruct (e_inv_pi (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [exact (c_tyeq _ _ _ _ Hp Hw EF) |]].
    exact (c_pointwise _ _ _ _ _ Hpw).
  Qed.

  Lemma c_inv_fall kA kB F Gc : redTy G A (tfall kA kB F Gc) k ->
    exists F' G', redTy G B (tfall kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros R. destruct (e_inv_fall (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [exact (c_tyeq _ _ _ _ Hp Hw EF) |]].
    exact (c_pointwise _ _ _ _ _ Hpw).
  Qed.

  Lemma c_inv_exists kA kB F Gc : redTy G A (texists kA kB F Gc) k ->
    exists F' G', redTy G B (texists kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros R. destruct (e_inv_exists (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [exact (c_tyeq _ _ _ _ Hp Hw EF) |]].
    exact (c_pointwise _ _ _ _ _ Hpw).
  Qed.

  Lemma c_inv_sig kA kB F Gc : redTy G A (tsig kA kB F Gc) k ->
    exists F' G', redTy G B (tsig kA kB F' G') k /\ tyeq G F F' kA /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) kA ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros R. destruct (e_inv_sig (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (F' & G' & R' & EF & Hpw).
    exists F', G'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [exact (c_tyeq _ _ _ _ Hp Hw EF) |]].
    exact (c_pointwise _ _ _ _ _ Hpw).
  Qed.

  Lemma c_inv_sum k0 A1 A2 : redTy G A (tsum k0 A1 A2) k ->
    exists A1' A2', redTy G B (tsum k0 A1' A2') k /\ tyeq G A1 A1' k0 /\ tyeq G A2 A2' k0.
  Proof.
    intros R. destruct (e_inv_sum (erestr Pe :: G) A B k _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A1' & A2' & R' & E1 & E2).
    exists A1', A2'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; apply c_tyeq; assumption].
  Qed.

  Lemma c_inv_id kA A0 a b : redTy G A (tid kA A0 a b) k ->
    exists A0' a' b', redTy G B (tid kA A0' a' b') k /\ tyeq G A0 A0' kA /\
      tmeq (erestr Pe :: G) a a' A0 kA /\ tmeq (erestr Pe :: G) b b' A0 kA.
  Proof.
    intros R. destruct (e_inv_id (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & a' & b' & R' & E0 & Ea & Eb).
    exists A0', a', b'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [apply c_tyeq; assumption | split; assumption]].
  Qed.

  Lemma c_inv_open P k0 A0 : redTy G A (topen P k0 A0) k ->
    exists A0', redTy G B (topen P k0 A0') k /\ tyeq (erestr Pe :: G) A0 A0' k0.
  Proof.
    intros R. destruct (e_inv_open (erestr Pe :: G) A B k _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & R' & E0).
    exists A0'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | exact E0].
  Qed.

  Lemma c_inv_closed P k0 A0 : redTy G A (tclosed P k0 A0) k ->
    exists A0', redTy G B (tclosed P k0 A0') k /\ tyeq G A0 A0' k0.
  Proof.
    intros R. destruct (e_inv_closed (erestr Pe :: G) A B k _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & R' & E0).
    exists A0'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | apply c_tyeq; assumption].
  Qed.

  Lemma c_inv_flat k0 A0 : redTy G A (tflat k0 A0) k ->
    exists A0', redTy G B (tflat k0 A0') k /\ tyeq (elock Mflat :: G) A0 A0' k0.
  Proof.
    intros R. destruct (e_inv_flat (erestr Pe :: G) A B k _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & R' & E0).
    exists A0'. split; [exact (c_redTy _ _ _ _ Hp Hw R') |].
    apply (tyeq_wren_id G); [| exact (wren_flat_in_phase _ Hw Hp)].
    apply c_tyeq; [exact Hp | exact Hw | exact (tyeq_flat_out _ _ _ _ E0)].
  Qed.

  Lemma c_inv_sharp k0 A0 : redTy G A (tsharp k0 A0) k ->
    exists A0', redTy G B (tsharp k0 A0') k /\ tyeq G A0 A0' k0.
  Proof.
    intros R. destruct (e_inv_sharp (erestr Pe :: G) A B k _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & R' & E0).
    exists A0'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | apply c_tyeq; assumption].
  Qed.

  Lemma c_inv_U k' : redTy G A (tsort k') k -> redTy G B (tsort k') k.
  Proof. intros R. exact (c_redTy _ _ _ _ Hp Hw (e_inv_U _ _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R))). Qed.

  Lemma c_inv_unit : redTy G A tunitT k -> redTy G B tunitT k.
  Proof. intros R. exact (c_redTy _ _ _ _ Hp Hw (e_inv_unit _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R))). Qed.

  Lemma c_inv_ne N : redTy G A N k -> neutral phe N -> exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k.
  Proof.
    intros R Hn. destruct (e_inv_ne _ _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R) Hn) as (N' & R' & Hn' & E).
    exists N'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [exact Hn' | apply c_tyeq; assumption]].
  Qed.
End CEInv.

(** ** Under [¶] the [♭]-lock is transparent *)

Section FlatC.
  Variables (G : ctx) (Hp : haspred G Pc).

  Lemma isty_flat_c A k : isty G A k -> isty (elock Mflat :: G) A k.
  Proof. intros H. exact (isty_wren_id _ _ _ _ H (wren_flat_in_phase _ (isty_wf _ _ _ H) Hp)). Qed.
  Lemma typ_flat_c t A k : typ G t A k -> typ (elock Mflat :: G) t A k.
  Proof. intros H. exact (typ_wren_id _ _ _ _ _ H (wren_flat_in_phase _ (typ_wf _ _ _ _ H) Hp)). Qed.
  Lemma tyeq_flat_c A B k : tyeq G A B k -> tyeq (elock Mflat :: G) A B k.
  Proof. intros H. exact (tyeq_wren_id _ _ _ _ _ H (wren_flat_in_phase _ (tyeq_wf _ _ _ _ H) Hp)). Qed.
  Lemma tmeq_flat_c a b A k : tmeq G a b A k -> tmeq (elock Mflat :: G) a b A k.
  Proof. intros H. exact (tmeq_wren_id _ _ _ _ _ _ H (wren_flat_in_phase _ (tmeq_wf _ _ _ _ _ H) Hp)). Qed.
  Lemma redTy_flat_c A B k : redTy G A B k -> redTy (elock Mflat :: G) A B k.
  Proof. intros (R & H1 & H2 & E). repeat split; [exact R | apply isty_flat_c; assumption .. | apply tyeq_flat_c; assumption]. Qed.
End FlatC.

Lemma redTy_flat_out G A B k : redTy (elock Mflat :: G) A B k -> redTy G A B k.
Proof.
  intros (R & H1 & H2 & E). repeat split; [exact R | apply isty_flat_out; assumption .. | apply tyeq_flat_out; assumption].
Qed.

(** Moving between [♭, Γ] and [♭, ¶ₑ, Γ]. *)
Lemma isty_flat_e G A k : isty (elock Mflat :: G) A k -> isty (elock Mflat :: erestr Pe :: G) A k.
Proof. intros H. apply isty_flat_c; [apply hp_erase, hp_here | apply e_isty, isty_flat_out; exact H]. Qed.
Lemma typ_flat_e G t A k : typ (elock Mflat :: G) t A k -> typ (elock Mflat :: erestr Pe :: G) t A k.
Proof. intros H. apply typ_flat_c; [apply hp_erase, hp_here | apply e_typ, typ_flat_out; exact H]. Qed.
Lemma tyeq_flat_e G A B k : tyeq (elock Mflat :: G) A B k -> tyeq (elock Mflat :: erestr Pe :: G) A B k.
Proof. intros H. apply tyeq_flat_c; [apply hp_erase, hp_here | apply e_tyeq, tyeq_flat_out; exact H]. Qed.
Lemma redTy_flat_e G A B k : redTy (elock Mflat :: G) A B k -> redTy (elock Mflat :: erestr Pe :: G) A B k.
Proof. intros H. apply redTy_flat_c; [apply hp_erase, hp_here | apply e_redTy, redTy_flat_out; exact H]. Qed.

Lemma tmeq_restr_flat_c G P t u A k : haspred G Pc -> tmeq (erestr P :: G) t u A k ->
  tmeq (erestr P :: elock Mflat :: G) t u A k.
Proof.
  intros Hp H. pose proof (wf_inv_restr _ _ (tmeq_wf _ _ _ _ _ H)) as HwD.
  pose proof (ren_tmeq _ _ _ _ _ _ _ H (wren_restr P _ _ _ (wren_flat_in_phase _ HwD Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma typ_restr_flat_c G P t A k : haspred G Pc -> typ (erestr P :: G) t A k ->
  typ (erestr P :: elock Mflat :: G) t A k.
Proof.
  intros Hp H. pose proof (wf_inv_restr _ _ (typ_wf _ _ _ _ H)) as HwD.
  pose proof (ren_typ _ _ _ _ _ _ H (wren_restr P _ _ _ (wren_flat_in_phase _ HwD Hp))) as R.
  rewrite !ren_id in R. exact R.
Qed.

Lemma tmeq_flat_e G a b A k : tmeq (elock Mflat :: G) a b A k -> tmeq (elock Mflat :: erestr Pe :: G) a b A k.
Proof. intros H. apply tmeq_flat_c; [apply hp_erase, hp_here | apply e_tmeq, tmeq_flat_out; exact H]. Qed.

Lemma tyeq_flat_ce G A B k : haspred G Pc -> wf G -> tyeq (elock Mflat :: erestr Pe :: G) A B k -> tyeq (elock Mflat :: G) A B k.
Proof. intros Hp Hw H. apply tyeq_flat_c; [exact Hp |]. apply c_tyeq; [exact Hp | exact Hw | exact (tyeq_flat_out _ _ _ _ H)]. Qed.
Lemma isty_flat_ce G A k : haspred G Pc -> wf G -> isty (elock Mflat :: erestr Pe :: G) A k -> isty (elock Mflat :: G) A k.
Proof. intros Hp Hw H. apply isty_flat_c; [exact Hp |]. apply c_isty; [exact Hp | exact Hw | exact (isty_flat_out _ _ _ H)]. Qed.
