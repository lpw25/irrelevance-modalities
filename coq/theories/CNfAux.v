(** * Normal forms at phase c: auxiliary facts.

    Type equality at some level of a class ([tyeqk]), conversions of terms
    along it, the inferred type of [H] (from layer e), and the typing that
    normal forms record. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NCode NLift NLRe NLReProps
  NLReWk NLReRefl NLReReflect NValid NFundMain NEInv NNfE NNfEDet NNfEAux CTy CNf CNfDet.

(** ** Type equality within a class *)

Lemma tyeqk_of G A B k kn : samecls kn k -> tyeq G A B k -> tyeqk G A B kn.
Proof. destruct kn, k; cbn; try contradiction; intros _ E; [exists i0 | exists i0 | exists 0]; exact E. Qed.

Lemma tyeqk_sym G A B k : tyeqk G A B k -> tyeqk G B A k.
Proof. intros [j E]. exists j. apply tyeq_sym. exact E. Qed.

Lemma tyeqk_trans G A B C k : tyeqk G A B k -> tyeqk G B C k -> tyeqk G A C k.
Proof.
  intros [i E1] [j E2]. exists (max i j). destruct k; cbn in *.
  - eapply tyeq_trans; eapply tyeq_liftT_le; try eassumption; lia.
  - eapply tyeq_trans; eapply tyeq_liftG_le; try eassumption; lia.
  - eapply tyeq_trans; eassumption.
Qed.

Lemma tyeqk_renc G A B k D r : tyeqk G A B k -> wrenc D r G -> tyeqk D (ren r A) (ren r B) k.
Proof. intros [j E] w. exists j. exact (renc_tyeq _ _ _ _ _ _ E w). Qed.

Lemma tyeqk_e G A B k : tyeqk G A B k -> tyeqk (erestr Pe :: G) A B k.
Proof. intros [j E]. exists j. exact (e_tyeq _ _ _ _ E). Qed.

Lemma tyeqk_c G A B k : haspred G Pc -> wf G -> tyeqk (erestr Pe :: G) A B k -> tyeqk G A B k.
Proof. intros Hp Hw [j E]. exists j. exact (c_tyeq _ _ _ _ Hp Hw E). Qed.

Lemma tyeqk_rel G A B k : rel k -> tyeqk G A B k -> tyeqc G A B.
Proof. destruct k; cbn; try contradiction. intros _ [j E]. exists j. exact E. Qed.

Lemma tyeqc_k G A B k : rel k -> tyeqc G A B -> tyeqk G A B k.
Proof. destruct k; cbn; try contradiction. intros _ [j E]. exists j. exact E. Qed.

(** Terms move between types equal in their class. *)
Lemma typ_tyeqk G t T A kn k : samecls kn k -> typ G t T kn -> tyeqk G T A kn -> isty G A k -> typ G t A k.
Proof.
  intros Hs Ht [i E] HA. destruct kn as [j|j|], k as [m|m|]; cbn in Hs, E; try contradiction.
  - eapply typ_lower; [| exact HA |]; [instantiate (1 := kT (max i (max j m))); cbn; lia |].
    eapply ty_conv; [eapply typ_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
  - eapply typ_lower; [| exact HA |]; [instantiate (1 := kG (max i (max j m))); cbn; lia |].
    eapply ty_conv; [eapply typ_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftG_le; [| exact E]; lia].
  - eapply ty_conv; eassumption.
Qed.

Lemma tmeq_tyeqk G t u T A kn k : samecls kn k -> tmeq G t u T kn -> tyeqk G T A kn -> isty G A k -> tmeq G t u A k.
Proof.
  intros Hs Ht [i E] HA. destruct kn as [j|j|], k as [m|m|]; cbn in Hs, E; try contradiction.
  - eapply tmeq_lower; [| exact HA |]; [instantiate (1 := kT (max i (max j m))); cbn; lia |].
    eapply eq_conv; [eapply tmeq_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftT_le; [| exact E]; lia].
  - eapply tmeq_lower; [| exact HA |]; [instantiate (1 := kG (max i (max j m))); cbn; lia |].
    eapply eq_conv; [eapply tmeq_kleq; [| exact Ht]; cbn; lia | eapply tyeq_liftG_le; [| exact E]; lia].
  - eapply eq_conv; eassumption.
Qed.

(** ** Presuppositions at [¶] *)

Lemma c_typ_isty G t A k : haspred G Pc -> typ G t A k -> isty G A k.
Proof.
  intros Hp Ht. apply c_isty; [exact Hp | exact (typ_wf _ _ _ _ Ht) |].
  exact (e_typ_isty _ _ _ _ (hp_here _ _) (e_typ _ _ _ _ Ht)).
Qed.

(** A type whose code has a normal form at [¶ₑ] (as motives do). *)
Lemma c_isty_nfE G A k v : haspred G Pc -> nfE (erestr Pe :: G) A (tsort k) (usort k) v -> isty G A k.
Proof. intros Hp H. apply decode_erased; [exact Hp | exact (nfE_typ _ _ _ _ _ H)]. Qed.

(** ** The inferred type of [H] *)

Section HC.
  Variables (G : ctx) (k : kind) (A a b e T : tm) (kn : kind) (X x y : tm).
  Hypotheses (Hp : haspred G Pc) (Hkn : rel kn) (Hk : notP k) (RT : redTy G T (tid k X x y) kn).

  Let G' := erestr Pe :: G.
  Let Hp' : haspred G' Pe := hp_here _ _.

  (** For [○_c]: the inferred type is [Id X x y], with [X ≡ A]. *)
  Lemma Hc_tyeq_c : tyeqk G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) kn ->
    typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
    tyeq G X A k /\ tyeq G (tid k (tflat k A) (tfint a) (tfint b)) (tid k X x y) (kT (lvl k)).
  Proof.
    intros Hc Tb Ta. pose proof (isty_wf _ _ _ (proj1 (proj2 RT))) as Hw.
    pose proof (tyeqk_rel _ _ _ _ Hkn (tyeqk_e _ _ _ _ Hc)) as Hc'.
    destruct (Hc_facts G' _ _ _ _ _ _ _ _ _ Hp' Hkn Hk (e_redTy _ _ _ _ RT) Hc' (typ_flat_e _ _ _ _ Tb)
                (typ_flat_e _ _ _ _ Ta)) as (EXA & _).
    split; [exact (c_tyeq _ _ _ _ Hp Hw EXA)|].
    apply (c_tyeq _ _ _ _ Hp Hw).
    exact (Hc_tyeq G' _ _ _ _ _ _ _ _ _ Hp' Hkn Hk (e_redTy _ _ _ _ RT) Hc' (typ_flat_e _ _ _ _ Tb) (typ_flat_e _ _ _ _ Ta)).
  Qed.

  Lemma Hc_typ_c : tyeqk G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) kn ->
    typ G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a X k ->
    typ G (tH Pc k a e) (tid k X x y) (kT (lvl k)).
  Proof.
    intros Hc Te Tb Ta. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    destruct (Hc_tyeq_c Hc Tb Ta) as (EXA & EI).
    pose proof (c_typ_isty _ _ _ _ Hpf Tb) as HA.
    pose proof (ty_conv _ _ _ _ _ Ta (tyeq_flat_c _ Hp _ _ _ EXA)) as TaA.
    eapply ty_conv; [exact (ty_Hc _ _ _ _ _ _ HA TaA Tb Te) | exact EI].
  Qed.

  (** For [○ₑ]: [X ⟶ ○ₑA₁] and the inferred type is [Id A₁ a (unbox y)]. *)
  Lemma He_tyeq_c A1 : redTy G X (topen Pe k A1) k ->
    tyeqk G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) kn ->
    typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a A1 k ->
    tyeq G A1 A k /\ tyeq G (tid k (tflat k A) (tfint a) (tfint b)) (tid k A1 a (tunbox Pe y)) (kT (lvl k)).
  Proof.
    intros RX Hc Tb Ta. pose proof (isty_wf _ _ _ (proj1 (proj2 RT))) as Hw.
    pose proof (tyeqk_rel _ _ _ _ Hkn (tyeqk_e _ _ _ _ Hc)) as Hc'.
    destruct (He_facts G' _ _ _ _ _ _ _ _ _ _ Hp' Hkn Hk (e_redTy _ _ _ _ RT) (e_redTy _ _ _ _ RX) Hc'
                (typ_flat_e _ _ _ _ Tb)) as (EA & _).
    split; [exact (c_tyeq _ _ _ _ Hp Hw EA)|].
    apply (c_tyeq _ _ _ _ Hp Hw).
    exact (He_tyeq G' _ _ _ _ _ _ _ _ _ _ Hp' Hkn Hk (e_redTy _ _ _ _ RT) (e_redTy _ _ _ _ RX) Hc'
             (typ_flat_e _ _ _ _ Tb) (typ_flat_e _ _ _ _ Ta)).
  Qed.

  Lemma He_typ_c A1 : redTy G X (topen Pe k A1) k ->
    tyeqk G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) kn ->
    typ G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) a A1 k ->
    typ G (tH Pe k a e) (tid k A1 a (tunbox Pe y)) (kT (lvl k)).
  Proof.
    intros RX Hc Te Tb Ta. pose proof (hp_lock Mflat _ _ Hp) as Hpf.
    destruct (He_tyeq_c _ RX Hc Tb Ta) as (EA & EI).
    pose proof (c_typ_isty _ _ _ _ Hpf Tb) as HA.
    pose proof (ty_conv _ _ _ _ _ Ta (tyeq_flat_c _ Hp _ _ _ EA)) as TaA.
    eapply ty_conv; [exact (ty_He _ _ _ _ _ _ Hp HA TaA Tb Te) | exact EI].
  Qed.
End HC.

Lemma HP_typ_c G P A a b e T kn X x y : haspred G Pc -> rel kn -> redTy G T (tid kP X x y) kn ->
  tyeqk G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) kn ->
  typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
  typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
  typ G (tH P kP a e) (tid kP X (tfint a) y) (kT 0).
Proof.
  intros Hp Hkn RT Hc Te Tb Ta. pose proof (typ_wf _ _ _ _ Te) as Hw.
  pose proof (hp_lock Mflat _ _ Hp) as Hpf.
  pose proof (c_typ_isty _ _ _ _ Hpf Tb) as HA.
  assert (TH : typ G (tH P kP a e) (tid kP (tflat kP A) (tfint a) (tfint b)) (kT (lvl kP))).
  { destruct P; [apply ty_Hc | apply ty_He; [exact Hp|..]]; assumption. }
  eapply ty_conv; [exact TH|]. apply c_tyeq; [exact Hp | exact Hw |].
  set (G' := erestr Pe :: G). assert (Hp' : haspred G' Pe) by apply hp_here.
  pose proof (isty_flat_e _ _ _ HA) as HA'.
  pose proof (flat_isty_e _ _ _ Hp' HA') as HiF.
  destruct (inv_id _ _ _ _ _ _ _ Hp' (rel_notP _ Hkn) (e_redTy _ _ _ _ RT)) as (_ & HX & _ & Ty).
  pose proof (tyeq_prop _ _ _ Hp' HiF HX) as EFX.
  apply tyeq_decode. apply cong_id.
  - apply tyeq_code_e; [exact Hp' | exact EFX].
  - apply eq_refl'. exact (ty_fint _ _ _ _ HA' (typ_flat_e _ _ _ _ Ta)).
  - apply prop_irr; [apply haspred_any; exact Hp' | exact HiF | exact (ty_fint _ _ _ _ HA' (typ_flat_e _ _ _ _ Tb)) |].
    eapply ty_conv; [exact Ty | apply tyeq_sym; exact EFX].
Qed.

(** ** Normal forms record their typing *)

Lemma nfC_typ G t A k v : nfC G t A k v -> typ G t A k.
Proof.
  destruct 1; first [ assumption | match goal with R : redTmC _ _ _ _ _ |- _ => exact (proj1 (proj2 R)) end ].
Qed.

Theorem nfneC_typ_all :
  (forall G t A k v, nfC G t A k v -> True) /\ (forall G w k v, nfcC G w k v -> True) /\
  (forall G n v T kn, nfneC G n v T kn -> haspred G Pc -> typ G n T kn).
Proof.
  apply nfC_ind3; intros; try exact I.
  - (* var *) apply ty_var; assumption.
  - (* app *) match goal with Hp : haspred ?G Pc, Hk : notP ?k, R : redTy ?G _ (tpi _ _ _ _) ?k, Tn : typ ?G _ _ _ |- _ =>
      eapply ty_app; [eassumption | eapply nfC_typ; eassumption |
                      exact (proj2 (proj2 (inv_pi_c _ _ _ Hp (typ_wf _ _ _ _ Tn) Hk _ _ _ _ R)))] end.
  - (* fst *) match goal with Hp : haspred ?G Pc, Hk : notP ?k, R : redTy ?G ?T (tsig _ _ _ _) ?k, Tn : typ ?G _ _ _ |- _ =>
      destruct (inv_sig_c _ _ _ Hp (typ_wf _ _ _ _ Tn) Hk _ _ _ _ R) as (_ & HF & HB) end.
    eapply ty_fst; eassumption.
  - (* snd *) match goal with Hp : haspred ?G Pc, Hk : notP ?k, R : redTy ?G ?T (tsig _ _ _ _) ?k, Tn : typ ?G _ _ _ |- _ =>
      destruct (inv_sig_c _ _ _ Hp (typ_wf _ _ _ _ Tn) Hk _ _ _ _ R) as (_ & HF & HB) end.
    eapply ty_snd; eassumption.
  - (* case *) match goal with Hp : haspred ?G Pc, Ts : typ ?G _ (tsum _ _ _) _, Hs : sumsort _ |- _ =>
      destruct (inv_sum_c _ _ _ Hp (typ_wf _ _ _ _ Ts) (sumsort_notP _ Hs) _ _ _
                  (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Ts))) as (_ & HA & HB);
      eapply ty_case; try eassumption; [eapply c_isty_nfE; [apply hp_var; exact Hp | eassumption] |
                                        eapply nfC_typ; eassumption ..] end.
  - (* J *) match goal with Hp : haspred ?G Pc, Te : typ ?G _ (tid _ _ _ _) _ |- _ =>
      destruct (inv_id_c _ _ (kT (lvl _)) Hp (typ_wf _ _ _ _ Te) I _ _ _ _ (redTy_refl _ _ _ (c_typ_isty _ _ _ _ Hp Te)))
        as (_ & HA & _);
      eapply ty_J; try eassumption; [eapply c_isty_nfE; [unfold Jctx; repeat apply hp_var; exact Hp | eassumption] |
                                     eapply nfC_typ; eassumption ..] end.
  - (* Hc *) eapply Hc_typ_c; try eassumption. eapply nfC_typ; eassumption.
  - (* He *) eapply He_typ_c; try eassumption. eapply nfC_typ; eassumption.
  - (* HP *) eapply HP_typ_c; eassumption.
  - (* exfalso *) apply ty_exfalso; [assumption | eapply c_isty_nfE; eassumption].
  - (* letbox *) match goal with Hp : haspred _ Pc |- typ _ _ _ (kG ?i) =>
      change (kG i) with (kpred Pe i); eapply ty_letbox; [eassumption | eassumption | |];
      [eapply c_isty_nfE; [apply hp_var; exact Hp | eassumption] | eapply nfC_typ; eassumption] end.
Qed.

Corollary nfneC_typ G n v T kn : nfneC G n v T kn -> haspred G Pc -> typ G n T kn.
Proof. apply nfneC_typ_all. Qed.
