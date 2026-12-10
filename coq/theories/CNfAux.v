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
  - (* H *) match goal with Hp : haspred ?G, Ha : nfC (elock Mflat :: ?G) _ _ _ _ |- _ =>
      pose proof (nfC_typ _ _ _ _ _ Ha) as Ta;
      pose proof (c_typ_isty _ _ _ _ (hp_lock Mflat _ Hp) Ta) as HA end.
    eapply ty_H; try eassumption; [eapply nfC_typ; eassumption | eapply nfT_isty; eassumption | eapply nfC_typ; eassumption].
  - (* papp *) match goal with Hp : haspred ?G, Hk : notP ?k, R : redTy ?G _ (tparam _ _ _) ?k |- _ =>
      eapply ty_papp; [exact (proj2 (inv_param _ _ _ _ _ _ Hp Hk R)) | eassumption | eapply nfC_typ; eassumption] end.
  - (* exfalso *) apply ty_exfalso; [assumption | eapply nfT_isty; eassumption].
Qed.

Corollary nfneC_typ G n v T kn : nfneC G n v T kn -> haspred G -> typ G n T kn.
Proof. intros H Hp. exact (proj1 (proj2 (proj2 nfneC_typ_all)) _ _ _ _ _ H Hp). Qed.
