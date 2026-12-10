(** * Soundness of normal forms at [¶]-worlds: auxiliary facts and
    neutral eliminations.

    Term and type equalities are built at the [¶]-world itself, from the
    typing that normal forms record and the congruence rules; the
    structure of types and their canonical elements come from layer S. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReCumul NValid NFundMain NFundH NEInv ShapeTransparency
  Presup CTy CNf CNfDet CNfAux CNfRen.

(** ** Sort classes *)

Lemma samecls_notP k k' : samecls k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kle_samecls k k' : kle k k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kle_kcls_samecls k0 kn m : kle k0 (kcls kn m) -> samecls kn k0.
Proof. destruct k0, kn; cbn; tauto. Qed.

Lemma notP_kcls kn m : notP kn -> notP (kcls kn m).
Proof. destruct kn; cbn; tauto. Qed.

Lemma samecls_kcls kn j : samecls kn (kcls kn j).
Proof. destruct kn; exact I. Qed.

Lemma tmeq_samecls G a b A k k' : samecls k k' -> isty G A k -> tmeq G a b A k' -> tmeq G a b A k.
Proof.
  intros Hs HA E. destruct k as [i|], k' as [j|]; cbn in Hs; try contradiction; [| exact E].
  destruct (le_ge_dec j i) as [L|L]; [exact (tmeq_liftT_le _ _ _ _ _ _ L E) | exact (tmeq_lowerT_le _ _ _ _ _ _ L HA E)].
Qed.

Lemma typ_samecls G t A k k' : samecls k k' -> isty G A k -> typ G t A k' -> typ G t A k.
Proof.
  intros Hs HA E. destruct k as [i|], k' as [j|]; cbn in Hs; try contradiction; [| exact E].
  destruct (le_ge_dec j i) as [L|L]; [exact (typ_liftT_le _ _ _ _ _ L E) | exact (typ_lowerT_le _ _ _ _ _ L HA E)].
Qed.

Lemma redTmC_kle G t u A k k' : kle k k' -> redTmC G t u A k -> redTmC G t u A k'.
Proof.
  intros H (R & T1 & T2 & E). pose proof (kle_kleq _ _ H) as Hq.
  repeat split; [exact R | eapply typ_kleq | eapply typ_kleq | eapply tmeq_kleq]; eassumption.
Qed.

(** Composing with the reductions to weak-head normal forms. *)
Lemma redTmC_join G t u w w' A k k2 : samecls k k2 -> isty G A k -> redTmC G t w A k -> redTmC G u w' A k2 ->
  tmeq G w w' A k -> tmeq G t u A k.
Proof.
  intros Hs HA R R' E. eapply Typing.eq_trans; [exact (proj2 (proj2 (proj2 R)))|].
  eapply Typing.eq_trans; [exact E|]. apply Typing.eq_sym. exact (tmeq_samecls _ _ _ _ _ _ Hs HA (proj2 (proj2 (proj2 R')))).
Qed.

(** Two inferred types and their weak-head normal forms. *)
Lemma tyeqk_whnf G T T2 X X2 kn kn2 : samecls kn kn2 -> redTy G T X kn -> redTy G T2 X2 kn2 -> tyeqk G T T2 kn ->
  tyeqk G X X2 kn.
Proof.
  intros Hs R R2 E. eapply tyeqk_trans; [apply tyeqk_sym; exact (tyeqk_of _ _ _ _ _ (samecls_refl _) (proj2 (proj2 (proj2 R))))|].
  eapply tyeqk_trans; [exact E|]. exact (tyeqk_of _ _ _ _ _ Hs (proj2 (proj2 (proj2 R2)))).
Qed.

(** ** Types of formers *)

Lemma isty_exists_c G kA kB F B : isty G F kA -> isty (evar F kA :: G) B kB ->
  tyeq (erestr :: elock Msharp :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
  isty G (texists kA kB F B) (kpi kA kB).
Proof. intros HF HB HC. apply decode, ty_existsform; [apply isty_code; exact HF | apply isty_code; exact HB | exact HC]. Qed.

(** Canonical form of [refl], from layer S. *)
Lemma canon_refl_c G A k kA A0 a b x : haspred G -> notP k -> redTy G A (tid kA A0 a b) k -> typ G (trefl kA x) A k ->
  tmeq G a x A0 kA /\ tmeq G b x A0 kA.
Proof.
  intros Hp Hk R Ht. pose proof (inv_id _ _ _ _ _ _ _ Hp Hk R) as (Hkle & _).
  assert (Hr : rel k) by (destruct k; cbn in Hkle |- *; tauto).
  destruct (canon_refl _ _ _ _ _ _ _ _ _ Hp Hr R Ht) as (_ & E1 & E2). split; assumption.
Qed.

(** ** Context conversion *)

Lemma nfT_Jctx G A A2 kA B kB v : haspred G -> nfT (Jctx G A2 kA) B kB v -> isty G A kA -> tyeq G A A2 kA ->
  nfT (Jctx G A kA) B kB v.
Proof.
  intros Hp H HA E. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp E)) as HA2.
  assert (cv : convc (Jctx G A kA) (upr_n 3 (fun n => n)) (Jctx G A2 kA)).
  { split; [exact (wrenc_Jctx_conv _ _ _ _ Hp HA E) | split; [| apply upr_n_id]].
    exact (wrenc_Jctx_conv _ _ _ _ Hp HA2 (tyeq_sym _ _ _ _ E)). }
  assert (HpJ : haspred (Jctx G A2 kA)) by (unfold Jctx; repeat apply hp_var; exact Hp).
  pose proof (nfT_renc _ _ _ _ _ _ H HpJ cv) as H'.
  rewrite !(ren_var_id _ (upr_n 3 (fun n => n))) in H' by apply upr_n_id. exact H'.
Qed.

Lemma nfT_Hctx G A A2 k a a2 C kC v : haspred G -> nfT (Hctx G A2 k a2) C kC v ->
  isty (elock Mflat :: G) A k -> tyeq (elock Mflat :: G) A A2 k ->
  typ (elock Mflat :: G) a A k -> tmeq (elock Mflat :: G) a a2 A k -> nfT (Hctx G A k a) C kC v.
Proof.
  intros Hp H HA E Ta Ea. pose proof (proj2 (c_tyeq_isty _ _ _ _ (hp_lock Mflat _ Hp) E)) as HA2.
  pose proof (tmeq_typ_r _ _ _ _ _ Ea) as Ta2.
  assert (Hr : forall n, upr (upr (fun n => n)) n = n) by (intros [|[|n]]; reflexivity).
  assert (cv : convc (Hctx G A k a) (upr (upr (fun n => n))) (Hctx G A2 k a2)).
  { split; [|split; [| exact Hr]].
    - exact (Hctx_conv_wrenc _ _ _ _ _ _ HA2 HA E (ty_conv _ _ _ _ _ Ta2 E) (ty_conv _ _ _ _ _ Ta E)
               (eq_conv _ _ _ _ _ _ Ea E)).
    - exact (Hctx_conv_wrenc _ _ _ _ _ _ HA HA2 (tyeq_sym _ _ _ _ E) Ta Ta2 (Typing.eq_sym _ _ _ _ _ Ea)). }
  assert (HpH : haspred (Hctx G A2 k a2)) by (unfold Hctx; apply hp_var, hp_crisp, Hp).
  pose proof (nfT_renc _ _ _ _ _ _ H HpH cv) as H'.
  rewrite !(ren_var_id _ _ Hr) in H'. exact H'.
Qed.

(** The constancy premise, converted along its domain. *)
Lemma cst_conv G A A2 b kA k : isty G A kA -> tyeq G A A2 kA ->
  tyeq (erestr :: elock Msharp :: evar (wk A2) kA :: evar A2 kA :: G) (wk b) (ren (upr S) b) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) k.
Proof.
  intros HA EA Hc. pose proof (isty_wf _ _ _ HA) as Hw.
  assert (EA' : tyeq G A (ren (fun n => n) A2) kA) by (rewrite ren_id; exact EA).
  pose proof (wrenc_lctx_conv _ _ _ _ _ _ (wrenc_id _ Hw) HA EA') as w.
  pose proof (renc_tyeq _ _ _ _ _ _ Hc w) as H.
  rewrite !(ren_var_id _ (upr (upr (fun n => n)))) in H by (intros [|[|n]]; reflexivity).
  exact H.
Qed.

(** ** Soundness of neutral eliminations *)

Section NeSoundC.
  Variables (G : ctx) (Hp : haspred G).

  Lemma L_app_c kB n a va T kn kA F B n2 a2 T2 kn2 kA2 F2 B2 :
    notP kn -> redTy G T (tpi kA kB F B) kn -> redTy G T2 (tpi kA2 kB F2 B2) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn -> (forall k2 u, nfC G u F k2 va -> samecls kA k2 -> tmeq G a u F kA) ->
    nfC G a2 F2 kA2 va ->
    tyeq G (inst1 B a) (inst1 B2 a2) kB /\ tmeq G (tapp kB n a) (tapp kB n2 a2) (inst1 B a) kB.
  Proof.
    intros Hkn R R2 Hs ET En IHa Ha2.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (e_inv_pi _ _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as E1 E2 E3. subst kA2 F2 B2.
    pose proof (nfC_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EF)) as Ha2'.
    pose proof (IHa _ _ Ha2' (samecls_refl _)) as Ea.
    destruct (inv_pi _ _ _ _ _ _ _ Hp Hkn R) as (Hkle & HF & HB).
    split.
    - eapply tyeq_trans; [exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) Ea)|].
      exact (body_at _ _ _ _ _ _ _ Hpw (nfC_typ _ _ _ _ _ Ha2')).
    - eapply cong_app; [exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_pi_c _ _ _ _ _ HF HB) En) | exact Ea | exact HB].
  Qed.

  Lemma L_sig_c kA kB n T kn F B n2 T2 kn2 F2 B2 :
    notP kn -> redTy G T (tsig kA kB F B) kn -> redTy G T2 (tsig kA kB F2 B2) kn2 -> samecls kn kn2 ->
    tyeqk G T T2 kn -> tmeq G n n2 T kn -> typ G n2 (tsig kA kB F2 B2) (ksig kA kB) ->
    tyeq G F F2 kA /\ tmeq G (tfst kA kB n) (tfst kA kB n2) F kA /\
    tyeq G (inst1 B (tfst kA kB n)) (inst1 B2 (tfst kA kB n2)) kB /\
    tmeq G (tsnd kA kB n) (tsnd kA kB n2) (inst1 B (tfst kA kB n)) kB.
  Proof.
    intros Hkn R R2 Hs ET En Tn2.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (e_inv_sig _ _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiX)) as (F' & B' & R' & EF & Hpw).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as E2 E3. subst F2 B2.
    destruct (inv_sig _ _ _ _ _ _ _ Hp Hkn R) as (Hkle & HF & HB).
    destruct (inv_sig _ _ _ _ _ _ _ Hp (samecls_notP _ _ Hs Hkn) R2) as (_ & HF2 & HB2).
    pose proof (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_sig_c _ _ _ _ _ HF HB) En) as Es.
    pose proof (cong_fst _ _ _ _ _ _ _ Es HF HB) as Ef.
    assert (Tf2 : typ G (tfst kA kB n2) F kA).
    { eapply ty_conv; [eapply ty_fst; [exact Tn2 | exact HF2 | exact HB2] | apply tyeq_sym; exact EF]. }
    split; [exact EF|]. split; [exact Ef|]. split.
    - eapply tyeq_trans; [exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp (tyeq_refl _ _ _ HB) Ef)|].
      exact (body_at _ _ _ _ _ _ _ Hpw Tf2).
    - exact (cong_snd _ _ _ _ _ _ _ Es HF HB).
  Qed.

  Lemma L_case_c k kC A B C l r n T kn vC vl vr A2 B2 C2 l2 r2 n2 T2 kn2 :
    notP kn -> tyeqk G T (tsum k A B) kn -> typ G n (tsum k A B) k -> sumsort k ->
    (forall C', nfT (evar (tsum k A B) k :: G) C' kC vC -> tyeq (evar (tsum k A B) k :: G) C C' kC) ->
    samecls kn kn2 -> tyeqk G T2 (tsum k A2 B2) kn2 -> tyeqk G T T2 kn -> tmeq G n n2 T kn ->
    nfT (evar (tsum k A2 B2) k :: G) C2 kC vC ->
    (forall k2 u, nfC (evar A k :: G) u (subst (sinlI k) C) k2 vl -> samecls kC k2 ->
       tmeq (evar A k :: G) l u (subst (sinlI k) C) kC) ->
    nfC (evar A2 k :: G) l2 (subst (sinlI k) C2) kC vl ->
    (forall k2 u, nfC (evar B k :: G) u (subst (sinrI k) C) k2 vr -> samecls kC k2 ->
       tmeq (evar B k :: G) r u (subst (sinrI k) C) kC) ->
    nfC (evar B2 k :: G) r2 (subst (sinrI k) C2) kC vr ->
    tyeq G (inst1 C n) (inst1 C2 n2) kC /\
    tmeq G (tcase k kC A B C l r n) (tcase k kC A2 B2 C2 l2 r2 n2) (inst1 C n) kC.
  Proof.
    intros Hkn Hc Tn Hs IHC Hs2 Hc2 ET En HC2 IHl Hl2 IHr Hr2.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_samecls _ _ _ _ _ (samecls_sym _ _ Hs2) Hc2)))
      as [m Em].
    pose proof (c_typ_isty _ _ _ _ Hp Tn) as HS.
    destruct (inv_sum _ _ _ _ _ _ Hp (sumsort_notP _ Hs) (redTy_refl _ _ _ HS)) as (_ & HA & HB).
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiS.
    destruct (e_inv_sum _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiS)) as (A1' & A2' & R' & EA & EB).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as <- <-.
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HSj.
    destruct (inv_sum _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) (redTy_refl _ _ _ HSj)) as (Hkj & _ & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HS) as Es.
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as HA2. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EB)) as HB2.
    assert (ESum : tyeq G (tsum k A B) (tsum k A2 B2) k)
      by (apply tyeq_sum; [exact EA | exact EB | apply isty_sum_c; assumption ..]).
    pose proof (IHC _ (nfT_ctx _ _ _ _ _ _ _ HC2 Hp HS ESum)) as EC.
    pose proof (IHl _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hl2 Hp HA EA) (hp_var _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinl_tyeq _ _ _ _ _ _ _ Hp Hs HA HB EC))) (samecls_refl _)) as El.
    pose proof (IHr _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hr2 Hp HB EB) (hp_var _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (sinr_tyeq _ _ _ _ _ _ _ Hp Hs HA HB EC))) (samecls_refl _)) as Er.
    split; [exact (inst_tyeq_c _ _ _ _ _ _ _ _ Hp EC Es)
           | exact (cong_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs EA EB EC El Er Es)].
  Qed.

  Lemma L_J_c kA kB A B d a b e T kn vB vd va vb A2 B2 d2 a2 b2 e2 T2 kn2 :
    notP kn -> tyeqk G T (tid kA A a b) kn -> typ G e (tid kA A a b) (kT (lvl kA)) ->
    (forall B', nfT (Jctx G A kA) B' kB vB -> tyeq (Jctx G A kA) B B' kB) ->
    samecls kn kn2 -> tyeqk G T2 (tid kA A2 a2 b2) kn2 -> tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    nfT (Jctx G A2 kA) B2 kB vB ->
    (forall k2 u, nfC (evar A kA :: G) u (reflinst kA B) k2 vd -> samecls kB k2 ->
       tmeq (evar A kA :: G) d u (reflinst kA B) kB) ->
    nfC (evar A2 kA :: G) d2 (reflinst kA B2) kB vd ->
    (forall k2 u, nfC G u A k2 va -> samecls kA k2 -> tmeq G a u A kA) -> nfC G a2 A2 kA va ->
    (forall k2 u, nfC G u A k2 vb -> samecls kA k2 -> tmeq G b u A kA) -> nfC G b2 A2 kA vb ->
    tyeq G (inst3 B a b e) (inst3 B2 a2 b2 e2) kB /\
    tmeq G (tJ kA kB A B d a b e) (tJ kA kB A2 B2 d2 a2 b2 e2) (inst3 B a b e) kB.
  Proof.
    intros Hkn Hc Te IHB Hs2 Hc2 ET En HB2 IHd Hd2 IHa Ha2 IHb Hb2.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_samecls _ _ _ _ _ (samecls_sym _ _ Hs2) Hc2)))
      as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiI.
    destruct (e_inv_id _ _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiI)) as (A0' & a' & b' & R' & EA & _ & _).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as <- <- <-.
    pose proof (c_typ_isty _ _ _ _ Hp Te) as HI.
    destruct (inv_id _ _ (kT (lvl kA)) _ _ _ _ Hp Logic.I (redTy_refl _ _ _ HI)) as (_ & HA & _).
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HIj.
    destruct (inv_id _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) (redTy_refl _ _ _ HIj)) as (Hkj & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HI) as Ee.
    pose proof (IHa _ _ (nfC_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Ea.
    pose proof (IHb _ _ (nfC_conv _ _ _ _ _ _ Hb2 Hp (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Eb.
    pose proof (IHB _ (nfT_Jctx _ _ _ _ _ _ _ Hp HB2 HA EA)) as EB.
    pose proof (IHd _ _ (nfC_conv _ _ _ _ _ _ (nfC_ctx _ _ _ _ _ _ _ _ Hd2 Hp HA EA) (hp_var _ _ _ Hp)
                         (tyeq_sym _ _ _ _ (reflinst_tyeq _ _ _ _ _ _ Hp HA EB))) (samecls_refl _)) as Ed.
    split; [exact (inst3_tyeq _ _ _ _ _ _ _ _ _ _ _ _ Hp HA EB Ea Eb Ee)
           | exact (cong_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EA EB Ed Ea Eb Ee)].
  Qed.

  Lemma L_H_c k kC A C d a b e T kn vC vd va vb A2 C2 d2 a2 b2 e2 T2 kn2 :
    notP kn -> tyeqk G T (Hid k A a b) kn -> typ G e (Hid k A a b) (kT (lvl k)) ->
    (forall C', nfT (Hctx G A k a) C' kC vC -> tyeq (Hctx G A k a) C C' kC) ->
    samecls kn kn2 -> tyeqk G T2 (Hid k A2 a2 b2) kn2 -> tyeqk G T T2 kn -> tmeq G e e2 T kn ->
    nfT (Hctx G A2 k a2) C2 kC vC ->
    (forall k2 u, nfC G u (inst2 C a (trefl k (tfint (tbox a)))) k2 vd -> samecls kC k2 ->
       tmeq G d u (inst2 C a (trefl k (tfint (tbox a)))) kC) ->
    nfC G d2 (inst2 C2 a2 (trefl k (tfint (tbox a2)))) kC vd ->
    nfC (elock Mflat :: G) a A k va ->
    (forall k2 u, nfC (elock Mflat :: G) u A k2 va -> samecls k k2 -> tmeq (elock Mflat :: G) a u A k) ->
    nfC (elock Mflat :: G) a2 A2 k va ->
    (forall k2 u, nfC (elock Mflat :: G) u A k2 vb -> samecls k k2 -> tmeq (elock Mflat :: G) b u A k) ->
    nfC (elock Mflat :: G) b2 A2 k vb ->
    tyeq G (inst2 C b e) (inst2 C2 b2 e2) kC /\
    tmeq G (tH k kC A C d a b e) (tH k kC A2 C2 d2 a2 b2 e2) (inst2 C b e) kC.
  Proof.
    intros Hkn Hc Te IHC Hs2 Hc2 ET En HC2 IHd Hd2 Ha IHa Ha2 IHb Hb2.
    pose proof (hp_lock Mflat _ Hp) as Hpf. pose proof (typ_wf _ _ _ _ Te) as Hw.
    unfold Hid in *.
    pose proof (tyeqk_trans _ _ _ _ _ (tyeqk_sym _ _ _ _ Hc) (tyeqk_trans _ _ _ _ _ ET (tyeqk_samecls _ _ _ _ _ (samecls_sym _ _ Hs2) Hc2)))
      as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiI.
    destruct (e_inv_id _ _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiI)) as (A0' & a' & b' & R' & EF & _ & _).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as <- <- <-.
    (* the types of the endpoints *)
    pose proof (nfC_typ _ _ _ _ _ Ha) as Ta. pose proof (c_typ_isty _ _ _ _ Hpf Ta) as HA.
    pose proof (c_typ_isty _ _ _ _ Hpf (nfC_typ _ _ _ _ _ Ha2)) as HA2.
    pose proof (st_flat_open G Hw Hp A k (isty_flat_out _ _ _ HA)) as SA.
    pose proof (st_flat_open G Hw Hp A2 k (isty_flat_out _ _ _ HA2)) as SA2.
    pose proof (tyeq_flat_in _ _ _ _ Hp (tyeq_trans _ _ _ _ _ (tyeq_sym _ _ _ _ SA) (tyeq_trans _ _ _ _ _ EF SA2))) as EA.
    pose proof (IHa _ _ (nfC_conv _ _ _ _ _ _ Ha2 Hpf (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Ea.
    pose proof (IHb _ _ (nfC_conv _ _ _ _ _ _ Hb2 Hpf (tyeq_sym _ _ _ _ EA)) (samecls_refl _)) as Eb.
    (* the path *)
    pose proof (c_typ_isty _ _ _ _ Hp Te) as HI.
    pose proof Hc as [j Ej].
    pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp Ej)) as HIj.
    destruct (inv_id _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) (redTy_refl _ _ _ HIj)) as (Hkj & _).
    pose proof (tmeq_tyeqk _ _ _ _ _ _ _ (kle_kcls_samecls _ _ _ Hkj) En Hc HI) as Ee.
    (* the motive and the base case *)
    pose proof (IHC _ (nfT_Hctx _ _ _ _ _ _ _ _ _ Hp HC2 HA EA Ta Ea)) as EC.
    pose proof (proj2 (c_tyeq_isty _ _ _ _ (hp_var _ _ _ (hp_crisp _ _ _ Hp)) EC)) as HC'.
    pose proof (instH_base_cong _ _ _ _ _ _ _ _ HA Ta Ea HC' EC) as Ebase.
    pose proof (IHd _ _ (nfC_conv _ _ _ _ _ _ Hd2 Hp (tyeq_sym _ _ _ _ Ebase)) (samecls_refl _)) as Ed.
    split; [exact (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HA Ta HC' EC Eb Ee)
           | exact (cong_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ EA EC Ed Ea Eb Ee)].
  Qed.

  Lemma L_papp_c kI k F a va T kn I0 F2 a2 T2 kn2 I02 :
    notP kn -> redTy G T (tparam kI k I0) kn -> typ G F (tparam kI k I0) (kpi kI (usort k)) ->
    samecls kn kn2 -> redTy G T2 (tparam kI k I02) kn2 -> nfC G a2 I02 kI va ->
    tyeqk G T T2 kn -> tmeq G F F2 T kn ->
    (forall k2 u, nfC G u I0 k2 va -> samecls kI k2 -> tmeq G a u I0 kI) ->
    tmeq G (tpapp kI k F a) (tpapp kI k F2 a2) (tsort k) (usort k).
  Proof.
    intros Hkn R TF Hs R2 Ha2 ET En IHa.
    destruct (tyeqk_whnf _ _ _ _ _ _ _ Hs R R2 ET) as [m Em].
    pose proof (proj1 (c_tyeq_isty _ _ _ _ Hp Em)) as HiX.
    destruct (e_inv_param _ _ _ _ _ _ _ Hp (notP_kcls _ _ Hkn) Em (redTy_refl _ _ _ HiX)) as (I' & R' & EI).
    apply redTy_whnf_eq in R'; [| exact Logic.I]. injection R' as <-.
    pose proof (IHa _ _ (nfC_conv _ _ _ _ _ _ Ha2 Hp (tyeq_sym _ _ _ _ EI)) (samecls_refl _)) as Ea.
    destruct (inv_param _ _ _ _ _ _ Hp Hkn R) as (Hkle & HI).
    apply (cong_papp _ I0); [exact HI | | exact Ea].
    exact (tmeq_down _ _ _ _ _ _ _ R Hkle (isty_param_c _ _ _ _ HI) En).
  Qed.
End NeSoundC.
