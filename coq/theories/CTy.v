(** * Types at [¶c]-contexts, from layer e.

    At a context [Γ] that proves [¶c] (but maybe not [¶e]), types are
    codes under [¶e] (Decode-Erased) and type equality is code equality
    under [¶e] (Decode-Eq-Erased). So every fact about types at [Γ] comes
    from layer e at [Γ, ¶e], and goes back through these two rules. A
    restriction can be moved to the front of a context by a renaming, so
    the same holds under binders. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps
  NLReWk NLReRefl NValid NFundMain NEInv NNfEAux.

(** ** Moving a restriction to the front *)

Lemma lookup_mid D P G n A k : lookup (D ++ erestr P :: G) n A k -> lookup (D ++ G) n A k.
Proof.
  revert n A k. induction D as [|[B k'|Q] D IH]; intros n A k H; cbn in *.
  - inversion H; subst; assumption.
  - inversion H; subst; [apply look_here | apply look_there, IH; assumption].
  - inversion H; subst. apply look_restr, IH; assumption.
Qed.

Lemma haspred_mid D P G Q : haspred (D ++ erestr P :: G) Q -> haspred (erestr P :: D ++ G) Q.
Proof.
  revert Q. induction D as [|[B k'|R] D IH]; intros Q H; cbn in *.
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
Qed.

Lemma haspred_app D G Q : haspred G Q -> haspred (D ++ G) Q.
Proof.
  intros H. induction D as [|[B k'|R] D IH]; cbn; [exact H | apply hp_var, IH | apply hp_restr, IH].
Qed.

Lemma wren_mid D P G : wf (D ++ G) -> wren (erestr P :: D ++ G) (fun n => n) (D ++ erestr P :: G).
Proof.
  intros Hw. repeat split.
  - constructor; exact Hw.
  - intros n A k H. rewrite ren_id. apply look_restr. exact (lookup_mid _ _ _ _ _ _ H).
  - intros Q H. exact (haspred_mid _ _ _ _ H).
Qed.

(** ** Back from [¶e] *)

Lemma c_isty_mid D G A k : haspred G Pc -> wf (D ++ G) -> isty (D ++ erestr Pe :: G) A k -> isty (D ++ G) A k.
Proof.
  intros Hp Hw H. pose proof (ren_isty _ _ _ _ _ H (wren_mid D Pe G Hw)) as H'. rewrite ren_id in H'.
  apply decode_erased; [exact (haspred_app _ _ _ Hp) | exact (isty_code_e _ _ _ (hp_here _ _) H')].
Qed.

Lemma c_tyeq_mid D G A B k : haspred G Pc -> wf (D ++ G) -> tyeq (D ++ erestr Pe :: G) A B k -> tyeq (D ++ G) A B k.
Proof.
  intros Hp Hw H. pose proof (ren_tyeq _ _ _ _ _ _ H (wren_mid D Pe G Hw)) as H'. rewrite !ren_id in H'.
  apply tyeq_decode_erased; [exact (haspred_app _ _ _ Hp) | exact (tyeq_code_e _ _ _ _ (hp_here _ _) H')].
Qed.

Lemma c_isty G A k : haspred G Pc -> wf G -> isty (erestr Pe :: G) A k -> isty G A k.
Proof. exact (c_isty_mid [] G A k). Qed.

Lemma c_tyeq G A B k : haspred G Pc -> wf G -> tyeq (erestr Pe :: G) A B k -> tyeq G A B k.
Proof. exact (c_tyeq_mid [] G A B k). Qed.

Lemma c_isty1 G F kF A k : haspred G Pc -> wf (evar F kF :: G) ->
  isty (evar F kF :: erestr Pe :: G) A k -> isty (evar F kF :: G) A k.
Proof. exact (c_isty_mid [evar F kF] G A k). Qed.

Lemma c_tyeq1 G F kF A B k : haspred G Pc -> wf (evar F kF :: G) ->
  tyeq (evar F kF :: erestr Pe :: G) A B k -> tyeq (evar F kF :: G) A B k.
Proof. exact (c_tyeq_mid [evar F kF] G A B k). Qed.

(** ** Into [¶e] *)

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

(** Types are codes under [¶e]. *)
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

Lemma inv_closed G A k P k0 A0 : haspred G Pe -> notP k -> redTy G A (tclosed P k0 A0) k ->
  kle (kpred P (lvl k0)) k /\ isty G A0 k0.
Proof. winv_start. Qed.

Lemma inv_ext G A k P k0 A0 b : haspred G Pe -> notP k -> redTy G A (text P k0 A0 b) k ->
  kle (kpred P (lvl k0)) k /\ isty G A0 k0 /\ typ G b A0 k0.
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

  Lemma inv_fall_c i kB F B : redTy G A (tfall i kB F B) k ->
    kle (kpi (kG i) kB) k /\ isty G F (kG i) /\ isty (evar F (kG i) :: G) B kB.
  Proof.
    intros R. destruct (inv_fall _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & HF & HB).
    pose proof (c_isty _ _ _ Hp Hw HF) as HF'.
    split; [exact K | split; [exact HF' | apply c_isty1; [exact Hp | constructor; assumption | exact HB]]].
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
    intros H. apply (c_isty_mid [erestr P] G B kB Hp); [constructor; exact Hw |].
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

  Lemma inv_ext_c P k0 A0 b : redTy G A (text P k0 A0 b) k ->
    kle (kpred P (lvl k0)) k /\ isty G A0 k0 /\ typ (erestr Pe :: G) b A0 k0.
  Proof.
    intros R. destruct (inv_ext _ _ _ _ _ _ _ (hp_here _ _) Hk (e_redTy _ _ _ _ R)) as (K & H1 & H2).
    split; [exact K | split; [apply c_isty; assumption | exact H2]].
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

  Lemma c_inv_fall i kB F Gc : redTy G A (tfall i kB F Gc) k ->
    exists F' G', redTy G B (tfall i kB F' G') k /\ tyeq G F F' (kG i) /\
      (forall D r (w : wren D r G) a, typ D a (ren r F) (kG i) ->
         tyeq D (inst1 (ren (upr r) Gc) a) (inst1 (ren (upr r) G') a) kB).
  Proof.
    intros R. destruct (e_inv_fall (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (F' & G' & R' & EF & Hpw).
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

  Lemma c_inv_ext P k0 A0 b : redTy G A (text P k0 A0 b) k ->
    exists A0' b', redTy G B (text P k0 A0' b') k /\ tyeq G A0 A0' k0 /\ tmeq (erestr Pe :: G) b b' A0 k0.
  Proof.
    intros R. destruct (e_inv_ext (erestr Pe :: G) A B k _ _ _ _ Hp' Hk HAB' (e_redTy _ _ _ _ R)) as (A0' & b' & R' & E0 & Eb).
    exists A0', b'. split; [exact (c_redTy _ _ _ _ Hp Hw R') | split; [apply c_tyeq; assumption | exact Eb]].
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
