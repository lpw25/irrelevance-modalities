(** * A certified normaliser for annotated terms.

    [nf k t] normalises [t] with fuel [k]: it normalises the subterms of
    every node (not the annotations, which are erased anyway) and
    contracts β, fst/snd-β, case-β and J-β redexes, and drops
    ascriptions. A redex is
    contracted only when the annotations of the eliminator and of the
    introduction form agree after erasure (and, for [J], when the two
    endpoints [a] and [b] of the annotation agree): then the premises of
    the computation rule of [N] are available from the annotated typing
    of the redex, without inversion or injectivity.

    [nf_sound]: if [aty G t T] then [aty G (nf k t) T] and
    [teq G (er t) (er (nf k t)) T]. Running out of fuel only leaves
    redexes in place. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas RDCheck RDACheckSyn RDACheckTy.

Definition eqa (A B : atm) : bool := ttm_beq (er A) (er B).

Lemma eqa_true A B : eqa A B = true -> er A = er B.
Proof. apply ttm_eqb_true. Qed.

(** ** Head reduction of normalised nodes *)

Definition beta_red (A B f a : atm) : option atm :=
  match f with
  | aLam A' B' b => if eqa A' A && eqa B' B then Some (ainst b a) else None
  | _ => None
  end.

Definition fst_red (A B p : atm) : option atm :=
  match p with
  | aPair A' B' a _ => if eqa A' A && eqa B' B then Some a else None
  | _ => None
  end.

Definition snd_red (A B p : atm) : option atm :=
  match p with
  | aPair A' B' _ b => if eqa A' A && eqa B' B then Some b else None
  | _ => None
  end.

Definition case_red (A B l r s : atm) : option atm :=
  match s with
  | aInl A' B' a => if eqa A' A && eqa B' B then Some (ainst l a) else None
  | aInr A' B' a => if eqa A' A && eqa B' B then Some (ainst r a) else None
  | _ => None
  end.

Definition j_red (a b d e : atm) : option atm :=
  match e with
  | aRefl => if eqa a b then Some d else None
  | _ => None
  end.

Fixpoint nf (k : nat) (t : atm) {struct k} : atm :=
  match k with 0 => t | S k =>
  match t with
  | aPi A B => aPi (nf k A) (nf k B)
  | aLam A B b => aLam A B (nf k b)
  | aApp A B f a =>
      let f' := nf k f in let a' := nf k a in
      match beta_red A B f' a' with Some u => nf k u | None => aApp A B f' a' end
  | aSig A B => aSig (nf k A) (nf k B)
  | aPair A B a b => aPair A B (nf k a) (nf k b)
  | aFst A B p =>
      let p' := nf k p in match fst_red A B p' with Some u => u | None => aFst A B p' end
  | aSnd A B p =>
      let p' := nf k p in match snd_red A B p' with Some u => u | None => aSnd A B p' end
  | aSum A B => aSum (nf k A) (nf k B)
  | aInl A B a => aInl A B (nf k a)
  | aInr A B a => aInr A B (nf k a)
  | aCase A B P l r s =>
      let P' := nf k P in let l' := nf k l in let r' := nf k r in let s' := nf k s in
      match case_red A B l' r' s' with Some u => nf k u | None => aCase A B P' l' r' s' end
  | aId A a b => aId (nf k A) (nf k a) (nf k b)
  | aJ A a b P d e =>
      let P' := nf k P in let d' := nf k d in let e' := nf k e in
      match j_red a b d' e' with Some u => u | None => aJ A a b P' d' e' end
  | aSq A => aSq (nf k A)
  | aAsc _ a => nf k a
  | _ => t
  end end.

(** ** Inversion of the head-reduction functions (on syntax) *)

Ltac red_inv :=
  intros H; repeat match goal with
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
  | H : eqa _ _ = true |- _ => apply eqa_true in H
  end;
  match goal with H : Some _ = Some _ |- _ => injection H as <- end;
  repeat eexists; eauto.

Lemma beta_red_some A B f a u : beta_red A B f a = Some u ->
  exists A' B' b, f = aLam A' B' b /\ er A' = er A /\ er B' = er B /\ u = ainst b a.
Proof. unfold beta_red. red_inv. Qed.

Lemma fst_red_some A B p u : fst_red A B p = Some u ->
  exists A' B' b, p = aPair A' B' u b /\ er A' = er A /\ er B' = er B.
Proof. unfold fst_red. red_inv. Qed.

Lemma snd_red_some A B p u : snd_red A B p = Some u ->
  exists A' B' a, p = aPair A' B' a u /\ er A' = er A /\ er B' = er B.
Proof. unfold snd_red. red_inv. Qed.

Lemma case_red_some A B l r s u : case_red A B l r s = Some u ->
  (exists A' B' a, s = aInl A' B' a /\ er A' = er A /\ er B' = er B /\ u = ainst l a) \/
  (exists A' B' a, s = aInr A' B' a /\ er A' = er A /\ er B' = er B /\ u = ainst r a).
Proof.
  unfold case_red. intros H. destruct s; try discriminate;
    destruct (eqa s1 A) eqn:E1; destruct (eqa s2 B) eqn:E2; cbn in H; try discriminate;
    injection H as <-; apply eqa_true in E1, E2; [left | right]; repeat eexists; eauto.
Qed.

Lemma j_red_some a b d e u : j_red a b d e = Some u -> e = aRefl /\ er a = er b /\ u = d.
Proof.
  unfold j_red. intros H. destruct e; try discriminate. destruct (eqa a b) eqn:E; [|discriminate].
  injection H as <-. apply eqa_true in E. auto.
Qed.

(** ** Derived rules of [N] used by the normaliser *)

Lemma func_sort G A B a a' s1 s2 : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> teq G a a' A ->
  teq G (tinst B a) (tinst B a') (tSort s2).
Proof. intros HA HB Ha. exact (E_func G A B (tSort s2) a a' s1 HA HB Ha). Qed.

Lemma C_sig_gen G A A' B B' s1 s2 s : tty G A (tSort s1) -> teq G A A' (tSort s1) -> teq (A :: G) B B' (tSort s2) ->
  sigsort s1 s2 = Some s -> teq G (tSig A B) (tSig A' B') (tSort s).
Proof.
  intros HA EA EB E. destruct s1, s2; cbn in E; try discriminate; injection E as <-.
  - exact (C_sig _ _ _ _ _ _ _ HA EA EB).
  - exact (C_sig _ _ _ _ _ _ _ HA EA EB).
  - eapply C_sigS; eauto.
Qed.

Lemma C_pair_gen G A B a a' b b' s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  teq G a a' A -> teq G b b' (tinst B a) -> tty G a A -> tty G b (tinst B a) -> tty G a' A -> tty G b' (tinst B a') ->
  teq G (tPair a b) (tPair a' b') (tSig A B).
Proof.
  intros HA HB E Ea Eb Ha Hb Ha' Hb'. destruct s1, s2; cbn in E; try discriminate.
  - eapply C_pair; eauto.
  - eapply C_pair; eauto.
  - apply E_irr; [eapply TTyping.T_sigS; eauto | eapply TTyping.T_pairS; eauto | eapply TTyping.T_pairS; eauto].
Qed.

Lemma E_fst_gen G A B a b s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G a A -> tty G b (tinst B a) -> teq G (tFst (tPair a b)) a A.
Proof.
  intros HA HB E Ha Hb. destruct s1, s2; cbn in E; try discriminate.
  - eapply E_fst; eauto.
  - eapply E_fst; eauto.
  - apply E_irr; [exact HA | eapply T_fst; eapply TTyping.T_pairS; eauto | exact Ha].
Qed.

Lemma E_snd_gen G A B a b s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G a A -> tty G b (tinst B a) -> teq G (tSnd (tPair a b)) b (tinst B (tFst (tPair a b))).
Proof.
  intros HA HB E Ha Hb.
  pose proof (E_fst_gen _ _ _ _ _ _ _ _ HA HB E Ha Hb) as Ef.
  pose proof (func_sort _ _ _ _ _ _ _ HA HB Ef) as EB.
  destruct s1, s2; cbn in E; try discriminate.
  - eapply E_conv; [eapply E_snd; eauto | apply E_sym; exact EB].
  - eapply E_conv; [eapply E_snd; eauto | apply E_sym; exact EB].
  - assert (Hp : tty G (tPair a b) (tSig A B)) by (eapply TTyping.T_pairS; eauto).
    apply E_irr.
    + exact (T_subst G A B (tSort TS) _ _ HA HB (T_fst _ _ _ _ Hp)).
    + eapply T_snd; exact Hp.
    + eapply T_conv; [exact Hb | apply E_sym; exact EB].
Qed.

Lemma sbs_id G : twf G -> sbs tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply T_var; auto. Qed.

Lemma sbs_inst G A a : twf G -> tty G a A -> sbs (scons a tV) G (A :: G).
Proof. intros HG Ha. apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Ha]. Qed.

Lemma sbs_J G A a b e : twf G -> tty G b A -> tty G e (tId A a b) -> sbs (scons e (scons b tV)) G (Jctx A a G).
Proof.
  intros HG Hb He. apply sbs_scons; [exact HG | apply sbs_inst; auto |].
  cbn. unfold twk. rewrite !tsubst_tren. rewrite !(tsubst_id_ext (fun n => scons b tV (S n))) by reflexivity.
  exact He.
Qed.

Lemma sbs_sinl G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> sbs sinl (A :: G) (tSum A B :: G).
Proof.
  intros HA HB. assert (HG : twf (A :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HA]).
  apply sbs_scons; [exact HG | eapply sbs_wk; eauto |].
  rewrite <- tren_as_tsubst. fold (twk (tSum A B)). cbn.
  eapply T_inl; [eapply T_var; [exact HG | reflexivity] | eapply T_wk'; [exact HB | exact HA | reflexivity]].
Qed.

Lemma sbs_sinr G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> sbs sinr (B :: G) (tSum A B :: G).
Proof.
  intros HA HB. assert (HG : twf (B :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HB]).
  apply sbs_scons; [exact HG | eapply sbs_wk; eauto |].
  rewrite <- tren_as_tsubst. fold (twk (tSum A B)). cbn.
  eapply T_inr; [eapply T_var; [exact HG | reflexivity] | eapply T_wk'; [exact HA | exact HB | reflexivity]].
Qed.

Lemma sinl_inst P a : tinst (tsubst sinl P) a = tinst P (tInl a).
Proof. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sinr_inst P a : tinst (tsubst sinr P) a = tinst P (tInr a).
Proof. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma seqs_id G : twf G -> seqs tV tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply E_refl, T_var; auto. Qed.

(** ** Soundness of the normaliser *)

Lemma refl_ok G t T : aty G t T -> aty G t T /\ teq G (er t) (er t) T.
Proof. intros H. split; [exact H | apply E_refl, aty_sound, H]. Qed.

Ltac ty_of H := exact (aty_sound _ _ _ H).

Lemma seqs_J G A a b e e' : twf G -> tty G b A -> teq G e e' (tId A a b) ->
  seqs (scons e (scons b tV)) (scons e' (scons b tV)) G (Jctx A a G).
Proof.
  intros HG Hb Ee. apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG | rewrite tsubst_id; apply E_refl, Hb]|].
  cbn. unfold twk. rewrite !tsubst_tren. rewrite !(tsubst_id_ext (fun n => scons b tV (S n))) by reflexivity.
  exact Ee.
Qed.

Theorem nf_sound k : forall t G T, aty G t T -> aty G (nf k t) T /\ teq G (er t) (er (nf k t)) T.
Proof.
  induction k as [|k IH]; intros t G T H; [apply refl_ok, H|].
  destruct t; cbn [nf]; try (apply refl_ok, H); cbn [aty] in H.
  (* Π *)
  - destruct H as (s1 & s2 & HA & HB & Hc).
    destruct (IH _ _ _ HA) as [HA' EA]. destruct (IH _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2. split; [exact HA'|]. split; [|exact Hc].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_pi; [ty_of HA | exact EA | exact EB] | exact Hc].
  (* λ *)
  - destruct H as (s1 & s2 & HA & HB & Hb & Hc).
    destruct (IH _ _ _ Hb) as [Hb' Eb]. split.
    + exists s1, s2. repeat split; assumption.
    + eapply eq_c; [eapply C_lam; [ty_of HA | exact Eb] | exact Hc].
  (* application *)
  - destruct H as (s1 & s2 & HA & HB & Hf & Ha & Hc).
    destruct (IH _ _ _ Hf) as [Hf' Ef]. destruct (IH _ _ _ Ha) as [Ha' Ea].
    assert (Hc' : conv G (tinst (er t2) (er (nf k t4))) T).
    { eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ea] | exact Hc]. }
    assert (E1 : teq G (er (aApp t1 t2 t3 t4)) (er (aApp t1 t2 (nf k t3) (nf k t4))) T).
    { eapply eq_c; [eapply C_app; [exact Ef | exact Ea] | exact Hc]. }
    destruct (beta_red t1 t2 (nf k t3) (nf k t4)) as [u|] eqn:Eb.
    + apply beta_red_some in Eb as (A' & B' & b & Ef' & EA' & EB' & ->).
      rewrite Ef' in Hf', E1. cbn [aty] in Hf'. destruct Hf' as (s1' & s2' & _ & _ & Hb & _).
      rewrite EA', EB' in Hb.
      pose proof (aty_inst _ _ _ _ _ Hb Ha') as Hu.
      destruct (IH _ _ _ Hu) as [Hu' Eu].
      split; [eapply aty_conv; [exact Hu' | exact Hc']|].
      eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
      eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
      eapply E_beta; [ty_of HA | ty_of Hb | ty_of Ha'].
    + split; [|exact E1]. exists s1, s2. repeat split; assumption.
  (* Σ *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hc).
    destruct (IH _ _ _ HA) as [HA' EA]. destruct (IH _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2, s. split; [exact HA'|]. split; [|split; assumption].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_sig_gen; [ty_of HA | exact EA | exact EB | exact Hs] | exact Hc].
  (* pairs *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Ha & Hb & Hc).
    destruct (IH _ _ _ Ha) as [Ha' Ea]. destruct (IH _ _ _ Hb) as [Hb' Eb].
    assert (Hb'' : aty G (nf k t4) (tinst (er t2) (er (nf k t3)))).
    { eapply aty_conv; [exact Hb' | eapply conv_eq, func_sort; [ty_of HA | ty_of HB | exact Ea]]. }
    split.
    + exists s1, s2, s. repeat split; assumption.
    + eapply eq_c; [eapply C_pair_gen; [ty_of HA | ty_of HB | exact Hs | exact Ea | exact Eb | ty_of Ha | ty_of Hb
                                         | ty_of Ha' | ty_of Hb''] | exact Hc].
  (* first projection *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (IH _ _ _ Hp) as [Hp' Ep].
    assert (E1 : teq G (er (aFst t1 t2 t3)) (er (aFst t1 t2 (nf k t3))) T).
    { eapply eq_c; [eapply C_fst; exact Ep | exact Hc]. }
    destruct (fst_red t1 t2 (nf k t3)) as [u|] eqn:Er.
    + apply fst_red_some in Er as (A' & B' & b & Ep' & EA' & EB').
      rewrite Ep' in Hp', E1. cbn [aty] in Hp'. destruct Hp' as (s1' & s2' & s' & HA2 & HB2 & Hs2 & Hu & Hb & _).
      pose proof (aty_sound _ _ _ HA2) as TA. pose proof (aty_sound _ _ _ HB2) as TB.
      rewrite EA' in TA, TB, Hu. rewrite EB' in TB, Hb.
      split; [eapply aty_conv; [exact Hu | exact Hc]|].
      eapply E_trans; [exact E1|]. eapply eq_c; [|exact Hc]. cbn [er].
      eapply E_fst_gen; [exact TA | exact TB | exact Hs2 | ty_of Hu | ty_of Hb].
    + split; [|exact E1]. exists s1, s2, s. repeat split; assumption.
  (* second projection *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (IH _ _ _ Hp) as [Hp' Ep].
    assert (Ef : teq G (tFst (er t3)) (tFst (er (nf k t3))) (er t1)) by (eapply C_fst; exact Ep).
    assert (Hc' : conv G (tinst (er t2) (tFst (er (nf k t3)))) T).
    { eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ef] | exact Hc]. }
    assert (E1 : teq G (er (aSnd t1 t2 t3)) (er (aSnd t1 t2 (nf k t3))) T).
    { eapply eq_c; [eapply C_snd; exact Ep | exact Hc]. }
    destruct (snd_red t1 t2 (nf k t3)) as [u|] eqn:Er.
    + apply snd_red_some in Er as (A' & B' & a & Ep' & EA' & EB').
      rewrite Ep' in Hp', E1, Hc'. cbn [aty] in Hp'. destruct Hp' as (s1' & s2' & s' & HA2 & HB2 & Hs2 & Ha & Hu & _).
      pose proof (aty_sound _ _ _ HA2) as TA. pose proof (aty_sound _ _ _ HB2) as TB.
      rewrite EA' in TA, TB, Ha. rewrite EB' in TB, Hu. cbn [er] in Hc', E1.
      pose proof (E_fst_gen _ _ _ _ _ _ _ _ TA TB Hs2 (aty_sound _ _ _ Ha) (aty_sound _ _ _ Hu)) as Efst.
      split.
      * eapply aty_conv; [exact Hu|]. eapply conv_trans; [|exact Hc'].
        eapply conv_eqs, func_sort; [exact TA | exact TB | exact Efst].
      * eapply E_trans; [exact E1|]. eapply eq_c; [|exact Hc'].
        eapply E_snd_gen; [exact TA | exact TB | exact Hs2 | ty_of Ha | ty_of Hu].
    + split; [|exact E1]. exists s1, s2, s. repeat split; assumption.
  (* sums *)
  - destruct H as (i & HA & HB & Hc).
    destruct (IH _ _ _ HA) as [HA' EA]. destruct (IH _ _ _ HB) as [HB' EB]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_sum; [exact EA | exact EB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (IH _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inl; [exact Ea | ty_of HB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (IH _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inr; [exact Ea | ty_of HA] | exact Hc].
  (* case *)
  - destruct H as (i & s0 & HA & HB & HP & Hl & Hr & Hs & Hc).
    destruct (IH _ _ _ HP) as [HP' EP]. destruct (IH _ _ _ Hl) as [Hl' El].
    destruct (IH _ _ _ Hr) as [Hr' Er]. destruct (IH _ _ _ Hs) as [Hs' Es].
    pose proof (aty_sound _ _ _ HA) as TA. pose proof (aty_sound _ _ _ HB) as TB.
    assert (TS : tty G (tSum (er t1) (er t2)) (tSort (TU i))) by (apply T_sum; auto).
    assert (Hl'' : aty (er t1 :: G) (nf k t4) (tsubst sinl (er (nf k t3)))).
    { eapply aty_conv; [exact Hl'|]. apply (conv_eq _ _ _ s0). change (tSort s0) with (tsubst sinl (tSort s0)).
      eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TA | exact TA] | exact (sbs_sinl _ _ _ i TA TB) | exact EP]. }
    assert (Hr'' : aty (er t2 :: G) (nf k t5) (tsubst sinr (er (nf k t3)))).
    { eapply aty_conv; [exact Hr'|]. apply (conv_eq _ _ _ s0). change (tSort s0) with (tsubst sinr (tSort s0)).
      eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TB | exact TB] | exact (sbs_sinr _ _ _ i TA TB) | exact EP]. }
    assert (Hc' : conv G (tinst (er (nf k t3)) (er (nf k t6))) T).
    { eapply conv_trans; [|exact Hc]. eapply conv_trans.
      - eapply conv_eqs. exact (E_subst _ _ _ _ (tSort s0) _ _ TS EP (aty_sound _ _ _ Hs')).
      - eapply conv_eqs, func_sort; [exact TS | ty_of HP | exact Es]. }
    assert (E1 : teq G (er (aCase t1 t2 t3 t4 t5 t6)) (er (aCase t1 t2 (nf k t3) (nf k t4) (nf k t5) (nf k t6))) T).
    { eapply eq_c; [eapply C_case; [exact TA | exact TB | exact EP | exact El | exact Er | exact Es] | exact Hc]. }
    destruct (case_red t1 t2 (nf k t4) (nf k t5) (nf k t6)) as [u|] eqn:Ecr.
    + apply case_red_some in Ecr as [(A' & B' & a & Es' & EA' & EB' & ->) | (A' & B' & a & Es' & EA' & EB' & ->)].
      * rewrite Es' in Hs', E1, Hc'. cbn [aty] in Hs'. destruct Hs' as (j & _ & _ & Ha & _). rewrite EA' in Ha.
        pose proof (aty_inst _ _ _ _ _ Hl'' Ha) as Hu. rewrite sinl_inst in Hu.
        destruct (IH _ _ _ Hu) as [Hu' Eu]. cbn [er] in Hc'.
        split; [eapply aty_conv; [exact Hu' | exact Hc']|].
        eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
        eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
        eapply E_case_inl; [exact TA | ty_of HP' | ty_of Hl'' | ty_of Hr'' | ty_of Ha | exact TB].
      * rewrite Es' in Hs', E1, Hc'. cbn [aty] in Hs'. destruct Hs' as (j & _ & _ & Ha & _). rewrite EB' in Ha.
        pose proof (aty_inst _ _ _ _ _ Hr'' Ha) as Hu. rewrite sinr_inst in Hu.
        destruct (IH _ _ _ Hu) as [Hu' Eu]. cbn [er] in Hc'.
        split; [eapply aty_conv; [exact Hu' | exact Hc']|].
        eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
        eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
        eapply E_case_inr; [exact TB | ty_of HP' | ty_of Hl'' | ty_of Hr'' | ty_of Ha | exact TA].
    + split; [|exact E1]. exists i, s0. repeat split; assumption.
  (* identity types *)
  - destruct H as (i & HA & Ha & Hb & Hc).
    destruct (IH _ _ _ HA) as [HA' EA]. destruct (IH _ _ _ Ha) as [Ha' Ea]. destruct (IH _ _ _ Hb) as [Hb' Eb].
    split.
    + exists i. split; [exact HA'|].
      split; [eapply aty_conv; [exact Ha' | eapply conv_eq; exact EA]|].
      split; [eapply aty_conv; [exact Hb' | eapply conv_eq; exact EA] | exact Hc].
    + eapply eq_c; [eapply C_id; [exact EA | exact Ea | exact Eb] | exact Hc].
  (* J *)
  - destruct H as (i & s & HA & Ha & Hb & HP & Hd & He & Hc).
    destruct (IH _ _ _ HP) as [HP' EP]. destruct (IH _ _ _ Hd) as [Hd' Ed]. destruct (IH _ _ _ He) as [He' Ee].
    pose proof (aty_sound _ _ _ HA) as TA.
    assert (HG : twf G) by (eapply ty_wf; exact TA).
    assert (Hd'' : aty G (nf k t5) (tinst2 (er (nf k t4)) (er t2) tRefl)).
    { eapply aty_conv; [exact Hd'|]. apply (conv_eq _ _ _ s).
      change (tSort s) with (tsubst (scons tRefl (scons (er t2) tV)) (tSort s)).
      eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Ha | eapply T_refl; ty_of Ha] | exact EP]. }
    assert (Hc' : conv G (tinst2 (er (nf k t4)) (er t3) (er (nf k t6))) T).
    { eapply conv_trans; [|exact Hc]. eapply conv_trans.
      - apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er (nf k t6)) (scons (er t3) tV)) (tSort s)).
        eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | exact EP].
      - apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er t6) (scons (er t3) tV)) (tSort s)).
        eapply func_ty; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He]
                        | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | eapply seqs_J; [exact HG | ty_of Hb | exact Ee]
                        | ty_of HP]. }
    assert (E1 : teq G (er (aJ t1 t2 t3 t4 t5 t6)) (er (aJ t1 t2 t3 (nf k t4) (nf k t5) (nf k t6))) T).
    { eapply eq_c; [eapply C_J; [exact TA | ty_of Ha | exact EP | exact Ed | exact Ee] | exact Hc]. }
    destruct (j_red t2 t3 (nf k t5) (nf k t6)) as [u|] eqn:Ej.
    + apply j_red_some in Ej as (Ee' & Eab & ->).
      rewrite Ee' in Hc', E1. cbn [er] in Hc'. rewrite <- Eab in Hc'.
      split; [eapply aty_conv; [exact Hd'' | exact Hc']|].
      eapply E_trans; [exact E1|]. eapply eq_c; [|exact Hc']. cbn [er].
      eapply E_J_beta; [exact TA | ty_of Ha | ty_of HP' | ty_of Hd''].
    + split; [|exact E1]. exists i, s. repeat split; assumption.
  (* squash *)
  - destruct H as (i & HA & Hc). destruct (IH _ _ _ HA) as [HA' EA]. split.
    + exists i. split; assumption.
    + eapply eq_c; [eapply C_sq; exact EA | exact Hc].
  (* ascription *)
  - destruct H as (i & HA & Ha & Hc). destruct (IH _ _ _ Ha) as [Ha' Ea]. split.
    + eapply aty_conv; [exact Ha' | exact Hc].
    + eapply eq_c; [|exact Hc]. eapply E_trans; [|exact Ea].
      exact (E_asc _ _ _ _ (aty_sound _ _ _ HA) (aty_sound _ _ _ Ha)).
Qed.
