(** * Annotated typing.

    [aty G t T] says that the annotated term [t] is well typed at [T] in
    [G] *at every node*: it is defined by recursion on [t], and records, for
    each node, the typing of its immediate subterms and annotations at the
    types the typing rule of [N] uses, together with a conversion [conv]
    from the node's own type to [T]. Since it is a recursive definition and
    not an inductive judgement, no inversion is ever needed: the
    information is read off by unfolding.

    Main facts:
    - [aty_sound]: [aty G t T -> tty G (er t) T];
    - [aty_conv]: closure under [conv];
    - [aty_subst]: closure under well-typed substitutions (and so
      renaming, weakening, instantiation and context conversion). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas RDACheckSyn.

(** ** Conversion: equality or subtyping *)

Definition conv (G : list ttm) (X Y : ttm) : Prop := X = Y \/ tsub G X Y.

Lemma conv_refl G X : conv G X X.
Proof. left; reflexivity. Qed.

Lemma conv_trans G X Y Z : conv G X Y -> conv G Y Z -> conv G X Z.
Proof.
  intros [<-|H1] [<-|H2]; [left; reflexivity | right; exact H2 | right; exact H1 | right; eapply S_trans; eauto].
Qed.

Lemma conv_eq G X Y s : teq G X Y (tSort s) -> conv G X Y.
Proof. intros H. right. eapply S_conv; exact H. Qed.

Lemma conv_eqs G X Y s : teq G Y X (tSort s) -> conv G X Y.
Proof. intros H. right. eapply S_conv. apply E_sym; exact H. Qed.

Lemma ty_c G t X T : tty G t X -> conv G X T -> tty G t T.
Proof. intros H [<-|Hs]; [exact H | eapply T_sub; eauto]. Qed.

Lemma eq_c G t u X T : teq G t u X -> conv G X T -> teq G t u T.
Proof. intros H [<-|Hs]; [exact H | eapply E_sub; eauto]. Qed.

Lemma conv_subst G D sg X Y : twf G -> sbs sg G D -> conv D X Y -> conv G (tsubst sg X) (tsubst sg Y).
Proof. intros HG Hs [<-|H]; [left; reflexivity | right; eapply subst_sub; eauto]. Qed.

Lemma conv_univ G i j : twf G -> i <= j -> conv G (tSort (TU i)) (tSort (TU j)).
Proof. intros. right. apply S_univ; auto. Qed.

(** ** The sort of a Σ-type *)

Definition sigsort (s1 s2 : tsrt) : option tsrt :=
  match s1, s2 with
  | TU i, s => Some (TU (max i (slvl s)))
  | TS, TS => Some TS
  | TS, TU _ => None
  end.

Definition ssucc (s : tsrt) : tsrt := match s with TU i => TU (S i) | TS => TU 0 end.

Definition Jctx (A a : ttm) (G : list ttm) : list ttm := tId (twk A) (twk a) (tV 0) :: A :: G.

(** ** Annotated typing *)

Fixpoint aty (G : list ttm) (t : atm) (T : ttm) {struct t} : Prop :=
  match t with
  | aV n => twf G /\ exists A, tnth G n = Some A /\ conv G A T
  | aSort s => twf G /\ conv G (tSort (ssucc s)) T
  | aPi A B => exists s1 s2, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      conv G (tSort (pimax s1 s2)) T
  | aLam A B b => exists s1 s2, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      aty (er A :: G) b (er B) /\ conv G (tPi (er A) (er B)) T
  | aApp A B f a => exists s1 s2, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      aty G f (tPi (er A) (er B)) /\ aty G a (er A) /\ conv G (tinst (er B) (er a)) T
  | aSig A B => exists s1 s2 s, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      sigsort s1 s2 = Some s /\ conv G (tSort s) T
  | aPair A B a b => exists s1 s2 s, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      sigsort s1 s2 = Some s /\ aty G a (er A) /\ aty G b (tinst (er B) (er a)) /\
      conv G (tSig (er A) (er B)) T
  | aFst A B p => exists s1 s2 s, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      sigsort s1 s2 = Some s /\ aty G p (tSig (er A) (er B)) /\ conv G (er A) T
  | aSnd A B p => exists s1 s2 s, aty G A (tSort s1) /\ aty (er A :: G) B (tSort s2) /\
      sigsort s1 s2 = Some s /\ aty G p (tSig (er A) (er B)) /\ conv G (tinst (er B) (tFst (er p))) T
  | aUnit => twf G /\ conv G (tSort (TU 0)) T
  | aTt => twf G /\ conv G tUnit T
  | aSum A B => exists i, aty G A (tSort (TU i)) /\ aty G B (tSort (TU i)) /\ conv G (tSort (TU i)) T
  | aInl A B a => exists i, aty G A (tSort (TU i)) /\ aty G B (tSort (TU i)) /\ aty G a (er A) /\
      conv G (tSum (er A) (er B)) T
  | aInr A B a => exists i, aty G A (tSort (TU i)) /\ aty G B (tSort (TU i)) /\ aty G a (er B) /\
      conv G (tSum (er A) (er B)) T
  | aCase A B P l r s => exists i s0, aty G A (tSort (TU i)) /\ aty G B (tSort (TU i)) /\
      aty (tSum (er A) (er B) :: G) P (tSort s0) /\
      aty (er A :: G) l (tsubst sinl (er P)) /\ aty (er B :: G) r (tsubst sinr (er P)) /\
      aty G s (tSum (er A) (er B)) /\ conv G (tinst (er P) (er s)) T
  | aId A a b => exists i, aty G A (tSort (TU i)) /\ aty G a (er A) /\ aty G b (er A) /\
      conv G (tSort (TU i)) T
  | aRefl => exists A x, tty G x A /\ conv G (tId A x x) T
  | aJ A a b P d e => exists i s, aty G A (tSort (TU i)) /\ aty G a (er A) /\ aty G b (er A) /\
      aty (Jctx (er A) (er a) G) P (tSort s) /\ aty G d (tinst2 (er P) (er a) tRefl) /\
      aty G e (tId (er A) (er a) (er b)) /\ conv G (tinst2 (er P) (er b) (er e)) T
  | aTop => twf G /\ conv G (tSort TS) T
  | aTtS => twf G /\ conv G tTop T
  | aBot => twf G /\ conv G (tSort TS) T
  | aBotE A e => exists s, aty G A (tSort s) /\ aty G e tBot /\ conv G (er A) T
  | aSq A => exists i, aty G A (tSort (TU i)) /\ conv G (tSort TS) T
  | aSqI a => exists A i, tty G A (tSort (TU i)) /\ aty G a A /\ conv G (tSq A) T
  | aSqE P f s => exists A i, tty G A (tSort (TU i)) /\ aty G P (tSort TS) /\
      aty (A :: G) f (twk (er P)) /\ aty G s (tSq A) /\ conv G (er P) T
  | aAsc c A a =>
      if c then
        twf G /\ clb 0 (er A) = true /\ clb 0 (er a) = true /\
        exists i, aty [] A (tSort (TU i)) /\ aty [] a (er A) /\ conv G (er A) T
      else exists i, aty G A (tSort (TU i)) /\ aty G a (er A) /\ conv G (er A) T
  end.

Ltac destr :=
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  end.

(** ** Closure under conversion *)

Lemma aty_conv G t X Y : aty G t X -> conv G X Y -> aty G t Y.
Proof.
  intros H Hc. destruct t; dest_c; cbn in *; destr;
    repeat (eexists || split); eauto using conv_trans.
Qed.

Lemma aty_eqT G t X Y : aty G t X -> X = Y -> aty G t Y.
Proof. intros H <-. exact H. Qed.

(** ** Soundness: erasure is well typed *)

Lemma twf_Jctx G A a i : tty G A (tSort (TU i)) -> tty G a A -> twf (Jctx A a G).
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG.
  assert (HG' : twf (A :: G)) by (eapply twf_cons; eauto).
  eapply twf_cons; [exact HG'|]. eapply T_id.
  - eapply T_wk'; [exact HA | exact HA | reflexivity].
  - eapply T_wk'; [exact Ha | exact HA | reflexivity].
  - eapply T_var; [exact HG' | reflexivity].
Qed.

Lemma T_sig_gen G A B s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G (tSig A B) (tSort s).
Proof.
  intros HA HB E. destruct s1, s2; cbn in E; try discriminate; injection E as <-.
  - exact (T_sig _ _ _ _ _ HA HB).
  - exact (T_sig _ _ _ _ _ HA HB).
  - eapply TTyping.T_sigS; eauto.
Qed.

Lemma T_pair_gen G A B a b s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G a A -> tty G b (tinst B a) -> tty G (tPair a b) (tSig A B).
Proof.
  intros HA HB E Ha Hb. destruct s1, s2; cbn in E; try discriminate.
  - eapply T_pair; eauto.
  - eapply T_pair; eauto.
  - eapply TTyping.T_pairS; eauto.
Qed.

Lemma T_sort_gen G s : twf G -> tty G (tSort s) (tSort (ssucc s)).
Proof. intros HG. destruct s; cbn; [apply T_sortU | apply T_sortS]; auto. Qed.

(** Ascription: [(λT. λx. x) A a : A], and it computes to [a]. *)
Definition tasc (A a : ttm) : ttm := tApp (tApp (tLam (tLam (tV 0))) A) a.

Lemma T_idfun G i : twf G -> tty G (tLam (tLam (tV 0))) (tPi (tSort (TU i)) (tPi (tV 0) (tV 1))).
Proof.
  intros HG. assert (TU' : tty G (tSort (TU i)) (tSort (TU (S i)))) by (apply T_sortU; exact HG).
  assert (HG1 : twf (tSort (TU i) :: G)) by (eapply twf_cons; [exact HG | exact TU']).
  assert (H0 : tty (tSort (TU i) :: G) (tV 0) (tSort (TU i))) by (apply T_var; [exact HG1 | reflexivity]).
  eapply T_lam; [exact TU'|]. eapply T_lam; [exact H0|].
  apply T_var; [eapply twf_cons; [exact HG1 | exact H0] | reflexivity].
Qed.

Lemma T_asc G A a i : tty G A (tSort (TU i)) -> tty G a A -> tty G (tasc A a) A.
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG. unfold tasc.
  eapply T_app'; [eapply T_app'; [apply (T_idfun _ i HG) | exact HA | reflexivity] | exact Ha | ].
  apply tinst_twk.
Qed.

Lemma E_asc G A a i : tty G A (tSort (TU i)) -> tty G a A -> teq G (tasc A a) a A.
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG.
  assert (TU' : tty G (tSort (TU i)) (tSort (TU (S i)))) by (apply T_sortU; exact HG).
  assert (HG1 : twf (tSort (TU i) :: G)) by (eapply twf_cons; [exact HG | exact TU']).
  assert (H0 : tty (tSort (TU i) :: G) (tV 0) (tSort (TU i))) by (apply T_var; [exact HG1 | reflexivity]).
  assert (E1 : teq G (tApp (tLam (tLam (tV 0))) A) (tLam (tV 0)) (tPi A (twk A))).
  { assert (HL : tty (tSort (TU i) :: G) (tLam (tV 0)) (tPi (tV 0) (tV 1))).
    { eapply T_lam; [exact H0|]. apply T_var; [eapply twf_cons; [exact HG1 | exact H0] | reflexivity]. }
    exact (E_beta G (tSort (TU i)) (tLam (tV 0)) (tPi (tV 0) (tV 1)) A _ TU' HL HA). }
  assert (HA1 : twf (A :: G)) by (eapply twf_cons; eauto).
  eapply E_trans.
  - pose proof (C_app _ _ _ _ _ _ _ E1 (E_refl _ _ _ Ha)) as E2. rewrite tinst_twk in E2. exact E2.
  - assert (HV : tty (A :: G) (tV 0) (twk A)) by (apply T_var; [exact HA1 | reflexivity]).
    pose proof (E_beta G A (tV 0) (twk A) a _ HA HV Ha) as E3.
    rewrite tinst_twk in E3. exact E3.
Qed.

Lemma ty_closed G t T : twf G -> tty [] t T -> tty G t T.
Proof.
  intros HG H. pose proof (subst_ty G [] tV t T HG (fun n A E => ltac:(discriminate)) H) as H'.
  rewrite !tsubst_id in H'. exact H'.
Qed.

Lemma aty_sound t : forall G T, aty G t T -> tty G (er t) T.
Proof.
  induction t; intros G T H; dest_c; cbn in H |- *; destr; eapply ty_c; try eassumption;
    repeat match goal with H : aty ?G ?t ?T, IH : forall G T, aty G ?t T -> tty G (er ?t) T |- _ =>
      apply IH in H end.
  - apply T_var; auto.
  - apply T_sort_gen; auto.
  - eapply T_pi; eauto.
  - eapply T_lam; eauto.
  - eapply T_app; eauto.
  - eapply T_sig_gen; eauto.
  - eapply T_pair_gen; eauto.
  - eapply T_fst; eauto.
  - eapply T_snd; eauto.
  - apply T_unit; auto.
  - apply T_tt; auto.
  - eapply T_sum; eauto.
  - eapply T_inl; eauto.
  - eapply T_inr; eauto.
  - eapply (T_case _ (er t1) (er t2)); eauto.
  - eapply T_id; eauto.
  - eapply T_refl; eauto.
  - unfold Jctx in *. eapply (T_J _ (er t1) (er t2) (er t3)); eauto.
  - apply T_top; auto.
  - apply T_ttS; auto.
  - apply T_bot; auto.
  - eapply T_botE; eauto.
  - eapply T_sq; eauto.
  - eapply T_sqI; eauto.
  - eapply T_sqE; eauto.
  - rewrite !cl_closed by assumption. eapply ty_closed; [assumption|]. eapply T_asc; eauto.
  - eapply T_asc; eauto.
Qed.

Lemma aty_wf G t T : aty G t T -> twf G.
Proof. intros H. eapply ty_wf, aty_sound, H. Qed.

(** ** Closure under substitution

    One proof, for any class [R] of substitutions that are well typed on
    variables and closed under going under a binder. It is used first for
    renamings ([Rren]), which gives weakening, and then for all well-typed
    substitutions ([Rsub]), whose closure under binders needs weakening. *)

Definition SubstClass (R : (nat -> atm) -> list ttm -> list ttm -> Prop) : Prop :=
  (forall sg G D, R sg G D -> twf G /\ forall n A, tnth D n = Some A -> aty G (sg n) (tsubst (esg sg) A)) /\
  (forall sg G D X X' s, R sg G D -> X' = tsubst (esg sg) X -> tty G X' (tSort s) -> R (aups sg) (X' :: G) (X :: D)).

Lemma Rsbs R sg G D : SubstClass R -> R sg G D -> sbs (esg sg) G D.
Proof. intros [H1 _] HR n A E. apply aty_sound. apply (proj2 (H1 _ _ _ HR)), E. Qed.

Lemma Rwf R sg G D : SubstClass R -> R sg G D -> twf G.
Proof. intros [H1 _] HR. apply (H1 _ _ _ HR). Qed.

(** Rewriting types to push substitutions inwards. *)
Ltac srw :=
  rewrite ?er_subst2, ?er_subst1, ?er_subst, ?tsubst_esg_aups2, ?tsubst_esg_aups,
    ?tsubst_tinst, ?tsubst_tinst2, ?tsubst_sinl, ?tsubst_sinr, ?tsubst_twk; cbn [tsubst ups].

Lemma subst_ty_sort G D sg A s : twf G -> sbs sg G D -> tty D A (tSort s) -> tty G (tsubst sg A) (tSort s).
Proof. intros. change (tSort s) with (tsubst sg (tSort s)). eapply subst_ty; eauto. Qed.

Lemma tsubst_closed sg t : clb 0 t = true -> tsubst sg t = t.
Proof. intros H. rewrite (clb_subst t 0 sg tV H); [apply tsubst_id | intros n Hn; inversion Hn]. Qed.

Lemma Jctx_subst sg A a :
  tsubst (esg (aups sg)) (tId (twk A) (twk a) (tV 0)) = tId (twk (tsubst (esg sg) A)) (twk (tsubst (esg sg) a)) (tV 0).
Proof. rewrite tsubst_esg_aups. cbn. rewrite !tsubst_twk. reflexivity. Qed.

Lemma Jctx_ty G A a i : tty G A (tSort (TU i)) -> tty G a A -> tty (A :: G) (tId (twk A) (twk a) (tV 0)) (tSort (TU i)).
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG.
  assert (HG' : twf (A :: G)) by (eapply twf_cons; eauto).
  eapply T_id.
  - eapply T_wk'; [exact HA | exact HA | reflexivity].
  - eapply T_wk'; [exact Ha | exact HA | reflexivity].
  - eapply T_var; [exact HG' | reflexivity].
Qed.

Section Subst.
Variable R : (nat -> atm) -> list ttm -> list ttm -> Prop.
Hypothesis HR : SubstClass R.

Lemma Rup sg G D X s : R sg G D -> tty G (tsubst (esg sg) X) (tSort s) ->
  R (aups sg) (tsubst (esg sg) X :: G) (X :: D).
Proof. intros H1 H2. eapply (proj2 HR); eauto. Qed.

Lemma Rup2 sg G D A a i : R sg G D -> tty G (tsubst (esg sg) A) (tSort (TU i)) ->
  tty G (tsubst (esg sg) a) (tsubst (esg sg) A) ->
  R (aups (aups sg)) (Jctx (tsubst (esg sg) A) (tsubst (esg sg) a) G) (Jctx A a D).
Proof.
  intros H1 HA Ha. unfold Jctx. eapply (proj2 HR).
  - eapply Rup; eauto.
  - symmetry; apply Jctx_subst.
  - eapply Jctx_ty; eauto.
Qed.

Lemma conv_eqL G X X' Y : conv G X' Y -> X' = X -> conv G X Y.
Proof. intros H <-; exact H. Qed.

Lemma Rup_a sg G D A s : R sg G D -> aty G (asubst sg A) (tSort s) ->
  R (aups sg) (er (asubst sg A) :: G) (er A :: D).
Proof.
  intros H1 H2. rewrite er_subst. eapply Rup; [exact H1|]. rewrite <- er_subst. exact (aty_sound _ _ _ H2).
Qed.

Lemma Rup_sum sg G D A B i : R sg G D -> aty G (asubst sg A) (tSort (TU i)) -> aty G (asubst sg B) (tSort (TU i)) ->
  R (aups sg) (tSum (er (asubst sg A)) (er (asubst sg B)) :: G) (tSum (er A) (er B) :: D).
Proof.
  intros H1 H2 H3. rewrite !er_subst.
  change (tSum (tsubst (esg sg) (er A)) (tsubst (esg sg) (er B))) with (tsubst (esg sg) (tSum (er A) (er B))).
  eapply Rup; [exact H1|]. cbn [tsubst]. rewrite <- !er_subst.
  eapply T_sum; eapply aty_sound; eassumption.
Qed.

Lemma Rup_J sg G D A a i : R sg G D -> aty G (asubst sg A) (tSort (TU i)) -> aty G (asubst sg a) (er (asubst sg A)) ->
  R (aups (aups sg)) (Jctx (er (asubst sg A)) (er (asubst sg a)) G) (Jctx (er A) (er a) D).
Proof.
  intros H1 H2 H3. rewrite !er_subst. eapply Rup2; [exact H1 | |]; rewrite <- !er_subst; eapply aty_sound; eassumption.
Qed.

Ltac fin_conv :=
  match goal with Hsg : R ?sg ?G ?D |- conv _ _ _ =>
    eapply conv_eqL; [eapply conv_subst; [eapply Rwf; [exact HR | exact Hsg] | eapply Rsbs; [exact HR | exact Hsg] | eassumption]
                     | srw; reflexivity]
  end.

Ltac use IH H Hr := eapply aty_eqT; [eapply IH; [exact H | Hr] | srw; reflexivity].

Lemma aty_subst t : forall D T, aty D t T -> forall sg G, R sg G D -> aty G (asubst sg t) (tsubst (esg sg) T).
Proof.
  induction t; intros D T H sg G Hsg; dest_c; cbn [aty asubst] in H |- *; destr.
  (* variables *)
  1: { destruct (proj1 HR _ _ _ Hsg) as [_ Hv]. eapply aty_conv; [eapply Hv; eassumption|].
    eapply conv_subst; [eapply Rwf; eauto | eapply Rsbs; eauto | eassumption]. }
  all: repeat (eexists || split); try fin_conv; try (eapply Rwf; eassumption); try eassumption.
  (* closed ascriptions are left alone by substitution *)
  all: try (match goal with |- conv _ (er ?A) (tsubst _ _) =>
              eapply conv_eqL; [eapply conv_subst; [eapply Rwf; [exact HR | eassumption]
                                                   | eapply Rsbs; [exact HR | eassumption] | eassumption]
                               | apply tsubst_closed; assumption] end).
  all: try (match goal with IH : forall D T, aty D ?t T -> _, H : aty ?D ?t ?X |- aty _ (asubst _ ?t) _ =>
                             use IH H ltac:(idtac) end).
  all: try eassumption.
  all: try (eapply Rup_a; [eassumption|]).
  all: try (eapply Rup_sum; [eassumption| |]).
  all: try (eapply Rup_J; [eassumption| |]).
  all: try (eapply Rup; [eassumption|]).
  all: try (match goal with IH : forall D T, aty D ?t T -> _, H : aty ?D ?t ?X |- aty _ (asubst _ ?t) _ =>
                             use IH H ltac:(idtac) end).
  all: try eassumption.
  all: try (eapply subst_ty; [eapply Rwf; [exact HR | eassumption] | eapply Rsbs; [exact HR | eassumption] | eassumption]).
  all: eapply subst_ty_sort; [eapply Rwf; [exact HR | eassumption] | eapply Rsbs; [exact HR | eassumption] | eassumption].
Qed.

End Subst.

(** ** Renamings, and weakening *)

Definition Rren (sg : nat -> atm) (G D : list ttm) : Prop :=
  twf G /\ exists r, (forall n, sg n = aV (r n)) /\ (forall n A, tnth D n = Some A -> tnth G (r n) = Some (tren r A)).

Lemma esg_ren sg r t : (forall n, sg n = aV (r n)) -> tsubst (esg sg) t = tren r t.
Proof. intros H. rewrite tren_as_tsubst. apply tsubst_ext. intros n. unfold esg. rewrite H. reflexivity. Qed.

Lemma Rren_class : SubstClass Rren.
Proof.
  split.
  - intros sg G D [HG [r [Hr Hn]]]. split; [exact HG|]. intros n A E. rewrite Hr. cbn.
    split; [exact HG|]. exists (tren r A). split; [apply Hn, E|]. left. symmetry. apply esg_ren, Hr.
  - intros sg G D X X' s [HG [r [Hr Hn]]] -> HX. split; [eapply twf_cons; eauto|].
    exists (upr r). split.
    + intros [|n]; cbn; [reflexivity|]. rewrite Hr. reflexivity.
    + intros [|n] A E; cbn in E |- *.
      * injection E as <-. rewrite (esg_ren _ _ _ Hr). unfold twk. rewrite !tren_tren. reflexivity.
      * destruct (tnth D n) as [B|] eqn:EB; cbn in E; [|discriminate]. injection E as <-.
        rewrite (Hn _ _ EB). cbn. unfold twk. rewrite !tren_tren. reflexivity.
Qed.

Lemma aty_wk G t T X s : aty G t T -> tty G X (tSort s) -> aty (X :: G) (awk t) (twk T).
Proof.
  intros H HX.
  assert (HR : Rren (fun n => aV (S n)) (X :: G) G).
  { split; [eapply twf_cons; [eapply aty_wf; eauto | exact HX]|]. exists S. split; [reflexivity|].
    intros n A E. cbn. rewrite E. reflexivity. }
  pose proof (aty_subst Rren Rren_class t G T H _ _ HR) as H'.
  unfold awk. rewrite aren_asubst. rewrite (esg_ren _ S) in H' by reflexivity. exact H'.
Qed.

(** ** Well-typed substitutions *)

Definition Rsub (sg : nat -> atm) (G D : list ttm) : Prop :=
  twf G /\ forall n A, tnth D n = Some A -> aty G (sg n) (tsubst (esg sg) A).

Lemma Rsub_class : SubstClass Rsub.
Proof.
  split.
  - intros sg G D H. exact H.
  - intros sg G D X X' s [HG Hn] -> HX. split; [eapply twf_cons; eauto|].
    intros [|n] A E; cbn in E.
    + injection E as <-. cbn. split; [eapply twf_cons; eauto|]. eexists; split; [reflexivity|].
      left. rewrite tsubst_esg_aups, tsubst_twk. reflexivity.
    + destruct (tnth D n) as [B|] eqn:EB; cbn in E; [|discriminate]. injection E as <-.
      cbn. rewrite tsubst_esg_aups, tsubst_twk. eapply aty_wk; [apply Hn, EB | exact HX].
Qed.

Lemma aty_subst_sub G D sg t T : aty D t T -> Rsub sg G D -> aty G (asubst sg t) (tsubst (esg sg) T).
Proof. intros H HR. exact (aty_subst Rsub Rsub_class t D T H sg G HR). Qed.

Lemma Rsub_id G : twf G -> Rsub aV G G.
Proof.
  intros HG. split; [exact HG|]. intros n A E. cbn. split; [exact HG|]. exists A. split; [exact E|].
  left. symmetry. apply tsubst_id_ext. reflexivity.
Qed.

Lemma tsubst_esg_scons_twk a sg A : tsubst (esg (scons a sg)) (twk A) = tsubst (esg sg) A.
Proof. unfold twk. rewrite tsubst_tren. apply tsubst_ext. reflexivity. Qed.

Lemma Rsub_scons sg G D A a : Rsub sg G D -> aty G a (tsubst (esg sg) A) -> Rsub (scons a sg) G (A :: D).
Proof.
  intros [HG Hn] Ha. split; [exact HG|]. intros [|n] B E; cbn in E.
  - injection E as <-. cbn. rewrite tsubst_esg_scons_twk. exact Ha.
  - destruct (tnth D n) as [B'|] eqn:EB; cbn in E; [|discriminate]. injection E as <-.
    cbn. rewrite tsubst_esg_scons_twk. apply Hn, EB.
Qed.

Lemma tsubst_esg_inst a t : tsubst (esg (scons a aV)) t = tinst t (er a).
Proof. unfold tinst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma tsubst_esg_inst2 a b t : tsubst (esg (scons b (scons a aV))) t = tinst2 t (er a) (er b).
Proof. unfold tinst2. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma aty_inst G A b B a : aty (A :: G) b B -> aty G a A -> aty G (ainst b a) (tinst B (er a)).
Proof.
  intros Hb Ha. rewrite <- tsubst_esg_inst. eapply aty_subst_sub; [exact Hb|].
  apply Rsub_scons; [apply Rsub_id; eapply aty_wf; eauto|]. rewrite tsubst_id_ext by reflexivity. exact Ha.
Qed.

Lemma aty_inst2 G Y Z t X a b : aty (Y :: Z :: G) t X -> aty G a Z -> aty G b (tinst Y (er a)) ->
  aty G (ainst2 t a b) (tinst2 X (er a) (er b)).
Proof.
  intros Ht Ha Hb. rewrite <- tsubst_esg_inst2. eapply aty_subst_sub; [exact Ht|].
  apply Rsub_scons; [apply Rsub_scons; [apply Rsub_id; eapply aty_wf; eauto|]|].
  - rewrite tsubst_id_ext by reflexivity. exact Ha.
  - rewrite tsubst_esg_inst. exact Hb.
Qed.

(** ** Context conversion *)

Lemma sbs_wk G X s : tty G X (tSort s) -> sbs (fun n => tV (S n)) (X :: G) G.
Proof.
  intros HX n A E. rewrite <- tren_as_tsubst. apply T_var; [eapply twf_cons; [eapply ty_wf; eauto | exact HX]|].
  cbn. rewrite E. reflexivity.
Qed.

Lemma conv_wk G X Y Z s : conv G X Y -> tty G Z (tSort s) -> conv (Z :: G) (twk X) (twk Y).
Proof.
  intros H HZ. unfold twk. rewrite !tren_as_tsubst. eapply conv_subst; [| eapply sbs_wk; eauto | exact H].
  eapply twf_cons; [eapply ty_wf; eauto | exact HZ].
Qed.

Lemma aty_ctx G A A' t T s : aty (A :: G) t T -> tty G A' (tSort s) -> conv G A' A -> aty (A' :: G) t T.
Proof.
  intros H HA' Hc.
  assert (HG : twf (A' :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HA']).
  assert (HR : Rsub aV (A' :: G) (A :: G)).
  { split; [exact HG|]. intros [|n] B E; cbn in E |- *; (split; [exact HG|]).
    - injection E as <-. exists (twk A'). split; [reflexivity|]. rewrite tsubst_id_ext by reflexivity.
      eapply conv_wk; eauto.
    - exists B. split; [cbn; exact E|]. left. symmetry. apply tsubst_id_ext. reflexivity. }
  pose proof (aty_subst_sub _ _ _ _ _ H HR) as H'. rewrite asubst_id, tsubst_id_ext in H' by reflexivity. exact H'.
Qed.

(** Closed annotated terms are typed in every context. *)
Lemma aty_closed G t T : twf G -> aty [] t T -> aty G t T.
Proof.
  intros HG H.
  assert (HR : Rren aV G []) by (split; [exact HG | exists (fun n => n); split; [reflexivity | intros n A E; discriminate]]).
  pose proof (aty_subst Rren Rren_class t [] T H _ _ HR) as H'.
  rewrite asubst_id, tsubst_id_ext in H' by reflexivity. exact H'.
Qed.
