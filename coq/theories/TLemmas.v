(** * Derived rules of the target used by the soundness proof. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta.

(** Derivations live in well-formed contexts. *)
Lemma wf_lemma :
  (forall G, twf G -> True) /\ (forall G t A, tty G t A -> twf G) /\ (forall G t u A, teq G t u A -> twf G) /\
  (forall G A B, tsub G A B -> twf G).
Proof. apply tmut; intros; try exact I; try assumption; econstructor; eassumption. Qed.

Lemma ty_wf G t A : tty G t A -> twf G. Proof. apply wf_lemma. Qed.
Lemma eq_wf G t u A : teq G t u A -> twf G. Proof. apply wf_lemma. Qed.

Lemma ty_lift G A i j : tty G A (tSort (TU i)) -> i <= j -> tty G A (tSort (TU j)).
Proof.
  intros H Hle. eapply T_sub; [exact H | apply S_univ; [eapply ty_wf; exact H | exact Hle]].
Qed.

Lemma eq_lift G A B i j : teq G A B (tSort (TU i)) -> i <= j -> teq G A B (tSort (TU j)).
Proof.
  intros H Hle. eapply E_sub; [exact H | apply S_univ; [eapply eq_wf; exact H | exact Hle]].
Qed.

Lemma T_piU G A B i j k :
  tty G A (tSort (TU i)) -> tty (A :: G) B (tSort (TU j)) -> i <= k -> j <= k ->
  tty G (tPi A B) (tSort (TU k)).
Proof.
  intros HA HB H1 H2. eapply ty_lift; [exact (T_pi G A B (TU i) (TU j) HA HB) | cbn; lia].
Qed.

Lemma T_piS G A B s : tty G A (tSort s) -> tty (A :: G) B (tSort TS) -> tty G (tPi A B) (tSort TS).
Proof. intros HA HB. exact (T_pi G A B s TS HA HB). Qed.

Lemma T_sigU G A B i j k :
  tty G A (tSort (TU i)) -> tty (A :: G) B (tSort (TU j)) -> i <= k -> j <= k ->
  tty G (tSig A B) (tSort (TU k)).
Proof.
  intros HA HB H1 H2. eapply ty_lift; [exact (T_sig G A B i (TU j) HA HB) | cbn; lia].
Qed.

Lemma T_sigS G A B i k :
  tty G A (tSort (TU i)) -> tty (A :: G) B (tSort TS) -> i <= k -> tty G (tSig A B) (tSort (TU k)).
Proof.
  intros HA HB H1. eapply ty_lift; [exact (T_sig G A B i TS HA HB) | cbn; lia].
Qed.

Lemma T_sortU' G i j : twf G -> i < j -> tty G (tSort (TU i)) (tSort (TU j)).
Proof. intros. eapply ty_lift; [apply T_sortU; auto | lia]. Qed.

Lemma T_unitU G i : twf G -> tty G tUnit (tSort (TU i)).
Proof. intros. eapply ty_lift; [apply T_unit; auto | lia]. Qed.

Lemma T_sumU G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> tty G (tSum A B) (tSort (TU i)).
Proof. apply T_sum. Qed.

(** Typing of variables whose type is given up to computation. *)
Lemma T_var' G n A : twf G -> tnth G n = Some A -> tty G (tV n) A.
Proof. apply T_var. Qed.

(** The type of an [SProp] proof can be converted freely along
    judgemental equality, and any two proofs are equal. *)
Lemma T_convS G t A B : tty G t A -> teq G A B (tSort TS) -> tty G t B.
Proof. intros. eapply T_conv; eauto. Qed.

(** Well-formedness of an extended context. *)
Lemma twf_ext G A s : twf G -> tty G A (tSort s) -> twf (A :: G).
Proof. intros. eapply twf_cons; eauto. Qed.

(** Typing a term at a type equal by computation. *)
Ltac tcast T := match goal with |- tty ?G ?t _ => change (tty G t T) end.

Lemma T_app' G f a A B T : tty G f (tPi A B) -> tty G a A -> tinst B a = T -> tty G (tApp f a) T.
Proof. intros H1 H2 <-. eapply T_app; eauto. Qed.

Lemma T_fst' G p A B T : tty G p (tSig A B) -> A = T -> tty G (tFst p) T.
Proof. intros H <-. eapply T_fst; eauto. Qed.

Lemma T_snd' G p A B T : tty G p (tSig A B) -> tinst B (tFst p) = T -> tty G (tSnd p) T.
Proof. intros H <-. eapply T_snd; eauto. Qed.

(** Binder rules that hand the well-formedness of the extended context to
    the binder's premise. *)

Lemma B_piU G A B i k : twf G -> tty G A (tSort (TU i)) -> i <= k ->
  (twf (A :: G) -> tty (A :: G) B (tSort (TU k))) -> tty G (tPi A B) (tSort (TU k)).
Proof. intros HG HA Hi HB. eapply T_piU; [exact HA | apply HB; eapply twf_cons; eauto | lia | lia]. Qed.

Lemma B_piUS G A B i : twf G -> tty G A (tSort (TU i)) ->
  (twf (A :: G) -> tty (A :: G) B (tSort TS)) -> tty G (tPi A B) (tSort TS).
Proof. intros HG HA HB. eapply T_piS; [exact HA | apply HB; eapply twf_cons; eauto]. Qed.

Lemma B_piSS G A B : twf G -> tty G A (tSort TS) ->
  (twf (A :: G) -> tty (A :: G) B (tSort TS)) -> tty G (tPi A B) (tSort TS).
Proof. intros HG HA HB. eapply T_piS; [exact HA | apply HB; eapply twf_cons; eauto]. Qed.

Lemma B_sigU G A B i k : twf G -> tty G A (tSort (TU i)) -> i <= k ->
  (twf (A :: G) -> tty (A :: G) B (tSort (TU k))) -> tty G (tSig A B) (tSort (TU k)).
Proof. intros HG HA Hi HB. eapply T_sigU; [exact HA | apply HB; eapply twf_cons; eauto | lia | lia]. Qed.

Lemma B_sigS G A B i k : twf G -> tty G A (tSort (TU i)) -> i <= k ->
  (twf (A :: G) -> tty (A :: G) B (tSort TS)) -> tty G (tSig A B) (tSort (TU k)).
Proof. intros HG HA Hi HB. eapply T_sigS; [exact HA | apply HB; eapply twf_cons; eauto | lia]. Qed.

Lemma B_lamU G A b B i : twf G -> tty G A (tSort (TU i)) ->
  (twf (A :: G) -> tty (A :: G) b B) -> tty G (tLam b) (tPi A B).
Proof. intros HG HA Hb. eapply T_lam; [exact HA | apply Hb; eapply twf_cons; eauto]. Qed.

Lemma B_lamS G A b B : twf G -> tty G A (tSort TS) ->
  (twf (A :: G) -> tty (A :: G) b B) -> tty G (tLam b) (tPi A B).
Proof. intros HG HA Hb. eapply T_lam; [exact HA | apply Hb; eapply twf_cons; eauto]. Qed.

Lemma T_appU G f a A j k : tty G f (tPi A (tSort (TU j))) -> tty G a A -> j <= k -> tty G (tApp f a) (tSort (TU k)).
Proof. intros. eapply ty_lift; [exact (T_app G f a A (tSort (TU j)) H H0) | lia]. Qed.

Lemma T_appS G f a A : tty G f (tPi A (tSort TS)) -> tty G a A -> tty G (tApp f a) (tSort TS).
Proof. intros. exact (T_app G f a A (tSort TS) H H0). Qed.

Lemma T_wk' G t A X s T : tty G t A -> tty G X (tSort s) -> twk A = T -> tty (X :: G) (twk t) T.
Proof. intros H1 H2 <-. eapply T_wk; eauto. Qed.

(** Renaming along a context morphism. *)
Lemma emb D G r :
  twf G -> (forall n B, tnth D n = Some B -> tnth G (r n) = Some (tren r B)) ->
  (forall t A, tty D t A -> tty G (tren r t) (tren r A)) /\
  (forall t u A, teq D t u A -> teq G (tren r t) (tren r u) (tren r A)).
Proof.
  intros HG Hn. destruct subst_lemma as [_ [H1 [H2 _]]].
  assert (Hs : sbs (fun n => tV (r n)) G D).
  { intros n B E. rewrite <- tren_as_tsubst. apply T_var; [exact HG|]. now apply Hn. }
  split; intros; rewrite !tren_as_tsubst; [eapply H1 | eapply H2]; eauto.
Qed.

(** A syntax-directed typing tactic for closed-structure target terms. *)
Ltac tvar := first [ eapply T_var'; [ assumption | reflexivity ]
                   | eapply ty_lift; [ eapply T_var'; [ assumption | reflexivity ] | ] ].

Ltac tc := repeat (first [ eassumption | tc1 ])
with tc1 :=
  lazymatch goal with
  | |- tty _ (tSort (TU _)) (tSort (TU _)) => first [ eapply T_sortU; assumption | eapply T_sortU'; [ assumption | ] ]
  | |- tty _ (tSort TS) (tSort (TU _)) => eapply ty_lift; [ eapply T_sortS; assumption | ]
  | |- tty _ (tPi _ _) (tSort TS) =>
      first [ eapply B_piUS; [ assumption | | intro ] | eapply B_piSS; [ assumption | | intro ] ]
  | |- tty _ (tPi _ _) (tSort (TU _)) => eapply B_piU; [ assumption | | | intro ]
  | |- tty _ (tSig _ _) (tSort (TU _)) =>
      first [ eapply B_sigU; [ assumption | | | intro ] | eapply B_sigS; [ assumption | | | intro ] ]
  | |- tty _ tUnit (tSort (TU _)) => eapply T_unitU; assumption
  | |- tty _ tTop (tSort TS) => eapply T_top; assumption
  | |- tty _ tBot (tSort TS) => eapply T_bot; assumption
  | |- tty _ tTtS tTop => eapply T_ttS; assumption
  | |- tty _ tTt tUnit => eapply T_tt; assumption
  | |- tty _ (tV _) _ => tvar
  | |- tty (_ :: _) (twk _) _ => eapply T_wk'; [ solve [ tc ] | | reflexivity ]
  | |- tty _ (tApp _ _) (tSort (TU _)) => eapply T_appU; [ solve [ tc ] | | ]
  | |- tty _ (tApp _ _) (tSort TS) => eapply T_appS; [ solve [ tc ] | ]
  | |- tty _ (tApp _ _) _ => eapply T_app'; [ solve [ tc ] | | reflexivity ]
  | |- tty _ (tFst _) _ => eapply T_fst'; [ solve [ tc ] | reflexivity ]
  | |- tty _ (tSnd _) _ => eapply T_snd'; [ solve [ tc ] | reflexivity ]
  end.

Ltac tcl := tc; repeat (match goal with |- _ <= _ => first [ lia | apply le_n ] end); try tc.


