(** * Normal forms at phase c are unique. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps NNfE NNfEDet NNfEAux CNf.

Lemma neDataC_whnf X : neDataC X -> whnf phe X.
Proof. destruct 1; [apply neutral_whnf; assumption | exact I | exact I | exact I]. Qed.

Lemma nfcC_whnf G w k v : nfcC G w k v -> whnf phc w.
Proof. destruct 1; try exact I. apply neutral_whnf; assumption. Qed.

Lemma redTmC_det G t w w' A k A' k' : redTmC G t w A k -> whnf phc w -> redTmC G t w' A' k' -> whnf phc w' -> w = w'.
Proof. intros [R _] HX [R' _] HY. exact (reds_whnf_det _ _ _ _ R HX R' HY). Qed.

Lemma samecls_refl k : samecls k k.
Proof. destruct k; exact I. Qed.

Lemma samecls_sym k k' : samecls k k' -> samecls k' k.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma samecls_trans k k' k'' : samecls k k' -> samecls k' k'' -> samecls k k''.
Proof. destruct k, k', k''; cbn; auto. Qed.

(** Normal forms of codes do not depend on the universe level. *)
Lemma nfE_code_inv G B k s v : nfE G B (tsort k) s v -> rel s -> exists w k', redTm G B w (tsort k) s /\ nfcE G w k' v.
Proof.
  intros H Hs.
  assert (W : forall X kk, redTy G (tsort k) X kk -> X = tsort k).
  { intros X kk [R _]. symmetry. apply (reds_whnf_eq _ _ _ R). exact I. }
  inversion H; subst; clear H;
    try (exfalso; match goal with H' : ~ rel _ |- _ => exact (H' Hs) end);
    match goal with R : redTy _ _ _ _ |- _ => apply W in R; subst end; try discriminate.
  all: try (eexists; eexists; split; eassumption).
  all: match goal with N : neData _ |- _ => inversion N end.
  all: match goal with N' : neutral _ (tsort _) |- _ => exfalso; apply (proj2 N'); exact I end.
Qed.

Lemma nfE_code_det G B i j v v' : nfE G B (tsort (kG i)) (usort (kG i)) v -> nfE G B (tsort (kG j)) (usort (kG j)) v' ->
  v = v'.
Proof.
  intros H1 H2. destruct (nfE_code_inv _ _ _ _ _ H1 I) as (w & k1 & R1 & C1).
  destruct (nfE_code_inv _ _ _ _ _ H2 I) as (w' & k2 & R2 & C2).
  assert (E : w = w') by (eapply redTm_det; [exact R1 | eapply nfcE_whnf; exact C1 | exact R2 | eapply nfcE_whnf; exact C2]).
  subst. exact (proj1 (proj2 nf_det) _ _ _ _ C1 _ _ C2).
Qed.

Ltac whnfC_tac := first [ exact I | apply neDataC_whnf; assumption | apply neutral_whnf; assumption
                        | eapply nfcC_whnf; eassumption | eapply nfcE_whnf; eassumption ].

Ltac detC_step :=
  match goal with
  | H1 : redTy ?G ?A ?X _, H2 : redTy ?G ?A ?Y _ |- _ =>
      tryif constr_eq X Y then fail else
      let E := fresh "E" in
      assert (E : X = Y) by (eapply redTy_det; [exact H1 | whnfC_tac | exact H2 | whnfC_tac]);
      clear H2; inversion E; subst; try clear E
  | H1 : redTmC ?G ?t ?X _ _, H2 : redTmC ?G ?t ?Y _ _ |- _ =>
      tryif constr_eq X Y then fail else
      let E := fresh "E" in
      assert (E : X = Y) by (eapply redTmC_det; [exact H1 | whnfC_tac | exact H2 | whnfC_tac]);
      clear H2; inversion E; subst; try clear E
  | H1 : lookup ?G ?n ?A ?k, H2 : lookup ?G ?n ?B ?k' |- _ =>
      tryif constr_eq A B then (tryif constr_eq k k' then fail else
        let E1 := fresh "E" in let E2 := fresh "E" in
        destruct (lookup_det _ _ _ _ H1 _ _ H2) as [E1 E2]; subst) else
      let E1 := fresh "E" in let E2 := fresh "E" in
      destruct (lookup_det _ _ _ _ H1 _ _ H2) as [E1 E2]; subst
  | H1 : nfE ?G ?t ?A ?k ?v, H2 : nfE ?G ?t ?A ?k ?v2 |- _ =>
      tryif constr_eq v v2 then fail else
      (pose proof (proj1 nf_det _ _ _ _ _ H1 _ H2); subst)
  | H1 : nfE ?G ?t (tsort (kG _)) _ ?v, H2 : nfE ?G ?t (tsort (kG _)) _ ?v2 |- _ =>
      tryif constr_eq v v2 then fail else
      (pose proof (nfE_code_det _ _ _ _ _ _ H1 H2); subst)
  | IH : forall k2 v', nfC ?G ?t ?A k2 v' -> samecls ?k k2 -> ?v = v', H : nfC ?G ?t ?A ?k2 ?v2 |- _ =>
      tryif constr_eq v v2 then fail else
      (specialize (IH _ _ H ltac:(first [ exact I | apply samecls_refl | assumption
                                        | eapply samecls_trans; [eapply samecls_sym; eassumption | eassumption]
                                        | eapply samecls_trans; [eassumption | eapply samecls_sym; eassumption] ])); subst)
  | IH : forall k2 v', nfcC ?G ?t k2 v' -> ?v = v', H : nfcC ?G ?t _ ?v2 |- _ =>
      tryif constr_eq v v2 then fail else (specialize (IH _ _ H); subst)
  | IH : forall v' T' k', nfneC ?G ?n v' T' k' -> ?v = v' /\ _ /\ _, H : nfneC ?G ?n ?v2 _ _ |- _ =>
      tryif constr_eq v v2 then fail else
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      destruct (IH _ _ _ H) as (E1 & E2 & E3); clear IH; subst
  | N : neutral _ ?x |- _ =>
      lazymatch x with
      | tvar _ => fail | tapp _ _ _ => fail | tinst _ _ _ => fail | tJ _ _ _ _ _ _ _ _ => fail
      | tH _ _ _ _ => fail | tunbox _ _ => fail | tletbox _ _ _ _ => fail | toutS _ _ _ => fail
      | tfst _ _ _ => fail | tsnd _ _ _ => fail | tcase _ _ _ _ _ _ _ _ => fail
      | texfalso _ _ _ => fail | _ => exfalso; apply (proj2 N); exact I
      end
  | H : neDataC ?x |- _ =>
      lazymatch x with
      | tsum _ _ _ => fail | tid _ _ _ _ => fail | tclosed _ _ _ => fail
      | _ => tryif is_var x then fail else (inversion H; subst; clear H)
      end
  | H : notP kP |- _ => destruct H
  | H : samecls kP ?x, H' : notP ?x |- _ => destruct x; cbn in H, H'; contradiction
  | H : samecls ?x kP, H' : notP ?x |- _ => destruct x; cbn in H, H'; contradiction
  end.

Theorem nfC_det :
  (forall G t A k v, nfC G t A k v -> forall k2 v', nfC G t A k2 v' -> samecls k k2 -> v = v') /\
  (forall G w k' v, nfcC G w k' v -> forall k2 v', nfcC G w k2 v' -> v = v') /\
  (forall G n v T kn, nfneC G n v T kn -> forall v' T' k', nfneC G n v' T' k' -> v = v' /\ T = T' /\ samecls kn k').
Proof.
  apply nfC_ind3; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat detC_step;
    (* the η-rule of extension types: instantiate both premises at the identity *)
    try match goal with
    | IH : forall D r A0' b', wrenc D r ?G -> _ -> _ -> forall k2 v', nfC D (toutS Pe b' (ren r ?t)) A0' k2 v' -> _ -> ren r ?v = v',
      H : forall D r A0' b', wrenc D r ?G -> _ -> _ -> nfC D _ _ _ (ren r ?v2),
      HA : isty ?G ?A0 ?k0, Hb : typ (erestr Pe :: ?G) ?b ?A0 ?k0 |- _ =>
        tryif constr_eq v v2 then fail else
        let w := constr:(wrenc_id _ (isty_wf _ _ _ HA)) in
        let E := constr:(tyeq_refl _ _ _ HA) in
        let Eb := constr:(eq_refl' _ _ _ _ Hb) in
        pose proof (H _ _ _ _ w ltac:(rewrite ren_id; exact E) ltac:(rewrite ren_id; exact Eb)) as H';
        pose proof (IH _ _ _ _ w ltac:(rewrite ren_id; exact E) ltac:(rewrite ren_id; exact Eb) _ _ H' (samecls_refl _)) as E';
        rewrite !ren_id in E'; subst
    end;
    repeat detC_step; auto; try (split; [reflexivity | split; [reflexivity | first [exact I | apply samecls_refl]]]).
Qed.
