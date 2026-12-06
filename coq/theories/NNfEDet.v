(** * Normal forms at [¶ₑ] are unique. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NNfE.

Lemma lookup_det G n A k : lookup G n A k -> forall A2 k2, lookup G n A2 k2 -> A = A2 /\ k = k2.
Proof.
  assert (N : (forall G n A k, lookup G n A k -> nth_ty G n = Some (A, k)) /\
              (forall G n A k, clookup G n A k -> nth_ty G n = Some (A, k))).
  { apply look_mut; intros; cbn; try reflexivity;
      repeat match goal with H : nth_ty _ _ = _ |- _ => rewrite H; clear H end; reflexivity. }
  intros H1 A2 k2 H2.
  pose proof (proj1 N _ _ _ _ H1) as E1. rewrite (proj1 N _ _ _ _ H2) in E1. injection E1; auto.
Qed.

Lemma neutral_whnf ph t : neutral ph t -> whnf ph t.
Proof. intros [H _]; exact H. Qed.

Lemma neData_whnf X : neData X -> whnf phe X.
Proof. destruct 1; [apply neutral_whnf; assumption | exact I | exact I | exact I | exact I]. Qed.

Lemma nfcE_whnf G w k v : nfcE G w k v -> whnf phe w.
Proof. destruct 1; try exact I. apply neutral_whnf; assumption. Qed.

Lemma redTy_det G A X Y k k' : redTy G A X k -> whnf phe X -> redTy G A Y k' -> whnf phe Y -> X = Y.
Proof. intros [R _] HX [R' _] HY. exact (reds_whnf_det _ _ _ _ R HX R' HY). Qed.

Lemma redTm_det G t w w' A k A' k' : redTm G t w A k -> whnf phe w -> redTm G t w' A' k' -> whnf phe w' -> w = w'.
Proof. intros [R _] HX [R' _] HY. exact (reds_whnf_det _ _ _ _ R HX R' HY). Qed.

Ltac whnf_tac := first [ exact I | apply neData_whnf; assumption | apply neutral_whnf; assumption
                       | eapply nfcE_whnf; eassumption ].

Ltac det_step :=
  match goal with
  | H1 : redTy ?G ?A ?X _, H2 : redTy ?G ?A ?Y _ |- _ =>
      tryif constr_eq X Y then fail else
      let E := fresh "E" in
      assert (E : X = Y) by (eapply redTy_det; [exact H1 | whnf_tac | exact H2 | whnf_tac]);
      clear H2; inversion E; subst; try clear E
  | H1 : redTm ?G ?t ?X _ _, H2 : redTm ?G ?t ?Y _ _ |- _ =>
      tryif constr_eq X Y then fail else
      let E := fresh "E" in
      assert (E : X = Y) by (eapply redTm_det; [exact H1 | whnf_tac | exact H2 | whnf_tac]);
      clear H2; inversion E; subst; try clear E
  | H1 : lookup ?G ?n ?A ?k, H2 : lookup ?G ?n ?B ?k' |- _ =>
      tryif constr_eq A B then (tryif constr_eq k k' then fail else
        let E1 := fresh "E" in let E2 := fresh "E" in
        destruct (lookup_det _ _ _ _ H1 _ _ H2) as [E1 E2]; subst) else
      let E1 := fresh "E" in let E2 := fresh "E" in
      destruct (lookup_det _ _ _ _ H1 _ _ H2) as [E1 E2]; subst
  | IH : forall v', nfE ?G ?t ?A ?k v' -> ?v = v', H : nfE ?G ?t ?A ?k ?v2 |- _ =>
      tryif constr_eq v v2 then fail else (specialize (IH _ H); subst)
  | IH : forall k2 v', nfcE ?G ?t k2 v' -> ?v = v', H : nfcE ?G ?t _ ?v2 |- _ =>
      tryif constr_eq v v2 then fail else (specialize (IH _ _ H); subst)
  | IH : forall v' T' k', nfneE ?G ?n v' T' k' -> ?v = v' /\ _ /\ _, H : nfneE ?G ?n ?v2 _ _ |- _ =>
      tryif constr_eq v v2 then fail else
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      destruct (IH _ _ _ H) as (E1 & E2 & E3); clear IH; subst
  | N : neutral _ ?x |- _ =>
      lazymatch x with
      | tvar _ => fail | tapp _ _ _ => fail | tinst _ _ _ => fail | tJ _ _ _ _ _ _ _ _ => fail
      | tH _ _ _ _ => fail | tunbox _ _ => fail | tletbox _ _ _ _ => fail
      | tfst _ _ _ => fail | tsnd _ _ _ => fail | tcase _ _ _ _ _ _ _ _ => fail
      | texfalso _ _ _ => fail | tsel _ => fail | tflet _ _ _ _ _ _ => fail | tunpack _ _ _ _ _ _ _ _ => fail
      | _ => exfalso; apply (proj2 N); exact I
      end
  | H : neData ?x |- _ =>
      lazymatch x with
      | tsum _ _ _ => fail | tid _ _ _ _ => fail | tflat _ _ => fail | texists _ _ _ _ => fail
      | _ => tryif is_var x then fail else (inversion H; subst; clear H)
      end
  | H : rel ?k, H' : ~ rel ?k |- _ => contradiction
  | H : notP kP |- _ => destruct H
  end.

Theorem nf_det :
  (forall G t A k v, nfE G t A k v -> forall v', nfE G t A k v' -> v = v') /\
  (forall G w k' v, nfcE G w k' v -> forall k2 v', nfcE G w k2 v' -> v = v') /\
  (forall G n v T kn, nfneE G n v T kn -> forall v' T' k', nfneE G n v' T' k' -> v = v' /\ T = T' /\ kn = k').
Proof.
  apply nfE_ind3; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat det_step; auto.
Qed.
