(** * Normal forms at [¶]-worlds are unique. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps CTy CNf.

Lemma neDataC_whnf X : neDataC X -> whnf phs X.
Proof. destruct 1; [apply neutral_whnf; assumption | exact Logic.I | exact Logic.I | exact Logic.I]. Qed.

Lemma nfcC_whnf G w k v : nfcC G w k v -> whnf phc w.
Proof. destruct 1; try exact Logic.I; try reflexivity. apply neutral_whnf; assumption. Qed.

Lemma redTmC_det G t w w' A k A' k' : redTmC G t w A k -> whnf phc w -> redTmC G t w' A' k' -> whnf phc w' -> w = w'.
Proof. intros [R _] HX [R' _] HY. exact (reds_whnf_det _ _ _ _ R HX R' HY). Qed.

Lemma samecls_refl k : samecls k k.
Proof. destruct k; exact Logic.I. Qed.

Lemma samecls_sym k k' : samecls k k' -> samecls k' k.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma samecls_trans k k' k'' : samecls k k' -> samecls k' k'' -> samecls k k''.
Proof. destruct k, k', k''; cbn; auto. Qed.

Ltac whnfC_tac := first [ exact Logic.I | apply neDataC_whnf; assumption | apply neutral_whnf; assumption
                        | eapply nfcC_whnf; eassumption
                        | match goal with N : neutral phs ?F |- whnf phs (tpapp _ _ ?F _) =>
                            split; [apply whnf_phs_phc, (proj1 N) |];
                            destruct F; try exact Logic.I; exfalso; apply (proj2 N); exact Logic.I end ].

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
  | IH : forall k2 v', nfC ?G ?t ?A k2 v' -> samecls ?k k2 -> ?v = v', H : nfC ?G ?t ?A ?k2 ?v2 |- _ =>
      tryif constr_eq v v2 then fail else
      (specialize (IH _ _ H ltac:(first [ exact Logic.I | apply samecls_refl | assumption
                                        | eapply samecls_trans; [eapply samecls_sym; eassumption | eassumption]
                                        | eapply samecls_trans; [eassumption | eapply samecls_sym; eassumption] ])); subst)
  | IH : forall k2 v', nfT ?G ?t k2 v' -> samecls ?k k2 -> ?v = v', H : nfT ?G ?t ?k2 ?v2 |- _ =>
      tryif constr_eq v v2 then fail else
      (specialize (IH _ _ H ltac:(first [ exact Logic.I | apply samecls_refl | assumption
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
      | tH _ _ _ _ _ _ _ _ _ => fail | tunbox _ => fail | tletbox _ _ _ _ _ _ => fail
      | tfst _ _ _ => fail | tsnd _ _ _ => fail | tcase _ _ _ _ _ _ _ _ => fail
      | texfalso _ _ _ => fail | tsel _ => fail | tflet _ _ _ _ _ _ => fail
      | tpapp _ _ _ _ => fail | tunpack _ _ _ _ _ _ _ _ => fail | tcoe _ _ _ _ _ _ _ _ => fail
      | _ => tryif is_var x then fail else (exfalso; apply (proj2 N); exact Logic.I)
      end
  | H : neDataC ?x |- _ =>
      lazymatch x with
      | tsum _ _ _ => fail | tid _ _ _ _ => fail | tparam _ _ _ => fail
      | _ => tryif is_var x then fail else (inversion H; subst; clear H)
      end
  | H : notpapp (tpapp _ _ _ _) |- _ => destruct H
  | H : notP kP |- _ => destruct H
  | H : samecls kP ?x, H' : notP ?x |- _ => destruct x; cbn in H, H'; contradiction
  | H : samecls ?x kP, H' : notP ?x |- _ => destruct x; cbn in H, H'; contradiction
  end.

Theorem nfC_det :
  (forall G t A k v, nfC G t A k v -> forall k2 v', nfC G t A k2 v' -> samecls k k2 -> v = v') /\
  (forall G w k' v, nfcC G w k' v -> forall k2 v', nfcC G w k2 v' -> v = v') /\
  (forall G n v T kn, nfneC G n v T kn -> forall v' T' k', nfneC G n v' T' k' -> v = v' /\ T = T' /\ samecls kn k') /\
  (forall G A k v, nfT G A k v -> forall k2 v', nfT G A k2 v' -> samecls k k2 -> v = v').
Proof.
  apply nfC_ind4; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat detC_step;
    repeat detC_step; auto; try (split; [reflexivity | split; [reflexivity | first [exact Logic.I | apply samecls_refl]]]).
Qed.

Corollary nfT_det G A k v k2 v' : nfT G A k v -> nfT G A k2 v' -> samecls k k2 -> v = v'.
Proof. intros H1 H2 Hs. exact (proj2 (proj2 (proj2 nfC_det)) _ _ _ _ H1 _ _ H2 Hs). Qed.
