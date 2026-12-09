(** * Functionality (the paper's Lemma "Functionality").

    The paper: let [Δ ⊢ a ≡ a' : A]; then
    + [Δ, z : A ⊢ C type] implies [Δ ⊢ C[a/z] ≅ C[a'/z]];
    + [Δ, z : A ⊢ t : B] implies [Δ ⊢ t[a/z] ≡ t[a'/z] : B[a/z]].

    The paper proves it by induction on derivations, with a congruence rule
    for each rule. Here Π, [β] and the congruence of application are
    primitive, so no induction is needed: [t[a/z]] is [(λz. t) a] by [β],
    and [(λz. t) a ≡ (λz. t) a'] by congruence. A type [C] is a code
    ([isty_code]), so part (i) is the instance of part (ii) at the universe,
    followed by [Decode-Eq] ([inst_cong]).

    The paper's judgements carry presuppositions: [Δ ⊢ a ≡ a' : A]
    presupposes [Δ ⊢ a : A] and [Δ ⊢ a' : A], and [Δ, z : A ⊢ t : B]
    presupposes [Δ, z : A ⊢ B type]. The Coq development has no
    presupposition lemma ([tmeq → typ], [typ → isty]), so these are
    hypotheses of the statements. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

(** ** Part (i): types *)

Theorem functionality_ty D A kA a a' C kC :
  typ D a A kA -> typ D a' A kA -> tmeq D a a' A kA ->
  isty (evar A kA :: D) C kC ->
  tyeq D (inst1 C a) (inst1 C a') kC.
Proof.
  intros Ha Ha' E HC.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HA.
  exact (inst_cong _ _ _ _ _ _ _ HA HC Ha Ha' E).
Qed.

(** ** Part (ii): terms *)

Theorem functionality_tm D A kA a a' t B kB :
  typ D a A kA -> typ D a' A kA -> tmeq D a a' A kA ->
  isty (evar A kA :: D) B kB -> typ (evar A kA :: D) t B kB ->
  tmeq D (inst1 t a) (inst1 t a') (inst1 B a) kB.
Proof.
  intros Ha Ha' E HB Ht.
  pose proof (proj2 (wf_inv_var _ _ _ (typ_wf _ _ _ _ Ht))) as HA.
  pose proof (ty_lam _ _ _ _ _ _ HA Ht) as Hf.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf) E HB) as C.
  pose proof (pi_beta _ _ _ _ _ _ _ Ht Ha) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ Ht Ha') as B2.
  pose proof (functionality_ty _ _ _ _ _ _ _ Ha Ha' E HB) as TE.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1)
           (eq_trans _ _ _ _ _ _ C (eq_conv _ _ _ _ _ _ B2 (tyeq_sym _ _ _ _ TE)))).
Qed.
