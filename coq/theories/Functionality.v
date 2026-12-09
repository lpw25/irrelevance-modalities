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

    The statements are the paper's. What its judgements presuppose
    ([Δ ⊢ a : A], [Δ ⊢ a' : A], [Δ ⊢ A type] and [Δ, z : A ⊢ B type])
    follows from the hypotheses by the presupposition theorem (Presup.v). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl Presup.

(** ** Part (i): types *)

Theorem functionality_ty D A kA a a' C kC :
  tmeq D a a' A kA -> isty (evar A kA :: D) C kC -> tyeq D (inst1 C a) (inst1 C a') kC.
Proof.
  intros E HC.
  exact (inst_cong _ _ _ _ _ _ _ (tmeq_isty _ _ _ _ _ E) HC (tmeq_typ_l _ _ _ _ _ E) (tmeq_typ_r _ _ _ _ _ E) E).
Qed.

(** ** Part (ii): terms *)

Theorem functionality_tm D A kA a a' t B kB :
  tmeq D a a' A kA -> typ (evar A kA :: D) t B kB -> tmeq D (inst1 t a) (inst1 t a') (inst1 B a) kB.
Proof.
  intros E Ht. pose proof (typ_isty _ _ _ _ Ht) as HB.
  pose proof (ty_lam _ _ _ _ _ _ (tmeq_isty _ _ _ _ _ E) Ht) as Hf.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ (eq_refl' _ _ _ _ Hf) E HB) as C.
  pose proof (pi_beta _ _ _ _ _ _ _ Ht (tmeq_typ_l _ _ _ _ _ E)) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ Ht (tmeq_typ_r _ _ _ _ _ E)) as B2.
  pose proof (functionality_ty _ _ _ _ _ _ _ E HB) as TE.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1)
           (eq_trans _ _ _ _ _ _ C (eq_conv _ _ _ _ _ _ B2 (tyeq_sym _ _ _ _ TE)))).
Qed.
