(** * Functionality (the paper's Lemma "Functionality").

    The paper: let [Δ ⊢ a ≡ a' : A]; then
    + [Δ, z : A ⊢ C type] implies [Δ ⊢ C[a/z] ≅ C[a'/z]];
    + [Δ, z : A ⊢ t : B] implies [Δ ⊢ t[a/z] ≡ t[a'/z] : B[a/z]].

    The paper proves it by induction on derivations, with a congruence rule
    for each rule. Here Π, [β] and the congruence of application are
    primitive, so no induction is needed: [t[a/z]] is [(λz. t) a] by [β],
    and [(λz. t) a ≡ (λz. t) a'] by congruence ([code_cong],
    [inst_cong_c] for codes). A type [C] is a code, in [Δ, z : A] itself or,
    when that context proves [¶], under [¶ₑ] ([isty_code]); type equality is
    then [Decode-Eq], resp. [Decode-Eq-Erased].

    The paper's judgements carry presuppositions: [Δ ⊢ a ≡ a' : A]
    presupposes [Δ ⊢ a : A] and [Δ ⊢ a' : A], and [Δ, z : A ⊢ t : B]
    presupposes [Δ, z : A ⊢ B type]. The Coq rule set has no general
    presupposition lemma ([tmeq → typ], [typ → isty]) in a context without
    a phase, so these are hypotheses of the general statements. They are
    derivable, and dropped, where the normalisation proof gives the
    presupposition lemmas: the type presupposition in any context proving
    [¶] ([c_typ_isty]), and all of them in a context proving [¶ₑ]
    ([e_tmeq_typ], [e_typ_isty]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode NNfEAux CNfAux.

(** ** Part (i): types *)

Theorem functionality_ty D A kA a a' C kC :
  typ D a A kA -> typ D a' A kA -> tmeq D a a' A kA ->
  isty (evar A kA :: D) C kC ->
  tyeq D (inst1 C a) (inst1 C a') kC.
Proof.
  intros Ha Ha' E HC.
  pose proof (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HC))) as HA.
  destruct (NDecl.isty_code _ _ _ HC) as [TC | [Hp _]].
  - apply tyeq_decode. exact (code_cong _ _ _ _ _ _ _ HA TC Ha Ha' E).
  - exact (inst_cong_c _ _ _ _ _ _ _ (haspred_var_inv _ _ _ _ Hp) HA HC E Ha Ha').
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

(** ** Without the presuppositions, where they are derivable *)

(** In a context proving [¶] the type of a term is a type. *)
Corollary functionality_tm_c D A kA a a' t B kB : haspred D Pc ->
  typ D a A kA -> typ D a' A kA -> tmeq D a a' A kA ->
  typ (evar A kA :: D) t B kB ->
  tmeq D (inst1 t a) (inst1 t a') (inst1 B a) kB.
Proof.
  intros Hp Ha Ha' E Ht.
  exact (functionality_tm _ _ _ _ _ _ _ _ Ha Ha' E (c_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) Ht) Ht).
Qed.

(** In a context proving [¶ₑ] every presupposition is derivable: these are
    the paper's statements verbatim. *)
Corollary functionality_ty_e D A kA a a' C kC : haspred D Pe ->
  tmeq D a a' A kA -> isty (evar A kA :: D) C kC ->
  tyeq D (inst1 C a) (inst1 C a') kC.
Proof.
  intros Hp E HC. destruct (e_tmeq_typ _ _ _ _ _ Hp E) as [Ha Ha'].
  exact (functionality_ty _ _ _ _ _ _ _ Ha Ha' E HC).
Qed.

Corollary functionality_tm_e D A kA a a' t B kB : haspred D Pe ->
  tmeq D a a' A kA -> typ (evar A kA :: D) t B kB ->
  tmeq D (inst1 t a) (inst1 t a') (inst1 B a) kB.
Proof.
  intros Hp E Ht. destruct (e_tmeq_typ _ _ _ _ _ Hp E) as [Ha Ha'].
  exact (functionality_tm _ _ _ _ _ _ _ _ Ha Ha' E (e_typ_isty _ _ _ _ (hp_var _ _ _ _ Hp) Ht) Ht).
Qed.
