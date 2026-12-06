(** * Type-level congruence rules (admissible)

    [tyeq] has no congruence rules for type formers of its own, but they
    are admissible. Type equality is code equality:
    - in a context that does not prove [¶], in the context itself
      ([tyeq_code_nopc], from [Decide.nopc_codes]);
    - in a context that proves [¶], under [¶ₑ] (Decode-Eq-Erased;
      [tyeq_code_pc], from [NCode.tyeq_code]).
    So each type-level congruence follows from the code-level one, applied
    in [Γ] or in [Γ, ¶ₑ]. In the second case every premise is moved under
    [¶ₑ] by inserting the restriction below its binders and locks
    ([CNfSound.wf_ins]).

    Premises are type equalities for type arguments (in the extended
    context for binders, over the left type, as in the code-level rules)
    and term equalities for term arguments.

    The open modality is the exception: its argument lives in [Γ, ¶P], where
    type equality is only code equality under [¶ₑ]. So [tyeq_open] needs
    [P = Pe] or a context proving [¶]. In a context without [¶], the
    contracted open modality [○] has only the code-level congruence
    ([cong_open]): from [Γ, ¶ ⊢ A ≅ A'] alone (e.g. Prop-Collapse) the
    codes [○A] and [○A'] need not be equal. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode CTy CNfSound Decide.

(** ** Type equality is code equality *)

Lemma tyeq_code_nopc G A B k : ~ haspred G Pc -> tyeq G A B k <-> tmeq G A B (tsort k) (usort k).
Proof.
  intros Hn. split; [intros H; exact (proj1 (proj2 (proj2 (proj2 nopc_codes))) _ _ _ _ H Hn) | apply tyeq_decode].
Qed.

Lemma tyeq_code_pc G A B k : haspred G Pc -> tyeq G A B k <-> tmeq (erestr Pe :: G) A B (tsort k) (usort k).
Proof. intros Hp. split; [apply tyeq_code | apply tyeq_decode_erased; exact Hp]. Qed.

(** ** Moving premises under [¶ₑ] *)

Lemma ins_tyeq_code D G A B k : tyeq (D ++ G) A B k -> tmeq (D ++ erestr Pe :: G) A B (tsort k) (usort k).
Proof.
  intros H. pose proof (proj2 (wf_ins D Pe G (tyeq_wf _ _ _ _ H))) as W.
  apply tyeq_code_e; [exact (haspred_app _ _ _ (hp_here _ _)) | exact (tyeq_wren_id _ _ _ _ _ H W)].
Qed.

Lemma ins_tyeq D G A B k : tyeq (D ++ G) A B k -> tyeq (D ++ erestr Pe :: G) A B k.
Proof. intros H. exact (tyeq_wren_id _ _ _ _ _ H (proj2 (wf_ins D Pe G (tyeq_wf _ _ _ _ H)))). Qed.

Lemma ins_tmeq D G a b A k : tmeq (D ++ G) a b A k -> tmeq (D ++ erestr Pe :: G) a b A k.
Proof. intros H. exact (tmeq_wren_id _ _ _ _ _ _ H (proj2 (wf_ins D Pe G (tmeq_wf _ _ _ _ _ H)))). Qed.

(** In a context without [¶], neither are its extensions by variables and locks. *)
Lemma nopc_code0 G A B k : ~ haspred G Pc -> tyeq G A B k -> tmeq G A B (tsort k) (usort k).
Proof. intros Hn. apply (tyeq_code_nopc _ _ _ _ Hn). Qed.

Lemma nopc_code1 G F kF A B k : ~ haspred G Pc -> tyeq (evar F kF :: G) A B k ->
  tmeq (evar F kF :: G) A B (tsort k) (usort k).
Proof. intros Hn. apply nopc_code0, nopc_var, Hn. Qed.

Lemma nopc_codeL G m A B k : ~ haspred G Pc -> tyeq (elock m :: G) A B k ->
  tmeq (elock m :: G) A B (tsort k) (usort k).
Proof. intros Hn. apply nopc_code0, nopc_lock, Hn. Qed.

(** ** The congruences *)

Lemma tyeq_pi G A A' B B' kA kB : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' kB ->
  tyeq G (tpi kA kB A B) (tpi kA kB A' B') (kpi kA kB).
Proof.
  intros HA HB. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_pi; [exact (ins_tyeq_code [] _ _ _ _ HA) | exact (ins_tyeq_code [_] _ _ _ _ HB)].
  - apply tyeq_decode. apply cong_pi; [exact (nopc_code0 _ _ _ _ Hn HA) | exact (nopc_code1 _ _ _ _ _ _ Hn HB)].
Qed.

Lemma tyeq_sig G A A' B B' kA kB : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' kB ->
  tyeq G (tsig kA kB A B) (tsig kA kB A' B') (ksig kA kB).
Proof.
  intros HA HB. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_sig; [exact (ins_tyeq_code [] _ _ _ _ HA) | exact (ins_tyeq_code [_] _ _ _ _ HB)].
  - apply tyeq_decode. apply cong_sig; [exact (nopc_code0 _ _ _ _ Hn HA) | exact (nopc_code1 _ _ _ _ _ _ Hn HB)].
Qed.

(** [∀], with the constancy premise for both sides, as in [cong_fall]. *)
Lemma tyeq_fall G A A' B B' kA k : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  tyeq G (tfall kA k A B) (tfall kA k A' B') (kpi kA k).
Proof.
  intros HA HB C1 C2. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_fall; [exact (ins_tyeq_code [] _ _ _ _ HA) | exact (ins_tyeq_code [_] _ _ _ _ HB)
                     | exact (ins_tyeq [_; _; _; _] _ _ _ _ C1) | exact (ins_tyeq [_; _; _; _] _ _ _ _ C2)].
  - apply tyeq_decode.
    apply cong_fall; [exact (nopc_code0 _ _ _ _ Hn HA) | exact (nopc_code1 _ _ _ _ _ _ Hn HB) | exact C1 | exact C2].
Qed.

(** [∃], likewise, as in [cong_exists]. *)
Lemma tyeq_exists G A A' B B' kA k : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  tyeq G (texists kA k A B) (texists kA k A' B') (kpi kA k).
Proof.
  intros HA HB C1 C2. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_exists; [exact (ins_tyeq_code [] _ _ _ _ HA) | exact (ins_tyeq_code [_] _ _ _ _ HB)
                       | exact (ins_tyeq [_; _; _; _] _ _ _ _ C1) | exact (ins_tyeq [_; _; _; _] _ _ _ _ C2)].
  - apply tyeq_decode.
    apply cong_exists; [exact (nopc_code0 _ _ _ _ Hn HA) | exact (nopc_code1 _ _ _ _ _ _ Hn HB) | exact C1 | exact C2].
Qed.

Lemma tyeq_id G A A' a a' b b' k : tyeq G A A' k -> tmeq G a a' A k -> tmeq G b b' A k ->
  tyeq G (tid k A a b) (tid k A' a' b') (kT (lvl k)).
Proof.
  intros HA Ha Hb. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_id; [exact (ins_tyeq_code [] _ _ _ _ HA) | exact (eq_wkr _ _ _ _ _ _ Ha) | exact (eq_wkr _ _ _ _ _ _ Hb)].
  - apply tyeq_decode. apply cong_id; [exact (nopc_code0 _ _ _ _ Hn HA) | exact Ha | exact Hb].
Qed.

Lemma tyeq_sum G A A' B B' k : sumsort k -> tyeq G A A' k -> tyeq G B B' k ->
  tyeq G (tsum k A B) (tsum k A' B') k.
Proof.
  intros Hk HA HB. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|].
    apply cong_sum; [exact Hk | exact (ins_tyeq_code [] _ _ _ _ HA) | exact (ins_tyeq_code [] _ _ _ _ HB)].
  - apply tyeq_decode. apply cong_sum; [exact Hk | exact (nopc_code0 _ _ _ _ Hn HA) | exact (nopc_code0 _ _ _ _ Hn HB)].
Qed.

(** The open modalities: [○ₑ] in any context, [○] in a context proving [¶]. *)
Lemma tyeq_open G P A A' k : P = Pe \/ haspred G Pc -> tyeq (erestr P :: G) A A' k ->
  tyeq G (topen P k A) (topen P k A') k.
Proof.
  intros HP H. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|]. apply cong_open. exact (ins_tyeq_code [_] _ _ _ _ H).
  - destruct HP as [->|Hp]; [|contradiction].
    apply tyeq_decode, cong_open. exact (tyeq_code_e _ _ _ _ (hp_here _ _) H).
Qed.

Lemma tyeq_openE G A A' k : tyeq (erestr Pe :: G) A A' k -> tyeq G (topen Pe k A) (topen Pe k A') k.
Proof. apply tyeq_open. left. reflexivity. Qed.

Lemma tyeq_open_phase G P A A' k : haspred G Pc -> tyeq (erestr P :: G) A A' k ->
  tyeq G (topen P k A) (topen P k A') k.
Proof. intros Hp. apply tyeq_open. right. exact Hp. Qed.

Lemma tyeq_closed G P A A' k : tyeq G A A' k ->
  tyeq G (tclosed P k A) (tclosed P k A') (kpred P (lvl k)).
Proof.
  intros HA. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|]. apply cong_closed. exact (ins_tyeq_code [] _ _ _ _ HA).
  - apply tyeq_decode, cong_closed. exact (nopc_code0 _ _ _ _ Hn HA).
Qed.


Lemma tyeq_flat G A A' k : tyeq (elock Mflat :: G) A A' k -> tyeq G (tflat k A) (tflat k A') k.
Proof.
  intros HA. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|]. apply cong_flat. exact (ins_tyeq_code [_] _ _ _ _ HA).
  - apply tyeq_decode, cong_flat. exact (nopc_codeL _ _ _ _ _ Hn HA).
Qed.

Lemma tyeq_sharp G A A' k : tyeq G A A' k -> tyeq G (tsharp k A) (tsharp k A') k.
Proof.
  intros HA. destruct (haspred_dec G Pc) as [Hp|Hn].
  - apply tyeq_decode_erased; [exact Hp|]. apply cong_sharp. exact (ins_tyeq_code [] _ _ _ _ HA).
  - apply tyeq_decode, cong_sharp. exact (nopc_code0 _ _ _ _ Hn HA).
Qed.

(** ** Example: Prop-Collapse under a binder

    Under [¶], [Σ(l : L). P l ≅ Σ(l : L). Q l] for any two families of
    propositions. *)
Lemma tyeq_sig_prop_collapse G L P Q kL : haspred G Pc -> isty G L kL ->
  isty (evar L kL :: G) P kP -> isty (evar L kL :: G) Q kP ->
  tyeq G (tsig kL kP L P) (tsig kL kP L Q) (ksig kL kP).
Proof.
  intros Hp HL HP HQ. apply tyeq_sig; [apply tyeq_refl; exact HL|].
  apply tyeq_prop_collapse; [apply hp_var; exact Hp | exact HP | exact HQ].
Qed.
