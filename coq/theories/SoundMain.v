(** * The soundness theorem: assembly of the cases. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId.

(** Cases not yet proved. *)
Lemma s_J G A B d a b e kA kB : Pisty G A kA -> Pisty (Jctx G A kA) B kB -> Ptyp (evar A kA :: G) d (reflinst kA B) kB ->
  Ptyp G a A kA -> Ptyp G b A kA -> Ptyp G e (tid kA A a b) (kT (lvl kA)) ->
  Ptyp G (Syntax.tJ kA kB B d a b e) (inst3 B a b e) kB.
Admitted.
Lemma s_J_beta G A B d a kA kB : Pisty G A kA -> Pisty (Jctx G A kA) B kB -> Ptyp (evar A kA :: G) d (reflinst kA B) kB ->
  Ptyp G a A kA -> Ptmeq G (Syntax.tJ kA kB B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Admitted.
Lemma s_letbox G P A B a b k i : Pisty G A k -> Ptyp G a (tclosed P k A) (kpred P (lvl k)) ->
  Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  Ptyp (evar A k :: G) b (boxinst P B) (kpred P i) -> Ptyp G (tletbox P B a b) (inst1 B a) (kpred P i).
Admitted.
Lemma s_closed_beta G P A B a b k i : Ptyp G a A k -> Pisty (evar (tclosed P k A) (kpred P (lvl k)) :: G) B (kpred P i) ->
  Ptyp (evar A k :: G) b (boxinst P B) (kpred P i) ->
  Ptmeq G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a)) (kpred P i).
Admitted.
Lemma s_cong_pi G A A' B B' kA kB : Ptmeq G A A' (Syntax.tsort kA) (usort kA) ->
  Ptmeq (evar A kA :: G) B B' (Syntax.tsort kB) (usort kB) ->
  Ptmeq G (tpi kA kB A B) (tpi kA kB A' B') (Syntax.tsort (kpi kA kB)) (usort (kpi kA kB)).
Admitted.
Lemma s_cong_id G A A' a a' b b' k : Ptmeq G A A' (Syntax.tsort k) (usort k) -> Ptmeq G a a' A k -> Ptmeq G b b' A k ->
  Ptmeq G (tid k A a b) (tid k A' a' b') (Syntax.tsort (kT (lvl k))) (usort (kT (lvl k))).
Admitted.

Theorem soundness :
  (forall G, wf G -> Pwf G) /\
  (forall G A k, isty G A k -> Pisty G A k) /\
  (forall G t A k, typ G t A k -> Ptyp G t A k) /\
  (forall G A B k, tyeq G A B k -> Ptyeq G A B k) /\
  (forall G a b A k, tmeq G a b A k -> Ptmeq G a b A k).
Proof.
  apply igtt_mut; intros.
  (* wf *)
  - apply s_wf_nil.
  - eapply s_wf_var; eassumption.
  - eapply s_wf_restr; eassumption.
  (* isty *)
  - eapply s_decode; eassumption.
  - eapply s_decode_erased; eassumption.
  (* typ *)
  - eapply s_var; eassumption.
  - eapply s_conv; eassumption.
  - eapply s_wk; eassumption.
  - eapply s_wkr; eassumption.
  - eapply s_discharge; eassumption.
  - apply (s_sortform G (kT i)); assumption.
  - apply (s_sortform G (kG i)); assumption.
  - apply (s_sortform G kP); assumption.
  - eapply s_piform; eassumption.
  - eapply s_lam; eassumption.
  - eapply s_app; eassumption.
  - eapply s_unitform; eassumption.
  - eapply s_star; eassumption.
  - eapply s_emptyform; eassumption.
  - eapply s_exfalso; eassumption.
  - eapply s_idform; eassumption.
  - eapply s_refl; eassumption.
  - eapply s_J; eassumption.
  - eapply s_Hc; eassumption.
  - eapply s_He; eassumption.
  - eapply s_openform; eassumption.
  - eapply s_box; eassumption.
  - eapply s_unbox; eassumption.
  - eapply s_closedform; eassumption.
  - eapply s_cbox; eassumption.
  - eapply s_letbox; eassumption.
  - eapply s_extform; eassumption.
  - eapply s_inS; eassumption.
  - eapply s_outS; eassumption.
  - eapply s_dummy; eassumption.
  - eapply s_fallform; eassumption.
  - eapply s_Lam; eassumption.
  - eapply s_inst; eassumption.
  (* tyeq *)
  - eapply s_tyeq_decode; eassumption.
  - eapply s_tyeq_decode_erased; eassumption.
  - eapply s_tyeq_refl; eassumption.
  - eapply s_tyeq_sym; eassumption.
  - eapply s_tyeq_trans; eassumption.
  - eapply s_tyeq_wkr; eassumption.
  - eapply s_tyeq_discharge; eassumption.
  (* tmeq *)
  - eapply s_eq_refl; eassumption.
  - eapply s_eq_sym; eassumption.
  - eapply s_eq_trans; eassumption.
  - eapply s_eq_conv; eassumption.
  - eapply s_eq_wk; eassumption.
  - eapply s_eq_wkr; eassumption.
  - eapply s_eq_discharge; eassumption.
  - eapply s_eq_contracted; eassumption.
  - eapply s_prop_irr; eassumption.
  - eapply s_ghost_irr; eassumption.
  - eapply s_pi_beta; eassumption.
  - eapply s_pi_eta; eassumption.
  - eapply s_J_beta; eassumption.
  - eapply s_H_beta; eassumption.
  - eapply s_open_beta; eassumption.
  - eapply s_open_eta; eassumption.
  - eapply s_closed_beta; eassumption.
  - eapply s_ext_beta; eassumption.
  - eapply s_ext_eta; eassumption.
  - eapply s_ext_irr; eassumption.
  - eapply s_fall_beta; eassumption.
  - eapply s_fall_eta; eassumption.
  - eapply s_fall_irr; eassumption.
  - eapply s_cong_pi; eassumption.
  - eapply s_cong_app; eassumption.
  - eapply s_cong_id; eassumption.
  - eapply s_cong_outS; eassumption.
Qed.
