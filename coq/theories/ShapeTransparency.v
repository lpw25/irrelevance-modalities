(** * Shape transparency: the type-level rules and the derived rules.

    The primitive rules ([Typing.v]) are code-level under [¶ₑ] ([st_open],
    [st_flat], [st_sharp], [st_fall], [st_exists]) and term-level under
    [🔒♯, ¶] ([st_unbox], [st_sel], [st_inst], [st_fint], [st_pack]).
    Here:
    - the type-level rules ST-Ty in any context proving [¶], by
      Decode-Eq-Erased (as Prop-Collapse);
    - the term-level rules in any context proving [¶], without the
      presupposition on the right-hand side;
    - the derived rules: [box a ≡ a], [a♯ ≡ a], [Λi.u ≡ u[a/i]],
      [let u♭ ≔ M in N ≡ N[M/u]] and [unpack s ≡ c[a/i, s/x]] in any
      context proving [¶]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NCode NLift NRed.

(** ** Locks under a phase *)

(** Under a phase, a [♯]-lock hides nothing either. *)
Lemma wren_sharp_out_phase G : wf G -> haspred G Pc -> wren G (fun n => n) (elock Msharp :: G).
Proof.
  intros H HP.
  assert (Hl : forall n A k, lookup (elock Msharp :: G) n A k -> lookup G n A k).
  { intros n A k Hn. inversion Hn; subst. assumption. }
  repeat split.
  - assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros Q HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. apply cl_phase; [apply Hl, clookup_lookup; exact Hn | exact HP].
Qed.

Lemma typ_sharp_out_phase G t A k : haspred G Pc -> typ (elock Msharp :: G) t A k -> typ G t A k.
Proof.
  intros Hp H. exact (typ_wren_id _ _ _ _ _ H (wren_sharp_out_phase _ (wf_inv_lock _ _ (typ_wf _ _ _ _ H)) Hp)).
Qed.

Lemma typ_flat_in_phase G t A k : haspred G Pc -> typ G t A k -> typ (elock Mflat :: G) t A k.
Proof. intros Hp H. exact (typ_wren_id _ _ _ _ _ H (wren_flat_in_phase _ (typ_wf _ _ _ _ H) Hp)). Qed.

Lemma isty_flat_in_phase G A k : haspred G Pc -> isty G A k -> isty (elock Mflat :: G) A k.
Proof. intros Hp H. exact (isty_wren_id _ _ _ _ H (wren_flat_in_phase _ (isty_wf _ _ _ H) Hp)). Qed.

Lemma kleq_kpi kA k : kleq k (kpi kA k).
Proof. destruct k; cbn; [lia | lia | exact I]. Qed.

(** ** The error point: every type is inhabited under [¶] *)

Lemma errt_typ_c G X k : haspred G Pc -> isty G X k -> typ G (errt k X) X k.
Proof.
  intros Hp HX. unfold errt. apply ty_exfalso; [| exact HX].
  apply prop_star_c; [exact Hp |]. apply decode, ty_emptyform, (isty_wf _ _ _ HX).
Qed.

(** ** ST-Ty: the type-level rules in any context proving [¶] *)

Lemma tyeq_st_open G A k : haspred G Pc -> isty G A k -> tyeq G (topen Pc k A) A k.
Proof. intros Hp HA. apply tyeq_decode_erased; [exact Hp |]. apply st_open; [apply hp_here | exact (isty_code _ _ _ HA)]. Qed.

Lemma tyeq_st_flat G A k : haspred G Pc -> isty G A k -> tyeq G (tflat k A) A k.
Proof. intros Hp HA. apply tyeq_decode_erased; [exact Hp |]. apply st_flat; [apply hp_here | exact (isty_code _ _ _ HA)]. Qed.

Lemma tyeq_st_sharp G A k : haspred G Pc -> isty G A k -> tyeq G (tsharp k A) A k.
Proof. intros Hp HA. apply tyeq_decode_erased; [exact Hp |]. apply st_sharp; [apply hp_here | exact (isty_code _ _ _ HA)]. Qed.

(** The premises of a binder, moved under [¶ₑ]. *)
Lemma binder_e G A B kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ (erestr Pe :: G) A (tsort kA) (usort kA) /\ typ (evar A kA :: erestr Pe :: G) B (tsort k) (usort k) /\
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pe :: G) (wk B) (ren (upr S) B) k.
Proof.
  intros HA HB Hc. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wren_wkr _ Pe Hw) as W0.
  pose proof (ren_isty _ _ _ _ _ HA W0) as HA0.
  pose proof (wren_up_isty _ _ _ _ _ HA0 W0) as W1. rewrite ren_id in HA0, W1.
  assert (Hw1 : wf (evar A kA :: erestr Pe :: G)) by (constructor; [constructor; exact Hw | exact HA0]).
  split; [exact (isty_code _ _ _ HA) |]. split.
  - exact (typ_wren_id _ _ _ _ _ (isty_code _ _ _ HB) (wren_swap _ _ _ Hw1)).
  - assert (HA2 : isty (evar A kA :: erestr Pe :: G) (ren (upr (fun n => n)) (wk A)) kA)
      by (rewrite ren_upr_id0; exact (isty_wk _ _ _ _ _ HA0 HA0)).
    pose proof (wren_up_isty _ _ _ _ _ HA2 W1) as W2. rewrite ren_upr_id0 in W2.
    pose proof (wren_restr Pc _ _ _ (wren_lock Msharp _ _ _ W2)) as W3.
    pose proof (ren_tyeq _ _ _ _ _ _ Hc W3) as Hc'. rewrite !ren_upr2_id0 in Hc'. exact Hc'.
Qed.

Lemma tyeq_st_fall G A B a kA k : haspred G Pc -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (tfall kA k A B) (inst1 B a) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha. apply tyeq_decode_erased; [exact Hp |].
  destruct (binder_e _ _ _ _ _ HA HB Hc) as (TA & TB & Hc').
  exact (st_fall _ _ _ _ _ _ (hp_here _ _) TA TB Hc' (ty_wkr _ Pe _ _ _ Ha)).
Qed.

Lemma tyeq_st_exists G A B a kA k : haspred G Pc -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (texists kA k A B) (inst1 B a) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha. apply tyeq_decode_erased; [exact Hp |].
  destruct (binder_e _ _ _ _ _ HA HB Hc) as (TA & TB & Hc').
  exact (st_exists _ _ _ _ _ _ (hp_here _ _) TA TB Hc' (ty_wkr _ Pe _ _ _ Ha)).
Qed.

(** ** ST-Tm in any context proving [¶] *)

Lemma st_unbox_gen G A r k : haspred G Pc -> isty G A k -> typ G r (topen Pc k A) k ->
  tmeq G (tunbox Pc r) r A k.
Proof.
  intros Hp HA Hr. apply st_unbox_adm; try assumption.
  exact (ty_conv _ _ _ _ _ Hr (tyeq_st_open _ _ _ Hp HA)).
Qed.

Lemma st_sel_gen G A M k : haspred G Pc -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) M (tsharp k A) k -> tmeq G (tsel M) M A k.
Proof.
  intros Hp HA HM. apply st_sel_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_flat_out _ _ _ _ HM)). exact (tyeq_st_sharp _ _ _ Hp (isty_flat_out _ _ _ HA)).
Qed.

Lemma st_inst_gen G A B g a kA k : haspred G Pc ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G a A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tmeq G (tinst k g a) g (inst1 B a) k.
Proof.
  intros Hp Hg Ha HB Hc. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  apply (st_inst_adm _ A B _ _ kA); try assumption.
  apply (typ_lower _ _ _ k (kpi kA k)); [apply kleq_kpi | exact (isty_subst _ _ _ _ _ _ HB Ha) |].
  exact (ty_conv _ _ _ _ _ Hg (tyeq_st_fall _ _ _ _ _ _ Hp HA HB Hc Ha)).
Qed.

Lemma st_fint_gen G A a k : haspred G Pc -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) a A k -> tmeq G (tfint a) a (tflat k A) k.
Proof.
  intros Hp HA Ha. apply st_fint_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_flat_out _ _ _ _ Ha)).
  exact (tyeq_sym _ _ _ _ (tyeq_st_flat _ _ _ Hp (isty_flat_out _ _ _ HA))).
Qed.

Lemma st_pack_gen G A B a t kA k : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G t (inst1 B a) k ->
  tmeq G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha Ht. apply st_pack_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) Ht)).
  exact (tyeq_sym _ _ _ _ (tyeq_st_exists _ _ _ _ _ _ Hp HA HB Hc Ha)).
Qed.

(** ** Derived rules (note §1.6) *)

(** [box a ≡ a]: [○]-η, since both unboxes are [a] under [¶]. *)
Lemma box_st G A a k : haspred G Pc -> isty G A k -> typ G a A k -> tmeq G (tbox Pc a) a (topen Pc k A) k.
Proof.
  intros Hp HA Ha.
  assert (Hb : typ G (tbox Pc a) (topen Pc k A) k) by (apply ty_box, ty_wkr, Ha).
  assert (Ha' : typ G a (topen Pc k A) k) by exact (ty_conv _ _ _ _ _ Ha (tyeq_sym _ _ _ _ (tyeq_st_open _ _ _ Hp HA))).
  apply open_eta; [exact Hb | exact Ha' |].
  apply (eq_trans _ _ a).
  - apply open_beta; [apply ty_wkr, Ha | apply hp_here].
  - apply eq_sym. apply st_unbox_gen; [apply hp_here | apply isty_wkr, HA | apply ty_wkr, Ha'].
Qed.

(** [a♯ ≡ a]: ST at [M ≔ a♯], and [♯]-β. *)
Lemma sint_st G A a k : haspred G Pc -> isty G A k -> typ (elock Msharp :: G) a A k ->
  tmeq G (tsint a) a (tsharp k A) k.
Proof.
  intros Hp HA Ha.
  pose proof (typ_sharp_out_phase _ _ _ _ Hp Ha) as Ha0.
  pose proof (isty_flat_in_phase _ _ _ Hp HA) as HA1.
  pose proof (ty_sint _ _ _ _ HA Ha) as Hs.
  pose proof (st_sel_gen _ _ _ _ Hp HA1 (typ_flat_in_phase _ _ _ _ Hp Hs)) as E1.
  pose proof (sharp_beta _ _ _ _ HA1 (typ_flat_in_phase _ _ _ _ Hp Ha0)) as E2.
  apply (eq_conv _ _ _ A); [| exact (tyeq_sym _ _ _ _ (tyeq_st_sharp _ _ _ Hp HA))].
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E1) E2).
Qed.

(** [Λi.u ≡ u[a/i]]: ST at [g ≔ Λi.u], and [∀]-β. *)
Lemma Lam_st G A b B a kA k : haspred G Pc -> isty G A kA -> isty (evar A kA :: G) B k -> typ (evar A kA :: G) b B k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tmeq G (tLam kA k A b) (inst1 b a) (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hb Hbc Hc Ha.
  pose proof (ty_Lam _ _ _ _ _ _ HA Hb Hbc Hc) as HL.
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp HL Ha HB Hc) as E1.
  pose proof (fall_beta _ _ _ _ _ _ _ HA Hb Hbc Hc Ha) as E2.
  apply (eq_conv _ _ _ (inst1 B a)); [| exact (tyeq_sym _ _ _ _ (tyeq_st_fall _ _ _ _ _ _ Hp HA HB Hc Ha))].
  apply (tmeq_kleq _ _ _ _ k); [apply kleq_kpi |].
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E1) E2).
Qed.

(** ** Cumulativity of codes into the sort of a binder *)

Lemma ty_cumulT_n G X i n : typ G X (tsort (kT i)) (usort (kT i)) -> typ G X (tsort (kT (n + i))) (usort (kT (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply ty_cumulT, IH, H]. Qed.

Lemma ty_cumulG_n G X i n : typ G X (tsort (kG i)) (usort (kG i)) -> typ G X (tsort (kG (n + i))) (usort (kG (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply ty_cumulG, IH, H]. Qed.

Lemma eq_cumulT_n G X Y i n : tmeq G X Y (tsort (kT i)) (usort (kT i)) -> tmeq G X Y (tsort (kT (n + i))) (usort (kT (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply eq_cumulT, IH, H]. Qed.

Lemma eq_cumulG_n G X Y i n : tmeq G X Y (tsort (kG i)) (usort (kG i)) -> tmeq G X Y (tsort (kG (n + i))) (usort (kG (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply eq_cumulG, IH, H]. Qed.

Lemma typ_cumul_kpi G X kA k : typ G X (tsort k) (usort k) -> typ G X (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros H. destruct k as [i|i|]; cbn [kpi]; [| | exact H].
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply ty_cumulT_n, H.
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply ty_cumulG_n, H.
Qed.

Lemma tmeq_cumul_kpi G X Y kA k : tmeq G X Y (tsort k) (usort k) -> tmeq G X Y (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros H. destruct k as [i|i|]; cbn [kpi]; [| | exact H].
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply eq_cumulT_n, H.
  - replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply eq_cumulG_n, H.
Qed.

(** [let u♭ ≔ M in N ≡ N[M/u]]: ST at [a ≔ M], and [♭]-β. *)
Lemma flet_st G A C M N k kC : haspred G Pc -> isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  tmeq G (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC HM HN. pose proof (isty_flat_out _ _ _ HA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (ty_conv _ _ _ _ _ HM (tyeq_st_flat _ _ _ Hp HA0)) as TM.
  pose proof (typ_flat_in_phase _ _ _ _ Hp TM) as TMf.
  pose proof (st_fint_gen _ _ _ _ Hp HA TMf) as E1.
  pose proof (ty_fint _ _ _ _ HA TMf) as TfM.
  assert (E2 : tmeq G (tflet kC k A C M N) (tflet kC k A C (tfint M) N) (inst1 C M) kC).
  { apply cong_flet; [exact HA | apply tyeq_refl', HA | apply tyeq_refl', HC | apply eq_sym, E1 | apply eq_refl', HN]. }
  pose proof (flat_beta _ _ _ _ _ _ _ HA HC TMf HN) as E3.
  refine (eq_trans _ _ _ _ _ _ E2 (eq_conv _ _ _ _ _ _ E3 _)).
  exact (inst_cong_c _ (tflat k A) k _ _ _ _ Hp HF HC E1 TfM HM).
Qed.

(** [unpack s ≡ c[a/i, s/x]] at the error point [a]: ST at [t ≔ s], and [∃]-β. *)
Lemma unpack_st G A B C c s kA k kC : haspred G Pc ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C c s) (inst2 c (errt kA A) s) (inst1 C s) kC.
Proof.
  intros Hp HA HB Hc HC Hcc Hci Hs.
  pose proof (errt_typ_c _ _ _ Hp HA) as Te.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HX].
  pose proof (isty_subst _ _ _ _ _ _ HB Te) as HBe.
  pose proof (typ_lower _ _ _ k (kpi kA k) (kleq_kpi kA k) HBe
                (ty_conv _ _ _ _ _ Hs (tyeq_st_exists _ _ _ _ _ _ Hp HA HB Hc Te))) as Ts.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Te Ts) as E1.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Te Ts) as Tp.
  assert (E2 : tmeq G (tunpack kA k kC A B C c s) (tunpack kA k kC A B C c (tpack kA k (errt kA A) s)) (inst1 C s) kC).
  { apply cong_unpack; try assumption; [apply tyeq_refl', HA | apply tyeq_refl', HB | apply tyeq_refl', HC |
      apply eq_refl', Hcc | apply eq_sym, E1]. }
  pose proof (exists_beta _ _ _ _ _ _ _ _ _ _ HA HB Hc HC Hcc Hci Te Ts) as E3.
  refine (eq_trans _ _ _ _ _ _ E2 (eq_conv _ _ _ _ _ _ E3 _)).
  exact (inst_cong_c _ _ _ _ _ _ _ Hp HX HC E1 Tp Hs).
Qed.
