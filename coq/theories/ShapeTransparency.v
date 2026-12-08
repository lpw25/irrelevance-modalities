(** * Shape transparency: the type-level rules and the derived rules.

    The primitive rules ([Typing.v]) are type-level under [¶]
    ([tyeq_st_open], [tyeq_st_flat], [tyeq_st_sharp], [tyeq_st_fall],
    [tyeq_st_exists], with the type as a code) and term-level under
    [🔒♯, ¶] ([st_unbox], [st_sel], [st_inst], [st_fint], [st_pack]).
    Here:
    - the type-level rules from types rather than codes;
    - the term-level rules in any context proving [¶], without the
      presupposition on the right-hand side;
    - the derived rules: [box a ≡ a], [a♯ ≡ a], [Λi.u ≡ u[a/i]],
      [let u♭ ≔ M in N ≡ N[M/u]] and [unpack s ≡ c[a/i, s/x]] in any
      context proving [¶]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NLift NRed.

(** ** Locks under a phase *)

(** Under a phase, a [♯]-lock hides nothing either. *)
Lemma wren_sharp_out_phase G : wf G -> haspred G -> wren G (fun n => n) (elock Msharp :: G).
Proof.
  intros H HP.
  assert (Hl : forall n A k, lookup (elock Msharp :: G) n A k -> lookup G n A k).
  { intros n A k Hn. inversion Hn; subst. assumption. }
  repeat split.
  - assumption.
  - intros n A k Hn. rewrite ren_id. auto.
  - intros HQ. eapply haspred_lock_inv. eassumption.
  - intros n A k Hn. rewrite ren_id. apply cl_phase; [apply Hl, clookup_lookup; exact Hn | exact HP].
Qed.

Lemma typ_sharp_out_phase G t A k : haspred G -> typ (elock Msharp :: G) t A k -> typ G t A k.
Proof.
  intros Hp H. exact (typ_wren_id _ _ _ _ _ H (wren_sharp_out_phase _ (wf_inv_lock _ _ (typ_wf _ _ _ _ H)) Hp)).
Qed.

Lemma typ_flat_in_phase G t A k : haspred G -> typ G t A k -> typ (elock Mflat :: G) t A k.
Proof. intros Hp H. exact (typ_wren_id _ _ _ _ _ H (wren_flat_in_phase _ (typ_wf _ _ _ _ H) Hp)). Qed.

Lemma isty_flat_in_phase G A k : haspred G -> isty G A k -> isty (elock Mflat :: G) A k.
Proof. intros Hp H. exact (isty_wren_id _ _ _ _ H (wren_flat_in_phase _ (isty_wf _ _ _ H) Hp)). Qed.

Lemma kleq_kpi kA k : kleq k (kpi kA k).
Proof. destruct k; cbn; [lia | exact I]. Qed.

(** ** The error point: every type is inhabited under [¶] *)

Lemma errt_typ_c G X k : haspred G -> isty G X k -> typ G (errt k X) X k.
Proof.
  intros Hp HX. unfold errt. apply ty_exfalso; [| exact HX].
  apply prop_star; [exact Hp |]. apply decode, ty_emptyform, (isty_wf _ _ _ HX).
Qed.

(** ** ST-Ty, from types rather than codes *)

Lemma st_open_ty G A k : haspred G -> isty G A k -> tyeq G (topen k A) A k.
Proof. intros Hp HA. apply tyeq_st_open; [exact Hp | exact (isty_code _ _ _ HA)]. Qed.

Lemma st_flat_ty G A k : haspred G -> isty G A k -> tyeq G (tflat k A) A k.
Proof.
  intros Hp HA. apply tyeq_st_flat; [exact Hp | apply isty_code, isty_flat_in_phase; assumption | exact (isty_code _ _ _ HA)].
Qed.

Lemma st_sharp_ty G A k : haspred G -> isty G A k -> tyeq G (tsharp k A) A k.
Proof. intros Hp HA. apply tyeq_st_sharp; [exact Hp | exact (isty_code _ _ _ HA)]. Qed.

Lemma st_fall_ty G A B a kA k : haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (tfall kA k A B) (inst1 B a) (kpi kA k).
Proof. intros Hp HA HB Hc Ha. apply tyeq_st_fall; try assumption; apply isty_code; assumption. Qed.

Lemma st_exists_ty G A B a kA k : haspred G -> isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tyeq G (texists kA k A B) (inst1 B a) (kpi kA k).
Proof. intros Hp HA HB Hc Ha. apply tyeq_st_exists; try assumption; apply isty_code; assumption. Qed.

(** ** ST-Tm in any context proving [¶] *)

Lemma st_unbox_gen G A r k : haspred G -> isty G A k -> typ G r (topen k A) k ->
  tmeq G (tunbox r) r A k.
Proof.
  intros Hp HA Hr. apply st_unbox_adm; try assumption.
  exact (ty_conv _ _ _ _ _ Hr (st_open_ty _ _ _ Hp HA)).
Qed.

Lemma st_sel_gen G A M k : haspred G -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) M (tsharp k A) k -> tmeq G (tsel M) M A k.
Proof.
  intros Hp HA HM. apply st_sel_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_flat_out _ _ _ _ HM)). exact (st_sharp_ty _ _ _ Hp (isty_flat_out _ _ _ HA)).
Qed.

Lemma st_inst_gen G A B g a kA k : haspred G ->
  typ G g (tfall kA k A B) (kpi kA k) -> typ G a A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tmeq G (tinst k g a) g (inst1 B a) k.
Proof.
  intros Hp Hg Ha HB Hc. destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HB)) as [_ HA].
  apply (st_inst_adm _ A B _ _ kA); try assumption.
  apply (typ_lower _ _ _ k (kpi kA k)); [apply kleq_kpi | exact (isty_subst _ _ _ _ _ _ HB Ha) |].
  exact (ty_conv _ _ _ _ _ Hg (st_fall_ty _ _ _ _ _ _ Hp HA HB Hc Ha)).
Qed.

Lemma st_fint_gen G A a k : haspred G -> isty (elock Mflat :: G) A k ->
  typ (elock Mflat :: G) a A k -> tmeq G (tfint a) a (tflat k A) k.
Proof.
  intros Hp HA Ha. apply st_fint_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_flat_out _ _ _ _ Ha)).
  exact (tyeq_sym _ _ _ _ (st_flat_ty _ _ _ Hp (isty_flat_out _ _ _ HA))).
Qed.

Lemma st_pack_gen G A B a t kA k : haspred G ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G t (inst1 B a) k ->
  tmeq G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc Ha Ht. apply st_pack_adm; try assumption.
  apply (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) Ht)).
  exact (tyeq_sym _ _ _ _ (st_exists_ty _ _ _ _ _ _ Hp HA HB Hc Ha)).
Qed.

(** ** Derived rules (note §1.6) *)

(** [box a ≡ a]: [○]-η, since both unboxes are [a] under [¶]. *)
Lemma box_st G A a k : haspred G -> isty G A k -> typ G a A k -> tmeq G (tbox a) a (topen k A) k.
Proof.
  intros Hp HA Ha.
  assert (Hb : typ G (tbox a) (topen k A) k) by (apply ty_box, ty_wkr, Ha).
  assert (Ha' : typ G a (topen k A) k) by exact (ty_conv _ _ _ _ _ Ha (tyeq_sym _ _ _ _ (st_open_ty _ _ _ Hp HA))).
  apply open_eta; [exact Hb | exact Ha' |].
  apply (eq_trans _ _ a).
  - apply open_beta; [apply ty_wkr, Ha | apply hp_here].
  - apply eq_sym. apply st_unbox_gen; [apply hp_here | apply isty_wkr, HA | apply ty_wkr, Ha'].
Qed.

(** [a♯ ≡ a]: ST at [M ≔ a♯], and [♯]-β. *)
Lemma sint_st G A a k : haspred G -> isty G A k -> typ (elock Msharp :: G) a A k ->
  tmeq G (tsint a) a (tsharp k A) k.
Proof.
  intros Hp HA Ha.
  pose proof (typ_sharp_out_phase _ _ _ _ Hp Ha) as Ha0.
  pose proof (isty_flat_in_phase _ _ _ Hp HA) as HA1.
  pose proof (ty_sint _ _ _ _ HA Ha) as Hs.
  pose proof (st_sel_gen _ _ _ _ Hp HA1 (typ_flat_in_phase _ _ _ _ Hp Hs)) as E1.
  pose proof (sharp_beta _ _ _ _ HA1 (typ_flat_in_phase _ _ _ _ Hp Ha0)) as E2.
  apply (eq_conv _ _ _ A); [| exact (tyeq_sym _ _ _ _ (st_sharp_ty _ _ _ Hp HA))].
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E1) E2).
Qed.

(** [Λi.u ≡ u[a/i]]: ST at [g ≔ Λi.u], and [∀]-β. *)
Lemma Lam_st G A b B a kA k : haspred G -> isty G A kA -> isty (evar A kA :: G) B k -> typ (evar A kA :: G) b B k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> tmeq G (tLam kA k A b) (inst1 b a) (tfall kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hb Hbc Hc Ha.
  pose proof (ty_Lam _ _ _ _ _ _ HA Hb Hbc Hc) as HL.
  pose proof (st_inst_gen _ _ _ _ _ _ _ Hp HL Ha HB Hc) as E1.
  pose proof (fall_beta _ _ _ _ _ _ _ HA Hb Hbc Hc Ha) as E2.
  apply (eq_conv _ _ _ (inst1 B a)); [| exact (tyeq_sym _ _ _ _ (st_fall_ty _ _ _ _ _ _ Hp HA HB Hc Ha))].
  apply (tmeq_kleq _ _ _ _ k); [apply kleq_kpi |].
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ E1) E2).
Qed.

(** ** Cumulativity of codes into the sort of a binder *)

Lemma ty_cumulT_n G X i n : typ G X (tsort (kT i)) (usort (kT i)) -> typ G X (tsort (kT (n + i))) (usort (kT (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply ty_cumulT, IH, H]. Qed.

Lemma eq_cumulT_n G X Y i n : tmeq G X Y (tsort (kT i)) (usort (kT i)) -> tmeq G X Y (tsort (kT (n + i))) (usort (kT (n + i))).
Proof. induction n as [|n IH]; [auto | intros H; apply eq_cumulT, IH, H]. Qed.

Lemma typ_cumul_kpi G X kA k : typ G X (tsort k) (usort k) -> typ G X (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros H. destruct k as [i|]; cbn [kpi]; [| exact H].
  replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply ty_cumulT_n, H.
Qed.

Lemma tmeq_cumul_kpi G X Y kA k : tmeq G X Y (tsort k) (usort k) -> tmeq G X Y (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros H. destruct k as [i|]; cbn [kpi]; [| exact H].
  replace (Init.Nat.max (lvl kA) i) with ((Init.Nat.max (lvl kA) i - i) + i) by lia. apply eq_cumulT_n, H.
Qed.

(** [let u♭ ≔ M in N ≡ N[M/u]]: ST at [a ≔ M], and [♭]-β. *)
Lemma flet_st G A C M N k kC : haspred G -> isty (elock Mflat :: G) A k ->
  isty (evar (tflat k A) k :: G) C kC -> typ G M (tflat k A) k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
  tmeq G (tflet kC k A C M N) (inst1 N M) (inst1 C M) kC.
Proof.
  intros Hp HA HC HM HN. pose proof (isty_flat_out _ _ _ HA) as HA0.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HF].
  pose proof (ty_conv _ _ _ _ _ HM (st_flat_ty _ _ _ Hp HA0)) as TM.
  pose proof (typ_flat_in_phase _ _ _ _ Hp TM) as TMf.
  pose proof (st_fint_gen _ _ _ _ Hp HA TMf) as E1.
  pose proof (ty_fint _ _ _ _ HA TMf) as TfM.
  assert (E2 : tmeq G (tflet kC k A C M N) (tflet kC k A C (tfint M) N) (inst1 C M) kC).
  { apply cong_flet; [exact HA | apply tyeq_refl', HA | apply tyeq_refl', HC | apply eq_sym, E1 | apply eq_refl', HN]. }
  pose proof (flat_beta _ _ _ _ _ _ _ HA HC TMf HN) as E3.
  refine (eq_trans _ _ _ _ _ _ E2 (eq_conv _ _ _ _ _ _ E3 _)).
  exact (inst_cong _ _ _ _ _ _ _ HF HC TfM HM E1).
Qed.

(** [unpack s ≡ c[a/i, s/x]] for any [a : A]: ST at [t ≔ s], and [∃]-β. *)
Lemma unpack_st_at G A B C c s a kA k kC : haspred G ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ G a A kA -> typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C c s) (inst2 c a s) (inst1 C s) kC.
Proof.
  intros Hp HA HB Hc HC Hcc Hci Te Hs.
  destruct (wf_inv_var _ _ _ (isty_wf _ _ _ HC)) as [_ HX].
  pose proof (isty_subst _ _ _ _ _ _ HB Te) as HBe.
  pose proof (typ_lower _ _ _ k (kpi kA k) (kleq_kpi kA k) HBe
                (ty_conv _ _ _ _ _ Hs (st_exists_ty _ _ _ _ _ _ Hp HA HB Hc Te))) as Ts.
  pose proof (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Te Ts) as E1.
  pose proof (ty_pack _ _ _ _ _ _ _ HA HB Hc Te Ts) as Tp.
  assert (E2 : tmeq G (tunpack kA k kC A B C c s) (tunpack kA k kC A B C c (tpack kA k a s)) (inst1 C s) kC).
  { apply cong_unpack; try assumption; [apply tyeq_refl', HA | apply tyeq_refl', HB | apply tyeq_refl', HC |
      apply eq_refl', Hcc | apply eq_sym, E1]. }
  pose proof (exists_beta _ _ _ _ _ _ _ _ _ _ HA HB Hc HC Hcc Hci Te Ts) as E3.
  refine (eq_trans _ _ _ _ _ _ E2 (eq_conv _ _ _ _ _ _ E3 _)).
  exact (inst_cong _ _ _ _ _ _ _ HX HC Tp Hs E1).
Qed.

(** The same at the error point. *)
Lemma unpack_st G A B C c s kA k kC : haspred G ->
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
  typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G (tunpack kA k kC A B C c s) (inst2 c (errt kA A) s) (inst1 C s) kC.
Proof.
  intros Hp HA HB Hc HC Hcc Hci Hs.
  exact (unpack_st_at _ _ _ _ _ _ _ _ _ _ Hp HA HB Hc HC Hcc Hci (errt_typ_c _ _ _ Hp HA) Hs).
Qed.

(** ** [∃]-η in any context (note §1.4, item 1)

    [s ≡ unpack s as [i]x in [i]x : ∃(i:A).B]. Under [¶] both sides are
    [s]: the [unpack] is its body at the error point, a pack of [s],
    which is [s] by ST. Eq-Contracted then moves the equation to any
    context. *)

Lemma st_wk2 A : wk (wk A) = ren (fun n => S (S n)) A.
Proof. unfold wk. rewrite ren_ren. reflexivity. Qed.

Lemma st_wk3 A : wk (wk (wk A)) = ren (fun n => S (S (S n))) A.
Proof. unfold wk. rewrite !ren_ren. reflexivity. Qed.

Lemma st_inst_r2 B : wk B = inst1 (ren (upr (fun n => S (S n))) B) (tvar 1).
Proof. unfold inst1, wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma st_inst_r3 B : wk (wk B) = inst1 (ren (upr (fun n => S (S (S n)))) B) (tvar 2).
Proof.
  unfold inst1, wk. rewrite ren_ren, subst_ren, ren_as_subst. apply subst_ext. intros [|n]; reflexivity.
Qed.

Lemma st_packI_wk kA k X : subst (packI kA k) (wk X) = ren (fun n => S (S n)) X.
Proof. unfold wk. rewrite subst_ren, ren_as_subst. apply subst_ext. intros n; reflexivity. Qed.

Lemma st_uprS_r2 X : ren (upr S) (ren (fun n => S (S n)) X) = ren (fun n => S (S (S n))) X.
Proof. rewrite ren_ren. apply ren_ext. intros n; reflexivity. Qed.

(** Renaming the context of a constancy premise. *)
Lemma wren_cst E r D A kA : wren E r D -> isty D A kA ->
  wren (erestr :: elock Msharp :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: E) (upr (upr r))
    (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D).
Proof.
  intros w HA.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA1.
  pose proof (wren_up_isty _ _ _ _ _ HA1 w) as w1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA2.
  pose proof (ren_isty _ _ _ _ _ HA2 w1) as HA2'.
  pose proof (wren_up_isty _ _ _ _ _ HA2' w1) as w2.
  pose proof (wren_restr _ _ _ (wren_lock Msharp _ _ _ w2)) as w4.
  rewrite !ren_wk in w4. exact w4.
Qed.

Lemma cst_ren_st E r D A B kA k : wren E r D -> isty D A kA ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk (ren r A)) kA :: evar (ren r A) kA :: E)
    (wk (ren (upr r) B)) (ren (upr S) (ren (upr r) B)) k.
Proof.
  intros w HA Hc. pose proof (ren_tyeq _ _ _ _ _ _ Hc (wren_cst _ _ _ _ _ w HA)) as H.
  rewrite ren_wk, ren_uprS_wk_ren in H. exact H.
Qed.

(** The body [[i]x] of the η-expansion is a pack. *)
Lemma eta_body_typ D A B kA k : isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  typ (evar B k :: evar A kA :: D) (tpack kA k (tvar 1) (tvar 0)) (subst (packI kA k) (wk (texists kA k A B))) (kpi kA k).
Proof.
  intros HA HB Hc. pose proof (isty_wf _ _ _ HB) as Hw1.
  assert (Hw2 : wf (evar B k :: evar A kA :: D)) by (constructor; assumption).
  pose proof (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)) as w. cbn beta in w.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA2.
  pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HA2 w)) as HB2.
  pose proof (cst_ren_st _ _ _ _ _ _ _ w HA Hc) as Hc2.
  assert (T1 : typ (evar B k :: evar A kA :: D) (tvar 1) (ren (fun n => S (S n)) A) kA).
  { rewrite <- st_wk2. apply ty_var; [exact Hw2 | apply look_there, look_here]. }
  assert (T0 : typ (evar B k :: evar A kA :: D) (tvar 0) (inst1 (ren (upr (fun n => S (S n))) B) (tvar 1)) k).
  { rewrite <- st_inst_r2. apply ty_var; [exact Hw2 | apply look_here]. }
  rewrite st_packI_wk. cbn [ren].
  exact (ty_pack _ _ _ _ _ _ _ HA2 HB2 Hc2 T1 T0).
Qed.

(** Its body premise: the packs at two witnesses agree under [🔒♯, ¶]. *)
Lemma eta_body_cst D A B kA k : isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D)
    (ren (upr S) (tpack kA k (tvar 1) (tvar 0))) (ren (upr (upr S)) (tpack kA k (tvar 1) (tvar 0)))
    (ren (upr S) (subst (packI kA k) (wk (texists kA k A B)))) (kpi kA k).
Proof.
  intros HA HB Hc. pose proof (isty_wf _ _ _ HB) as Hw1.
  pose proof (isty_wk _ _ _ _ _ HA HA) as HA1.
  assert (Hw2 : wf (evar (wk A) kA :: evar A kA :: D)) by (constructor; assumption).
  assert (Hw3 : wf (evar (wk B) k :: evar (wk A) kA :: evar A kA :: D))
    by (constructor; [exact Hw2 | exact (isty_wk _ _ _ _ _ HB HA1)]).
  pose proof (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw3) (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ Hw1)))
    as w3'. cbn beta in w3'.
  pose proof (wren_comp _ _ _ _ _ (wren_wkr _ (wf_lock _ _ Hw3)) (wren_sharp_in _ Hw3)) as W0. cbn beta in W0.
  pose proof (wren_comp _ _ _ _ _ W0 w3') as w. cbn beta in w.
  pose proof (wren_wf _ _ _ w) as Hw.
  pose proof (ren_isty _ _ _ _ _ HA w) as HA3.
  pose proof (ren_isty _ _ _ _ _ HB (wren_up_isty _ _ _ _ _ HA3 w)) as HB3.
  pose proof (cst_ren_st _ _ _ _ _ _ _ w HA Hc) as Hc3.
  assert (T2 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 2)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_there, look_here]. }
  assert (T1 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 1)
                 (ren (fun n => S (S (S n))) A) kA).
  { rewrite <- st_wk3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_there, look_here]. }
  assert (T0 : typ (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: D) (tvar 0)
                 (inst1 (ren (upr (fun n => S (S (S n)))) B) (tvar 2)) k).
  { rewrite <- st_inst_r3. apply ty_var; [exact Hw | apply look_restr, look_sharp, look_here]. }
  rewrite st_packI_wk, st_uprS_r2. cbn [ren upr].
  exact (exists_irr_adm _ _ _ _ _ _ _ _ (hp_here _) HA3 HB3 Hc3 T2 T1 T0).
Qed.

Lemma eta_unpack_typ D A B s kA k : isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  isty D (texists kA k A B) (kpi kA k) -> typ D s (texists kA k A B) (kpi kA k) ->
  typ D (tunpack kA k (kpi kA k) A B (wk (texists kA k A B)) (tpack kA k (tvar 1) (tvar 0)) s)
    (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc HX Hs.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HA HB Hc (isty_wk _ _ _ _ _ HX HX) (eta_body_typ _ _ _ _ _ HA HB Hc)
                (eta_body_cst _ _ _ _ _ HA HB Hc) Hs) as T.
  rewrite inst1_wk in T. exact T.
Qed.

(** Under [¶]. *)
Lemma exists_eta_c D A B s kA k : haspred D -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  isty D (texists kA k A B) (kpi kA k) -> typ D s (texists kA k A B) (kpi kA k) ->
  tmeq D (tunpack kA k (kpi kA k) A B (wk (texists kA k A B)) (tpack kA k (tvar 1) (tvar 0)) s) s
    (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Hc HX Hs.
  pose proof (unpack_st _ _ _ _ _ _ _ _ _ Hp HA HB Hc (isty_wk _ _ _ _ _ HX HX) (eta_body_typ _ _ _ _ _ HA HB Hc)
                (eta_body_cst _ _ _ _ _ HA HB Hc) Hs) as E1.
  rewrite inst1_wk in E1. unfold inst2 in E1. cbn [subst scons] in E1.
  pose proof (errt_typ_c _ _ _ Hp HA) as Te.
  pose proof (typ_lower _ _ _ k (kpi kA k) (kleq_kpi kA k) (isty_subst _ _ _ _ _ _ HB Te)
                (ty_conv _ _ _ _ _ Hs (st_exists_ty _ _ _ _ _ _ Hp HA HB Hc Te))) as Ts.
  exact (eq_trans _ _ _ _ _ _ E1 (st_pack_gen _ _ _ _ _ _ _ Hp HA HB Hc Te Ts)).
Qed.

(** In any context. *)
Lemma exists_eta G A B s kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  isty G (texists kA k A B) (kpi kA k) -> typ G s (texists kA k A B) (kpi kA k) ->
  tmeq G s (tunpack kA k (kpi kA k) A B (wk (texists kA k A B)) (tpack kA k (tvar 1) (tvar 0)) s)
    (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc HX Hs. pose proof (isty_wf _ _ _ HA) as Hw.
  destruct (irr_ctx _ _ _ Hw HA) as (W0 & HA0 & W1).
  pose proof (ren_isty _ _ _ _ _ HB W1) as HB0. rewrite ren_upr_id0 in HB0.
  pose proof (irr_cst _ _ _ _ _ HA0 W1 Hc) as Hc0.
  pose proof (ren_isty _ _ _ _ _ HX W0) as HX0. pose proof (ren_typ _ _ _ _ _ _ Hs W0) as Hs0.
  rewrite ren_id in HX0. rewrite !ren_id in Hs0.
  pose proof (exists_eta_c _ _ _ _ _ _ (hp_here _) HA0 HB0 Hc0 HX0 Hs0) as E.
  apply eq_sym. apply eq_contracted_adm;
    [exact (eta_unpack_typ _ _ _ _ _ _ HA HB Hc HX Hs) | exact Hs | exact (tmeq_phase_unsharp _ _ _ _ _ E)].
Qed.

(** ** The closed modality under [¶]

    Where [¶] holds, [●A] is a proposition, so its elements are all equal
    (Prop-Irr): the scrutinee of [letbox] is [box a] for any [a : A], and
    [letbox] is its body at [a] (by β). At the error point [ε] this is the
    reduction [r_letbox_st]. *)

Lemma letbox_st_at G A B a b k kC x : haspred G -> isty G A k ->
  typ G a (tclosed k A) kP ->
  isty (evar (tclosed k A) kP :: G) B kC ->
  typ (evar A k :: G) b (boxinst B) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  typ G x A k ->
  tmeq G (tletbox k kC A B a b) (inst1 b x) (inst1 B a) kC.
Proof.
  intros Hp HA Ta HB Tb Hc Tx.
  assert (HC : isty G (tclosed k A) kP) by exact (proj2 (wf_inv_var _ _ _ (isty_wf _ _ _ HB))).
  pose proof (ty_cbox _ _ _ _ Tx) as Tbx.
  assert (Eq : tmeq G a (tcbox x) (tclosed k A) kP).
  { apply prop_irr; assumption. }
  pose proof (cong_letbox _ _ _ _ _ _ _ _ _ _ _ (tyeq_refl' _ _ _ HA) (tyeq_refl' _ _ _ HB) Eq (eq_refl' _ _ _ _ Tb) Hc Hc) as E1.
  pose proof (closed_beta _ _ _ _ _ _ _ Tx HB Tb Hc) as E2.
  eapply eq_trans; [exact E1 |]. eapply eq_conv; [exact E2 |].
  exact (inst_cong _ _ _ _ _ _ _ HC HB Tbx Ta (eq_sym _ _ _ _ _ Eq)).
Qed.

Lemma letbox_st G A B a b k kC : haspred G -> isty G A k ->
  typ G a (tclosed k A) kP ->
  isty (evar (tclosed k A) kP :: G) B kC ->
  typ (evar A k :: G) b (boxinst B) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  tmeq G (tletbox k kC A B a b) (inst1 b (errt k A)) (inst1 B a) kC.
Proof.
  intros Hp HA Ta HB Tb Hc.
  exact (letbox_st_at _ _ _ _ _ _ _ _ Hp HA Ta HB Tb Hc (errt_typ_c _ _ _ Hp HA)).
Qed.

