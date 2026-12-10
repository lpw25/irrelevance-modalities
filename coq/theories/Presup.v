(** * Presupposition.

    Every judgement presupposes the well-formedness of its parts:
    - [Γ ⊢ t : A] gives [Γ ⊢ A type];
    - [Γ ⊢ A ≅ B] gives [Γ ⊢ A type] and [Γ ⊢ B type];
    - [Γ ⊢ a ≡ b : A] gives [Γ ⊢ a : A] and [Γ ⊢ b : A].
    (That the context is well formed is [ctx_wf], NDecl.v.)

    The proof is by induction on derivations. Most cases are a rule of
    formation or of typing applied to the induction hypotheses. The
    others are the right-hand sides of the congruence and [β] rules, typed
    by a separate lemma each, below:
    - the right-hand side of a congruence is typed at the type of its
      primed arguments, which is equal to the conclusion's by functionality;
      a binder's premise is moved along the equality of its domain by
      context conversion;
    - the type of [J] and the right-hand sides of [β] are instances of a
      family at several variables, given by the substitution theorem
      (NSubstTyp.v), and the congruence of [J] needs functionality of its
      motive in all three variables at once ([inst3_cong]);
    - [J] computes on any [refl x] whose type is [Id(A, a, b)] with
      [a ≡ b]. Its right-hand side is typed at [B[a, a, refl a]], equal to
      [B[a, b, refl x]] because [refl a ≡ refl x]. That needs [x ≡ a],
      which comes from the normalisation model at [Γ, ¶] ([refl_inv]):
      the type of [refl x] is not inverted syntactically. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp ShapeTransparency
  NLRe NLReProps NValid NEInv NFund1 NFund2 NFund6 NFund10 NFundId NFundMain NFundH.

(** ** The inversion of [refl] at [¶], from layer S *)

Lemma refl_inv G A a b x k : haspred G -> isty G A k -> typ G a A k -> typ G b A k ->
  typ G (trefl k x) (tid k A a b) (kT (lvl k)) -> tmeq G a x A k.
Proof.
  intros Hp HA Ha Hb Hx.
  destruct (e_ty _ _ _ Hp HA) as [PA X].
  pose proof (e_tm _ _ _ _ _ _ X (le_n _) Ha) as ha.
  pose proof (e_tm _ _ _ _ _ _ X (le_n _) Hb) as hb.
  destruct (idj_id_LR _ _ _ _ _ _ X ha hb) as [Q (Y & Yid & _)].
  pose proof (e_tm _ _ _ _ _ _ Yid (le_n _) Hx) as hx. cbn [pTm idPack] in hx.
  destruct hx as [_ hx]. destruct (hx I) as [w [[Rw _] [[x0 (-> & _ & Hax & _)] | Nw]]].
  - apply idj_reds_refl in Rw. injection Rw as ->. exact (LRl_escTmEq _ _ _ _ _ _ _ Y Hax).
  - rewrite (idj_reds_refl _ _ _ _ Rw) in Nw. destruct Nw as [_ Hc]. exfalso. apply Hc. exact I.
Qed.

(** ** Auxiliary facts *)

Lemma isty_univ G k : wf G -> isty G (tsort k) (usort k).
Proof. intros Hw. apply decode, ty_sort_sort, Hw. Qed.

Lemma isty_closed G A k : isty G A k -> isty G (tclosed k A) kP.
Proof. intros HA. apply decode, ty_closedform, isty_code, HA. Qed.

Lemma isty_cumul_kpi G A kA k : isty G A k -> isty G A (kpi kA k).
Proof. intros H. apply decode, typ_cumul_kpi, isty_code, H. Qed.

Lemma isty_flat_sharp_in G A k : isty G A k -> isty (elock Mflat :: elock Msharp :: G) A k.
Proof.
  intros H. pose proof (isty_wf _ _ _ H) as Hw.
  exact (isty_wren_id _ _ _ _ H (wren_comp _ _ _ _ _ (wren_flat_sharp _ Hw) (wren_sharp_in _ Hw))).
Qed.

Lemma isty_var_inv G A k : wf (evar A k :: G) -> isty G A k.
Proof. intros H. exact (proj2 (wf_inv_var _ _ _ H)). Qed.

(** *** Instantiations *)

Lemma inst1_boxinst B a : inst1 (boxinst B) a = inst1 B (tcbox a).
Proof. unfold inst1, boxinst. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma inst1_sinl k C a : inst1 (subst (sinlI k) C) a = inst1 C (tinl k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma inst1_sinr k C a : inst1 (subst (sinrI k) C) a = inst1 C (tinr k a).
Proof. unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma inst1_reflinst k B a : inst1 (reflinst k B) a = inst3 B a a (trefl k a).
Proof. unfold inst1, reflinst, inst3. rewrite subst_subst. apply subst_ext. intros [|[|[|n]]]; reflexivity. Qed.

(** *** The substitution of the premise of [unpack] *)

Lemma wsub_packI G A B kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  wsub (evar B k :: evar A kA :: G) (packI kA k) (evar (texists kA k A B) (kpi kA k) :: G).
Proof.
  intros HA HB Hc. pose proof (wf_var _ _ _ (isty_wf _ _ _ HB) HB) as Hw2.
  pose proof (wren_comp _ _ _ _ _ (wren_wk1 _ _ _ Hw2) (wren_wk1 _ _ _ (isty_wf _ _ _ HB))) as w.
  apply wsub_scons; [exact (wsub_ren _ _ _ w)|].
  pose proof (eta_body_typ _ _ _ _ _ HA HB Hc) as T. unfold packI in T. rewrite subst_scons_wk in T. exact T.
Qed.

(** A type equality in [Γ, i : A] holds, weakened, in the constancy context. *)
Lemma tyeq_cst_wk G A kA X Y k : isty G A kA -> tyeq (evar A kA :: G) X Y k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk X) (wk Y) k.
Proof.
  intros HA H. pose proof (tyeq_wk _ _ _ _ _ _ H (isty_wk _ _ _ _ _ HA HA)) as H1.
  exact (tyeq_wren_id _ _ _ _ _ H1 (locked_wren _ (tyeq_wf _ _ _ _ H1))).
Qed.

(** ** Functionality of a [J] motive in its three variables

    A type [B] in [Γ, x : A, y : A, p : Id(A, x, y)] is the code
    [(λx y p. B) x y p]: the congruence of application and [β] give
    [B[a, b, e] ≅ B[a', b', e']]. *)

Lemma beta_cong G X X' kX T T' kT L L' x x' :
  isty (evar X kX :: G) T kT -> typ (evar X kX :: G) L T kT -> typ (evar X' kX :: G) L' T' kT ->
  tmeq G (tlam kT X L) (tlam kT X' L') (tpi kX kT X T) (kpi kX kT) ->
  typ G x X kX -> typ G x' X' kX -> tmeq G x x' X kX -> tyeq G (inst1 T' x') (inst1 T x) kT ->
  tmeq G (inst1 L x) (inst1 L' x') (inst1 T x) kT.
Proof.
  intros HT HL HL' E Hx Hx' Exx ET.
  pose proof (cong_app _ _ _ _ _ _ _ _ _ E Exx HT) as C.
  pose proof (pi_beta _ _ _ _ _ _ _ HL Hx) as B1.
  pose proof (pi_beta _ _ _ _ _ _ _ HL' Hx') as B2.
  exact (eq_trans _ _ _ _ _ _ (eq_sym _ _ _ _ _ B1) (eq_trans _ _ _ _ _ _ C (eq_conv _ _ _ _ _ _ B2 ET))).
Qed.

Lemma subst_Id3 kA A a b : subst (scons b (scons a tvar)) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) = tid kA A a b.
Proof. cbn [subst scons]. rewrite !subst_scons_wk, subst_id. reflexivity. Qed.

Lemma wsub_Jctx_1 G A kA a : isty G A kA -> typ G a A kA ->
  wsub (evar A kA :: G) (ups (scons a tvar)) (evar (wk A) kA :: evar A kA :: G).
Proof.
  intros HA Ha. apply (wsub_ext _ _ _ _ _ _ (wsub_inst1 _ _ _ _ Ha) HA).
  rewrite subst_wk_id. exact (tyeq_refl _ _ _ HA).
Qed.

Lemma wsub_Jctx_2 G A kA a b : isty G A kA -> typ G a A kA -> typ G b A kA ->
  wsub (evar (tid kA A a b) (kT (lvl kA)) :: G) (ups (scons b (scons a tvar))) (Jctx G A kA).
Proof.
  intros HA Ha Hb. unfold Jctx.
  assert (HI : isty G (tid kA A a b) (kT (lvl kA))) by (apply decode, ty_idform; [apply isty_code, HA | exact Ha | exact Hb]).
  assert (W : wsub G (scons b (scons a tvar)) (evar (wk A) kA :: evar A kA :: G))
    by (apply wsub_scons; [exact (wsub_inst1 _ _ _ _ Ha) | rewrite subst_wk_id; exact Hb]).
  apply (wsub_ext _ _ _ _ _ _ W HI). rewrite subst_Id3. exact (tyeq_refl _ _ _ HI).
Qed.

Lemma inst1_lam_wk k A L a : inst1 (tlam k (wk A) L) a = tlam k A (subst (ups (scons a tvar)) L).
Proof. unfold inst1. cbn [subst]. rewrite subst_wk_id. reflexivity. Qed.

Lemma inst1_pi_wk k1 k2 A P a : inst1 (tpi k1 k2 (wk A) P) a = tpi k1 k2 A (subst (ups (scons a tvar)) P).
Proof. unfold inst1. cbn [subst]. rewrite subst_wk_id. reflexivity. Qed.

Lemma inst3_cong G A kA B kB a a' b b' e e' : isty (Jctx G A kA) B kB ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA ->
  typ G b A kA -> typ G b' A kA -> tmeq G b b' A kA ->
  typ G e (tid kA A a b) (kT (lvl kA)) -> typ G e' (tid kA A a b) (kT (lvl kA)) ->
  tmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  tyeq G (inst3 B a b e) (inst3 B a' b' e') kB.
Proof.
  intros HB Ha Ha' Eaa Hb Hb' Ebb He He' Eee.
  pose proof (isty_code _ _ _ HB) as TB. pose proof (isty_wf _ _ _ HB) as Hw3. unfold Jctx in Hw3.
  destruct (wf_inv_var _ _ _ Hw3) as [Hw2 HI3]. destruct (wf_inv_var _ _ _ Hw2) as [Hw1 HA1].
  destruct (wf_inv_var _ _ _ Hw1) as [Hw HA].
  (* [λp. B], [λy p. B], [λx y p. B] *)
  pose proof (ty_lam _ _ _ _ _ _ HI3 TB) as TL3.
  assert (HP3 : isty (evar (wk A) kA :: evar A kA :: G)
                  (tpi (kT (lvl kA)) (usort kB) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (tsort kB))
                  (kpi (kT (lvl kA)) (usort kB)))
    by (apply decode, ty_piform; [apply isty_code, HI3 | apply ty_sort_sort, Hw3]).
  pose proof (ty_lam _ _ _ _ _ _ HA1 TL3) as TL2.
  assert (HP2 : isty (evar A kA :: G) (tpi kA (kpi (kT (lvl kA)) (usort kB)) (wk A)
                  (tpi (kT (lvl kA)) (usort kB) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (tsort kB)))
                  (kpi kA (kpi (kT (lvl kA)) (usort kB))))
    by (apply decode, ty_piform; [apply isty_code, HA1 | apply isty_code, HP3]).
  pose proof (ty_lam _ _ _ _ _ _ HA TL2) as TL1.
  (* at [x] *)
  pose proof (beta_cong _ _ _ _ _ _ _ _ _ _ _ HP2 TL2 TL2 (eq_refl' _ _ _ _ TL1) Ha Ha' Eaa
                (tyeq_sym _ _ _ _ (inst_cong _ _ _ _ _ _ _ HA HP2 Ha Ha' Eaa))) as E1.
  rewrite !inst1_lam_wk, inst1_pi_wk in E1.
  (* at [y] *)
  pose proof (wsub_Jctx_1 _ _ _ _ HA Ha) as Wa. pose proof (wsub_Jctx_1 _ _ _ _ HA Ha') as Wa'.
  pose proof (sub_typ _ _ _ _ _ _ TL3 Wa) as TL3a. pose proof (sub_typ _ _ _ _ _ _ TL3 Wa') as TL3a'.
  pose proof (sub_isty _ _ _ _ _ HP3 Wa) as HP3a.
  assert (HIab : isty G (tid kA A a b) (kT (lvl kA)))
    by (apply decode, ty_idform; [apply isty_code, HA | exact Ha | exact Hb]).
  assert (HIab' : isty G (tid kA A a' b') (kT (lvl kA)))
    by (apply decode, ty_idform; [apply isty_code, HA | exact Ha' | exact Hb']).
  assert (EI : tyeq G (tid kA A a' b') (tid kA A a b) (kT (lvl kA)))
    by (apply tyeq_id; [apply tyeq_refl, HA | apply eq_sym, Eaa | apply eq_sym; exact (eq_conv _ _ _ _ _ _ Ebb (tyeq_refl _ _ _ HA)) | exact HIab' | exact HIab]).
  assert (EP : tyeq G (inst1 (subst (ups (scons a' tvar)) (tpi (kT (lvl kA)) (usort kB) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (tsort kB))) b')
                 (inst1 (subst (ups (scons a tvar)) (tpi (kT (lvl kA)) (usort kB) (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (tsort kB))) b)
                 (kpi (kT (lvl kA)) (usort kB))).
  { rewrite !inst1_ups. cbn [subst scons]. rewrite !subst_scons_wk, !subst_id.
    apply tyeq_pi; [exact EI | apply tyeq_refl, isty_univ; constructor; [exact Hw | exact HIab'] | |];
      apply decode, ty_piform; first [apply isty_code; assumption | apply ty_sort_sort; constructor; assumption]. }
  pose proof (beta_cong _ _ _ _ _ _ _ _ _ _ _ HP3a TL3a TL3a' E1 Hb Hb' Ebb EP) as E2.
  rewrite !inst1_ups in E2. cbn [subst scons] in E2. rewrite !subst_scons_wk, !subst_id in E2.
  (* at [p] *)
  pose proof (wsub_Jctx_2 _ _ _ _ _ HA Ha Hb) as Wab. pose proof (wsub_Jctx_2 _ _ _ _ _ HA Ha' Hb') as Wab'.
  pose proof (sub_typ _ _ _ _ _ _ TB Wab) as TBab. pose proof (sub_typ _ _ _ _ _ _ TB Wab') as TBab'.
  cbn [subst] in TBab, TBab'.
  pose proof (beta_cong _ _ _ _ _ _ _ _ _ _ _ (isty_univ _ _ (wf_var _ _ _ Hw HIab)) TBab TBab' E2 He
                (ty_conv _ _ _ _ _ He' (tyeq_sym _ _ _ _ EI)) Eee (tyeq_refl _ _ _ (isty_univ _ _ Hw))) as E3.
  rewrite !inst1_ups in E3. exact (tyeq_decode _ _ _ _ E3).
Qed.

(** ** Typing of the right-hand sides

    One lemma for each rule whose right-hand side (or left-hand side) is
    not typed by a typing rule applied to the premises and their
    presuppositions. The hypotheses are premises of the rule and
    presuppositions of premises. *)

(** The constancy premise gives equal instances, in a context proving [¶]. *)
Lemma cst_inst_pc G F B kA k a b : haspred G ->
  tyeq (erestr :: elock Msharp :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a F kA -> typ G b F kA -> tyeq G (inst1 B a) (inst1 B b) k.
Proof. intros Hp Hc Ha Hb. exact (cst_inst _ _ _ _ _ _ _ Hp (tyeq_phase_unsharp _ _ _ _ Hc) Ha Hb). Qed.

(** *** [β] *)

Lemma rhs_J_beta G A B d a kA kB : typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA ->
  typ G (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Proof. intros Hd Ha. rewrite <- inst1_reflinst. exact (ty_subst _ _ _ _ _ _ _ Hd Ha). Qed.



(** [J] on [refl x : Id(A, a, b)] with [a ≡ b]: [refl a ≡ refl x] by the
    inversion of [refl x] at [Γ, ¶] and [Eq-Contracted]. *)
Lemma rhs_J_beta_refl G A B d a b x kA kB : isty G A kA -> isty (Jctx G A kA) B kB ->
  typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA -> typ G b A kA ->
  typ G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeq G a b A kA ->
  typ G (inst1 d a) (inst3 B a b (trefl kA x)) kB.
Proof.
  intros HA HB Hd Ha Hb Hx Eab.
  assert (HIaa : isty G (tid kA A a a) (kT (lvl kA))) by (apply decode, ty_idform; [apply isty_code, HA | exact Ha | exact Ha]).
  assert (HIab : isty G (tid kA A a b) (kT (lvl kA))) by (apply decode, ty_idform; [apply isty_code, HA | exact Ha | exact Hb]).
  assert (EI : tyeq G (tid kA A a b) (tid kA A a a) (kT (lvl kA)))
    by (apply tyeq_id; [apply tyeq_refl, HA | apply eq_refl', Ha | apply eq_sym, Eab | exact HIab | exact HIaa]).
  pose proof (ty_refl _ _ _ _ HA Ha) as Hra. pose proof (ty_conv _ _ _ _ _ Hx EI) as Hrx.
  assert (Erx : tmeq G (trefl kA a) (trefl kA x) (tid kA A a a) (kT (lvl kA))).
  { apply eq_contracted_adm; [exact Hra | exact Hrx |].
    pose proof (isty_wkr _ _ _ HA) as HA0.
    pose proof (refl_inv _ _ _ _ _ _ (hp_here _) HA0 (ty_wkr _ _ _ _ Ha) (ty_wkr _ _ _ _ Hb) (ty_wkr _ _ _ _ Hx)) as Eax.
    exact (cong_refl _ _ _ _ _ HA0 Eax). }
  apply (ty_conv _ _ _ _ _ (rhs_J_beta _ _ _ _ _ _ _ Hd Ha)).
  exact (inst3_cong _ _ _ _ _ _ _ _ _ _ _ HB Ha Ha (eq_refl' _ _ _ _ Ha) Ha Hb Eab Hra Hrx Erx).
Qed.

(** *** Functionality of an [H] motive

    In its crisp variable there is no [λ] to abstract over: the equality
    comes from the normalisation model at [Γ, ¶], where the motive's code
    is related to itself at related arguments, and [Eq-Contracted]. *)

Lemma instH_cong G A k a C kC b b' e e' :
  isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> isty (Hctx G A k a) C kC ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) b' A k -> tmeq (elock Mflat :: G) b b' A k ->
  typ G e (Hid k A a b) (kT (lvl k)) -> typ G e' (Hid k A a b') (kT (lvl k)) ->
  tmeq G e e' (Hid k A a b) (kT (lvl k)) ->
  tyeq G (inst2 C b e) (inst2 C b' e') kC.
Proof.
  intros HA Ha HC Hb Hb' Ebb He He' Eee.
  apply tyeq_decode, eq_contracted_adm;
    [apply isty_code; exact (isty_instH _ _ _ _ _ _ _ _ HC Hb He)
    | apply isty_code; exact (isty_instH _ _ _ _ _ _ _ _ HC Hb' He') |].
  pose proof (typ_wf _ _ _ _ He) as Hw0.
  assert (Hw : wf (erestr :: G)) by (apply wf_restr; exact Hw0).
  pose proof (hp_here G) as Hp.
  pose proof (VSubEq_id _ Hw Hp) as V0. cbn [VSubEq] in V0. destruct V0 as [V0 _].
  pose proof (proj1 (proj2 fundamental) _ _ _ HA) as VA1.
  pose proof (VTyEq_VTy _ _ _ _ (VTyEq_unlock _ _ _ _ _ (f_tyeq_refl _ _ _ VA1))) as VA.
  pose proof (VTmEq_unlock _ _ _ _ _ _ (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Ha)) as Va.
  pose proof (VTmEq_unlock _ _ _ _ _ _ (proj1 (proj2 (proj2 fundamental)) _ _ _ _ Hb)) as Vb.
  pose proof (VTmEq_unlock _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ Ebb)) as Vbb.
  pose proof (f_eq_conv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ Eee)
                (VHid _ _ _ _ _ VA Va Vb)) as Vee.
  pose proof (idh_sub2 G A k a _ tvar tvar _ _ _ _ VA Va Hw Hp V0
                (fun P X => VTm_in _ _ _ _ _ _ _ _ _ _ Vbb Hw Hp V0 (le_n _) X)
                (fun Q Y => VTm_in _ _ _ _ _ _ _ _ _ _ Vee Hw Hp V0 (le_n _) Y)) as Vsig.
  destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ (isty_code _ _ _ HC) _ _ _ Hw Hp Vsig) as [P (X & _ & HP)].
  pose proof (LRl_escTmEq _ _ _ _ _ _ _ X HP) as E. cbn [subst] in E. rewrite !subst_id in E. exact E.
Qed.

(** *** Conversion of the context of an [H] motive *)

Lemma HidE_conv G X X' x x' k :
  isty (elock Mflat :: G) X k -> isty (elock Mflat :: G) X' k -> tyeq (elock Mflat :: G) X' X k ->
  typ (elock Mflat :: G) x X k -> typ (elock Mflat :: G) x' X k -> tmeq (elock Mflat :: G) x' x X k ->
  isty (ecrisp X' k :: G) (HidE k X' x') (kT (lvl k)) /\
  tyeq (ecrisp X' k :: G) (HidE k X' x') (HidE k X x) (kT (lvl k)).
Proof.
  intros HX HX' E Tx Tx' Ex.
  assert (Hw1 : wf (ecrisp X' k :: G)) by (apply wf_crisp; [exact (wf_inv_lock _ _ (isty_wf _ _ _ HX)) | exact HX']).
  pose proof (wren_lock Mflat _ _ _ (wren_wkc _ _ _ Hw1)) as wl.
  assert (HXw : isty (elock Mflat :: ecrisp X' k :: G) (wk X) k) by exact (ren_isty _ _ _ _ _ HX wl).
  assert (HX'w : isty (elock Mflat :: ecrisp X' k :: G) (wk X') k) by exact (ren_isty _ _ _ _ _ HX' wl).
  assert (Ew : tyeq (elock Mflat :: ecrisp X' k :: G) (wk X') (wk X) k) by exact (ren_tyeq _ _ _ _ _ _ E wl).
  assert (Txw : typ (elock Mflat :: ecrisp X' k :: G) (wk x) (wk X) k) by exact (ren_typ _ _ _ _ _ _ Tx wl).
  assert (Tx'w : typ (elock Mflat :: ecrisp X' k :: G) (wk x') (wk X) k) by exact (ren_typ _ _ _ _ _ _ Tx' wl).
  assert (Exw : tmeq (elock Mflat :: ecrisp X' k :: G) (wk x') (wk x) (wk X) k) by exact (ren_tmeq _ _ _ _ _ _ _ Ex wl).
  assert (T0 : typ (elock Mflat :: ecrisp X' k :: G) (tvar 0) (wk X') k)
    by (apply ty_var; [exact (wf_lock _ _ Hw1) | apply look_flat, cl_here]).
  pose proof (tyeq_sym _ _ _ _ Ew) as Ew'.
  assert (HO : isty (elock Mflat :: ecrisp X' k :: G) (topen k (wk X)) k) by (apply decode, ty_openform, ty_wkr, isty_code, HXw).
  assert (HO' : isty (elock Mflat :: ecrisp X' k :: G) (topen k (wk X')) k) by (apply decode, ty_openform, ty_wkr, isty_code, HX'w).
  assert (HFO : isty (ecrisp X' k :: G) (tflat k (topen k (wk X))) k) by (apply decode, ty_flatform, isty_code, HO).
  assert (HFO' : isty (ecrisp X' k :: G) (tflat k (topen k (wk X'))) k) by (apply decode, ty_flatform, isty_code, HO').
  assert (HI : isty (ecrisp X' k :: G) (HidE k X x) (kT (lvl k))).
  { unfold HidE. apply decode, ty_idform; [apply isty_code, HFO | |];
      apply ty_fint; [exact HO | apply ty_box, ty_wkr, Txw | exact HO | apply ty_box, ty_wkr; exact (ty_conv _ _ _ _ _ T0 Ew)]. }
  assert (HI' : isty (ecrisp X' k :: G) (HidE k X' x') (kT (lvl k))).
  { unfold HidE. apply decode, ty_idform; [apply isty_code, HFO' | |];
      apply ty_fint; [exact HO' | apply ty_box, ty_wkr; exact (ty_conv _ _ _ _ _ Tx'w Ew') | exact HO' | apply ty_box, ty_wkr, T0]. }
  split; [exact HI'|]. unfold HidE in *.
  apply tyeq_id; [| | | exact HI' | exact HI].
  - apply tyeq_flat; [| exact HFO' | exact HFO]. apply tyeq_decode, cong_open;
      [apply ty_wkr, isty_code, HX'w | apply ty_wkr, isty_code, HXw | apply tyeq_wkr, Ew].
  - apply cong_fint; [exact HO' | apply cong_box, eq_wkr; exact (eq_conv _ _ _ _ _ _ Exw Ew')].
  - apply eq_refl', ty_fint; [exact HO' | apply ty_box, ty_wkr, T0].
Qed.

Lemma Hctx_conv_wrenc G A A' a a' k :
  isty (elock Mflat :: G) A k -> isty (elock Mflat :: G) A' k -> tyeq (elock Mflat :: G) A' A k ->
  typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) a' A k -> tmeq (elock Mflat :: G) a' a A k ->
  wrenc (Hctx G A' k a') (upr (upr (fun n => n))) (Hctx G A k a).
Proof.
  intros HA HA' E Ha Ha' Ea. destruct (HidE_conv _ _ _ _ _ _ HA HA' E Ha Ha' Ea) as [HI' EI].
  pose proof (wf_inv_lock _ _ (isty_wf _ _ _ HA)) as Hw.
  assert (W1 : wrenc (ecrisp A' k :: G) (upr (fun n => n)) (ecrisp A k :: G))
    by (apply (wrenc_cext _ _ _ _ _ _ (wrenc_id _ Hw) HA'); rewrite ren_id; exact E).
  rewrite !Hctx_HidE. apply (wrenc_ext _ _ _ _ _ _ W1 HI'). rewrite ren_upr_id'. exact EI.
Qed.

Lemma ren_upr2_id t : ren (upr (upr (fun n => n))) t = t.
Proof. apply ren_var_id. intros [|[|n]]; reflexivity. Qed.

(** [H] on [refl x : Id(♭○A, (box a)♭, (box b)♭)] with [a ≡ b]: as for [J],
    [refl (box a)♭ ≡ refl x] by the inversion of [refl x] at [Γ, ¶]. *)
Lemma rhs_H_beta G A C d a b x k kC :
  isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
  isty (Hctx G A k a) C kC -> typ G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  typ G (trefl k x) (Hid k A a b) (kT (lvl k)) -> tmeq (elock Mflat :: G) a b A k ->
  typ G d (inst2 C b (trefl k x)) kC.
Proof.
  intros HA Ha Hb HC Hd Hx Eab.
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code, HA).
  assert (HFO : isty G (tflat k (topen k A)) k) by (apply decode, ty_flatform, isty_code, HO).
  pose proof (fun y (Hy : typ (elock Mflat :: G) y A k) => ty_fint _ _ _ _ HO (ty_box _ _ _ _ (ty_wkr _ _ _ _ Hy))) as Tb.
  assert (Eab' : tmeq G (tfint (tbox a)) (tfint (tbox b)) (tflat k (topen k A)) k)
    by exact (cong_fint _ _ _ _ _ HO (cong_box _ _ _ _ _ (eq_wkr _ _ _ _ _ Eab))).
  assert (HIaa : isty G (Hid k A a a) (kT (lvl k))) by (apply decode, ty_idform; [apply isty_code, HFO | apply Tb, Ha | apply Tb, Ha]).
  assert (HIab : isty G (Hid k A a b) (kT (lvl k))) by (apply decode, ty_idform; [apply isty_code, HFO | apply Tb, Ha | apply Tb, Hb]).
  assert (EI : tyeq G (Hid k A a b) (Hid k A a a) (kT (lvl k)))
    by (apply tyeq_id; [apply tyeq_refl, HFO | apply eq_refl', Tb, Ha | apply eq_sym, Eab' | exact HIab | exact HIaa]).
  pose proof (ty_refl _ _ _ _ HFO (Tb _ Ha)) as Hra. pose proof (ty_conv _ _ _ _ _ Hx EI) as Hrx.
  assert (Erx : tmeq G (trefl k (tfint (tbox a))) (trefl k x) (Hid k A a a) (kT (lvl k))).
  { apply eq_contracted_adm; [exact Hra | exact Hrx |].
    pose proof (isty_wkr _ _ _ HFO) as HFO0.
    pose proof (refl_inv _ _ _ _ _ _ (hp_here _) HFO0 (ty_wkr _ _ _ _ (Tb _ Ha)) (ty_wkr _ _ _ _ (Tb _ Hb))
                  (ty_wkr _ _ _ _ Hx)) as Eax.
    exact (cong_refl _ _ _ _ _ HFO0 Eax). }
  apply (ty_conv _ _ _ _ _ Hd).
  exact (instH_cong _ _ _ _ _ _ _ _ _ _ HA Ha HC Ha Hb Eab Hra Hx Erx).
Qed.

Lemma rhs_closed_beta G A B a b k kC : typ (evar A k :: G) b (boxinst B) kC -> typ G a A k ->
  typ G (inst1 b a) (inst1 B (tcbox a)) kC.
Proof. intros Hb Ha. rewrite <- inst1_boxinst. exact (ty_subst _ _ _ _ _ _ _ Hb Ha). Qed.

Lemma rhs_fall_irr G A B f a b kA k :
  typ (erestr :: elock Msharp :: G) f (tfall kA k A B) (kpi kA k) ->
  isty (evar A kA :: erestr :: elock Msharp :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G)
    (wk B) (ren (upr S) B) k ->
  typ (erestr :: elock Msharp :: G) a A kA -> typ (erestr :: elock Msharp :: G) b A kA ->
  typ (erestr :: elock Msharp :: G) (tinst k f b) (inst1 B a) k.
Proof.
  intros Hf HB Hc Ha Hb. apply (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf Hb HB Hc)).
  exact (cst_inst_pc _ _ _ _ _ _ _ (hp_here _) Hc Hb Ha).
Qed.

Lemma lhs_sig_beta2 G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB ->
  typ G a A kA -> typ G b (inst1 B a) kB -> typ G (tsnd kA kB (tpair kA kB a b)) (inst1 B a) kB.
Proof.
  intros HA HB Ha Hb. pose proof (ty_pair _ _ _ _ _ _ _ HA HB Ha Hb) as Hp.
  apply (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ Hp HA HB)).
  exact (inst_cong _ _ _ _ _ _ _ HA HB (ty_fst _ _ _ _ _ _ Hp HA HB) Ha (sig_beta1 _ _ _ _ _ _ _ HA HB Ha Hb)).
Qed.

Lemma rhs_sum_beta_inl G A C l a k kC : typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ G a A k ->
  typ G (inst1 l a) (inst1 C (tinl k a)) kC.
Proof. intros Hl Ha. rewrite <- inst1_sinl. exact (ty_subst _ _ _ _ _ _ _ Hl Ha). Qed.

Lemma rhs_sum_beta_inr G B C r b k kC : typ (evar B k :: G) r (subst (sinrI k) C) kC -> typ G b B k ->
  typ G (inst1 r b) (inst1 C (tinr k b)) kC.
Proof. intros Hr Hb. rewrite <- inst1_sinr. exact (ty_subst _ _ _ _ _ _ _ Hr Hb). Qed.

Lemma lhs_sharp_beta G A a k : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k ->
  typ G (tsel (tsint a)) A k.
Proof. intros HA Ha. exact (ty_sel _ _ _ _ HA (ty_sint _ _ _ _ HA (typ_sharp_in _ _ _ _ Ha))). Qed.

Lemma rhs_sharp_eta G A M k : isty G A k -> typ G M (tsharp k A) k -> typ G (tsint (tsel M)) (tsharp k A) k.
Proof. intros HA HM. exact (ty_sint _ _ _ _ HA (ty_sel _ _ _ _ (isty_flat_sharp_in _ _ _ HA) (typ_flat_sharp_in _ _ _ _ HM))). Qed.

Lemma rhs_coe_irr G A P x y v kA k :
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr :: elock Msharp :: G)) (wk P) (ren (upr S) P) k ->
  typ (erestr :: elock Msharp :: G) x A kA -> typ (erestr :: elock Msharp :: G) y A kA ->
  typ (erestr :: elock Msharp :: G) v (inst1 P x) k -> typ (erestr :: elock Msharp :: G) v (inst1 P y) k.
Proof. intros Hc Hx Hy Hv. exact (ty_conv _ _ _ _ _ Hv (cst_inst_pc _ _ _ _ _ _ _ (hp_here _) Hc Hx Hy)). Qed.

Lemma rhs_exists_beta G A B C c a t kA k kC : typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
  typ G a A kA -> typ G t (inst1 B a) k -> typ G (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof. intros Hc Ha Ht. rewrite <- inst2_packI. exact (typ_inst2 _ _ _ _ _ _ _ _ _ _ Hc Ha Ht). Qed.

Lemma rhs_exists_irr G A B a b t kA k :
  isty (erestr :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr :: elock Msharp :: G)) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
  typ (erestr :: elock Msharp :: G) a A kA -> typ (erestr :: elock Msharp :: G) b A kA ->
  typ (erestr :: elock Msharp :: G) t (inst1 B a) k ->
  typ (erestr :: elock Msharp :: G) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Ha Hb Ht. apply (ty_pack _ _ _ _ _ _ _ HA HB Hc Hb).
  exact (ty_conv _ _ _ _ _ Ht (cst_inst_pc _ _ _ _ _ _ _ (hp_here _) Hc Ha Hb)).
Qed.

(** *** Congruences of type formers *)

Lemma rhs_cong_pi G A A' B' kA kB : typ G A' (tsort kA) (usort kA) -> tmeq G A A' (tsort kA) (usort kA) ->
  typ (evar A kA :: G) B' (tsort kB) (usort kB) -> typ G (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB)).
Proof.
  intros HA' E HB'. apply (ty_piform _ _ _ _ _ HA').
  exact (typ_ctx_conv _ _ _ _ _ _ _ HB' (decode _ _ _ HA') (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ E))).
Qed.

Lemma rhs_cong_sig G A A' B' kA kB : typ G A' (tsort kA) (usort kA) -> tmeq G A A' (tsort kA) (usort kA) ->
  typ (evar A kA :: G) B' (tsort kB) (usort kB) -> typ G (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Proof.
  intros HA' E HB'. apply (ty_sigform _ _ _ _ _ HA').
  exact (typ_ctx_conv _ _ _ _ _ _ _ HB' (decode _ _ _ HA') (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ E))).
Qed.

Lemma rhs_cong_fall G A A' B' kA k : typ G A' (tsort kA) (usort kA) -> tmeq G A A' (tsort kA) (usort kA) ->
  typ (evar A kA :: G) B' (tsort k) (usort k) ->
  tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  typ G (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros HA' E HB' Hc. apply (ty_fallform _ _ _ _ _ HA'); [|exact Hc].
  exact (typ_ctx_conv _ _ _ _ _ _ _ HB' (decode _ _ _ HA') (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ E))).
Qed.

Lemma rhs_cong_exists G A A' B' kA k : typ G A' (tsort kA) (usort kA) -> tmeq G A A' (tsort kA) (usort kA) ->
  typ (evar A kA :: G) B' (tsort k) (usort k) ->
  tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  typ G (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros HA' E HB' Hc. apply (ty_existsform _ _ _ _ _ HA'); [|exact Hc].
  exact (typ_ctx_conv _ _ _ _ _ _ _ HB' (decode _ _ _ HA') (tyeq_sym _ _ _ _ (tyeq_decode _ _ _ _ E))).
Qed.

Lemma rhs_cong_id G A A' a' b' k : typ G A' (tsort k) (usort k) -> tmeq G A A' (tsort k) (usort k) ->
  typ G a' A k -> typ G b' A k -> typ G (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k))).
Proof.
  intros HA' E Ha Hb. pose proof (tyeq_decode _ _ _ _ E) as E'.
  exact (ty_idform _ _ _ _ _ HA' (ty_conv _ _ _ _ _ Ha E') (ty_conv _ _ _ _ _ Hb E')).
Qed.

(** *** Congruences of introductions and eliminations *)

Lemma rhs_cong_app G f' a a' A B kA kB : typ G f' (tpi kA kB A B) (kpi kA kB) ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA -> isty (evar A kA :: G) B kB ->
  typ G (tapp kB f' a') (inst1 B a) kB.
Proof.
  intros Hf Ha Ha' E HB. pose proof (isty_var_inv _ _ _ (isty_wf _ _ _ HB)) as HA.
  apply (ty_conv _ _ _ _ _ (ty_app _ _ _ _ _ _ _ Hf Ha' HB)).
  exact (tyeq_sym _ _ _ _ (inst_cong _ _ _ _ _ _ _ HA HB Ha Ha' E)).
Qed.

Lemma rhs_cong_inst G f' a a' A B kA k : typ G f' (tfall kA k A B) (kpi kA k) ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G (tinst k f' a') (inst1 B a) k.
Proof.
  intros Hf Ha Ha' E HB Hc. pose proof (isty_var_inv _ _ _ (isty_wf _ _ _ HB)) as HA.
  apply (ty_conv _ _ _ _ _ (ty_inst _ _ _ _ _ _ _ Hf Ha' HB Hc)).
  exact (tyeq_sym _ _ _ _ (inst_cong _ _ _ _ _ _ _ HA HB Ha Ha' E)).
Qed.

Lemma rhs_cong_lam G A A' b' B kA kB : isty G A' kA -> tyeq G A A' kA ->
  typ (evar A kA :: G) b' B kB -> isty (evar A kA :: G) B kB -> typ G (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Proof.
  intros HA' E Hb HB. pose proof (isty_var_inv _ _ _ (isty_wf _ _ _ HB)) as HA.
  pose proof (tyeq_sym _ _ _ _ E) as E'.
  apply (ty_conv _ _ _ _ _ (ty_lam _ _ _ _ _ _ HA' (typ_ctx_conv _ _ _ _ _ _ _ Hb HA' E'))).
  apply tyeq_sym, tyeq_pi; [exact E | apply tyeq_refl, HB | |];
    apply decode, ty_piform; [apply isty_code, HA | apply isty_code, HB | apply isty_code, HA' |].
  exact (isty_code _ _ _ (isty_ctx_conv _ _ _ _ _ _ HB HA' E')).
Qed.

Lemma rhs_cong_Lam G A A' b' B kA k : isty G A' kA -> tyeq G A A' kA ->
  typ (evar A kA :: G) b' B k -> isty (evar A kA :: G) B k ->
  tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G (tLam kA k A' b') (tfall kA k A B) (kpi kA k).
Proof.
  intros HA' E Hb HB Hcb Hc. pose proof (isty_var_inv _ _ _ (isty_wf _ _ _ HB)) as HA.
  pose proof (tyeq_sym _ _ _ _ E) as E'.
  pose proof (tyeq_cst_conv _ _ _ _ _ _ _ HA' E' Hc) as Hc'.
  apply (ty_conv _ _ _ _ _ (ty_Lam _ _ _ _ _ _ HA' (typ_ctx_conv _ _ _ _ _ _ _ Hb HA' E')
                                (tmeq_cst_conv _ _ _ _ _ _ _ _ HA' E' Hcb) Hc')).
  apply tyeq_sym, tyeq_fall; [exact E | apply tyeq_refl, HB | exact Hc | |];
    apply decode, ty_fallform; [apply isty_code, HA | apply isty_code, HB | exact Hc | apply isty_code, HA' | | exact Hc'].
  exact (isty_code _ _ _ (isty_ctx_conv _ _ _ _ _ _ HB HA' E')).
Qed.

Lemma rhs_cong_plam G I I' T' kI k : isty G I' kI -> tyeq G I I' kI ->
  typ (evar I kI :: G) T' (tsort k) (usort k) ->
  tyeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T') (ren (upr S) T') k ->
  typ G (tplam kI k I' T') (tparam kI k I) (kpi kI (usort k)).
Proof.
  intros HI' E HT Hc. pose proof (isty_var_inv _ _ _ (typ_wf _ _ _ _ HT)) as HI.
  pose proof (tyeq_sym _ _ _ _ E) as E'.
  apply (ty_conv _ _ _ _ _ (ty_plam _ _ _ _ _ HI' (typ_ctx_conv _ _ _ _ _ _ _ HT HI' E')
                                (tyeq_cst_conv _ _ _ _ _ _ _ HI' E' Hc))).
  apply tyeq_sym, tyeq_param; [exact E | |]; apply decode, ty_paramform, isty_code; assumption.
Qed.

Lemma rhs_cong_refl G A a a' k : isty G A k -> typ G a A k -> typ G a' A k -> tmeq G a a' A k ->
  typ G (trefl k a') (tid k A a a) (kT (lvl k)).
Proof.
  intros HA Ha Ha' E. apply (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HA Ha')).
  apply tyeq_id; [apply tyeq_refl, HA | apply eq_sym, E | apply eq_sym, E | |];
    apply decode, ty_idform; first [apply isty_code, HA | assumption].
Qed.

Lemma rhs_cong_pair G A B a a' b' kA kB : isty G A kA -> isty (evar A kA :: G) B kB ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA -> typ G b' (inst1 B a) kB ->
  typ G (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Proof.
  intros HA HB Ha Ha' E Hb. apply (ty_pair _ _ _ _ _ _ _ HA HB Ha').
  exact (ty_conv _ _ _ _ _ Hb (inst_cong _ _ _ _ _ _ _ HA HB Ha Ha' E)).
Qed.

Lemma rhs_cong_snd G A B p p' kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> typ G p' (tsig kA kB A B) (ksig kA kB) ->
  tmeq G p p' (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
  typ G (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB.
Proof.
  intros Hp Hp' E HA HB. apply (ty_conv _ _ _ _ _ (ty_snd _ _ _ _ _ _ Hp' HA HB)).
  apply tyeq_sym, (inst_cong _ _ _ _ _ _ _ HA HB (ty_fst _ _ _ _ _ _ Hp HA HB) (ty_fst _ _ _ _ _ _ Hp' HA HB)).
  exact (cong_fst _ _ _ _ _ _ _ E HA HB).
Qed.

Lemma rhs_cong_pack G A B a a' t' kA k : isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA -> typ G t' (inst1 B a) k ->
  typ G (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros HA HB Hc Ha Ha' E Ht. apply (ty_pack _ _ _ _ _ _ _ HA HB Hc Ha').
  exact (ty_conv _ _ _ _ _ Ht (inst_cong _ _ _ _ _ _ _ HA HB Ha Ha' E)).
Qed.

Lemma rhs_cong_H G A A' C C' d' a a' b b' e e' k kC :
  tyeq (elock Mflat :: G) A A' k -> isty (elock Mflat :: G) A k -> isty (elock Mflat :: G) A' k ->
  tyeq (Hctx G A k a) C C' kC -> isty (Hctx G A k a) C kC -> isty (Hctx G A k a) C' kC ->
  typ G d' (inst2 C a (trefl k (tfint (tbox a)))) kC ->
  typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) a' A k -> tmeq (elock Mflat :: G) a a' A k ->
  typ (elock Mflat :: G) b A k -> typ (elock Mflat :: G) b' A k -> tmeq (elock Mflat :: G) b b' A k ->
  typ G e (Hid k A a b) (kT (lvl k)) -> typ G e' (Hid k A a b) (kT (lvl k)) ->
  tmeq G e e' (Hid k A a b) (kT (lvl k)) ->
  typ G (tH k kC A' C' d' a' b' e') (inst2 C b e) kC.
Proof.
  intros EA HA HA' EC HC HC' Hd Ha Ha' Eaa Hb Hb' Ebb He He' Eee.
  pose proof (tyeq_sym _ _ _ _ EA) as EA'.
  pose proof (renc_isty _ _ _ _ _ HC' (Hctx_conv_wrenc _ _ _ _ _ _ HA HA' EA' Ha Ha' (eq_sym _ _ _ _ _ Eaa))) as HC''.
  rewrite ren_upr2_id in HC''.
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code, HA).
  assert (HO' : isty (elock Mflat :: G) (topen k A') k) by (apply decode, ty_openform, ty_wkr, isty_code, HA').
  assert (HFO : isty G (tflat k (topen k A)) k) by (apply decode, ty_flatform, isty_code, HO).
  assert (HFO' : isty G (tflat k (topen k A')) k) by (apply decode, ty_flatform, isty_code, HO').
  pose proof (fun y (Hy : typ (elock Mflat :: G) y A k) => ty_fint _ _ _ _ HO (ty_box _ _ _ _ (ty_wkr _ _ _ _ Hy))) as Tb.
  pose proof (fun y (Hy : typ (elock Mflat :: G) y A' k) => ty_fint _ _ _ _ HO' (ty_box _ _ _ _ (ty_wkr _ _ _ _ Hy))) as Tb'.
  pose proof (fun y y' (E : tmeq (elock Mflat :: G) y y' A k) =>
                cong_fint _ _ _ _ _ HO (cong_box _ _ _ _ _ (eq_wkr _ _ _ _ _ E))) as Eb.
  pose proof (ty_conv _ _ _ _ _ Ha' EA) as Ha2. pose proof (ty_conv _ _ _ _ _ Hb' EA) as Hb2.
  assert (HIi : forall y z, typ (elock Mflat :: G) y A k -> typ (elock Mflat :: G) z A k -> isty G (Hid k A y z) (kT (lvl k)))
    by (intros y z Hy Hz; apply decode, ty_idform; [apply isty_code, HFO | apply Tb, Hy | apply Tb, Hz]).
  (* the base case, at the primed motive and endpoint *)
  pose proof (ty_refl _ _ _ _ HFO (Tb _ Ha)) as Hra.
  assert (Hra' : typ G (trefl k (tfint (tbox a'))) (Hid k A a a') (kT (lvl k))).
  { apply (ty_conv _ _ _ _ _ (ty_refl _ _ _ _ HFO (Tb _ Ha'))).
    apply tyeq_id; [apply tyeq_refl, HFO | apply eq_sym, Eb, Eaa | apply eq_refl', Tb, Ha' | apply HIi; assumption | apply HIi; assumption]. }
  assert (Err : tmeq G (trefl k (tfint (tbox a))) (trefl k (tfint (tbox a'))) (Hid k A a a) (kT (lvl k)))
    by exact (cong_refl _ _ _ _ _ HFO (Eb _ _ Eaa)).
  pose proof (tyeq_instH _ _ _ _ _ _ _ _ _ EC Ha Hra) as Ed1.
  pose proof (instH_cong _ _ _ _ _ _ _ _ _ _ HA Ha HC' Ha Ha' Eaa Hra Hra' Err) as Ed2.
  pose proof (ty_conv _ _ _ _ _ Hd (tyeq_trans _ _ _ _ _ Ed1 Ed2)) as Hd'.
  (* the path, at the primed type *)
  assert (EIH : tyeq G (Hid k A a b) (Hid k A' a' b') (kT (lvl k))).
  { apply tyeq_id; [| apply Eb, Eaa | apply Eb, Ebb | apply HIi; assumption |].
    - apply tyeq_flat; [| exact HFO | exact HFO']. apply tyeq_decode, cong_open;
        [apply ty_wkr, isty_code, HA | apply ty_wkr, isty_code, HA' | apply tyeq_wkr, EA].
    - apply decode, ty_idform; [apply isty_code, HFO' | apply Tb', Ha2 | apply Tb', Hb2]. }
  pose proof (ty_H _ _ _ _ _ _ _ _ _ HA' Ha2 Hb2 HC'' Hd' (ty_conv _ _ _ _ _ He' EIH)) as TH.
  apply (ty_conv _ _ _ _ _ TH). apply tyeq_sym.
  assert (Ebb' : tyeq G (Hid k A a b) (Hid k A a b') (kT (lvl k)))
    by (apply tyeq_id; [apply tyeq_refl, HFO | apply eq_refl', Tb, Ha | apply Eb, Ebb | apply HIi; assumption | apply HIi; assumption]).
  exact (tyeq_trans _ _ _ _ _ (tyeq_instH _ _ _ _ _ _ _ _ _ EC Hb He)
           (instH_cong _ _ _ _ _ _ _ _ _ _ HA Ha HC' Hb Hb' Ebb He (ty_conv _ _ _ _ _ He' Ebb') Eee)).
Qed.


Lemma rhs_cong_J G A A' B B' d' a a' b b' e e' kA kB : tyeq G A A' kA -> tyeq (Jctx G A kA) B B' kB ->
  isty G A kA -> isty G A' kA -> isty (Jctx G A kA) B kB -> isty (Jctx G A kA) B' kB ->
  typ (evar A kA :: G) d' (reflinst kA B) kB ->
  typ G a A kA -> typ G a' A kA -> tmeq G a a' A kA -> typ G b A kA -> typ G b' A kA -> tmeq G b b' A kA ->
  typ G e (tid kA A a b) (kT (lvl kA)) -> typ G e' (tid kA A a b) (kT (lvl kA)) ->
  tmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  typ G (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros EA EB HA HA' HB HB' Hd Ha Ha' Eaa Hb Hb' Ebb He He' Eee.
  pose proof (tyeq_sym _ _ _ _ EA) as EA'.
  pose proof (sub_isty _ _ _ _ _ HB' (wsub_Jctx_conv _ _ _ _ HA HA' EA')) as HB''. rewrite subst_ups3_id in HB''.
  assert (Hd' : typ (evar A' kA :: G) d' (reflinst kA B') kB).
  { refine (typ_ctx_conv _ _ _ _ _ _ _ _ HA' EA').
    exact (ty_conv _ _ _ _ _ Hd (sub_tyeq _ _ _ _ _ _ EB (wsub_reflinst _ _ _ HA))). }
  assert (EI : tyeq G (tid kA A a b) (tid kA A' a' b') (kT (lvl kA))).
  { apply tyeq_id; [exact EA | exact Eaa | exact Ebb | apply decode, ty_idform; [apply isty_code, HA | exact Ha | exact Hb] |].
    apply decode, ty_idform; [apply isty_code, HA' | exact (ty_conv _ _ _ _ _ Ha' EA) | exact (ty_conv _ _ _ _ _ Hb' EA)]. }
  apply (ty_conv _ _ _ _ _ (ty_J _ _ _ _ _ _ _ _ _ HA' HB'' Hd' (ty_conv _ _ _ _ _ Ha' EA) (ty_conv _ _ _ _ _ Hb' EA)
                              (ty_conv _ _ _ _ _ He' EI))).
  apply tyeq_sym, (tyeq_trans _ _ _ _ _ (tyeq_inst3 _ _ _ _ _ _ _ _ _ EB Ha Hb He)).
  exact (inst3_cong _ _ _ _ _ _ _ _ _ _ _ HB' Ha Ha' Eaa Hb Hb' Ebb He He' Eee).
Qed.

Lemma rhs_cong_letbox G A A' B B' a a' b' k kC : tyeq G A A' k -> tyeq (evar (tclosed k A) kP :: G) B B' kC ->
  isty G A k -> isty G A' k ->
  isty (evar (tclosed k A) kP :: G) B kC -> isty (evar (tclosed k A) kP :: G) B' kC ->
  typ G a (tclosed k A) kP -> typ G a' (tclosed k A) kP -> tmeq G a a' (tclosed k A) kP ->
  typ (evar A k :: G) b' (boxinst B) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst B)) kC ->
  typ G (tletbox k kC A' B' a' b') (inst1 B a) kC.
Proof.
  intros EA EB HA HA' HB HB' Ha Ha' E Hb Hcb.
  pose proof (tyeq_sym _ _ _ _ EA) as EA'.
  assert (Ecl : tyeq G (tclosed k A') (tclosed k A) kP)
    by (apply tyeq_closed; [exact EA' | apply isty_closed, HA' | apply isty_closed, HA]).
  pose proof (sub_tyeq _ _ _ _ _ _ EB (wsub_boxinst _ _ _ HA)) as Ebox. fold (boxinst B) (boxinst B') in Ebox.
  apply (ty_conv _ _ _ _ _ (ty_letbox _ _ _ _ _ _ _ HA' (ty_conv _ _ _ _ _ Ha' (tyeq_sym _ _ _ _ Ecl))
           (isty_ctx_conv _ _ _ _ _ _ HB' (isty_closed _ _ _ HA') Ecl)
           (typ_ctx_conv _ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Hb Ebox) HA' EA')
           (tmeq_cst_conv _ _ _ _ _ _ _ _ HA' EA' (eq_conv _ _ _ _ _ _ Hcb (tyeq_cst_wk _ _ _ _ _ _ HA Ebox))))).
  apply tyeq_sym, (tyeq_trans _ _ _ _ _ (inst_cong _ _ _ _ _ _ _ (isty_closed _ _ _ HA) HB Ha Ha' E)).
  exact (tyeq_subst _ _ _ _ _ _ _ EB Ha').
Qed.

Lemma rhs_cong_case G A A' B B' C C' l' r' s s' k kC :
  tyeq G A A' k -> tyeq G B B' k -> tyeq (evar (tsum k A B) k :: G) C C' kC -> sumsort k ->
  isty G A k -> isty G A' k -> isty G B k -> isty G B' k ->
  isty (evar (tsum k A B) k :: G) C kC -> isty (evar (tsum k A B) k :: G) C' kC ->
  typ (evar A k :: G) l' (subst (sinlI k) C) kC -> typ (evar B k :: G) r' (subst (sinrI k) C) kC ->
  typ G s (tsum k A B) k -> typ G s' (tsum k A B) k -> tmeq G s s' (tsum k A B) k ->
  typ G (tcase k kC A' B' C' l' r' s') (inst1 C s) kC.
Proof.
  intros EA EB EC Hk HA HA' HB HB' HC HC' Hl Hr Hs Hs' E.
  assert (HS : isty G (tsum k A B) k) by (apply decode, ty_sumform; [exact Hk | apply isty_code, HA | apply isty_code, HB]).
  assert (HS' : isty G (tsum k A' B') k) by (apply decode, ty_sumform; [exact Hk | apply isty_code, HA' | apply isty_code, HB']).
  assert (ES : tyeq G (tsum k A' B') (tsum k A B) k)
    by (apply tyeq_sum; [apply tyeq_sym, EA | apply tyeq_sym, EB | exact HS' | exact HS]).
  pose proof (sub_tyeq _ _ _ _ _ _ EC (wsub_sinl _ _ _ _ Hk HA HB)) as El.
  pose proof (sub_tyeq _ _ _ _ _ _ EC (wsub_sinr _ _ _ _ Hk HA HB)) as Er.
  apply (ty_conv _ _ _ _ _ (ty_case _ _ _ _ _ _ _ _ _ Hk HA' HB' (isty_ctx_conv _ _ _ _ _ _ HC' HS' ES)
           (typ_ctx_conv _ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Hl El) HA' (tyeq_sym _ _ _ _ EA))
           (typ_ctx_conv _ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Hr Er) HB' (tyeq_sym _ _ _ _ EB))
           (ty_conv _ _ _ _ _ Hs' (tyeq_sym _ _ _ _ ES)))).
  apply tyeq_sym, (tyeq_trans _ _ _ _ _ (inst_cong _ _ _ _ _ _ _ HS HC Hs Hs' E)).
  exact (tyeq_subst _ _ _ _ _ _ _ EC Hs').
Qed.

Lemma rhs_cong_flet G A A' C C' M M' N' k kC : tyeq (elock Mflat :: G) A A' k -> tyeq (evar (tflat k A) k :: G) C C' kC ->
  isty (elock Mflat :: G) A k -> isty (elock Mflat :: G) A' k ->
  isty (evar (tflat k A) k :: G) C kC -> isty (evar (tflat k A) k :: G) C' kC ->
  typ G M (tflat k A) k -> typ G M' (tflat k A) k -> tmeq G M M' (tflat k A) k ->
  typ (ecrisp A k :: G) N' (flatinst C) kC ->
  typ G (tflet kC k A' C' M' N') (inst1 C M) kC.
Proof.
  intros EA EC HA HA' HC HC' HM HM' E HN.
  assert (HF : isty G (tflat k A) k) by (apply decode, ty_flatform, isty_code, HA).
  assert (HF' : isty G (tflat k A') k) by (apply decode, ty_flatform, isty_code, HA').
  assert (EF : tyeq G (tflat k A') (tflat k A) k) by (apply tyeq_flat; [apply tyeq_sym, EA | exact HF' | exact HF]).
  pose proof (sub_tyeq _ _ _ _ _ _ EC (wsub_flatinst _ _ _ HA)) as Efl. fold (flatinst C) (flatinst C') in Efl.
  assert (W : wsub (ecrisp A' k :: G) (ups tvar) (ecrisp A k :: G)).
  { apply wsub_cext; [exact (wsub_id _ (wf_inv_lock _ _ (isty_wf _ _ _ HA))) | exact HA' |].
    rewrite subst_id. apply tyeq_sym, EA. }
  pose proof (sub_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ HN Efl) W) as HN'. rewrite !subst_ups_id in HN'.
  apply (ty_conv _ _ _ _ _ (ty_flet _ _ _ _ _ _ _ HA' (isty_ctx_conv _ _ _ _ _ _ HC' HF' EF)
           (ty_conv _ _ _ _ _ HM' (tyeq_sym _ _ _ _ EF)) HN')).
  apply tyeq_sym, (tyeq_trans _ _ _ _ _ (inst_cong _ _ _ _ _ _ _ HF HC HM HM' E)).
  exact (tyeq_subst _ _ _ _ _ _ _ EC HM').
Qed.

Lemma rhs_cong_coe G A A' P P' x x' y y' e' v' kA k : tyeq G A A' kA -> tyeq (evar A kA :: G) P P' k ->
  tmeq G x x' A kA -> tmeq G y y' A kA ->
  isty G A kA -> isty G A' kA -> isty (evar A kA :: G) P k -> isty (evar A kA :: G) P' k ->
  tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk P') (ren (upr S) P') k ->
  typ G x A kA -> typ G x' A kA -> typ G y A kA -> typ G y' A kA ->
  typ G e' (tid kA A x y) (kT (lvl kA)) -> typ G v' (inst1 P x) k ->
  typ G (tcoe kA k A' P' x' y' e' v') (inst1 P y) k.
Proof.
  intros EA EP Ex Ey HA HA' HP HP' Hc Hx Hx' Hy Hy' He Hv.
  assert (EI : tyeq G (tid kA A x y) (tid kA A' x' y') (kT (lvl kA))).
  { apply tyeq_id; [exact EA | exact Ex | exact Ey | apply decode, ty_idform; [apply isty_code, HA | exact Hx | exact Hy] |].
    apply decode, ty_idform; [apply isty_code, HA' | exact (ty_conv _ _ _ _ _ Hx' EA) | exact (ty_conv _ _ _ _ _ Hy' EA)]. }
  pose proof (fun z z' (Hz : typ G z A kA) (Hz' : typ G z' A kA) (Ez : tmeq G z z' A kA) =>
    tyeq_trans _ _ _ _ _ (inst_cong _ _ _ _ _ _ _ HA HP Hz Hz' Ez) (tyeq_subst _ _ _ _ _ _ _ EP Hz')) as EPz.
  apply (ty_conv _ _ _ _ _ (ty_coe _ _ _ _ _ _ _ _ _ HA' (isty_ctx_conv _ _ _ _ _ _ HP' HA' (tyeq_sym _ _ _ _ EA)) Hc
           (ty_conv _ _ _ _ _ Hx' EA) (ty_conv _ _ _ _ _ Hy' EA) (ty_conv _ _ _ _ _ He EI)
           (ty_conv _ _ _ _ _ Hv (EPz _ _ Hx Hx' Ex)))).
  exact (tyeq_sym _ _ _ _ (EPz _ _ Hy Hy' Ey)).
Qed.

Lemma rhs_cong_unpack G A A' B B' C C' c' s s' kA k kC : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
  tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  isty G A kA -> isty G A' kA -> isty (evar A kA :: G) B k -> isty (evar A kA :: G) B' k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
  isty (evar (texists kA k A B) (kpi kA k) :: G) C kC -> isty (evar (texists kA k A B) (kpi kA k) :: G) C' kC ->
  typ (evar B k :: evar A kA :: G) c' (subst (packI kA k) C) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c') (ren (upr (upr S)) c') (ren (upr S) (subst (packI kA k) C)) kC ->
  typ G s (texists kA k A B) (kpi kA k) -> typ G s' (texists kA k A B) (kpi kA k) ->
  tmeq G s s' (texists kA k A B) (kpi kA k) ->
  typ G (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC.
Proof.
  intros EA EB EC HA HA' HB HB' HcB HcB' HC HC' Hc Hcc Hs Hs' E.
  pose proof (tyeq_sym _ _ _ _ EA) as EA'.
  pose proof (isty_ctx_conv _ _ _ _ _ _ HB' HA' EA') as HB''.
  pose proof (tyeq_ctx_conv _ _ _ _ _ _ _ (tyeq_sym _ _ _ _ EB) HA' EA') as EB'.
  assert (HX : isty G (texists kA k A B) (kpi kA k))
    by (apply decode, ty_existsform; [apply isty_code, HA | apply isty_code, HB | exact HcB]).
  assert (HX' : isty G (texists kA k A' B') (kpi kA k))
    by (apply decode, ty_existsform; [apply isty_code, HA' | apply isty_code, HB'' | exact HcB']).
  assert (EX : tyeq G (texists kA k A' B') (texists kA k A B) (kpi kA k))
    by (apply tyeq_exists; [exact EA' | exact EB' | exact HcB' | exact HX' | exact HX]).
  pose proof (sub_tyeq _ _ _ _ _ _ EC (wsub_packI _ _ _ _ _ HA HB HcB)) as Ep.
  pose proof (sub_typ _ _ _ _ _ _ (ty_conv _ _ _ _ _ Hc Ep) (wsub_conv2 _ _ _ _ _ _ _ HA' EA' HB'' EB')) as Hc'.
  rewrite !subst_ups2_id in Hc'.
  (* the constancy of the body, at the primed types *)
  pose proof (wren_up_isty _ _ _ _ _ (isty_wk _ _ _ _ _ HB (isty_wk _ _ _ _ _ HA HA))
                (wren_wk1 _ _ _ (wf_var _ _ _ (isty_wf _ _ _ HB) (isty_wk _ _ _ _ _ HA HA)))) as w.
  pose proof (ren_tyeq _ _ _ _ _ _ Ep w) as Ep2.
  pose proof (tyeq_wren_id _ _ _ _ _ Ep2 (locked_wren _ (tyeq_wf _ _ _ _ Ep2))) as Ep3.
  pose proof (tmeq_body_conv _ _ _ _ _ _ _ _ _ _ _ HA' EA' HB'' EB' (eq_conv _ _ _ _ _ _ Hcc Ep3)) as Hcc'.
  apply (ty_conv _ _ _ _ _ (ty_unpack _ _ _ _ _ _ _ _ _ HA' HB'' HcB' (isty_ctx_conv _ _ _ _ _ _ HC' HX' EX)
           Hc' Hcc' (ty_conv _ _ _ _ _ Hs' (tyeq_sym _ _ _ _ EX)))).
  apply tyeq_sym, (tyeq_trans _ _ _ _ _ (inst_cong _ _ _ _ _ _ _ HX HC Hs Hs' E)).
  exact (tyeq_subst _ _ _ _ _ _ _ EC Hs').
Qed.

(** ** The theorem *)

Create HintDb presup discriminated.
#[local] Hint Resolve decode isty_code ty_sort_sort isty_univ isty_cumul_kpi isty_subst isty_csubst isty_inst3 isty_instH
  isty_wk isty_wkr isty_flat_out typ_wf isty_wf wf_inv_lock wf_inv_restr lookup_isty hp_here
  ty_conv tyeq_sym tyeq_decode ty_wk ty_wkr ty_subst ty_csubst typ_flat_out ty_cumulT ty_liftT
  ty_piform ty_sigform ty_sumform ty_idform ty_fallform ty_existsform ty_paramform ty_flatform ty_sharpform
  ty_openform ty_closedform ty_unitform ty_emptyform ty_unitTform : presup.
#[local] Hint Constructors typ : presup.

Ltac formers := first [ eapply ty_typeform | eapply ty_propform | eapply ty_piform | eapply ty_sigform | eapply ty_sumform
  | eapply ty_idform | eapply ty_fallform | eapply ty_existsform | eapply ty_paramform | eapply ty_flatform
  | eapply ty_sharpform | eapply ty_openform | eapply ty_closedform | eapply ty_unitform | eapply ty_emptyform
  | eapply ty_unitTform | eapply ty_papp ].

(** A rule applied to the induction hypotheses. *)
Ltac presup_auto := repeat split; solve [eauto 4 with presup | apply decode; formers; eauto 3 with presup].

(** The same, with the typing of one side given by a lemma above. *)
Ltac presup_with L := repeat split; first [solve [eauto 3 using L with presup] | presup_auto].

Ltac destr_and := repeat match goal with H : _ /\ _ |- _ => destruct H end.

(** The equality judgement also presupposes its type, for the binders of
    the congruences of [λ] and [Λ]. *)
Lemma presupposition_gen :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> True) /\
  (forall G t A k, typ G t A k -> isty G A k) /\
  (forall G A B k, tyeq G A B k -> isty G A k /\ isty G B k) /\
  (forall G a b A k, tmeq G a b A k -> typ G a A k /\ typ G b A k /\ isty G A k).
Proof.
  apply igtt_mut; intros; destr_and.
  - (* wf_nil *) presup_auto.
  - (* wf_var *) presup_auto.
  - (* wf_restr *) presup_auto.
  - (* wf_crisp *) presup_auto.
  - (* wf_lock *) presup_auto.
  - (* decode *) presup_auto.
  - (* isty_wk *) presup_auto.
  - (* isty_wkr *) presup_auto.
  - (* isty_discharge *) presup_auto.
  - (* isty_subst *) presup_auto.
  - (* isty_csubst *) presup_auto.
  - (* ty_var *) presup_auto.
  - (* ty_conv *) presup_auto.
  - (* ty_wk *) presup_auto.
  - (* ty_wkr *) presup_auto.
  - (* ty_discharge *) presup_auto.
  - (* ty_typeform *) presup_auto.
  - (* ty_propform *) presup_auto.
  - (* ty_cumulT *) presup_auto.
  - (* ty_liftT *) presup_auto.
  - (* ty_lowerT *) presup_auto.
  - (* ty_piform *) presup_auto.
  - (* ty_lam *) presup_auto.
  - (* ty_app *) presup_auto.
  - (* ty_unitform *) presup_auto.
  - (* ty_star *) presup_auto.
  - (* ty_emptyform *) presup_auto.
  - (* ty_exfalso *) presup_auto.
  - (* ty_idform *) presup_auto.
  - (* ty_refl *) presup_auto.
  - (* ty_J *) presup_auto.
  - (* ty_H *) presup_with isty_instH.
  - (* ty_openform *) presup_auto.
  - (* ty_box *) presup_auto.
  - (* ty_unbox *) presup_auto.
  - (* ty_closedform *) presup_auto.
  - (* ty_cbox *) presup_auto.
  - (* ty_letbox *) presup_auto.
  - (* ty_fallform *) presup_auto.
  - (* ty_Lam *) presup_auto.
  - (* ty_inst *) presup_auto.
  - (* ty_unitTform *) presup_auto.
  - (* ty_starT *) presup_auto.
  - (* ty_sigform *) presup_auto.
  - (* ty_pair *) presup_auto.
  - (* ty_fst *) presup_auto.
  - (* ty_snd *) presup_auto.
  - (* ty_sumform *) presup_auto.
  - (* ty_inl *) presup_auto.
  - (* ty_inr *) presup_auto.
  - (* ty_case *) presup_auto.
  - (* ty_flatform *) presup_auto.
  - (* ty_fint *) presup_auto.
  - (* ty_flet *) presup_auto.
  - (* ty_sharpform *) presup_auto.
  - (* ty_sint *) presup_auto.
  - (* ty_sel *) presup_auto.
  - (* ty_coe *) presup_auto.
  - (* ty_existsform *) presup_auto.
  - (* ty_pack *) presup_auto.
  - (* ty_unpack *) presup_auto.
  - (* ty_paramform *) presup_auto.
  - (* ty_plam *) presup_auto.
  - (* ty_papp *) presup_auto.
  - (* ty_subst *) presup_auto.
  - (* ty_csubst *) presup_auto.
  - (* tyeq_decode *) presup_auto.
  - (* tyeq_refl *) presup_auto.
  - (* tyeq_sym *) presup_auto.
  - (* tyeq_trans *) presup_auto.
  - (* tyeq_wkr *) presup_auto.
  - (* tyeq_discharge *) presup_auto.
  - (* tyeq_wk *) presup_auto.
  - (* tyeq_subst *) presup_auto.
  - (* tyeq_csubst *) presup_auto.
  - (* tyeq_liftT *) presup_auto.
  - (* tyeq_prop_collapse *) presup_auto.
  - (* tyeq_pi *) presup_auto.
  - (* tyeq_sig *) presup_auto.
  - (* tyeq_sum *) presup_auto.
  - (* tyeq_id *) presup_auto.
  - (* tyeq_closed *) presup_auto.
  - (* tyeq_flat *) presup_auto.
  - (* tyeq_sharp *) presup_auto.
  - (* tyeq_fall *) presup_auto.
  - (* tyeq_exists *) presup_auto.
  - (* tyeq_param *) presup_auto.
  - (* tyeq_st_open *) presup_auto.
  - (* tyeq_st_flat *) presup_auto.
  - (* tyeq_st_sharp *) presup_auto.
  - (* tyeq_st_fall *) presup_auto.
  - (* tyeq_st_exists *) presup_auto.
  - (* tyeq_param_irr *) presup_auto.
  - (* eq_refl' *) presup_auto.
  - (* eq_sym *) presup_auto.
  - (* eq_trans *) presup_auto.
  - (* eq_conv *) presup_auto.
  - (* eq_wk *) presup_auto.
  - (* eq_wkr *) presup_auto.
  - (* eq_discharge *) presup_auto.
  - (* eq_cumulT *) presup_auto.
  - (* eq_liftT *) presup_auto.
  - (* eq_lowerT *) presup_auto.
  - (* eq_structural *) presup_auto.
  - (* eq_contracted_sharp *) presup_auto.
  - (* prop_irr *) presup_auto.
  - (* pi_beta *) presup_auto.
  - (* pi_eta *) presup_auto.
  - (* J_beta *) presup_with rhs_J_beta.
  - (* J_beta_refl *) presup_with rhs_J_beta_refl.
  - (* H_beta *) presup_with rhs_H_beta.
  - (* open_beta *) presup_auto.
  - (* open_eta *) presup_auto.
  - (* closed_beta *) presup_with rhs_closed_beta.
  - (* fall_beta *) presup_auto.
  - (* fall_eta *) presup_auto.
  - (* fall_irr *) presup_with rhs_fall_irr.
  - (* cong_pi *) presup_with rhs_cong_pi.
  - (* cong_app *) presup_with rhs_cong_app.
  - (* cong_id *) presup_with rhs_cong_id.
  - (* cong_lam *) presup_with rhs_cong_lam.
  - (* cong_exfalso *) presup_auto.
  - (* cong_refl *) presup_with rhs_cong_refl.
  - (* cong_J *) presup_with rhs_cong_J.
  - (* cong_H *) presup_with rhs_cong_H.
  - (* cong_open *) presup_auto.
  - (* cong_box *) presup_auto.
  - (* cong_unbox *) presup_auto.
  - (* cong_closed *) presup_auto.
  - (* cong_cbox *) presup_auto.
  - (* cong_letbox *) presup_with rhs_cong_letbox.
  - (* cong_fall *) presup_with rhs_cong_fall.
  - (* cong_Lam *) presup_with rhs_cong_Lam.
  - (* cong_inst *) presup_with rhs_cong_inst.
  - (* unitT_eta *) presup_auto.
  - (* sig_beta1 *) presup_auto.
  - (* sig_beta2 *) presup_with lhs_sig_beta2.
  - (* sig_eta *) presup_auto.
  - (* sum_beta_inl *) presup_with rhs_sum_beta_inl.
  - (* sum_beta_inr *) presup_with rhs_sum_beta_inr.
  - (* cong_sig *) presup_with rhs_cong_sig.
  - (* cong_pair *) presup_with rhs_cong_pair.
  - (* cong_fst *) presup_auto.
  - (* cong_snd *) presup_with rhs_cong_snd.
  - (* cong_sum *) presup_auto.
  - (* cong_inl *) presup_auto.
  - (* cong_inr *) presup_auto.
  - (* cong_case *) presup_with rhs_cong_case.
  - (* flat_beta *) presup_with flat_beta_rhs.
  - (* sharp_beta *) presup_with lhs_sharp_beta.
  - (* sharp_eta *) presup_with rhs_sharp_eta.
  - (* cong_flat *) presup_auto.
  - (* cong_fint *) presup_auto.
  - (* cong_flet *) presup_with rhs_cong_flet.
  - (* cong_sharp *) presup_auto.
  - (* cong_sint *) presup_auto.
  - (* cong_sel *) presup_auto.
  - (* coe_irr *) presup_with rhs_coe_irr.
  - (* cong_coe *) presup_with rhs_cong_coe.
  - (* exists_beta *) presup_with rhs_exists_beta.
  - (* exists_irr *) presup_with rhs_exists_irr.
  - (* cong_exists *) presup_with rhs_cong_exists.
  - (* cong_pack *) presup_with rhs_cong_pack.
  - (* cong_unpack *) presup_with rhs_cong_unpack.
  - (* st_unbox *) presup_auto.
  - (* st_sel *) presup_auto.
  - (* st_inst *) presup_auto.
  - (* st_fint *) presup_auto.
  - (* st_pack *) presup_auto.
  - (* param_beta *) presup_auto.
  - (* cong_param *) presup_auto.
  - (* cong_plam *) presup_with rhs_cong_plam.
  - (* cong_papp *) presup_auto.
  - (* eq_subst *) presup_auto.
  - (* eq_csubst *) presup_auto.
Qed.

Theorem presupposition :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> True) /\
  (forall G t A k, typ G t A k -> isty G A k) /\
  (forall G A B k, tyeq G A B k -> isty G A k /\ isty G B k) /\
  (forall G a b A k, tmeq G a b A k -> typ G a A k /\ typ G b A k).
Proof.
  destruct presupposition_gen as (Hw & Hi & Ht & HE & Hm).
  split; [exact Hw | split; [exact Hi | split; [exact Ht | split; [exact HE |]]]].
  intros G a b A k H. destruct (Hm _ _ _ _ _ H) as (Ha & Hb & _). split; assumption.
Qed.

(** ** Corollaries *)

Lemma typ_isty G t A k : typ G t A k -> isty G A k.
Proof. exact (proj1 (proj2 (proj2 presupposition)) G t A k). Qed.

Lemma tyeq_isty_l G A B k : tyeq G A B k -> isty G A k.
Proof. intros H. exact (proj1 (proj1 (proj2 (proj2 (proj2 presupposition))) _ _ _ _ H)). Qed.

Lemma tyeq_isty_r G A B k : tyeq G A B k -> isty G B k.
Proof. intros H. exact (proj2 (proj1 (proj2 (proj2 (proj2 presupposition))) _ _ _ _ H)). Qed.

Lemma tmeq_typ_l G a b A k : tmeq G a b A k -> typ G a A k.
Proof. intros H. exact (proj1 (proj2 (proj2 (proj2 (proj2 presupposition))) _ _ _ _ _ H)). Qed.

Lemma tmeq_typ_r G a b A k : tmeq G a b A k -> typ G b A k.
Proof. intros H. exact (proj2 (proj2 (proj2 (proj2 (proj2 presupposition))) _ _ _ _ _ H)). Qed.

Lemma tmeq_isty G a b A k : tmeq G a b A k -> isty G A k.
Proof. intros H. exact (typ_isty _ _ _ _ (tmeq_typ_l _ _ _ _ _ H)). Qed.

(** *** Congruence of instances of an [H] motive *)

Lemma Hid_ok G A k : isty (elock Mflat :: G) A k ->
  (forall y z, typ (elock Mflat :: G) y A k -> typ (elock Mflat :: G) z A k -> isty G (Hid k A y z) (kT (lvl k))) /\
  (forall y y' z z', tmeq (elock Mflat :: G) y y' A k -> tmeq (elock Mflat :: G) z z' A k ->
     tyeq G (Hid k A y z) (Hid k A y' z') (kT (lvl k))).
Proof.
  intros HA.
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code, HA).
  assert (HFO : isty G (tflat k (topen k A)) k) by (apply decode, ty_flatform, isty_code, HO).
  pose proof (fun y (Hy : typ (elock Mflat :: G) y A k) => ty_fint _ _ _ _ HO (ty_box _ _ _ _ (ty_wkr _ _ _ _ Hy))) as Tb.
  assert (HI : forall y z, typ (elock Mflat :: G) y A k -> typ (elock Mflat :: G) z A k -> isty G (Hid k A y z) (kT (lvl k)))
    by (intros y z Hy Hz; apply decode, ty_idform; [apply isty_code, HFO | apply Tb, Hy | apply Tb, Hz]).
  split; [exact HI|]. intros y y' z z' Ey Ez.
  apply tyeq_id; [apply tyeq_refl, HFO | | | apply HI; [exact (tmeq_typ_l _ _ _ _ _ Ey) | exact (tmeq_typ_l _ _ _ _ _ Ez)]
                  | apply HI; [exact (tmeq_typ_r _ _ _ _ _ Ey) | exact (tmeq_typ_r _ _ _ _ _ Ez)]];
    apply cong_fint; [exact HO | apply cong_box, eq_wkr; assumption | exact HO | apply cong_box, eq_wkr; assumption].
Qed.

Lemma instH_full_cong G A k a C C' kC b b' e e' :
  isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> isty (Hctx G A k a) C' kC ->
  tyeq (Hctx G A k a) C C' kC -> tmeq (elock Mflat :: G) b b' A k -> tmeq G e e' (Hid k A a b) (kT (lvl k)) ->
  tyeq G (inst2 C b e) (inst2 C' b' e') kC.
Proof.
  intros HA Ha HC' EC Ebb Eee.
  pose proof (tmeq_typ_l _ _ _ _ _ Ebb) as Hb. pose proof (tmeq_typ_r _ _ _ _ _ Ebb) as Hb'.
  pose proof (tmeq_typ_l _ _ _ _ _ Eee) as He. pose proof (tmeq_typ_r _ _ _ _ _ Eee) as He'.
  destruct (Hid_ok _ _ _ HA) as [_ EH].
  pose proof (EH _ _ _ _ (eq_refl' _ _ _ _ Ha) Ebb) as Ebb'.
  exact (tyeq_trans _ _ _ _ _ (tyeq_instH _ _ _ _ _ _ _ _ _ EC Hb He)
           (instH_cong _ _ _ _ _ _ _ _ _ _ HA Ha HC' Hb Hb' Ebb He (ty_conv _ _ _ _ _ He' Ebb') Eee)).
Qed.

Lemma instH_base_cong G A k a a' C C' kC :
  isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> tmeq (elock Mflat :: G) a a' A k ->
  isty (Hctx G A k a) C' kC -> tyeq (Hctx G A k a) C C' kC ->
  tyeq G (inst2 C a (trefl k (tfint (tbox a)))) (inst2 C' a' (trefl k (tfint (tbox a')))) kC.
Proof.
  intros HA Ha Eaa HC' EC. apply (instH_full_cong _ _ _ _ _ _ _ _ _ _ _ HA Ha HC' EC Eaa).
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code, HA).
  assert (HFO : isty G (tflat k (topen k A)) k) by (apply decode, ty_flatform, isty_code, HO).
  exact (cong_refl _ _ _ _ _ HFO (cong_fint _ _ _ _ _ HO (cong_box _ _ _ _ _ (eq_wkr _ _ _ _ _ Eaa)))).
Qed.

Lemma Hid_tyeq G A A' a a' b b' k : isty (elock Mflat :: G) A k -> isty (elock Mflat :: G) A' k ->
  tyeq (elock Mflat :: G) A A' k -> tmeq (elock Mflat :: G) a a' A k -> tmeq (elock Mflat :: G) b b' A k ->
  tyeq G (Hid k A a b) (Hid k A' a' b') (kT (lvl k)).
Proof.
  intros HA HA' EA Ea Eb.
  destruct (Hid_ok _ _ _ HA) as [HI EH]. destruct (Hid_ok _ _ _ HA') as [HI' _].
  eapply tyeq_trans; [exact (EH _ _ _ _ Ea Eb)|].
  assert (HO : isty (elock Mflat :: G) (topen k A) k) by (apply decode, ty_openform, ty_wkr, isty_code, HA).
  assert (HO' : isty (elock Mflat :: G) (topen k A') k) by (apply decode, ty_openform, ty_wkr, isty_code, HA').
  pose proof (tmeq_typ_r _ _ _ _ _ Ea) as Ta'. pose proof (tmeq_typ_r _ _ _ _ _ Eb) as Tb'.
  unfold Hid. apply tyeq_id; [| | | apply HI; assumption | apply HI'; exact (ty_conv _ _ _ _ _ Ta' EA) || idtac].
  - apply tyeq_flat; [| apply decode, ty_flatform, isty_code, HO | apply decode, ty_flatform, isty_code, HO'].
    apply tyeq_decode, cong_open; [apply ty_wkr, isty_code, HA | apply ty_wkr, isty_code, HA' | apply tyeq_wkr, EA].
  - apply eq_refl', ty_fint; [exact HO | apply ty_box, ty_wkr, Ta'].
  - apply eq_refl', ty_fint; [exact HO | apply ty_box, ty_wkr, Tb'].
  - exact (ty_conv _ _ _ _ _ Tb' EA).
Qed.
