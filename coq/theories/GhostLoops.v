(** * Loops in the universe are killed by proposition-only dependence.

    The ghost extension identifies relevant codes that differ only in
    propositions ([ℙ] is a ghost universe, so [Ghost-Irr] equates prop
    codes under [¶ₑ], and [Decode-Eq-Erased] compares types there). This
    file derives, in the deep embedding, the judgemental equality behind
    the counterexample to conservativity over MLTT + SProp + funext
    (notes/conservative-model.md §24).

    Let [K y := ‖y‖ → 𝟏] ([‖y‖ = ●y], a proposition), a code in [𝕋₀] that
    depends on [y : 𝕋₀] only through a proposition. In the context
    [X : 𝕋₀, p : Id(𝕋₀, X, X)], let

    - [apK := J_{x y q. Id(𝕋₀, K x, K y)}(z. refl (K z), X, X, p)], the
      action of [K] on the loop [p];
    - [cK := J_{x y q. Id(𝕋₀, K x, K x)}(z. refl (K z), X, X, p)], the same
      eliminator with a motive that ignores [y].

    Both have type [Id(𝕋₀, K X, K X)], and SepTT derives [apK ≡ cK]. Under
    [¶] the two motives are equal types: under [¶ₑ] the codes [‖y‖] and
    [‖x‖] are equal by [Ghost-Irr], hence [K y ≡ K x]. [Eq-Contracted]
    moves the equation out of the phase. Since [cK] is propositionally
    [refl] (by [J]), SepTT proves [Id(Id(𝕋₀, K X, K X), apK, refl)]: every
    loop is sent to [refl] by [K]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Ltac lkJ := unfold Jctx; lk.

Lemma wf_ext G A k : wf G -> typ G A (tsort k) (usort k) -> wf (evar A k :: G).
Proof. intros. eapply wf_var; [eassumption|]. now apply decode. Qed.

(** ** The universe [𝕋₀] and the code [K] *)

Definition U0 : tm := tsort (kT 0).
Definition kU : kind := kT 1.

Definition K (y : tm) : tm := tpi kP (kT 0) (tclosed Pc (kT 0) y) tunitT.

Lemma ty_U0 G : wf G -> typ G U0 (tsort kU) (usort kU).
Proof. now apply ty_typeform. Qed.

Lemma isty_U0 G : wf G -> isty G U0 kU.
Proof. intros. apply decode. now apply ty_U0. Qed.

Lemma ty_trunc G y : typ G y U0 kU -> typ G (tclosed Pc (kT 0) y) (tsort kP) (usort kP).
Proof. intros Hy. exact (ty_closedform G Pc y (kT 0) Hy). Qed.

Lemma ty_K G y : wf G -> typ G y U0 kU -> typ G (K y) U0 kU.
Proof.
  intros HG Hy. unfold K, U0, kU.
  change (typ G (tpi kP (kT 0) (tclosed Pc (kT 0) y) tunitT) (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply ty_piform; [exact (ty_trunc G y Hy)|].
  apply ty_unitTform. apply wf_ext; [exact HG | exact (ty_trunc G y Hy)].
Qed.

(** Under [¶ₑ], [K x ≡ K y] for any two codes. *)
Lemma K_eq_erased G x y : wf G -> haspred G Pe -> typ G x U0 kU -> typ G y U0 kU ->
  tmeq G (K x) (K y) U0 kU.
Proof.
  intros HG He Hx Hy. unfold K, U0, kU.
  change (tmeq G (tpi kP (kT 0) (tclosed Pc (kT 0) x) tunitT) (tpi kP (kT 0) (tclosed Pc (kT 0) y) tunitT)
            (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply cong_pi.
  - change (tmeq G (tclosed Pc (kT 0) x) (tclosed Pc (kT 0) y) (tsort kP) (kG 0)).
    apply ghost_irr; [exact He | | exact (ty_trunc G x Hx) | exact (ty_trunc G y Hy)].
    apply decode. exact (ty_propform G HG).
  - apply eq_refl'. apply ty_unitTform. apply wf_ext; [exact HG | exact (ty_trunc G x Hx)].
Qed.

(** ** The context [X : 𝕋₀, p : Id(𝕋₀, X, X)] *)

Definition Lp : tm := tid kU U0 (tvar 0) (tvar 0).
Definition G0 : ctx := [evar Lp kU; evar U0 kU].

Lemma wf_X : wf [evar U0 kU].
Proof. apply wf_ext; [constructor | exact (ty_U0 _ wf_nil)]. Qed.

Lemma ty_X1 : typ [evar U0 kU] (tvar 0) U0 kU.
Proof. apply ty_var; [exact wf_X | lk]. Qed.

Lemma wf_G0 : wf G0.
Proof.
  apply wf_ext; [exact wf_X|]. unfold Lp.
  change (typ [evar U0 kU] (tid kU U0 (tvar 0) (tvar 0)) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
  apply ty_idform; [exact (ty_U0 _ wf_X) | exact ty_X1 | exact ty_X1].
Qed.

(** ** The two motives and the refl-branch *)

Definition Bap : tm := tid kU U0 (K (tvar 2)) (K (tvar 1)).
Definition Bcst : tm := tid kU U0 (K (tvar 2)) (K (tvar 2)).
Definition dK : tm := trefl kU (K (tvar 0)).

Definition apK : tm := tJ kU kU U0 Bap dK (tvar 1) (tvar 1) (tvar 0).
Definition cK : tm := tJ kU kU U0 Bcst dK (tvar 1) (tvar 1) (tvar 0).

Definition LK : tm := tid kU U0 (K (tvar 1)) (K (tvar 1)).

Lemma wf_Jctx G A k : wf G -> typ G A (tsort k) (usort k) -> wf (Jctx G A k).
Proof.
  intros HG HA. unfold Jctx.
  assert (H1 : wf (evar A k :: G)) by (eapply wf_ext; eauto).
  assert (HA1 : typ (evar A k :: G) (wk A) (tsort k) (usort k)).
  { exact (ty_wk _ A (tsort k) (usort k) A k HA (decode _ _ _ HA)). }
  assert (H2 : wf (evar (wk A) k :: evar A k :: G)) by (eapply wf_ext; eauto).
  apply wf_ext with (k := kT (lvl k)); [exact H2|].
  apply ty_idform.
  - exact (ty_wk _ (wk A) (tsort k) (usort k) (wk A) k HA1 (decode _ _ _ HA1)).
  - apply ty_var; [exact H2 | lkJ].
  - apply ty_var; [exact H2 | lkJ].
Qed.

Section InContext.
  Variable G : ctx.
  Hypothesis HG : wf G.

  Let HJ : wf (Jctx G U0 kU) := wf_Jctx G U0 kU HG (ty_U0 G HG).
  Let HZ : wf (evar U0 kU :: G) := wf_ext G U0 kU HG (ty_U0 G HG).

  Lemma ty_x : typ (Jctx G U0 kU) (tvar 2) U0 kU.
  Proof. apply ty_var; [exact HJ | lkJ]. Qed.

  Lemma ty_y : typ (Jctx G U0 kU) (tvar 1) U0 kU.
  Proof. apply ty_var; [exact HJ | lkJ]. Qed.

  Lemma ty_Bap : typ (Jctx G U0 kU) Bap (tsort kU) (usort kU).
  Proof.
    unfold Bap. change (typ (Jctx G U0 kU) (tid kU U0 (K (tvar 2)) (K (tvar 1))) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
    apply ty_idform; [exact (ty_U0 _ HJ) | exact (ty_K _ _ HJ ty_x) | exact (ty_K _ _ HJ ty_y)].
  Qed.

  Lemma ty_Bcst : typ (Jctx G U0 kU) Bcst (tsort kU) (usort kU).
  Proof.
    unfold Bcst. change (typ (Jctx G U0 kU) (tid kU U0 (K (tvar 2)) (K (tvar 2))) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
    apply ty_idform; [exact (ty_U0 _ HJ) | exact (ty_K _ _ HJ ty_x) | exact (ty_K _ _ HJ ty_x)].
  Qed.

  Lemma ty_dK B : reflinst kU B = tid kU U0 (K (tvar 0)) (K (tvar 0)) ->
    typ (evar U0 kU :: G) dK (reflinst kU B) kU.
  Proof.
    intros ->. unfold dK.
    change (typ (evar U0 kU :: G) (trefl kU (K (tvar 0))) (tid kU U0 (K (tvar 0)) (K (tvar 0))) (kT (lvl kU))).
    apply ty_refl; [apply decode; exact (ty_U0 _ HZ) |].
    apply ty_K; [exact HZ | apply ty_var; [exact HZ | lk]].
  Qed.

  Lemma reflinst_Bap : reflinst kU Bap = tid kU U0 (K (tvar 0)) (K (tvar 0)).
  Proof. reflexivity. Qed.

  Lemma reflinst_Bcst : reflinst kU Bcst = tid kU U0 (K (tvar 0)) (K (tvar 0)).
  Proof. reflexivity. Qed.

  (** Under [¶], the two motives are equal types. *)
  Lemma motives_eq : haspred G Pc -> tyeq (Jctx G U0 kU) Bap Bcst kU.
  Proof.
    intros Hc. apply tyeq_decode_erased.
    - unfold Jctx. repeat apply hp_var. exact Hc.
    - assert (HE : wf (erestr Pe :: Jctx G U0 kU)) by now apply wf_restr.
      assert (Hx : typ (erestr Pe :: Jctx G U0 kU) (tvar 2) U0 kU) by (apply ty_var; [exact HE | lkJ]).
      assert (Hy : typ (erestr Pe :: Jctx G U0 kU) (tvar 1) U0 kU) by (apply ty_var; [exact HE | lkJ]).
      unfold Bap, Bcst.
      change (tmeq (erestr Pe :: Jctx G U0 kU) (tid kU U0 (K (tvar 2)) (K (tvar 1)))
                (tid kU U0 (K (tvar 2)) (K (tvar 2))) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
      apply cong_id.
      + apply eq_refl'. exact (ty_U0 _ HE).
      + apply eq_refl'. exact (ty_K _ _ HE Hx).
      + apply K_eq_erased; [exact HE | constructor | exact Hy | exact Hx].
  Qed.
End InContext.

(** ** The main lemma *)

Lemma ty_X : typ G0 (tvar 1) U0 kU.
Proof. apply ty_var; [exact wf_G0 | unfold G0; lk]. Qed.

Lemma ty_p : typ G0 (tvar 0) (tid kU U0 (tvar 1) (tvar 1)) (kT (lvl kU)).
Proof. apply ty_var; [exact wf_G0 | unfold G0, Lp; lk]. Qed.

Lemma ty_JK G B : wf G -> typ G (tvar 1) U0 kU -> typ G (tvar 0) (tid kU U0 (tvar 1) (tvar 1)) (kT (lvl kU)) ->
  typ (Jctx G U0 kU) B (tsort kU) (usort kU) ->
  reflinst kU B = tid kU U0 (K (tvar 0)) (K (tvar 0)) ->
  typ G (tJ kU kU U0 B dK (tvar 1) (tvar 1) (tvar 0)) (inst3 B (tvar 1) (tvar 1) (tvar 0)) kU.
Proof.
  intros HG HX Hp HB Hr. apply ty_J.
  - apply decode. exact (ty_U0 _ HG).
  - apply decode. exact HB.
  - exact (ty_dK G HG B Hr).
  - exact HX.
  - exact HX.
  - exact Hp.
Qed.

Lemma ty_apK : typ G0 apK LK kU.
Proof.
  exact (ty_JK G0 Bap wf_G0 ty_X ty_p (ty_Bap G0 wf_G0) (reflinst_Bap)).
Qed.

Lemma ty_cK : typ G0 cK LK kU.
Proof.
  exact (ty_JK G0 Bcst wf_G0 ty_X ty_p (ty_Bcst G0 wf_G0) (reflinst_Bcst)).
Qed.

(** [apK ≡ cK : Id(𝕋₀, K X, K X)]. *)
Theorem apK_eq_cK : tmeq G0 apK cK LK kU.
Proof.
  apply eq_contracted_adm; [exact ty_apK | exact ty_cK |].
  set (GC := erestr Pc :: G0).
  assert (HC : wf GC) by (apply wf_restr; exact wf_G0).
  assert (HXc : typ GC (tvar 1) U0 kU) by (apply ty_var; [exact HC | unfold GC, G0; lk]).
  assert (Hpc : typ GC (tvar 0) (tid kU U0 (tvar 1) (tvar 1)) (kT (lvl kU))) by
    (apply ty_var; [exact HC | unfold GC, G0, Lp; lk]).
  change LK with (inst3 Bap (tvar 1) (tvar 1) (tvar 0)).
  unfold apK, cK. apply cong_J.
  - apply tyeq_refl. apply decode. exact (ty_U0 _ HC).
  - apply motives_eq; [exact HC | constructor].
  - apply eq_refl'. exact (ty_dK GC HC Bap reflinst_Bap).
  - apply eq_refl'. exact HXc.
  - apply eq_refl'. exact HXc.
  - apply eq_refl'. exact Hpc.
Qed.

(** ** K for the ghost universe [ℙ]

    The same argument with the motive [Id(ℙ, x, y)]: under [¶ₑ], [x ≡ y]
    by [Ghost-Irr], so [J_{x y q. Id(ℙ, x, y)}(refl, P, P, p)] (which is
    propositionally [p]) is judgementally equal to
    [J_{x y q. Id(ℙ, x, x)}(refl, P, P, p)] (propositionally [refl]).
    So SepTT proves that [ℙ] is a set. *)

Definition PP : tm := tsort kP.
Definition kPP : kind := kG 0.

Definition Lq : tm := tid kPP PP (tvar 0) (tvar 0).
Definition H0 : ctx := [evar Lq (kT 0); evar PP kPP].

Lemma ty_PP G : wf G -> typ G PP (tsort kPP) (usort kPP).
Proof. now apply ty_propform. Qed.

Lemma wf_P1 : wf [evar PP kPP].
Proof. apply wf_ext; [constructor | exact (ty_PP _ wf_nil)]. Qed.

Lemma wf_H0 : wf H0.
Proof.
  apply wf_ext; [exact wf_P1|]. unfold Lq.
  change (typ [evar PP kPP] (tid kPP PP (tvar 0) (tvar 0)) (tsort (kT (lvl kPP))) (usort (kT (lvl kPP)))).
  apply ty_idform; [exact (ty_PP _ wf_P1) | |]; apply ty_var; (exact wf_P1 || lk).
Qed.

Definition Bid : tm := tid kPP PP (tvar 2) (tvar 1).
Definition Bdiag : tm := tid kPP PP (tvar 2) (tvar 2).
Definition dP : tm := trefl kPP (tvar 0).

Definition jP : tm := tJ kPP (kT 0) PP Bid dP (tvar 1) (tvar 1) (tvar 0).
Definition cP : tm := tJ kPP (kT 0) PP Bdiag dP (tvar 1) (tvar 1) (tvar 0).
Definition LP : tm := tid kPP PP (tvar 1) (tvar 1).

Lemma ty_JP G B : wf G -> typ G (tvar 1) PP kPP -> typ G (tvar 0) (tid kPP PP (tvar 1) (tvar 1)) (kT 0) ->
  typ (Jctx G PP kPP) B (tsort (kT 0)) (usort (kT 0)) ->
  reflinst kPP B = tid kPP PP (tvar 0) (tvar 0) ->
  typ G (tJ kPP (kT 0) PP B dP (tvar 1) (tvar 1) (tvar 0)) (inst3 B (tvar 1) (tvar 1) (tvar 0)) (kT 0).
Proof.
  intros HG HX Hp HB Hr. assert (HZ : wf (evar PP kPP :: G)) by (apply wf_ext; [exact HG | exact (ty_PP _ HG)]).
  apply ty_J.
  - apply decode. exact (ty_PP _ HG).
  - apply decode. exact HB.
  - rewrite Hr. unfold dP.
    change (typ (evar PP kPP :: G) (trefl kPP (tvar 0)) (tid kPP PP (tvar 0) (tvar 0)) (kT (lvl kPP))).
    apply ty_refl; [apply decode; exact (ty_PP _ HZ) | apply ty_var; [exact HZ | lk]].
  - exact HX.
  - exact HX.
  - exact Hp.
Qed.

Lemma ty_Bid G : wf G -> typ (Jctx G PP kPP) Bid (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_Jctx G PP kPP HG (ty_PP G HG)) as HJ. unfold Bid.
  change (typ (Jctx G PP kPP) (tid kPP PP (tvar 2) (tvar 1)) (tsort (kT (lvl kPP))) (usort (kT (lvl kPP)))).
  apply ty_idform; [exact (ty_PP _ HJ) | |]; apply ty_var; (exact HJ || lkJ).
Qed.

Lemma ty_Bdiag G : wf G -> typ (Jctx G PP kPP) Bdiag (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_Jctx G PP kPP HG (ty_PP G HG)) as HJ. unfold Bdiag.
  change (typ (Jctx G PP kPP) (tid kPP PP (tvar 2) (tvar 2)) (tsort (kT (lvl kPP))) (usort (kT (lvl kPP)))).
  apply ty_idform; [exact (ty_PP _ HJ) | |]; apply ty_var; (exact HJ || lkJ).
Qed.

Lemma ty_P1 : typ H0 (tvar 1) PP kPP.
Proof. apply ty_var; [exact wf_H0 | unfold H0; lk]. Qed.

Lemma ty_q : typ H0 (tvar 0) (tid kPP PP (tvar 1) (tvar 1)) (kT 0).
Proof. apply ty_var; [exact wf_H0 | unfold H0, Lq; lk]. Qed.

Theorem jP_eq_cP : tmeq H0 jP cP LP (kT 0).
Proof.
  assert (Hj : typ H0 jP LP (kT 0)) by exact (ty_JP H0 Bid wf_H0 ty_P1 ty_q (ty_Bid H0 wf_H0) eq_refl).
  assert (Hc : typ H0 cP LP (kT 0)) by exact (ty_JP H0 Bdiag wf_H0 ty_P1 ty_q (ty_Bdiag H0 wf_H0) eq_refl).
  apply eq_contracted_adm; [exact Hj | exact Hc |].
  set (GC := erestr Pc :: H0).
  assert (HC : wf GC) by (apply wf_restr; exact wf_H0).
  pose proof (wf_Jctx GC PP kPP HC (ty_PP GC HC)) as HJ.
  assert (HXc : typ GC (tvar 1) PP kPP) by (apply ty_var; [exact HC | unfold GC, H0; lk]).
  assert (Hpc : typ GC (tvar 0) (tid kPP PP (tvar 1) (tvar 1)) (kT 0)) by
    (apply ty_var; [exact HC | unfold GC, H0, Lq; lk]).
  assert (HZ : wf (evar PP kPP :: GC)) by (apply wf_ext; [exact HC | exact (ty_PP _ HC)]).
  change LP with (inst3 Bid (tvar 1) (tvar 1) (tvar 0)).
  unfold jP, cP. apply cong_J.
  - apply tyeq_refl. apply decode. exact (ty_PP _ HC).
  - apply tyeq_decode_erased.
    + unfold Jctx. repeat apply hp_var. constructor.
    + assert (HE : wf (erestr Pe :: Jctx GC PP kPP)) by now apply wf_restr.
      assert (Hx : typ (erestr Pe :: Jctx GC PP kPP) (tvar 2) PP kPP) by (apply ty_var; [exact HE | lkJ]).
      assert (Hy : typ (erestr Pe :: Jctx GC PP kPP) (tvar 1) PP kPP) by (apply ty_var; [exact HE | lkJ]).
      unfold Bid, Bdiag.
      change (tmeq (erestr Pe :: Jctx GC PP kPP) (tid kPP PP (tvar 2) (tvar 1)) (tid kPP PP (tvar 2) (tvar 2))
                (tsort (kT (lvl kPP))) (usort (kT (lvl kPP)))).
      apply cong_id; [apply eq_refl'; exact (ty_PP _ HE) | apply eq_refl'; exact Hx |].
      apply ghost_irr; [constructor | apply decode; exact (ty_PP _ HE) | exact Hy | exact Hx].
  - apply eq_refl'. unfold dP.
    change (typ (evar PP kPP :: GC) (trefl kPP (tvar 0)) (tid kPP PP (tvar 0) (tvar 0)) (kT (lvl kPP))).
    apply ty_refl; [apply decode; exact (ty_PP _ HZ) | apply ty_var; [exact HZ | lk]].
  - apply eq_refl'. exact HXc.
  - apply eq_refl'. exact HXc.
  - apply eq_refl'. exact Hpc.
Qed.

(** ** The same consequence through [coe]

    The family [P k := Id(𝕋₀, K X, K k)] is shape-constant: under [🔒♯, ¶]
    its instances are equal types, since their codes agree under [¶ₑ]. So
    [coe_P(X, X, p, refl)] is defined for the loop [p], and by [coe-Irr]
    and [Eq-Contracted] it is judgementally [refl]. By [J], coercion agrees
    with transport along any path, and transport of [refl] in [P] along
    [p] is [ap_K p]; so again [ap_K p = refl]. This route uses no [J]
    motive: the identification comes from comparing the relevant
    arguments [K k] of the type [Id(𝕋₀, K X, K k)] under [¶ₑ]. *)

Definition Pfam : tm := tid kU U0 (K (tvar 2)) (K (tvar 0)).
Definition rK : tm := trefl kU (K (tvar 1)).
Definition coeK : tm := tcoe kU kU U0 Pfam (tvar 1) (tvar 1) (tvar 0) rK.

(** The constancy premise, in any context [Δ := Pc :: ♯ :: k' :: k :: Γ]
    where [X] is variable 3. *)
Lemma Pfam_cst D : wf D -> haspred D Pc -> typ D (tvar 3) U0 kU -> typ D (tvar 1) U0 kU -> typ D (tvar 0) U0 kU ->
  tyeq D (tid kU U0 (K (tvar 3)) (K (tvar 1))) (tid kU U0 (K (tvar 3)) (K (tvar 0))) kU.
Proof.
  intros HD Hc H3 H1 H0. apply tyeq_decode_erased; [exact Hc|].
  assert (HE : wf (erestr Pe :: D)) by now apply wf_restr.
  change (tmeq (erestr Pe :: D) (tid kU U0 (K (tvar 3)) (K (tvar 1)))
            (tid kU U0 (K (tvar 3)) (K (tvar 0))) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
  apply cong_id; [apply eq_refl'; exact (ty_U0 _ HE) | |].
  - apply eq_refl'. apply ty_K; [exact HE | now apply ty_wkr].
  - apply K_eq_erased; [exact HE | constructor | now apply ty_wkr | now apply ty_wkr].
Qed.

Section Coe.
  Variable G : ctx.
  Hypothesis HG : wf G.
  Hypothesis HX : typ G (tvar 1) U0 kU.
  Hypothesis Hp : typ G (tvar 0) (tid kU U0 (tvar 1) (tvar 1)) (kT (lvl kU)).

  Let HZ : wf (evar U0 kU :: G) := wf_ext G U0 kU HG (ty_U0 G HG).

  Lemma isty_Pfam : isty (evar U0 kU :: G) Pfam kU.
  Proof.
    apply decode. unfold Pfam.
    change (typ (evar U0 kU :: G) (tid kU U0 (K (tvar 2)) (K (tvar 0))) (tsort (kT (lvl kU))) (usort (kT (lvl kU)))).
    apply ty_idform; [exact (ty_U0 _ HZ) | |]; apply ty_K; try exact HZ.
    - change (tvar 2) with (wk (tvar 1)). change U0 with (wk U0). apply ty_wk; [exact HX | apply decode; exact (ty_U0 _ HG)].
    - apply ty_var; [exact HZ | lk].
  Qed.

  Lemma Pfam_cst_G :
    tyeq (erestr Pc :: elock Msharp :: evar (wk U0) kU :: evar U0 kU :: G) (wk Pfam) (ren (upr S) Pfam) kU.
  Proof.
    set (D := erestr Pc :: elock Msharp :: evar (wk U0) kU :: evar U0 kU :: G).
    assert (H2 : wf (evar (wk U0) kU :: evar U0 kU :: G)) by (apply wf_ext; [exact HZ | exact (ty_U0 _ HZ)]).
    assert (HD : wf D) by (apply wf_restr; apply wf_lock; exact H2).
    assert (HX3 : typ D (tvar 3) U0 kU).
    { apply ty_wkr. apply typ_sharp_in. change (tvar 3) with (wk (wk (tvar 1))). change U0 with (wk (wk U0)).
      apply ty_wk; [| apply decode; exact (ty_U0 _ HZ)].
      apply ty_wk; [exact HX | apply decode; exact (ty_U0 _ HG)]. }
    exact (Pfam_cst D HD (hp_here _ _) HX3 ltac:(apply ty_var; [exact HD | unfold D; lk])
             ltac:(apply ty_var; [exact HD | unfold D; lk])).
  Qed.

  Lemma ty_rK : typ G rK (inst1 Pfam (tvar 1)) kU.
  Proof.
    change (typ G (trefl kU (K (tvar 1))) (tid kU U0 (K (tvar 1)) (K (tvar 1))) (kT (lvl kU))).
    apply ty_refl; [apply decode; exact (ty_U0 _ HG) | exact (ty_K _ _ HG HX)].
  Qed.

  Lemma ty_coeK : typ G coeK LK kU.
  Proof.
    change LK with (inst1 Pfam (tvar 1)). unfold coeK.
    apply ty_coe; [apply decode; exact (ty_U0 _ HG) | exact isty_Pfam | exact Pfam_cst_G
                  | exact HX | exact HX | exact Hp | exact ty_rK].
  Qed.
End Coe.

(** [coe_P(X, X, p, refl) ≡ refl : Id(𝕋₀, K X, K X)]. *)
Theorem coeK_eq_refl : tmeq G0 coeK rK LK kU.
Proof.
  assert (HC : wf (erestr Pc :: G0)) by (apply wf_restr; exact wf_G0).
  assert (HXc : typ (erestr Pc :: G0) (tvar 1) U0 kU) by (apply ty_wkr; exact ty_X).
  assert (Hpc : typ (erestr Pc :: G0) (tvar 0) (tid kU U0 (tvar 1) (tvar 1)) (kT (lvl kU))) by (apply ty_wkr; exact ty_p).
  apply eq_contracted_adm; [exact (ty_coeK G0 wf_G0 ty_X ty_p) | exact (ty_rK G0 wf_G0 ty_X) |].
  change LK with (inst1 Pfam (tvar 1)). unfold coeK.
  apply coe_irr_adm; [constructor | apply decode; exact (ty_U0 _ HC) | exact (isty_Pfam _ HC HXc)
                     | exact (Pfam_cst_G _ HC HXc) | exact HXc | exact HXc | exact Hpc | exact (ty_rK _ HC HXc)].
Qed.
