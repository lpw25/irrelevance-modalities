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
    loop is sent to [refl] by [K].

    The last section runs the argument for [ℙ] at an arbitrary ghost type
    [G : 𝔾₀] and derives propositional UIP for [G] ([ghost_uip]). *)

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

(** ** UIP for ghost types

    The argument for [ℙ] works for any ghost type: [Ghost-Irr] equates
    any two elements of a ghost type under [¶ₑ]. Let [A : 𝔾₀] be a ghost
    code, and write
    - [Jid(x, y, r) := J_{x y r. Id(A, x, y)}(z. refl z, x, y, r) : Id(A, x, y)],
    - [Jdiag(x, y, r) := J_{x y r. Id(A, x, x)}(z. refl z, x, y, r) : Id(A, x, x)].

    1. For a loop [p : Id(A, a, a)], [Jid(a, a, p) ≡ Jdiag(a, a, p)]: as
       in [jP_eq_cP], the two motives are equal types under [¶] (by
       [Decode-Eq-Erased] and [Ghost-Irr] under [¶ₑ]), and
       [Eq-Contracted] moves the equation out of the phase.
    2. By [J], [Id(Id(A, x, y), Jid(x, y, r), r)] for all [x y r]: at
       [r = refl z] both sides are [refl z] (by [J-β]).
    3. By [J], [Id(Id(A, x, x), Jdiag(x, y, r), refl x)] for all [x y r].
    4. For a loop [p], 2 and 1 give [Id(Id(A, a, a), Jdiag(a, a, p), p)].
       Transporting the path of 3 along it (by [J], with motive
       [x y s. Id(T, x, refl a) → Id(T, y, refl a)] where [T := Id(A, a, a)])
       gives [Id(Id(A, a, a), p, refl a)]: every loop is [refl]
       ([ghost_loop_refl]).
    5. By [J] on [q : Id(A, a, b)], with motive
       [x y q. Π(p : Id(A, x, y)). Id(Id(A, x, y), p, q)] whose [refl]
       case is 4, any two paths [p q : Id(A, a, b)] are equal
       ([ghost_uip]).

    The lemmas are stated for an arbitrary ghost code [A] in an arbitrary
    context; [ghost_loop_refl] and [ghost_uip] instantiate them at a
    variable [G : 𝔾₀]. Sorts: elements of [A] have sort [𝔾₀] ([kG 0]);
    identity types on [A], on those, and the [Π] types between them have
    sort [𝕋₀] ([kT 0]). *)

(** A term weakened past the three variables of a [J] motive. *)
Definition wk3 (t : tm) : tm := wk (wk (wk t)).

(** *** Substitution lemmas *)

Lemma subst_wk3 s t : subst s (wk3 t) = subst (fun n => s (S (S (S n)))) t.
Proof. unfold wk3, wk. now rewrite !subst_ren. Qed.

(** [wk3 t] under the substitutions of [inst3] and of [reflinst]. *)
Lemma sub_inst3_wk3 t a b e : subst (scons e (scons b (scons a tvar))) (wk3 t) = t.
Proof. rewrite subst_wk3. apply subst_var_id. intros n. reflexivity. Qed.

Lemma sub_reflinst_wk3 k t :
  subst (scons (trefl k (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n))))) (wk3 t) = wk t.
Proof. rewrite subst_wk3. unfold wk. rewrite (ren_as_subst t S). apply subst_ext. intros n. reflexivity. Qed.

Lemma inst1_tid_wk k A a b x : inst1 (tid k (wk A) (wk a) (wk b)) x = tid k A a b.
Proof.
  change (tid k (inst1 (wk A) x) (inst1 (wk a) x) (inst1 (wk b) x) = tid k A a b).
  now rewrite !inst1_wk.
Qed.

(** *** Weakening *)

Lemma ty_wk1 D B k' t T k : wf (evar B k' :: D) -> typ D t T k -> typ (evar B k' :: D) (wk t) (wk T) k.
Proof. intros HD Ht. apply wf_inv_var in HD as [_ HB]. now apply ty_wk. Qed.

Lemma ty_wkJ D A kA t T k : wf (Jctx D A kA) -> typ D t T k -> typ (Jctx D A kA) (wk3 t) (wk3 T) k.
Proof.
  intros HJ Ht. unfold Jctx in HJ. unfold Jctx, wk3.
  pose proof HJ as H2. apply wf_inv_var in H2 as [H2 _].
  pose proof H2 as H1. apply wf_inv_var in H1 as [H1 _].
  apply ty_wk1; [exact HJ|]. apply ty_wk1; [exact H2|]. apply ty_wk1; [exact H1|]. exact Ht.
Qed.

(** *** [Jid] and [Jdiag] *)

(** The motives [x y r. Id(A, x, y)] and [x y r. Id(A, x, x)], and the
    branch [z. refl z]. *)
Definition Mid (A : tm) : tm := tid (kG 0) (wk3 A) (tvar 2) (tvar 1).
Definition Mdiag (A : tm) : tm := tid (kG 0) (wk3 A) (tvar 2) (tvar 2).
Definition drefl : tm := trefl (kG 0) (tvar 0).

Definition Jid (A x y e : tm) : tm := tJ (kG 0) (kT 0) A (Mid A) drefl x y e.
Definition Jdiag (A x y e : tm) : tm := tJ (kG 0) (kT 0) A (Mdiag A) drefl x y e.

Lemma subst_Jid s A x y e : subst s (Jid A x y e) = Jid (subst s A) (subst s x) (subst s y) (subst s e).
Proof. unfold Jid, Mid, wk3. cbn [subst ups_n]. rewrite !subst_wk. reflexivity. Qed.

Lemma subst_Jdiag s A x y e : subst s (Jdiag A x y e) = Jdiag (subst s A) (subst s x) (subst s y) (subst s e).
Proof. unfold Jdiag, Mdiag, wk3. cbn [subst ups_n]. rewrite !subst_wk. reflexivity. Qed.

Lemma inst3_Mid A x y e : inst3 (Mid A) x y e = tid (kG 0) A x y.
Proof. unfold inst3, Mid. cbn [subst]. now rewrite sub_inst3_wk3. Qed.

Lemma inst3_Mdiag A x y e : inst3 (Mdiag A) x y e = tid (kG 0) A x x.
Proof. unfold inst3, Mdiag. cbn [subst]. now rewrite sub_inst3_wk3. Qed.

Lemma reflinst_Mid A : reflinst (kG 0) (Mid A) = tid (kG 0) (wk A) (tvar 0) (tvar 0).
Proof. unfold reflinst, Mid. cbn [subst]. now rewrite sub_reflinst_wk3. Qed.

Lemma reflinst_Mdiag A : reflinst (kG 0) (Mdiag A) = tid (kG 0) (wk A) (tvar 0) (tvar 0).
Proof. unfold reflinst, Mdiag. cbn [subst]. now rewrite sub_reflinst_wk3. Qed.

(** Typing, for a ghost code [A] in any context [D]. *)

Lemma ty_Mid D A : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ (Jctx D A (kG 0)) (Mid A) (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HD HA. pose proof (wf_Jctx D A (kG 0) HD HA) as HJ. unfold Mid.
  apply (ty_idform _ _ _ _ (kG 0)); [exact (ty_wkJ _ _ _ _ _ _ HJ HA) | |]; apply ty_var; (exact HJ || lkJ).
Qed.

Lemma ty_Mdiag D A : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ (Jctx D A (kG 0)) (Mdiag A) (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HD HA. pose proof (wf_Jctx D A (kG 0) HD HA) as HJ. unfold Mdiag.
  apply (ty_idform _ _ _ _ (kG 0)); [exact (ty_wkJ _ _ _ _ _ _ HJ HA) | |]; apply ty_var; (exact HJ || lkJ).
Qed.

(** The branch [z. refl z]. *)
Lemma ty_drefl D A : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ (evar A (kG 0) :: D) drefl (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (kT 0).
Proof.
  intros HD HA. assert (HZ : wf (evar A (kG 0) :: D)) by (apply wf_ext; assumption).
  unfold drefl. apply ty_refl; [apply decode; exact (ty_wk1 _ _ _ _ _ _ HZ HA) | apply ty_var; [exact HZ | lk]].
Qed.

Lemma ty_Jid D A x y e : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ D x A (kG 0) -> typ D y A (kG 0) -> typ D e (tid (kG 0) A x y) (kT 0) ->
  typ D (Jid A x y e) (tid (kG 0) A x y) (kT 0).
Proof.
  intros HD HA Hx Hy He. rewrite <- (inst3_Mid A x y e). unfold Jid.
  apply ty_J; [apply decode; exact HA | apply decode; exact (ty_Mid D A HD HA) | | exact Hx | exact Hy | exact He].
  rewrite reflinst_Mid. exact (ty_drefl D A HD HA).
Qed.

Lemma ty_Jdiag D A x y e : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ D x A (kG 0) -> typ D y A (kG 0) -> typ D e (tid (kG 0) A x y) (kT 0) ->
  typ D (Jdiag A x y e) (tid (kG 0) A x x) (kT 0).
Proof.
  intros HD HA Hx Hy He. rewrite <- (inst3_Mdiag A x y e). unfold Jdiag.
  apply ty_J; [apply decode; exact HA | apply decode; exact (ty_Mdiag D A HD HA) | | exact Hx | exact Hy | exact He].
  rewrite reflinst_Mdiag. exact (ty_drefl D A HD HA).
Qed.

(** [J-β] for [Jid] and [Jdiag]. *)
Lemma Jid_beta D A x : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) -> typ D x A (kG 0) ->
  tmeq D (Jid A x x (trefl (kG 0) x)) (trefl (kG 0) x) (tid (kG 0) A x x) (kT 0).
Proof.
  intros HD HA Hx.
  assert (Hd : typ (evar A (kG 0) :: D) drefl (reflinst (kG 0) (Mid A)) (kT 0))
    by (rewrite reflinst_Mid; exact (ty_drefl D A HD HA)).
  pose proof (J_beta D A (Mid A) drefl x (kG 0) (kT 0) (decode _ _ _ HA)
                (decode _ _ _ (ty_Mid D A HD HA)) Hd Hx) as H.
  rewrite inst3_Mid in H. exact H.
Qed.

Lemma Jdiag_beta D A x : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) -> typ D x A (kG 0) ->
  tmeq D (Jdiag A x x (trefl (kG 0) x)) (trefl (kG 0) x) (tid (kG 0) A x x) (kT 0).
Proof.
  intros HD HA Hx.
  assert (Hd : typ (evar A (kG 0) :: D) drefl (reflinst (kG 0) (Mdiag A)) (kT 0))
    by (rewrite reflinst_Mdiag; exact (ty_drefl D A HD HA)).
  pose proof (J_beta D A (Mdiag A) drefl x (kG 0) (kT 0) (decode _ _ _ HA)
                (decode _ _ _ (ty_Mdiag D A HD HA)) Hd Hx) as H.
  rewrite inst3_Mdiag in H. exact H.
Qed.

(** Step 1: on a loop, [Jid(a, a, p) ≡ Jdiag(a, a, p)]. *)
Lemma Jid_eq_Jdiag D A a p : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ D a A (kG 0) -> typ D p (tid (kG 0) A a a) (kT 0) ->
  tmeq D (Jid A a a p) (Jdiag A a a p) (tid (kG 0) A a a) (kT 0).
Proof.
  intros HD HA Ha Hp.
  apply eq_contracted_adm; [exact (ty_Jid D A a a p HD HA Ha Ha Hp) | exact (ty_Jdiag D A a a p HD HA Ha Ha Hp) |].
  set (C := erestr Pc :: D).
  assert (HC : wf C) by (apply wf_restr; exact HD).
  assert (HAc : typ C A (tsort (kG 0)) (usort (kG 0))) by (apply ty_wkr; exact HA).
  pose proof (wf_Jctx C A (kG 0) HC HAc) as HJ.
  rewrite <- (inst3_Mid A a a p). unfold Jid, Jdiag. apply cong_J.
  - apply tyeq_refl. apply decode. exact HAc.
  - (* the motives agree under [¶]: under [¶ₑ], [y ≡ x] by [Ghost-Irr] *)
    apply tyeq_decode_erased; [unfold Jctx; repeat apply hp_var; constructor |].
    set (E := erestr Pe :: Jctx C A (kG 0)).
    assert (HE : wf E) by (apply wf_restr; exact HJ).
    assert (HA3 : typ E (wk3 A) (tsort (kG 0)) (usort (kG 0))) by (apply ty_wkr; exact (ty_wkJ _ _ _ _ _ _ HJ HAc)).
    assert (Hx : typ E (tvar 2) (wk3 A) (kG 0)) by (apply ty_var; [exact HE | unfold E; lkJ]).
    assert (Hy : typ E (tvar 1) (wk3 A) (kG 0)) by (apply ty_var; [exact HE | unfold E; lkJ]).
    unfold Mid, Mdiag. apply (cong_id _ _ _ _ _ _ _ (kG 0)).
    + apply eq_refl'. exact HA3.
    + apply eq_refl'. exact Hx.
    + apply ghost_irr; [constructor | apply decode; exact HA3 | exact Hy | exact Hx].
  - apply eq_refl'. rewrite reflinst_Mid. exact (ty_drefl C A HC HAc).
  - apply eq_refl'. now apply ty_wkr.
  - apply eq_refl'. now apply ty_wkr.
  - apply eq_refl'. now apply ty_wkr.
Qed.

(** *** Steps 2 and 3: [Jid] and [Jdiag] are propositionally [r] and [refl] *)

(** The motives [x y r. Id(Id(A, x, y), Jid(x, y, r), r)] and
    [x y r. Id(Id(A, x, x), Jdiag(x, y, r), refl x)], with branch
    [z. refl (refl z)]. *)
Definition M2 (A : tm) : tm := tid (kT 0) (Mid A) (Jid (wk3 A) (tvar 2) (tvar 1) (tvar 0)) (tvar 0).
Definition M3 (A : tm) : tm := tid (kT 0) (Mdiag A) (Jdiag (wk3 A) (tvar 2) (tvar 1) (tvar 0)) (trefl (kG 0) (tvar 2)).
Definition drr : tm := trefl (kT 0) (trefl (kG 0) (tvar 0)).

Definition Eid (A x y e : tm) : tm := tJ (kG 0) (kT 0) A (M2 A) drr x y e.
Definition Ediag (A x y e : tm) : tm := tJ (kG 0) (kT 0) A (M3 A) drr x y e.

Lemma inst3_M2 A x y e : inst3 (M2 A) x y e = tid (kT 0) (tid (kG 0) A x y) (Jid A x y e) e.
Proof. unfold inst3, M2, Mid. cbn [subst]. rewrite subst_Jid, sub_inst3_wk3. reflexivity. Qed.

Lemma inst3_M3 A x y e : inst3 (M3 A) x y e = tid (kT 0) (tid (kG 0) A x x) (Jdiag A x y e) (trefl (kG 0) x).
Proof. unfold inst3, M3, Mdiag. cbn [subst]. rewrite subst_Jdiag, sub_inst3_wk3. reflexivity. Qed.

Lemma reflinst_M2 A : reflinst (kG 0) (M2 A) =
  tid (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (Jid (wk A) (tvar 0) (tvar 0) (trefl (kG 0) (tvar 0)))
    (trefl (kG 0) (tvar 0)).
Proof. unfold reflinst, M2, Mid. cbn [subst]. rewrite subst_Jid, sub_reflinst_wk3. reflexivity. Qed.

Lemma reflinst_M3 A : reflinst (kG 0) (M3 A) =
  tid (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (Jdiag (wk A) (tvar 0) (tvar 0) (trefl (kG 0) (tvar 0)))
    (trefl (kG 0) (tvar 0)).
Proof. unfold reflinst, M3, Mdiag. cbn [subst]. rewrite subst_Jdiag, sub_reflinst_wk3. reflexivity. Qed.

Section Steps23.
  Variable D : ctx.
  Variable A : tm.
  Hypothesis HD : wf D.
  Hypothesis HA : typ D A (tsort (kG 0)) (usort (kG 0)).

  Let HJ : wf (Jctx D A (kG 0)) := wf_Jctx D A (kG 0) HD HA.
  Let HZ : wf (evar A (kG 0) :: D) := wf_ext D A (kG 0) HD HA.

  Lemma ty_M2 : typ (Jctx D A (kG 0)) (M2 A) (tsort (kT 0)) (usort (kT 0)).
  Proof.
    pose proof (ty_wkJ _ _ _ _ _ _ HJ HA) as HA3. unfold M2.
    apply (ty_idform _ _ _ _ (kT 0)); [exact (ty_Mid D A HD HA) | |]; [|apply ty_var; [exact HJ | lkJ]].
    apply ty_Jid; [exact HJ | exact HA3 | ..]; apply ty_var; (exact HJ || lkJ).
  Qed.

  Lemma ty_M3 : typ (Jctx D A (kG 0)) (M3 A) (tsort (kT 0)) (usort (kT 0)).
  Proof.
    pose proof (ty_wkJ _ _ _ _ _ _ HJ HA) as HA3.
    assert (Hx : typ (Jctx D A (kG 0)) (tvar 2) (wk3 A) (kG 0)) by (apply ty_var; [exact HJ | lkJ]).
    unfold M3. apply (ty_idform _ _ _ _ (kT 0)); [exact (ty_Mdiag D A HD HA) | |].
    - apply ty_Jdiag; [exact HJ | exact HA3 | ..]; apply ty_var; (exact HJ || lkJ).
    - apply ty_refl; [apply decode; exact HA3 | exact Hx].
  Qed.

  (** The branch [z. refl (refl z)], typed through [J-β]. *)
  Lemma ty_drr_M2 : typ (evar A (kG 0) :: D) drr (reflinst (kG 0) (M2 A)) (kT 0).
  Proof.
    pose proof (ty_wk1 _ _ _ _ _ _ HZ HA) as HA1.
    assert (Hz : typ (evar A (kG 0) :: D) (tvar 0) (wk A) (kG 0)) by (apply ty_var; [exact HZ | lk]).
    assert (HI : typ (evar A (kG 0) :: D) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (tsort (kT 0)) (usort (kT 0)))
      by (apply (ty_idform _ _ _ _ (kG 0)); assumption).
    rewrite reflinst_M2. unfold drr.
    apply ty_conv with (A := tid (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) drefl drefl).
    - apply ty_refl; [apply decode; exact HI | exact (ty_drefl D A HD HA)].
    - apply tyeq_decode. apply (cong_id _ _ _ _ _ _ _ (kT 0)).
      + apply eq_refl'. exact HI.
      + apply eq_sym. exact (Jid_beta _ _ _ HZ HA1 Hz).
      + apply eq_refl'. exact (ty_drefl D A HD HA).
  Qed.

  Lemma ty_drr_M3 : typ (evar A (kG 0) :: D) drr (reflinst (kG 0) (M3 A)) (kT 0).
  Proof.
    pose proof (ty_wk1 _ _ _ _ _ _ HZ HA) as HA1.
    assert (Hz : typ (evar A (kG 0) :: D) (tvar 0) (wk A) (kG 0)) by (apply ty_var; [exact HZ | lk]).
    assert (HI : typ (evar A (kG 0) :: D) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (tsort (kT 0)) (usort (kT 0)))
      by (apply (ty_idform _ _ _ _ (kG 0)); assumption).
    rewrite reflinst_M3. unfold drr.
    apply ty_conv with (A := tid (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) drefl drefl).
    - apply ty_refl; [apply decode; exact HI | exact (ty_drefl D A HD HA)].
    - apply tyeq_decode. apply (cong_id _ _ _ _ _ _ _ (kT 0)).
      + apply eq_refl'. exact HI.
      + apply eq_sym. exact (Jdiag_beta _ _ _ HZ HA1 Hz).
      + apply eq_refl'. exact (ty_drefl D A HD HA).
  Qed.

  (** Step 2: [Id(Id(A, x, y), Jid(x, y, e), e)]. *)
  Lemma ty_Eid x y e : typ D x A (kG 0) -> typ D y A (kG 0) -> typ D e (tid (kG 0) A x y) (kT 0) ->
    typ D (Eid A x y e) (tid (kT 0) (tid (kG 0) A x y) (Jid A x y e) e) (kT 0).
  Proof.
    intros Hx Hy He. rewrite <- inst3_M2. unfold Eid.
    apply ty_J; [apply decode; exact HA | apply decode; exact ty_M2 | exact ty_drr_M2 | exact Hx | exact Hy | exact He].
  Qed.

  (** Step 3: [Id(Id(A, x, x), Jdiag(x, y, e), refl x)]. *)
  Lemma ty_Ediag x y e : typ D x A (kG 0) -> typ D y A (kG 0) -> typ D e (tid (kG 0) A x y) (kT 0) ->
    typ D (Ediag A x y e) (tid (kT 0) (tid (kG 0) A x x) (Jdiag A x y e) (trefl (kG 0) x)) (kT 0).
  Proof.
    intros Hx Hy He. rewrite <- inst3_M3. unfold Ediag.
    apply ty_J; [apply decode; exact HA | apply decode; exact ty_M3 | exact ty_drr_M3 | exact Hx | exact Hy | exact He].
  Qed.
End Steps23.

(** *** Transport of [u = c] along [s : u = v]

    In a relevant type [T : 𝕋₀]: [J] with motive
    [x y s. Id(T, x, c) → Id(T, y, c)] and branch [z. λh. h], applied to
    [h : Id(T, u, c)]. *)

Definition Mtr (T c : tm) : tm :=
  tpi (kT 0) (kT 0) (tid (kT 0) (wk3 T) (tvar 2) (wk3 c)) (tid (kT 0) (wk (wk3 T)) (tvar 2) (wk (wk3 c))).
Definition dtr (T c : tm) : tm := tlam (kT 0) (tid (kT 0) (wk T) (tvar 0) (wk c)) (tvar 0).
Definition tr_path (T c u v s h : tm) : tm := tapp (kT 0) (tJ (kT 0) (kT 0) T (Mtr T c) (dtr T c) u v s) h.

Lemma inst3_Mtr T c u v s :
  inst3 (Mtr T c) u v s = tpi (kT 0) (kT 0) (tid (kT 0) T u c) (tid (kT 0) (wk T) (wk v) (wk c)).
Proof. unfold inst3, Mtr. cbn [subst]. rewrite !subst_wk, !sub_inst3_wk3. reflexivity. Qed.

Lemma reflinst_Mtr T c : reflinst (kT 0) (Mtr T c) =
  tpi (kT 0) (kT 0) (tid (kT 0) (wk T) (tvar 0) (wk c)) (tid (kT 0) (wk (wk T)) (tvar 1) (wk (wk c))).
Proof. unfold reflinst, Mtr. cbn [subst]. rewrite !subst_wk, !sub_reflinst_wk3. reflexivity. Qed.

Section Transport.
  Variable D : ctx.
  Variables T c : tm.
  Hypothesis HD : wf D.
  Hypothesis HT : typ D T (tsort (kT 0)) (usort (kT 0)).
  Hypothesis Hc : typ D c T (kT 0).

  Lemma ty_Mtr : typ (Jctx D T (kT 0)) (Mtr T c) (tsort (kT 0)) (usort (kT 0)).
  Proof.
    pose proof (wf_Jctx D T (kT 0) HD HT) as HJ.
    pose proof (ty_wkJ _ _ _ _ _ _ HJ HT) as HT3. pose proof (ty_wkJ _ _ _ _ _ _ HJ Hc) as Hc3.
    assert (Hdom : typ (Jctx D T (kT 0)) (tid (kT 0) (wk3 T) (tvar 2) (wk3 c)) (tsort (kT 0)) (usort (kT 0))).
    { apply (ty_idform _ _ _ _ (kT 0)); [exact HT3 | apply ty_var; [exact HJ | lkJ] | exact Hc3]. }
    assert (HH : wf (evar (tid (kT 0) (wk3 T) (tvar 2) (wk3 c)) (kT 0) :: Jctx D T (kT 0))) by (apply wf_ext; assumption).
    unfold Mtr. change (typ (Jctx D T (kT 0))
      (tpi (kT 0) (kT 0) (tid (kT 0) (wk3 T) (tvar 2) (wk3 c)) (tid (kT 0) (wk (wk3 T)) (tvar 2) (wk (wk3 c))))
      (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
    apply ty_piform; [exact Hdom|].
    apply (ty_idform _ _ _ _ (kT 0)); [exact (ty_wk1 _ _ _ _ _ _ HH HT3) | apply ty_var; [exact HH | lkJ]
                                       | exact (ty_wk1 _ _ _ _ _ _ HH Hc3)].
  Qed.

  Lemma ty_dtr : typ (evar T (kT 0) :: D) (dtr T c) (reflinst (kT 0) (Mtr T c)) (kT 0).
  Proof.
    assert (HZ : wf (evar T (kT 0) :: D)) by (apply wf_ext; assumption).
    assert (Hdom : typ (evar T (kT 0) :: D) (tid (kT 0) (wk T) (tvar 0) (wk c)) (tsort (kT 0)) (usort (kT 0))).
    { apply (ty_idform _ _ _ _ (kT 0));
        [exact (ty_wk1 _ _ _ _ _ _ HZ HT) | apply ty_var; [exact HZ | lk] | exact (ty_wk1 _ _ _ _ _ _ HZ Hc)]. }
    rewrite reflinst_Mtr. unfold dtr.
    change (typ (evar T (kT 0) :: D) (tlam (kT 0) (tid (kT 0) (wk T) (tvar 0) (wk c)) (tvar 0))
      (tpi (kT 0) (kT 0) (tid (kT 0) (wk T) (tvar 0) (wk c)) (tid (kT 0) (wk (wk T)) (tvar 1) (wk (wk c))))
      (kpi (kT 0) (kT 0))).
    apply ty_lam; [apply decode; exact Hdom | apply ty_var; [apply wf_ext; assumption | lk]].
  Qed.

  Lemma ty_tr_path u v s h : typ D u T (kT 0) -> typ D v T (kT 0) ->
    typ D s (tid (kT 0) T u v) (kT 0) -> typ D h (tid (kT 0) T u c) (kT 0) ->
    typ D (tr_path T c u v s h) (tid (kT 0) T v c) (kT 0).
  Proof.
    intros Hu Hv Hs Hh.
    assert (Hdom : typ D (tid (kT 0) T u c) (tsort (kT 0)) (usort (kT 0)))
      by (apply (ty_idform _ _ _ _ (kT 0)); assumption).
    assert (HH : wf (evar (tid (kT 0) T u c) (kT 0) :: D)) by (apply wf_ext; assumption).
    assert (Hf : typ D (tJ (kT 0) (kT 0) T (Mtr T c) (dtr T c) u v s)
                   (tpi (kT 0) (kT 0) (tid (kT 0) T u c) (tid (kT 0) (wk T) (wk v) (wk c))) (kT 0)).
    { rewrite <- (inst3_Mtr T c u v s).
      apply ty_J; [apply decode; exact HT | apply decode; exact ty_Mtr | exact ty_dtr | exact Hu | exact Hv | exact Hs]. }
    rewrite <- (inst1_tid_wk (kT 0) T v c h). unfold tr_path.
    apply ty_app with (A := tid (kT 0) T u c) (kA := kT 0); [exact Hf | exact Hh |].
    apply decode. apply (ty_idform _ _ _ _ (kT 0));
      [exact (ty_wk1 _ _ _ _ _ _ HH HT) | exact (ty_wk1 _ _ _ _ _ _ HH Hv) | exact (ty_wk1 _ _ _ _ _ _ HH Hc)].
  Qed.
End Transport.

(** *** Step 4: every loop is [refl] *)

Definition loop_refl (A a p : tm) : tm :=
  tr_path (tid (kG 0) A a a) (trefl (kG 0) a) (Jdiag A a a p) p (Eid A a a p) (Ediag A a a p).

Lemma ty_loop_refl D A a p : wf D -> typ D A (tsort (kG 0)) (usort (kG 0)) ->
  typ D a A (kG 0) -> typ D p (tid (kG 0) A a a) (kT 0) ->
  typ D (loop_refl A a p) (tid (kT 0) (tid (kG 0) A a a) p (trefl (kG 0) a)) (kT 0).
Proof.
  intros HD HA Ha Hp.
  assert (HT : typ D (tid (kG 0) A a a) (tsort (kT 0)) (usort (kT 0))) by (apply (ty_idform _ _ _ _ (kG 0)); assumption).
  unfold loop_refl. apply ty_tr_path; [exact HD | exact HT | | exact (ty_Jdiag D A a a p HD HA Ha Ha Hp) | exact Hp | |].
  - apply ty_refl; [apply decode; exact HA | exact Ha].
  - (* [Eid(a, a, p) : Id(T, Jid(a, a, p), p)], and [Jid(a, a, p) ≡ Jdiag(a, a, p)] *)
    apply ty_conv with (A := tid (kT 0) (tid (kG 0) A a a) (Jid A a a p) p); [exact (ty_Eid D A HD HA a a p Ha Ha Hp)|].
    apply tyeq_decode. apply (cong_id _ _ _ _ _ _ _ (kT 0)).
    + apply eq_refl'. exact HT.
    + exact (Jid_eq_Jdiag D A a p HD HA Ha Hp).
    + apply eq_refl'. exact Hp.
  - exact (ty_Ediag D A HD HA a a p Ha Ha Hp).
Qed.

(** *** Step 5: UIP *)

(** The motive [x y q. Π(p : Id(A, x, y)). Id(Id(A, x, y), p, q)] and its
    branch [z. λp. loop_refl(z, p)]. *)
Definition Mu (A : tm) : tm :=
  tpi (kT 0) (kT 0) (Mid A) (tid (kT 0) (tid (kG 0) (wk (wk3 A)) (tvar 3) (tvar 2)) (tvar 0) (tvar 1)).
Definition du (A : tm) : tm :=
  tlam (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (loop_refl (wk (wk A)) (tvar 1) (tvar 0)).
Definition uip_tm (A x y p q : tm) : tm := tapp (kT 0) (tJ (kG 0) (kT 0) A (Mu A) (du A) x y q) p.

Lemma inst3_Mu A x y q : inst3 (Mu A) x y q =
  tpi (kT 0) (kT 0) (tid (kG 0) A x y) (tid (kT 0) (tid (kG 0) (wk A) (wk x) (wk y)) (tvar 0) (wk q)).
Proof. unfold inst3, Mu, Mid. cbn [subst]. rewrite !subst_wk, !sub_inst3_wk3. reflexivity. Qed.

Lemma reflinst_Mu A : reflinst (kG 0) (Mu A) =
  tpi (kT 0) (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0))
    (tid (kT 0) (tid (kG 0) (wk (wk A)) (tvar 1) (tvar 1)) (tvar 0) (trefl (kG 0) (tvar 1))).
Proof. unfold reflinst, Mu, Mid. cbn [subst]. rewrite !subst_wk, !sub_reflinst_wk3. reflexivity. Qed.

Section UIP.
  Variable D : ctx.
  Variable A : tm.
  Hypothesis HD : wf D.
  Hypothesis HA : typ D A (tsort (kG 0)) (usort (kG 0)).

  Lemma ty_Mu : typ (Jctx D A (kG 0)) (Mu A) (tsort (kT 0)) (usort (kT 0)).
  Proof.
    pose proof (wf_Jctx D A (kG 0) HD HA) as HJ.
    pose proof (ty_Mid D A HD HA) as Hdom.
    assert (HH : wf (evar (Mid A) (kT 0) :: Jctx D A (kG 0))) by (apply wf_ext; assumption).
    unfold Mu. change (typ (Jctx D A (kG 0))
      (tpi (kT 0) (kT 0) (Mid A) (tid (kT 0) (tid (kG 0) (wk (wk3 A)) (tvar 3) (tvar 2)) (tvar 0) (tvar 1)))
      (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
    apply ty_piform; [exact Hdom|].
    apply (ty_idform _ _ _ _ (kT 0)); [| apply ty_var; [exact HH | unfold Mid; lkJ] ..].
    apply (ty_idform _ _ _ _ (kG 0)); [exact (ty_wk1 _ _ _ _ _ _ HH (ty_wkJ _ _ _ _ _ _ HJ HA)) | ..];
      apply ty_var; (exact HH || lkJ).
  Qed.

  Lemma ty_du : typ (evar A (kG 0) :: D) (du A) (reflinst (kG 0) (Mu A)) (kT 0).
  Proof.
    assert (HZ : wf (evar A (kG 0) :: D)) by (apply wf_ext; assumption).
    pose proof (ty_wk1 _ _ _ _ _ _ HZ HA) as HA1.
    assert (Hdom : typ (evar A (kG 0) :: D) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (tsort (kT 0)) (usort (kT 0))).
    { apply (ty_idform _ _ _ _ (kG 0)); [exact HA1 | |]; apply ty_var; (exact HZ || lk). }
    assert (HP : wf (evar (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (kT 0) :: evar A (kG 0) :: D))
      by (apply wf_ext; assumption).
    rewrite reflinst_Mu. unfold du.
    change (typ (evar A (kG 0) :: D)
      (tlam (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0)) (loop_refl (wk (wk A)) (tvar 1) (tvar 0)))
      (tpi (kT 0) (kT 0) (tid (kG 0) (wk A) (tvar 0) (tvar 0))
         (tid (kT 0) (tid (kG 0) (wk (wk A)) (tvar 1) (tvar 1)) (tvar 0) (trefl (kG 0) (tvar 1))))
      (kpi (kT 0) (kT 0))).
    apply ty_lam; [apply decode; exact Hdom|].
    apply ty_loop_refl; [exact HP | exact (ty_wk1 _ _ _ _ _ _ HP HA1) | |]; apply ty_var; (exact HP || lk).
  Qed.

  Lemma ty_uip_tm x y p q : typ D x A (kG 0) -> typ D y A (kG 0) ->
    typ D p (tid (kG 0) A x y) (kT 0) -> typ D q (tid (kG 0) A x y) (kT 0) ->
    typ D (uip_tm A x y p q) (tid (kT 0) (tid (kG 0) A x y) p q) (kT 0).
  Proof.
    intros Hx Hy Hp Hq.
    assert (Hdom : typ D (tid (kG 0) A x y) (tsort (kT 0)) (usort (kT 0))) by (apply (ty_idform _ _ _ _ (kG 0)); assumption).
    assert (HH : wf (evar (tid (kG 0) A x y) (kT 0) :: D)) by (apply wf_ext; assumption).
    assert (Hf : typ D (tJ (kG 0) (kT 0) A (Mu A) (du A) x y q)
                   (tpi (kT 0) (kT 0) (tid (kG 0) A x y)
                      (tid (kT 0) (tid (kG 0) (wk A) (wk x) (wk y)) (tvar 0) (wk q))) (kT 0)).
    { rewrite <- (inst3_Mu A x y q).
      apply ty_J; [apply decode; exact HA | apply decode; exact ty_Mu | exact ty_du | exact Hx | exact Hy | exact Hq]. }
    assert (E : inst1 (tid (kT 0) (tid (kG 0) (wk A) (wk x) (wk y)) (tvar 0) (wk q)) p = tid (kT 0) (tid (kG 0) A x y) p q).
    { change (tid (kT 0) (inst1 (tid (kG 0) (wk A) (wk x) (wk y)) p) p (inst1 (wk q) p) = tid (kT 0) (tid (kG 0) A x y) p q).
      now rewrite inst1_tid_wk, inst1_wk. }
    rewrite <- E. unfold uip_tm.
    apply ty_app with (A := tid (kG 0) A x y) (kA := kT 0); [exact Hf | exact Hp |].
    apply decode. apply (ty_idform _ _ _ _ (kT 0)); [| apply ty_var; [exact HH | lk] | exact (ty_wk1 _ _ _ _ _ _ HH Hq)].
    apply (ty_idform _ _ _ _ (kG 0));
      [exact (ty_wk1 _ _ _ _ _ _ HH HA) | exact (ty_wk1 _ _ _ _ _ _ HH Hx) | exact (ty_wk1 _ _ _ _ _ _ HH Hy)].
  Qed.
End UIP.

(** ** The statements, for a variable [G : 𝔾₀] *)

Definition GG : tm := tsort (kG 0).

Lemma wf_G : wf [evar GG (kT 1)].
Proof. apply wf_ext; [constructor | exact (ty_ghostform _ 0 wf_nil)]. Qed.

Lemma ty_G1 : typ [evar GG (kT 1)] (tvar 0) GG (kT 1).
Proof. apply ty_var; [exact wf_G | lk]. Qed.

Lemma wf_Ga : wf [evar (tvar 0) (kG 0); evar GG (kT 1)].
Proof. apply wf_ext; [exact wf_G | exact ty_G1]. Qed.

(** The context [G : 𝔾₀, a : G, p : Id(G, a, a)]. *)
Definition Gloop : ctx := [evar (tid (kG 0) (tvar 1) (tvar 0) (tvar 0)) (kT 0); evar (tvar 0) (kG 0); evar GG (kT 1)].

(** [p = refl a]. *)
Definition loopG : tm := loop_refl (tvar 2) (tvar 1) (tvar 0).

Theorem ghost_loop_refl :
  typ Gloop loopG (tid (kT 0) (tid (kG 0) (tvar 2) (tvar 1) (tvar 1)) (tvar 0) (trefl (kG 0) (tvar 1))) (kT 0).
Proof.
  assert (HL : wf Gloop).
  { apply wf_ext; [exact wf_Ga|].
    apply (ty_idform _ _ _ _ (kG 0)); apply ty_var; (exact wf_Ga || lk). }
  apply ty_loop_refl; [exact HL | ..]; apply ty_var; (exact HL || (unfold Gloop; lk)).
Qed.

(** The context [G : 𝔾₀, a b : G, p q : Id(G, a, b)]. *)
Definition Guip : ctx :=
  [evar (tid (kG 0) (tvar 3) (tvar 2) (tvar 1)) (kT 0);
   evar (tid (kG 0) (tvar 2) (tvar 1) (tvar 0)) (kT 0);
   evar (tvar 1) (kG 0);
   evar (tvar 0) (kG 0);
   evar GG (kT 1)].

(** [p = q]. *)
Definition uipG : tm := uip_tm (tvar 4) (tvar 3) (tvar 2) (tvar 1) (tvar 0).

Theorem ghost_uip :
  typ Guip uipG (tid (kT 0) (tid (kG 0) (tvar 4) (tvar 3) (tvar 2)) (tvar 1) (tvar 0)) (kT 0).
Proof.
  assert (H2 : wf [evar (tvar 1) (kG 0); evar (tvar 0) (kG 0); evar GG (kT 1)]).
  { apply wf_ext; [exact wf_Ga | apply ty_var; [exact wf_Ga | lk]]. }
  assert (H3 : wf [evar (tid (kG 0) (tvar 2) (tvar 1) (tvar 0)) (kT 0); evar (tvar 1) (kG 0);
                   evar (tvar 0) (kG 0); evar GG (kT 1)]).
  { apply wf_ext; [exact H2|]. apply (ty_idform _ _ _ _ (kG 0)); apply ty_var; (exact H2 || lk). }
  assert (HU : wf Guip).
  { apply wf_ext; [exact H3|]. apply (ty_idform _ _ _ _ (kG 0)); apply ty_var; (exact H3 || lk). }
  apply ty_uip_tm; [exact HU | ..]; apply ty_var; (exact HU || (unfold Guip; lk)).
Qed.
