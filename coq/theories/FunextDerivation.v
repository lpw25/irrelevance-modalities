(** * IGTT refutes function extensionality, syntactically.

    This is the derivation from the paper, carried out in the deep
    embedding (Typing.v). Let [f := λ(x : 𝟎). 𝟏] and [g := λ(x : 𝟎). 𝟎] of
    type [𝟎 → ℙ]. In the context [e : Id(𝟎 → ℙ, f, g)] we derive a term of
    type [𝟎]:

    1. Under [¶_c], [⋆ : 𝟎], since [𝟏 ≅ 𝟎] by [Ghost-Irr] and
       [Decode-Eq-Erased].
    2. [T(h) := {ℙ | ¶_c ↪ h ⋆}] is a well-formed proposition, and
       [inS 𝟏 : T(f)].
    3. Transporting along [e] gives [c : T(g)].
    4. [Ext-Irr] and [Eq-Contracted] give [outS c ≡ 𝟎].
    5. A second [J] gives [Id(ℙ, outS c, outS (inS 𝟏))], hence
       [Id(ℙ, 𝟎, 𝟏)].
    6. A third [J] transports [⋆ : 𝟏] to [𝟎]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing.

(** ** The terms *)

Definition P : tm := tsort kP.
Definition ZP : tm := tpi tempty P.
Definition f : tm := tlam tempty tunit.
Definition g : tm := tlam tempty tempty.
Definition T (h : tm) : tm := text Pc P (tapp h tstar).

Definition G1 : ctx := [evar (tid ZP f g)].

(** Transport motive [x, y, p ⊢ T(x) → T(y)], and [z ⊢ λ(t : T z). t]. *)
Definition Bm : tm := tpi (T (tvar 2)) (T (tvar 2)).
Definition dm : tm := tlam (T (tvar 0)) (tvar 0).
Definition Jm (x y p : tm) : tm := tJ Bm dm x y p.

(** [c := transport_e (inS 𝟏) : T(g)]. *)
Definition c : tm := tapp (Jm f g (tvar 0)) (tinS Pc tunit).

(** Second motive: [x, y, p ⊢ Π(t : T(x)). Id(ℙ, outS (transport_p t), outS t)]. *)
Definition Bm2 : tm :=
  tpi (T (tvar 2)) (tid P (toutS Pc (tapp (Jm (tvar 3) (tvar 2) (tvar 1)) (tvar 0))) (toutS Pc (tvar 0))).
Definition dm2 : tm := tlam (T (tvar 0)) (trefl (toutS Pc (tvar 0))).

(** [r : Id(ℙ, outS c, outS (inS 𝟏))]. *)
Definition r : tm := tapp (tJ Bm2 dm2 f g (tvar 0)) (tinS Pc tunit).

(** Third motive: [x, y, p ⊢ y → x], and [z ⊢ λ(t : z). t]. *)
Definition Bm3 : tm := tpi (tvar 1) (tvar 3).
Definition dm3 : tm := tlam (tvar 0) (tvar 0).

(** The final term: [transport_r (⋆) : 𝟎]. *)
Definition bot : tm := tapp (tJ Bm3 dm3 tempty tunit r) tstar.

(** ** Helpers *)

Lemma ty_var' G n A : wf G -> nth_ty G n = Some A -> typ G (tvar n) A.
Proof. intros. apply ty_var; [assumption|]. now apply nth_lookup. Qed.

Lemma wf_ext G A k : wf G -> typ G A (tsort k) -> wf (evar A :: G).
Proof. intros. eapply wf_var; [eassumption|]. now apply decode with (k := k). Qed.

Ltac var := apply ty_var'; [assumption || idtac | reflexivity].

(** ** Basic typings, in any well-formed context *)

Lemma ty_P G : wf G -> typ G P (tsort (kG 0)).
Proof. now apply ty_propform. Qed.

Lemma wf_empty G : wf G -> wf (evar tempty :: G).
Proof. intros H. apply wf_ext with (k := kP); [exact H | now apply ty_emptyform]. Qed.

Lemma ty_ZP G : wf G -> typ G ZP (tsort (kG 0)).
Proof.
  intros HG. exact (ty_piform G tempty P kP (kG 0) (ty_emptyform G HG) (ty_P _ (wf_empty G HG))).
Qed.

Lemma ty_f G : wf G -> typ G f ZP.
Proof.
  intros HG. apply (ty_lam G tempty tunit P kP).
  - apply decode. now apply ty_emptyform.
  - apply ty_unitform. now apply wf_empty.
Qed.

Lemma ty_g G : wf G -> typ G g ZP.
Proof.
  intros HG. apply (ty_lam G tempty tempty P kP).
  - apply decode. now apply ty_emptyform.
  - apply ty_emptyform. now apply wf_empty.
Qed.

(** Under [¶_c], [𝟏 ≅ 𝟎]: by [Ghost-Irr] under [¶_e] (since [ℙ : 𝔾₀]) and
    [Decode-Eq-Erased]. *)
Lemma one_zero_c G : wf G -> haspred G Pc -> tyeq G tunit tempty.
Proof.
  intros HG Hc. apply (tyeq_decode_erased G tunit tempty kP Hc).
  assert (HG' : wf (erestr Pe :: G)) by now apply wf_restr.
  apply (ghost_irr _ _ _ (tsort kP) 0).
  - constructor.
  - apply decode. now apply ty_propform.
  - now apply ty_unitform.
  - now apply ty_emptyform.
Qed.

Lemma star_c G : wf G -> haspred G Pc -> typ G tstar tempty.
Proof. intros. apply ty_conv with (A := tunit); [now apply ty_star | now apply one_zero_c]. Qed.

(** [T(h) := {ℙ | ¶_c ↪ h ⋆}] is a proposition. *)
Lemma ty_T G h : wf G -> typ G h ZP -> typ G (T h) P.
Proof.
  intros HG Hh. apply (ty_extform G Pc P (tapp h tstar) (kG 0)).
  - now apply ty_P.
  - apply (ty_app _ h tstar tempty P).
    + now apply ty_wkr.
    + apply star_c; [now apply wf_restr | constructor].
Qed.

Lemma isty_T G h : wf G -> typ G h ZP -> isty G (T h) kP.
Proof. intros. apply decode. now apply ty_T. Qed.

(** ** The [J] contexts *)

Lemma wf_Jctx G A k : wf G -> typ G A (tsort k) -> wf (Jctx G A).
Proof.
  intros HG HA. unfold Jctx.
  assert (H1 : wf (evar A :: G)) by (eapply wf_ext; eauto).
  assert (H2 : wf (evar (wk A) :: evar A :: G)).
  { eapply wf_ext; [exact H1|]. apply (ty_wk _ A (tsort k) A k HA). now apply decode. }
  eapply wf_ext with (k := kT (lvl k)); [exact H2|].
  apply ty_idform.
  - apply (ty_wk _ (wk A) (tsort k) (wk A) k); [apply (ty_wk _ A (tsort k) A k HA); now apply decode|].
    apply decode. apply (ty_wk _ A (tsort k) A k HA). now apply decode.
  - apply ty_var'; [exact H2|reflexivity].
  - apply ty_var'; [exact H2|reflexivity].
Qed.

(** ** Step 1–3: [c : T(g)] *)

Lemma wf_G1 : wf G1.
Proof.
  apply wf_ext with (k := kT 0); [constructor|].
  exact (ty_idform nil ZP f g (kG 0) (ty_ZP _ wf_nil) (ty_f _ wf_nil) (ty_g _ wf_nil)).
Qed.

Lemma wf_JZP G : wf G -> wf (Jctx G ZP).
Proof. intros HG. apply (wf_Jctx G ZP (kG 0) HG (ty_ZP G HG)). Qed.

Lemma ty_Bm G : wf G -> isty (Jctx G ZP) Bm kP.
Proof.
  intros HG. pose proof (wf_JZP G HG) as HJ. apply decode.
  change (typ (Jctx G ZP) (tpi (T (tvar 2)) (T (tvar 2))) (tsort (kpi kP kP))).
  apply ty_piform.
  - apply ty_T; [exact HJ | apply ty_var'; [exact HJ | reflexivity]].
  - assert (HJ' : wf (evar (T (tvar 2)) :: Jctx G ZP)).
    { apply wf_ext with (k := kP); [exact HJ|]. apply ty_T; [exact HJ | apply ty_var'; [exact HJ | reflexivity]]. }
    apply ty_T; [exact HJ' | apply ty_var'; [exact HJ' | reflexivity]].
Qed.

Lemma ty_dm G : wf G -> typ (evar ZP :: G) dm (reflinst Bm).
Proof.
  intros HG. assert (HC : wf (evar ZP :: G)) by (apply wf_ext with (k := kG 0); [exact HG | now apply ty_ZP]).
  change (typ (evar ZP :: G) (tlam (T (tvar 0)) (tvar 0)) (tpi (T (tvar 0)) (T (tvar 1)))).
  apply (ty_lam _ (T (tvar 0)) (tvar 0) (T (tvar 1)) kP).
  - apply isty_T; [exact HC | apply ty_var'; [exact HC | reflexivity]].
  - apply ty_var'; [|reflexivity]. apply wf_ext with (k := kP); [exact HC|].
    apply ty_T; [exact HC | apply ty_var'; [exact HC | reflexivity]].
Qed.

(** Transport along an identity of functions [𝟎 → ℙ]. *)
Lemma ty_Jm G x y p : wf G -> typ G x ZP -> typ G y ZP -> typ G p (tid ZP x y) ->
  typ G (Jm x y p) (arrow (T x) (T y)).
Proof.
  intros HG Hx Hy Hp. change (typ G (tJ Bm dm x y p) (inst3 Bm x y p)).
  apply (ty_J G ZP Bm dm x y p (kG 0) kP).
  - apply decode. now apply ty_ZP.
  - now apply ty_Bm.
  - now apply ty_dm.
  - exact Hx.
  - exact Hy.
  - exact Hp.
Qed.

Lemma ty_inS1 G : wf G -> typ G (tinS Pc tunit) (T f).
Proof.
  intros HG. apply (ty_inS G Pc P tunit (tapp f tstar)).
  - now apply ty_unitform.
  - apply eq_sym.
    assert (HC : wf (erestr Pc :: G)) by now apply wf_restr.
    exact (pi_beta (erestr Pc :: G) tempty tunit P tstar
             (ty_unitform _ (wf_empty _ HC)) (star_c _ HC (hp_here _ _))).
Qed.

Lemma ty_e : typ G1 (tvar 0) (tid ZP f g).
Proof. apply ty_var'; [exact wf_G1 | reflexivity]. Qed.

Lemma ty_c : typ G1 c (T g).
Proof.
  change (typ G1 (tapp (Jm f g (tvar 0)) (tinS Pc tunit)) (inst1 (wk (T g)) (tinS Pc tunit))).
  apply (ty_app G1 _ _ (T f) (wk (T g))).
  - exact (ty_Jm G1 f g (tvar 0) wf_G1 (ty_f _ wf_G1) (ty_g _ wf_G1) ty_e).
  - exact (ty_inS1 G1 wf_G1).
Qed.

(** ** Step 4: [outS c ≡ 𝟎], by [Ext-Irr] under [¶_c] and [Eq-Contracted]. *)

Lemma outc_zero : tmeq G1 (toutS Pc c) tempty P.
Proof.
  assert (HC : wf (erestr Pc :: G1)) by (apply wf_restr; exact wf_G1).
  apply (eq_contracted G1 _ _ P).
  - exact (ty_outS G1 Pc P c (tapp g tstar) ty_c).
  - exact (ty_emptyform _ wf_G1).
  - apply eq_trans with (b := tapp g tstar).
    + exact (ext_irr _ Pc P c (tapp g tstar) (hp_here _ _) (ty_wkr _ _ _ _ ty_c)).
    + exact (pi_beta _ tempty tempty P tstar (ty_emptyform _ (wf_empty _ HC)) (star_c _ HC (hp_here _ _))).
Qed.

(** ** Step 5: [Id(ℙ, outS c, outS (inS 𝟏))], hence [Id(ℙ, 𝟎, 𝟏)]. *)

Lemma ty_Bm2 G : wf G -> isty (Jctx G ZP) Bm2 (kT 0).
Proof.
  intros HG. pose proof (wf_JZP G HG) as HJ. apply decode.
  change (typ (Jctx G ZP)
            (tpi (T (tvar 2)) (tid P (toutS Pc (tapp (Jm (tvar 3) (tvar 2) (tvar 1)) (tvar 0))) (toutS Pc (tvar 0))))
            (tsort (kpi kP (kT (lvl (kG 0)))))).
  assert (Hx : typ (Jctx G ZP) (tvar 2) ZP) by (apply ty_var'; [exact HJ | reflexivity]).
  assert (HC : wf (evar (T (tvar 2)) :: Jctx G ZP)) by (apply wf_ext with (k := kP); [exact HJ | now apply ty_T]).
  apply ty_piform; [now apply ty_T|].
  apply ty_idform; [now apply ty_P | |].
  - apply (ty_outS _ Pc P _ (tapp (tvar 2) tstar)).
    change (typ (evar (T (tvar 2)) :: Jctx G ZP) (tapp (Jm (tvar 3) (tvar 2) (tvar 1)) (tvar 0))
              (inst1 (wk (T (tvar 2))) (tvar 0))).
    apply (ty_app _ _ _ (T (tvar 3)) (wk (T (tvar 2)))).
    + apply ty_Jm; [exact HC | apply ty_var'; [exact HC | reflexivity] ..].
    + apply ty_var'; [exact HC | reflexivity].
  - apply (ty_outS _ Pc P _ (tapp (tvar 3) tstar)). apply ty_var'; [exact HC | reflexivity].
Qed.

Lemma ty_dm2 G : wf G -> typ (evar ZP :: G) dm2 (reflinst Bm2).
Proof.
  intros HG. set (C := evar ZP :: G).
  assert (HC : wf C) by (apply wf_ext with (k := kG 0); [exact HG | now apply ty_ZP]).
  assert (Hz : typ C (tvar 0) ZP) by (apply ty_var'; [exact HC | reflexivity]).
  set (C3 := evar (T (tvar 0)) :: C).
  assert (HC3 : wf C3) by (apply wf_ext with (k := kP); [exact HC | now apply ty_T]).
  assert (Hz3 : typ C3 (tvar 1) ZP) by (apply ty_var'; [exact HC3 | reflexivity]).
  assert (Ht3 : typ C3 (tvar 0) (T (tvar 1))) by (apply ty_var'; [exact HC3 | reflexivity]).
  assert (Hout : typ C3 (toutS Pc (tvar 0)) P) by exact (ty_outS _ Pc P _ (tapp (tvar 1) tstar) Ht3).
  change (typ C (tlam (T (tvar 0)) (trefl (toutS Pc (tvar 0))))
            (tpi (T (tvar 0)) (tid P (toutS Pc (tapp (Jm (tvar 1) (tvar 1) (trefl (tvar 1))) (tvar 0)))
                                     (toutS Pc (tvar 0))))).
  apply (ty_lam C (T (tvar 0)) _ _ kP); [now apply isty_T|].
  apply ty_conv with (A := tid P (toutS Pc (tvar 0)) (toutS Pc (tvar 0))).
  - apply (ty_refl _ P _ (kG 0)); [apply decode; now apply ty_P | exact Hout].
  - apply (tyeq_decode _ _ _ (kT (lvl (kG 0)))). apply eq_sym.
    apply cong_id; [apply eq_refl'; now apply ty_P | | apply eq_refl'; exact Hout].
    apply (cong_outS _ Pc P _ _ (tapp (tvar 1) tstar)).
    (* [transport_refl t ≡ t], by [J-β] and [Π-β]. *)
    apply eq_trans with (b := tapp (tlam (T (tvar 1)) (tvar 0)) (tvar 0)).
    + change (tmeq C3 (tapp (Jm (tvar 1) (tvar 1) (trefl (tvar 1))) (tvar 0))
                (tapp (tlam (T (tvar 1)) (tvar 0)) (tvar 0)) (inst1 (wk (T (tvar 1))) (tvar 0))).
      apply (cong_app _ _ _ _ _ (T (tvar 1)) (wk (T (tvar 1)))); [|apply eq_refl'; exact Ht3].
      change (tmeq C3 (tJ Bm dm (tvar 1) (tvar 1) (trefl (tvar 1))) (inst1 dm (tvar 1))
                (inst3 Bm (tvar 1) (tvar 1) (trefl (tvar 1)))).
      apply (J_beta _ ZP Bm dm (tvar 1) (kG 0) kP).
      * apply decode. now apply ty_ZP.
      * now apply ty_Bm.
      * now apply ty_dm.
      * exact Hz3.
    + change (tmeq C3 (tapp (tlam (T (tvar 1)) (tvar 0)) (tvar 0)) (inst1 (tvar 0) (tvar 0))
                (inst1 (wk (T (tvar 1))) (tvar 0))).
      apply pi_beta; [|exact Ht3].
      apply ty_var'; [|reflexivity]. apply wf_ext with (k := kP); [exact HC3 | now apply ty_T].
Qed.

Lemma ty_r : typ G1 r (tid P (toutS Pc c) (toutS Pc (tinS Pc tunit))).
Proof.
  set (Bc := tid P (toutS Pc (tapp (Jm f g (tvar 1)) (tvar 0))) (toutS Pc (tvar 0))).
  change (typ G1 (tapp (tJ Bm2 dm2 f g (tvar 0)) (tinS Pc tunit)) (inst1 Bc (tinS Pc tunit))).
  apply (ty_app G1 _ _ (T f) Bc); [|exact (ty_inS1 G1 wf_G1)].
  change (typ G1 (tJ Bm2 dm2 f g (tvar 0)) (inst3 Bm2 f g (tvar 0))).
  apply (ty_J G1 ZP Bm2 dm2 f g (tvar 0) (kG 0) (kT 0)).
  - apply decode. exact (ty_ZP _ wf_G1).
  - exact (ty_Bm2 _ wf_G1).
  - exact (ty_dm2 _ wf_G1).
  - exact (ty_f _ wf_G1).
  - exact (ty_g _ wf_G1).
  - exact ty_e.
Qed.

Lemma ty_r' : typ G1 r (tid P tempty tunit).
Proof.
  apply ty_conv with (A := tid P (toutS Pc c) (toutS Pc (tinS Pc tunit))); [exact ty_r|].
  apply (tyeq_decode _ _ _ (kT (lvl (kG 0)))).
  apply cong_id.
  - apply eq_refl'. exact (ty_P _ wf_G1).
  - exact outc_zero.
  - exact (ext_beta G1 Pc P tunit (tapp f tstar) (ty_inS1 G1 wf_G1)).
Qed.

(** ** Step 6: transport [⋆ : 𝟏] to [𝟎]. *)

Lemma ty_Bm3 : isty (Jctx G1 P) Bm3 kP.
Proof.
  pose proof (wf_Jctx G1 P (kG 0) wf_G1 (ty_P _ wf_G1)) as HJ. apply decode.
  change (typ (Jctx G1 P) (tpi (tvar 1) (tvar 3)) (tsort (kpi kP kP))).
  apply ty_piform; [apply ty_var'; [exact HJ | reflexivity]|].
  apply ty_var'; [|reflexivity]. apply wf_ext with (k := kP); [exact HJ|].
  apply ty_var'; [exact HJ | reflexivity].
Qed.

Lemma ty_dm3 : typ (evar P :: G1) dm3 (reflinst Bm3).
Proof.
  assert (HC : wf (evar P :: G1)) by (apply wf_ext with (k := kG 0); [exact wf_G1 | exact (ty_P _ wf_G1)]).
  change (typ (evar P :: G1) (tlam (tvar 0) (tvar 0)) (tpi (tvar 0) (tvar 1))).
  assert (Hz : typ (evar P :: G1) (tvar 0) (tsort kP)) by (apply ty_var'; [exact HC | reflexivity]).
  apply (ty_lam _ (tvar 0) (tvar 0) (tvar 1) kP); [now apply decode|].
  apply ty_var'; [|reflexivity]. apply wf_ext with (k := kP); [exact HC | exact Hz].
Qed.

Theorem ty_bot : typ G1 bot tempty.
Proof.
  change (typ G1 (tapp (tJ Bm3 dm3 tempty tunit r) tstar) (inst1 tempty tstar)).
  apply (ty_app G1 _ _ tunit tempty); [|exact (ty_star _ wf_G1)].
  change (typ G1 (tJ Bm3 dm3 tempty tunit r) (inst3 Bm3 tempty tunit r)).
  apply (ty_J G1 P Bm3 dm3 tempty tunit r (kG 0) kP).
  - apply decode. exact (ty_P _ wf_G1).
  - exact ty_Bm3.
  - exact ty_dm3.
  - exact (ty_emptyform _ wf_G1).
  - exact (ty_unitform _ wf_G1).
  - exact ty_r'.
Qed.

(** ** The theorem *)

(** [⊢ λ(e : Id(𝟎 → ℙ, f, g)). bot : Id(𝟎 → ℙ, f, g) → 𝟎]. *)
Theorem id_f_g_refuted : typ nil (tlam (tid ZP f g) bot) (tpi (tid ZP f g) tempty).
Proof.
  apply (ty_lam nil (tid ZP f g) bot tempty (kT 0)); [|exact ty_bot].
  apply decode. exact (ty_idform nil ZP f g (kG 0) (ty_ZP _ wf_nil) (ty_f _ wf_nil) (ty_g _ wf_nil)).
Qed.

(** Function extensionality for [f] and [g] is refuted. *)
Definition Idx : tm := tid P (tapp f (tvar 0)) (tapp g (tvar 0)).
Definition Pw : tm := tpi tempty Idx.
Definition FE : tm := tpi Pw (tid ZP f g).
Definition pointwise : tm := tlam tempty (texfalso Idx (tvar 0)).
Definition refuter : tm := tlam (tid ZP f g) bot.

Lemma ty_Idx G : wf G -> typ (evar tempty :: G) Idx (tsort (kT 0)).
Proof.
  intros HG. pose proof (wf_empty G HG) as HC.
  assert (Hx : typ (evar tempty :: G) (tvar 0) tempty) by (apply ty_var'; [exact HC | reflexivity]).
  change (typ (evar tempty :: G) Idx (tsort (kT (lvl (kG 0))))).
  apply ty_idform; [now apply ty_P | |].
  - exact (ty_app _ f (tvar 0) tempty P (ty_f _ HC) Hx).
  - exact (ty_app _ g (tvar 0) tempty P (ty_g _ HC) Hx).
Qed.

Lemma ty_Pw G : wf G -> typ G Pw (tsort (kT 0)).
Proof.
  intros HG. change (typ G (tpi tempty Idx) (tsort (kpi kP (kT 0)))).
  apply ty_piform; [now apply ty_emptyform | now apply ty_Idx].
Qed.

Lemma ty_FE : typ nil FE (tsort (kT 0)).
Proof.
  change (typ nil (tpi Pw (tid ZP f g)) (tsort (kpi (kT 0) (kT (lvl (kG 0)))))).
  apply ty_piform; [exact (ty_Pw _ wf_nil)|].
  assert (HC : wf (evar Pw :: nil)) by (apply wf_ext with (k := kT 0); [constructor | exact (ty_Pw _ wf_nil)]).
  exact (ty_idform _ ZP f g (kG 0) (ty_ZP _ HC) (ty_f _ HC) (ty_g _ HC)).
Qed.

Theorem funext_refuted :
  typ nil (tlam FE (tapp refuter (tapp (tvar 0) pointwise))) (tpi FE tempty).
Proof.
  assert (HC : wf (evar FE :: nil)) by (apply wf_ext with (k := kT 0); [constructor | exact ty_FE]).
  apply (ty_lam nil FE _ tempty (kT 0)); [apply decode; exact ty_FE|].
  change (typ (evar FE :: nil) (tapp refuter (tapp (tvar 0) pointwise)) (inst1 tempty (tapp (tvar 0) pointwise))).
  apply (ty_app _ _ _ (tid ZP f g) tempty).
  - change (typ (evar FE :: nil) (wk refuter) (wk (tpi (tid ZP f g) tempty))).
    apply (ty_wk nil refuter _ FE (kT 0) id_f_g_refuted). apply decode. exact ty_FE.
  - change (typ (evar FE :: nil) (tapp (tvar 0) pointwise) (inst1 (tid ZP f g) pointwise)).
    apply (ty_app _ _ _ Pw (tid ZP f g)); [apply ty_var'; [exact HC | reflexivity]|].
    apply (ty_lam _ tempty _ Idx kP); [apply decode; now apply ty_emptyform|].
    apply (ty_exfalso _ (tvar 0) Idx (kT 0)).
    + apply ty_var'; [now apply wf_empty | reflexivity].
    + apply decode. now apply ty_Idx.
Qed.
