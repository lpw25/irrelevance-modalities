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
    6. A third [J] transports [⋆ : 𝟏] to [𝟎].

    Sorts: [ℙ = tsort kP] has sort [usort kP = 𝔾₀]; [𝟎], [𝟏] and
    [𝟎 → 𝟎]-like types are propositions ([kP]); [𝟎 → ℙ] has sort
    [kpi kP (kG 0) = 𝔾₀]; identity types on [ℙ] and on [𝟎 → ℙ] have sort
    [kT (lvl (kG 0)) = 𝕋₀]; and [T(h)], an extension type of [ℙ] along
    [¶_c], has sort [kpred Pc 0 = kP]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing.

(** ** The terms *)

Definition P : tm := tsort kP.
Definition ZP : tm := tpi kP (kG 0) tempty P.
Definition f : tm := tlam (kG 0) tempty tunit.
Definition g : tm := tlam (kG 0) tempty tempty.
Definition T (h : tm) : tm := text Pc (kG 0) P (tapp (kG 0) h tstar).

Definition G1 : ctx := [evar (tid (kG 0) ZP f g) (kT 0)].

(** Transport motive [x, y, p ⊢ T(x) → T(y)], and [z ⊢ λ(t : T z). t]. *)
Definition Bm : tm := tpi kP kP (T (tvar 2)) (T (tvar 2)).
Definition dm : tm := tlam kP (T (tvar 0)) (tvar 0).
Definition Jm (x y p : tm) : tm := tJ (kG 0) kP ZP Bm dm x y p.

(** [c := transport_e (inS 𝟏) : T(g)]. *)
Definition c : tm := tapp kP (Jm f g (tvar 0)) (tinS Pc tunit).

(** In a context ending in [t : T(x)] (so [t] is variable 0):
    [Id(ℙ, outS (transport_p t), outS t)]. *)
Definition Bbody (x y p : tm) : tm :=
  tid (kG 0) P (toutS Pc (tapp (kG 0) y tstar) (tapp kP (Jm x y p) (tvar 0)))
               (toutS Pc (tapp (kG 0) x tstar) (tvar 0)).

(** Second motive: [x, y, p ⊢ Π(t : T(x)). Id(ℙ, outS (transport_p t), outS t)]. *)
Definition Bm2 : tm := tpi kP (kT 0) (T (tvar 2)) (Bbody (tvar 3) (tvar 2) (tvar 1)).
Definition dm2 : tm :=
  tlam (kT 0) (T (tvar 0)) (trefl (kG 0) (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0))).

(** [r : Id(ℙ, outS c, outS (inS 𝟏))]. *)
Definition r : tm := tapp (kT 0) (tJ (kG 0) (kT 0) ZP Bm2 dm2 f g (tvar 0)) (tinS Pc tunit).

(** Third motive: [x, y, p ⊢ y → x], and [z ⊢ λ(t : z). t]. *)
Definition Bm3 : tm := tpi kP kP (tvar 1) (tvar 3).
Definition dm3 : tm := tlam kP (tvar 0) (tvar 0).

(** The final term: [transport_r (⋆) : 𝟎]. *)
Definition bot : tm := tapp kP (tJ (kG 0) kP P Bm3 dm3 tempty tunit r) tstar.

(** ** Helpers *)

Lemma ty_var' G n A k : wf G -> nth_ty G n = Some (A, k) -> typ G (tvar n) A k.
Proof. intros. apply ty_var; [assumption|]. now apply nth_lookup. Qed.

Lemma wf_ext G A k : wf G -> typ G A (tsort k) (usort k) -> wf (evar A k :: G).
Proof. intros. eapply wf_var; [eassumption|]. now apply decode. Qed.

Ltac var := apply ty_var'; [assumption | reflexivity].

(** ** Basic typings, in any well-formed context *)

Lemma ty_P G : wf G -> typ G P (tsort (kG 0)) (usort (kG 0)).
Proof. now apply ty_propform. Qed.

Lemma isty_P G : wf G -> isty G P (kG 0).
Proof. intros. apply decode. now apply ty_P. Qed.

Lemma ty_empty G : wf G -> typ G tempty P (kG 0).
Proof. intros. exact (ty_emptyform G H). Qed.

Lemma ty_unit G : wf G -> typ G tunit P (kG 0).
Proof. intros. exact (ty_unitform G H). Qed.

Lemma isty_empty G : wf G -> isty G tempty kP.
Proof. intros. apply decode. now apply ty_emptyform. Qed.

Lemma wf_empty G : wf G -> wf (evar tempty kP :: G).
Proof. intros H. apply wf_ext; [exact H | now apply ty_emptyform]. Qed.

Lemma wf_unit G : wf G -> wf (evar tunit kP :: G).
Proof. intros H. apply wf_ext; [exact H | now apply ty_unitform]. Qed.

Lemma ty_ZP G : wf G -> typ G ZP (tsort (kG 0)) (usort (kG 0)).
Proof.
  intros HG. exact (ty_piform G tempty P kP (kG 0) (ty_emptyform G HG) (ty_P _ (wf_empty G HG))).
Qed.

Lemma isty_ZP G : wf G -> isty G ZP (kG 0).
Proof. intros. apply decode. now apply ty_ZP. Qed.

Lemma wf_ZP G : wf G -> wf (evar ZP (kG 0) :: G).
Proof. intros. apply wf_ext; [assumption | now apply ty_ZP]. Qed.

Lemma ty_f G : wf G -> typ G f ZP (kG 0).
Proof.
  intros HG. exact (ty_lam G tempty tunit P kP (kG 0) (isty_empty G HG) (ty_unit _ (wf_empty G HG))).
Qed.

Lemma ty_g G : wf G -> typ G g ZP (kG 0).
Proof.
  intros HG. exact (ty_lam G tempty tempty P kP (kG 0) (isty_empty G HG) (ty_empty _ (wf_empty G HG))).
Qed.

(** Under [¶_c], [𝟏 ≅ 𝟎]: by [Ghost-Irr] under [¶_e] (since [ℙ : 𝔾₀]) and
    [Decode-Eq-Erased]. *)
Lemma one_zero_c G : wf G -> haspred G Pc -> tyeq G tunit tempty kP.
Proof.
  intros HG Hc. apply (tyeq_decode_erased G tunit tempty kP Hc).
  assert (HG' : wf (erestr Pe :: G)) by now apply wf_restr.
  apply (ghost_irr _ _ _ (tsort kP) 0).
  - constructor.
  - now apply isty_P.
  - now apply ty_unitform.
  - now apply ty_emptyform.
Qed.

Lemma star_c G : wf G -> haspred G Pc -> typ G tstar tempty kP.
Proof. intros. apply ty_conv with (A := tunit); [now apply ty_star | now apply one_zero_c]. Qed.

(** [h ⋆ : ℙ] under [¶_c]. *)
Lemma ty_hstar G h : wf G -> haspred G Pc -> typ G h ZP (kG 0) -> typ G (tapp (kG 0) h tstar) P (kG 0).
Proof.
  intros HG Hc Hh. change (typ G (tapp (kG 0) h tstar) (inst1 P tstar) (kG 0)).
  apply (ty_app G h tstar tempty P kP (kG 0)).
  - exact Hh.
  - now apply star_c.
  - apply isty_P. now apply wf_empty.
Qed.

(** [T(h) := {ℙ | ¶_c ↪ h ⋆}] is a proposition. *)
Lemma ty_T G h : wf G -> typ G h ZP (kG 0) -> typ G (T h) (tsort kP) (usort kP).
Proof.
  intros HG Hh. apply (ty_extform G Pc P (tapp (kG 0) h tstar) (kG 0)).
  - now apply ty_P.
  - apply ty_hstar; [now apply wf_restr | constructor | now apply ty_wkr].
Qed.

Lemma isty_T G h : wf G -> typ G h ZP (kG 0) -> isty G (T h) kP.
Proof. intros. apply decode. now apply ty_T. Qed.

Lemma wf_T G h : wf G -> typ G h ZP (kG 0) -> wf (evar (T h) kP :: G).
Proof. intros. apply wf_ext; [assumption | now apply ty_T]. Qed.

(** ** The [J] contexts *)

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
  - var.
  - var.
Qed.

Lemma wf_JZP G : wf G -> wf (Jctx G ZP (kG 0)).
Proof. intros HG. apply (wf_Jctx G ZP (kG 0) HG (ty_ZP G HG)). Qed.

(** ** Step 1–3: [c : T(g)] *)

Lemma wf_G1 : wf G1.
Proof.
  apply wf_ext with (k := kT 0); [constructor|].
  exact (ty_idform nil ZP f g (kG 0) (ty_ZP _ wf_nil) (ty_f _ wf_nil) (ty_g _ wf_nil)).
Qed.

Lemma ty_e : typ G1 (tvar 0) (tid (kG 0) ZP f g) (kT 0).
Proof. apply ty_var'; [exact wf_G1 | reflexivity]. Qed.

Lemma ty_Bm G : wf G -> isty (Jctx G ZP (kG 0)) Bm kP.
Proof.
  intros HG. pose proof (wf_JZP G HG) as HJ. apply decode.
  change (typ (Jctx G ZP (kG 0)) (tpi kP kP (T (tvar 2)) (T (tvar 2))) (tsort (kpi kP kP)) (usort (kpi kP kP))).
  assert (Hx : typ (Jctx G ZP (kG 0)) (tvar 2) ZP (kG 0)) by var.
  apply ty_piform; [now apply ty_T|].
  assert (HJ' : wf (evar (T (tvar 2)) kP :: Jctx G ZP (kG 0))) by now apply wf_T.
  apply ty_T; [exact HJ' | var].
Qed.

Lemma ty_dm G : wf G -> typ (evar ZP (kG 0) :: G) dm (reflinst (kG 0) Bm) kP.
Proof.
  intros HG. pose proof (wf_ZP G HG) as HC.
  assert (Hz : typ (evar ZP (kG 0) :: G) (tvar 0) ZP (kG 0)) by var.
  change (typ (evar ZP (kG 0) :: G) (tlam kP (T (tvar 0)) (tvar 0))
            (tpi kP kP (T (tvar 0)) (T (tvar 1))) (kpi kP kP)).
  apply ty_lam; [now apply isty_T|].
  assert (HC' : wf (evar (T (tvar 0)) kP :: evar ZP (kG 0) :: G)) by now apply wf_T.
  var.
Qed.

(** Transport along an identity of functions [𝟎 → ℙ]. *)
Lemma ty_Jm G x y p : wf G -> typ G x ZP (kG 0) -> typ G y ZP (kG 0) ->
  typ G p (tid (kG 0) ZP x y) (kT 0) ->
  typ G (Jm x y p) (arrow kP kP (T x) (T y)) kP.
Proof.
  intros HG Hx Hy Hp. change (typ G (tJ (kG 0) kP ZP Bm dm x y p) (inst3 Bm x y p) kP).
  apply (ty_J G ZP Bm dm x y p (kG 0) kP).
  - now apply isty_ZP.
  - now apply ty_Bm.
  - now apply ty_dm.
  - exact Hx.
  - exact Hy.
  - exact Hp.
Qed.

(** [𝟏 ≡ f ⋆ : ℙ] under [¶_c]. *)
Lemma one_eq_fstar G : wf G -> tmeq (erestr Pc :: G) tunit (tapp (kG 0) f tstar) P (kG 0).
Proof.
  intros HG. apply eq_sym.
  assert (HC : wf (erestr Pc :: G)) by now apply wf_restr.
  exact (pi_beta (erestr Pc :: G) tempty tunit P tstar kP (kG 0)
           (ty_unit _ (wf_empty _ HC)) (star_c _ HC (hp_here _ _))).
Qed.

Lemma ty_inS1 G : wf G -> typ G (tinS Pc tunit) (T f) kP.
Proof.
  intros HG. exact (ty_inS G Pc P tunit (tapp (kG 0) f tstar) (kG 0) (ty_unit G HG) (one_eq_fstar G HG)).
Qed.

Lemma ty_c : typ G1 c (T g) kP.
Proof.
  change (typ G1 (tapp kP (Jm f g (tvar 0)) (tinS Pc tunit)) (inst1 (wk (T g)) (tinS Pc tunit)) kP).
  apply (ty_app G1 _ _ (T f) (wk (T g)) kP kP).
  - exact (ty_Jm G1 f g (tvar 0) wf_G1 (ty_f _ wf_G1) (ty_g _ wf_G1) ty_e).
  - exact (ty_inS1 G1 wf_G1).
  - change (isty (evar (T f) kP :: G1) (T g) kP).
    assert (HC : wf (evar (T f) kP :: G1)) by exact (wf_T _ _ wf_G1 (ty_f _ wf_G1)).
    exact (isty_T _ _ HC (ty_g _ HC)).
Qed.

(** ** Step 4: [outS c ≡ 𝟎], by [Ext-Irr] under [¶_c] and [Eq-Contracted]. *)

Lemma outc_zero : tmeq G1 (toutS Pc (tapp (kG 0) g tstar) c) tempty P (kG 0).
Proof.
  assert (HC : wf (erestr Pc :: G1)) by (apply wf_restr; exact wf_G1).
  assert (HCC : wf (erestr Pc :: erestr Pc :: G1)) by (apply wf_restr; exact HC).
  apply (eq_contracted G1 _ _ P (kG 0)).
  - exact (ty_outS G1 Pc P c (tapp (kG 0) g tstar) (kG 0) ty_c
             (ty_hstar _ g HC (hp_here _ _) (ty_g _ HC)) (isty_P _ wf_G1)).
  - exact (ty_empty _ wf_G1).
  - apply eq_trans with (b := tapp (kG 0) g tstar).
    + exact (ext_irr _ Pc P c (tapp (kG 0) g tstar) (kG 0) (hp_here _ _) (ty_wkr _ _ _ _ _ ty_c)
               (ty_hstar _ g HCC (hp_here _ _) (ty_g _ HCC))).
    + exact (pi_beta _ tempty tempty P tstar kP (kG 0) (ty_empty _ (wf_empty _ HC)) (star_c _ HC (hp_here _ _))).
Qed.

(** ** Step 5: [Id(ℙ, outS c, outS (inS 𝟏))], hence [Id(ℙ, 𝟎, 𝟏)]. *)

(** The body of the second motive is a type, for any [p : Id(𝟎 → ℙ, x, y)].
    The equation [(wk (wk y))[0/0] = wk y] holds for every [y], but Syntax.v
    has no substitution lemmas; it is assumed here, and discharged by
    computation at each (concrete) use. *)
Lemma ty_Bbody G x y p : wf G -> typ G x ZP (kG 0) -> typ G y ZP (kG 0) ->
  typ G p (tid (kG 0) ZP x y) (kT 0) ->
  inst1 (wk (wk y)) (tvar 0) = wk y ->
  typ (evar (T x) kP :: G) (Bbody (wk x) (wk y) (wk p)) (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG Hx Hy Hp Hyw.
  assert (HisT : isty G (T x) kP) by now apply isty_T.
  assert (HC : wf (evar (T x) kP :: G)) by now apply wf_T.
  assert (Hx' : typ (evar (T x) kP :: G) (wk x) ZP (kG 0)) by exact (ty_wk _ _ _ _ _ _ Hx HisT).
  assert (Hy' : typ (evar (T x) kP :: G) (wk y) ZP (kG 0)) by exact (ty_wk _ _ _ _ _ _ Hy HisT).
  assert (Hp' : typ (evar (T x) kP :: G) (wk p) (tid (kG 0) ZP (wk x) (wk y)) (kT 0))
    by exact (ty_wk _ _ _ _ _ _ Hp HisT).
  assert (Ht : typ (evar (T x) kP :: G) (tvar 0) (T (wk x)) kP) by var.
  assert (HCr : wf (erestr Pc :: evar (T x) kP :: G)) by now apply wf_restr.
  unfold Bbody.
  change (typ (evar (T x) kP :: G)
            (tid (kG 0) P (toutS Pc (tapp (kG 0) (wk y) tstar) (tapp kP (Jm (wk x) (wk y) (wk p)) (tvar 0)))
               (toutS Pc (tapp (kG 0) (wk x) tstar) (tvar 0)))
            (tsort (kT (lvl (kG 0)))) (usort (kT (lvl (kG 0))))).
  apply ty_idform; [now apply ty_P | |].
  - apply (ty_outS _ Pc P _ (tapp (kG 0) (wk y) tstar) (kG 0)).
    + change (typ (evar (T x) kP :: G) (tapp kP (Jm (wk x) (wk y) (wk p)) (tvar 0))
                (T (wk y)) kP).
      rewrite <- Hyw at 2.
      change (typ (evar (T x) kP :: G) (tapp kP (Jm (wk x) (wk y) (wk p)) (tvar 0))
                (inst1 (wk (T (wk y))) (tvar 0)) kP).
      apply (ty_app _ _ _ (T (wk x)) (wk (T (wk y))) kP kP).
      * exact (ty_Jm _ _ _ _ HC Hx' Hy' Hp').
      * exact Ht.
      * change (isty (evar (T (wk x)) kP :: evar (T x) kP :: G) (T (wk (wk y))) kP).
        assert (HisT' : isty (evar (T x) kP :: G) (T (wk x)) kP) by now apply isty_T.
        apply isty_T; [now apply wf_T | exact (ty_wk _ _ _ _ _ _ Hy' HisT')].
    + exact (ty_hstar _ (wk y) HCr (hp_here _ _) (ty_wkr _ _ _ _ _ Hy')).
    + now apply isty_P.
  - apply (ty_outS _ Pc P _ (tapp (kG 0) (wk x) tstar) (kG 0)).
    + exact Ht.
    + exact (ty_hstar _ (wk x) HCr (hp_here _ _) (ty_wkr _ _ _ _ _ Hx')).
    + now apply isty_P.
Qed.

Lemma ty_Bm2 G : wf G -> isty (Jctx G ZP (kG 0)) Bm2 (kT 0).
Proof.
  intros HG. pose proof (wf_JZP G HG) as HJ. apply decode.
  assert (Hx : typ (Jctx G ZP (kG 0)) (tvar 2) ZP (kG 0)) by var.
  assert (Hy : typ (Jctx G ZP (kG 0)) (tvar 1) ZP (kG 0)) by var.
  assert (Hp : typ (Jctx G ZP (kG 0)) (tvar 0) (tid (kG 0) ZP (tvar 2) (tvar 1)) (kT 0)) by var.
  change (typ (Jctx G ZP (kG 0))
            (tpi kP (kT 0) (T (tvar 2)) (Bbody (wk (tvar 2)) (wk (tvar 1)) (wk (tvar 0))))
            (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply ty_piform; [now apply ty_T | exact (ty_Bbody _ _ _ _ HJ Hx Hy Hp eq_refl)].
Qed.

Lemma ty_dm2 G : wf G -> typ (evar ZP (kG 0) :: G) dm2 (reflinst (kG 0) Bm2) (kT 0).
Proof.
  intros HG. set (C := evar ZP (kG 0) :: G).
  assert (HC : wf C) by now apply wf_ZP.
  assert (Hz : typ C (tvar 0) ZP (kG 0)) by var.
  set (C3 := evar (T (tvar 0)) kP :: C).
  assert (HC3 : wf C3) by now apply wf_T.
  assert (Hz3 : typ C3 (tvar 1) ZP (kG 0)) by var.
  assert (Ht3 : typ C3 (tvar 0) (T (tvar 1)) kP) by var.
  assert (HC3r : wf (erestr Pc :: C3)) by now apply wf_restr.
  assert (Hb3 : typ (erestr Pc :: C3) (tapp (kG 0) (tvar 1) tstar) P (kG 0))
    by exact (ty_hstar _ _ HC3r (hp_here _ _) (ty_wkr _ _ _ _ _ Hz3)).
  assert (Hout : typ C3 (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0)) P (kG 0))
    by exact (ty_outS _ Pc P _ _ (kG 0) Ht3 Hb3 (isty_P _ HC3)).
  change (typ C (tlam (kT 0) (T (tvar 0)) (trefl (kG 0) (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0))))
            (tpi kP (kT 0) (T (tvar 0))
               (tid (kG 0) P
                  (toutS Pc (tapp (kG 0) (tvar 1) tstar)
                     (tapp kP (Jm (tvar 1) (tvar 1) (trefl (kG 0) (tvar 1))) (tvar 0)))
                  (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0))))
            (kpi kP (kT 0))).
  apply (ty_lam C (T (tvar 0)) _ _ kP (kT 0)); [now apply isty_T|].
  apply ty_conv with (A := tid (kG 0) P (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0))
                                       (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0))).
  - exact (ty_refl _ P _ (kG 0) (isty_P _ HC3) Hout).
  - apply (tyeq_decode _ _ _ (kT 0)). apply eq_sym.
    refine (cong_id _ _ _ _ _ _ _ (kG 0) _ _ _); [apply eq_refl'; now apply ty_P | | apply eq_refl'; exact Hout].
    apply (cong_outS _ Pc P _ _ (tapp (kG 0) (tvar 1) tstar) (tapp (kG 0) (tvar 1) tstar) (kG 0));
      [| apply eq_refl'; exact Hb3 | now apply isty_P].
    change (tmeq C3 (tapp kP (Jm (tvar 1) (tvar 1) (trefl (kG 0) (tvar 1))) (tvar 0)) (tvar 0) (T (tvar 1)) kP).
    (* [transport_refl t ≡ t], by [J-β] and [Π-β]. *)
    apply eq_trans with (b := tapp kP (tlam kP (T (tvar 1)) (tvar 0)) (tvar 0)).
    + change (tmeq C3 (tapp kP (Jm (tvar 1) (tvar 1) (trefl (kG 0) (tvar 1))) (tvar 0))
                (tapp kP (tlam kP (T (tvar 1)) (tvar 0)) (tvar 0)) (inst1 (wk (T (tvar 1))) (tvar 0)) kP).
      apply (cong_app _ _ _ _ _ (T (tvar 1)) (wk (T (tvar 1))) kP kP).
      * change (tmeq C3 (tJ (kG 0) kP ZP Bm dm (tvar 1) (tvar 1) (trefl (kG 0) (tvar 1))) (inst1 dm (tvar 1))
                  (inst3 Bm (tvar 1) (tvar 1) (trefl (kG 0) (tvar 1))) kP).
        apply (J_beta _ ZP Bm dm (tvar 1) (kG 0) kP).
        -- now apply isty_ZP.
        -- now apply ty_Bm.
        -- now apply ty_dm.
        -- exact Hz3.
      * apply eq_refl'; exact Ht3.
      * change (isty (evar (T (tvar 1)) kP :: C3) (T (tvar 2)) kP).
        assert (HC4 : wf (evar (T (tvar 1)) kP :: C3)) by now apply wf_T.
        apply isty_T; [exact HC4 | var].
    + change (tmeq C3 (tapp kP (tlam kP (T (tvar 1)) (tvar 0)) (tvar 0)) (inst1 (tvar 0) (tvar 0))
                (inst1 (wk (T (tvar 1))) (tvar 0)) kP).
      apply (pi_beta C3 (T (tvar 1)) (tvar 0) (wk (T (tvar 1))) (tvar 0) kP kP); [|exact Ht3].
      assert (HC4 : wf (evar (T (tvar 1)) kP :: C3)) by now apply wf_T.
      var.
Qed.

Lemma ty_r : typ G1 r (tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) c)
                                   (toutS Pc (tapp (kG 0) f tstar) (tinS Pc tunit))) (kT 0).
Proof.
  change (typ G1 (tapp (kT 0) (tJ (kG 0) (kT 0) ZP Bm2 dm2 f g (tvar 0)) (tinS Pc tunit))
            (inst1 (Bbody (wk f) (wk g) (wk (tvar 0))) (tinS Pc tunit)) (kT 0)).
  apply (ty_app G1 _ _ (T f) (Bbody (wk f) (wk g) (wk (tvar 0))) kP (kT 0)).
  - change (typ G1 (tJ (kG 0) (kT 0) ZP Bm2 dm2 f g (tvar 0)) (inst3 Bm2 f g (tvar 0)) (kT 0)).
    apply (ty_J G1 ZP Bm2 dm2 f g (tvar 0) (kG 0) (kT 0)).
    + exact (isty_ZP _ wf_G1).
    + exact (ty_Bm2 _ wf_G1).
    + exact (ty_dm2 _ wf_G1).
    + exact (ty_f _ wf_G1).
    + exact (ty_g _ wf_G1).
    + exact ty_e.
  - exact (ty_inS1 G1 wf_G1).
  - apply decode. exact (ty_Bbody G1 f g (tvar 0) wf_G1 (ty_f _ wf_G1) (ty_g _ wf_G1) ty_e eq_refl).
Qed.

Lemma ty_r' : typ G1 r (tid (kG 0) P tempty tunit) (kT 0).
Proof.
  apply ty_conv with (A := tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) c)
                                       (toutS Pc (tapp (kG 0) f tstar) (tinS Pc tunit))); [exact ty_r|].
  apply (tyeq_decode _ _ _ (kT 0)).
  refine (cong_id _ _ _ _ _ _ _ (kG 0) _ _ _).
  - apply eq_refl'. exact (ty_P _ wf_G1).
  - exact outc_zero.
  - exact (ext_beta G1 Pc P tunit (tapp (kG 0) f tstar) (kG 0) (ty_unit _ wf_G1)
             (one_eq_fstar _ wf_G1) (ty_inS1 G1 wf_G1)).
Qed.

(** ** Step 6: transport [⋆ : 𝟏] to [𝟎]. *)

Lemma ty_Bm3 : isty (Jctx G1 P (kG 0)) Bm3 kP.
Proof.
  pose proof (wf_Jctx G1 P (kG 0) wf_G1 (ty_P _ wf_G1)) as HJ. apply decode.
  change (typ (Jctx G1 P (kG 0)) (tpi kP kP (tvar 1) (tvar 3)) (tsort (kpi kP kP)) (usort (kpi kP kP))).
  assert (Hy : typ (Jctx G1 P (kG 0)) (tvar 1) (tsort kP) (usort kP)) by var.
  apply ty_piform; [exact Hy|].
  assert (HC : wf (evar (tvar 1) kP :: Jctx G1 P (kG 0))) by (apply wf_ext; [exact HJ | exact Hy]).
  var.
Qed.

Lemma ty_dm3 : typ (evar P (kG 0) :: G1) dm3 (reflinst (kG 0) Bm3) kP.
Proof.
  assert (HC : wf (evar P (kG 0) :: G1)) by (apply wf_ext; [exact wf_G1 | exact (ty_P _ wf_G1)]).
  change (typ (evar P (kG 0) :: G1) (tlam kP (tvar 0) (tvar 0)) (tpi kP kP (tvar 0) (tvar 1)) (kpi kP kP)).
  assert (Hz : typ (evar P (kG 0) :: G1) (tvar 0) (tsort kP) (usort kP)) by var.
  apply (ty_lam _ (tvar 0) (tvar 0) (tvar 1) kP kP); [now apply decode|].
  assert (HC' : wf (evar (tvar 0) kP :: evar P (kG 0) :: G1)) by (apply wf_ext; [exact HC | exact Hz]).
  var.
Qed.

(** The main result: in the context [e : Id(𝟎 → ℙ, f, g)], [bot : 𝟎]. *)
Theorem ty_bot : typ G1 bot tempty kP.
Proof.
  change (typ G1 (tapp kP (tJ (kG 0) kP P Bm3 dm3 tempty tunit r) tstar) (inst1 tempty tstar) kP).
  apply (ty_app G1 _ _ tunit tempty kP kP).
  - change (typ G1 (tJ (kG 0) kP P Bm3 dm3 tempty tunit r) (inst3 Bm3 tempty tunit r) kP).
    apply (ty_J G1 P Bm3 dm3 tempty tunit r (kG 0) kP).
    + exact (isty_P _ wf_G1).
    + exact ty_Bm3.
    + exact ty_dm3.
    + exact (ty_empty _ wf_G1).
    + exact (ty_unit _ wf_G1).
    + exact ty_r'.
  - exact (ty_star _ wf_G1).
  - exact (isty_empty _ (wf_unit _ wf_G1)).
Qed.

(** ** The theorem *)

(** [⊢ λ(e : Id(𝟎 → ℙ, f, g)). bot : Id(𝟎 → ℙ, f, g) → 𝟎]. *)
Theorem id_f_g_refuted :
  typ nil (tlam kP (tid (kG 0) ZP f g) bot) (tpi (kT 0) kP (tid (kG 0) ZP f g) tempty) kP.
Proof.
  change (typ nil (tlam kP (tid (kG 0) ZP f g) bot) (tpi (kT 0) kP (tid (kG 0) ZP f g) tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil (tid (kG 0) ZP f g) bot tempty (kT 0) kP); [|exact ty_bot].
  apply decode. exact (ty_idform nil ZP f g (kG 0) (ty_ZP _ wf_nil) (ty_f _ wf_nil) (ty_g _ wf_nil)).
Qed.

(** Function extensionality for [f] and [g] is refuted. *)
Definition Idx : tm := tid (kG 0) P (tapp (kG 0) f (tvar 0)) (tapp (kG 0) g (tvar 0)).
Definition Pw : tm := tpi kP (kT 0) tempty Idx.
Definition FE : tm := tpi (kT 0) (kT 0) Pw (tid (kG 0) ZP f g).
Definition pointwise : tm := tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)).
Definition refuter : tm := tlam kP (tid (kG 0) ZP f g) bot.

Lemma ty_Idx G : wf G -> typ (evar tempty kP :: G) Idx (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_empty G HG) as HC.
  assert (Hx : typ (evar tempty kP :: G) (tvar 0) tempty kP) by var.
  assert (HP : isty (evar tempty kP :: evar tempty kP :: G) P (kG 0)) by (apply isty_P; now apply wf_empty).
  change (typ (evar tempty kP :: G) Idx (tsort (kT (lvl (kG 0)))) (usort (kT (lvl (kG 0))))).
  apply ty_idform; [now apply ty_P | |].
  - exact (ty_app _ f (tvar 0) tempty P kP (kG 0) (ty_f _ HC) Hx HP).
  - exact (ty_app _ g (tvar 0) tempty P kP (kG 0) (ty_g _ HC) Hx HP).
Qed.

Lemma ty_Pw G : wf G -> typ G Pw (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. change (typ G (tpi kP (kT 0) tempty Idx) (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply ty_piform; [now apply ty_emptyform | now apply ty_Idx].
Qed.

Lemma ty_FE : typ nil FE (tsort (kT 0)) (usort (kT 0)).
Proof.
  change (typ nil (tpi (kT 0) (kT 0) Pw (tid (kG 0) ZP f g)) (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
  apply ty_piform; [exact (ty_Pw _ wf_nil)|].
  assert (HC : wf (evar Pw (kT 0) :: nil)) by (apply wf_ext; [constructor | exact (ty_Pw _ wf_nil)]).
  exact (ty_idform _ ZP f g (kG 0) (ty_ZP _ HC) (ty_f _ HC) (ty_g _ HC)).
Qed.

Theorem funext_refuted :
  typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))) (tpi (kT 0) kP FE tempty) kP.
Proof.
  assert (HC : wf (evar FE (kT 0) :: nil)) by (apply wf_ext; [constructor | exact ty_FE]).
  change (typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise)))
            (tpi (kT 0) kP FE tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil FE _ tempty (kT 0) kP); [apply decode; exact ty_FE|].
  assert (HidC : typ (evar FE (kT 0) :: nil) (tid (kG 0) ZP f g) (tsort (kT 0)) (usort (kT 0)))
    by exact (ty_idform _ ZP f g (kG 0) (ty_ZP _ HC) (ty_f _ HC) (ty_g _ HC)).
  change (typ (evar FE (kT 0) :: nil) (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))
            (inst1 tempty (tapp (kT 0) (tvar 0) pointwise)) kP).
  apply (ty_app _ _ _ (tid (kG 0) ZP f g) tempty (kT 0) kP).
  - change (typ (evar FE (kT 0) :: nil) (wk refuter) (wk (tpi (kT 0) kP (tid (kG 0) ZP f g) tempty)) kP).
    apply (ty_wk nil refuter _ kP FE (kT 0) id_f_g_refuted). apply decode. exact ty_FE.
  - change (typ (evar FE (kT 0) :: nil) (tapp (kT 0) (tvar 0) pointwise)
              (inst1 (tid (kG 0) ZP f g) pointwise) (kT 0)).
    apply (ty_app _ _ _ Pw (tid (kG 0) ZP f g) (kT 0) (kT 0)).
    + var.
    + change (typ (evar FE (kT 0) :: nil) (tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)))
                (tpi kP (kT 0) tempty Idx) (kpi kP (kT 0))).
      apply (ty_lam _ tempty _ Idx kP (kT 0)); [now apply isty_empty|].
      apply (ty_exfalso _ (tvar 0) Idx (kT 0)).
      * apply ty_var'; [now apply wf_empty | reflexivity].
      * apply decode. now apply ty_Idx.
    + apply decode.
      assert (HC' : wf (evar Pw (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | now apply ty_Pw]).
      exact (ty_idform _ ZP f g (kG 0) (ty_ZP _ HC') (ty_f _ HC') (ty_g _ HC')).
  - apply decode.
    assert (HC' : wf (evar (tid (kG 0) ZP f g) (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | exact HidC]).
    exact (ty_emptyform _ HC').
Qed.

Print Assumptions ty_bot.
Print Assumptions id_f_g_refuted.
Print Assumptions funext_refuted.
