(** * IGTT♭ refutes structural function extensionality, syntactically.

    The derivation from the paper, carried out in the deep embedding
    (Typing.v), at [♭]. Let [f := λ(x : 𝟎). 𝟏] and [g := λ(x : 𝟎). 𝟎] of
    type [𝟎 → ℙ]. In the context [e : Id(♭(𝟎 → ℙ), f♭, g♭)] we derive a
    term of type [𝟎]. Extension types are crisp, so the families below
    are formed by [let u♭ ≔ x in …] over [x : ♭(𝟎 → ℙ)]; for the ordinary
    identity type [Id(𝟎 → ℙ, f, g)] there is no such family, and IGTT♭ is
    consistent with function extensionality.

    1. Under [¶_c], [⋆ : 𝟎], since [𝟏 ≅ 𝟎] by [Ghost-Irr] and
       [Decode-Eq-Erased].
    2. [T(u) := {ℙ | ¶_c ↪ u ⋆}] is a well-formed proposition for crisp
       [u], and [inS 𝟏 : T(f)].
    3. Transporting along [e] in [x ↦ let u♭ ≔ x in T(u)] gives [c : T(g)].
    4. [Ext-Irr] and [Eq-Contracted] give [outS c ≡ 𝟎].
    5. Transporting [λt. refl 𝟏] along [e] in
       [x ↦ let u♭ ≔ x in Π(t : T(u)). Id(ℙ, outS t, 𝟏)] and applying it to
       [c] gives [Id(ℙ, outS c, 𝟏)], hence [Id(ℙ, 𝟎, 𝟏)].
    6. A third [J] transports [⋆ : 𝟏] to [𝟎].

    Sorts: [ℙ = tsort kP] has sort [usort kP = 𝔾₀]; [𝟎], [𝟏] and
    [𝟎 → 𝟎]-like types are propositions ([kP]); [𝟎 → ℙ] has sort
    [kpi kP (kG 0) = 𝔾₀]; identity types on [ℙ] and on [𝟎 → ℙ] have sort
    [kT (lvl (kG 0)) = 𝕋₀]; and [T(h)], an extension type of [ℙ] along
    [¶_c], has sort [kpred Pc 0 = kP]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Ltac lkJ := unfold Jctx; lk.

(** ** The terms *)

Definition P : tm := tsort kP.
Definition ZP : tm := tpi kP (kG 0) tempty P.
Definition f : tm := tlam (kG 0) tempty tunit.
Definition g : tm := tlam (kG 0) tempty tempty.
Definition T (h : tm) : tm := text Pc (kG 0) P (tapp (kG 0) h tstar).

(** ** Helpers *)

Lemma ty_var' G n A k : wf G -> nolock G -> nth_ty G n = Some (A, k) -> typ G (tvar n) A k.
Proof. intros. apply ty_var; [assumption|]. now apply nth_lookup. Qed.

Lemma wf_ext G A k : wf G -> typ G A (tsort k) (usort k) -> wf (evar A k :: G).
Proof. intros. eapply wf_var; [eassumption|]. now apply decode. Qed.

Ltac var := first [ apply ty_var'; [assumption | exact I | reflexivity]
                  | apply ty_var; [assumption | lkJ] ].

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

(** [T(h) := {ℙ | ¶_c ↪ h ⋆}] is a proposition, for crisp [h]. *)
Lemma ty_T G h : wf G -> typ (elock Mflat :: G) h ZP (kG 0) -> typ G (T h) (tsort kP) (usort kP).
Proof.
  intros HG Hh. assert (HL : wf (elock Mflat :: G)) by now apply wf_lock.
  apply (ty_extform G Pc P (tapp (kG 0) h tstar) (kG 0)).
  - now apply ty_P.
  - apply ty_hstar; [now apply wf_restr | constructor | now apply ty_wkr].
Qed.

Lemma isty_T G h : wf G -> typ (elock Mflat :: G) h ZP (kG 0) -> isty G (T h) kP.
Proof. intros. apply decode. now apply ty_T. Qed.

Lemma wf_T G h : wf G -> typ (elock Mflat :: G) h ZP (kG 0) -> wf (evar (T h) kP :: G).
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
  - apply ty_var; [exact H2 | lkJ].
  - apply ty_var; [exact H2 | lkJ].
Qed.

(** ** [♭(𝟎 → ℙ)] and its crisp points *)

Definition FZP : tm := tflat (kG 0) ZP.
Definition fb : tm := tfint f.
Definition gb : tm := tfint g.

Lemma ty_FZP G : wf G -> typ G FZP (tsort (kG 0)) (usort (kG 0)).
Proof. intros HG. apply ty_flatform. apply ty_ZP. now apply wf_lock. Qed.

Lemma isty_FZP G : wf G -> isty G FZP (kG 0).
Proof. intros. apply decode. now apply ty_FZP. Qed.

Lemma ty_fb G : wf G -> typ G fb FZP (kG 0).
Proof. intros HG. apply ty_fint; [apply isty_ZP | apply ty_f]; now apply wf_lock. Qed.

Lemma ty_gb G : wf G -> typ G gb FZP (kG 0).
Proof. intros HG. apply ty_fint; [apply isty_ZP | apply ty_g]; now apply wf_lock. Qed.

Lemma wf_crispZP G : wf G -> wf (ecrisp ZP (kG 0) :: G).
Proof. intros HG. apply wf_crisp; [exact HG | apply isty_ZP; now apply wf_lock]. Qed.

(** The crisp variable is usable under a [♭]-lock. *)
Lemma ty_u G : wf G -> typ (elock Mflat :: ecrisp ZP (kG 0) :: G) (tvar 0) ZP (kG 0).
Proof.
  intros HG. apply ty_var; [apply wf_lock; now apply wf_crispZP|].
  lkJ.
Qed.

(** ** Families over [♭(𝟎 → ℙ)], by [let u♭ ≔ x in N] *)

Section Fam.
  Variables (k : kind) (N : tm).
  Hypothesis HN : forall G, wf G -> typ (ecrisp ZP (kG 0) :: G) N (tsort k) (usort k).
  Hypothesis HU : forall G, wf G -> typ G (tsort k) (tsort (usort k)) (usort (usort k)).
  Hypothesis Hr : forall r, ren (upr r) N = N.
  Hypothesis Hs : forall s, subst (ups s) N = N.

  Definition Fam (x : tm) : tm := tflet (usort k) (kG 0) ZP (tsort k) x N.

  Lemma ren_Fam r x : ren r (Fam x) = Fam (ren r x).
  Proof. unfold Fam. cbn. rewrite Hr. reflexivity. Qed.

  Lemma subst_Fam s x : subst s (Fam x) = Fam (subst s x).
  Proof. unfold Fam. cbn. rewrite Hs. reflexivity. Qed.

  Lemma ty_Fam G x : wf G -> typ G x FZP (kG 0) -> typ G (Fam x) (tsort k) (usort k).
  Proof.
    intros HG Hx. change (typ G (tflet (usort k) (kG 0) ZP (tsort k) x N) (inst1 (tsort k) x) (usort k)).
    apply (ty_flet G ZP (tsort k) x N (kG 0) (usort k)).
    - apply isty_ZP. now apply wf_lock.
    - apply decode. apply HU. apply wf_var; [exact HG | exact (isty_FZP G HG)].
    - exact Hx.
    - exact (HN G HG).
  Qed.

  Lemma isty_Fam G x : wf G -> typ G x FZP (kG 0) -> isty G (Fam x) k.
  Proof. intros. apply decode. now apply ty_Fam. Qed.

  Lemma Fam_beta G a : wf G -> typ (elock Mflat :: G) a ZP (kG 0) ->
    tmeq G (Fam (tfint a)) (inst1 N a) (tsort k) (usort k).
  Proof.
    intros HG Ha. change (tmeq G (tflet (usort k) (kG 0) ZP (tsort k) (tfint a) N) (inst1 N a) (inst1 (tsort k) (tfint a)) (usort k)).
    apply (flat_beta G ZP (tsort k) a N (kG 0) (usort k)).
    - apply isty_ZP. now apply wf_lock.
    - apply decode. apply HU. apply wf_var; [exact HG | exact (isty_FZP G HG)].
    - exact Ha.
    - exact (HN G HG).
  Qed.

  (** Transport along [Id(♭(𝟎 → ℙ), x, y)]. *)
  Definition Bmk : tm := tpi k k (Fam (tvar 2)) (Fam (tvar 2)).
  Definition dmk : tm := tlam k (Fam (tvar 0)) (tvar 0).
  Definition Jk (x y p : tm) : tm := tJ (kG 0) (kpi k k) FZP Bmk dmk x y p.

  Lemma wf_JFZP G : wf G -> wf (Jctx G FZP (kG 0)).
  Proof. intros HG. exact (wf_Jctx G FZP (kG 0) HG (ty_FZP G HG)). Qed.

  Lemma ty_Bmk G : wf G -> isty (Jctx G FZP (kG 0)) Bmk (kpi k k).
  Proof.
    intros HG. pose proof (wf_JFZP G HG) as HJ. apply decode. unfold Bmk.
    assert (Hx : typ (Jctx G FZP (kG 0)) (tvar 2) FZP (kG 0)) by (apply ty_var; [exact HJ | lkJ]).
    apply ty_piform; [now apply ty_Fam|].
    assert (HJ' : wf (evar (Fam (tvar 2)) k :: Jctx G FZP (kG 0))) by (apply wf_ext; [exact HJ | now apply ty_Fam]).
    apply ty_Fam; [exact HJ' | apply ty_var; [exact HJ' | lkJ]].
  Qed.

  Lemma ty_dmk G : wf G -> typ (evar FZP (kG 0) :: G) dmk (reflinst (kG 0) Bmk) (kpi k k).
  Proof.
    intros HG. assert (HC : wf (evar FZP (kG 0) :: G)) by (apply wf_ext; [exact HG | now apply ty_FZP]).
    assert (Hz : typ (evar FZP (kG 0) :: G) (tvar 0) FZP (kG 0)) by (apply ty_var; [exact HC | lkJ]).
    unfold reflinst, Bmk, dmk. cbn [subst]. rewrite !subst_Fam. cbn.
    apply ty_lam; [now apply isty_Fam|].
    assert (HC' : wf (evar (Fam (tvar 0)) k :: evar FZP (kG 0) :: G)) by (apply wf_ext; [exact HC | now apply ty_Fam]).
    apply ty_var; [exact HC'|]. replace (Fam (tvar 1)) with (wk (Fam (tvar 0))) by (unfold wk; rewrite ren_Fam; reflexivity).
    apply look_here.
  Qed.

  Lemma ty_Jk G x y p : wf G -> typ G x FZP (kG 0) -> typ G y FZP (kG 0) ->
    typ G p (tid (kG 0) FZP x y) (kT 0) ->
    typ G (Jk x y p) (arrow k k (Fam x) (Fam y)) (kpi k k).
  Proof.
    intros HG Hx Hy Hp.
    replace (arrow k k (Fam x) (Fam y)) with (inst3 Bmk x y p)
      by (unfold inst3, Bmk, arrow, wk; cbn [subst]; rewrite !subst_Fam, ren_Fam; reflexivity).
    apply (ty_J G FZP Bmk dmk x y p (kG 0) (kpi k k)).
    - now apply isty_FZP.
    - now apply ty_Bmk.
    - now apply ty_dmk.
    - exact Hx.
    - exact Hy.
    - exact Hp.
  Qed.

  (** [transport_e d : N[g]] for [d : N[f]]. *)
  Lemma ty_transport G e d : wf G -> typ G e (tid (kG 0) FZP fb gb) (kT 0) -> typ G d (inst1 N f) k ->
    typ G (tapp k (Jk fb gb e) d) (inst1 N g) k.
  Proof.
    intros HG He Hd.
    assert (Hg : tmeq G (Fam gb) (inst1 N g) (tsort k) (usort k))
      by (apply Fam_beta; [exact HG | apply ty_g; now apply wf_lock]).
    assert (Hf : tmeq G (Fam fb) (inst1 N f) (tsort k) (usort k))
      by (apply Fam_beta; [exact HG | apply ty_f; now apply wf_lock]).
    apply ty_conv with (A := Fam gb); [| now apply tyeq_decode].
    rewrite <- (inst1_wk (Fam gb) d).
    apply (ty_app G _ d (Fam fb) (wk (Fam gb)) k k).
    - replace (kpi k k) with (kpi k k) by reflexivity.
      exact (ty_Jk G fb gb e HG (ty_fb G HG) (ty_gb G HG) He).
    - apply ty_conv with (A := inst1 N f); [exact Hd|]. apply tyeq_decode. now apply eq_sym.
    - unfold wk. rewrite ren_Fam. apply isty_Fam; [apply wf_ext; [exact HG | apply ty_Fam; [exact HG | apply ty_fb; exact HG]]|].
      change (typ (evar (Fam fb) k :: G) (wk gb) (wk FZP) (kG 0)). apply ty_wk; [now apply ty_gb | now apply isty_Fam, ty_fb].
  Qed.
End Fam.

(** ** The two families *)

(** [u ⊢ T(u)], a proposition. *)
Definition NT : tm := T (tvar 0).

Lemma ty_NT G : wf G -> typ (ecrisp ZP (kG 0) :: G) NT (tsort kP) (usort kP).
Proof. intros HG. apply ty_T; [now apply wf_crispZP | now apply ty_u]. Qed.

Lemma ty_Uprop G : wf G -> typ G (tsort kP) (tsort (usort kP)) (usort (usort kP)).
Proof. exact (ty_propform G). Qed.

(** [u ⊢ Π(t : T(u)). Id(ℙ, outS t, 𝟏)]. *)
Definition NQ : tm :=
  tpi kP (kT 0) (T (tvar 0)) (tid (kG 0) P (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0)) tunit).

Lemma ty_NQ G : wf G -> typ (ecrisp ZP (kG 0) :: G) NQ (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_crispZP G HG) as HC.
  change (typ (ecrisp ZP (kG 0) :: G) NQ (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply ty_piform; [now apply ty_NT|].
  assert (HC' : wf (evar (T (tvar 0)) kP :: ecrisp ZP (kG 0) :: G)) by (apply wf_T; [exact HC | now apply ty_u]).
  change (typ (evar (T (tvar 0)) kP :: ecrisp ZP (kG 0) :: G)
            (tid (kG 0) P (toutS Pc (tapp (kG 0) (tvar 1) tstar) (tvar 0)) tunit)
            (tsort (kT (lvl (kG 0)))) (usort (kT (lvl (kG 0))))).
  assert (HCr : wf (erestr Pc :: evar (T (tvar 0)) kP :: ecrisp ZP (kG 0) :: G)) by now apply wf_restr.
  apply ty_idform; [now apply ty_P | | now apply ty_unit].
  apply (ty_outS _ Pc P (tvar 0) (tapp (kG 0) (tvar 1) tstar) (kG 0)).
  - apply ty_var; [exact HC' | lk].
  - apply ty_hstar; [exact HCr | constructor | apply ty_var; [exact HCr | lk]].
  - now apply isty_P.
Qed.

Lemma ty_Utype G : wf G -> typ G (tsort (kT 0)) (tsort (usort (kT 0))) (usort (usort (kT 0))).
Proof. exact (fun H => ty_typeform G 0 H). Qed.

(** ** Step 1–3: [c : T(g)] *)

Definition G1 : ctx := [evar (tid (kG 0) FZP fb gb) (kT 0)].

Lemma wf_G1 : wf G1.
Proof.
  apply wf_ext with (k := kT 0); [constructor|].
  exact (ty_idform nil FZP fb gb (kG 0) (ty_FZP _ wf_nil) (ty_fb _ wf_nil) (ty_gb _ wf_nil)).
Qed.

Lemma ty_e : typ G1 (tvar 0) (tid (kG 0) FZP fb gb) (kT 0).
Proof. apply ty_var; [exact wf_G1 | unfold G1; lk]. Qed.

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
  intros HG. assert (HL : wf (elock Mflat :: G)) by now apply wf_lock.
  apply (ty_inS_adm G Pc P tunit (tapp (kG 0) f tstar) (kG 0) (ty_unit G HG) (one_eq_fstar G HG)).
  - now apply isty_P.
  - apply ty_hstar; [now apply wf_restr | constructor | apply ty_f; now apply wf_restr].
Qed.

Definition c : tm := tapp kP (Jk kP NT fb gb (tvar 0)) (tinS Pc tunit).

Lemma ty_c : typ G1 c (T g) kP.
Proof.
  exact (ty_transport kP NT ty_NT ty_Uprop (fun r => eq_refl) (fun s => eq_refl) G1 (tvar 0) (tinS Pc tunit)
           wf_G1 ty_e (ty_inS1 G1 wf_G1)).
Qed.

(** ** Step 4: [outS c ≡ 𝟎], by [Ext-Irr] under [¶_c] and [Eq-Contracted]. *)

Lemma outc_zero : tmeq G1 (toutS Pc (tapp (kG 0) g tstar) c) tempty P (kG 0).
Proof.
  assert (HC : wf (erestr Pc :: G1)) by (apply wf_restr; exact wf_G1).
  assert (HCC : wf (erestr Pc :: erestr Pc :: G1)) by (apply wf_restr; exact HC).
  apply (eq_contracted_adm G1 _ _ P (kG 0)).
  - exact (ty_outS G1 Pc P c (tapp (kG 0) g tstar) (kG 0) ty_c
             (ty_hstar _ g HC (hp_here _ _) (ty_g _ HC)) (isty_P _ wf_G1)).
  - exact (ty_empty _ wf_G1).
  - apply eq_trans with (b := tapp (kG 0) g tstar).
    + exact (ext_irr _ Pc P c (tapp (kG 0) g tstar) (kG 0) (hp_here _ _) (ty_wkr _ _ _ _ _ ty_c)
               (ty_hstar _ g HCC (hp_here _ _) (ty_g _ HCC))).
    + exact (pi_beta _ tempty tempty P tstar kP (kG 0) (ty_empty _ (wf_empty _ HC)) (star_c _ HC (hp_here _ _))).
Qed.

(** ** Step 5: [Id(ℙ, outS c, 𝟏)], hence [Id(ℙ, 𝟎, 𝟏)]. *)

(** [λ(t : T(f)). refl 𝟏 : Π(t : T(f)). Id(ℙ, outS t, 𝟏)]: under [¶_c],
    [outS t ≡ f ⋆ ≡ 𝟏]. *)
Definition dq : tm := tlam (kT 0) (T f) (trefl (kG 0) tunit).

Lemma ty_dq G : wf G -> typ G dq (inst1 NQ f) (kT 0).
Proof.
  intros HG. assert (HisT : isty G (T f) kP) by (apply isty_T; [exact HG | apply ty_f; now apply wf_lock]).
  assert (HC : wf (evar (T f) kP :: G)) by (apply wf_ext; [exact HG | apply ty_T; [exact HG | apply ty_f; now apply wf_lock]]).
  assert (HCr : wf (erestr Pc :: evar (T f) kP :: G)) by now apply wf_restr.
  assert (Ht : typ (evar (T f) kP :: G) (tvar 0) (T f) kP) by (apply ty_var; [exact HC | lk]).
  assert (Hb : typ (erestr Pc :: evar (T f) kP :: G) (tapp (kG 0) f tstar) P (kG 0))
    by (apply ty_hstar; [exact HCr | constructor | now apply ty_f]).
  assert (Hout : typ (evar (T f) kP :: G) (toutS Pc (tapp (kG 0) f tstar) (tvar 0)) P (kG 0))
    by exact (ty_outS _ Pc P _ _ (kG 0) Ht Hb (isty_P _ HC)).
  change (typ G (tlam (kT 0) (T f) (trefl (kG 0) tunit))
            (tpi kP (kT 0) (T f) (tid (kG 0) P (toutS Pc (tapp (kG 0) f tstar) (tvar 0)) tunit)) (kpi kP (kT 0))).
  apply ty_lam; [exact HisT|].
  apply ty_conv with (A := tid (kG 0) P tunit tunit).
  - apply ty_refl; [now apply isty_P | now apply ty_unit].
  - apply (tyeq_decode _ _ _ (kT 0)).
    refine (cong_id _ _ _ _ _ _ _ (kG 0) _ _ _); [apply eq_refl'; now apply ty_P | | apply eq_refl'; now apply ty_unit].
    apply eq_sym. apply (eq_contracted_adm _ _ _ P (kG 0)); [exact Hout | now apply ty_unit|].
    apply eq_trans with (b := tapp (kG 0) f tstar).
    + assert (HCrr : wf (erestr Pc :: erestr Pc :: evar (T f) kP :: G)) by now apply wf_restr.
      exact (ext_irr _ Pc P (tvar 0) (tapp (kG 0) f tstar) (kG 0) (hp_here _ _) (ty_wkr _ _ _ _ _ Ht)
               (ty_hstar _ f HCrr (hp_here _ _) (ty_f _ HCrr))).
    + apply eq_sym. exact (one_eq_fstar _ HC).
Qed.

Definition q : tm := tapp (kT 0) (Jk (kT 0) NQ fb gb (tvar 0)) dq.

Lemma ty_q : typ G1 q (inst1 NQ g) (kT 0).
Proof.
  exact (ty_transport (kT 0) NQ ty_NQ ty_Utype (fun r => eq_refl) (fun s => eq_refl) G1 (tvar 0) dq
           wf_G1 ty_e (ty_dq G1 wf_G1)).
Qed.

Definition r : tm := tapp (kT 0) q c.

Lemma ty_r : typ G1 r (tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) c) tunit) (kT 0).
Proof.
  change (typ G1 (tapp (kT 0) q c)
            (inst1 (tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) (tvar 0)) tunit) c) (kT 0)).
  apply (ty_app G1 q c (T g) _ kP (kT 0)).
  - exact ty_q.
  - exact ty_c.
  - assert (HC : wf (evar (T g) kP :: G1)) by (apply wf_ext; [exact wf_G1 | apply ty_T; [exact wf_G1 | apply ty_g; apply wf_lock; exact wf_G1]]).
    assert (HCr : wf (erestr Pc :: evar (T g) kP :: G1)) by now apply wf_restr.
    apply decode.
    change (typ (evar (T g) kP :: G1) (tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) (tvar 0)) tunit)
              (tsort (kT (lvl (kG 0)))) (usort (kT (lvl (kG 0))))).
    apply ty_idform; [now apply ty_P | | now apply ty_unit].
    apply (ty_outS _ Pc P (tvar 0) (tapp (kG 0) g tstar) (kG 0)).
    + apply ty_var; [exact HC | lk].
    + apply ty_hstar; [exact HCr | constructor | now apply ty_g].
    + now apply isty_P.
Qed.

Lemma ty_r' : typ G1 r (tid (kG 0) P tempty tunit) (kT 0).
Proof.
  apply ty_conv with (A := tid (kG 0) P (toutS Pc (tapp (kG 0) g tstar) c) tunit); [exact ty_r|].
  apply (tyeq_decode _ _ _ (kT 0)).
  refine (cong_id _ _ _ _ _ _ _ (kG 0) _ _ _).
  - apply eq_refl'. exact (ty_P _ wf_G1).
  - exact outc_zero.
  - apply eq_refl'. exact (ty_unit _ wf_G1).
Qed.

(** ** Step 6: transport [⋆ : 𝟏] to [𝟎]. *)

Definition Bm3 : tm := tpi kP kP (tvar 1) (tvar 3).
Definition dm3 : tm := tlam kP (tvar 0) (tvar 0).

Lemma ty_Bm3 : isty (Jctx G1 P (kG 0)) Bm3 kP.
Proof.
  pose proof (wf_Jctx G1 P (kG 0) wf_G1 (ty_P _ wf_G1)) as HJ. apply decode.
  change (typ (Jctx G1 P (kG 0)) (tpi kP kP (tvar 1) (tvar 3)) (tsort (kpi kP kP)) (usort (kpi kP kP))).
  assert (Hy : typ (Jctx G1 P (kG 0)) (tvar 1) (tsort kP) (usort kP)) by (apply ty_var; [exact HJ | lkJ]).
  apply ty_piform; [exact Hy|].
  assert (HC : wf (evar (tvar 1) kP :: Jctx G1 P (kG 0))) by (apply wf_ext; [exact HJ | exact Hy]).
  apply ty_var; [exact HC | lkJ].
Qed.

Lemma ty_dm3 : typ (evar P (kG 0) :: G1) dm3 (reflinst (kG 0) Bm3) kP.
Proof.
  assert (HC : wf (evar P (kG 0) :: G1)) by (apply wf_ext; [exact wf_G1 | exact (ty_P _ wf_G1)]).
  change (typ (evar P (kG 0) :: G1) (tlam kP (tvar 0) (tvar 0)) (tpi kP kP (tvar 0) (tvar 1)) (kpi kP kP)).
  assert (Hz : typ (evar P (kG 0) :: G1) (tvar 0) (tsort kP) (usort kP)) by (apply ty_var; [exact HC | lk]).
  apply (ty_lam _ (tvar 0) (tvar 0) (tvar 1) kP kP); [now apply decode|].
  assert (HC' : wf (evar (tvar 0) kP :: evar P (kG 0) :: G1)) by (apply wf_ext; [exact HC | exact Hz]).
  apply ty_var; [exact HC' | lk].
Qed.

Definition bot : tm := tapp kP (tJ (kG 0) kP P Bm3 dm3 tempty tunit r) tstar.

(** In the context [e : Id(♭(𝟎 → ℙ), f♭, g♭)], [bot : 𝟎]. *)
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

(** [⊢ λ(e : Id(♭(𝟎 → ℙ), f♭, g♭)). bot : Id(♭(𝟎 → ℙ), f♭, g♭) → 𝟎]. *)
Theorem id_fb_gb_refuted :
  typ nil (tlam kP (tid (kG 0) FZP fb gb) bot) (tpi (kT 0) kP (tid (kG 0) FZP fb gb) tempty) kP.
Proof.
  change (typ nil (tlam kP (tid (kG 0) FZP fb gb) bot) (tpi (kT 0) kP (tid (kG 0) FZP fb gb) tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil (tid (kG 0) FZP fb gb) bot tempty (kT 0) kP); [|exact ty_bot].
  apply decode. exact (ty_idform nil FZP fb gb (kG 0) (ty_FZP _ wf_nil) (ty_fb _ wf_nil) (ty_gb _ wf_nil)).
Qed.

(** Structural function extensionality for [f] and [g] (pointwise
    identity implies identity at [♭(𝟎 → ℙ)]) is refuted. *)
Definition Idx : tm := tid (kG 0) P (tapp (kG 0) f (tvar 0)) (tapp (kG 0) g (tvar 0)).
Definition Pw : tm := tpi kP (kT 0) tempty Idx.
Definition FE : tm := tpi (kT 0) (kT 0) Pw (tid (kG 0) FZP fb gb).
Definition pointwise : tm := tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)).
Definition refuter : tm := tlam kP (tid (kG 0) FZP fb gb) bot.

Lemma ty_Idx G : wf G -> typ (evar tempty kP :: G) Idx (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_empty G HG) as HC.
  assert (Hx : typ (evar tempty kP :: G) (tvar 0) tempty kP) by (apply ty_var; [exact HC | lk]).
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
  change (typ nil (tpi (kT 0) (kT 0) Pw (tid (kG 0) FZP fb gb)) (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
  apply ty_piform; [exact (ty_Pw _ wf_nil)|].
  assert (HC : wf (evar Pw (kT 0) :: nil)) by (apply wf_ext; [constructor | exact (ty_Pw _ wf_nil)]).
  exact (ty_idform _ FZP fb gb (kG 0) (ty_FZP _ HC) (ty_fb _ HC) (ty_gb _ HC)).
Qed.

Theorem flat_funext_refuted :
  typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))) (tpi (kT 0) kP FE tempty) kP.
Proof.
  assert (HC : wf (evar FE (kT 0) :: nil)) by (apply wf_ext; [constructor | exact ty_FE]).
  change (typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise)))
            (tpi (kT 0) kP FE tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil FE _ tempty (kT 0) kP); [apply decode; exact ty_FE|].
  assert (HidC : typ (evar FE (kT 0) :: nil) (tid (kG 0) FZP fb gb) (tsort (kT 0)) (usort (kT 0)))
    by exact (ty_idform _ FZP fb gb (kG 0) (ty_FZP _ HC) (ty_fb _ HC) (ty_gb _ HC)).
  change (typ (evar FE (kT 0) :: nil) (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))
            (inst1 tempty (tapp (kT 0) (tvar 0) pointwise)) kP).
  apply (ty_app _ _ _ (tid (kG 0) FZP fb gb) tempty (kT 0) kP).
  - change (typ (evar FE (kT 0) :: nil) (wk refuter) (wk (tpi (kT 0) kP (tid (kG 0) FZP fb gb) tempty)) kP).
    apply (ty_wk nil refuter _ kP FE (kT 0) id_fb_gb_refuted). apply decode. exact ty_FE.
  - change (typ (evar FE (kT 0) :: nil) (tapp (kT 0) (tvar 0) pointwise)
              (inst1 (tid (kG 0) FZP fb gb) pointwise) (kT 0)).
    apply (ty_app _ _ _ Pw (tid (kG 0) FZP fb gb) (kT 0) (kT 0)).
    + apply ty_var; [exact HC | lk].
    + change (typ (evar FE (kT 0) :: nil) (tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)))
                (tpi kP (kT 0) tempty Idx) (kpi kP (kT 0))).
      apply (ty_lam _ tempty _ Idx kP (kT 0)); [now apply isty_empty|].
      apply (ty_exfalso _ (tvar 0) Idx (kT 0)).
      * apply ty_var; [now apply wf_empty | lk].
      * apply decode. now apply ty_Idx.
    + apply decode.
      assert (HC' : wf (evar Pw (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | now apply ty_Pw]).
      exact (ty_idform _ FZP fb gb (kG 0) (ty_FZP _ HC') (ty_fb _ HC') (ty_gb _ HC')).
  - apply decode.
    assert (HC' : wf (evar (tid (kG 0) FZP fb gb) (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | exact HidC]).
    exact (ty_emptyform _ HC').
Qed.

Print Assumptions ty_bot.
Print Assumptions id_fb_gb_refuted.
Print Assumptions flat_funext_refuted.
