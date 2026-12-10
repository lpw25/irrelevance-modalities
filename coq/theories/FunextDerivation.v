(** * SepTT refutes structural function extensionality, syntactically.

    The derivation from the paper, carried out in the deep embedding
    (Typing.v), at [♭], using [H]. Let [f := λ(x : 𝟎). 𝟏] and
    [g := λ(x : 𝟎). 𝟎] of type [𝟎 → ℙ]. In the context
    [e : Id(♭(𝟎 → ℙ), f♭, g♭)] we derive a term of type [𝟎]. For the
    ordinary identity type [Id(𝟎 → ℙ, f, g)] there is no such argument
    ([φ] below needs a crisp argument, [H] a [♭]-type), and SepTT is
    consistent with function extensionality.

    1. Under [¶], [⋆ : 𝟎], since [𝟏 ≅ 𝟎] by [Prop-Collapse].
    2. [φ : ♭(𝟎 → ℙ) → ♭○ℙ], [φ z := let u♭ ≔ z in (box(u ⋆))♭], with [u]
       crisp. By [♭-β] and [Π-β] under [¶], [φ(f♭) ≡ (box 𝟏)♭] and
       [φ(g♭) ≡ (box 𝟎)♭].
    3. [ap φ e : Id(♭○ℙ, (box 𝟏)♭, (box 𝟎)♭)] by [J].
    4. [H(ap φ e) : Id(♭ℙ, 𝟏♭, 𝟎♭)].
    5. Transport [⋆ : 𝟏] along it in the family [x ↦ ε x] (the counit
       [ε x := let u♭ ≔ x in u]) gives an element of [ε(𝟎♭) ≡ 𝟎].

    No extension types are involved.

    Sorts: [ℙ = tsort kP] has sort [usort kP = 𝕋₀]; [𝟎], [𝟏] are
    propositions ([kP]); [𝟎 → ℙ], [○ℙ] and the [♭]-types over them have
    sort [𝕋₀]; identity types on them have sort [kT (lvl (kT 0)) = 𝕋₀]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Ltac lkJ := unfold Jctx; lk.

(** ** The terms *)

Definition P : tm := tsort kP.
Definition ZP : tm := tpi kP (kT 0) tempty P.
Definition f : tm := tlam (kT 0) tempty tunit.
Definition g : tm := tlam (kT 0) tempty tempty.

(** ** Helpers *)

Lemma ty_var' G n A k : wf G -> nolock G -> nth_ty G n = Some (A, k) -> typ G (tvar n) A k.
Proof. intros. apply ty_var; [assumption|]. now apply nth_lookup. Qed.

Lemma wf_ext G A k : wf G -> typ G A (tsort k) (usort k) -> wf (evar A k :: G).
Proof. intros. eapply wf_var; [eassumption|]. now apply decode. Qed.

Ltac var := first [ apply ty_var'; [assumption | exact I | reflexivity]
                  | apply ty_var; [assumption | lkJ] ].

(** ** Basic typings, in any well-formed context *)

Lemma ty_P G : wf G -> typ G P (tsort (kT 0)) (usort (kT 0)).
Proof. now apply ty_propform. Qed.

Lemma isty_P G : wf G -> isty G P (kT 0).
Proof. intros. apply decode. now apply ty_P. Qed.

Lemma ty_empty G : wf G -> typ G tempty P (kT 0).
Proof. intros. exact (ty_emptyform G H). Qed.

Lemma ty_unit G : wf G -> typ G tunit P (kT 0).
Proof. intros. exact (ty_unitform G H). Qed.

Lemma isty_empty G : wf G -> isty G tempty kP.
Proof. intros. apply decode. now apply ty_emptyform. Qed.

Lemma wf_empty G : wf G -> wf (evar tempty kP :: G).
Proof. intros H. apply wf_ext; [exact H | now apply ty_emptyform]. Qed.

Lemma wf_unit G : wf G -> wf (evar tunit kP :: G).
Proof. intros H. apply wf_ext; [exact H | now apply ty_unitform]. Qed.

Lemma ty_ZP G : wf G -> typ G ZP (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. exact (ty_piform G tempty P kP (kT 0) (ty_emptyform G HG) (ty_P _ (wf_empty G HG))).
Qed.

Lemma isty_ZP G : wf G -> isty G ZP (kT 0).
Proof. intros. apply decode. now apply ty_ZP. Qed.

Lemma wf_ZP G : wf G -> wf (evar ZP (kT 0) :: G).
Proof. intros. apply wf_ext; [assumption | now apply ty_ZP]. Qed.

Lemma ty_f G : wf G -> typ G f ZP (kT 0).
Proof.
  intros HG. exact (ty_lam G tempty tunit P kP (kT 0) (isty_empty G HG) (ty_unit _ (wf_empty G HG))).
Qed.

Lemma ty_g G : wf G -> typ G g ZP (kT 0).
Proof.
  intros HG. exact (ty_lam G tempty tempty P kP (kT 0) (isty_empty G HG) (ty_empty _ (wf_empty G HG))).
Qed.

(** Under [¶], [𝟏 ≅ 𝟎]: Prop-Collapse. *)
Lemma one_zero_c G : wf G -> haspred G -> tyeq G tunit tempty kP.
Proof.
  intros HG Hc. apply tyeq_prop_collapse; [exact Hc | apply decode, ty_unitform, HG | apply decode, ty_emptyform, HG].
Qed.

Lemma star_c G : wf G -> haspred G -> typ G tstar tempty kP.
Proof. intros. apply ty_conv with (A := tunit); [now apply ty_star | now apply one_zero_c]. Qed.

(** [h ⋆ : ℙ] under [¶]. *)
Lemma ty_hstar G h : wf G -> haspred G -> typ G h ZP (kT 0) -> typ G (tapp (kT 0) h tstar) P (kT 0).
Proof.
  intros HG Hc Hh. change (typ G (tapp (kT 0) h tstar) (inst1 P tstar) (kT 0)).
  apply (ty_app G h tstar tempty P kP (kT 0)).
  - exact Hh.
  - now apply star_c.
  - apply isty_P. now apply wf_empty.
Qed.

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

(** [𝟏 ≡ f ⋆ : ℙ] under [¶]. *)
Lemma one_eq_fstar G : wf G -> tmeq (erestr :: G) tunit (tapp (kT 0) f tstar) P (kT 0).
Proof.
  intros HG. apply eq_sym.
  assert (HC : wf (erestr :: G)) by now apply wf_restr.
  exact (pi_beta (erestr :: G) tempty tunit P tstar kP (kT 0)
           (ty_unit _ (wf_empty _ HC)) (star_c _ HC (hp_here _))).
Qed.

(** ** [♭(𝟎 → ℙ)], [♭○ℙ], [♭ℙ] and their crisp points *)

Definition FZP : tm := tflat (kT 0) ZP.
Definition fb : tm := tfint f.
Definition gb : tm := tfint g.

Definition OP : tm := topen (kT 0) P.
Definition FOP : tm := tflat (kT 0) OP.
Definition FP : tm := tflat (kT 0) P.

Lemma ty_FZP G : wf G -> typ G FZP (tsort (kT 0)) (usort (kT 0)).
Proof. intros HG. apply ty_flatform. apply ty_ZP. now apply wf_lock. Qed.

Lemma isty_FZP G : wf G -> isty G FZP (kT 0).
Proof. intros. apply decode. now apply ty_FZP. Qed.

Lemma ty_fb G : wf G -> typ G fb FZP (kT 0).
Proof. intros HG. apply ty_fint; [apply isty_ZP | apply ty_f]; now apply wf_lock. Qed.

Lemma ty_gb G : wf G -> typ G gb FZP (kT 0).
Proof. intros HG. apply ty_fint; [apply isty_ZP | apply ty_g]; now apply wf_lock. Qed.

Lemma ty_OP G : wf G -> typ G OP (tsort (kT 0)) (usort (kT 0)).
Proof. intros HG. apply ty_openform. apply ty_P. now apply wf_restr. Qed.

Lemma isty_OP G : wf G -> isty G OP (kT 0).
Proof. intros. apply decode. now apply ty_OP. Qed.

Lemma ty_FOP G : wf G -> typ G FOP (tsort (kT 0)) (usort (kT 0)).
Proof. intros HG. apply ty_flatform. apply ty_OP. now apply wf_lock. Qed.

Lemma isty_FOP G : wf G -> isty G FOP (kT 0).
Proof. intros. apply decode. now apply ty_FOP. Qed.

Lemma ty_FP G : wf G -> typ G FP (tsort (kT 0)) (usort (kT 0)).
Proof. intros HG. apply ty_flatform. apply ty_P. now apply wf_lock. Qed.

Lemma isty_FP G : wf G -> isty G FP (kT 0).
Proof. intros. apply decode. now apply ty_FP. Qed.

Lemma wf_crispZP G : wf G -> wf (ecrisp ZP (kT 0) :: G).
Proof. intros HG. apply wf_crisp; [exact HG | apply isty_ZP; now apply wf_lock]. Qed.

Lemma wf_crispP G : wf G -> wf (ecrisp P (kT 0) :: G).
Proof. intros HG. apply wf_crisp; [exact HG | apply isty_P; now apply wf_lock]. Qed.

(** ** [φ : ♭(𝟎 → ℙ) → ♭○ℙ], [φ x := let u♭ ≔ x in (box(u ⋆))♭]

    The crisp variable [u] is usable under the [♭]-lock of [(-)♭] and the
    restriction of [box]; there [⋆ : 𝟎]. *)

Definition Nphi : tm := tfint (tbox (tapp (kT 0) (tvar 0) tstar)).
Definition phi (x : tm) : tm := tflet (kT 0) (kT 0) ZP FOP x Nphi.

Lemma ren_phi r x : ren r (phi x) = phi (ren r x).
Proof. reflexivity. Qed.

Lemma subst_phi s x : subst s (phi x) = phi (subst s x).
Proof. reflexivity. Qed.

Lemma ty_Nphi G : wf G -> typ (ecrisp ZP (kT 0) :: G) Nphi FOP (kT 0).
Proof.
  intros HG. pose proof (wf_crispZP G HG) as HC.
  assert (HL : wf (elock Mflat :: ecrisp ZP (kT 0) :: G)) by now apply wf_lock.
  assert (HR : wf (erestr :: elock Mflat :: ecrisp ZP (kT 0) :: G)) by now apply wf_restr.
  apply ty_fint; [now apply isty_OP|].
  apply ty_box. apply ty_hstar; [exact HR | constructor |]. apply ty_var; [exact HR | lk].
Qed.

Lemma ty_phi G x : wf G -> typ G x FZP (kT 0) -> typ G (phi x) FOP (kT 0).
Proof.
  intros HG Hx. change (typ G (tflet (kT 0) (kT 0) ZP FOP x Nphi) (inst1 FOP x) (kT 0)).
  apply (ty_flet G ZP FOP x Nphi (kT 0) (kT 0)).
  - apply isty_ZP. now apply wf_lock.
  - apply isty_FOP. apply wf_var; [exact HG | exact (isty_FZP G HG)].
  - exact Hx.
  - exact (ty_Nphi G HG).
Qed.

(** [φ(h♭) ≡ (box(h ⋆))♭ ≡ (box c)♭] for [h ⋆ ≡ c] under [¶]. *)
Lemma phi_beta G h c : wf G -> typ (elock Mflat :: G) h ZP (kT 0) -> typ (elock Mflat :: G) c P (kT 0) ->
  tmeq (erestr :: elock Mflat :: G) (tapp (kT 0) h tstar) c P (kT 0) ->
  tmeq G (phi (tfint h)) (tfint (tbox c)) FOP (kT 0).
Proof.
  intros HG Hh Hc E. assert (HL : wf (elock Mflat :: G)) by now apply wf_lock.
  apply eq_trans with (b := inst1 Nphi h).
  - change (tmeq G (tflet (kT 0) (kT 0) ZP FOP (tfint h) Nphi) (inst1 Nphi h) (inst1 FOP (tfint h)) (kT 0)).
    apply (flat_beta G ZP FOP h Nphi (kT 0) (kT 0)).
    + now apply isty_ZP.
    + apply isty_FOP. apply wf_var; [exact HG | exact (isty_FZP G HG)].
    + exact Hh.
    + exact (ty_Nphi G HG).
  - unfold inst1, Nphi. cbn [subst]. replace (scons h tvar 0) with h by reflexivity.
    apply cong_fint; [now apply isty_OP|]. apply cong_box. exact E.
Qed.

(** [𝟎 ≡ g ⋆ : ℙ] under [¶]. *)
Lemma zero_eq_gstar G : wf G -> tmeq (erestr :: G) tempty (tapp (kT 0) g tstar) P (kT 0).
Proof.
  intros HG. apply eq_sym.
  assert (HC : wf (erestr :: G)) by now apply wf_restr.
  exact (pi_beta (erestr :: G) tempty tempty P tstar kP (kT 0)
           (ty_empty _ (wf_empty _ HC)) (star_c _ HC (hp_here _))).
Qed.

(** ** [ap φ e : Id(♭○ℙ, (box 𝟏)♭, (box 𝟎)♭)] *)

Definition G1 : ctx := [evar (tid (kT 0) FZP fb gb) (kT 0)].

Lemma wf_G1 : wf G1.
Proof.
  apply wf_ext with (k := kT 0); [constructor|].
  exact (ty_idform nil FZP fb gb (kT 0) (ty_FZP _ wf_nil) (ty_fb _ wf_nil) (ty_gb _ wf_nil)).
Qed.

Lemma ty_e : typ G1 (tvar 0) (tid (kT 0) FZP fb gb) (kT 0).
Proof. apply ty_var; [exact wf_G1 | unfold G1; lk]. Qed.

Definition Bap : tm := tid (kT 0) FOP (phi (tvar 2)) (phi (tvar 1)).
Definition dap : tm := trefl (kT 0) (phi (tvar 0)).
Definition ap : tm := tJ (kT 0) (kT 0) FZP Bap dap fb gb (tvar 0).

Lemma ty_ap : typ G1 ap (tid (kT 0) FOP (phi fb) (phi gb)) (kT 0).
Proof.
  pose proof (wf_Jctx G1 FZP (kT 0) wf_G1 (ty_FZP _ wf_G1)) as HJ.
  assert (HC : wf (evar FZP (kT 0) :: G1)) by (apply wf_ext; [exact wf_G1 | exact (ty_FZP _ wf_G1)]).
  change (typ G1 (tJ (kT 0) (kT 0) FZP Bap dap fb gb (tvar 0)) (inst3 Bap fb gb (tvar 0)) (kT 0)).
  apply (ty_J G1 FZP Bap dap fb gb (tvar 0) (kT 0) (kT 0)).
  - exact (isty_FZP _ wf_G1).
  - apply decode. change (typ (Jctx G1 FZP (kT 0)) Bap (tsort (kT (lvl (kT 0)))) (usort (kT (lvl (kT 0))))).
    apply ty_idform; [exact (ty_FOP _ HJ) | |]; apply ty_phi; try exact HJ; apply ty_var; [exact HJ | lkJ | exact HJ | lkJ].
  - change (typ (evar FZP (kT 0) :: G1) (trefl (kT 0) (phi (tvar 0))) (tid (kT 0) FOP (phi (tvar 0)) (phi (tvar 0))) (kT (lvl (kT 0)))).
    apply ty_refl; [exact (isty_FOP _ HC) | apply ty_phi; [exact HC | apply ty_var; [exact HC | lk]]].
  - exact (ty_fb _ wf_G1).
  - exact (ty_gb _ wf_G1).
  - exact ty_e.
Qed.

Lemma ty_ap' : typ G1 ap (tid (kT 0) FOP (tfint (tbox tunit)) (tfint (tbox tempty))) (kT 0).
Proof.
  assert (HL : wf (elock Mflat :: G1)) by (apply wf_lock; exact wf_G1).
  assert (HLR : wf (erestr :: elock Mflat :: G1)) by now apply wf_restr.
  apply ty_conv with (A := tid (kT 0) FOP (phi fb) (phi gb)); [exact ty_ap|].
  apply (tyeq_decode _ _ _ (kT 0)).
  refine (cong_id _ _ _ _ _ _ _ (kT 0) _ _ _).
  - apply eq_refl'. exact (ty_FOP _ wf_G1).
  - apply phi_beta; [exact wf_G1 | now apply ty_f | now apply ty_unit |]. apply eq_sym. exact (one_eq_fstar _ HL).
  - apply phi_beta; [exact wf_G1 | now apply ty_g | now apply ty_empty |]. apply eq_sym. exact (zero_eq_gstar _ HL).
Qed.

(** ** [H]: [Id(♭ℙ, 𝟏♭, 𝟎♭)] *)

(** The motive [y, p ↦ Id(♭ℙ, 𝟏♭, y♭)], over the crisp [y :: ℙ] and
    [p : Id(♭○ℙ, (box 𝟏)♭, (box y)♭)]: the old [H] as an instance of
    structural path induction. *)
Definition CH : tm := tid (kT 0) FP (tfint tunit) (tfint (tvar 1)).
Definition hp : tm := tH (kT 0) (kT 0) P CH (trefl (kT 0) (tfint tunit)) tunit tempty ap.

Lemma wf_HctxP G : wf G -> wf (Hctx G P (kT 0) tunit).
Proof.
  intros HG. pose proof (wf_crispP G HG) as HC. unfold Hctx. cbn.
  apply wf_var; [exact HC|]. apply decode.
  change (typ (ecrisp P (kT 0) :: G) (tid (kT 0) FOP (tfint (tbox tunit)) (tfint (tbox (tvar 0))))
            (tsort (kT (lvl (kT 0)))) (usort (kT (lvl (kT 0))))).
  assert (HL : wf (elock Mflat :: ecrisp P (kT 0) :: G)) by now apply wf_lock.
  apply ty_idform; [now apply ty_FOP | |].
  - apply ty_fint; [now apply isty_OP | apply ty_box, ty_unit; now apply wf_restr].
  - apply ty_fint; [now apply isty_OP |]. apply ty_box.
    assert (HR : wf (erestr :: elock Mflat :: ecrisp P (kT 0) :: G)) by now apply wf_restr.
    apply ty_var; [exact HR | lk].
Qed.

Lemma ty_hp : typ G1 hp (tid (kT 0) FP (tfint tunit) (tfint tempty)) (kT 0).
Proof.
  assert (HL : wf (elock Mflat :: G1)) by (apply wf_lock; exact wf_G1).
  pose proof (wf_HctxP G1 wf_G1) as HH.
  change (typ G1 hp (inst2 CH tempty ap) (kT 0)).
  apply (ty_H G1 P CH (trefl (kT 0) (tfint tunit)) tunit tempty ap (kT 0) (kT 0)).
  - now apply isty_P.
  - now apply ty_unit.
  - now apply ty_empty.
  - apply decode. change (typ (Hctx G1 P (kT 0) tunit) CH (tsort (kT (lvl (kT 0)))) (usort (kT (lvl (kT 0))))).
    assert (HHL : wf (elock Mflat :: Hctx G1 P (kT 0) tunit)) by now apply wf_lock.
    apply ty_idform; [now apply ty_FP | apply ty_fint; [now apply isty_P | now apply ty_unit] |].
    apply ty_fint; [now apply isty_P |]. unfold Hctx in *. apply ty_var; [exact HHL | lk].
  - change (typ G1 (trefl (kT 0) (tfint tunit)) (tid (kT 0) FP (tfint tunit) (tfint tunit)) (kT (lvl (kT 0)))).
    apply ty_refl; [exact (isty_FP _ wf_G1) | apply ty_fint; [now apply isty_P | now apply ty_unit]].
  - exact ty_ap'.
Qed.

(** ** The counit [ε : ♭ℙ → ℙ], [ε x := let u♭ ≔ x in u], and transport *)

Definition eps (x : tm) : tm := tflet (kT 0) (kT 0) P (tsort kP) x (tvar 0).

Lemma ty_eps G x : wf G -> typ G x FP (kT 0) -> typ G (eps x) (tsort kP) (usort kP).
Proof.
  intros HG Hx. change (typ G (tflet (kT 0) (kT 0) P (tsort kP) x (tvar 0)) (inst1 (tsort kP) x) (kT 0)).
  apply (ty_flet G P (tsort kP) x (tvar 0) (kT 0) (kT 0)).
  - apply isty_P. now apply wf_lock.
  - apply isty_P. apply wf_var; [exact HG | exact (isty_FP G HG)].
  - exact Hx.
  - pose proof (wf_crispP G HG) as HC. apply ty_var; [exact HC | lk].
Qed.

Lemma isty_eps G x : wf G -> typ G x FP (kT 0) -> isty G (eps x) kP.
Proof. intros. apply decode. now apply ty_eps. Qed.

Lemma eps_beta G a : wf G -> typ (elock Mflat :: G) a P (kT 0) -> tmeq G (eps (tfint a)) a (tsort kP) (usort kP).
Proof.
  intros HG Ha. change (tmeq G (tflet (kT 0) (kT 0) P (tsort kP) (tfint a) (tvar 0)) (inst1 (tvar 0) a) (inst1 (tsort kP) (tfint a)) (kT 0)).
  apply (flat_beta G P (tsort kP) a (tvar 0) (kT 0) (kT 0)).
  - apply isty_P. now apply wf_lock.
  - apply isty_P. apply wf_var; [exact HG | exact (isty_FP G HG)].
  - exact Ha.
  - pose proof (wf_crispP G HG) as HC. apply ty_var; [exact HC | lk].
Qed.

Definition Btr : tm := tpi kP kP (eps (tvar 2)) (eps (tvar 2)).
Definition dtr : tm := tlam kP (eps (tvar 0)) (tvar 0).
Definition tr : tm := tJ (kT 0) kP FP Btr dtr (tfint tunit) (tfint tempty) hp.

Lemma ty_tr : typ G1 tr (tpi kP kP (eps (tfint tunit)) (eps (tfint tempty))) kP.
Proof.
  pose proof (wf_Jctx G1 FP (kT 0) wf_G1 (ty_FP _ wf_G1)) as HJ.
  assert (HL : wf (elock Mflat :: G1)) by (apply wf_lock; exact wf_G1).
  assert (HC : wf (evar FP (kT 0) :: G1)) by (apply wf_ext; [exact wf_G1 | exact (ty_FP _ wf_G1)]).
  change (typ G1 (tJ (kT 0) kP FP Btr dtr (tfint tunit) (tfint tempty) hp) (inst3 Btr (tfint tunit) (tfint tempty) hp) kP).
  apply (ty_J G1 FP Btr dtr (tfint tunit) (tfint tempty) hp (kT 0) kP).
  - exact (isty_FP _ wf_G1).
  - apply decode. change (typ (Jctx G1 FP (kT 0)) Btr (tsort (kpi kP kP)) (usort (kpi kP kP))).
    assert (Hx : typ (Jctx G1 FP (kT 0)) (eps (tvar 2)) (tsort kP) (usort kP))
      by (apply ty_eps; [exact HJ | apply ty_var; [exact HJ | lkJ]]).
    apply ty_piform; [exact Hx|].
    assert (HJ' : wf (evar (eps (tvar 2)) kP :: Jctx G1 FP (kT 0))) by (apply wf_ext; [exact HJ | exact Hx]).
    apply ty_eps; [exact HJ' | apply ty_var; [exact HJ' | lkJ]].
  - change (typ (evar FP (kT 0) :: G1) (tlam kP (eps (tvar 0)) (tvar 0)) (tpi kP kP (eps (tvar 0)) (eps (tvar 1))) (kpi kP kP)).
    assert (Hz : typ (evar FP (kT 0) :: G1) (eps (tvar 0)) (tsort kP) (usort kP))
      by (apply ty_eps; [exact HC | apply ty_var; [exact HC | lk]]).
    apply ty_lam; [now apply decode|].
    assert (HC' : wf (evar (eps (tvar 0)) kP :: evar FP (kT 0) :: G1)) by (apply wf_ext; [exact HC | exact Hz]).
    apply ty_var; [exact HC'|]. replace (eps (tvar 1)) with (wk (eps (tvar 0))) by reflexivity. apply look_here.
  - apply ty_fint; [now apply isty_P | now apply ty_unit].
  - apply ty_fint; [now apply isty_P | now apply ty_empty].
  - exact ty_hp.
Qed.

Definition bot : tm := tapp kP tr tstar.

(** In the context [e : Id(♭(𝟎 → ℙ), f♭, g♭)], [bot : 𝟎]. *)
Theorem ty_bot : typ G1 bot tempty kP.
Proof.
  assert (HL : wf (elock Mflat :: G1)) by (apply wf_lock; exact wf_G1).
  apply ty_conv with (A := eps (tfint tempty)).
  - change (typ G1 (tapp kP tr tstar) (inst1 (eps (tfint tempty)) tstar) kP).
    apply (ty_app G1 tr tstar (eps (tfint tunit)) (eps (tfint tempty)) kP kP).
    + exact ty_tr.
    + apply ty_conv with (A := tunit); [exact (ty_star _ wf_G1)|].
      apply tyeq_decode. apply eq_sym. apply eps_beta; [exact wf_G1 | now apply ty_unit].
    + assert (HC : wf (evar (eps (tfint tunit)) kP :: G1))
        by (apply wf_ext; [exact wf_G1 | apply ty_eps; [exact wf_G1 | apply ty_fint; [now apply isty_P | now apply ty_unit]]]).
      assert (HCL : wf (elock Mflat :: evar (eps (tfint tunit)) kP :: G1)) by now apply wf_lock.
      apply isty_eps; [exact HC | apply ty_fint; [now apply isty_P | now apply ty_empty]].
  - apply tyeq_decode. apply eps_beta; [exact wf_G1 | now apply ty_empty].
Qed.

(** ** The theorem *)

(** [⊢ λ(e : Id(♭(𝟎 → ℙ), f♭, g♭)). bot : Id(♭(𝟎 → ℙ), f♭, g♭) → 𝟎]. *)
Theorem id_fb_gb_refuted :
  typ nil (tlam kP (tid (kT 0) FZP fb gb) bot) (tpi (kT 0) kP (tid (kT 0) FZP fb gb) tempty) kP.
Proof.
  change (typ nil (tlam kP (tid (kT 0) FZP fb gb) bot) (tpi (kT 0) kP (tid (kT 0) FZP fb gb) tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil (tid (kT 0) FZP fb gb) bot tempty (kT 0) kP); [|exact ty_bot].
  apply decode. exact (ty_idform nil FZP fb gb (kT 0) (ty_FZP _ wf_nil) (ty_fb _ wf_nil) (ty_gb _ wf_nil)).
Qed.

(** Structural function extensionality for [f] and [g] (pointwise
    identity implies identity at [♭(𝟎 → ℙ)]) is refuted. *)
Definition Idx : tm := tid (kT 0) P (tapp (kT 0) f (tvar 0)) (tapp (kT 0) g (tvar 0)).
Definition Pw : tm := tpi kP (kT 0) tempty Idx.
Definition FE : tm := tpi (kT 0) (kT 0) Pw (tid (kT 0) FZP fb gb).
Definition pointwise : tm := tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)).
Definition refuter : tm := tlam kP (tid (kT 0) FZP fb gb) bot.

Lemma ty_Idx G : wf G -> typ (evar tempty kP :: G) Idx (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. pose proof (wf_empty G HG) as HC.
  assert (Hx : typ (evar tempty kP :: G) (tvar 0) tempty kP) by (apply ty_var; [exact HC | lk]).
  assert (HP : isty (evar tempty kP :: evar tempty kP :: G) P (kT 0)) by (apply isty_P; now apply wf_empty).
  change (typ (evar tempty kP :: G) Idx (tsort (kT (lvl (kT 0)))) (usort (kT (lvl (kT 0))))).
  apply ty_idform; [now apply ty_P | |].
  - exact (ty_app _ f (tvar 0) tempty P kP (kT 0) (ty_f _ HC) Hx HP).
  - exact (ty_app _ g (tvar 0) tempty P kP (kT 0) (ty_g _ HC) Hx HP).
Qed.

Lemma ty_Pw G : wf G -> typ G Pw (tsort (kT 0)) (usort (kT 0)).
Proof.
  intros HG. change (typ G (tpi kP (kT 0) tempty Idx) (tsort (kpi kP (kT 0))) (usort (kpi kP (kT 0)))).
  apply ty_piform; [now apply ty_emptyform | now apply ty_Idx].
Qed.

Lemma ty_FE : typ nil FE (tsort (kT 0)) (usort (kT 0)).
Proof.
  change (typ nil (tpi (kT 0) (kT 0) Pw (tid (kT 0) FZP fb gb)) (tsort (kpi (kT 0) (kT 0))) (usort (kpi (kT 0) (kT 0)))).
  apply ty_piform; [exact (ty_Pw _ wf_nil)|].
  assert (HC : wf (evar Pw (kT 0) :: nil)) by (apply wf_ext; [constructor | exact (ty_Pw _ wf_nil)]).
  exact (ty_idform _ FZP fb gb (kT 0) (ty_FZP _ HC) (ty_fb _ HC) (ty_gb _ HC)).
Qed.

Theorem flat_funext_refuted :
  typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))) (tpi (kT 0) kP FE tempty) kP.
Proof.
  assert (HC : wf (evar FE (kT 0) :: nil)) by (apply wf_ext; [constructor | exact ty_FE]).
  change (typ nil (tlam kP FE (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise)))
            (tpi (kT 0) kP FE tempty) (kpi (kT 0) kP)).
  apply (ty_lam nil FE _ tempty (kT 0) kP); [apply decode; exact ty_FE|].
  assert (HidC : typ (evar FE (kT 0) :: nil) (tid (kT 0) FZP fb gb) (tsort (kT 0)) (usort (kT 0)))
    by exact (ty_idform _ FZP fb gb (kT 0) (ty_FZP _ HC) (ty_fb _ HC) (ty_gb _ HC)).
  change (typ (evar FE (kT 0) :: nil) (tapp kP refuter (tapp (kT 0) (tvar 0) pointwise))
            (inst1 tempty (tapp (kT 0) (tvar 0) pointwise)) kP).
  apply (ty_app _ _ _ (tid (kT 0) FZP fb gb) tempty (kT 0) kP).
  - change (typ (evar FE (kT 0) :: nil) (wk refuter) (wk (tpi (kT 0) kP (tid (kT 0) FZP fb gb) tempty)) kP).
    apply (ty_wk nil refuter _ kP FE (kT 0) id_fb_gb_refuted). apply decode. exact ty_FE.
  - change (typ (evar FE (kT 0) :: nil) (tapp (kT 0) (tvar 0) pointwise)
              (inst1 (tid (kT 0) FZP fb gb) pointwise) (kT 0)).
    apply (ty_app _ _ _ Pw (tid (kT 0) FZP fb gb) (kT 0) (kT 0)).
    + apply ty_var; [exact HC | lk].
    + change (typ (evar FE (kT 0) :: nil) (tlam (kT 0) tempty (texfalso (kT 0) Idx (tvar 0)))
                (tpi kP (kT 0) tempty Idx) (kpi kP (kT 0))).
      apply (ty_lam _ tempty _ Idx kP (kT 0)); [now apply isty_empty|].
      apply (ty_exfalso _ (tvar 0) Idx (kT 0)).
      * apply ty_var; [now apply wf_empty | lk].
      * apply decode. now apply ty_Idx.
    + apply decode.
      assert (HC' : wf (evar Pw (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | now apply ty_Pw]).
      exact (ty_idform _ FZP fb gb (kT 0) (ty_FZP _ HC') (ty_fb _ HC') (ty_gb _ HC')).
  - apply decode.
    assert (HC' : wf (evar (tid (kT 0) FZP fb gb) (kT 0) :: evar FE (kT 0) :: nil)) by (apply wf_ext; [exact HC | exact HidC]).
    exact (ty_emptyform _ HC').
Qed.

Print Assumptions ty_bot.
Print Assumptions id_fb_gb_refuted.
Print Assumptions flat_funext_refuted.

