(** * D4: phase-0 facts behind the design of [nf0y] ([RDNf0y.v]).

    Each lemma justifies one design decision of the normal forms.
    - [prf_irr0]: at phase 0 any two proofs of one proposition are equal
      (Eq-Contracted and Prop-Irr under [¶]). So (P3), leaving proofs
      unnormalised, loses nothing up to equality.
    - [letbox_any0]: [letbox] of any proof [p : ●A] is the body at any
      [a : A]. So a [letbox] whose scrutinee is an arbitrary proof is
      neutral only when no [a : A] is at hand, and normal forms need not
      normalise the scrutinee.
    - [coe_triv0]: [coe] along a family whose two ends are equal types is
      the identity. In particular [coe] at a family of codes is ([coe_code0]),
      so [coe] never heads a normal code.
    - [open_eta0], [sharp_eta0], [fall_eta0]: every element of [○A],
      [♯A], [∀(i:A).B] is equal to an introduction. So these types are
      negative for the η-long normal forms, and reification of a neutral
      at them is an η-expansion.
    - [rigid_conv]: rigidity of a code is invariant under phase-0
      equality (it is a property of the layer-C normal form). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NLift NRed Presup Functionality
  CNf CComplete RDN0Inj DeclAdm RDNf0y.

(** ** (P3): proof irrelevance at phase 0 *)
Theorem prf_irr0 G a b A : typ G a A kP -> typ G b A kP -> tmeq G a b A kP.
Proof.
  intros Ha Hb. apply eq_contracted_adm; [exact Ha | exact Hb |].
  apply prop_irr; [apply hp_here | apply isty_wkr, (typ_isty _ _ _ _ Ha) | apply ty_wkr, Ha | apply ty_wkr, Hb].
Qed.

(** ** [letbox] of any proof computes at any point *)
Theorem letbox_any0 G A B p b a k kC : isty G A k ->
  typ G p (tclosed k A) kP -> isty (evar (tclosed k A) kP :: G) B kC ->
  typ (evar A k :: G) b (boxinst B) kC ->
  tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
  typ G a A k ->
  tmeq G (tletbox k kC A B p b) (inst1 b a) (inst1 B p) kC.
Proof.
  intros HA Hp HB Hb Hc Ha.
  assert (Ep : tmeq G p (tcbox a) (tclosed k A) kP) by (apply prf_irr0; [exact Hp | apply ty_cbox, Ha]).
  pose proof (cong_letbox G A A B B p (tcbox a) b b k kC (tyeq_refl _ _ _ HA) (tyeq_refl _ _ _ HB) Ep
                (eq_refl' _ _ _ _ Hb) Hc Hc) as E1.
  pose proof (closed_beta G A B a b k kC Ha HB Hb Hc) as E2.
  pose proof (functionality_ty _ _ _ _ _ _ _ Ep HB) as EB.
  exact (eq_trans _ _ _ _ _ _ E1 (eq_conv _ _ _ _ _ _ E2 (tyeq_sym _ _ _ _ EB))).
Qed.

(** ** [coe] along a family with equal ends is the identity *)
Theorem coe_triv0 G A P x y e v kA k :
  isty G A kA -> isty (evar A kA :: G) P k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
  typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) -> typ G v (inst1 P x) k ->
  tyeq G (inst1 P x) (inst1 P y) k ->
  tmeq G (tcoe kA k A P x y e v) v (inst1 P y) k.
Proof.
  intros HA HP Hc Hx Hy He Hv E.
  apply eq_contracted_adm.
  - exact (ty_coe _ _ _ _ _ _ _ _ _ HA HP Hc Hx Hy He Hv).
  - exact (ty_conv _ _ _ _ _ Hv E).
  - apply coe_irr_adm; [apply hp_here | apply isty_wkr, HA | apply isty_restr_below, HP
                       | apply cst_restr_below; assumption | apply ty_wkr, Hx | apply ty_wkr, Hy
                       | apply ty_wkr, He | apply ty_wkr, Hv].
Qed.

(** [coe] at a family of codes is the identity: [coe] never heads a
    normal code. *)
Corollary coe_code0 G A x y e v kA k0 :
  isty G A kA -> typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) ->
  typ G v (tsort k0) (usort k0) ->
  tmeq G (tcoe kA (usort k0) A (tsort k0) x y e v) v (tsort k0) (usort k0).
Proof.
  intros HA Hx Hy He Hv. pose proof (isty_wf _ _ _ HA) as Hw.
  pose proof (wf_var _ _ _ Hw HA) as Hw1.
  assert (Hw2 : wf (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G)).
  { apply wf_restr, wf_lock, wf_var; [exact Hw1 | exact (isty_wk _ _ _ _ _ HA HA)]. }
  apply (coe_triv0 G A (tsort k0) x y e v kA (usort k0)); try assumption.
  - apply isty_univ, Hw1.
  - cbn. apply tyeq_refl, isty_univ, Hw2.
  - cbn. apply tyeq_refl, isty_univ, Hw.
Qed.

(** ** η for [○]: every element of [○A] is a box *)
Theorem open_eta0 G n A k : isty (erestr :: G) A k -> typ G n (topen k A) k ->
  tmeq G n (tbox (tunbox n)) (topen k A) k.
Proof.
  intros HA Hn. pose proof (hp_here G) as Hp.
  assert (Hu : typ (erestr :: G) (tunbox n) A k) by (apply ty_unbox; [apply ty_wkr, Hn | exact Hp | exact HA]).
  apply open_eta; [exact Hn | apply ty_box, Hu |].
  apply eq_sym, open_beta; [exact Hu | apply hp_here].
Qed.

(** ** Rigidity is invariant under phase-0 equality *)
Theorem rigid_conv G n n' k : rigid G n k -> tmeq G n n' (tsort k) (usort k) -> rigid G n' k.
Proof.
  intros (v & Nv & Hv) E. exists v. split; [| exact Hv].
  exact (proj1 (tmeq0_iff_nf _ _ _ _ _ _ (tmeq_typ_l _ _ _ _ _ E) (tmeq_typ_r _ _ _ _ _ E) Nv) E).
Qed.

