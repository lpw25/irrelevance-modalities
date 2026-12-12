(** * PROPOSED MODIFICATION of the η-long phase-0 normal forms ([RDNfL.nfL]).

    This file is NOT the official definition. It is a marked local copy of
    [RDNfL.nfL]/[RDNfL.neL], named [nfLx]/[neLx], with the changes that
    the counterexamples of [RDNfLCounter.v] call for, and one optional
    change discussed in the report:

    (P1) Codes at every recorded sort. A code clause concludes at any
         recorded sort [k] above the minimal one ([kle (usort k') k]),
         instead of only at [usort k'] (counterexample (C1),
         [RDNfLCounter.NormalisationL_false]). This is how [nfcC] treats
         codes at layer C.
    (P2) Cumulativity at neutral codes. The switch [nfLx_ne] compares the
         inferred and the expected type up to equality ([tyeqk], as
         before) *or* up to cumulativity of universes ([𝕋ᵢ ≤ 𝕋ⱼ],
         [i ≤ j]) (counterexample (C2),
         [RDNfLCounter.NormalisationL_false_cumul]).
    (P3) (Optional, parameter [irrP].) Proofs need not be normalised:
         with [irrP] true, every element of a proposition is a normal form
         ([nfLx_prf]). With [irrP := False] the normal forms are exactly
         (P1)+(P2) applied to [nfL].

    Why (P3) is offered: with proofs normalised ([irrP := False]),
    normalisation implies the consistency of the MLTT fragment at phase 0
    ([NormalisationLx_consistent]), and [ℙ] is impredicative in that
    fragment ([polyid_prop]: [Π(X:ℙ). X → X : ℙ]). So the statement
    contains the normalisation of proofs of an impredicative theory with
    a cumulative hierarchy (System F, Fω and more); a level-stratified
    Kripke relation in the style of layers S/C cannot interpret [ℙ] (its
    elements' packs would be needed at every level). With (P3) proofs are
    exempt, as they are at layer C ([nfC_irr]), and the remaining problem
    is predicative. Whether the readback (strand B) can use (P3) is a
    design decision for the caller.

    Every original normal form is one here ([nfL_nfLx]); the
    counterexamples are normal forms here ([C1_fixed], [C2_fixed]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf RDExist RDNfL RDNfLCounter.

(** Inferred type [T] (sort [kn]) used at [A] (sort [k]): equal, or both
    universes, the inferred one below the used one. *)
Definition cumL (G : ctx) (T A : tm) (kn k : kind) : Prop :=
  samecls kn k /\
  (tyeqk G T A kn \/
   exists i j, i <= j /\ tyeq G T (tsort (kT i)) (kT (S i)) /\ tyeq G (tsort (kT j)) A (kT (S j))).

Section NfLx.
Variable irrP : Prop.

Inductive nfLx : ctx -> tm -> tm -> kind -> Prop :=
(* codes, at a universe [tsort k'], recorded at any sort [k] above [usort k'] (P1) *)
| nfLx_sort G k0 k' k : kle (usort k0) k' -> kle (usort k') k -> typ G (tsort k0) (tsort k') k ->
    nfLx G (tsort k0) (tsort k') k
| nfLx_cpi G k' k kA kB F B : kle (kpi kA kB) k' -> kle (usort k') k ->
    nfLx G F (tsort kA) (usort kA) -> nfLx (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) (tsort k') k -> nfLx G (tpi kA kB F B) (tsort k') k
| nfLx_csig G k' k kA kB F B : kle (ksig kA kB) k' -> kle (usort k') k ->
    nfLx G F (tsort kA) (usort kA) -> nfLx (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) (tsort k') k -> nfLx G (tsig kA kB F B) (tsort k') k
| nfLx_csum G k' k k0 A1 A2 : sumsort k0 -> kle k0 k' -> kle (usort k') k ->
    nfLx G A1 (tsort k0) (usort k0) -> nfLx G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) (tsort k') k -> nfLx G (tsum k0 A1 A2) (tsort k') k
| nfLx_cid G k' k kA A0 a b : kle (kT (lvl kA)) k' -> kle (usort k') k ->
    nfLx G A0 (tsort kA) (usort kA) -> nfLx G a A0 kA -> nfLx G b A0 kA ->
    typ G (tid kA A0 a b) (tsort k') k -> nfLx G (tid kA A0 a b) (tsort k') k
| nfLx_cunit G k' k : kle kP k' -> kle (usort k') k -> typ G tunit (tsort k') k -> nfLx G tunit (tsort k') k
| nfLx_cempty G k' k : kle kP k' -> kle (usort k') k -> typ G tempty (tsort k') k -> nfLx G tempty (tsort k') k
| nfLx_cunitT G k' k : kle (kT 0) k' -> kle (usort k') k -> typ G tunitT (tsort k') k -> nfLx G tunitT (tsort k') k
| nfLx_cclosed G k' k k0 A0 : kle kP k' -> kle (usort k') k -> nfLx G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) (tsort k') k -> nfLx G (tclosed k0 A0) (tsort k') k
(* η-long introductions *)
| nfLx_lam G k kA kB F B X b : nfLx (evar F kA :: G) b B kB ->
    typ G (tlam kB X b) (tpi kA kB F B) k -> nfLx G (tlam kB X b) (tpi kA kB F B) k
| nfLx_pair G k kA kB F B a b TB : nfLx G a F kA -> nfLx G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    nfLx G b TB kB -> typ G (tpair kA kB a b) (tsig kA kB F B) k -> nfLx G (tpair kA kB a b) (tsig kA kB F B) k
| nfLx_starT G k : typ G tstarT tunitT k -> nfLx G tstarT tunitT k
| nfLx_star G k : typ G tstar tunit k -> nfLx G tstar tunit k
(* positive introductions *)
| nfLx_inl G k k0 A1 A2 a : nfLx G a A1 k0 -> typ G (tinl k0 a) (tsum k0 A1 A2) k -> nfLx G (tinl k0 a) (tsum k0 A1 A2) k
| nfLx_inr G k k0 A1 A2 b : nfLx G b A2 k0 -> typ G (tinr k0 b) (tsum k0 A1 A2) k -> nfLx G (tinr k0 b) (tsum k0 A1 A2) k
| nfLx_refl G k kA A0 a b x : nfLx G x A0 kA ->
    typ G (trefl kA x) (tid kA A0 a b) k -> nfLx G (trefl kA x) (tid kA A0 a b) k
| nfLx_cbox G k k0 A0 a : nfLx G a A0 k0 -> typ G (tcbox a) (tclosed k0 A0) k -> nfLx G (tcbox a) (tclosed k0 A0) k
(* the switch, up to cumulativity of universes (P2) *)
| nfLx_ne G n T kn A k : neLx G n T kn -> baseL A -> cumL G T A kn k -> typ G n A k ->
    nfLx G n A k
(* (P3) proofs are exempt, when [irrP] *)
| nfLx_prf G t A : irrP -> typ G t A kP -> nfLx G t A kP

with neLx : ctx -> tm -> tm -> kind -> Prop :=
| neLx_var G x T k : wf G -> lookup G x T k -> neLx G (tvar x) T k
| neLx_app G kn kA kB n a F B TB : neLx G n (tpi kA kB F B) kn -> nfLx G a F kA ->
    nfLx G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    typ G (tapp kB n a) TB kB -> neLx G (tapp kB n a) TB kB
| neLx_fst G kn kA kB n F B : neLx G n (tsig kA kB F B) kn ->
    typ G (tfst kA kB n) F kA -> neLx G (tfst kA kB n) F kA
| neLx_snd G kn kA kB n F B TB : neLx G n (tsig kA kB F B) kn ->
    nfLx G TB (tsort kB) (usort kB) -> tyeq G (inst1 B (tfst kA kB n)) TB kB ->
    typ G (tsnd kA kB n) TB kB -> neLx G (tsnd kA kB n) TB kB
| neLx_case G kn k kC A B C l r n TL TR TC : neLx G n (tsum k A B) kn ->
    nfLx (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nfLx (evar A k :: G) TL (tsort kC) (usort kC) -> tyeq (evar A k :: G) (subst (sinlI k) C) TL kC ->
    nfLx (evar A k :: G) l TL kC ->
    nfLx (evar B k :: G) TR (tsort kC) (usort kC) -> tyeq (evar B k :: G) (subst (sinrI k) C) TR kC ->
    nfLx (evar B k :: G) r TR kC ->
    nfLx G TC (tsort kC) (usort kC) -> tyeq G (inst1 C n) TC kC ->
    typ G (tcase k kC A B C l r n) TC kC -> neLx G (tcase k kC A B C l r n) TC kC
| neLx_J G kn kA kB A B d a b e TD TR : neLx G e (tid kA A a b) kn ->
    nfLx (Jctx G A kA) B (tsort kB) (usort kB) ->
    nfLx (evar A kA :: G) TD (tsort kB) (usort kB) -> tyeq (evar A kA :: G) (reflinst kA B) TD kB ->
    nfLx (evar A kA :: G) d TD kB ->
    nfLx G TR (tsort kB) (usort kB) -> tyeq G (inst3 B a b e) TR kB ->
    typ G (tJ kA kB A B d a b e) TR kB -> neLx G (tJ kA kB A B d a b e) TR kB
| neLx_exfalso G k B a : nfLx G a tempty kP -> nfLx G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> neLx G (texfalso k B a) B k
| neLx_letbox G kn kA A B a b TB TR : neLx G a (tclosed kA A) kn ->
    nfLx (evar (tclosed kA A) kP :: G) B (tsort kP) (usort kP) ->
    nfLx (evar A kA :: G) TB (tsort kP) (usort kP) -> tyeq (evar A kA :: G) (boxinst B) TB kP ->
    nfLx (evar A kA :: G) b TB kP ->
    nfLx G TR (tsort kP) (usort kP) -> tyeq G (inst1 B a) TR kP ->
    typ G (tletbox kA kP A B a b) TR kP -> neLx G (tletbox kA kP A B a b) TR kP.

Scheme nfLx_mut := Induction for nfLx Sort Prop
  with neLx_mut := Induction for neLx Sort Prop.
Combined Scheme nfLx_ind2 from nfLx_mut, neLx_mut.

Lemma nfLx_typ G v A k : nfLx G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma neLx_typ G n T k : neLx G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

Inductive nctxLx : ctx -> Prop :=
| nctxLx_nil : nctxLx []
| nctxLx_var G A k : nctxLx G -> mlttS A -> nfLx G A (tsort k) (usort k) -> nctxLx (evar A k :: G).

(** The corrected statement. *)
Definition NormalisationLx : Prop :=
  forall G t A k, nctxLx G -> ~ haspred G -> mlttS t -> mlttS A -> nfLx G A (tsort k) (usort k) ->
    typ G t A k -> exists v, nfLx G v A k /\ mlttS v /\ tmeq G t v A k.

End NfLx.

(** ** The original normal forms are normal forms here *)

Lemma kle_refl' k : kle k k.
Proof. destruct k; cbn; auto. Qed.

Lemma nfL_nfLx irrP :
  (forall G v A k, nfL G v A k -> nfLx irrP G v A k) /\ (forall G n T k, neL G n T k -> neLx irrP G n T k).
Proof.
  apply nfL_ind2; intros;
    try solve [econstructor; eauto using kle_refl'].
  (* the switch *)
  eapply nfLx_ne; eauto. split; [assumption | left; assumption].
Qed.

Lemma nctxL_nctxLx irrP G : nctxL G -> nctxLx irrP G.
Proof. induction 1; constructor; auto. apply (proj1 (nfL_nfLx irrP)); assumption. Qed.

(** Exempting proofs only adds normal forms. *)
Lemma nfLx_mono (P Q : Prop) : (P -> Q) ->
  (forall G v A k, nfLx P G v A k -> nfLx Q G v A k) /\ (forall G n T k, neLx P G n T k -> neLx Q G n T k).
Proof.
  intros PQ. apply nfLx_ind2; intros; try solve [econstructor; eauto].
Qed.

(** ** The counterexamples have normal forms here *)

Lemma C1_fixed irrP : nfLx irrP [] tunit (tsort kP) (kT 1).
Proof. apply nfLx_cunit; [exact Logic.I | cbn; lia | exact typ_unit_T1]. Qed.

Lemma C2_fixed irrP : nfLx irrP G0 (tvar 0) (tsort (kT 1)) (kT 2).
Proof.
  apply (nfLx_ne irrP G0 (tvar 0) (tsort (kT 0)) (kT 1)).
  - apply neLx_var; [exact wf_G0 |]. change (tsort (kT 0)) with (wk (tsort (kT 0))). apply look_here.
  - exact Logic.I.
  - split; [exact Logic.I | right]. exists 0, 1. split; [lia | split].
    + apply tyeq_refl, decode, ty_typeform, wf_G0.
    + apply tyeq_refl, decode, ty_typeform, wf_G0.
  - exact typ_X_T1.
Qed.

(** ** Strength of the statement with proofs normalised *)

Lemma nfLx_nil_empty irrP : ~ irrP ->
  (forall G v A k, nfLx irrP G v A k -> G = [] -> A = tempty -> False) /\
  (forall G n T k, neLx irrP G n T k -> G = [] -> False).
Proof.
  intros NI. apply nfLx_ind2; intros; subst; try discriminate; eauto.
  match goal with H : lookup [] _ _ _ |- _ => inversion H end.
Qed.

(** With proofs normalised, normalisation gives the consistency of the
    MLTT fragment at phase 0: [𝟎] has no closed MLTT proof. *)
Theorem NormalisationLx_consistent : NormalisationLx False -> ~ exists t, mlttS t /\ typ [] t tempty kP.
Proof.
  intros N (t & Mt & Ht).
  assert (HE : nfLx False [] tempty (tsort kP) (usort kP)).
  { apply nfLx_cempty; [exact Logic.I | apply kle_refl' | apply ty_emptyform, wf_nil]. }
  destruct (N [] t tempty kP (nctxLx_nil _) ltac:(intros Hp; inversion Hp) Mt Logic.I HE Ht) as (v & Hv & _).
  exact (proj1 (nfLx_nil_empty False (fun x => x)) _ _ _ _ Hv eq_refl eq_refl).
Qed.

(** [ℙ] is impredicative in the MLTT fragment: [Π(X:ℙ). X → X] is a
    proposition, and a normal one. *)
Definition polyid : tm := tpi (kT 0) kP (tsort kP) (tpi kP kP (tvar 0) (tvar 1)).

Lemma polyid_prop : mlttS polyid /\ typ [] polyid (tsort kP) (usort kP) /\
  forall irrP, nfLx irrP [] polyid (tsort kP) (usort kP).
Proof.
  assert (w1 : wf [evar (tsort kP) (kT 0)]) by (apply wf_var; [apply wf_nil | apply decode, ty_propform, wf_nil]).
  assert (T0 : typ [evar (tsort kP) (kT 0)] (tvar 0) (tsort kP) (usort kP)).
  { apply ty_var; [exact w1 |]. change (tsort kP) with (wk (tsort kP)). apply look_here. }
  assert (w2 : wf [evar (tvar 0) kP; evar (tsort kP) (kT 0)]) by (apply wf_var; [exact w1 | apply decode, T0]).
  assert (T1 : typ [evar (tvar 0) kP; evar (tsort kP) (kT 0)] (tvar 1) (tsort kP) (usort kP)).
  { apply ty_var; [exact w2 |]. change (tsort kP) with (wk (wk (tsort kP))). apply look_there, look_here. }
  assert (Ti : typ [evar (tsort kP) (kT 0)] (tpi kP kP (tvar 0) (tvar 1)) (tsort kP) (usort kP)).
  { exact (ty_piform _ _ _ kP kP T0 T1). }
  assert (T : typ [] polyid (tsort kP) (usort kP)).
  { exact (ty_piform [] (tsort kP) _ (kT 0) kP (ty_propform _ wf_nil) Ti). }
  split; [cbn; tauto | split; [exact T |]].
  intros irrP. apply nfLx_cpi; [exact Logic.I | apply kle_refl' | | | exact T].
  - apply nfLx_sort; [apply kle_refl' | apply kle_refl' | apply ty_propform, wf_nil].
  - apply nfLx_cpi; [exact Logic.I | apply kle_refl' | | | exact Ti].
    + apply (nfLx_ne irrP _ (tvar 0) (tsort kP) (kT 0)); [apply neLx_var; [exact w1 | lk] | exact Logic.I | | exact T0].
      split; [exact Logic.I | left; exists 0; apply tyeq_refl, decode, ty_propform, w1].
    + apply (nfLx_ne irrP _ (tvar 1) (tsort kP) (kT 0)); [apply neLx_var; [exact w2 | lk] | exact Logic.I | | exact T1].
      split; [exact Logic.I | left; exists 0; apply tyeq_refl, decode, ty_propform, w2].
Qed.
