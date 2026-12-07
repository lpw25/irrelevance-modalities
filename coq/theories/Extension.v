(** * SepTT extends MLTT with strict propositions.

    We define MLTT + SProp as a type theory on (a fragment of) SepTT's own
    sort-annotated syntax, with the standard rules: Russell-style
    universes [𝕋ᵢ : 𝕋ᵢ₊₁], a sort [SProp] of definitionally
    proof-irrelevant propositions, Π (impredicative into [SProp]), the
    propositions [⊤] and [⊥] with [⊥]-elimination into every sort, and
    identity types with [J]. Every judgement derivable in it is
    derivable in SepTT, so the embedding of MLTT + SProp into SepTT is the
    identity on syntax. It also has a relevant unit type with η, Σ-types
    (in [SProp] when both components are propositions) and binary sums
    of relevant types.

    The only rule that is not literally an SepTT rule is proof
    irrelevance, which MLTT + SProp has unconditionally. SepTT has it
    under [¶] ([Prop-Irr]), and [Eq-Contracted] removes the
    restriction.

    Notation: [A : SProp] is written [mtyp Γ A (tsort kP) (usort kP)], and
    a type [A] of sort [k] is [misty Γ A k] with [k] either [kT i] or [kP].
    As in [Typing.v], weakening and substitution are primitive, and there
    is a congruence rule for each term former (for [⊤], [⋆] and [⊥]
    reflexivity suffices, and for proofs of propositions proof irrelevance). The
    fragment has no code for [SProp] itself, because SepTT's [ℙ] is a ghost
    type. The propositional truncation [‖A‖] is SepTT's closed modality
    [● A], with [cbox] and [letbox] (into propositions) as its introduction
    and elimination; [letbox] into a proposition is the derived rule
    [ty_letbox_irr] ([ClosedElim.v]: its constancy premise holds by
    [Prop-Irr]), and its β-rule and the congruences of [cbox] and [letbox]
    are instances of proof irrelevance. Substitution is a primitive rule,
    as in SepTT. Universes are cumulative ([𝕋ᵢ] codes are [𝕋ᵢ₊₁] codes); since
    judgements record the sort, a term of a type of sort [𝕋ᵢ] is also
    one of sort [𝕋ᵢ₊₁]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing NDecl ClosedElim.

(** The sorts of MLTT + SProp. *)
Definition msort (k : kind) : Prop := match k with kT _ | kP => True | kG _ => False end.

Inductive mwf : ctx -> Prop :=
| m_wf_nil : mwf nil
| m_wf_var G A k : mwf G -> misty G A k -> mwf (evar A k :: G)

with misty : ctx -> tm -> kind -> Prop :=
| m_decode G A k : msort k -> mtyp G A (tsort k) (usort k) -> misty G A k
| m_isty_wk G A k B k' : misty G A k -> misty G B k' -> misty (evar B k' :: G) (wk A) k
| m_isty_subst G A k B k' a : misty (evar A k :: G) B k' -> mtyp G a A k -> misty G (inst1 B a) k'

with mtyp : ctx -> tm -> tm -> kind -> Prop :=
| m_var G n A k : mwf G -> lookup G n A k -> mtyp G (tvar n) A k
| m_conv G a A B k : mtyp G a A k -> mtyeq G A B k -> mtyp G a B k
| m_wk G t A k B k' : mtyp G t A k -> misty G B k' -> mtyp (evar B k' :: G) (wk t) (wk A) k
| m_typeform G i : mwf G -> mtyp G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i)))
| m_cumul G A i : mtyp G A (tsort (kT i)) (usort (kT i)) -> mtyp G A (tsort (kT (S i))) (usort (kT (S i)))
| m_lift G t A i : mtyp G t A (kT i) -> mtyp G t A (kT (S i))
| m_piform G A B kA kB : msort kA -> msort kB ->
    mtyp G A (tsort kA) (usort kA) -> mtyp (evar A kA :: G) B (tsort kB) (usort kB) ->
    mtyp G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB))
| m_lam G A b B kA kB : misty G A kA -> mtyp (evar A kA :: G) b B kB ->
    mtyp G (tlam kB A b) (tpi kA kB A B) (kpi kA kB)
| m_app G f a A B kA kB : mtyp G f (tpi kA kB A B) (kpi kA kB) -> mtyp G a A kA -> misty (evar A kA :: G) B kB ->
    mtyp G (tapp kB f a) (inst1 B a) kB
| m_unitform G : mwf G -> mtyp G tunit (tsort kP) (usort kP)
| m_star G : mwf G -> mtyp G tstar tunit kP
| m_emptyform G : mwf G -> mtyp G tempty (tsort kP) (usort kP)
| m_exfalso G a B k : mtyp G a tempty kP -> misty G B k -> mtyp G (texfalso k B a) B k
| m_idform G A a b k : msort k -> mtyp G A (tsort k) (usort k) -> mtyp G a A k -> mtyp G b A k ->
    mtyp G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k)))
| m_refl G A a k : misty G A k -> mtyp G a A k -> mtyp G (trefl k a) (tid k A a a) (kT (lvl k))
| m_J G A B d a b e kA kB :
    misty G A kA -> misty (Jctx G A kA) B kB -> mtyp (evar A kA :: G) d (reflinst kA B) kB ->
    mtyp G a A kA -> mtyp G b A kA -> mtyp G e (tid kA A a b) (kT (lvl kA)) ->
    mtyp G (tJ kA kB A B d a b e) (inst3 B a b e) kB
(* the relevant unit, Σ and sums (of relevant types: there are no ghost codes) *)
| m_ty_unitTform G : mwf G -> mtyp G tunitT (tsort (kT 0)) (usort (kT 0))
| m_ty_starT G : mwf G -> mtyp G tstarT tunitT (kT 0)
| m_ty_sigform G A B kA kB :
    mtyp G A (tsort kA) (usort kA) -> mtyp (evar A kA :: G) B (tsort kB) (usort kB) ->
    mtyp G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB))
| m_ty_pair G A B a b kA kB : misty G A kA -> misty (evar A kA :: G) B kB -> mtyp G a A kA -> mtyp G b (inst1 B a) kB ->
    mtyp G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB)
| m_ty_fst G A B p kA kB : mtyp G p (tsig kA kB A B) (ksig kA kB) -> misty G A kA -> misty (evar A kA :: G) B kB ->
    mtyp G (tfst kA kB p) A kA
| m_ty_snd G A B p kA kB : mtyp G p (tsig kA kB A B) (ksig kA kB) -> misty G A kA -> misty (evar A kA :: G) B kB ->
    mtyp G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB
| m_ty_sumform G A B k : sumsort k -> mtyp G A (tsort k) (usort k) -> mtyp G B (tsort k) (usort k) ->
    mtyp G (tsum k A B) (tsort k) (usort k)
| m_ty_inl G A B a k : sumsort k -> misty G B k -> mtyp G a A k -> mtyp G (tinl k a) (tsum k A B) k
| m_ty_inr G A B b k : sumsort k -> misty G A k -> mtyp G b B k -> mtyp G (tinr k b) (tsum k A B) k
| m_ty_case G A B C l r s k kC : sumsort k -> elimok k kC -> misty G A k -> misty G B k ->
    misty (evar (tsum k A B) k :: G) C kC ->
    mtyp (evar A k :: G) l (subst (sinlI k) C) kC -> mtyp (evar B k :: G) r (subst (sinrI k) C) kC ->
    mtyp G s (tsum k A B) k -> mtyp G (tcase k kC A B C l r s) (inst1 C s) kC
| m_subst G A k t B k' a : mtyp (evar A k :: G) t B k' -> mtyp G a A k -> mtyp G (inst1 t a) (inst1 B a) k'
(* the propositional truncation [‖A‖], as SepTT's [● A] *)
| m_sqform G A k : msort k -> mtyp G A (tsort k) (usort k) ->
    mtyp G (tclosed Pc k A) (tsort (kpred Pc (lvl k))) (usort (kpred Pc (lvl k)))
| m_sqI G a A k : mtyp G a A k -> mtyp G (tcbox Pc a) (tclosed Pc k A) (kpred Pc (lvl k))
| m_sqE G A B a b k i : misty G A k ->
    mtyp G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
    misty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B (kpred Pc i) ->
    mtyp (evar A k :: G) b (boxinst Pc B) (kpred Pc i) -> mtyp G (tletbox Pc k kP A B a b) (inst1 B a) (kpred Pc i)

with mtyeq : ctx -> tm -> tm -> kind -> Prop :=
| m_tyeq_decode G A B k : msort k -> mtmeq G A B (tsort k) (usort k) -> mtyeq G A B k
| m_tyeq_refl G A k : misty G A k -> mtyeq G A A k
| m_tyeq_sym G A B k : mtyeq G A B k -> mtyeq G B A k
| m_tyeq_trans G A B C k : mtyeq G A B k -> mtyeq G B C k -> mtyeq G A C k
| m_tyeq_wk G A B k C k' : mtyeq G A B k -> misty G C k' -> mtyeq (evar C k' :: G) (wk A) (wk B) k
| m_tyeq_subst G A k B B' k' a : mtyeq (evar A k :: G) B B' k' -> mtyp G a A k -> mtyeq G (inst1 B a) (inst1 B' a) k'

with mtmeq : ctx -> tm -> tm -> tm -> kind -> Prop :=
| m_eq_refl G a A k : mtyp G a A k -> mtmeq G a a A k
| m_eq_sym G a b A k : mtmeq G a b A k -> mtmeq G b a A k
| m_eq_trans G a b c A k : mtmeq G a b A k -> mtmeq G b c A k -> mtmeq G a c A k
| m_eq_conv G a b A B k : mtmeq G a b A k -> mtyeq G A B k -> mtmeq G a b B k
| m_eq_wk G a b A k B k' : mtmeq G a b A k -> misty G B k' -> mtmeq (evar B k' :: G) (wk a) (wk b) (wk A) k
| m_eq_cumul G A B i : mtmeq G A B (tsort (kT i)) (usort (kT i)) -> mtmeq G A B (tsort (kT (S i))) (usort (kT (S i)))
| m_eq_lift G a b A i : mtmeq G a b A (kT i) -> mtmeq G a b A (kT (S i))
| m_sprop_irr G a b A : mtyp G A (tsort kP) (usort kP) -> mtyp G a A kP -> mtyp G b A kP -> mtmeq G a b A kP
| m_pi_beta G A b B a kA kB : mtyp (evar A kA :: G) b B kB -> mtyp G a A kA ->
    mtmeq G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB
| m_pi_eta G A B f g kA kB : misty G A kA -> mtyp G f (tpi kA kB A B) (kpi kA kB) -> mtyp G g (tpi kA kB A B) (kpi kA kB) ->
    mtmeq (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
    mtmeq G f g (tpi kA kB A B) (kpi kA kB)
| m_J_beta G A B d a kA kB :
    misty G A kA -> misty (Jctx G A kA) B kB -> mtyp (evar A kA :: G) d (reflinst kA B) kB -> mtyp G a A kA ->
    mtmeq G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB
| m_cong_pi G A A' B B' kA kB :
    mtmeq G A A' (tsort kA) (usort kA) -> mtmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    mtmeq G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB))
| m_cong_app G f f' a a' A B kA kB :
    mtmeq G f f' (tpi kA kB A B) (kpi kA kB) -> mtmeq G a a' A kA -> misty (evar A kA :: G) B kB ->
    mtmeq G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB
| m_cong_id G A A' a a' b b' k :
    mtmeq G A A' (tsort k) (usort k) -> mtmeq G a a' A k -> mtmeq G b b' A k ->
    mtmeq G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k)))
| m_cong_lam G A A' b b' B kA kB : mtyeq G A A' kA -> mtmeq (evar A kA :: G) b b' B kB ->
    mtmeq G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB)
| m_cong_exfalso G B B' a a' k : mtyeq G B B' k -> mtmeq G a a' tempty kP ->
    mtmeq G (texfalso k B a) (texfalso k B' a') B k
| m_cong_refl G A a a' k : misty G A k -> mtmeq G a a' A k -> mtmeq G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k))
| m_cong_J G A A' B B' d d' a a' b b' e e' kA kB :
    mtyeq G A A' kA -> mtyeq (Jctx G A kA) B B' kB -> mtmeq (evar A kA :: G) d d' (reflinst kA B) kB ->
    mtmeq G a a' A kA -> mtmeq G b b' A kA -> mtmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
    mtmeq G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB
| m_cong_sq G A A' k : mtmeq G A A' (tsort k) (usort k) ->
    mtmeq G (tclosed Pc k A) (tclosed Pc k A') (tsort (kpred Pc (lvl k))) (usort (kpred Pc (lvl k)))
| m_unitT_eta G a : mtyp G a tunitT (kT 0) -> mtmeq G a tstarT tunitT (kT 0)
| m_sig_beta1 G A B a b kA kB : misty G A kA -> misty (evar A kA :: G) B kB -> mtyp G a A kA -> mtyp G b (inst1 B a) kB ->
    mtmeq G (tfst kA kB (tpair kA kB a b)) a A kA
| m_sig_beta2 G A B a b kA kB : misty G A kA -> misty (evar A kA :: G) B kB -> mtyp G a A kA -> mtyp G b (inst1 B a) kB ->
    mtmeq G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB
| m_sig_eta G A B p kA kB : mtyp G p (tsig kA kB A B) (ksig kA kB) -> misty G A kA -> misty (evar A kA :: G) B kB ->
    mtmeq G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB)
| m_sum_beta_inl G A B C l r a k kC : sumsort k -> elimok k kC -> misty G A k -> misty G B k ->
    misty (evar (tsum k A B) k :: G) C kC ->
    mtyp (evar A k :: G) l (subst (sinlI k) C) kC -> mtyp (evar B k :: G) r (subst (sinrI k) C) kC -> mtyp G a A k ->
    mtmeq G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC
| m_sum_beta_inr G A B C l r b k kC : sumsort k -> elimok k kC -> misty G A k -> misty G B k ->
    misty (evar (tsum k A B) k :: G) C kC ->
    mtyp (evar A k :: G) l (subst (sinlI k) C) kC -> mtyp (evar B k :: G) r (subst (sinrI k) C) kC -> mtyp G b B k ->
    mtmeq G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC
| m_cong_sig G A A' B B' kA kB :
    mtmeq G A A' (tsort kA) (usort kA) -> mtmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    mtmeq G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB))
| m_cong_pair G A B a a' b b' kA kB : misty G A kA -> misty (evar A kA :: G) B kB ->
    mtmeq G a a' A kA -> mtmeq G b b' (inst1 B a) kB ->
    mtmeq G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB)
| m_cong_fst G A B p p' kA kB : mtmeq G p p' (tsig kA kB A B) (ksig kA kB) -> misty G A kA -> misty (evar A kA :: G) B kB ->
    mtmeq G (tfst kA kB p) (tfst kA kB p') A kA
| m_cong_snd G A B p p' kA kB : mtmeq G p p' (tsig kA kB A B) (ksig kA kB) -> misty G A kA -> misty (evar A kA :: G) B kB ->
    mtmeq G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB
| m_cong_sum G A A' B B' k : sumsort k -> mtmeq G A A' (tsort k) (usort k) -> mtmeq G B B' (tsort k) (usort k) ->
    mtmeq G (tsum k A B) (tsum k A' B') (tsort k) (usort k)
| m_cong_inl G A B a a' k : sumsort k -> misty G B k -> mtmeq G a a' A k -> mtmeq G (tinl k a) (tinl k a') (tsum k A B) k
| m_cong_inr G A B b b' k : sumsort k -> misty G A k -> mtmeq G b b' B k -> mtmeq G (tinr k b) (tinr k b') (tsum k A B) k
| m_cong_case G A A' B B' C C' l l' r r' s s' k kC : sumsort k -> elimok k kC -> mtyeq G A A' k -> mtyeq G B B' k ->
    mtyeq (evar (tsum k A B) k :: G) C C' kC ->
    mtmeq (evar A k :: G) l l' (subst (sinlI k) C) kC -> mtmeq (evar B k :: G) r r' (subst (sinrI k) C) kC ->
    mtmeq G s s' (tsum k A B) k ->
    mtmeq G (tcase k kC A B C l r s) (tcase k kC A' B' C' l' r' s') (inst1 C s) kC
| m_eq_subst G A k t u B k' a : mtmeq (evar A k :: G) t u B k' -> mtyp G a A k ->
    mtmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'.

Scheme mwf_mut := Induction for mwf Sort Prop
  with misty_mut := Induction for misty Sort Prop
  with mtyp_mut := Induction for mtyp Sort Prop
  with mtyeq_mut := Induction for mtyeq Sort Prop
  with mtmeq_mut := Induction for mtmeq Sort Prop.
Combined Scheme mltt_mut from mwf_mut, misty_mut, mtyp_mut, mtyeq_mut, mtmeq_mut.

(** Proof irrelevance without restriction, from [Prop-Irr] and [Eq-Contracted]. *)
Lemma sprop_irr G a b A : typ G A (tsort kP) (usort kP) -> typ G a A kP -> typ G b A kP -> tmeq G a b A kP.
Proof.
  intros HA Ha Hb. apply eq_contracted_adm; [exact Ha | exact Hb |].
  apply prop_irr; [apply hp_here | apply decode, ty_wkr, HA | apply ty_wkr, Ha | apply ty_wkr, Hb].
Qed.

(** ** SepTT extends MLTT + SProp *)

Theorem extension :
  (forall G, mwf G -> wf G) /\
  (forall G A k, misty G A k -> isty G A k) /\
  (forall G t A k, mtyp G t A k -> typ G t A k) /\
  (forall G A B k, mtyeq G A B k -> tyeq G A B k) /\
  (forall G a b A k, mtmeq G a b A k -> tmeq G a b A k).
Proof.
  apply mltt_mut; intros; try solve [econstructor; eauto].
  - eapply ty_letbox_irr; [left; reflexivity | eassumption ..].
  - apply sprop_irr; auto.
Qed.

Print Assumptions extension.
