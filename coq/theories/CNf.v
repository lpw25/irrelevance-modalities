(** * Normal forms at [¶]-worlds.

    [nfC Γ t A k v]: the term [t : A] (of sort [k]) has the η-long normal
    form [v]. The context is meant to prove [¶]. Types are analysed by
    shape reduction ([redTy]), terms by phase-c reduction ([redTmC]); so
    the validity-only formers never appear at the head of a type, and
    their introductions and eliminations have computed away. Then:
    - propositions are irrelevant: their elements are erased to [⋆];
    - elements of [Π], [Σ] and the relevant unit are η-expanded;
    - elements of sums, identity types, [Param(I)] and neutral types are
      weak-head normalised; a family [λᵖ(i:X).T] records the domain and
      the constancy of its body, as [∀] and [∃] codes do, for the
      congruence of [λᵖ];
    - universe elements (codes) are normalised structurally ([nfcC]); the
      code [○A] by the shape of [A], since its code depends only on the
      type [A] under [¶] ([cong_open]);
    - types occurring in terms (motives, the type of [exfalso]) are
      normalised as types ([nfT]).

    [nfT Γ A k v]: the type [A] (of sort [k]) has the shape normal form
    [v]. Equal types under [¶] are exactly those with one shape:
    propositions are all equal (Prop-Collapse), the validity-only formers
    are stripped by [redTy] (shape transparency), and the argument of a
    neutral application [F a] of a parameterised type is ignored
    (Param-Irr).

    Neutrals infer their type and sort; inferred and used types are
    compared at some level of the inferred sort's class ([tyeqk]). The
    type inferred for [H a e] is that of [e]: under [¶] the types
    [Id(♭○A, (box a)♭, (box b)♭)] and [Id(♭A, a♭, b♭)] are equal, and only
    the former is determined by [e]. Likewise [a] is normalised at the
    shape [X] of [♭○A], which is determined by [e], rather than at [A],
    which [H a e] does not record. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe.

(** Typed reduction at phase c. *)
Definition redTmC (G : ctx) (t u A : tm) (k : kind) : Prop :=
  reds phc t u /\ typ G t A k /\ typ G u A k /\ tmeq G t u A k.

(** The sort of class [k] at level [j]. *)
Definition kcls (k : kind) (j : nat) : kind := match k with kT _ => kT j | kP => kP end.

Definition samecls (k k' : kind) : Prop :=
  match k, k' with kT _, kT _ | kP, kP => True | _, _ => False end.

(** Type equality at some level of the class of [k]. *)
Definition tyeqk (G : ctx) (A B : tm) (k : kind) : Prop := exists j, tyeq G A B (kcls k j).

(** Neutral types other than an application of a parameterised type. *)
Definition notpapp (t : tm) : Prop := match t with tpapp _ _ _ _ => False | _ => True end.

Inductive nfC : ctx -> tm -> tm -> kind -> tm -> Prop :=
| nfC_irr G t A : typ G t A kP -> nfC G t A kP tstar
| nfC_code G t A k k' w v : notP k -> redTy G A (tsort k') k -> redTmC G t w A k -> nfcC G w k' v ->
    nfC G t A k v
| nfC_pi G t A k kA kB F B vb : notP k -> typ G t A k -> redTy G A (tpi kA kB F B) k ->
    nfC (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB vb -> nfC G t A k (tlam kB tstar vb)
| nfC_sig G t A k kA kB F B v1 v2 : notP k -> typ G t A k -> redTy G A (tsig kA kB F B) k ->
    nfC G (tfst kA kB t) F kA v1 -> nfC G (tsnd kA kB t) (inst1 B (tfst kA kB t)) kB v2 ->
    nfC G t A k (tpair kA kB v1 v2)
| nfC_unit G t A k : notP k -> typ G t A k -> redTy G A tunitT k -> nfC G t A k tstarT
| nfC_inl G t A k k0 A1 A2 a va : notP k -> redTy G A (tsum k0 A1 A2) k -> redTmC G t (tinl k0 a) A k ->
    nfC G a A1 k0 va -> nfC G t A k (tinl k0 va)
| nfC_inr G t A k k0 A1 A2 b vb : notP k -> redTy G A (tsum k0 A1 A2) k -> redTmC G t (tinr k0 b) A k ->
    nfC G b A2 k0 vb -> nfC G t A k (tinr k0 vb)
| nfC_refl G t A k kA A0 a b x vx : notP k -> redTy G A (tid kA A0 a b) k -> redTmC G t (trefl kA x) A k ->
    nfC G x A0 kA vx -> nfC G t A k (trefl kA vx)
| nfC_plam G t A k kI k0 I0 X T vT : notP k -> redTy G A (tparam kI k0 I0) k ->
    redTmC G t (tplam kI k0 X T) A k -> tyeq G X I0 kI ->
    tyeq (erestr :: elock Msharp :: evar (wk X) kI :: evar X kI :: G) (wk T) (ren (upr S) T) k0 ->
    nfC (evar I0 kI :: G) T (tsort k0) (usort k0) vT -> nfC G t A k (tplam kI k0 tstar vT)
| nfC_ne G t A k X n v T kn : notP k -> redTy G A X k -> neDataC X -> redTmC G t n A k -> neutral phc n ->
    nfneC G n v T kn -> samecls kn k -> tyeqk G T A kn -> nfC G t A k v

(** Codes in weak-head normal form, in the universe [tsort k']. Formers
    record that their sort fits the universe. *)
with nfcC : ctx -> tm -> kind -> tm -> Prop :=
| nfcC_sort G k0 k' : nfcC G (tsort k0) k' (tsort k0)
| nfcC_pi G kA kB F B k' vF vB : kle (kpi kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcC G (tpi kA kB F B) k' (tpi kA kB vF vB)
| nfcC_fall G kA kB F B k' vF vB : kle (kpi kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB ->
    tyeq (erestr :: elock Msharp :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
    nfcC G (tfall kA kB F B) k' (tfall kA kB vF vB)
| nfcC_exists G kA kB F B k' vF vB : kle (kpi kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB ->
    tyeq (erestr :: elock Msharp :: evar (wk F) kA :: evar F kA :: G) (wk B) (ren (upr S) B) kB ->
    nfcC G (texists kA kB F B) k' (texists kA kB vF vB)
| nfcC_sig G kA kB F B k' vF vB : kle (ksig kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcC G (tsig kA kB F B) k' (tsig kA kB vF vB)
| nfcC_sum G k0 A1 A2 k' v1 v2 : sumsort k0 -> kle k0 k' -> nfC G A1 (tsort k0) (usort k0) v1 ->
    nfC G A2 (tsort k0) (usort k0) v2 -> nfcC G (tsum k0 A1 A2) k' (tsum k0 v1 v2)
| nfcC_id G kA A0 a b k' vA va vb : kle (kT (lvl kA)) k' -> nfC G A0 (tsort kA) (usort kA) vA ->
    nfC G a A0 kA va -> nfC G b A0 kA vb -> nfcC G (tid kA A0 a b) k' (tid kA vA va vb)
| nfcC_open G k0 A0 k' vA : kle k0 k' -> typ (erestr :: G) A0 (tsort k0) (usort k0) ->
    nfT (erestr :: G) A0 k0 vA -> nfcC G (topen k0 A0) k' (topen k0 vA)
| nfcC_closed G k0 A0 k' vA : kle kP k' -> nfC G A0 (tsort k0) (usort k0) vA ->
    nfcC G (tclosed k0 A0) k' (tclosed k0 vA)
| nfcC_flat G k0 A0 k' vA : kle k0 k' -> nfC (elock Mflat :: G) A0 (tsort k0) (usort k0) vA ->
    nfcC G (tflat k0 A0) k' (tflat k0 vA)
| nfcC_sharp G k0 A0 k' vA : kle k0 k' -> nfC G A0 (tsort k0) (usort k0) vA ->
    nfcC G (tsharp k0 A0) k' (tsharp k0 vA)
| nfcC_param G kI k0 I k' vI : kle (kpi kI (usort k0)) k' -> nfC G I (tsort kI) (usort kI) vI ->
    nfcC G (tparam kI k0 I) k' (tparam kI k0 vI)
| nfcC_unit G k' : nfcC G tunit k' tunit
| nfcC_empty G k' : nfcC G tempty k' tempty
| nfcC_unitT G k' : nfcC G tunitT k' tunitT
| nfcC_ne G n k' v T kn k0 : neutral phc n -> nfneC G n v T kn -> notP kn -> kle k0 k' ->
    tyeqk G T (tsort k0) kn -> nfcC G n k' v

(** Neutral normal forms, inferring the type and sort of the neutral. *)
with nfneC : ctx -> tm -> tm -> tm -> kind -> Prop :=
| nfneC_var G x T k : wf G -> lookup G x T k -> nfneC G (tvar x) (tvar x) T k
| nfneC_app G kB n a vn va T kn kA F B : nfneC G n vn T kn -> notP kn -> redTy G T (tpi kA kB F B) kn ->
    typ G n (tpi kA kB F B) (kpi kA kB) -> nfC G a F kA va ->
    nfneC G (tapp kB n a) (tapp kB vn va) (inst1 B a) kB
| nfneC_fst G kA kB n vn T kn F B : nfneC G n vn T kn -> notP kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneC G (tfst kA kB n) (tfst kA kB vn) F kA
| nfneC_snd G kA kB n vn T kn F B : nfneC G n vn T kn -> notP kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneC G (tsnd kA kB n) (tsnd kA kB vn) (inst1 B (tfst kA kB n)) kB
| nfneC_case G k kC A B C l r n vn T kn vC vl vr : nfneC G n vn T kn -> notP kn -> tyeqk G T (tsum k A B) kn ->
    typ G n (tsum k A B) k -> sumsort k ->
    nfT (evar (tsum k A B) k :: G) C kC vC ->
    nfC (evar A k :: G) l (subst (sinlI k) C) kC vl -> nfC (evar B k :: G) r (subst (sinrI k) C) kC vr ->
    nfneC G (tcase k kC A B C l r n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC
| nfneC_J G kA kB A B d a b e ve T kn vB vd va vb : nfneC G e ve T kn -> notP kn -> tyeqk G T (tid kA A a b) kn ->
    typ G e (tid kA A a b) (kT (lvl kA)) ->
    nfT (Jctx G A kA) B kB vB -> nfC (evar A kA :: G) d (reflinst kA B) kB vd ->
    nfC G a A kA va -> nfC G b A kA vb ->
    nfneC G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB
| nfneC_H G k A a b e ve T kn X x y va : nfneC G e ve T kn -> notP kn -> redTy G T (tid k X x y) kn ->
    tyeqk G T (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) kn ->
    typ G e (tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b))) (kT (lvl k)) ->
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) b A k ->
    nfC (elock Mflat :: G) a X k va ->
    nfneC G (tH k a e) (tH k va ve) T kn
| nfneC_papp G kI k F a vF va T kn I0 : nfneC G F vF T kn -> notP kn -> redTy G T (tparam kI k I0) kn ->
    typ G F (tparam kI k I0) (kpi kI (usort k)) -> nfC G a I0 kI va ->
    nfneC G (tpapp kI k F a) (tpapp kI k vF va) (tsort k) (usort k)
| nfneC_exfalso G k B a vB : typ G a tempty kP -> nfT G B k vB ->
    nfneC G (texfalso k B a) (texfalso k vB tstar) B k

(** Shapes of types. *)
with nfT : ctx -> tm -> kind -> tm -> Prop :=
| nfT_prop G A : isty G A kP -> nfT G A kP tstar
| nfT_sort G A k k0 : notP k -> redTy G A (tsort k0) k -> nfT G A k (tsort k0)
| nfT_pi G A k kA kB F B vF vB : notP k -> redTy G A (tpi kA kB F B) k -> nfT G F kA vF ->
    nfT (evar F kA :: G) B kB vB -> nfT G A k (tpi kA kB vF vB)
| nfT_sig G A k kA kB F B vF vB : notP k -> redTy G A (tsig kA kB F B) k -> nfT G F kA vF ->
    nfT (evar F kA :: G) B kB vB -> nfT G A k (tsig kA kB vF vB)
| nfT_sum G A k k0 A1 A2 v1 v2 : notP k -> redTy G A (tsum k0 A1 A2) k -> nfT G A1 k0 v1 -> nfT G A2 k0 v2 ->
    nfT G A k (tsum k0 v1 v2)
| nfT_id G A k kA A0 a b vA va vb : notP k -> redTy G A (tid kA A0 a b) k -> nfT G A0 kA vA ->
    nfC G a A0 kA va -> nfC G b A0 kA vb -> nfT G A k (tid kA vA va vb)
| nfT_unit G A k : notP k -> redTy G A tunitT k -> nfT G A k tunitT
| nfT_param G A k kI k0 I vI : notP k -> redTy G A (tparam kI k0 I) k -> nfT G I kI vI ->
    nfT G A k (tparam kI k0 vI)
| nfT_papp G A k kI k0 F a vF T kn I0 : notP k -> redTy G A (tpapp kI k0 F a) k -> kle k0 k -> neutral phs F ->
    nfneC G F vF T kn -> notP kn -> redTy G T (tparam kI k0 I0) kn ->
    typ G F (tparam kI k0 I0) (kpi kI (usort k0)) -> typ G a I0 kI ->
    nfT G A k (tpapp kI k0 vF tstar)
| nfT_ne G A k N v T kn k0 : notP k -> redTy G A N k -> neutral phs N -> notpapp N ->
    nfneC G N v T kn -> notP kn -> kle k0 k -> tyeqk G T (tsort k0) kn -> nfT G A k v

(** Data types: their elements are compared through weak-head normal
    forms. *)
with neDataC : tm -> Prop :=
| neDataC_ne X : neutral phs X -> neDataC X
| neDataC_sum k0 A1 A2 : neDataC (tsum k0 A1 A2)
| neDataC_id kA A0 a b : neDataC (tid kA A0 a b)
| neDataC_param kI k0 I : neDataC (tparam kI k0 I).

Scheme nfC_mut := Induction for nfC Sort Prop
  with nfcC_mut := Induction for nfcC Sort Prop
  with nfneC_mut := Induction for nfneC Sort Prop
  with nfT_mut := Induction for nfT Sort Prop.
Combined Scheme nfC_ind4 from nfC_mut, nfcC_mut, nfneC_mut, nfT_mut.
