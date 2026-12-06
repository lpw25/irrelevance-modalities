(** * Normal forms at [¶ₑ].

    [nfE Γ t A k v]: the term [t : A] (of sort [k]) has the η-long normal
    form [v] at phase e. Irrelevant positions (props and ghosts, which are
    all equal under [¶ₑ]) are erased to [⋆]; elements of [Π], [Σ],
    the relevant unit and [○ₑ] are η-expanded; elements of sums,
    identity types and neutral types are weak-head normalised, and
    universe elements (codes) are normalised structurally ([nfcE]).
    Neutral terms have neutral normal forms ([nfneE]), and infer their
    type and sort; the inferred type is a function of the syntax, so normal
    forms are unique (NNfEDet). Every clause records the typing it relies
    on, so that equal normal forms give equal terms: in particular the
    inferred type of a neutral is convertible ([tyeqc], at some relevant
    level) to the type it is used at, and heads of relevant eliminations
    have relevant inferred sorts. Annotations that the type of a neutral
    determines are erased; the others are kept. The validity-only formers
    ([○_c], [♭], [♯], [∀], [∃]) and their terms compute away at phase e
    (shape transparency), so they have no normal forms of their own. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe.

(** Type equality at some relevant level. Levels can always be raised, so
    this is an equivalence relation. *)
Definition tyeqc (G : ctx) (A B : tm) : Prop := exists i, tyeq G A B (kT i).

Inductive nfE : ctx -> tm -> tm -> kind -> tm -> Prop :=
| nfE_irr G t A k : typ G t A k -> ~ rel k -> nfE G t A k tstar
| nfE_code G t A k k' w v : rel k -> redTy G A (tsort k') k -> redTm G t w A k -> nfcE G w k' v ->
    nfE G t A k v
| nfE_pi G t A k kA kB F B vb : rel k -> typ G t A k -> redTy G A (tpi kA kB F B) k ->
    nfE (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB vb -> nfE G t A k (tlam kB tstar vb)
| nfE_sig G t A k kA kB F B v1 v2 : rel k -> typ G t A k -> redTy G A (tsig kA kB F B) k ->
    nfE G (tfst kA kB t) F kA v1 -> nfE G (tsnd kA kB t) (inst1 B (tfst kA kB t)) kB v2 ->
    nfE G t A k (tpair kA kB v1 v2)
| nfE_unit G t A k : rel k -> typ G t A k -> redTy G A tunitT k -> nfE G t A k tstarT
| nfE_inl G t A k k0 A1 A2 k1 a va : rel k -> redTy G A (tsum k0 A1 A2) k -> redTm G t (tinl k1 a) A k ->
    nfE G a A1 k0 va -> nfE G t A k (tinl k0 va)
| nfE_inr G t A k k0 A1 A2 k1 b vb : rel k -> redTy G A (tsum k0 A1 A2) k -> redTm G t (tinr k1 b) A k ->
    nfE G b A2 k0 vb -> nfE G t A k (tinr k0 vb)
| nfE_refl G t A k kA A0 a b k1 x : rel k -> redTy G A (tid kA A0 a b) k -> redTm G t (trefl k1 x) A k ->
    nfE G t A k (trefl kA tstar)
| nfE_open G t A k k0 A0 vu : rel k -> typ G t A k -> redTy G A (topen Pe k0 A0) k ->
    nfE G (tunbox Pe t) A0 k0 vu -> nfE G t A k (tbox Pe vu)
| nfE_ne G t A k X n v T kn : rel k -> redTy G A X k -> neData X -> redTm G t n A k -> neutral phe n ->
    nfneE G n v T kn -> rel kn -> tyeqc G T A -> nfE G t A k v

(** Normal forms of codes in weak-head normal form, in the universe
    [tsort k']. A neutral code may belong to a smaller universe, by
    cumulativity. *)
with nfcE : ctx -> tm -> kind -> tm -> Prop :=
| nfcE_sort G k0 k' : nfcE G (tsort k0) k' (tsort k0)
| nfcE_pi G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (tpi kA kB F B) k' (tpi kA kB vF vB)
| nfcE_sig G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (tsig kA kB F B) k' (tsig kA kB vF vB)
| nfcE_sum G k0 A1 A2 k' v1 v2 : nfE G A1 (tsort k0) (usort k0) v1 -> nfE G A2 (tsort k0) (usort k0) v2 ->
    nfcE G (tsum k0 A1 A2) k' (tsum k0 v1 v2)
| nfcE_id G kA A0 a b k' vA va vb : nfE G A0 (tsort kA) (usort kA) vA -> nfE G a A0 kA va -> nfE G b A0 kA vb ->
    nfcE G (tid kA A0 a b) k' (tid kA vA va vb)
| nfcE_open G k0 A0 k' vA : nfE G A0 (tsort k0) (usort k0) vA -> nfcE G (topen Pe k0 A0) k' (topen Pe k0 vA)
| nfcE_closed G P k0 A0 k' vA : nfE G A0 (tsort k0) (usort k0) vA -> nfcE G (tclosed P k0 A0) k' (tclosed P k0 vA)
| nfcE_unit G k' : nfcE G tunit k' tunit
| nfcE_empty G k' : nfcE G tempty k' tempty
| nfcE_unitT G k' : nfcE G tunitT k' tunitT
| nfcE_ne G n k' v T kn k0 : neutral phe n -> nfneE G n v T kn -> rel kn -> kle k0 k' -> tyeqc G T (tsort k0) ->
    nfcE G n k' v

(** Neutral normal forms, inferring the type and sort of the neutral. The
    type inferred for [H] is read off the inferred type [Id X x y] of its
    proof: under [¶ₑ], [♭(○_c A)] is [A] and [(box a)♭] is [a], so for
    [○_c] it is [Id X x y] itself; for [○ₑ], [X] reduces to [○ₑA₁] and it
    is [Id A₁ a (unbox y)]. At sort [ℙ] all types and all elements are equal
    under [¶ₑ], so [X] and [y] themselves are used. *)
with nfneE : ctx -> tm -> tm -> tm -> kind -> Prop :=
| nfneE_var G x T k : wf G -> lookup G x T k -> nfneE G (tvar x) (tvar x) T k
| nfneE_app G kB n a vn va T kn kA F B : nfneE G n vn T kn -> rel kn -> redTy G T (tpi kA kB F B) kn ->
    typ G n (tpi kA kB F B) (kpi kA kB) -> nfE G a F kA va ->
    nfneE G (tapp kB n a) (tapp kB vn va) (inst1 B a) kB
| nfneE_fst G kA kB n vn T kn F B : nfneE G n vn T kn -> rel kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneE G (tfst kA kB n) (tfst kA kB vn) F kA
| nfneE_snd G kA kB n vn T kn F B : nfneE G n vn T kn -> rel kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneE G (tsnd kA kB n) (tsnd kA kB vn) (inst1 B (tfst kA kB n)) kB
| nfneE_case G k kC A B C l r n vn T kn vC vl vr : nfneE G n vn T kn -> rel kn -> tyeqc G T (tsum k A B) ->
    typ G n (tsum k A B) k -> sumsort k -> elimok k kC ->
    nfE (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) vC ->
    nfE (evar A k :: G) l (subst (sinlI k) C) kC vl -> nfE (evar B k :: G) r (subst (sinrI k) C) kC vr ->
    nfneE G (tcase k kC A B C l r n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC
| nfneE_J G kA kB A B d a b e ve T kn vB vd va vb : nfneE G e ve T kn -> rel kn -> tyeqc G T (tid kA A a b) ->
    typ G e (tid kA A a b) (kT (lvl kA)) ->
    nfE (Jctx G A kA) B (tsort kB) (usort kB) vB -> nfE (evar A kA :: G) d (reflinst kA B) kB vd ->
    nfE G a A kA va -> nfE G b A kA vb ->
    nfneE G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB
| nfneE_Hc G k A a b e ve T kn X x y va : nfneE G e ve T kn -> rel kn -> notP k ->
    redTy G T (tid k X x y) kn ->
    tyeqc G T (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) ->
    typ G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k ->
    nfE (elock Mflat :: G) a X k va ->
    nfneE G (tH Pc k a e) (tH Pc k va ve) (tid k X x y) (kT (lvl k))
| nfneE_He G k A a b e ve T kn X x y A1 va : nfneE G e ve T kn -> rel kn -> notP k ->
    redTy G T (tid k X x y) kn -> redTy G X (topen Pe k A1) k ->
    tyeqc G T (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) ->
    typ G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k ->
    nfE (elock Mflat :: G) a A1 k va ->
    nfneE G (tH Pe k a e) (tH Pe k va ve) (tid k A1 a (tunbox Pe y)) (kT (lvl k))
| nfneE_HP G P A a b e ve T kn X x y : nfneE G e ve T kn -> rel kn ->
    redTy G T (tid kP X x y) kn -> tyeqc G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
    nfneE G (tH P kP a e) (tH P kP tstar ve) (tid kP X (tfint a) y) (kT 0)
| nfneE_unbox G n vn T kn k0 A0 : nfneE G n vn T kn -> rel kn -> redTy G T (topen Pe k0 A0) kn ->
    typ G n (topen Pe k0 A0) k0 ->
    nfneE G (tunbox Pe n) (tunbox Pe vn) A0 k0
| nfneE_exfalso G k B a vB : typ G a tempty kP -> nfE G B (tsort k) (usort k) vB ->
    nfneE G (texfalso k B a) (texfalso k vB tstar) B k

(** Data types: their elements are compared through weak-head normal
    forms. *)
with neData : tm -> Prop :=
| neData_ne X : neutral phe X -> neData X
| neData_sum k0 A1 A2 : neData (tsum k0 A1 A2)
| neData_id kA A0 a b : neData (tid kA A0 a b).

Scheme nfE_mut := Induction for nfE Sort Prop
  with nfcE_mut := Induction for nfcE Sort Prop
  with nfneE_mut := Induction for nfneE Sort Prop.
Combined Scheme nfE_ind3 from nfE_mut, nfcE_mut, nfneE_mut.
