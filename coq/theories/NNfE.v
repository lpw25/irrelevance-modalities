(** * Normal forms at [¶ₑ].

    [nfE Γ t A k v]: the term [t : A] (of sort [k]) has the η-long normal
    form [v] at phase e. Irrelevant positions (props and ghosts, which are
    all equal under [¶ₑ]) are erased to [⋆]; elements of [Π], [∀], [Σ],
    the relevant unit and [○_P] are η-expanded; elements of sums,
    identity types and neutral types are weak-head normalised, and
    universe elements (codes) are normalised structurally ([nfcE]).
    Neutral terms have neutral normal forms ([nfneE]), and infer their
    type and sort; the inferred type is a function of the syntax, so normal
    forms are unique (NNfEDet). Every clause records the typing it relies
    on, so that equal normal forms give equal terms: in particular the
    inferred type of a neutral is convertible ([tyeqc], at some relevant
    level) to the type it is used at, and heads of relevant eliminations
    have relevant inferred sorts. Annotations that the type of a neutral
    determines are erased; the others are kept. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe.

(** Type equality at some relevant level. Levels can always be raised, so
    this is an equivalence relation. *)
Definition tyeqc (G : ctx) (A B : tm) : Prop := exists i, tyeq G A B (kT i).

(** The right endpoint of the type inferred for [H]: the proof's right
    endpoint [y : ♭(○_P A₁)], unboxed under [♭]. *)
Definition Hend (P : pred) (k : kind) (X1 A1 y : tm) : tm :=
  tflet k k X1 (wk (tflat k A1)) y (tfint (tunbox P (tvar 0))).

Inductive nfE : ctx -> tm -> tm -> kind -> tm -> Prop :=
| nfE_irr G t A k : typ G t A k -> ~ rel k -> nfE G t A k tstar
| nfE_code G t A k k' w v : rel k -> redTy G A (tsort k') k -> redTm G t w A k -> nfcE G w k' v ->
    nfE G t A k v
| nfE_pi G t A k kA kB F B vb : rel k -> typ G t A k -> redTy G A (tpi kA kB F B) k ->
    nfE (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB vb -> nfE G t A k (tlam kB tstar vb)
| nfE_fall G t A k kA kB F B vb : rel k -> typ G t A k -> redTy G A (tfall kA kB F B) k ->
    nfE (evar F kA :: G) (tinst kB (wk t) (tvar 0)) B kB vb -> nfE G t A k (tLam kA kB tstar vb)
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
| nfE_open G t A k P k0 A0 vu : rel k -> typ G t A k -> redTy G A (topen P k0 A0) k ->
    nfE G (tunbox P t) A0 k0 vu -> nfE G t A k (tbox P vu)
| nfE_fint G t A k k0 A0 a va : rel k -> redTy G A (tflat k0 A0) k -> redTm G t (tfint a) A k ->
    nfE (elock Mflat :: G) a A0 k0 va -> nfE G t A k (tfint va)
| nfE_pack G t A k kA k0 F B a u vu : rel k -> redTy G A (texists kA k0 F B) k ->
    redTm G t (tpack kA k0 a u) A k -> typ G a F kA ->
    nfE G u (inst1 B a) k0 vu -> nfE G t A k (tpack kA k0 tstar vu)
| nfE_sharp G t A k k0 A0 vs : rel k -> typ G t A k -> redTy G A (tsharp k0 A0) k ->
    nfE G (tsel t) A0 k0 vs -> nfE G t A k (tsint vs)
| nfE_ne G t A k X n v T kn : rel k -> redTy G A X k -> neData X -> redTm G t n A k -> neutral phe n ->
    nfneE G n v T kn -> rel kn -> tyeqc G T A -> nfE G t A k v

(** Normal forms of codes in weak-head normal form, in the universe
    [tsort k']. A neutral code may belong to a smaller universe, by
    cumulativity. *)
with nfcE : ctx -> tm -> kind -> tm -> Prop :=
| nfcE_sort G k0 k' : nfcE G (tsort k0) k' (tsort k0)
| nfcE_pi G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (tpi kA kB F B) k' (tpi kA kB vF vB)
| nfcE_fall G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (tfall kA kB F B) k' (tfall kA kB vF vB)
| nfcE_sig G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (tsig kA kB F B) k' (tsig kA kB vF vB)
| nfcE_sum G k0 A1 A2 k' v1 v2 : nfE G A1 (tsort k0) (usort k0) v1 -> nfE G A2 (tsort k0) (usort k0) v2 ->
    nfcE G (tsum k0 A1 A2) k' (tsum k0 v1 v2)
| nfcE_id G kA A0 a b k' vA va vb : nfE G A0 (tsort kA) (usort kA) vA -> nfE G a A0 kA va -> nfE G b A0 kA vb ->
    nfcE G (tid kA A0 a b) k' (tid kA vA va vb)
| nfcE_open G P k0 A0 k' vA : nfE G A0 (tsort k0) (usort k0) vA -> nfcE G (topen P k0 A0) k' (topen P k0 vA)
| nfcE_closed G P k0 A0 k' vA : nfE G A0 (tsort k0) (usort k0) vA -> nfcE G (tclosed P k0 A0) k' (tclosed P k0 vA)
| nfcE_flat G k0 A0 k' vA : nfE (elock Mflat :: G) A0 (tsort k0) (usort k0) vA ->
    nfcE G (tflat k0 A0) k' (tflat k0 vA)
| nfcE_sharp G k0 A0 k' vA : nfE G A0 (tsort k0) (usort k0) vA -> nfcE G (tsharp k0 A0) k' (tsharp k0 vA)
| nfcE_exists G kA kB F B k' vF vB : nfE G F (tsort kA) (usort kA) vF ->
    nfE (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcE G (texists kA kB F B) k' (texists kA kB vF vB)
| nfcE_unit G k' : nfcE G tunit k' tunit
| nfcE_empty G k' : nfcE G tempty k' tempty
| nfcE_unitT G k' : nfcE G tunitT k' tunitT
| nfcE_ne G n k' v T kn k0 : neutral phe n -> nfneE G n v T kn -> rel kn -> kle k0 k' -> tyeqc G T (tsort k0) ->
    nfcE G n k' v

(** Neutral normal forms, inferring the type and sort of the neutral. The
    type inferred for [H] is read off the inferred type of its proof: if
    that reduces to [Id X x y] with [X ⟶ ♭X₁] and [X₁ ⟶ ○_P A₁], it is
    [Id (♭A₁) a♭ (let u♭ ≔ y in (unbox u)♭)]. At sort [ℙ] all types and all
    elements are equal under [¶ₑ], so [X] and [y] themselves are used.
    [let u♭ ≔ M in N] is neutral at [¶ₑ] only for a relevant scrutinee (the
    others reduce). *)
with nfneE : ctx -> tm -> tm -> tm -> kind -> Prop :=
| nfneE_var G x T k : wf G -> lookup G x T k -> nfneE G (tvar x) (tvar x) T k
| nfneE_app G kB n a vn va T kn kA F B : nfneE G n vn T kn -> rel kn -> redTy G T (tpi kA kB F B) kn ->
    typ G n (tpi kA kB F B) (kpi kA kB) -> nfE G a F kA va ->
    nfneE G (tapp kB n a) (tapp kB vn va) (inst1 B a) kB
| nfneE_inst G kB n a vn T kn kA F B : nfneE G n vn T kn -> rel kn -> redTy G T (tfall kA kB F B) kn ->
    typ G n (tfall kA kB F B) (kpi kA kB) -> typ G a F kA ->
    nfneE G (tinst kB n a) (tinst kB vn tstar) (inst1 B a) kB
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
| nfneE_H G P k A a b e ve T kn X x y X1 A1 va : nfneE G e ve T kn -> rel kn -> notP k ->
    redTy G T (tid k X x y) kn -> redTy G X (tflat k X1) k -> redTy (elock Mflat :: G) X1 (topen P k A1) k ->
    tyeqc G T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ G e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k ->
    nfE (elock Mflat :: G) a A1 k va ->
    nfneE G (tH P k a e) (tH P k va ve) (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (kT (lvl k))
| nfneE_HP G P A a b e ve T kn X x y : nfneE G e ve T kn -> rel kn ->
    redTy G T (tid kP X x y) kn -> tyeqc G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) ->
    typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
    nfneE G (tH P kP a e) (tH P kP tstar ve) (tid kP X (tfint a) y) (kT 0)
| nfneE_unbox G P n vn T kn k0 A0 : nfneE G n vn T kn -> rel kn -> redTy G T (topen P k0 A0) kn ->
    typ G n (topen P k0 A0) k0 ->
    nfneE G (tunbox P n) (tunbox P vn) A0 k0
| nfneE_sel G n vn T kn k0 A0 : nfneE G n vn T kn -> rel kn -> redTy G T (tsharp k0 A0) kn ->
    typ G n (tsharp k0 A0) k0 ->
    nfneE G (tsel n) (tsel vn) A0 k0
| nfneE_flet G kC k A C M N vM T kn vC vN : nfneE G M vM T kn -> rel kn -> rel k -> tyeqc G T (tflat k A) ->
    typ G M (tflat k A) k -> isty (elock Mflat :: G) A k ->
    nfE (evar (tflat k A) k :: G) C (tsort kC) (usort kC) vC -> nfE (ecrisp A k :: G) N (flatinst C) kC vN ->
    nfneE G (tflet kC k A C M N) (tflet kC k tstar vC vM vN) (inst1 C M) kC
| nfneE_unpack G kA k kC A B C c e ve T kn vC vc : nfneE G e ve T kn -> rel kn -> exirr phe k = false ->
    tyeqc G T (texists kA k A B) -> typ G e (texists kA k A B) (kpi kA k) ->
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    nfE (evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) vC ->
    nfE (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC vc ->
    nfneE G (tunpack kA k kC A B C c e) (tunpack kA k kC tstar tstar vC vc ve) (inst1 C e) kC
| nfneE_exfalso G k B a vB : typ G a tempty kP -> nfE G B (tsort k) (usort k) vB ->
    nfneE G (texfalso k B a) (texfalso k vB tstar) B k

(** Data types: their elements are compared through weak-head normal
    forms. *)
with neData : tm -> Prop :=
| neData_ne X : neutral phe X -> neData X
| neData_sum k0 A1 A2 : neData (tsum k0 A1 A2)
| neData_id kA A0 a b : neData (tid kA A0 a b)
| neData_flat k0 A0 : neData (tflat k0 A0)
| neData_exists kA k0 F B : neData (texists kA k0 F B).

Scheme nfE_mut := Induction for nfE Sort Prop
  with nfcE_mut := Induction for nfcE Sort Prop
  with nfneE_mut := Induction for nfneE Sort Prop.
Combined Scheme nfE_ind3 from nfE_mut, nfcE_mut, nfneE_mut.
