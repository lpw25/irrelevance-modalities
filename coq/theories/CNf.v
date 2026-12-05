(** * Normal forms at phase c.

    [nfC Γ t A k v]: the term [t : A] (of sort [k]) has the η-long normal
    form [v] at phase c. The context is meant to prove [¶c]; it may or may
    not prove [¶e]. Compared with [nfE] (phase e):
    - only propositions are irrelevant (erased to [⋆]); ghosts are data;
    - the argument of [refl] is kept: [refl a] and [refl b] are equal only
      if [a] and [b] are;
    - the argument of a [∀]-application is erased (∀-Irr);
    - [○_c] is η-expanded through [unbox_c], [○_e] through [unbox_e]
      normalised at phase e under [¶e];
    - [{A | e ↪ b}] is η-expanded through [outS_e]. The boundary of
      [outS_e] is an annotation that conversion of the type changes, so
      the premise is asked at every boundary convertible to [b] (at the
      same context): this makes normal forms invariant under conversion
      of the type and of the context. [●_e] is data;
      [●_c] and [{A | c ↪ b}] are propositions;
    - types occurring in terms (motives) are compared as codes at phase e
      under [¶e] ([nfE]), since type equality is code equality under [¶e];
      codes as terms of a universe are compared at phase c ([nfcC]), their
      parts under [¶P] at phase P.
    Types are analysed by phase-e weak-head reduction ([redTy]), terms by
    phase-c reduction ([redTmC]). Neutrals infer their type and sort; the
    sort may be a ghost one, and inferred and used types are compared at
    some level of the inferred sort's class ([tyeqk]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NNfE.

(** Typed reduction at phase c. *)
Definition redTmC (G : ctx) (t u A : tm) (k : kind) : Prop :=
  reds phc t u /\ typ G t A k /\ typ G u A k /\ tmeq G t u A k.

(** The sort of class [k] at level [j]. *)
Definition kcls (k : kind) (j : nat) : kind := match k with kT _ => kT j | kG _ => kG j | kP => kP end.

Definition samecls (k k' : kind) : Prop :=
  match k, k' with kT _, kT _ | kG _, kG _ | kP, kP => True | _, _ => False end.

(** Type equality at some level of the class of [k]. *)
Definition tyeqk (G : ctx) (A B : tm) (k : kind) : Prop := exists j, tyeq G A B (kcls k j).

Inductive nfC : ctx -> tm -> tm -> kind -> tm -> Prop :=
| nfC_irr G t A : typ G t A kP -> nfC G t A kP tstar
| nfC_code G t A k k' w v : notP k -> redTy G A (tsort k') k -> redTmC G t w A k -> nfcC G w k' v ->
    nfC G t A k v
| nfC_pi G t A k kA kB F B vb : notP k -> typ G t A k -> redTy G A (tpi kA kB F B) k ->
    nfC (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB vb -> nfC G t A k (tlam kB tstar vb)
| nfC_fall G t A k i kB F B vb : notP k -> typ G t A k -> redTy G A (tfall i kB F B) k ->
    nfC (evar F (kG i) :: G) (tinst kB (wk t) (tvar 0)) B kB vb -> nfC G t A k (tLam kB tstar vb)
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
| nfC_cbox G t A k k0 A0 a va : notP k -> redTy G A (tclosed Pe k0 A0) k -> redTmC G t (tcbox Pe a) A k ->
    nfC G a A0 k0 va -> nfC G t A k (tcbox Pe va)
| nfC_openc G t A k k0 A0 vu : notP k -> haspred G Pc -> typ G t A k -> redTy G A (topen Pc k0 A0) k ->
    nfC G (tunbox Pc t) A0 k0 vu -> nfC G t A k (tbox Pc vu)
| nfC_opene G t A k k0 A0 vu : notP k -> typ G t A k -> redTy G A (topen Pe k0 A0) k ->
    nfE (erestr Pe :: G) (tunbox Pe t) A0 k0 vu -> nfC G t A k (tbox Pe vu)
| nfC_ext G t A k k0 A0 b vo : notP k -> haspred G Pc -> typ G t A k -> redTy G A (text Pe k0 A0 b) k ->
    isty G A0 k0 -> typ (erestr Pe :: G) b A0 k0 ->
    (forall b', tmeq (erestr Pe :: G) b b' A0 k0 -> nfC G (toutS Pe b' t) A0 k0 vo) ->
    nfC G t A k (tinS Pe vo)
| nfC_fint G t A k k0 A0 a va : notP k -> redTy G A (tflat k0 A0) k -> redTmC G t (tfint a) A k ->
    nfC (elock Mflat :: G) a A0 k0 va -> nfC G t A k (tfint va)
| nfC_sharp G t A k k0 A0 vs : notP k -> typ G t A k -> redTy G A (tsharp k0 A0) k ->
    nfC G (tsel t) A0 k0 vs -> nfC G t A k (tsint vs)
| nfC_ne G t A k X n v T kn : notP k -> redTy G A X k -> neDataC X -> redTmC G t n A k -> neutral phc n ->
    nfneC G n v T kn -> samecls kn k -> tyeqk G T A kn -> nfC G t A k v

(** Codes in weak-head normal form, in the universe [tsort k']. Formers record
    that their sort fits the universe: layer e does not analyse types of
    sort [ℙ], so this cannot be recovered from typing for [k' = ℙ]. *)
with nfcC : ctx -> tm -> kind -> tm -> Prop :=
| nfcC_sort G k0 k' : nfcC G (tsort k0) k' (tsort k0)
| nfcC_pi G kA kB F B k' vF vB : kle (kpi kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcC G (tpi kA kB F B) k' (tpi kA kB vF vB)
| nfcC_fall G i kB F B k' vF vB : kle (kpi (kG i) kB) k' -> nfC G F (tsort (kG i)) (usort (kG i)) vF ->
    nfC (evar F (kG i) :: G) B (tsort kB) (usort kB) vB -> nfcC G (tfall i kB F B) k' (tfall i kB vF vB)
| nfcC_sig G kA kB F B k' vF vB : kle (ksig kA kB) k' -> nfC G F (tsort kA) (usort kA) vF ->
    nfC (evar F kA :: G) B (tsort kB) (usort kB) vB -> nfcC G (tsig kA kB F B) k' (tsig kA kB vF vB)
| nfcC_sum G k0 A1 A2 k' v1 v2 : sumsort k0 -> kle k0 k' -> nfC G A1 (tsort k0) (usort k0) v1 -> nfC G A2 (tsort k0) (usort k0) v2 ->
    nfcC G (tsum k0 A1 A2) k' (tsum k0 v1 v2)
| nfcC_id G kA A0 a b k' vA va vb : kle (kT (lvl kA)) k' -> nfC G A0 (tsort kA) (usort kA) vA -> nfC G a A0 kA va -> nfC G b A0 kA vb ->
    nfcC G (tid kA A0 a b) k' (tid kA vA va vb)
| nfcC_openc G k0 A0 k' vA : kle k0 k' -> nfC (erestr Pc :: G) A0 (tsort k0) (usort k0) vA ->
    nfcC G (topen Pc k0 A0) k' (topen Pc k0 vA)
| nfcC_opene G k0 A0 k' vA : kle k0 k' -> nfE (erestr Pe :: G) A0 (tsort k0) (usort k0) vA ->
    nfcC G (topen Pe k0 A0) k' (topen Pe k0 vA)
| nfcC_closed G P k0 A0 k' vA : kle (kpred P (lvl k0)) k' -> nfC G A0 (tsort k0) (usort k0) vA -> nfcC G (tclosed P k0 A0) k' (tclosed P k0 vA)
| nfcC_extc G k0 A0 b k' vA vb : kle (kpred Pc (lvl k0)) k' -> nfC G A0 (tsort k0) (usort k0) vA -> nfC (erestr Pc :: G) b A0 k0 vb ->
    nfcC G (text Pc k0 A0 b) k' (text Pc k0 vA vb)
| nfcC_exte G k0 A0 b k' vA vb : kle (kpred Pe (lvl k0)) k' -> nfC G A0 (tsort k0) (usort k0) vA -> nfE (erestr Pe :: G) b A0 k0 vb ->
    nfcC G (text Pe k0 A0 b) k' (text Pe k0 vA vb)
| nfcC_flat G k0 A0 k' vA : kle k0 k' -> nfC (elock Mflat :: G) A0 (tsort k0) (usort k0) vA ->
    nfcC G (tflat k0 A0) k' (tflat k0 vA)
| nfcC_sharp G k0 A0 k' vA : kle k0 k' -> nfC G A0 (tsort k0) (usort k0) vA ->
    nfcC G (tsharp k0 A0) k' (tsharp k0 vA)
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
| nfneC_inst G kB n a vn T kn i F B : nfneC G n vn T kn -> notP kn -> redTy G T (tfall i kB F B) kn ->
    typ G n (tfall i kB F B) (kpi (kG i) kB) -> typ G a F (kG i) ->
    nfneC G (tinst kB n a) (tinst kB vn tstar) (inst1 B a) kB
| nfneC_fst G kA kB n vn T kn F B : nfneC G n vn T kn -> notP kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneC G (tfst kA kB n) (tfst kA kB vn) F kA
| nfneC_snd G kA kB n vn T kn F B : nfneC G n vn T kn -> notP kn -> redTy G T (tsig kA kB F B) kn ->
    typ G n (tsig kA kB F B) (ksig kA kB) ->
    nfneC G (tsnd kA kB n) (tsnd kA kB vn) (inst1 B (tfst kA kB n)) kB
| nfneC_case G k kC A B C l r n vn T kn vC vl vr : nfneC G n vn T kn -> notP kn -> tyeqk G T (tsum k A B) kn ->
    typ G n (tsum k A B) k -> sumsort k -> elimok k kC ->
    nfE (erestr Pe :: evar (tsum k A B) k :: G) C (tsort kC) (usort kC) vC ->
    nfC (evar A k :: G) l (subst (sinlI k) C) kC vl -> nfC (evar B k :: G) r (subst (sinrI k) C) kC vr ->
    nfneC G (tcase k kC A B C l r n) (tcase k kC tstar tstar vC vl vr vn) (inst1 C n) kC
| nfneC_J G kA kB A B d a b e ve T kn vB vd va vb : nfneC G e ve T kn -> notP kn -> tyeqk G T (tid kA A a b) kn ->
    typ G e (tid kA A a b) (kT (lvl kA)) ->
    nfE (erestr Pe :: Jctx G A kA) B (tsort kB) (usort kB) vB -> nfC (evar A kA :: G) d (reflinst kA B) kB vd ->
    nfC G a A kA va -> nfC G b A kA vb ->
    nfneC G (tJ kA kB A B d a b e) (tJ kA kB tstar vB vd va vb ve) (inst3 B a b e) kB
| nfneC_H G P k A a b e ve T kn X x y X1 A1 va : nfneC G e ve T kn -> rel kn -> notP k -> haspred G Pc ->
    redTy G T (tid k X x y) kn -> redTy G X (tflat k X1) k -> redTy (elock Mflat :: G) X1 (topen P k A1) k ->
    tyeqk G T (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) kn ->
    typ G e (tid k (tflat k (topen P k A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT (lvl k)) ->
    typ (elock Mflat :: G) b A k ->
    nfC (elock Mflat :: G) a A1 k va ->
    nfneC G (tH P k a e) (tH P k va ve) (tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y)) (kT (lvl k))
| nfneC_HP G P A a b e ve T kn X x y : nfneC G e ve T kn -> rel kn -> haspred G Pc ->
    redTy G T (tid kP X x y) kn -> tyeqk G T (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) kn ->
    typ G e (tid kP (tflat kP (topen P kP A)) (tfint (tbox P a)) (tfint (tbox P b))) (kT 0) ->
    typ (elock Mflat :: G) b A kP -> typ (elock Mflat :: G) a A kP ->
    nfneC G (tH P kP a e) (tH P kP tstar ve) (tid kP X (tfint a) y) (kT 0)
| nfneC_unbox G n vn T kn k0 A0 : nfneC G n vn T kn -> notP kn -> haspred G Pc ->
    redTy G T (topen Pc k0 A0) kn -> typ G n (topen Pc k0 A0) k0 ->
    nfneC G (tunbox Pc n) (tunbox Pc vn) A0 k0
| nfneC_sel G n vn T kn k0 A0 : nfneC G n vn T kn -> notP kn -> redTy G T (tsharp k0 A0) kn ->
    typ G n (tsharp k0 A0) k0 ->
    nfneC G (tsel n) (tsel vn) A0 k0
| nfneC_flet G kC k A C M N vM T kn vC vN : nfneC G M vM T kn -> notP kn -> notP k -> tyeqk G T (tflat k A) kn ->
    typ G M (tflat k A) k -> isty (elock Mflat :: G) A k ->
    nfE (erestr Pe :: evar (tflat k A) k :: G) C (tsort kC) (usort kC) vC ->
    nfC (ecrisp A k :: G) N (flatinst C) kC vN ->
    nfneC G (tflet kC k A C M N) (tflet kC k tstar vC vM vN) (inst1 C M) kC
| nfneC_exfalso G k B a vB : typ G a tempty kP -> nfE (erestr Pe :: G) B (tsort k) (usort k) vB ->
    nfneC G (texfalso k B a) (texfalso k vB tstar) B k
| nfneC_letbox G B n b vn T kn k0 A0 i vB vb : nfneC G n vn T kn -> notP kn ->
    redTy G T (tclosed Pe k0 A0) kn -> typ G n (tclosed Pe k0 A0) (kG (lvl k0)) -> isty G A0 k0 ->
    nfE (erestr Pe :: evar (tclosed Pe k0 A0) (kG (lvl k0)) :: G) B (tsort (kG i)) (usort (kG i)) vB ->
    nfC (evar A0 k0 :: G) b (boxinst Pe B) (kG i) vb ->
    nfneC G (tletbox Pe B n b) (tletbox Pe vB vn vb) (inst1 B n) (kG i)
| nfneC_outS G b n vn T kn k0 A0 b0 : nfneC G n vn T kn -> notP kn -> redTy G T (text Pe k0 A0 b0) kn ->
    typ G n (text Pe k0 A0 b) (kG (lvl k0)) -> typ (erestr Pe :: G) b A0 k0 -> tmeq (erestr Pe :: G) b0 b A0 k0 ->
    nfneC G (toutS Pe b n) (toutS Pe tstar vn) A0 k0

(** Data types: their elements are compared through weak-head normal
    forms. *)
with neDataC : tm -> Prop :=
| neDataC_ne X : neutral phe X -> neDataC X
| neDataC_sum k0 A1 A2 : neDataC (tsum k0 A1 A2)
| neDataC_id kA A0 a b : neDataC (tid kA A0 a b)
| neDataC_closed k0 A0 : neDataC (tclosed Pe k0 A0)
| neDataC_flat k0 A0 : neDataC (tflat k0 A0).

Scheme nfC_mut := Induction for nfC Sort Prop
  with nfcC_mut := Induction for nfcC Sort Prop
  with nfneC_mut := Induction for nfneC Sort Prop.
Combined Scheme nfC_ind3 from nfC_mut, nfcC_mut, nfneC_mut.
