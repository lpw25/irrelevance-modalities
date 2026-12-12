(** * η-long phase-0 normal forms of the MLTT fragment (deep conservativity,
      route 1, strand B).

    Step B of the readback reads MLTT terms typed in SepTT (with SepTT's
    conversion, which at phase 0 is equality under [¶]) into [N]. The
    coherence argument (the binary relation, strand B3) runs on pairs of
    normal forms with one [¶]-skeleton, so the normal forms are chosen to
    make that structural:
    - **η-long**: every element of a [Π], [Σ], [𝟏] (relevant) or [⊤]
      (propositional unit) type is an introduction;
    - **normal types**: [nfL Γ v A k] presupposes that [A] is itself a
      normal code. Neutrals infer *normal* types: where the syntactic type
      of an elimination is an instance [B[a]], the clause supplies a normal
      form of it ([nfTy]);
    - **switches only at base types**: a neutral is a normal form only at a
      type that is not [Π], [Σ], [𝟏] or [⊤]. Its inferred type and the
      expected one are both normal, and equal at phase 0 (that is, under
      [¶]); they need not be syntactically equal, since motives may differ
      in propositions in type positions.

    In the MLTT fragment no former computes only under [¶] (no [coe],
    [unpack], relevant [letbox]), so the obstruction of [RDN0Obstr.v] does
    not arise: types are analysed by their syntactic head.

    The theorems the readback needs are stated at the end:
    [NormalisationL] (strand B1) and the [¶]-inversion lemmas (strand B2). *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf RDExist.

(** Base types: where neutrals may stand. *)
Definition baseL (A : tm) : Prop :=
  match A with tpi _ _ _ _ | tsig _ _ _ _ | tunitT | tunit => False | _ => True end.

Inductive nfL : ctx -> tm -> tm -> kind -> Prop :=
(* codes, at a universe [tsort k'] *)
| nfL_sort G k0 k' : kle (usort k0) k' -> typ G (tsort k0) (tsort k') (usort k') ->
    nfL G (tsort k0) (tsort k') (usort k')
| nfL_cpi G k' kA kB F B : kle (kpi kA kB) k' ->
    nfL G F (tsort kA) (usort kA) -> nfL (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) (tsort k') (usort k') -> nfL G (tpi kA kB F B) (tsort k') (usort k')
| nfL_csig G k' kA kB F B : kle (ksig kA kB) k' ->
    nfL G F (tsort kA) (usort kA) -> nfL (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) (tsort k') (usort k') -> nfL G (tsig kA kB F B) (tsort k') (usort k')
| nfL_csum G k' k0 A1 A2 : sumsort k0 -> kle k0 k' ->
    nfL G A1 (tsort k0) (usort k0) -> nfL G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) (tsort k') (usort k') -> nfL G (tsum k0 A1 A2) (tsort k') (usort k')
| nfL_cid G k' kA A0 a b : kle (kT (lvl kA)) k' ->
    nfL G A0 (tsort kA) (usort kA) -> nfL G a A0 kA -> nfL G b A0 kA ->
    typ G (tid kA A0 a b) (tsort k') (usort k') -> nfL G (tid kA A0 a b) (tsort k') (usort k')
| nfL_cunit G k' : kle kP k' -> typ G tunit (tsort k') (usort k') -> nfL G tunit (tsort k') (usort k')
| nfL_cempty G k' : kle kP k' -> typ G tempty (tsort k') (usort k') -> nfL G tempty (tsort k') (usort k')
| nfL_cunitT G k' : kle (kT 0) k' -> typ G tunitT (tsort k') (usort k') -> nfL G tunitT (tsort k') (usort k')
| nfL_cclosed G k' k0 A0 : kle kP k' -> nfL G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) (tsort k') (usort k') -> nfL G (tclosed k0 A0) (tsort k') (usort k')
(* η-long introductions *)
| nfL_lam G k kA kB F B X b : nfL (evar F kA :: G) b B kB ->
    typ G (tlam kB X b) (tpi kA kB F B) k -> nfL G (tlam kB X b) (tpi kA kB F B) k
| nfL_pair G k kA kB F B a b TB : nfL G a F kA -> nfL G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    nfL G b TB kB -> typ G (tpair kA kB a b) (tsig kA kB F B) k -> nfL G (tpair kA kB a b) (tsig kA kB F B) k
| nfL_starT G k : typ G tstarT tunitT k -> nfL G tstarT tunitT k
| nfL_star G k : typ G tstar tunit k -> nfL G tstar tunit k
(* positive introductions *)
| nfL_inl G k k0 A1 A2 a : nfL G a A1 k0 -> typ G (tinl k0 a) (tsum k0 A1 A2) k -> nfL G (tinl k0 a) (tsum k0 A1 A2) k
| nfL_inr G k k0 A1 A2 b : nfL G b A2 k0 -> typ G (tinr k0 b) (tsum k0 A1 A2) k -> nfL G (tinr k0 b) (tsum k0 A1 A2) k
| nfL_refl G k kA A0 a b x : nfL G x A0 kA ->
    typ G (trefl kA x) (tid kA A0 a b) k -> nfL G (trefl kA x) (tid kA A0 a b) k
| nfL_cbox G k k0 A0 a : nfL G a A0 k0 -> typ G (tcbox a) (tclosed k0 A0) k -> nfL G (tcbox a) (tclosed k0 A0) k
(* the switch: a neutral at a base type, with its (normal) inferred type equal to the (normal) expected one *)
| nfL_ne G n T kn A k : neL G n T kn -> baseL A -> samecls kn k -> tyeqk G T A kn -> typ G n A k ->
    nfL G n A k

with neL : ctx -> tm -> tm -> kind -> Prop :=
| neL_var G x T k : wf G -> lookup G x T k -> neL G (tvar x) T k
| neL_app G kn kA kB n a F B TB : neL G n (tpi kA kB F B) kn -> nfL G a F kA ->
    nfL G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    typ G (tapp kB n a) TB kB -> neL G (tapp kB n a) TB kB
| neL_fst G kn kA kB n F B : neL G n (tsig kA kB F B) kn ->
    typ G (tfst kA kB n) F kA -> neL G (tfst kA kB n) F kA
| neL_snd G kn kA kB n F B TB : neL G n (tsig kA kB F B) kn ->
    nfL G TB (tsort kB) (usort kB) -> tyeq G (inst1 B (tfst kA kB n)) TB kB ->
    typ G (tsnd kA kB n) TB kB -> neL G (tsnd kA kB n) TB kB
| neL_case G kn k kC A B C l r n TL TR TC : neL G n (tsum k A B) kn ->
    nfL (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nfL (evar A k :: G) TL (tsort kC) (usort kC) -> tyeq (evar A k :: G) (subst (sinlI k) C) TL kC ->
    nfL (evar A k :: G) l TL kC ->
    nfL (evar B k :: G) TR (tsort kC) (usort kC) -> tyeq (evar B k :: G) (subst (sinrI k) C) TR kC ->
    nfL (evar B k :: G) r TR kC ->
    nfL G TC (tsort kC) (usort kC) -> tyeq G (inst1 C n) TC kC ->
    typ G (tcase k kC A B C l r n) TC kC -> neL G (tcase k kC A B C l r n) TC kC
| neL_J G kn kA kB A B d a b e TD TR : neL G e (tid kA A a b) kn ->
    nfL (Jctx G A kA) B (tsort kB) (usort kB) ->
    nfL (evar A kA :: G) TD (tsort kB) (usort kB) -> tyeq (evar A kA :: G) (reflinst kA B) TD kB ->
    nfL (evar A kA :: G) d TD kB ->
    nfL G TR (tsort kB) (usort kB) -> tyeq G (inst3 B a b e) TR kB ->
    typ G (tJ kA kB A B d a b e) TR kB -> neL G (tJ kA kB A B d a b e) TR kB
| neL_exfalso G k B a : nfL G a tempty kP -> nfL G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> neL G (texfalso k B a) B k
| neL_letbox G kn kA A B a b TB TR : neL G a (tclosed kA A) kn ->
    nfL (evar (tclosed kA A) kP :: G) B (tsort kP) (usort kP) ->
    nfL (evar A kA :: G) TB (tsort kP) (usort kP) -> tyeq (evar A kA :: G) (boxinst B) TB kP ->
    nfL (evar A kA :: G) b TB kP ->
    nfL G TR (tsort kP) (usort kP) -> tyeq G (inst1 B a) TR kP ->
    typ G (tletbox kA kP A B a b) TR kP -> neL G (tletbox kA kP A B a b) TR kP.

Scheme nfL_mut := Induction for nfL Sort Prop
  with neL_mut := Induction for neL Sort Prop.
Combined Scheme nfL_ind2 from nfL_mut, neL_mut.

Lemma nfL_typ G v A k : nfL G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma neL_typ G n T k : neL G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

(** Contexts of the MLTT fragment with normal types. *)
Inductive nctxL : ctx -> Prop :=
| nctxL_nil : nctxL []
| nctxL_var G A k : nctxL G -> mlttS A -> nfL G A (tsort k) (usort k) -> nctxL (evar A k :: G).

(** ** Strand B1: normalisation

    Every MLTT term typed at phase 0 in a normal MLTT context, at a normal
    MLTT type, has an η-long normal form in the fragment, equal to it at
    phase 0. Types are normalised as codes. *)
Definition NormalisationL : Prop :=
  forall G t A k, nctxL G -> ~ haspred G -> mlttS t -> mlttS A -> nfL G A (tsort k) (usort k) ->
    typ G t A k -> exists v, nfL G v A k /\ mlttS v /\ tmeq G t v A k.

(** ** Strand B2: [¶]-inversion of normal forms

    Two normal forms at one normal type in a context without [¶] that are
    equal at phase 0 (equivalently, under [¶]) have the same head, and
    their components are equal under [¶] (types in annotation positions,
    such as motives, as types: with Prop-Collapse). Stated per head; the
    neutral case compares inferred types, which are equal as types under
    [¶]. *)
Definition InvLam : Prop :=
  forall G k kA kB F B X1 b1 X2 b2, ~ haspred G ->
    nfL G (tlam kB X1 b1) (tpi kA kB F B) k -> nfL G (tlam kB X2 b2) (tpi kA kB F B) k ->
    tmeq G (tlam kB X1 b1) (tlam kB X2 b2) (tpi kA kB F B) k ->
    tmeq (evar F kA :: G) b1 b2 B kB.

Definition InvNe : Prop :=
  forall G n1 n2 T1 T2 kn1 kn2 A k, ~ haspred G ->
    neL G n1 T1 kn1 -> neL G n2 T2 kn2 -> tyeqk G T1 A kn1 -> tyeqk G T2 A kn2 ->
    tmeq G n1 n2 A k ->
    match n1, n2 with
    | tvar x1, tvar x2 => x1 = x2
    | tapp _ f1 a1, tapp _ f2 a2 => True (* to be refined with the readback's needs *)
    | _, _ => True
    end.
