(** * Phase-0 normal forms (deep conservativity, part 1).

    The deep readback ([RD*.v]) reads phase-0 normal forms of SepTT into
    the target theory [N] ([TTyping.v]). This file fixes what a phase-0
    normal form is. The normaliser of layers S and C works at [¶]-worlds
    only, and its normal forms [nfC] erase proofs and the validity-only
    formers; the readback needs normal forms at phase 0, where none of
    this is erased.

    [nf0 Γ v A k]: [v] is a phase-0 normal form of type [A] (of sort [k]).
    [nfne0 Γ n T k]: [n] is a neutral, whose type [T] (of sort [k]) is
    inferred.

    The judgements are *syntactic*: [v] is itself the normal form, and
    each clause records that [v] is well typed. They differ from the
    usual β-normal η-long forms in three ways.
    - There is no η: a neutral is a normal form at every type. The
      readback needs no η-longness, only that every eliminator's
      principal argument is neutral.
    - Types are analysed by phase-0 weak-head reduction ([redTy0]), so the
      validity-only formers [♭], [♯], [○], [∀], [∃] are type formers with
      their own introductions, and their eliminations are neutrals.
    - Bodies under [¶] ([box m], and the code [○A]) are not normalised:
      the readback reads them through layer C's [nfC] at [Γ, ¶].
      [coe] is always a normal form at phase 0 (it computes only under
      [¶]), with normal components.
    Code formers record that their sort fits the universe ([kle], as
    [nfcC] does), and [refl x] records that its type is [Id(A₀, x, x)].
    Proofs are normalised like other terms. Annotations that the readback
    reads (the endpoints of [J], the motive of an eliminator, the domain
    of [∃]) are normal; those it does not read (the domain annotation of
    [λ], which the type determines) need not be.

    The normalisation theorem these normal forms are for is stated at the
    end ([Normalisation0]). *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf.

(** Typed phase-0 weak-head reduction of a type. *)
Definition redTy0 (G : ctx) (A W : tm) (k : kind) : Prop :=
  reds ph0 A W /\ isty G W k /\ tyeq G A W k.

(** Codes are normal forms at a universe. *)
Definition isU (G : ctx) (A : tm) (k k' : kind) : Prop := redTy0 G A (tsort k') k.

Inductive nf0 : ctx -> tm -> tm -> kind -> Prop :=
(* neutrals, at any type *)
| nf0_ne G n A k T kn : nfne0 G n T kn -> samecls kn k -> tyeqk G T A kn -> typ G n A k ->
    nf0 G n A k
(* codes *)
| nf0_sort G A k k' k0 : isU G A k k' -> kle (usort k0) k' -> typ G (tsort k0) A k -> nf0 G (tsort k0) A k
| nf0_cpi G A k k' kA kB F B : isU G A k k' -> kle (kpi kA kB) k' ->
    nf0 G F (tsort kA) (usort kA) -> nf0 (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) A k -> nf0 G (tpi kA kB F B) A k
| nf0_csig G A k k' kA kB F B : isU G A k k' -> kle (ksig kA kB) k' ->
    nf0 G F (tsort kA) (usort kA) -> nf0 (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) A k -> nf0 G (tsig kA kB F B) A k
| nf0_csum G A k k' k0 A1 A2 : isU G A k k' -> sumsort k0 -> kle k0 k' ->
    nf0 G A1 (tsort k0) (usort k0) -> nf0 G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) A k -> nf0 G (tsum k0 A1 A2) A k
| nf0_cid G A k k' kA A0 a b : isU G A k k' -> kle (kT (lvl kA)) k' ->
    nf0 G A0 (tsort kA) (usort kA) -> nf0 G a A0 kA -> nf0 G b A0 kA ->
    typ G (tid kA A0 a b) A k -> nf0 G (tid kA A0 a b) A k
| nf0_cunit G A k k' : isU G A k k' -> kle kP k' -> typ G tunit A k -> nf0 G tunit A k
| nf0_cempty G A k k' : isU G A k k' -> kle kP k' -> typ G tempty A k -> nf0 G tempty A k
| nf0_cunitT G A k k' : isU G A k k' -> kle (kT 0) k' -> typ G tunitT A k -> nf0 G tunitT A k
| nf0_cflat G A k k' k0 A0 : isU G A k k' -> kle k0 k' ->
    nf0 (elock Mflat :: G) A0 (tsort k0) (usort k0) ->
    typ G (tflat k0 A0) A k -> nf0 G (tflat k0 A0) A k
| nf0_csharp G A k k' k0 A0 : isU G A k k' -> kle k0 k' ->
    nf0 G A0 (tsort k0) (usort k0) ->
    typ G (tsharp k0 A0) A k -> nf0 G (tsharp k0 A0) A k
| nf0_copen G A k k' k0 A0 : isU G A k k' -> kle k0 k' ->
    typ G (topen k0 A0) A k -> nf0 G (topen k0 A0) A k
| nf0_cclosed G A k k' k0 A0 : isU G A k k' -> kle kP k' ->
    nf0 G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) A k -> nf0 G (tclosed k0 A0) A k
| nf0_cfall G A k k' kA kB F B : isU G A k k' -> kle (kpi kA kB) k' ->
    nf0 G F (tsort kA) (usort kA) -> nf0 (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tfall kA kB F B) A k -> nf0 G (tfall kA kB F B) A k
| nf0_cexists G A k k' kA kB F B : isU G A k k' -> kle (kpi kA kB) k' ->
    nf0 G F (tsort kA) (usort kA) -> nf0 (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (texists kA kB F B) A k -> nf0 G (texists kA kB F B) A k
| nf0_cparam G A k k' kI k0 I : isU G A k k' -> kle (kpi kI (usort k0)) k' ->
    nf0 G I (tsort kI) (usort kI) ->
    typ G (tparam kI k0 I) A k -> nf0 G (tparam kI k0 I) A k
(* introductions *)
| nf0_lam G A k kA kB F B X b : redTy0 G A (tpi kA kB F B) k ->
    nf0 (evar F kA :: G) b B kB -> typ G (tlam kB X b) A k -> nf0 G (tlam kB X b) A k
| nf0_pair G A k kA kB F B a b : redTy0 G A (tsig kA kB F B) k ->
    nf0 G a F kA -> nf0 G b (inst1 B a) kB ->
    typ G (tpair kA kB a b) A k -> nf0 G (tpair kA kB a b) A k
| nf0_star G A k : redTy0 G A tunit k -> typ G tstar A k -> nf0 G tstar A k
| nf0_starT G A k : redTy0 G A tunitT k -> typ G tstarT A k -> nf0 G tstarT A k
| nf0_inl G A k k0 A1 A2 a : redTy0 G A (tsum k0 A1 A2) k ->
    nf0 G a A1 k0 -> typ G (tinl k0 a) A k -> nf0 G (tinl k0 a) A k
| nf0_inr G A k k0 A1 A2 b : redTy0 G A (tsum k0 A1 A2) k ->
    nf0 G b A2 k0 -> typ G (tinr k0 b) A k -> nf0 G (tinr k0 b) A k
| nf0_refl G A k kA A0 a b x : redTy0 G A (tid kA A0 a b) k ->
    nf0 G x A0 kA -> (exists k', tyeq G (tid kA A0 x x) A k') -> typ G (trefl kA x) A k -> nf0 G (trefl kA x) A k
| nf0_fint G A k k0 A0 a : redTy0 G A (tflat k0 A0) k ->
    nf0 (elock Mflat :: G) a A0 k0 -> typ G (tfint a) A k -> nf0 G (tfint a) A k
| nf0_sint G A k k0 A0 a : redTy0 G A (tsharp k0 A0) k ->
    nf0 (elock Msharp :: G) a A0 k0 -> typ G (tsint a) A k -> nf0 G (tsint a) A k
| nf0_box G A k k0 A0 m : redTy0 G A (topen k0 A0) k ->
    typ G (tbox m) A k -> nf0 G (tbox m) A k
| nf0_cbox G A k k0 A0 a : redTy0 G A (tclosed k0 A0) k ->
    nf0 G a A0 k0 -> typ G (tcbox a) A k -> nf0 G (tcbox a) A k
| nf0_Lam G A k kA kB F B X b : redTy0 G A (tfall kA kB F B) k ->
    nf0 (evar F kA :: G) b B kB -> typ G (tLam kA kB X b) A k -> nf0 G (tLam kA kB X b) A k
| nf0_pack G A k kA kB F B a t : redTy0 G A (texists kA kB F B) k ->
    nf0 G a F kA -> nf0 G t (inst1 B a) kB ->
    typ G (tpack kA kB a t) A k -> nf0 G (tpack kA kB a t) A k
| nf0_plam G A k kI k0 I0 X T : redTy0 G A (tparam kI k0 I0) k ->
    nf0 (evar I0 kI :: G) T (tsort k0) (usort k0) ->
    typ G (tplam kI k0 X T) A k -> nf0 G (tplam kI k0 X T) A k
(* transport of validity: never computes at phase 0 *)
| nf0_coe G A k kA k0 A0 P x y e v :
    nf0 G A0 (tsort kA) (usort kA) -> nf0 (evar A0 kA :: G) P (tsort k0) (usort k0) ->
    nf0 G x A0 kA -> nf0 G y A0 kA -> nf0 G e (tid kA A0 x y) (kT (lvl kA)) ->
    nf0 G v (inst1 P x) k0 ->
    typ G (tcoe kA k0 A0 P x y e v) A k -> nf0 G (tcoe kA k0 A0 P x y e v) A k

with nfne0 : ctx -> tm -> tm -> kind -> Prop :=
| ne0_var G x T k : wf G -> lookup G x T k -> nfne0 G (tvar x) T k
| ne0_app G kB n a T kn kA F B : nfne0 G n T kn -> redTy0 G T (tpi kA kB F B) kn ->
    nf0 G a F kA -> typ G (tapp kB n a) (inst1 B a) kB ->
    nfne0 G (tapp kB n a) (inst1 B a) kB
| ne0_fst G kA kB n T kn F B : nfne0 G n T kn -> redTy0 G T (tsig kA kB F B) kn ->
    typ G (tfst kA kB n) F kA -> nfne0 G (tfst kA kB n) F kA
| ne0_snd G kA kB n T kn F B : nfne0 G n T kn -> redTy0 G T (tsig kA kB F B) kn ->
    typ G (tsnd kA kB n) (inst1 B (tfst kA kB n)) kB ->
    nfne0 G (tsnd kA kB n) (inst1 B (tfst kA kB n)) kB
| ne0_case G k kC A B C l r n T kn : nfne0 G n T kn -> tyeqk G T (tsum k A B) kn ->
    nf0 G A (tsort k) (usort k) -> nf0 G B (tsort k) (usort k) ->
    nf0 (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nf0 (evar A k :: G) l (subst (sinlI k) C) kC -> nf0 (evar B k :: G) r (subst (sinrI k) C) kC ->
    typ G (tcase k kC A B C l r n) (inst1 C n) kC ->
    nfne0 G (tcase k kC A B C l r n) (inst1 C n) kC
| ne0_J G kA kB A B d a b e T kn : nfne0 G e T kn -> tyeqk G T (tid kA A a b) kn ->
    nf0 G A (tsort kA) (usort kA) -> nf0 G a A kA -> nf0 G b A kA ->
    nf0 (Jctx G A kA) B (tsort kB) (usort kB) -> nf0 (evar A kA :: G) d (reflinst kA B) kB ->
    typ G (tJ kA kB A B d a b e) (inst3 B a b e) kB ->
    nfne0 G (tJ kA kB A B d a b e) (inst3 B a b e) kB
| ne0_H G k kC A C d a b e T kn : nfne0 G e T kn -> tyeqk G T (Hid k A a b) kn ->
    nf0 (elock Mflat :: G) A (tsort k) (usort k) ->
    nf0 (elock Mflat :: G) a A k -> nf0 (elock Mflat :: G) b A k ->
    nf0 (Hctx G A k a) C (tsort kC) (usort kC) ->
    nf0 G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
    typ G (tH k kC A C d a b e) (inst2 C b e) kC ->
    nfne0 G (tH k kC A C d a b e) (inst2 C b e) kC
| ne0_exfalso G k B a : nf0 G a tempty kP -> nf0 G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> nfne0 G (texfalso k B a) B k
| ne0_letbox G kA kC A B a b T kn : nfne0 G a T kn -> tyeqk G T (tclosed kA A) kn ->
    nf0 G A (tsort kA) (usort kA) ->
    nf0 (evar (tclosed kA A) kP :: G) B (tsort kC) (usort kC) ->
    nf0 (evar A kA :: G) b (boxinst B) kC ->
    typ G (tletbox kA kC A B a b) (inst1 B a) kC ->
    nfne0 G (tletbox kA kC A B a b) (inst1 B a) kC
| ne0_flet G kC k A C M N T kn : nfne0 G M T kn -> tyeqk G T (tflat k A) kn ->
    nf0 (elock Mflat :: G) A (tsort k) (usort k) ->
    nf0 (evar (tflat k A) k :: G) C (tsort kC) (usort kC) ->
    nf0 (ecrisp A k :: G) N (flatinst C) kC ->
    typ G (tflet kC k A C M N) (inst1 C M) kC ->
    nfne0 G (tflet kC k A C M N) (inst1 C M) kC
| ne0_sel G M T kn k A : nfne0 (elock Mflat :: G) M T kn ->
    redTy0 (elock Mflat :: G) T (tsharp k A) kn ->
    typ G (tsel M) A k -> nfne0 G (tsel M) A k
| ne0_inst G k n a T kn kA F B : nfne0 G n T kn -> redTy0 G T (tfall kA k F B) kn ->
    nf0 G a F kA -> typ G (tinst k n a) (inst1 B a) k ->
    nfne0 G (tinst k n a) (inst1 B a) k
| ne0_unpack G kA k kC A B C c s T kn : nfne0 G s T kn -> tyeqk G T (texists kA k A B) kn ->
    nf0 G A (tsort kA) (usort kA) -> nf0 (evar A kA :: G) B (tsort k) (usort k) ->
    nf0 (evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) ->
    nf0 (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    typ G (tunpack kA k kC A B C c s) (inst1 C s) kC ->
    nfne0 G (tunpack kA k kC A B C c s) (inst1 C s) kC
| ne0_papp G kI k F a T kn I0 : nfne0 G F T kn -> redTy0 G T (tparam kI k I0) kn ->
    nf0 G a I0 kI -> typ G (tpapp kI k F a) (tsort k) (usort k) ->
    nfne0 G (tpapp kI k F a) (tsort k) (usort k).

Scheme nf0_mut := Induction for nf0 Sort Prop
  with nfne0_mut := Induction for nfne0 Sort Prop.
Combined Scheme nf0_ind2 from nf0_mut, nfne0_mut.

(** Normal forms are well typed. *)
Lemma nf0_typ G v A k : nf0 G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma nfne0_typ G n T k : nfne0 G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

(** ** The normalisation theorem the readback relies on

    Every well-typed term at a phase-0 world has a phase-0 normal form
    to which it is judgementally equal. Its proof (phase-0 reducibility,
    after the layer-C template) is [notes/phase0-normalisation.md] §6. *)
Definition Normalisation0 : Prop :=
  forall G t A k, ~ haspred G -> typ G t A k -> exists v, nf0 G v A k /\ tmeq G t v A k.
