(** * D4: phase-0 normal forms of full SepTT, with B1's lessons ([nf0y]).

    This file fixes the statement of phase-0 normalisation for the whole
    language. It combines the proposal of [RDN0Nf.v] ([nf0x]: types up to
    conversion, [coe] a neutral head) with the corrections that B1 found
    for the MLTT fragment ([RDNfLx.v]):

    - (P1) codes conclude at every recorded sort above the minimal one;
    - (P2) the switch allows universe cumulativity ([cumL]);
    - (P3) proofs are not normalised: every typed element of a
      proposition is a normal form ([nf0y_prf]). At phase 0 this loses
      nothing up to equality: any two proofs of one proposition are equal
      ([RDN0yTools.prf_irr0]);
    - η-long forms indexed by normal types, as in B1 ([nfLx]). The
      negative types are [Π], [Σ], [𝟏], [⊤], and also [♯] ([sharp_eta]),
      [○] ([open_eta]) and [∀] ([fall_eta]); neutrals stand only at the
      other types ([baseY]).

    One condition is new, and it is what the D4 obstruction calls for.
    **Neutral codes are rigid**: a neutral may stand at a universe only
    if its code normal form at [Γ, ¶] (layer C) is neutral ([rigid]).
    - Phase-0 neutrals headed by [unpack], [letbox], [flet] or [coe] (and
      spines through [inst], [sel]) may compute under [¶] to a canonical
      code, and then they are phase-0 equal to a canonical code
      ([RDN0Obstr.T_eq]).
    - A non-rigid neutral code would be a "normal type" that hides its
      head. An element of it, such as a [λ] at a type equal to a [Π],
      could not be η-long at that type.
    - So the normal form of such a code is its *head expansion*
      ([RDHeadExp.unpack_pi_expand]); [T_not_nf0y] and [W_nf0y] check
      this on the example of [RDN0Obstr].

    At base types other than universes the switch is liberal: any neutral
    normal form is allowed, rigid or not (for example [unpack s (𝑥. inl ⋆)]
    at [𝟐]). Normal forms are not unique: existence is what the
    readback needs. In particular [letbox] eliminates an arbitrary
    (unnormalised) proof, as (P3) requires.

    Contents:
    - [nf0y] / [ne0y], the normal forms; [nctx0y], normal contexts;
      [Normalisation0y], the statement;
    - [nfLx_nf0y]: every B1 normal form ([nfLx True]) is one here;
    - [Normalisation0y_mltt]: the statement holds on the MLTT fragment
      (from B1's [NormalisationLx_True]);
    - [Normalisation0y_types]: the restriction to normal types loses
      nothing;
    - [T_not_nf0y], [W_nf0y]: the D4 obstruction is handled by rigidity. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe NDecl NLift CNf CComplete Presup RDN0Inj RDN0Obstr RDNfL
  RDExist RDNfLx RDNfLNoconf RDNfLReflect RDNfLMain2.

(** ** Rigidity *)

(** A code is rigid when its code normal form at [Γ, ¶] has a neutral
    head. Rigid codes are equal to no canonical code ([rigid_not_canonical]). *)
Definition rigid (G : ctx) (n : tm) (k : kind) : Prop :=
  exists v, nfC (erestr :: G) n (tsort k) (usort k) v /\ chead v = 0.

Lemma rigid_not_canonical G n k X : ~ haspred G -> rigid G n k -> tyeq G n X k -> whnf phc X ->
  canonical X -> chead X <> 0 -> False.
Proof.
  intros Hn (v & Nv & Hv) E Hw Hc Hh. apply Hh.
  rewrite <- (chead_invariant _ _ _ _ _ Hn E Hw Hc Nv). exact Hv.
Qed.

(** Base types: where neutrals may stand. Negative types (with η) are
    excluded. *)
Definition baseY (A : tm) : Prop :=
  match A with
  | tpi _ _ _ _ | tsig _ _ _ _ | tunitT | tunit | tsharp _ _ | topen _ _ | tfall _ _ _ _ => False
  | _ => True
  end.

(** ** The normal forms *)

Inductive nf0y : ctx -> tm -> tm -> kind -> Prop :=
(* codes, at a universe [tsort k'], at any recorded sort [k] above [usort k'] (P1) *)
| nf0y_sort G k0 k' k : kle (usort k0) k' -> kle (usort k') k -> typ G (tsort k0) (tsort k') k ->
    nf0y G (tsort k0) (tsort k') k
| nf0y_cpi G k' k kA kB F B : kle (kpi kA kB) k' -> kle (usort k') k ->
    nf0y G F (tsort kA) (usort kA) -> nf0y (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) (tsort k') k -> nf0y G (tpi kA kB F B) (tsort k') k
| nf0y_csig G k' k kA kB F B : kle (ksig kA kB) k' -> kle (usort k') k ->
    nf0y G F (tsort kA) (usort kA) -> nf0y (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) (tsort k') k -> nf0y G (tsig kA kB F B) (tsort k') k
| nf0y_csum G k' k k0 A1 A2 : sumsort k0 -> kle k0 k' -> kle (usort k') k ->
    nf0y G A1 (tsort k0) (usort k0) -> nf0y G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) (tsort k') k -> nf0y G (tsum k0 A1 A2) (tsort k') k
| nf0y_cid G k' k kA A0 a b : kle (kT (lvl kA)) k' -> kle (usort k') k ->
    nf0y G A0 (tsort kA) (usort kA) -> nf0y G a A0 kA -> nf0y G b A0 kA ->
    typ G (tid kA A0 a b) (tsort k') k -> nf0y G (tid kA A0 a b) (tsort k') k
| nf0y_cunit G k' k : kle kP k' -> kle (usort k') k -> typ G tunit (tsort k') k -> nf0y G tunit (tsort k') k
| nf0y_cempty G k' k : kle kP k' -> kle (usort k') k -> typ G tempty (tsort k') k -> nf0y G tempty (tsort k') k
| nf0y_cunitT G k' k : kle (kT 0) k' -> kle (usort k') k -> typ G tunitT (tsort k') k -> nf0y G tunitT (tsort k') k
| nf0y_cclosed G k' k k0 A0 : kle kP k' -> kle (usort k') k -> nf0y G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) (tsort k') k -> nf0y G (tclosed k0 A0) (tsort k') k
| nf0y_cflat G k' k k0 A0 : kle k0 k' -> kle (usort k') k ->
    nf0y (elock Mflat :: G) A0 (tsort k0) (usort k0) ->
    typ G (tflat k0 A0) (tsort k') k -> nf0y G (tflat k0 A0) (tsort k') k
| nf0y_csharp G k' k k0 A0 : kle k0 k' -> kle (usort k') k -> nf0y G A0 (tsort k0) (usort k0) ->
    typ G (tsharp k0 A0) (tsort k') k -> nf0y G (tsharp k0 A0) (tsort k') k
(* the code [○A] depends only on the type [A] under [¶]: [A] is left as it is *)
| nf0y_copen G k' k k0 A0 : kle k0 k' -> kle (usort k') k ->
    typ G (topen k0 A0) (tsort k') k -> nf0y G (topen k0 A0) (tsort k') k
| nf0y_cfall G k' k kA kB F B : kle (kpi kA kB) k' -> kle (usort k') k ->
    nf0y G F (tsort kA) (usort kA) -> nf0y (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tfall kA kB F B) (tsort k') k -> nf0y G (tfall kA kB F B) (tsort k') k
| nf0y_cexists G k' k kA kB F B : kle (kpi kA kB) k' -> kle (usort k') k ->
    nf0y G F (tsort kA) (usort kA) -> nf0y (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (texists kA kB F B) (tsort k') k -> nf0y G (texists kA kB F B) (tsort k') k
| nf0y_cparam G k' k kI k0 I : kle (kpi kI (usort k0)) k' -> kle (usort k') k ->
    nf0y G I (tsort kI) (usort kI) ->
    typ G (tparam kI k0 I) (tsort k') k -> nf0y G (tparam kI k0 I) (tsort k') k
(* η-long introductions of the negative types *)
| nf0y_lam G k kA kB F B X b : nf0y (evar F kA :: G) b B kB ->
    typ G (tlam kB X b) (tpi kA kB F B) k -> nf0y G (tlam kB X b) (tpi kA kB F B) k
| nf0y_pair G k kA kB F B a b TB : nf0y G a F kA -> nf0y G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    nf0y G b TB kB -> typ G (tpair kA kB a b) (tsig kA kB F B) k -> nf0y G (tpair kA kB a b) (tsig kA kB F B) k
| nf0y_starT G k : typ G tstarT tunitT k -> nf0y G tstarT tunitT k
| nf0y_star G k : typ G tstar tunit k -> nf0y G tstar tunit k
| nf0y_sint G k k0 A0 a : nf0y (elock Msharp :: G) a A0 k0 ->
    typ G (tsint a) (tsharp k0 A0) k -> nf0y G (tsint a) (tsharp k0 A0) k
(* the content of a box lives under [¶]: it is left as it is *)
| nf0y_box G k k0 A0 m : typ G (tbox m) (topen k0 A0) k -> nf0y G (tbox m) (topen k0 A0) k
| nf0y_Lam G k kA kB F B X b : nf0y (evar F kA :: G) b B kB ->
    typ G (tLam kA kB X b) (tfall kA kB F B) k -> nf0y G (tLam kA kB X b) (tfall kA kB F B) k
(* introductions of the positive types *)
| nf0y_inl G k k0 A1 A2 a : nf0y G a A1 k0 -> typ G (tinl k0 a) (tsum k0 A1 A2) k -> nf0y G (tinl k0 a) (tsum k0 A1 A2) k
| nf0y_inr G k k0 A1 A2 b : nf0y G b A2 k0 -> typ G (tinr k0 b) (tsum k0 A1 A2) k -> nf0y G (tinr k0 b) (tsum k0 A1 A2) k
| nf0y_refl G k kA A0 a b x : nf0y G x A0 kA ->
    typ G (trefl kA x) (tid kA A0 a b) k -> nf0y G (trefl kA x) (tid kA A0 a b) k
| nf0y_cbox G k k0 A0 a : nf0y G a A0 k0 -> typ G (tcbox a) (tclosed k0 A0) k -> nf0y G (tcbox a) (tclosed k0 A0) k
| nf0y_fint G k k0 A0 a : nf0y (elock Mflat :: G) a A0 k0 ->
    typ G (tfint a) (tflat k0 A0) k -> nf0y G (tfint a) (tflat k0 A0) k
| nf0y_pack G k kA kB F B a t TB : nf0y G a F kA -> nf0y G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    nf0y G t TB kB -> typ G (tpack kA kB a t) (texists kA kB F B) k -> nf0y G (tpack kA kB a t) (texists kA kB F B) k
| nf0y_plam G k kI k0 I0 X T : nf0y (evar I0 kI :: G) T (tsort k0) (usort k0) ->
    typ G (tplam kI k0 X T) (tparam kI k0 I0) k -> nf0y G (tplam kI k0 X T) (tparam kI k0 I0) k
(* the switch: a neutral at a base type, up to cumulativity (P2); at a
   universe, the neutral must be rigid *)
| nf0y_ne G n T kn A k : ne0y G n T kn -> baseY A -> cumL G T A kn k ->
    (forall k', A = tsort k' -> rigid G n k') -> typ G n A k -> nf0y G n A k
(* (P3) proofs are not normalised *)
| nf0y_prf G t A : typ G t A kP -> nf0y G t A kP

(** Neutrals infer their type. Where the syntactic type of an elimination
    is an instance ([B[a]]), the clause supplies a normal form of it. *)
with ne0y : ctx -> tm -> tm -> kind -> Prop :=
| ne0y_var G x T k : wf G -> lookup G x T k -> ne0y G (tvar x) T k
| ne0y_app G kn kA kB n a F B TB : ne0y G n (tpi kA kB F B) kn -> nf0y G a F kA ->
    nf0y G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    typ G (tapp kB n a) TB kB -> ne0y G (tapp kB n a) TB kB
| ne0y_fst G kn kA kB n F B : ne0y G n (tsig kA kB F B) kn ->
    typ G (tfst kA kB n) F kA -> ne0y G (tfst kA kB n) F kA
| ne0y_snd G kn kA kB n F B TB : ne0y G n (tsig kA kB F B) kn ->
    nf0y G TB (tsort kB) (usort kB) -> tyeq G (inst1 B (tfst kA kB n)) TB kB ->
    typ G (tsnd kA kB n) TB kB -> ne0y G (tsnd kA kB n) TB kB
| ne0y_case G kn k kC A B C l r n TL TR TC : ne0y G n (tsum k A B) kn ->
    nf0y (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nf0y (evar A k :: G) TL (tsort kC) (usort kC) -> tyeq (evar A k :: G) (subst (sinlI k) C) TL kC ->
    nf0y (evar A k :: G) l TL kC ->
    nf0y (evar B k :: G) TR (tsort kC) (usort kC) -> tyeq (evar B k :: G) (subst (sinrI k) C) TR kC ->
    nf0y (evar B k :: G) r TR kC ->
    nf0y G TC (tsort kC) (usort kC) -> tyeq G (inst1 C n) TC kC ->
    typ G (tcase k kC A B C l r n) TC kC -> ne0y G (tcase k kC A B C l r n) TC kC
| ne0y_J G kn kA kB A B d a b e TD TR : ne0y G e (tid kA A a b) kn ->
    nf0y (Jctx G A kA) B (tsort kB) (usort kB) ->
    nf0y (evar A kA :: G) TD (tsort kB) (usort kB) -> tyeq (evar A kA :: G) (reflinst kA B) TD kB ->
    nf0y (evar A kA :: G) d TD kB ->
    nf0y G TR (tsort kB) (usort kB) -> tyeq G (inst3 B a b e) TR kB ->
    typ G (tJ kA kB A B d a b e) TR kB -> ne0y G (tJ kA kB A B d a b e) TR kB
| ne0y_H G kn k kC A C d a b e TD TR : ne0y G e (Hid k A a b) kn ->
    nf0y (Hctx G A k a) C (tsort kC) (usort kC) ->
    nf0y G TD (tsort kC) (usort kC) -> tyeq G (inst2 C a (trefl k (tfint (tbox a)))) TD kC ->
    nf0y G d TD kC ->
    nf0y G TR (tsort kC) (usort kC) -> tyeq G (inst2 C b e) TR kC ->
    typ G (tH k kC A C d a b e) TR kC -> ne0y G (tH k kC A C d a b e) TR kC
| ne0y_exfalso G k B a : nf0y G a tempty kP -> nf0y G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> ne0y G (texfalso k B a) B k
(* [letbox] eliminates a proof, which (P3) leaves as it is; the motive
   may be relevant *)
| ne0y_letbox G ka kA kC A B a b TB TR : typ G a (tclosed kA A) ka ->
    nf0y (evar (tclosed kA A) kP :: G) B (tsort kC) (usort kC) ->
    nf0y (evar A kA :: G) TB (tsort kC) (usort kC) -> tyeq (evar A kA :: G) (boxinst B) TB kC ->
    nf0y (evar A kA :: G) b TB kC ->
    nf0y G TR (tsort kC) (usort kC) -> tyeq G (inst1 B a) TR kC ->
    typ G (tletbox kA kC A B a b) TR kC -> ne0y G (tletbox kA kC A B a b) TR kC
| ne0y_inst G kn kA k n a F B TB : ne0y G n (tfall kA k F B) kn -> nf0y G a F kA ->
    nf0y G TB (tsort k) (usort k) -> tyeq G (inst1 B a) TB k ->
    typ G (tinst k n a) TB k -> ne0y G (tinst k n a) TB k
(* [M♮] eliminates a neutral of the [♭]-locked world *)
| ne0y_sel G kn k M A TA : ne0y (elock Mflat :: G) M (tsharp k A) kn ->
    nf0y G TA (tsort k) (usort k) -> tyeq G A TA k ->
    typ G (tsel M) TA k -> ne0y G (tsel M) TA k
| ne0y_flet G kn kC k A C M N TN TR : ne0y G M (tflat k A) kn ->
    nf0y (evar (tflat k A) k :: G) C (tsort kC) (usort kC) ->
    nf0y (ecrisp A k :: G) TN (tsort kC) (usort kC) -> tyeq (ecrisp A k :: G) (flatinst C) TN kC ->
    nf0y (ecrisp A k :: G) N TN kC ->
    nf0y G TR (tsort kC) (usort kC) -> tyeq G (inst1 C M) TR kC ->
    typ G (tflet kC k A C M N) TR kC -> ne0y G (tflet kC k A C M N) TR kC
| ne0y_unpack G kn kA k kC A B C c s Tc TR : ne0y G s (texists kA k A B) kn ->
    nf0y (evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) ->
    nf0y (evar B k :: evar A kA :: G) Tc (tsort kC) (usort kC) ->
    tyeq (evar B k :: evar A kA :: G) (subst (packI kA k) C) Tc kC ->
    nf0y (evar B k :: evar A kA :: G) c Tc kC ->
    nf0y G TR (tsort kC) (usort kC) -> tyeq G (inst1 C s) TR kC ->
    typ G (tunpack kA k kC A B C c s) TR kC -> ne0y G (tunpack kA k kC A B C c s) TR kC
| ne0y_papp G kn kI k F a I0 : ne0y G F (tparam kI k I0) kn -> nf0y G a I0 kI ->
    typ G (tpapp kI k F a) (tsort k) (usort k) -> ne0y G (tpapp kI k F a) (tsort k) (usort k)
(* [coe] never computes at phase 0: a neutral head (proposal (P2) of [RDN0Nf.v]) *)
| ne0y_coe G kA k0 A0 P x y e v TV TR :
    nf0y G A0 (tsort kA) (usort kA) -> nf0y (evar A0 kA :: G) P (tsort k0) (usort k0) ->
    nf0y G x A0 kA -> nf0y G y A0 kA -> nf0y G e (tid kA A0 x y) (kT (lvl kA)) ->
    nf0y G TV (tsort k0) (usort k0) -> tyeq G (inst1 P x) TV k0 -> nf0y G v TV k0 ->
    nf0y G TR (tsort k0) (usort k0) -> tyeq G (inst1 P y) TR k0 ->
    typ G (tcoe kA k0 A0 P x y e v) TR k0 -> ne0y G (tcoe kA k0 A0 P x y e v) TR k0.

Scheme nf0y_mut := Induction for nf0y Sort Prop
  with ne0y_mut := Induction for ne0y Sort Prop.
Combined Scheme nf0y_ind2 from nf0y_mut, ne0y_mut.

Lemma nf0y_typ G v A k : nf0y G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma ne0y_typ G n T k : ne0y G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

(** Normal contexts: phase-0 contexts (variables, crisp variables and
    locks, no [¶]) whose types are normal. *)
Inductive nctx0y : ctx -> Prop :=
| nctx0y_nil : nctx0y []
| nctx0y_var G A k : nctx0y G -> nf0y G A (tsort k) (usort k) -> nctx0y (evar A k :: G)
| nctx0y_crisp G A k : nctx0y G -> nf0y (elock Mflat :: G) A (tsort k) (usort k) -> nctx0y (ecrisp A k :: G)
| nctx0y_lock G m : nctx0y G -> nctx0y (elock m :: G).

(** ** The statement *)
Definition Normalisation0y : Prop :=
  forall G t A k, nctx0y G -> ~ haspred G -> nf0y G A (tsort k) (usort k) ->
    typ G t A k -> exists v, nf0y G v A k /\ tmeq G t v A k.

(** ** B1's normal forms are normal forms here *)

(** MLTT neutral codes are rigid: their normal form at [Γ, ¶] is
    neutral. *)
Lemma neLx_rigid G n T kn k : ~ haspred G -> neLx True G n T kn -> notP kn ->
  typ (erestr :: G) n (tsort k) (usort k) -> rigid G n k.
Proof.
  intros _ N Hk Tn. pose proof (neLx_neutral _ _ _ _ _ N Hk) as Ne.
  destruct (normalise_c (erestr :: G) n (tsort k) (usort k) (hp_here G) Tn) as [w Nw].
  exists w. split; [exact Nw | exact (nfC_neutral_chead _ _ _ _ _ Ne Nw)].
Qed.

Lemma kle_samecls' k k' : kle k k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma nohp_var G A k : ~ haspred G -> ~ haspred (evar A k :: G).
Proof. intros H H'. inversion H'; subst. exact (H ltac:(assumption)). Qed.

Lemma nohp_Jctx G A k : ~ haspred G -> ~ haspred (Jctx G A k).
Proof. intros H. unfold Jctx. apply nohp_var, nohp_var, nohp_var, H. Qed.

(** A universe is a relevant type. *)
Lemma typ_sort_notP G t k' k : ~ haspred G -> typ G t (tsort k') k -> notP k.
Proof.
  intros Hn H. pose proof (isty_sort_kle _ _ _ Hn (typ_isty _ _ _ _ H)) as L.
  destruct k', k; cbn in L |- *; tauto.
Qed.

Lemma samecls_notP' k k' : samecls k k' -> notP k' -> notP k.
Proof. destruct k, k'; cbn; tauto. Qed.

(** Types without [♯], [○] or [∀] at type positions. B1's normal forms
    may use neutrals at any type that is not [Π], [Σ], [𝟏] or [⊤]
    ([baseL]), in particular at [♯A]; here [♯], [○] and [∀] are negative.
    So the inclusion holds where the types met in the derivation avoid
    these formers, which is the case on the MLTT fragment. *)
Fixpoint tyok (A : tm) : Prop :=
  match A with
  | tpi _ _ F B | tsig _ _ F B | texists _ _ F B => tyok F /\ tyok B
  | tsum _ A1 A2 => tyok A1 /\ tyok A2
  | tid _ A0 _ _ | tclosed _ A0 | tflat _ A0 | tparam _ _ A0 => tyok A0
  | tsharp _ _ | topen _ _ | tfall _ _ _ _ => False
  | _ => True
  end.

Lemma tyok_ren A : forall r, tyok A -> tyok (ren r A).
Proof. induction A; intros r H; cbn in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto. Qed.

Lemma tyok_base A : tyok A -> baseL A -> baseY A.
Proof. destruct A; cbn; tauto. Qed.

Lemma mlttS_tyok A : mlttS A -> tyok A.
Proof. induction A; cbn; tauto. Qed.

Inductive ctxok : ctx -> Prop :=
| ctxok_nil : ctxok []
| ctxok_var G A k : ctxok G -> tyok A -> ctxok (evar A k :: G)
| ctxok_crisp G A k : ctxok G -> tyok A -> ctxok (ecrisp A k :: G)
| ctxok_restr G : ctxok G -> ctxok (erestr :: G)
| ctxok_lock G m : ctxok G -> ctxok (elock m :: G).

Lemma ctxok_look :
  (forall G n T k, lookup G n T k -> ctxok G -> tyok T) /\ (forall G n T k, clookup G n T k -> ctxok G -> tyok T).
Proof.
  apply look_mut; intros; try (inversion H; subst; apply tyok_ren; assumption);
    try (match goal with H : ctxok _ |- _ => inversion H; subst end; apply tyok_ren; auto); auto.
  all: match goal with H : ctxok _ |- _ => inversion H; subst end; auto.
Qed.

(** Normal codes avoid [♯], [○] and [∀] at type positions. *)
Lemma nfLx_code_tyok : forall G X U k, nfLx True G X U k -> forall k', U = tsort k' -> notP k -> tyok X.
Proof.
  apply (nfLx_mut True (fun G X U k _ => forall k', U = tsort k' -> notP k -> tyok X) (fun _ _ _ _ _ => True));
    intros; try exact Logic.I; try discriminate; cbn;
    repeat match goal with H : forall k', tsort ?u = tsort k' -> notP ?w -> tyok ?X |- _ =>
      specialize (H _ eq_refl ltac:(destruct u; exact Logic.I)) end;
    try tauto.
  - match goal with H : neLx _ _ n _ _ |- _ => destruct H; exact Logic.I end.
  - contradiction.
Qed.

Lemma nfLx_code_tyok' G X k : nfLx True G X (tsort k) (usort k) -> tyok X.
Proof. intros H. exact (nfLx_code_tyok _ _ _ _ H _ eq_refl ltac:(destruct k; exact Logic.I)). Qed.

Hint Constructors nf0y ne0y ctxok : nf0y.
Hint Resolve nohp_var nohp_Jctx nfLx_code_tyok' tyok_ren : nf0y.

Lemma tyok_sum k A B : tyok A -> tyok B -> tyok (tsum k A B).
Proof. cbn; tauto. Qed.
Lemma tyok_closed k A : tyok A -> tyok (tclosed k A).
Proof. cbn; tauto. Qed.
Hint Resolve tyok_sum tyok_closed : nf0y.

Lemma ctxok_Jctx G A k : ctxok G -> tyok A -> ctxok (Jctx G A k).
Proof. intros. unfold Jctx. apply ctxok_var; [apply ctxok_var; [apply ctxok_var|]|]; cbn; try apply tyok_ren; try apply tyok_ren; assumption. Qed.
Hint Resolve ctxok_Jctx : nf0y.

(** Every B1 normal form whose types avoid [♯], [○] and [∀] is a normal
    form here. The rigidity side condition of a neutral code is supplied
    by layer C ([neLx_rigid]); neutrals infer types that avoid these
    formers too. *)
Theorem nfLx_nf0y :
  (forall G v A k, nfLx True G v A k -> ~ haspred G -> ctxok G -> tyok A -> nf0y G v A k) /\
  (forall G n T k, neLx True G n T k -> ~ haspred G -> ctxok G -> tyok T /\ ne0y G n T k).
Proof.
  apply nfLx_ind2; intros; cbn [tyok] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with
      | IH : ~ haspred ?G -> ctxok ?G -> ?P /\ ne0y ?G ?n ?T ?k |- _ =>
          let h1 := fresh in let h2 := fresh in
          destruct IH as [h1 h2]; [eauto with nf0y | eauto with nf0y |]; cbn [tyok] in h1
      end;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [econstructor; eauto 6 with nf0y].
  all: try solve [split; [first [assumption | exact (proj1 ctxok_look _ _ _ _ ltac:(eassumption) ltac:(eassumption))
                                | eauto with nf0y]
                         | first [econstructor; eauto 7 using ne0y_typ with nf0y
                                 | eapply ne0y_letbox; eauto 7 using ne0y_typ with nf0y]]].
  (* the switch *)
  eapply nf0y_ne; eauto; [apply tyok_base; assumption |].
  intros k' ->.
  match goal with C : cumL _ _ _ _ _ |- _ => destruct C as [Cs _] end.
  match goal with Ht : typ ?G ?n (tsort k') ?k, Hn : ~ haspred ?G |- _ =>
    pose proof (typ_sort_notP G n k' k Hn Ht) as Hk;
    pose proof (isty_code _ _ _ (isty_code_move G n k' k Hn Ht)) as Tc end.
  eapply neLx_rigid; [eassumption | eassumption | exact (samecls_notP' _ _ Cs Hk) |].
  apply ty_wkr. exact Tc.
Qed.

Lemma nctxLx_ok G : nctxLx True G -> ctxok G /\ ~ haspred G.
Proof.
  induction 1.
  - split; [constructor | intros h; inversion h].
  - destruct IHnctxLx as [O N]. split; [constructor; eauto with nf0y | apply nohp_var, N].
Qed.

Lemma nctxLx_nctx0y G : nctxLx True G -> nctx0y G.
Proof.
  induction 1; constructor; [assumption |].
  destruct (nctxLx_ok _ H) as [O N].
  apply (proj1 nfLx_nf0y); [assumption | exact N | exact O | exact Logic.I].
Qed.

(** ** The statement holds on the MLTT fragment (B1) *)

Theorem Normalisation0y_mltt G t A k : nctxLx True G -> mlttS t -> mlttS A ->
  nfLx True G A (tsort k) (usort k) -> typ G t A k ->
  exists v, nf0y G v A k /\ mlttS v /\ tmeq G t v A k.
Proof.
  intros HG Mt MA NA Ht. destruct (nctxLx_ok _ HG) as [O Hn].
  destruct (NormalisationLx_True G t A k HG Hn Mt MA NA Ht) as (v & Nv & Mv & E).
  exists v. split; [| split; assumption].
  apply (proj1 nfLx_nf0y); eauto with nf0y.
Qed.

(** ** Restricting to normal types loses nothing

    The type of a term is a code, normalised at its universe (a normal
    type); a term then has a normal form at the normal form of its type. *)
Theorem Normalisation0y_types : Normalisation0y ->
  forall G t A k, nctx0y G -> ~ haspred G -> typ G t A k ->
  exists NA v, nf0y G NA (tsort k) (usort k) /\ tyeq G A NA k /\ nf0y G v NA k /\ tmeq G t v NA k.
Proof.
  intros N G t A k HG Hn Ht.
  pose proof (isty_code _ _ _ (typ_isty _ _ _ _ Ht)) as TA.
  assert (NU : nf0y G (tsort k) (tsort (usort k)) (usort (usort k))).
  { apply nf0y_sort; [destruct k; cbn; auto | destruct k; cbn; auto |].
    apply ty_sort_sort, (typ_wf _ _ _ _ Ht). }
  destruct (N G A (tsort k) (usort k) HG Hn NU TA) as (NA & NNA & EA).
  pose proof (tyeq_decode _ _ _ _ EA) as EA'.
  destruct (N G t NA k HG Hn NNA (ty_conv _ _ _ _ _ Ht EA')) as (v & Nv & Ev).
  exists NA, v. auto.
Qed.

(** ** The D4 obstruction, handled by rigidity

    In [Γ₀ = (R : 𝕋₀, s : ∃(i:𝟏).𝟏)], the [ph0]-neutral code
    [T = unpack s as (i, x) in (𝟏 → R)] is equal to [W = 𝟏 → R]
    ([RDN0Obstr.T_eq]). [T] is not a normal code (it is not rigid); its
    normal form is the head expansion [W]. *)

Lemma var_rigid G x k : typ (erestr :: G) (tvar x) (tsort k) (usort k) -> rigid G (tvar x) k.
Proof.
  intros Tx. destruct (normalise_c (erestr :: G) (tvar x) (tsort k) (usort k) (hp_here G) Tx) as [w Nw].
  exists w. split; [exact Nw |]. refine (nfC_neutral_chead _ _ _ _ _ _ Nw).
  split; [exact Logic.I | intros h; exact h].
Qed.

Theorem T_not_nf0y : ~ nf0y G0 T U0 (kT 1).
Proof.
  intros H. inversion H; subst.
  match goal with R : forall k', U0 = tsort k' -> rigid _ _ _ |- _ => destruct (R _ eq_refl) as (v & Nv & Hv) end.
  pose proof (chead_invariant _ _ _ _ _ nohp_G0 T_eq Logic.I Logic.I Nv) as Hc.
  rewrite Hv in Hc. discriminate.
Qed.

Lemma T_eq_tm : tmeq G0 T W U0 (kT 1).
Proof.
  assert (HG : G0 = G0 \/ G0 = erestr :: G0) by (left; reflexivity).
  apply eq_contracted_adm; [exact (tyT _ HG) | exact (tyW _ HG) | exact T_eq_pc].
Qed.

Theorem W_nf0y : nf0y G0 W U0 (kT 1) /\ tmeq G0 T W U0 (kT 1).
Proof.
  split; [| exact T_eq_tm].
  assert (HG : G0 = G0 \/ G0 = erestr :: G0) by (left; reflexivity).
  pose proof wf_G0 as Hw. pose proof (wf_var _ _ _ Hw (isty_unitT _ Hw)) as Hw1.
  assert (TR : typ (evar tunitT (kT 0) :: G0) (tvar 2) U0 (kT 1)).
  { apply ty_var; [exact Hw1 | unfold G0; lk]. }
  apply nf0y_cpi; [cbn; lia | cbn; lia | | | exact (tyW _ HG)].
  - apply nf0y_cunitT; [cbn; lia | cbn; lia | exact (ty_unitT _ Hw)].
  - apply (nf0y_ne _ (tvar 2) U0 (kT 1)).
    + apply ne0y_var; [exact Hw1 | unfold G0; lk].
    + exact Logic.I.
    + split; [exact Logic.I | left; exists 1; apply tyeq_refl, isty_U0, Hw1].
    + intros k' E. injection E as <-. apply var_rigid. apply ty_wkr. exact TR.
    + exact TR.
Qed.
