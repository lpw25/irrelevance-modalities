# Normalisation of SepTT: design of the logical relation

Theorem 1 of the conservativity plan (`conservative-model.md` §22). It
also settles the paper's open problem: decidability of conversion.

The theory is the deep embedding in `coq/theories/{Syntax,Typing}.v`.
♭ and ♯ are added afterwards (§9).

**Naming.** The system (formerly IGTT) is now Separated Type Theory,
SepTT (`separated-type-theory.md`). Notation in this note is the old one: `¶_c`, `○_c`, `●_c`, `H_c` are now written `¶`, `○`, `●`, `H`; the erased `¶_e`, `○_e`, `●_e`, `H_e` are unchanged.

**Pointer (rule change).** These notes treat Eq-Contracted as a rule. In
the current SepTT (`flat-sharp.md` §2(f)) it is replaced by Eq-Structural
and Eq-Contracted♯ and is only admissible; ∀, inS and Ext-β get
structural premises (under `Γ/♯, ¶P`). Every use of "Eq-Contracted"
below goes through unchanged via its admissibility, but the
mechanisation still has to be ported (`eq_structural`,
`eq_contracted_sharp`).

## 0. What is different from MLTT

The relation follows Abel–Öhman–Vezzosi (POPL'18) and its Coq
mechanisation (Adjedj et al., CPP'24):
- Kripke over well-typed renamings;
- types reducible by weak-head reduction to a canonical form;
- binary relations for types and terms;
- semantic substitutions (validity) for the fundamental lemma.

SepTT adds five things. Each needs a decision.

1. **Equality is decided in the contracted phase.**
   - `Γ ⊢ a ≡ b` iff `Γ,¶c ⊢ a ≡ b` (weakening plus Eq-Contracted).
   - Type equality is decided one phase higher: outside the phase, codes
     are compared at ¶c as terms; under ¶c, they are compared at ¶e
     (Decode-Eq-Erased).
2. **Irrelevance depends on the sort and the phase.**
   - Props are irrelevant at ¶c and above.
   - Ghosts are irrelevant at ¶e.
   - ∀-arguments are irrelevant at ¶c.
3. **Under ¶c all *prop types* are equal**, including `⊤ ≡ ⊥`. So prop
   types lose their shape there, and canonical forms can be
   mismatched, e.g. `⋆ : ⊥`.
4. **Unstable neutrals.** `outS_P b n` is neutral outside P but equals
   `b` under P (Ext-Irr). A neutral can stop being neutral when a phase
   is added, which matters because Kripke extensions can add phases.
5. **More formers:** extension types, ○/●, ∀, H, dummy, sorts and
   cumulativity.

## 1. Phases of a context

`φ(Γ) ∈ {0, c, e}` is the strongest predicate Γ proves (`haspred`; Pe
implies Pc).

| | φ = 0 | φ = c | φ = e |
|---|---|---|---|
| **ε(Γ)**, term-equality phase | c | c | e |
| **τ(Γ)**, type-equality phase | c | e | e |
| **Reducibility of types** is judged at | 0 | e | e |

The last row reflects that under ¶c, Decode-Erased makes types
well-formed (and compared) as codes at ¶e.

`irr(Γ, k)`: terms of sort k are irrelevant in Γ.
- `k = kP` and `φ ≥ c`;
- or `k = kG i` and `φ = e`.

## 2. Reduction

**Phase-indexed weak-head reduction `→_φ`.** It is deterministic.
- **Plain redexes:** β for app, inst, J (on `refl`), H (on
  `refl (box a)`), unbox (on box), letbox (on cbox), outS (on inS),
  fst/snd (on pair), case (on inl/inr).
- **Evaluation contexts:** the scrutinee positions, including
  `H_P (refl □)`.
- **Phase rule:** if P ∈ φ, then `outS_P b x → b` once x is a
  whnf_φ that is not `inS`.

`→_0 ⊆ →_φ`, and `→_φ` only continues where `→_0` stops at an unstable
neutral. So reduction is monotone under phase extension.

**Whnf.** Canonical forms of each former, or neutrals.
- **Neutral at φ:** a variable, or an eliminator applied to a neutral.
- **Always neutral:** `exfalso B a`, for any a.
- **Neutral only when P ∉ φ:** `outS_P b x` with x a non-`inS` whnf.
- **Mismatched eliminations** (`app ⋆ a` when `⋆ : Π A P` under ¶c)
  count as neutral. They only arise at prop types under ¶c, where
  nothing inspects them.

**Typed reduction** is `t →* u`, plus declarative typing of both sides
and `Γ ⊢ t ≡ u`. The β-rules' premises are supplied by whoever builds
the step, which is always the fundamental lemma. So no inversion is
ever needed.

## 3. Kripke worlds

A well-typed renaming `ρ : Δ ⇒ Γ` (`wren`):
- lookups are preserved: `Γ ∋ n : A` implies `Δ ∋ ρ n : A[ρ]`;
- every predicate Γ proves is proved by Δ;
- Δ is well formed.

So `Γ,¶P ⇐ Δ` whenever `ρ : Δ ⇒ Γ` and Δ proves P. Redundant
restrictions are therefore invisible, and Discharge is free. The
renaming lemma for the declarative rules is proved by induction on
derivations.

## 4. The relation

The relation is indexed by levels (by the rank of the kind), via
recursion on the level and an inductive at each level.

**Rank of kinds:** `rank kP = 0` and `rank (kT i) = rank (kG i) = i+1`.
The universe `tsort k` has kind `usort k` of higher rank.

**Judgements:** `[Γ ⊩ A]_k` for types of kind k, with `[Γ ⊩ A ≡ B]`,
`[Γ ⊩ t : A]` and `[Γ ⊩ t ≡ u : A]` indexed by a proof of
`[Γ ⊩ A]`.

**Types.** `A →_{φ_T}* W` (typed), where `φ_T` is 0 if φ(Γ) = 0 and e
otherwise. W is one of:
- `tsort k'` with `rank k' < rank k`;
- Π, ∀, Σ (components reducible under every extension);
- `⊤ / ⊥ / ⊤_rel`;
- `Id k A a b` (A reducible, a and b reducible at A);
- `○_P A`, with A reducible in `Γ,¶P`;
- `●_P A`;
- `{A | P ↪ b}`, with A reducible and b reducible at A in `Γ,¶P`;
- sums;
- a neutral type.

**Under φ ≥ c with k = kP:** no structure, just a well-formed prop
type. All of them are equal (point 3).

**Terms.**
- If `irr(Γ, k)`, the predicate is just typing and all equalities hold.
  This validates Prop-Irr and Ghost-Irr, and covers mismatched
  canonical forms.
- Otherwise, `t →_{φ(Γ)}* w` and w is canonical or reducible-neutral.
- Clauses:
  - **Π, ∀:** Kripke application.
  - **Σ:** projections.
  - **Id:** `refl a`, with the endpoints equal to a at phase τ(Γ).
  - **○:** unbox in `Γ,¶P`.
  - **●:** `cbox a`, or neutral.
  - **{A | P ↪ b}:** `inS a`, with a reducible and `a ≡ b` in `Γ,¶P`;
    or neutral.
  - **Sums:** `inl/inr`, or neutral.
  - **⊤_rel:** η, any term.

**Equality.**
- `[Γ ⊩ t ≡ u : A]` is `[Γ,¶c ⊩ t ≡° u : A]`.
- ≡° is the structural relation, computed with `→_{ε}` reduction.
- So Eq-Contracted holds by definition.
- At ∀, applications are compared at *any* two arguments (∀-Irr).

**Type equality.**
- `[Γ ⊩ A ≡ B]` is structural, componentwise.
- Embedded terms are compared at τ(Γ). This is what Decode-Erased
  needs.

**Neutrals.** A spine predicate `⊩ne`: every eliminator's arguments
are reducible. For an `outS_P b n` head, b is also reducible in
`Γ,¶P`. That is what lets an unstable neutral be re-read at a world
that proves P (point 4).

## 5. Lemmas, in order

1. Irrelevance of reducibility proofs. Uses determinism of `→_φ`.
2. Weakening along wren, including phase increase. Uses the
   monotonicity of reduction from §2 and the `⊩ne` data.
3. Escape: reducible implies well typed and declaratively equal.
4. Reflexivity, symmetry and transitivity.
5. Neutral reflection, from `⊩ne`.
6. Anti-reduction: closure under typed expansion.
7. Conversion: reducible type equality transports reducibility.
8. Cumulativity: lifting the kind preserves reducibility.

## 6. Validity and the fundamental lemma

- **Validity** is reducibility under all reducible substitutions
  `σ : Δ ⊩ Γ`. These map variables to reducible terms, and every
  predicate of Γ to a predicate of Δ.
- One lemma per declarative rule, roughly 160.
- **Discharge:** a valid σ into Δ that proves P is also valid for
  `Γ,¶P`.
- **Eq-Contracted:** by definition of term equality.
- **Decode-Erased:** type equality at φ ≥ c is code equality at ¶e.

## 7. Corollaries

- Weak-head normalisation.
- Injectivity and no-confusion of type formers (outside the phase
  with full shape; under ¶c except for props).
- Canonicity for MLTT types in the empty context.

**Algorithmic conversion.** It is the type-directed comparison of
whnfs:
- at phase ε(Γ) for terms and τ(Γ) for types;
- skipping irrelevant sorts;
- η for Π, Σ, ⊤_rel, ○, extension types and ∀;
- neutral spines compared with ∀-arguments ignored at ¶c.

Proving it complete is a second instantiation of the relation, as in
Abel's generic-typing set-up. Theorem 2 of the conservativity plan
needs that completeness.

## 8. Risks

- **Point 4** (unstable neutrals under phase increase) is new, and the
  ⊩ne design is the proposed fix.
- **Point 3:** mismatched canonical forms under ¶c are claimed to stay
  inside irrelevant positions. Prop-to-relevant eliminations are only
  `exfalso` (always neutral) and `outS` (resolved by the phase rule).
  Ghost-to-relevant at ¶e is likewise only through `outS_Pe`, ∀
  (arguments ignored) and Π with a ghost domain (arguments irrelevant
  at ¶e).
- **Size.** The relation has many formers, three phases and two
  equality flavours.

## 9. ♭ and ♯

Added after the core relation:
- a lock in contexts;
- Kripke worlds become modal renamings;
- reducibility under the lock is reducibility in `Γ^♭`.

## 10. Obstacle: no-confusion fails outside the phase (verified in Coq)

`coq/theories/NConfusion.v` has the example.

**The example.** Take `Γ := x : {𝕋₀ | ¶c ↪ Bool}`, which is a prop-sorted
variable, and `T := outS_c Bool x`.
- T is neutral at phase 0.
- `Γ ⊢ T ≡ Bool : 𝕋₀`, by Ext-Irr under ¶c followed by Eq-Contracted.
- `Γ ⊢ inl ⋆ : T`.

So a neutral type is judgementally equal to a canonical one and has a
canonical inhabitant. The same happens through large elimination:
`case (outS_c true y) {A; B} ≡ A` for `y : {Bool | ¶c ↪ true}`.

**One level up.** Under ¶c, types are compared at ¶e (Decode-Erased),
so `El(outS_e B X) ≡ El(B)` at phase c.

**Why it matters.**
- Abel-style relations need no-confusion: a type that reduces to a
  neutral has only neutral inhabitants, and Π is never equal to a
  neutral.
- Defining type structure by phase-0 reduction is therefore wrong.
- Using the contracted reduct instead hits a different problem: that
  reduct (`b` in `outS_c b x`) is in general typed only under ¶c, so it
  has no phase-0 presentation.

**This is intrinsic to SepTT.** Extension types are useful exactly
because their boundaries are typed only under the phase. With a
boundary typable outside it, `{A | ¶c ↪ b}` is the singleton `{b}`.
Restricting Eq-Contracted at universes is not enough either, because
of large elimination from `outS` of non-universe data.

## 11. Revised design: analyse every type in the top phase

At ¶e nothing is unstable:
- both kinds of `outS` reduce by the phase rule;
- ghosts and props are irrelevant;
- type equality is code equality at ¶e, and no rule imports equations
  from a higher phase.

So no-confusion should hold at ¶e for relevant and ghost codes. Prop
types are structureless there: all of them are equal.

**Layer e (typed, standard).**
- An Abel-style relation for contexts that prove ¶e: types, terms and
  both equalities.
- Ghost and prop elements are trivial.
- Extension and closed-modality elements are trivial, since their
  sorts are prop or ghost.
- `○_P A ≅ A`.
- Results: e-normalisation, e-injectivity and e-conversion
  completeness.

**Layers c and 0 (untyped, hereditary, over e-structures).** For a
phase `p ∈ {0, c}`, define:
- `HN_p(t)` over the e-structure of the type: hereditary
  p-normalisation of t;
- `EQ_c(t, u)`: equality at ¶c, as a structural, untyped comparison
  after `→_c` reduction;
- irrelevance at the right sorts: props at c; nothing at 0, whose
  equality is EQ_c.

The predicates are untyped, so no phase-p presentation of a type is
ever needed. They are invariant under p-type equality, because
p-equality implies e-equality and e-structures are invariant under
e-equality.

The fundamental lemma for p-typed derivations uses validity: semantic
substitutions carry HN_p and e-reducibility.

**Typed corollaries.**
- **Subject reduction at c** comes from e-injectivity: `Π A₁ A₂ ≡_c
  Π B₁ B₂` means the codes are e-equal, so `A₁ ≡_e B₁`, which is type
  equality at c.
- **Subject reduction at 0** needs injectivity of *code* equality at
  c, from EQ_c's escape into an algorithmic code comparison at ¶c.
  That comparison is clean: `outS_c` is resolved, `outS_e` stays
  neutral, and codes are never collapsed at ¶c.

## 12. Order of work, revised

1. **Layer e.** A typed relation with the formers relevant at ¶e
   (universes, Π, Σ, Id/J/H, sums, ⊤_rel, ○, ∀), plus structureless
   prop types and trivial ghost and prop elements. Then its validity
   and fundamental lemma for phase-e derivations.
2. **Layer c.** HN_c and EQ_c over e-structures, with the fundamental
   lemma for phase-c derivations.
3. **Layer 0.** HN_0, with the fundamental lemma for phase-0
   derivations.
4. **Escape.** Algorithmic conversion at ¶c and ¶e; injectivity;
   subject reduction.
5. Conservativity: Theorems 2 and 3.

## 13. Recorded sorts (found while proving layer e in Coq)

The Coq presentation records the sort of a judgement's type, and lifts it
(`ty_liftT`, `ty_liftG`). The paper records no sort. Nothing lowers a
recorded sort. So an element recorded above its type's own sort can never
be eliminated:
- `x : 𝕋₀` declared at sort `𝕋₅` cannot be decoded;
- `f : Π A B` at a lifted sort cannot be applied (`ty_app` asks for
  `kpi kA kB`);
- `∀` was worse: its own sort `kpi (kG i) kB` depended on a domain level
  `i` that the syntax did not record. See below.

Neutral reflection fails for such variables if the relation demands
eliminations at every sort. Two fixes were possible:
1. add sort-lowering rules to Typing.v, sound in the model, since the
   model reads only the sort's class;
2. ask for eliminations only where they are well typed.

(1) changes the rules of SepTT's Coq presentation, so this development
takes (2). SepTT is unchanged.

**What the relation now asks:**
- **Universes:** an element is a reducible type only at the universe's
  own sort (`k = usort k'`). At every sort it has an untyped normal form.
- **`○_P A₀`:** `unbox` only at `A₀`'s own sort (`k = kA`), which `topen`
  records.
- **Π and ∀:** application at `a` is required to be reducible when
  `elimOk` holds. `elimOk` says every element of the type at this sort can
  be applied to `a`, congruently.
  - The condition does not mention the element, so transitivity survives.
  - It is stable under renaming and invariant under conversion.
  - At the type's own sort it follows from `ty_app` and `ty_inst`.
- **Σ:** the same, with `projOk`. The second projection is asked for only
  where the first is reducible, so that conversion can relate the
  codomains.

**Proved in Coq, no admits.** Layer e has:
- irrelevance, weakening, reflexivity;
- symmetry, transitivity and conversion (one induction);
- neutral reflection;
- anti-reduction for types and terms;
- level independence (`rank k ≤ l` suffices);
- cumulativity along the sort order.

**∀ now records its domain level.** The syntax is `tfall i kB A B`, as
`tpi kA kB A B` records `kA`. Without it, ∀ formation fails in the
fundamental lemma. An argument typed at a higher ghost level `kG j` must
make the codomain reducible, but the codomain's validity only covers the
level it was formed at.
- `ghostDom` is now typing at exactly `kG i`.
- Two derivations of the same ∀ type share `i`, since it is in the term.
- `∀ᵢ` and `∀ⱼ` are distinct types, exactly like Π at different `kA`.
- The translation ignores `i`, so soundness is unchanged.
- `tLam` and `tinst` stay unannotated, like `tlam` and `tapp`.

## 14. Fundamental lemma, layer e (Coq)

`NFund*.v` prove a validity lemma for each typing rule. The theorem
`fundamental` in `NFundMain.v` assembles them by mutual induction.

Changes found to be necessary along the way:
- **∀ records its domain level** (§13).
- **Canonical forms carry the pack's own sort.** In `idPack` and
  `sumPack`, the refl and injection annotations are pinned:
  `trefl kA x`, `tinl kA a`. Reducible type equality already pins the
  sort, and without this the β-steps of `J` and `case` cannot be typed:
  that would need inverting the typing of `trefl` and `tinl`. This changes
  the relation only.
- **Irrelevant eliminators reduce uniformly where their predicate holds.**
  At a phase where `P` holds:
  - `tH P (trefl k x)` reduces to `trefl k (tunbox P x)`;
  - `toutS P b x` reduces to `b`.

  This is whatever the shape of `x`. The β-rules for `tbox` and `tinS`
  apply only where `P` fails. Both reductions are conversions of SepTT, and
  their reducts are typable without inverting the typing of `tbox` and
  `tinS`. This changes the reduction relation (`NRed.v`) only.
- **Types are codes under `Pe`** (`NCode.v`): `isty G A k` gives
  `typ (Pe, G) A (tsort k)`, and likewise for type equality. So valid
  types are valid codes (`VTyEq_code`), and type formers can be treated
  through their codes.

## 15. H records its left endpoint (found while designing layer 0)

**The problem.** With the old reduction, phase-0 weak-head reduction does
not terminate on some well-typed terms.
- Under ¶c all prop types are equal, so `Ω := (λx:⊤. x x)(λx:⊤. x x)`
  has type `⊤`, and also type `{○_c A | c ↪ box a}`, which is a prop.
- So `z := outS_c (box a) Ω : ○_c A` under ¶c, with `z ≡ box a`.
- Then `t := H_c (H_c (refl (box_c z))) : Id A a a` at phase 0, for any
  phase-0 `a : A`.
- Old reduction at phase 0: the inner H-β gives `refl z`. The outer `H`
  then reduces `z`, and `outS_c` (stuck outside ¶c) reduces `Ω` forever.

The culprit is H-β outside its phase. `H_P (refl (box x)) → refl x`
moves `x` out of a box, but `x` is in general typed only under ¶P.
Declaratively, H-β asks for `a` typed in the current context. No other
rule moves a ¶P-only subterm into a position where it is reduced.

**The fix.** `tH P k a e` records the sort `k` and the left endpoint `a`
of its type `Id_A(a, b)`, as `J` records its endpoints.
- Reduction: `H_P a (refl x) → refl a` at every phase, whatever `x`.
  Typed because `a` is, and correct because `refl x`'s type forces
  `x ≡ box a`, so `H(refl x) ≡ H(refl (box a)) ≡ refl a` (H-β).
- `H` on a neutral is neutral. The phase-dependent rules for `H` are gone.
- Congruence for `H` compares the endpoints too.
- Like ∀'s domain level, the translation ignores the annotation, so
  soundness is unchanged. Layer e needed only its `H` cases redone.

The same example shows that phase-0 terms can contain non-terminating
subterms in irrelevant positions (the argument of `refl`, or a proof
under ¶c). So normalisation is weak-head, hereditary in relevant
positions; strong normalisation fails.

## 16. Layers 0 and c: design

**Layer 0 (normalisation at phase 0).** A unary predicate, untyped in
the terms.
- Contexts and Kripke worlds have exactly phase 0. Premises under ¶P are
  never needed: phase-0 reduction does not enter boxes, `inS`-boundaries
  or `outS`-boundaries.
- A type's structure is its **e-structure**: phase-0 type equality is
  ¶c-equality of codes, which implies ¶e-equality, and layer e gives
  canonical forms there. So `outS_c 𝟚 x` is a sum, which is right: its
  phase-0 elements are `inl`, `inr` or neutral.
- Clauses: `t →₀* w`, a whnf; at Π, ∀, Σ, sums, `○` and extension
  types, the components hereditarily. At `Id`, `refl x` places no
  condition on `x`. Neutrals are arbitrary.
- Validity: substitutions typed under ¶e (so types have e-structure)
  and satisfying the predicate. Type equality is handled by layer e.

**Layer c.** A binary typed relation, as at layer e, with:
- term reduction `→_c`, and props irrelevant (ghosts are relevant);
- types e-structured: typed `→_e` reduction is valid at a ¶c-context,
  through Decode-Erased;
- the ∀ domain is a reducibility family like Π's, with irrelevant
  arguments;
- `Id` endpoints and types compared at ¶e, declaratively;
- `○_e`, and extension types with `P = e`: η through `unbox`/`outS`
  where available, otherwise compared at ¶e.

Its role is completeness: ¶c-equal terms have structurally equal
c-normal forms. Phase-0 term equality is ¶c-equality (Eq-Contracted), and
phase-0 type equality is ¶c-equality of codes, so layer c (with code
structure in universes) also decides phase 0.

## 17. The generic relation in Coq (status)

`NLRg*.v` define and develop one relation `LRg ph fi` for layers 0
(`ph0`, `fi = False`) and c (`phc`, `fi = True`): types e-structured
(typed `→e` reduction), terms reduced at `ph`, only props irrelevant, Id
endpoints typed and compared declaratively, `○_P` asks `unbox` only where
`P` holds at `ph`, `●_P` has `cbox`/neutral structure, and `{A | P ↪ b}`
asks η through `outS` (at every world and every boundary equal to `b`)
only where `P` does not hold at `ph` (where it holds, `outS` reduces to
its boundary whatever its argument).

- *Packability* (`NLRgPack`): every layer-e derivation gives a generic
  one at every world, and the generic pack accepts every equal type.
  This uses layer e's inversion lemmas (`NEInv`: type formers injective
  and distinct up to `→e`) and needs layer e's `∀` to record that its
  domain is reducible (added as a premise; elements still unconstrained).
- With packability, anti-reduction, reflection of neutrals, symmetry,
  transitivity, conversion, weakening, level independence and
  cumulativity hold at every level (`NLRgSum`).

Layer 0's fundamental lemma covers typing derivations at contexts
without `¶` (premises under `¶P` are not needed at phase 0). Validity
asks only the structural, phase-0 content: substitutions are typed and
equal at `¶e` by layer e, and the packs of their types come from
packability.

## 18. Layer 0 needs relevant props, structured by layer c

`{A | c ↪ b}` has sort `kpred Pc _ = kP`: it is a prop. Yet `outS_c b x :
A` is relevant, and phase-0 reduction inspects `x` (`outS_c b (inS_c a)
→₀ a`). Relevant data flows through prop terms: `x` may be `f y` with
`f : Π(y:Y). {A | c ↪ b}`, itself a prop. So layer 0 cannot treat props
as irrelevant; it needs hereditary phase-0 normalisation at prop types,
with their structure (Π, Σ, ext, ... into props).

That structure cannot come from layer e: at `¶e` (and for *types* under
`¶c`) all prop types are equal. At phase 0, types are compared as codes
at `¶c`, and prop codes are ghost terms of `U_P`, relevant at `¶c`. So
the structure of prop types at phase 0 is the c-structure of their codes:
- layer c must record, for codes in ghost universes, that `¶c`-equal
  codes c-reduce to the same head with `¶c`-equal components ("code
  c-structure in universes");
- layer 0's relation takes relevant types' structure from layer e (as
  now) and prop types' structure from layer c's codes.

Order: layer e (done) → layer c (with code structure) → layer 0. The
layer-0 files so far (`N0*.v`) treat props as irrelevant; their lemmas
are true but the fundamental lemma cannot be closed (`outS_c`) until
props are structured.

## 19. Ways forward from §18

(a) **Code relation (no change to SepTT).** Layer c's completeness
(needed for decidability anyway) must compare codes structurally at
phase c: `¶c`-equal codes c-reduce to the same head with `¶c`-equal
components. The generic universe pack only records normal forms and
compares the decoded types at `¶e`, which is too coarse (all prop codes
are equal at `¶e`). So:
- replace the universe's element relation by a *code relation*: codes
  reduced at phase c, related head by head, Kripke at binders, lower
  universes at universe codes; its packs come from validity (the
  fundamental lemma for code formation), not from packability;
- layer 0 then lives at `¶`-free contexts: relevant types e-structured
  as now, prop types structured by the c-normal forms of their codes and
  compared through the code relation; validity covers prop-type
  formation as well as typing.

(b) **Change SepTT.** Give `{A | c ↪ b}` a ghost sort (like
`{A | e ↪ b}`), so that no prop carries relevant data at phase 0. Then
layer 0 is the generic relation as it stands. But `{Id A a b | c ↪
refl}` as an SProp-valued equality is part of the paper's design.

## 20. Resolution of §18: normalise at phase c

When relevant information comes out of an irrelevant type, it is already
in the type: `outS_c b x ≡ b` at phase 0, since phase-0 term equality is
`¶c`-equality (Eq-Contracted from Ext-Irr). So normalisation may use
phase-c reduction, where `outS_c b x → b` whatever `x` is; no prop is
then ever inspected, and props stay irrelevant.

So layer 0 becomes the typing part of layer c: the generic relation at
`phc` (relevant `∀` arguments for now), with a fundamental lemma for
typing derivations at contexts without `¶e`. Premises under `¶c` are now
in scope (`box_c`, `unbox_c`, `H_e`, discharge of `¶c`), and those under
`¶e` are still never needed: `○_e` and `{A | e ↪ b}` ask nothing under
`¶e` at phase c. The files `NC*.v` (formerly `N0*.v`) carry over
unchanged. Completeness (equalities, irrelevant `∀` arguments) is the
next step of layer c.

## 21. Normalisation at phase c (Coq, done)

`NCMain.v` proves the fundamental lemma of the generic relation at phase
c (relevant `∀` arguments) for every typing derivation at a context
without `¶e`:

    fundamental_c : typ G t A k -> nope G -> VT G t A k

and its corollary

    normalisation_c : typ G t A k -> nope G -> notP k -> hasnfg phc t

(every such term of relevant or ghost sort has a weak-head normal form
under phase-c reduction; `Print Assumptions` reports no axioms). The
substitutions are instantiated at `¶e, Γ` with the identity renaming:
variables are neutral and reflected, and the declarative side facts come
from layer e.

Case by case (`NC*.v`):

- Codes are canonical (`v_codeform`); cumulativity and lifting move packs
  up a level.
- `Π`, `∀`, `Σ`: packs built from canonical component packs given by
  packability (`C0`), eliminations by the Kripke clauses.
- Sums, `J`, `H`, `letbox_e`: the scrutinee's pack gives a reduct that is
  an introduction (β-step, then the branch's validity at the extended
  substitution, converted along a layer-e type equality) or neutral (the
  eliminator is neutral and is reflected). Each eliminator is handled one
  substitution at a time (`case_side_*`, `J_side_*`, `H_side_*`,
  `lb_side_*`) and the two sides are joined by anti-reduction. `H` is
  typed on the right at the left-hand domain, since `tH` carries no type.
- `○_c`: `unbox_c` from the open pack; `○_e`: the pack asks nothing under
  `¶e` at phase c, so `box_e` needs only its typing (`v_box_e`), and
  `unbox_e`/`dummy` cannot occur without `¶e`.
- `outS_c` reduces to its boundary; `outS_e` uses the join lemma (on
  `inS`) or reflection (otherwise).
- `letbox_c`, `∗`, and everything at sort `P` are irrelevant.

`NConfusion.v` keeps its phase-0 statement: `outS_c Bool x` is neutral at
phase 0 (not at phase c) yet has a canonical inhabitant.

Next: completeness of layer c (equalities, irrelevant `∀` arguments),
then algorithmic conversion (#29) and conservativity (#24).

## 22. Next: completeness and decidability (design sketch)

What §21 gives: weak-head normalisation of every typed term (layer e at
contexts with `¶e`, phase c without). What remains of Theorem 1:
injectivity of type formers at phase 0 and decidability of conversion.

**Neutral clauses must become algorithmic.** The relation's equality
for neutrals (the `ne` pack, the neutral alternatives of sums, `Id`,
`●`, and neutral types in `pEq`) is currently "both neutral and
declaratively equal". Completeness of an algorithm needs "algorithmically
convertible" there instead, as in Abel–Öhman–Vezzosi: then escape
(related ⇒ algorithmically convertible, η-expanding at `Π`, `∀`, `Σ`,
`○`, extension types) and reflection (algorithmically convertible
neutrals ⇒ related) are proved together by induction on the relation.

**Which phase compares what.**
- Types are compared at phase e (Decode-Eq-Erased), codes at the phase
  of the judgement.
- At `¶e` both props and ghosts are irrelevant (`prop_irr` needs `¶c`,
  `ghost_irr` needs `¶e`). So the phase-e relation used for completeness
  must treat ghost sorts as irrelevant, unlike the current generic
  relation at `phe` (which keeps ghosts relevant, harmlessly for
  normalisation).
- At phase c, props and `∀` arguments are irrelevant (`fi = True`),
  `outS_c` reduces to its boundary, and the contents of `○_e` and of
  `{A | e ↪ b}` are compared by the phase-e algorithm under `¶e`. So
  the phase-c pack for `○_e` should ask for phase-e relatedness of the
  `unbox_e`s rather than nothing.
- Phase 0 = phase c (`eq_contracted`, `eq_wkr`).

**Fundamental lemma for equality.** With the algorithmic clauses, the
phase-c fundamental lemma is extended to `tyeq`/`tmeq` derivations at
contexts without `¶e` (motive `nope G -> …`, as for typing), and the
phase-e one likewise for all contexts. `ty_Lam`'s `¶c`-premise then
validates the `fi = True` clause of `∀`.

**Then.** Soundness of the algorithm (algorithmic ⇒ declarative, by
subject reduction from layer e), termination from normalisation, hence
decidability; injectivity at phase 0 from the structural type clauses.

## 23. Sort lowering (done) and the decidability plan

**Lowering.** Elements recorded at a lifted sort could not be eliminated,
so η failed for them and an algorithm would have had to track minimal
sorts. With the user's agreement SepTT's mechanisation gained
`ty_lowerT/G`, `eq_lowerT/G` (lower the recorded sort where the type has
the lower sort); sound because the translation's element types depend
only on the class of the sort. The relations drop the guards that
restricted `unbox`, decoding and `outS` to the type's own sort, and
cumulativity now reflects back down (`LRl_cumul_rev`,
`LRl_cumul_rev_g`), which validates lowering in layer e and at phase c.

**Decidability via normal forms.** Plan for each phase:
- a typed normal-form judgement `nf G t A k v` (η-long, irrelevant
  positions erased, types compared at phase e), with neutral normal forms
  `nfne G n v T k` that infer `T`;
- determinism (`nf G t A k` is functional; uses `red_det`, `lookup`
  functional, inferred types functional);
- invariance under *conversion renamings* (variables land at equal
  types), giving renaming, context conversion and type conversion at once;
- soundness: equal normal forms ⇒ equal terms;
- the relation's neutral clauses ask for a common neutral normal form;
  escape (related ⇒ common normal form) and reflection by induction;
- completeness from the fundamental lemma; then decidability by
  comparing normal forms syntactically.

**Phase c needs more.** Soundness at a context without `¶e` needs typed
reductions there, but the phase-c relation lives at `¶e` contexts. So the
phase-c relation has to move to `¶c` contexts: type facts come from
layer e at `¶e, Γ` via Decode-Eq-Erased; term facts need a syntactic
substitution lemma and functionality (only renaming exists now). Phase e
is self-contained and comes first.

## 24. Normal forms at phase e (Coq, metatheory done)

Files `NNfE` (judgement), `NNfEDet` (uniqueness), `NNfEAux`
(inversion of whnf types at `¶e`, `tyeqc`, typing of normal forms),
`NNfERen` (invariance under conversion renamings), `NNfESound`
(soundness). All closed.

**Inferred types are syntactic.** `nfneE G n v T kn` infers `T` as a
function of `n` (and of whnfs of earlier inferred types), so
determinism is plain syntactic uniqueness. The one place the syntax
does not give the type is `H`: `tH P k a e` does not record `A` or the
right endpoint `b`. Its inferred type is read off the inferred type of
`e`: if that reduces to `Id X x y` with `X ⟶ ○_P A₁`, it is
`Id A₁ a (unbox y)`. At sort `ℙ` the type component `X` need not reduce
to a `○` (all prop types are equal under `¶e`, since their codes are
ghosts), so a separate rule `nfneE_HP` infers `Id X a (unbox y)`.

**Levels.** An inferred type and the type a neutral is used at can sit at
different (relevant) levels. Type equality is never lowered: rules
record `tyeqc G T A` (equal at *some* relevant level, an equivalence
since levels can be raised) and terms move between the two by lifting,
converting and lowering the element sort. Heads of relevant eliminations
record that their inferred sort is relevant (`rel kn`), which is what
the layer-e injectivity lemmas need.

**Substitution at `¶e`.** Soundness needs functionality of
substitution (`inst1`, `sinlI`, `reflinst`, `inst3`); it comes from the
layer-e fundamental lemma at related substitutions (`VSubEq`), not from
a syntactic lemma. Canonical forms (`tinl k₁ a : Σ k₀ …` forces
`k₁ = k₀`, `refl`'s endpoints) come from the layer-e packs.

**Next.** Completeness: the layer-e neutral clauses (neutral types,
neutral alternatives of sums and `Id`) must carry neutral normal forms;
escape and reflection then become mutual. After that, decidability: a
fuel-indexed normaliser mirroring `nfE` (its rule choice depends only on
computable data: sort class, whnfs, syntax), complete for `nfE` by
determinism; deciding `tmeq` by searching the fuel
(`constructive_indefinite_ground_description_nat`) and comparing normal
forms with decidable equality of terms.

## 25. Completeness and decidability at phase e (Coq)

**Second pass.** The layer-e relation is copied (`MLRe`, files `M*`)
with neutral clauses carrying normal forms: a neutral type carries a
code normal form (`nfcE`), equal neutral types a common one
(`nfTyEq`), and neutral elements (of neutral types, and the neutral
alternatives of sums and `Id`) carry `neNf`/`neNf2` (a neutral normal
form whose inferred type is `tyeqc` to the type). The pass-2 properties
use the pass-1 metatheory of §24: uniqueness for transitivity, renaming
for weakening, injectivity for the heads of eliminations (`MNfHead`).

**∀ domains.** In pass 1 the domain of `∀` is the irrelevant
`ghostDom`, whose type equality is only declarative. That is not
enough to give two equal `∀` types domains with a common normal form, so
pass 2 uses `ghostDom2`: elements still irrelevant, but domains compared
through the domain's own recorded relation (`PF`).

**Reflection and escape** (`MLReReflect`) are proved together
(`Esc2`): reflecting a neutral function needs normal forms of its
arguments (escape at the domain), and escaping a function needs the
bound variable reflected (with its `nfneE_var` normal form). Escape
gives normal forms of terms, common normal forms of related terms, and
of types (`TyNf`, as whnf + `nfcE`) and related types.

**Fundamental lemma.** The pass-2 fundamental lemma supplies the
normal forms of neutral eliminations: variables, `exfalso`, `case`
(motive and branches from validity under the binder), `J` and `H`
(`neNf2_H`: the inferred type of `H` comes from inverting the proof's
inferred identity type).

**Completeness** (`MComplete`): at `¶e`, well-typed terms have normal
forms (`normalise_e`), equal terms a common one (`complete_e`), equal
types a common code normal form, and `tmeq` is identity of normal forms
(`conv_iff_nf_e`). All closed under the global context.

**Decidability** (`MDecide`): `step` computes weak-head reduction
(deterministic), `wh` iterates it with fuel; `nf`/`nfc`/`nfne` mirror
`nfE`. Only completeness of the normaliser (every derivation is
computed for large fuel) and fuel monotonicity are needed — no
soundness of the algorithm: the search
(`constructive_indefinite_ground_description_nat`) finds some fuel with
a result, monotonicity plus completeness identify it with the unique
normal form. `tmeq_dec_e` and `tyeq_dec_e` decide conversion in
contexts where `¶e` holds.

## 26. Generalised Id-β and H-β (SepTT change, done)

At a context without `¶e`, types are compared under `¶e`
(Decode-Eq-Erased), so `refl x : Id A a b` is well typed whenever
`x`, `a`, `b` agree under `¶e`. The old rules computed `J` only on
`refl a : Id A a a` and `H` only on `refl (box a)`, so at phase c a
canonical scrutinee could leave `J`/`H` stuck: weak-head reduction
(`r_Jbeta`, `r_Hbeta`, which ignore the argument of `refl`) was not
sound for declarative equality there.

New rules (`Typing.v`, user-approved change to SepTT):

- `J_beta_refl`: `J B d a b (refl x) ≡ d[a] : B[a, b, refl x]` given
  the usual premises, `refl x : Id A a b` and `¶e ⊢ a ≡ b : A`.
- `H_beta_refl`: `H_P a (refl x) ≡ refl a : Id A a b` given
  `a : A`, `H_P a (refl x) : Id A a b` and `refl a : Id A a b`.
  (Superseded 10 Dec 2026: H is now structural path induction, and its
  single `H_beta` computes on any well-typed `refl x`; see
  `notes/h-induction.md` §5 and `SoundH.s_H_beta`.)

Integration:

- model soundness (`SoundCongJ.s_J_beta_refl`, `SoundId.s_H_beta_refl`):
  the interpretations of `refl` ignore the argument; the contracted `J`
  reads only the erased components of `b` and the path, so the
  congruence proof is reused with those hypotheses weakened
  (`PtmeqE`, `sr_cong_J_gen`), and conversion needs only the erased
  type equation (`Sound.s_eq_convE`);
- renaming (`NRen`, `NRenC`), and the layer-e fundamental lemmas of
  both passes (`f_J_beta_refl`, `f_H_beta_refl` in `NFundId`/`MFundId`):
  anti-reduction along `r_Jbeta`/`r_Hbeta`, with the pack for
  `B[a, a, refl a]` transported to `B[a, b, refl x]` through validity
  of the motive at the related substitution (`a ~ b` from the `¶e`
  premise, `refl a ~ refl x` from the validity of `refl x`).

Paper: H-β generalised, new rule Id-β-Erased, and a paragraph
"Computation on reflexivity".

## 27. `cong_outS` with equal boundaries (mechanisation fix, done)

`cong_outS` required the same boundary on both sides. Since the boundary
of `outS_P b a` is an annotation and `outS_e` is neutral at phase c,
`(outS_e b x)[s]` and `(outS_e b x)[s']` for related `s ~ s'` were not
provably equal at a context without `¶e`: substitution was not
functional, and no phase-c logical relation over related substitutions
could validate `ty_outS`. (At `¶e` contexts Ext-Irr hid this.) The
paper's congruence rules are implicit, one per former in all arguments,
so the Coq rule now reads

    a ≡ a' : {A | P ↪ b}    ¶P ⊢ b ≡ b' : A    A type
    ------------------------------------------------
    outS_P b a ≡ outS_P b' a' : A

Model soundness (`SoundMod.s_cong_outS`): the erased component of
`outS` is that of the boundary; the contracted one is that of the
boundary for `c` (equal by the premise at phase 1) and of the argument
for `e` (its type converts along `Ec b ≡ Ec b'`). Layer e
(`f_cong_outS`, both passes) needed only the new premise.

## 28. Phase c: completeness and decidability (design)

Every context either proves `¶e` (decided by §25) or has no `¶e`
(`nope`). For `nope G`, `G ⊢ a ≡ b` iff `G, ¶c ⊢ a ≡ b` (weakening and
Eq-Contracted), and type equality is code equality under `¶e`
(Decode-Eq-Erased, decided by §25). So what remains is term equality at
`¶c`-contexts without `¶e`.

**Worlds** of the new relation are contexts with `¶c` (they may also
have `¶e`); declarative facts are stated *at the world*, so soundness of
normal forms gives equality at `G, ¶c`, then at `G`. Every world being
`¶c` validates Eq-Contracted's premise directly. Types are still
analysed by phase-e reduction; type facts at a world come from layer e
at `world, ¶e` (`decode_erased` needs `¶c`, which worlds have).

**Normal forms `nfC`** (phase c): props (sort `ℙ`, which includes
`●_c` and `{A | c ↪ b}`) erased; ghosts relevant; η for Π, ∀, Σ, unit,
`○_P`, `{A | e ↪ b}`; data (sums, `Id`, `●_e`, neutral types) by
weak-head normalisation. Differences from `nfE`:
- `refl x` keeps `nfC x` (refl's argument is relevant at phase c: there
  is no rule identifying `refl a` and `refl b` for `a ≢c b`);
- ∀ application erases its argument (∀-Irr);
- `○_c`: `nfC (unbox_c t)`; `○_e`: `nfE` at `¶e` of `unbox_e t`;
- `{A | e ↪ b}`: `nfC (outS_e b t)`; neutral `outS_e` erases the
  boundary (determined by the type; congruence §27);
- type annotations (motives of `case`, `J`, `letbox`, `exfalso`) by
  `nfE` at `¶e`; codes in universes compared at phase c (`nfcC`), their
  `¶P`-parts (`○_P A`, boundaries) at phase P;
- neutral eliminators: var, app, inst, fst, snd, case, J, H, unbox_c,
  exfalso, letbox_e, outS_e. Inferred sorts may be ghost; inferred and
  used types are equal at some level of the same class.

**Relation**: as `NLRg` at `phc` with `fi = True`, but worlds with `¶c`,
neutral clauses carrying `nfC`, the universe pack = declarative + common
`nfcC` (types themselves get packs by packability from layer e), `Id`
endpoints and ext boundaries compared at `world, ¶e`, `○_e` purely
declarative (its normal forms come from §25 completeness).

**Fundamental lemma** for typing and equality derivations at `nope`
contexts, with substitutions into worlds.

**Status (normal forms).** `CNf` defines `nfC`/`nfcC`/`nfneC`;
`CNfDet` (uniqueness), `CNfRen` (invariance under conversion renamings,
hence under type conversion and context conversion) and `CNfSoundMain`
(`nfC_sound`: equal normal forms give judgemental equality at any
`¶c`-context) are done. Two details of the definition turned out to be
forced by soundness:
- the neutral `outS_e b n` records that its boundary `b` agrees under
  `¶e` with the boundary of the inferred type of `n` (otherwise two
  neutrals with different boundary annotations could not be related by
  the congruence of §27); reflection supplies this from `T ≡ {A | e ↪ b}`;
- code normal forms record that the former's sort fits the universe
  (`kle (kpi kA kB) k'`, and `sumsort` for sums): layer e treats types of
  sort `ℙ` opaquely, so for the universe `𝒰_ℙ` this cannot be recovered by
  inversion. The fundamental lemma supplies it from the formation rule
  and cumulativity.
`letbox_e` is the one neutral whose inferred sort is not determined by
its normal form (the motive level is not in the syntax): soundness
compares inferred sorts by class and works at the larger level, using
lifting of normal forms (`nfC_up`) and of phase-e code normal forms.

## 29. Phase c: the logical relation `LRC` (design as implemented)

Worlds are contexts with `¶c` (`wf`, `haspred Pc`); families of packs are
indexed by **conversion renamings** `wrenc D r G` (not just weakenings):
the η-clause of `{A | e ↪ b}` in `nfC` quantifies over them, and closure
of the relation under `wrenc` needs every family to be indexed the same
way. Judgements in packs are stated at the world; equal elements carry
the typings of both sides (at `¶c` there is no presupposition lemma
for term equality). Types are analysed by `redTy` (phase e), terms by
`redTmC` (phase c).

Packs (`notP k` throughout; sort `ℙ` gets `propPack`):
- `𝒰_{k'}`: typed, an `nfC` normal form (common one for equal codes),
  and a pack of the lower level for the element as a type;
- neutral types, sums, `Id`, `●_e`: elements reduce (phase c) to a
  canonical form or to a neutral with an `nfneC` normal form whose
  inferred type is equal to the type at some level of the class
  (`neNfC`); equal neutrals have a common normal form (`neNfC2`);
- `Id kA A₀ a b`: canonical elements `refl_{kA} x` with `x` in the pack
  of `A₀`; the endpoints are only typed at `world, ¶e` and compared there
  (`refl`'s typing gives `a ≡ x ≡ b` under `¶e`);
- `Π`, `Σ`: Kripke over `wrenc`, with `elimOk`/`projOk` as in layer e;
  `∀`: domain elements only typed, applications related for any two
  arguments (∀-Irr) — *superseded* (§31): the domain must be a family
  of reducibility packs, as for `Π`;
- `○_c A₀`: `unbox_c` in the pack of `A₀` (a type at the world by
  discharge); `○_e A₀`: purely declarative (`A₀` is a type only under
  `¶e`; normal forms come from phase-e completeness at `world, ¶e`);
- `{A₀ | e ↪ b}` (ghost sort): for every `wrenc` world and boundaries
  `b₁, b₂ ≡ b` under `¶e`, `outS_e b₁ t` and `outS_e b₂ t` are related in
  the pack of `A₀` there; this makes the normal form of `outS` uniform
  in the boundary, as `nfC_ext` asks.
`●_c` and `{A | c ↪ b}` have sort `ℙ`.

Escape (`pTm`/`pTmEq` ⇒ `nfC`, common for equal elements) and
reflection (neutrals with `nfneC` normal forms are in every pack) are
proved together by induction on packs, as in `MLReReflect`.

## 30. Phase c: packability forces weakening-Kripke packs (redesign of §28/§29)

**Obstacle.** A type at a `¶c`-world may be known only through `¶e`
(Decode-Erased), and some phase-c neutrals are not phase-e neutral
(`outS_e b n ⟶ b` at phase e). E.g. for `x : {𝒰 | e ↪ b}`, `outS_e b x`
is a code whose type structure is that of `b`. So the relation must give
a pack to *every* type at every world (**packability**), and the only
source of type structure is layer e: packs are built by induction on the
layer-e derivation of the type at `world, ¶e`. That induction follows
layer e's Kripke structure, over weakenings (`wren`): the codomain of `Π`
at an argument `a` of a world `D` is a subderivation only if `(¶e, D)` is
a weakening of `(¶e, Γ)`. Families indexed by conversion renamings
(`wrenc`, §29) are not reachable this way, and a weakening-indexed family
cannot be transported along a conversion renaming.

**Why §29 used `wrenc`.** Only for `{A | e ↪ b}`: the η-premise of
`nfC_ext` quantified over conversion renamings and boundaries, to make
normal forms invariant under conversion although `outS_e` carries its
boundary.

**Redesign (implemented).**
- The η-premise of `nfC_ext` is *world-local*: for every `b'` with
  `b ≡ b'` under `¶e` (at the same context), `nfC (outS_e b' t) A₀ vo`.
  This is invariant under conversion of the type and of the context
  (`convc`: identity conversion renamings in both directions), which is
  all that soundness needs (`nfC_conv`, `nfC_ctx`). Invariance under
  weakening is *not* claimed: a boundary at a weakened world need not be
  a renaming of one at the original world.
- The relation `LRC` is Kripke over weakenings (`wren`), as layer e.
  Normal-form data in packs is asked at every weakening (`neNfC`,
  `neNfC2`, `nfK`, `nfK2`), so that weakening of packs is composition of
  weakenings and needs no renaming of normal forms.
- Universes carry no type packs and no levels: `uPackC` elements are
  typed codes with normal forms at every weakening. The type structure of
  a code comes from packability. Pack equality is complete for
  declarative type equality (`LRC A P → A ≡ B → pEq P B`, by injectivity
  through layer e), which gives Decode-congruence.
- **Packability** (done, `CLRPack.v`): for every layer-e derivation of
  `A` at `(¶e, Γ)` and every weakening `D` of `Γ`, `ren r A` has an `LRC`
  pack at `D`. Induction on the layer-e derivation; codomain arguments are
  in layer-e packs by layer-e validity (`LRl_typ_in`); `p`-components by
  completeness of pack equality (`LRC_pEq_complete`). Hence every type at
  a `¶c`-world has a pack (`packability`).
- Also done: weakening (`CLRWk`), symmetry/transitivity/conversion
  (`CLRConv`), reflection of neutrals and escape to normal forms
  (`CLRReflect`), anti-reduction (`CLRAnti`), inversion of packs (`CInv`).

## 31. Phase c: validity and the fundamental lemma (done)

`VTmEqC Γ t u A k` holds vacuously when `Γ` proves `¶e`; otherwise every
pair of reducibly equal substitutions `σ, σ'` into a `¶c`-world `Δ`
(`VSubEqC`, one `LRC` pack per variable) gives `t[σ] ≡ u[σ']` in a pack
of `A[σ]`. Contexts proving `¶e` must be excluded: there the equations
include irrelevance rules (`ghost_irr`, `ext_irr` at `¶e`, …) that
phase-c normal forms do not respect; such judgements are decided by
layer e. Type judgements need no induction hypothesis: substituted types
are well formed and equal by layer e (`VSubEqC_e`, the bridge to layer-e
validity at `(¶e, Δ)`) and have packs by packability. Premises in a
context `¶e, Γ` (boxes, endpoints of `Id`, boundaries of extension types)
are likewise handled by layer e.

**∀ needs a reducible domain.** With a domain whose elements are only
typed (`ghostDomC`), `Λ` cannot be validated: its body would have to be
reducible at an arbitrary typed ghost argument, which is not a
subderivation (at phase e any two typed ghosts are related, at phase c
ghosts are relevant). The `∀` pack is therefore the `Π` pack with a
family of `LRC` packs for the domain at `kG i` and `irr := True`:
applications at any two reducible arguments are related (∀-Irr), and the
codomain packs at any two domain elements agree (type equality is
checked at `¶e`). Packability builds the domain family from layer e's
domain packs. `Λ` at reducible `a, c`: the body's induction hypothesis
at `a`, and the irrelevance premise at the substitution `(c, a, σ)`
relates `b[a]` and `b[c]`.

Structural rules and the helpers for binders are in `CFund0.v`; rule
groups are in `CFundPi`, `CFundFall`, `CFundSig`, `CFundSum`, `CFundId`,
`CFundMod`, `CFundSort`.

## 32. Theorem 1 for the deep embedding (done)

- `CFundMain.fundamentalC`: every term judgement in a context without
  `¶e` is valid for the phase-c relation.
- `CComplete`: normalisation at `Γ, ¶c` (`normalise_c`), completeness
  (`complete_c`), soundness via Eq-Contracted (`sound_c`), and
  `conv_iff_nf_c`.
- `CDecide`: fuelled normaliser `cnf`, complete for `nfC` (`cnf_complete`),
  and `nfC_find`.
- `Decide`: `tmeq_dec` and `tyeq_dec` in every context. Contexts with
  `¶e` use phase e; those without use phase c. Type equality goes
  through codes: under `¶e` when the context proves `¶c`, and in the
  context itself otherwise. A context without `¶c` has no restrictions,
  so its types and type equalities all come from codes (`nopc_codes`).
- No axioms (`Print Assumptions` closed for `tmeq_dec`, `tyeq_dec`).

♭ and ♯ are now included (`flat-sharp.md`), so Theorem 1 holds for SepTT.
