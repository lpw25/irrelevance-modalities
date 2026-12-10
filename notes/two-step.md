# Two-step routes to conservativity (10 Dec 2026)

Two separate options for an intermediate theory T1, after
`readback.md` §22–§24. Each is a route "SepTT → T1 by a per-term
algorithm, then T1 conservative over MLTT + SProp + funext".

## Option 1: 2LTT, flat types as outer types inside the term

### Setup

- **Known result.** Kovács (ICFP 2022, arXiv:2209.09729) proves strong
  conservativity of 2LTT over its inner theory by staging-by-evaluation:
  an NbE-style algorithm that evaluates the outer layer away, term by
  term. This is the per-term algorithm we want, already proved. Weak
  conservativity (inhabitation) is in Annenkov–Capriotti–Kraus–Sattler
  (arXiv:1705.03307). Both still need checking for an inner theory with
  SProp.
- **Inside the term.** `♭A`, `○A`, boxes and `♭○A` are outer types. Their
  laws (Open-Cong, Prop-Collapse, Eq-Contracted, H) can hold by
  construction there, using strict outer equality. Outer computation
  can inspect static syntax, e.g. compute the `¶`-normal form of a crisp
  box body.
- **At the boundary.** An exotic code passed to an opaque MLTT-context
  function (`n ⌜T⌝ …`, `m ⌜♭○A⌝ F …`) needs an inner code `Pack_T`,
  chosen per term, with coercions in and out. The opaque function uses
  no structure of `T`, so `Pack_T` only has to support what the term
  itself does with values coming back.
- **Also inner: data that depends on dynamic values.** In 2LTT an outer
  value cannot be computed by casing on an inner variable. So a box-tree
  `case x of inl ↦ (box a)♭ | inr ↦ (box b)♭` over an ordinary `x` must
  be an inner value. Its type is again some `Pack_{♭○A}`.

### The §24.2 test case passes

`e := m ⌜♭○A⌝ F (box z)♭ (box z')♭ refl` with
`F := λv. ⌜Id(♭○A, (box z)♭, v)⌝`, then `H(C, d, z, z', e)`.
- Choose `Pack_{♭A} := ⟦A⟧`, crisp values packed as their standard
  values, so `ε` is the identity.
- Choose `Pack_{♭○A} := Pack_{♭A}`, i.e. *lifts*. Every `♭○A` value
  this term passes across the boundary is a `β`-image of a crisp
  variable.
- Choose `F' v := Id(Pack_{♭A}, ⟦z⟧, v)`.
- Then `refl : F'(⟦z⟧)`, and `m`'s output is in
  `F'(⟦z'⟧) = Id(⟦A⟧, ⟦z⟧, ⟦z'⟧)`. H is the identity on it. No
  injectivity is used.

The uniformity that §24.4 could not avoid disappears, because the
boundary type is chosen per term rather than read compositionally from
`♭○A`.

### Open-Cong at the boundary is a syntactic question

The term is normal, so box bodies are `¶`-normal. Two `¶`-equal boxes
have the same syntax. So whether a box crossing the boundary is a
`β`-image of a phase-0 crisp term is decided on the term's own syntax.
A tagged packing
`Pack_{♭○A} := lift ⟦A⟧ + shadow ⟦A⟧_C`
then respects every judgemental equality the term uses.
- A path between different tags gives `⊥`: the tag is a function, so
  `ap` of it is a path between distinct constructors. This is the
  user's "exfalso when incompatible" step, and it is sound.

### The new hard case: tags that depend on a crisp argument's value

```
G := λ(g : ♭(El P → A)). flet g'♭ := g in (box (g' ⋆))♭    : ♭(El P → A) → ♭○A
q : Id(♭(El P → A), f♭, (λ_. a)♭)          (f crisp, from outside)
ap_G q : Id(♭○A, (box (f ⋆))♭, (box a)♭)
```
- `G`'s value at the variable `f` has a `¶`-only body (`⋆` is a fake
  proof), so it gets the shadow tag.
- At `(λ_. a)♭`, the type of `ap_G q` demands `G((λ_.a)♭) ≡ (box a)♭`,
  which has the lift tag.
- `⟦G⟧` is one inner function. It cannot decide from a value of
  `El P → A` whether its body would become phase-0. So the tag cannot
  be computed, and `Pack_{♭○A}` must fall back to shadows wherever such
  a `G` occurs.
- With shadows, H on a composite such as `sym(ap_G q) · ap_G q'`
  (endpoints `(box a)♭`, `(box b)♭`) needs injectivity at the H
  endpoints `a, b`. These are syntactic crisp terms, so it is pointwise,
  not uniform. Their crisp variables come from `Pack`s, which can carry
  certificates as data.

**Question.** Is pointwise injectivity, for two crisp terms whose crisp
variables carry stored certificates, provable by joint induction on the
two terms? This is §21.3's forcing argument in its weakest form. In the
example `a` and `b` are syntactic, so the induction has something to
recurse on.

**History.** `readback.md` §20 used per-normal-form patterns, which is
close to Option 1's tagged sums. It was set aside because the packings
became recursive, needing W-types. In Option 1 the recursion, e.g.
`G' : T → T` fed back through `n`, is in an *outer* inductive type
inside the term, or in a finite inner sum at the boundary. Whether the
boundary sum must itself be recursive is still to be checked.

## Option 2: glue an SProp onto a type

### The theory

T1 = MLTT + SProp + funext, plus:
- **dependent glue:** for `A : U` and `φ : A → SProp`, a code
  `⌜Σ(a:A). φ a⌝` (Σ with an SProp second component);
- **the code equation** `⌜Σ(a:A). ⊤⌝ ≡ ⌜A⌝`, with the matching term
  equations `(a, tt) ≡ a` and `fst x ≡ x`.

This is the user's suggestion. It is a type-directed η-law that makes
"A with trivial validity" literally A.

### What it offers

- Encode a type as a carrier glued with a validity predicate. When the
  validity is trivial, the encoding *is* the carrier. So MLTT types could
  be their own encodings, which the structural model (triples) cannot
  achieve.
- ○ on a glued code can drop the predicate, and the result is
  definitionally the carrier.

### First questions

1. **Which further laws are needed.** Encoding `El P` as a glued `⊤` needs
   `⌜Σ(_:⊤). P⌝ ≡ ⌜P⌝`. Nested glue needs
   `⌜Σ(x : Σ(a:A). φ a). ψ x⌝ ≡ ⌜Σ(a:A). φ a ∧ ψ(a, _)⌝` and
   `φ ∧ ⊤ ≡ φ`. These are small fragments of definitional propext. Are
   they still conservative?
2. **Code variables.** An MLTT code variable `X : U` has no
   decomposition into carrier and predicate. So `○X` for a variable `X`
   still needs a reading: this is `readback.md` §11, item 1.
   - Does the glue let `○X := X` work, by putting the collapse on the
     propositions inside concrete codes instead?
3. **The Option 1 hard case.** Can `♭○A` be encoded with its lift
   carried as a glued SProp, `{⟦A⟧_C | "has a lift"}`, so that no tag has
   to be decided?
   - At a `β`-image the predicate would have to be `⊤` on the nose.
   - At `G((λ_.a)♭)` it would also have to be `⊤` on the nose, even
     though `G` cannot know that.

## Next steps

1. Option 1: settle the pointwise-injectivity question on the `G`
   example, with `A := (El P → Bool) → Bool` and `P` crisp from outside.
2. Option 1: check whether boundary packings need recursion.
3. Option 2: answer the three first questions, starting with question 3,
   since it is the same example.

## Exploration log (10 Dec 2026, continued)

Ground rules (user): SepTT and the claim are fixed; propext may be added
to the base if needed.

### E1. Where H naturally lives in 2LTT: outer strict equality

H internalises Eq-Contracted at `♭`-types (paper). In 2LTT this has a
direct reading:
- `Id(♭A, a♭, b♭)` and `Id(♭○A, s, t)` are the **outer strict
  equality** `≐`;
- H is Eq-Contracted for `≐`: `(box a)♭ ≐ (box b)♭` means `a ≐ b` under
  `¶`, which gives `a ≐ b` for phase-0 `a, b`.

This also explains a feature of SepTT that the readbacks never used:
SepTT has **no crisp J**. A crisp inner path `p :: Id(A, a, b)` does not
give `Id(♭A, a♭, b♭)`. In 2LTT inner paths do not reflect into `≐`,
which is the same phenomenon.

**Sanity check.** Funext is consistent with SepTT, although
`Id(♭(𝟎→ℙ), f♭, g♭) → 𝟎` (Theorem `funext`). Closed funext gives only
a crisp *inner* path between `f` and `g`. Without crisp J it does not
reach `Id(♭(𝟎→ℙ), …)`. In 2LTT, inner funext does not give `f ≐ g`.

### E2. The boundary, with H an eliminator

`H(C, d, z, z', e)` returns an element of `C[z', e]`, not an
equality. So when the path `e` crosses the boundary (it comes from an
opaque function), H can be read *inner*, as `J`, provided the packing
of the path's type is a based path space:
`Pack(Id(♭○A, β z, β y)) := Id(Pack_{♭A}, z, y)` (lifts). §24.2's test
case is of this kind and passes (above).

### E3. The irreducible configuration

H on a path that is a **composite through a point with no lift**. Such
a point is a box whose body is only well typed under `¶`.
```
q  : Id(♭(El R → X), f, (λ_. z)♭)        q' : Id(♭(El R → X), f, (λ_. b)♭)
G  := λg. flet g'♭ := g in (box (g' ⋆))♭
H( sym(ap_G q) · ap_G q' )   with endpoints (box z)♭, (box b)♭
```
- `G f` has no lift, since its body applies `f` to a fake proof. So the
  composite is a *shadow* path, whichever packing is used.
- H then needs `⟦z⟧ = ⟦b⟧` from equal shadows. This is pointwise
  injectivity between an opaque crisp value `z` and a term `b`, i.e. the
  uniqueness lemma (U): *a value is the only one with its shadow*. In 2LTT
  terms, it is reflecting a shadow path into `≐`.
- (U) holds at Bool, other `¬¬`-separated types, and props
  (`readback.md` §22.3). It is open at
  `X := (Π Y. El(Q Y) → Bool) → Bool` (double-negation shift) and at
  codomain `U`.

Every option explored reduces to this configuration:
- **Option 1:** certificates at the boundary;
- **Option 2:** unaffected (E5);
- **Option 3:** (E4).

### E4. Option 3, a phase as an SProp hypothesis: refuted

Idea: T3 := base + an SProp `ψ`, with strict collapse `P ≡ ⊤` for every
SProp `P` under `k : ψ`. Read `¶` as `k : ψ`, `○A := ψ → A`,
`box a := λk. a`.
- **Good:**
  - Open-Cong, ○-Cong, open-η and Prop-Collapse all hold on the nose.
  - Shadows are terms under `ψ`, so totality disappears.
  - `ψ := ⊥` reduces T3 to "collapse under a `⊥`-variable", which is
    plausibly conservative.
- **Fatal:** under `k : ψ`, `⊥ ≡ ⊤`, so `exfalso` of `tt` proves
  `Id(Bool, true, false)`. Then `ψ → A` identifies all elements, `○` is
  trivial, and H gives `true = false`.
  - SepTT avoids this because `exfalso ⋆` under `¶` is *junk data*, not a
    proof of a data equation.
  - No SProp hypothesis can model `¶`: every SProp hypothesis that
    proves `⊥` collapses data.

### E5. Option 2, dependent glue: answers to the first questions

1. **Extra laws.** `⌜Σ(_:⊤). P⌝ ≡ ⌜P⌝`, nesting and `φ ∧ ⊤ ≡ φ` are
   fragments of *definitional* propext, which is stronger than the
   propositional propext the user allows. Their conservativity is plausible,
   by a translation that normalises SProp telescopes, but unproved.
2. **Code variables.** The glue does not give `○X` for a variable code
   `X`. Note that per-term this matters only when `λX. ○X` crosses the
   boundary, where the packing is free.
3. **The E3 configuration.** Not affected. Glue makes encodings with
   trivial validity strict, but the E3 composite is a shadow path between
   points whose *values* must be compared.

So Option 2 is at most a convenience for step A. It does not touch the
crux.

### E6. Replacement: the readback need not call opaque functions

The target statement is an MLTT type, and it cannot mention values
produced at exotic codes (`readback.md` §23.3). The readback only has to
inhabit it, so it may **replace** an opaque call at an exotic code by
any inhabitant of the packed result type that it can build itself. All
of the term's downstream uses are then read with the replacement.
- `n ⌜T⌝ G' x` with `n : Π X. (X→X) → X → X`: replace by `x`. Every
  crisp value downstream is then static, and E3 is trivial.
- A transport-like `m … p` (with a path argument `p`): replace by `J`
  on `p`. The path's origin is then followed instead.
- **What cannot be replaced:** calls whose result type is not
  inhabited from the arguments alone, i.e. opaque *principles* in `Γ`
  such as `lem : Π X. X + ¬X`.
  - At an exotic code, such a principle can deliver opaque paths,
    including the E3 inputs.
  - But the readback can use the same principle in MLTT. For `lem`, or
    DNE for propositions, this gives classical logic on propositions,
    and with it (U) at every type: shadows exist when every
    `Q Y ∨ ¬Q Y` is decided.

**Conjecture R.** For every MLTT context `Γ`, the E3 configuration
arises from `Γ` only through principles that also prove, inside `Γ`,
the instances of (U) that the term needs.

If Conjecture R holds, the per-term algorithm is:
1. Normalise.
2. Choose packings at the boundary: lifts where possible, shadows plus
   lifts at no-lift points.
3. Replace replaceable opaque calls.
4. Discharge each remaining H by `J` on a lift path, or by (U)
   obtained from the principle that produced the path.

### E7. Status and next steps

1. **Test Conjecture R** on intuitionistic principles that produce paths
   at arbitrary codes without giving classical logic. Candidates:
   - Markov's principle as a hypothesis;
   - a choice principle `Π X (R : X → X → U). (Π x. ‖Σ y. R x y‖) → …`;
   - `Π X. isProp X → X + ¬X` (LEM for props only).

   Find one that yields the E3 inputs at `X` (the double-negation-shift
   type) while (U) at `X` stays unprovable. That would be a genuine
   counterexample candidate. If none exists, formulate why.
2. **Write the replacement step precisely.** Define *replaceable call*
   on normal forms: the result type is inhabited by a term built from
   the call's arguments in the packed world. Check that replacement
   commutes with the downstream typing, which is a per-term substitution.

### E8. Where crisp data can come from, and a classical sanity bound

**Sources of crisp data in a proof of an MLTT statement.** The context
`Γ` and the statement have only ordinary variables, and `(-)♭` needs a
term typed under `🔒♭`. So a crisp value in a normal-form proof is one
of:
- a closed crisp term;
- a crisp variable bound by `flet` on an ordinary value of a `♭`-type.
  That value comes from an in-term introduction `(a)♭` of such a term,
  or from an **opaque call at a `♭`-code**;
- an H-motive variable. It ranges over the based path space, so it is
  instantiated by the above.

By E6, replaceable opaque calls can be removed. So arbitrary crisp
values, the only ones for which (U) is in doubt, come only from
**non-replaceable principles in `Γ`**. This is the content of
Conjecture R.

**Classical bound (sketch, not checked).** Over a classical set model
`M` of the base:
- totality holds, since shadows exist once every proposition is
  decided;
- (U) holds at every type.

So the structural model over `M` should accept any interpretation of
`Γ`. Then `Γ ⊢_SepTT t : A` would imply `M ⊨ Γ → A`, i.e. every
MLTT-visible theorem of SepTT is **classically valid**.
- So a counterexample to conservativity must be a statement that is
  classically valid but not provable in MLTT + SProp + funext
  (+ propext).
- Given E3, the natural candidates are instances of the double-negation
  shift, or principles at codomain `U`.

**Quick check for such a statement.** A proof of a DNS-like statement
would need H on crisp data derived from the statement's *ordinary*
variables, which is impossible. Closed instances only involve closed
crisp data, for which (U) reduces to injectivity between closed terms.
- **Open:** injectivity between closed terms. A closed crisp term
  uses its argument only at closed proofs. But turning a shadow-level
  equation into a value-level one still needs a shadow agreeing with
  `F` at those points, i.e. a function on `U₀` that picks out the codes
  used. Not resolved.

### E9. Current frontier (one statement)

> **(U-closed)** For closed crisp phase-0 terms `a, b : X` at any type,
> a path between their shadows yields a path between their values.
> **(R)** Non-replaceable opaque principles yield (U) for the crisp values
> they produce.

Together with E6's replacement and the lift packing of E2, these would
give the per-term algorithm. (U-closed) is a statement about MLTT
normal forms and SProp, and should be attacked next. Its difficulty is
choosing shadows at codes the terms mention, without deciding equality
of codes.
