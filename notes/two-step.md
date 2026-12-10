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
