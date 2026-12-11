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

### E10. Four findings and a new ingredient (10 Dec 2026, later)

**(a) Closed and open conservativity coincide.** `Γ ⊢ S` in MLTT iff
`⊢ Π Γ. S`. So the "principles in Γ" of E6 are just hypotheses of the
statement. Conjecture R cannot use their truth. It must hold for
*variables* of arbitrary type.

**(b) §24.2's `m` is an inconsistent type.** Take
`m : Π(Y:U)(F:Y→U)(y y':Y). El(F y) → El(F y')` with `Y := Bool` and
`F := λb. if b then ⊤ else ⊥`. This gives `⊤ → ⊥`, so conservativity
holds trivially there, and §24.2 shows nothing.
- Consistent variants take a path or a squashed path as argument.
- A path argument is replaceable by `J` (E6).
- A squashed path moves the question to where the squash came from.

So the code-family objection of §24.4 has no example yet.

**(c) Mirroring: H on paths built from ordinary paths needs no DNS.**
Suppose `e : Id(♭○A, s, t)` is built by eliminators over ordinary paths
`p⃗`, with `refl` and crisp boxes at the leaves. These are the box-tree
paths of §21.2(a), and they include the E3 composite whenever `q` and
`q'` are of this kind. Read `H̄(e)` by `J` on `p⃗`, with motive
```
Π(dd : Dom(s(w))) (dd' : Dom(t(w))).  dec(s(w), dd) = dec(t(w), dd')
```
- `Dom(box M)` is an SProp. It is computed from the `¶`-normal form of
  `M`. Every neutral `u ⋯ ⋆` with crisp head `u` contributes the
  proposition of its proof slot, read from `u`'s *phase-0* type.
  `dec(box M, dd)` rebuilds a phase-0 term from that normal form, filling
  the slots from `dd`.
- `Dom` is a function of the `¶`-normal form, so Open-Cong is respected.
  `f p` and `f ⋆` both contribute `P`. A real `p` inhabits `P`, so
  `Dom(box a)` is inhabited for every phase-0 crisp `a`.
- At `p⃗ := refl` the two sides have the same normal form, and `dd`, `dd'`
  are irrelevant. So the base case is `refl`.
- At the endpoints, `dec(box a, d_a) = a`, by a correctness lemma for
  `dec`.
- **Limit.** `Dom` does not commute with substituting a crisp variable:
  `Dom(u ⋆)[u := λ_.c] = P` but `Dom(c) = ⊤`. This is §11.2's
  mismatch. So mirroring is per normal form, applied after all
  substitutions. It does not reach crisp variables bound to opaque
  outputs.

Item (c) covers (U-closed) of E9 even with stuck `funext`: closed flat
paths are box-trees over ordinary (e.g. `funext`) paths.

**(d) New ingredient: shadows with SProp-guarded partiality instead of
error points.** Let
```
L X := X ⊎ Σ(D : SProp). D → X
```
SProp is the dominance. `inl` makes the monad's left unit judgemental.
Read shadows in a partial erasure `PE(A)`: props go to `1`, `abort` goes
to undefined, and functions take partial arguments.
- **The standard embedding becomes total.**
  `lift_{A→B}(f)(x̂) := bind (unlift_A x̂) (λx. lift_B (f x))`, and
  `unlift_{A→B}(ŝ) := λx. unlift_B (ŝ (lift_A x))`, defined where every
  component is defined. The validity of `x̂` is absorbed into
  definedness, so no decision on it is needed. With error points it
  would have to be decided, and this is the totality half of §22.4.
- **Universes.** A shadow code also carries a *standard* code:
  `PE(U) := Σ(Y : L U). Struct(Y)`. This is sound because code equality
  never collapses under `¶`. Prop-Collapse equates types, not codes, and
  ○-Cong only concerns `○`. `unlift_U` is the projection. `lift_U(Y)`
  pairs `Y` with a generic structure (`L(El Y)`, `return`, `id`), so no
  typecase is needed.
- **Uniform injectivity holds propositionally at every MLTT type.**
  Take the logical relation `R` with `R_Bool(x, x̂) := x̂ defined and
  equal to x`. By mutual induction, `R(x, lift x)` and
  `R(x, x̂) → unlift x̂ = return x`. Hence `R(x,s) ∧ R(y,s) → x = y`.
  - This includes `X = (Π Y:U. El(Q Y) → Bool) → Bool`: the argument
    `g` is lifted *partially*, defined where `Q Y` holds. The crisp
    term only queries `g` at real proofs, so it never needs the total
    extension.
  - It also includes codomain `U`, via the standard component.
  - Phase-0 crisp terms satisfy `R(⟦a⟧, erase a)` by the fundamental
    lemma. Their proof slots are real, so they meet no undefinedness.
- **Coherence for H.** Use `R''(x, s) := Σ(d : def(unlift s)). x =
  val(unlift s, d)`. Then `Σ x. R''(x, s)` is contractible when `s` is
  defined. Read `♭A ↦ Σ(x : A)(s : PE A). R''(x, s)` and
  `♭○A ↦ PE(A)`.
  - The based space
    `B := Σ(y : ⟦♭A⟧). Id(PE A, s_a, y.s) ≃ def(unlift s_a)` is
    contractible.
  - `H(C, d, e) := transport_C(π(e), d)`, with `π(e)` the contraction.
  - H-β holds propositionally, and every coherence lives in `B`, so all
    higher paths exist without UIP.
  - ♭-β is judgemental, since `ε := fst`.

  So §22's obstruction (uniform `inj` versus totality) is removed at
  the propositional level. This is the "use SProp" direction: SProp as
  the dominance of a partiality monad, with the strict unit that
  Option 2's glue asks for.

**(e) What still blocks a *model*.** Eq-Structural and
Eq-Contracted♯ (Fig. `fig:structural`) make Eq-Contracted admissible
in every context. So in any model the phase-0 reading of a term must be
a function of its structural reading, judgementally, in every context.
- Ordinary variables must then be structural (raw), so that
  substitution is stable.
- With raw ordinary variables, phase-0 identity has two choices, and
  both fail:
  - *Fine* (raw paths): lifting an `Id`-hypothesis fails, because
    `raw(u)[lift ρ] ≠ lift(u[ρ])`. For `u = λp.true`, the left side
    gives `inl true` and the right side gives `inr(P, …)`.
  - *Coarse* (paths between decodings): `J`'s motive ranges over raw
    `y` with only a coarse path, so it needs a proof-relevant setoid
    structure. This is the paper's open "proof-relevant setoid model".
- Interpreting ordinary-context `¶`-judgements trivially (`¶` as `⊥`)
  also fails, for the same reason: Eq-Contracted would then equate all
  phase-0 terms.

So (d) helps a *per-term readback*, not a model.

**(f) The per-term route now has one named gap besides Conjecture R.**
With (c) and (d):
- H on term-built paths: mirroring;
- H on opaque outputs: uniform `inj` from (d), with coherence in
  contractible `B`.

What remains is **CONV** (task #47/#63): SepTT conversion on MLTT terms
is coarser than MLTT conversion (the `f`, `g` example of
§`sec:conservativity`). The readback must turn each such conversion
into an MLTT path. That example's path lives in a set (`→ Bool`). A
difference in annotations at codomain `U` gives a path in `U`, and
without UIP its coherence is not automatic.

**Next.**
1. Characterise SepTT-only conversions between MLTT-typed normal forms.
   Are they all *annotation* differences (motives and types that differ
   in SProp components only)? If so, is there a canonical MLTT path by
   structural recursion, functorial enough to make coherence automatic?
2. Re-test E3 and §24 against (d). The packed opaque output
   `n ⌜T⌝ G' x` now carries `R''`, so H on it is a transport in `B`.
   Check that the code-family case of §24.2, with a consistent `m`, goes
   through.

### E11. Correction to E10(d): uniform injectivity fails at negative Id

E10(d) claimed uniform injectivity "at every MLTT type". That is false.
It holds for Bool, props, Σ, Π, and `U` in either position, including
the DNS type over `U`. It fails when an **identity type occurs in a
negative position** and its endpoints differ only at fake proofs.

**Counterexample to the claim.**
```
X := Π(p : Id(El ⊥ → Bool, λq. true, λq. absurd q)). Bool
z := λp. J(p; λ_ _. Bool; true)        b := λp. J(p; λ_ _. Bool; false)
```
- **Standard side.** The domain is inhabited by funext: a path `p₀`.
  Then `⟦z⟧ p₀ = true` and `⟦b⟧ p₀ = false`, so `⟦z⟧ ≠ ⟦b⟧`.
- **Partial-erasure side.**
  - `PE(El ⊥ → Bool) = 1 → L Bool`. The two endpoints erase to
    `λ_. inl true` and `λ_. inr(⊥, absurd)`, which are raw-distinct.
  - So the raw path type is empty and `PE(Id(…)) ≃ L(∅)`. Its elements
    are `inr(D, f)` with `D → ∅`.
  - On every such element, `s_z` and `s_b` are `inr(D, …)` with
    functions out of an empty `D`. So `s_z = s_b` by funext.
- **Result.** The readback inhabits
  `⟦Id(♭○X, (box z)♭, (box b)♭)⟧`. SepTT proves its negation: H gives
  `z = b`, which is refuted. So (d) is not a sound reading of H at `X`.

**Why partiality cannot repair it.** Lifting a standard path `p : u =
v` needs a raw path `û = v̂`. With partiality, the definedness
proposition would be "`û` and `v̂` are raw-equal". That is not an SProp,
and a squash of it cannot be eliminated into a path. The mismatch is
forced:
- ¶-invariance (Prop-Collapse, ○-Cong) makes `PE(El P → B)` see
  behaviour at fake proofs;
- the standard identity type does not see it.

Functions that differ only at fake proofs are therefore standard-equal
but raw-distinct. This is exactly what Theorem `funext` exploits
(`Id(♭(𝟎→ℙ), f♭, g♭) → 𝟎`).

**What remains true.**
- (d) still removes DNS and codomain `U` from the problem list
  (§22.3). The residual class is negative identity types with
  "phantom" standard paths, i.e. standard paths with no raw
  counterpart.
- This is not a counterexample to conservativity. To use H at `X`,
  SepTT needs a shadow path at `♭○X`. Its only sources are:
  - `refl`, which requires `z ≡_¶ b`, and that is not the case here;
  - box-trees, which are handled by mirroring (E10(c));
  - an opaque principle `φ : Π T s t. Θ(T,s,t) → Id(T,s,t)`, used with a
    premise `Θ(♭○X, …)` that SepTT proves.

  For a counterexample, `Φ` must be MLTT-consistent while SepTT proves
  `Θ` at `♭○X` for `z, b`. SepTT knows almost nothing about `♭○X`
  beyond its structure. By H, shadow paths and flat paths are
  equivalent, and SepTT *refutes* the flat path here. So no `Θ` found
  so far works.
- **Conjecture R, refined:** opaque principles cannot make SepTT prove
  a premise that yields a shadow path at a type with phantom standard
  paths, unless the readback can discharge it.

**Status of the per-term route after E10–E11.**

| source of the path given to H | reading |
|---|---|
| `refl` | judgemental (Eq-Contracted) |
| box-trees over ordinary paths | mirroring (E10(c)) |
| opaque output, at types without negative phantom `Id` | uniform `inj` via partial erasure (E10(d)) |
| opaque output, at types with negative phantom `Id` | **open** (refined Conjecture R) |

In all rows, CONV/uniformity (E10(f)) is still needed for
Eq-Contracted on MLTT terms.

### E12. Repairs tried for the negative-phantom case, and why each fails

Recall the E11 case: `X := Π(p : Id(A, u, v)). B`, where `u` and `v`
are standard-equal but raw-distinct. They differ only at fake proofs,
e.g. `λq.true` and `λq.absurd q` at `El ⊥ → Bool`.

1. **Shape-only raw identity, with `J` read as a cast (the setoid
   model's choice).**
   - *Gain.* The phantom problem disappears. `raw(z) = λ_. cast(true)`
     differs from `raw(b) = λ_. cast(false)`, and every standard path
     lifts to the single raw point.
   - *Cost.* The phase-0 reading must be a function of the raw reading
     (Eq-Structural with Eq-Contracted♯, E10(e)). The raw carrier of
     `Id` is then endpoint-free, so a standard path is a function of
     the raw point `⋆`. That is UIP. This is exactly why the paper's
     setoid model validates UIP.
2. **Proof-relevant raw identity carrying the standard path**,
   `raw(Id(A, â, b̂)) := Π d d'. Id(std A, unlift â, unlift b̂)`, with
   raw `J` := MLTT transport.
   - *Gain.* Regularity is MLTT's `J`-β, and there are no phantom
     paths.
   - *Cost.* It is not `¶`-invariant: `Id(El P → Bool, f, g)` and
     `Id(El Q → Bool, f, g)` are `¶`-equal types but get different raw
     carriers.
   - So within these readings, proof relevance, `¶`-invariance and
     funext cannot all hold at prop-sensitive types.
3. **Per-term extra component on `♭○X`** (a partial standard reading
   stored next to the shadow).
   - Definedness computed syntactically fails stability under crisp
     substitution: `(λq.c) ⋆` against `c`, as in §11.2 and §24.3.
   - Computed call-by-name, it fails when a strict opaque `u` is
     replaced by a lazy `λq.c`.
   - Computed with partial inputs, it is PE again, with phantom
     standard paths replaced by coarse ones. Its *type* then mentions
     standard `X`, which breaks ○-Cong as soon as two `¶`-equal
     phantom types occur.

**Squash-carrying code families.**
`m : Π(Y:U)(F:Y→U)(y y':Y). ‖Id(Y,y,y')‖ → El(F y) → El(F y')` is
MLTT-consistent: it holds when identity is strict, as in the setoid
model. It is also not replaceable. So it is a consistent version of
§24.2's `m`, and it reinstates §24.2's configuration.
- E10(d)'s uniform `inj` handles it at every type without negative
  phantom `Id`.
- At phantom pairs, SepTT *refutes* the shadow path (H gives `z = b`,
  and `z ≠ b`). So it cannot derive the squash premise without
  inconsistency.
- A counterexample would need hypotheses that SepTT refutes at
  `♭`-codes but MLTT does not refute. That is conservativity itself
  restated, so this reduction is circular.

**Precise open core of the per-term route.** H applied to opaque
shadow paths at a type `X` that has a negative identity type whose
endpoints are standard-equal but raw-distinct. Every reading tried
loses one of:
- proof relevance (repair 1);
- ○-Cong (repairs 2 and 3);
- injectivity (E11).

The "proof-relevant setoid model" named in the paper's conservativity
section is the same problem seen from the model side.

### E13. Mechanised check of E10(d)'s positive part

`coq/theories/PartialShadows.v` is shallow and standalone. It assumes
only `functional_extensionality_dep`.
- **Packs.** A pack is a standard type `S`, a partial erasure `P`, and
  maps `lift` and `unlift`.
  - `P` is an algebra for `L X := X ⊎ Σ(D:SProp). D → X`.
  - The pack also proves `lift_ok`: `unlift (lift x)` converges to `x`.
  - It is closed under Bool, propositions (erased to `unit`) and
    functions with partial arguments.
  - It also covers `Π` over a universe whose shadow codes are packs.
    Unlifting a code projects its standard component, and
    `lift_U = GenP` uses a generic structure, so no typecase is needed.
- **At the double-negation-shift type**
  `X = (Π(Y:U). El(Q Y) → Bool) → Bool`:
  - `lift_ok_X`: the standard embedding round-trips.
  - `z_conv`: the erasure of `λg. g ℕ q` unlifts to its standard value.
    The lifted argument is defined exactly where `Q` holds, and the term
    only queries it there.
  - `inj_X`: uniform injectivity, which is then immediate.

This checks the claim that the DNS and universe cases of §22.3 are
not obstructions once shadows are partial. It does not touch the
negative-phantom case of E11–E12, which needs identity types.

### E14. A proof-relevant setoid model with partial raw carriers (attempt)

The target is a model in which:
- SepTT's judgemental equality is raw (structural) equality;
- phase-0 identity is proof-relevant and validates funext;
- MLTT types are equivalent to themselves through `lift` and `unlift`;
- H holds because `♭` uses structural identity.

**What partiality buys at function types out of propositions.**
- Read `raw(El P → B) := L(raw B)`, one partial value, since the
  argument is irrelevant. Then `lift f := later P (λp. lift (f p))`, and
  the carrier does not mention `P`, so it is `¶`-invariant.
- The raw identity there can carry *definedness as data*:
  `RawId(m, m') := Π(d : def m)(d' : def m'). RawId_B(val m d, val m' d')`.
- A phantom path such as `λq.true = λq.absurd q` at `El ⊥ → Bool` then
  has a raw counterpart, and validity (`P` implies definedness) is a
  predicate on the type, not part of the raw carrier.

So E11's phantom case disappears *for the identity type itself*.

**Where it stops.** Three requirements cannot all be met:
1. **`J` must compute judgementally on raw carriers.** It holds under
   `¶` as well as at phase 0, and Eq-Structural makes phase 0 a
   function of raw.
2. **Phase-0 identity must be coarse.** Funext needs it, and with it
   the identification of partial representatives
   (`inl b` against `later D (λ_. b)`).
3. **Phase-0 identity must be proof-relevant.** There is no UIP. At
   `U` it must carry code paths.

The tension between them:
- **(1) with (2).** `J` is a cast between fibres. Fibres of a family
  over raw values differ as soon as the family's raw carrier depends on
  the value: through codes (`El(code(y))`) and through `♭`, whose
  identity is structural.
- **Regularity.** A cast along a coarse path must be the identity on
  `refl`, judgementally. The paper's setoid model gets regularity by
  making every fibre's raw carrier the same, so the cast is literally
  the identity. That makes raw paths carry nothing, which is UIP and
  contradicts (3).
- **Carrying the path.** A raw identity that carries the standard path
  must also carry the code path at `U`. Then the raw identity on codes
  is MLTT's `Id` on packs. But a standard code has many packs: the
  syntactic pack of `⌜El P → Bool⌝` is not `GenP(El P → Bool)`. So the
  phantom case reappears at `U`: codes that are standard-equal but
  raw-distinct.
- **Moving everything to 2LTT** (raw in the outer layer, with UIP;
  standard in the inner layer) does not help. Eq-Structural makes the
  standard path a function of the raw path, so the raw carrier of
  `Id(El P → Bool, f, g)` must contain the standard path. Without `P`,
  that is only possible with the coarse, data-carrying definedness above,
  and then casts along Kleene-style paths have no inverse definedness
  map, so regularity fails again.

**Conclusion.** The remaining requirement is proof-relevant
observational equality with judgemental regularity, for an
observational identity that is coarser than the carriers. That is the
open problem of higher observational type theory. Partiality removes
the totality obstruction and the phantom case at function types out
of propositions, but not this one. So a model-side proof of
conservativity needs a HOTT-strength construction. The per-term
readback route (E10(f)), which needs no regularity for opaque
families, remains the more promising one. Its open core is
Conjecture R at negative phantom types (E11–E12).

### E15. The phantom case is an artefact of a *structural* shadow identity

E11's counterexample used a partial erasure in which the identity type
is structural: raw paths are MLTT paths between erased values. E14's
data-carrying observational identity removes it, and that identity is
`¶`-invariant:
```
raw(El P → B)        := L(raw B)
RawId_{El P → B}(m, m') := Π(d : def m)(d' : def m'). RawId_B(val m d, val m' d')
```
`J` under `¶` is read as a cast along its motive.
- The phantom path `λq.true = λq.absurd q` now lifts, to the vacuous
  raw path into the undefined side.
- `z = λp. J(p; true)` and `b = λp. J(p; false)` get distinct shadows,
  `λ_. true` and `λ_. false`.
- The shadow of `z` unlifts to `z`.

**Mechanised** (`PartialShadows.v`, section `Phantom`; funext only):
- `zp_ne_bp`: `z ≠ b`.
- `zp_sh_ne_bp_sh`: the shadows differ.
- `zp_unlift`: the shadow of `z` at a lifted path converges to `z p`.
- `structural_collapse`: with the structural identity, the shadows
  coincide.

**Why this is enough for the per-term readback, although E14 shows it
is not enough for a model.** A model needs `J` to compute
*judgementally* on raw carriers (regularity), and that is HOTT-strength.
The readback works on normal forms with a canonical derivation per
normal form, so it needs every SepTT conversion it uses only *up to a
path*, inserted as a transport.
- Casts along `refl`, and partial casts at `U` through
  `unlift`/`lift`, satisfy their equations propositionally.
- Since each normal form has one derivation, no uniqueness-of-transports
  argument is needed, and hence no UIP. Only the existence of the paths
  is needed.
- H uses E10(d)'s contractible based space.

**Revised status of the per-term route.**

| source of the path given to H | reading |
|---|---|
| `refl` | judgemental (Eq-Contracted) |
| box-trees over ordinary paths | mirroring (E10(c)) |
| opaque output, any MLTT type | uniform `inj` from partial *observational* erasure (E10(d) + E15) |

So refined Conjecture R is no longer needed for MLTT-typed crisp data.

**Obligations that replace it.** These must be checked, in order:
1. **Packs with an observational identity.** Each pack has:
   - a carrier;
   - `RawId` and its `refl`, `¶`-invariant *strictly* at the type
     level, so that ○-Cong and Prop-Collapse hold judgementally on
     carriers;
   - an equivalence between `RawId` on valid elements and standard `Id`
     after `unlift`;
   - partial casts.

   The dependent Π case needs a heterogeneous `RawId` over `RawId_A`
   paths, using `B`'s casts. At `U`, `RawId` is the identity of standard
   components, and casts go through `unlift`/`lift`.
2. **The shadow world is a propositional model of the `¶`-theory.**
   Every `¶`-judgemental equality used in a normal form's typing must
   hold up to a path. At the type level it must hold judgementally,
   since there is no univalence to turn type equivalences into paths.
3. **Standard readings of exotic crisp types.** This covers
   `○` (unit), `♭` (valid packs), and `∀`/`∃`/`Param` (§28.4's pushing,
   `Param-β`).
4. **The coherence argument.** A readback with inserted transports on
   canonical derivations of normal forms needs only the existence of
   paths. This is to be written.
5. **CONV/uniformity** (WP2).
6. **Phase-0 normalisation keeping proofs** (WP3).

### E16. A further check on E15: crisp `J` under the phase

Under `¶` every usable variable is crisply usable (paper,
Lemma `locks-phase`). So a box body may contain `J` with a
*structural* motive, e.g. `C(y, q) := Id(♭A, y♭, x♭)`.
- Its shadow reading is a cast along the shadow path.
- The cast needs a *structural* path between the raw endpoints, but
  E15's `RawId` is coarse: `inl b` and `later D (λ_. b)` are
  `RawId`-related and structurally distinct.

**Patch, in the same style.** Let a shadow path carry a *partial*
structural component next to the coarse one:
```
RawId(x̂, ŷ) := Σ(c : Coarse(x̂, ŷ)). L(Id(x̂, ŷ))
```
- `refl` is `(refl, now refl)`.
- A lifted standard path is `(lift p, undefined)` in the phantom case,
  and `now` of a structural path where one exists.
- The cast for a motive is defined by recursion on the motive's syntax,
  per term. It uses the coarse component for families that respect it,
  and the partial structural component otherwise. In the second case
  the result may be undefined, which the shadow world allows.
- Phase-0 meanings (`unlift`) use only the coarse component.
- `♭`'s identity remains MLTT's `Id` on carriers, which now contain
  both components.

So obligation 2 of E15 sharpens to the following. *Every `¶`-equality
used by a normal form's typing must hold up to a path in a shadow world
whose identity has a coarse component and a partial structural
component, with casts defined per motive.* This is the next thing to
write out former by former: Π (dependent), Σ, Id, U, `♭`, `○`, `♯`,
`∀`/`∃`/`Param`.

### E17. Former-by-former sketch of the shadow world (obligation 2)

**Packs.** Each type in a normal form gets:
- a carrier `|A|`, which is `¶`-invariant strictly;
- a coarse identity `Co_A`, with `refl`, `sym` and `trans` up to paths;
- the shadow identity `RawId_A := Σ(c : Co_A). L(Id_{|A|})`;
- validity `V_A`;
- a standard type `⟦A⟧`, with `unlift`/`lift` as in `PartialShadows.v`;
- an equivalence between valid `Co_A` and `Id_⟦A⟧` after `unlift`.

Families get *casts* along `Co`:
- total on valid elements when the index is used non-crisply, which is
  always the case at phase 0;
- partial otherwise, i.e. under `¶` with a crisply used index.

| former | carrier | `Co` | standard | notes |
|---|---|---|---|---|
| `Bool`, sums | `Bool`, sums | `Id` | itself | total carriers suffice |
| `El P` | `𝟏` | total | `Box P` | validity `P` |
| `El P → B` | `L |B|` | `Π d d'. Co_B(val, val')` | `Box P → ⟦B⟧` | E15; lift `later P …` |
| `Π(x:A).B` | `Π x̂. |B x̂|` | `Π x̂ ŷ e. Co_{B ŷ}(cast e (f̂ x̂), ĝ ŷ)`, partial-aware | `Π x. ⟦B⟧(lift x)` | funext on valid elements |
| `Σ` | `Σ` | componentwise over the cast | `Σ` | |
| `Id(A,a,b)` | `RawId_A(â, b̂)` | `Id` on the coarse component | `Id_⟦A⟧` | casts by `trans`; structural part partial |
| `U` | packs | `Id_U` of standard components | `U` | `El`-casts via `unlift`/`lift`, total on valid |
| `○A` | `|A|` | total | `𝟏` | Open-Cong and ○-Cong are strict |
| `♭A` | `|A|` | `Id_{|A|}` (structural) | valid packs | H is `J` on it, with E10(d)'s contractible based space |
| `♯A` | `|A|` | total on valid | `Box ‖⟦A⟧‖` | |
| `∀`, `∃`, `Param` | as in the structural model, with undefined in place of error points | pushed (§28.4) | per-term, up to paths | §28.4's failures concern faithful copies, not readback |

**Coherence.** The readback translates one canonical derivation per
normal form. Each conversion it uses becomes a transport along a path
that exists:
- `J`-β is `cast refl ≈ id`;
- Open-Cong is strict on carriers;
- H-β is a path in a contractible space;
- Eq-Contracted on MLTT terms is uniformity (WP2).

Substitution into types holds up to code paths built by `ap` of type
formers along term paths, so no univalence is used. No equation
*between* transports is required, so UIP is not needed.

**Status.** No conceptual obstruction is known to the per-term route.
- Remaining work, as I see it:
  - write the table's cases in full, especially dependent Π with
    partial casts, `U`, and `Param`;
  - the coherence lemma for the readback;
  - WP2 (uniformity);
  - WP3 (phase-0 normalisation keeping proofs).
- **Risk to watch.** At the type level, everything must be strictly
  `¶`-invariant, including the cast *terms* that occur inside `Co`
  types (dependent Π). This is the place where a hidden dependence on
  validity could reappear.

### E18. Correction to E17: the identity carrier is fixed by shape alone

Shape transparency (ST-♭, ST-○, ST-♯, ST-∀, ST-∃) makes `♭A`, `○A`, `♯A`
and `A` equal *as types* under `¶`. So their identity types must have
the same shadow carrier. E17 gave `♭` a structural `Co` and `○` a total
`Co`. That breaks this at the type level.

**Fix.** The phase-0 relation is a *validity* choice, as in the paper's
setoid model, where these formers "act only on the PER".
- `Co` and `RawId := Σ(c : Co). L(Id_{|A|})` are defined by **shape**
  alone, as a "Kleene" identity that compares partial values where both
  are defined. This needs no validity predicate: at `El P → B` it uses
  `def` of the partial value, never `P`.
- Each former chooses which identity elements are valid, and which
  component gives the standard meaning:

| former | valid identity elements | standard meaning of a path |
|---|---|---|
| `A` (MLTT) | coarse component on valid endpoints | `unlift` of the coarse component |
| `♭A` | structural component defined | that structural path (H is `J` on it) |
| `○A` | all | trivial |
| `♯A` | endpoints valid | trivial |
| `∀`, `∃` | intersection / union, as for elements | as for `A` |

- Casts are likewise defined by shape, so they do not depend on which
  former they come from.
- The risk named in E17 (cast terms inside `Co` types) is therefore
  harmless for ST, since casts never see validity.
- The remaining check is Prop-Collapse inside *codes*. Codes keep their
  propositions, and the standard components of packs do too, but
  carriers and `Co` never read them.

### E19. Correction to E15/E18: function paths must be partial pointwise

E15's `Co_{El P → B}(m, m') := Π d d'. Co_B(val m d, val m' d')`
compares partial values where both are *defined*. That fails when
both shadows are defined:
- Take `λq.true` and `λq.false` at `El ⊥ → Bool`. Their shadows are
  `now true` and `now false`. They are standard-equal, by funext,
  vacuously.
- So `Co` is empty and the phantom case is back. See `kleene_empty` in
  `PartialShadows.v`.
- The same happens for Σ-subset domains. `λ(x,_). x` and `λ_. true` on
  `Σ(x:Bool). El(x = true)` are standard-equal, but differ at the
  invalid, defined raw argument `(false, tt)`.

**Correct definition.** A raw path at a function type is *partial*
pointwise, with its definedness as data:
```
Co_{Π(x:A).B}(f̂, ĝ) := Π x̂ ŷ (e : Co_A(x̂, ŷ)). L(Co_{B ŷ}(cast e (f̂ x̂), ĝ ŷ))
```
- The type mentions no validity, so it is `¶`-invariant.
- The *element* may mention validity: `lift p := λ x̂ ŷ e. later (V_A x̂)
  (λv. lift(happly p (unlift x̂ v)))`.
- A path is valid at phase 0 when it is defined on every valid argument.
- On valid functions, `Co` is then equivalent to standard `Id`, by
  funext, by induction on types.
- Proposition domains are the special case `x̂ = tt`, where the path is
  defined where the proposition holds.

Mechanised in section `Phantom2`:
- `lift_q`: the standard path lifts.
- `z2_sh_ne_b2_sh`: the shadows of `λp.J(p;true)` and
  `λp.J(p;false)` differ.
- `z2_unlift`: the first shadow unlifts correctly.

E17's table changes accordingly: `Co` at `El P → B` and at `Π` is
`L` of the pointwise relation. E18's remark still holds: `Co` is
defined by shape, and formers choose validity.

### E20. Shadows must carry their reflexivity

With E19's `Co`, reflexivity at a function type is *functoriality*:
`Co_{A→B}(f̂, f̂) = Π x̂ ŷ e. L(Co_B(f̂ x̂, f̂ ŷ))`. An arbitrary MLTT
function between carriers need not respect `Co`. For example, it may
separate `inl b` from `later ⊤ (λ_. b)`.
- **Shadows of terms.** Their reflexivity is built by the fundamental
  lemma, by recursion on the term.
- **Shadows of opaque outputs.** The readback chooses the reading of
  `⌜♭A⌝`, so it reads `♭A` as `Σ(x : A)(s : |A|)(r : R''(x, s))(ρ :
  Co_A(s, s))`. The function `φ` then supplies `ρ` with its output.
  `ap` under `¶` on an opaque shadow uses `ρ`.

The shadow world is thus a **proof-relevant partial setoid, without
coherence**:
- carriers;
- shape-defined partial `Co`, with reflexivity as data;
- partial casts;
- validity.

The per-term readback needs nothing beyond these: no regularity, and no
higher coherence.

### E21. Regularity from the structural component; how far a model gets

**Regularity.** Define casts using the structural component when it
is defined, and the coarse one otherwise:
```
cast_C(e, x̂) := match e.struct with
                 | now s       ⇒ transport_{|C|} s x̂
                 | later D f   ⇒ coarse_cast_C(e.co, x̂)
refl          := (co_refl, now refl)
```
- Then `cast_C(refl, x̂) ≡ x̂` *judgementally*, so `J`-β and H-β hold
  strictly in the shadow world.
- The coarse cast, which is partial and goes through `unlift`/`lift` at
  code families, is only reached off `refl`, where no judgemental
  equation is required.
- This answers E14's main objection: regularity no longer needs
  shape-only identity carriers.

**So does a model exist after all?** Take Translation.v and change three
things:
1. error points become partiality;
2. identity types get the dual component (coarse, partial pointwise,
   proof-relevant; plus partial structural);
3. codes carry standard components.

Most rules then hold:
- Eq-Structural and Eq-Contracted♯ are trivial, since everything is
  raw.
- Funext holds (coarse pointwise).
- Proof relevance holds, through standard code paths in `Co_U`.
- H is `J` on the structural component.

Conservativity would follow by lifting `Γ` and unlifting the result,
with one final transport. **It fails at the universe condition**,
exactly as in §28.4. An MLTT variable `φ : Π X:U. B X`, lifted into the
model, must turn its outputs at an exotic code into valid shadows. At
`⌜♯A⌝` the standard reading must have total identity (`Box ‖⟦A⟧‖`),
and an element cannot be recovered from the squash. `Param` has the
same problem (§28.4).

**The per-term readback does not have this problem.** There an opaque
output at `⌜♯A⌝` is only an element of the type chosen to read the
code. `♯`-elimination needs a crisp value, and crisp values come
through `⌜♭♯A⌝`, which the readback packs with a shadow and `R''`.

**Updated plan.** Keep the per-term readback. Obligation 2 of E15
becomes easier: the shadow world can be made a *strict* model of the
`¶`-theory, with casts regular on `refl`. Propositional paths are then
needed only for:
- Eq-Contracted on standard readings (uniformity, WP2);
- H-β on the standard side (E10(d));
- partial casts, which never meet `refl`.

### E22. The coherence lemma is not free

`conservativity-plan.md` item 5 claimed that the readback, with
transports inserted on canonical derivations, needs only the existence
of paths. That is too quick.
- **Where it fails.** Hereditary substitution into a neutral
  application `e v` produces a type, and coercing the argument to it can
  go two ways. The two transports are along `σ_{A_v}·γ'` and
  `γ[u]·σ_dom`: two paths in `U` with the same endpoints.
- **When it is fine.** Both paths are `ap` of type formers along term
  paths from uniformity. If the terms that differ live in sets (`Bool`,
  `ℕ`, propositions), the paths agree.
- **When it is not.** If the differing terms are codes, e.g. two
  annotation-variants of a code that both appear inside a type, the
  agreement is a 2-cell in `U`, and there is no UIP to supply it.

Uniformity alone (`uniformity.md`) avoids this. It is a compositional
binary-parametricity translation, so it commutes with substitution
*judgementally*, and identity extension is applied once, at the end.
The readback should be built the same way: one translation over the
common skeleton of the pair of normal forms that SepTT identifies,
producing the readback term and its relation together.

So obligation 5 is not a routine check. It should be merged with WP2
into a single relational readback. This is now the most delicate item
in the plan, ahead of the shadow-world formers.

### E23. A second risk: functoriality data against Open-Cong

E20 gives shadows reflexivity data `ρ : Co(s, s)`, i.e. functoriality
at function types. For opaque outputs it is supplied by the opaque
function. For shadows of *terms* it is built from the term. But
Open-Cong identifies `(box M)♭` and `(box N)♭` whenever `M ≡_¶ N`.
So every reading that stores `ρ_M` next to `PE(M)` must make `ρ_M` and
`ρ_N` judgementally equal. They are built from different terms, and
`Co` is proof-relevant.

Options:
- **(a)** Store no `ρ` for term shadows. Rebuild functoriality only
  where a cast needs it, from the normal form at that site. The cost is
  stability under substitution, the §24.3 problem in a new place.
- **(b)** Make `ρ` part of the relational (binary) translation of E22.
  It is then compared up to the relation rather than judgementally.
- **(c)** Show that casts under `¶` along paths through opaque functions
  only need `ρ` in its *structural* component, which is regular
  (E21). Then `ρ := (?, now refl)`-style data is determined by the
  value, and Open-Cong is safe. This needs an analysis of where
  coarse casts are reached under `¶`.

Option (c) is the first to try. Coarse casts are only reached off
`refl`, through phantom or funext paths. Under `¶` such paths come from
crisp data, and their structural component is then usually defined.

### E24. Resolving E23, a fix for `♯`, and where both routes now meet

**E23 resolved (per-term route): no `ρ`.** Coarse casts can go through
standard readings instead of stored functoriality:
```
coarse_cast_C(e, x̂) := lift_{C ŷ} (transport_{Std_C} (unlift e) (unlift x̂))
```
- `Std_C` is `C`'s standard reading as a function of standard inputs.
  In the per-term route standard readings are compositional, and a
  crisp variable `F` carries its standard value `x_F`. So
  `std(El(F ŷ)) := El(x_F (unlift ŷ))` factors through `unlift` *by
  construction*. The pack's `lift`/`unlift` are transported along the
  `R''` path between `std(s_F ŷ)` and `x_F (unlift ŷ)`.
- On invalid data, which only occurs under `¶`, the cast is undefined,
  and the shadow world allows that.
- Phase-0 crisp terms have valid data, so their shadows stay defined,
  and `R''` still holds.

Shadows then carry no functoriality data, and Open-Cong is safe.

**The universe condition at `♯` (for any route): two-mode validity.**
- Ordinary `♯A` values can only be eliminated crisply: `sel` needs a
  crisp argument. So give `♯A` validity `⊤` in ordinary positions and
  `V_A` in crisp ones:
  - crisp variables of `♯A` come from `♭♯A`, whose validity is `V_A`;
  - `♭`-introduction only sees crisp terms, which satisfy `V_A` by the
    fundamental lemma;
  - weakening from crisp to ordinary is monotone.
- An opaque output at `⌜♯A⌝` may then be lifted to an *undefined*
  shadow. At `⌜♭♯A⌝` the standard reading is the valid raw data, with
  structural identity, so `lift` is trivial.

This removes the `♯` half of E21's obstruction. `Param` still needs
its identity checked: if `Id(Param I, F, G)` is structural on (shape,
validity family), the same trick (standard := valid raw data) works.

**The common core of both routes.**
- **Model** (standard := `unlift ∘ raw`, forced by Eq-Structural):
  coarse casts need a raw family to *respect* coarse paths. At `U` that
  respect is proof-relevant data, which Eq-Structural forbids storing.
  Squashing it into SProp loses the path.
- **Per-term readback** (compositional standard readings): CONV needs
  coercions, and their coherence needs 2-cells in `U` (E22).

Both are the same problem: proof-relevant coherence at `U`.

**A candidate argument for E22's 2-cells.** The paths to be compared
relate annotation-variants of the same normal form. They differ only
in the annotations of eliminators applied to the *same* neutrals.
- Each canonical path is built uniformly in those neutrals, by `J` or
  `case` on them, and is `refl` at canonical values.
- So two such paths are equal: abstract the neutrals together with
  their free endpoints (based path spaces), eliminate, and reduce both
  to `refl`.
- This needs every construction to be *uniform* in the neutrals: no
  inspection of their normal forms. The uniformity translation and a
  readback defined by structural recursion are uniform in this sense.
- To be written precisely as: *any two canonical paths between
  readbacks of SepTT-equal normal forms are equal, by the same
  induction as identity extension (`uniformity.md` §3.6)*.

### E25. E22's coherence reduces to one point of the uniformity proof

Look at the paths in E22's square separately.
- **The substitution paths `σ`.** The readback commutes with hereditary
  substitution *judgementally* for every SepTT reduction it creates,
  with one exception:
  - Π/Σ β, `J`-β, `♭`-β (`ε = fst`), `unbox ∘ box`: these are MLTT's own
    or definitional;
  - casts on `refl` in the shadow world: regular (E21);
  - the exception is H-β, which is a path in E10(d)'s contractible
    based space.

  So the `σ`s are H-β paths, and every 2-cell between them exists
  because the space is contractible.
- **The conversion paths `γ`.** If the uniformity relation is built as a
  *binary parametricity translation on the common skeleton*, defined on
  all pairs of skeleton-equal terms (not only on normal forms), then it
  commutes with substitution and with the lockstep reductions. So
  `γ' ≡ γ[u]` *as relations*.
- **What is left.** The passage from relations to paths is
  `π_T` ("identity extension", `uniformity.md` §3.6). It is defined by
  recursion on the *presentation* of `T`.
  - Substitution can change the presentation, from a neutral `El n` to
    a structural code.
  - `π` then commutes only up to the presentation equivalence
    (§3.5).
  - So the remaining 2-cells are exactly the *naturality of the
    presentation equivalence*. That is `uniformity.md` §5 item 1,
    already flagged there as the delicate point.

**So obligation 5 (coherence) and WP2 (uniformity) meet at one lemma.**
> **(Nat)** The presentation equivalences
> `⟦X⟧(x₁,x₂) ≃ Id(tr_{X^r} x₁, x₂)` are natural in substitutions that
> turn a neutral code into a canonical one. The two composites of
> equivalences around each such square are equal, as maps between
> identity types.

(Nat) involves maps between identity types, i.e. 2-cells at `U`. It is
provable by `J` on the neutral code's path once that path is
generalised with its endpoint. This is the "abstract the shared
neutrals" argument of E24, now located at a single lemma.

### E26. Proof sketch for (Nat)

**Setting** (`uniformity.md` §3). A code pair `X₁ ≍ X₂` in term
position has a path `X^r : Id(U, X₁, X₂)`. For a canonical code,
`X^r` is `ap` of the code former along the component paths. The
presentation equivalence
`E_X : ⟦X⟧(x₁,x₂) ≃ Id(tr_{X^r} x₁, x₂)` is defined by recursion on
`X`. At a neutral code it is the identity, since the relation *is*
the transport presentation there.

**Statement.** Let `n` be a neutral code with path `n^r`, and `σ` a
substitution taking `n` to a canonical code `c`. Write `E_n[σ]` for the
identity at `Id(tr_{c^r} x₁, x₂)`. Then each type built from `n`, read in
the two orders, gives two maps that are equal:
- first substitute and then use `E_c`;
- or first use `E` at the enclosing former and then substitute.

The two composites
`⟦T[n:=c]⟧ → Id(tr_{T^r[σ]} ·, ·)` are equal, pointwise in the two
arguments.

**Sketch.**
1. Every construction involved is *uniform* in the component paths of
   `c`: the relations, `E`, transports along `ap` of formers. None
   inspects those paths. So the statement can be generalised. Replace
   each component path `A^r : Id(U, A₁, A₂)` by a variable, together
   with its right endpoint `A₂`: a based path space.
2. By `J`, it suffices to take every component path to be `refl`. Then
   `c^r` is `ap` of a former along `refl`, which is `refl`, and every
   transport is the identity.
3. With all paths `refl`, `E_c` is identity extension at `c`
   (`uniformity.md` §3.6). Both composites become identity extension
   followed by identities. They agree by the induction that defines
   identity extension, which is itself by recursion on `c`.
4. At Π and Σ components, funext enters. Funext is taken as an
   equivalence (`uniformity.md` §1), and `happly ∘ fe = id` gives the
   needed 2-cells. At proposition components both sides are
   propositions. At `U` components, the relation is `Id_U` by
   definition, so `E` is the identity.

**What needs care.**
- Step 1 requires that the *endpoints* `A₂` can be abstracted. They may
  occur in the types of later variables of the pair context, so the
  generalisation must abstract the whole telescope that depends on
  them. This is standard, but has to be done uniformly.
- Step 3 uses identity extension being definitionally `refl`-preserving
  on diagonal *variables*. On diagonal pairs reached by substitution it
  only holds up to a path (§3.6, "up to a path"). The 2-cells are then
  one level up, and step 2 is repeated there.
  - With no conditional relations (the ghost-free case), these
    higher-level paths again live in based path spaces, so the
    recursion terminates at the depth of the type.
  - I have not checked that this terminates for codes nested in `U`
    inside `U`.

**Status.** (Nat) looks provable by this generalise-then-`J` pattern.
It is the single place where the absence of UIP has to be paid for.
Writing it out in full is the next concrete task for WP2 and for
obligation 5 together.

### E27. From (Nat) to E22's 2-cells; a mechanised step

**The 2-cells come from (Nat) by `ap`.** (Nat) is stated
propositionally. Up to a path, the relation proof of a substituted
term equals the substituted relation proof converted along the
presentation equivalences `E`. The readback's coercion paths are `π`
(identity extension) applied to relation proofs. So two routes give
two coercion paths, and these are equal by `ap π` of the (Nat) path.

Each remaining type mismatch is then repaired by one more transport,
along `ap` of the family over that 2-cell. Nothing depends on the
2-cells in turn, so the regress stops.

**(Nat) itself** is an induction on terms. It uses only that each `E`
is an equivalence, with its two homotopies:
- variables: by the definition of `E` at `El c`;
- λ and application: `E`'s action on relational application;
- `J`: `ap` of `E` on identity types.

No coherence between the homotopies is used.

**Mechanised.** `coq/theories/PresentationPi.v` is standalone, and its
only axiom is funext, taken as an equivalence through
`functional_extensionality_dep_good`. It defines the structural
relation and the transport relation of a Π-code pair with *arbitrary*
component paths `Ar : A₁ = A₂` and `Br`.
- `E`: the two relations are equivalent. The proof generalises the
  component paths, uses `J`, and uses `fe`'s computation rule
  (`tr_PiPath_refl`).
- `apply_nat`: `E` commutes with application, which is the case the
  induction needs at application nodes.

**Remaining for (Nat):**
- `E` at Σ (`ES`) and at Id (`EI`) are now mechanised too, for
  arbitrary component paths; sums follow the same pattern;
- at `U`, which is the identity;
- at neutral codes, which is the identity by definition;
- writing out the induction on terms, including `J^r`;
- the telescope caveat of E26 (abstracting endpoints that later
  variables depend on).

### E28. `Param` in the per-term readback

E24 left open whether `Param` needs the "standard = valid raw data"
trick. In the per-term readback it does not:
- **Ordinary values.** `Param(I)` reads as `I → U`, with
  `plam i. T ↦ λi. ⌜⟦T⟧⌝` and `F·a ↦ ⟦F⟧ ⟦a⟧`. `Param`-β then holds
  judgementally (Π-β).
- **Identity.** `Id(Param I, F, G)` reads as `Id(I → U, F, G)`. That has
  at least the paths SepTT has, which is all the readback needs. An
  opaque output may be a non-uniform path. The term can only transport
  along it, and MLTT's `J` reads that.
- **Crisp values** come through `⌜♭Param I⌝`. They are packed with a
  shadow: a shape pack independent of `i`, a validity family, and a
  standard family `I → U`, related by `R''`. `Param`-Irr only constrains
  the carrier of `F·a`, which is the shape pack and independent of `a`.

§28.4's `Param` failure was a failure of faithful copies, i.e. of the
universe condition for a model. It does not affect the readback.

### E29. Two more checks of the shadow world: a correction and a gap

**Correction: the standard component of a shadow code.** E10(d) said
shadow codes "carry a standard code", and that this is sound "because
code equality never collapses under `¶`". The second part is wrong.
- Codes containing SepTT-equal but MLTT-distinct subterms are `¶`-equal,
  and even phase-0 equal (Eq-Contracted). An example is
  `⌜Id(Bool→Bool, f, h)⌝` against `⌜Id(Bool→Bool, g, h)⌝`, with `f`, `g`
  the paper's annotation variants.
- So the standard component cannot be the standard *reading* of the
  code.
- **Fix.** Compute it from *raw* values:
  `std(⌜Id(A,a,b)⌝) := ⌜Id(std A, unlift |a|, unlift |b|)⌝`, and
  `std(⌜Π A B⌝) := ⌜Π(x : std A). std(B(lift x))⌝`. It is partial, an
  element of `L U`.
  - It is `¶`-invariant, because raw values are.
  - The prop codes in code positions are raw data: the contracted layer
    of `ℙ` holds the SProp.
  - It needs no W-types, since it is computed alongside the raw
    interpretation.
- For a term code `c`, the standard reading `⟦c⟧` and `unlift_U |c|`
  are related by a path from the fundamental lemma. `Σ x. R''(x, |c|)`
  stays a singleton.

**Gap: logical relations stored in packs, against H's transport.**
- **Why packs need more than `R''`.** The fundamental lemma for crisp
  terms applies a crisp variable's shadow `s_z` to *raw*
  interpretations `|a|`, not to `lift ⟦a⟧`. So the pack of a crisp
  variable must carry the *logical* relation `Rel_A(x_z, s_z)`, and not
  only `R''` (`unlift s ↓ x`).
- **Why that breaks H's transport.**
  - Packs built by `♭`-introduction then contain fundamental-lemma data
    `FL(a) : Rel_A(⟦a⟧, |a|)`.
  - H's transport moves `(⟦a⟧, |a|, FL a)` to `(⟦b⟧, |b|, FL b)` along a
    shadow path, so it needs a path `tr FL(a) = FL(b)`.
  - `Σ x. Rel_A(x, s)` is a singleton at types without `U` in positive
    positions, where `Rel` is propositional.
  - At `A → U` it is not: `Rel_{A→U}(F, F̂)` contains a path
    `F x = unlift(F̂ x̂)` for *every* raw `x̂` related to `x`, and there
    are many such `x̂`.
- **What would close it.**
  - (a) The readback consumes packs only through `R''`, and the
    fundamental lemma never stores `Rel` in terms. This seems to need
    shadows that respect the coarse identity (E20's `ρ`), which E23/E24
    removed.
  - (b) A coherence lemma like (Nat): the `Rel`-witnesses compared by
    H are *canonical*, built by the fundamental lemma, and canonical
    witnesses at `U` agree by the identity-extension argument. This is
    unclear for opaque packs, whose witnesses come from the opaque
    function.
  - (c) Restrict which `Rel`-components are stored. Positive-`U`
    positions keep only the "`lift`-instance" component, which is a
    singleton, and the fundamental lemma recovers the others by
    transport where needed.

  (c) looks most promising. It needs the fundamental lemma to apply
  shadows of crisp variables at `U`-valued positions only to arguments
  that are coarsely equal to lifted ones, and to transport the result
  along the path from the arguments' standard values.

This again puts the difficulty at proof-relevance at `U`, now on the
shadow side.

### E30. E29's gap made precise: what H-η and ♭-β force on packs

**Two facts used below.**
- Eq-Contracted is admissible in every context. So two terms that are
  both typed at phase 0 and equal under `¶` are equal at phase 0, and
  have the same phase-0 normal form. Only *type* equality is coarser
  under `¶` (Prop-Collapse, the type congruences, shape transparency).
- Shape transparency makes `♭A`, `♯A`, `○A` and `A` equal types under
  `¶`. So a shadow carrier of a type may depend only on its shape.
  Nothing that refers to `⟦B⟧` can occur in the carrier of `B → C`.

**(F1) H-η forces packs to be propositional over the shadow.**
- H-η makes `Id(♭A, a♭, b♭) ≃ Id(♭○A, (box a)♭, (box b)♭)`. The
  equivalence is derivable in SepTT, so the readback must build it for
  *variables* `w₁ w₂ : ♭A` too, whose packs are arbitrary elements of
  the reading (an opaque `φ ⌜♭A⌝` returns any of them).
- Hence the map `⟦♭A⟧ → ⟦♭○A⟧` must be an embedding *provably in
  MLTT*.
- If `⟦♭○A⟧ ≃ |A|`, then `⟦♭A⟧ ≃ Σ(s : |A|). P(s)` with `P`
  proposition-valued. `R''` passes this test, since `Σ x. R''(x, s)` is
  a proposition. The logical relation does not, as E29 found.

**(F2) ♭-β forces *respect* at `U`-valued function types, as data.**
- Take a crisp `F : B → U` with shadow `s_F`, and a crisp `g : B`.
  ♭-β and compositional standard readings give a path in `U`:
  ```
  val(s_F)(⟦g⟧) = std(s_F |g|),   with val(s_F)(x₀) := std(s_F (lift x₀))
  ```
  Some choice of `val` is needed, and any choice meets the same problem.
- In general `|g| ≠ lift ⟦g⟧`. `|g|` is the raw term, and it may be
  defined on junk inputs where `lift ⟦g⟧` is not.
  - Example: `B = U → Bool` and `g = λX. true`. Then `|g| = λ_. now
    true`, but `lift⟦g⟧ X̂` is undefined when `std X̂` is undefined.
- So `std ∘ s_F` must *respect* the pair `(|g|, lift⟦g⟧)`, which is
  a path in `U`.
- **A bad shadow.** Fix a junk code `X̂ᵇ` and let
  `s(ĝ) := code(El(def(ĝ X̂ᵇ) → Bool))`.
  - It is valid for E19's partial pointwise `Co`, since `Co` is
    undefined at `X̂ᵇ`.
  - It gives `(⊤ → Bool)` at `|g|` and `(⊥ → Bool)` at `lift⟦g⟧`.
  - These are provably distinct in MLTT + funext.
  - Any reading of `♭((U → Bool) → U)` that admits this `s` breaks ♭-β.

  So the respect data must come with the pack. By (F1) it cannot sit
  in `P`; it must sit in `⟦♭○A⟧`.
- The problem already arises at `B = Bool → Bool`: there `|λx. true|`
  and `lift(λx. true)` differ at the undefined input.
- At `B = U` it does not: `Co_U` is total on codes with defined
  standard components.

**(F3) Respect cannot be part of the carrier.** Shape transparency rules
it out.
- Respect is indexed by pairs with equal `unlift_B`, and `unlift_B`
  depends on `⟦B⟧`. That is not shape.
- The only shape-defined relation available is `Co`. E19 shows it must
  be partial pointwise, and then (F2)'s bad shadow is `Co`-respecting.
- So E20's `ρ`, removed in E24, does not come back in a usable form.

**Candidate: respect data in `⟦♭○A⟧`, computed per normal form.**
- **The reading.** Let
  `⟦♭○A⟧ := Σ(s : |A|). W(s)` and
  `W(s) := Σ(D : SProp). D → Resp_A(s)`, where:
  - `Resp_A(s)` is the respect data, indexed by `unlift_A`. It is
    defined because `A` is a crisp *phase-0* type in H's premise, so
    `⟦A⟧` exists.
  - `D` will be `def(unlift_A s)`.
- **The packs.**
  - `(box M)♭` is read from the `¶`-normal form of `M`. In the
    per-normal-form readback this makes Open-Cong automatic, which
    answers E23 for this data: it never needed a strict model.
  - `a♭` is read as `(|a|, W(box a), ⟦a⟧, R'')`. So H is `ap` of the
    pack along a path in `⟦♭○A⟧`, and the embedding (F1) holds.
- **Junk box bodies.** Example: `M = λy. ⌜Id(Bool, y X̂ᵇ, true)⌝`.
  - Such an `M` has `D = ⊥` and no respect obligation.
  - Monotonicity of term shadows in definedness suggests that every
    `M` with `D` true respects.
  - The suggested argument: `Rel(x₀, x̂)` implies `lift x₀ ⊑ x̂`, and
    shadows cannot observe undefinedness, since SepTT has no "catch".
- **The open point.** Substitution stability. `Resp` is `U`-path data,
  so `readback(M)[σ]` and `readback(M[σ])` must agree up to paths
  *between respect data*, i.e. 2-cells in `U`.
  - This is the (Nat)/E22 coherence again, now on the shadow side.
  - The hope is that the respect paths are built from presentation
    equivalences, so the argument of `uniformity.md` §6 applies.

**Status.** Obligation 3 is not routine. The shadow side needs its own
coherence argument for `U`-valued crisp functions. This is the third
place where proof-relevant coherence at `U` appears: E22/E25 on the
standard side, E24's model route, and now here.

### E31. Resolution of E29/E30: monotonicity in the definedness order, in the carrier

E30's (F3) assumed that respect has to be indexed by `unlift`-equality.
It does not. A *directed* relation suffices, and that relation is
shape-defined.

**The definedness order `⊑`.** It is defined by shape on raw carriers:
- **At `L X`:** `(x ⊑ y) := Π(d : def x). Σ(d' : def y). val x d =
  val y d'`.
- **At function shapes:** pointwise.
- **At codes:** `Ĉ₁ ⊑ Ĉ₂` consists of
  - a path `std Ĉ₁ ⊑ std Ĉ₂` (proof-relevant);
  - a relation `Het` between `|El Ĉ₁|` and `|El Ĉ₂|`;
  - a proof that `Het` implies `⊑` of the `unlift`s along that path.

  Reflexivity uses the shape order of `|El Ĉ|`.

`⊑` refers to no standard reading of a *type*, only to the `std`
components of codes, which are element data. So `♭B`, `♯B`, `○B` and
`B` get the same `⊑` (shape transparency), and so do all propositions
(Prop-Collapse).

**Monotonicity in the carrier.**
- `|Π(x : B). C| := Σ(f : Π x̂. |C x̂|). Mono(f)`, where `Mono(f) := Π x̂
  ŷ (r : x̂ ⊑ ŷ). f x̂ ⊑_r f ŷ`, heterogeneous over `C`'s action on `r`.
- Shape-defined, so (F3) does not apply.
- Every former's raw interpretation is monotone, with its `Mono`
  computed compositionally:
  - SepTT has no "catch", so undefinedness cannot be observed;
  - `bind`, pairing, application and code formers are monotone.
- Monotonicity is a strict part of the model: `Mono(λx. t)` is `t`'s
  action on `⊑`, so β and η hold on the nose. Transitivity of `⊑` is
  used only in the meta-level fundamental lemma.

**`lift` is the bottom of its fibre.**
- `lift` and `unlift` are monotone, by `bind` and by pointwise
  application to lifts.
- **Deflation lemma.** If `R''(y₀, x̂)`, i.e. `unlift x̂ ↓ y₀`, then
  `lift y₀ ⊑ x̂`.
  - The proof is by induction on shape.
  - At functions, `lift y₀ x̂' = lift(bind(unlift x̂', y₀))`. When
    `unlift x̂' ↓ z₀`, this is `lift(y₀ z₀) ⊑ x̂(lift z₀) ⊑ x̂ x̂'`: the
    first step by IH, the second by `Mono(x̂)` at `lift z₀ ⊑ x̂'`, using
    the IH at the domain.
  - When `unlift x̂'` is undefined, `lift` gives `⊥`, which is below
    everything.

**Packs need only `R''`.**
- Take `⟦♭A⟧ := Σ(s : |A|)(x : ⟦A⟧). R''(x, s)`.
- `R''` at function types holds exactly at lifted arguments, since
  `unlift f̂ := λy₀. unlift(f̂ (lift y₀))`.
- So `Σ x. R''(x, s)` is a proposition, and `⟦♭A⟧ ↪ |A| = ⟦♭○A⟧`
  satisfies (F1).
- H is `ap` of the contractible pack along a carrier path, as
  originally planned. Paths in `|A|` include paths of `Mono` data, and
  nothing compares those with anything else.

**Fundamental lemma, application case.** Claim:
`R''(⟦f⟧⟦a⟧, |f| |a|)`.
1. IH for `a`, then the deflation lemma, give `lift⟦a⟧ ⊑ |a|`.
2. `Mono(|f|)` gives `|f|(lift⟦a⟧) ⊑ |f| |a|`. For a crisp variable
   `f`, the `Mono` comes from the carrier element in its pack. For
   opaque packs it is whatever `φ` returned, and that is enough.
3. `unlift` is monotone, and the IH for `f` gives
   `unlift(|f|(lift⟦a⟧)) ↓ ⟦f⟧⟦a⟧`.
4. So `unlift(|f| |a|) ↓ ⟦f⟧⟦a⟧`.

The `U`-paths are composites of `Mono` paths and `R''` paths, built at
meta level and never compared. E30's bad shadow
`s(ĝ) = code(El(def(ĝ X̂ᵇ) → Bool))` is not monotone: it would need a
path `(⊥ → Bool) = (⊤ → Bool)`. So it is not in the carrier.

**A bonus: coarse casts become model-internal.**
- E24's coarse cast used per-term standard readings of the motive.
- With `Mono`, `std(C x̂) = std(C ŷ)` along a coarse path `e` can be
  built inside the model. It is the composite of three paths:

  | step | path | justified by |
  |---|---|---|
  | 1 | `std(C x̂) = std(C (lift (unlift x̂)))` | `Mono(C)`, deflation |
  | 2 | `std(C (lift (unlift x̂))) = std(C (lift (unlift ŷ)))` | `ap` along `unlift e` |
  | 3 | `std(C (lift (unlift ŷ))) = std(C ŷ)` | `Mono(C)`, deflation |

  Each step is defined when `std(C (lift (unlift x̂)))` is. That is the
  partiality the shadow world already allows.
- So the shadow world may now be a shape-directed *model* of the
  `¶`-theory, with no per-term inputs.
- The `std` components of codes are raw-computed (E29), so retagging is
  not needed.

**What remains for obligation 2** (now: "shadow model with `⊑`"):
- define the heterogeneous `⊑` at `U` and its `Het` relations for each
  code former (`Π`, `Σ`, `Id`, `El`, `○`, `♭`, `♯`, `∀`/`∃`, `Param`,
  `GenP`);
- give `Mono` for each term former, and check β/η and the
  shape-transparency term rules on `Mono` components (`a♭ ≡ a`,
  `sel M ≡ M`, `unbox r ≡ r` are raw identities, so their `Mono` is the
  same);
- check that the structural-vs-coarse choice in `cast` is monotone. A
  coarse result is below the structural one, by deflation, when the
  two agree at the standard level.

Obligation 3 (the fundamental lemma) is then routine at the level of
`R''`.

*Mechanised (shallow, `coq/theories/MonotoneShadows.v`).* It covers
the non-dependent fragment, with booleans, the universe as `L Type`,
and arrows. The results are `defl`, `app_conv`, `pack_prop` and
`bad_not_mono`; only funext is assumed. The heterogeneous order at
codes, i.e. the `Het` relations for `El` of varying codes, is not
covered.

### E32. E31 in the dependent case: the shadow world as a directed reflexive-graph model

**Function shapes: the order in logical-relation form.**
- Take `f ⊑ g := Π a a'. a ⊑ a' → f a ⊑ g a'`.
- Then `Mono(f)` *is* `f ⊑ f`, and the carrier is the self-related
  maps: `|Π| := Σ f. f ⊑ f`.
- This is a reflexive-graph (relationally parametric) model, in the
  style of Atkey–Ghani–Johann, with "more defined" as the relation.
- The pointwise order of `MonotoneShadows.v` is equivalent on
  monotone maps.
- The logical-relation form makes reflexivity *judgemental*
  (`projT2`), and the `Het` of a Π-code at reflexivity is then
  judgementally the shape order.
- No transitivity is used inside the model. `le_trans` is an operation
  defined by shape, used by the deflation lemma and by the meta-level
  fundamental lemma; no law about it is needed.

**Codes.** `Ĉ₁ ⊑ Ĉ₂` is a record with four fields:
1. `p : leL(std Ĉ₁, std Ĉ₂)`: a path where the left side is defined;
2. a relation `Het : |El Ĉ₁| → |El Ĉ₂| → Type`;
3. `Het z₁ z₂ → Conv(unlift z₁, v) → Conv(unlift z₂, tr_p v)`;
4. `Het (lift_{Ĉ₁} v) (lift_{Ĉ₂} (tr_p v))`: lifts are related.

Field 4 is needed for the Π case of field 3: the domain is probed at
lifts.

| code former | `Het` |
|---|---|
| `Π` | `Π z₁ z₂. Het_A z₁ z₂ → Het_B (f₁ z₁) (f₂ z₂)` |
| `Σ` | componentwise |
| `Id`, Bool, `○`, `♭`, `♯` | by the shape order of the carrier |
| `GenP X` | the generic `leL` of unlifts, transported along `p` |

Reflexivity of a code is `(leL_refl, shape order of |El Ĉ|, …)`.

**Dependent monotonicity.** For `f : Π x̂. |El(Ĉ x̂)|`:
- `Mono(f) := Π x̂ ŷ (r : x̂ ⊑ ŷ). Het_{Mono(Ĉ) r}(f x̂, f ŷ)`. It is
  indexed by the family's own monotonicity, so the `std` path used is
  canonical.
- The fundamental lemma's dependent application case composes two
  paths:
  - `R''_U(⟦C⟧x, Ĉ(lift x))`;
  - the path of `Mono(Ĉ)(defl)`.

  The `R''` of the result is taken relative to that composite. Field 3
  makes this consistent by construction.

**Identity carriers: the order is squares.**
- At `Co_U` the coarse components are paths `std X̂ = std Ŷ`. Over
  `X̂₁ ⊑ X̂₂` and `Ŷ₁ ⊑ Ŷ₂` (paths `p_X`, `p_Y` where defined), the
  order on coarse components is a commuting square
  `p_Y · e₁ = e₂ · p_X`, i.e. 2-cell data in `U`.
- It is shape-defined, and nothing has to be proved about it. It only
  has to be *produced* by the monotonicity of terms that build paths.
- Higher identity types give higher cubes, by the same shape
  recursion.

**Casts must be monotone in the path: a compatibility witness.**
- `cast(e, x̂)` picks the structural transport when `e.struct` is
  defined and the coarse cast otherwise.
- If the carrier allows an arbitrary pair `(c, now s)`, then `e₁ = (c,
  ⊥) ⊑ e₂ = (c, now s)` gives casts with different standard parts, and
  `J`-terms lose monotonicity.
- **Fix:** the structural component carries its agreement with the
  coarse one,
  `RawId(x̂, ŷ) := Σ(c : Co(x̂, ŷ)). L(Σ(s : x̂ = ŷ). c = co(s))`,
  where `co(s)` is defined by `J`, so `co(refl) ≡ co_refl`.
- `refl := (co_refl, now(refl, refl))`. So `cast(refl, x̂) ≡ x̂` still
  holds judgementally (E21's regularity), and H is still `J` on the
  structural component.
- **Monotonicity of the switch.** For `e₁ ⊑ e₂` with `e₂ = (c₂, now(s,
  q))` and `x̂` fixed, the switch is the chain
  `coarse(c₁, x̂) ⊑ coarse(c₂, x̂) = coarse(co s, x̂) ⊑ transport_s x̂`:
  - the first step is monotonicity of `coarse` in `c`;
  - the middle equation is `q`;
  - the last step is deflation, because `unlift(transport_s x̂) =
    tr_{co s}(unlift x̂)` by `J` on `s`.

  Monotonicity in `x̂` as well follows by composing this with
  `transport_s`'s own monotonicity, using the operation `le_trans`.
- Phantom paths (E19) are lifted standard paths with an undefined
  structural component, so they are unaffected.

**Status of obligation 2.**
- The shadow world is a directed reflexive-graph model with partiality,
  inside MLTT + SProp + funext (+ propext for `SProp`, if wanted).
- Its components are:
  - raw carriers, by shape;
  - the order, by shape, proof-relevant at codes and identity carriers;
  - `Mono` as reflexivity;
  - codes carrying `std`, raw-computed, and `Het`;
  - casts that are regular on `refl`, with coarse casts built
    internally from `Mono` (E31).
- What is left is the former-by-former write-up, now with a fixed
  pattern for each former: carrier, order, `Mono`, `lift`/`unlift`,
  `defl`.

*Mechanised.* `MonotoneShadows.v` checks the parts of E32 that carry
the argument:
- `CLe`, the order between codes, with E32's fields 1–4 and two
  compatibility fields with the partiality algebras: `Het` absorbs
  `alg` on the left, and is preserved by `alg` on the right whenever
  `D` holds. The compatibility fields are needed for `lift`, which
  binds over a partial `unlift`.
- `CLe_refl` is the shape order.
- `CLe_arr` shows the arrow code former is monotone.
- `app_convD` is the dependent application case: convergence holds up
  to the composite of `R''_U` at the lift and the family's own `std`
  path.

### E33. Correction to E31: monotone carriers fail at `♭`-positions

**The failure.** The standard reading of `♭A` contains the shadow:
`⟦♭A⟧ = Σ(s : |A|)(x : ⟦A⟧). R''`. So `unlift_{♭A}(â) = (â, …)` is not
monotone. If `â ⊑ â'` are distinct valid shadows, they unlift to
distinct packs, for example `â = lift(λ_. true)` and `â' = |λ_.
true|` at `A = U → Bool`.

Three consequences:
1. **Lifts at `♭`-domains are not monotone.**
   - Take a standard `F : ⟦♭A⟧ → U` that separates `â` from `â'`, e.g.
     `λw. φ' ⌜♭A⌝ w` with `φ'` opaque. It has no monotone shadow.
   - So E31's carrier `Σ f. Mono f` at `♭A → U` has no `lift F`.
   - But `unlift` at `(♭A → U) → C` probes at `lift F` for *every*
     standard `F`.
2. **Monotone carriers also over-identify.**
   - If the carrier at `♭A → Bool` held only monotone maps, then for
     `|p₁| ⊑ |p₂|` the crisp terms `t₁ = λh. h p₁` and
     `t₂ = λh. h p₁ ∧ h p₂` would get path-equal shadows.
   - Their standard readings differ at a separating `F`, against the
     embedding (F1).
3. **Code formers are not monotone in `♭`-typed arguments.** `std(⌜Id(♭A,
   â, b̂)⌝) = Id(⟦♭A⟧, unlift â, unlift b̂)`, and `â ⊑ â'` gives no
   path between `unlift â` and `unlift â'`.
   - An SProp guard cannot help: a squashed `â = â'` gives no path.
   - Requiring totality for `♭`-validity does not help either. Crisp
     terms built with coarse casts along packed paths are legitimately
     partial at junk inputs, and they must still be `♭`-introducible.

So E31's lemmas hold in their fragment, which has no `♭`: that is what
`MonotoneShadows.v` checks. But the order needed for respect is not
shape-defined in general. At `♭`-positions it must be *equality*, and
shape cannot see `♭` (ST-♭).

**What survives.**
- At `♭`-domains no respect is needed. Lifts there are exact
  (`lift_{♭A} p = p.s`), so the application case of the fundamental
  lemma uses no monotonicity.
- At probes no respect is needed either. `lift F` evaluates through
  `unlift`, and `unlift |g| ↓ ⟦g⟧` is the induction hypothesis.
- Respect is needed only for *packed* function shadows (crisp
  variables) with relevant codomain, at the pairs `(lift⟦g⟧, |g|)`.
- The right relation is `unlift`-equivalence. It is type-directed: at
  `♭`-positions it is equality, elsewhere agreement at lifts.

**Consequence: E30's placement is forced.**
- Respect is type-directed data, so it is not part of a carrier.
- By (F1) it lives in `⟦♭○A⟧ := Σ(s : |A|). W(s)`, where
  `W(s) := Σ(D : SProp). D → Resp_A(s)`, `D := def(unlift_A s)`, and
  `Resp` is indexed by `unlift_A`-equivalence of *valid* arguments.
- `(box M)♭` is read per `¶`-normal form, so Open-Cong holds.
- The application case is E30's: `x_F ⟦g⟧ = std(s_F |g|)` by
  `Resp_F(|g|, lift⟦g⟧)`, which needs `unlift |g| = unlift(lift⟦g⟧)`
  and holds by the induction hypothesis.

**The crux, stated once.** This is *shadow-side coherence*: for a box
body `M` and a substitution `σ` of crisp variables,
```
Resp(nf(M))[σ]  =  Resp(nf(M[σ]))      (paths between U-paths)
```
- Both sides are `U`-paths `std(|M[σ]| x̂) = std(|M[σ]| ŷ)`. Their
  endpoints agree judgementally, because the shadow world is a strict
  model.
- Each side is built by `ap` of code formers along `unlift` paths, with
  the neutral crisp variables' packed `Resp` as the only base cases.
- This has the same form as E22's standard-side 2-cells: canonical
  paths built uniformly in shared neutrals. E24 and E25 treat those by
  abstracting the neutrals over based path spaces, then (Nat).
- **Conjecture (Nat♭).** The `Resp`-construction is natural in the
  neutrals' packs, in the sense of `uniformity.md` §6. If it holds, the
  two sides are equal by the same induction.

Obligation 3 is therefore: the fundamental lemma at the level of `R''`,
plus `Resp` per `¶`-normal form, plus (Nat♭).

### E34. Where (Nat♭) is needed, and why a semantic `Resp` should give it judgementally

**Where substitution meets `Resp`.**
- Normal forms contain no `flet` over a canonical `t♭`, which would be
  a redex. So crisp variables are bound over neutrals, and their `W`
  are variables.
- A crisp variable is replaced by a *term* in exactly two places:
  - H's result type `C[e/p, b/u]`;
  - the type of H's base case, `C[refl/p, a/u]`.
- The readback needs a *path* between `readback(C)[pack(b)/u]` and
  `readback(C[b/u])`. These are types that differ in embedded
  `W`-components, so it needs 2-cells between `Resp` data, i.e.
  between paths in `U`.
- This is existence of 2-cells, not a coherence between transports.
  E22-style coherence then applies on top, as on the standard side.

**Make `Resp` semantic, not syntactic.**
- E30 computed `Resp` from the `¶`-normal form to get Open-Cong.
  Suppose instead `Resp` (and the `R''`-respect of subterms it uses) is
  a *compositional interpretation of terms* that validates β and η
  judgementally.
- Then `Resp(M[σ]) ≡ Resp(M)[Resp σ]` judgementally (the substitution
  lemma of a compositional interpretation).
- `Resp(¶nf M) ≡ Resp(M)` judgementally, provided `Resp` validates the
  `¶`-*reductions* used by normalisation.
- Reading `(box M)♭` through `¶nf(M)` then gives both:
  - Open-Cong, by uniqueness of normal forms;
  - substitution stability, by the two judgemental equations.
- So (Nat♭) holds on the nose, and no 2-cell argument is needed.

**Why this need not break on `¶`'s type collapse.** `Resp` is
type-directed through `unlift`, so the worry is Prop-Collapse and ST at
the type level. But every `unlift` that `Resp` uses is directed by:
- a *code*, which is element data: `std(⌜Id(Â, t₁, t₂)⌝)` uses
  `unlift_Â`, and `El Â`'s link comes from `Â`; or
- the phase-0 type of a crisp variable or of the box body's binder,
  which is fixed by `A` in `♭○A`.

Codes are never collapsed. Prop-Collapse and ST are type-level only.
- **Example.** `y♭ ≡ y` under `¶` (ST-♭-Intro). Inside a code
  `⌜Id(♭A', y♭, c♭)⌝` the `unlift` is directed by `⌜♭A'⌝` on both
  sides, and the raw values agree. So `Resp` agrees.
- **Junk.** Error points and terms at collapsed types reach `Resp`
  only through codes whose `std` is undefined at lifts. There the
  guard `D = def(unlift s)` is false, and no `Resp` is required.

**Checks still to do.**
1. **The `¶`-reductions.** Check that each one used by phase-`c`
   normalisation (`CNf.v`) preserves the semantic `Resp` judgementally:
   - β and η;
   - `sel M ↦ M`, `a♭ ↦ a`, `unbox r ↦ r`, `inst g a ↦ g`,
     `pack ↦ t`;
   - the `J`/H computation rules.

   The ST-erasures are raw identities on shadows and on the
   code-directed `unlift`s, so they should hold.
2. **Domain of definition.** `Resp` is partial, guarded by `D`, and its
   definedness must be stable under these reductions. It is `def` of a
   shadow, so this is immediate.
3. **Variables.** `Resp` at a crisp variable's type is the pack's `W`,
   a variable. Phase-0 binders give `unlift`-equivalence at their
   declared phase-0 types.

4. **Local binders: a risk.** On normal forms, `Resp` meets local
   binders only through `unlift` at codes and at crisp variables'
   domains. Both instantiate the bound variable at *lifts*, so no
   relation is needed at the binder's own type, which may be a
   collapsed `¶`-type.
   - A *compositional* `Resp` must also interpret redexes
     `(λz. t) a` with `z` at a `¶`-type. It would then need a relation
     at that type, and ST and Prop-Collapse forbid a type-directed one
     there.
   - So "judgementally" in E34 is only safe if `Resp`'s semantic domain
     for local variables is chosen *uniformly*, not by type. One
     option is to carry no relation and interpret a local variable only
     through its value at lifts.
   - Failing that, (Nat♭) falls back to an inductive 2-cell argument
     over hereditary substitution, as for (Nat) in `uniformity.md` §6.

### E35. `Resp` on `¶`-normal forms with directing types; a proof plan for (Nat♭)

**Definitions.** `A` is a phase-0 type in a crisp context.
- **The relation.**
  - At function types `B → C`: `RR_A(ŝ₁, ŝ₂) := Π y₀. RR_C(ŝ₁(lift
    y₀), ŝ₂(lift y₀))`, i.e. agreement at lifts.
  - At `U`: `std ŝ₁ = std ŝ₂`.
  - At data types: a path between `unlift`s.
  - At `♭A'`: a path of shadows, since lifts are exact.

  Composition of `RR` is path concatenation, because `RR` is literally
  a path between `unlift`s, pointwise at lifts.
- **Hereditary respect:**
  `Resp_{B→C}(ŝ) := Π(x̂ valid)(y₀)(c : unlift x̂ ↓ y₀).
  RR_C(ŝ x̂, ŝ(lift y₀)) × Resp_C(ŝ x̂)`.
  It is trivial at types with no `U`-valued positions, where everything
  is a proposition. Partial application then needs nothing more.
  - **FL application, by `Resp`.** For `F g g'`:
    ```
    std(s_F |g| |g'|) = std(s_F |g| (lift ⟦g'⟧))           Resp(s_F |g|)
                      = std(s_F (lift ⟦g⟧) (lift ⟦g'⟧))    RR from Resp(s_F)
                      = x_F ⟦g⟧ ⟦g'⟧
    ```

**Computing `Resp(M)` for a `¶`-normal box body `M`.**
- It is computed by recursion on `M`, with *directing types* passed
  down from the use site.
- A subterm needs `RR`-respect in the box body's variable `y` only in
  three places:
  - as an argument of a code former, where it is directed by the code
    (element data);
  - as an argument of a crisp variable `F'`, where it is directed by
    `F'`'s phase-0 domain;
  - recursively under those.
- Local binders met on the way are instantiated at `lift z₀` of the
  directing type, by `std` at Π-codes and by `RR` at function types.
  So the binder's own `¶`-type is never consulted. This settles E34's
  caveat 4: normal forms have no redexes, so no relation at a
  collapsed type is ever needed.
- **Neutral cases.**
  - A crisp-variable head `F' t` uses `Resp_{F'}` from the pack's `W`.
  - A local-variable head `z t` with `z := lift z₀` evaluates through
    `unlift |t|`, so it uses `RR` of `t`.
- **Junk.** Junk enters only under a false guard `D`.

**(Nat♭): proof plan.** The claim, at H's substituted motive:
`Resp(¶nf(M[b/u])) = Resp(¶nf M)[pack(b)/u]`, as paths between
`U`-paths.
- It goes by induction along hereditary substitution, as for (Nat)
  (`uniformity.md` §6).
- **Occurrence `u t`.** The right side uses
  `Resp_{¶nf b}(|t|[x̂], ⟦t⟧y₀, …)`. The left side has
  β-reduced `¶nf b`'s body at `t`, and recurses through it.
- **Key lemma: the λ-case.** For the body `T` of `λz.T`,
  ```
  Resp(T[t/z]) = Resp_{λz.T}(|t|[x̂]) · Resp_{λz.T}(|t|[lift y₀])⁻¹
  ```
  - The right side detours through `lift(⟦t⟧ y₀)`.
  - Every `Resp` path is `ap` of `std`-formers along `RR`-paths, and
    `RR`-paths compose by concatenation.
  - So the lemma follows from functoriality of `ap` (`ap_f(p·q) =
    ap_f p · ap_f q`) and naturality of homotopies. The induction is
    on `T`.
- **Base data.** The other base data are the fundamental lemma's own
  paths at `U` (`R''_U`). By the same argument they need naturality
  under hereditary substitution, which is part of (Nat♭).
- **What is not needed.** No naturality is needed for paths in *sets*:
  data types and propositions.

So (Nat♭) has the same form as (Nat), with the presentation
equivalences replaced by `RR`-paths. Writing it out is the next
paper-level task for obligation 3.

### E36. A hole in E35: raw `std` of codes cannot see `W`

**The hole.**
- `⟦♭A⟧ = Σ(s : |A|)(w : W_A(s))(x : ⟦A⟧). R''` contains the
  respect data `w`, which is not determined by `s`.
- But the shadow model computes the standard component of a code from
  *raw* values (E29): `std ⌜Id(♭A, â, b̂)⌝ = Id(⟦♭A⟧, unlift_{♭A} â,
  unlift_{♭A} b̂)`. That needs a full pack from the raw shadow `â`
  alone, `w` included, and `unlift_{♭A}` cannot produce it.
- **Where it bites.** At `A` with a `U`-valued function position, where
  `W` is real data: e.g. the crisp code `⌜Id(♭(B → U), F♭, G♭)⌝` and
  its elements, which are structural paths between code-valued crisp
  functions.
  - Using a `W`-free reading inside `std` makes `R''_U` fail for these
    codes.
  - Reading `Id(♭A, …)` `W`-free in the readback breaks `J` at motives
    over `♭A`, which need `W` of the variable.
  - `ap` of the forgetful map is not an embedding, so H-η fails at
    `♭(Id(♭A, …))`.

**A tempting fix, and why it fails.**
- **The idea.** Compute the standard component of box bodies per
  `¶`-normal form, `rd(¶nf M) : L⟦A⟧`. Here `rd` is a syntax-directed
  partial readback, with proofs as definedness: `rd(⋆ : P) := later
  ⟦P⟧ id`. Then `std` is never raw, and E30's respect problem
  disappears, since `rd(u g)` uses `x_u`, never `s_u`.
- **Why it fails.** `rd` is not stable under substitution. Take `M = u
  ⋆` with `⋆ : 𝟎`, an error point under `¶`, and substitute
  `u := λx. 𝟏` (`FunextDerivation.v`'s `f`):
  - `rd(¶nf(M[σ])) = rd(𝟏) = now ⊤`, because β under `¶` discards `⋆`;
  - `rd(¶nf M)[σ] = bind(later ⊥ …, …)`, which is undefined.

  The raw model has no such problem: the raw value of `⋆` is `tt`, and
  `unlift(|f| tt) = ⊤`. That is why the standard component must come
  from *raw evaluation* at proof positions. This is the original reason
  for `unlift`/`R''`.

**The constraint triangle.** Three requirements now pull against each
other:
1. **β-stability under `¶`.** It needs standard components obtained by
   raw evaluation, at least at "exact" positions: proof arguments, and
   `♭`-positions, where `lift` is exact.
2. **Respect (E30).** It needs `W` at `♭(B → U)`-positions, and `W` is
   type-directed data (E33).
3. **Shape transparency.** It keeps `W` out of raw carriers.

**The direction now being explored.**
- Make the glue `W_A(s)` contain *all* the standard information about
  `s`, standard value included: `⟦♭A⟧ = ⟦♭○A⟧ = Σ s. W_A(s)`, up to
  the `D`-guard. H-η is then immediate.
- Compute `W` per normal form, but *hereditarily through raw
  evaluation*. The glue of a function takes the raw argument with its
  glue: `W_{B→C}(s) := Π(x̂ : |B|)(w : W_B(x̂)). W_C(s x̂)`. Then a neutral
  `u t̄` is glued by applying `W_u` to the raw `|t̄|` with their glue,
  which is substitution-stable because the raw part is.
- **The open question.** Proof arguments must not block. The glue at a
  proposition cannot be a proof, since error points have none, so
  `W_{P → C}` must avoid demanding one. A candidate: `W_P(tt) := 𝟏`,
  with the standard value of a `P → C` function recorded separately
  and related only at real proofs.

### E37. Redesign: a partial, proof-relevant glue over a purely raw shadow model

E36's triangle has a way out. The standard side of crisp data does not
have to be extracted from raw values (`unlift`/`std`). It can be
*carried*, as a hereditary, partial, proof-relevant logical relation
over the raw model, which we call the **glue**. It lives in the
readings of both `♭A` and `♭○A`.

**1. Raw model.** It is shape-only and strict, and has no standard
components at all.
- **Codes** are raw shapes. There is no `std`, no links, no
  `lift`/`unlift`.
- **Identity** is structural only: `RawId(x̂, ŷ) := L(x̂ = ŷ)`.
- **Casts** transport along a defined structural component, and are
  undefined otherwise. Axioms such as `fe` are interpreted as
  undefined.
- **Strict model.** It is a strict model of the `¶`-theory (ST,
  Prop-Collapse, Open-Cong, Eq-Structural, Eq-Contracted♯, `J`-β, H-β),
  because everything is raw and shape-directed.

**2. Glue.** For a phase-0 type `A` and a raw value `s : |A|`,
`W_A(s) := Σ(m : L⟦A⟧). Rel_A(m, s)`, defined hereditarily:

| `A` | `Rel_A(m, s)` |
|---|---|
| propositions | `𝟏`. The proof is in `m`'s definedness, so error points do not block |
| data types | `m` agrees with `s` where both are defined |
| `B → C` | a glue function plus coherence (below) |
| `U` | a *relation*: a standard partial code `m` with a relation `R : El m → |El Ĉ| → Type`, in the style of relational parametricity |
| `El Ĉ` | the relation stored in `Ĉ`'s glue |
| `♭A'` | the pack of the shadow: equality of raw parts, plus `A'`'s glue |
| `○A'` | `𝟏` |
| `♯A'` | SProp |

The function case is
`Rel_{B→C}(m, ŝ) := Σ(ap : Π(x̂ : |B|)(w : W_B(x̂)). W_C(ŝ x̂)). Coh(m, ap)`.
- `ap` is the glue at *raw* arguments.
- `Coh` says that `ap` agrees with `m` at standard arguments: if
  `w.m ↓ y` and `m ↓ f`, then `(ap x̂ w).m ↓ f y`, and likewise for the
  relations. This is E30's respect, now an ordinary part of the
  relation.

**3. Readings.** `⟦♭○A⟧ := Σ(s : |A|). W_A(s)` and
`⟦♭A⟧ := Σ(s : |A|)(g : W_A(s))(x : ⟦A⟧). Conv(g.m, x)`.
- `β : ⟦♭A⟧ → ⟦♭○A⟧` has propositional fibres, so it is an embedding,
  and H-η holds (`HReadback.v`).
- There is **no SProp component** in the readings: definedness lives
  inside `L`. So no `Id_Ω`-loops arise, and nothing like UIP for Ω is
  needed.
- **Boxes.** `(box M)♭ ↦ (|M|, W(¶nf M))`, where `W(¶nf M)` is computed
  by the glue's fundamental lemma on the `¶`-normal form, with
  directing types from `A` (E35).
- **Crisp phase-0 `a`.** `a♭ ↦ (|a|, W(¶nf a), ⟦a⟧, FL_a)`.

**4. How the earlier problems resolve.**
- **E30** (respect at `U`-valued crisp functions). This is the `Coh`
  component of a crisp variable's glue. The fundamental lemma uses it
  at `F g` as `Coh_F` applied to `(|g|, W_g)`.
- **E33** (`♭`-positions). There is no shape-defined order, so the
  problem does not arise. At `♭`-positions the glue relation includes
  equality of raw parts.
- **E36** (raw `std` cannot see `W`). Codes have no raw `std`. A code's
  standard part is in its glue, which is built from the arguments'
  glue, packs included. So `⌜Id(♭A, F♭, G♭)⌝` reads to `Id` of full
  packs.
- **β-stability under `¶`** (E36's counterexample). The glue of `u ⋆`
  is `ap_u(tt, (later ⟦P⟧ id, ⋆))`. Proofs enter only through
  definedness, and `ap` is evaluated at the raw `tt`. For
  `u := λx. 𝟏`, `ap(tt, …)` is the glue of `𝟏`, namely `now ⊤`, the
  same as after β. Both sides are computed by the same recipe.
- **E29** (logical relation in packs against H's transport). The
  relation now sits in `⟦♭○A⟧` too, so H's path carries it, and no
  2-cell between relation witnesses is needed for H.

**5. What remains.**
- **(a) The glue's fundamental lemma**, for crisp phase-0 normal forms
  and for `¶`-normal box bodies (with directing types), with
  `Conv(W(ε v₀).m, ⟦v₀⟧)` for phase-0 `v₀`. Proofs come from `v₀`, via
  Lemma E.
- **(b) (Nat♭) for the glue.** Naturality under hereditary
  substitution, needed at H's substituted motive. The chain-rule
  argument of `shadow-world.md` §4 carries over, with glue paths in
  place of `RR`-paths.
- **(c) The universe glue.** It is relation-valued, so coherence at
  `U`-valued functions relates relations (paths in a Π-type of
  `Type`). This is only data: no identity extension is required of the
  glue.

This supersedes the shadow-world design of E29–E35 in the following
points:
- `std` and links on raw codes;
- `R''` against raw `unlift`;
- `W` as a separate respect component.

`shadow-world.md` is to be rewritten accordingly. The Coq checks keep
their value:
- `HReadback.v` (the embedding argument) applies unchanged;
- `ChainRule.v` is used by (b);
- `MonotoneShadows.v` and `PartialShadows.v` remain as records of the
  earlier designs.

### E38. Refinement of E37: the raw component can be dropped; `⟦♭○A⟧` is the glue itself

**Observation.** In E37 the glue relation `Rel` compares raw and
standard parts, but nothing uses that comparison:
- the glue's `ap` needs only the argument's *glue* to compute the
  result's glue;
- `Coh` compares glue at arguments with the same standard value.

So `Rel` can be `𝟏`, and then the glue `G_A` does not depend on the
raw value. Raw values were kept for structural identity. But the
readback has no faithfulness obligation: it only has to be well typed
per term, and respect judgemental equality up to paths. The glue
already provides everything else:
- **Open-Cong.** It is computed per `¶`-normal form.
- **The β-stability that raw evaluation gave (E36).** The glue
  interprets functions as functions on *partial* arguments, so error
  points are undefined values, not blockers.

**The glue `G_A`.** It is a partial, junk-sensitive standard
interpretation, by phase-0 type, with directing types for `¶`-normal
forms:

| `A` | `G_A` |
|---|---|
| propositions `P` | `L(Box ⟦P⟧)`; `⋆ ↦ later ⟦P⟧ box` |
| data types | `L⟦A⟧` |
| `U` | `L U` |
| `El T` | partial elements of a partial code: `Σ(D : SProp). D → Σ(e : def m_T). El(val m_T e)` |
| `Π(x:B).C` | `Σ(ap : Π(w : G_B). G_C(w))(m : L⟦Π B C⟧). Coh(ap, m)` |
| `Σ` | the dependent product of glues |
| `Id(A, a, b)` | the partial identity of the endpoints' glue |
| `♭A'` | partial packs (below) |
| `○A'` | `𝟏` |
| `♯A'` | `L(Box ‖⟦A'⟧‖)` |

In the `Π` row, `Coh(ap, m) := Π w y. Conv(w, y) → Conv(ap w, m ·
y)`, with hereditary `Conv`. At `U`-valued positions this is data:
paths in `U`. It is E30's respect.

**Readings.** `⟦♭○A⟧ := G_A` and
`⟦♭A⟧ := Σ(g : G_A)(x : ⟦A⟧). Conv_A(g, x)`.
- `Σ x. Conv(g, x)` is a proposition: at Π it is `Conv` of the
  `m`-component, and elsewhere `pack_prop`. So `β` is an embedding,
  and `HReadback.v` applies.
- `(box M)♭ ↦ G(¶nf M)`, and `a♭ ↦ (G(¶nf a), ⟦a⟧, FL_a)`.

**Three checks.**
- **♭-β at `(F g)♭`.**
  `Conv(ap_F(G g), x_F⟦g⟧)` follows from `Coh_F` applied to
  `Conv(G g, ⟦g⟧)`.
- **FunextDerivation** (`f = λx:𝟎. 𝟏`, `g = λx:𝟎. 𝟎`). The glue
  separates them, since it sees the undefined argument:
  `ap_f(⊥) = now ⊤ ≠ now ⊥ = ap_g(⊥)`.
  - `φ(f♭) ≡ (box 𝟏)♭` holds on readings, because `G(u ⋆)[f/u] =
    ap_f(later ⊥ …) = now ⊤ = G(𝟏)`.
- **β-stability in general.** `ap` of a λ-glue is the body's glue at
  the argument's glue. So the glue of a redex is the glue of its
  contractum, by construction.

**Consequences.**
- **No raw model, codes or casts are needed** in the readback.
  `PartialShadows.v`'s partial erasures survive as the *shape* of `G`.
- **Remaining obligations:**
  - (a) the glue's fundamental lemma on phase-0 and `¶`-normal forms,
    including `Coh` for λ-terms. That is "the glue of a body respects
    `Conv` of its variable", an induction producing `U`-paths;
  - (b) (Nat♭), i.e. naturality of the `Coh` data under hereditary
    substitution, needed at H's substituted motive. The chain rule of
    `ChainRule.v` applies.

### E39. An obstruction common to E29–E38: ○-Cong forces non-respecting elements into `♭○(B → U)`

Let `B` be a type whose crisp elements can differ "in junk" while
being standard-equal: `B := 𝟎 → ℙ`, with `f := λx. 𝟏` and
`g := λx. 𝟎`, as in `FunextDerivation.v`. Let `T := B → U`.

**Three forced facts.**
1. **Junk-sensitivity.** The reading of `♭○T` must separate glues that
   differ only on error-point arguments.
   - *Why.* `φ(f♭) ≡ (box 𝟏)♭` for `φ z := flet u = z in (box(u ⋆))♭`.
     This holds by β under `¶`, which discards the error point `⋆ : 𝟎`.
     So the reading of `u ⋆` at `u := f` must be `now ⊤`, although
     `⋆` has no standard value.
   - Consequently a function's reading must be defined on undefined
     arguments, i.e. junk-sensitive (E36, E38).
2. **Respect.** The reading of a crisp `F : T`, as a pack in `♭T`, must
   carry *respect*: proof-relevant paths in `U` between
   `F`'s glue at junk-different but standard-equal arguments.
   - *Why.* By ♭-β at `(F g)♭`, the standard value `x_F ⟦g⟧` must agree
     with the glue of `F g`, i.e. `F`'s glue at `g`'s glue (E30).
   - For an opaque pack, this data can only come from the reading.
3. **Non-respecting elements in `♭○T`.** By ○-Cong, `○(♭B → U) ≡ ○(B →
   U)`, since `♭B ≡ B` under `¶`. So for a crisp `G : ♭B → U`:
   - `(box G)♭` is an element of `♭○T`;
   - by Open-Cong it equals `(box(λx. G(x♭)))♭`.

   `G` may separate the packs of `f♭` and `g♭`, which are different
   standard values of `♭B`. Then `(box G)♭`'s glue does *not* respect
   `B`'s standard equality. One example is
   `G := λp. ⌜Id(♭B, p, f♭)⌝`.

**The conflict.** H-η requires `⟦♭T⟧ → ⟦♭○T⟧` to induce equivalences
on paths, i.e. to be an embedding. By (2), `⟦♭T⟧` carries respect data
`Coh`, and that data is a type of paths in `U`, not a proposition. By
(3), `⟦♭○T⟧` cannot uniformly carry `Coh`. So `Coh` must be dropped by
`β`, and then `β`'s fibres contain `Coh`, which is not a proposition.
- **Making `Coh` optional in `⟦♭○T⟧` does not help.** Whether it is
  present is not stable under H's substitution of crisp variables. For
  example, `(box(λx. u(x♭)))♭` with `u := λp. flet v = p in K v`
  becomes respecting after `flet`-β under `¶`.

**Status.**
- Every design so far has a per-normal-form reading of `♭○A` and an
  MLTT-internal reading of `♭A` that embeds into it. All of them
  founder here: E29–E35 through raw `std`, E37–E38 through glue.
- The obstruction involves exactly:
  - proof-relevance of `U` (respect is not a proposition without UIP);
  - junk-sensitivity forced by β under `¶`;
  - ○-Cong identifying `○(♭B → U)` with `○(B → U)`.

  Over a base with UIP, `Coh` is a proposition and the conflict
  disappears.
- **Resolved by E40.** There is no counterexample at dimension ≤ 1
  (groupoid model). The conflict comes from comparing respect with a
  standard value; raw path actions with `SProp` validity avoid it.
- **Not yet known:**
  - whether a cleverer reading avoids it, e.g. with readings of `♭○T`
    that are not per-normal-form;
  - whether SepTT + funext proves an MLTT statement that MLTT + SProp
    + funext does not. A candidate would have to use H-η at `♭(B → U)`
    for such a `B` to force respect paths to be canonical.

### E40. The counterexample hunt from E39 fails, and the failure shows the fix: raw path actions with partial paths

**1. Ordinary data cannot reach the crisp side.** Any counterexample has
to be built from closed crisp constructions that are handed to opaque
functions from the statement.
- `♭`-intro checks its body in `Γ, 🔒♭`. There an ordinary variable of
  `Γ` is visible only through `look_flat`/`clookup`, which needs `¶`
  in `Γ` itself (`cl_phase`). A `¶` added *after* the lock does not
  reach left of it. So `(box x)♭` is not typable for an ordinary `x`,
  and there is no map `A → ♭○A`.
- Under `🔒♯` every variable is crisp (`cl_sharp`). So `x ↦ ((box
  x)♭)♯ : A → ♯(♭○A)` exists, and H can be used on ordinary data
  *inside* `♯`. But only a crisp `M : ♯C` can be eliminated, so these
  results stay in `♯C`.
- Under `¶` everything is crisp, but those results stay in `○C`.
- So an MLTT statement's proof meets crisp data only as closed crisp
  terms, `λ`-bound variables of `♭`-type, and opaque `φ ⌜♭T⌝`. This is
  the readback's situation, so a counterexample is exactly a closed
  crisp configuration that no reading can match.

**2. Dimension ≤ 1: the groupoid model rules it out.**
`groupoid-model.md` §1–§5 and §9 give a model of SepTT + funext in raw
categories with error paths and proof-relevant PERs. Its MLTT fragment
is the Hofmann–Streicher groupoid model, with `U₀` univalent for sets.
Its rows are sketched (§4), and H is checked raw at identities. So no
MLTT statement that fails in the groupoid model is provable, and UIP at
`U₀` in particular is not. Here is how the model meets E39's three
forced facts.
- **Junk-sensitivity.** Raw functors are defined at `err`. For `B :=
  𝟎 → ℙ`, `|B| = {f, g}`, and the only raw path `f → g` is `ε`.
- **Respect.** `ε : f → g` is *valid* in `B`, since `𝟎` has no valid
  point, so `B` is contractible. A valid `F : B → U` sends it to a
  valid raw path `F(ε) : F f → F g` in `U`, a bijection. Respect is
  **part of the raw point `F`**: its action on raw paths.
- **Non-respecting elements of `♭○T`.** In `♭B` only identities are
  valid, so `ε` is not. A crisp `G : ♭B → U` still *has* a raw action
  `G(ε)`, but it need not be valid. For `G p := ⌜Id(♭B, p, f♭)⌝`, `Id`
  acts on `ε` by `e ↦ r ∘ e ∘ ε† = ε`, an invalid pair of maps.
  `○` makes every raw point valid, so `(box G)♭` is a point of `♭○T`,
  and `○-Cong` holds because `♭B` and `B` have the same raw category.
- **Why there is no conflict.** Every point of `♭○T` carries a raw
  path action uniformly. `♭T` is the subset whose action preserves
  validity, and validity is a proposition. So `β : ♭T → ♭○T` is an
  embedding, since both are discrete. E39's
  "making `Coh` optional is not substitution-stable" does not arise:
  the raw action is computed compositionally from the term, never by
  asking whether the term respects. E39's example
  `(box(λx. u(x♭)))♭` with `u := λp. flet v = p in K v` has raw action
  `u(ε) = K(ε)`, before and after `flet`-β.

So E39 is not an obstruction to conservativity. It is an artefact of
designs in which respect is *compared with a standard value*, which
makes it extra data in `β`'s fibre. In the model, respect is raw data
that every element has, and *validity* is the proposition.

A counterexample at dimension ≥ 2 is not excluded by the groupoid
model, which truncates `𝕋_n` for `n ≥ 1`. But nothing in E39's
mechanism depends on dimension, and the readback fix below uses MLTT's
own identity types for the higher structure.

**3. The fix for the readback: glue types with partial raw paths.**
This keeps E38, the glue per `¶`-normal form, and separates it as the
groupoid model does: the glue *types* and raw paths are determined by
shape, and validity is a predicate that depends on the full type.

0. **Shape-only glue types (a correction to E38).** `○-Cong` makes
   `⌜♭○P⌝ ≡ ⌜♭○Q⌝` for any propositions `P`, `Q`. So `G_P` cannot be
   E38's `L(Box ⟦P⟧)`: for `⊤` and `⊥` these are not equivalent. The
   same argument applies to every type former, through
   Prop-Collapse and the type congruences. Hence:
   - `G_A` and `R_A` are determined by the shape of `A`;
   - the proposition `P` lives in the validity predicate
     `def_P(⋆) := ⟦P⟧`;
   - `G_P := 𝟏`, as in the groupoid model, where every proposition has
     the raw category `{⋆}`. `¶`-normal forms erase proofs, so the glue
     of a proof term is `⋆`.
1. **Raw paths are partial paths.** Each glue type comes with a family
   `R_A(w, w')` of *raw paths* and a reflexivity `r_w`:
   - data and `U`: `R(w, w') := L(Id(w, w'))`, with `L X := X ⊎ Σ(D :
     SProp). D → X`, and `r := now refl`;
   - propositions: `R := 𝟏`;
   - `Π(x:B).C`: `R(g, g') := Π w. R_C(g w, g' w)`, over *all* glue
     points, with no naturality;
   - `Σ`: componentwise, with transport in the family (below);
   - `Id_A(a, b)`: `G := R_A(a, b)`, the groupoid model's "points of
     `Id` are raw paths", with `R := L(Id)` (codiscrete in the model);
   - `♭A'`, `♯A'` and `○A'`: as for `A'`. These change validity, not raw
     structure.

   The error path is `later ⊥ (λ_. ·)`. Every glue type is an
   `L`-algebra, closed under `later D (λd. x)`, since `L` types are and
   `Π` and `Σ` are pointwise. So **types act on raw paths**: transport
   along `ρ` is `later (def ρ) (λd. tr (val ρ d))`. This is the groupoid
   model's §1.2, and `algA` in `MonotoneShadows.v` is the same
   structure. There is a map `idtoR : (w = w') → R_A(w, w')`, defined
   by `J` from `r`.
2. **Function glue carries a raw path action.**
   `G_{Π(x:B).C} := Σ(ap : Π w. G_C(w))(apR : Π w w' (ρ : R_B(w,w')).
   R_C(tr_ρ(ap w), ap w')). apR(r_w) = r_{ap w}`.
   The last component is data. It makes `apR ∘ idtoR = idtoR ∘ ap`,
   by `J`. There is no standard component `m` and no `Coh`.
3. **Validity**, type-directed, on points (`SProp`) and on raw paths:
   - points: `def` at `L` types; `⟦P⟧` at propositions;
     `(Π w. def w → def(ap w)) ∧ (Π w w' ρ. valid_B ρ →
     valid_C(apR ρ))` at `Π`, where `valid_U ρ := def ρ`; `⊤` at `○A'`; as for `A'` at `♭A'`;
   - paths of `A` not under `♭`: `def ρ` at `L`, `⊤` at propositions,
     and `Π w. def w → valid_C(ρ w)` at `Π`, i.e. valid at valid
     points only;
   - paths of `♯A'`: `⊤` between valid points. `♯in(a)` acts on paths
     as `a` does, which is arbitrary on paths of `Γ` (groupoid model
     §1.5);
   - paths of `♭A'`: `valid_{♭A'}(ρ) := def(ρ.2) ∧ valid_{A'⁻}(ρ)`,
     where `A'⁻` strips an outer `♯` (and `valid_{○A}⁻ := ⊤`). So `ρ`
     carries a defined identity component (item 4), and its pointwise
     part is valid in the underlying type. These are the identities, as
     in the groupoid model, and validity is still an `SProp`.
     - *Why the second conjunct.* `λz:♭♯A. flet u = z in sel u` has the
       identity raw action, because it is the identity under `¶`. So a
       path valid in `♭♯A` must be valid in `A`. With `def(ρ.2)`
       alone, `ρ = (junk, now refl)` would be a counterexample.
     - Every use of a variable of `♭`-type is covered by the two
       conjuncts:
       - formers over `♭`-codes use `ρ.2`;
       - formers over ordinary codes use the pointwise part;
       - formers over `♯`-codes use only the endpoints, since
         `⟦♯A'⟧` is a proposition;
       - `○` needs nothing.
     - `idtoR e` is valid in every `♭X`, since `r` is defined
       pointwise.
   - So a function out of `♭A'` owes only `valid(apR ρ)` for such `ρ`.
     That reduces to `apR(idtoR e)`, which equals `idtoR(ap e)` and
     is valid. **A crisp `G : ♭B → U`
     owes nothing at a junk path `f → g`.**

   `unlift : (g : G_A) → def g → ⟦A⟧` reads the standard value, and
   `lift : ⟦A⟧ → G_A` (with `def ∘ lift`) goes back:
   - at `Π`, `unlift g d := λy. unlift(ap_g(lift y))(…)`, and
     `lift x` has `ap w := later (def w) (λd. lift(x (unlift w d)))`;
   - at propositions, `unlift` is the identity on `⟦P⟧`;
   - at `♭A'`, `⟦♭A'⟧` is itself `Σ g. Box(def g)`, and `unlift` is
     the pairing, which is injective. So `Ψ` there is `idtoR` of a
     path of glues, as validity in `♭A'` requires.

4. **Code formers act on raw paths by partial *paths* in `U`.** E38's
   glue of a code is a partial standard code (`G_U := L U`). Raw paths
   in `U` must therefore be partial paths, not pairs of maps as in the
   groupoid model. ♭-β at `(F g)♭` needs a path `unlift(ap_F(G g)) =
   unlift(ap_F(lift ⟦g⟧))` in `U`, and without univalence an equivalence
   does not give one. So a former must turn raw paths of its arguments
   into a partial path of standard codes. There are two cases.
   - **At ordinary positions.** Validity of raw paths is an `SProp`, so
     `Φ` can be used inside `later`. For example `⌜Id(B, x, f)⌝` acts
     on `ρ : R_B(w, w')` by `later (valid_B ρ ∧ def w ∧ def w') (λd.
     ap (λy. Id(⟦B⟧, y, ⟦f⟧)) (Φ ρ d))`.
   - **At `♭`-positions.** A pointwise family does not determine a path
     of glues, because the `apR` components are missing. So raw paths
     carry an **optional identity component**:
     `R_Π(g, g') := (Π w. R_C(ap_g w, ap_g' w)) × L(Id(G_Π, g, g'))`,
     and likewise at every shape whose `R` is not already `L(Id)`.
     - `idtoR e := (pointwise, now e)`.
     - `valid_{♭A'}(ρ)` is as in item 3, an `SProp`. Testing
       `Σ e. idtoR e = ρ` instead would not be a proposition, since
       `L(x = y)` is not a set without propext for `SProp`.
     - Formers over a `♭`-code act by `later (def ρ.2) (λd. ap … (val
       ρ.2 d))`.
     - `r` is `(r, now refl)`, so `apR(r) = r` can be met.
     - `ρ_{fg}` has no identity component, since `G f ≠ G g`. So
       `⌜Id(♭B, p, f♭)⌝` acts on it by an undefined path, as E39 (3)
       needs.
   `R` is still determined by shape, and `R_{♭A} = R_A` as `○-Cong`
   requires. ¶-normal forms keep modal code formers (`nfcC`), so the
   choice between the two cases is made by the code, not by the type of
   the variable.

**Readings.** `⟦♭○A⟧ := G_A` and `⟦♭A⟧ := Σ(g : G_A). Box(def g)`.
At `Id_{♭A'}(a, b)`, `def` of a point `ρ` is `valid_{♭A'}(ρ)`.
- `β` is the first projection, with `SProp` fibres. So it is an
  embedding, and `HReadback.v` applies unchanged.
- The counit `♭A → A` is `unlift`.
- `a♭ ↦ (G(¶nf a), FL_a)`. Here `FL_a : def(G(¶nf a))` is the
  fundamental lemma, and ♭-β's standard part is a path `unlift(G a) =
  ⟦a⟧` (Lemma E side).

**Checks.**
- **E39 (1), junk-sensitivity.** This is unchanged from E38, with the
  erased proof `⋆ : G_𝟎 = 𝟏`: `ap_f(⋆) = now ⊤ ≠ now ⊥ = ap_g(⋆)`, so
  `f♭ ≠ g♭` in `⟦♭B⟧`. Both are valid, since `def_𝟎(⋆) = ⊥`, and
  `unlift` sends both to the unique element of `⟦B⟧`.
- **E39 (2), respect.** The raw path `ρ_{fg} := λ⋆. later ⊥ absurd` in
  `R_B(G f, G g)` is valid in `B`, since validity of paths at `Π` is
  only asked at valid `w`, and `G_𝟎` has none. So for a valid crisp `F : B →
  U`, `apR_F ρ_{fg}` is a *defined* partial path, i.e. a path `F f = F
  g` in `U`. It is a component of `F`'s glue, not extra data.
- **E39 (3), `(box G)♭`.** `G`'s glue has `apR` computed by the
  fundamental lemma from `G`'s `¶`-normal form. For `G p := ⌜Id(♭B, p,
  f♭)⌝`, `apR_G ρ_{fg}` is `Id`'s action on `ρ_{fg}`, an undefined
  partial path in `U`. That is allowed: `ρ_{fg}` is not valid in `♭B`,
  since the glues of `f` and `g` differ (E39 (1)), so `ρ_{fg}` is not
  `idtoR` of any path. So `G`'s validity does not ask for it.
- **E39's substitution example.** `apR` of `flet v = p in K v` along a
  path in `p` is `K`'s `apR`, the same recipe before and after
  `flet`-β.
- **♭-β at `(F g)♭`, junk-different arguments.** `G g` and `lift ⟦g⟧`
  are valid with equal `unlift`. A hereditary map
  `Ψ : unlift w = unlift w' → R(w, w')` gives a *valid* raw path
  between them. It is defined at `Π` pointwise through `apR` of the
  arguments' lifts, as `unlift` is. Then `apR_F (Ψ …)` is defined, because `F`
  is valid, and its value is the respect path.
- **FunextDerivation.** `φ(f♭) ≡ (box 𝟏)♭` as in E38. `ρ_{fg}` is a
  valid raw path in `B`, but `φ` sees `♭B`, where it owes nothing.

**What remains.** The obligations are E38's, restated.
- (a) The glue's fundamental lemma, now with `apR` and `def`. Its new
  content is the raw path action of each former, and that terms
  preserve validity of paths. This is the groupoid model's "terms are
  raw functors" read in MLTT. The two maps `Φ : valid ρ → unlift w =
  unlift w'` and `Ψ` (above) are defined hereditarily.
- (b) (Nat♭): naturality of `ap`/`apR` under hereditary substitution,
  as before (`ChainRule.v`). Strictness of raw functoriality, the
  groupoid model's §7(1), becomes this coherence. Raw paths are
  `L(Id)`, so their 2-cells are paths in `U` as before, not new data.

**Status.** No counterexample. The hunt located the mistake in E37–E39:
respect was compared with a standard value. A second mistake, in E38,
was glue types that depend on propositions. The groupoid model shows the
alternative: shape-only glue with raw path actions, and type-directed
validity as a proposition. `L(Id)` makes this expressible in MLTT +
SProp without deciding definedness. `RawPathGlue.v` checks E39's example: `f_ne_g`, `respect`,
`G_valid_flat`, `G_not_valid`, `flat_embedding`, with no axioms.
Task: rewrite `shadow-world.md` around E38 + E40.

### E41. Refinements of E40 while consolidating (`crisp-readback.md`)

Three corrections were made while writing `crisp-readback.md` and the
checks `GlueTypes.v` and `RawPathGlue.v`.
1. **Glue types are shape-only.** E38's `G_P := L(Box ⟦P⟧)` breaks
   `○-Cong` at propositions, since `⌜♭○P⌝ ≡ ⌜♭○Q⌝`. Now `G_P := 𝟏`, and
   `⟦P⟧` is the validity of `tt`.
2. **Raw paths at data shapes need a value part.** A partial path of
   glue points cannot relate `later D k` and `now x` with equal values
   without propext for `SProp`. The value part carries a definedness
   transfer `def w → def w'` and a path of values, so that transport in
   `El` along `r` is the identity by η.
3. **A raw path is a sum, not a product.** It is either a partial
   identity or a value part, and the value part of an identity is
   derived from it (`Vof` in `GlueTypes.v`).
   - A product `(value, identity)` lets an opaque crisp path carry
     parts that disagree. It would then read back inconsistently at
     ordinary and at `♭`-positions, and agreement is not an `SProp`.
   - With the sum, validity in `♭A` is "is `inl` and defined", a
     decidable tag. Raw actions send `inl (now e)` to `inl (now (ap
     e))`, so `r ↦ r` holds judgementally. This avoids `later ⊤ (λ_.
     x) ≠ now x` in (Nat♭), where hereditary substitution contracts
     `J`/H-redexes on `refl`.
4. **Transport goes through the code's raw action**, not the path's
   identity. So a crisp `J` along `funext h` still has defined glue.

`GlueTypes.v` mechanises the generic links (`lft`, `unl`, `alg`, `Φ`,
`Ψ`) for data, propositions and non-dependent functions, and the
application case of the fundamental lemma (`app_FL`, no axioms).

### E42. A gap in (Nat♭)(b): opaque crisp functions need Φ-level functoriality

**The gap.** The raw-path chain rule of `crisp-readback.md` §9 (b) is
proved by induction on `N`. At `N = F M`, with `F` an *opaque* crisp
function into `U` (a variable, or an opaque `φ ⌜♭T⌝`), it needs
```
Φ(apR_F(Ψ(p · q))) = Φ(apR_F σ) · Φ(apR_F(Ψ q)),   where p = Φ σ.
```
- The left side acts on `Ψ(p · q)`, the right side on `σ` and
  `Ψ q` separately. These are different raw paths with the same `Φ`.
- For arbitrary valid glue data, `Φ ∘ apR_F` need not depend only on
  `Φ`, nor be functorial for `∘`.
- The groupoid model has both for free. Raw functors preserve
  composition strictly, and valid functors preserve `≈`, which is
  what equal `Φ` means there. In MLTT both are 2-cells in `U`, so they
  must be data.

**Is (b) needed at all?** FL(2) paths never enter glue: code glue uses
`unl` at leaves, and former actions use `Φ` of raw paths. They are
comparison paths, used where the readback compares `readback(C)[pack
b/u]` with `readback(C[b/u])`. But the readback inserts coercions at
mode switches of neutrals, along type substitution paths. After `flet`
over an ordinary `y : ♭A` is reduced by substituting `y := t♭`, these
paths involve FL paths. Coerced codes then sit inside types, and a
later substitution compares two coercions. This is E22's situation on
the crisp side, so (b) is needed in the same places as (Nat).

**The fix: raw 2-paths and a 2-dimensional raw action.** A first
attempt put `Φ`-level 2-cells in the glue: `Φ σ = Φ σ'` gives
`Φ(apR σ) = Φ(apR σ')`. That is not shape-level. `Φ` is type-directed:
at `Π` it goes through `lift` at the standard domain. So the data has to
live one dimension up in the *raw* structure, which is the groupoid
model's `≈` made proof-relevant.
- **Raw 2-paths** `R²_A(σ, σ')` between raw paths with the same
  endpoints: a partial identity `L(σ = σ')`, or a value part.
  - At `L`-shapes a value part is a partial 2-path between the paths
    of shape-level standard values. These are shape-level, since data
    and `U` have shape-level standard values.
  - At `Π` it is pointwise.
- **Function glue carries**
  - `apR₂ : R²(σ, σ') → R²(apR σ, apR σ')`;
  - `apR∘ : R²(apR(σ ∘ τ), apR σ ∘ apR τ)`;
  - `apR(r) = r`, as before.

  All of these are shape-level and present for every glue point, junk
  included. The embedding `⟦♭A⟧ ↪ ⟦♭○A⟧` is unaffected.
- **Type-directed links one level up.**
  - `Φ₂ : valid σ'' → Φ σ = Φ σ'`, for a raw 2-path `σ''`;
  - `Ψ₂ : Φ σ = Φ σ' → R²(σ, σ')`, valid.

  Validity of raw 2-paths is again an `SProp`, and valid functions
  preserve it.
- **Term glue** has `apR₂` and `apR∘` by induction on the normal form,
  as it has `apR`.
- **The chain rule** at an opaque `F`:
  - `Ψ₂` gives a valid raw 2-path between `Ψ(p · q)` and `σ ∘ Ψ q`,
    since their `Φ`s agree by facts 2 and 3;
  - `apR₂_F` carries it to a valid raw 2-path between the images, and
    `Φ₂` gives the 2-cell;
  - then `apR∘_F` and fact 2 split the composite.

  All of these are 2-cells; no 3-cells are needed, as in (Nat).
- **At set codomains** the 2-dimensional data is trivial.

Status: recorded in `crisp-readback.md` §2 and §9. At `U` the step is
mechanised: `chain_step` in `GlueDep.v` (no axioms) proves
`Φ(apR_F(Ψ(Φ σ · q))) = Φ(apR_F σ) · Φ(apR_F(Ψ q))` for an opaque valid
`F` with `apR₂` and `apR∘`. This is the old
"Resp naturality" of E34–E35, now in a form that is uniform over all
glue points.

### E43. Review findings, and a simpler route: the glue as a model on `nfC`, with `SProp` validity

**Independent review of `crisp-readback.md`** (11 Dec). Five findings.
1. **`G_U := L U` forgets shape.** `G_{El u}[G c/u]` is not `G_{El c}`.
   At `c := ⌜𝟎→ℙ⌝` the two types are not even equivalent. So H's
   motive at `pack(a)` and the reading of `d` live in different types.
   *Real.* Fix: **the glue of a code is a glue code**, i.e. a record
   with:
   - the shape structure (`G`, raw paths, `r`, `∘`, `†`, transport,
     `alg`);
   - the type-directed validity predicates and `unl`/`lift`;
   - a partial standard code.

   Then `G_U` is a universe of such records, one level up, and
   `G_{El X} := X.G`. It commutes with substitution judgementally.
2. **`valid_♭(inl (later D k))` cannot be preserved** by dependent
   transport, which goes through value parts. *Real.* Fix:
   - `valid_♭` is "is `inl (now _)`";
   - transport's identity clause is `eq_rect` along `e` directly, so
     "`inl` of `apd`" is typed judgementally.
3. **Term glue cannot supply `apR∘`** when both function and argument
   vary. That would need naturality of `Π` raw paths, the groupoid
   model's open point §7(1). A validity-guarded version would break
   `¶`-agreement. *Real.*
4. **`Φ ∘ Ψ = id` at `Π`** silently needs 2-dimensional data. *Real.*
5. **The dimension tower** (`R²` at `Id_U`, …) is not addressed.
   *Plausible.*

Findings 3–5 all come from (Nat♭)(b), the 2-cell coherence of the
per-normal-form readback, which mixes standard readings with glue.

**The simpler route.** Do not mix. Read *every* term through the glue,
and consult the standard world only once, at the end.
- **The glue of a term is computed on its `¶`-normal form `nfC`**, which
  is mechanised. `nfC` is a function of the term modulo judgemental
  equality (`conv_iff_nf_c`, `complete_c`, `CNfDet.v`). So
  judgementally equal terms have *identical* glue, and no uniformity or
  coherence argument is needed for SepTT's own conversions.
  - Shape-only-ness, including `○-Cong`, holds automatically, because
    `nfC` identifies exactly what `¶` identifies.
  - Codes keep propositions in term position (`nfcC`), so the glue
    code of a phase-0 type knows its propositions.
- **Validity is an `SProp`**, computed from the glue code of the
  phase-0 type. The **fundamental lemma** is proved by induction on
  *typing derivations*, which is possible because its statement is an
  `SProp`:
  ```
  Γ ⊢ t : A  ⟹  for every valid environment γ (and every valid
                 raw-path environment), G(nfC t)[γ] is valid at
                 G(nfC ⌜A⌝)[γ], and its raw action is valid.
  ```
  - **Conversion.** Phase-0 equal types have the same code normal form,
    hence the same glue code and the same validity predicate,
    judgementally.
  - **Rules with a `¶` premise** (box bodies, `○`-formation, type
    equalities under `¶`): `Γ, ¶` has no valid environments, so they
    are vacuous.
  - **Locks** change which raw paths are valid: under `♭`, identities;
    under `♯`, all.
  - **Application, `flet`, `J`, H.** These need the **substitution
    lemma**: `G(nfC(t[σ])) = G(nfC t)[G σ]`. It only needs to hold *up
    to a path* in the total space `Σ(c : glue code). c.G`, since
    validity is a predicate on that total space and `SProp`s
    transport along any path. Each step of hereditary substitution is
    matched by the glue judgementally (β, `flet`-β, `J`/H-β on `refl`,
    `case`/projections on constructors) or up to a path (`apR(r) = r`
    at variable glue, obtained by an η-wrapper that matches identities
    first). No 2-cells are needed.
- **The end.** For a closed SepTT term `t : S` with `S` in MLTT:
  - `d := FL(t) : def(G t)`;
  - `unl(G t, d) : std(G S)`;
  - a path `std(G S) = S` in `U`;
  - `t' := transport` along that path.

  The path `std(G S) = S` is the only place where the standard world
  meets the glue. It is a statement about the MLTT type `S` and the
  MLTT terms in it. `nfC` erased the propositions in type positions of
  their annotations, so this is the uniformity question of WP2,
  specialised to a unary relation between an MLTT normal form and the
  standard part of its glue. At erased positions both sides are
  `SProp`s.

**What this removes.**
- WP3, phase-0 normal forms: `nfC` and an induction on derivations
  replace them.
- The per-normal-form readback with inserted transports, and its
  coherence (Nat).
- (Nat♭).
- E42's 2-dimensional raw action, and `Φ ∘ Ψ`.
- Respect itself is no longer used. `Ψ` and respect were needed only
  to compare glue with standard readings in the middle of a term.

Raw paths and their validity stay: they are what makes `J` valid, since
a family applied along a valid raw path gives a valid raw path of codes.

**What remains.**
- (i) The glue on `nfC` normal forms: glue codes; raw paths as
  identity-or-value-part sums, with `valid_♭ := inl (now _)`; former
  actions.
- (ii) The substitution lemma, up to total-space paths.
- (iii) The `SProp` fundamental lemma over derivations, rule by rule.
- (iv) `std(G S) = S` for MLTT types: WP2, unary. The binary proof in
  `uniformity.md` §3–§9 adapts. Whether the unary version needs a form
  of (Nat) at its `J` case is to be checked.

**Why the semantic route was thought closed** (`conservative-model.md`
§25.2), and why that does not apply here:
- *"Split interpretations are not faithful on `U`".* That objection
  is about reading `El X` as `Σ(raw). validity`, which turns paths in
  `U` into equivalences. Here the standard code is a separate
  component of the glue code, and raw paths of `U` carry paths of
  standard codes.
- *"Raw round trips fail".* No round trip is needed: only `unl` at
  the end.
- *"The universe condition for `♯` and `Param` codes"* (E21,
  `conservative-model.md` §28.4). That concerns interpreting SepTT's
  `U` *by* the base's `U`. Here `G_U` is a separate universe of glue
  codes. To be rechecked when (i) is written.

**Refinements found while checking.**
- **No type-directed guards inside glue.** Glue is computed on `nfC`,
  which has erased the propositions in type positions, so glue cannot
  consult validity.
  - Every guard in a glue clause must be shape-level: definedness of
    value parts and of partial codes.
  - `crisp-readback.md`'s former actions at ordinary positions
    (guarded by `valid_B ρ`) are rewritten with the definedness of
    `ρ`'s value part. Validity is asked only by the fundamental lemma.
- **Dependent application.** The raw action of `f a`, when the domain
  family varies, needs a filler `z → tr_{σ†}(tr_σ z)`. It is built by
  recursion on the family's shape from `σ`'s value part: transfers
  and the path `vp · vp⁻¹`, guarded by definedness. The fundamental
  lemma only needs it to be valid when `σ` is, which holds.
- **Composition laws are not needed**, only that `∘`, `†`, transport
  and fillers preserve validity. So findings 3–5 do not arise.
- **(iv) still has WP2's `J`-case coherence.** The unary statement at a
  `J` term gives a path over `FL_B` instantiated at `(G b, G e)`, but it
  is wanted over `FL_{nf(B[b,e])}`. Relating them is a (Nat)-type
  2-cell, as in the binary proof (`uniformity.md` §6). It concerns MLTT
  normal forms only, with no crisp data, so WP2's argument applies.
  - `unl ∘ lift ≡ id` judgementally at `L`-shapes and `Π`, by
    `val (later sUnit k) d ≡ k d` and η, which keeps the comparison
    small.

Status: proposed. The next step is to write (i)–(iv) out. Done so far:
- (i): the glue-code record, mechanised for `U`, `El` and dependent
  `Π` (`GlueDep.v`), to be adapted to glue codes;
- (iii): the rule-by-rule list (`crisp-readback.md` §7, adapted);
- (iv): WP2 (`uniformity.md`).

### E44. The glue route fails at `Param` codes (11 Dec 2026)

Details are in `glue-model.md` §10. In summary:
- (A) Motives in `nfC` are shapes. Fixed by raw paths of codes that
  carry their transport, plus a type-level fundamental lemma.
- (B) `♯` needs two-mode validity. Fixed.
- (C) Interpreting the statement's hypotheses inside N by `lift` brings
  back the universe condition, in raw form: `unl ∘ lift = id`, `η`,
  `Φ`, `Ψ` at every code. Three consistent hypotheses already force
  it: `F : U → U`, `k : Π X. Id(U, X, F X)`, `m : Π X. X → Bool`.
- (C′) An independent review gave a naturality proof that `Param(I)`
  cannot satisfy it when the standard part of `I` has nontrivial loops
  (e.g. `I = U₀` in the HS groupoid model of N). The shape of `F·a` is
  independent of `a`, so `lift` cannot realise a nontrivial monodromy.
  The obstruction applies to *any* internal model of the hypotheses,
  not only this glue.

Not affected:
- the per-normal-form readback with neutral hypotheses (§29), which
  never lifts hypotheses;
- conservativity itself, for which no counterexample has been found.

**A partial escape, recorded for later.** Hypotheses can be interpreted
*jointly* rather than one by one. With `k`, take `F̃(X) :=` `X`
re-standardised along `y_k(std X)`: same carrier, standard part
`y_F(std X)`. Then `k̃` is an identity-carrier raw path, and no `η` is
needed. This is not general. `k : Π X. Id(U, X, X × 𝟏)` (consistent
under univalence) forces a carrier map on `Param(U₀)` lifting an
arbitrary standard automorphism, which is the same obstruction again.

### E45. The neutral readback route meets the same obstruction (11 Dec 2026)

After E44 the user chose the neutral readback route (§29 with the crisp
glue of `crisp-readback.md`), which never lifts hypotheses. Checked
against `Param`, it breaks in a concrete scenario.

**Scenario.**
- **Hypotheses.** `h : Π(X:U₂). X → X` and `h′`, an instance supplying
  a neutral path. Both are consistent in N, since `h` can be the
  identity.
- **A crisp opaque function.** Take `M := h ⌜♭(U₁→U₁)⌝ (id♭)`.
  `flet F = M in …` binds a crisp `F :: U₁ → U₁`. Its glue `g` is
  `⟦M⟧.1`: an *arbitrary* valid glue function, because the stand-in for
  `♭A` must be `Σ(g : G_A). Box(dp♭ g)`. H-η forces `β` to be an
  embedding, so the stand-in can carry no proof-relevant extra data.
- **The two readings of `F ⌜Param I⌝`.**
  - Read structurally (ordinary), it is
    `unl_Π(g)(⟦Param I⟧) = std(g(lift_U(std(Param I))))`.
  - Read through glue (as a crisp subterm), it is
    `std(g(G⌜Param I⌝))`.
  - `g` respects only valid `U` raw paths. There is none between
    `G⌜Param I⌝` and `lift_U(std(Param I))`, since that is the missing
    `η` of E44. So the two readings can differ.
- **Each choice breaks a rule.**
  - With the *structural* choice, `H(C, d, b, b, e)` with `b := F⌜Param I⌝`
    and `C(u) := El u` breaks. Its readback (`J` over packs) lands in
    `El(unl(pack b)) = El(std(g(G⌜Param I⌝)))`. The expected type is the
    structural reading.
  - With the *glue* choice, an ordinary `J` along
    `e₂ : Id(U₁, ⌜Param I⌝, y)` in motive `El(F y)` breaks. The base case
    `d : El(F⌜Param I⌝)` reads through glue. The motive, a function of
    `Y : U_N`, gives the structural reading at `Y := ⟦Param I⟧`.

  Both terms can occur in one proof.

**Diagnosis.** One root cause blocks both routes.
- The ordinary world must present a SepTT code to the hypotheses as an
  N-type, which is lossy at `Param` codes.
- The crisp world (glue) sees codes faithfully.
- An opaque crisp function supplied by a hypothesis sits in both
  worlds. Making the two presentations agree needs either a faithful
  N-copy (impossible by E44's naturality argument), or proof-relevant
  "std-naturality" data on crisp functions out of `U`. That data cannot
  live in the stand-in for `♭A`, because of H-η.

**Status.** No counterexample to conservativity: in the HS groupoid
model, `F` is just a crisp function on the model's `U`. But no current
technique handles the interaction "hypothesis-supplied crisp function
on `U` × `Param` code". Possible ways forward:
- (i) a model-theoretic argument, extending a complete class of N-models
  in which faithful copies exist;
- (ii) a proof-theoretic step that removes this interaction from normal
  forms;
- (iii) a counterexample hunt aimed exactly at this interaction.

**Correction to E45 (user, 11 Dec 2026).** The scenario overstates the
problem. The readback chooses, per occurrence, the N-type at which a
hypothesis's type argument is instantiated.
- For `h ⌜♭(U₁→U₁)⌝ (id♭)`, instantiate at the singleton
  `Σ(x : ⟦♭(U₁→U₁)⟧). x = ⟦id♭⟧`. Then `F = id♭` up to a path, and is
  not opaque.
- In general, at an exotic code `c`, instantiate at
  `⟨c⟩ := Σ(x : ⟦El c⟧). Coh_c(x)`, carrying the coherence the readback
  needs (e.g. std-naturality of crisp functions out of `U`).
  - Inputs are readbacks of known terms, so they get `Coh` from a
    fundamental lemma.
  - Input functions must preserve `Coh`.
  - Outputs carry `Coh`, and the readback projects back to `⟦El c⟧`.
- H-η constrains `⟦♭A⟧`, not the instantiation type `⟨c⟩`. So E45's
  claim that the opaque `F` has no coherence data is wrong.

E44 is unaffected. The glue model must interpret hypotheses uniformly,
because a λ-bound code variable can later be instantiated at any code.

**Open after the correction.**
- (a) Consistency of per-occurrence choices: choose `⟨c⟩` as a
  function of the occurrence's normal form.
- (b) H's crisp motive variables, which range over all packs in the
  `J` over `⟦♭A⟧`.
- (c) Whether proof-relevant `Coh` reintroduces (Nat♭)-type coherence.

An independent review is checking (a)–(c).

### E46. Review of E45 with per-occurrence instantiation (11 Dec 2026)

**Repairs.**
- **Domain `U`.** Per-occurrence instantiation repairs E45 for crisp
  functions out of `U`, once the coherence moves *into the glue*. Do
  not keep it in the instantiation type.
  - Function glue out of `U` gets a std-only raw action
    `apR^std : Π X X′. L(std X = std X′) → L(std(gX) = std(gX′))`.
  - It is shape-level, because `std` is a component of a glue code, so
    it respects `○`-Cong.
  - In H's `J` over packs it is computed from the pack itself, so the
    endpoints agree judgementally.
  - FL(2) at `F c` becomes `Φ(apR^std_g(FL_c))`. No `Ψ` or `η` is
    needed.
  - Cost: the (Nat♭) chain rule remains, with a std-level functoriality
    field for opaque functions. This is bookkeeping.
- **Consistency.** The reading of an exotic code in term position must
  be uniform, `⟨c⟩ = ⟦El c⟧`. Any `Coh` kept outside the glue breaks H's
  endpoint agreement. A hypothesis
  `h₆ : Π X P x. El(P x) → Σ y. El(P y)` can produce `b` with `a`'s
  glue but an independent `Coh`.

**What remains: crisp functions out of `Param(I)` when `std I` has
loops.**
- Take a crisp opaque `F :: Param U₀ → U₀` and an ordinary λ-bound
  `V₀ : Param U₀`. The ordinary reading of `F V₀` needs a total
  `φ_g : ⟦Param U₀⟧ → U`.
- The glue fixes `std(g p)` only on *realised* families, the
  standard parts of valid `Param` points, which have trivial
  monodromy. At a family such as `id : U₀ → U₀`, `φ_g` is extra data.
  That data cannot be shape-level, and outside the glue it breaks H.
- Concrete failure: H between two crisp functions out of
  `Param U₀` (an `h₆`-style structural path), with motive `El(u V₀)`.
- Ways out, each blocked:
  - a total `φ_g := std ∘ g ∘ lift′` needs E44's lift;
  - restricting `⟦Param I⟧` to realised families with an SProp witness
    needs large elimination;
  - a carrier-based `⟦Param I⟧` fails `Φ` (a crisp `F′ :: U → Param I`
    observed by a hypothesis `q : Π X. X → Bool`).

**Directions.**
- *Model-theoretic via an intermediate theory.* Take `N′ = N` plus a
  principle that makes realised families liftable or quotientable
  (e.g. SProp univalence, set-quotients, reflection of SProp into
  hProps). Prove SepTT conservative over `N′` by this readback, and
  `N′` conservative over `N` separately.
- *Proof-theoretic elimination.* Looks hopeless.
- *Counterexample.* Unlikely: the groupoid model's `Param U₀` contains
  only trivial-monodromy families. It would need an N-consistent
  `Π X. P(X)` that SepTT refutes at `⌜Param U₀⌝`, using H between
  crisp functions out of `Param U₀`.

### E47. What SepTT forces on `Param` stand-ins (11 Dec 2026)

Checked against the rules while planning the mechanisation
(`rocq-readback.md`).

**1. Transport in a `Param` family does not depend on the path.** For
`V : Param I`, `e, e′ : Id(I, a, b)` and `v : El(V·a)`:
- `coe^{k. V·k}_e v` is typed, since `k ↦ V·k` is shape-constant by
  Param-Irr.
- `transport_e v = coe_e v`, by `J` on `e`. At `refl` both sides are
  `v`: Prop. `coe-beta` on one side, `J`-β on the other.
- `coe_e v ≡ coe_{e′} v` judgementally. Both have type `El(V·b)`, and
  under `🔒♯¶` both are `v` (Coe-Irr), so Eq-Contracted applies.

So SepTT proves `transport_e v = transport_{e′} v`; for a loop `e`,
`transport_e v = v`. Two consequences:
- `Param(I) ↦ I → U` (`conservative-model.md` §29.1) is not a sound
  stand-in once `coe` is present: at `I = U₀` the family `id` has a
  non-trivial loop action in univalent models of N.
- `∀ i. T` and `∃ i. T` over families built from a `Param` *variable*
  `V` need `V`'s intersection and union. So an ordinary stand-in for
  `Param(I)` must carry, besides the standard family:
  - an intersection type with instantiation;
  - a union type with packing;
  - the coherences that `∀-Irr`, `∃-Irr` and Coe-Irr turn into
    equations.

  This is a per-occurrence "stronger type" in the user's sense. All of
  these data are at the level of standard values; none is a shape.

**2. `ParamRealise.v` does not constrain genuine `Param` families.** Its
theorem realises the family `y ↦ (y₀ = y)`. That family is not
shape-constant, so it is not a `Param` family. The user's objection
holds: the no-go is about a family that no `Param` reading has to
realise.

**3. Union readings must be observational.**
- Take `T(i) := ‖P i‖ → Bool`, and an `a` with `¬P a` and a `b` with
  `P b`. Funext (a hypothesis) gives `λ_.true = λ_.false` in
  `T(a)`.
- `∃-Irr` gives `pack(b, λ_.true) ≡ pack(a, λ_.true)`, and likewise for
  `λ_.false`.
- So SepTT + funext proves `pack(b, λ_.true) = pack(b, λ_.false)`.

The shape reading `Σ(s : carrier). ‖Σ i. valid_i s‖ = Bool × ‖I‖`
separates them, so it is wrong. §28.4's polarity reading
`(Π i. P i) → Bool` identifies them, since `Π i. P i` is then empty. So
does any reading in which a union element is observed only through
structure-constant eliminators.

**4. Where the obstruction now sits.** Read `Param(I)` ordinarily as in
item 1, forgetting shapes. Then:
- `Φ` at `Param(I)` is plausible. Crisp `F′ :: U₀ → Param I` at
  junk-different codes yields standard families and unions computed
  from standard values.
- A shape of an ordinary `Param` value is needed in one place only: a
  crisp `F :: Param I → X` applied to an ordinary `V`.
  - If `F` comes from a hypothesis instantiated at a singleton, `F` is a
    known term and its ordinary application is read compositionally,
    so no lift is needed.
  - If `F` is opaque, `F V` needs one of two things:
    - a lift from standard data to a shape, which needs stability of
      `I` (the union is a quotient, so it cannot be inverted on
      fibres);
    - extra data in the pack. That breaks the embedding
      `⟦♭A⟧ → ⟦♭○A⟧`, or `○`-Cong if the data is moved into `♭○`.

  This is E46's obstruction, now isolated from `∃`/`∀`/`coe`.

**Next.** Mechanise the readback itself (`rocq-readback.md`), as the user
asked:
- a deep readback from SepTT normal forms into the target syntax
  `TSyntax.v`, typed by `TTyping.v`;
- MLTT and hypotheses first, then `♭`/`○`/H, then `Param`;
- the failing goals are recorded as they appear.

### E48. Pushing per-occurrence instantiation further (11 Dec 2026)

Three refinements of the readback. Each removes one of the conflicts
found so far, and none is yet a complete design.

**(a) Relabel `J` motives along genuine paths.** Take a `J` along a path
`p : Id(U₀, c, Y)` supplied by a hypothesis, with `c` a crisp-readable
code whose glue code `G_c` is not `lift(std c)`.
- Read the motive's bound `Y` as `Λ(Y, p) :=` the transport of `G_c`
  along `p`, in the family of glue codes over a standard type.
- Then `Λ(std c, refl) = G_c`, so the base case keeps its crisp reading.
  This removes the `H`-versus-`J` conflict of E47.4, where the base
  case is an `H` at the crisp endpoint `F′ c`.
- Glue codes carry their standard type as a field. So `G_c` and its
  transport along a loop are joined by a path in the type of glue
  codes; the path just moves the standard field. A second `H` at the
  loop's end can therefore be fed by transport. It needs no trivial
  monodromy.

**(b) Read ordinary `Param` values observationally.** Read an ordinary
`V : Param I` as:
- its standard data (family, union, intersection, coherences: E47.1);
- its observations: for every pack `u` of `♭(Param I → B)`, the value
  `u` takes at `V`.

A term with a shape `s` gets the observation `λu. unl(g_u s)`.
- E46's concrete failure is H with motive `El(u V₀)` over crisp
  `u :: Param U₀ → U₀`. The motive becomes `El(V₀.obs u)`, a function
  of the pack. So `J` over packs transports it, and no `lift` is
  needed.
- A definable map `h` acts by precomposition:
  `(h V).obs u := V.obs (u ∘ h)`.
- Two readings of one term, `g′(G_c)` and `g′(lift std c)`, have equal
  observations if every pack's glue respects standard equality of its
  argument (E46's `apR^std`).

**(c) The limit of (b): joint observations.** An opaque crisp `u` applied
to a term built from two ordinary `Param` values, e.g.
`u (plam i. V₀·i × W₀·i)`, needs the joint shape of `V₀` and `W₀`.
- Per-variable observations do not determine it.
- Adding curried observations makes the stand-in for `Param I` occur
  negatively in its own definition.
- Reading such an occurrence *shapefully* (with glue points) works
  locally. But values cannot pass from an observational occurrence to
  a shapeful one, since there is no `lift`.

**Status.** The remaining configuration needs all of the following:
- a value read observationally, because a genuine `U₀` path links it
  to a crisp endpoint;
- that value later observed jointly with another by an opaque crisp
  function.

No complete per-occurrence choice is known for it, and no
counterexample. The mechanisation (`RBRel.v`) is set up as a relation,
so that such choices can be stated and checked rule by rule.

### E49. Mechanised: three conflict cases now read back (11 Dec 2026)

`RBMod.v` extends the relation readback to the modal fragment.
- **Crisp variables** hold a pack (a valid shape point) and are read
  ordinarily through the standard map.
- **`♭A`** reads as packs, and **`♭○A`** as shape points.
- **`H`** is `J` over packs (`Hsem`, with H-β judgemental).
- **`Param(I)`** shape points are shape-constant: one common shape type
  with a fibre structure at each index (`PShape`).

The ordinary reading of `Param(I)` is a parameter.

`RBTest.v` builds actual derivations (no axioms) for three
configurations.

1. **E46** (`E46_readback`). H between crisp `u, u′ :: Param I → U₀`
   with motive `El(y V₀)` for an ordinary `V₀`. Read observationally:
   `y V₀` is `V₀`'s observation of the pack's shape function, which `J`
   over packs transports. No lift at `Param(I)` is used.
2. **E48(c), joint observation** (`joint_readback`). `u (plam i. V·i →
   W·i)` with `V, W` ordinary and `u` crisp. E48(c) said this needed a
   joint shape. It does not:
   - observe both values *outside* the family, nested (`RS_obs` twice);
   - inside, both are shape variables, and the compound family gets its
     common shape from theirs (`arrowOn`).

   Observations return glue codes, so they nest.
3. **E47.4 / E48(a), J against a crisp base** (`JH_readback`). `J` along
   `p : Id(U₀, X, B)` with motive `El(q ⌜Param I⌝ (F′ Y))`, base typed
   with the crisp reading of `F′ X`. The motive's `Y` is read as `X`'s
   glue code transported along the motive's path (`relabel`, via
   `RS_code`). At `refl` this is `X`'s glue, so the base fits
   judgementally.

**The observational stand-in is definable in N** (`contSI`).
- An ordinary `Param(I)` value is a continuation
  `(PShape → GCode₀) → GCode₀`, and a shape point `s` reads as
  `λk. k s`.
- Fibres, observations and their coherences hold judgementally.

**What remains: several sources.** The configuration that still has no
derivation:
- a code `B` with two hypothesis paths, from crisp `X` and from crisp
  `X′`, whose glue codes have different shape types;
- both `J` results used at one reading of `F′ B`.

Relabelling forces `B`'s glue to be the transport of each source's
glue, up to a path. Continuation values separate the two.

Two observations narrow this further:
- **Crisp code variables can always be read with lifted glue**
  (`trivG (std X)`). They are bound by `let` on neutrals, whose stand-in
  is our choice. Nothing forces a non-lifted glue on a code variable:
  - ○-Cong cannot equate `El X` and `El X′` for distinct variables;
  - Param-Irr applies to fibres `papp V a`, not to variables.

  The transports of `trivG(std X)` and `trivG(std X′)` to `B` are both
  `trivG B`, up to a path. So code sources do not conflict. Closed
  codes can likewise be read by lifts, except inside shape-constant
  contexts, where `RS_code` gives the freedom per occurrence.
- **The residual case has `Param`-valued sources**: crisp
  `V, V′ :: Param I` joined to one ordinary value by paths in `Param(I)`.
  Agreement then needs the standard map `PShape → ⟦Param I⟧` to have
  contractible fibres (an embedding). That is not known for the
  continuation stand-in: testing it would need continuations into a
  larger universe.

### E50. A uniform design for the modal `Param` fragment (11 Dec 2026)

E49's remaining several-sources case goes away with two global choices.
Neither needs relabelling.

1. **Crisp code variables get lifted glue.** `⟨♭U₀⟩` is chosen per
   occurrence, so the packs bound by `let` on neutrals of type `♭U₀`
   can be `trivG (std X)`.
   - Nothing forces another glue on a code *variable*.
   - Crisp code terms standing alone are read by lift through
     `RS_code`.
   - A path from a hypothesis in `U₀` then transports `trivG` to
     `trivG`. So a `J` whose motive applies a crisp `F′ :: U₀ → Param I`
     to the bound variable fits its crisply typed base at `refl`. This
     is E48(a)'s case, without relabelling.
2. **Ordinary `Param(I)` values are continuations** (`contSI`).
   - A crisp `F :: Param I → U₀` applied to an ordinary `Y` reads as
     `Y`'s observation of `F`'s shape function.
   - At `Y := pstd s` this *is* the crisp reading `F s`, judgementally.
   - So a `J` over paths in `Param(I)` fits a crisply typed base
     (`JP_readback`).
   - Every `J` into the same `W` reads `F W` the same way, so several
     sources do not conflict.

**Why the readback should commute with substitution.**
- Codes that do not depend on an enclosing index binder are read by
  lift. Substituting a term that does not mention the binder keeps it
  that way.
- An ordinary `Param` variable `W` inside a crisp application is
  observed at the top, `W.obs (λs. …)`. Substituting a crisp `V` for
  `W` gives `(λk. k s_V)(λs. …)`, which β-reduces to the direct crisp
  reading.

So with these choices the readback is a *function* again (one reading
per syntax), and per-occurrence freedom is used once, in the choices
themselves.

**Next.**
- A normal-form typing for the fragment, and the theorem that each
  normal form of an MLTT type reads back at the standard reading.
- The main lemma is substitution-stability of the canonical reading.
- Then the parts left out:
  - junk and ○-Cong (shape types must be invariant under `¶`);
  - propositions;
  - `∀`, `∃` and `coe` over `Param` variables (the unions and
    intersections of E47.1 must be read through observations);
  - `♯`.

### E51. Unions, `coe`, and functorial continuations, mechanised (11 Dec 2026)

Files: `RBMod.v` (rules for `∃`, `pack`, `unpack`, `coe`), `RBTestEx.v` and `RBUnion.v`. No axioms.

**1. Unions over propositions read back observationally.**
- `funext_chain` is E47.3's chain: a funext path in `P a → Bool`, then
  `∃-Irr`. It reads back judgementally. Read `∃i. (P i → Bool)` as
  `(Π i. P i) → Bool`, with `pack(a, x) := λall. x (all a)`. Then the
  `J` gives exactly the reading of
  `Id(∃, pack(b, λ_.false), pack(b, λ_.true))`, the type after `∃-Irr`.
- `unpack_q` takes the body `x (q i)`, with `q : Π i. P i` in context.
  The body factors through `pack` as `φ ↦ φ q`, by `eq_refl`.
- In the relation, `unpack` carries a factorization premise. Producing
  that premise in general is the parametricity lemma for
  structure-constant terms (§28.4, still to do).
- The polarity readings compose:
  - `∃(A → B) = ∀A → ∃B`, `∀(A → B) = ∃A → ∀B`;
  - `∃(A × B) = ∃A × ∃B`;
  - at a proposition, the `SProp` `∃`/`∀`.

  A body that combines several union components through an
  intersection-typed function, e.g. `g@i x y` with
  `g : ∀i. A i → B i → Bool`, factors because `g` reads as
  `∃A → ∃B → Bool`. Relevant (`Π`) functions of `i` are not
  structure-constant, so they never occur in such bodies.

**2. `coe` reads through a squashed path.**
- SepTT proves `coe_e v ≡ coe_{e′} v` (E47.1). So the reading of `coe`
  may use its path only through `Sq (a = b) : SProp`. With that, the
  equation holds in the reading judgementally.
- For a family whose index occurs only in propositions, the transport
  needs only `P b → P a`. Eliminating `Sq` into `SProp` gives that.
  - So the law `pack_b ∘ tr_{a,b} = pack_a`, which ∃-Irr and Coe-Irr
    force through Eq-Contracted, holds by `eq_refl` (`RBUnion.polP`).
- For an ordinary `Param` variable `V` the law is not automatic. The
  stand-in must carry it with:
  - a union,
  - a packing,
  - a squashed transport.

  `coe_pack_readback` reads `refl` at
  `Id(∃i. El(V·i), pack(a, v), pack(b, coe_e v))` against any such
  stand-in.

**3. Functorial continuations supply the union data.**
- `FCont` reads an ordinary `Param(I)` value as a functor from
  shape-indexed families to types: `run` and `fmap`, with `fmap_ext`
  and `fmap_comp`.
- Shapes carry their own union data (`UShape`).
- The stand-in's data is then `fmap` of the shapes' data:
  - the fibre is `run(λs. s a)`;
  - the union is `run(λs. U_s)`;
  - `pack` is `fmap(λs. pack_s a)`;
  - the transport is `fmap(λs. tr_s)`.

  The law follows from the two functor laws.
- At an evaluation `fev s` all four are `s`'s own, judgementally. So
  crisp-typed bases still fit `J` motives, as with `contSI` in E50.
- Plain continuations (`contSI`) cannot transport or pack: those need
  the action on fibrewise maps.

**3a. Intersections, dually.**
- `∀i. (P i → Bool)` reads as `(∃i. P i) → Bool`, with `∃` in `SProp`
  and `g@a := λp. g ⟨a, p⟩`.
- SepTT proves `g@b ≡ coe_e (g@a)`, by ∀-Irr and Coe-Irr under `¶`
  followed by Eq-Contracted. In the reading the two sides are
  *convertible*, because the index sits inside an `SProp`. So
  `inst_coe_readback` reads `refl` with no conversion.
- `Λ` carries a factorization premise, like `unpack`. `gen_readback`
  discharges it by `eq_refl`.

**4. Total standard maps must go; E40's partial glue replaces them.**
The first cut of `RBMod.GOn` asked every fibre of a shape-constant
family for two things: a total standard map from the common shape type,
and a lift back. `total_glue_props_inconsistent` shows this is
inconsistent:
- Take `i ↦ (P i → Empty)` over `bool`, with `P true := ⊤` and
  `P false := ⊥`.
- Lift the element at `false`, then take its standard value at `true`.
  The result is an element of `⊤ → Empty`.

So the first cut's simplification (total standard maps, no junk) fails
as soon as propositions are present. That is expected: it is the
simplification `rocq-readback.md` recorded.

The repair is E40's glue, which I first overlooked here:
- **Shapes are partial.** Glue types are `L`-algebras, with
  `L X := X ⊎ Σ(D : SProp). D → X`.
- **The standard map is guarded:** `unlift g : def g → ⟦A⟧`.
- **A lift exists constructively.** At `Π` it is
  `ap w := later (def w) (λd. lift(x (unlift w d)))`. At `P → X`, with
  `G_P := 𝟏`, this is `λ⋆. later ⟦P⟧ (λp. lift(x p))`.
  - The lift is index-free, so it is compatible with `∃-Irr` under `○`.
  - It needs no proof of `P`.

With that, a crisp function applied to an ordinary argument is read
through `lift`, as `RMTm_capp` does, at every type. `RBPartial.v`
checks this:
- the lift at function types is defined by `later` (`arrLift_fun`);
- it reads back pointwise (`arrLift_unl`);
- function glue is again an algebra (`arrLAlg`);
- the lifts at `P → Bool` and `P → Empty` exist for every `P : SProp`.

Function extensionality, which `N` has, is used only for laws that are
equations of functions.

What remains open at `Param(I)` is E44's original question, now with
partial shapes: is there a lift from an ordinary `Param` structure to a
shape point? Two routes:
- A lift with union data could be built by `later`, as at `Π`. The
  union would then be read through the shapes' data, as in `FCont`.
- Otherwise, the continuation stand-in (E50.2, `FCont`) removes the need
  for one.

**Done: `RBMod` now uses the guarded standard map.**
- `gstd : ∀ p, gV p → gS`.
- `GOn` shapes are partiality algebras (`olat`). `arrowOn`'s lift
  waits for the argument's validity.
- `pstd` is guarded by `pV`.
- A shape variable has no ordinary reading (`mexts`), except at glue
  whose points are all valid (`mextsv`, used for `plam`'s index).
- `RMTm_crisp` and `RMTm_capp` take the validity of the crisp shape as
  a premise.
- All earlier tests (`RBTest`, `RBTestEx`) still read back. Where they
  need validity it comes from a pack: `vgF` in the J/H test, `stt` for
  `contSI`.

**Next.**
- The factorization lemma for structure-constant bodies: the premises
  of `unpack` and `Λ` (item 3a).
- Junk points and ○-Cong in the relation: shape-mode readings of terms
  typed only under `¶`.

### E52. The polarity reading discharges the factorization premises (11 Dec 2026)

`RBPol.v` and `RBTestPol.v`. No axioms; function extensionality is a
section hypothesis.

**The logical relation.**
- A *polarity type* over an index `i` has two parts:
  - an intersection `Pall`, with instantiation `Pall → A(i)`;
  - a union `Pex`, with packing `A(i) → Pex`.

  The formers:
  - constants: `Pall = Pex = B`;
  - propositions: `∀`/`∃` in `SProp`;
  - arrows: `∀(B → D) := ∃B → ∀D` and `∃(B → D) := ∀B → ∃D`;
  - products: componentwise;
  - `Param` families: the stand-in's intersection and union.
- A term in context `Γ, i, Δ` is read in one of two modes, as a
  function of a polarity environment `γ` related to the ordinary
  environment `ρ`:
  - **union mode**: `w γ = pack_i (v ρ)`;
  - **intersection mode**: `ins_i (w γ) = v ρ`.
- The closure lemmas:
  - variables and constants;
  - proofs: the law is automatic; only a uniform or packed proof has to
    be built;
  - application: union-mode function on an intersection-mode argument
    gives union mode, and dually;
  - abstraction: a union-mode `λ` binds its variable in intersection
    mode, and dually (this uses funext);
  - pairs and projections.
- The premises: for `unpack` the unpacked variable is the union
  element, and a reading at a constant motive *is* the factorization
  (`unpack_factE`/`unpack_factA`). For `Λ`, an intersection-mode
  reading gives the element (`gen_fact`).

**Tests.**
- `unpack_q_pol` (body `x (q i)`) and `unpack_h_pol` (body
  `h@i (λp. x p)`, with `h : ∀i. ((P i → Bool) → Bool)`) are complete
  `RMTm_unpack` derivations. Their premises come from the lemmas, not
  from hand-written `chat`s.

**What is left out is what structure-constancy forbids.**
- An index used relevantly has no reading in either mode, e.g. `i`
  passed to a `Π`-function whose result is not a proposition. Neither
  has a union element used other than as the unpacked variable.
- I first claimed the remaining lemma was purely syntactic. That is
  wrong: see E53. Correlated bodies have no polarity reading.
- For uncorrelated bodies, the remaining lemma is syntactic: every
  structure-constant normal form, in the supported formers, has a
  derivation in this relation.
  The induction follows the normal form. The modes are forced bottom-up:
  - a neutral headed by the unpacked variable is in union mode;
  - one headed by an intersection-typed variable instantiated at `i` is
    in intersection mode;
  - a proof can take either mode.

  This needs a case analysis showing that structure-constancy (the
  `¶`-premise) rules out the mixed cases, i.e. a union-mode argument
  passed to a union-mode function. Under `¶`, `pack(i, x) ≡ pack(j, x)`
  means the fibre's structure cannot depend on `i`. A union-mode
  function applied to a union-mode argument would correlate two
  `i`-dependent structures, so it is not well typed at a single fibre.
  This is still to be written properly.
- Dependent `Π`, `Σ` and `Id` over the index are not yet polarity
  formers.

**Next: junk.**
- Under `¶`, `exfalso_A(⋆)` inhabits every type. Its shape reading
  needs E40's error point, so every glue code must be a partiality
  algebra, not only the fibres of `Param` shapes.
- `trivG` then has to be built over partial values.
- `Param` shapes must be indexed by the index type's *shapes*, since a
  junk index can be applied under `¶`.

  That is the next refactor of `RBMod`.

### E53. Correlated bodies: the polarity reading is incomplete (11 Dec 2026)

**The gap.** Take `T(i) := (A(i) → Bool) × A(i)` and the body
`c := fst x (snd x)`.
- `c` is structure-constant: `i` does not even occur in it.
- Its polarity reading would apply a union-mode function to a
  union-mode argument, and there is no such rule.
- Nor can one be added. With `A(i) := P i → Bool` the polarity union is
  `((∃P → Bool) → Bool) × (∀P → Bool)`. The function wants `∃P`, while
  the argument offers only `∀P`.

So E52's "remaining lemma is syntactic" holds only for uncorrelated
bodies.

**What a union is.**
- The paper's erasure lemma (`sec:st-escape`) says that in `🔒¶Γ`:
  - `unpack s (i,x). c` erases to `c[ε_I/i][s/x]`;
  - `pack(a, t)` erases to `t`.

  Structurally, a union element *is* its fibre element at the error
  index.
- In a model with funext, the union is therefore `Σ i. T(i)` quotiented
  by structural equality. Equivalently, it is quotiented by the
  parametricity relation between fibres, in which proofs are all
  related.
- This quotient is not injective on fibres. The funext chain
  identifies `pack(b, λ_.true)` and `pack(b, λ_.false)` when some other
  fibre `P a` is empty, even if `P b` holds.

**Readings in N that fail.**
- **`Σ i. T(i)`.** ∃-Irr escapes the lock through Eq-Contracted, with no
  path between the indices. For example
  `pack(a, λ(p:P a).true) ≡ pack(b, λ(p:P b).true)` holds with `a ≢ b`.
- **Shapes with `∃`-validity** (partial glue, `RBPartial`). Lifts of
  ordinary fibre elements are index-dependent, via `later (P a)`, while
  shapes read from syntax are not. The two meet in `J` motives (the
  funext chain's base case), and `later (P a) (λ_. now true) ≠ now true`.
- **`Σ (Q : SProp). F(Q)` with `pack(i, t) := (P i, t)`.** The same
  problem, and propext does not help, because `P a` and `P b` need not
  be equivalent.
- **The polarity reading.** It replaces the quotient by quantifying the
  index away in `SProp`: `∀` negatively, `∃` positively. This is exactly
  what loses correlation.

**Partial repairs.**
1. **Relative polarity** (correlation through proofs). For
   `T(i) = Σ(p : P i). D(i)`, read `D` relative to the hypothesis
   `P i`:
   - `∃_H P := ∃i. H i ∧ P i` and `∀_H P := ∀i. H i → P i`;
   - a `Σ` with a proof component extends `H`.

   Then `(P i → Bool) × P i` has union `∃P × Bool`, and
   `fst x (snd x)` reads, because `snd x` is uniform relative to `P`.
   Records that carry their own proofs, the common case, are covered.
2. **Observation readings** (per occurrence). A union type's reading
   may be chosen per occurrence. Take the product of the
   structure-constant observations used on it, each λ-abstracted over
   its free variables beyond the union's scope, with `pack` computing
   them. ∃-Irr then holds because observations are ¶-invariant. This
   works when no observation mentions another element of the same
   union occurrence. Otherwise the reading refers to itself
   negatively.
3. **Relevant correlation in general** (`(A → Bool) × A` with `A`
   containing a negative proposition, plus observations that mention
   other union elements) is **open**. It needs a quotient of `Σ i. T(i)`
   by a parametricity relation, which N does not have. A Church
   encoding needs impredicativity and raises the universe level, which
   breaks codes of unions in `U₀`.

**Is this a counterexample risk?**
- The configuration that defeats both repairs is a union type that, in
  one normal form:
  - is compared across indices, as in the funext chain;
  - is observed with relevant correlation;
  - has an observation that mentions another element of the same union.

  For example, a code `⌜∃i. T(i)⌝` passed to an opaque hypothesis
  together with such observations and paths between packs.
- No N-unprovable MLTT consequence is known. A counterexample would
  have to extract, through opaque hypotheses, a quotient that N cannot
  express. This is the next thing to test.

**Next.**
- (a) Mechanise relative polarity: `PolTy` indexed by a hypothesis.
- (b) Mechanise the observation reading for a closed correlated
  observation, with the funext chain on the same union type.
- (c) Look for a counterexample in the self-referential case.

### E54. Unions read by observation, and ∃-Irr by parametricity (11 Dec 2026)

`RBPar.v`. No axioms; funext is a section hypothesis.

**The repair for E53.** Read each union occurrence by the
structure-constant observations made on it in the normal form, not
structurally.
- `U := Π_k (Params_k → C_k)`, one component per observation `o_k`.
  Each `o_k` is λ-abstracted over its free variables beyond the
  union's scope, and those have constant types.
- `pack(i, t) := (o_k(i, t))_k`.
- The factorization premise of `unpack` is then a projection, by
  `eq_refl`.
- ∃-Irr reaches the reading as: *related packs are equal*.
  - The relation is an internal **parametricity relation across
    indices**, `Rel_{i,j} : T(i) → T(j) → Prop`: equality at constants,
    total at propositions, related-to-related at arrows, componentwise
    at products.
  - A structure-constant observation is parametric (the closure lemmas
    of `RBPar`), so its values on related fibre elements are equal.

**The correlated example** (`corr_chain`).
- `T(i) := ((P i → Bool) → Bool) × (P i → Bool)` is observed by
  `fst x (snd x)`.
- The funext chain is run on the same union with `F := g@i`, for an
  intersection element `g`.
- `g@i` and `g@j` are related because instances of one intersection
  element are parametric.
- The chain is two ∃-Irr steps plus the funext path in the empty
  fibre. All three are equalities in `U`, so the readback follows the
  SepTT proof step by step.

**What this needs in general.**
1. **The fundamental lemma of the relation.** A structure-constant
   normal form's reading is parametric. The closure lemmas cover:
   - variables, constants, proofs;
   - application, abstraction;
   - pairs and projections.

   Still to add:
   - `Param` variables (the stand-in carries a relation between fibres);
   - `coe` (related to its argument);
   - intersections (instances are related);
   - nested unions (packs of related elements are equal);
   - `Id` and `J` at fibres.
2. **Which observations.** The set must be fixed per union occurrence.
   An occurrence here is a class of type occurrences linked by typing.
   - Observations with free variables are λ-abstracted over them.
   - Several union elements interact only through constant types,
     since `fst x (snd y)` is ill-typed for `x : T(i)`, `y : T(j)`. So
     parameters never have the union's own type negatively.
   - Maps back into the same union (`unpack z (i,x). pack(i, g x)`)
     close the set under precomposition. That needs an inductive type
     of observation expressions when such maps are iterated, e.g. by
     `natrec`.
   - Code-valued observations factor through small subterms, so `U`
     stays small when the union is a code in `U₀`.
3. **Coherence.** When types force pack equalities (Id types,
   J motives), the two packs are readings of ¶-equal typed terms. So
   they are related by the fundamental lemma applied to the readback
   itself. This is part of the readback's general coherence lemma
   (readings of judgementally equal terms agree).

**Status.**
- The observation reading subsumes the polarity reading for unions:
  polarity is the case in which the observations are generated
  structurally.
- Polarity remains the natural reading of intersections.
- A union is a quotient, and N has no quotients, so this
  per-occurrence encoding is the price. Its correctness rests on the
  fundamental lemma (item 1), which is the analogue of Reynolds'
  abstraction theorem for structure-constancy.

**Next.**
- Extend the relation to `Param` variables and `coe`.
- State the fundamental lemma over the readback relation.

### E55. Transport in the relation; `Param` stand-ins carry relations, not unions (11 Dec 2026)

`RBPar.v`. No axioms; funext is a section hypothesis.

**Transport across indices.**
- Each former carries a squashed transport (`ParTr`) with two laws:
  - a value is related to its transport (`rel_tr`);
  - over a path, the relation is the transport's graph (`rel_tr_inv`).
- So at a single index the relation is equality (`rel_refl_eq`).
  Across indices with no path, it is the structural relation that
  ∃-Irr needs.
- Constants, propositions, arrows and products are instances.

**Consequence.** The law `pack_b ∘ tr = pack_a`, which
`coe_pack_readback` assumed of a `Param` stand-in, is now a theorem
(`opk_tr`): observations are parametric, and a value is related to its
transport. So a `Param` stand-in needs a relation between its fibres,
not union data.

**Stand-ins with relations** (`FContR`).
- Shapes (`RShape`) carry a family, a squashed transport, a relation
  and the two laws.
- An ordinary `Param` value is a functorial continuation with a
  relational action `frel` next to `fmap`, plus two laws:
  - `frel_map`: a value is related to its image under a map in the
    relation's graph;
  - `frel_inv`: over a functional relation, the relation is the graph.
- Its fibres, transport and relation satisfy the `ParTr` laws
  (`fcrel_tr`, `fcrel_tr_inv`). So `Param` variables enter the
  fundamental lemma.
- Evaluation at a shape gives the shape's own fibre, transport and
  relation, judgementally (`fevR_*`).
- The shape of `plam i. (P i → Bool)` is an instance (`polRShape`).

**Next.** The fundamental lemma over the readback relation: a
structure-constant normal form's reading is parametric in the index.
This is an induction over `RMTy`/`RMTm` restricted to structure-constant
syntax. The closure lemmas of `RBPar` are its cases for the MLTT
formers, propositions and pairs. The remaining cases are:
- intersections, unions and `coe` over a second index;
- `J` at fibres;
- the modal formers.

### E56. The identity clause of the parametricity relation (11 Dec 2026)

`RBParId.v`. No axioms.

- The relation is `Type`-valued.
- Two paths `p : x(i) = y(i)` and `p' : x(j) = y(j)` are related when
  transporting `x`'s relation witness along them gives `y`'s witness
  (`IdP`). This is the clause of Bernardy, Jansson and Paterson.
- `J` with a motive over the endpoint and the path is parametric
  (`J_par`), by path induction on both paths. So is transport
  (`tr_par`).
- At a family that does not depend on the index, with equality as the
  relation, the clause relates `p` and `p'` exactly when `p = p'`
  (`IdP_const`). Nothing new is asked of ordinary paths.

This closes the `J` case of the fundamental lemma
(`conservativity-readback.tex`, Lemma `rb-fl`) for the identity types
of fibres.

Still to do:
- `RBPar`'s other clauses must move to `Type` as well. This is
  mechanical: equality at constants, `unit` at propositions,
  dependent functions at arrows.
- Nested unions and the modal formers remain open.

### E57. Junk indices: `Param` shapes over partial indices (11 Dec 2026)

**Why.** By the erasure lemma, `⌊unpack s as (i,x) in c⌋ =
⌊c⌋[ε_I/i][⌊s⌋/x]`. So under `¶`, and hence in shape mode, the index of
every `unpack` is the error index. `exfalso ⋆` is another source of
junk indices. A shape point of `Param(I)` must therefore give a fibre at
junk indices too.

**Change** (`RBMod.v`).
- Index shape points are partial values, `Lp SI := lp (D : SProp)
  (D → SI)`. The error index is `lperr`, never defined. The index glue
  `idxG` is valid exactly when defined.
- `PShape SI := {P & Lp SI → GOn P}`. Ordinary indices enter as
  `lpnow i`.
- `RS_papp` reads the index in shape mode.
- `RS_lift` reads an ordinary term in shape mode as the lift of its
  value. Under `¶` every variable is crisp.
- `RS_plam` binds its index as a shape variable at `idxG`.
- Unions in shape mode follow erasure:
  - `RS_pack`: `pack(a, t)` has `t`'s shape;
  - `RS_unpack`: the body is read with the index at the error point
    and `x` at the scrutinee's shape. The body's glue is taken at the
    error index, since only its shape is constant in the index, not its
    validity.

**Tests.**
- All earlier tests still read back, with no axioms.
- `junk_unpack` reads `unpack z as (i,x) in λ(y : El(F·i)). y` at `F`'s
  fibre at the error index.

**Still open for junk.**
- Error points in every glue code: an algebra structure on `GCode`,
  not only on `GOn`. They are needed for `exfalso` at an arbitrary type.
- E40's raw path actions for `♭`-β at junk-different arguments.

### E58. Observation unions: binary observations must be factored (11 Dec 2026)

A gap in the observation reading (E54, draft Definition `rb-obs`).

**The case.** An observation of `z` may mention another element `z'`
of the same union class, as in
`unpack z (i,x). unpack z' (j,y). G(x,y)`.
- **Abstracting over `z'` fails.** It puts `U_κ` among its own
  parameters, a negative self-reference.
- **Abstracting over the observation of `z'` fails too.** The parameter
  `(Σ i. T i) → C` is applied to `z`'s fibre element. That is
  ∃-Irr-invariant only if the parameter is parametric, and an arbitrary
  element of the reading type need not be.
- **Restricting `U_κ` to parametric tuples fails.** It turns the
  invariant into data. Without UIP, equality of packs would then need
  equality of invariance proofs. This is E39's respect problem again.

**The plan.** Factor first.
- `x : T(i)` and `y : T(j)` live at independent indices, so a value
  whose type mentions `i` cannot reach an operation on `y`.
- Hence `G` factors through unary observations with constant,
  possibly higher-order, interfaces. For example
  `fst x (λp. fst y (λq. snd x p)) = O_x(O_y)`, where
  `O_y := λb. fst y (λq. b) : Bool → Bool` and
  `O_x(ψ) := fst x (λp. ψ(snd x p))`.
- After factoring, parameters have constant types. The observation
  reading is then well founded by induction on the nesting of unpacks.
- The factorization is a defunctionalisation across independent
  indices. It still has to be defined on normal forms and proved.

Recorded as Lemma `rb-obs-wf` (open) in `conservativity-readback.tex`.

### E59. Dependent motives: observation tuples are telescopes (11 Dec 2026)

`unpack` may eliminate into a motive `C(z)` that depends on the union
element. The tuple type `U_κ` (E54) has elements that are not packs, so
`chat : Π(u : U_κ). C(u)` must be defined on every tuple, not only on
packs.

**Example.** `T(i) := Σ f a. Id(Bool, f a, true)`. The motive is
`C(z) := Id(Bool, φ z, true)`, where `φ z := unpack z (j,y). fst y (fst (snd y))`.
The body is `c := snd (snd x)`.
- On an arbitrary tuple, `φ_N(u)` need not be `true`, so the body's
  value cannot be read off a plain tuple.
- **Repair:** order observations by dependency and make the tuple a
  telescope: `Σ(v_φ : Bool). Id(Bool, v_φ, true)`. The body is then an
  observation whose result type mentions an earlier observation's
  value. `chat` projects it.

**What a telescope cannot express.** A motive that demands a path
between the union element and some other element, e.g.
`C(z) := Id(∃T, z, z')`. Its `chat` would need, for an arbitrary tuple,
a path to `z'`. In `N` this would need a quotient or unique choice from
`SProp`, and `N` has neither.
- **Why normal forms avoid it.** ∃-η is judgemental:
  `unpack s (i,x). d[pack(i,x)/z] ≡ d[s/z]`. So a body that builds such
  a path generically in `pack(i,x)` is η-reduced away.
- A body that builds it non-generically needs a structure-constant
  path from `pack(i,x)` to a fixed `z'` for all fibre elements. ∃-Irr
  gives such paths only between ¶-equal packs, and fibre paths exist
  only within one index.
- So such bodies do not arise in normal forms, except where the paths
  are refl up to ∃-Irr. In those cases the union reading identifies the
  packs (E54).

This should be stated and proved with the factorization lemma (E58),
as part of `rb-obs-wf`.

### E60. `♯` in the readback (11 Dec 2026)

- An ordinary `M : ♯A` can never be eliminated:
  - `M_♮` needs a crisp `M`;
  - there is no crisp identity induction (paper, `fig:cohesion`).

  So per occurrence, the ordinary reading of `♯A` is `unit`. ♯-η is
  then trivial.
- A crisp element of `♯A` is a pack of `sharpG G`: `A`'s shape points
  and validity, with standard value `tt`. `M_♮` is `A`'s guarded
  standard value of the pack.
- `a♯` in shape mode is `a`'s shape (`RS_sin`). Behind `🔒♯` every
  variable is crisp; ordinary ones are read by their lifts (`RS_lift`).
- ♯-β, `(b♯)_♮ ≡ b` for crisp `b`, holds judgementally in the reading
  (`RBTestEx.sharp_beta`).
- **E44's concern does not arise.** E44 found that lifting the
  statement's hypotheses brings back the universe condition, and under
  `🔒♯` hypotheses are lifted. But results built from ordinary
  variables behind the lock stay in `♯`, and the readback never
  eliminates them. So only *crisp* `♯`-terms are ever read through
  shapes, and those mention no hypotheses.

### E61. Coherence for crisp substitution needs E40's raw path actions (11 Dec 2026)

**Where coherence bites.**
- An H or flet motive has a crisp variable `y`, read by a pack. Its
  ordinary uses read `std(pack)`.
- At the base, `y` is instantiated at a crisp endpoint `a`, and the
  base type contains `a` read ordinarily.
- So we need `std(RS(a)) = ⟦a⟧`: the standard value of the shape
  reading is the ordinary reading.
- At an application `a = u b` with `u` an opaque crisp variable, this
  is `std(h_u(g_b)) = std(h_u(lift ⟦b⟧))`. That is respect (E39(2), E46).

**Reading `b` by its lift does not avoid it.**
- Choose `g_b := lift ⟦b⟧` for every non-junk argument. Then std∘RS is
  the ordinary reading by definition of `std` at function glue.
- But `u` may later be instantiated at a crisp function that inspects
  its argument's structure through `♭`, like E39's
  `G p := ⌜Id(♭B, p, f♭)⌝`. The motive's reading at `u := G` then
  compares packs built from `lift ⟦f⟧`, while the normal form compares
  `f`'s syntactic pack. These differ when `f` and `lift ⟦f⟧` are
  junk-different (`f := λx:0. 𝟏`).
- So arguments must keep their syntactic shapes, and respect is needed.

**The fix is E40's.**
- Function glue carries a raw path action `apR`.
- `Ψ` gives a valid raw path from `g_b` to `lift(std g_b)`, since their
  standard values agree.
- The action of a valid pack on it is a defined path in the codomain,
  which gives respect.
- Structure-inspecting functions (domain `♭B`) owe nothing on that raw
  path, because only identities are valid in `♭B`. A crisp function of
  type `B → U` cannot inspect structure: an ordinary variable is
  invisible behind `🔒♭`. So it owes respect, and its fundamental lemma
  provides it.

**Status.**
- `RawPathGlue.v` checks E39's example semantically (`respect`,
  `G_valid_flat`, `G_not_valid`, `flat_embedding`).
- `RBRaw.v` states the generic version:
  - glue with raw paths, `Phi` and `Psi`;
  - function glue with a raw action;
  - `respect` and `respect_lift`: a valid pack gives the same standard
    value at a shape and at the lift of its standard value;
  - function glue again has `Phi`, and `Psi` at lifts.
- What remains is to carry `apR` and raw-path validity into `RBMod`'s
  glue codes. This touches every glue code former.
- Once that is done, the coherence lemma's crisp case is: shape and
  ordinary readings agree on standard values, by induction, with
  `apR`∘`Ψ` at applications of opaque crisp functions.

**E58, addendum: the factorization argument.** Fix a normal form
`G(x, y)` in `Γ, x : T(i), y : T(j)`, of a type not mentioning the
indices, structure-constant in both `i` and `j`. Call a maximal subterm
that contains `y` but not `x` a *foreign* subterm, and look at the
position where it sits inside the `x`-part.
- The consumer at that position is one of three things:
  - a component of `x`, whose argument types mention only `i`;
  - a variable of `Γ` or one bound in `G`, whose types mention neither
    index except through an intersection instantiated at the indices;
  - a constructor (pair, λ) of such a term.
- An intersection instance `h@i@j` is read by polarity, and polarity
  separates the indices componentwise: `∀k l. (A(k) × B(l) → C)` reads
  as `(∃A × ∃B) → C`. So the foreign subterm enters `h`'s reading only
  through its polarity pack, which has a constant type.
- At a component of `x`, the foreign subterm must have an `i`-type.
  Built without `x`, it can only depend on `y` through subterms of
  constant types, by the same argument one level down.
- So every foreign subterm meets the `x`-part through a value of
  constant type, either an observation value of `y` or a polarity pack.
  `G` is then `O_x(O_y)`, with `O_x` and `O_y` unary and the interface
  their constant types.

This is an induction on `G` that follows its normal form. It still has
to be written out formally, including:
- dependent types, where a consumer's type depends on earlier
  arguments;
- nested unions.

### E62. Error points in every glue code; `exfalso` (11 Dec 2026)

- `GCode` now carries a partiality-algebra structure, `glat` and
  `gVlat`. Its error point is `glat sFalse _`.
- Each former supplies one:
  - `trivG`, now built over partial values `Lp S`, by flattening;
  - the universe, by `codeLat`: a partial code whose standard type is
    `∀ d : D. gS (k d)`;
  - `piG`, `opG` and `sharpG`, pointwise or inherited;
  - `onG`, from `GOn`'s `olat`;
  - `Param` shapes, by `goPi`, a pointwise product of fibre
    structures. The stand-in has a law `pVlat` for its validity.
    `contSI` satisfies it trivially.
- The syntax has `⊥` and `exfalso_A(p)`. Read ordinarily, `exfalso`
  eliminates the strict `⊥`. Read in shape mode (`RS_exfalso`), it is
  the error point of `A`'s glue, whatever the proof is: junk `⋆` has no
  reading.
- Tests:
  - all earlier tests still read back;
  - `junk_exfalso`: `exfalso_{U₀}(⋆)` reads as the error code, whose
    standard type has a canonical element.

### E63. Raw paths at every order, and a 2-cell at dependent lifts (11 Dec 2026)

**Mechanised (`RBRawL.v`, no axioms, funext as a hypothesis).**
- A raw-path glue code `GL` has:
  - partial shape points (`llat`);
  - raw paths with `SProp` validity, `Phi` and `Psi`;
  - two partiality structures on raw paths:
    - `rgd`: fixed endpoints, defined when `D` holds;
    - `rlat`: between two partial points;
  - a lift.
- Instances: `baseL S` (raw paths are partial proofs of equality) and
  `arrL A B`.
- `arrL A B` is again a `GL`:
  - `Psi` holds at *every* valid point, not only at lifts. At `p`, the
    raw path is guarded by `p`'s validity, and the equation is respect
    at `p`, then the hypothesis at `std p`.
  - The lift is `later`: wait for `p`'s validity, then lift. Its raw
    action waits for both endpoints and the raw path, then uses the
    codomain's `Psi`.
- So respect holds at every order of non-dependent function types
  (`respect_higher`).
- **Dependent respect needs no further law** (`respect_dep`):
  - A family sends raw paths to heterogeneous raw paths (`HR`). A valid
    one carries an equation of standard types, `hT`.
  - At a valid `p`, `std(f p)` transported along `hT` of the family's
    action at `toLift p` is `std f (std p)`.
  - The coherence lemma's type-level path at `u b` is that same `hT`,
    so the term-level cast and the type-level cast agree.

**The gap: lifts of dependent function types.** Let `D := Π(x : A). F x`.
- The lift of `k : Π x. lS(F(lift x))` at a shape `p` must land in
  `F p`. So it casts `k(std p)` back along `T_p := hT(F(toLift p))`.
- Its raw action at `r : p ~ q` needs a valid heterogeneous raw path
  over `F r`. By `Psi`, that needs a 2-cell in `U`:
  `Coh_F(r) : hT(F r) ⬝ T_q = T_p ⬝ ap(lS ∘ F ∘ lift)(Phi r)`.
- **When it is free.** If `F` is *standard-determined*, i.e.
  `lS(F p)` is judgementally `G(std p)` (guarded by `p`'s validity),
  then no cast is needed, and the raw action follows from `apD k`. This
  covers every family written in syntax over an ordinary variable
  without opaque crisp type families: `Id(A, x, a)`, `Π`, `Σ`, and so on.
  - It needs `std(lift x) ≡ x` judgementally. That holds when the lift
    is a constructor of the shape type, as `lpnow` is for `Lp`.
  - It needs either `SProp` propositional extensionality, to identify
    the guards `V p` and `V q`, or `HR` carrying maps instead of type
    equations.
- **When it is not.** `F := h_u`, the shape function of an opaque crisp
  `u : A → U` (a motive variable of `H`, or a `flet`-bound variable).
  - Validity of `h_u` is a proposition, so it cannot contain `Coh`,
    which is an equation between equations of types.
  - Reindexing `h_u` to make it standard-determined needs `Coh` to give
    the reindexed family an action.
  - Letting the raw action pick its own universe raw path breaks the
    agreement with the type-level cast in respect.
- **Where it bites.** The standard value of a crisp `w : (Π(x : A). u x)
  → C` applies `w`'s shape function to `lift_D k`. Validity of `w` asks
  for a valid argument. Weakening validity to pointwise validity (without
  the raw action) breaks the fundamental lemma: the body of `w` applies
  its argument to arguments built from other variables, which may be
  bound to lifts.

**Diagnosis: E39 one dimension up.** `Coh` is 2-dimensional raw
validity.
- Give raw paths their own raw paths ("raw 2-paths"), with `SProp`
  validity, `Phi₂` to equations between paths, and `Psi₂` back.
- `Coh_F(r)` is then `Phi₂` of `F`'s action on a valid raw 2-path
  between the parallel raw paths `r ⨾ toLift q` and
  `toLift p ⨾ lift(Phi r)` in `A`.
- That raw 2-path comes from `Psi₂` applied to
  `Phi r ⬝ Phi(toLift q) = Phi(toLift p) ⬝ ap(std ∘ lift)(Phi r)`. Given
  `Phi(Psi e) = e` and a judgemental `std ∘ lift`, this holds.
- The lift at a level-`n` structure needs level `n+1` of its families.
  E40's "no counterexample at dimension ≤ 1" is consistent with this.

**Plan.**
- Per normal form, only finitely many levels are needed. The levels are
  bounded by the nesting of dependent function types over opaque type
  families in its (finitely many) types.
- So the per-normal-form readback can use raw structure truncated at
  that level: raw `n`-paths for a fixed `n`, with `SProp` validity, and
  `Phi`/`Psi` at each level.
- At the top level, lifts need not be raw-valid, because nothing
  consumes their raw action there.
- To do:
  - mechanise level 2 (`Coh` from raw 2-paths) for one opaque family;
  - check that `Phi(Psi e) = e` is preserved by `arrL` (it needs
    `happly ∘ funext = id`, which `N` has);
  - state the truncation argument.

Until then, this is a gap in Lemma `rb-coh` and in validity of lifts at
dependent function types over opaque type families.

**E63, addendum: what level 2 must contain, and the risk.**
- **Valid families can violate `Coh`.** Over `baseL S`, take a family
  with a constant code whose standard type has a nontrivial loop `ℓ`, and
  let its action put `hT := ℓ` on some raw paths and `refl` on others.
  Every validity condition holds, since validity is `SProp`. `Coh` fails.
  So the extra structure is needed, not just a better proof.
- **Weaker validity for lifts does not help.** Three attempts fail:
  - Let function application ask only for pointwise validity (no raw
    action). Then `std` is defined, since it needs only pointwise
    validity of the lift. But respect of an opaque `w` at a syntactic
    argument `g` uses `w`'s raw action on a raw path from `g` to
    `lift(std g)`. If raw validity of `w` asks only pointwise validity of
    the endpoints, the fundamental lemma for raw validity fails: inside
    `w`'s body, arguments built from the bound variable are only
    pointwise valid, and a raw path of `Π` type need not act validly on
    them.
  - Quantifying the `Π` raw-path validity over pointwise-valid points
    needs `toLift` at non-respecting points, which do not have one.
    Such points exist: `λp. ⌜Id(♭B, p, f♭)⌝` is pointwise valid in
    `B → U` (E39(3)).
  - Quantifying it over fully valid points brings back raw validity of
    lifts.
- **What level 2 contains.** `Coh_F(r)` compares `F` on two parallel raw
  paths, `r ⨾ toLift q` and `toLift p ⨾ lift(Phi r)`. It also uses that
  `F` preserves composition and identities up to 2-cells. So a level-2
  shape point of `A → U` is a raw pseudo-functor:
  - `h` and `act`, as now;
  - `act₂` on raw 2-paths;
  - comparison raw 2-paths for composition and identities.

  All of these are data. Their validity is `SProp`, and `Phi₂` turns
  valid ones into the 2-cells. Lifts at level `n` need level `n+1` of
  the families they are lifted over. So the per-normal-form readback
  works at a finite level, bounded by the nesting of dependent `Π` over
  opaque type families.
- **Risk to conservativity.** E40 found no counterexample at dimension
  ≤ 1. The obstruction here is 2-dimensional. A counterexample would
  have to use `H` at `♭(A → U)`, together with lifts at
  `Π(x : A). u x`, to force a 2-cell in `U` to be trivial. The hunt
  should be repeated at dimension 2 before the level-2 construction is
  mechanised.

**E63, update: level 2 discharges `Coh` (mechanised, `RBRaw2.v`).**
- Hypotheses on the family `F` over `A`:
  - `F2`: parallel valid raw paths with equal `Phi` get equal type
    equations;
  - `Fcomp`, `Fid`: `F` preserves composition and identities.

  These are what `Phi₂` gives on `F`'s action on valid raw 2-paths.
- Hypotheses on `A`: raw-path composition and identities, with their
  `Phi`, and `Phi(Psi e) = e`.
- Results:
  - `coh`: the 2-cell;
  - `liftD`: the lift of `Π(x : A). F x`;
  - `liftD_valid`: its raw action is valid;
  - `liftD_std`: its standard value is the given function.
- No axioms; funext is a section hypothesis.

**What the tower looks like.**
- Composition and identities need no new structure on `A`. They can be
  defined from `Phi` and `Psi`: `r ⨾ s := Psi(Phi r ⬝ Phi s)` and
  `id := Psi refl`. Then `Phi_comp` and `Phi_lid` are `Phi(Psi e) = e`.
- `Phi(Psi e) = e` at `arrL A B` needs:
  - `happly ∘ funext = id`, which `N` has;
  - level-2 data on the shape *functions*: `Phi_B(act_f ρ)` depends only
    on `Phi_A ρ`, which is the non-dependent `F2`.
  - So level-2 structure on `A → B` needs level-2 validity of its points,
    as expected.
- Level-2 validity of a lift needs level 3 of its family, and so on.
  Every level has the same shape: raw `n`-paths, `SProp` validity, and
  `Phi_n` and `Psi_n`.
- A cleaner presentation: raw paths are the shape points of the
  identity-type code, `Phi` and `Psi` are that code's standard map and
  lift, and raw actions are the shape reading of `ap`. Then the tower is
  the identity-type former iterated. The `n`-level truncation is the
  per-normal-form bound.

### E64. Identity types and `J` in shape mode (11 Dec 2026)

**The gap.** `RBMod` had no shape-mode reading of identity types. Crisp
terms of identity type need one, and crisp functions returning paths
need it under binders.

**The design** (`RBMod.idG`). A shape of `Id(A, a, b)` is either:
- `ids_refl e`, a *shape* equality `ga = gb`; or
- `ids_raw l`, a partial proof of the equation of the standard values,
  i.e. a raw path (E63).

The standard type `IdT` is guarded by the endpoints' validity, so the
code exists for any endpoints, including a bound shape variable.
`RMTm_crisp_id` reads a crisp path ordinarily at valid endpoints. There
its type is the ordinary identity type, judgementally.

**Why a reflexivity constructor.**
- `J`-β must hold in shape mode on the nose. After substituting `refl`
  for a path variable, the shape of `J … refl` is compared, as a pack,
  with `d`'s shape. Packs compare shapes, and `lift(std d)` is not `d`
  (E61).
- With `ids_refl`, `RS_J` transports `d`'s shape along the shape
  equality, and `J(refl) ≡ d` holds judgementally
  (`RBTestEx.crisp_J_beta`).

**Raw paths need coercion.**
- On `ids_raw`, `RS_J` uses a coercion of the motive's shapes along raw
  paths, `coeR`. It is a premise of the rule.
- Inside a crisp term, `J`'s path and motive variables are ordinary.
  They are invisible behind a further `🔒♭`, so the motive cannot
  inspect their structure, and its code family respects raw paths.
- So `coeR` is the raw-path action of the motive family, followed by
  `Psi` into the target. This is the integration of `RBRawL` into
  `RBMod` that E61 calls for.
- Validity of `J`'s shape at a valid raw path needs that coercion to
  preserve validity. That holds for the raw action of a valid family.
- Crisp *closed* paths in a normal form are `refl`, or neutral in crisp
  variables. Funext is only an ordinary hypothesis, invisible behind
  `🔒♭`. So raw shapes come only from crisp path variables.

**Also added:**
- `RSTy_bool`;
- `RS_if`: a crisp `if` waits for the scrutinee's shape, with a
  non-dependent motive. Read ordinarily, it agrees with the ordinary
  `if` up to a commuting conversion (`crisp_if_agrees`), a path rather
  than a judgemental equality.
- by erasure: `RSTy_exists`, `RSTy_forall`, `RS_gen`, `RS_inst`,
  `RS_coe`.

**E64, update: `H` in shape mode needs no premise.**
- The ordinary reading of `H`'s path (`RMTm_H`) is a shape equality
  `mkPk ga = mkPk gb`. So the readings have to match:
  - `○A` gets a second per-occurrence reading by its shapes
    (`RMTy_opS`, `RMTm_boxS`);
  - identity types at `○A` get their own shape code (`idOpG`), whose
    raw shapes are partial shape equalities.
- `RS_H`:
  - on `refl`, it transports along the shape equality, so `H`-β holds
    judgementally (`RBTestEx.crisp_H_beta`);
  - on a raw path, the result code is the partial code
    `codeLatP (lpD l) …`, and the shape uses `Hsem` on the shape
    equality the raw path provides once it is defined.
- No coercion is needed, unlike `J` (`RS_J`): at `○A`, raw paths already
  carry shape equalities.
- `codeLat` is now universe-polymorphic (`codeLatP`), so partial codes
  exist at level 1 too.

### E65. The universe as raw-path glue: lifts must be constructors (11 Dec 2026)

**The problem.**
- `RBRawL.GL` asks for `std(lat D k) = std(k d)`, which the lift law at
  function types uses. At the universe this is a *type* equation:
  `lat D k` is a partial code, and its standard type is
  `∀ d : D, lS(k d)`, which must equal `lS(k d)`.
- In `N` the two types are equivalent but not equal. Without
  univalence, nothing turns the equivalence into a path.
- Where it bites: respect for a crisp `w : (A → U) → C` at a syntactic
  argument `g` needs `Psi(g, lift(std g))`. That needs a path
  `std g = std(lift(std g))` in `lS A → Type`. Pointwise this is
  `X = (∀ vp : V(lift x), X)`, which is the same failure.
- Equivalences in place of type equations do not help. Ordinary terms
  of type `Id(U, A, B)` are read as paths in `N`'s universe, and an
  equivalence of readings cannot be cast into such a path.

**The fix: lifts as constructors.**
- Make the lift a constructor of every shape type:
  `lP A := lS A + lP₀ A`, with `std(inl x) := x`. Then `std ∘ lift`
  is the identity *judgementally*, at every type, the universe
  included: `std(inl T) = T`.
- At function types:
  - a lifted function `inl k` applied to a shape `p` is `inl (k x)`
    when `p = inl x`, and `lat (V p) (λ vp. inl (k (std p vp)))`
    otherwise;
  - a shape function `inr h` applied to `p` is `h p`.
- Then the lift needs no `lat` law. `lunl_lat` can be dropped from
  `GL`, and the universe is an instance:
  - shapes are `Type + GL`;
  - raw paths between codes are heterogeneous raw relations over a
    type equation (`RBRaw2.HU`);
  - `Phi` is the equation, `Psi` builds the relation from an equation,
    and `Phi(Psi e) = e` holds judgementally.
- `liftD` (E63) also simplifies: at a lift point there is no cast,
  because `T_{inl x}` can be taken to be `refl`.

**Interaction with ○-Cong (E39(3)).**
- `○(♭B → U) ≡ ○(B → U)`. Their shape types now differ in the lift
  summand: `(Pk B → Type) + aP` against `(lS B → Type) + aP`. The
  `aP` summands agree, since `♭B` and `B` have the same shapes and raw
  paths, and differ only in validity.
- A syntactic `G : ♭B → U` has an `inr` shape. Its shape and that of
  `λx. G(x♭)` are the same shape function, as before.
- A crisp *variable* `G` may have an `inl k` shape. Under ○-Cong it
  must then be mapped to `inr (λp. lat (V p) (λ vp. inl (k (mkPk p vp))))`.
  That is exactly the shape of `λx. G(x♭)` when `G := inl k`, so the
  shape equality that `H` needs holds judgementally.
- So ○-Cong is read by a map on shapes at `○`, the identity on `inr`.
  This is a per-occurrence conversion by a function rather than by a
  type equation. It is harmless at `○`, whose standard type is `unit`,
  but it needs a rule.

**Status.**
- Not yet mechanised. `RBRawL` is now universe-polymorphic, in
  preparation.
- To do:
  - `GL` with constructor lifts;
  - `arrL` and the universe as instances;
  - re-derive `respect`, `liftD`, and `Phi(Psi e) = e` at function
    types.

**E65, resolution: partial codes, not constructor lifts (mechanised,
`RBRawU.v`).**
- The failure came from `RBMod.GU0`'s choice: every code valid, and
  partial codes built by `codeLat`, whose standard type is a Π over the
  guard.
- Instead, let the universe's shape points be *partial codes*
  (`Lq GL`), with validity = definedness. The standard type of a
  defined partial code is that of its value, and it takes the
  definedness proof. So:
  - `std(lat D k) = std(k d)` holds judgementally (`univL`, the
    partiality law is `reflexivity`);
  - the lift `T ↦ lqnow (baseL T)` has `std ∘ lift = id`
    judgementally;
  - raw paths between partial codes are partial heterogeneous raw
    relations over a type equation (`HV`). `Phi` is the equation, and
    `Psi` builds the relation an equation induces (`hvOf`).
    `Phi(Psi e) = e` holds judgementally (`univL_PhiPsi`).
- So the universe is an instance of `GL`. `arrL A univL` is one too, by
  `RBRawL`, and respect for type families holds at every order
  (`respect_family`). No axioms.
- The constructor-lift design of E65 and its ○-Cong complication are not
  needed.
- For `RBMod`: `GU0` should move to partial codes (`gP := Lp-of-codes`,
  `gV := definedness`) before lifts at function types into `U` are
  added there. Its current rules do not lift at such types, so nothing
  breaks yet.

### E66. A way around the tower: constructor lifts and an identity raw path (11 Dec 2026)

**Where E63's 2-cell came from.** The lift of `D := Π(x : A). F x` at
a shape `p` casts along `T_p`, the family's type equation at `toLift p`.
For the lift to relate correctly to itself at lift points, `T_{lift x}`
must be `refl`. Validity cannot force that, so a 2-cell is needed.

**Proposal.**
- *Lifts are constructors.* Shapes are `lS A + lP₀ A`, with
  `std(inl x) := x`. Then `std ∘ lift` is judgementally the identity.
  E65's resolution keeps this compatible with the universe: partial
  codes are `inr`, defined codes of standard types are `inl`.
- *An identity raw path* `rid p : R p p` is a constructor of raw paths.
  A shape function's action is given on the other raw paths only, and
  extended by `act(rid) := rid`. So every action preserves identities
  judgementally.
- *`toLift` by cases on the shape:* `toLift (inl x) := rid`, and
  `toLift (inr p₀) := Psi(…)`. Then `T_{inl x} = refl` judgementally for
  every family, opaque ones included.
- *The dependent lift* is
  `lift k (inl x) := inl (k x)` and
  `lift k (inr p₀) := lat (V p₀) (λ v. lift(rew⁻¹ T_p (k (std p))))`.
  - At `inl x`, its raw relation to itself is `rid`.
  - At `inr p₀`, the relation to `lift k (inl (std p))` is `Psi` of
    `rew T_p (rew⁻¹ T_p (k (std p))) = k (std p)`, which is `rew_opp_r`.
  - So no 2-cell is needed.
- *Validity asks for respect along `toLift` only:* for each valid `p`,
  the shape function relates `f p` to `f (inl (std p))` over the
  family's relation at `toLift p`. This is data with `SProp` validity,
  as E40 requires.

**What must be checked.** The fundamental lemma must hold for
toLift-respect.
- Example: `λx. f (g x)` relates `f(g p)` to `f(g(inl(std p)))` by
  composing:
  - `ρ_f(g p)`;
  - `J` along `Phi(ρ_g(p))` between `f(inl s₁)` and `f(inl s₂)`;
  - the inverse of `ρ_f(g(inl(std p)))`.
- The type-level relation for the codomain is built by the same
  composition from the family's own `ρ`. So the two agree by
  construction, as E63's "no higher coherence" argument claims.
- This uses composition and inversion of heterogeneous raw relations,
  which are data and need no laws.
- If this holds in general, the level tower of E63 is not needed. The
  mechanised level-2 result (`RBRaw2`) remains a fallback.

**E66, mechanised core (`RBRawC.v`, no axioms, no funext).**
- Codes have shapes `cS + cP0`. Raw paths in the domain have an
  identity constructor `rid`. A family acts on non-identity raw paths
  only (`Fa'`), and `Fa rid` is the identity relation.
- `toLift (inl x) = rid`, so `T (inl x) v = eq_refl` judgementally
  (`T_lift`).
- `liftD`: the lift of `Π(x : A). F x`:
  - `liftD_resp`: its respect data, with no 2-cell. At a structured
    point it is `Psi` of `rew_opp_r`.
  - `liftD_valid`: it is valid.
  - `liftD_std`: its standard value is the given function,
    *judgementally*.
- `respect_dep`: dependent respect from the respect data.

**The remaining question: the fundamental lemma with toLift-only
respect.**
- Non-dependent composition (`λx. f(g x)`) needs only composing
  equations, which is immediate.
- Dependent composition builds the family's relation at `toLift p` as a
  composite. Its pieces are the outer family's relations at
  `toLift(g p)` and at `toLift(g(inl(std p)))`, joined by `J` along
  `Phi(ρ_g p)`. The term-level relation is built from the same pieces,
  so it lies over that composite by construction.
- The coherence lemma (substitution) compares two such composites, one
  from the substituted normal form and one composed from readings.
  - Syntactic parts agree by path algebra: functoriality of `ap` and
    `rew`, which holds without UIP.
  - Opaque families enter only through their relations at `toLift q`,
    and both composites apply them at the same points `q`. So no
    naturality of opaque data is needed.
  - This is the "no higher coherence" claim in concrete form. It still
    has to be checked on the hardest case: substituting a syntactic
    family for an opaque type-family variable under a dependent
    function type.

**E66, update.**
- Families now act only along `toLift`: at a structured point they
  relate their code to the code at the lift of the point's standard
  value, and at a lift they are the identity. No other raw paths are
  needed; only heterogeneous relations with `Phi` and `Psi` remain.
- Dependent composition is mechanised (`RBRawC.compose`,
  `compose_valid`, `compose_respect`):
  - the family `x ↦ C(g x)` relates by a composite: `C`'s relation at
    `g p`, then transport along `g`'s respect equation, then the
    inverse of `C`'s relation at `g(lift(std p))`;
  - `x ↦ f(g x)` has respect data over that composite, assembled from
    `f`'s respect data and the transport;
  - no coherence between relations is needed. No axioms.

**E66, a whole fragment (`RBMini.v`, no axioms).**
- The fragment: simply typed λ-terms over base types, with crisp
  constants that are arbitrary valid packs of any type.
- The shape reading `sem` gives, for every term:
  - a shape in every environment of shapes;
  - validity in valid environments;
  - coherence: its standard value is the ordinary reading in the
    standard environment (`readback_coherent`).
- The respect data of `λx. t` is built from the coherence of `t` at
  `(ρ, p)` and at `(ρ, lift(std p))`, in the same recursion.
- Application uses the function's respect data (`app_std`). An opaque
  constant applied to a syntactic argument is the E61 case
  (`opaque_respect`).
- No raw paths, no levels, no lift law beyond computation.
- Next: dependent types and the universe in the same style.

### E67. `El` of partial codes, and a per-type bridge to ordinary types (11 Dec 2026)

**The tension.**
- E65 needs the universe's shapes to be *partial* codes (`Lq Code`).
  Then `std(X) = cS(lqval X v)` takes `X`'s definedness, and the
  partiality law holds judgementally.
- But a type family's code `p ↦ El(u p)` must be a *total* code for
  every shape `p`. A shape function is total, and junk and invalid
  points still need codes.
- For `X = lq D k`, the only uniform total code is the partial code
  `codeLat D k`, with standard type `∀ d : D, cS(k d)`. That is not
  judgementally `cS(k d₀)`. This is E65 again, at the level of
  elements.

**The fix: a bridge per type, not `cunl`.**
- Let the validity of an element shape of `codeLat D k` *include*
  definedness: `V(e) := sAnd D (λ d. V(e d))`.
- Read a valid element ordinarily by projecting at that `d`:
  `ost(e, v) := cunl (e (sfst v)) (ssnd v) : cS (k (sfst v))`.
  - Since `D` is a strict proposition, `cS(k (sfst v))` is
    judgementally `cS(k d₀)` for any `d₀`.
  - It is also judgementally the ordinary reading `std X v₀` of the
    code.
- The lift back is `ol x := λ d. inl x`, and `ost(ol x) = x`
  judgementally.
- The code's own `cS`, the guarded Π, is used only inside shape-level
  structure. It is never compared with an ordinary type.

**Consequence for the relation.** The bridge from a crisp term to its
ordinary reading is per type:
- `cunl` at most types, as `RMTm_crisp` does now;
- the projection at `El` of a partial code;
- `RMTm_crisp_id` at identity types (E64) is already of this kind.

So a semantic type carries:
- its code family;
- its ordinary type;
- a bridge `ost` from valid shapes to the ordinary type;
- a lift `ol` back, with `ost ∘ ol = id` judgementally.

The fundamental lemma states coherence through `ost`.

### E68. Lifts as guarded ordinary values: a dependent readback with no tower (11 Dec 2026)

**The design (`RBDep.v`, no axioms).** A semantic type over a semantic
context has:
- structured shapes `P0` with validity `V0`;
- an ordinary type `To` over standard environments;
- a bridge `ost0` from valid structured shapes to `To`.

Its shapes are `Sh A ρ := (∀ vρ, To(std ρ vρ)) + P0 ρ`, so the lift
summand consists of *ordinary values guarded by the environment's
validity*. Consequences:
- The bridge computes on lifts, and the lift `ol x := inl (λ _. x)`
  satisfies `ost(ol x) = x` judgementally.
- A lifted function applies to *any* shape by computation:
  `appS (inl g) s := inl (λ v. g (ost s))`. No partiality is needed, so
  `lat` and its law disappear. With them go:
  - E65's problem, the partiality law at the universe;
  - E67's problem, `El` of partial codes.
- The universe's shapes are lifted types or (closed) codes. `El X` is
  total, and its bridge transports along `X`'s coherence.
- A structured shape of `Π(x : A). B` carries respect data: at each
  valid point, an equation between the ordinary values of its results
  there and at `ol(ost s)`. Since `ost ∘ ol` is the identity
  judgementally, both sides live in the same ordinary type and no cast
  is needed. Lifted functions need no respect data.
- Coherence of each rule holds by construction:
  - `lam`: its respect data comes from the coherence of the body at the
    point and at its lift;
  - `app`: the function's respect data, then `apD` along the argument's
    coherence.

**E63's case** (`example_E63`): an opaque type family over `x : A`
(standing for `u x`), and an opaque higher-order constant `w` on
`Π(x : A). El(u x)`, applied to a syntactic `λ`. This reads back with
coherence. No 2-cell, raw paths or levels are needed: the domain's lift
is a constructor, and respect is asked of structured shapes only.

**What remains for a full fragment:**
- weakening and substitution of semantic types under binders, needed
  to apply weakened constants (`wkTy A (Pi B C)` is not syntactically a
  `Pi`);
- identity types (E64's shape design), `♭`, `H`, unions and the rest.

These are the same constructions as before, in this setting. E63–E67
are superseded by this design; `RBRaw*` remain as the record of the
route.

**E68, consequences.**
- *Partiality only over the environment's validity.*
  - A lifted shape is guarded by the validity of the *current* context.
    An argument's validity is part of the extended context's validity.
  - So every guard that `lat` used to handle becomes `EV ρ`, which the
    bridge receives as an argument. For example, an elimination of a
    lifted boolean (`if`), or of a lifted `♭`-value (`flet`), returns
    `inl (λ vρ. …)` or a structured shape guarded by `EV ρ`. Its bridge
    applies the guard to `vρ`, judgementally.
  - At the universe, a guarded code `EV ρ → Code0` has bridge
    `cTo (k vρ)`, again judgementally. E65 and E67 do not arise.
- *`J` on a lifted path is the lift of the ordinary `J`:*
  `inl (λ vρ. J_ord (ost d) (p vρ))`. Its bridge is the ordinary `J`,
  judgementally. So E64's coercion premise `coeR` is not needed for
  lifted paths. On the shape of `refl` (a shape equality), `J`
  transports, and `J`-β holds judgementally.
- *Structured raw paths.* A crisp path variable bound with an arbitrary
  structured shape (a partial proof) still needs the motive to act on
  it. In E68 the structured shapes of `Id` can be restricted to shape
  equalities: an identity type's structured shapes are `sh a ρ = sh b ρ`,
  and everything else is lifted. Then `J` is defined in both cases.
  - Is every crisp path's shape a shape equality or a lift? Closed crisp
    paths in normal forms are `refl` or neutral in crisp variables
    (E64), and a crisp path variable's pack is an arbitrary valid shape
    of `Id`. So yes, once `Id`'s shapes are defined this way.
- *Remaining infrastructure.* Weakening and substitution of semantic
  types under binders hold only up to propositional equality: the
  ordinary environment of a substitution `⟨id, a⟩` is the standard one
  only up to `a`'s coherence. So the interpretation of a normal form and
  the CwF operations agree up to transport. This is the substitution
  lemma (`rb-coh`) in this setting. Its 2-dimensional content is
  equations between coherence proofs, and they are proved by the same
  induction that builds them.

### E69. Moving lifts between contexts: guards in validity (11 Dec 2026)

**The problem (found while extending `RBDep`).**
- In context `Γ, x : A`, the shape of `x` may be a lift
  `inl f`, with `f` guarded by `EV(ρ, s)`.
- To apply a *closed* opaque constant `u : A → U` to `x`, `u`'s shape
  function needs a shape of `A` in the *closed* context. That is an
  unguarded lifted value or a structured shape.
- `f` cannot be evaluated without `EV(ρ, s)`. So converting the
  argument needs partiality over a proposition that is not the closed
  context's validity. The same happens for weakening in general:
  - `wkTy A (Pi B C)` is not a `Pi` over the extended context;
  - going under a binder needs a map from `Sh A[σ] δ` to `Sh A (σ δ)`,
    and lifted values cannot be moved back along a weakening.

**The fix: partial structured shapes whose guard is in their validity.**
- Each type has, among its structured shapes, *guarded* shapes `(D, k)`
  with `k : D → Sh A`. Their validity is `sAnd D (λ d. SV (k d))`, and
  their bridge evaluates `k` at the `d` that validity carries:
  `ost (D, k) v := ost (k (sfst v)) (ssnd v)`. This holds judgementally.
  - This differs from `RBMod`'s `codeLat`, whose standard type is
    `∀ d. …`. Here the guard is *never* abstracted in a type, only
    carried in validity.
- At the universe, a guarded code `(D, k)` has bridge `cTo (k d)`.
  `El (D, k)` has element shapes `∀ d, Sh (k d)`, with validity
  including `d` and bridge at that `d` (E67).
- Converting a lifted value `inl f` (guarded by `EV ρ'`) to a closed
  shape gives `(EV ρ', λ v. inl (λ _. f v))`.
  - In a valid environment of the larger context, its validity holds,
    and its bridge is `f v`.
  - So the closed constant's respect data and validity apply, and
    coherence holds.
- Weakening and `σ↑` are then defined on shapes by such conversions.
  Agreement with direct interpretation is up to transport, as in
  E68's substitution lemma.

**Status.** `RBDep` covers the case where the opaque family is given in
context (`uX`). Closed constants applied to variables need these
conversions. That is the next mechanisation step.

**E69, mechanised (`RBDep2.v`, no axioms).**
- Shapes are an inductive type with three constructors: `sLift`,
  `sStr`, and the generic guarded `sGd D k`. Validity and the bridge are
  defined by recursion, and the bridge at `sGd` evaluates at the `d`
  that validity carries.
- `cvC` turns a lift guarded by `EV r` into a closed guarded shape.
  `appC` applies a closed opaque constant of `Π` to an argument in any
  context, with result type `substC`, and has coherence.
- `El` is defined over guarded universe shapes. A guarded code's
  structured elements are functions of the guard, and their validity
  carries it.
- `example_E63`:
  - a closed opaque `u : A → U` applied to the bound variable;
  - `D := Π(x : A). El(u x)`;
  - a closed opaque `w : D → Bool` applied to a syntactic `λ x. t`.

  It reads back with coherence, and its ordinary reading is
  `cord w (λ x. ord t x)` by `reflexivity`.
- No 2-cells, raw paths or levels are needed.

**E69, identity types (mechanised, `RBDep2.v`).**
- `IdT A a b`: its structured shapes are shape equalities
  `sh a r = sh b r`. Its bridge is
  `coh_a⁻¹ ⬝ ap ost (e) ⬝ coh_b`. `reflT` has shape `eq_refl`.
- Transport `tr` along `p : Id(a, b)`, with motive `C` over `x : A`, by
  cases on `p`'s shape:
  - on a shape equality, it transports the motive's *shape*. On `refl`
    it keeps `d`'s shape judgementally (`tr_refl_sh`);
  - on a lifted path, it is the lift of the ordinary transport;
  - on a guarded shape, it is guarded.
- Coherence is proved (`trS_ost`). The only 2-dimensional step is a
  square of transports (`rew_square`), proved by path induction. No
  coercion of shapes along non-trivial paths is needed, so `RS_J`'s
  premise in `RBMod` is not needed here.

### E70. `♭` in the semantic readback: crisp prefixes have packs as ordinary environments (11 Dec 2026)

**The issue.** In E68/E69 a type's ordinary reading `To : OE G → Type`
depends only on standard values. The ordinary reading of `♭B` is the
type of *packs* of `B`'s code, and that code depends on the crisp
variables' *shapes*. So `To(♭B)` needs those shapes.

**The design.**
- Gather crisp variables into a prefix `Δ`, as in dual-context
  presentations. SepTT's locks only restrict which variables a term may
  use.
- Give the prefix the ordinary environment `OE Δ := {r : Env Δ | EV r}`
  (packs), with `std r v := (r, v)`. Then a crisp variable's ordinary
  value is its pack, and its *standard* value is the bridge of its
  shape.
- `♭B` for `B` over `Δ`:
  - structured shapes are `B`'s shapes, and validity is `SV`;
  - its ordinary type at `(r, v)` is `{s : Sh B r | SV s}`;
  - its bridge is `(s, v) ↦ (s, v)`;
  - lifts are ordinary packs, guarded by the environment.
- `a♭` has `a`'s shape.
- `flet u := M in N`:
  - on a structured shape of `M` (a `B`-shape), it binds `u` to it;
  - on a lifted `M`, it binds `u` to a guarded shape
    `sGd (EV r) (λ v. ppt (f v))` (E69);
  - so `♭`-β holds on structured shapes judgementally.
- `flet` binds into the crisp prefix. Ordinary variables after it are
  reinterpreted over the extended prefix, by weakening.
- `○A`:
  - its shapes are `A`'s shapes, all valid;
  - its ordinary reading is the shape (for `H`'s paths, E64) or `unit`,
    per occurrence;
  - identity types at `○A` have shape equalities as structured shapes,
    and so does their ordinary reading, so `H` transports shapes, as
    `tr` does.

**Status (mechanised, `RBDep2.v`, no axioms).**
- `Cr`, `Flat`, `fint`, and `flet` with a non-dependent motive are
  done, with coherence.
- On a lifted scrutinee, `flet` binds the crisp variable to a guarded
  shape. Weakening back from the extended crisp context uses `unwk`,
  which guards by the new variable's validity.
- `flet_beta`: `flet u := a♭ in N` has `N`'s shape at `a`'s shape,
  judgementally.
- `○` and `H` are mechanised:
  - `Open A`: its shapes are `A`'s shapes, all valid, and its ordinary
    reading is the shape;
  - `box`, and `substCr`, which is strict because the crisp context's
    ordinary environment holds shapes;
  - `Hterm`, with a motive over the crisp variable, and with coherence.
    Since an ordinary path in `○A` is a shape equality, `H` transports
    the motive's *shapes* along structured and lifted paths alike;
  - `HS_refl`: `H`-β on `refl` holds judgementally.

  The only non-trivial step is that the bridge of a structured
  `○`-shape equality is its injectivity projection (`ostEq_str`), a
  small inversion.
- `J` with a motive over the endpoint and the path is mechanised
  (`RBDep2.Jterm`). The motive `C` lives over `x : A, p : Id(a, x)`,
  with `x`, `a` and `p` read through general weakening (`wkTy`, `wkTm`,
  `var`).
  - *The substituted motive `C[b, q]`.* Its bridge must move from the
    ordinary point of the shapes to the point `(ord b, ord q)`. Over a
    fixed `o`, those points lie in the based path space
    `Σ x. ord a o = x`, which is contractible without UIP. So every
    path needed is the canonical one (`spath`), and any two are equal
    (`Sp_prop`). No coherence between coherence proofs arises.
  - *Shapes.* On a structured path `e : sh a ρ = y`, `J` is path
    induction on `e` with `y` free. This typechecks because the
    motive's path-type shape at `(ρ, y)` is the image of `e` under
    weakening, `f_equal wkS e`. On `refl` it returns `d`'s shape.
  - *Lifted and guarded paths.* On a lifted path, `J` is the lift of
    the ordinary `J` (transport from the centre). A *guarded* path shape
    `sGd D k` changes the motive's environment, so `J` cannot pass under
    the guard. It returns the lift of the ordinary `J` instead, whose
    validity carries the guard's witness.
  - *β.* `J_beta_ord` holds judgementally. `J_beta_sh` gives `d`'s
    shape up to the motive's conversions.
- Still to do: `H` with a motive over the path as well; it has the same
  structure.

### E71. Unions in the semantic readback: lifts must be index-free (11 Dec 2026)

**The conflict.** In E68, a lift of `A` at `ρ` is an ordinary value of
`A`'s ordinary type at `std ρ`. For a family `T` over an index `i`, the
shapes of `T(a)` and `T(b)` are then different types: the lift
component of `T(a)` holds `T(a)`-values. But SepTT asks more.
- Under `¶`, `T(a) ≡ T(b)` by the formation premise, so an ordinary
  `y : T(a)` can be used at `T(b)` inside `box`.
- `box (pack(a, y)) ≡ box (pack(b, y))` by `∃`-Irr, so
  `refl : Id(○(∃ i. T), box pack(a, y), box pack(b, y))` is a normal
  form. Identity shapes of `○A` are shape equalities (E64, E70), so the
  two packs must have equal shapes.
- Converting `y`'s lift from `T(a)` to `T(b)` loses it. The best
  available is a lift guarded by `Sq(a = b)`, which differs from the
  original.

So `○`, `H` and unions need *index-free* shapes for shape-constant
families, as in SepTT's intended model: one carrier for all `T(i)`,
with validity depending on `i`.

**Candidate fix (tagged lifts).**
- A family shape-constant in an index `i : X` has one *carrier* of
  shapes over the rest of the environment. A lift in it is *tagged*
  with an ordinary index value: `(j, x)` with `x : T_o(j)`. Structured
  shapes are index-free already, once their components are.
- Validity at index `j'` is per index. A tagged lift `(j, x)` is valid
  at `j'` when `Sq(j = j')`, and its bridge there is the squashed
  transport `trP`. Shape-constant families have one: through
  propositions by `SProp` elimination, through `Param` fibres by the
  stand-in (E55), and through `Π` and `Σ` functorially.
- An ordinary `y : T(a)` has the carrier shape `(a, ⟦y⟧)`, whatever
  index it is later used at. So `⌊pack(a, y)⌋ = ⌊pack(b, y)⌋ = (a, ⟦y⟧)`
  judgementally, which is `∃`-Irr in shape mode.
- **The union's bridge needs no index.** The union's ordinary reading
  is the observation tuple `U_κ` (E54). The bridge of a carrier shape
  `s` evaluates each observation's *shape-mode* reading on `s` and
  takes the result's bridge. Observations have index-free result types,
  and their shape-mode readings do not depend on the index (erasure).
  Validity holds because `s` is valid at *some* index, and validity is
  in `SProp`. The result equals `pk(j, ost_j s)` for every `j` at which
  `s` is valid, by the observation's coherence.
- So a crisp union element (from `let u♭ := m`) can be unpacked in
  ordinary mode. This is the case where RBMod's erasure reading at the
  error index has no bridge to `U_κ`.

**Open in the fix.**
- `trP` for identity fibres `Id(A, a(i), b(i))` with structure-constant
  but index-dependent endpoints. Their ordinary readings vary with the
  index, and a squashed path cannot be eliminated into them. Validity
  across indices may have to be restricted there. This only matters for
  packs of `♭(T(b))` that hold lifts tagged at another index.
- Contexts must distinguish index variables, whose types are read by
  carriers, from structural ones.

**Mechanised (`RBUnionDep.v`), on one index:**
- the carrier with tagged lifts, and validity and bridge per index;
- `∃`-Irr on shapes: `y : T(a)` packed at any index has `y`'s carrier
  shape, which is a valid union shape with bridge `pk(a, y)`
  (`pack_any_index`);
- the index-free union bridge `ostU`, which agrees with `pk` at every
  valid index (`ostU_pack`);
- as a consequence, `pk(b, trP y) = pk(a, y)` (`packs_tr`). So the
  transport case of the packs lemma follows from the observations'
  coherence;
- ordinary `unpack` of a crisp union element, with β (`unpack_beta`);
- a squashed transport for `P(i) → Bool`, with the identity law
  judgemental.

The observations' shape-mode readings are assumed to be index-free,
valid at every index where the argument is, and coherent. These are
what the shape-mode half of the existence lemma must provide, for
structure-constant bodies.

**E71, continued: where bridges across indices are needed.**
- *`○` never needs one.* The ordinary reading of `○A` is its shape
  (E70), and its shapes are all valid. So lifts tagged at the index of
  an ordinary variable's declared type, which is how ordinary variables
  enter under `¶`, are inert names there. They are needed only so that
  shape equality validates `∃`-Irr.
- *The union bridge needs only the tag's own index.* `ostU` evaluates
  an observation's shape-mode reading on the carrier shape, at the
  index where it is valid. Inside an observation, a lifted function
  tagged `a` is applied to components of the same element, also
  tagged `a`. Arguments from `Γ` have index-free types. Another element
  of the same class would have its own tag, and that case is the
  binary observation that `rb-obs-wf` factors away.
- *What remains is the identity law at the own index.* A tagged lift
  `(a, x)` has bridge `trP_{a→a} x` at `a`. Coherence of a pack of a
  crisp term with a lifted shape needs this to be `x`. That law is
  judgemental in each of these cases:
  - index-free fibres, where `trP` is the identity;
  - propositions, by definitional proof irrelevance (`RBUnionDep.propTr_id`);
  - `Π` over such fibres;
  - `Param` stand-ins whose transport is the identity on the diagonal,
    which holds for `constT` and `propT`.

  For an identity fibre `Id(A, a(i), b(i))` with structure-constant,
  index-dependent endpoints, `trP` is built from the endpoints'
  cross-index relation, given by `rb-fl`. Its identity law then says
  that `rb-fl`'s proof on the diagonal is reflexivity, which is a
  2-cell. Nesting identity fibres adds one level per nesting. The
  nesting is bounded by the syntax of `T`, so the induction on `T` that
  builds `trP` can provide each level, provided `rb-fl` is proved with
  its diagonal reflexive. This is the remaining coherence question of
  E71.

### E72. Carriers in the dependent readback: tagged lifts need a coherent transport (11 Dec 2026)

Mechanising E71's carriers in a dependent semantic CwF over an index
context shows what tagged lifts cost.
- A term in an index context has one index-free shape. It is valid at
  every index where its environment is, and coherent at each. When a
  tagged lift `(a, x)` is valid at `k` (`Sq(a = k)`), coherence at `k`
  goes through the squashed transport. For application of a lifted
  function this needs naturality, `ost_a s = tr(ost_k s)`, and the
  identity and composition laws.
- With a dependent `Π` over an index-dependent *relevant* domain, the
  transport of `Π` needs `tr_A ∘ tr_A⁻¹ = id` as a path. Its identity
  law then needs a 2-cell, and so on up. So tagged lifts need a
  transport that is coherent at all levels: a functor from the chaotic
  groupoid on the index type. A squashed path cannot be eliminated into
  `Type`, and strict equality with large elimination implies UIP for
  `eq`, so neither shortcut is available.

**Refinement: constructor lifts into index-free carriers.** An ordinary
value at index `a` can be lifted into the carrier by structure, as in
E66 and `RBPartial`, without a tag:
- at a proposition `P(i)`, the carrier is one point `★`, valid at `k`
  when `P k` holds;
- at `Π`, `λ s. later (V_a s) (λ v. lift (x (ost_a s v)))`. The guard
  is a strict proposition, so the shape type is index-free, and the
  bridge at `k` reads it through validity, not through transport;
- at `Param` fibres, the stand-in's carrier with its lift at each index
  (`GOn.olift`, E57);
- at index-free types, the E68 lift.

For these, no transport is needed. Cross-index validity is whatever the
structure gives, for instance `P k → P a`.

**Where transport remains: identity fibres.** A shape of
`Id(A, a(i), b(i))` is a shape equality or a lifted ordinary path, and
an ordinary path cannot be lifted to a shape equality. So lifted paths
stay tagged.
- *Over an index-free `A`.* The bridge at `k'` of a path lifted at `k`
  is `ra⁻¹ · p · rb`, where `ra : ⟦a⟧ k = ⟦a⟧ k'` is the zig-zag
  `coh_k⁻¹ · coh_{k'}` through `a`'s index-free shape. Since `A` is
  index-free, both coherences end at the same bridge. On the diagonal,
  `ra` is `coh⁻¹ · coh = refl`, so the identity law holds with no
  higher cell.
- *Over an index-dependent `A`* (a `Param` fibre, or `Π` into one),
  moving `p` to `k'` needs `A`'s transport with naturality, and its
  identity law needs a 2-cell. Iterating `Id` adds levels.

Mechanised for the transport-free part (`RBUnionDep`, second part):
carriers as one shape type with a lawful per-index structure, closed
under arrows, with `∃`-Irr, the union bridge, and cross-index
relatedness through the shape (`ipack_rel`), and no transport anywhere.

This is the one case left of the coherence question. It is a family
`Id(F·i, a(i), b(i))` with `F` a `Param` family and structure-constant,
index-dependent endpoints, used under `¶` or packed in a union. Stand-ins
whose transport is the identity on the diagonal judgementally, such as
`constT`, `propT` and the polarity shapes, make it disappear. Whether
every stand-in the existence lemma needs can be chosen that way is
open.

**E72, resolution of the remaining case (argument).** For
`Id(A(i), a(i), b(i))` over an index-dependent `A`, a lifted path at `k`
is tagged. Its bridge at `k'` is `nat_a⁻¹ · ap tr p · nat_b`, where `tr`
is `A`'s transport and `nat` its naturality on the fixed shapes of `a`
and `b`.
- The identity law at `k' = k` needs `nat` on the diagonal to be the
  inverse of `tr`'s identity homotopy. This is one 2-dimensional law
  of `A`'s transport.
- Nesting `Id` once more needs the same law for the identity fibre's own
  transport. Each level is one more law, and the laws do not follow
  from lower ones. A family over the squash of the index, coherent at
  every level, is what a squashed transport is, and for arbitrary
  fibres that is an infinite tower.
- *But only finitely many levels are used.* The nesting of identity
  types over `Param` fibres in a normal form `t` is bounded by `t`.
  Readings are chosen per normal form. So the reading of `♭Param(I)`
  can take `Param` shapes with transport coherent up to that depth, as
  data. Stand-ins built from crisp shapes inherit it, and evaluation
  continuations (`fevR`) pass it through.
- For `A` a proposition or an index-free type, every law is judgemental
  or follows by path algebra from the zig-zag of the coherences (E72
  above), with no data.

So carriers need no transport except at identity fibres over `Param`
fibres, and there a finite coherence depth, fixed by the normal form,
suffices. Not mechanised.

### E73. Dependent carriers: proofs as `SProp` components, and where lifts must be judgemental (11 Dec 2026)

**What dependent `Π` needs.** E68's respect data compares a shape
function at `s` and at the lift of `s`'s bridge. The two results have
ordinary types at the points `(o, ost s)` and `(o, ost(lift(ost s)))`.
In E68 these agree judgementally, because `ost ∘ ol = id`
judgementally. With the constructor lifts of E72 this must hold too,
or the respect equation needs a cast along `ost ∘ lift = id`, which is
E63's dependent-lift problem again.

**Propositions.** A box `Bx P` with an `SProp` field has no η in Rocq
8.18: the record cannot be primitive, and it is placed in `Prop`. So
`bx (unbx x) ≡ x` fails, and a family over `Bx (P k)` sees the
difference. The fix is to keep proofs out of `Type`:
- a context extended by a proposition has ordinary environments
  `sSig (OE G) P`, a record with primitive projections, a relevant first
  field and an `SProp` second field. It has η, and its second component
  is irrelevant, so a family over it cannot tell proofs apart
  (checked);
- the shape of a proof is one point, valid at `k` when `P k` holds,
  and its bridge is the proof itself.

Then `ost ∘ lift = id` is judgemental at propositions, and dependent
`Π` over a proposition needs no cast. Mechanised in `RBDep2`
(`extP`, `PiP`, `lamP`, `appP`). A proof has no shape, so a `Π` over a
proposition has its body's shapes and needs no respect data at all.

**Structured types.** At `Π` and `Σ` built from propositions and
index-free types, `ost(lift x)` is `x` up to η and the components'
laws. These are judgemental when the components' are, given η for
functions and records with primitive projections.

**`Param` fibres.** A stand-in's fibre is opaque, so its lift into an
index-free carrier is tagged, and `ost_k(lift_k y)` is the transport on
the diagonal. A family *dependent* on a `Param`-fibre variable then
needs the identity law in its respect data, as a cast, and nesting adds
coherence levels, as in E72. The same per-normal-form bound applies:
the depth of dependent families over `Param` fibres in `t` is finite,
and `Param` shapes are read with transport coherent to that depth.
Stand-ins whose transport is the identity on the diagonal
judgementally need none.

### E74. `rb-fl` at `○`: related environments must carry equal shapes (11 Dec 2026)

**The case.** `c(i, x) := g ⌜○T⌝ (box x)`, with `g : Π(X : U). X → Bool`
in `Γ` and `T(i) := P(i) → Bool`. Here `○T(i) ≡ ○T(j)`, and `c` is
structure-constant, so it is an observation of the union `∃i. T(i)`.
- `pack(a, λ(p : P a). f p) ≡ pack(b, λ(p : P b). f p)` by
  Eq-Structural: the two are `¶`-equal and have one type. So
  `refl` between them is a normal form, and their readings must be
  equal.
- If the observation reads `box x` as the lift of `x`'s *ordinary
  value* at its index, the two packs give `later (P a) …` and
  `later (P b) …`. `g` can tell these apart.
- Relatedness of ordinary values cannot help. At `P(i) → Bool`,
  `λ_. true` at `a` and `λ_. false` at `b` are related whenever `P b`
  is empty, yet `box` of them are not `¶`-equal.

**Fix.** Read `○` from shapes, never from lifts of ordinary values
computed afterwards.
- Environments carry shapes, as in E68. The shape of `box t` is
  computed from `t`'s erasure and the shapes of `t`'s free variables.
- A pack's observations are evaluated with the fibre variable bound to
  the packed term's ordinary value *and* its shape. Shapes of
  `¶`-equal terms are equal, by erasure on index-free carriers (E71).
  The pack's reading is still an `N`-term, since the shape of a
  syntactic term is computed from the lifts of its free variables.
- `rb-fl`'s relation at an index-dependent type relates pairs of an
  ordinary value and a shape: the values are related, and the shapes
  are *equal*. The packs of `¶`-equal terms satisfy this, and so do a
  value and its coercion, since `⌊coe_e v⌋ = ⌊v⌋`. At `○A` the
  relation is then equality, because the readings are functions of
  shapes.

`RBDep2.pack` already computes the union's bridge from the carrier
shape. What this adds is that the *ordinary* reading of a pack whose
observations read `○` must also go through the shape.

**E74, consequence: index-dependent variables are read by packs.** In
E68 a term's ordinary reading is a function of the ordinary
environment. A box's shape in an ordinary context must then be
computed from the ordinary environment, with ordinary variables lifted.
For a variable `x : T(i)` of an index-dependent type, the lift at `i`
reintroduces the guard problem above.
- So such variables are read like crisp ones (E70). Their ordinary
  reading is a *pack*: a carrier shape valid at the current index.
  Their ordinary uses go through the bridge.
- This is a per-occurrence reading. These variables are bound inside
  `t` (by `unpack`, `Λ`, or `λ` under them), never in `Γ`, so their
  readings are free.
- Variables of `Γ`, and other variables of index-free types, are still
  lifted. Their lifts carry no index.
- Then the shape of `box t` is a function of the ordinary environment,
  `¶`-equal terms have equal shapes, and `rb-fl`'s relation at an
  index-dependent type is equality of packs, with related bridges.

**E74 retracted.** The case does not arise. `H` takes its path at
`♭○A`, not at `○A` (paper, structural identity): the identity type of
`○A` is observationally trivial, and funext would make `H` at `○A`
inconsistent.
- So in ordinary positions `○A` is read as `unit` (`RBMod.RMTy_op`), and
  `g ⌜○T⌝ (box x)` sees `tt` whatever `x` is.
- Shapes of `○A` are read only under `♭`, at `♭○A`. Only crisp terms
  live there, and they cannot mention ordinary variables, the index
  included. This is how `RBDep2` already has it: `Open` exists over
  crisp contexts only.
- `rb-fl`'s modal clause is therefore the original one: trivial at `○A`
  in ordinary positions, and constant on crisp subterms.
- The consequence drawn above, reading index-dependent variables by
  packs, is not needed.

**E71, corrected motivation (after E74's retraction).** E71's example
used an ordinary `y` under `box`. In ordinary positions `○A` is read as
`unit`, so it forces nothing. The requirement is at `♭○A`, for crisp
terms: `(box pack(a, t))♭ ≡ (box pack(b, t))♭` for crisp `a`, `b`, `t`,
by `∃`-Irr under `¶`. `H` uses paths at `♭○A`, which are shape
equalities, so the two crisp pack shapes must be equal. Ordinary
`unpack` of a crisp union element needs the index-free bridge as
before.
- So carriers are needed for crisp terms only. Their lifts come from
  crisp variables' packs and are typed at the variable's declared
  index, which `toCar` uses. No ordinary variable is ever lifted into a
  carrier.
- Bridges are only ever taken at the index where a lift was made: in
  `ostU`, and in a crisp unpack whose validity comes from that index.
  The structure at other indices must still be *defined*, since a
  carrier is total in the index, but only the diagonal laws (`c_unl`,
  `c_lat`) are used. For `Param` fibres that is the identity law of the
  stand-in's transport. For identity fibres over them it is E72's
  finite coherence.

### E75. Crisp substitution is strict up to a structural bijection (11 Dec 2026)

- `RBDep2.toCr` and `fromCr`, between the shapes of `C` at `(ρ, sh a ρ)`
  and those of `C[a]` at `ρ`, invert each other *judgementally on each
  constructor*:
  - on lifts by η, the two guards being equivalent strict propositions;
  - on structured shapes by identity;
  - on guarded shapes by recursion.

  On a variable shape the round trip is propositional, by induction.
  The bridges agree (`toCr_ost`, `fromCr_ost`).
- So under a binder, `(Π B C)[a]` and `Π B[a] C[a↑]` correspond by
  `h ↦ toCr ∘ h ∘ fromCr`, with respect data carried by the bridge
  lemmas. Comparisons of crisp shapes, in `♭` packs and at `♭○A`, move
  along this bijection. This is the "up to transport" of the draft's
  substitution lemma, in crisp positions.
- **Making it judgemental would need a redesign.** Shapes would be
  indexed by point data: structured shapes, validity, a guard and the
  ordinary type at the point. The guard would be part of the type, so
  that `C[a]` at `ρ` has *the same* point as `C` at `(ρ, sh a ρ)`. Today
  the guards `EV ρ` and `EV ρ ∧ SV (sh a ρ)` are equivalent but not
  convertible. Not needed for the proof, so not done.

**Overall status of crisp coherence (E68–E75).** Mechanised in
`RBDep`, `RBDep2` and `RBUnionDep`, with no axioms beyond function
extensionality as section hypotheses:
- `Π`, `U`, `El`, closed constants in any context, weakening and
  variables;
- identity types, with `J` over the endpoint and the path;
- `♭`, `○` and `H`;
- propositions in contexts;
- the conversion rule;
- unions, intersections and coercion over index-free carriers.

Argued but not mechanised:
- index variables in contexts with dependent families (dependent lifts,
  judgemental at propositions by E73);
- finite coherence of `Param` transport for identity fibres (E72);
- the substitution lemma (this entry).

### E76. Index contexts: shape environments without the index (11 Dec 2026)

**Why `ext` with the index does not work.** Bind the index as an
ordinary variable, `ext G X`. A crisp `unpack` must then compute its
result shape from the body's shape at *some* index entry, before
knowing an index at which the union shape is valid; that is a strict
proposition, so no index can be extracted.
- At the error entry, every lift in the body's result is guarded by an
  invalid environment. This holds even for a weakened variable of `Γ`,
  so the result is never valid.
- At a valid entry, an index is needed as data.

**Index contexts.** The shape environment omits the index, while
validity and the ordinary environment are indexed by it:
`Env`, `EV : X → Env → SProp`, `OE : X → Type`,
`std : ∀ k ρ, EV k ρ → OE k`.
- A type has index-free structured shapes, and validity, ordinary type
  and bridge at each `k`. These are E71's carriers, generalised to
  contexts.
- A term has one shape, valid and coherent at each `k`. That is the
  semantic content of structure-constancy, and erasure is built in:
  the shape cannot see the index.
- Crisp `unpack`: the result shape is the body's shape at the union's
  carrier shape. Its validity comes from the union shape's validity at
  some `k`, by elimination of the strict existential into a strict
  proposition. Its coherence is the body's coherence at that `k`, with
  the union's bridge (E71) on the other side.
- Lifts. Variables of index-free types (weakened from `Γ`) lift as
  sections over `k`, valid everywhere. An ordinary value at one index
  `k` enters by the type's constructor lift at `k` (E72). Nothing is
  tagged, and nothing is transported, except at `Param` fibres.

**What this costs at dependent `Π`.** The bridge of a dependent `Π` at
`k` applies the shape function to the constructor lift of an ordinary
argument at `k`. Its respect data compares the codomain at `ost_k s`
and at `ost_k (lift_k (ost_k s))`. This needs `ost_k ∘ lift_k = id`:
- judgementally at propositions (E73), index-free types and `Π`/`Σ` of
  these, when the types are given concretely;
- as a law with casts at `Param` fibres, with the finite coherence of
  E72.

In a *generic* semantic CwF, where the domain is a variable type, the
law is a field and the casts appear at every dependent `Π`. So a
mechanisation of index contexts would either fix a universe of codes,
with lifts by recursion so that the law computes on concrete codes, or
carry E63-style coherence data to a fixed depth. Not mechanised. The
one-index case without further binders is `RBDep2`'s `Union` section.

### E77. Which coherence problems are artifacts of the shallow stand-in (11 Dec 2026)

The mechanisation reads ordinary values as Rocq values, so its
judgemental equality is Rocq conversion. A law proved by induction on
a type, such as `ost_A (lift_A x) = x`, is then only propositional
when `A` is a variable, and dependent constructions over a generic
domain need casts along it (E63, E73, E76).

In the paper the ordinary readings are `N`-terms, compared up to `N`'s
judgemental equality. There a law like `ost_A (lift_A x) ≡ x` *is*
proved by induction on `A`, using `N`'s β and η, and it is then
available as a judgemental equality in every dependent construction.
So:
- dependent lifts (E63) and dependent `Π` over carriers (E73, E76) need
  no casts in the paper's construction;
- the substitution lemma's "transport along coherence proofs" is, for
  these laws, judgemental equality in `N`;
- what remains genuinely propositional is data that `N` cannot compute
  with. That is `Param` stand-in transport, whose identity law on the
  diagonal is a path supplied by the stand-in. E72's finite-depth
  coherence is needed there, and only there.

The mechanisation therefore over-approximates the coherence needed. It
is still informative where it succeeds without casts, which is
everything in `RBDep2` and `RBUnionDep`.

### E78. `Param` in the semantic readback: no observation needed (11 Dec 2026)

- In `RBMod`, a crisp `F :: Param I → U₀` applied to an ordinary `Y`
  is read by `Y`'s observation of `F`'s shape function (`RMTm_oapp`).
  Lifting `Y` to a glue shape point would need stability of `I`, which
  is E46's obstruction.
- In the E68 setting the lift of `Y` is the guarded ordinary value
  itself, which needs nothing from `I`. Read `Param(I)` as a semantic
  type:
  - structured shapes are `Param` shapes;
  - the ordinary type is functorial relational continuations;
  - the bridge is evaluation (`RBPar.fevR`).

  Then `F Y` is `F`'s shape function at `ol Y` (`RBDep2.app`/`appC`),
  and `F`'s pack carries respect data, which gives coherence.
- When `Y` is the evaluation at a crisp shape `s₀`, respect says that
  `F` at `s₀` and at `ol(fevR s₀)` have the same ordinary value. This is
  the agreement that `RBTest.JP_readback` needed from the observation
  reading, now as an instance of respect.
- So E46's obstruction does not arise in the semantic readback. The
  observation reading of crisp `Param` functions can be dropped there.
- Mechanised: `RBDep2.ParamT`, `F_at_cont`, `F_respect`.

### E79. `♯` and the counit of `♭` in the semantic readback (11 Dec 2026)

- In `RBMod`, a crisp element of `♯A` is a pack of `sharpG`, whose
  standard value is `tt`. In the E68 setting this breaks. A crisp
  variable `u :: ♯A` may have a *lift* as its pack, since lifts are
  always valid, and a lift of `tt` carries nothing for `u_♮` to return.
- So in crisp positions `♯A` is read by `A`'s packs, as `♭A` is.
  Ordinary positions keep `unit`, since an ordinary element of `♯A` is
  never eliminated (E60).
- Then `u_♮` is the counit `♭A → A` on crisp terms (`RBDep2.fout`):
  - a structured shape gives `A`'s shape;
  - a lifted pack gives its shape, under the environment's validity.

  Its ordinary reading is the pack's bridge. `♯`-β, `(b♯)_♮ ≡ b`, holds
  on shapes judgementally (`fout_beta`).

### E80. `H` with a motive over the path (11 Dec 2026)

- `H`'s motive is over a crisp `u :: A` and an ordinary path
  `p : Id(♭○A, (box a)♭, (box u)♭)`. In a crisp context the ordinary
  reading of that path type is an equality of `A`-shapes. In the
  extended context these are *weakened* shapes: `wk (sh a) = wk s` at
  the environment `(ρ, s)`.
- `J` over the path (`RBDep2.Jterm`) worked because its ordinary
  points are ordinary values, untouched by weakening, so the based path
  space was literally `Σ x. ord a = x`. For `H` it is
  `Σ s. wk_s (sh a) = wk_s s`. This is contractible because `wk_s` is
  an equivalence on valid shapes, given funext:
  - on lifts it is precomposition with the equivalence
    `EV ρ ↔ EV ρ ∧ SV s`;
  - on structured shapes it is the identity.

  That is an embedding argument, not literal contractibility.
- On shapes, `H` is path induction after un-weakening, as in
  `Hterm`, and `H`-β holds judgementally.
- In the paper, weakening of `N`-terms is strict, so the path space is
  literally based and the argument is `J`'s (E77). In the shallow
  stand-in it needs either the embedding argument or strict weakening,
  that is, the point-data redesign of E75. The motive-over-the-crisp-
  variable case is mechanised (`Hterm`); the path-dependent case is
  not.
