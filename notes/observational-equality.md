# Observational equality in IGTT: what ordinary J can do

Working notes. Status: design exploration, nothing mechanised yet.

## Setup

Two propositional equalities, plus definitional equality:

    a ≡ b   ⇒   Id_s(A, a, b)   ⇒   Id_o(A, a, b)

- `≡` is definitional equality. It is already structural: by
  Eq-Contracted it is decided in the contracted phase `¶_c`, where
  only raw structure exists.
- `Id_s` is structural equality: today's IGTT `Id`.
- `Id_o` is full (observational) equality. It is a proposition (sort
  `P`) and holds funext, propext and, later, quotient soundness.
  - In the model `Id_o(A, a, b) := V_A(a, b)`: validity becomes a
    partial equivalence relation (PER) on raw data instead of a predicate.
  - Under `¶_c` every proposition is trivial, so `Id_o` says nothing
    there. Structure is only visible under `¶_c`, and observation only
    outside it.

Type checking uses `≡` only, so it never needs `Id_o`.

## No-go: unrestricted J for Id_o is inconsistent, even into P

Let `f := λx:𝟎. 𝟏` and `g := λx:𝟎. 𝟎`, both of type `𝟎 → ℙ`.

1. `¬Id_s(f, g)`: this is Theorem `thm:funext`
   (`FunextDerivation.v`).
2. `Id_o(f, g)` by funext, vacuously.
3. Take the motive `C(y) := ¬Id_s(y, g)`. It is a proposition, so it is
   also raw-constant in `y`.
4. Transport `d : C(f)` along `Id_o(f, g)` to get `¬Id_s(g, g)`. That
   contradicts `refl`.

The same works with `C(h) := {ℙ | ¶_c ↪ h ⋆}` (the old refutation)
whenever `h ⋆` is the raw code of no valid proposition.

So some well-formed families do not respect `Id_o`, which confirms the
worry about types respecting different equalities. The leaks are the
formers whose *validity* (inhabitation) depends on raw structure of a
term with non-trivial `Id_o`:

- `Id_s` at non-discrete types: functions, `ℙ` (propext), universes,
  and later quotients;
- extension types whose boundary mentions such a term.

The other formers do not leak:

- `○_c A` is observationally trivial: all its elements are
  `Id_o`-related, since they live under `¶_c`. So `box` respects
  `Id_o`, and `H_c` must stay an `Id_s` rule.
- The truncation `●_c A` respects `Id_o`, provided `A` does.

The motive in step 3 is a raw-constant proposition. So no condition on
the shape of the motive can save unrestricted J. The restriction has to
say how the motive *uses* the endpoint.

## Positive result: identity transport

Suppose the motive `C(y, q)` (with `y : A`, `q : Id_o(A, a, y)`) satisfies
two conditions:

- **(a) shape-irrelevance.** Checkable judgementally, like the premise
  of ∀-Intro:

      (Γ, y, q, y', q')|¶_c ⊢ C[y, q] ≡ C[y', q'] type

- **(b) respect.** The validity of `C` respects `Id_o` in `y`. This is
  enforced below.

Then

    J_o(C, d, p) : {C[b, p] | ¶_c ↪ d}       for d : C[a, refl], p : Id_o(A, a, b)

That is, transport along full equality is *structurally the identity*.
The boundary typechecks because of (a). Consequences:

- **β for free.** `J_o(C, d, refl)` and `d` both have type `C[a, refl]`
  and agree under `¶_c`, so Eq-Contracted gives `J_o(C, d, refl) ≡ d`.
  The same holds for every loop `p : Id_o(a, a)`.
- **Observations compute.** If `C[b, p]` and `C[a, refl]` share a
  component type, Eq-Contracted again collapses it. For example,
  `fst (J_o(C, d, p)) ≡ fst d : ℕ`.
- **Axioms cost no computation (expected).** `J_o` never inspects `p`,
  so funext, propext and quotient soundness can be `P`-sort axioms
  without breaking canonicity, because conversion erases `J_o` under
  `¶_c`.

  This is not yet proved, but it is the reason to prefer this over
  type-directed cast.

## Enforcing (b) without two levels

Recommended: **degrees on variables, not levels on types.**

Each binder is either *structural* (`str`) or *observational* (`obs`):

- **Structural variables** may be used anywhere. In a binary model
  they are *shared*: related contexts carry the same raw value.
- **Observational variables** may not reach a leak. That is, they may
  not appear in an `Id_s` endpoint or an extension boundary, and they
  may not be passed to a structural binder. They are *doubled* in the
  binary model.
- **J_o's motive** binds `y` and `q` as `obs`.
- **Function types:** `Π_str` has the pointwise PER
  `∀x. V_A(x, x) → V_B(f x, g x)`. `Π_obs` has the logical-relations
  PER `∀x x'. V_A(x, x') → V_B(f x, g x')`. Both satisfy funext for
  their own PER.
- **Today's IGTT is the all-`str` fragment.** If `str` is the default,
  the extension is conservative over the current theory. `obs` degrees
  can be inferred, much as erasure is inferred: a binder is `obs` unless
  the body uses it structurally.

**The quotient reading:**
- A structural function out of `A/R` may inspect representatives.
- An observational one must respect `R`.

Structural observations are confined because they cannot feed `J_o`,
just as ghost data cannot feed relevant positions. This is the
"erasure-like" device for non-respecting functions.

**Simplest model:** observational variables are also shape-irrelevant,
so `Π_obs` needs a codomain whose raw part does not depend on the
argument. The reason:
- A heterogeneous relation between `B(x)` and `B(x')` for
  extensionally equal `x, x'` would need either funext in the target or
  a universe of codes defined by induction-recursion.
- For `ℕ` and other first-order types, `obs` and `str` coincide on
  valid elements, so nothing is lost there.

**Related work:**
- Nuyts and Devriese, *Degrees of relatedness* (LICS 2018), and their
  shape-irrelevance;
- crisp/flat type theory (Shulman), where `Π_str` is roughly
  `Π(x : ♭A)` and `♭`-introduction needs crisp (here, `str`) variables.

Alternatives considered:

- **Fibrancy as an internal proposition.** Define
  `Resp(C) := Π y y'. Id_o(y, y') → Π(c : C y). {C y' | ¶_c ↪ c}`.
  This is a `P`-type, well-typed by (a), and `J_o` becomes
  `out (r a b p d)`. Proving `Resp` compositionally needs
  `ap : Id_o(a, a') → Id_o(f a, f a')` for every function. That fails
  for `λy. ¬Id_s(y, g)`, so function types must split in two anyway.
  This collapses into the degree approach.
- **Ban the leaks globally.** No internal `Id_s` at non-discrete types,
  and no boundaries over non-discrete terms. This loses the extension
  types that are IGTT's point.
- **2LTT.** Deferred, as requested.

## The frontier of ordinary J

Not covered: motives whose *raw structure* depends on a non-discrete
endpoint, for example `F : (ℕ → ℕ) → U` with `F f → F g`.

Recoverable cases:

- **Discrete types:** first-order data (`ℕ`, `Bool`, sums, Σ of
  discrete types). Here `Id_o ⇒ Id_s` is derivable, so we can:
  1. obtain `Id_o(ℕ, f 0, g 0)` with a propositional `J_o`;
  2. reflect it to `Id_s`;
  3. use structural J.

  This handles `Vec (f 0)`.
- **Ghost indices** are shape-irrelevant automatically.

What remains is exactly the territory where Pujet–Tabareau use cast
reducing on types.

## Next steps

1. Write the binary model on paper: `V` becomes a PER, `str` variables
   are shared and `obs` variables doubled. Check every IGTT rule plus
   `Id_o`, funext, `J_o`, `Π_obs` and `Π_str`.
   - Expected work: extension types and `Id_s` need a "no `obs`
     variables" premise.
2. Add quotients `A/R`: raw carrier `A`, PER `R`, with `obs`
   elimination into shape-irrelevant motives and `str` elimination
   anywhere.
3. Mechanise a fragment on top of the existing uniform model.
