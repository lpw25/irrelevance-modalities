# Observational equality in SepTT: what ordinary J can do

Working notes. Status: design exploration, nothing mechanised yet.

**Pointers (later corrections).**
- Model O below is now the setoid model M_set of paper §4.6
  (`shape-transparency.md` §3). Its unlocked judgemental equality is
  structural, not observational: no model of SepTT reads ≡ as the
  semantic equality (`equality-reflection.md`).
- The system here (formerly IGTT♭, then IGTT) is now Separated Type
  Theory, SepTT (`separated-type-theory.md`). Notation in this note is the old one: `¶_c`, `○_c`, `●_c`, `H_c` are now written `¶`, `○`, `●`, `H`; the erased `¶_e`, `○_e`, `●_e`, `H_e` are unchanged.
- Eq-Contracted is no longer a rule: it is split into Eq-Structural and
  Eq-Contracted♯, and is admissible (`flat-sharp.md` §2(f)). Arguments
  below that use it unlocked (e.g. "Lemma: the two functions are
  distinct under ¶_c") still go through via admissibility, but in a
  model whose unlocked equality is observational only the split rules
  are sound.
- The justification of H at ♭-types is now `○_c A ≅ 𝟎 → A` plus funext
  (`flat-sharp.md` §2(d)), not codiscreteness of `○_c`.
- The cohesive model sketched in "Cohesion" is worked out as
  separated objects with equivalence relations in
  `glued-cohesive-model.md`.

## Setup

Two propositional equalities, plus definitional equality:

    a ≡ b   ⇒   Id_s(A, a, b)   ⇒   Id_o(A, a, b)

- `≡` is definitional equality. It is already structural: by
  Eq-Contracted it is decided in the contracted phase `¶_c`, where
  only raw structure exists.
- `Id_s` is structural equality: today's SepTT `Id`.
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

## Modal alternatives to 2LTT

(An earlier draft proposed degrees on variables. It is superseded: a
variable annotation is syntax, and semantically what is needed is a
different arrow.)

### Which modalities can give a structural arrow

**Lex (reflective) modalities cannot.** This covers open, closed and
phase modalities, ♯ and truncations. For a lex modality ○:

    Id_{○A}(η a, η b) ≃ ○ Id_A(a, b)

so ○ can only make equality coarser. Structural equality is *finer*
than observational equality, so it needs a coreflective (comonadic)
modality. SepTT's ○_c is of the coarsening kind: in a PER model, ○_c A
must be observationally trivial, because its elements live under
`¶_c`, where every proposition holds.

**Cohesion supplies the comonad.** Take setoids (here: PERs) with
strict morphisms, over raw types. They carry the cohesive adjunctions

    Q ⊣ Δ ⊣ U ⊣ ∇        Q: quotient,  Δ: discrete,  U: carrier,  ∇: codiscrete

and hence the cohesive modalities `ʃ ⊣ ♭ ⊣ ♯` on setoids:

- **♭A = ΔU A**: the valid elements of A with *structural* equality.
- **♯A = ∇U A**: the same elements, all related. This is ○_c-like.
- **ʃ** would quotient a type by its own equality. It needs quotients
  in the target, which we don't have, and we don't need it.

So the structural arrow is `♭A → B`, and the observational arrow is
`A → B`. ♭ is a right adjoint, so a modal type theory (MTT) presents it
with a lock on contexts. Shulman's spatial type theory presents it with
crisp variables. Semantically, a crisp context is ♭Γ: a context whose
equality is structural.

### What this gives for SepTT

- **Structural equality.** `Id_s(A, a, b)` is formed only for crisp
  `a, b`, i.e. for `a, b : ♭A`. It stays a *relevant* type, interpreted
  by the target's `Id` on the raw layers, with today's J into arbitrary
  motives. Every family over a discrete type respects its equality, so
  this is safe.
  - Correction to an earlier draft: `Id(♭A, a, b)` is only the
    propositional truncation `‖Id_s(a, b)‖`. Full equality is a
    proposition, and the target cannot transport raw data along an
    SProp equality. So the two identity types stay distinct.
  - "Structural implies full" is J_s into `Id(A, ε a, ε b)`, where
    `ε : ♭A → A` is the counit.
- **Every family respects Id.** There is no second class of types. The
  restriction moves from outputs to inputs:
  - `♭`-introduction needs a crisp term;
  - an extension-type boundary must be typed in the locked (♭) context.
- **The no-go above disappears.**
  - The motive `¬Id_s(y, g)` needs `y : ♭A`, so J along `Id(A, f, g)`
    cannot use it.
  - The same goes for `T(h) = {ℙ | ¶_c ↪ h ⋆}`: it needs a crisp `h`.
  - For crisp `f, g`, SepTT's theorem `¬Id(♭(𝟎→ℙ), f, g)` still holds,
    alongside funext for `Id(𝟎→ℙ, f, g)`.
- **Today's SepTT is the crisp fragment.** Make every variable crisp and
  read every `Id` at ♭. The extension is then expected to be
  conservative.
- **Quotients:**
  - `A/R → B` must respect `R`;
  - `♭(A/R) → B` can inspect representatives.

  This is the analogue of the ghost/erasure discipline. Subsets are
  handled by a reflective, phase-based modality (○_c, error points);
  quotients by a coreflective one (♭).
- **Discrete types.** For ℕ and other first-order data, the counit
  `♭ℕ → ℕ` is an equivalence: its inverse is defined by recursion. So
  `Id` on ℕ reflects to `Id_s`.
- **J for Id.** It is now *sound* for every motive. It *computes* by
  identity transport for shape-irrelevant motives, as in the section
  above. For motives whose raw structure varies, the model needs
  coercions defined by induction on universe codes. That is the
  Pujet–Tabareau setting.

### What 2LTT has that ♭ lacks

2LTT allows a structural equality `x =ˢ y` on *arbitrary* inner terms,
including non-crisp ones. The price is that the resulting type is outer
(non-fibrant).

Semantically, a family like `x ↦ Id_s(x, g)` over a non-discrete type
does not respect that type's equality. So any single class of types in
which every family respects equality excludes it. There is a forced
choice:

- **(i) Non-respecting families exist.** Then a second class of types
  is needed, which is 2LTT.
- **(ii) Structural observation requires discrete inputs.** This is ♭.

2LTT restricts outputs: outer types cannot become J motives. ♭
restricts inputs: only crisp terms can be observed structurally, but
their results flow anywhere. 2LTT cannot be recovered modally, since
its inner/outer inclusion has no fibrant replacement in general. In
that sense the prior "there is no modal alternative to 2LTT" is right.
But the problem here only needs (ii).

### Other modalities considered

- **Pfenning–Davies □ (S4)** is the syntactic ancestor of ♭/crisp.
- **Nuyts–Devriese degrees** (pointwise, parametric, irrelevant,
  shape-irrelevant), read as MTT modalities: "pointwise" plays the role
  of ♭. Shape-irrelevance is the condition identity transport needs.
- **Open/closed/phase modalities** are already used for subsets, and
  cannot help, as shown above.

## The coreflective side, and how ♭ meets the existing modalities

### Adjoints of the phase modalities

A phase φ (a subterminal) gives an open/closed pair of subtoposes. Each
embedding carries adjoints, and so the phase has coreflective
modalities as well as reflective ones.

- **Open side: the comonad `φ × −`, left adjoint to `○_φ = φ → −`.**
  In the gluing model, `φ × A` has A's raw part and empty validity: the
  "error part" of A. SepTT cannot express it, because the phase is a
  judgement, not a type.
- **Closed side: extension types.** For a topos, `i_*` does not
  preserve the initial object, so the closed embedding has no global
  right adjoint `i^!`. Internally there is one *relative to a boundary*:

      (●_c X → A)  ≃  Σ(a : ○_c A). (X → {A | ¶_c ↪ unbox a})

  Here is why. A map out of `●_c X` has raw part constant at one raw
  point of A, since `●_c X` has unit raw part, and it sends validity to
  validity. That is the same data as on the right.

  This is why Ext-Form lands in the same sort as the closed modality
  (`predkind`).

So SepTT already has a coreflective modality: extension types, the
parametrised right adjoint of the closed modality. They are exactly
where structural equality leaks out of the phase. ♭ is what tames them:
in the PER model the Σ above only makes sense over crisp boundaries.

### Cohesion

♭ does not come from a subterminal. It comes from the string
`Q ⊣ Δ ⊣ U ⊣ ∇` between setoids and raw types, giving the modalities
`ʃ ⊣ ♭ ⊣ ♯`:

- Discrete types are both reflective (via ʃ) and coreflective (via ♭).
- Codiscrete types are reflective (via ♯).

So the cohesive counterpart of the open/closed pair is the *adjoint*
pair `♭ ⊣ ♯`, not a complementary pair. It also gives the two
presentations of a structural arrow:

    (♭A → B) ≃ (A → ♯B)

taken externally, or under ♭ internally.

### Two orthogonal axes

The two kinds of modality act along different axes:

- **Phases choose a layer:** raw data versus validity.
- **♭ and ♯ act inside the validity layer:** they replace the PER by
  its diagonal (structural, ♭) or by the total relation (♯).

Consequences:

- **Under a phase there is no validity layer, so ♭ and ♯ are
  invisible.**
  - `○_c ♭A ≃ ○_c A ≃ ○_c ♯A`, and the same for `○_e`.
  - `Γ|¶_c ⊢ a : A` implies `Γ|¶_c ⊢ ♭a : ♭A`: every term is crisp
    under the phase.
  - But `♭ ○_c A` (raw data, *including error points*, with structural
    equality) differs from `○_c A` (raw data, all related). ○_c-modal
    types are codiscrete.
- **The order of lock and phase matters.** `(Γ|¶_c)^♭ = Γ|¶_c`,
  whereas `Γ^♭|¶_c` still lacks the non-crisp variables. Extension
  boundaries must be typed in `Γ^♭|¶_c`: lock first, then phase.
  Otherwise `T(h)` comes back.
- **Propositions are discrete.** Their raw part is unit, so
  `♭P ≃ P ≃ ♯P` for every P-sort type, including `●_c A`, extension
  types and `Id`. Moreover `●_c ♭A ≃ ●_c A ≃ ●_c ♯A`.
- **Ghosts.** For a ghost type, ♭ means structural equality of the
  contracted layer. `●_e ♭A ≃ ♭ ●_e A`, since structural equality of
  whole raw values projects to structural equality of their contracted
  parts.
- **Sorts.** ♭ and ♯ preserve the sort, since they leave the raw part
  unchanged.
- **Faithfulness.** `H_c` becomes "η : A → ○_c A is mono on crisp
  elements": `Id_s(○_c A, η a, η b) → Id_s(A, a, b)` for `a, b : ♭A`.
  Eq-Contracted and the ∀-Intro premise are judgemental and are
  unaffected.
- **♯ is new.** `♯A` is the valid elements of A with the total relation,
  and it embeds in `○_c A` as the valid raw points.
  `Σ(r : ○_c A). {A | ¶_c ↪ unbox r}` would define it, but needs an
  extension type over a non-crisp boundary, so it is not derivable.
  ♯ gives the other presentation of non-respecting functions:
  `A → ♯B`.

## Relation to OTT, ♯-boundaries, and ∀

### The two equalities are OTT's, with ♭

- **Full equality is OTT's `Eq`:** a proposition that is observational
  and has funext.
- **Structural equality is OTT's inductive `Id`, taken at `♭A`.**

In an observational theory, inductive `Id_A` is logically equivalent
to `Eq_A` at every type:
- `Eq → Id`: transport `refl` in the family `Id(a, −)`, which respects
  `Eq` because every family does;
- `Id → Eq`: by J.

So OTT on its own cannot have an intensional equality. ♭ is what makes
`Id` at `♭A` intensional: families over `♭A` only need to respect
structural equality, and `¬Id(♭(𝟎→ℙ), f, g)` stays provable.
- J at `♭A` is interpreted by the target's J, so it computes.
- `Id` at a non-discrete type would need OTT/Pujet cast for motives
  whose raw part varies, so we only form `Id` at `♭A` and at discrete
  types.

The system is roughly OTT (without cast), plus ♭, plus SepTT's phases.

### No useful extension-like form of ♯

An extension type is a fibre of the unit `A → ○_c A`. Those fibres are
interesting because ○_c loses validity: a raw point can be invalid, so
a fibre can be empty. ♯ loses only the relation. So the fibres of
`A → ♯A` are always singletons, and the propositional version
`Σ(x : A). Eq(♯A, η x, a)` is just A.

The definitional version `{A | ♯ ↪ a} := {x : A | η x ≡ a}` is a
definitional singleton, because judgemental equality is structural.
That would give `♯A → A`, which collapses A's equality. It is sound
only over crisp `a`, and there it is trivial, since `♭♯ = ♭`.

Extension types belong to the subset (error-point) side. ♯ has no
error points.

### ∀ does not mention the new modalities

The rules of ∀ are unchanged, and in the PER model its bound variable
can even be used crisply in the body.

1. **∀-functions have a constant raw part,** by the ¶_c premise. Its
   codomain is automatically shape-irrelevant, since the domain is
   ghost: this is the existing argument through Decode-Eq-Erased.
2. **Respecting equality comes for free.** Every family respects full
   equality, and transport along it is the identity on raw data for
   shape-irrelevant families. So for `x ~ x'`, the results `f x` and
   `f x'` are the same raw point, valid in related types. Hence the
   pointwise relation `∀x. f x ~ g x` and the respecting relation
   `∀x x'. x ~ x' → f x ~ g x'` coincide on ∀.
3. **Crispness of the bound variable does not matter.** Quantifying
   over valid points is the same whether or not the variable is crisp.
   So ∀-Intro can bind `x` crisply in the body: the body may reason
   structurally about `x` (for example, use `Id(♭A, x, …)`) as long as
   `B` itself is formed over a non-crisp `x`.

In MTT terms, irrelevance absorbs ♭ (`irr ∘ ♭ = irr`). A function that
cannot observe its argument at all cannot observe it structurally, so
for ∀ the structural/observational distinction disappears. This is the
paper's "Problems" note's guess, "irrelevant functions … seem like they should still
work", made precise.

**Corollary: transport along a ghost equality is free.** If the
endpoint type is ghost, every motive is shape-irrelevant (same
argument as point 1). So J along full equality of ghost data always
computes by the identity: `J(C, d, p) : {C[b] | ¶_c ↪ d}`.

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

## Step 1: SepTT over MLTT with SProp (no Eq, no cast)

### The theory

Start from SepTT and change only the following.

- **Add ♭**, presented with a lock (MTT style). ♭-introduction needs a
  term in the locked context Γ^♭; elimination is by let.
- **Id is MLTT's Id,** at every type, with J into every motive.
  Structural equality is `Id` at `♭A`; no second former is needed.
- **Extension types:** the boundary is typed in `Γ^♭|¶_c`, i.e. lock
  first, then phase.
- **H_c and H_e** are stated at ♭ types only.
- **Everything else is unchanged:** ∀, phases, sorts, Eq-Contracted,
  Prop-Irr, Ghost-Irr and Decode-Erased.

The aim: an extension of MLTT+SProp that is consistent with funext
(and with quotients) without proving them.

### Lemma: the two functions are distinct under ¶_c in every model

In every consistent model, `f := λx:𝟎. 𝟏` and `g := λx:𝟎. 𝟎` are not
equal under ¶_c.

Suppose `¶_c ⊢ f ≡ g`. Then:
1. `¶_c ⊢ 𝟏 ≡ 𝟎 : ℙ`, by applying both sides to `⋆` and using β.
2. `𝟏 ≡ 𝟎 : ℙ` globally, by Eq-Contracted.
3. `𝟏 ≡ 𝟎` as types, by decoding.
4. `⋆ : 𝟏` then inhabits `𝟎`, so the model is inconsistent.

This uses only rules that are core to SepTT:
- `⋆ : 𝟎` under ¶_c, which follows from Prop-Irr;
- β;
- Eq-Contracted;
- Decode.

### Consequence (superseded): consistency needs coercion in a *computing* model

**Correction.** The argument below assumes J must compute in the model.
In a model built from the syntax of MLTT, J along an axiom (or a
variable) can stay a neutral term, so no coercion is needed. See
"A conservative model: gluing over the syntax of MLTT+SProp".

The lemma applies both to consistency with funext and to
conservativity. Conservativity needs `SepTT ⊬ ¬Id(f, g)`, because MLTT
does not refute `Id(f, g)`; a semantic proof of that also needs a model
inhabiting `Id(f, g)`.

So any model inhabiting `Id(f, g)` must interpret J along a path
between elements with different raw data. For a motive like `El(F h)`,
with `F : (𝟎→ℙ) → U` a variable, that needs:

- coercion defined by induction on types;
- universe codes that carry a coercion, which means an inductive
  universe of codes in the target.

This is the core of the setoid/OTT model. Step 1 avoids Eq and cast in
the *syntax*, but not in the *model*.

A proposed model design that keeps J's β definitional:
- the raw part of `Id(a, b)` is "a raw path, or an error token";
- J on a raw path is the target's J, so β holds definitionally;
- J on the error token uses type-directed coercion. Its validity
  requires the error-blind relation (agreement on valid inputs).

### Plan and metatheorems

- **Model S (structural).** The existing model, with ♭ interpreted as
  the identity. The new rules only restrict old ones, so it stays sound.
  It refutes funext, so SepTT + ¬funext is consistent. This should be
  cheap in Coq.
- **Model O (observational).**
  - Validity is a PER, with coercion along it.
  - ♭ is the diagonal of the PER.
  - Codes form an inductive universe.
  - It validates funext and quotients, so SepTT + funext is consistent.
- **Corollary of S and O:** SepTT decides neither funext nor ¬funext.
- **Full conservativity over MLTT+SProp** would need an SepTT model
  over an *arbitrary* MLTT model N whose MLTT part is N itself.
  - The obvious candidate glues a meaning layer (N) to the raw layer.
  - That breaks Eq-Contracted and ∀-Irr outside the phase: raw
    equality no longer determines meaning, and the meaning of a
    ∀-function need not be constant.
  - So full conservativity is open; a syntactic proof (normalisation)
    may be the realistic route.
- **Model O is also the model for the OTT version (step 2).**

## A conservative model: gluing over the syntax of MLTT+SProp

Let N be MLTT+SProp, or any extension of it. Work in presheaves over
N's category of contexts. This metatheory is extensional: it has
quotients, funext and unique choice. N's own `Id` cannot see any of
that.

### The layers

- **Full layer.** For an MLTT type T, this is the representable
  presheaf of N-terms of T. N's Π, Σ and Id types are the internal ones
  on representables, because terms are locally representable. So:
  - **Conservativity** follows from Yoneda: a closed SepTT term of type
    T is a closed N-term of type T.
  - **Id is N's Id.** The model therefore takes whatever stance N takes
    on funext and quotients. Building it over N+funext gives a model of
    SepTT+funext, with J along the funext axiom left neutral.
- **Raw layers** (contracted, erased). These are the contraction and
  erasure translations of N-syntax, viewed as presheaves.
  - The restriction map from full to raw is *the translation itself*: a
    natural map on syntax, not an internal N-function.
  - This removes the old encode/decode obstruction. No N-function can
    evaluate `ψ : ¬X → ℕ` at a generic proof, but the translation can,
    because it acts on syntax, variables included.
- **Validity:** being the contraction of a full element. Error points
  exist only in the raw layers.

### What the SepTT rules require

- **Eq-Contracted** says every restriction map is mono. For MLTT types,
  that is the lemma: *contraction is injective on N-terms up to
  conversion.*
  - Error points must be opaque constants. If `err_{A→B} = λ_. err_B`,
    then `absurd_{ℕ→ℕ}(h) 5` and `absurd_ℕ(h)` contract to the same raw
    term but are not convertible in N, and injectivity fails.
  - With opaque errors the lemma is plausible from normal forms: proofs
    are irrelevant in N already, and errors are fresh.
- **Extension types** are subterminal presheaves: "some full element
  contracts to the boundary". `out` comes from unique choice, using
  mono.
- **∀-types** are raw values that are valid at every instance.
  Application comes from unique choice. ∀-Irr outside the phase follows
  from uniqueness.
- **○_c A** has the raw layer as its full part.
- **♭A** is A with structural `Id` interpreted as equality in the
  topos. Structural J is then trivial transport, and
  `¬Id(♭(𝟎→ℙ), f, g)` holds.
- **J along N-paths for families that are not MLTT types** is defined
  compositionally:
  - ∀ works because raw parts never depend on ghost arguments
    (Decode-Eq-Erased).
  - Extension types and ♭-types are constant in non-crisp variables.
    This is exactly where the ♭ discipline is used.

### Why not a term-building model (corrected)

The current model *is* a translation into MLTT: each SepTT type becomes
an MLTT type (the layers), and each term an MLTT term of it. ∀ is not
the problem; any issue there comes from Eq-Contracted. The real
obstruction is the following.

**Conservativity from a translation.** It needs, for every MLTT type T,
a map `⟦T⟧ → T` in MLTT: decoding valid layered data back to T. Id needs
the same decoding, since full `Id` must compare decoded meanings rather
than raw data.

**Decoding needs encoding at domains.**
- `dec_{A→B}` needs `enc_A` and `dec_B`.
- `enc_{A→B}` needs `dec_A` and `enc_B`.
- `dec_{P→B}(r) := λh. dec_B(r tt)` is fine for a proposition `P`.
- `enc_{P→B}` is impossible.

**Why `enc_{P→B}` is impossible.** The raw layer must collapse every
proposition to unit, since `¶_c ⊢ 𝟏 ≡ 𝟎` as types is what gives
`⋆ : 𝟎`. So the raw part of `¬X → ℕ` is `unit → ℕ_raw`. It stores "the
value at the generic proof", which an MLTT function `ψ : ¬X → ℕ`
cannot supply without a proof of `¬X`.

So decoding fails exactly at types with a function out of a
proposition in a *negative* position, e.g. `(¬X → ℕ) → ℕ`. Elsewhere,
both decoding and the decoded Id exist.

**Adding T itself as a meaning layer** does not escape this.
Eq-Contracted then requires the meaning to be definitionally determined
by the raw layer, which needs the same decoding or a syntactic
injectivity lemma.

**The options:**
- **(a)** A meaning layer plus a syntactic injectivity lemma. This keeps
  the translation style; the lemma is an admissible fact about MLTT, not
  an internal function.
- **(b)** The presheaf (or logical-relation) packaging of the same.
- **(c)** Conservativity only for the fragment with no proposition-domain
  functions in negative positions. Id at the remaining types still needs
  thought.

I see no actual non-conservativity at `(¬X → ℕ) → ℕ`: SepTT cannot
extract the generic value from a non-crisp `ψ`. But that is unproved.

### Open

1. **The injectivity lemma.** It needs normalisation-style metatheory
   for N. Our deep target embedding is the natural place to prove it.
2. **Universes.** SepTT's `Type_i` contains ∀-, ○- and ♭-types, so it
   cannot be N's `U_i`.
   - The model needs a universe of glued types that carry transport
     along N-paths.
   - Conservativity for statements that quantify over U is unclear:
     U-elements map to N-codes by forgetting structure, but a statement
     about an SepTT code `X` is evaluated on a subset of the elements of
     its meaning.
3. **Mechanisation.** This is a Kripke-style logical relation over the
   target syntax, plus the injectivity lemma. It is heavier than the
   current translation, but it reuses the deep target.

## Next steps

1. Write the PER model with ♭ on paper. Check every SepTT rule, then
   `Id`, funext, ♭ and J.
   - Expected new premises:
     - ♭-introduction needs a crisp term;
     - extension boundaries are typed in the ♭-locked context;
     - H_c is stated at ♭.
   - Expected open problem: the universe's equality. Raw-varying
     families need codes defined inductively in the target.
2. Add quotients `A/R`: raw carrier `A`, PER `R`. Functions `A/R → B`
   respect `R`; functions `♭(A/R) → B` see representatives.
3. Mechanise a fragment on top of the existing uniform model.

## Funext and quotients from the PER model, without cast

The PER model (validity is a PER, ♭ is its diagonal) gives funext and
quotients directly, *if J along Id is restricted to shape-irrelevant
motives*.

### What the model gives

- **Id is the PER:** `Id(A,a,b) := V_A(a,b) : P`.
  - Funext holds outright: `V_Π` is the logical relation.
  - Quotients `A/R` have raw carrier A, and their PER is generated by R.
- **J for shape-irrelevant motives:** `J(C,d,p) : {C[b] | ¶_c ↪ d}`.
  - "Shape-irrelevant" is checked judgementally under ¶_c, like
    ∀-Intro's premise.
  - Transport is the identity on raw data. β and computation come from
    Eq-Contracted.
  - Every motive over a ghost endpoint qualifies.
- **Structural J at ♭A** (crisp), with any motive: target J on raw
  paths.
- **Discrete types:** Id reflects to Id at ♭ (the PER there is
  equality), so raw-varying motives over ℕ, sums and so on go through
  structural J.
- **Universes:**
  - `V_U` is squashed raw-type equality plus equivalence of validity.
  - The heterogeneous El relation is
    `‖Σ(e : rawX = rawY). transport e x = y‖`, an SProp.
  - No transport along `V_U` is ever needed, so no inductive universe of
    codes.
- **Quotient elimination:**
  - `lift f resp [a] ≡ f a`;
  - dependent elimination into shape-irrelevant motives is free;
  - `♭(A/R) → B` sees representatives.

### What it costs

There is no transport along Id in families whose raw structure depends
on a non-discrete endpoint (`El(F f) → El(F g)`, dependent quotient
elimination into raw-varying families). Only that would need coercion
by induction on codes, i.e. cast. The restriction itself needs no new
modality.

### Three theories

| Theory | MLTT's Id | Funext / quotients | Model |
|---|---|---|---|
| Conservative SepTT | full J | neither | Kripke model over MLTT syntax |
| PER SepTT | restricted J; full J only at ♭ (crisp) | yes, cheaply | PER model, no cast |
| OTT version | full J | yes | PER model + cast on codes |

MLTT embeds in PER SepTT only via the crisp reading (Id ↦ Id at ♭).

## Basing the design on ♯ instead of ♭

In the setoid/PER model, `♯A` is A's valid elements with the total
relation. Structural arrows can be written as `♭A → B` or `A → ♯B`
(♭ ⊣ ♯; internally only under ♭).

### What ♯ handles: structural *observation of anything*, with quarantined results

- `rep : A/R → ♯A` picks a representative of a *non-crisp* element.
  Similarly `hash : A/R → ♯ℕ`.
- Any function into ♯B respects equality, so these are safe.
- The results are codiscrete: observationally indistinguishable. They
  can feed only other ♯-modal (codiscrete) types, unless one is in a
  crisp context.
- SepTT's ○_c is already codiscrete: "♯ plus error points".

### What ♯ cannot handle: types that depend on structure

- **Structural equality `Id_s(x, g)`** must not be a family over a
  non-discrete x. Its *inhabitation* varies within an observational
  class. Over ♯A that is still a family over a type whose elements are
  all equal, so it is still non-respecting.
- **Extension types are families over ○_c A.** That base is
  codiscrete, so the same problem arises.
- Also, ♯ is reflective and lex, so it can only coarsen equality. A
  structural equality *type* cannot come from it.

The leak in the funext refutation is through inhabitation of families,
and only a discrete (♭) index controls that.

### Conclusion

Keep both, as the adjoint pair.
- **♭** (crisp data, unrestricted results) is needed for `Id_s`,
  extension boundaries, and dependent use of representatives.
- **♯** (any data, quarantined results) adds non-crisp structural
  observations, such as a representative or hash of a quotient element.

Dropping ♭ would need some other way to say which variables a boundary
may mention, which brings crispness back.

## Variant: types depend on values only through ghosts

**Restriction.** A type may depend on relevant, non-universe data only
in its validity layer, never in its raw shape. So there is no large
elimination from relevant data into `T_i`. Relevant variables may
appear in propositions and refinements, and ghost variables anywhere.

**Consequence.** Every J motive over a relevant (non-universe) endpoint
is shape-irrelevant. So in the PER model:
- J is the identity on raw data for *every* motive;
- β and computation come from Eq-Contracted;
- canonicity holds;
- there is no cast.

This gives full funext, and quotients with dependent elimination into
every motive the restriction allows.

**Universes.** Polymorphism means types depend on *type* variables in
their raw shape (`El X`). Two options:

- **(a) Structural Id on `T_i`** (Id at ♭U: raw paths, target J). Types
  then vary in raw shape only with type codes, and transport along type
  equalities uses ordinary J. There is no univalence or propext for
  `T_i`.
- **(b) Codes are ghost.** Then all types share one raw representation
  (a universal untyped domain). This is Nuprl/CTT: PERs over untyped
  computation, with intersection = ∀, quotient and set types, and
  extensional equality. It needs a target with a reflexive domain.

**♭ and ♯ are still needed.** Shape-irrelevance is not respect of
validity: the extension family `T(h)` is shape-irrelevant but
non-respecting. So extension boundaries and Id_s still need crisp
inputs.

**What is lost:**
- large elimination from runtime data (`if b then ℕ else Bool`);
- relevantly indexed families. Use ghost indices instead (`Vec A n`
  with n ghost).

**Conservativity over MLTT is lost by design.** MLTT embeds through the
crisp/structural reading.

## OTT-style cast on top of the PER model

**Where OTT's model gets complicated.** Cast reduces on type formers,
e.g.

    cast(Π A B, Π A' B', e, f) ↦ λx. cast(B[..], B'[x], .., f (cast(A', A, .., x)))

so cast needs equality of types to be *structural on codes*:
`Π A B ~ Π A' B'` iff `A ~ A'` and `B ~ B'` over related arguments. A
mere "raw types equal" relation would not do: `λh. Π n. Fin(h n)` must
respect funext, but `Π n. Fin(n+0)` and `Π n. Fin n` are not raw-equal
without funext in the target. With value-dependent shapes, the
recursion on codes is inductive–recursive (B depends on x). That, and
the reducibility relation, is what makes the model heavy.

**General SepTT on the PER model:** same problem. Raw shapes can
depend on values, so cast's raw part must recurse over dependent codes:
an IR universe in the target, as in OTT.

**Ghost-only variant on the PER model:** much simpler.
- Raw shapes never depend on values; validity carries the dependency.
  So raw shapes are *simply typed*:
  `τ ::= base | 1 | τ×τ | τ+τ | τ→τ | type variables`.
- Codes are a *plain inductive type* in the target. El and raw cast are
  defined by structural recursion on pairs of codes:
  - `rawcast(pi a b, pi a' b', f) := λx. rawcast(b, b', f (rawcast(a', a, x)))`;
  - mismatched heads are absurd from the SProp proof;
  - variable codes stay stuck, as neutral types do in OTT.
- The validity side (PERs, SProp) needs no computation.
- The universe relation is "related codes" (structural) plus equivalence
  of validity. This gives propext-like equalities for refinement types
  and for quotients with equivalent relations. It gives no univalence:
  different raw shapes are never equal.
- J over values remains identity transport, so cast is needed only
  along equalities of *types*.

Needed target extension: a plain inductive type of simple codes, with
large elimination. No induction-recursion, and no reducibility relation
for the model itself. Normalisation would still need its own argument.

## Restricted J versus ghost-only: restricted J dominates

The restricted-J theory is the ghost-only restriction, applied only at
J.

- **Ghost-only restricts which types exist.** No raw shape depends on a
  relevant value. So every motive is shape-irrelevant, and J has no
  premise.
- **Restricted J allows any types.** It asks for shape-irrelevance only
  of the motive of each J along an observational path. That premise is
  judgemental, checked under ¶_c like ∀-Intro's, and stable under
  substitution.
- **Ghost-only is a fragment of it.** Every ghost-only derivation is a
  restricted-J derivation, because its motives meet the premise. On
  ghost endpoints the premise holds automatically.
- **It is more expressive at no extra cost.** It keeps large
  elimination from data and relevantly indexed families. They just
  cannot be transported along observational equality: use structural J
  at ♭, or reflection on discrete types. The PER model is the same.

**Cast localises the same way.** Its raw part recurses on raw codes.
When raw shapes depend on values (`pi a (b : El a → Code)`), the codes
are inductive–recursive. So allow cast between types whose raw shapes
are value-independent: plain inductive codes suffice, as in the
ghost-only variant. Cast between value-dependent shapes is what needs
OTT's machinery.

So the design is **restricted J (and restricted cast) over the PER
model**. Ghost-only is just the fragment where the restrictions are
invisible.
