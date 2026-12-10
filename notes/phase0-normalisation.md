# Phase-0 normal forms for the readback (WP3, paper first; 10 Dec 2026)

The conservativity readback (`conservativity-plan.md`) reads phase-0
normal forms. The mechanised normaliser cannot supply them:
- it works at `¶`-worlds (layers S and C), and its `nfC` strips the
  introductions and eliminations of `♭`, `♯`, `○`, `∀` and `∃` (shape
  transparency);
- it erases proofs;
- phase-0 equality is decided *through* `¶` (`Decide.v`).

This note sets the target and a proof plan. The decision (user, 10 Dec)
is to do it on paper first.

## 1. What the readback needs: existence only

**Theorem (phase-0 normal forms).** If `Γ ⊢ t : A` and `Γ` does not
prove `¶`, then there is a normal form `v ∈ Nf₀` with `Γ ⊢ v : A` and
`Γ ⊢ t ≡ v : A`. A deterministic normaliser picks one, `nf₀(t)`.

Uniqueness is *not* part of WP3:
- Phase-0 equality is `¶`-equality on well-typed terms
  (Eq-Contracted). Two normal forms of `t` therefore have the same
  `nfC`, by the mechanised `complete_c`.
- Let `ε` be the erasure that `nfC` performs: strip the validity-only
  introductions and eliminations, erase proofs to `⋆`, and normalise
  types to shapes. If `nfC(t) = ε(nf₀(t))` (Lemma E below), then normal
  forms are unique modulo `ε`.
- What the readback needs about *different* normal forms with equal
  `ε` is that their readbacks are path-equal. That is a statement about
  the readback, so it belongs to WP2 (uniformity, `uniformity.md`),
  which already handles annotation variants. WP2 must be stated for
  `ε`-equal phase-0 normal forms, not only for MLTT terms.
- **Lemma E.** `ε(nf₀ t)` is a `¶`-normal form of `t`.
  - Its `¶`-reductions are exactly the ST erasures and proof erasure,
    and both commute with substitution.
  - `nfC` is deterministic (`CNfDet.v`) and complete (`complete_c`).
    So `ε(nf₀ t)` and `nfC(t)` agree once `ε(v)` is shown to be in
    `nfC`'s image.
  - That last step is an induction on `v`.

## 2. The normal forms `Nf₀`

Phase-0 normal forms are β-normal and η-long at Π, Σ and the unit.
- **`♭A`.** A neutral of type `♭A` is η-expanded as
  `flet u = n in (η u)♭`. Commuting conversions float `flet` to its use
  site; the floating only has to be deterministic, since `ε` and WP2
  absorb the differences.
- **`○A`.** Elements are `box M` with `M` an `nfC` normal form at
  `Γ, ¶`. The box body is exactly what the readback reads through
  `¶nf` (`shadow-world.md` §2).
- **`♯A`.** Elements are `♯`-introductions of phase-0 normal forms in
  the locked context.
- **`∀` / `∃` / `coe`.** `Λ`, `pack` and `coe` on normal forms. `∃`
  and `●` eliminations are neutral.
- **Proofs.** In positions of proposition type, *any* well-typed term
  is allowed, with no normalisation. Their readback lands in SProp,
  where every coherence is free.
- **Neutrals.** A variable followed by eliminations: application,
  projections, `case`, `J`, H, `flet`, `sel` (on a crisp neutral),
  `inst`, the elimination of `∃`, and `F·a` (application of a `Param`
  family).
- **Codes.** Normalised structurally, like `nfcC`, but at phase 0 and
  keeping the modal code formers.

## 3. Proof plan: a reducibility relation whose equality half is declarative

The relation is Kripke over renamings, on phase-0 worlds. It follows
the layer-C design (`CLR.v`), with two changes:
- **Types** are analysed by phase-0 weak-head reduction (`ph0`), not by
  shape reduction. So `♭`, `♯`, `○`, `∀`, `∃` are type formers with
  their own reducibility clauses.
- **Equality half: declarative.** Two reducible terms are related when
  `Γ ⊢ a ≡ b : A`. No normal-form comparison is needed for existence.
  This follows the approach of Abel, Öhman and Vezzosi, where the
  relation carries judgemental equality.

**Where `¶`-world facts enter.**
- **Injectivity and no-confusion of type formers at phase 0.** Needed
  for the conversion rule. Phase-0 type equality is the decoding of
  code equality (Section 4.8 of the paper; `tyeq_code_nopc`). Code
  normal forms (`nfcC`) keep `♭`, `♯` and `○`, so code-level
  injectivity transfers. At `○` it is up to `¶`-type equality of the
  body (`cong_open`), which suffices because `○A`'s elements are read
  through `nfC`.
- **Box bodies.** These are normalised by layer C (`fundamentalC`) in
  the world `Γ, ¶`.
- **Eq-Structural and Eq-Contracted♯.** These are equality rules, and
  the equality half is declarative, so they need no work beyond
  closure of reducibility under declarative equality. That closure is
  the usual lemma, proved by the conversion rule and reduction
  invariance.

**Fundamental lemma.** By induction on typing derivations, with the
usual cases. The modal cases use reducibility of the components in the
locked or restricted worlds:
- `♭`-elimination over a reducible `♭`-term: if the term reduces to
  `a♭`, β; otherwise neutral.
- `sel`: crisp, under the `♯`-lock.
- `box`: layer C.
- H: like `J`, with the motive over a crisp variable.

**Readback of normal forms.** Reducible terms have normal forms, by
the reify/reflect pair as in layer C.

## 4. Consequences for the plan

- WP3 reduces to the existence theorem of §1. Lemma E connects it to
  the mechanised layer C.
- WP2 gains one obligation. Readbacks of `ε`-equal phase-0 normal
  forms must be path-equal. These are terms that are equal at phase 0
  but differ in annotations, proofs, or modal bookkeeping.
- For MLTT terms this is the existing CONV statement. The modal
  bookkeeping, i.e. `flet` placement and `η`-expansion at `♭`, is new.
  Its readback differences are ♭-β/η and commuting conversions, which
  hold up to paths in `Σ`-types of packs.
