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

  **Proof of Lemma E, in more detail.** Let `v₀ := nf₀ t`. Then
  `Γ ⊢ t ≡ v₀` at phase 0, hence at `Γ, ¶`, so `nfC(t) = nfC(v₀)` by
  `complete_c`. It remains to show `nfC Γ v₀ A k (ε v₀)` for
  `v₀ ∈ Nf₀`, by induction on `v₀`. `ε` is defined to follow `nfC`'s
  clauses:

  | `v₀` | `ε(v₀)` | the `nfC` clause that matches |
  |---|---|---|
  | `λx. b`, pairs, `⋆` | the same former on `ε` of the parts | `nfC_pi`/`nfC_sig`/`nfC_unit`, after the phase-c β-step |
  | `a♭` | `ε(a)` | phase-c reduction computes the introduction away; `redTy` strips `♭` from the type |
  | `flet u = n in M`, `n` neutral | `ε(M)[ε(n)/u]` | `letbox_st`. `n` is neutral and `M` is η-long, so the substitution creates no redex |
  | `box M` | `M` | `M` is already an `nfC` at `Γ, ¶`; under `¶`, box and unbox compute away |
  | `♯`-introduction, `Λ`, `pack` | `ε` of the body | the validity-only formers compute away |
  | a proof `p` | `⋆` | `nfC_irr` |
  | a neutral spine | `ε` of the head and arguments; `sel M ↦ M`, `inst g a ↦ g`; motives by `nfT` | `nfneC` |
  | codes | `ε` of the components; the modal code formers kept; `○`-bodies by `nfT` | `nfcC` (`nfcC_flat`, `nfcC_sharp`, `nfcC_open`) |

  **η-expansion agrees.** At `♭(Π…)`, the `Nf₀` expansion
  `flet u = n in (λx. u x)♭` erases to `λx. n x`, which is `nfC`'s
  η-expansion at the shape `Π`. The same holds at the other modal
  formers.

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

## 4. The relation in more detail

**Worlds.** Contexts that do not prove `¶`, possibly with `♭`-locks
(`lockf Γ`, the crisp part) and `♯`-locks.
- Renamings must preserve locks, as `wren` does in layers S and C.
- A restriction `¶` leaves phase 0. Such a world is handled by layer C,
  with packs taken from layer S.

**Packs.** As in `CLR.v`: `pEq` (type equality), `pTm`
(reducibility), `pTmEq` (reducible equality), at every weakening.
- **Change: `pTmEq` is declarative.** It is `pTm a ∧ pTm b ∧ Γ ⊢ a ≡ b
  : A`.
- **Normal-form data.** `pTm` carries an `Nf₀` normal form at every
  weakening (the analogue of `nfK`). No common normal form is required
  of equal terms.

**Type clauses.** The type is weak-head normalised by `ph0` reduction,
and dispatched on its head.

| head | `pTm t` |
|---|---|
| `Π`, `Σ`, `𝟏` | as in layer C: hereditary, η-long |
| sums, `Id`, `Param(I)`, neutral types | `t ⇒* whnf`: a constructor with reducible arguments, or a neutral with an `Nf₀` |
| `U_i` | codes with an `Nf₀` *as codes*, keeping the modal code formers. Their decoding is a reducible type by packability, as in layer C |
| propositions | `Γ ⊢ t : P`. Any proof; the normal form is `t` itself |
| `♭A` | `t ⇒* a♭` with `a` reducible at `A` in `lockf Γ`, or neutral |
| `○A` | `t ⇒* box M` with `M` layer-C reducible at `Γ, ¶`, or neutral |
| `♯A` | `t ⇒*` a `♯`-introduction with reducible body in the `♯`-locked world, or neutral |
| `∀(i:I).T` | `Λ`, with a reducible body at every reducible `i`, or neutral |
| `∃(i:I).T` | `pack`, with reducible components, or neutral |

The `Nf₀` normal form of a neutral of type `♭A` is its `flet`-η
expansion.

**Injectivity and no-confusion at phase 0.** These are needed for the
conversion rule and for building packs. Phase-0 type equality is code
equality: `tyeq_code_nopc` decides it by comparing codes as terms at
`Γ, ¶`. So:
- `♭A ≡ ♭B` gives `⌜♭A⌝ ≡ ⌜♭B⌝` as terms;
- that gives common `nfcC` normal forms. `nfcC_flat` keeps `♭`, so it
  gives `⌜A⌝ ≡ ⌜B⌝` at `lockf Γ, ¶`;
- Eq-Contracted then gives `A ≡ B` at `lockf Γ`.

The same holds for `♯`, `Π`, `Σ`, `Id`, `Param`, `∀` and `∃`. At `○` the
conclusion is `A ≡ B` as types at `Γ, ¶` (`cong_open`), which is all
the `○`-clause uses. No-confusion follows from distinct `nfcC` heads.

**Fundamental lemma.** For each rule, validity under reducible
substitutions. The new cases:
- **`♭`-elimination** on a reducible `♭`-term: by `ph0` reduction to
  `a♭`, then β; otherwise neutral, η-expanded.
- **`sel`**: its argument is crisp, so it is reducible in the
  `♭`-locked world, and the `♯`-clause applies.
- **`box`**: `fundamentalC` at `Γ, ¶`.
- **H**: like `J`, by `ph0` reduction of the path to `refl` (H-β) or
  neutral.
- **Equality rules**, including Eq-Structural, Eq-Contracted♯, ST,
  Prop-Irr and Prop-Collapse: `pTmEq` is declarative, so each case only
  asks for reducibility of both sides, which the induction hypothesis
  supplies. The one lemma used is closure of `pTm` under declarative
  equality of *types*. That follows from injectivity and no-confusion.

**Reify and reflect.** As in layer C (`CLRReflect.v`): neutrals with
normal forms are reducible, and reducible terms have `Nf₀` normal forms
at every weakening.

**Size estimate for a later mechanisation.** The layer-C files
(`CLR*.v`, `CFund*.v`, about 11k lines) are the template. The
declarative equality half removes most of `CLRConv.v`/`CLRAnti.v`'s
work on common normal forms.

## 5. Consequences for the plan

- WP3 reduces to the existence theorem of §1. Lemma E connects it to
  the mechanised layer C.
- WP2 gains one obligation. Readbacks of `ε`-equal phase-0 normal
  forms must be path-equal. These are terms that are equal at phase 0
  but differ in annotations, proofs, or modal bookkeeping.
- For MLTT terms this is the existing CONV statement. The modal
  bookkeeping, i.e. `flet` placement and `η`-expansion at `♭`, is new.
  Its readback differences are ♭-β/η and commuting conversions, which
  hold up to paths in `Σ`-types of packs.

## 6. The reducibility proof, lemma by lemma (11 Dec 2026)

**Reduction.** Phase-0 weak-head reduction is `red ph0` of `NRed.v`.
At `ph0` the shape-transparency clauses are off (`holds ph0 = false`),
so the modal β-rules are the only modal steps:
- `flet` on `a♭`;
- `sel` on `a♯`;
- `unpack` on `pack`;
- `Λ`/`inst`;
- `J` and H on `refl`.

`whnf ph0` and `neutral ph0` are as defined there. Reduction is
deterministic (`red_det`-style lemmas in `NRed.v`) and stable under
renaming (`ren_whnf`).

**Worlds.** A world is a context `Γ` with `¬ hasp Γ`, possibly
containing `♭`- and `♯`-locks. Morphisms are renamings that preserve
locks (`wren`). The `¶`-extension `Γ, ¶` leaves the phase-0 worlds; it
is handled by the mechanised layer C.

**Normal forms `Nf₀` and neutrals `Ne₀`**, by mutual induction:
```
Nf₀ ∋ v ::= λx. v | (v, v) | ⋆ | inl v | inr v | refl v | v♭ | v♯
          | box m (m ∈ nfC at Γ, ¶) | Λi. v | pack v v
          | codes, structurally, keeping ♭ ♯ ○ ∀ ∃ formers
          | p  (any well-typed proof, at a proposition type)
          | n  (at a neutral type, or a type without η)
          | flet u = n in v (n ∈ Ne₀ at a ♭-type)
Ne₀ ∋ n ::= x | n v | fst n | snd n | case n … | J … n | H … n
          | sel n (n crisp) | inst n v | unpack n … | F · v
```
η-long at `Π`, `Σ` and `𝟏`; neutrals of `♭`-type are η-expanded as
`flet u = n in (η u)♭`.

**The relation.** Packs `(pEq, pTm, pTmEq)` over each world are defined
by induction on universe levels and recursion on the weak-head normal
form of the type, as in `CLR.v`, with these clauses:
- **`Π`, `Σ`, `𝟏`, sums, `Id`, `U_i`, neutral types**: as in `CLR.v`,
  with `ph0` reduction. At `U_i`, codes reduce to code normal forms that
  keep the modal formers.
- **Propositions**: `pTm t := Γ ⊢ t : P`, with normal form `t` itself.
- **`♭A`** at `Γ`: `t ⇒* a♭` with `a` in `pTm_A` at the world
  `lockf Γ`, or `t ⇒*` a neutral `n` whose η-expansion is reducible.
- **`♯A`**: `t ⇒* a♯` with `a` in `pTm_A` at `locks Γ`, or neutral.
- **`○A`**: `t ⇒* box m`, with `m` layer-C reducible at `Γ, ¶`, or
  neutral.
- **`∀(i:I).T`**: `t ⇒* Λi. b` with `b` reducible at every reducible
  `i`, at every renaming, or neutral. **`∃`**: `pack`, or neutral.
- **`pTmEq a b`** is declarative: `pTm a ∧ pTm b ∧ Γ ⊢ a ≡ b : A`.

**Lemmas**, in order:
1. **Monotonicity** under lock-preserving renamings. The world changes
   commute with renaming: `lockf`, `locks` and `, ¶` are functorial in
   `wren`.
2. **Escape.** `pTm t` implies `Γ ⊢ t : A`, and `pEq A B` implies
   `Γ ⊢ A ≡ B`.
3. **Irrelevance and conversion.** If `Γ ⊢ A ≡ B` and both are
   reducible, then `pTm_A = pTm_B`. By induction on the reducibility of
   `A`, using injectivity and no-confusion of phase-0 type formers (§4):
   - at `♭`, the components are equal at `lockf Γ`;
   - at `○`, they are equal as types at `Γ, ¶`, which is all the
     clause uses (layer C's relation is invariant under `¶`-type
     equality: `CLR.v`'s conversion lemma).
4. **Weak-head expansion.** If `t ⇒ t'` and `pTm t'` then `pTm t`. This
   is immediate for the declarative equality half. For `pTm` it holds
   because each clause is stated up to `⇒*`.
5. **Reflection and reification.** Well-typed neutrals with `Nf₀`
   arguments are reducible, and reducible terms have `Nf₀` normal forms,
   at every world. At `♭A`, reflection builds the η-expansion: the
   crisp variable `u :: A` is reflected at `lockf(Γ, u :: A)`, where it
   is visible (`cl_here`). At `○A`, layer C's reflection is used at
   `Γ, ¶`.
6. **Fundamental lemma.** For every derivable `Γ ⊢ t : A`, and every
   reducible substitution `σ` into a world `Δ`, `t[σ]` is reducible.
   For equations, both sides are reducible, which is all the
   declarative half asks.
   - **`♭`-intro** `a♭`: `a` is typed at `lockf Γ`. Its substitution is
     the restriction of `σ` to crisp variables, which is reducible at
     `lockf Δ` by the `♭`-clause of the context. Here the relation on
     *substitutions* has crisp components reducible at `lockf Δ`.
   - **`♭`-elim** `flet u = M in N`: `M[σ]` is reducible at `♭A`.
     Either it reduces to `a♭`, and `N[σ, a]` is reducible with `a` a
     crisp component, then use lemma 4; or it is neutral, and the
     `flet` is neutral.
   - **`♯`-intro** `a♯`: `a` is typed at `locks Γ`, where every variable
     is crisp; `σ` restricts to `locks Δ`.
   - **`sel M`**: `M` is crisp, so reducible at `lockf Δ`. It reduces to
     `a♯`, giving `a`; or it is neutral.
   - **`box m`**: `m` is typed at `Γ, ¶`. Layer C's `fundamentalC`
     applies at `Δ, ¶`, with `σ` read as a layer-C substitution through
     the packs of layer S, as layer C already does.
   - **H**: like `J`. The path is reducible at `Id(♭○A, …)`, so it
     reduces to `refl` (H-β, then lemma 4) or is neutral.
   - **Equality rules**: Eq-Structural, Eq-Contracted♯, shape
     transparency, Prop-Irr, Prop-Collapse, ○-Cong and the
     congruences. Each asks only for reducibility of both sides, by the
     declarative half, given by the induction hypotheses on the typing
     premises. Type-level equality rules use lemma 3.
7. **Normalisation.** Apply 6 with the identity substitution, which is
   reducible by 5, and then reify by 5.

**What is reused.** `NRed.v` (reduction), the layer-C relation and its
fundamental lemma (box bodies), `CDecide.v` and `tyeq_code_nopc`
(injectivity), and `LocksPhase.v` (world changes). The new parts are
the `♭`/`♯`/`∀`/`∃` clauses and the crisp half of reducible
substitutions.
