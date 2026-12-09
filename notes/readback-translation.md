# The readback translation (WP1′): judgement forms and invariants

Companion to `readback.md`, which records why the design has this shape.
Started 9 Dec 2026.

## 1. What is translated

- **Input.** A SepTT derivation `D` of `Γ ⊢ t : A` (or of a type, or
  of an equation), where `Γ` and `A` may contain anything.
- **Output.** MLTT + SProp + funext terms, in a translated context
  `⟦Γ⟧`. The base is `TTyping.v`; funext enters as context constants.
- **Up to Id.**
  - `⟦A⟧_D` depends on the derivation `D`. Any two derivations of
    `Γ ⊢ A` give translations joined by a path `Id_U(⟦A⟧_D, ⟦A⟧_{D'})`.
  - Terms are compared over that path.

## 2. Contexts

`⟦·⟧ := ·`, and the translation extends contexts as follows:
- `⟦Γ, x : A⟧ := ⟦Γ⟧, x : ⟦A⟧`. Crisp variables are ordinary variables.
- `⟦Γ, 🔒♭⟧ := ⟦Γ⟧` and `⟦Γ, 🔒♯⟧ := ⟦Γ⟧`. Locks change typing only.
- `⟦Γ, ¶⟧` is not a context of the translation. Terms under `¶` occur in
  phase-0 derivations only inside `box`, `open`-formation, `unbox` (under
  `¶`) and type equalities under `¶` (premises of ∀/∃/coe/Param and of
  conversions). They are handled by `N` (§4) or need no translation:
  - premises of the form `Γ, 🔒♯, ¶ ⊢ T ≅ T'` are *used* only through
    the witnesses of §5;
  - `○`-formation `Γ, ¶ ⊢ A type` needs `⟦A⟧` as a phase-0 type. Since
    `A` is formed under `¶`, its translation is the *phase-0 reading*
    of `A` (to check: `A` under `¶` may mention `unbox` of variables;
    then `○A ↦ L⟦A⟧` needs `⟦A⟧` with those read as `L`-values, i.e. a
    guarded type `Π(δ : D). ⟦A⟧[v δ]`).

## 3. Types and terms at phase 0

| SepTT | MLTT |
|---|---|
| MLTT formers (Π, Σ, 1, +, Id, J, 𝕋, ℙ, El, ⊤, ⊥, ‖−‖) | themselves |
| `○A` | `L⟦A⟧` (`readback.md` §2) |
| `box M` | `N_A(|M|_¶)` (§4) |
| `●A` | `‖⟦A⟧‖` (an SProp) |
| `cbox a` | `|⟦a⟧|` |
| `letbox(s, x.b)` | `N_B(|b|_¶).v` at a definedness proof obtained from `⟦s⟧` by `‖−‖`-elim (§6.1) |
| `♭A`, `♯A` | `⟦A⟧` |
| `a♭`, `♯in a`, `sel M`, `let u♭ := M in N` | identity / substitution |
| `H_{a,b}(e)` | `adeq_a⁻¹ · inj(⟦e⟧, δ_a, δ_b) · adeq_b` (`readback.md` §2, §5) |
| `∀(i:I).T` | uniform functions (`readback.md` §9) |
| `∃(i:I).T` | spread elements (`readback.md` §9) |
| `coe_P(e, v)` | `c_P a b v`: transport along the uniformity path, ignoring `e` |
| `Param(I)` | families with coherent transports (`readback.md` §10) |
| conversion `t : A ≡ A'` | transport along the path `⟦A⟧ = ⟦A'⟧` (§5) |

## 4. Box bodies

`N_A(M) : L⟦A⟧` for `M` a `¶`-normal form (`CNf.v`) and `A` a phase-0
type. It is type-directed, as in `readback.md` §4. Obligations arise
only at Prop-Collapse conversions and at `exfalso(•)`. Coercions at
neutral types use uniformity paths, Param transports and adequacy paths.

## 5. Equations

For each derivable `Γ ⊢ A ≡ A'` there is a path `Id_U(⟦A⟧, ⟦A'⟧)`.
For each derivable `Γ ⊢ t ≡ t' : A`, there is a path between `⟦t⟧` and
`⟦t'⟧` over it. Sources of paths:

| rule | path |
|---|---|
| β/η of MLTT formers | refl (judgemental in MLTT) |
| Eq-Contracted, on N-material | uniformity (`uniformity.md`) |
| Eq-Contracted, on boxes | refl (same `¶`-normal form) |
| Eq-Contracted, on `∃`-packs (∃-Irr) | composition coherence of uniformity paths |
| Coe-Irr, Coe-β | witnesses of `c` (identity, composition) |
| ∀-Irr | the uniformity component of the uniform function |
| H-β | J-β, then composition coherence of uniformity/adequacy paths |
| `○`-β/η, shape transparency | judgemental for `L` (CPS laws), `N` on normal forms |
| Param-β | judgemental (first projection) |

## 6. Open items found while writing this

1. **`letbox` into relevant motives: resolved by adequacy.**
   `●A ↦ ‖⟦A⟧‖` cannot be eliminated into a relevant type in MLTT. But
   the constancy premise (`b ≡ b[y/x]` under `🔒♯, ¶`) makes the
   `¶`-normal form `|b|_¶` free of `x`. So `N_B(|b|_¶) : L⟦B⟧` is
   `x`-free. In context `x : ⟦A⟧`, adequacy for `b` gives
   `δ_b(x) : N_B(|b|_¶).w ⊤`. That is an SProp, so `‖−‖`-elimination of
   `⟦s⟧ : ‖⟦A⟧‖` yields it without `x`. Put
   ```
   letbox(s, x.b) ↦ N_B(|b|_¶).v (‖−‖-elim(⟦s⟧, x. δ_b(x)))
   ```
   β (`letbox(cbox a, x.b) ≡ b[a/x]`) holds up to the adequacy path at
   `x := a`. When the motive is a proposition, this agrees with plain
   `‖−‖`-elimination, by proof irrelevance. So **adequacy is needed in
   open contexts**, for every phase-0 term, not only for crisp terms
   under H.
2. **`○`-formation with `A` mentioning `unbox`** (§2): guarded types.
3. Everything in `readback.md` §9–§10 (coherence, Param).
