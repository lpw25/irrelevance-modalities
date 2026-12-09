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
| `○A` | `L⟦A⟧_¶`, from the `¶`-normal form of `A` as a type (§6.2) |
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
2. **`○A` for `A` formed only under `¶`.** `ty_openform` types `A` in
   `Γ, ¶`, so `A` need not be a phase-0 type. It may mention `unbox u`,
   or be well formed only up to Prop-Collapse. So the claim of
   `readback.md` §8 that expected types inside box bodies are phase-0
   is wrong in general. Fix: read `○A` from the `¶`-normal form of `A`
   *as a type*:
   ```
   ○A ↦ L⟦A⟧_¶
   ```
   Here `⟦−⟧_¶` reads a `¶`-normal type as follows:
   - propositions in type positions go to `⊤`;
   - `○`, `♭`, `♯` are erased;
   - `∀`/`∃` go to their (index-free) body;
   - `El(F a)` goes to `El` of `F`'s shape component (`readback.md` §10);
   - `¶`-terms occurring inside go to guarded types
     `Π(δ : m.w ⊤). … (m.v δ) …`;
   - code-*terms* (elements of `𝕋`) keep their propositions, since
     Prop-Collapse is a type equality only.
   
   This is canonical in the `¶`-class, so it is natural. N then checks
   against shape types. Obligations arise only where a variable's
   declared phase-0 type meets a shape type: a positive proposition
   `P` against `⊤` needs `P`. They also arise at `exfalso(•)`.
   - **H then needs shape-injectivity.** For valid `a, b : A` (phase-0,
     crisp), the H rule gives a path in the shape type, and that path
     must yield one in the phase-0 type:
     `Id(⟦A⟧_¶, N(a).v δ, N(b).v δ') → Id(⟦A⟧, ⟦a⟧, ⟦b⟧)`.
     The proof is by induction on `A`:
     - at a negative proposition `El P → B`: funext and irrelevance,
       since every `x : El P` is `π_δ`;
     - at codes: faithful, up to adequacy;
     - at neutral `El(n)`: transport along the adequacy path
       `n_¶ = ⟦n⟧`.
   - This replaces `○A ↦ L⟦A⟧` in `readback.md` §3–§4.
3. **Param needs a shape component.** Phase-c shapes erase the
   argument of a neutral family (`nfT_papp`: `El(F a)` has shape
   `tpapp F ⋆`). So `⟦El(F ⋆)⟧_¶` needs an argument-free MLTT type.
   Extend the stand-in of `readback.md` §10 with
   `S : U`, `to : Π a. El(F a) → L S` and `from : Π a. S → L El(F a)`.
   For `λi.T` these are `S := ⟦T⟧_¶`, which is `i`-free since `T` is
   shape-constant, and the structural coercions between `⟦T(a)⟧` and
   `⟦T⟧_¶`. Substituting `F := λi.T` then turns `S_F` into `⟦T[a]⟧_¶ ≡ S_T`
   judgementally. The total transports `c a b` stay separate, because
   `coe` at phase 0 must be total.
4. Everything in `readback.md` §9–§10 (coherence, Param).
