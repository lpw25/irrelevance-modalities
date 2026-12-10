# (Nat♭): naturality of the crisp readback under substitution (11 Dec 2026)

This writes out `crisp-readback.md` §9 (b): the raw-path chain rule
and the induction that uses it. Task #72. Notation is that of
`crisp-readback.md`.

## 1. Statement

Let `t` be a crisp phase-0 normal form with a crisp variable `u :: A`
free, and let `b` be a crisp phase-0 normal form of type `A`. Write
`G(·)` for glue, `FL(·) : unl(G ·) = ⟦·⟧` for the fundamental lemma's
paths (§7 (2)), and `pack(b) := (G b, FL₁ b)`.

Hereditary substitution gives `nf(t[b/u])`. Part (a) of §9 gives a path
`α_t : G(nf(t[b/u])) = G(t)[G b/u]`. It is `refl`, except at the
exception steps (`apR(r) = r` fields of opaque points). Part (b) asks,
at positions of type `U`:
```
FL(nf(t[b/u])) = ap unl (α_t) · FL(t)[pack(b)/u] · ς_t          (Nat♭)
```
Here `ς_t : ⟦t⟧[⟦b⟧/u] = ⟦nf(t[b/u])⟧` is the standard side's
substitution path, whose naturality is (Nat), and `FL(t)[pack(b)/u]`
is `FL(t)` with `u`'s data instantiated: `G u ↦ G b`, `FL u ↦ FL b`.

At data types and propositions both sides live in sets, so there is
nothing to prove.

## 2. The raw-path chain rule

**Setting.** `N` is a normal form with an ordinary variable `y : B` free
(the body of a `λ` in `b`). Its fundamental-lemma path is taken with `y`
read at a glue point `w` and a standard value `Y`, together with a path
`c : unl w = Y`. Write `FL(N)[w, Y, c]`.

**Lemma (chain rule).** For valid `w`, standard `Y` and `c`,
```
FL(N)[w, Y, c] = Φ(N(Ψ c')) · FL(N)[lift Y, Y, unl_lft]
```
where `c' : unl w = unl(lift Y)` is `c · unl_lft⁻¹`, and `N(ρ)` is `N`'s
raw action in `y` along `ρ`.

*Proof.* By induction on `N`, at `U`-valued positions. Elsewhere both
sides are in sets.
- **`N = y`.** The left side is `c`. The right side is `Φ(Ψ c') ·
  unl_lft = c · unl_lft⁻¹ · unl_lft = c`, by fact 3 (`Φ ∘ Ψ = id`).
- **`N` does not mention `y`.** `N(ρ) = r`, and `Φ r = refl` (fact 3
  at `r`). Both sides are `FL(N)`.
- **Code former `K(N̄)` at ordinary positions.** `FL(K N̄) = ap K
  (FL N̄)`, and `Φ(K-action on N̄(ρ)) = ap K (Φ N̄(ρ))` (fact 1). By
  functoriality of `ap`, and the induction hypothesis on each `N̄ᵢ`:
  ```
  Φ(K(N̄(Ψ c'))) · ap K (FL N̄[lift]) = ap K (Φ N̄(Ψ c') · FL N̄[lift])
                                     = ap K (FL N̄[w])
  ```
  For dependent formers (`Π`, `Σ`, `Id` codes) the componentwise
  composite is a path over a path. Its functoriality is
  `PiPath_comp`/`apF_comp` (`ChainRule.v`).
- **Code former at a `♭`-position.** The argument is crisp, so it does
  not mention the ordinary `y`. This is the previous case but one.
- **Code former at a `♯`-position.** Its glue is `later (…) (λ_. K
  (prop))`, and `⟦♯A'⟧` is a proposition, so the paths agree by
  propositionality.
- **Application of an opaque crisp function `F M`**, with `F` not
  mentioning `y`. Then
  `FL(F M)[w] = Φ(apR_F(Ψ(FL(M)[w]))) · FL_F(⟦M⟧)`, and
  `(F M)(ρ) = apR_F(M ρ)`. By the induction hypothesis on `M`,
  `FL(M)[w] = p · q`, where `p := Φ(M(Ψ c'))` and
  `q := FL(M)[lift Y]`. So the claim is
  ```
  Φ(apR_F(Ψ(p · q))) = Φ(apR_F(M(Ψ c'))) · Φ(apR_F(Ψ q))
  ```
  which is `chain_step` (`GlueDep.v`, E42) with `σ := M(Ψ c')`. It uses
  `apR₂_F` and `apR∘_F`.
- **Application `F M` with `F` mentioning `y`.** As the previous case,
  with the syntactic cases of `crisp-readback.md` §2. When both vary
  the raw action is a composite, and fact 2 splits its `Φ`.
- **`λz. N'`.** At `U`-valued positions under a binder, FL is funext
  of the pointwise FL, and the raw action is pointwise. The induction
  hypothesis applies pointwise, and funext's computation rule commutes
  with concatenation (`fe_trans`, `ChainRule.v`).
- **`J`, H, `flet`.** `J`'s FL is transport along `Φ` of its path's
  glue, whose naturality is the transport law of §1. `flet` is
  substitution. H goes through `β`, an embedding, and its FL is `ap` of
  the pack.

∎ (sketch: the dependent cases of the code former step are the
mechanised chain rules; the rest is the case analysis above.)

## 3. (Nat♭) from the chain rule

By induction on `t`, along hereditary substitution.
- **`u` does not occur.** Both sides are equal, and `α`, `ς` are
  `refl`.
- **An occurrence `u ā`.** The right side uses `FL(b)` at `ā`'s data.
  Hereditary substitution β-reduces `b = λȳ. N` at `ā`, giving
  `N[ā/ȳ]`. The chain rule, once per argument, relates
  `FL(N[ā/ȳ])` with `Φ(N(Ψ …)) · FL(N)[lift …]`, which is `FL(b ā)` as
  read on the right side. The standard endpoints move along `ς`, by
  (Nat).
- **Other formers.** Both sides are built by the same recipe from
  their parts, which agree by the induction hypothesis.

The only 2-cells used are:
- facts 1–3, mechanised at `U` (`PhiU_Kact`, `PhiU_comp`,
  `PhiU_PsiU` in `GlueDep.v`);
- functoriality of `ap`;
- `chain_step` at opaque crisp functions;
- (Nat) on the standard side.

No 3-cells are used. As in (Nat), each homotopy (`unl_lft`, the
`apR(r) = r` fields) is used once.
