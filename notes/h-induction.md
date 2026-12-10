# H-η and structural path induction (10 Dec 2026)

Question: is SepTT missing a rule making `ap_box ∘ H = id`, and is it
sound in the models?

## 1. Notation

`β : ♭A → ♭○A`, `β w := let w'♭ := w in (box w')♭`. By ♭-β,
`β(a♭) ≡ (box a)♭`.

`ap_β p := J(x y _. Id(♭○A, β x, β y), x. refl(β x), p)`.

## 2. The rules

**H-η, judgemental form (rejected).**
```
🔒♭Γ ⊢ a : A    🔒♭Γ ⊢ b : A    Γ ⊢ e : Id(♭○A, (box a)♭, (box b)♭)
──────────────────────────────────────────────────────────────────────
Γ ⊢ ap_β(H e) ≡ e : Id(♭○A, (box a)♭, (box b)♭)
```

**H-η, propositional form.** It is derivable from H-Ind below.
```
Γ ⊢ Hη(e) : Id(Id(♭○A,(box a)♭,(box b)♭), ap_β(H e), e)
```

**H-Ind: structural path induction at boxes.** This is the proposed
rule. It generalises H.
```
🔒♭Γ ⊢ a : A
Γ, y : ♭A, e : Id(♭○A, (box a)♭, β y) ⊢ C type
Γ ⊢ d : C[a♭/y, refl/e]
Γ ⊢ y₀ : ♭A
Γ ⊢ e₀ : Id(♭○A, (box a)♭, β y₀)
──────────────────────────────────────────── H-Ind
Γ ⊢ HInd(C, d, e₀) : C[y₀/y, e₀/e]

HInd(C, d, refl) ≡ d                          H-Ind-β
```
H-Ind-β is stated, like H-β, on any well-typed `refl`.

H-Ind is based path induction for paths *into the image of `β`*. It says
`Σ(y : ♭A). Id(♭○A, (box a)♭, β y)` is contractible: `β` is an
embedding.

**Derivations from H-Ind.**
- **H** is `HInd(y e. Id(♭A, a♭, y), refl, e₀)` at `y₀ := b♭`. H-β is
  H-Ind-β. With H-Ind, H can range over any `y₀ : ♭A`, not just
  `b♭`.
- **Hη** is `HInd(y e. Id(Id(…, β y), ap_β(H' e), e), refl, e₀)`. Here
  `H' e := HInd(y e. Id(♭A,a♭,y), refl, e)`. At `refl`, both sides are
  `refl` by H-Ind-β and J-β.
- **`H(ap_β ρ) = ρ`** is derivable already with the current H (J on
  `ρ`, with a `flet` in the motive).

So H-Ind gives H, the H-η round trip, and the converse round trip. That
is, `ap_β` is an equivalence
`Id(♭A, a♭, b♭) ≃ Id(♭○A, (box a)♭, (box b)♭)`.

## 3. Models

| model | judgemental H-η | H-Ind, H-Ind-β |
|---|---|---|
| structural (`Translation.v`) | ✗ | ✓ |
| setoid `M_set` (paper §4.6) | ✗ | ✓ |
| groupoid (`groupoid-model.md`) | ✓ (raw) | ✓s |
| groupoid with looped `ℙ` (§9 there) | ✓ (raw) | ✓s |

### Structural model (Translation.v)

**H-Ind holds.**
- `♭`, `○` and `♭-intro`, `box` are the identity on the E and C
  layers, and `flet` is substitution. So `E(β y) = E y` and
  `C(β y) = C y`.
- The validity predicate of an `Id`-code is
  `idC (Ec A) (Ec a) (Ec b) (C a) (C b)`. It uses the type only through
  its erased code.
- Hence `Id(♭○A, (box a)♭, β y)` and `Id(♭A, a♭, y)` have *identical*
  translations in all three layers.
- So H-Ind is interpreted by the J instance (`JE`/`JC`/`JV`) over `♭A`,
  with the base case constant in `x`. The generic terms only apply the
  base case at `a`.
- H-Ind-β is J-β.
- This is the existing `H e := e` extended to motives.
- **For Coq:** the generic J lemmas (`SoundJ`) type the base case over
  all `x`, so a based variant of the generic term is needed.

**Judgemental H-η fails.**
`E(ap_β(H e)) = case E e of inl q ↦ J_target(q, inl refl) | inr _ ↦ inr tt`,
and in the target `J(q, refl) ≢ q`. This is the same reason J-η fails.
Propositionally it holds: case on `E e`, then `J` on `q`.

### Setoid model M_set

- `♭○A = (X, X, Δ_X)`: every raw point is valid, and equality is
  structural.
- `Id(♭○A, x, z)` has carrier `𝕀 = {refl, err}`, and `e` is valid iff
  `x = z` raw and `e = refl`.

**H-Ind holds.**
- Set `HInd(C, d, e₀)(γ) := cast_{C(γ, a, refl), C(γ, y₀, e₀)}(d γ)`,
  defined at every raw point, like J.
- H-Ind-β: when `e₀ = refl` and `y₀ = a♭` the fibres are raw-equal, and
  `cast_{σ,σ} = id` (strict regularity).
- Validity: a valid `e₀` forces `y₀ = a♭` raw and `e₀ = refl`, so the
  cast is the identity and `d γ` is valid.
- Respect for `∼` along the context is as for J. It is simpler, because
  valid paths of `♭○A` are identities, so no non-trivial transport
  occurs.

**Judgemental H-η fails.**
- Judgemental equality is raw equality at every raw point.
- With `a, b` crisp variables, there are raw points where
  `e = err ≠ refl`. There `ap_β(H e) = cast_{𝕀,𝕀}(refl) = refl`.
- Propositional H-η holds trivially, since identity types are
  set-level.

### Groupoid model

- `♭○A` keeps the raw category of `A`. `○` makes every raw path valid;
  `♭` keeps only identities.
- `Id(♭○A, (box a)♭, β y)` and `Id(♭A, a♭, y)` have the same raw
  category, the raw paths of `A`.
- The valid paths are the identities in both.

**H-Ind holds (✓s).** Set
`HInd(C, d, e₀)(γ) := C(r_γ, e₀, ι)(d γ)`, the J formula with `♭A` in
place of `A`.
- H-Ind-β holds raw, because raw functors preserve identities.
- Validity: a valid `e₀` is an identity.

**Judgemental H-η holds raw.**
- `β` acts on raw paths as the identity.
- `ap_β(H e) = J(…)(e) = β(e) ∘ r = e`, by strict unit laws of the raw
  category.

**Looped `ℙ` (§9).** Unaffected. Everything is checked raw at
identities, and `♭` kills the loop `s`.

### Normalisation (Coq layers e, 0, c)

Not a model, but H-Ind must fit:
- it reduces on `refl` like J;
- it is neutral on a neutral path;
- at `¶`-worlds its inferred type comes from `e₀`, as for `nfneC_H`.

## 4. Verdict

- **Judgemental H-η** is unsound in two models. Do not add it.
- **H-Ind with H-Ind-β** holds in every model. It subsumes H and H-β,
  and makes `β` an embedding, which propositional H-η expresses.
- It is a candidate *replacement* for H.
- It removes §21.3's obstacle (J over neutral `♭○A`-paths between
  boxes). It does not remove `readback.md` §22. There, uniform
  injectivity is implied by H already, so a stronger rule cannot weaken
  the requirement.

## 5. Revised form: a crisp motive variable, and the name H (10 Dec 2026)

**Name.** H-Ind subsumes H and H-β, so it takes the name **H**. The old
H is the instance at the motive `Id(♭A, a♭, y♭)`.

**No `β`.** Bind the motive's variable *crisply*, instead of as
`y : ♭A` with `β y`:
```
🔒♭Γ ⊢ a : A        🔒♭Γ ⊢ b : A
Γ, y :: A, e : Id(♭○A, (box a)♭, (box y)♭) ⊢ C type
Γ ⊢ d : C[a/y, refl/e]
Γ ⊢ e₀ : Id(♭○A, (box a)♭, (box b)♭)
─────────────────────────────────────────────── H
Γ ⊢ H(C, d, e₀) : C[b/y, e₀/e]

H(C, d, refl) ≡ d                              H-β
```
- `(box y)♭` is well typed: the crisp `y` is usable under `🔒♭`.
- H-β is stated on any well-typed `refl`, like `J_beta_refl`.
- The context `Γ, y :: A, e : …` mixes a crisp and an ordinary
  extension. Both already occur in `Typing.v` (`ecrisp`, `evar`).

**The old H.** `H(y e. Id(♭A, a♭, y♭), refl, e₀) : Id(♭A, a♭, b♭)`,
which is the old type exactly.

**Equivalent to §2's H-Ind.**
- From §2 to this form: specialise `y := y♭`.
- From this form to §2: use the motive at `y₀ : ♭A` by
  `let b♭ := y₀ in Π(e₀ : Id(♭○A, (box a)♭, (box b)♭)). C[b♭, e₀]`,
  abstracting `e₀` so that `♭`-elimination can change its type.

So nothing is lost, and the rule needs no auxiliary term.

**Models.** The checks of §3 are unchanged:
- **Structural:** crisp variables translate as ordinary ones.
- **Setoid and groupoid:** a crisp coordinate's valid paths are
  identities, so the motive's fibres over valid points are exactly those
  used in §3.

`β` and `ap_β` now appear only in the *derived* round-trip statement
(propositional H-η), not in any rule.
