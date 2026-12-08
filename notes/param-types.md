# Parameterised types in place of the ghost extension (decided 8 Dec 2026)

Follows `conservative-model.md` §26 and `groupoid-model.md`.

## 1. Why the ghost extension goes

The ghost extension makes relevant terms with ghost arguments equal
under `¶ₑ` (Ghost-Irr and congruence). Decode-Eq-Erased carries that
into type equality under `¶`, and annotations such as J's motive carry
it into computation. This is sound only if relevant data, including
paths, cannot depend on ghost data. MLTT's models do not satisfy that.
Two leaks follow.
- **Ghost propositions.** With `ℙ : 𝔾₀`, SepTT + funext proves UIP for
  SProp (§24) and SProp-separation (§26, `trP_eq_trQ`).
- **Ghost data inside relevant codes, with `ℙ` relevant.** Take
  `W(z) := Id_{●ₑℕ}(z, cbox 0) : 𝕋₀`. Under `¶ₑ`, `W(cbox 0) ≡ W(cbox 1)`.
  So SepTT proves `∃ c₀ c₁ : 𝕋₀. El c₀ × ¬El c₁ × ∀ h. tr_{h c₀} = tr_{h c₁}`,
  which the classical univalent groupoid model refutes. (Not yet
  mechanised.)

The general point is that a relevant code may not depend on ghost data:
in MLTT's models a code is its meaning, and relevant functions on a
universe see it. But the main purpose of ghosts was exactly that: a
function into a universe that is shape-irrelevant in its parameter
(`Vec`). Making such functions land in a separate universe of
ghost-validity codes is useless, since that universe is contagious and
Vec must give ordinary codes. The right notion is a parameterised type.

## 2. `Param(I)`

```
 Γ ⊢ I type
──────────────────── Param-Form
 Γ ⊢ Param(I) type

 Γ, i : I ⊢ T : 𝕋_n      Γ, i : I, j : I, 🔒♯, ¶ ⊢ T ≅ T[j/i]
──────────────────────────────────────────────────────────── Param-Intro
 Γ ⊢ λi. T : Param(I)

 Γ ⊢ F : Param(I)    Γ ⊢ a : I
────────────────────────────────── Param-Elim       (β: (λi.T) a ≡ T[a/i])
 Γ ⊢ F a : 𝕋_n

 Γ ⊢ F : Param(I)
───────────────────────────────────────────── Param-Irr
 Γ, i : I, j : I, ¶ ⊢ El(F i) ≅ El(F j)
```

- **Codes are ordinary.** `F a` is an ordinary code, and codes at
  different arguments are never identified. Only the *types* are
  shape-equal, and type equalities never escape the phase.
- **Abstract shape-constancy.** For a variable `F : Param(I)`, the
  premises of ∀- and ∃-formation and of coe for `El(F -)` follow from
  Param-Irr.
- **Shape-irrelevant functions.** A shape-irrelevant function into a
  relevant non-universe type is already ∀. Into a universe it is
  `Param`. There is no other case.

**Groupoid model** (`groupoid-model.md`). An element of `Param(I)` is a
family of codes that has:
- one shape at every `i`;
- trivial raw action along paths in `I`.

Paths in `Param(I)` are *uniform*: one path between the common shapes,
valid in every fibre. Param-Irr is a type equality over a context
containing `F`, so it must hold along paths in `F` too, which is what
forces uniformity. So SepTT proves separation for loops in `Param(I)`.
That is harmless: the forgetful map `Param(I) → (I → 𝕋)` has no
inverse, a pointwise family of paths in `I → 𝕋` does not give a path in
`Param(I)`, and SepTT has no funext for `Param`.

**Structural model.** `F` maps raw points to codes whose erased
component is constant, while validity varies. Param-Irr holds in
phase c, where type equality is equality of erased codes.

## 3. What each part of the ghost extension did, and where it goes

| Ghost-extension feature | Purpose | Replacement |
|---|---|---|
| ghost sorts `𝔾ᵢ`, `¶ₑ`, Ghost-Irr, Dummy | shape-irrelevant parameters | `Param(I)` over relevant `I`, with ∀/∃ |
| `ℙ : 𝔾₀` (Prop-Form-Ghost) | derive Prop-Collapse | `ℙ : 𝕋₀`, Prop-Collapse primitive (the core already) |
| Decode-Erased, Decode-Eq-Erased, ST-Code | compare types by codes under `¶ₑ`; derive type-level ST | the core's type-level congruences and type-level ST rules |
| `●ₑ`, families over `●ₑI` (descent) | build shape-constant families as codes | `Param(I)` directly |
| `Π/Σ` over `●ₑI` ("∀/∃ at `¶ₑ`" keeping the index as ghost data) | keep an index that runtime erasure can drop | `Σ(i:I)` (keep) or `∃(i:I)` (forget); erasability is a compilation concern, which could be an annotation outside the equational theory, as in Agda's `@0` |
| `○ₑ`, H-ₑ, Id-β-Erased | internal to the extension | gone |
| ghost sums, ghost universes | ghost data | gone |
| ghost UIP, `ghost_uip`, `coeK_eq_refl`, `apK_eq_cK`, `trP_eq_trQ` | (consequences) | no longer derivable; `GhostLoops.v` and `GhostSeparation.v` become historical |

Nothing left in the table needs `¶ₑ`. The core was designed to stand on
its own, with Prop-Collapse primitive and the type-level congruences,
and the paper presents it first. Its formal treatment (models,
mechanisation) currently goes through the extension: the core's `ℙ` is
read as `Σ(x:𝟏).ℙ_ghost`. That must be undone.

## 4. Consequences

- **Conservativity.** The conjecture returns to the original aim:
  SepTT + funext (core + `Param`) is conservative over MLTT + SProp +
  funext, with **no UIP at all**. To check:
  - the core does not prove UIP for `ℙ` (the groupoid model cannot
    refute it, since its `ℙ` is discrete, so a labelled-style model
    of the core is needed);
  - `Param` adds nothing observable for MLTT terms;
  - the strong-LEM worry (`groupoid-model.md` §8) goes away, since
    relevant functions out of `ℙ` are unrestricted.
- **Paper.** §3 (ghosts and erasure) is replaced by a section on
  parameterised types. The proposition "ghost types are sets" is
  removed. The conservativity section reverts. The model sections lose
  the ghost layer and gain `Param`.
- **Mechanisation: large.** Ghost sorts (`kG`), the predicate `Pe` and
  phase-e normalisation run through the development: `kG` occurs in 57
  files and `Pe` in about 110. Without `¶ₑ` the decision procedure must
  compare types under `¶` by Prop-Collapse, the congruences and
  Param-Irr, not by erased codes. The structural model keeps its
  layers, but `ℙ`'s erased carrier becomes `SProp`. This needs a plan of
  its own before any editing starts.

## 5. Done (8 Dec 2026)

- **Coq.** `ParamTypes.v` encodes `Param(I) := Π(z : ●ₑI). 𝕋ₙ`,
  `F a := F (boxₑ a)` and `λi. T := λz. letbox_ₑ z as boxₑ i in T` in
  the mechanised system. It proves Param-Form, Param-Intro (with the
  premise at `¶`), Param-Elim, Param-β and Param-Irr in any context
  proving `¶` (`param_irr_gen`), with no axioms. So SepTT is a fragment
  of the mechanised system, and soundness and consistency cover it.
- **Paper.** §3 is now "Parameterised types". The ghost rules form a
  larger system `SepTT_𝔾` (§3.1), described only as a technical device
  for the model, with the reasons it is not SepTT: UIP for ghost types
  and the separation and `W(z)` examples. The structural model is
  presented as a model of `SepTT_𝔾`. The setoid model has a `Param`
  clause. The conservativity conjecture drops UIP. Decidability of
  SepTT's own conversion, and a mechanisation without `SepTT_𝔾`, are
  listed as open.

## 6. Next steps

1. Write out `Param` in the groupoid model, including uniform paths.
2. A decision procedure for SepTT conversion without `¶ₑ`: types under
   `¶` compared by Prop-Collapse, the congruences, shape transparency
   and Param-Irr.
3. A mechanisation of SepTT without `SepTT_𝔾`: what to delete, what to
   adapt, and in what order.
4. Conservativity without UIP (`conservative-model.md` §27).
