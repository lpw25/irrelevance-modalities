# ♭ and ♯ for IGTT♭: draft rule set (for review)

Status: **draft, not mechanised.** It proposes typing rules for the ♭/♯
fragment of IGTT♭, to be added to the deep embedding
(`coq/theories/{Syntax,Typing}.v`), the soundness translation, layer e and
phase c. The semantics it must match:
- `conservative-model.md` §5, §6, §15;
- `observational-equality.md` ("Which modalities can give a structural
  arrow");
- `normalisation.md` §9.

Points that need a decision are marked **[Q1]**–**[Q6]**.

## 1. Shape: MTT with one mode

The presentation is Multimodal Type Theory (Gratzer–Kavvos–Nuyts–Birkedal)
with one mode. Why MTT:
- It has a normalisation proof by gluing (Gratzer's thesis), which our
  relations can follow.
- Ordinary variables, contexts and rules are unchanged; ♭/♯ are new
  entries and new formers.
- ♭-introduction "needs a crisp term" and "boundaries are crisp" become
  ordinary lock conditions.

**Modalities:** `1`, `♭`, `♯`.
- Composition: `1` is the unit, and otherwise the outer modality wins:
  `♭∘♯ = ♭`, `♯∘♭ = ♯`, `♭∘♭ = ♭`, `♯∘♯ = ♯`. These are the cohesive
  identities `♭♯ ≃ ♭`, `♯♭ ≃ ♯`.
- 2-cells: the order `♭ ≤ 1 ≤ ♯`. The counit is `ε : ♭ ⇒ 1` and the unit
  is `η : 1 ⇒ ♯`. Together they give `♭ ⊣ ♯`.

## 2. Contexts

Two new context entries:
- `Γ, x :^μ A` for `μ ∈ {♭, ♯}`: a modal variable, with `A` a type in
  `Γ.🔒_μ`. A variable annotated `♭` is a **crisp variable**. Plain
  `Γ, x : A` is `x :^1 A` and is unchanged.
- `Γ.🔒_μ` for `μ ∈ {♭, ♯}`: a lock. It binds nothing, so it does not shift
  de Bruijn indices.

**Variable rule.** Let `x :^μ A` occur in `Γ`, and let `ν` be the
composite of the locks to its right (`1` if there are none). Then `x` is
usable iff `μ ≤ ν`, and its type is `A`, weakened.
- With no lock to the right, `ν = 1`: crisp and plain variables are
  usable.
- Under a `♭`-lock: only crisp variables.
- Under a `♯`-lock: all variables, including `♯`-annotated ones.

**Phases.** `haspred` looks through locks and modal variables, so
restrictions `¶P` survive locks. **[Q1]** In the model, ¶ are global
subterminals, and ♭ is the identity on carriers with discrete equality,
so this seems right. Please confirm.

**Admissible structural rules** (MTT's 2-cell actions). Both act as the
identity on raw syntax, because locks bind nothing:
- **Counit:** `Γ.🔒_♭ ⊢ J` implies `Γ ⊢ J`.
- **Unit:** `Γ ⊢ J` implies `Γ.🔒_♯ ⊢ J`.
- **Lock composition:** `Γ.🔒_μ.🔒_ν ⊢ J` iff `Γ.🔒_{μ∘ν} ⊢ J`.

## 3. Formers

Write `⟨μ | A⟩` for `μ ∈ {♭, ♯}`, i.e. `♭A` and `♯A`. Sort annotations are
as elsewhere: `⟨μ | A⟩` has the sort of `A` **[Q2: or should `♯A` be
ghost/ℙ?]**.

```
  Γ.🔒_μ ⊢ A : 𝒰_k                      Γ.🔒_μ ⊢ a : A
 ─────────────────────── Mod-Form      ───────────────────────── Mod-Intro
  Γ ⊢ ⟨μ|A⟩ : 𝒰_k                       Γ ⊢ mod_μ a : ⟨μ|A⟩

  Γ ⊢ t : ⟨μ|A⟩     Γ, z : ⟨μ|A⟩ ⊢ C type
  Γ, y :^μ A ⊢ b : C[mod_μ y / z]
 ───────────────────────────────────────────── Mod-Elim
  Γ ⊢ letmod_μ(z.C; t; y.b) : C[t/z]

  letmod_μ(z.C; mod_μ a; y.b) ≡ b[a/y]     Mod-β
```
Each rule also has a congruence rule, and Form has a decoding (type-level)
version, as for the other formers.

**Derived operations:**
- **Counit:** `ε t := letmod_♭(_.A; t; y. y) : A` for `t : ♭A`. The
  variable `y` is crisp and is used with no lock, which is allowed since
  `♭ ≤ 1`. `A` is a type in `Γ` by the counit.
- **Unit:** `η a := mod_♯ a : ♯A` for `a : A`, by the unit.
- **Crisp ♯-elimination** (`♭ ⊣ ♯`): for a crisp `s :^♭ ♯A`,
  `letmod_♯(_.A; s; y. y)` would need `y :^♯ A` usable at `ν = 1`, which
  is false. So, as in spatial type theory, ♯ eliminates only into
  ♯-modal positions, or from crisp terms through `♭♯ = ♭`.
  **[Q3]** Should crisp ♯-elim `s_♯ : A` (for crisp `s`), with
  `(a^♯)_♯ ≡ a` and `(s_♯)^♯ ≡ s`, be a primitive, as in Shulman's
  spatial type theory?

**η.** MTT has no η for `⟨μ|−⟩`, and none is proposed here, which keeps
normalisation within MTT's results. **[Q4]** `conservative-model.md` §15
says ♯A's "Id-structure is trivial (everything is equal)". Is that only a
fact about the model, or should the theory have a rule for it? A
propositional rule such as `Γ ⊢ a, b : ♯A ⟹ Γ ⊢ sh(a,b) : Id(♯A, a, b)`
would be a new non-computing constant.

## 4. Restrictions IGTT♭ imposes on existing formers

The model (`conservative-model.md` §5) needs these, since ♭-types and
extension types are constant in non-crisp variables:
- **♭-introduction from crisp terms.** Built in: `a` is typed in
  `Γ.🔒_♭`.
- **Extension-type boundaries are crisp:**
  ```
   Γ ⊢ A type   Γ.🔒_♭, ¶P ⊢ b : A
  ──────────────────────────────── Ext-Form (IGTT♭)
   Γ ⊢ {A | P ↪ b} type
  ```
  **[Q5]** As stated, `A` must be a type in `Γ.🔒_♭` too, since `b : A`
  is typed there. So `{A | P ↪ b}` is entirely crisp. Is that intended,
  or should only the boundary's free *term* variables be crisp?
  - This is a real restriction of the deep embedding's current
    `ty_extform`/`ty_inS`.
  - For **Theorem 1** I propose to keep the unrestricted rule as well
    (normalisation of a larger theory).
  - Decidability of IGTT♭'s *own* conversion then needs a second fact:
    a conversion derivable in the larger theory between IGTT♭ terms is
    derivable in IGTT♭.
  - The alternative is to restrict the embedding, which changes the
    already-proved metatheory of extension types.
- **Id and J are unchanged.** `Id(♭A, a, b)` is structural only
  semantically. Syntactically it is IGTT's `Id` at type `♭A`, and J works
  into every motive. The funext refutation (paper, Thm `thm:funext`)
  goes through only for crisp `f, g`, since its motive `T(h)` needs a
  crisp boundary.
- **H_c/H_e, ○, ●, ∀, ghosts** are unchanged. **[Q6]** Should ○_P / ●_P
  types under a ♭-lock need anything? I see nothing in the model that
  requires it.

## 5. What changes in the mechanisation

- **Syntax:**
  - entries `elock μ` and `emvar μ A k`;
  - terms `tmod μ k A`, `tmodi μ a` and `tletmod μ k C t b`;
  - `lookup` takes locks and annotations into account.
- **Metatheory:**
  - weakenings become modal renamings, which cannot cross a lock unless
    the variable's annotation allows it;
  - lock weakening (counit/unit) is admissible and is the identity on
    raw terms.
- **Soundness.** In the translation into MLTT+SProp, ♭ and ♯ are the
  identity, locks are erased, and `letmod` is substitution. This is
  `conservative-model.md` §19's observation that the model with ♭ as the
  identity is a model of IGTT♭.
- **Layer e and phase c:**
  - Kripke worlds are modal renamings;
  - the pack of `⟨μ|A⟩` at `Γ` has elements that reduce to `mod_μ a`,
    with `a` reducible at `Γ.🔒_μ`, or to a neutral;
  - `letmod` on a neutral is neutral;
  - normal forms are `mod_μ v`, and `letmod` neutrals;
  - packability handles locks the same way.
