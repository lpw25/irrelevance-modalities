# Conservativity through the glue model (11 Dec 2026)

This is the proof route of `two-step.md` E43. It replaces the
per-normal-form readback of `conservativity-plan.md` §4 and
`crisp-readback.md`. The parts of `crisp-readback.md` that carry over
(raw paths, validity, transport, the test suite) are restated here with
the corrections of the review (E43 findings 1–2).

## 0. The shape of the proof

**Theorem.** If `⊢ t : S` in SepTT + funext with `S` a closed type of
`N` := MLTT + SProp + funext, then `S` is inhabited in `N`.

1. **Glue.** Each `¶`-normal form (`nfC`, mechanised) is interpreted in
   `N`:
   - a code by a *glue code*: a record carrying a shape structure, a
     validity structure and a partial standard code;
   - a term by a *glue point*, an element of its type's shape carrier.

   Judgementally equal terms have the same `nfC`, hence identical glue.
2. **Validity.** Each glue code carries `SProp`-valued validity on
   points and raw paths.
   - **Fundamental lemma**, by induction on typing derivations: the
     glue of a well-typed phase-0 term is valid, under valid
     environments.
   - It is an `SProp`, so no coherence is ever needed. The
     substitution lemma it uses holds up to paths in total spaces.
3. **End.** `unl(G t, FL t) : std(G S)`, and `std(G S) = S` by a unary
   form of WP2 (`uniformity.md`). Transport along that path.

## 1. Glue codes

Ambient: `N`, with `L X := now X | later (D : SProp) (D → X)`.

A **glue code** at level `i` is a record in `U_{i+1}`:

| field | meaning |
|---|---|
| `G : U_i` | shape carrier |
| `alg` | `L`-algebra structure on `G` |
| `V : G → G → U_i` | value parts of raw paths; with `R w w' := L(w = w') + V w w'` |
| `r`, `∘`, `†`, `fill` | reflexivity, composition, involution, and the filler `z → tr_{σ†}(tr_σ z)` for families (§2) |
| `S : L U_i` | partial standard code |
| `dp : G → SProp` | validity of points |
| `vr : R w w' → SProp` | validity of raw paths |
| `unl : (w : G) → dp w → El(val S _)` | standard value; needs `def S`, implied by `dp` |
| `lift : El(val S _) → G` | with `dp(lift x)` and `unl(lift x) ≡ x` |
| `Φ : vr ρ → unl w = unl w'` | |
| `Ψ : unl w = unl w' → R w w'` | with `vr(Ψ e)`; needed for the validity of `lift` at `Π` |

The first four fields form the **shape part**, and the rest the
**validity part**.

**Shape-only.** For codes that are equal as types under `¶`, the shape
parts of their glue codes are judgementally equal. This holds by
construction:
- every proposition code has `G := 𝟏`, `V := 𝟏`;
- `♭`, `♯`, `○` codes pass the shape part of their argument through;
- every other former builds its shape part from its arguments' shape
  parts only.

The validity part sees the whole code: a proposition code `P` has
`dp tt := El(val S _)`, i.e. `⟦P⟧`.

**`G_U`** is the type of glue codes at level `i`, with:
- its own value parts, partial paths of standard codes with a
  definedness transfer;
- `El X := X.G` on carriers.

So `G_{El u}[G c/u] ≡ (G c).G` judgementally (review finding 1).

## 2. Formers

By former, the shape part (`G`, `V`) and the validity part (`dp`, `vr`,
`S`). For the raw-path machinery see `crisp-readback.md` §1, with the
corrections below.

| former | `G` | `V` | `S` | `dp` | `vr` on `inr v` |
|---|---|---|---|---|---|
| proposition `P` | `𝟏` | `𝟏` | `now ⟦P⟧` | `⟦P⟧` | `⊤` |
| data | `L D` | partial value path with transfers | `now D` | `def` | `def v` |
| `U_j` | glue codes | partial code path with transfers | `now U_j` | `def S` | `def v` |
| `El X`, `X` neutral | `X.G` | `X.V` | `X.S` | `X.dp` | `X.vr` |
| `Π(x:B).C` | `Σ ap apR` | pointwise `R_C` | `Π(y : std B). std C(lift y)` | preserves `dp` and `vr` | at valid points |
| `Σ` | componentwise | componentwise | `Σ` | componentwise | componentwise |
| `Id_A(a,b)` | `R_A(a, b)` | partial 2-path of values | `Id(std A, unl a, unl b)` | `vr_A` | `def v` |
| `♭A` | `A.G` | `A.V` | `Σ(g : A.G). Box(dp_A g)` | `dp_A` | `⊥` |
| `♯A` | `A.G` | `A.V` | `std A`, relevant: no faithfulness is needed | `dp_A` | `⊤` |
| `○A` | `A.G` | `A.V` | `𝟏`; `lift` gives a junk point, which is valid | `⊤` | `⊤` |
| `∀`, `∃` | `T.G` | `T.V` | pushed into propositions (`conservative-model.md` §28.4) | `Π`/`∃` over valid indices | as `T` |
| `Param(I)` | families of glue codes with one shape | pointwise | a shape code and a family over `std I` of validity structures | shape-constant, with valid fibres | pointwise |

On identities, `vr(inl ℓ) := ` "`ℓ` is `now`" in `♭A` (review finding
2), and `def ℓ` elsewhere.

**Corrections to `crisp-readback.md`.**
- **No type-directed guards in shape fields.** Former actions,
  transport, `∘`, `†` and fillers are guarded only by definedness of
  value parts and of partial codes.
- **Transport's identity clause is `eq_rect` along `e`.** So the raw
  action on `inl (now e)` is `inl (now (apd _ e))`, typed
  judgementally.
- **No laws on `∘` are needed**, only that `∘`, `†`, transport and
  fillers preserve validity. E42's 2-dimensional data is not needed.

## 3. Glue of terms

`G(v)` for `v` a `¶`-normal form, in an environment `γ` of glue points
for its free variables. It is defined compositionally, as in
`crisp-readback.md` §2:
- `λ`: the body's glue and its raw action;
- an application: `ap` of the head;
- `flet`: substitution;
- `♭`/`♯`/`○` introductions and eliminations: the identity;
- `J`/H: transport along the glue of the path;
- proofs: `tt`;
- funext: the pointwise raw path `inr`.

Codes are interpreted by glue codes (§2). Variable glue is η-wrapped
(it matches identities first), so `apR(r) ≡ r` at every variable
occurrence.

Raw actions `G^R(v)[ρ̄]` along raw-path environments are defined by the
same recursion. An application whose function and argument both vary
uses `∘` and, for dependent domains, the filler.

## 4. Substitution lemma

**Lemma.** `(G(nfC ⌜A[σ]⌝), G(nfC(t[σ]))) = (G(nfC ⌜A⌝), G(nfC t))[G σ]`
as a path in `Σ(c : G_U). c.G`, and likewise for raw actions.

*Proof.* `nfC(t[σ])` is the hereditary substitution of the normal
forms (by completeness and determinism of `nfC`). Its steps are matched
by the glue:
- judgementally, for β, `flet`-β, `J`/H-β on `refl` (transport along `r`
  is the identity), `case`/projections on constructors, and the modal
  β-rules;
- up to a path otherwise. The steps where variable glue meets a term
  glue are related by funext and a case split on the η-wrapper.

Paths combine by `ap` on `Σ`-types. Nothing is asked of them beyond
existence. ∎

## 5. Validity and the fundamental lemma

**Environments.** A valid environment for `Γ` assigns to each variable
a glue point that is valid at its type's glue code. A valid raw-path
environment assigns raw paths that are valid at the variable's type, as
seen through the locks to its right:
- through a `♭`-lock, only identities;
- through a `♯`-lock, every raw path;
- through `¶`, nothing: `Γ, ¶` has no valid environment.

**Lemma (fundamental).** If `Γ ⊢ t : A`, then for every valid
environment `γ`, `G(nfC t)[γ]` is valid at `G(nfC ⌜A⌝)[γ]`. For every
valid raw-path environment `ρ̄`, `G^R(nfC t)[ρ̄]` is valid.

*Proof.* By induction on the derivation. The statement is an `SProp`,
so the derivation need not be canonical.
- **Conversion.** `A ≡ B` at phase 0 gives equal codes, hence the
  same `nfC`, hence the same glue code and the same validity, on the
  nose (`tyeq_code_nopc`, `conv_iff_nf_c`).
- **Rules whose premises live in `Γ, ¶`**: box bodies, `○`-formation,
  type equalities under `¶`. There are no valid environments there,
  and the conclusions about `○` ask for `⊤`.
- **`λ`.** Use the induction hypothesis for the body, at environments
  extended by valid points and by valid raw paths.
- **Application, `flet`, `J`, H, eliminators.** Use the induction
  hypotheses and the substitution lemma (§4), transporting validity
  along its path.
  - `J` uses that a family's raw action sends valid raw paths to
    valid raw paths of codes, and that transport along those preserves
    validity.
  - H uses that its path is valid in `Id_{♭○A}`, hence an identity
    `inl (now p)`, and transport along it is `eq_rect` along `p`.
- **`♭`-introduction.** The body is typed at `lockf Γ`. Its valid
  raw-path environment is restricted to identities on crisp variables,
  and its actions along identities are identities, which are valid in
  `♭`.
- **`♯`.** `vr = ⊤` makes the introduction valid. `sel` applies to
  crisp terms, which vary only along identities.
- **funext.** A valid pointwise family is a valid raw path at `Π`.
- **Shape-transparency, Prop-Irr, Prop-Collapse, ○-Cong,
  Eq-Structural, Eq-Contracted♯.** These are equalities, already
  accounted for by `nfC`. As type equalities they are covered by
  conversion. ∎

## 6. The end

For `⊢ t : S` with `S` an MLTT type:
- `FL t : dp_S(G(nfC t))` by §5, in the empty environment;
- `unl(G(nfC t), FL t) : El(std(G(nfC ⌜S⌝)))`;
- **`std(G(nfC ⌜S⌝)) = S`** in `U`, by the unary form of WP2;
- transport gives an element of `S`.

**Unary WP2.** For an MLTT normal form `s`, in an environment of lifts
`lift ȳ`, `unl(G(ε s)[lift ȳ]) = s[ȳ]`, over the corresponding path of
types. By induction on `s`.
- `unl ∘ lift ≡ id` judgementally at `L`-shapes and `Π`.
- At erased positions (propositions in type positions of annotations)
  both sides are `SProp`s.
- The `J` case needs the (Nat)-type 2-cell of `uniformity.md` §6
  between the instantiated motive's path and the path of the
  instantiated motive's normal form. It concerns MLTT normal forms
  only.

## 7. What is mechanised

- `nfC`, its completeness and determinism, and the decision procedure
  (layers S and C).
- At `U`, `El` and `Π(X:U). El X` (`GlueDep.v`): the raw-path fragment,
  composition, value parts with transfers, and the transport law.
- E39's example (`RawPathGlue.v`), generic glue types for data,
  propositions and functions (`GlueTypes.v`), and the H readback via an
  embedding (`HReadback.v`). The last is no longer needed: H is
  transport along an identity.

## 8. To do

1. Write §2 former by former, with the raw-path operations and the
   validity laws (preservation by `∘`, `†`, transport, fillers).
2. §4 in full: the list of hereditary-substitution steps and their glue
   counterparts.
3. §5 rule by rule, over the paper's rules.
4. §6: unary WP2, adapting `uniformity.md` §3–§10.
5. ~~Recheck the universe condition~~: see §9.
6. Mechanise: glue codes at `U`, and the fundamental lemma for a small
   fragment.

## 9. The "universe condition" does not apply (11 Dec 2026)

`conservative-model.md` §28.3–§28.4 found that a *model* must give
every SepTT code a faithful MLTT copy: its terms are exactly the valid
elements, and its identity type is the relation. The copy failed at `♭`
(H forces a structural relation on `♭○A`) and at `Param` (Param-β).
§29 concluded that no compositional strategy works.

The glue model asks for much less. Opaque MLTT data meets SepTT codes
only through functions of the statement, e.g. `g : Π(X:U). El X → B`.
These are read as `lift(y_g)`, and `lift` at `Π` uses only:
- `unl` at the domain: `unl` of a glue code is its standard code, any
  base type;
- `lift` at the codomain, into *valid* points;
- `Ψ`, so that the lifted function preserves valid raw paths.

So each glue code needs a standard part with `unl` and a `lift` into
valid points. It need not be faithful. In particular:
- **`♭○A`**: the standard part of `♭X` is `Σ(g : X.G). Box(dp g)`. It
  is built from `X`'s *shape* carrier, not from `std X`, and `○A`'s
  validity is `⊤`, so `std(♭○A) ≃ A.G`. Its identity type is the
  intensional identity of the carrier: `Id(now true, now false)` is
  empty in `L Bool`. This is how the glue escapes §29's argument. That
  argument assumed `♭` acts on standard meanings, where `○Bool` is
  contractible.
- **`♯A`**: `std A`, with `unl`/`lift` from `A`. It is not a
  proposition, and nothing requires it to be.
- **`Param(I)`**: a shape code, with a family over `std I` of validity
  structures. `lift` is shape-constant by construction. Param-β is
  judgemental in the glue, which is computed on `nfC`, so §28.4's
  failure (the decoded type is not `T[a]` on the nose) does not arise.
- **`U`** itself: `lift_U(Y)` is the *generic* glue code of a base type
  `Y`, as `GenP` in `PartialShadows.v`: carrier `L Y`, partial paths of
  values. For a SepTT code `c`, `lift_U(unl c)` is a different glue code
  from `c`, but they are standard-equal, so `Ψ_U` relates them.

The only faithfulness the proof uses is at the end, for the closed MLTT
type `S` (§6).
