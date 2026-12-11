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

## 10. Problems found writing out §2 (11 Dec 2026)

Writing the formers out against the mechanised `nfC` (`CNf.v`) found
three problems. (A) and (B) have fixes. (C) is open and, as far as I can
see, defeats §9 at `Param`.

### (A) Motives are shapes

`nfC` normalises the motives of `case`, `J` and H, and the type of
`exfalso`, by `nfT`: *shape* normal forms. They are stripped of `♭`,
`♯`, `○`, `∀`, `∃`, and every proposition is `⋆`. The type annotation
of `J` (`A`) is erased. So the glue of `J C d a b e` sees only the
shape of `C`, and §3's "transport along the glue of the path" must be
transport in a *shape* family.

**Fix.**
- **Shape transport.** For a shape normal form `T` in an environment
  of glue points, define a raw action along raw-path environments by
  recursion on `T`:
  - identity components first: if every component the recursion reads
    is `inl (now e)`, the result is `inl (now (ap T e))`, and
    transport is `eq_rect`;
  - otherwise structural: conjugation at `Π`, componentwise at `Σ`,
    `p ↦ ρ_a† ∘ p ∘ ρ_b` at `Id`;
  - at a neutral `El n`, the transport component of `G^R(n)`;
  - at `tpapp F ⋆`, that of `F`'s raw action. The index is erased, so
    moving only the index gives the identity, as `Param-Irr` needs.
- **Raw paths of codes carry their transport.** A value part of
  `R_U(X, X')` is a partial standard path *together with* a raw
  equivalence `X.G ⇄ X'.G` (transport, inverse, action on raw paths,
  fillers). The code formers' raw actions compute the raw equivalence
  by the same recursion as shape transport. `♭`, `♯`, `○` pass it
  through, and propositions use `id` on `𝟏`. So the transport of
  `El c` along `G^R(c)` and the shape transport of `nfT(El c)`
  coincide judgementally. This is what the `Π`-code carrier
  `Σ ap apR` needs: `apR` lands in raw paths *over* the codomain's
  transport, and that transport must not depend on more than the
  shape.
- **Type-level fundamental lemma.** For a type `Γ ⊢ T` and a valid
  raw-path environment `ρ̄`, shape transport of `nfT T` along `ρ̄`
  preserves validity at `G(T)`, in both directions. The proof is by
  induction on `T`, mutual with §5. At `♭` the environment is an
  identity through the lock, so transport is `eq_rect`. At `○` there
  is nothing to prove. At a neutral code it is the validity of `U` raw
  paths.
- **`case` from `L`.** At a point `later D f` of a sum, the dependent
  eliminator is
  `alg(later D (λd. tr_C(v_d)(rec(now(f d)))))`,
  where `v_d` is the value-part raw path from `now (f d)` to
  `later D f`. It needs only shape transport and the carrier algebra.
  `exfalso` is the bottom point `alg(later ⊥ _)`.

### (B) `♯` needs two-mode validity

§2's row `♯A: dp_A, vr ⊤, std A` is inconsistent. Every raw path is
valid at `♯A`, so `Φ` would give a standard path between *any* two
valid points of `A`. Taking `vr ≠ ⊤` is not possible either: the raw
action of `a♯` is that of `a`, which is typed under `🔒♯` and is
arbitrary on paths of `Γ`. And a subsingleton standard part has no
`lift`.

**Fix** (as `two-step.md` E-"two-mode validity" already had):
- each code has an ordinary validity `dp` and a crisp validity `dp♭`,
  with `dp♭ ⇒ dp`;
- `♯A`: `dp := ⊤`, `vr := ⊤`, `dp♭ := dp♭_A`, `std := 𝟏`, and
  `lift tt` is the bottom point;
- `♭A`: `dp = dp♭ := dp♭_A`, identities only,
  `std := Σ(w : A.G). Box(dp♭_A w)`;
- `Π`: `dp♭ f := dp f ∧ ∀w. dp♭ w → dp♭(ap f w)`; the other formers
  are componentwise.

The fundamental lemma gets a crisp half: in an environment in which
*every* variable is crisp-valid, the glue is crisp-valid. This is used
for the bodies of `♭`-introduction and `♯`-introduction, and for the
argument of `sel`, which are typed in `lockf Γ` or `locks Γ`. Then:
- `sel M` is valid because `dp♭_{♯A} = dp♭_A ⇒ dp_A`;
- `a♯` is valid because `dp_{♯A} = ⊤`.

`♯⊥` has a valid point in the glue. That is harmless: SepTT does not
prove `♯⊥ → ⊥`, since `sel` needs a crisp argument.

### (C) §9 is incomplete: the universe condition returns, in raw form

§9 claimed that each code needs only `std`, `unl` and a `lift` into
valid points. Interpreting the statement's hypotheses needs more:
- **`Φ` at every code.** A lifted `g : Π(X:U). X → B` has
  `apR ρ := Ψ_B(ap (y_g (std X)) (Φ_X ρ))`, at every code `X`.
- **`Ψ` between arbitrary endpoints at every code.** A hypothesis
  whose type contains `Id(X, x, y)` with `X` bound by `Π(X:U)` is
  lifted by `Ψ_X(y …)`, at arbitrary valid `x`, `y`. Examples are
  `k : Π X. Id(U, X, F X)`, univalence as a hypothesis, and
  `Π X (x y : X). … → Id(X, x, y)`.
- **Hence `η` and `ε` at every code.** `Ψ_U(e)` between codes `X`,
  `X'` with `e : std X = std X'` is the raw equivalence
  `lift_{X'} ∘ coe_e ∘ unl_X`, with inverse `lift_X ∘ coe_e⁻ ∘ unl_{X'}`.
  Its fillers are valid only if:
  - `unl ∘ lift = id` up to a path, and
  - `η_X(w) : R_X(lift(unl w), w)` is a valid raw path.

  Fillers are needed to transport dependent functions over `El x`.

So every code needs a **standard copy up to raw paths**:
- `unl : valid → std` and `lift : std → valid`, with `unl ∘ lift = id`;
- `η`;
- `Φ` sending valid raw paths to standard paths.

This is §28.3's universe condition with "identity type" read as
"valid raw paths". It holds:
- at data, propositions, `Π`, `Σ`, `Id` and `U` (faithful by
  construction, and `η` by induction);
- at `♭A`: the standard part is carrier-based, valid raw paths are
  identities, and `lift ∘ unl = id`;
- at `♯A` and `○A`: `std = 𝟏`, and every raw path is valid.

**At `Param(I)` it fails.** The two requirements pull in opposite
directions:
1. **`Φ` forces `std(Param I)` to forget shapes.** `Ψ_U` relates codes
   with different carriers (`lift_U(y_Y)` has carrier `L y_Y`;
   `G⌜ℕ → ℕ⌝` has `Σ ap apR`). `λᵖ i. El X` maps such a `U` raw path to
   a valid *uniform* raw path of `Param(I)` whose shape transport is
   not an `N`-path. `Φ` must send it to a path in `std(Param I)`, so
   the standard part cannot record the shape. The natural choice is
   `std(Param I) := std I → U`, with `unl F := λy. std(F(lift y))`.
2. **`lift` and `η` force it to keep them.** `η` needs a valid
   *uniform* raw path from `lift(unl F)` to `F`. That is a single map
   between the shapes, valid at every fibre. Its inverse must send a
   point of `F`'s shape, valid at fibre `a`, to a point of
   `lift(unl F)`'s shape whose standard value at `unl a` is prescribed.
   For a single shape built from `Y : std I → U` alone, such a `lift_a`
   amounts to the following. From `x : Y y₀`, build a point of a fixed
   type (e.g. `Π y. L(Y y)` or `Σ y. L(Y y)`) that is valid exactly at
   `y₀`, with standard value `x`. This needs an `SProp`-valued
   relation `y ≈ y₀` from which transport `Y y₀ → Y y` can be
   extracted, i.e. large elimination of strict equality. MLTT + SProp
   (+ funext, + propext for SProp) has none.

   (Without `unl ∘ lift = id`, `lift` exists: shape `Π y. L(Y y)`,
   fibre validity `def (f (unl a))`, carrier-based fibre standard
   parts. But then `ε` fails.)

`∀`/`∃` over an abstract `Param` family, e.g. `∀ i. El(F i)`, has the
same problem: `lift` must produce one shape point valid at all fibres
from standard data.

**What this does and does not show.**
- It shows that the glue cannot interpret a hypothesis such as
  `k : Π X. Id(U, X, F X)` at the code `⌜Param I⌝`. Interpreting
  hypotheses by `lift` is exactly what makes the universe condition
  return, so §9's diagnosis ("the universe condition is an artefact
  of asking for a model") is wrong for the glue too: the glue *is* a
  model of the statement's hypotheses.
- It does not show non-conservativity. §29's readback avoided this by
  keeping hypotheses neutral (`g c ↦ g ⟨c⟩` with a non-faithful
  stand-in `⟨c⟩`). That route needed no `Ψ`, but paid for it in
  coherence ((Nat♭)).

**Options.**
1. *Neutral hypotheses inside the glue.* Keep lifted points for the
   MLTT part of the statement. At SepTT-only codes, interpret
   transport along value-part `U` raw paths via standard parts, so
   that `η` is not needed. The difficulty is (A): `J`'s glue sees only
   the motive's shape, so transport cannot consult the motive's
   standard part.
2. *A counterexample.* Look for hypotheses that are consistent in `N`
   and that SepTT refutes through `Param`'s uniform identity, e.g. a
   univalence-like hypothesis, or `k` with a property of every `F X`.
   The groupoid model (HS + univalent `U₀`, with `Param` codes) is
   evidence against the simplest ones.
3. *A different standard part for `Param`*, using propext for SProp
   (allowed). It does not obviously help: the obstruction is
   extracting transport from an `SProp`, not comparing `SProp`s.

### (C′) Independent check of (C) (11 Dec 2026)

An adversarial review confirmed (C), corrected its reason and sharpened
its scope.

- **The requirements are forced by three consistent hypotheses.**
  Take `F : U → U`, `k : Π X. Id(U, X, F X)` and `m : Π X. X → Bool`.
  These are consistent in N (`F := id`). At `X := ⌜Param I⌝`:
  - backward transport along `k X` needs a map
    `t′ : std(Param I) → valid Param points`;
  - the glue of SepTT's proof of `tr_k(tr_k⁻¹ y) = y` forces
    `unl ∘ t′ = id` on all of `std(Param I)`;
  - `lift(m)` forces `Φ` at `Param`.

  Fillers and `η` sit downstream of these. Removing them would not
  help.
- **The correct reason is naturality, not "large elimination of strict
  equality".**
  - If the identity of `std I` is SProp-stable
    (`Box‖y = y′‖ → y = y′`, as for ℕ and Hedberg types), `lift` exists:
    - shape `Π y. L(Y y)`;
    - `lift_a x := λy. later (Box‖y = unl a‖) (λs. tr_{stab s} x)`.
  - It fails for index types with nontrivial loops. In the
    Hofmann–Streicher groupoid model of N, every N-term is natural.
    - Take `I := El A` with `A : U₁` a statement variable, instantiated
      at `U₀`, and `Y := id`.
    - Param-Irr makes the shape `G` of `F·a` independent of `a`.
    - Transport along the loop `ap lift_U (ua not)` is `not` in
      `std(F a)` and the identity in `G`.
    - So `lift_{F a}(not x) = lift_{F a}(x)`, and `unl` gives
      `not x = x`.
  - Hence no N-definable glue gives `Param(I)` a lift with
    `unl ∘ lift = id`. More generally, every valid glue `Param` point
    has a fibre-std family with trivial monodromy.
- **Other standard parts fail for one of three reasons.** Every
  candidate the review tried:
  - stores a shape, and then `Φ` fails;
  - is a fibre family or a subtype of one, and then it hits the
    naturality obstruction;
  - is a standard shape with SProp validity, and then it fails at
    `P → B` (a PER, not a subset; §28.4).
- **No counterexample was found.** The groupoid and setoid models with
  `Param` codes in `U` validate the obvious candidates. The best
  template separates `F := λᵖ n. 𝟏` from
  `F′ := λᵖ n. Σ(b:Bool). b = parity n`: they are pointwise equal under
  univalence, but `∀n. F n` is inhabited and `∀n. F′ n` is empty. It
  lacks an N-predicate `C` such that `Π X x y. C → x = y` is
  consistent and `C(F, F′)` is SepTT-provable.

**Verdict.** The glue route, which interprets the statement's
hypotheses by `lift` inside N, cannot prove full conservativity. That is
a limitation of any internal model of the hypotheses. Conservativity
itself remains open.
