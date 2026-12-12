# Semantic conservativity for Step B (option 2, 12 Dec 2026)

This is the model-theoretic alternative to the coherent readback of
`deep-conservativity.md` (route 1, B3 and "cone-based coherence"). It
attacks Step B only.

## 0. Summary and verdict

- **Key idea.** Split the two jobs that route 1 does with one binary
  relation inside `N`.
  1. *Validating `≍`.* Use a model `𝓜` in which transport is computed
     structurally, former by former, and propositions are strict
     subsingletons. There, `≍` holds **judgementally**. The binary
     relation between `≍`-twins is then a proof-irrelevant relation of
     the *meta-theory*, whose diagonal is equality (§4.4). No path
     between readings of twins is ever built, so there are no switch
     squares and no TC.
  2. *Comparing with `N`.* This comparison is **unary** (an `N`-type
     against its own interpretation). It is the data of a *strict*
     glued model `Gl` of `N` alone. So it is natural in substitutions
     by initiality, with no (Nat) lemma (§4.5). It never sees `≍`.
  3. The two meet in one place, the universe. There, the space of
     structural presentations of a given `N`-code is **contractible**,
     by univalence of the *meta-level* cubical universe. Higher cells
     are therefore free (§4.3, §5).
- **What this defeats.** The tower of `deep-conservativity.md` B3 comes
  from comparing, inside `N`, independently built paths between
  readings of `≍`-twins. In this design those paths do not exist.
  Twins have *equal* interpretations.
- **What it costs.** The model must contain `N`'s syntax *strictly*, as
  cubical (and, for positive types, sheaf-theoretic) structure. Three
  obligations remain (§7, O1–O3). None of them mentions `≍`, proofs or
  annotations. Each says that `N`'s syntactic tribe has a strict
  presentation of a standard kind (frames, sheaves, a glued univalent
  universe).
- **Verdict.**
  - *Viable as a reduction.* Option 2 reduces Step B to a
    `≍`-independent coherence theorem about `N` alone.
  - *Not a finite mechanisation target in this development.* O1–O3 need
    a cubical-sheaf model of type theory built over a syntactic site.
    Nothing in the repository, and nothing short of a substantial
    library, supports that.
  - The ≍-specific core is mechanised (§8): the structural-transport
    lemma, which is the reason twins are equal, and the hard examples,
    whose relevant parts agree by `eq_refl`.
  - Adversarial outcome:
    - I found no failure of the `≍` part.
    - I found one new hard example, neutral `case` (§6, E6). It
      *forces* the sheaf ingredient: no presheaf-level or
      motive-erasing fix works.
    - O3 (code formers on the glued universe) is the obligation most
      likely to hide a real problem (§7).

## 1. The theorem

**Source theory `M≍`.**
- Raw syntax is `N`'s (`TSyntax.v`), with `N`'s typing rules.
- Judgemental equality is `≍`: equality of `nfC` normal forms, i.e.
  equality under `¶` (`uniformity.md` §8, "CONV from the mechanisation").
- Equivalently, `M≍` is the phase-0 MLTT fragment of SepTT, read as a
  standalone theory with SepTT's conversion on it.
- Funext enters, as in `deep-conservativity.md`, as context hypotheses
  `Φ`.

**Theorem B.** If `Φₙ, Γ ⊢_{M≍} t : S` with `Γ ⊢_N S`, then
`Φₘ, Γ ⊢_N t' : S` for some `m ≥ n` and some `t'`.

There is no `uip`. No propext is needed either (§5, Ω).

**What is proved here is a design.** §4 gives the model, §5 the
coherence ledger, §6 the examples, §7 the open obligations.

## 2. Why the model has to be external

An internal model of `M≍` in `N` must interpret `J` by a transport
that ignores propositions in type positions of the motive. Built from
`N`'s own `J`, it must go through the shape of the motive. Shapes of
dependent `Σ`/`Π` families need fillers. Fillers need 2-dimensional
transport, then 3-dimensional, and so on. This is the semi-simplicial
problem again.

- `glue-model.md` avoids the tower *inside* the model by making
  validity an `SProp`.
- It meets the tower at the *end*: `std(G S) = S` (unary WP2) needs
  (Nat)-type 2-cells at `J` (E43, (iv)).

An external model handles every dimension at once, in one of two ways:
- as a **strict equation** in the model (structural composition), or
- by **contractibility** of a space of choices.

This design uses only these two mechanisms. It never builds a cell
that has to be compared with another independently built cell.

## 3. The key idea, in one paragraph

Interpret `M≍` in a cubical model `𝓜` whose fibration structures are
*structural*:
- composition in `Σ` is componentwise;
- in `Π`, by conjugation;
- in path types, from that of the underlying type;
- in strict propositions, trivially.

`≍` only changes proposition *types* in type positions of annotations,
and proofs. Neither can influence the relevant part of a structural
composition. So `≍`-twins denote equal elements.

The interpretation of `N` inside `𝓜` is compared with `N`'s syntax by
**gluing**, as in homotopy canonicity:
- a glued type is an `𝓜`-type, an `N`-type and an equivalence between
  the `𝓜`-type and the nerve of the `N`-type;
- initiality of `N`'s syntax gives the comparison for every `N`-term,
  natural on the nose.

A closed (or open) `N`-type `S` with an `M≍`-inhabitant then has an
`𝓜`-inhabitant. The glued equivalence and Yoneda turn it into an
`N`-term.

## 4. The model

### 4.1 Base

- **Site.** `𝒞 := Syn_N^Φ`: `N`-contexts extending `Φ`, and
  substitutions.
- **Topology `𝒥`.** Generated by:
  - the empty family covering `Δ` whenever `Δ ⊢_N p : ⊥`;
  - for every `Δ ⊢_N s : A + B`, the pair
    `Δ.(x:A).(p : s = inl x) → Δ` and `Δ.(y:B).(p : s = inr y) → Δ`;
  - `Bool` as `𝟏 + 𝟏`.

  This is the split topology of NbE for sums, but along *paths* rather
  than strict equations. Why it is needed: §6 E6.
- **Ambient.** Cubical objects in `Sh(𝒞, 𝒥)` (cartesian cubes). The
  Orton–Pitts axioms give fibrations as *uniform composition
  structures*, closed under `Σ`, `Π`, path types and Swan identity
  types. They also give a univalent universe `V` of fibrant types
  (Licata–Orton–Pitts–Spitters; Shulman for sheaf toposes; see O2).

### 4.2 The nerve of `N`

For an `N`-type `A` over `Δ₀`, define `ν(A)`:
- its cells over `(Δ, [n])` are `n`-cubes of `N`-terms of `A`;
- they are presented as **frames**: Reedy-fibrant `[1]ⁿ`-diagrams in
  the tribe of `N`-contexts, as in Kapulkin–Szumiło. So the cube
  operators (faces, degeneracies, diagonals) act by reindexing,
  *strictly*;
- its vertices are `N`-terms, and its edges are `N`-paths.

`ν(A)` is fibrant, with composition given by `J` in `N`. `ν` is the
only place where `N`'s `J` is ever used to *compute* in the model.

### 4.3 `𝓜`, a model of `M≍`

Types are fibrant families with a *chosen* structural fibration
structure.

| former | interpretation | composition |
|---|---|---|
| `Σ`, `Π`, `𝟏` | sheaf `Σ`, `Π`, `𝟏` | componentwise; conjugation by reverse composition and fillers |
| `Id_A(a,b)` | Swan identity type over the path type of `⟦A⟧` | from `⟦A⟧`'s, with the extra faces; `J`-β strict |
| `A + B`, `Bool` | sheaf coproduct (locally decided, by `𝒥`) | by cases, since boxes are connected |
| `⊥` | the initial sheaf (singleton at inconsistent `Δ`) | trivial |
| proposition `P` | strict subsingleton sheaf `ν(P)` | unique |
| `Ω` | glued universe of strict propositions (as `U` below) | as `U` |
| `U_i` | `U_c := Σ(X : ν(U_N)). Σ(T : V). T ≃ ν(El X)` | `Σ`-structure; the fibre over `X` is contractible |
| `El` | second projection `T` | `T`'s own |

Code formers act on `U_c` componentwise:
- `T`: the structural former;
- `X`: `N`'s code former, applied to the `X`-fields;
- the equivalence: the structural equivalence `Σ`/`Π`/`Id` of nerves
  (funext in `N` at `Π`, `Σ`-path characterisation at `Σ`).

For a `Π`-code, the `X`-field of the codomain family must be
*reified* into an `N`-family. This is O3.

`ρ_U(X) := (X, ν(El X), id)` reflects an `N`-code. Its `El` is the nerve,
with `J`-built composition. These are the only non-structural types,
and they contain no annotation propositions to vary (§4.4).

### 4.4 `≍` is judgemental in `𝓜`

**Twin relation (meta-level).** For twin types `A₁ ≍ A₂` over twin
contexts, define `R_{A₁,A₂} ⊆ ⟦A₁⟧ × ⟦A₂⟧` by recursion on the common
skeleton:
- **proposition types in type positions:** total;
- **`Σ`, `Π`, `𝟏`, sums:** structural;
- **path and identity types:** pointwise on lines;
- **nerve types `ν(El X)` and `U_c`:** equality.

It is a relation in the meta-theory. There is no path data, so nothing
needs to cohere.

**Lemma T (structural transport respects twins).** Let `B₁ ≍ B₂` be
twin families over twin contexts `Θ₁ ≍ Θ₂`. The contexts may differ
in props in type positions, e.g. `J`'s domain annotation (§6 E10).
If the base lines in `Θ₁`, `Θ₂` are `R`-related and the inputs are
`R`-related, then composition and filling in `⟦B₁⟧`, `⟦B₂⟧` give
`R`-related outputs. By induction on the
skeleton:
- **props:** trivial;
- **`Σ`:** first components by IH, second over related fillers;
- **`Π`:** reverse composition and fillers by IH;
- **paths:** composition with faces, by IH;
- **sums:** by cases;
- **nerves and `U_c`:** composition is `N`'s `J` (resp. the `U_c`
  structure) applied to *equal* data.

Mechanised for the transport fragment: §8.

**Lemma D (diagonal).** `R_{A,A}` is equality:
- by meta-level funext at `Π` and on lines;
- because subsingletons are subsingletons at props.

**Theorem (`𝓜 ⊨ ≍`).** For `t₁ ≍ t₂ : A`, `⟦t₁⟧ = ⟦t₂⟧`.

*Proof.* `𝓜` validates `N`'s βη and `J`-β, so `⟦t⟧ = ⟦nf t⟧`. Twin
normal forms are `R`-related, by induction on the common skeleton:
- `J`/`case` use Lemma T;
- `exfalso` uses that every sheaf is a singleton over a context covered
  by `∅`;
- `λ` with differing domains uses totality at props;
- neutral heads are the same variable, so they are related by the
  context relation.

Then Lemma D. Twin *types* have equal codes, hence equal `El`. ∎

### 4.5 `Gl`, a strict model of `N` with the comparison as data

A `Gl`-context is `(Γ_c, Γ_N, θ_Γ, ρ_Γ, η_Γ)`:
- `Γ_c` is an `𝓜`-context and `Γ_N` an `N`-context;
- `θ_Γ : Γ_c → ν(Γ_N)` and `ρ_Γ : ν(Γ_N) → Γ_c`;
- `η_Γ : θ_Γ ρ_Γ ∼ id` is a homotopy.

Types and terms are the same, fibred:
- a type is `(A_c, A_N, θ_A, ρ_A, η_A)`;
- a term is `(t_c, t_N, τ_t)` with `τ_t : θ_A(t_c) ∼ t_N` over `θ_Γ`.

Formers:
- **`Σ`, `Π`, `Id`.** Componentwise, with the nerve equivalences of
  §4.3. For `J`, the `τ`-component is defined by `J` in `𝓜` over the
  glued based path space, which is contractible. At `refl` it reduces,
  since Swan `J`-β is strict. So `Gl`'s `J`-β is strict.
- **`U`.** `(U_c, U_N, θ_U := π₁, ρ_U, refl)`, with `El` from the
  fields. `θ_U` is an equivalence because the fibres of `π₁` are
  contractible (univalence of `V`).
- **Positive types.** `θ_{A+B}` glues local branches with `N`'s `case`
  along the covers. `η` is `N`'s propositional `η` for sums.

`Gl` is a strict model of `N`, its projections to `𝓜` and to `Syn_N`
are strict morphisms, and `Syn_N` is initial. So for every `N`-term `t`
the interpretation is `(⟦t⟧_𝓜, t, τ_t)`, and
`τ_{t[σ]} = τ_t[⟦σ⟧]` holds **on the nose**. This is the whole content
of (Nat), and it comes free.

`𝓜`'s `M≍`-structure restricted to `N`'s formers *is* its `N`-structure
(same operations). So `⟦t⟧_𝓜` is the same whether `t` is read in `M≍`
or in `N`.

### 4.6 Extraction

Given `Φ, Γ ⊢_{M≍} t : S` with `S` an `N`-type:
1. `⟦t⟧_𝓜` is a section of `⟦S⟧_𝓜` over `⟦Γ⟧_𝓜`.
2. `Gl` gives `θ_S : ⟦S⟧_𝓜 → ν(S)` over `θ_Γ`, and `ρ_Γ`.
3. At the generic stage `(Γ, [0])`, take `x := ρ_Γ(id_Γ)`. Then
   `θ_S(⟦t⟧(x))` is a vertex of `ν(S)` over `θ_Γ(ρ_Γ id)`.
4. Transport it along `η_Γ` (composition in `ν(S)`, i.e. `N`'s `J`).
   The result is a vertex over `id_Γ`, i.e. an `N`-term `Γ ⊢ t' : S`.

Only *existence* is used here. Step 4 is a single transport, not
compared with anything.

## 5. Coherence ledger: every place it could reappear

| place | route 1 needs | here |
|---|---|---|
| switch `n ⇐ A`, `T ≍ A` | `coe_ζ` with `ζ := fund(T, A)`, and switch squares (TC) | `⟦T⟧ = ⟦A⟧`: no switch exists |
| `J` motives with prop variance | structural relation plus `J^r` | Lemma T: equal relevant parts |
| props inside `Id` type arguments | fails for frozen motives; needs TC | path types over `Σ A P` are componentwise, so the `P`-part is inert (§6 E2) |
| (Nat), substitution naturality | 2-cells, then 3-cells at nested `J` | `Gl` is strict, so `τ` is natural by initiality |
| `J`-β under substitution | propositional, compared later | strict in `𝓜` (Swan) and in `Gl` (`τ` by `J` at `refl`) |
| universe: `η`, `Φ`, `Ψ` at every code (`glue-model.md` §10 (C)) | the universe condition | fibres of `U_c → ν(U_N)` are contractible (univalence of `V`). `η` and `Φ` are the contraction. No `Param` in Step B, so (C′) does not arise |
| funext | `fe^r`, presentation equivalences | holds in `𝓜`. In `N` it is used only for the nerve equivalence at `Π` (§4.3) |
| proofs | `⊤` relations | strict subsingletons, definitionally equal in `N` too |
| `Ω`, props as terms | `Id_Ω` relations | glued like `U`. Term-position props are compared exactly. No propext is needed |
| neutral `J` (paths from the context) | relation via `e^r` | reflected paths are lines, and `J` is structural composition along them |
| neutral `case` | Bool-induction, propositional | `𝒥`-local decision (§6 E6) |
| `exfalso_C` | `⊥` inhabits any relation | `∅`-covered contexts: every sheaf is a singleton there |
| cumulativity | lifting relations | `U_c` levels nest. `X`-fields lift by `N`'s cumulativity |

## 6. The hard examples

- **E1. `J` motive with props on the `Σ` spine.**
  `fst J_{Σ Bool (P y q)}(d₁, e)` vs `fst J_{Σ Bool (Q y q)}(d₂, e)`.
  Composition in `⟦Σ Bool P⟧` is `(comp_{⟦Bool⟧}, unique)`. So both
  sides are `comp_{⟦Bool⟧}(⟦fst d⟧)` along `⟦e⟧`, and they are equal.
  Mechanised: `SGCore.ex_sigma_spine` (by `eq_refl`).
- **E2. Props inside `Id` type arguments.** The motive is
  `Id_{Σ Bool (P y q)}(u y q, v y q)`.
  - In `𝓜`, the path type of `Σ Bool P` is *literally* pairs of a path
    in `Bool` and a line of proofs (sheaf exponentials commute with
    `Σ`).
  - Its composition is componentwise, with the `P`-part unique.
  - So `J` over this motive has the same relevant part for `P` and
    `Q`.
  - This is the case where route 1's frozen motives fail, and where
    TC is needed at the endpoints. Here no endpoint relation proof
    exists to be compared.

  Mechanised: `SGCore.ex_id_sigma` (non-dependent skeleton).
- **E3. Switches inside `Id` endpoints.** `Id_A(n, m)` where `n ⇒ T`
  is used at `A ≍ T`. In `𝓜`, `⟦T⟧ = ⟦A⟧`, so the endpoint is `⟦n⟧`
  with no coercion. Nothing to compare.
- **E4. Neutral codes.** `El(f (fst J_{B₁}(d, e)))` vs
  `El(f (fst J_{B₂}(d, e)))`.
  - `⟦f⟧` is applied to equal arguments (E1), so the codes are equal
    elements of `U_c`, `X`-fields included.
  - Their `El` is one nerve type.
  - In route 1 this produced a non-trivial `ζ = ap_f(…)`. Here
    `ζ = refl` on the nose.
- **E5. Loops in the context.** `h : Bool =_U Bool`, `x : Bool`, and
  `coe_h x`.
  - `ρ` reflects `h` as an edge of `ν(U_N)`, with `T`-part the
    equivalence induced by `N`'s transport along `h`.
  - So `⟦coe_h x⟧ = ρ(N-transport along h of x)`. This is not `x`, as
    required: SepTT does not equate them either.
  - `≍` never relates `coe_h x` and `coe_{h'} x` for different
    term-position `h`, `h'`. The monodromy is `N`'s own, so the model
    never has to trivialise it.
- **E6 (new). Neutral `case` with different motives.**
  `fst case_{z. Σ Bool (P z)}(l₁, r₁, n)` vs the same with `Q`, for a
  neutral `n : 𝟏+𝟏`. They are `≍`-equal.
  - **In a presheaf model** the only interpretation of `case` on a
    neutral is the reflection of `N`'s `case` term. Its motive is the
    `X`-field, which keeps `P`. So the twins differ.
  - **Motive erasure fails.** Using `N`'s `case` at the prop-erased
    motive `|C|` and recombining proofs fixes E1. It fails at E2:
    recombination into `Id_{Σ Bool P}` uses `ap` of a pairing whose
    annotations mention `P`.

    This is the same obstruction as route 1's frozen motives, for the
    same reason.
  - **So positive types must be decided locally.** That is the topology
    `𝒥`. Under the cover splitting `n`, `case` reduces to a branch, and
    the twins agree. The price is O2.
  - Route 1 should check E6 as well, against its cone design, since
    its bases must also be stable under these splits.
- **E7. `exfalso` types.** `fst exfalso_{Σ Bool P}(p)` vs the same with
  `Q`. They live over a `∅`-covered context, where both are the unique
  element.
- **E8. The (C′) hypotheses.** `F : U → U`, `k : Π X. Id(U, X, F X)`,
  `m : Π X. X → Bool` are reflected:
  - `ρ_Π(k)(X)` is `ρ_{Id_U}` of `k(θ_U X)`, composed with `η_U` at
    `X`, which is the contraction of `U_c`'s fibre;
  - the Step B codes are MLTT codes, all of which glue;
  - (C′)'s obstruction used a `Param` shape independent of its index,
    and there is none here.
- **E10. `J` domain annotations that differ in props** (the
  coordinator's example, `cone-coherence.md` §6). `cong_J`
  (`Typing.v`) compares `J`'s `A` as a type under `¶`. So
  `m_i = J_{Σk:X.El P_i, B}(λx.refl, (x₀,p_i), (w,p_i), e_i)`, with
  `e_i` a `J` at `Id_{Σk.El P_i}`, are `≍`-equal neutrals at
  `Id_X(x₀, w)`. Their endpoint types, endpoints and principal
  arguments all live at prop-different types.
  - **Why route 1 breaks.** The `e_i` are not in one class, and
    `Id_U(⟦A₁⟧, ⟦A₂⟧)` fails in `N`, since there is no propext.
  - **In `𝓜`, the base lines need only be twin-related.**
    - `⟦e₁⟧ R ⟦e₂⟧` at the twin types `Id_{A₁}`, `Id_{A₂}`, by Lemma T
      applied to their own `J`s over the twin motives `C_i`. `R` there
      means equal `X`-components of the lines, and anything on the
      proof components.
    - `B(y, q) = Id_X(fst a, fst y)` is the *same* skeleton over the
      two twin contexts `Γ.A₁.Id`, `Γ.A₂.Id`. It is a base (nerve) type
      that reads only the `X`-component of the line.
    - So its composition along the two lines receives equal data, and
      `⟦m₁⟧ = ⟦m₂⟧`.
  - Lemma T is stated for twin *contexts* exactly so that the lines may
    live in different types.
  - Mechanised: `SGTwin.ex_J_domain`, by `eq_refl`, with the domains
    `Σ k:X. El P_i` as a twin type over a twin context, and the motive
    as a base type through an observation of that context.
    `SGTwin.J_domain_twins` gives the same for arbitrary related
    inputs, from the general `twin_transport`.
- **E9. Prop-domain branches.** `d₁ = λ(x:P). c`, `d₂ = λ(x:Q). c` as `J`
  branches. The twin relation at `Π(x:P).C` vs `Π(x:Q).C` is total on
  the domain. Lemma T's `Π` case uses the unique reverse transport of
  proofs. Mechanised: `SGCore.ex_prop_domain`.

## 7. Adversarial review: what can fail

**O1. A strict cubical nerve of `N`.**
- Cartesian cubical models need diagonals and degeneracies to act
  strictly.
- Cells built as `N`-terms of iterated `Id`-types do not do this:
  - `funext(λ_. refl) ≢ refl`;
  - square transposition is involutive only up to paths.
- Frames (Reedy-fibrant `[1]ⁿ`-diagrams, Szumiło) act by reindexing,
  hence strictly. But then cells are diagrams, not terms. The nerve
  equivalences at `Π` (funext in `N`) and `Σ` must be built on frames,
  and must be strict natural transformations.
- I believe this is possible, since every operation is reindexing or a
  Reedy-fibrant replacement chosen by a functorial factorisation. It
  is unproved here.
- *Not `≍`-related.*

**O2. Sheaves vs. homotopy sheaves.**
- `ν(A)` satisfies descent for `𝒥` only up to homotopy:
  - `N`-terms over a split are glued by `case`;
  - uniqueness holds by propositional `η`.
- `𝓜`'s types are 1-sheaves. The comparisons `θ`, `ρ` only need to be
  maps with a homotopy `η`, so the mismatch is allowed.
- But `ρ_U(X)` must be a *fibrant sheaf* equivalent to `ν(El X)`. That
  requires a sheafified fibrant replacement, and fibrancy is not
  obviously preserved by sheafification.
- Shulman's type-theoretic model toposes are designed for this, using
  the injective model structure on simplicial sheaves.
- Lemma T then needs his fibration structures to be *structural*:
  - `Σ`: the composite-fibration structure;
  - `Π`: by right properness.

  I believe they are, but have not checked it.
- **This obligation is forced.** E6 shows that some local decision of
  positive neutrals is unavoidable.

**O3. Code formers on `U_c`.** This is the most likely real gap.
- The `Π`-code of `(A, B)` needs an `X`-field `Π_N(X_A, F)`. Here `F` is
  an `N`-family obtained from the semantic family
  `θ_U ∘ B ∘ ρ_A : ν(El X_A) → ν(U_N)`.
- At vertices, Yoneda at the generic variable gives `F`.
- For `n`-cubes, `F` must be produced *naturally in the cube*, from a
  cube of codes and the generic *dependent* cube of arguments.
- This is a reification of maps between nerves. It is correct up to
  homotopy (a homotopical Yoneda lemma for frames). Strictness is
  unclear.
- **Escape.** `U_c` only needs *some* `X` with `T ≃ ν(El X)`, and the
  space of such `(X, equivalence)` is contractible. So `X` could be
  chosen fibre-wise, *if* that space has a strictly natural section.
- I have not found a construction. If O3 fails, the universe of `𝓜`
  is not equivalent to `ν(U_N)`. Then `Gl` does not model `N`'s `U`,
  and extraction fails for `S` with `U` in a positive position.
- Mitigation: Theorem B *without positive universes in `S`* only needs
  `ρ_U`, not `θ_U`. Codes then never have to be read back. This is a
  weaker statement; the owner should decide whether it is useful.

**O4. Universes in a sheaf model.** The construction of `V` needs the
interval to be tiny, or Shulman's machinery. This is standard, but has
to be cited carefully for `𝒥`.

**Things checked that do *not* fail.**
- `≍` on every former, including:
  - `λ`-domain annotations;
  - `exfalso`;
  - `case` (given `𝒥`);
  - `J` over `Id`-of-`Σ`;
  - `J` with prop-different domain annotations (E10).
- `J`-β: Swan identity types make it strict in `𝓜`, and `Gl` inherits
  it.
- Hypotheses such as (C′)'s `k`: handled by contractibility.
- Propext is not needed.
- UIP is never used. `ν(U_N)` keeps `N`'s own loops (E5).

**If O1–O3 cannot be met**, the next semantic ideas, in order:
1. **Bocquet's ∞-congruence factorisation** (arXiv:2304.10343). The
   extension by `≍` factors into two parts:
   - the free ∞-congruence generated by "props in annotation
     positions";
   - its quotient.

   Bocquet proves the second factor an equivalence when the
   ∞-congruence is 0-truncated. Our generators only vary `SProp`-sorted
   data, which is *definitionally* irrelevant in `N`. That makes
   0-truncatedness plausible, and it is worth checking first. The
   first factor is his conjecture for well-behaved theories.
2. **A cubical detour.** Prove `M≍ ↪ N_□` for a cubical extension
   `N_□` of `N` with structural transport. That is §4.4 done
   syntactically: Lemma T *is* the statement that `≍` holds in `N_□`.
   Then prove `N_□` conservative over `N`. The second half is
   `≍`-free, and is exactly O1–O3.

## 8. What is mechanised

The core reason why `≍` is judgemental, Lemma T and the examples:

- **`coq/theories/SGCore.v`.**
  - A deep description language of non-dependent type skeletons:
    base, prop leaf, `Σ`, `Π`, observational path type.
  - Each skeleton is interpreted over a base type, with an environment
    of proposition leaves.
  - Transport along a base "line" is defined structurally. Lines are
    abstracted to pairs of base points: only the structural recursion
    matters for Lemma T, not fibrancy laws.
  - Proved:
    - the twin relation `R` is preserved by transport (`tr_twin`);
    - at prop-free first-order skeletons `R` is equality (`R_eq`);
    - E1, E2 and E9 hold with *definitional* equality of the relevant
      parts (`eq_refl`).
  - 251 lines.
- **`coq/theories/SGTwin.v`.**
  - The dependent version, as a compositional logical relation in
    the meta-theory.
  - Semantic types over a context are families with a transport. Twin
    pairs carry a relation that transport respects.
  - The relation lives over twin *contexts*, so the two sides may sit
    over prop-different types.
  - Closure under:
    - props (total relation);
    - base types through an *observation* of the twin context
      (equality in the total space);
    - dependent `Σ`;
    - dependent `Π`.
  - Each closure is a lemma about the former alone. So composition is
    free, and no coherence is needed.
  - `twin_transport` is Lemma T.
  - E10, the coordinator's `J`-domain example, is `ex_J_domain`, by
    `eq_refl`; `J_domain_twins` is its general form.
  - Path types are only in `SGCore` (non-dependent).
  - 282 lines.

Neither file has `Admitted` or `Axiom`. What they do *not* cover (O1–O4,
`Gl`, extraction) is stated in this note, not as Coq hypotheses, since
it lives in a different meta-theory (cubical sheaves).

## 9. Next steps

1. **Decide O3 first.** Try to construct a strictly natural `X`-field
   for `Π`-codes on frames, or find a counterexample. If it fails,
   decide whether Theorem B without positive `U` is useful.
2. **Check Bocquet's 0-truncatedness** for the `≍` ∞-congruence
   (§7, idea 1). It could bypass O1–O3.
3. **Feed E6 to route 1**: its classes and bases must be stable under
   neutral case splits.
