# A groupoid model of SepTT: what is not sound

Started 8 Dec 2026, after `conservative-model.md` §26.

**Purpose.** SepTT + funext proves SProp-separation: every family of
paths indexed by a proposition is constant (`trP_eq_trQ`,
`GhostSeparation.v`). MLTT + SProp + funext does not prove it, since the
Hofmann–Streicher groupoid model with a classical SProp refutes it. We
do not want full UIP in the base theory. So we build the groupoid model
of SepTT, standard on the MLTT fragment, and find which rule of SepTT
fails there.

**Result of this first pass.** The rule that fails is
**Prop-Form-Ghost** (`ℙ : 𝔾₀`). More precisely, it is Ghost-Irr at
`ℙ`: in a model that is standard on MLTT, the codes of propositions
carry data that relevant functions can use, so they cannot be erased
under `¶ₑ`. Everything else checked so far holds in the model, including
Ghost-Irr at genuine ghost types (`𝔾_i`, `●ₑA`), Decode-Eq-Erased,
Eq-Contracted, coercion and the structure-sharing formers. The fix this
suggests is §7: MLTT's SProp must be a *relevant* universe of
propositions, as in the core, with Prop-Collapse as a type-level rule.
A ghost universe of propositions may be kept alongside it.

Status: the framework (§1–§3) and the rule table (§5) are a first pass.
§5 marks the cases that are written out and those that are only
sketched; the open points are in §8.

## 0. What "standard on MLTT" means

MLTT here means MLTT with cumulative universes, Π, Σ, 𝟏, +, Id/J, the
sort SProp and its type `Ω`, and funext. Its groupoid model (Hofmann–
Streicher), with a classical metatheory, has:
- types as groupoids and Id as hom-sets;
- `U₀` a univalent universe of sets (its paths are bijections);
- `Ω` the discrete groupoid `{⊤, ⊥}`, where `El P` is a subsingleton
  set.

It validates funext and UIP for `Ω`, and it refutes SProp-separation:
take `h z := if z then id else swap` in `Ω → Id_{U₀}(Bool, Bool)`.

We want a model `M_gpd` of SepTT whose restriction to the image of MLTT
is this model up to equivalence: an MLTT type denotes the valid part of
its SepTT interpretation, and MLTT terms denote what they denote there.
It suffices that the counterexample survives: `M_gpd` contains `Ω` with
`⊤ ≠ ⊥`, `Bool` with its swap loop in `U₀`, and `Ω → Id_{U₀}(Bool,Bool)`
contains `h`.

## 1. Raw structure must include paths

The setoid model `M_set` (paper §4.6) reads a type as a raw carrier with
a PER, and judgemental equality as raw equality at every raw point. Its
transport is cast by shape, which depends only on the endpoints. In a
proof-relevant model transport depends on the path, which forces four
things.

1. **J needs raw edges.** `J_B(d, a, b, e)` must be defined at every raw
   point, since judgemental equality is raw and Id-β-Erased holds raw.
   Its value is the transport of `d(a)` in `B` along the edge
   `(r_γ, r_a, e, r_e) : (γ,a,a,refl) → (γ,a,b,e)` of the motive's
   context. So contexts have raw *edges*, and types act on them.
   Type equality under `¶` must include that action: the two motives of
   `trP_eq_trQ` have the same raw points but different actions on the
   edge `p`.
2. **Eq-Structural needs the edge action to be raw.** `Γ ⊢ a ≡ b`
   follows from `Γ, 🔒♯ ⊢ a ≡ b`, and the lock keeps only raw structure.
   So a term's action on paths must be part of its raw data, not extra
   data on the valid part; otherwise two raw-equal terms with different
   actions on valid paths would be equated. Hence terms are raw functors,
   on points and edges, and judgemental equality is raw equality of raw
   functors.
3. **Funext needs filler edges.** A path `f = g` in `Π(x:A). B` is a
   family of edges `f x → g x`, which must be given at every raw `x`,
   including invalid ones where `f x` and `g x` need not be connected. So
   every raw hom-set is pointed by an *error edge* `ε`, which absorbs
   under composition.
4. **♯ and ○ need validity on edges to be a PER, not a subset.**
   Shape transparency puts `a♯ ≡ a` under `¶`, so `♯in(a)` has the raw
   edge action of `a`. That action is arbitrary on the non-identity
   valid edges of `Γ` (`a` is only typed in `Γ, 🔒♯`). So every raw edge
   between valid points of `♯A`, `ε` included, must be valid in `♯A`, and
   `♯A` must still be codiscrete: all valid elements equal, in one way.
   This works if a type's valid paths are its valid raw edges *modulo a
   PER*: in `♯A` all raw edges between valid points are valid and all
   are related. `○_¶A` is the same with every raw point valid.

## 2. The framework

**Raw categories.** A raw category `X` is a category whose hom-sets are
pointed by `ε`, with `ε` absorbing: `ε ∘ f = f ∘ ε = ε`. In other words
it is enriched in pointed sets with the smash product. It also has a
chosen object `err_X`. Write `r_x` for identities. Raw functors preserve
identities, composition, `ε` and `err`.

**Validity.** A validity structure `V` on `X` consists of:
- a set of valid objects `V₀ ⊆ Ob X`;
- for valid `x, y`, a set of valid edges `W(x,y) ⊆ X(x,y)`, closed under
  composition and containing the identities;
- a PER `≈` on each `W(x,y)`, compatible with composition, such that
  `W/≈` is a groupoid on `V₀`: every class has an inverse class.

The *meaning* of `(X, V)` is the groupoid `W/≈`. Set-level types have
`W(x,y) = {r_x, ε}` or `{ε}` with everything related, which recovers
`M_set`'s PER on `V₀`.

**Ghost layering.** With the ghost extension, an object has an erased
raw category `X_e`, contracted raw sets `X_c(x)` over its objects, and
validity on the total raw category `∫X`. The objects of `∫X` are pairs
`(x, c)`. Its edges `(x,c) → (x',c')` are the edges `x → x'` of `X_e`,
whatever `c` and `c'` are. Contracted data has no edges of its own:
**paths never see ghost data.** As in the structural model, a type
over `Γ` depends only on the erased layer of `Γ`: its raw functor
factors through `∫Γ → Γ_e`. So it sends an edge that is an identity in
the erased layer to the identity, even when the edge's endpoints differ
in contracted data. This is the groupoid form of `M_set`'s
"casts never read ghost data", and it is what makes Id-β-Erased and
ghost UIP sound (§5).

**Contexts and types** follow `M_set`, with raw categories for raw
sets.
- A context is a pair `(|Γ|, V_Γ)`.
- A type over `Γ` is a raw functor `A : |Γ| → RCat` into raw
  categories and raw functors. On valid `γ` it carries a validity
  structure, and every valid edge `π : γ → γ'` maps `V_{Aγ}` into
  `V_{Aγ'}`, respecting `≈`. This is a split fibration on raw
  structure, and fibrancy is a property of validity.
- Comprehension is the Grothendieck construction on raw categories,
  with the evident validity.
- Terms are raw sections, functorial on raw edges, that preserve
  validity and `≈`.
- Judgemental equality, in every context, is raw equality of raw
  functors. Type equality is raw equality of the functors into `RCat`,
  together with equal validity at valid points.

**Phases and locks**, as in `M_set` with edges added:
- `Γ, ¶ := (|Γ|, ∅)`: no valid points.
- `Γ, 🔒♯ := (|Γ|, V_Γ` with only identities valid, up to `≈)`.
- `Γ, 🔒♭`: the crisp coordinates, with the discrete validity.
- `¶ₑ`: phase `e` of the layered interpretation (erased layer only,
  as in the structural model).

Each lock and phase keeps the raw category. So the raw invariant
(every derivable equation holds raw, edges included) is what soundness
proves, as in `M_set`.

## 3. The MLTT fragment

- **Π.** Raw objects are raw sections of the family. The raw edges
  `f → g` are arbitrary families `(η_x)` of raw edges, with `x` ranging
  over every raw point. Composition is pointwise, and `ε` is the
  family of `ε`s. An edge is valid when `η_x` is valid at valid `x` and
  natural up to `≈` along valid edges. `≈` is pointwise at valid `x`.
  So funext holds: a valid pointwise family extends by `ε` at invalid
  points.
- **Σ, 𝟏, +.** Componentwise; injections give no edges between `inl`
  and `inr` except `ε`.
- **Id.** The raw objects of `Id_A(a,b)` are the raw edges `a → b`, and
  `err` is `ε_{a,b}`. The raw edges of `Id` are `r` and `ε`, so Id is
  set-level. `e` is valid when it is a valid edge. Two valid points are
  related by `ε` when they are `≈`. `refl ↦ r_a`.
- **J.** `J_B(d,a,b,e) := B(r_γ, r_a, e, r_e)(d(γ,a))`, with `r_e` the
  edge from `e ∘ r_a = e` to `e`. Id-β holds raw because raw functors
  preserve identities. Validity is functoriality on valid parts.
- **Universes.** The raw objects of `U_n` are codes, raw categories with
  validity of level `< n`. The raw edges `A → B` are raw functors
  `|A| → |B|`, and `ε` is the constant functor at `err`/`ε`. An edge is
  valid when it restricts to an equivalence of meanings; two valid
  edges are `≈` when they agree up to `≈` on valid objects. `El` is the
  evident raw functor. At level 0, whose codes are set-level, the
  meaning of `U₀` is the groupoid of sets and bijections. So `Bool` has
  the two loops `id` and `swap`, and transport along `swap` is `not`.
- **Propositions.** Every proposition has the raw category `{⋆}`, with
  `r = ε`, so `Prop-Irr` holds raw.
- **The universe of propositions, `ℙ`, relevant.** Its raw objects are
  the truth values, `{0, 1}` classically, with no non-trivial raw edges.
  `El P` is `{⋆}` with `⋆` valid iff `P = 1`. Prop-Collapse
  (type-level) holds, since every `El P` has the same raw category and
  transport in a family of propositions is the raw identity. Code
  equality distinguishes `P` from `Q`.

On this fragment the meanings form the Hofmann–Streicher groupoid model
with `U₀` univalent for sets and `Ω = {0, 1}` discrete. So the
counterexample of `conservative-model.md` §26 lives in `M_gpd`:
`h : ℙ → Id_{U₀}(Bool, Bool)` with `h 1 = id` and `h 0 = swap` is a
valid raw section, and `tr_1 = id ≠ not = tr_0`.

## 4. Where `trP_eq_trQ` breaks

The derivation uses six rules.
1. Ghost-Irr at `ℙ`: `P ≡ Q : ℙ` under `¶ₑ`.
2. Congruence of application: `x P ≡ x Q` under `¶ₑ`.
3. Decode-Eq-Erased: the motives `El(x P) → El(y P)` and
   `El(x Q) → El(y Q)` are equal types under `¶`, and so are the
   branches' domains.
4. Congruence of J and λ, with annotations up to type equality.
5. Eq-Contracted.
6. β for the constant family.

In `M_gpd`, (2), (4) and (6) hold as in any model. (5) holds by the raw
invariant (§2). (3) holds by the layering (§5, Decode-Eq-Erased). What
fails is (1). For Ghost-Irr to hold at `ℙ`, the erased raw category of
`ℙ` must be the point. Then a relevant function `x : ℙ → U₀` has an
erased layer that cannot see its argument. A path `p` in `ℙ → U₀` has
erased edges indexed by the erased points of `ℙ`, so it is a single raw
functor, and `h ⊤ = h ⊥` is forced. So if `ℙ : 𝔾₀`, the model cannot be
standard on `ℙ → Id_{U₀}(Bool, Bool)`. If it is standard, Ghost-Irr at
`ℙ` is false (take `P := 1`, `Q := 0`, `x := λz. Bool`, and the motives
above).

Put differently: every model of SepTT with `ℙ : 𝔾₀` validates the
judgemental equation `tr_P ≡ tr_Q` (it is derivable), and with funext
SProp-separation. The structural model and `M_set` validate the
equation, and neither is standard on `ℙ → U`.

## 5. The rules

Legend: **✓** written out above or immediate; **✓s** sketched, needs
writing out; **✗** fails; **?** open.

| Rule(s) | Status | Reason |
|---|---|---|
| Ctx, Var, weakening, substitution | ✓ | Grothendieck construction on raw categories |
| Π, Σ, 𝟏, + (β, η) | ✓s | raw functors; η needs `err` points over every `γ` |
| Id, J, Id-β | ✓ | §3 |
| Id-β-Erased | ✓s | `a ≡ b` under `¶ₑ` means equal erased components; the Jctx edge is `r` in the erased layer, and transport of contracted data is fibred over erased edges (§2, ghost layering), so the result is `d(a)` raw |
| Universes, El, cumulativity | ✓s | §3; cumulativity is inclusion of codes |
| Prop-Irr, Prop-Collapse (type-level) | ✓ | §3 |
| ℙ relevant (`ℙ : 𝕋₀`, the core rule) | ✓ | §3 |
| **Prop-Form-Ghost (`ℙ : 𝔾₀`)** | **✗** | §4 |
| `¶`, Pred-Hyp, Restrict-Discharge | ✓ | `¶` removes valid points only |
| Eq-Structural, Eq-Contracted♯, Eq-Contracted | ✓ | raw invariant; locks and phases keep the raw category |
| ○¶ (form, intro, elim, β, η) | ✓s | raw category of `A`; everything valid, everything `≈` (§1.4) |
| ●¶ (form, intro, elim with constancy) | ✓s | as in `M_set`: `Prf[V₀ ≠ ∅]`; the eliminator evaluates the body at `err`, constant raw by its premise, edges included |
| ♭ (form, intro, elim, β) | ✓s | raw category of `A`; valid points, identities only valid |
| ♯ (form, intro, elim, β, η) | ✓s | raw category of `A`; all raw edges between valid points valid and `≈`-related (§1.4); `♯-Form` needs `A` over `Γ`, as in `M_set` |
| H, H-β | ✓s | `e` valid in `Id_{♭○A}` iff `a = b` raw; then `H(e) := e` |
| ∀, ∃, coe (formation, intro, elim, β, Irr) | ✓s | the constancy premise is read raw, edges included, in `Γ.I.I`: `T(γ,i) = T(γ,j)` as raw functors, so `T(r_γ, e_i) = T(r_γ, r_j) = id`. Transport along an index edge is the raw identity, which is strict regularity. ∃'s validity is the sub-structure generated by the fibres (it is a join in a poset of validity structures on one raw category). Coe-Irr: `coe ↦ v` raw |
| Shape transparency (ST-Code, type- and term-level) | ✓s | the five formers keep the raw category; `♯in`, `box_¶`, `♭in`, `Λ`, `pack` are raw identities, and the edge actions agree because of §1.4 |
| Ghost sorts, Ghost-Cumul | ✓s | ghost codes: erased point, contracted raw set, validity a PER, so ghost types are sets |
| Ghost-Irr, Dummy (genuine ghost types) | ✓ | erased component is the point |
| Decode-Erased, Decode-Eq-Erased | ✓s | a type's raw functor, edges included, is computed from the erased layer of its code: erased edges of `U` are raw functors on `∫X` fibred over the erased layer (§2) |
| ○ₑ, ●ₑ, H-ₑ | ✓s | componentwise, as in `M_set` |
| ghost UIP (`ghost_uip`, derived) | ✓ | ghost types are set-level, since contracted data has no edges |
| `coeK_eq_refl`, `apK_eq_cK` | — | with `ℙ` relevant they are not derivable: `K x` and `K y` differ as codes under `¶ₑ` |

Notes on the ✓s cases:
- The clauses are those of `M_set` with raw categories in place of raw
  sets, plus one obligation per former: its action on raw edges, and
  functoriality and `ε`-absorption.
- Lemma (Fundamental lemma) of `M_set` is no longer needed in its
  inductive–recursive form. Transport is now given by edges, not by
  casts between shapes, so heterogeneous relations are not needed; the
  structure-sharing formers get regularity from the raw constancy
  premise. Whether a universe of *codes* (inductive–recursive) is
  still needed, rather than all raw categories with validity of a given
  size, is open (§8.2).

## 6. Why the core was right

The paper's core already has `ℙ : 𝕋₀` with type-level Prop-Collapse. In
`M_gpd` the codes of propositions are relevant data and their types have
trivial shape, which is exactly what Prop-Collapse (type-level) and its
code-level failure say. The ghost extension changed this by making `ℙ`
a ghost type and reading the core's `ℙ` as `Σ(x:𝟏_𝕋). ℙ` (notes
`separated-type-theory.md` §3, "Sort of ℙ (decided)"). That embedded
form has trivial erased data, so it is not standard either.

Both SepTT consequences found since §24 come from this choice:
- UIP for SProp (§24) uses Ghost-Irr at `ℙ` (`ghost_uip` with `G = ℙ`,
  and `apK_eq_cK`);
- SProp-separation (§26) uses Ghost-Irr at `ℙ` (`trP_eq_trQ`).

With `ℙ` relevant, neither derivation starts.

## 7. Proposed change

**MLTT's SProp embeds as a relevant universe of propositions.** Keep
the core's `ℙ : 𝕋₀` in the ghost extension, with Prop-Collapse as a
primitive type-level rule. Do not read it as the embedded form of a
ghost `ℙ`.

**Optionally, a separate ghost universe of propositions** `ℙ_𝔾 : 𝔾₀`,
with a map `ℙ → ℙ_𝔾` that forgets the code and has the same decoding.
This keeps the uses of ghost propositions:
- descent of prop-indexed families to `●ₑI` (paper §3.3, the vector
  example);
- the derivation of Prop-Collapse for `ℙ_𝔾` by Ghost-Irr.

MLTT terms never mention `ℙ_𝔾`, and there is no map back, so a
separation or UIP argument at `ℙ_𝔾` does not reach MLTT's
propositions. In `M_gpd`, `ℙ_𝔾` is the ghost type with contracted raw
set `{0,1}`, and the forgetful map is sound.

**What changes.**
- Paper: Prop-Form-Ghost is replaced, or `ℙ_𝔾` is added. Prop-Collapse
  becomes primitive in the extension. "SepTT proves UIP for ℙ" and the
  conservativity base revert: the conjecture would be conservativity
  over MLTT + SProp + funext, with no UIP at all, which was the original
  aim.
- Lemma "Converse of Decode-Eq-Erased" fails for `ℙ`: `El P ≅ El Q`
  under `¶` (Prop-Collapse) while `P ≢ Q : ℙ` under `¶ₑ`. It must be
  restricted, or stated for types whose propositions come from `ℙ_𝔾`.
  It is used for the descent to `●ₑI`.
- Mechanisation: `ty_propform` (`ℙ : 𝔾₀`), the derivation of
  Prop-Collapse, `tyeq_code`, `GhostLoops.v` (`jP_eq_cP`, `ghost_uip`
  at `ℙ`) and `GhostSeparation.v` would change. The models' clauses for
  `ℙ` would change: in the structural model the erased carrier of `ℙ`
  becomes `SProp`, with `El P` having carrier `𝟏` and validity `P`,
  which validates Prop-Collapse in phases `e` and `c`.

**What still needs checking after the change.**
- SepTT does not prove UIP for the relevant `ℙ` by another route.
  Needed for a conjecture with no UIP. The labelled model (§24) refutes
  it in MLTT, but `M_gpd` does not, since `Ω` is discrete there.
- `ℙ_𝔾` with the forgetful map adds no new consequence for MLTT terms.

## 8. Open points in the construction

1. **Writing out §5.** In particular: the edge actions of λ and
   application; the Grothendieck construction with `ε`-absorbing
   hom-sets; ∃ as a join of validity structures; ●¶ elimination with
   edges.
2. **Codes or all raw categories?** `U_n` in §3 takes all raw categories
   with validity below a size. That is simpler than `M_set`'s
   inductive–recursive codes, and may be possible now that casts are not
   used. Check that type-level rules (Prop-Collapse, the congruences,
   ST) hold for raw functors into `RCat`, and that `El`/decoding and
   `ε` in `U` behave.
3. **Univalence for sets at level 0** is not needed for the
   counterexample, only the two loops at `Bool`. Whether `M_gpd` should
   be univalent at all is a separate question.
4. **Higher levels.** `U₁` contains `U₀`, a groupoid, so its codes are
   not set-level. The model is a 1-groupoid model only if the level-1
   codes' Id types are sets. That holds if `≈` on `U₀`'s edges is
   agreement on meanings, so that `Id_{U₀}` is a set. That is the
   Hofmann–Streicher situation: `U₁` is not univalent.
