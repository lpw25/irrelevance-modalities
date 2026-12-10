# A groupoid model of core SepTT

*Outcome (8 Dec 2026): the ghost extension is replaced by parameterised
types (`param-types.md`); §6–§8 below explain why. The groupoid model of
SepTT is the core model here plus uniform paths for `Param(I)`.*

Started 8 Dec 2026, after `conservative-model.md` §26. Rewritten the
same day; the first version blamed Prop-Form-Ghost, which only says that
removing ghost propositions removes the problem.

**Scope.** The core system, without ghosts:
- `ℙ : 𝕋₀` is relevant;
- the contracted phase `¶`, with Prop-Irr and Prop-Collapse;
- the type-level congruences (paper Fig. "Type-level congruences"),
  through which Prop-Collapse reaches inside type formers;
- `○¶` and `●¶`;
- `♭`, `♯`, Eq-Structural, Eq-Contracted♯ and H;
- `∀`, `∃` and `coe`;
- shape transparency.

In the core these are the rules that give propositions the behaviour
that the ghost extension gets from `ℙ : 𝔾₀`.

**Plan.** Take the setoid model `M_set` (paper §4.6), in which a type is
a raw carrier with a PER, and make the PER proof-relevant. Check the
core rules. Then use the model to say exactly what the ghost rules add
(§6).

**Results so far.**
1. The proof-relevant PER cannot sit on a bare raw set. The raw part of
   a type must also carry *raw paths*, and the PER lives on those (§1).
   `M_set` is the special case in which there is exactly one raw path
   between any two raw points.
2. With that change, every core rule that has been checked holds; the
   rest are sketched (§4). The model is standard on MLTT: `U₀` is the
   groupoid of sets and bijections and `ℙ` is `{0,1}` (§5). So, if the
   sketched cases go through, the core does not prove SProp-separation.
3. The model locates the source of §26 (§6). Prop-Collapse is sound in
   a proof-relevant model because propositions in type positions have
   no raw paths, so they never affect transport. The ghost rules
   collapse propositions inside *relevant terms* too (`x P ≡ x Q` under
   `¶ₑ`), and type equality under `¶` inherits this through
   Decode-Eq-Erased. Relevant terms do transport: the action of `x P`
   on a path `p` in `x` is `happly p P`. Erasing the argument therefore
   erases information carried by paths.

   So the ghost rules presuppose a principle that holds in the setoid
   model, where paths carry no information: a relevant term's action on
   paths is determined by its erased data. In a proof-relevant model
   this principle *is* SProp-separation. Nothing about ghost
   *propositions* in particular is involved.

## 1. From a PER to a proof-relevant PER

`M_set`: a type is a raw carrier `|A|` with a PER `∼_A`. The valid
elements are the domain of the PER. Judgemental equality is raw
equality at every raw point. Transport is a cast by shape, determined by
the two endpoints.

The naive proof-relevant version replaces `a ∼ b` by a set of witnesses
`R(a, b)`, with identities, composition and inverses on the valid part:
a groupoid whose objects are some of the raw points. Five rules show
that the witnesses must be raw data, and say what kind.

1. **Id needs a shape-determined carrier.** The valid elements of
   `Id_A(a, b)` are the witnesses in `R_A(a, b)`, so these must be raw
   points of `Id_A(a, b)`. But the raw carrier is shape, and shape does
   not depend on validity. In the core, under `¶`,
   `Id_{Σ(z:Bool).P}(u, v) ≅ Id_{Σ(z:Bool).Q}(u, v)` by Prop-Collapse,
   Σ-Cong and Id-Cong. Take `P := 𝟏` and `Q := 𝟎`: the two `R`s differ,
   yet the two raw carriers must be equal. So the raw carrier of `Id` is
   a set of **raw paths** `|A|(a, b)`, fixed by `A`'s raw structure, and
   `R_A(a, b)` is carved out of it.
2. **J at raw points needs types to act on raw paths.**
   `J_B(d, a, b, e)` must be defined at every raw point (Id-β-Erased,
   the term-level rules and the raw invariant all speak about raw
   points). Its value is `d(a)` transported in `B` along the raw path
   `(r, r, e, ·)` of the motive's context. So types act on raw paths, by
   raw maps. Type equality under `¶` must compare these actions:
   otherwise congruence of J, whose motive is compared up to type
   equality, would be unsound.
3. **Eq-Structural needs terms to act on raw paths, rawly.**
   `Γ, 🔒♯ ⊢ a ≡ b` gives `Γ ⊢ a ≡ b`. The lock keeps raw structure and
   forgets validity. So a term's action on paths must be raw data, and
   judgemental equality is raw equality on points *and* raw paths.
4. **Funext needs filler paths.** A raw path `f → g` in `Π(x:A).B` is a
   family of raw paths `f x → g x` over *every* raw `x`. At invalid `x`,
   `f x` and `g x` need not be connected. So every raw hom-set has an
   error path `ε`, absorbing under composition.
5. **♯ and ○¶ need a PER on raw paths, not a subset.** Shape
   transparency gives `a♯ ≡ a` and `box_¶ a ≡ a` under `¶`, so `♯in(a)`
   acts on raw paths as `a` does. On the non-identity valid paths of `Γ`
   that action is arbitrary, since `a` is typed in `Γ, 🔒♯`. So in `♯A`
   every raw path between valid points must be valid, `ε` included, and
   `♯A` must still have one path between any two valid points. That
   needs the validity of paths to be a PER whose classes are the paths:
   in `♯A` all raw paths between valid points are related.

So: **a type is a raw category with error paths, together with a
proof-relevant PER on it.** The PER is a domain of valid points and, on
raw paths between them, a PER whose classes form a groupoid. Raw
identities are its units, and raw composition and a raw involution
induce its composition and inverses.

**`M_set` is the codiscrete case.** If every raw hom-set is the
singleton `{ε}`, then a PER on paths is a choice of which pairs `(a, b)`
have their unique path valid, that is, a PER on points. Transport along
the unique path is a single map, determined by the endpoints, as cast by
shape is. The groupoid model replaces the codiscrete raw categories of
`M_set` by arbitrary ones.

## 2. Definitions

**Raw categories.** A raw category `X` has:
- a set of points with a chosen error point `err`;
- hom-sets `X(a, b)`, each pointed by `ε_{a,b}`;
- identities `r_a`, composition `∘`, and an involution
  `† : X(a, b) → X(b, a)` that is the identity on objects, with
  `r† = r`, `ε† = ε`, `(q ∘ p)† = p† ∘ q†` and `p†† = p`;
- `ε` absorbing: `ε ∘ p = p ∘ ε = ε`.

`†` is not an inverse. It is the raw candidate for one, and validity
says when it is one. Raw functors preserve all of this structure.

**Proof-relevant PERs.** A proof-relevant PER `V` on `X` consists of:
- valid points `V₀ ⊆ |X|`;
- for `a, b ∈ V₀`, a PER `≈_{a,b}` on `X(a, b)`, whose domain is the
  valid paths `W(a, b)`.

It is subject to these conditions:
- `r_a ∈ W(a, a)`;
- `W` is closed under `∘` and `†`, and `≈` is a congruence for both;
- `p† ∘ p ≈ r_a` and `p ∘ p† ≈ r_b` for `p ∈ W(a, b)`.

The meaning of `(X, V)` is the groupoid `|V| := (V₀, W/≈)`.

A type is **set-level** when each `W(a, b)/≈` has at most one element.
Codes of `𝕋₀` are set-level (§3).

**Contexts, types, terms.**
- A context is `Γ = (|Γ|, V_Γ)`.
- A type over `Γ` is a raw functor `A : |Γ| → RCat`. At each valid `γ`
  it has a proof-relevant PER `V_{Aγ}`, and each valid path
  `π : γ → γ'` acts as an equivalence `|V_{Aγ}| ≃ |V_{Aγ'}|`, with
  `A(π†)` as its inverse up to `≈`. Paths related by `≈` act the same
  on classes.
- Comprehension `Γ.A` is the Grothendieck construction on raw
  categories. A path `(γ, a) → (γ', a')` is a pair `(π, p)` with
  `p : A(π) a → a'`. It is valid when `π` and `p` are, and `≈` is
  componentwise.
- A term `t : A` is a raw section, a raw functor `|Γ| → |Γ.A|` over the
  identity. It sends valid points to valid points, valid paths to valid
  paths, and `≈` to `≈`.
- **Judgemental equality** of terms, in every context, is raw equality
  of the raw functors, on points and paths. **Type equality** is raw
  equality of the functors into `RCat`, together with equal PERs at
  valid points. As in `M_set`, soundness proves this raw invariant for
  every derivable equation, locked or not.

**Phases and locks** change only the PER:
- `Γ, ¶ := (|Γ|, ∅)`: no valid points.
- `Γ, 🔒♯ := (|Γ|, V_Γ` with `≈` restricted to raw equality on the
  identities): the valid points of `Γ`, with only identity paths valid.
- `Γ, 🔒♭`: the crisp coordinates. A crisp variable `u :: A` relates
  `(γ, u)` and `(γ', u')` only through paths `(π, r_u)` with `u = u'`,
  so a valid path's crisp component is an identity.

Each keeps the raw category. This is what makes Eq-Structural and
Eq-Contracted♯ hold raw: the lock and the phase both see every raw point
and raw path, so equations there are raw equations.

## 3. Type formers

- **Π.** The points of `Π(x:A).B` at `γ` are raw sections of `B(γ, -)`
  over `A γ`, which act on raw paths. A raw path `f → g` is a family
  `(η_x)` over all raw points `x` of `A γ`, with `η_x : f x → g x`.
  Composition and `†` are pointwise, and `ε` is the family of `ε`s.
  - A point is valid when it is a term, that is, preserves validity
    and `≈`.
  - A path is valid when `η_x` is valid at valid `x`, natural up to `≈`
    along valid paths, and its `≈`-class is pointwise.
  - Funext holds: a valid pointwise family extends by `ε` at invalid
    points, and the extensions are `≈`-related.
  - The action of `Π` along a context path `π` conjugates by `A(π†)`
    and `B(π, -)`.
- **Σ, relevant 𝟏, +.** Componentwise. Between `inl` and `inr` the only
  path is `ε`, which is never valid.
- **Propositions.** Every proposition has the raw category `{⋆}` with
  hom-set `{r, ε}`, `⋆` valid or not, and `≈` total. So **Prop-Irr**
  holds raw, and so does **Prop-Collapse**: all propositions have the
  same raw category, and a family of propositions acts on raw paths by
  the identity, the only raw endofunctor of `{⋆}`.
- **Id.** The points of `Id_A(a, b)` at `γ` are the raw paths
  `A γ(a γ, b γ)`, with `err := ε`. Its raw paths are codiscrete: one,
  `r` or `ε`, between any two points. So identity types are set-level.
  - A point `e` is valid when `e ∈ W`, and two valid points are related
    when they are `≈`.
  - The action along `π` is `e ↦ b(π) ∘ A(π)(e) ∘ a(π)†`.
  - `refl a ↦ r_a`.
- **J.** `J_B(d, a, b, e)(γ) := B(r_γ, r_a, e, ι)(d(γ, a γ))`, where `ι`
  is the unique raw path in the fibre of `Id` from `e ∘ r = e` to `e`.
  - Id-β holds raw, because raw functors preserve identities.
  - Validity: on valid points this is transport in a functor on the
    groupoid `|V|`.
- **𝕋_n.** The points are small types, raw categories with a
  proof-relevant PER below size `κ_n`. A raw path `A → B` is a pair of
  raw functors `(F, G)`, with `(F, G)† := (G, F)`, and `ε := (err, err)`
  constant.
  - `(F, G)` is valid when `F` and `G` restrict to mutually inverse
    equivalences of meanings up to `≈`.
  - `≈` is agreement on classes of valid points and paths.
  - `El` acts on `(F, G)` by `F`.
  - Codes of `𝕋₀` are set-level. Their valid paths are then
    bijections, so the meaning of `𝕋₀` is the groupoid of sets and
    bijections, univalent. `Bool` has the two loops `id` and `swap`.
  - For `n ≥ 1` the meaning of `𝕋_n` is a 1-groupoid only because `≈`
    is agreement on classes, so `Id_{𝕋_n}` is set-level. Cumulativity is
    inclusion and preserves raw paths. It must: `ap` of the inclusion
    `𝕋₀ → 𝕋₁` carries `swap` to a loop at `Bool` in `𝕋₁` along which
    transport is `not`.
- **`ℙ`.** Its points are the truth values `{0, 1}` (classically) and
  `err := 0`. Its hom-sets are `{r, ε}` on the diagonal and `{ε}`
  elsewhere; both points are valid and `≈` is total on the diagonal.
  `El P` is `{⋆}`, valid iff `P = 1`. The codes are distinct, as the
  core requires.

## 4. The core rules

Legend: **✓** checked above or immediate; **✓s** sketched; **?** open.

| Rule(s) | Status | Reason |
|---|---|---|
| Ctx, Var, weakening, substitution | ✓ | Grothendieck construction; substitution is precomposition |
| Π-β, Π-η, Σ, 𝟏, + | ✓s | raw sections. η needs `err`, so that `Γ.A` has a raw point over every `γ`. Strict raw functoriality of application is §7(1) |
| Id, J, Id-β | ✓ | §3 |
| Universes, El, cumulativity | ✓s | §3 |
| Prop-Irr, Prop-Collapse | ✓ | §3 |
| Type-level congruences | ✓ | raw functor equality of components gives raw functor equality, on paths too |
| `¶`, Pred-Hyp, Restrict-Discharge | ✓ | `¶` removes valid points only |
| Eq-Structural, Eq-Contracted♯ (so Eq-Contracted) | ✓ | raw invariant (§2) |
| ○¶ form, intro, elim, β, η | ✓s | raw category of `A`; every raw point valid; every raw path valid and all `≈`-related (§1.5). `A` typed under `¶` is just a raw functor, and its action on a valid `π` is an equivalence because both meanings are contractible |
| ●¶ form, intro, elim, β | ✓s | `Prf[V₀ ≠ ∅]`. The eliminator is the body at `(γ, err)`, acting on `π` by `b(π, r_err)`. The constancy premise holds raw on paths of `Γ.A.A`, so `b(π, p) = b(π, r_err)` for any `p`, which gives validity |
| ♭ form, intro, elim, β | ✓s | raw category of `A`; valid points of `A`; only identities valid. A type over `Γ, 🔒♭` is constant along valid paths, since their crisp components are identities |
| ♯ form, intro, elim, β, η | ✓s | raw category of `A`; all raw paths between valid points valid and related (§1.5). ♯-Form needs `A` over `Γ`, so that transport in `♯A` is valid; that is the paper's restriction. ♯-Elim: a crisp `M` acts on valid paths by identities |
| H, H-β | ✓s | `e` is valid in `Id_{♭○A}(♭○a, ♭○b)` iff `e` is an identity, so `a = b` raw. Old H: `H(e) := e`. H as structural path induction (10 Dec 2026): `H(C, d, e)(γ) := C(r_γ, e, ι)(d γ)`, the J formula over `♭A`; H-β holds raw (`h-induction.md` §3) |
| ∀ form, intro, elim, β, η, Irr | ✓s | the constancy premise, read raw in `Γ.I.I` on paths, gives `T(π, p_i) = T(π, p_j)`, hence `T(r, p) = T(r, r) = id`: **transport along an index path is the raw identity**. So the fibres over a connected component of `I` have equal PERs. ∀ is the intersection of the fibres' PERs, on the shared raw category of `T(γ, err)`; `Λ ↦ u(γ, err)`, `• ↦ id` |
| ∃ form, intro, elim, β, Irr | ✓s | the shared raw category, with the PER generated by the fibres; for set-level `T`, its 0-truncation. The eliminator is `c(γ, err, -)`, valid on generated paths by the raw constancy premise *provided `c` is strictly functorial* on raw paths (§7(1)) |
| Coe, Coe-Irr | ✓ | the constancy premise makes transport in `P` along any path the raw identity (∀ row), so `coe ↦ v` |
| Shape transparency (type- and term-level) | ✓s | `○¶`, `♭`, `♯`, `∀`, `∃` keep the raw category of their argument, and the term-level maps are raw identities; the PER on paths (§1.5) lets `♯in` and `box_¶` keep the raw path action |

## 5. Standard on MLTT

On the MLTT fragment the meanings form the Hofmann–Streicher groupoid
model, with `U₀` univalent for sets, `Ω = {0, 1}` discrete, and funext.
So the counterexample of §26 is a valid configuration: `x := λz. Bool`,
`p := (h(z))_z` with `h 1 = (id, id)` and `h 0 = (swap, swap)`. In it,
`tr_1 = id` and `tr_0 = not`. If §4 holds in full, **the core does not
prove SProp-separation**, and neither does core SepTT + funext.

The model does not refute UIP for `ℙ`, since `ℙ` is discrete. The
labelled model of §24 refutes UIP for `ℙ` in MLTT, and it would have to
be lifted to SepTT if the core is to be shown not to prove it.

## 6. What the ghost rules add

Seen from §3, Prop-Collapse is sound for a structural reason:
**propositions have no non-trivial raw paths, so wherever they occur in
type positions they contribute nothing to transport.** Two types equal
by Prop-Collapse and the congruences have the same raw category *and*
the same raw action on paths. That is the invariant J's congruence
needs (§1.2).

The ghost extension identifies propositions in a second way. Under
`¶ₑ`, `P ≡ Q : ℙ` (Ghost-Irr), so by congruence `x P ≡ x Q` for any
*relevant* `x : ℙ → 𝕋₀`, and Decode-Eq-Erased makes `El(x P) ≅ El(x Q)`
under `¶`. Here the proposition is an argument of a relevant term, not
a type position. In this model the two types `El(x P)` and `El(x Q)`,
over a context containing `x`, have the same raw category at every raw
point when `x` ignores its argument in shape. But they do not have the
same action on raw paths: along a path `p` in the `x` coordinate, one
acts by `p P` and the other by `p Q`. So the type equality
`El(x P) ≅ El(x Q)` under `¶` fails in the model, and with it the
congruence of J that `trP_eq_trQ` uses. The same holds for `K x` and
`K y` in §24.

What is presupposed is this:

> **(Erasure is compositional.)** The erased phase must interpret every
> relevant term from its erased data alone. That includes its action
> on paths.

For points this is shape-irrelevance, and it costs nothing observable:
in `M_set` every `f : ℙ → Bool` is raw-constant, but no rule lets
SepTT conclude `f ⊤ = f ⊥`. For paths it is a statement about
transport, which J observes. In the setoid model paths carry no data
(§1: the codiscrete case), so the presupposition is vacuous there. In a
proof-relevant model it says that a path in `ℙ → 𝕋₀`, or in any
relevant type, acts the same at all propositions: that is
SProp-separation.

So the issue is not the sort of `ℙ`. It is that **the erased phase
erases the argument of a relevant function, and in a proof-relevant
setting the function's action on paths may depend on that argument.**
The same happens with any ghost index. For `g : ●ₑI → 𝕋₀` and a loop
`p` in `●ₑI → 𝕋₀`, `happly p` at two ghost points is identified in the
same way. That is intended for genuine ghost data, and it is what
"shape-irrelevance" should mean there. It is not a consequence MLTT
accepts for its propositions.

Three things follow.
- The relevant comparison is not between ghost and non-ghost
  propositions. It is between collapsing propositions **in types**
  (Prop-Collapse: sound with proof-relevant paths) and collapsing them
  **inside relevant terms** (Ghost-Irr under `¶ₑ`, reaching types by
  Decode-Eq-Erased: sound only if paths do not see the collapsed data).
- In the derivations of §24 and §26, the rule that lets the second kind
  of collapse affect computation is the congruence of J. It compares
  the motive up to type equality, and under `¶` that is code equality
  under `¶ₑ`. J's motive is not an annotation in a proof-relevant
  model: transport depends on how the motive acts on paths, not only
  on its shape. Coercion has the same congruence, but its family must
  be shape-constant along the path. As in the ∀ row of §4, transport
  in it is then the identity, and what it yields is UIP for ghost types
  (`coeK_eq_refl`), not separation.
- Comparing J's motive as a code in the current phase would stop
  `trP_eq_trQ` and `apK_eq_cK` (and `jP_eq_cP`), but not
  `coeK_eq_refl`, so UIP for ghosts would remain. It would not make the
  ghost extension sound in a proof-relevant model: the presupposition
  above is semantic, and any compositional interpretation of the erased
  phase satisfies it. It would only stop SepTT from *deriving*
  separation. Whether that
  suffices for conservativity is a separate question.

## 7. Open points

1. **Strict raw functoriality.** The ∃ eliminator needs `c(q ∘ p) =
   c(q) ∘ c(p)` raw. Check that application, pairing and the other
   formers are strictly functorial on raw paths. If raw paths of Π are
   arbitrary families (not natural), application's action on a path
   `(φ, α) : (f, a) → (g, b)` is `φ_b ∘ f(α)`, whose strict
   functoriality needs care. If it fails, define ∃'s generated paths so
   that the eliminator only meets composites within one fibre.
2. **Writing out the ✓s rows**, in particular ○¶ with a type formed
   only under `¶`, ●¶ elimination, and ∃.
3. **Universes above 0.** Check that `≈` as agreement on classes gives
   a 1-groupoid model at every level, and that cumulativity is
   compatible with El.
4. **UIP for `ℙ` in the core**: needs a SepTT version of the labelled
   model (§5).
5. **The ghost extension in this setting** (§6): decide what the
   erased phase should mean when paths carry data. This is the design
   question the model raises.

## 8. Is it the ghost extension? Is it excluded middle?

**Specific to the ghost rules.** Every known derivation of UIP for `ℙ`
(§24) or of SProp-separation (§26) uses Ghost-Irr under `¶ₑ`, together
with Decode-Eq-Erased. The core collapses propositions only in type
positions (Prop-Collapse), and §6 shows that this never affects
transport. The groupoid model refutes separation for the core, subject
to the sketched rows of §4. It does not refute UIP for `ℙ` (§5), but no
core derivation of it is known: the core family `k ↦ Id_ℙ(P, k)` is not
shape-constant, because codes are not collapsed.

**Relation to excluded middle**, over MLTT + SProp + funext. Write:
- **weak LEM** for `Π(P:Ω). P ∨ ¬P`, an SProp;
- **strong LEM** for `Π(P:Ω). El P + ¬El P`, a relevant sum
  (equivalently a decision map `χ : Ω → Bool`).

1. UIP ⇒ separation (trivially).
2. Separation + strong LEM ⇒ UIP. For `u, v : Id_A(a, b)`, put
   `h z := if χ z then u else v`. Separation gives `h ⊤ = h ⊥`, that is,
   `u = v`.
3. Separation does not refute strong LEM: the classical set model
   satisfies UIP, hence separation, and strong LEM.
4. Weak LEM is irrelevant. It is a proposition, it cannot be eliminated
   into relevant types, and it is compatible with erasure.

So separation is not equivalent to incompatibility with LEM.
- What SepTT + funext is incompatible with is **strong LEM together
  with any type that is not a set**, for instance a univalent universe.
- MLTT + SProp + funext is compatible with that combination (classical
  simplicial sets).
- In models where strong LEM holds externally (`Ω` is the two-element
  set and every function out of it is allowed), separation is
  equivalent to UIP. That is why the classical groupoid model refutes
  it.
- Constructive models in which `Ω` is connected, such as presheaves
  over a connected category with a terminal object, may validate
  separation alongside univalence. Not checked.

**A sharper worry.** Every layered model of SepTT (the structural
model, `M_set`) refutes strong LEM outright: there `χ : ℙ → Bool` is
raw-constant in its ghost argument, so it cannot be `true` at `1` and
`false` at `0`. If SepTT *proves* `¬ strong LEM`, that is a statement
about MLTT types which MLTT + SProp + funext does not prove, and
conservativity fails whatever the base's identity principles are. The
known escape route from `¶ₑ` (J's motive, §6) needs a path whose
transport varies, and by (2) strong LEM makes all paths trivial. So no
derivation is known. Open.

## 9. ℙ with loops: the core does not prove UIP for ℙ (9 Dec 2026)

This is WP0 of `conservative-model.md` §30. It settles open point 4 of
§7, relative to the sketched rows of §4.

**The change.** Give each point of `ℙ` a non-trivial loop.
- The points of `ℙ` are `{0, 1}`, both valid, with `err := 0`.
- The hom-set at each point is `{r, s, ε}`, and off the diagonal it is
  `{ε}`. Composition is `s ∘ s = r`, with `s† = s` and `ε` absorbing.
- `≈` is discrete on `{r, s}`: `r ≉ s`.

So the meaning of `ℙ` is `{0, 1} × BZ₂`. Nothing else changes, except
that codes of `𝕋₀` are no longer all set-level (`ℙ : 𝕋₀` is not).
`𝕋₀` is then treated like `𝕋_n` for `n ≥ 1`: its paths are pairs of raw
functors that are mutually inverse on classes, and its meaning is the
1-groupoid of small groupoids and isomorphisms. Set-levelness of `𝕋₀`
was only used to make `𝕋₀` univalent for sets, which no rule needs.

**UIP fails.** `Id_ℙ(P, P)` has the valid points `r` and `s`, and they
are not `≈`-related. So `Π(P : ℙ)(p q : Id_ℙ(P, P)). Id(p, q)` has no
element. In particular it is refuted at `P := ⊤`, by
`p := r, q := s`, which are terms of the model in the empty context.
(The term `s` is not definable in SepTT, but a model only has to
interpret the syntax, and it shows that the syntax proves no UIP.)

**Which rules see the loops.** A loop in `ℙ` can be seen only by a rule
that acts on a path in a `ℙ` coordinate. Going through §4:
- **El.** `El P` is `{⋆}` with `{r, ε}`, and `El` acts on every path of
  `ℙ`, `s` included, by the identity of `{⋆}`. That is the only raw
  endofunctor of `{⋆}`, so there is no choice.
- **Prop-Irr and Prop-Collapse.** These only use `El P = {⋆}` and the
  identity action. Prop-Collapse is a type equality (`tyeq_prop_collapse`
  in `Typing.v`). Codes in `ℙ` are never identified (no `tmeq` at
  `tsort kP` other than congruences), so no rule equates a term that
  acts by `s` with one that acts by `r`.
- **Code formers into `ℙ`.** These are `⊤`, `⊥`, impredicative `Π`, `Σ`,
  `●`, `∀` and `∃` into `ℙ`. They act on a context path by `r` between
  equal truth values and by `ε` otherwise, exactly as in the discrete
  `ℙ`. A variable `x : ℙ` acts by its own path, which may be `s`. Some
  derivable code equation `C[x] ≡ x` would break this, but SepTT has no
  η-rule or extensionality for `ℙ`, so there is none.
- **Id, J and transport** are generic in the raw category, so they work
  for any hom-sets.
- **♭ℙ** keeps only identities, so `s` is not valid there and `♭ℙ` is a
  set. The counit `♭ℙ → ℙ` sends `r` to `r`.
- **♯ℙ** has all raw paths valid and related.
- **H** is unaffected: it is checked raw, at identities.
- **Param(I) with `I := ℙ`.** Elements have trivial raw action along
  paths in `I`, so they act by the identity along `s`. Param-Irr is
  unaffected.
- **Coe** acts along a shape-constant family, and transport there is the
  raw identity whatever the path.

**What this rests on.** It rests on the rows of §4 marked ✓s, and on
open point 1 of §7 (strict raw functoriality), which concerns every raw
category and not `ℙ` in particular. The model validates funext (§3), so
SepTT + funext does not prove UIP for `ℙ` either. That removes the first
of the checks listed in `param-types.md` §4.
